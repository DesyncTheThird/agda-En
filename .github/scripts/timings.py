#!/usr/bin/env -S uv run --script
# /// script
# dependencies = ["pandas", "psutil", "py-cpuinfo", "tabulate"]
# ///

import argparse
import functools
import json
import os
import platform
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import cpuinfo
import pandas as pd
import psutil

MARKER = '<!-- agda-timings -->'
ROW = re.compile(r'^(\S+)\s+([\d,]+)ms\s*$')
CHECKING = re.compile(r'^\s*Checking (\S+) \((.*)\)\.\s*$')
WORKTREE = 'worktree'
TOP = 'top level'
SEQ, PAR = 'seq', 'par'
VERSION = 2
NONE = '·'
DEFAULTS = {'floor_ms': 50, 'floor_pct': 1, 'spread_factor': 1.5, 'threshold_pct': 10, 'top': 10, 'marker': MARKER}


def log(*args, **kw):
    print(*args, **kw, file=sys.stderr, flush=True)


@functools.cache
def toplevel():
    return Path(subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True, check=True).stdout.strip())


# run from the git root
def git(*args, **kw):
    return subprocess.run(['git', '-C', str(toplevel()), *args], check=True, **kw)


def export(rev, dst):
    if rev == WORKTREE:
        files = git('ls-files', '-co', '--exclude-standard', '-z', capture_output=True).stdout
        tar = subprocess.run(['tar', '--null', '-T', '-', '-cf', '-'], cwd=toplevel(), input=files, capture_output=True, check=True)
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=tar.stdout, check=True)
    else:
        archive = git('archive', rev, capture_output=True).stdout
        subprocess.run(['tar', '-xf', '-', '-C', dst], input=archive, check=True)


def label(rev):
    if rev == WORKTREE:
        return WORKTREE
    return git('rev-parse', '--short', rev, capture_output=True, text=True).stdout.strip()


def allowed_cpus():
    if hasattr(os, 'sched_getaffinity'):
        return sorted(os.sched_getaffinity(0))
    return list(range(psutil.cpu_count()))


def cpu():
    model = cpuinfo.get_cpu_info().get('brand_raw') or platform.machine()
    return f'{model} · {len(allowed_cpus())} cpus usable, {psutil.cpu_count(logical=False)} physical cores'


# linux only
def isolate():
    if not sys.platform.startswith('linux'):
        return [], None, 'none applied'
    pin = allowed_cpus()[-1]
    done = [f'sequential builds on cpu {pin}']
    prefix = ['setarch', platform.machine(), '-R']
    try:
        ok = subprocess.run([*prefix, 'true'], capture_output=True).returncode == 0
    except OSError:
        ok = False
    if not ok:
        prefix = []
    done.append('no aslr' if ok else 'aslr unchanged')
    nice = -10
    try:
        psutil.Process().nice(nice)
        done.append(f'priority {nice}')
    except psutil.AccessDenied:
        try:
            ok = subprocess.run(['sudo', '-n', 'renice', '-n', str(nice), '-p', str(os.getpid())], capture_output=True).returncode == 0
        except OSError:
            ok = False
        done.append(f'priority {nice} (sudo)' if ok else 'priority unchanged')
    return prefix, pin, ' · '.join(done)


# NAME or NAME=DIR
def prover(spec):
    name, _, path = spec.partition('=')
    exe, args, env = shutil.which(name), [], {}
    if path:
        root = Path(path).expanduser().resolve()
        if not (root / 'libraries').is_file():
            raise argparse.ArgumentTypeError(f'no libraries file in {root}')
        args = [f'--library-file={root / "libraries"}']
        if (root / 'versions.env').exists():
            env = dict(l.split('=', 1) for l in (root / 'versions.env').read_text().splitlines() if '=' in l)
        if (root / 'bin' / name).exists():
            exe = str(root / 'bin' / name)
    if not exe:
        raise argparse.ArgumentTypeError(f'{name} not found')
    env = {**os.environ, **env}
    out = subprocess.run([exe, '--version'], capture_output=True, text=True, env=env).stdout.splitlines()
    version = env['PROVER_VERSION'] if path and 'PROVER_VERSION' in env else out[0].split()[-1] if out else NONE
    cubical = f', cubical {env["CUBICAL_VERSION"]}' if path and 'CUBICAL_VERSION' in env else ''
    return {'name': Path(name).name, 'cmd': [exe, *args], 'env': env, 'version': version + cubical}


def build(tree, p, jobs=1, prefix=(), pin=None):
    shutil.rmtree(tree / '_build', ignore_errors=True)
    if stale := next(tree.rglob('*.agdai'), None):
        sys.exit(f'error: interface {stale} survived, build would not be cold')
    # profiles are wrong in parallel
    flags = ['--profile=modules'] if jobs == 1 else [f'-j{jobs}']
    setup = None if pin is None or jobs > 1 else lambda: os.sched_setaffinity(0, {pin})
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    proc = subprocess.run([*prefix, *p['cmd'], *flags, '--build-library'], cwd=tree, env=p['env'],
                          capture_output=True, text=True, preexec_fn=setup)
    wall = round((time.monotonic() - start) * 1000)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    used = round((after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime) * 1000)
    root = str(tree.resolve()) + '/'
    b, modules = {'ok': proc.returncode == 0, 'wall': wall, 'cpu': used, 'total': None, 'misc': None}, {}
    for line in proc.stdout.splitlines():
        if m := ROW.match(line):
            ms = int(m[2].replace(',', ''))
            if m[1] == 'Total':
                b['total'] = ms
            elif m[1] == 'Miscellaneous':
                b['misc'] = ms
            else:
                modules[m[1]] = ms
        elif jobs == 1 and (m := CHECKING.match(line)) and str(Path(m[2]).resolve()).startswith(root):
            modules.setdefault(m[1], 0)
    if not b['ok']:
        log(proc.stdout[-4000:], proc.stderr[-4000:], sep='\n')
    return b, modules


# statistics

def stats(df, by, col='ms'):
    s = df.dropna(subset=[col]).groupby(by)[col].agg(['min', 'max', 'mean', 'std', 'size'])
    s['range'] = (s['max'] - s['min']).where(s['size'] > 1)
    return s


def pick(s, k):
    return s.loc[k] if k in s.index else None


def group_key(names):
    parent = lambda n: n.rpartition('.')[0]
    # common namespace prefix
    root = '.'.join(os.path.commonprefix([n.split('.')[:-1] for n in names if '.' in n]))
    parents = {parent(n) for n in names}
    def key(n):
        if parent(n) not in (root, ''):
            return parent(n)
        return n if n in parents else TOP
    return key


def verdict(b, h, cfg):
    if b is None or h is None:
        return (0, '🔵', '🔵 new') if b is None else (0, '⚫', '⚫ removed')
    d = h['min'] - b['min']
    p = d / b['min'] * 100 if b['min'] else 0
    floor = max(cfg['floor_ms'], cfg['floor_pct'] / 100 * b['min'])
    if pd.notna(b['range']) and pd.notna(h['range']):
        rng = max(b['range'], h['range'])
        mark = '⚪' if abs(d) <= floor or abs(d) <= rng else '🟡' if abs(d) <= rng * cfg['spread_factor'] else None
    else:
        mark = None if abs(d) >= floor and abs(p) >= cfg['threshold_pct'] else '⚪'
    mark = mark or ('🔴' if d > 0 else '🟢')
    return d, mark, f'{mark} {d:+,.0f} ({p:+.0f}%)'


# rendering

def n(x):
    return NONE if pd.isna(x) else f'{round(x):,}'


def cell(s):
    if s is None:
        return NONE
    return n(s['min']) + (f' ±{n(s["std"])}' if pd.notna(s['std']) else '')


def table(header, rows):
    return pd.DataFrame(list(rows), columns=header).to_markdown(index=False, disable_numparse=True)


def status(data, who):
    done, planned = data['done'], data['settings']['rounds']
    if done == 0:
        step = 'warming up' if data['settings']['warmup'] else 'round 1 running'
        return [f'🟠 started for `{who}`: {step}, {planned} rounds planned', '']
    if done < planned:
        return [f'🟠 round {done} of {planned} done, round {done + 1} running (`{who}`): **provisional**', '']
    if done == 1 and len(data['sides']) == 2:
        return ['_single round: **provisional**_', '']
    return []


def summary(data, builds, cfg):
    sides, jobs, rows = list(data['sides']), data['settings']['jobs'], []
    for p in data['provers']:
        mine = builds[builds['prover'] == p]
        walls = stats(mine, ['mode', 'side'], 'wall')
        for mode, col, name in ((SEQ, 'total', 'sequential, cpu'), (PAR, 'wall', f'-j{jobs}, wall')):
            runs = mine[mine['mode'] == mode]
            if runs.empty:
                continue
            s = stats(runs, 'side', col)
            vals = [pick(s, k) for k in sides]
            row = [p, name, *map(cell, vals)]
            if len(sides) == 2:
                row.append(verdict(*vals, cfg)[2] if runs['ok'].all() and all(v is not None for v in vals) else '🟣 failed')
            up = NONE
            if mode == PAR and mine['ok'].all():
                up = ' → '.join(f'{walls.loc[(SEQ, k), "min"] / walls.loc[(PAR, k), "min"]:.1f}×' for k in sides)
            rows.append([*row, up])
    delta = ['Δ ms'] if len(sides) == 2 else []
    return table(['prover', 'build', *(f'{k} ms' for k in sides), *delta, 'speedup'], rows)


# changes and details of one prover
def section(p, data, builds, modules, cfg):
    sides = list(data['sides'])
    builds, modules = builds[builds['prover'] == p], modules[modules['prover'] == p]
    failed = [k for k in sides if not builds[builds['side'] == k]['ok'].all()]
    top = [f'🟣 **{p} failed to typecheck {k} ({data["sides"][k]["label"]})**, timings are partial\n' for k in failed]
    key = group_key(modules['module'].unique())
    modules = modules.assign(group=modules['module'].map(key))
    mods = stats(modules, ['side', 'module'])
    grps = stats(modules.groupby(['side', 'round', 'group'], as_index=False)['ms'].sum(), ['side', 'group'])
    count = modules.groupby(['side', 'group'])['module'].nunique()
    seq = builds[builds['mode'] == SEQ]
    misc = stats(seq, 'side', 'misc')

    def rows(s, col):
        out = []
        for m in sorted(modules[col].unique()):
            vals = [pick(s, (k, m)) for k in sides]
            out.append((m, vals, *(verdict(*vals, cfg) if len(sides) == 2 else (0, '', ''))))
        big = lambda r: -max(v['min'] for v in r[1] if v is not None)
        return sorted(out, key=lambda r: (-abs(r[2]), big(r), r[0]) if col == 'module' else (big(r), r[0]))

    ms, gs = rows(mods, 'module'), rows(grps, 'group')
    delta = ['Δ ms'] if len(sides) == 2 else []
    hdr = [*(f'{k} ms' for k in sides), *delta]
    line = lambda r: [f'`{r[0]}`', *map(cell, r[1]), *([r[4]] if delta else [])]
    if delta:
        marks = [('slower', '🔴'), ('faster', '🟢'), ('borderline', '🟡')]
        # partial builds miss modules
        if not failed:
            marks += [('new', '🔵'), ('removed', '⚫')]
        for title, mark in marks:
            if rs := [r for r in ms if r[3] == mark]:
                rs = rs if mark in '🔵⚫' else rs[:cfg['top']]
                top += [f'#### {p}: {title}\n', table(['module', *hdr], map(line, rs)) + '\n']
        if not top:
            top += [f'{p}: no significant module changes\n']

    def groupline(r):
        cnt = [str(count.get((k, r[0]), 0)) for k in sides]
        name, *rest = line(r)
        return [name, '→'.join(dict.fromkeys(cnt)), *rest]

    def modline(r):
        col = lambda c: ' / '.join(NONE if v is None else n(v[c]) for v in r[1])
        return [*line(r), col('mean'), col('range')]

    per = lambda mode, col: ' · '.join(f'{k} ' + ' / '.join(n(w) for w in builds[(builds['mode'] == mode) & (builds['side'] == k)][col]) for k in sides)
    facts = [f'miscellaneous {" → ".join(cell(pick(misc, k)) for k in sides)} ms', f'sequential wall: {per(SEQ, "wall")} ms']
    if (builds['mode'] == PAR).any():
        facts += [f'parallel wall: {per(PAR, "wall")} ms', f'parallel cpu: {per(PAR, "cpu")} ms']
    both = ' / '.join(k[0] for k in sides)
    details = [f'<details><summary>{p} details</summary>\n', *(f'{f}\n' for f in facts),
               table(['group', 'modules', *hdr], map(groupline, gs)) + '\n',
               table(['module', *hdr, f'mean {both}', f'range {both}'], map(modline, ms)) + '\n', '</details>\n']
    return top, details


def render(data, cfg):
    lab = [s['label'] for s in data['sides'].values()]
    compare, rounds = len(lab) == 2, data['done']
    lines = [cfg['marker'], f'### {" and ".join(data["provers"])} timings: {" → ".join(lab)}', '', *status(data, lab[-1])]
    if not rounds:
        return '\n'.join(lines)
    builds, modules = pd.DataFrame(data['builds']), pd.DataFrame(data['modules'], columns=['prover', 'round', 'side', 'module', 'ms'])
    parts = [section(p, data, builds, modules, cfg) for p in data['provers']]
    lines += [summary(data, builds, cfg), '']
    lines += [l for top, _ in parts for l in top]

    s = stats(modules, ['prover', 'side', 'module'])
    s = s[s['min'] >= cfg['floor_ms']]
    noise = (s['std'] / s['mean'] * 100).median()
    lines += [f'<sub>{rounds} round{"s" if rounds > 1 else ""}' + (f' · noise ±{noise:.1f}%' if pd.notna(noise) else '') + '</sub>', '']
    lines += [l for _, details in parts for l in details]

    if rounds > 1:
        rule = (f'_⚪ |Δ| ≤ max({cfg["floor_ms"]}ms, {cfg["floor_pct"]:g}%) or ≤ range; 🟡 ≤ range × {cfg["spread_factor"]:g}; '
                f'🔴🟢 beyond; Δ of minima, range the largest max − min of either side_')
    else:
        rule = f'_⚪ |Δ| under max({cfg["floor_ms"]}ms, {cfg["floor_pct"]:g}%) or {cfg["threshold_pct"]:g}%_'
    over = f'min ±sd over {rounds} cold builds' if rounds > 1 else 'one cold build'
    first = builds[(builds['mode'] == SEQ) & (builds['prover'] == next(iter(data['provers'])))]
    order = ', '.join(' '.join(k[0].upper() for k in g['side']) for _, g in first.groupby('round'))
    legend = ['🔴 slower', '🟢 faster', *(['🟡 borderline'] if rounds > 1 else []), '⚪ noise', '🔵 new', '⚫ removed', '🟣 failed', '🟠 running']
    lines += ['<details><summary>method</summary>', '', *([' · '.join(legend), '', rule, ''] if compare else []),
              f'{over} per side; module times are cpu times from sequential profiles, parallel builds are not profiled; speedup is sequential / parallel wall', '',
              f'order {order} · warm-up {"yes" if data["settings"]["warmup"] else "no"}', '',
              ' · '.join(f'{p} {v}' for p, v in data['provers'].items()), '',
              f'cpu {data["host"]["cpu"]} · isolation {data["host"]["isolation"]}', '', '</details>']
    return '\n'.join(lines)


# driver

def gh(*args, body=None):
    return subprocess.run(['gh', *args], input=body, capture_output=True, text=True, check=True, timeout=120).stdout


def repo(a):
    if not a.repo:
        a.repo = os.environ.get('GITHUB_REPOSITORY') or gh('repo', 'view', '--json', 'nameWithOwner', '-q', '.nameWithOwner').strip()
    return a.repo


def upsert(a, marker, body, stage):
    if a.dry_run:
        print(f'dry run: would upsert the comment marked {marker} on {a.repo or os.environ.get("GITHUB_REPOSITORY") or "(gh repo view)"}#{a.pr} ({stage}):',
              body, sep='\n', file=sys.stderr)
        return
    r = repo(a)
    ids = gh('api', '--paginate', f'repos/{r}/issues/{a.pr}/comments', '-q', f'.[] | select(.body | startswith({json.dumps(marker)})) | .id').split()
    if ids:
        gh('api', '-X', 'PATCH', f'repos/{r}/issues/comments/{ids[0]}', '-F', 'body=@-', body=body)
    else:
        gh('api', f'repos/{r}/issues/{a.pr}/comments', '-F', 'body=@-', body=body)


def publish(a, cfg, report, stage):
    body = report + (f'\n{a.footer}\n' if a.footer else '')
    try:
        if a.pr:
            upsert(a, cfg['marker'], body, stage)
        if a.summary and stage == 'final':
            if a.dry_run:
                print(f'dry run: would append to {a.summary}', file=sys.stderr)
            else:
                with open(a.summary, 'a') as f:
                    f.write(body)
    except (OSError, subprocess.SubprocessError) as e:
        log(f'publish ({stage}) failed: {e}', getattr(e, 'stderr', '') or '')


def emit(a, data, cfg, stage):
    if a.json and not a.replay:
        a.json.write_text(json.dumps(data, indent=1) + '\n')
    report = render(data, cfg) + '\n'
    if a.out:
        a.out.write_text(report)
    elif stage == 'final' or a.replay:
        sys.stdout.write(report)
    publish(a, cfg, report, stage)


def run(a, cfg):
    revs = {'base': a.base} if a.only else {'base': a.base, 'head': a.head or WORKTREE}
    data = {'version': VERSION, 'settings': {'rounds': a.rounds, 'warmup': not a.no_warmup, 'jobs': a.jobs, **cfg},
            'host': {'cpu': cpu(), 'isolation': 'off'}, 'provers': {p['name']: p['version'] for p in a.prover},
            'sides': {k: {'rev': rev, 'label': label(rev)} for k, rev in revs.items()}, 'done': 0, 'builds': [], 'modules': []}
    with tempfile.TemporaryDirectory(prefix='agda-timings-') as tmp:
        trees = {k: Path(tmp) / k for k in revs}
        for k, rev in revs.items():
            trees[k].mkdir()
            export(rev, trees[k])
        log(f'trees in {tmp}')
        prefix, pin = [], None
        if a.isolate:
            prefix, pin, data['host']['isolation'] = isolate()
        log(f'cpu: {data["host"]["cpu"]}, isolation: {data["host"]["isolation"]}')
        emit(a, data, cfg, 'start')
        if not a.no_warmup:
            for p in a.prover:
                log(f'warm-up: {p["name"]} base (discarded)')
                build(trees['base'], p, 1, prefix, pin)
        for i in range(a.rounds):
            order = list(revs)[::1 if i % 2 == 0 else -1]
            for p in a.prover:
                for mode in (SEQ, PAR) if a.jobs > 1 else (SEQ,):
                    for k in order:
                        jobs = a.jobs if mode == PAR else 1
                        b, modules = build(trees[k], p, jobs, prefix, pin)
                        log(f'round {i + 1}/{a.rounds} {p["name"]} -j{jobs} {k} {data["sides"][k]["label"]}: '
                            f'{b["cpu"]:,}ms cpu, {b["wall"]:,}ms wall' + ('' if b['ok'] else ', FAILED'))
                        at = {'prover': p['name'], 'round': i, 'side': k}
                        data['builds'].append({**at, 'mode': mode, **b})
                        data['modules'] += [{**at, 'module': m, 'ms': ms} for m, ms in modules.items()]
            data['done'] = i + 1
            emit(a, data, cfg, 'final' if i == a.rounds - 1 else 'round')


def jobs(s):
    k = len(allowed_cpus()) if s == 'auto' else int(s)
    if k < 1:
        raise argparse.ArgumentTypeError('must be at least 1')
    return k


def main():
    p = argparse.ArgumentParser(description='time cold agda and mikan builds, sequential and parallel')
    p.add_argument('base', nargs='?', default='main', help='base rev (default: main)')
    p.add_argument('head', nargs='?', help=f'head rev (default: {WORKTREE})')
    p.add_argument('--only', action='store_true', help='time base only')
    p.add_argument('--prover', action='append', type=prover, metavar='NAME[=DIR]', help='prover, with a toolchain dir (repeatable, default: agda)')
    p.add_argument('--jobs', type=jobs, default='auto', help='cores for parallel builds, 1 for none (default: auto)')
    p.add_argument('--rounds', type=int, help='rounds (default: 3), or rounds to replay')
    p.add_argument('--no-warmup', action='store_true', help='skip the warm-up build')
    p.add_argument('--isolate', action='store_true', help='pin sequential builds, no aslr, raise priority (linux)')
    p.add_argument('--floor-ms', type=int, help=f'noise floor (default: {DEFAULTS["floor_ms"]})')
    p.add_argument('--floor-pct', type=float, help=f'relative noise floor (default: {DEFAULTS["floor_pct"]:g})')
    p.add_argument('--spread-factor', type=float, help=f'noise as range multiple (default: {DEFAULTS["spread_factor"]:g})')
    p.add_argument('--threshold-pct', type=float, help=f'one-round noise %% (default: {DEFAULTS["threshold_pct"]:g})')
    p.add_argument('--top', type=int, help=f'rows per table (default: {DEFAULTS["top"]})')
    p.add_argument('--out', type=Path, help='report file (default: stdout)')
    p.add_argument('--pr', type=int, metavar='NUMBER', help='pr to comment on')
    p.add_argument('--repo', metavar='OWNER/NAME', help='repo (default: $GITHUB_REPOSITORY)')
    p.add_argument('--marker', help=f'comment marker (default: {MARKER})')
    p.add_argument('--footer', metavar='TEXT', help='footer line')
    p.add_argument('--summary', type=Path, metavar='PATH', help='file to append the final report to')
    p.add_argument('--dry-run', action='store_true', help='print instead of publishing')
    p.add_argument('--json', type=Path, help='samples file')
    p.add_argument('--replay', type=Path, help='render a samples file')
    a = p.parse_args()

    saved = {}
    if a.replay:
        data = json.loads(a.replay.read_text())
        if data['version'] != VERSION:
            p.error(f'{a.replay} has version {data["version"]}, expected {VERSION}')
        if a.rounds is not None:
            data['done'] = min(data['done'], a.rounds)
        for k in ('builds', 'modules'):
            data[k] = [r for r in data[k] if r['round'] < data['done']]
        saved = data['settings']
    cfg = {k: v if (v := getattr(a, k)) is not None else saved.get(k, d) for k, d in DEFAULTS.items()}
    if a.replay:
        done, planned = data['done'], data['settings']['rounds']
        emit(a, data, cfg, 'start' if not done else 'final' if done >= planned else 'round')
        return
    if a.rounds is None:
        a.rounds = 3
    if a.rounds < 1:
        p.error('--rounds must be at least 1')
    a.prover = a.prover or [prover('agda')]
    if len({q['name'] for q in a.prover}) < len(a.prover):
        p.error('each prover can only be given once')
    run(a, cfg)


if __name__ == '__main__':
    main()
