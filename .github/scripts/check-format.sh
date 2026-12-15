#!/usr/bin/env bash
# warn on tex-fmt formatting errors, fail on anything else
set -euo pipefail

dir=$1
summary=${GITHUB_STEP_SUMMARY:-/dev/null}
log=$(mktemp)

if make -C "$dir" check-format >"$log" 2>&1; then
  cat "$log"
  exit 0
fi
cat "$log"

# fail unless every error is a formatting one
grep -q 'Incorrect formatting' "$log" || exit 1
! grep '^ERROR' "$log" | grep -qv 'Incorrect formatting' || exit 1

echo "### tex-fmt: \`$dir\` is not formatted, run \`make format\`" >>"$summary"

grep 'Incorrect formatting' "$log" | sed -E 's/^ERROR: tex-fmt ([^:]*):.*/\1/' | while read -r f; do
  path=$dir/$f
  diff=$( (cd "$dir" && tex-fmt --print "$f") | diff -u --label "a/$path" --label "b/$path" "$path" - || true)

  echo "::group::tex-fmt diff for $path"
  echo "$diff"
  echo "::endgroup::"

  # one annotation per hunk
  echo "$diff" | awk -v path="$path" '
    function flush() {
      if (start) {
        gsub(/%/, "%25", body); gsub(/\r/, "%0D", body); gsub(/\n/, "%0A", body)
        printf "::warning file=%s,line=%d,endLine=%d,title=tex-fmt::%s\n", path, start, end, body
      }
    }
    /^@@/ {
      flush()
      split($2, a, ","); start = substr(a[1], 2); len = (a[2] == "" ? 1 : a[2])
      if (start == 0) start = 1
      end = start + (len > 0 ? len - 1 : 0)
      body = $0
      next
    }
    start && /^[-+ ]/ { body = body "\n" $0 }
    END { flush() }
  '

  {
    echo "<details><summary><code>$path</code></summary>"
    echo
    echo '```diff'
    echo "$diff"
    echo '```'
    echo
    echo "</details>"
  } >>"$summary"
done
