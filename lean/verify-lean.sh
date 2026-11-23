#!/bin/sh
set -eu

cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
# These files include several full Mathlib imports. Keep peak memory manageable.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
    printf '%s\n' 'Install elan to provide the pinned Lean and Lake toolchain.' >&2
    exit 1
fi

version=$(lake env lean --version)
case "$version" in
    "Lean (version ${ELAN_TOOLCHAIN##*:v},"*) printf '%s\n' "$version" ;;
    *) printf 'Unexpected Lean version: %s\n' "$version" >&2; exit 1 ;;
esac

# Lake 4.19 writes each package's rev before its name in the checked-in manifest.
pins=$(awk -F '"' '
    $2 == "rev" { revision = $4 }
    $2 == "name" && revision != "" { print $4, revision; revision = "" }
' lake-manifest.json)
if [ -z "$pins" ]; then
    printf '%s\n' 'The dependency manifest contains no Git revisions.' >&2
    exit 1
fi
while read -r name revision; do
    actual=$(git -C ".lake/packages/$name" rev-parse HEAD)
    if [ "$actual" != "$revision" ]; then
        printf '%s is at %s; expected %s.\n' "$name" "$actual" "$revision" >&2
        exit 1
    fi
    printf 'Verified %s at %s.\n' "$name" "$revision"
done <<PINNED_REVISIONS
$pins
PINNED_REVISIONS

if [ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
    lake exe cache get
fi

mkdir -p .lake
log=$(mktemp .lake/verify-lean.XXXXXX)
printf 'Running the Lake build. Compiler log: %s\n' "$log"
if ! lake --no-ansi --log-level=info build >"$log" 2>&1; then
    cat "$log"
    printf 'Build log: %s\n' "$log" >&2
    exit 1
fi
cat "$log"

modules=0
for source in ./*.lean; do
    module=${source#./}
    module=${module%.lean}
    if [ ! -s ".lake/build/lib/lean/$module.olean" ]; then
        printf '%s did not produce a Lean artifact.\n' "$module" >&2
        exit 1
    fi
    modules=$((modules + 1))
done

expected=$(awk '/^[[:space:]]*#print[[:space:]]+axioms[[:space:]]/ { count++ }
    END { print count + 0 }' ./*.lean)

# Lake replays stored compiler messages on incremental builds. Some axiom
# lists wrap over several lines, so collect through the closing bracket.
awk -v expected="$expected" '
    function check_report(message, axiom_list, count, names, i) {
        found++
        if (message ~ /does not depend on any axioms[[:space:]]*$/) return
        axiom_list = message
        sub(/^.*depends on axioms: \[/, "", axiom_list)
        sub(/\].*$/, "", axiom_list)
        gsub(/[[:space:]]/, "", axiom_list)
        count = split(axiom_list, names, ",")
        for (i = 1; i <= count; i++) {
            if (names[i] != "propext" && names[i] != "Classical.choice" &&
                names[i] != "Quot.sound") {
                print "Unexpected axiom: " names[i]
                failed = 1
            }
        }
    }
    /(^|[[:space:]\/])ATUF[A-Za-z0-9_]*\.lean:[[:digit:]]+:/ {
        if ($0 ~ /declaration uses .*sorry/) {
            print "Admitted proof: " $0
            failed = 1
        }
        if ($0 ~ /depends on axioms: \[/ || $0 ~ /does not depend on any axioms$/) {
            if ($0 ~ /depends on axioms: \[/ && $0 !~ /\]/) {
                wrapped = $0
                next
            }
            check_report($0)
        }
        next
    }
    wrapped != "" {
        wrapped = wrapped " " $0
        if ($0 ~ /\]/) {
            check_report(wrapped)
            wrapped = ""
        }
    }
    END {
        if (wrapped != "" || found != expected) {
            printf "Expected %d axiom reports; found %d.\n", expected, found
            failed = 1
        }
        if (failed) exit 1
        printf "Axiom reports checked: %d.\n", found
    }
' "$log"

printf 'Lean modules verified: %d.\nBuild log: %s\n' "$modules" "$log"
