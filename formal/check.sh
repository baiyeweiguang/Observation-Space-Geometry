#!/bin/sh
# A clean check is the default. Set OSG_LEAN_WORK to keep intermediate objects.
set -eu
cd "$(dirname "$0")"
if [ -z "${OSG_LEAN_WORK:-}" ]; then
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
else
  d=$OSG_LEAN_WORK
  mkdir -p "$d"
fi
for target in Audit StereoAudit PathAudit FullAudit OSGFAudit; do
  python3 rebuild.py "$target" --jobs "${JOBS:-2}" --work "$d" >"$d/$target.out"
done
cmp "$d/History.txt" ../evidence/prior-axioms.txt
cmp "$d/Audit.out" ../evidence/core-axioms.txt
cmp "$d/StereoAudit.out" ../evidence/stereo-axioms.txt
cmp "$d/PathAudit.out" ../evidence/path-axioms.txt
cmp "$d/FullAudit.out" ../evidence/full-axioms.txt
cmp "$d/OSGFAudit.out" ../evidence/osgf-axioms.txt
python3 index.py
echo "All audit targets checked."
