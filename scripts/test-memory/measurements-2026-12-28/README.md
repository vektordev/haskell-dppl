Raw data of docs-repo investigation slow-tier-main-binary-exceeds-7g-cap-again (not for merging).
`old` is 1cc728e5, `dev` 174a5414, `fix` 174a5414 plus the commit before this one; `without` leaves the
suspect test out. Taken with `../cgrun_v1.py` (cgroup v1). Gunzip a run's files before `curve.py DIR`
(memory by time) or `jumps.py DIR COLUMN STEP` (what ran when a column rose). Where the binary ran as `bin-dev`
under cgrun_v1.py (`whole-dev-without`), its memory is in the `other` column. `stack-7g/timeline.log` is the main binary's.
