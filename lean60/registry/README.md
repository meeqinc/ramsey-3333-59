Records for the registry [Leaps in Bounds](https://leapsinbounds.org).

* `build-log.tsv`: the build of all 927 files from the archive in an empty directory, 1 January 2027, with Lean 4.37.1 on macOS (Apple M6). The second column is the exit code, the third the time in seconds.
* `output.txt`: what Lean printed for the final file, for `Registry60.lean` and for `Check60.lean`.
* `Check60.lean`: checks both theorems of `Registry60.lean` against the statement files of the registry, `formal/LeapsInBounds/Statements/MulticolorRamsey.lean` and `Schur.lean`, unmodified, at its commit `c6888c544018c9061efed77ae5ec2edd44f73fce`. These two files and `Check60.lean` need Mathlib (v4.37.1 was used).
* `leanchecker-log.tsv`: `leanchecker` (bundled with Lean 4.37.1) run on each of the 927 modules and on `Registry60`, one module at a time, 1 January 2027, same machine. All 928 exit codes are 0. The third column is the time in seconds.
