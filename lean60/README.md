# R(3,3,3,3) ≤ 60, checked entirely by Lean

This directory holds only the last files of the proof, for reading. They cannot be checked without the rest. **The complete archive is in the [Zenodo record](https://doi.org/10.5281/zenodo.25857729)**: 1,169,145,706 bytes, SHA-256 `ec5e65f7a1ec0f73a2c9dc3d7465d38a66dbe90b72846b498c8c6044247ffa55`.

To check the proof, extract the archive into an empty directory and run there

    shasum -a 256 -c SHA256SUMS
    sh check.sh

Needed: `elan` with the Lean version in `lean-toolchain`. No Mathlib, no SAT solver and no compiled files. The script checks 927 files one at a time. Single files can need more than 8 GB of memory, and the whole check takes several hours. At the end Lean prints the statements and their axioms, which should be only `propext`, `Classical.choice` and `Quot.sound`.

* `Schur.upper60` (in `LaceFinal.lean`): every function from pairs in `Fin 60` to `Fin 4` has three increasing vertices whose three edges have the same colour.
* `Schur.schurFrom60`: a division of 1, ..., N into seven classes without a solution of x + y = z inside a class (x = y allowed) has N ≤ 12433.
* `Registry60.lean` states both bounds in the form used by the registry [Leaps in Bounds](https://leapsinbounds.org). It is not in the archive. Put it next to the other files and run `LEAN_PATH=checked lean Registry60.lean` after `check.sh`.
* `LaceShort.lean` and `LacePins.lean` contain the argument outlined in the paper.
