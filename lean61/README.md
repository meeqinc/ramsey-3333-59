# R(3,3,3,3) ≤ 61, checked entirely by Lean

Needed: `elan` with the Lean version in `lean-toolchain`. No Mathlib and no other package. From this directory:

    lake build
    lake env lean Check61.lean

The build took about 40 minutes on a busy Mac mini. To limit memory use, set `LEAN_NUM_THREADS=1` or `2`. The second command prints the two statements and the axioms they depend on, which should be only `propext`, `Classical.choice` and `Quot.sound`.

* `Schur.upper61`: every function from pairs in `Fin 61` to `Fin 4` has three increasing vertices whose three edges have the same colour.
* `Schur.schurFrom61`: a division of 1, ..., N into seven classes without a solution of x + y = z inside a class (x = y allowed) has N ≤ 12642.

The long lists of integers encode resolution steps found with a SAT solver. The kernel checks every step, so the solver need not be trusted. The same proof as a single file of about 420 MB, `Upper61.lean`, is in the Zenodo record; it is too large for GitHub.
