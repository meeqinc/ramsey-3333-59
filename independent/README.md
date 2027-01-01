# Independent check of the ten finite inputs

These programs were written separately from the main computation, by a different AI system. They share with it the division into ten statements and the solver CaDiCaL. They check the main programs and their output; they are not a second proof of the bound.

Names of inputs (`m15`, ..., `weighted`) are those of the paper. `U` and `T` are the two good three-colourings on 16 vertices, `U-` and `T-` the same without one vertex, and 0-650 are the 651 good three-colourings on 14 vertices with named colours (`tables/`).

| Input | Program | Instances | What was checked |
|---|---|---|---|
| m15, m16 | `rectangles/rect16.cpp` | 4 + 4 pairs | exhaustive search |
| one | `one/step1.cpp`, `one/step2.cpp` | 1,302 pairs | exhaustive search in three steps, see below |
| two | `two/csp13.cpp` | 664 pairs | exhaustive search; in 538 pairs up to seven exceptional rows are allowed, which is a weaker problem |
| weighted | `weighted/beta13.cpp` | 664 pairs (exchanging two colours reduces the 651 tables on 14 vertices to 332; with `U` and `T` this gives 664) | exhaustive search of a weaker problem, without using that some row has large weight |
| nm | `sat/e3_run.py` | 1,596 formulas | LRAT proofs checked by `sat/f1_lratcheck.cpp` |
| x | `sat/e3_run.py` | 4,322 formulas | as above |
| five | `sat/j5_full.py` | 6,558 formulas | as above |
| four | `sat/j5_full.py` | 16,680 formulas | as above |
| p | `p/p16_all.py` | 19,863 formulas for 115,129 placements | answers of the solver only, no proof check |

Pairs that differ by exchanging the two colours other than c and i are equivalent; 1,302 pairs then reduce to 664.

**one.** Step 1 leaves one row open and looks for the 15 others: 1,230 pairs have no solution. Step 2 adds conditions around each row, with at most seven exceptional rows, and removes 64 of the other 72. In step 3 the open row of the last eight pairs is filled in, with width 4 and with width 5; there is no solution.

The exhaustive searches leave no proof that can be checked afterwards. To check them, read the programs, run them again, or write others.

## Use

Needed: macOS or Linux, a C++17 compiler, Python 3, and CaDiCaL 3.1.1 (`cadical` on the path, or its location in the variable `CADICAL`).

    python3 -I verify_ledgers.py     # do the ledgers cover every instance? (seconds, no computation)
    sh build.sh                      # compile, and list the placements for p
    sh test.sh                       # one light instance per kind (minutes)
    sh run.sh four 74                # one instance; "sh run.sh" lists the forms
    LIMIT=36000 sh run.sh weighted T 165

To repeat an input completely, call `run.sh` for all its instances. Most take seconds to minutes, those of `weighted` from 11 seconds to 7.4 hours, and about 320 processor hours in total. Text proofs of single formulas can exceed 10 GB of temporary disk space.

## Ledgers

One line per run. Only `result 20` together with `proof PASS` counts for nm, x, five and four. Lines with a time limit (`result 0`) were followed by another run of the same instance.

| In the files | Meaning |
|---|---|
| 解なし, 不可, INFEAS | no solution |
| 解あり, FEAS | the weakened problem has a solution; the instance goes to the next step |
| 未決, TIMEOUT, result 0 | time limit reached, not counted |
| 節点, 行, 秒 | search nodes, candidate rows, seconds |

Comments in the source files are in Japanese. File paths were changed for publication, and names of internal notes were removed from comments; the algorithms are those that produced the ledgers. Some lines of `one/ledgers/step2.tsv` come from slightly earlier or later versions of the same program, so node counts can differ a little.
