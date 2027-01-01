# An upper bound of 59 for the Ramsey number R(3,3,3,3)

Programs, Lean files and records for the paper of the same title by Tomoaki Kobayakawa (MEEQ Inc.). Every colouring of the edges of the complete graph on 59 vertices with four colours contains a triangle with all edges of the same colour.

Archived version: https://doi.org/10.5281/zenodo.25857729

**Kind of proof.** The bound 59 is computer-assisted. Lean checks the reduction to ten finite statements. The ten statements themselves are established by computation, and are *not* checked by the Lean kernel. The weaker bound 60 is checked entirely by Lean. The work has not yet been reviewed by an independent mathematician.

| Directory | Contents |
|---|---|
| `paper/` | the paper |
| `main/` | the main computation: Lean files for the reduction, programs, inputs and records. Start with `main/README.en.md` |
| `independent/` | a second set of programs for the ten statements, written separately, with one ledger line per instance |
| `lean60/` | the final file and instructions for the proof of R(3,3,3,3) ≤ 60 in Lean. **The complete proof (927 Lean files, 3.4 GB, 1.2 GB compressed) is in the [Zenodo record](https://doi.org/10.5281/zenodo.25857729)**, because it is too large for this repository |
| `lean61/` | a complete and smaller Lean proof of R(3,3,3,3) ≤ 61, which can be checked from this repository alone |

**What to run**

1. *The reduction to the ten statements* (Lean, about 20 minutes): `main/README.en.md`, section 1.
2. *Samples and the lists of inputs* (about an hour): `main/README.en.md`, sections 2 and 3, and `independent/test.sh`.
3. *Everything* (several days on one desktop computer): `main/README.en.md`, section 4, and `independent/README.md`.

About 2 TB of proofs were produced and checked during the main computation. They are not included; the programs generate them again and check them one at a time. The five exhaustive searches leave no such proofs.

**Use of AI.** The work was carried out under the direction of the author, with AI systems (OpenAI Codex and Anthropic's Claude) doing most of the mathematical, programming and writing work. The two sets of programs were written by different systems. See the last section of the paper.

## Licence

Copyright 2027 Tomoaki Kobayakawa.

* Programs, scripts and Lean files: Apache License 2.0 (`LICENSE`).
* The paper, the explanatory texts, and the records and ledgers: Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).

CaDiCaL and Lean are not included; they have their own licences.
