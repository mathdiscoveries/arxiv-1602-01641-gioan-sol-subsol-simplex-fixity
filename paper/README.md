# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for Gioan-Sol-Subsol simplex fixity. | Sections 1, 4, 7 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 9: Exact equivalence-class census at n = 4 (21 classes) and n = 5 (5,097 classes) | The full claim relies on a certificate. Exact integer arithmetic in compute.py (1,304,832 cut matrices; outside Lean kernel; not used in Thms. 1-4 or Cor. 5). | `paper/compute.py` (Hermetic exact integer arithmetic verifier for C5 witnesses, the supporting n = 3, 4, 5 equivalence-class census, and n = 5 structural invariant strata (Proposition 9).) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `768a5f53b9eca512992f0e03d0a96c7306633e18ba579276781c18557af9cb65`; of this copy: `a5cb8aec4ce0a3f203b7eac54be4f1543ebd5fdc2b04f318bdc7c46442d4933c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
