# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for Gioan-Sol-Subsol simplex fixity. | Sections 1, 4, 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 9: Exact equivalence-class census at n = 4 (21 classes) and n = 5 (5,097 classes) | The full claim relies on a certificate. Exact integer arithmetic in compute.py (1,304,832 cut matrices; outside Lean kernel; not used in Thms. 1-4 or Cor. 5). | `paper/compute.py` (Hermetic exact integer arithmetic verifier for C5 witnesses, the supporting n = 3, 4, 5 equivalence-class census, and n = 5 structural invariant strata (Proposition 9).) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-28-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `e1a46937e454e21fd592d11295a1f9b67090ae9e4d7dc148ce9c0d67c7902237`; of this copy: `7e044f60b1f2f8df4d35c764d874f0cde94ffa17a55aef7a1551230204d00d08`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
