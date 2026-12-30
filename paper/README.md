# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib exact arithmetic verifier for moore-graph-57. | Section 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-17-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `a468131512b0222b1a6122f7ee3cc4d594dbef7d51802d0260fdfb37a3473aeb`; of this copy: `4d632b352de456575803da3895b7685902755d541f75a84fd2c8291d928eaa15`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `0f874a1bb24aa81b3409cfbc419bfcc09664c68e28906e6f454d7ab1c8ea9cb8`; of this copy: `617e8478dfbf5968623e7bc80c64ce034d0c0831c45e80a92bd2c750d23816ba`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `99e8943d95cfac8fffc9634301aa51e5e2831f8783b5bb78e23a449f8c4d4bcb`; of this copy: `4d632b352de456575803da3895b7685902755d541f75a84fd2c8291d928eaa15`.
