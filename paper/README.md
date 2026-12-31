# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib exact arithmetic verifier for moore-graph-57. | Sections 2, 6, 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v7 of the paper.
<!-- edition folder 2026-12-31-v9 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b97b0ad353b18a6ff5a9d0f794c2721a40d2ca0d3ec40bbea1221ebe51a9b5c1`; of this copy: `4d632b352de456575803da3895b7685902755d541f75a84fd2c8291d928eaa15`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `664186efe0b4b0be28e785adc932cedcbfc4adc1345f196c512db8f502956e0d`; of this copy: `0a95862e0c57a3ce59c5dad6b742824c09f858113d26e5af38e8d15bf07c66bb`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b240482153d67c39ef0d21e6fb5c3ce5f48dc2466a4ea0adab716fceeb032229`; of this copy: `4d632b352de456575803da3895b7685902755d541f75a84fd2c8291d928eaa15`.
