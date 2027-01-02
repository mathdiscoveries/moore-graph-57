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

These files belong to the edition 2026-12-31-v8 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v10 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b97b0ad353b18a6ff5a9d0f794c2721a40d2ca0d3ec40bbea1221ebe51a9b5c1`; of this copy: `65c2cda424502882f43b6bd13b1ff84a5cf898d21fb13dfdc5fa940a219eae3d`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `664186efe0b4b0be28e785adc932cedcbfc4adc1345f196c512db8f502956e0d`; of this copy: `0a95862e0c57a3ce59c5dad6b742824c09f858113d26e5af38e8d15bf07c66bb`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `5e8a2befffe5e9dd90f22748c7ee3bcda5cee0782302d12d277855ba817df942`; of this copy: `65c2cda424502882f43b6bd13b1ff84a5cf898d21fb13dfdc5fa940a219eae3d`.
