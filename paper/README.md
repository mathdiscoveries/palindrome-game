# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for the palindrome deletion game (Draft 5). | Sections 1, 2, 3, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the verification-architecture schematic (Figure 1). | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate the page-1 hero banner at 1:1 print scale (6.50 x 1.60 in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_move_tree.py` | Generate the 300 DPI move-and-reply figure for the losing core 0010001 (Figure 2). | not named in the text | 1 s |
| `paper/figures/make_profiles_and_tightness.py` | Generate Figure 3: mirror-pair arcs, boundary share and one-move near-misses. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-30-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `48bd81aaea9fb82eb35721fa50a5adcef4ec3906daf7ea7be66ac965cc0bcf60`; of this copy: `d2bcf8479a8ac7f8029ea83b200d710a83aaa1b2137932d9d91611375cf004bf`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
