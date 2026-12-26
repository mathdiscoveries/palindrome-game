# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for the palindrome deletion game (Draft 4). | Sections 1, 2, 3, 4, 7 | 2 s |
| `paper/figures/make_discovery_architecture.py` | Generate the verification-architecture schematic (Figure 1). | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate the page-1 hero banner at 1:1 print scale (6.50 x 1.60 in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_move_tree.py` | Generate the 300 DPI move-and-reply figure for the losing core 0010001 (Figure 2). | not named in the text | 1 s |
| `paper/figures/make_profiles_and_tightness.py` | Generate Figure 3: mirror-pair arcs, boundary share and one-move near-misses. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-17-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fdaced6010f4bc5af67071a495e01fbdd9117932dd4ef868eb4fb1ea2776f076`; of this copy: `0b4e8f70d0067a1dd10ae9f7caaa443cf16fede2f18b164736b6d0831b31a147`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
