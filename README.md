# Structural Bounds and Mirror-Profile Evidence for the Palindrome Deletion Game

- **Author / Maintainer:** Tyler B. Hughes

Lean 4 (`v4.35.0`) + Mathlib formalization of the impartial single-letter palindrome deletion game on binary words, proving all 5 of 5 proved main results of the companion preprint (exposed as 62 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`: the 5 headline theorem bundles `paper_thm1_halfWeight` through `paper_prop5_censusAndExamples`, all 56 supporting atomic clauses, and the computable decidability bridge `isWinningBool_eq_true_iff`).

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion page and archive: <https://mathdiscoveries.org/results/palindrome-game>

## Mathematical Setup and Modeling Conventions

- **Alphabet and indexing:** Binary words `w ∈ {0, 1}^L` are represented as `List Bool` with `false = 0` and `true = 1`. Single-letter deletion uses 0-based `w.eraseIdx i` for `0 ≤ i < w.length` (`DeletesTo w w'`), corresponding to 1-based position `i + 1` in paper prose.
- **Palindromes and game outcomes:** `IsPalindrome w` is `w = w.reverse`; in particular, the empty word `[]` and every length-1 word `[b]` are palindromes. `IsWinning w` is defined by well-founded recursion on `w.length`: `w` is not a palindrome and some deletion `w.eraseIdx i.val` is either a palindrome or not winning. `IsLosing w` is `¬ IsPalindrome w ∧ ¬ IsWinning w`. `isWinningBool w` is the matching Boolean decision procedure, proved equivalent in `isWinningBool_eq_true_iff` to supply the `DecidablePred` instances used for exact word counts.
- **Mirror-prefix profile and mismatch count:** `countOnes w` counts `true` entries (`w.count true`). `profileDiff w j` is `(countOnes (w.take j) : ℤ) - (countOnes (w.drop (w.length - j)) : ℤ)` (using truncating natural subtraction `w.length - j`, so `profileDiff w j` agrees with the exact prefix-minus-suffix excess of `1`s for `0 ≤ j ≤ w.length` and equals `0` for `j ≥ w.length`). `mirrorMismatches w` counts indices `i ∈ Finset.range (w.length / 2)` with `w[i]? ≠ w[w.length - 1 - i]?`.
- **Exact counts:** `losingCount L` (`P(L)`), `winningCount L` (`N(L)`), and `endDiffLosingCount L` (`Q(L)`) count functions `v : Fin L → Bool` whose word `List.ofFn v` is losing, winning, or losing with `(List.ofFn v).head? ≠ (List.ofFn v).getLast?`, respectively.
- **Open conjecture:** `PalindromeProfileConjectureAt k` states that every losing word of odd length `2k + 1` keeps `|profileDiff w j| ≤ 1` for all `j ≤ k`, and `PalindromeProfileConjecture` quantifies over all `k : ℕ`. This conjecture (Conjecture 6) remains open and is never assumed as an axiom.
- **Explicit worked words:** The 15 constants `w0011`, `w1100`, `w000011`, `w0010001`, `w1000100`, `w1101110`, `w0111011`, `w0000011`, `w00110011`, `w001100011`, `w001010000011`, `w0010100100001`, `w0010010000011`, `w00010100000101`, and `w000100100000101` encode the binary strings named in Theorem 3 and Proposition 5 as exact `List Bool` literals.

## Compared Theorems (62 Total; 5 of 5 Proved Main Results)

1. **Decidability bridge (1):** `isWinningBool_eq_true_iff`.
2. **Theorem 1 — Half-Weight Theorem and Density Corollaries (11):** `paper_thm1_halfWeight` together with `halfWeight_odd_winning`, `halfWeight_even_losing`, `halfWeight_odd_losing`, `losing_odd_even_mismatches`, `losingCount_odd_add_pal_le`, `winningCount_even_le_three_choose`, `losingShare_odd_le`, `winningShare_even_le`, `losingShare_odd_tendsto_zero`, `winningShare_even_tendsto_zero`.
3. **Theorem 2 — End-Stripping Invariance, Recurrence, and Conjecture Reduction (11):** `paper_thm2_strip` (which also carries the minimal-counterexample differing-end clause `minimal_counterexample_endDiff` as conjunct 6) together with `profileDiff_wrap`, `isPalindrome_wrap`, `isWinning_wrap`, `isLosing_wrap`, `isPalindrome_shell`, `isWinning_shell`, `isLosing_shell`, `losingCount_recurrence`, `losingCount_odd_telescope`, `palindromeProfileConjecture_iff_endDiff`.
4. **Theorem 3 — Shell Lifting and Exponential Lower Bound (5):** `paper_thm3_shell` together with `length7_losing_iff`, `losingCount_seven`, `shell_core_losing`, `losingCount_odd_lower_bound`.
5. **Proposition 4 — Even-Length Profile Companion (4):** `paper_prop4_evenCompanion` together with `even_companion_losing`, `even_companion_winning`, `even_companion_unconditional_le_16`.
6. **Proposition 5 — Pure-Kernel Exhaustive Verification (`L ≤ 15`), Exact Census, and Six Worked Positions (30):** `paper_prop5_censusAndExamples` together with `conjecture_exhaustive_le_15`, `losingCount_table_le_15`, `endDiffLosingCount_table_odd_le_15`, `length4_losing_iff`, `w0010001_losing`, `w0010001_profile`, `w0010001_mismatches`, `w0010001_explicit_replies`, `w0000011_winning`, `w0000011_profile`, `w0000011_no_immediate_palindrome`, `w0000011_positions_one_to_five`, `w0000011_middle_move_losing`, `w000011_reply_tree`, `w001100011_winning`, `w001100011_profile`, `w00110011_losing`, `w001100011_unique_winning_move`, `w0010100100001_losing`, `w0010100100001_profile`, `w0010100100001_mismatches`, `w0010010000011_winning`, `w0010010000011_profile`, `w001010000011_losing`, `w0010010000011_unique_winning_move`, `w000100100000101_winning`, `w000100100000101_profile`, `w00010100000101_losing`, `w000100100000101_unique_winning_move`.
   `w0010001_explicit_replies` and the matching clause of the bundle say that after each of the seven deletions from `0010001` some reply leaves a palindrome. They do not name the replies. The library lemma `w0010001_four_moves` in `PalindromeGame/ExamplesAndCensus.lean` proves a table of specific replies, and it is not one of the 62 compared theorems.

## Verification Scope and Axiom Discipline

- `Challenge.lean` contains the standalone definitions and 62 compared theorem statements with intentional `sorry` proof placeholders as required by the Palomar comparator format.
- `Solution.lean` and the audited `PalindromeGame` library contain **zero `sorry`**, **zero `native_decide`**, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `PalindromeGame/Verify.lean` (`PalindromeGame/axioms.out`) records `#print axioms` for 175 core library declarations, and `PalindromeGame/receipt.json` (`solution_audited_challenge_theorems`) records the Lean 4 kernel `#print axioms` results for all 7 `Solution.lean` wrapper theorems delegated to `PalindromeGame.Bundles`. Palomar's Comparator will check `Solution.lean` against `Challenge.lean` across all 62 compared theorems in the Palomar submission pipeline after submission.
- `PalindromeGame/PaperDraft2.lean`, `PalindromeGame/VerifyDraft2.lean`, `PalindromeGame/axioms-draft2.out`, and `PalindromeGame/axioms-draft4.out` are retained as historical companion-draft snapshots and are not imported by `Solution.lean`.
- Every binder-bearing compared theorem has a kernel-checked hypothesis-satisfiability witness in `PalindromeGame/Sanity.lean`, and all 28 exposed definitions carry positive and negative sanity tests.
- External Python and C sweeps beyond length 15 reported in the companion preprint stay outside this Lean 4 formalization.

## Building Locally

```bash
lake exe cache get
lake build PalindromeGame Challenge Solution
lake build PalindromeGame.Sanity PalindromeGame.Verify PalindromeGame.VerifyDraft2
lake env lean PalindromeGame/Verify.lean > axioms.out
lake comparator --inadvisably-no-sandbox --config comparator.json
```

The `lake env lean` line reprints the kernel axiom report for the 175
theorems queried in `PalindromeGame/Verify.lean`; compare it with the shipped
`PalindromeGame/axioms.out`. The last line replays
the Palomar Comparator check of `Challenge.lean` against `Solution.lean` for
the theorem names in `comparator.json` (it needs the Comparator tool on
`PATH`). The same check runs in `.github/workflows/palomar-preflight.yml`.

## Prior Work and Literature Scope

Logged searches across OEIS, Stack Exchange, arXiv, Zenodo, HAL, DataCite, problem catalogues, CORE, and Google Scholar did not find this single-letter palindrome deletion game or Conjecture 6 in the searches logged. Related references read in full are listed in `formalization.yaml`: Duchêne–Marsault–Parreau–Rigo (DMTCS 2020, `arXiv:1902.07011`, `doi:10.23638/DMTCS-22-4-5`), Gates–Kelvey (`arXiv:2011.08915`), Mizuno–Yoshinaka–Shinohara (`arXiv:2503.16781`), Kishore Rajesh (OEIS `A362368`, 2023 — a distinct game removing nonempty palindromic substrings), and Ravsky (JALC 2003, `arXiv:1004.1279`).
- **Y. Inoue and H. Inazu**, *"Word Subtraction Games"* (`https://arxiv.org/abs/2611.09157`, 2026) — a neighbouring result: games in which players remove a suffix belonging to a prescribed subtraction set from a word; not single-letter deletion with a palindrome target.

## License

Apache License 2.0 (see `LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

## Prior Work and Antecedents

- Anuran Maity, K. V. Krishna, "Mutually Abelian-Bordered Binary Words" ([arXiv:2509.20773](https://arxiv.org/abs/2509.20773)).
- Kai Liang, "A Finite Automaton Approach to Combinatorial Games" ([arXiv:2608.13273](https://arxiv.org/abs/2608.13273)).
