# Structural Bounds and Mirror-Profile Evidence for the Palindrome Deletion Game

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 5 of 5 proved main results (100%)** and **all 5 of 5 abstract claims (100%)** with **zero external certificates** (`111` compared theorems in `Challenge.lean` / `Solution.lean`; `183/183` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 6 (the odd-length Mirror-Prefix Band Conjecture `|d_j(w)| <= 1`) remains explicitly open.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/palindrome-game
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Half-Weight Theorem & Density Corollaries (`halfWeight_odd_winning`, `halfWeight_even_losing`, `losing_odd_even_mismatches`, `losingCount_odd_add_pal_le`, `winningCount_even_le_three_choose`, `losingShare_odd_tendsto_zero`, `winningShare_even_tendsto_zero`, `paper_thm1_halfWeight`):** For every $k \ge 0$, every odd-length binary word with $d_k(w) \ne 0$ wins and every even-length word with $|d_k(w)| \ge 2$ loses; every losing odd word has $d_k(w) = 0$ and an even number of mismatched mirror pairs; $P(2k+1) + 2^{k+1} \le 2\binom{2k}{k}$ and $N(2k) \le 3\binom{2k}{k}$; and both density shares decay as $O(1/\sqrt{k})$ to $0$.
- **End-Stripping Invariance, Recurrence & Reduction (`isLosing_wrap`, `isLosing_shell`, `losingCount_recurrence`, `losingCount_odd_telescope`, `palindromeProfileConjecture_iff_endDiff`, `minimal_counterexample_endDiff`, `paper_thm2_strip`):** Wrapping $v \mapsto a v a$ and shells $X v X^R$ preserve palindrome/winning/losing status, yielding $P(L) = 2P(L - 2) + Q(L)$ ($L \ge 2$), the telescoping sum in $Q$, and reduction of Conjecture 6 to differing ends ($w_1 \ne w_L$).
- **Shell Lifting & Exponential Lower Bound (`length7_losing_iff`, `shell_core_losing`, `losingCount_odd_lower_bound`, `paper_thm3_shell`):** Exact classification of the four length-7 losing cores $\mathcal{C}_7 = \{0010001, 1000100, 1101110, 0111011\}$, losing invariance of $X c X^R$, and $P(2k + 1) \ge 2^{k-1}$ for all $k \ge 3$.
- **Even-Length Profile Companion (`even_companion_losing`, `even_companion_winning`, `even_companion_unconditional_le_16`, `paper_prop4_evenCompanion`):** Assuming Conjecture 6 at odd length $2k - 1$ ($k \ge 1$), every even-length word reaching $\pm 3$ or both $+2$ and $-2$ is losing — unconditional for all even lengths $2k \le 16$.
- **Pure-Kernel Exhaustion through Length 15, Census & Worked Positions (`conjecture_exhaustive_le_15`, `losingCount_table_le_15`, `endDiffLosingCount_table_odd_le_15`, `length4_losing_iff`, `paper_prop5_censusAndExamples`):** Verified GMP-bitmask DP solver, 4-state profile-band automaton, and SWAR popcount prove Conjecture 6 for all 43,690 odd binary words of length $L \le 15$, exact counts $P(1)\dots P(15)$ (65,534 words) and odd $Q(7), Q(9), Q(11), Q(13), Q(15)$, and all six worked positions with explicit reply witnesses and unique winning moves.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 6 (every odd-length losing word keeps $|d_j(w)| \le 1$ for all $0 \le j \le k$) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Alex Ravsky**, *"A new measure of asymmetry of binary words"* ([arXiv:1004.1279](https://arxiv.org/abs/1004.1279)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Antagonistic letter-deletion game in Remark 3 (p. 4) ending at a palindrome or antipalindrome with move-count payoff rather than impartial win/lose play.
