/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame

import Mathlib.Tactic

/-!
# Headline Theorem Bundles for `palindrome-game` (`PalindromeGame.PaperDraft2`)

Pure-kernel, 100% additive headline theorem wrappers aligning Theorems 1--3 and
Propositions 4--5 one-to-one with the formal library (`PalindromeGame`), together with:

- `minimal_counterexample_endDiff`: explicit minimal-length counterexample formulation of
  Theorem 2(2) complementing `palindromeProfileConjecture_iff_endDiff`.
- `endDiffLosingCount_table_odd_le_15`: exact differing-end losing counts `Q(7)..Q(15)`
  (`4, 16, 36, 88, 196`) derived directly from `losingCount_recurrence` and
  `losingCount_table_le_15`.
- `w0000011_positions_one_to_five`: exact check that deleting any of positions 1--5 (0-based
  indices `0..4`) of `0000011` leaves the losing word `000011`.
-/

@[expose] public section

namespace PalindromeGame

open scoped BigOperators

/-- **Minimal Counterexample Reduction (Theorem 2(2)):** Any odd-length losing word violating
`|d_j(w)| ≤ 1` at minimal odd length `2k + 1` must have differing end letters (`w_1 ≠ w_L`). -/
theorem minimal_counterexample_endDiff {k : ℕ} {w : List Bool}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w)
    (hviol : ∃ j ≤ k, 2 ≤ |profileDiff w j|)
    (hmin : ∀ m < k, PalindromeProfileConjectureAt m) :
    w.head? ≠ w.getLast? := by
  intro heq
  cases k with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons b t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
      subst ht
      exact hl.1 (isPalindrome_singleton b)
  | succ m =>
    cases w with
    | nil => simp at hw
    | cons a rest =>
      have hrest_ne : rest ≠ [] := by
        intro h; subst h; simp at hw
      let v := rest.dropLast
      let b := rest.getLast hrest_ne
      have hrest_eq : rest = v ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
      have hw_eq : a :: rest = [a] ++ v ++ [b] := by
        rw [hrest_eq]; simp
      have hba : b = a := by
        have h1 : (a :: rest).head? = some a := rfl
        have h2 : (a :: rest).getLast? = some b := by
          rw [hw_eq, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        rw [h1, h2] at heq
        exact (Option.some.inj heq).symm
      rw [hba] at hw_eq
      rw [hw_eq] at hl hw hviol
      have hvlen : v.length = 2 * m + 1 := by simp at hw; omega
      have hvl : IsLosing v := (isLosing_wrap a v).mp hl
      rcases hviol with ⟨j, hj, hge⟩
      cases j with
      | zero =>
        rw [profileDiff_zero] at hge
        norm_num at hge
      | succ j' =>
        have hwrap : ([a] ++ v ++ [a]) = a :: v ++ [a] := by simp
        rw [hwrap, profileDiff_wrap] at hge
        have hle := hmin m (by omega) v hvlen hvl j' (by omega)
        omega

/-- Exact differing-end losing-word counts `Q(7)..Q(15) = 4, 16, 36, 88, 196`, derived directly
from `losingCount_recurrence` and `losingCount_table_le_15`. -/
theorem endDiffLosingCount_table_odd_le_15 :
    endDiffLosingCount 7 = 4 ∧
    endDiffLosingCount 9 = 16 ∧
    endDiffLosingCount 11 = 36 ∧
    endDiffLosingCount 13 = 88 ∧
    endDiffLosingCount 15 = 196 := by
  have ht := losingCount_table_le_15
  have h7 := losingCount_recurrence 7 (by omega)
  have h9 := losingCount_recurrence 9 (by omega)
  have h11 := losingCount_recurrence 11 (by omega)
  have h13 := losingCount_recurrence 13 (by omega)
  have h15 := losingCount_recurrence 15 (by omega)
  norm_num at h7 h9 h11 h13 h15
  omega

/-- Deleting any of the five `0`s (1-based positions 1--5, 0-based indices `0..4`) from `0000011`
leaves the losing word `000011`. -/
theorem w0000011_positions_one_to_five :
    ∀ i < 5, w0000011.eraseIdx i = w000011 := by
  decide

/-- **Theorem 1 (Half-Weight Theorem and Corollaries):**
1. (A) Every odd-length word of length `2k + 1` with `d_k(w) ≠ 0` is winning;
2. (B) Every even-length word of length `2k` with `|d_k(w)| ≥ 2` is losing;
3. Every losing odd-length word satisfies `d_k(w) = 0` and has an even number of mismatched
   mirror pairs;
4. Exact binomial upper bounds `P(2k + 1) + 2^(k + 1) ≤ 2 * C(2k, k)` and
   `N(2k) ≤ 3 * C(2k, k)` for all `k : ℕ`;
5. Explicit `O(1 / √k)` upper bounds and asymptotic vanishing of both the odd-length losing
   share `P(2k + 1) / 2^(2k + 1)` and the even-length winning share `N(2k) / 2^(2k)` to `0`. -/
theorem paper_thm1_halfWeight :
    (∀ {k : ℕ} {w : List Bool}, w.length = 2 * k + 1 → profileDiff w k ≠ 0 → IsWinning w) ∧
    (∀ {k : ℕ} {w : List Bool}, w.length = 2 * k → 2 ≤ |profileDiff w k| → IsLosing w) ∧
    (∀ {k : ℕ} {w : List Bool}, w.length = 2 * k + 1 → IsLosing w →
      profileDiff w k = 0 ∧ Even (mirrorMismatches w)) ∧
    (∀ k : ℕ, losingCount (2 * k + 1) + 2 ^ (k + 1) ≤ 2 * Nat.choose (2 * k) k ∧
      winningCount (2 * k) ≤ 3 * Nat.choose (2 * k) k) ∧
    (∀ k : ℕ,
      (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) ∧
      (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 3 / Real.sqrt (2 * k + 1 : ℝ)) ∧
    (Filter.Tendsto (fun k : ℕ => (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1))
        Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun k : ℕ => (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k))
        Filter.atTop (nhds 0)) :=
  ⟨fun hw hd => halfWeight_odd_winning hw hd,
   fun hw hd => halfWeight_even_losing hw hd,
   fun hw hl => ⟨halfWeight_odd_losing hw hl, losing_odd_even_mismatches hw hl⟩,
   fun k => ⟨losingCount_odd_add_pal_le k, winningCount_even_le_three_choose k⟩,
   fun k => ⟨losingShare_odd_le k, winningShare_even_le k⟩,
   ⟨losingShare_odd_tendsto_zero, winningShare_even_tendsto_zero⟩⟩

/-- **Theorem 2 (End-Stripping Invariance, Recurrence, and Conjecture Reduction):**
1. Wrapping `v ↦ a v a` (and iterated shell wrapping `v ↦ X v X^R`) preserves palindrome,
   winning, and losing status for every binary word `v`, letter `a`, and prefix `X`;
2. Exact recurrence `P(L) = 2 * P(L - 2) + Q(L)` for every `L ≥ 2`, with telescoping expansion
   `P(2k + 1) = ∑_{j=0}^k 2^(k - j) * Q(2j + 1)`;
3. Conjecture 6 holds for all odd-length losing words if and only if it holds for those with
   differing end letters (`w_1 ≠ w_L`), and any minimal-length counterexample must satisfy
   `w_1 ≠ w_L`. -/
theorem paper_thm2_strip :
    (∀ (a : Bool) (v : List Bool),
      (IsPalindrome ([a] ++ v ++ [a]) ↔ IsPalindrome v) ∧
      (IsWinning ([a] ++ v ++ [a]) ↔ IsWinning v) ∧
      (IsLosing ([a] ++ v ++ [a]) ↔ IsLosing v)) ∧
    (∀ (X v : List Bool),
      (IsPalindrome (X ++ v ++ X.reverse) ↔ IsPalindrome v) ∧
      (IsWinning (X ++ v ++ X.reverse) ↔ IsWinning v) ∧
      (IsLosing (X ++ v ++ X.reverse) ↔ IsLosing v)) ∧
    (∀ L : ℕ, 2 ≤ L → losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L) ∧
    (∀ k : ℕ, losingCount (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1), 2 ^ (k - j) * endDiffLosingCount (2 * j + 1)) ∧
    (PalindromeProfileConjecture ↔
      ∀ k : ℕ, ∀ w : List Bool, w.length = 2 * k + 1 →
        w.head? ≠ w.getLast? → IsLosing w → ∀ j ≤ k, |profileDiff w j| ≤ 1) ∧
    (∀ {k : ℕ} {w : List Bool}, w.length = 2 * k + 1 → IsLosing w →
      (∃ j ≤ k, 2 ≤ |profileDiff w j|) →
      (∀ m < k, PalindromeProfileConjectureAt m) → w.head? ≠ w.getLast?) :=
  ⟨fun a v => ⟨isPalindrome_wrap a v, isWinning_wrap a v, isLosing_wrap a v⟩,
   fun X v => ⟨isPalindrome_shell X v, isWinning_shell X v, isLosing_shell X v⟩,
   losingCount_recurrence,
   losingCount_odd_telescope,
   palindromeProfileConjecture_iff_endDiff,
   fun hw hl hv hm => minimal_counterexample_endDiff hw hl hv hm⟩

/-- **Theorem 3 (Shell Lifting and Exponential Lower Bound):**
1. Length 7 has exact losing set `C_7 = {0010001, 1000100, 1101110, 0111011}` (`P(7) = 4`);
2. For every `c ∈ C_7` and every binary word `X`, the shelled word `X c X^R` is losing;
3. `P(2k + 1) ≥ 2^(k - 1)` for every `k ≥ 3`. -/
theorem paper_thm3_shell :
    (∀ {w : List Bool}, w.length = 7 →
      (IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011)) ∧
    losingCount 7 = 4 ∧
    (∀ (X c : List Bool),
      (c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) →
      IsLosing (X ++ c ++ X.reverse)) ∧
    (∀ {k : ℕ}, 3 ≤ k → 2 ^ (k - 1) ≤ losingCount (2 * k + 1)) :=
  ⟨fun hw => length7_losing_iff hw,
   losingCount_seven,
   shell_core_losing,
   fun hk => losingCount_odd_lower_bound hk⟩

/-- **Proposition 4 (Even-Length Profile Companion — Conditional in General, Unconditional
through Length 16):**
1. For every `k ≥ 1`, if `PalindromeProfileConjectureAt (k - 1)` holds, then every word of even
   length `2k` whose profile reaches `±3` or reaches both `+2` and `-2` is losing (and
   equivalently every winning even word keeps `|d_j| ≤ 2` and never touches both `+2` and `-2`).
2. Combined with Proposition 5 (`L ≤ 15`), this holds unconditionally for every even length
   `2k ≤ 16` (`1 ≤ k ≤ 8`). -/
theorem paper_prop4_evenCompanion :
    (∀ {k : ℕ}, 1 ≤ k → PalindromeProfileConjectureAt (k - 1) →
      ∀ {w : List Bool}, w.length = 2 * k →
        ((∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
          ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) →
        IsLosing w) ∧
    (∀ {k : ℕ}, 1 ≤ k → PalindromeProfileConjectureAt (k - 1) →
      ∀ {w : List Bool}, w.length = 2 * k → IsWinning w →
        (∀ j ≤ k, |profileDiff w j| ≤ 2) ∧
        ¬ ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) ∧
    (∀ {k : ℕ}, 1 ≤ k → k ≤ 8 →
      ∀ {w : List Bool}, w.length = 2 * k →
        ((∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
          ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) →
        IsLosing w) :=
  ⟨fun {_} hk hc {_} hw hp => even_companion_losing hk hc hw hp,
   fun {_} hk hc {_} hw hwin => even_companion_winning hk hc hw hwin,
   fun {_} hk1 hk8 {_} hw hp => even_companion_unconditional_le_16 hk1 hk8 hw hp⟩

/-- **Proposition 5 (Pure-Kernel Exhaustive Verification through Length 15, Exact Census,
and Worked Examples):**
1. Conjecture 6 holds unconditionally for every odd length `2k + 1 ≤ 15` (all `43,690` odd
   binary words with `k ≤ 7`);
2. Exact losing counts `P(1)..P(15) = 0, 0, 0, 2, 0, 22, 4, 122, 24, 606, 84, 2854, 256, 12810,
   708` (across all `65,534` words of lengths `1 ≤ L ≤ 15`), exact differing-end odd counts
   `Q(7)..Q(15) = 4, 16, 36, 88, 196`, and the exact losing set at `L = 4` (`{0011, 1100}`).
   The exact losing set at `L = 7` (`C_7`) is not part of this bundle; the separately compared
   theorem `length7_losing_iff` proves it;
3. Six worked positions (`0010001`, `0000011`/`000011`, `001100011`/`00110011`,
   `0010100100001`, `0010010000011`/`001010000011`, and `000100100000101`/`00010100000101`)
   with their win/loss values and the exact profile of the first word in each, mismatch counts
   for `0010001` and `0010100100001`, a reply tree for `000011`, and unique winning moves for
   `001100011`, `0010010000011` and `000100100000101`. For `0010001` the bundle proves only that
   some reply leaves a palindrome after each of the seven deletions. It does not name the
   replies; the library lemma `w0010001_four_moves`, which is not a compared theorem, does. -/
theorem paper_prop5_censusAndExamples :
    (∀ k ≤ 7, PalindromeProfileConjectureAt k) ∧
    (losingCount 1 = 0 ∧ losingCount 2 = 0 ∧ losingCount 3 = 0 ∧
     losingCount 4 = 2 ∧ losingCount 5 = 0 ∧ losingCount 6 = 22 ∧
     losingCount 7 = 4 ∧ losingCount 8 = 122 ∧ losingCount 9 = 24 ∧
     losingCount 10 = 606 ∧ losingCount 11 = 84 ∧ losingCount 12 = 2854 ∧
     losingCount 13 = 256 ∧ losingCount 14 = 12810 ∧ losingCount 15 = 708) ∧
    (endDiffLosingCount 7 = 4 ∧ endDiffLosingCount 9 = 16 ∧
     endDiffLosingCount 11 = 36 ∧ endDiffLosingCount 13 = 88 ∧
     endDiffLosingCount 15 = 196) ∧
    (∀ {w : List Bool}, w.length = 4 → (IsLosing w ↔ w = w0011 ∨ w = w1100)) ∧
    (IsLosing w0010001 ∧
     (profileDiff w0010001 0 = 0 ∧ profileDiff w0010001 1 = -1 ∧
      profileDiff w0010001 2 = -1 ∧ profileDiff w0010001 3 = 0) ∧
     mirrorMismatches w0010001 = 2 ∧
     (∀ i < 7, ∃ j < 6, IsPalindrome ((w0010001.eraseIdx i).eraseIdx j))) ∧
    (IsWinning w0000011 ∧
     (profileDiff w0000011 0 = 0 ∧ profileDiff w0000011 1 = -1 ∧
      profileDiff w0000011 2 = -2 ∧ profileDiff w0000011 3 = -2) ∧
     (∀ u, DeletesTo w0000011 u → ¬ IsPalindrome u) ∧
     (∀ i < 5, w0000011.eraseIdx i = w000011) ∧
     IsLosing w000011 ∧
     ((∀ i < 4, (w000011.eraseIdx i).eraseIdx 0 = w0011) ∧
      IsLosing w0011 ∧
      (∀ i, 4 ≤ i → i < 6 → IsPalindrome ((w000011.eraseIdx i).eraseIdx 4)))) ∧
    (IsWinning w001100011 ∧
     (profileDiff w001100011 0 = 0 ∧ profileDiff w001100011 1 = -1 ∧
      profileDiff w001100011 2 = -2 ∧ profileDiff w001100011 3 = -1 ∧
      profileDiff w001100011 4 = 0) ∧
     IsLosing w00110011 ∧
     (w001100011.eraseIdx 4 = w00110011 ∧
      w001100011.eraseIdx 5 = w00110011 ∧
      w001100011.eraseIdx 6 = w00110011 ∧
      ∀ u, DeletesTo w001100011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00110011))) ∧
    (IsLosing w0010100100001 ∧
     (profileDiff w0010100100001 0 = 0 ∧ profileDiff w0010100100001 1 = -1 ∧
      profileDiff w0010100100001 2 = -1 ∧ profileDiff w0010100100001 3 = 0 ∧
      profileDiff w0010100100001 4 = 0 ∧ profileDiff w0010100100001 5 = 1 ∧
      profileDiff w0010100100001 6 = 0) ∧
     mirrorMismatches w0010100100001 = 4) ∧
    (IsWinning w0010010000011 ∧
     (profileDiff w0010010000011 0 = 0 ∧ profileDiff w0010010000011 1 = -1 ∧
      profileDiff w0010010000011 2 = -2 ∧ profileDiff w0010010000011 3 = -1 ∧
      profileDiff w0010010000011 4 = -1 ∧ profileDiff w0010010000011 5 = -1 ∧
      profileDiff w0010010000011 6 = 0) ∧
     IsLosing w001010000011 ∧
     (w0010010000011.eraseIdx 3 = w001010000011 ∧
      w0010010000011.eraseIdx 4 = w001010000011 ∧
      ∀ u, DeletesTo w0010010000011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w001010000011))) ∧
    (IsWinning w000100100000101 ∧
     (profileDiff w000100100000101 0 = 0 ∧ profileDiff w000100100000101 1 = -1 ∧
      profileDiff w000100100000101 2 = -1 ∧ profileDiff w000100100000101 3 = -2 ∧
      profileDiff w000100100000101 4 = -1 ∧ profileDiff w000100100000101 5 = -1 ∧
      profileDiff w000100100000101 6 = -1 ∧ profileDiff w000100100000101 7 = 0) ∧
     IsLosing w00010100000101 ∧
     (w000100100000101.eraseIdx 4 = w00010100000101 ∧
      w000100100000101.eraseIdx 5 = w00010100000101 ∧
      ∀ u, DeletesTo w000100100000101 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00010100000101))) :=
  ⟨conjecture_exhaustive_le_15,
   losingCount_table_le_15,
   endDiffLosingCount_table_odd_le_15,
   fun hw => length4_losing_iff hw,
   ⟨w0010001_losing, w0010001_profile, w0010001_mismatches, w0010001_explicit_replies⟩,
   ⟨w0000011_winning, w0000011_profile, w0000011_no_immediate_palindrome,
    w0000011_positions_one_to_five, w000011_losing, w000011_reply_tree⟩,
   ⟨w001100011_winning, w001100011_profile, w00110011_losing, w001100011_unique_winning_move⟩,
   ⟨w0010100100001_losing, w0010100100001_profile, w0010100100001_mismatches⟩,
   ⟨w0010010000011_winning, w0010010000011_profile, w001010000011_losing,
    w0010010000011_unique_winning_move⟩,
   ⟨w000100100000101_winning, w000100100000101_profile, w00010100000101_losing,
    w000100100000101_unique_winning_move⟩⟩

end PalindromeGame
