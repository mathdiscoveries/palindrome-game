/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame

import Mathlib.Tactic

/-!
# Headline Theorem Bundles and Supporting Clauses for `PalindromeGame`

Pure-kernel, 100% additive library wrappers exposing the differing-end odd census
table (`endDiffLosingCount_table_odd_le_15`), the five-position deletion check
(`w0000011_positions_one_to_five`), and the five headline theorem bundles
(`paper_thm1_halfWeight` through `paper_prop5_censusAndExamples`) directly from
`PalindromeGame` with zero `sorry`, zero `native_decide`, and only Lean's three
standard axioms.
-/

@[expose] public section

namespace PalindromeGame.Bundles

open scoped BigOperators

private theorem minimal_counterexample_endDiff_aux {k : ℕ} {w : List Bool}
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

theorem w0000011_positions_one_to_five :
    ∀ i < 5, w0000011.eraseIdx i = w000011 := by
  decide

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
   fun hw hl hv hm => minimal_counterexample_endDiff_aux hw hl hv hm⟩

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

end PalindromeGame.Bundles
