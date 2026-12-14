/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame
public import PalindromeGame.Bundles

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Definition Sanity Tests for `PalindromeGame`

Provides:
1. One hypothesis-satisfiability witness or binder-inhabitation check (`∃ ..., True`) matching
   the exact binder order of each of the 29 binder-bearing compared theorems in `Challenge.lean`
   (the remaining 33 compared theorems have zero leading binders).
2. Affirmative (`_pos`) and negative (`_neg`) tests covering all 28 exposed definitions in
   `Challenge.lean`.
-/

@[expose] public section

namespace PalindromeGame

/-! ### 1. Hypothesis-satisfiability witnesses and binder-inhabitation checks for all 29 binder-bearing compared theorems -/

theorem isWinningBool_eq_true_iff_nonvacuous :
    ∃ _w : List Bool, True :=
  ⟨[false, true], trivial⟩

theorem halfWeight_odd_winning_nonvacuous :
    ∃ w : List Bool, ∃ k : ℕ, ∃ _ : w.length = 2 * k + 1, ∃ _ : profileDiff w k ≠ 0, True :=
  ⟨[true, false, false], 1, rfl, by decide, trivial⟩

theorem halfWeight_even_losing_nonvacuous :
    ∃ w : List Bool, ∃ k : ℕ, ∃ _ : w.length = 2 * k, ∃ _ : 2 ≤ |profileDiff w k|, True :=
  ⟨w0011, 2, rfl, by decide, trivial⟩

theorem halfWeight_odd_losing_nonvacuous :
    ∃ w : List Bool, ∃ k : ℕ, ∃ _ : w.length = 2 * k + 1, ∃ _ : IsLosing w, True :=
  ⟨w0010001, 3, rfl, w0010001_losing, trivial⟩

theorem losing_odd_even_mismatches_nonvacuous :
    ∃ w : List Bool, ∃ k : ℕ, ∃ _ : w.length = 2 * k + 1, ∃ _ : IsLosing w, True :=
  ⟨w0010001, 3, rfl, w0010001_losing, trivial⟩

theorem losingCount_odd_add_pal_le_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨3, trivial⟩

theorem winningCount_even_le_three_choose_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨2, trivial⟩

theorem losingShare_odd_le_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨3, trivial⟩

theorem winningShare_even_le_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨2, trivial⟩

theorem profileDiff_wrap_nonvacuous :
    ∃ _a : Bool, ∃ _w : List Bool, ∃ _j : ℕ, True :=
  ⟨false, w0011, 2, trivial⟩

theorem isPalindrome_wrap_nonvacuous :
    ∃ _a : Bool, ∃ _w : List Bool, True :=
  ⟨false, [true], trivial⟩

theorem isWinning_wrap_nonvacuous :
    ∃ _a : Bool, ∃ _w : List Bool, True :=
  ⟨false, [false, true], trivial⟩

theorem isLosing_wrap_nonvacuous :
    ∃ _a : Bool, ∃ _w : List Bool, True :=
  ⟨false, w0011, trivial⟩

theorem isPalindrome_shell_nonvacuous :
    ∃ _X : List Bool, ∃ _w : List Bool, True :=
  ⟨[false, true], [true], trivial⟩

theorem isWinning_shell_nonvacuous :
    ∃ _X : List Bool, ∃ _w : List Bool, True :=
  ⟨[false], [false, true], trivial⟩

theorem isLosing_shell_nonvacuous :
    ∃ _X : List Bool, ∃ _w : List Bool, True :=
  ⟨[false], w0011, trivial⟩

theorem losingCount_recurrence_nonvacuous :
    ∃ L : ℕ, ∃ _ : 2 ≤ L, True :=
  ⟨4, by omega, trivial⟩

theorem losingCount_odd_telescope_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨3, trivial⟩

theorem length7_losing_iff_nonvacuous :
    ∃ w : List Bool, ∃ _ : w.length = 7, True :=
  ⟨w0010001, rfl, trivial⟩

theorem shell_core_losing_nonvacuous :
    ∃ _X : List Bool, ∃ c : List Bool,
      ∃ _ : c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011, True :=
  ⟨[false], w0010001, Or.inl rfl, trivial⟩

theorem losingCount_odd_lower_bound_nonvacuous :
    ∃ k : ℕ, ∃ _ : 3 ≤ k, True :=
  ⟨3, le_refl 3, trivial⟩

theorem even_companion_losing_nonvacuous :
    ∃ k : ℕ, ∃ _ : 1 ≤ k, ∃ _ : PalindromeProfileConjectureAt (k - 1),
      ∃ w : List Bool, ∃ _ : w.length = 2 * k,
        ∃ _ : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
          ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2)),
        True :=
  ⟨3, by omega, conjecture_exhaustive_le_15 2 (by omega),
    [false, false, false, true, true, true], rfl,
    Or.inl ⟨3, le_refl 3, by decide⟩, trivial⟩

theorem even_companion_winning_nonvacuous :
    ∃ k : ℕ, ∃ _ : 1 ≤ k, ∃ _ : PalindromeProfileConjectureAt (k - 1),
      ∃ w : List Bool, ∃ _ : w.length = 2 * k, ∃ _ : IsWinning w, True :=
  ⟨1, le_refl 1, conjecture_exhaustive_le_15 0 (by omega),
    [false, true], rfl, isWinning_of_length_two rfl (by decide), trivial⟩

theorem even_companion_unconditional_le_16_nonvacuous :
    ∃ k : ℕ, ∃ _ : 1 ≤ k, ∃ _ : k ≤ 8,
      ∃ w : List Bool, ∃ _ : w.length = 2 * k,
        ∃ _ : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
          ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2)),
        True :=
  ⟨3, by omega, by omega, [false, false, false, true, true, true], rfl,
    Or.inl ⟨3, le_refl 3, by decide⟩, trivial⟩

theorem conjecture_exhaustive_le_15_nonvacuous :
    ∃ (k : ℕ) (_ : k ≤ 7) (w : List Bool) (_ : w.length = 2 * k + 1)
      (_ : IsLosing w) (j : ℕ) (_ : j ≤ k), True :=
  ⟨3, by omega, w0010001, rfl, w0010001_losing, 0, by omega, trivial⟩

theorem length4_losing_iff_nonvacuous :
    ∃ w : List Bool, ∃ _ : w.length = 4, True :=
  ⟨w0011, rfl, trivial⟩

theorem w0010001_explicit_replies_nonvacuous :
    ∃ i : ℕ, ∃ _ : i < 7, True :=
  ⟨0, by omega, trivial⟩

theorem w0000011_no_immediate_palindrome_nonvacuous :
    ∃ u : List Bool, ∃ _ : DeletesTo w0000011 u, True :=
  ⟨w000011, w0000011_middle_move_losing.1, trivial⟩

theorem w0000011_positions_one_to_five_nonvacuous :
    ∃ i : ℕ, ∃ _ : i < 5, True :=
  ⟨0, by omega, trivial⟩

/-! ### 2. Positive and negative sanity tests for all 28 exposed definitions -/

theorem sanity_isPalindrome_pos : IsPalindrome [false, true, false] := rfl
theorem sanity_isPalindrome_neg : ¬ IsPalindrome [false, true] := by decide

theorem sanity_deletesTo_pos : DeletesTo [false, true, false] [false, false] :=
  ⟨1, by decide, rfl⟩
theorem sanity_deletesTo_neg : ¬ DeletesTo [false, true] [false, true] := by
  rintro ⟨i, hi, heq⟩
  have hlen := congrArg List.length heq
  rw [List.length_eraseIdx_of_lt hi] at hlen
  simp at hlen

theorem sanity_isWinning_pos : IsWinning [false, true] :=
  isWinning_of_length_two rfl (by decide)
theorem sanity_isWinning_neg : ¬ IsWinning w0011 :=
  ((length4_losing_iff rfl).mpr (Or.inl rfl)).2

theorem sanity_isLosing_pos : IsLosing w0011 :=
  (length4_losing_iff rfl).mpr (Or.inl rfl)
theorem sanity_isLosing_neg : ¬ IsLosing [false, true] :=
  fun hl => hl.2 (isWinning_of_length_two rfl (by decide))

theorem sanity_isWinningBool_pos : isWinningBool [false, true] = true :=
  (isWinningBool_eq_true_iff [false, true]).mpr sanity_isWinning_pos
theorem sanity_isWinningBool_neg : isWinningBool w0011 ≠ true :=
  fun h => sanity_isWinning_neg ((isWinningBool_eq_true_iff w0011).mp h)

theorem sanity_countOnes_pos : countOnes w0011 = 2 := rfl
theorem sanity_countOnes_neg : countOnes [false, false, false] ≠ 1 := by decide

theorem sanity_profileDiff_pos : profileDiff w0011 2 = -2 := by decide
theorem sanity_profileDiff_neg : profileDiff w0011 2 ≠ 0 := by decide

theorem sanity_mirrorMismatches_pos : mirrorMismatches w0010001 = 2 := by decide
theorem sanity_mirrorMismatches_neg : mirrorMismatches [false, true, false] ≠ 1 := by decide

theorem sanity_losingCount_pos : losingCount 4 = 2 :=
  losingCount_table_le_15.2.2.2.1
theorem sanity_losingCount_neg : losingCount 5 ≠ 1 := by
  rw [losingCount_five]; decide

theorem sanity_winningCount_pos : winningCount 2 = 2 := by
  unfold winningCount
  rw [Finset.card_eq_two]
  refine ⟨fun i => decide (i.val = 1), fun i => decide (i.val = 0), ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hv : List.ofFn v = [v 0, v 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
    rw [hv]
    constructor
    · intro hw
      cases h0 : v 0 <;> cases h1 : v 1
      · exfalso
        rw [h0, h1] at hw
        exact not_isWinning_of_isPalindrome (rfl : IsPalindrome [false, false]) hw
      · left; funext i; fin_cases i <;> simp [h0, h1]
      · right; funext i; fin_cases i <;> simp [h0, h1]
      · exfalso
        rw [h0, h1] at hw
        exact not_isWinning_of_isPalindrome (rfl : IsPalindrome [true, true]) hw
    · rintro (rfl | rfl)
      · exact isWinning_of_length_two (by decide) (by decide)
      · exact isWinning_of_length_two (by decide) (by decide)
theorem sanity_winningCount_neg : winningCount 2 ≠ 0 := by
  rw [sanity_winningCount_pos]; decide

theorem sanity_endDiffLosingCount_pos : endDiffLosingCount 7 = 4 := by
  have h7 := losingCount_recurrence 7 (by omega)
  have ht := losingCount_table_le_15
  norm_num at h7
  omega
theorem sanity_endDiffLosingCount_neg : endDiffLosingCount 7 ≠ 0 := by
  have h := sanity_endDiffLosingCount_pos
  omega

theorem sanity_conjectureAt_pos : PalindromeProfileConjectureAt 3 :=
  conjecture_exhaustive_le_15 3 (by omega)
theorem sanity_conjectureAt_neg :
    ¬ (∀ k : ℕ, PalindromeProfileConjectureAt k → k = 0) := by
  intro h
  have h3 : (3 : ℕ) = 0 := h 3 (conjecture_exhaustive_le_15 3 (by omega))
  omega

theorem sanity_conjecture_pos :
    PalindromeProfileConjecture → PalindromeProfileConjectureAt 0 :=
  fun h => h 0
theorem sanity_conjecture_neg :
    PalindromeProfileConjecture →
      ¬ (∃ k w, w.length = 2 * k + 1 ∧ IsLosing w ∧ ∃ j ≤ k, 2 ≤ |profileDiff w j|) := by
  rintro hconj ⟨k, w, hw, hl, j, hj, hge⟩
  have hle := hconj k w hw hl j hj
  omega

theorem sanity_w0011_pos : w0011.length = 4 := rfl
theorem sanity_w0011_neg : w0011 ≠ w1100 := by decide

theorem sanity_w1100_pos : w1100.length = 4 := rfl
theorem sanity_w1100_neg : ¬ IsPalindrome w1100 := by decide

theorem sanity_w000011_pos : w000011.length = 6 := rfl
theorem sanity_w000011_neg : ¬ IsPalindrome w000011 := by decide

theorem sanity_w0010001_pos : w0010001.length = 7 := rfl
theorem sanity_w0010001_neg : w0010001 ≠ w1000100 := by decide

theorem sanity_w1000100_pos : w1000100.length = 7 := rfl
theorem sanity_w1000100_neg : w1000100 ≠ w1101110 := by decide

theorem sanity_w1101110_pos : w1101110.length = 7 := rfl
theorem sanity_w1101110_neg : w1101110 ≠ w0111011 := by decide

theorem sanity_w0111011_pos : w0111011.length = 7 := rfl
theorem sanity_w0111011_neg : w0111011 ≠ w0010001 := by decide

theorem sanity_w0000011_pos : w0000011.length = 7 := rfl
theorem sanity_w0000011_neg : w0000011 ≠ w0010001 := by decide

theorem sanity_w00110011_pos : w00110011.length = 8 := rfl
theorem sanity_w00110011_neg : ¬ IsPalindrome w00110011 := by decide

theorem sanity_w001100011_pos : w001100011.length = 9 := rfl
theorem sanity_w001100011_neg : ¬ IsPalindrome w001100011 := by decide

theorem sanity_w001010000011_pos : w001010000011.length = 12 := rfl
theorem sanity_w001010000011_neg : ¬ IsPalindrome w001010000011 := by decide

theorem sanity_w0010100100001_pos : w0010100100001.length = 13 := rfl
theorem sanity_w0010100100001_neg : w0010100100001 ≠ w0010010000011 := by decide

theorem sanity_w0010010000011_pos : w0010010000011.length = 13 := rfl
theorem sanity_w0010010000011_neg : ¬ IsPalindrome w0010010000011 := by decide

theorem sanity_w00010100000101_pos : w00010100000101.length = 14 := rfl
theorem sanity_w00010100000101_neg : ¬ IsPalindrome w00010100000101 := by decide

theorem sanity_w000100100000101_pos : w000100100000101.length = 15 := rfl
theorem sanity_w000100100000101_neg : ¬ IsPalindrome w000100100000101 := by decide

end PalindromeGame
