/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame
public import PalindromeGame.Bundles

/-!
# Palomar Solution Module for `PalindromeGame`

Re-exports the proved pure-kernel theorems of `PalindromeGame` and delegates the
seven derived differing-end, deletion-position, and headline bundle wrappers to
`PalindromeGame.Bundles`, matching all 62 compared theorems in `Challenge.lean`
with zero `sorry`, zero `native_decide`, and only Lean's three standard axioms.
-/

@[expose] public section

namespace PalindromeGame

open scoped BigOperators

theorem endDiffLosingCount_table_odd_le_15 :
    endDiffLosingCount 7 = 4 ∧
    endDiffLosingCount 9 = 16 ∧
    endDiffLosingCount 11 = 36 ∧
    endDiffLosingCount 13 = 88 ∧
    endDiffLosingCount 15 = 196 :=
  PalindromeGame.Bundles.endDiffLosingCount_table_odd_le_15

theorem w0000011_positions_one_to_five :
    ∀ i < 5, w0000011.eraseIdx i = w000011 :=
  PalindromeGame.Bundles.w0000011_positions_one_to_five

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
  PalindromeGame.Bundles.paper_thm1_halfWeight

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
  PalindromeGame.Bundles.paper_thm2_strip

theorem paper_thm3_shell :
    (∀ {w : List Bool}, w.length = 7 →
      (IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011)) ∧
    losingCount 7 = 4 ∧
    (∀ (X c : List Bool),
      (c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) →
      IsLosing (X ++ c ++ X.reverse)) ∧
    (∀ {k : ℕ}, 3 ≤ k → 2 ^ (k - 1) ≤ losingCount (2 * k + 1)) :=
  PalindromeGame.Bundles.paper_thm3_shell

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
  PalindromeGame.Bundles.paper_prop4_evenCompanion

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
  PalindromeGame.Bundles.paper_prop5_censusAndExamples

end PalindromeGame
