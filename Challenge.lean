/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Count
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic

/-!
# Palomar Challenge Specification for `PalindromeGame`

Statement-first specification of the impartial single-letter palindrome deletion
game on binary words (`List Bool`, with `false` = `0` and `true` = `1`), its
mirror-prefix profile `profileDiff`, exact outcome counts `losingCount`,
`winningCount`, and `endDiffLosingCount`, the open Mirror-Prefix Band Conjecture
`PalindromeProfileConjecture`, and all 62 compared theorems covering Theorems 1--3
and Propositions 4--5 of the companion preprint (the 47 atomic theorems, the 10
additional differing-end census and worked-example clauses, and the 5 headline theorem
bundles `paper_thm1_halfWeight` through `paper_prop5_censusAndExamples`, plus the
computable decidability equivalence `isWinningBool_eq_true_iff`).

Every definition reproduces `PalindromeGame.Defs` and
`PalindromeGame.ExamplesAndCensus` verbatim. Compared theorem bodies are `sorry`
placeholders here and are proved with zero `sorry`, zero `native_decide`, and only
the standard axioms in `Solution.lean` / `PalindromeGame`.
-/

@[expose] public section

namespace PalindromeGame

open scoped BigOperators

/-! ### Palindromes, single-letter deletions, and normal-play outcomes -/

/-- A binary word `w` is a **palindrome** when it equals its reversal. -/
def IsPalindrome (w : List Bool) : Prop :=
  w = w.reverse

instance instDecidablePredIsPalindrome : DecidablePred IsPalindrome :=
  fun w => inferInstanceAs (Decidable (w = w.reverse))

/-- `DeletesTo w w'` holds when `w'` is obtained from `w` by deleting a single letter. -/
def DeletesTo (w w' : List Bool) : Prop :=
  ∃ i < w.length, w' = w.eraseIdx i

/-- A binary word `w` is **winning** (an N-position) when it is not a palindrome and some
single-letter deletion leaves either a palindrome or a non-winning (losing) word. -/
def IsWinning (w : List Bool) : Prop :=
  ¬ IsPalindrome w ∧
    ∃ i : Fin w.length,
      IsPalindrome (w.eraseIdx i.val) ∨ ¬ IsWinning (w.eraseIdx i.val)
termination_by w.length
decreasing_by
  have := i.isLt
  simp [List.length_eraseIdx, this]
  omega

/-- A binary word `w` is **losing** (a P-position) when it is neither a palindrome nor winning. -/
def IsLosing (w : List Bool) : Prop :=
  ¬ IsPalindrome w ∧ ¬ IsWinning w

/-- Computable decision procedure for `IsWinning`, proved equivalent below. -/
def isWinningBool (w : List Bool) : Bool :=
  !(decide (IsPalindrome w)) &&
    (List.finRange w.length).any fun i =>
      decide (IsPalindrome (w.eraseIdx i.val)) || !(isWinningBool (w.eraseIdx i.val))
termination_by w.length
decreasing_by
  have := i.isLt
  simp [List.length_eraseIdx, this]
  omega

/-- Equivalence of the computable decision procedure `isWinningBool` and `IsWinning`. -/
theorem isWinningBool_eq_true_iff (w : List Bool) :
    isWinningBool w = true ↔ IsWinning w := by
  sorry

instance instDecidablePredIsWinning : DecidablePred IsWinning :=
  fun w => decidable_of_iff (isWinningBool w = true) (isWinningBool_eq_true_iff w)

instance instDecidablePredIsLosing : DecidablePred IsLosing :=
  fun w => inferInstanceAs (Decidable (¬ IsPalindrome w ∧ ¬ IsWinning w))

/-! ### Prefix-vs-suffix 1s profile, mirror mismatches, counts, and open conjecture -/

/-- Number of `1`s (`true`) in a binary word. -/
def countOnes (w : List Bool) : ℕ :=
  w.count true

/-- Exact prefix-vs-suffix 1s profile:
`profileDiff w j = (1s in leading j letters) - (1s in trailing j letters)`. -/
def profileDiff (w : List Bool) (j : ℕ) : ℤ :=
  (countOnes (w.take j) : ℤ) - (countOnes (w.drop (w.length - j)) : ℤ)

/-- Number of mismatched mirror pairs `(w_i, w_{L - 1 - i})` for `0 ≤ i < L / 2`. -/
def mirrorMismatches (w : List Bool) : ℕ :=
  ((Finset.range (w.length / 2)).filter fun i => w[i]? ≠ w[w.length - 1 - i]?).card

/-- Number of losing binary words of length `L`. -/
def losingCount (L : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin L → Bool => IsLosing (List.ofFn v)).card

/-- Number of winning binary words of length `L`. -/
def winningCount (L : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin L → Bool => IsWinning (List.ofFn v)).card

/-- Number of losing binary words of length `L` whose first and last letters differ. -/
def endDiffLosingCount (L : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin L → Bool =>
    IsLosing (List.ofFn v) ∧ (List.ofFn v).head? ≠ (List.ofFn v).getLast?).card

/-- The profile-band conjecture at a specific odd length `2k + 1`:
every losing binary word of length `2k + 1` keeps `|profileDiff w j| ≤ 1` for all `0 ≤ j ≤ k`. -/
def PalindromeProfileConjectureAt (k : ℕ) : Prop :=
  ∀ w : List Bool, w.length = 2 * k + 1 → IsLosing w →
    ∀ j ≤ k, |profileDiff w j| ≤ 1

/-- **The Mirror-Prefix Band Conjecture (open):**
every losing binary word of odd length `2k + 1` keeps `|profileDiff w j| ≤ 1` for all `j ≤ k`. -/
def PalindromeProfileConjecture : Prop :=
  ∀ k : ℕ, PalindromeProfileConjectureAt k

/-! ### Explicit binary words from Theorem 3 and Proposition 5 -/

/-- `0011` (length 4, losing). -/
def w0011 : List Bool := [false, false, true, true]

/-- `1100` (length 4, losing). -/
def w1100 : List Bool := [true, true, false, false]

/-- `000011` (length 6, losing). -/
def w000011 : List Bool := [false, false, false, false, true, true]

/-- `0010001` (length 7, losing core #1). -/
def w0010001 : List Bool := [false, false, true, false, false, false, true]

/-- `1000100` (length 7, losing core #2 = reversal of `0010001`). -/
def w1000100 : List Bool := [true, false, false, false, true, false, false]

/-- `1101110` (length 7, losing core #3 = complement of `0010001`). -/
def w1101110 : List Bool := [true, true, false, true, true, true, false]

/-- `0111011` (length 7, losing core #4 = complement-reversal of `0010001`). -/
def w0111011 : List Bool := [false, true, true, true, false, true, true]

/-- `0000011` (length 7, winning via middle deletion to `000011`). -/
def w0000011 : List Bool := [false, false, false, false, false, true, true]

/-- `00110011` (length 8, losing). -/
def w00110011 : List Bool := [false, false, true, true, false, false, true, true]

/-- `001100011` (length 9, winning with `d_4 = 0`, `d_2 = -2`, unique winning move to `00110011`). -/
def w001100011 : List Bool :=
  [false, false, true, true, false, false, false, true, true]

/-- `001010000011` (length 12, losing). -/
def w001010000011 : List Bool :=
  [false, false, true, false, true, false, false, false, false, false, true, true]

/-- `0010100100001` (length 13, losing boundary word touching `-1` and `+1`). -/
def w0010100100001 : List Bool :=
  [false, false, true, false, true, false, false, true, false, false, false, false, true]

/-- `0010010000011` (length 13, winning with `d_6 = 0`, `d_2 = -2`, unique winning move to `001010000011`). -/
def w0010010000011 : List Bool :=
  [false, false, true, false, false, true, false, false, false, false, false, true, true]

/-- `00010100000101` (length 14, losing). -/
def w00010100000101 : List Bool :=
  [false, false, false, true, false, true, false, false, false, false, false, true, false, true]

/-- `000100100000101` (length 15, winning with `d_7 = 0`, `d_3 = -2`, unique winning move to `00010100000101`). -/
def w000100100000101 : List Bool :=
  [false, false, false, true, false, false, true, false, false, false, false, false, true, false,
    true]

/-! ### Theorem 1: Half-Weight Theorem and Density Corollaries -/

theorem halfWeight_odd_winning {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hd : profileDiff w k ≠ 0) :
    IsWinning w := by
  sorry

theorem halfWeight_even_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k) (hd : 2 ≤ |profileDiff w k|) :
    IsLosing w := by
  sorry

theorem halfWeight_odd_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    profileDiff w k = 0 := by
  sorry

theorem losing_odd_even_mismatches {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    Even (mirrorMismatches w) := by
  sorry

theorem losingCount_odd_add_pal_le (k : ℕ) :
    losingCount (2 * k + 1) + 2 ^ (k + 1) ≤ 2 * Nat.choose (2 * k) k := by
  sorry

theorem winningCount_even_le_three_choose (k : ℕ) :
    winningCount (2 * k) ≤ 3 * Nat.choose (2 * k) k := by
  sorry

theorem losingShare_odd_le (k : ℕ) :
    (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) := by
  sorry

theorem winningShare_even_le (k : ℕ) :
    (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 3 / Real.sqrt (2 * k + 1 : ℝ) := by
  sorry

theorem losingShare_odd_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1))
      Filter.atTop (nhds 0) := by
  sorry

theorem winningShare_even_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k))
      Filter.atTop (nhds 0) := by
  sorry

/-! ### Theorem 2: End-Stripping Invariance, Recurrence, and Conjecture Reduction -/

theorem profileDiff_wrap (a : Bool) (w : List Bool) (j : ℕ) :
    profileDiff (a :: w ++ [a]) (j + 1) = profileDiff w j := by
  sorry

theorem isPalindrome_wrap (a : Bool) (w : List Bool) :
    IsPalindrome ([a] ++ w ++ [a]) ↔ IsPalindrome w := by
  sorry

theorem isWinning_wrap (a : Bool) (w : List Bool) :
    IsWinning ([a] ++ w ++ [a]) ↔ IsWinning w := by
  sorry

theorem isLosing_wrap (a : Bool) (w : List Bool) :
    IsLosing ([a] ++ w ++ [a]) ↔ IsLosing w := by
  sorry

theorem isPalindrome_shell (X w : List Bool) :
    IsPalindrome (X ++ w ++ X.reverse) ↔ IsPalindrome w := by
  sorry

theorem isWinning_shell (X w : List Bool) :
    IsWinning (X ++ w ++ X.reverse) ↔ IsWinning w := by
  sorry

theorem isLosing_shell (X w : List Bool) :
    IsLosing (X ++ w ++ X.reverse) ↔ IsLosing w := by
  sorry

theorem losingCount_recurrence (L : ℕ) (hL : 2 ≤ L) :
    losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L := by
  sorry

theorem losingCount_odd_telescope (k : ℕ) :
    losingCount (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1), 2 ^ (k - j) * endDiffLosingCount (2 * j + 1) := by
  sorry

theorem palindromeProfileConjecture_iff_endDiff :
    PalindromeProfileConjecture ↔
      ∀ k : ℕ, ∀ w : List Bool, w.length = 2 * k + 1 →
        w.head? ≠ w.getLast? → IsLosing w →
        ∀ j ≤ k, |profileDiff w j| ≤ 1 := by
  sorry

/-! ### Theorem 3: Shell Lifting and Exponential Lower Bound -/

theorem length7_losing_iff {w : List Bool} (hw : w.length = 7) :
    IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011 := by
  sorry

theorem losingCount_seven : losingCount 7 = 4 := by
  sorry

theorem shell_core_losing (X c : List Bool)
    (hc : c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) :
    IsLosing (X ++ c ++ X.reverse) := by
  sorry

theorem losingCount_odd_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) ≤ losingCount (2 * k + 1) := by
  sorry

/-! ### Proposition 4: Even-Length Profile Companion -/

theorem even_companion_losing {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w := by
  sorry

theorem even_companion_winning {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k) (hwin : IsWinning w) :
    (∀ j ≤ k, |profileDiff w j| ≤ 2) ∧
    ¬ ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2)) := by
  sorry

theorem even_companion_unconditional_le_16 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w := by
  sorry

/-! ### Proposition 5: Pure-Kernel Exhaustive Verification (`L ≤ 15`), Exact Census, and Worked Examples -/

theorem conjecture_exhaustive_le_15 : ∀ k ≤ 7, PalindromeProfileConjectureAt k := by
  sorry

theorem losingCount_table_le_15 :
    losingCount 1 = 0 ∧ losingCount 2 = 0 ∧ losingCount 3 = 0 ∧
    losingCount 4 = 2 ∧ losingCount 5 = 0 ∧ losingCount 6 = 22 ∧
    losingCount 7 = 4 ∧ losingCount 8 = 122 ∧ losingCount 9 = 24 ∧
    losingCount 10 = 606 ∧ losingCount 11 = 84 ∧ losingCount 12 = 2854 ∧
    losingCount 13 = 256 ∧ losingCount 14 = 12810 ∧ losingCount 15 = 708 := by
  sorry

theorem length4_losing_iff {w : List Bool} (hw : w.length = 4) :
    IsLosing w ↔ w = w0011 ∨ w = w1100 := by
  sorry

theorem w0010001_explicit_replies :
    (∀ i < 7, ∃ j < 6, IsPalindrome ((w0010001.eraseIdx i).eraseIdx j)) := by
  sorry

theorem w0000011_winning : IsWinning w0000011 := by
  sorry

theorem w0000011_no_immediate_palindrome :
    ∀ u, DeletesTo w0000011 u → ¬ IsPalindrome u := by
  sorry

theorem w0000011_middle_move_losing :
    DeletesTo w0000011 w000011 ∧ w0000011.eraseIdx 3 = w000011 ∧ IsLosing w000011 := by
  sorry

theorem w000011_reply_tree :
    (∀ i < 4, (w000011.eraseIdx i).eraseIdx 0 = w0011) ∧
    IsLosing w0011 ∧
    (∀ i, 4 ≤ i → i < 6 → IsPalindrome ((w000011.eraseIdx i).eraseIdx 4)) := by
  sorry

theorem w001100011_winning : IsWinning w001100011 := by
  sorry

theorem w00110011_losing : IsLosing w00110011 := by
  sorry

theorem w001100011_unique_winning_move :
    w001100011.eraseIdx 4 = w00110011 ∧
    w001100011.eraseIdx 5 = w00110011 ∧
    w001100011.eraseIdx 6 = w00110011 ∧
    ∀ u, DeletesTo w001100011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00110011) := by
  sorry

theorem w0010100100001_losing : IsLosing w0010100100001 := by
  sorry

theorem w0010100100001_mismatches : mirrorMismatches w0010100100001 = 4 := by
  sorry

theorem w0010010000011_winning : IsWinning w0010010000011 := by
  sorry

theorem w001010000011_losing : IsLosing w001010000011 := by
  sorry

theorem w0010010000011_unique_winning_move :
    w0010010000011.eraseIdx 3 = w001010000011 ∧
    w0010010000011.eraseIdx 4 = w001010000011 ∧
    ∀ u, DeletesTo w0010010000011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w001010000011) := by
  sorry

theorem w000100100000101_winning : IsWinning w000100100000101 := by
  sorry

theorem w00010100000101_losing : IsLosing w00010100000101 := by
  sorry

theorem w000100100000101_unique_winning_move :
    w000100100000101.eraseIdx 4 = w00010100000101 ∧
    w000100100000101.eraseIdx 5 = w00010100000101 ∧
    ∀ u, DeletesTo w000100100000101 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00010100000101) := by
  sorry

/-! ### Additional Differing-End Census and Worked-Position Clauses -/

theorem endDiffLosingCount_table_odd_le_15 :
    endDiffLosingCount 7 = 4 ∧
    endDiffLosingCount 9 = 16 ∧
    endDiffLosingCount 11 = 36 ∧
    endDiffLosingCount 13 = 88 ∧
    endDiffLosingCount 15 = 196 := by
  sorry

theorem w0010001_losing : IsLosing w0010001 := by
  sorry

theorem w0010001_profile :
    profileDiff w0010001 0 = 0 ∧ profileDiff w0010001 1 = -1 ∧
    profileDiff w0010001 2 = -1 ∧ profileDiff w0010001 3 = 0 := by
  sorry

theorem w0010001_mismatches : mirrorMismatches w0010001 = 2 := by
  sorry

theorem w0000011_profile :
    profileDiff w0000011 0 = 0 ∧ profileDiff w0000011 1 = -1 ∧
    profileDiff w0000011 2 = -2 ∧ profileDiff w0000011 3 = -2 := by
  sorry

theorem w0000011_positions_one_to_five :
    ∀ i < 5, w0000011.eraseIdx i = w000011 := by
  sorry

theorem w001100011_profile :
    profileDiff w001100011 0 = 0 ∧ profileDiff w001100011 1 = -1 ∧
    profileDiff w001100011 2 = -2 ∧ profileDiff w001100011 3 = -1 ∧
    profileDiff w001100011 4 = 0 := by
  sorry

theorem w0010100100001_profile :
    profileDiff w0010100100001 0 = 0 ∧ profileDiff w0010100100001 1 = -1 ∧
    profileDiff w0010100100001 2 = -1 ∧ profileDiff w0010100100001 3 = 0 ∧
    profileDiff w0010100100001 4 = 0 ∧ profileDiff w0010100100001 5 = 1 ∧
    profileDiff w0010100100001 6 = 0 := by
  sorry

theorem w0010010000011_profile :
    profileDiff w0010010000011 0 = 0 ∧ profileDiff w0010010000011 1 = -1 ∧
    profileDiff w0010010000011 2 = -2 ∧ profileDiff w0010010000011 3 = -1 ∧
    profileDiff w0010010000011 4 = -1 ∧ profileDiff w0010010000011 5 = -1 ∧
    profileDiff w0010010000011 6 = 0 := by
  sorry

theorem w000100100000101_profile :
    profileDiff w000100100000101 0 = 0 ∧ profileDiff w000100100000101 1 = -1 ∧
    profileDiff w000100100000101 2 = -1 ∧ profileDiff w000100100000101 3 = -2 ∧
    profileDiff w000100100000101 4 = -1 ∧ profileDiff w000100100000101 5 = -1 ∧
    profileDiff w000100100000101 6 = -1 ∧ profileDiff w000100100000101 7 = 0 := by
  sorry

/-! ### Headline Theorem Bundles (Theorems 1--3 and Propositions 4--5) -/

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
        Filter.atTop (nhds 0)) := by
  sorry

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
      (∀ m < k, PalindromeProfileConjectureAt m) → w.head? ≠ w.getLast?) := by
  sorry

theorem paper_thm3_shell :
    (∀ {w : List Bool}, w.length = 7 →
      (IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011)) ∧
    losingCount 7 = 4 ∧
    (∀ (X c : List Bool),
      (c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) →
      IsLosing (X ++ c ++ X.reverse)) ∧
    (∀ {k : ℕ}, 3 ≤ k → 2 ^ (k - 1) ≤ losingCount (2 * k + 1)) := by
  sorry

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
        IsLosing w) := by
  sorry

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
      ∀ u, DeletesTo w000100100000101 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00010100000101))) := by
  sorry

end PalindromeGame
