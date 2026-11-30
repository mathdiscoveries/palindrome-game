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
public import PalindromeGame.PaperDraft2

import Mathlib.Tactic

/-!
# Palomar Solution: The Palindrome Deletion Game (111 Compared Theorems)

Zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4.35 + Mathlib proofs of all 111
compared theorems in `Challenge.lean`, bridging the fuel-recursive specification
`PalindromeGameChallenge` to the full `PalindromeGame` library (`Defs`, `HalfWeight`,
`StripAndShell`, `EvenCompanion`, `BitmaskEngine`, `ExamplesAndCensus`, and `PaperDraft2`).
-/

@[expose] public section

namespace PalindromeGameChallenge

open scoped BigOperators

/-! ### Core definitions (syntactically identical to `Challenge.lean`) -/

def IsPalindrome (w : List Bool) : Prop :=
  w = w.reverse

def DeletesTo (w w' : List Bool) : Prop :=
  ∃ i < w.length, w' = w.eraseIdx i

def IsWinningAux : ℕ → List Bool → Prop
  | 0, _ => False
  | fuel + 1, w =>
    ¬ IsPalindrome w ∧
      ∃ i : Fin w.length,
        IsPalindrome (w.eraseIdx i.val) ∨ ¬ IsWinningAux fuel (w.eraseIdx i.val)

def IsWinning (w : List Bool) : Prop :=
  IsWinningAux w.length w

def IsLosing (w : List Bool) : Prop :=
  ¬ IsPalindrome w ∧ ¬ IsWinning w

def countOnes (w : List Bool) : ℕ :=
  w.count true

def countZeros (w : List Bool) : ℕ :=
  w.count false

def bitVal (b : Bool) : ℤ :=
  if b then 1 else 0

def profileDiff (w : List Bool) (j : ℕ) : ℤ :=
  (countOnes (w.take j) : ℤ) - (countOnes (w.drop (w.length - j)) : ℤ)

def mirrorMismatches (w : List Bool) : ℕ :=
  ((Finset.range (w.length / 2)).filter fun i => w[i]? ≠ w[w.length - 1 - i]?).card

def complement (w : List Bool) : List Bool :=
  w.map (! ·)

def runCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + runCount (b :: t)

noncomputable def losingCount (L : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter fun v : Fin L → Bool => IsLosing (List.ofFn v)).card

noncomputable def winningCount (L : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter fun v : Fin L → Bool => IsWinning (List.ofFn v)).card

noncomputable def endDiffLosingCount (L : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter fun v : Fin L → Bool =>
    IsLosing (List.ofFn v) ∧ (List.ofFn v).head? ≠ (List.ofFn v).getLast?).card

def PalindromeProfileConjectureAt (k : ℕ) : Prop :=
  ∀ w : List Bool, w.length = 2 * k + 1 → IsLosing w →
    ∀ j ≤ k, |profileDiff w j| ≤ 1

def PalindromeProfileConjecture : Prop :=
  ∀ k : ℕ, PalindromeProfileConjectureAt k

/-! ### Explicit worked binary words (syntactically identical to `Challenge.lean`) -/

def w0011 : List Bool := [false, false, true, true]
def w1100 : List Bool := [true, true, false, false]
def w000011 : List Bool := [false, false, false, false, true, true]
def w0010001 : List Bool := [false, false, true, false, false, false, true]
def w1000100 : List Bool := [true, false, false, false, true, false, false]
def w1101110 : List Bool := [true, true, false, true, true, true, false]
def w0111011 : List Bool := [false, true, true, true, false, true, true]
def w0000011 : List Bool := [false, false, false, false, false, true, true]
def w00110011 : List Bool := [false, false, true, true, false, false, true, true]
def w001100011 : List Bool := [false, false, true, true, false, false, false, true, true]
def w001010000011 : List Bool :=
  [false, false, true, false, true, false, false, false, false, false, true, true]
def w0010100100001 : List Bool :=
  [false, false, true, false, true, false, false, true, false, false, false, false, true]
def w0010010000011 : List Bool :=
  [false, false, true, false, false, true, false, false, false, false, false, true, true]
def w00010100000101 : List Bool :=
  [false, false, false, true, false, true, false, false, false, false, false, true, false, true]
def w000100100000101 : List Bool :=
  [false, false, false, true, false, false, true, false, false, false, false, false, true, false,
    true]

/-! ### Private bridge lemmas to `PalindromeGame` -/

private theorem isPalindrome_eq_core (w : List Bool) :
    IsPalindrome w ↔ PalindromeGame.IsPalindrome w := Iff.rfl

private theorem deletesTo_eq_core (w w' : List Bool) :
    DeletesTo w w' ↔ PalindromeGame.DeletesTo w w' := Iff.rfl

private theorem isWinningAux_iff_core : ∀ (fuel : ℕ) (w : List Bool),
    w.length ≤ fuel → (IsWinningAux fuel w ↔ PalindromeGame.IsWinning w)
  | 0, w, hlen => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    simp [IsWinningAux, PalindromeGame.not_isWinning_of_isPalindrome PalindromeGame.isPalindrome_nil]
  | fuel + 1, w, hlen => by
    rw [IsWinningAux, PalindromeGame.IsWinning]
    refine and_congr Iff.rfl (exists_congr fun i => or_congr Iff.rfl (not_congr ?_))
    have hlt : (w.eraseIdx i.val).length ≤ fuel := by
      rw [List.length_eraseIdx_of_lt i.isLt]; omega
    exact isWinningAux_iff_core fuel (w.eraseIdx i.val) hlt

private theorem isWinning_iff_core (w : List Bool) :
    IsWinning w ↔ PalindromeGame.IsWinning w :=
  isWinningAux_iff_core w.length w (le_refl _)

private theorem isLosing_iff_core (w : List Bool) :
    IsLosing w ↔ PalindromeGame.IsLosing w := by
  unfold IsLosing PalindromeGame.IsLosing
  exact and_congr Iff.rfl (not_congr (isWinning_iff_core w))

private theorem runCount_eq_core : ∀ w : List Bool, runCount w = PalindromeGame.runCount w
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [runCount, PalindromeGame.runCount, runCount_eq_core (b :: t)]

private theorem losingCount_eq_core (L : ℕ) :
    losingCount L = PalindromeGame.losingCount L := by
  unfold losingCount PalindromeGame.losingCount
  congr 1
  ext v
  simp [isLosing_iff_core]

private theorem winningCount_eq_core (L : ℕ) :
    winningCount L = PalindromeGame.winningCount L := by
  unfold winningCount PalindromeGame.winningCount
  congr 1
  ext v
  simp [isWinning_iff_core]

private theorem endDiffLosingCount_eq_core (L : ℕ) :
    endDiffLosingCount L = PalindromeGame.endDiffLosingCount L := by
  unfold endDiffLosingCount PalindromeGame.endDiffLosingCount
  congr 1
  ext v
  simp [isLosing_iff_core]

private theorem conjectureAt_iff_core (k : ℕ) :
    PalindromeProfileConjectureAt k ↔ PalindromeGame.PalindromeProfileConjectureAt k := by
  unfold PalindromeProfileConjectureAt PalindromeGame.PalindromeProfileConjectureAt
  simp only [isLosing_iff_core]
  rfl

private theorem conjecture_iff_core :
    PalindromeProfileConjecture ↔ PalindromeGame.PalindromeProfileConjecture := by
  unfold PalindromeProfileConjecture PalindromeGame.PalindromeProfileConjecture
  exact forall_congr' conjectureAt_iff_core

/-! ### 1. Game laws, profile, symmetries, and subgame closures (30 theorems) -/

theorem deletesTo_length {w w' : List Bool} (h : DeletesTo w w') :
    w'.length + 1 = w.length :=
  PalindromeGame.DeletesTo.length h

theorem deletesTo_length_lt {w w' : List Bool} (h : DeletesTo w w') :
    w'.length < w.length :=
  PalindromeGame.DeletesTo.length_lt h

theorem deletesTo_iff_exists_split {w w' : List Bool} :
    DeletesTo w w' ↔ ∃ u b v, w = u ++ [b] ++ v ∧ w' = u ++ v :=
  PalindromeGame.deletesTo_iff_exists_split

theorem not_isWinning_of_isPalindrome {w : List Bool} (h : IsPalindrome w) :
    ¬ IsWinning w := by
  rw [isWinning_iff_core]
  exact PalindromeGame.not_isWinning_of_isPalindrome h

theorem not_isLosing_of_isPalindrome {w : List Bool} (h : IsPalindrome w) :
    ¬ IsLosing w := by
  rw [isLosing_iff_core]
  exact PalindromeGame.not_isLosing_of_isPalindrome h

theorem isPalindrome_or_isWinning_or_isLosing (w : List Bool) :
    IsPalindrome w ∨ IsWinning w ∨ IsLosing w := by
  simp only [isWinning_iff_core, isLosing_iff_core]
  exact PalindromeGame.isPalindrome_or_isWinning_or_isLosing w

theorem isWinning_iff {w : List Bool} :
    IsWinning w ↔
      ¬ IsPalindrome w ∧ ∃ w', DeletesTo w w' ∧ (IsPalindrome w' ∨ IsLosing w') := by
  simp only [isWinning_iff_core, isLosing_iff_core]
  exact PalindromeGame.isWinning_iff

theorem isWinning_of_move {w w' : List Bool} (hnp : ¬ IsPalindrome w)
    (hm : DeletesTo w w') (h : IsPalindrome w' ∨ IsLosing w') : IsWinning w := by
  rw [isWinning_iff_core]
  exact PalindromeGame.isWinning_of_move hnp hm (h.imp id (isLosing_iff_core w').mp)

theorem isLosing_iff {w : List Bool} :
    IsLosing w ↔ ¬ IsPalindrome w ∧ ∀ w', DeletesTo w w' → IsWinning w' := by
  simp only [isLosing_iff_core, isWinning_iff_core]
  exact PalindromeGame.isLosing_iff

theorem isLosing_move_winning {w w' : List Bool} (hl : IsLosing w) (hm : DeletesTo w w') :
    IsWinning w' := by
  rw [isWinning_iff_core]
  exact PalindromeGame.IsLosing.move_winning ((isLosing_iff_core w).mp hl) hm

theorem profileDiff_zero (w : List Bool) : profileDiff w 0 = 0 :=
  PalindromeGame.profileDiff_zero w

theorem profileDiff_succ {w : List Bool} {j : ℕ} (hj : j < w.length) :
    profileDiff w (j + 1) =
      profileDiff w j + bitVal (w.getD j false) - bitVal (w.getD (w.length - 1 - j) false) := by
  have hj2 : w.length - 1 - j < w.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj2, Option.getD_some]
  exact PalindromeGame.profileDiff_succ hj

theorem profileDiff_eq_sum {w : List Bool} {j : ℕ} (hj : j ≤ w.length) :
    profileDiff w j =
      ∑ i ∈ Finset.range j,
        (bitVal (w.getD i false) - bitVal (w.getD (w.length - 1 - i) false)) :=
  PalindromeGame.profileDiff_eq_sum hj

theorem abs_profileDiff_step {w : List Bool} {j : ℕ} (hj : j < w.length) :
    |profileDiff w (j + 1) - profileDiff w j| ≤ 1 :=
  PalindromeGame.abs_profileDiff_step hj

theorem profileDiff_of_isPalindrome {w : List Bool} (hp : IsPalindrome w) (j : ℕ) :
    profileDiff w j = 0 :=
  PalindromeGame.profileDiff_of_isPalindrome hp j

theorem isPalindrome_iff_mirrorMismatches_eq_zero (w : List Bool) :
    IsPalindrome w ↔ mirrorMismatches w = 0 :=
  PalindromeGame.isPalindrome_iff_mirrorMismatches_eq_zero w

theorem profileDiff_half_modEq_mirrorMismatches (w : List Bool) :
    (mirrorMismatches w : ℤ) ≡ profileDiff w (w.length / 2) [ZMOD 2] :=
  PalindromeGame.profileDiff_half_modEq_mirrorMismatches w

theorem isWinning_reverse (w : List Bool) : IsWinning w.reverse ↔ IsWinning w := by
  simp only [isWinning_iff_core]
  exact PalindromeGame.isWinning_reverse w

theorem isLosing_reverse (w : List Bool) : IsLosing w.reverse ↔ IsLosing w := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.isLosing_reverse w

theorem isWinning_complement (w : List Bool) :
    IsWinning (complement w) ↔ IsWinning w := by
  simp only [isWinning_iff_core]
  exact PalindromeGame.isWinning_complement w

theorem isLosing_complement (w : List Bool) :
    IsLosing (complement w) ↔ IsLosing w := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.isLosing_complement w

theorem profileDiff_reverse (w : List Bool) (j : ℕ) :
    profileDiff w.reverse j = - profileDiff w j :=
  PalindromeGame.profileDiff_reverse w j

theorem profileDiff_complement (w : List Bool) (j : ℕ) :
    profileDiff (complement w) j = - profileDiff w j :=
  PalindromeGame.profileDiff_complement w j

theorem mirrorMismatches_reverse (w : List Bool) :
    mirrorMismatches w.reverse = mirrorMismatches w :=
  PalindromeGame.mirrorMismatches_reverse w

theorem mirrorMismatches_complement (w : List Bool) :
    mirrorMismatches (complement w) = mirrorMismatches w :=
  PalindromeGame.mirrorMismatches_complement w

theorem deletesTo_countOnes_le {w w' : List Bool} (h : DeletesTo w w') :
    countOnes w' ≤ countOnes w :=
  PalindromeGame.DeletesTo.countOnes_le h

theorem deletesTo_countZeros_le {w w' : List Bool} (h : DeletesTo w w') :
    countZeros w' ≤ countZeros w :=
  PalindromeGame.DeletesTo.countZeros_le h

theorem deletesTo_runCount_le {w w' : List Bool} (h : DeletesTo w w') :
    runCount w' ≤ runCount w := by
  rw [runCount_eq_core, runCount_eq_core]
  exact PalindromeGame.DeletesTo.runCount_le h

theorem isLosing_tail_deletes_to_pal_or_losing {a : Bool} {t : List Bool}
    (hl : IsLosing (a :: t)) :
    ∃ u, DeletesTo t u ∧ (IsPalindrome u ∨ IsLosing u) := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.IsLosing.tail_deletes_to_pal_or_losing ((isLosing_iff_core _).mp hl)

theorem palindromeProfileConjectureAt_iff_winning (k : ℕ) :
    PalindromeProfileConjectureAt k ↔
      ∀ w : List Bool, w.length = 2 * k + 1 →
        (∃ j ≤ k, 2 ≤ |profileDiff w j|) → IsWinning w := by
  simp only [conjectureAt_iff_core, isWinning_iff_core]
  exact PalindromeGame.palindromeProfileConjectureAt_iff_winning k

/-! ### 2. Half-Weight Theorem (Theorem 1) and Density Corollaries (18 theorems) -/

theorem abs_profileDiff_eraseIdx_even_sub_le_one {w : List Bool} {k i : ℕ}
    (hw : w.length = 2 * k) (hk : 1 ≤ k) (hi : i < 2 * k) :
    |profileDiff (w.eraseIdx i) (k - 1) - profileDiff w k| ≤ 1 :=
  PalindromeGame.abs_profileDiff_eraseIdx_even_sub_le_one hw hk hi

theorem halfWeight_odd_winning {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hd : profileDiff w k ≠ 0) :
    IsWinning w :=
  (isWinning_iff_core w).mpr (PalindromeGame.halfWeight_odd_winning hw hd)

theorem halfWeight_odd_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    profileDiff w k = 0 :=
  PalindromeGame.halfWeight_odd_losing hw ((isLosing_iff_core w).mp hl)

theorem halfWeight_even_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k) (hd : 2 ≤ |profileDiff w k|) :
    IsLosing w :=
  (isLosing_iff_core w).mpr (PalindromeGame.halfWeight_even_losing hw hd)

theorem halfWeight_even_winning {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k) (hwin : IsWinning w) :
    |profileDiff w k| ≤ 1 :=
  PalindromeGame.halfWeight_even_winning hw ((isWinning_iff_core w).mp hwin)

theorem losing_odd_even_mismatches {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    Even (mirrorMismatches w) :=
  PalindromeGame.losing_odd_even_mismatches hw ((isLosing_iff_core w).mp hl)

theorem card_even_with_profileDiff (k : ℕ) (t : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * k) → Bool =>
      profileDiff (List.ofFn v) k = (t : ℤ) - (k : ℤ)).card = Nat.choose (2 * k) t :=
  PalindromeGame.card_even_with_profileDiff k t

theorem card_balanced_odd (k : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      profileDiff (List.ofFn v) k = 0).card = 2 * Nat.choose (2 * k) k :=
  PalindromeGame.card_balanced_odd k

theorem card_palindromes_odd (k : ℕ) :
    open Classical in
    (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      IsPalindrome (List.ofFn v)).card = 2 ^ (k + 1) := by
  rw [← PalindromeGame.card_palindromes_odd k]
  congr 1
  ext v
  simp [IsPalindrome, PalindromeGame.IsPalindrome]

theorem losingCount_odd_add_pal_le (k : ℕ) :
    losingCount (2 * k + 1) + 2 ^ (k + 1) ≤ 2 * Nat.choose (2 * k) k := by
  rw [losingCount_eq_core]
  exact PalindromeGame.losingCount_odd_add_pal_le k

theorem losingCount_odd_le_two_choose (k : ℕ) :
    losingCount (2 * k + 1) ≤ 2 * Nat.choose (2 * k) k := by
  rw [losingCount_eq_core]
  exact PalindromeGame.losingCount_odd_le_two_choose k

theorem winningCount_even_le_three_choose (k : ℕ) :
    winningCount (2 * k) ≤ 3 * Nat.choose (2 * k) k := by
  rw [winningCount_eq_core]
  exact PalindromeGame.winningCount_even_le_three_choose k

theorem centralBinom_sq_le (k : ℕ) :
    (2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ (4 ^ k) ^ 2 :=
  PalindromeGame.centralBinom_sq_le k

theorem centralBinom_div_pow_le (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) :=
  PalindromeGame.centralBinom_div_pow_le k

theorem losingShare_odd_le (k : ℕ) :
    (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) := by
  rw [losingCount_eq_core]
  exact PalindromeGame.losingShare_odd_le k

theorem winningShare_even_le (k : ℕ) :
    (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 3 / Real.sqrt (2 * k + 1 : ℝ) := by
  rw [winningCount_eq_core]
  exact PalindromeGame.winningShare_even_le k

theorem losingShare_odd_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1))
      Filter.atTop (nhds 0) := by
  simp_rw [losingCount_eq_core]
  exact PalindromeGame.losingShare_odd_tendsto_zero

theorem winningShare_even_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k))
      Filter.atTop (nhds 0) := by
  simp_rw [winningCount_eq_core]
  exact PalindromeGame.winningShare_even_tendsto_zero

/-! ### 3. End-Stripping, Shell Invariance, Recurrence, and Small Lengths (15 theorems) -/

theorem profileDiff_wrap (a : Bool) (w : List Bool) (j : ℕ) :
    profileDiff (a :: w ++ [a]) (j + 1) = profileDiff w j :=
  PalindromeGame.profileDiff_wrap a w j

theorem isPalindrome_wrap (a : Bool) (w : List Bool) :
    IsPalindrome ([a] ++ w ++ [a]) ↔ IsPalindrome w :=
  PalindromeGame.isPalindrome_wrap a w

theorem isWinning_wrap (a : Bool) (w : List Bool) :
    IsWinning ([a] ++ w ++ [a]) ↔ IsWinning w := by
  simp only [isWinning_iff_core]
  exact PalindromeGame.isWinning_wrap a w

theorem isLosing_wrap (a : Bool) (w : List Bool) :
    IsLosing ([a] ++ w ++ [a]) ↔ IsLosing w := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.isLosing_wrap a w

theorem isPalindrome_shell (X w : List Bool) :
    IsPalindrome (X ++ w ++ X.reverse) ↔ IsPalindrome w :=
  PalindromeGame.isPalindrome_shell X w

theorem isWinning_shell (X w : List Bool) :
    IsWinning (X ++ w ++ X.reverse) ↔ IsWinning w := by
  simp only [isWinning_iff_core]
  exact PalindromeGame.isWinning_shell X w

theorem isLosing_shell (X w : List Bool) :
    IsLosing (X ++ w ++ X.reverse) ↔ IsLosing w := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.isLosing_shell X w

theorem losingCount_recurrence (L : ℕ) (hL : 2 ≤ L) :
    losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L := by
  rw [losingCount_eq_core, losingCount_eq_core, endDiffLosingCount_eq_core]
  exact PalindromeGame.losingCount_recurrence L hL

theorem losingCount_odd_telescope (k : ℕ) :
    losingCount (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1), 2 ^ (k - j) * endDiffLosingCount (2 * j + 1) := by
  simp_rw [losingCount_eq_core, endDiffLosingCount_eq_core]
  exact PalindromeGame.losingCount_odd_telescope k

theorem palindromeProfileConjecture_iff_endDiff :
    PalindromeProfileConjecture ↔
      ∀ k : ℕ, ∀ w : List Bool, w.length = 2 * k + 1 →
        w.head? ≠ w.getLast? → IsLosing w →
        ∀ j ≤ k, |profileDiff w j| ≤ 1 := by
  simp only [conjecture_iff_core, isLosing_iff_core]
  exact PalindromeGame.palindromeProfileConjecture_iff_endDiff

theorem isPalindrome_of_length_le_one {w : List Bool} (hw : w.length ≤ 1) :
    IsPalindrome w :=
  PalindromeGame.isPalindrome_of_length_le_one hw

theorem isWinning_of_length_two {w : List Bool} (hw : w.length = 2) (hnp : ¬ IsPalindrome w) :
    IsWinning w :=
  (isWinning_iff_core w).mpr (PalindromeGame.isWinning_of_length_two hw hnp)

theorem isWinning_of_length_three {w : List Bool} (hw : w.length = 3) (hnp : ¬ IsPalindrome w) :
    IsWinning w :=
  (isWinning_iff_core w).mpr (PalindromeGame.isWinning_of_length_three hw hnp)

theorem not_isLosing_of_length_le_three {w : List Bool} (hw : w.length ≤ 3) :
    ¬ IsLosing w := by
  rw [isLosing_iff_core]
  exact PalindromeGame.not_isLosing_of_length_le_three hw

theorem losingCount_eq_zero_of_le_three {L : ℕ} (hL : L ≤ 3) : losingCount L = 0 := by
  rw [losingCount_eq_core]
  exact PalindromeGame.losingCount_eq_zero_of_le_three hL

/-! ### 4. Conditional Even-Length Profile Companion (Proposition 4) (5 theorems) -/

theorem profileDiff_eraseIdx_left_of_le {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjp : j ≤ p) :
    profileDiff (w.eraseIdx p) j = profileDiff w j :=
  PalindromeGame.profileDiff_eraseIdx_left_of_le hw hp hjp

theorem profileDiff_eraseIdx_left_of_lt {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjk : j ≤ k - 1) (hpj : p < j) :
    profileDiff (w.eraseIdx p) j =
      profileDiff w j + bitVal (w.getD j false) - bitVal (w.getD p false) := by
  have hjw : j < w.length := by omega
  have hpw : p < w.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw,
    List.getElem?_eq_getElem hpw, Option.getD_some]
  exact PalindromeGame.profileDiff_eraseIdx_left_of_lt hw hp hjk hpj

theorem profileDiff_eraseIdx_left_bounds {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjk : j ≤ k - 1) :
    (w.getD p false = false →
      profileDiff w j ≤ profileDiff (w.eraseIdx p) j ∧
      profileDiff (w.eraseIdx p) j ≤ profileDiff w j + 1) ∧
    (w.getD p false = true →
      profileDiff w j - 1 ≤ profileDiff (w.eraseIdx p) j ∧
      profileDiff (w.eraseIdx p) j ≤ profileDiff w j) := by
  have hpw : p < w.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpw, Option.getD_some]
  exact PalindromeGame.profileDiff_eraseIdx_left_bounds hw hp hjk

theorem even_companion_losing {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w :=
  (isLosing_iff_core w).mpr
    (PalindromeGame.even_companion_losing hk ((conjectureAt_iff_core _).mp hconj) hw hprof)

theorem even_companion_winning {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k) (hwin : IsWinning w) :
    (∀ j ≤ k, |profileDiff w j| ≤ 2) ∧
    ¬ ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2)) :=
  PalindromeGame.even_companion_winning hk ((conjectureAt_iff_core _).mp hconj) hw
    ((isWinning_iff_core w).mp hwin)

/-! ### 5. Pure-Kernel Exhaustion (`L ≤ 15`), Exact Census, Shell Lifting, and Worked Examples (35 theorems) -/

theorem conjecture_exhaustive_le_15 : ∀ k ≤ 7, PalindromeProfileConjectureAt k :=
  fun k hk => (conjectureAt_iff_core k).mpr (PalindromeGame.conjecture_exhaustive_le_15 k hk)

theorem even_companion_unconditional_le_16 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w :=
  (isLosing_iff_core w).mpr (PalindromeGame.even_companion_unconditional_le_16 hk1 hk8 hw hprof)

theorem losingCount_table_le_15 :
    losingCount 1 = 0 ∧ losingCount 2 = 0 ∧ losingCount 3 = 0 ∧
    losingCount 4 = 2 ∧ losingCount 5 = 0 ∧ losingCount 6 = 22 ∧
    losingCount 7 = 4 ∧ losingCount 8 = 122 ∧ losingCount 9 = 24 ∧
    losingCount 10 = 606 ∧ losingCount 11 = 84 ∧ losingCount 12 = 2854 ∧
    losingCount 13 = 256 ∧ losingCount 14 = 12810 ∧ losingCount 15 = 708 := by
  simp only [losingCount_eq_core]
  exact PalindromeGame.losingCount_table_le_15

theorem losingCount_five : losingCount 5 = 0 := by
  rw [losingCount_eq_core]; exact PalindromeGame.losingCount_five

theorem losingCount_seven : losingCount 7 = 4 := by
  rw [losingCount_eq_core]; exact PalindromeGame.losingCount_seven

theorem length4_losing_iff {w : List Bool} (hw : w.length = 4) :
    IsLosing w ↔ w = w0011 ∨ w = w1100 := by
  rw [isLosing_iff_core]; exact PalindromeGame.length4_losing_iff hw

theorem length7_losing_iff {w : List Bool} (hw : w.length = 7) :
    IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011 := by
  rw [isLosing_iff_core]; exact PalindromeGame.length7_losing_iff hw

theorem shell_core_losing (X c : List Bool)
    (hc : c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) :
    IsLosing (X ++ c ++ X.reverse) :=
  (isLosing_iff_core _).mpr (PalindromeGame.shell_core_losing X c hc)

theorem losingCount_odd_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) ≤ losingCount (2 * k + 1) := by
  rw [losingCount_eq_core]; exact PalindromeGame.losingCount_odd_lower_bound hk

theorem w0010001_losing : IsLosing w0010001 :=
  (isLosing_iff_core _).mpr PalindromeGame.w0010001_losing

theorem w0010001_profile :
    profileDiff w0010001 0 = 0 ∧ profileDiff w0010001 1 = -1 ∧
    profileDiff w0010001 2 = -1 ∧ profileDiff w0010001 3 = 0 :=
  PalindromeGame.w0010001_profile

theorem w0010001_mismatches : mirrorMismatches w0010001 = 2 :=
  PalindromeGame.w0010001_mismatches

theorem w0010001_explicit_replies :
    (∀ i < 7, ∃ j < 6, IsPalindrome ((w0010001.eraseIdx i).eraseIdx j)) :=
  PalindromeGame.w0010001_explicit_replies

theorem w0010001_four_moves :
    w0010001.eraseIdx 0 = [false, true, false, false, false, true] ∧
    w0010001.eraseIdx 1 = [false, true, false, false, false, true] ∧
    IsPalindrome ((w0010001.eraseIdx 0).eraseIdx 0) ∧
    w0010001.eraseIdx 2 = [false, false, false, false, false, true] ∧
    IsPalindrome ((w0010001.eraseIdx 2).eraseIdx 5) ∧
    w0010001.eraseIdx 3 = [false, false, true, false, false, true] ∧
    w0010001.eraseIdx 4 = [false, false, true, false, false, true] ∧
    w0010001.eraseIdx 5 = [false, false, true, false, false, true] ∧
    IsPalindrome ((w0010001.eraseIdx 3).eraseIdx 5) ∧
    w0010001.eraseIdx 6 = [false, false, true, false, false, false] ∧
    IsPalindrome ((w0010001.eraseIdx 6).eraseIdx 2) :=
  PalindromeGame.w0010001_four_moves

theorem w0000011_winning : IsWinning w0000011 :=
  (isWinning_iff_core _).mpr PalindromeGame.w0000011_winning

theorem w000011_losing : IsLosing w000011 :=
  (isLosing_iff_core _).mpr PalindromeGame.w000011_losing

theorem w0000011_profile :
    profileDiff w0000011 0 = 0 ∧ profileDiff w0000011 1 = -1 ∧
    profileDiff w0000011 2 = -2 ∧ profileDiff w0000011 3 = -2 :=
  PalindromeGame.w0000011_profile

theorem w0000011_no_immediate_palindrome :
    ∀ u, DeletesTo w0000011 u → ¬ IsPalindrome u :=
  PalindromeGame.w0000011_no_immediate_palindrome

theorem w0000011_middle_move_losing :
    DeletesTo w0000011 w000011 ∧ w0000011.eraseIdx 3 = w000011 ∧ IsLosing w000011 :=
  ⟨PalindromeGame.w0000011_middle_move_losing.1, rfl, w000011_losing⟩

theorem w000011_reply_tree :
    (∀ i < 4, (w000011.eraseIdx i).eraseIdx 0 = w0011) ∧
    IsLosing w0011 ∧
    (∀ i, 4 ≤ i → i < 6 → IsPalindrome ((w000011.eraseIdx i).eraseIdx 4)) :=
  ⟨PalindromeGame.w000011_reply_tree.1,
   (isLosing_iff_core _).mpr PalindromeGame.w000011_reply_tree.2.1,
   PalindromeGame.w000011_reply_tree.2.2⟩

theorem w001100011_profile :
    profileDiff w001100011 0 = 0 ∧ profileDiff w001100011 1 = -1 ∧
    profileDiff w001100011 2 = -2 ∧ profileDiff w001100011 3 = -1 ∧
    profileDiff w001100011 4 = 0 :=
  PalindromeGame.w001100011_profile

theorem w00110011_losing : IsLosing w00110011 :=
  (isLosing_iff_core _).mpr PalindromeGame.w00110011_losing

theorem w001100011_winning : IsWinning w001100011 :=
  (isWinning_iff_core _).mpr PalindromeGame.w001100011_winning

theorem w001100011_unique_winning_move :
    w001100011.eraseIdx 4 = w00110011 ∧
    w001100011.eraseIdx 5 = w00110011 ∧
    w001100011.eraseIdx 6 = w00110011 ∧
    ∀ u, DeletesTo w001100011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00110011) := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.w001100011_unique_winning_move

theorem w0010100100001_losing : IsLosing w0010100100001 :=
  (isLosing_iff_core _).mpr PalindromeGame.w0010100100001_losing

theorem w0010100100001_profile :
    profileDiff w0010100100001 0 = 0 ∧ profileDiff w0010100100001 1 = -1 ∧
    profileDiff w0010100100001 2 = -1 ∧ profileDiff w0010100100001 3 = 0 ∧
    profileDiff w0010100100001 4 = 0 ∧ profileDiff w0010100100001 5 = 1 ∧
    profileDiff w0010100100001 6 = 0 :=
  PalindromeGame.w0010100100001_profile

theorem w0010100100001_mismatches : mirrorMismatches w0010100100001 = 4 :=
  PalindromeGame.w0010100100001_mismatches

theorem w0010010000011_profile :
    profileDiff w0010010000011 0 = 0 ∧ profileDiff w0010010000011 1 = -1 ∧
    profileDiff w0010010000011 2 = -2 ∧ profileDiff w0010010000011 3 = -1 ∧
    profileDiff w0010010000011 4 = -1 ∧ profileDiff w0010010000011 5 = -1 ∧
    profileDiff w0010010000011 6 = 0 :=
  PalindromeGame.w0010010000011_profile

theorem w001010000011_losing : IsLosing w001010000011 :=
  (isLosing_iff_core _).mpr PalindromeGame.w001010000011_losing

theorem w0010010000011_winning : IsWinning w0010010000011 :=
  (isWinning_iff_core _).mpr PalindromeGame.w0010010000011_winning

theorem w0010010000011_unique_winning_move :
    w0010010000011.eraseIdx 3 = w001010000011 ∧
    w0010010000011.eraseIdx 4 = w001010000011 ∧
    ∀ u, DeletesTo w0010010000011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w001010000011) := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.w0010010000011_unique_winning_move

theorem w000100100000101_profile :
    profileDiff w000100100000101 0 = 0 ∧ profileDiff w000100100000101 1 = -1 ∧
    profileDiff w000100100000101 2 = -1 ∧ profileDiff w000100100000101 3 = -2 ∧
    profileDiff w000100100000101 4 = -1 ∧ profileDiff w000100100000101 5 = -1 ∧
    profileDiff w000100100000101 6 = -1 ∧ profileDiff w000100100000101 7 = 0 :=
  PalindromeGame.w000100100000101_profile

theorem w00010100000101_losing : IsLosing w00010100000101 :=
  (isLosing_iff_core _).mpr PalindromeGame.w00010100000101_losing

theorem w000100100000101_winning : IsWinning w000100100000101 :=
  (isWinning_iff_core _).mpr PalindromeGame.w000100100000101_winning

theorem w000100100000101_unique_winning_move :
    w000100100000101.eraseIdx 4 = w00010100000101 ∧
    w000100100000101.eraseIdx 5 = w00010100000101 ∧
    ∀ u, DeletesTo w000100100000101 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00010100000101) := by
  simp only [isLosing_iff_core]
  exact PalindromeGame.w000100100000101_unique_winning_move

/-! ### 6. Version 2 Paper Headline Bundles and Supporting Receipts (8 theorems) -/

theorem minimal_counterexample_endDiff {k : ℕ} {w : List Bool}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w)
    (hviol : ∃ j ≤ k, 2 ≤ |profileDiff w j|)
    (hmin : ∀ m < k, PalindromeProfileConjectureAt m) :
    w.head? ≠ w.getLast? :=
  PalindromeGame.minimal_counterexample_endDiff hw ((isLosing_iff_core w).mp hl) hviol
    (fun m hm => (conjectureAt_iff_core m).mp (hmin m hm))

theorem endDiffLosingCount_table_odd_le_15 :
    endDiffLosingCount 7 = 4 ∧ endDiffLosingCount 9 = 16 ∧
    endDiffLosingCount 11 = 36 ∧ endDiffLosingCount 13 = 88 ∧
    endDiffLosingCount 15 = 196 := by
  simp only [endDiffLosingCount_eq_core]
  exact PalindromeGame.endDiffLosingCount_table_odd_le_15

theorem w0000011_positions_one_to_five :
    ∀ i < 5, w0000011.eraseIdx i = w000011 :=
  PalindromeGame.w0000011_positions_one_to_five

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
   fun hw hl hv hm => minimal_counterexample_endDiff hw hl hv hm⟩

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

end PalindromeGameChallenge
