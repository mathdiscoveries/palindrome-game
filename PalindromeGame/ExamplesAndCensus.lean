/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.BitmaskEngine
public import PalindromeGame.EvenCompanion
public import PalindromeGame.StripAndShell

import Mathlib.Tactic

/-!
# Worked Examples, Exact Census (`L ≤ 15`), Shell Theorem, and Exhaustive Conjecture Check

Unconditional pure-kernel Lean 4 proofs (standard 3 axioms ONLY) of:

- **Exhaustive Conjecture Verification (`L ≤ 15`):** `PalindromeProfileConjectureAt k` holds for
  every `k ≤ 7` (all odd binary words of lengths `1, 3, 5, 7, 9, 11, 13, 15`), and hence the
  Even Companion holds unconditionally at every even length `2k ≤ 16`.
- **Exact Losing Word Counts (`L = 1..15`):** `P(1)..P(15) = 0, 0, 0, 2, 0, 22, 4, 122, 24, 606,
  84, 2854, 256, 12810, 708`.
- **Exact Classifications at Lengths 4 and 7:** Length 4 has exact losing set `{0011, 1100}`;
  length 7 has exact losing set `{0010001, 1000100, 1101110, 0111011}`.
- **Shell Theorem & Exponential Lower Bound:** For each of the 4 length-7
  losing cores `c` and every binary word `X`, `X ++ c ++ X.reverse` is losing, and for every
  `k ≥ 3`, `2 ^ (k - 1) ≤ losingCount (2 * k + 1)`.
- **Worked Examples:**
  - `0010001`: losing, profile `[0, -1, -1, 0]`, 2 mismatched pairs, and all 4 moves with
    explicit palindromic replies.
  - `0000011`: winning, profile `[0, -1, -2, -2]`, no 1-move win to a palindrome, middle
    deletion leaves losing `000011`.
  - `001100011`: winning, profile `[0, -1, -2, -1, 0]` (`d_4 = 0`, `d_2 = -2`), unique winning
    move deletes index `4`, `5`, or `6` (0-based) leaving losing `00110011`.
  - `0010100100001` (length 13): losing, profile `[0, -1, -1, 0, 0, 1, 0]` (touches both `-1`
    and `+1`), 4 mismatched pairs.
  - `0010010000011` (length 13): winning, profile `[0, -1, -2, -1, -1, -1, 0]`, unique winning
    move deletes index `3` or `4` (0-based) leaving losing `001010000011`.
  - `000100100000101` (length 15, Figure 3): winning, profile `[0, -1, -1, -2, -1, -1, -1, 0]`,
    unique winning move deletes index `4` or `5` (0-based) leaving losing `00010100000101`.
-/

@[expose] public section

namespace PalindromeGame

/-! ### Explicit binary words for worked examples -/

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

/-- `0010100100001` (length 13, Figure 2 left: losing, boundary class touching `-1` and `+1`). -/
def w0010100100001 : List Bool :=
  [false, false, true, false, true, false, false, true, false, false, false, false, true]

/-- `0010010000011` (length 13, Figure 2 right: winning, `d_6 = 0`, `d_2 = -2`, unique winning
move to `001010000011`). -/
def w0010010000011 : List Bool :=
  [false, false, true, false, false, true, false, false, false, false, false, true, true]

/-- `00010100000101` (length 14, losing). -/
def w00010100000101 : List Bool :=
  [false, false, false, true, false, true, false, false, false, false, false, true, false, true]

/-- `000100100000101` (length 15, Figure 3: winning, `d_7 = 0`, `d_3 = -2`, unique winning move
to `00010100000101`). -/
def w000100100000101 : List Bool :=
  [false, false, false, true, false, false, true, false, false, false, false, false, true, false,
    true]

/-- Computable checker verifying that `target` is the unique palindrome-or-losing word
reachable in one deletion from `w` (given the length-`(L-1)` DP state `stPrev`). -/
def checkUniqueWinningMove (L : ℕ) (w target : List Bool) (stPrev : ℕ × ℕ × ℕ) : Bool :=
  (List.range L).all fun i =>
    let u := w.eraseIdx i
    ((stPrev.1 ||| stPrev.2.2).testBit (wordToBits u)) == (u == target)

theorem uniqueWinningMove_of_check {w target : List Bool} {L : ℕ}
    (hw : w.length = L + 1)
    (hchk : checkUniqueWinningMove (L + 1) w target (gameState L) = true) :
    ∀ u, DeletesTo w u → ((IsPalindrome u ∨ IsLosing u) ↔ u = target) := by
  intro u hu
  rcases hu with ⟨i, hi, rfl⟩
  have hi' : i < L + 1 := by omega
  unfold checkUniqueWinningMove at hchk
  rw [List.all_eq_true] at hchk
  have hi_eq := hchk i (List.mem_range.mpr hi')
  simp only [beq_iff_eq] at hi_eq
  have hlen : (w.eraseIdx i).length = L := by rw [List.length_eraseIdx_of_lt hi]; omega
  have hlt : wordToBits (w.eraseIdx i) < 2 ^ L := by rw [← hlen]; exact wordToBits_lt _
  have hspec := (gameState_spec L).2.2.2 (wordToBits (w.eraseIdx i)) hlt
  have hbw : bitsToWord L (wordToBits (w.eraseIdx i)) = w.eraseIdx i := by
    rw [← hlen]; exact bitsToWord_wordToBits _
  rw [hbw] at hspec
  have hor : ((gameState L).1 ||| (gameState L).2.2).testBit (wordToBits (w.eraseIdx i)) =
      decide (IsPalindrome (w.eraseIdx i) ∨ IsLosing (w.eraseIdx i)) := by
    rw [Nat.testBit_or, hspec.1, hspec.2.2, Bool.decide_or]
  rw [hor] at hi_eq
  have hbeq : (w.eraseIdx i == target) = decide (w.eraseIdx i = target) := by
    by_cases h : w.eraseIdx i = target <;> simp [h]
  rw [hbeq] at hi_eq
  exact decide_eq_decide.mp hi_eq

/-! ### Single-pass pure-kernel DP certificate for `L = 0 .. 15` -/

private def checkConjecture15 (s1 s3 s5 s7 s9 s11 s13 s15 : ℕ × ℕ × ℕ) : Bool :=
  ((s1.2.2 &&& outOfBandMask 1) == 0) &&
  ((s3.2.2 &&& outOfBandMask 3) == 0) &&
  ((s5.2.2 &&& outOfBandMask 5) == 0) &&
  ((s7.2.2 &&& outOfBandMask 7) == 0) &&
  ((s9.2.2 &&& outOfBandMask 9) == 0) &&
  ((s11.2.2 &&& outOfBandMask 11) == 0) &&
  ((s13.2.2 &&& outOfBandMask 13) == 0) &&
  ((s15.2.2 &&& outOfBandMask 15) == 0)

private def checkCounts15
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ × ℕ × ℕ) : Bool :=
  (swarPopcount 1 s1.2.2 == 0) &&
  (swarPopcount 2 s2.2.2 == 0) &&
  (swarPopcount 3 s3.2.2 == 0) &&
  (swarPopcount 4 s4.2.2 == 2) &&
  (swarPopcount 5 s5.2.2 == 0) &&
  (swarPopcount 6 s6.2.2 == 22) &&
  (swarPopcount 7 s7.2.2 == 4) &&
  (swarPopcount 8 s8.2.2 == 122) &&
  (swarPopcount 9 s9.2.2 == 24) &&
  (swarPopcount 10 s10.2.2 == 606) &&
  (swarPopcount 11 s11.2.2 == 84) &&
  (swarPopcount 12 s12.2.2 == 2854) &&
  (swarPopcount 13 s13.2.2 == 256) &&
  (swarPopcount 14 s14.2.2 == 12810) &&
  (swarPopcount 15 s15.2.2 == 708)

private def checkMasks15 (s4 s7 : ℕ × ℕ × ℕ) : Bool :=
  (s4.2.2 == ((1 <<< 3) ||| (1 <<< 12))) &&
  (s7.2.2 == ((1 <<< 17) ||| (1 <<< 59) ||| (1 <<< 68) ||| (1 <<< 110)))

private def checkExamples15 (s6 s7 s8 s9 s12 s13 s14 s15 : ℕ × ℕ × ℕ) : Bool :=
  s6.2.2.testBit (wordToBits w000011) &&
  s7.2.1.testBit (wordToBits w0000011) &&
  s8.2.2.testBit (wordToBits w00110011) &&
  s9.2.1.testBit (wordToBits w001100011) &&
  s12.2.2.testBit (wordToBits w001010000011) &&
  s13.2.2.testBit (wordToBits w0010100100001) &&
  s13.2.1.testBit (wordToBits w0010010000011) &&
  s14.2.2.testBit (wordToBits w00010100000101) &&
  s15.2.1.testBit (wordToBits w000100100000101)

private def checkUnique15 (s8 s12 s14 : ℕ × ℕ × ℕ) : Bool :=
  checkUniqueWinningMove 9 w001100011 w00110011 s8 &&
  checkUniqueWinningMove 13 w0010010000011 w001010000011 s12 &&
  checkUniqueWinningMove 15 w000100100000101 w00010100000101 s14

private def batchChecks
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : ℕ × ℕ × ℕ) : Bool :=
  checkConjecture15 s1 s3 s5 s7 s9 s11 s13 s15 &&
  checkCounts15 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 &&
  checkMasks15 s4 s7 &&
  checkExamples15 s6 s7 s8 s9 s12 s13 s14 s15 &&
  checkUnique15 s8 s12 s14

private def checkBatch15 : Bool :=
  let s0 := (1, 0, 0)
  let s1 := nextGameState 0 s0
  let s2 := nextGameState 1 s1
  let s3 := nextGameState 2 s2
  let s4 := nextGameState 3 s3
  let s5 := nextGameState 4 s4
  let s6 := nextGameState 5 s5
  let s7 := nextGameState 6 s6
  let s8 := nextGameState 7 s7
  let s9 := nextGameState 8 s8
  let s10 := nextGameState 9 s9
  let s11 := nextGameState 10 s10
  let s12 := nextGameState 11 s11
  let s13 := nextGameState 12 s12
  let s14 := nextGameState 13 s13
  let s15 := nextGameState 14 s14
  batchChecks s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15

private theorem checkBatch15_eq_true : checkBatch15 = true := rfl

private theorem checkBatch15_eq_batchChecks :
    checkBatch15 =
      batchChecks (gameState 1) (gameState 2) (gameState 3) (gameState 4) (gameState 5)
        (gameState 6) (gameState 7) (gameState 8) (gameState 9) (gameState 10)
        (gameState 11) (gameState 12) (gameState 13) (gameState 14) (gameState 15) := by
  unfold checkBatch15
  dsimp only
  rw [← gameState_zero, ← gameState_succ 0, ← gameState_succ 1, ← gameState_succ 2,
      ← gameState_succ 3, ← gameState_succ 4, ← gameState_succ 5, ← gameState_succ 6,
      ← gameState_succ 7, ← gameState_succ 8, ← gameState_succ 9, ← gameState_succ 10,
      ← gameState_succ 11, ← gameState_succ 12, ← gameState_succ 13, ← gameState_succ 14]

private theorem batchChecks_gameState_true :
    batchChecks (gameState 1) (gameState 2) (gameState 3) (gameState 4) (gameState 5)
      (gameState 6) (gameState 7) (gameState 8) (gameState 9) (gameState 10)
      (gameState 11) (gameState 12) (gameState 13) (gameState 14) (gameState 15) = true :=
  checkBatch15_eq_batchChecks.symm.trans checkBatch15_eq_true

private theorem batch_parts :
    checkConjecture15 (gameState 1) (gameState 3) (gameState 5) (gameState 7)
      (gameState 9) (gameState 11) (gameState 13) (gameState 15) = true ∧
    checkCounts15 (gameState 1) (gameState 2) (gameState 3) (gameState 4) (gameState 5)
      (gameState 6) (gameState 7) (gameState 8) (gameState 9) (gameState 10)
      (gameState 11) (gameState 12) (gameState 13) (gameState 14) (gameState 15) = true ∧
    checkMasks15 (gameState 4) (gameState 7) = true ∧
    checkExamples15 (gameState 6) (gameState 7) (gameState 8) (gameState 9)
      (gameState 12) (gameState 13) (gameState 14) (gameState 15) = true ∧
    checkUnique15 (gameState 8) (gameState 12) (gameState 14) = true := by
  have h := batchChecks_gameState_true
  simp only [batchChecks, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Exhaustive pure-kernel verification of the profile conjecture for all odd lengths `≤ 15` -/

/-- **Exhaustive Pure-Kernel Verification (`L ≤ 15`):** The Palindrome Game Profile Conjecture
holds unconditionally for every odd length `2k + 1 ≤ 15` (all `k ≤ 7`, covering all
`43,690` odd-length binary words up to length 15). -/
theorem conjecture_exhaustive_le_15 : ∀ k ≤ 7, PalindromeProfileConjectureAt k := by
  have h := batch_parts.1
  simp only [checkConjecture15, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro k hk
  interval_cases k
  · exact conjectureAt_of_mask_disjoint 0 h0
  · exact conjectureAt_of_mask_disjoint 1 h1
  · exact conjectureAt_of_mask_disjoint 2 h2
  · exact conjectureAt_of_mask_disjoint 3 h3
  · exact conjectureAt_of_mask_disjoint 4 h4
  · exact conjectureAt_of_mask_disjoint 5 h5
  · exact conjectureAt_of_mask_disjoint 6 h6
  · exact conjectureAt_of_mask_disjoint 7 h7

/-- **Unconditional Even Companion for `2k ≤ 16`:** Combining the conditional even companion with the exhaustive proof
up to length 15 yields the even companion unconditionally for every even length `2k ≤ 16`. -/
theorem even_companion_unconditional_le_16 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w :=
  even_companion_losing hk1 (conjecture_exhaustive_le_15 (k - 1) (by omega)) hw hprof

/-! ### Exact losing counts `P(1) .. P(15)` -/

theorem losingCount_table_le_15 :
    losingCount 1 = 0 ∧ losingCount 2 = 0 ∧ losingCount 3 = 0 ∧
    losingCount 4 = 2 ∧ losingCount 5 = 0 ∧ losingCount 6 = 22 ∧
    losingCount 7 = 4 ∧ losingCount 8 = 122 ∧ losingCount 9 = 24 ∧
    losingCount 10 = 606 ∧ losingCount 11 = 84 ∧ losingCount 12 = 2854 ∧
    losingCount 13 = 256 ∧ losingCount 14 = 12810 ∧ losingCount 15 = 708 := by
  have h := batch_parts.2.1
  simp only [checkCounts15, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  simp only [losingCount_eq_swarPopcount]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem losingCount_five : losingCount 5 = 0 := losingCount_table_le_15.2.2.2.2.1

theorem losingCount_seven : losingCount 7 = 4 := losingCount_table_le_15.2.2.2.2.2.2.1

/-! ### Exact classifications at lengths 4 and 7 -/

private theorem loseMask_4_eq : (gameState 4).2.2 = ((1 <<< 3) ||| (1 <<< 12)) := by
  have h := batch_parts.2.2.1
  simp only [checkMasks15, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem loseMask_7_eq :
    (gameState 7).2.2 = ((1 <<< 17) ||| (1 <<< 59) ||| (1 <<< 68) ||| (1 <<< 110)) := by
  have h := batch_parts.2.2.1
  simp only [checkMasks15, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem testBit_one_shiftLeft (a b : ℕ) :
    (1 <<< a).testBit b = decide (b = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · simp only [h, decide_true, Bool.true_and]
    cases hsub : b - a with
    | zero =>
      have : b = a := by omega
      simp [this]
    | succ m =>
      have : b ≠ a := by omega
      rw [Nat.testBit_succ]
      simp [this]
  · have : b ≠ a := by omega
    simp [h, this]

/-- Length 4 has **exactly 2** losing words: `0011` and `1100`. -/
theorem length4_losing_iff {w : List Bool} (hw : w.length = 4) :
    IsLosing w ↔ w = w0011 ∨ w = w1100 := by
  rw [isLosing_iff_gameState, hw, loseMask_4_eq]
  simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h3 | h12)
    · right
      have hbw := bitsToWord_wordToBits w
      rw [hw, h3] at hbw
      rw [← hbw]; rfl
    · left
      have hbw := bitsToWord_wordToBits w
      rw [hw, h12] at hbw
      rw [← hbw]; rfl
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Length 7 has **exactly 4** losing words: `0010001`, `1000100`, `1101110`, and `0111011`. -/
theorem length7_losing_iff {w : List Bool} (hw : w.length = 7) :
    IsLosing w ↔ w = w0010001 ∨ w = w1000100 ∨ w = w1101110 ∨ w = w0111011 := by
  rw [isLosing_iff_gameState, hw, loseMask_7_eq]
  simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((h17 | h59) | h68) | h110)
    · right; left
      have hbw := bitsToWord_wordToBits w; rw [hw, h17] at hbw; rw [← hbw]; rfl
    · right; right; left
      have hbw := bitsToWord_wordToBits w; rw [hw, h59] at hbw; rw [← hbw]; rfl
    · left
      have hbw := bitsToWord_wordToBits w; rw [hw, h68] at hbw; rw [← hbw]; rfl
    · right; right; right
      have hbw := bitsToWord_wordToBits w; rw [hw, h110] at hbw; rw [← hbw]; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr rfl

/-! ### The Shell Theorem and Exponential Lower Bound -/

/-- **The Shell Theorem:** For each of the four length-7 losing cores `c ∈ {0010001, 1000100,
1101110, 0111011}` and every binary word `X`, the shelled word `X ++ c ++ X.reverse` is losing. -/
theorem shell_core_losing (X c : List Bool)
    (hc : c = w0010001 ∨ c = w1000100 ∨ c = w1101110 ∨ c = w0111011) :
    IsLosing (X ++ c ++ X.reverse) := by
  rw [isLosing_shell]
  have hlen : c.length = 7 := by rcases hc with rfl | rfl | rfl | rfl <;> rfl
  exact (length7_losing_iff hlen).mpr hc

/-- **Exponential Lower Bound:** For every `k ≥ 3`, the number of losing
binary words of odd length `2k + 1` satisfies `P(2k + 1) ≥ 2 ^ (k - 1)`. -/
theorem losingCount_odd_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) ≤ losingCount (2 * k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero =>
    have h7 : losingCount 7 = 4 := losingCount_seven
    simp [h7]
  | succ m ih =>
    have hrec := losingCount_recurrence (2 * (m + 1 + 3) + 1) (by omega)
    have hsub : 2 * (m + 1 + 3) + 1 - 2 = 2 * (m + 3) + 1 := by omega
    rw [hsub] at hrec
    have hexp : m + 1 + 3 - 1 = (m + 3 - 1) + 1 := by omega
    rw [hexp, pow_succ]
    omega

/-! ### Worked Examples -/

/-- `0010001` is losing, has profile `[0, -1, -1, 0]`, and has `2` mismatched mirror pairs. -/
theorem w0010001_losing : IsLosing w0010001 :=
  (length7_losing_iff rfl).mpr (Or.inl rfl)

theorem w0010001_profile :
    profileDiff w0010001 0 = 0 ∧ profileDiff w0010001 1 = -1 ∧
    profileDiff w0010001 2 = -1 ∧ profileDiff w0010001 3 = 0 := by
  decide

theorem w0010001_mismatches : mirrorMismatches w0010001 = 2 := by
  decide

/-- Worked position `0010001` (Proposition 5(3)): after each of the seven single-letter
deletions, some single-letter deletion leaves a palindrome. This states existence only; the
specific replies are checked separately by `w0010001_four_moves`. -/
theorem w0010001_explicit_replies :
    (∀ i < 7, ∃ j < 6, IsPalindrome ((w0010001.eraseIdx i).eraseIdx j)) := by
  decide

/- Explicit replies for `0010001`: the seven single-letter deletions give four distinct words
(`010001`, `000001`, `001001`, `001000`), and one further deletion leaves the palindrome
`10001`, `00000`, `00100` or `00000` respectively. -/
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
    IsPalindrome ((w0010001.eraseIdx 6).eraseIdx 2) := by
  decide

private theorem examples_parts :
    (gameState 6).2.2.testBit (wordToBits w000011) = true ∧
    (gameState 7).2.1.testBit (wordToBits w0000011) = true ∧
    (gameState 8).2.2.testBit (wordToBits w00110011) = true ∧
    (gameState 9).2.1.testBit (wordToBits w001100011) = true ∧
    (gameState 12).2.2.testBit (wordToBits w001010000011) = true ∧
    (gameState 13).2.2.testBit (wordToBits w0010100100001) = true ∧
    (gameState 13).2.1.testBit (wordToBits w0010010000011) = true ∧
    (gameState 14).2.2.testBit (wordToBits w00010100000101) = true ∧
    (gameState 15).2.1.testBit (wordToBits w000100100000101) = true := by
  have h := batch_parts.2.2.2.1
  simp only [checkExamples15, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem unique_parts :
    checkUniqueWinningMove 9 w001100011 w00110011 (gameState 8) = true ∧
    checkUniqueWinningMove 13 w0010010000011 w001010000011 (gameState 12) = true ∧
    checkUniqueWinningMove 15 w000100100000101 w00010100000101 (gameState 14) = true := by
  have h := batch_parts.2.2.2.2
  simp only [checkUnique15, Bool.and_eq_true] at h
  rcases h with ⟨⟨hu9, hu13⟩, hu15⟩
  exact ⟨hu9, hu13, hu15⟩

/-- `0000011` is winning, has profile `[0, -1, -2, -2]`, has no move straight to a palindrome,
and deleting its middle letter (index 3) leaves the losing word `000011`. -/
theorem w0000011_winning : IsWinning w0000011 :=
  (isWinning_iff_gameState w0000011).mpr examples_parts.2.1

theorem w000011_losing : IsLosing w000011 :=
  (isLosing_iff_gameState w000011).mpr examples_parts.1

theorem w0000011_profile :
    profileDiff w0000011 0 = 0 ∧ profileDiff w0000011 1 = -1 ∧
    profileDiff w0000011 2 = -2 ∧ profileDiff w0000011 3 = -2 := by
  decide

theorem w0000011_no_immediate_palindrome :
    ∀ u, DeletesTo w0000011 u → ¬ IsPalindrome u := by
  rintro u ⟨i, hi, rfl⟩
  have h : ∀ i < 7, ¬ IsPalindrome (w0000011.eraseIdx i) := by decide
  exact h i hi

theorem w0000011_middle_move_losing :
    DeletesTo w0000011 w000011 ∧ w0000011.eraseIdx 3 = w000011 ∧ IsLosing w000011 :=
  ⟨⟨3, by decide, rfl⟩, rfl, w000011_losing⟩

/-- Hand verification of `000011`: deleting any of the first four `0`s leaves `00011`, which
replies by deleting a `0` to the losing word `0011`; deleting either `1` leaves `00001`, which
replies by deleting the `1` to the palindrome `0000`. -/
theorem w000011_reply_tree :
    (∀ i < 4, (w000011.eraseIdx i).eraseIdx 0 = w0011) ∧
    IsLosing w0011 ∧
    (∀ i, 4 ≤ i → i < 6 → IsPalindrome ((w000011.eraseIdx i).eraseIdx 4)) := by
  refine ⟨by decide, (length4_losing_iff rfl).mpr (Or.inl rfl), by decide⟩

/-- `001100011` (length 9) has balanced halves (`d_4 = 0`), profile `[0, -1, -2, -1, 0]` leaving
the band at `j = 2`, is winning, and its unique winning move deletes index `4`, `5`, or `6`
leaving the losing word `00110011`. -/
theorem w001100011_profile :
    profileDiff w001100011 0 = 0 ∧ profileDiff w001100011 1 = -1 ∧
    profileDiff w001100011 2 = -2 ∧ profileDiff w001100011 3 = -1 ∧
    profileDiff w001100011 4 = 0 := by
  decide

theorem w00110011_losing : IsLosing w00110011 :=
  (isLosing_iff_gameState w00110011).mpr examples_parts.2.2.1

theorem w001100011_winning : IsWinning w001100011 :=
  (isWinning_iff_gameState w001100011).mpr examples_parts.2.2.2.1

theorem w001100011_unique_winning_move :
    w001100011.eraseIdx 4 = w00110011 ∧
    w001100011.eraseIdx 5 = w00110011 ∧
    w001100011.eraseIdx 6 = w00110011 ∧
    ∀ u, DeletesTo w001100011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00110011) :=
  ⟨rfl, rfl, rfl, uniqueWinningMove_of_check rfl unique_parts.1⟩

/-- Figure 2 left: `0010100100001` (length 13) is losing, has `4` mismatched mirror pairs, and
has profile `[0, -1, -1, 0, 0, 1, 0]` touching both `-1` and `+1` while staying in `[-1, 1]`. -/
theorem w0010100100001_losing : IsLosing w0010100100001 :=
  (isLosing_iff_gameState w0010100100001).mpr examples_parts.2.2.2.2.2.1

theorem w0010100100001_profile :
    profileDiff w0010100100001 0 = 0 ∧ profileDiff w0010100100001 1 = -1 ∧
    profileDiff w0010100100001 2 = -1 ∧ profileDiff w0010100100001 3 = 0 ∧
    profileDiff w0010100100001 4 = 0 ∧ profileDiff w0010100100001 5 = 1 ∧
    profileDiff w0010100100001 6 = 0 := by
  decide

theorem w0010100100001_mismatches : mirrorMismatches w0010100100001 = 4 := by
  decide

/-- Figure 2 right: `0010010000011` (length 13) has balanced halves (`d_6 = 0`), profile
`[0, -1, -2, -1, -1, -1, 0]` reaching `-2` at `j = 2`, is winning, and its unique winning move
deletes index `3` or `4` (1-based letters 4 or 5) leaving losing `001010000011`. -/
theorem w0010010000011_profile :
    profileDiff w0010010000011 0 = 0 ∧ profileDiff w0010010000011 1 = -1 ∧
    profileDiff w0010010000011 2 = -2 ∧ profileDiff w0010010000011 3 = -1 ∧
    profileDiff w0010010000011 4 = -1 ∧ profileDiff w0010010000011 5 = -1 ∧
    profileDiff w0010010000011 6 = 0 := by
  decide

theorem w001010000011_losing : IsLosing w001010000011 :=
  (isLosing_iff_gameState w001010000011).mpr examples_parts.2.2.2.2.1

theorem w0010010000011_winning : IsWinning w0010010000011 :=
  (isWinning_iff_gameState w0010010000011).mpr examples_parts.2.2.2.2.2.2.1

theorem w0010010000011_unique_winning_move :
    w0010010000011.eraseIdx 3 = w001010000011 ∧
    w0010010000011.eraseIdx 4 = w001010000011 ∧
    ∀ u, DeletesTo w0010010000011 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w001010000011) :=
  ⟨rfl, rfl, uniqueWinningMove_of_check rfl unique_parts.2.1⟩

/-- Figure 3: `000100100000101` (length 15) has balanced halves (`d_7 = 0`), profile
`[0, -1, -1, -2, -1, -1, -1, 0]` reaching `-2` at `j = 3`, is winning, and its unique winning
move deletes index `4` or `5` (1-based letters 5 or 6) leaving losing `00010100000101`. -/
theorem w000100100000101_profile :
    profileDiff w000100100000101 0 = 0 ∧ profileDiff w000100100000101 1 = -1 ∧
    profileDiff w000100100000101 2 = -1 ∧ profileDiff w000100100000101 3 = -2 ∧
    profileDiff w000100100000101 4 = -1 ∧ profileDiff w000100100000101 5 = -1 ∧
    profileDiff w000100100000101 6 = -1 ∧ profileDiff w000100100000101 7 = 0 := by
  decide

theorem w00010100000101_losing : IsLosing w00010100000101 :=
  (isLosing_iff_gameState w00010100000101).mpr examples_parts.2.2.2.2.2.2.2.1

theorem w000100100000101_winning : IsWinning w000100100000101 :=
  (isWinning_iff_gameState w000100100000101).mpr examples_parts.2.2.2.2.2.2.2.2

theorem w000100100000101_unique_winning_move :
    w000100100000101.eraseIdx 4 = w00010100000101 ∧
    w000100100000101.eraseIdx 5 = w00010100000101 ∧
    ∀ u, DeletesTo w000100100000101 u → ((IsPalindrome u ∨ IsLosing u) ↔ u = w00010100000101) :=
  ⟨rfl, rfl, uniqueWinningMove_of_check rfl unique_parts.2.2⟩

end PalindromeGame
