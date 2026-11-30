/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic

/-!
# The Half-Weight Theorem (S2) and Its Corollaries (S3)

Unconditional pure-kernel Lean 4 proofs of:

- **Half-Weight Theorem, Odd Case (S2A):** Every binary word `w` of odd length `2k + 1` with
  `profileDiff w k ≠ 0` is winning; equivalently, every losing odd word has balanced halves
  (`profileDiff w k = 0`).
- **Half-Weight Theorem, Even Case (S2B):** Every binary word `w` of even length `2k` with
  `2 ≤ |profileDiff w k|` is losing; equivalently, every winning even word has
  `|profileDiff w k| ≤ 1`.
- **Scout's Parity Rule (S3a):** Every losing odd word has an even number of mismatched mirror
  pairs.
- **Exact Balanced-Word Counts & Binomial Upper Bounds (S3b):**
  - `losingCount (2k + 1) + 2 ^ (k + 1) ≤ 2 * Nat.choose (2k) k`
  - `winningCount (2k) ≤ 3 * Nat.choose (2k) k`
- **Asymptotic Density Vanishing (S3c):** Both the losing share at odd lengths and the winning
  share at even lengths decay as `O(1 / √k)` and tend to `0` as `k → ∞`.
-/

@[expose] public section

namespace PalindromeGame

open scoped BigOperators

/-! ### Helper lemmas on `eraseIdx`, `reverse`, and `profileDiff` -/

theorem eraseIdx_reverse {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (w.eraseIdx i).reverse = w.reverse.eraseIdx (w.length - 1 - i) := by
  have h1 : w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
    simp only [List.append_assoc, List.singleton_append]
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have h2 : w.eraseIdx i = w.take i ++ w.drop (i + 1) := List.eraseIdx_eq_take_drop_succ w i
  have hlen : (w.drop (i + 1)).length = w.length - 1 - i := by simp; omega
  calc (w.eraseIdx i).reverse
      = (w.drop (i + 1)).reverse ++ (w.take i).reverse := by rw [h2, List.reverse_append]
    _ = ((w.drop (i + 1)).reverse ++ [w[i]] ++ (w.take i).reverse).eraseIdx
          (w.drop (i + 1)).length := by
        simp [List.eraseIdx_append_of_length_le]
    _ = w.reverse.eraseIdx (w.length - 1 - i) := by
        rw [hlen]
        congr 1
        have hrev : w.reverse = (w.drop (i + 1)).reverse ++ [w[i]] ++ (w.take i).reverse := by
          conv_lhs => rw [h1]
          simp [List.append_assoc]
        rw [hrev]

theorem countOnes_eraseIdx {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (countOnes (w.eraseIdx i) : ℤ) + bitVal w[i] = (countOnes w : ℤ) := by
  have h1 : w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
    simp only [List.append_assoc, List.singleton_append]
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have h2 : w.eraseIdx i = w.take i ++ w.drop (i + 1) := List.eraseIdx_eq_take_drop_succ w i
  calc (countOnes (w.eraseIdx i) : ℤ) + bitVal w[i]
      = (countOnes (w.take i) : ℤ) + (countOnes (w.drop (i + 1)) : ℤ) +
          (countOnes [w[i]] : ℤ) := by
        rw [h2, countOnes_append, Nat.cast_add, countOnes_singleton]
    _ = (countOnes (w.take i ++ [w[i]] ++ w.drop (i + 1)) : ℤ) := by
        simp only [countOnes_append, Nat.cast_add]; ring
    _ = (countOnes w : ℤ) := by rw [← h1]

theorem profileDiff_append_eq {A B : List Bool} {k : ℕ}
    (hA : A.length = k) (hB : B.length = k) :
    profileDiff (A ++ B) k = (countOnes A : ℤ) - (countOnes B : ℤ) := by
  unfold profileDiff
  have hlen : (A ++ B).length = 2 * k := by simp [hA, hB]; omega
  have h1 : (A ++ B).take k = A := by rw [← hA, List.take_left]
  have h2 : (A ++ B).drop ((A ++ B).length - k) = B := by
    rw [hlen]
    have hk : 2 * k - k = k := by omega
    rw [hk, ← hA, List.drop_left]
  rw [h1, h2]

theorem profileDiff_mid_eq {A B : List Bool} {c : Bool} {k : ℕ}
    (hA : A.length = k) (hB : B.length = k) :
    profileDiff (A ++ [c] ++ B) k = (countOnes A : ℤ) - (countOnes B : ℤ) := by
  unfold profileDiff
  have hlen : (A ++ [c] ++ B).length = 2 * k + 1 := by simp [hA, hB]; omega
  have h1 : (A ++ [c] ++ B).take k = A := by
    rw [List.append_assoc, ← hA, List.take_left]
  have h2 : (A ++ [c] ++ B).drop ((A ++ [c] ++ B).length - k) = B := by
    rw [hlen]
    have hk : 2 * k + 1 - k = (A ++ [c]).length := by simp [hA]; omega
    rw [hk, List.drop_left]
  rw [h1, h2]

/-- Deleting any letter from an even-length word `w` of length `2k` (`k ≥ 1`) changes the
half-weight imbalance `d_k` by at most `1`. -/
theorem abs_profileDiff_eraseIdx_even_sub_le_one {w : List Bool} {k i : ℕ}
    (hw : w.length = 2 * k) (hk : 1 ≤ k) (hi : i < 2 * k) :
    |profileDiff (w.eraseIdx i) (k - 1) - profileDiff w k| ≤ 1 := by
  suffices hleft : ∀ (u : List Bool) (j : ℕ), u.length = 2 * k → j < k →
      |profileDiff (u.eraseIdx j) (k - 1) - profileDiff u k| ≤ 1 by
    by_cases hlt : i < k
    · exact hleft w i hw hlt
    · have hi' : 2 * k - 1 - i < k := by omega
      have hrev := hleft w.reverse (2 * k - 1 - i) (by simp [hw]) hi'
      have heq : w.reverse.eraseIdx (2 * k - 1 - i) = (w.eraseIdx i).reverse := by
        have := eraseIdx_reverse (w := w) (i := i) (by omega)
        simpa [hw] using this.symm
      rw [heq, profileDiff_reverse, profileDiff_reverse] at hrev
      have hneg : -profileDiff (w.eraseIdx i) (k - 1) - -profileDiff w k =
          -(profileDiff (w.eraseIdx i) (k - 1) - profileDiff w k) := by ring
      rw [hneg, abs_neg] at hrev
      exact hrev
  intro u j hu hj
  set A := u.take k
  set B := u.drop k
  have hA : A.length = k := by simp [A, hu]; omega
  have hB : B.length = k := by simp [B, hu]; omega
  have huAB : u = A ++ B := (List.take_append_drop k u).symm
  have hB_pos : 0 < B.length := by omega
  have hB_split : B = B[0] :: B.drop 1 := by
    simpa using (List.cons_getElem_drop_succ (l := B) (n := 0) (h := hB_pos)).symm
  have hA_erase : (A.eraseIdx j).length = k - 1 := by
    rw [List.length_eraseIdx_of_lt (by omega), hA]
  have hB_drop : (B.drop 1).length = k - 1 := by simp [hB]
  have herase : u.eraseIdx j = A.eraseIdx j ++ [B[0]] ++ B.drop 1 := by
    calc u.eraseIdx j
        = (A ++ B).eraseIdx j := by rw [huAB]
      _ = A.eraseIdx j ++ B := List.eraseIdx_append_of_lt_length (by omega) B
      _ = A.eraseIdx j ++ (B[0] :: B.drop 1) := by conv_lhs => rw [hB_split]
      _ = A.eraseIdx j ++ [B[0]] ++ B.drop 1 := by simp [List.append_assoc]
  have hdu : profileDiff u k = (countOnes A : ℤ) - (countOnes B : ℤ) := by
    conv_lhs => rw [huAB]
    exact profileDiff_append_eq hA hB
  have hdu' : profileDiff (u.eraseIdx j) (k - 1) =
      (countOnes (A.eraseIdx j) : ℤ) - (countOnes (B.drop 1) : ℤ) := by
    rw [herase]
    exact profileDiff_mid_eq hA_erase hB_drop
  have hcA : (countOnes (A.eraseIdx j) : ℤ) + bitVal A[j] = (countOnes A : ℤ) :=
    countOnes_eraseIdx (by omega)
  have hcB : (countOnes B : ℤ) = bitVal B[0] + (countOnes (B.drop 1) : ℤ) := by
    conv_lhs => rw [hB_split]
    exact countOnes_cons B[0] (B.drop 1)
  have hdiff : profileDiff (u.eraseIdx j) (k - 1) - profileDiff u k =
      bitVal B[0] - bitVal A[j] := by
    omega
  rw [hdiff]
  cases B[0] <;> cases A[j] <;> simp [bitVal]

/-! ### Simultaneous strong induction for the Half-Weight Theorem (S2) -/

private theorem halfWeight_odd_step_one_mid_true {k : ℕ}
    (ihEven : ∀ u : List Bool, u.length = 2 * k → 2 ≤ |profileDiff u k| → IsLosing u)
    {w : List Bool} (hw : w.length = 2 * k + 1)
    (hd : profileDiff w k = 1) (hmid : w[k]'(by omega) = true) :
    IsWinning w := by
  have hnp : ¬ IsPalindrome w :=
    not_isPalindrome_of_profileDiff_ne_zero (by rw [hd]; norm_num)
  set A := w.take k
  set B := w.drop (k + 1)
  have hA : A.length = k := by simp [A, hw]; omega
  have hB : B.length = k := by simp [B, hw]; omega
  have hwAB : w = A ++ [true] ++ B := by
    have hklt : k < w.length := by omega
    have h1 : w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
      simp only [List.append_assoc, List.singleton_append]
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    simpa [A, B, hmid] using h1
  have hABdiff : (countOnes A : ℤ) - (countOnes B : ℤ) = 1 := by
    rw [← profileDiff_mid_eq hA hB (c := true), ← hwAB, hd]
  by_cases hA0 : ∃ b ∈ A, b = false
  · rcases hA0 with ⟨b, hbA, rfl⟩
    rw [List.mem_iff_getElem] at hbA
    rcases hbA with ⟨i, hiA, hAi⟩
    have hm : DeletesTo w ((A.eraseIdx i ++ [true]) ++ B) := by
      rw [deletesTo_iff_exists_split]
      refine ⟨A.take i, false, A.drop (i + 1) ++ [true] ++ B, ?_, ?_⟩
      · have hAs : A = A.take i ++ [false] ++ A.drop (i + 1) := by
          have hstep : A[i] :: A.drop (i + 1) = A.drop i := List.cons_getElem_drop_succ
          rw [hAi] at hstep
          simp only [List.append_assoc, List.singleton_append]
          rw [hstep, List.take_append_drop]
        conv_lhs => rw [hwAB, hAs]
        simp [List.append_assoc]
      · have hAe : A.eraseIdx i = A.take i ++ A.drop (i + 1) := List.eraseIdx_eq_take_drop_succ A i
        rw [hAe]
        simp [List.append_assoc]
    have hlen1 : (A.eraseIdx i ++ [true]).length = k := by
      rw [List.length_append, List.length_eraseIdx_of_lt hiA, hA]
      simp; omega
    have hcAe : (countOnes (A.eraseIdx i) : ℤ) = (countOnes A : ℤ) := by
      have := countOnes_eraseIdx hiA
      rw [hAi] at this
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte, add_zero] at this
      exact this
    have hd' : profileDiff ((A.eraseIdx i ++ [true]) ++ B) k = 2 := by
      rw [profileDiff_append_eq hlen1 hB, countOnes_append, Nat.cast_add, hcAe,
        countOnes_singleton]
      simp [bitVal]
      omega
    have hl' : IsLosing ((A.eraseIdx i ++ [true]) ++ B) :=
      ihEven _ (by rw [List.length_append, hlen1, hB]; omega) (by rw [hd']; norm_num)
    exact isWinning_of_move hnp hm (Or.inr hl')
  · push Not at hA0
    have hAall : ∀ b ∈ A, b = true := fun b hb => by
      cases b with
      | false => exact absurd rfl (hA0 false hb)
      | true => rfl
    have hcA : countOnes A = k := by rw [← hA]; exact (countOnes_eq_length_iff A).mpr hAall
    have hcB : countOnes B = k - 1 := by omega
    have hB_not_all : ¬ (∀ b ∈ B, b = true) := by
      intro hall
      have := (countOnes_eq_length_iff B).mpr hall
      omega
    push Not at hB_not_all
    rcases hB_not_all with ⟨b, hbB, hbf⟩
    have hb_eq : b = false := by
      cases b
      · rfl
      · exact absurd rfl hbf
    subst hb_eq
    rw [List.mem_iff_getElem] at hbB
    rcases hbB with ⟨j, hjB, hBj⟩
    have hm : DeletesTo w (A ++ [true] ++ B.eraseIdx j) := by
      rw [deletesTo_iff_exists_split]
      refine ⟨A ++ [true] ++ B.take j, false, B.drop (j + 1), ?_, ?_⟩
      · have hBs : B = B.take j ++ [false] ++ B.drop (j + 1) := by
          have hstep : B[j] :: B.drop (j + 1) = B.drop j := List.cons_getElem_drop_succ
          rw [hBj] at hstep
          simp only [List.append_assoc, List.singleton_append]
          rw [hstep, List.take_append_drop]
        conv_lhs => rw [hwAB, hBs]
        simp [List.append_assoc]
      · have hBe : B.eraseIdx j = B.take j ++ B.drop (j + 1) := List.eraseIdx_eq_take_drop_succ B j
        rw [hBe]
        simp [List.append_assoc]
    have hcBe : countOnes (B.eraseIdx j) = (B.eraseIdx j).length := by
      have h1 := countOnes_eraseIdx hjB
      rw [hBj] at h1
      simp [bitVal] at h1
      rw [List.length_eraseIdx_of_lt hjB, hB]
      omega
    have hBeall : ∀ x ∈ B.eraseIdx j, x = true := (countOnes_eq_length_iff _).mp hcBe
    have hall : ∀ x ∈ A ++ [true] ++ B.eraseIdx j, x = true := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hxA | rfl) | hxB
      · exact hAall x hxA
      · rfl
      · exact hBeall x hxB
    have hrep : A ++ [true] ++ B.eraseIdx j =
        List.replicate (A ++ [true] ++ B.eraseIdx j).length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hpal : IsPalindrome (A ++ [true] ++ B.eraseIdx j) := by
      rw [hrep]
      exact isPalindrome_replicate _ true
    exact isWinning_of_move hnp hm (Or.inl hpal)

private theorem halfWeight_both (n : ℕ) :
    (∀ w : List Bool, w.length = n → ∀ k, n = 2 * k + 1 → profileDiff w k ≠ 0 → IsWinning w) ∧
    (∀ w : List Bool, w.length = n → ∀ k, n = 2 * k → 2 ≤ |profileDiff w k| → IsLosing w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro w hlen k hn hd
      have hnp : ¬ IsPalindrome w := not_isPalindrome_of_profileDiff_ne_zero hd
      have ihEven : ∀ u : List Bool, u.length = 2 * k → 2 ≤ |profileDiff u k| → IsLosing u :=
        fun u hu hdu => (ih (2 * k) (by omega)).2 u hu k rfl hdu
      by_cases hge2 : 2 ≤ |profileDiff w k|
      · set A := w.take k
        set B := w.drop (k + 1)
        have hA : A.length = k := by simp [A, hlen, hn]; omega
        have hB : B.length = k := by simp [B, hlen, hn]; omega
        have hm : DeletesTo w (A ++ B) := by
          refine ⟨k, by omega, ?_⟩
          exact (List.eraseIdx_eq_take_drop_succ w k).symm
        have hd' : profileDiff (A ++ B) k = profileDiff w k := by
          have hklt : k < w.length := by omega
          have hwAB : w = A ++ [w[k]] ++ B := by
            simp only [A, B, List.append_assoc, List.singleton_append]
            rw [List.cons_getElem_drop_succ, List.take_append_drop]
          rw [profileDiff_append_eq hA hB]
          conv_rhs => rw [hwAB]
          exact (profileDiff_mid_eq hA hB).symm
        have hl' : IsLosing (A ++ B) :=
          ihEven (A ++ B) (by simp [hA, hB]; omega) (by rw [hd']; exact hge2)
        exact isWinning_of_move hnp hm (Or.inr hl')
      · suffices hone : ∀ u : List Bool, u.length = 2 * k + 1 → profileDiff u k = 1 →
            IsWinning u by
          have hlt2 : |profileDiff w k| < 2 := by omega
          have habs := abs_lt.mp hlt2
          have h1or : profileDiff w k = 1 ∨ profileDiff w k = -1 := by omega
          rcases h1or with h1 | hm1
          · exact hone w (by omega) h1
          · rw [← isWinning_complement]
            exact hone (complement w) (by simp [hlen, hn]) (by rw [profileDiff_complement, hm1]; rfl)
        intro u hu hd1
        cases hmid : u[k]'(by omega) with
        | true => exact halfWeight_odd_step_one_mid_true ihEven hu hd1 hmid
        | false =>
          rw [← isWinning_reverse, ← isWinning_complement]
          have hlen' : (complement u.reverse).length = 2 * k + 1 := by simp [hu]
          have hd' : profileDiff (complement u.reverse) k = 1 := by
            rw [profileDiff_complement, profileDiff_reverse, hd1]; ring
          have hmid' : (complement u.reverse)[k]'(by omega) = true := by
            unfold complement
            rw [List.getElem_map, List.getElem_reverse]
            have hidx : u.length - 1 - k = k := by omega
            simp [hidx, hmid]
          exact halfWeight_odd_step_one_mid_true ihEven hlen' hd' hmid'
    · intro w hlen k hn hd
      have hnp : ¬ IsPalindrome w :=
        not_isPalindrome_of_profileDiff_ne_zero (fun h0 => by rw [h0] at hd; norm_num at hd)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hkzero : k = 0 := by omega
        subst hkzero
        rw [profileDiff_zero] at hd
        norm_num at hd
      rw [isLosing_iff]
      refine ⟨hnp, fun w' hm => ?_⟩
      rcases hm with ⟨i, hi, rfl⟩
      have hstep := abs_profileDiff_eraseIdx_even_sub_le_one (w := w) (k := k) (i := i)
        (by omega) hk1 (by omega)
      have hne : profileDiff (w.eraseIdx i) (k - 1) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hstep
        omega
      have hlen' : (w.eraseIdx i).length = 2 * (k - 1) + 1 := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      exact (ih (2 * (k - 1) + 1) (by omega)).1 (w.eraseIdx i) hlen' (k - 1) rfl hne

/-- **Half-Weight Theorem, Odd Case (S2A):** Every binary word of odd length `2k + 1` whose two
halves have different numbers of `1`s (`profileDiff w k ≠ 0`) is winning. -/
theorem halfWeight_odd_winning {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hd : profileDiff w k ≠ 0) :
    IsWinning w :=
  (halfWeight_both (2 * k + 1)).1 w hw k rfl hd

/-- **Half-Weight Theorem, Odd Losing Form (S2A):** Every losing word of odd length `2k + 1`
has balanced halves (`profileDiff w k = 0`). -/
theorem halfWeight_odd_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    profileDiff w k = 0 := by
  by_contra hne
  exact hl.2 (halfWeight_odd_winning hw hne)

/-- **Half-Weight Theorem, Even Case (S2B):** Every binary word of even length `2k` whose two
halves differ in `1`-count by `2` or more (`2 ≤ |profileDiff w k|`) is losing. -/
theorem halfWeight_even_losing {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k) (hd : 2 ≤ |profileDiff w k|) :
    IsLosing w :=
  (halfWeight_both (2 * k)).2 w hw k rfl hd

/-- **Half-Weight Theorem, Even Winning Form (S2B):** Every winning word of even length `2k`
has `|profileDiff w k| ≤ 1`. -/
theorem halfWeight_even_winning {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k) (hwin : IsWinning w) :
    |profileDiff w k| ≤ 1 := by
  by_contra hgt
  exact (halfWeight_even_losing hw (by omega)).2 hwin

/-! ### Corollaries of the Half-Weight Theorem (S3) -/

/-- **Scout's Parity Rule (S3a):** Every losing binary word of odd length has an even number of
mismatched mirror pairs. -/
theorem losing_odd_even_mismatches {w : List Bool} {k : ℕ}
    (hw : w.length = 2 * k + 1) (hl : IsLosing w) :
    Even (mirrorMismatches w) := by
  have hd : profileDiff w k = 0 := halfWeight_odd_losing hw hl
  have hmod := profileDiff_half_modEq_mirrorMismatches w
  have hdiv : w.length / 2 = k := by omega
  rw [hdiv, hd] at hmod
  have h2 : (2 : ℤ) ∣ (mirrorMismatches w : ℤ) := by
    rw [Int.ModEq, Int.zero_emod] at hmod
    exact Int.dvd_of_emod_eq_zero hmod
  have h2nat : 2 ∣ mirrorMismatches w := Int.ofNat_dvd.mp h2
  rcases h2nat with ⟨m, hm⟩
  exact ⟨m, by omega⟩

/-! ### Exact balanced-word counts and binomial upper bounds (S3b) -/

/-- Map an even-length word `v : Fin (2k) → Bool` to the subset of positions where the left half
is `1` (`true`) or the right half is `0` (`false`). Its cardinality is `k + profileDiff v k`. -/
def halfShiftSet {k : ℕ} (v : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i => if i.val < k then v i = true else v i = false

theorem halfShiftSet_bijective (k : ℕ) :
    Function.Bijective (halfShiftSet (k := k)) := by
  constructor
  · intro u v huv
    funext i
    have hmem : i ∈ halfShiftSet u ↔ i ∈ halfShiftSet v := by rw [huv]
    simp only [halfShiftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    split_ifs at hmem
    · cases hu : u i <;> cases hv : v i <;> simp_all
    · cases hu : u i <;> cases hv : v i <;> simp_all
  · intro S
    refine ⟨fun i => if i.val < k then decide (i ∈ S) else decide (i ∉ S), ?_⟩
    ext i
    simp only [halfShiftSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp

private theorem countOnes_ofFn {n : ℕ} (f : Fin n → Bool) :
    countOnes (List.ofFn f) = (Finset.univ.filter fun i : Fin n => f i = true).card := by
  induction n with
  | zero => simp [countOnes]
  | succ m ih =>
    rw [List.ofFn_succ]
    have hcons : countOnes (f 0 :: List.ofFn (fun i : Fin m => f i.succ)) =
        (if f 0 = true then 1 else 0) + countOnes (List.ofFn (fun i : Fin m => f i.succ)) := by
      unfold countOnes
      cases h0 : f 0
      · simp
      · simp; omega
    rw [hcons, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

private theorem countZeros_ofFn {n : ℕ} (f : Fin n → Bool) :
    countZeros (List.ofFn f) = (Finset.univ.filter fun i : Fin n => f i = false).card := by
  have h1 := countOnes_add_countZeros (List.ofFn f)
  rw [List.length_ofFn, countOnes_ofFn] at h1
  have hpart : (Finset.univ.filter fun i : Fin n => f i = true).card +
      (Finset.univ.filter fun i : Fin n => f i = false).card = n := by
    have hcompl : (Finset.univ.filter fun i : Fin n => f i = false) =
        (Finset.univ.filter fun i : Fin n => ¬ (f i = true)) := by
      ext i; cases f i <;> simp
    rw [hcompl, Finset.card_filter_add_card_filter_not]
    simp
  omega

theorem halfShiftSet_card_eq {k : ℕ} (v : Fin (2 * k) → Bool) :
    ((halfShiftSet v).card : ℤ) = (k : ℤ) + profileDiff (List.ofFn v) k := by
  set L : Fin k → Bool := fun i => v ⟨i.val, by omega⟩
  set R : Fin k → Bool := fun i => v ⟨k + i.val, by omega⟩
  have hof : List.ofFn v = List.ofFn L ++ List.ofFn R := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    rw [List.getElem_ofFn]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn, R]
      congr 1; ext; dsimp; omega
  have hpd : profileDiff (List.ofFn v) k =
      (countOnes (List.ofFn L) : ℤ) - (countOnes (List.ofFn R) : ℤ) := by
    rw [hof]
    exact profileDiff_append_eq (List.length_ofFn) (List.length_ofFn)
  have hsplit : halfShiftSet v =
      (Finset.univ.filter fun i : Fin (2 * k) => i.val < k ∧ v i = true) ∪
      (Finset.univ.filter fun i : Fin (2 * k) => ¬ (i.val < k) ∧ v i = false) := by
    ext i
    simp only [halfShiftSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.val < k <;> simp [h]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (2 * k) => i.val < k ∧ v i = true)
      (Finset.univ.filter fun i : Fin (2 * k) => ¬ (i.val < k) ∧ v i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; exact h2.1 h1.1
  have hc1 : (Finset.univ.filter fun i : Fin (2 * k) => i.val < k ∧ v i = true).card =
      countOnes (List.ofFn L) := by
    rw [countOnes_ofFn]
    refine Finset.card_bij (fun (i : Fin (2 * k)) (hi : i ∈ _) =>
      (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hi ⊢
      exact hi.2
    · intro a ha b hb hab
      have hval : a.val = b.val := congrArg (Fin.val : Fin k → ℕ) hab
      exact Fin.ext hval
    · intro j hj
      refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hj ⊢
      exact ⟨j.isLt, hj⟩
  have hc2 : (Finset.univ.filter fun i : Fin (2 * k) => ¬ (i.val < k) ∧ v i = false).card =
      countZeros (List.ofFn R) := by
    rw [countZeros_ofFn]
    refine Finset.card_bij (fun (i : Fin (2 * k)) (hi : i ∈ _) =>
      (⟨i.val - k, by have := i.isLt; have := (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hi ⊢
      have heq : (⟨k + (i.val - k), by omega⟩ : Fin (2 * k)) = i := by ext; dsimp; omega
      simpa [heq] using hi.2
    · intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2.1
      have hnb := (Finset.mem_filter.mp hb).2.1
      have hval := congrArg Fin.val hab
      dsimp at hval
      ext; omega
    · intro j hj
      refine ⟨⟨k + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hj ⊢
      exact ⟨by omega, hj⟩
  have hsum := countOnes_add_countZeros (List.ofFn R)
  rw [List.length_ofFn] at hsum
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2, hpd]
  omega

theorem card_even_with_profileDiff (k : ℕ) (t : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * k) → Bool =>
      profileDiff (List.ofFn v) k = (t : ℤ) - (k : ℤ)).card = Nat.choose (2 * k) t := by
  have hbij := halfShiftSet_bijective k
  have hcard : (Finset.univ.filter fun v : Fin (2 * k) → Bool =>
      (halfShiftSet v).card = t).card =
      (Finset.powersetCard t (Finset.univ : Finset (Fin (2 * k)))).card := by
    refine Finset.card_bij (fun v _ => halfShiftSet v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro a _ b _ hab
      exact hbij.1 hab
    · intro S hS
      rcases hbij.2 S with ⟨v, rfl⟩
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs := halfShiftSet_card_eq v
  omega

/-- Exact count of odd-length words of length `2k + 1` with balanced halves (`d_k = 0`):
precisely `2 * Nat.choose (2 * k) k`. -/
theorem card_balanced_odd (k : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      profileDiff (List.ofFn v) k = 0).card = 2 * Nat.choose (2 * k) k := by
  let splitWord : (Fin (2 * k + 1) → Bool) → Bool × (Fin (2 * k) → Bool) := fun v =>
    (v ⟨k, by omega⟩, fun i => if i.val < k then v ⟨i.val, by omega⟩ else v ⟨i.val + 1, by omega⟩)
  have hpd_eq : ∀ v : Fin (2 * k + 1) → Bool,
      profileDiff (List.ofFn v) k = profileDiff (List.ofFn (splitWord v).2) k := by
    intro v
    set A : List Bool := List.ofFn (fun i : Fin k => v ⟨i.val, by omega⟩)
    set B : List Bool := List.ofFn (fun i : Fin k => v ⟨k + 1 + i.val, by omega⟩)
    have hv : List.ofFn v = A ++ [v ⟨k, by omega⟩] ++ B := by
      apply List.ext_getElem (by simp [A, B]; omega)
      intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases h1 : i < k
      · rw [List.getElem_append_left (by simp [A]; omega),
            List.getElem_append_left (by simp [A]; omega), List.getElem_ofFn]
      · by_cases h2 : i = k
        · subst h2
          rw [List.getElem_append_left (by simp [A]), List.getElem_append_right (by simp [A])]
          simp [A]
        · rw [List.getElem_append_right (by simp [A]; omega)]
          simp only [List.length_append, List.length_ofFn, List.length_singleton, A, B,
            List.getElem_ofFn]
          congr 1; ext; dsimp; omega
    have hs : List.ofFn (splitWord v).2 = A ++ B := by
      apply List.ext_getElem (by simp [A, B]; omega)
      intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases h1 : i < k
      · rw [List.getElem_append_left (by simp [A, h1]), List.getElem_ofFn]
        simp [splitWord, h1]
      · rw [List.getElem_append_right (by simp [A]; omega), List.getElem_ofFn]
        simp only [List.length_ofFn, A, splitWord, h1, ↓reduceIte]
        congr 1; ext; dsimp; omega
    rw [hv, hs, profileDiff_mid_eq (List.length_ofFn) (List.length_ofFn),
      profileDiff_append_eq (List.length_ofFn) (List.length_ofFn)]
  have hcard : (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      profileDiff (List.ofFn v) k = 0).card =
      ((Finset.univ : Finset Bool) ×ˢ
        (Finset.univ.filter fun u : Fin (2 * k) → Bool =>
          profileDiff (List.ofFn u) k = 0)).card := by
    refine Finset.card_bij (fun v _ => splitWord v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      rw [← hpd_eq v]
      exact hv
    · intro v1 _ v2 _ heq
      have hmid : v1 ⟨k, by omega⟩ = v2 ⟨k, by omega⟩ := congrArg Prod.fst heq
      have hrest := congrArg Prod.snd heq
      funext i
      by_cases h1 : i.val < k
      · have := congrFun hrest ⟨i.val, by omega⟩
        simpa [splitWord, h1] using this
      · by_cases h2 : i.val = k
        · have hi : i = ⟨k, by omega⟩ := Fin.ext h2
          rw [hi, hmid]
        · have := congrFun hrest ⟨i.val - 1, by omega⟩
          have hnot : ¬ (i.val - 1 < k) := by omega
          have hadd : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * k + 1)) = i := by ext; dsimp; omega
          simpa [splitWord, hnot, hadd] using this
    · intro p hp
      rcases p with ⟨c, u⟩
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      let v : Fin (2 * k + 1) → Bool := fun i =>
        if h1 : i.val < k then u ⟨i.val, by omega⟩
        else if h2 : i.val = k then c
        else u ⟨i.val - 1, by have := i.isLt; omega⟩
      have hsp : splitWord v = (c, u) := by
        refine Prod.ext (by simp [splitWord, v]) (funext fun i => ?_)
        by_cases h1 : i.val < k
        · simp [splitWord, v, h1]
        · have h2 : ¬ (i.val + 1 < k) := by omega
          have h3 : i.val + 1 ≠ k := by omega
          simp [splitWord, v, h1, h2, h3]
      refine ⟨v, ?_, hsp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpd_eq v, hsp]
      exact hp
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have h0 := card_even_with_profileDiff k k
  rw [sub_self] at h0
  rw [h0]

/-- Exact count of palindromes of odd length `2k + 1` is `2 ^ (k + 1)`. -/
theorem card_palindromes_odd (k : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      IsPalindrome (List.ofFn v)).card = 2 ^ (k + 1) := by
  have hcard : (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool =>
      IsPalindrome (List.ofFn v)).card = (Finset.univ : Finset (Fin (k + 1) → Bool)).card := by
    refine Finset.card_bij (fun (v : Fin (2 * k + 1) → Bool) _ =>
      fun i : Fin (k + 1) => v ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v1 hv1 v2 hv2 heq
      have hp1 : IsPalindrome (List.ofFn v1) := (Finset.mem_filter.mp hv1).2
      have hp2 : IsPalindrome (List.ofFn v2) := (Finset.mem_filter.mp hv2).2
      funext i
      by_cases h : i.val < k + 1
      · exact congrFun heq ⟨i.val, h⟩
      · have hmirror : 2 * k - i.val < k + 1 := by omega
        have heqM := congrFun heq ⟨2 * k - i.val, hmirror⟩
        have hpal1 : v1 i = v1 ⟨2 * k - i.val, by omega⟩ := by
          have := congrArg (fun l : List Bool => l[i.val]?) hp1
          rw [List.getElem?_ofFn, List.getElem?_reverse (by simp; omega), List.getElem?_ofFn] at this
          simp only [List.length_ofFn, i.isLt, ↓reduceDIte] at this
          have hidx : 2 * k + 1 - 1 - i.val = 2 * k - i.val := by omega
          simp only [hidx, (by omega : 2 * k - i.val < 2 * k + 1), ↓reduceDIte,
            Option.some.injEq] at this
          exact this
        have hpal2 : v2 i = v2 ⟨2 * k - i.val, by omega⟩ := by
          have := congrArg (fun l : List Bool => l[i.val]?) hp2
          rw [List.getElem?_ofFn, List.getElem?_reverse (by simp; omega), List.getElem?_ofFn] at this
          simp only [List.length_ofFn, i.isLt, ↓reduceDIte] at this
          have hidx : 2 * k + 1 - 1 - i.val = 2 * k - i.val := by omega
          simp only [hidx, (by omega : 2 * k - i.val < 2 * k + 1), ↓reduceDIte,
            Option.some.injEq] at this
          exact this
        rw [hpal1, hpal2]
        exact heqM
    · intro half _
      let v : Fin (2 * k + 1) → Bool := fun i =>
        if h : i.val < k + 1 then half ⟨i.val, h⟩ else half ⟨2 * k - i.val, by omega⟩
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold IsPalindrome
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
        simp only [List.length_ofFn, v]
        have hsub : 2 * k + 1 - 1 - i = 2 * k - i := by omega
        by_cases h1 : i < k + 1
        · by_cases h2 : 2 * k - i < k + 1
          · have hik : i = k := by omega
            subst hik
            have h2i : 2 * i - i = i := by omega
            have hlti : i < i + 1 := by omega
            simp only [hsub, h2i, hlti, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte, hsub, h2]
            congr 1; ext; dsimp; omega
        · have h2 : 2 * k - i < k + 1 := by omega
          simp only [h1, ↓reduceDIte, hsub, h2]
      · funext i
        have hilt : i.val < k + 1 := i.isLt
        simp only [v, hilt, ↓reduceDIte]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Sharp odd-length upper bound from the half-weight theorem:
`P(2k + 1) + 2 ^ (k + 1) ≤ 2 * C(2k, k)`. -/
theorem losingCount_odd_add_pal_le (k : ℕ) :
    losingCount (2 * k + 1) + 2 ^ (k + 1) ≤ 2 * Nat.choose (2 * k) k := by
  rw [← card_balanced_odd k, ← card_palindromes_odd k]
  unfold losingCount
  have hdisj : Disjoint
      (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool => IsLosing (List.ofFn v))
      (Finset.univ.filter fun v : Fin (2 * k + 1) → Bool => IsPalindrome (List.ofFn v)) := by
    rw [Finset.disjoint_filter]
    intro v _ hl hp
    exact hl.1 hp
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hl | hp
  · exact halfWeight_odd_losing List.length_ofFn hl
  · exact profileDiff_of_isPalindrome hp k

/-- Odd-length binomial upper bound from the half-weight theorem:
`P(2k + 1) ≤ 2 * C(2k, k)`. -/
theorem losingCount_odd_le_two_choose (k : ℕ) :
    losingCount (2 * k + 1) ≤ 2 * Nat.choose (2 * k) k :=
  le_trans (Nat.le_add_right _ _) (losingCount_odd_add_pal_le k)

/-- Even-length binomial upper bound from the half-weight theorem:
`N(2k) ≤ 3 * C(2k, k)`. -/
theorem winningCount_even_le_three_choose (k : ℕ) :
    winningCount (2 * k) ≤ 3 * Nat.choose (2 * k) k := by
  unfold winningCount
  set S0 := Finset.univ.filter fun v : Fin (2 * k) → Bool => profileDiff (List.ofFn v) k = 0
  set Sp := Finset.univ.filter fun v : Fin (2 * k) → Bool => profileDiff (List.ofFn v) k = 1
  set Sm := Finset.univ.filter fun v : Fin (2 * k) → Bool => profileDiff (List.ofFn v) k = -1
  have hsub : (Finset.univ.filter fun v : Fin (2 * k) → Bool => IsWinning (List.ofFn v)) ⊆
      S0 ∪ Sp ∪ Sm := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hle := abs_le.mp (halfWeight_even_winning List.length_ofFn hv)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, Sp, Sm]
    omega
  have hc0 : S0.card = Nat.choose (2 * k) k := by
    have := card_even_with_profileDiff k k
    simpa [S0] using this
  have hcp : Sp.card = Nat.choose (2 * k) (k + 1) := by
    have := card_even_with_profileDiff k (k + 1)
    have heq : ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by omega
    rw [heq] at this
    exact this
  have hcm : Sm.card ≤ Nat.choose (2 * k) k := by
    cases k with
    | zero =>
      have : Sm = ∅ := by
        ext v; simp [Sm, profileDiff_zero]
      simp [this]
    | succ m =>
      have := card_even_with_profileDiff (m + 1) m
      have heq : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by omega
      rw [heq] at this
      rw [this]
      simpa [Nat.mul_div_right (m + 1) (by decide : 0 < 2)] using
        Nat.choose_le_middle m (2 * (m + 1))
  have hcp_le : Nat.choose (2 * k) (k + 1) ≤ Nat.choose (2 * k) k := by
    simpa [Nat.mul_div_right k (by decide : 0 < 2)] using Nat.choose_le_middle (k + 1) (2 * k)
  calc (Finset.univ.filter fun v : Fin (2 * k) → Bool => IsWinning (List.ofFn v)).card
      ≤ (S0 ∪ Sp ∪ Sm).card := Finset.card_le_card hsub
    _ ≤ (S0 ∪ Sp).card + Sm.card := Finset.card_union_le _ _
    _ ≤ S0.card + Sp.card + Sm.card := by have := Finset.card_union_le S0 Sp; omega
    _ ≤ 3 * Nat.choose (2 * k) k := by omega

/-! ### Central binomial bound and asymptotic share tending to 0 (S3c) -/

private theorem centralBinom_succ_mul (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k = (k + 1) * Nat.choose (2 * k + 2) (k + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * k + 1) k
    linarith
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = (k + 1) * Nat.choose (2 * k + 1) (k + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * k) k
    linarith
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at this
    exact this
  have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2k2]
  nlinarith

/-- Elementary central binomial inequality:
`(2k + 1) * C(2k, k)^2 ≤ (4^k)^2` for every `k : ℕ`. -/
theorem centralBinom_sq_le (k : ℕ) :
    (2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hrec := centralBinom_succ_mul m
    have hstep : (2 * (m + 1) + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 ≤
        ((m + 1) * 4 ^ (m + 1)) ^ 2 := by
      rw [hrec]
      have h1 : (2 * (m + 1) + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 =
          4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
        ring
      have h2 : 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) ≤
          4 * (2 * m + 3) * (2 * m + 1) * (4 ^ m) ^ 2 :=
        Nat.mul_le_mul_left _ ih
      have h3 : (2 * m + 3) * (2 * m + 1) ≤ (2 * m + 2) ^ 2 := by nlinarith
      have h4 : 4 * (2 * m + 3) * (2 * m + 1) * (4 ^ m) ^ 2 ≤
          4 * (2 * m + 2) ^ 2 * (4 ^ m) ^ 2 := by
        have := Nat.mul_le_mul_left 4 h3
        have := Nat.mul_le_mul_right ((4 ^ m) ^ 2) this
        linarith
      have h5 : 4 * (2 * m + 2) ^ 2 * (4 ^ m) ^ 2 = ((m + 1) * 4 ^ (m + 1)) ^ 2 := by
        rw [pow_succ]
        ring
      omega
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * (4 ^ (m + 1)) ^ 2 := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Explicit `O(1 / √k)` upper bound on the central binomial probability `C(2k, k) / 4^k`. -/
theorem centralBinom_div_pow_le (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) := by
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hposS : (0 : ℝ) < Real.sqrt (2 * k + 1 : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos4 hposS, one_mul]
  have hsq_nat : ((2 * k + 1 : ℕ) : ℝ) * ((Nat.choose (2 * k) k : ℕ) : ℝ) ^ 2 ≤
      ((4 ^ k : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast centralBinom_sq_le k
  have hsq : (Nat.choose (2 * k) k * Real.sqrt (2 * k + 1 : ℝ)) ^ 2 ≤ ((4 : ℝ) ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast at hsq_nat ⊢
    linarith
  have hnn1 : 0 ≤ (Nat.choose (2 * k) k : ℝ) * Real.sqrt (2 * k + 1 : ℝ) := by positivity
  have hnn2 : 0 ≤ (4 : ℝ) ^ k := by positivity
  nlinarith

/-- Explicit `O(1 / √k)` upper bound on the odd-length losing share `P(2k + 1) / 2^(2k + 1)`. -/
theorem losingShare_odd_le (k : ℕ) :
    (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) := by
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have hle : (losingCount (2 * k + 1) : ℝ) ≤ 2 * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast losingCount_odd_le_two_choose k
  calc (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1)
      ≤ (2 * (Nat.choose (2 * k) k : ℝ)) / (2 * (4 : ℝ) ^ k) := by
        rw [hpow]
        exact div_le_div_of_nonneg_right hle (by positivity)
    _ = (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by
        rw [mul_div_mul_left _ _ (by norm_num)]
    _ ≤ 1 / Real.sqrt (2 * k + 1 : ℝ) := centralBinom_div_pow_le k

/-- Explicit `O(1 / √k)` upper bound on the even-length winning share `N(2k) / 2^(2k)`. -/
theorem winningShare_even_le (k : ℕ) :
    (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 3 / Real.sqrt (2 * k + 1 : ℝ) := by
  have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]; norm_num
  have hle : (winningCount (2 * k) : ℝ) ≤ 3 * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast winningCount_even_le_three_choose k
  calc (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k)
      ≤ (3 * (Nat.choose (2 * k) k : ℝ)) / (4 : ℝ) ^ k := by
        rw [hpow]
        exact div_le_div_of_nonneg_right hle (by positivity)
    _ = 3 * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by ring
    _ ≤ 3 * (1 / Real.sqrt (2 * k + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (centralBinom_div_pow_le k) (by norm_num)
    _ = 3 / Real.sqrt (2 * k + 1 : ℝ) := by ring

private theorem tendsto_inv_sqrt_two_mul_add_one :
    Filter.Tendsto (fun k : ℕ => 1 / Real.sqrt (2 * (k : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    exact ⟨N, fun n hn => by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith⟩
  have h2 : Filter.Tendsto (fun k : ℕ => Real.sqrt (2 * (k : ℝ) + 1)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h1) (max b 0 ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have hle := hN n hn
    have hmax : b ≤ max b 0 := le_max_left _ _
    have hsq : max b 0 ≤ Real.sqrt (2 * (n : ℝ) + 1) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hle
    linarith
  have hcomp := tendsto_inv_atTop_zero.comp h2
  convert hcomp using 1
  ext k
  simp [one_div]

/-- **Asymptotic P-Share Vanishing (S3c):** The fraction of losing binary words of odd length
`2k + 1` tends to `0` as `k → ∞`. -/
theorem losingShare_odd_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (losingCount (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => by positivity) losingShare_odd_le tendsto_inv_sqrt_two_mul_add_one

/-- **Asymptotic N-Share Vanishing (S3c):** The fraction of winning binary words of even length
`2k` tends to `0` as `k → ∞`. -/
theorem winningShare_even_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => (winningCount (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k))
      Filter.atTop (nhds 0) := by
  have h3 : Filter.Tendsto (fun k : ℕ => 3 / Real.sqrt (2 * (k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_sqrt_two_mul_add_one.const_mul 3
    rw [mul_zero] at h
    convert h using 1
    ext k
    ring
  exact squeeze_zero (fun _ => by positivity) winningShare_even_le h3

end PalindromeGame
