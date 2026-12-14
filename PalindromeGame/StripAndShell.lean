/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.Defs

import Mathlib.Tactic

/-!
# The Strip Lemma, Exact Recurrence, Conjecture Reduction, and Shell Invariance

Unconditional pure-kernel Lean 4 proofs of:

- **The Strip (Wrapper) Lemma:** Adding the same letter `a` at both ends of a binary word `w`
  preserves palindrome, winning, and losing status:
  `IsWinning (a :: w ++ [a]) ↔ IsWinning w` and `IsLosing (a :: w ++ [a]) ↔ IsLosing w`.
- **Profile Shift Under Wrapping:** `profileDiff (a :: w ++ [a]) (j + 1) = profileDiff w j`.
- **Iterated Shell Invariance:** For any prefix `X` and core `w`,
  `IsLosing (X ++ w ++ X.reverse) ↔ IsLosing w` (and likewise for `IsWinning` / `IsPalindrome`).
- **Exact Recurrence:** For all `L ≥ 2`, `losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L`,
  plus the telescoping formula for `losingCount (2 * k + 1)`.
- **Conjecture Reduction to End-Differing Words:** `PalindromeProfileConjecture` holds for all
  odd-length losing words if and only if it holds for those whose first and last letters differ.
- **Small-Length Structural Results:** Every word of length `≤ 1` is a palindrome; every
  non-palindrome of length `2` or `3` wins in one move (`losingCount L = 0` for `L ≤ 3`).
-/

@[expose] public section

namespace PalindromeGame

open scoped BigOperators

/-! ### The Strip (Wrapper) Lemma -/

theorem profileDiff_wrap (a : Bool) (w : List Bool) (j : ℕ) :
    profileDiff (a :: w ++ [a]) (j + 1) = profileDiff w j := by
  by_cases hj : j ≤ w.length
  · unfold profileDiff
    have htake : (a :: w ++ [a]).take (j + 1) = a :: w.take j := by
      simp [List.take_append_of_le_length hj]
    have hlen : (a :: w ++ [a]).length = w.length + 2 := by simp
    have hdrop : (a :: w ++ [a]).drop ((a :: w ++ [a]).length - (j + 1)) =
        w.drop (w.length - j) ++ [a] := by
      rw [hlen]
      have hsub : w.length + 2 - (j + 1) = (w.length - j) + 1 := by omega
      have hcons : a :: w ++ [a] = a :: (w ++ [a]) := rfl
      rw [hsub, hcons, List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
    rw [htake, hdrop, countOnes_cons, countOnes_append, Nat.cast_add, countOnes_singleton]
    ring
  · unfold profileDiff
    have hlen : (a :: w ++ [a]).length = w.length + 2 := by simp
    have htake1 : (a :: w ++ [a]).take (j + 1) = a :: w ++ [a] :=
      List.take_of_length_le (by omega)
    have hdrop1 : (a :: w ++ [a]).drop ((a :: w ++ [a]).length - (j + 1)) = a :: w ++ [a] := by
      have : (a :: w ++ [a]).length - (j + 1) = 0 := by omega
      rw [this, List.drop_zero]
    have htake2 : w.take j = w := List.take_of_length_le (by omega)
    have hdrop2 : w.drop (w.length - j) = w := by
      have : w.length - j = 0 := by omega
      rw [this, List.drop_zero]
    rw [htake1, hdrop1, htake2, hdrop2, sub_self, sub_self]

theorem isPalindrome_wrap (a : Bool) (w : List Bool) :
    IsPalindrome ([a] ++ w ++ [a]) ↔ IsPalindrome w := by
  simpa using isPalindrome_cons_append_singleton a w

private theorem not_isPalindrome_append_singleton_of_losing {w : List Bool} {a : Bool}
    (hl : IsLosing w) : ¬ IsPalindrome (w ++ [a]) := by
  intro hp
  cases w with
  | nil => exact hl.1 isPalindrome_nil
  | cons b t =>
    have hp' : b :: (t ++ [a]) = a :: t.reverse ++ [b] := by
      have h1 : (b :: t ++ [a]) = (b :: t ++ [a]).reverse := hp
      simpa using h1
    have hba : b = a := by
      have := congrArg List.head? hp'
      simpa using this
    subst hba
    have htpal : IsPalindrome t := (isPalindrome_cons_append_singleton b t).mp hp
    have hm : DeletesTo (b :: t) t := ⟨0, by simp, by simp⟩
    exact hl.2 (isWinning_of_move hl.1 hm (Or.inl htpal))

private theorem isWinning_wrap_aux (n : ℕ) :
    ∀ w : List Bool, w.length = n → ∀ a : Bool,
      IsWinning ([a] ++ w ++ [a]) ↔ IsWinning w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen a
    by_cases hp : IsPalindrome w
    · have hp2 : IsPalindrome ([a] ++ w ++ [a]) := (isPalindrome_wrap a w).mpr hp
      exact ⟨fun h => absurd h (not_isWinning_of_isPalindrome hp2),
             fun h => absurd h (not_isWinning_of_isPalindrome hp)⟩
    · have hnp2 : ¬ IsPalindrome ([a] ++ w ++ [a]) :=
        fun h => hp ((isPalindrome_wrap a w).mp h)
      constructor
      · intro hw2
        by_contra hnw
        have hl : IsLosing w := ⟨hp, hnw⟩
        have hl2 : IsLosing ([a] ++ w ++ [a]) := by
          rw [isLosing_iff]
          refine ⟨hnp2, fun u hm => ?_⟩
          rcases hm with ⟨i, hi, rfl⟩
          have hlen2 : ([a] ++ w ++ [a]).length = w.length + 2 := by simp
          by_cases hi0 : i = 0
          · subst hi0
            have hu : ([a] ++ w ++ [a]).eraseIdx 0 = w ++ [a] := by simp
            rw [hu]
            have hnp_u : ¬ IsPalindrome (w ++ [a]) :=
              not_isPalindrome_append_singleton_of_losing hl
            have hm_back : DeletesTo (w ++ [a]) w := by
              rw [deletesTo_iff_exists_split]
              exact ⟨w, a, [], by simp, by simp⟩
            exact isWinning_of_move hnp_u hm_back (Or.inr hl)
          · by_cases hilast : i = w.length + 1
            · subst hilast
              have hu : ([a] ++ w ++ [a]).eraseIdx (w.length + 1) = a :: w := by
                have heq : ([a] ++ w ++ [a]) = (a :: w) ++ [a] := by simp
                rw [heq]
                have hlen_aw : (a :: w).length = w.length + 1 := by simp
                rw [← hlen_aw, List.eraseIdx_append_of_length_le (le_refl _)]
                simp
              rw [hu, ← isWinning_reverse]
              have hrev : (a :: w).reverse = w.reverse ++ [a] := by simp
              rw [hrev]
              have hlrev : IsLosing w.reverse := (isLosing_reverse w).mpr hl
              have hnp_u : ¬ IsPalindrome (w.reverse ++ [a]) :=
                not_isPalindrome_append_singleton_of_losing hlrev
              have hm_back : DeletesTo (w.reverse ++ [a]) w.reverse := by
                rw [deletesTo_iff_exists_split]
                exact ⟨w.reverse, a, [], by simp, by simp⟩
              exact isWinning_of_move hnp_u hm_back (Or.inr hlrev)
            · have hi_mid : i - 1 < w.length := by omega
              have hu : ([a] ++ w ++ [a]).eraseIdx i = [a] ++ w.eraseIdx (i - 1) ++ [a] := by
                have hi_succ : i = (i - 1) + 1 := by omega
                have hcons : ([a] ++ w ++ [a]) = a :: (w ++ [a]) := by simp
                rw [hcons, hi_succ, List.eraseIdx_cons_succ,
                    List.eraseIdx_append_of_lt_length hi_mid]
                simp
              rw [hu]
              have hw' : IsWinning (w.eraseIdx (i - 1)) :=
                hl.move_winning ⟨i - 1, hi_mid, rfl⟩
              have hlen' : (w.eraseIdx (i - 1)).length < n := by
                rw [List.length_eraseIdx_of_lt hi_mid]; omega
              exact (ih _ hlen' (w.eraseIdx (i - 1)) rfl a).mpr hw'
        exact hl2.2 hw2
      · intro hw
        rw [isWinning_iff] at hw
        rcases hw with ⟨_, w', hm, hw'⟩
        have hm2 : DeletesTo ([a] ++ w ++ [a]) ([a] ++ w' ++ [a]) := by
          rw [deletesTo_iff_exists_split] at hm ⊢
          rcases hm with ⟨u, b, v, rfl, rfl⟩
          exact ⟨[a] ++ u, b, v ++ [a], by simp [List.append_assoc], by simp [List.append_assoc]⟩
        have hlen' : w'.length < n := by have := hm.length; omega
        apply isWinning_of_move hnp2 hm2
        rcases hw' with hp' | hl'
        · exact Or.inl ((isPalindrome_wrap a w').mpr hp')
        · refine Or.inr ⟨fun h => hl'.1 ((isPalindrome_wrap a w').mp h), ?_⟩
          rw [ih w'.length hlen' w' rfl a]
          exact hl'.2

/-- **The Strip (Wrapper) Lemma (Winning Form):** Adding the same letter `a` at both ends of
any binary word `w` never changes whether it is winning. -/
theorem isWinning_wrap (a : Bool) (w : List Bool) :
    IsWinning ([a] ++ w ++ [a]) ↔ IsWinning w :=
  isWinning_wrap_aux w.length w rfl a

/-- **The Strip (Wrapper) Lemma (Losing Form):** Adding the same letter `a` at both ends of
any binary word `w` never changes whether it is losing. -/
theorem isLosing_wrap (a : Bool) (w : List Bool) :
    IsLosing ([a] ++ w ++ [a]) ↔ IsLosing w := by
  unfold IsLosing
  rw [isPalindrome_wrap, isWinning_wrap]

/-! ### Iterated Shell Invariance -/

theorem isPalindrome_shell (X w : List Bool) :
    IsPalindrome (X ++ w ++ X.reverse) ↔ IsPalindrome w := by
  induction X with
  | nil => simp
  | cons a t ih =>
    have heq : (a :: t) ++ w ++ (a :: t).reverse = [a] ++ (t ++ w ++ t.reverse) ++ [a] := by
      simp [List.append_assoc]
    rw [heq, isPalindrome_wrap, ih]

theorem isWinning_shell (X w : List Bool) :
    IsWinning (X ++ w ++ X.reverse) ↔ IsWinning w := by
  induction X with
  | nil => simp
  | cons a t ih =>
    have heq : (a :: t) ++ w ++ (a :: t).reverse = [a] ++ (t ++ w ++ t.reverse) ++ [a] := by
      simp [List.append_assoc]
    rw [heq, isWinning_wrap, ih]

/-- **General Shell Invariance:** Wrapping any binary word `w` inside `X ++ w ++ X.reverse`
preserves losing status for every shell `X`. -/
theorem isLosing_shell (X w : List Bool) :
    IsLosing (X ++ w ++ X.reverse) ↔ IsLosing w := by
  unfold IsLosing
  rw [isPalindrome_shell, isWinning_shell]

/-! ### Exact Recurrence `P(L) = 2 * P(L - 2) + Q(L)` and Conjecture Reduction -/

/-- For every length `L ≥ 2`, the losing words of length `L` split disjointly into those with
equal ends (`2 * P(L - 2)`) and those with differing ends (`Q(L)`):
`losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L`. -/
theorem losingCount_recurrence (L : ℕ) (hL : 2 ≤ L) :
    losingCount L = 2 * losingCount (L - 2) + endDiffLosingCount L := by
  unfold losingCount endDiffLosingCount
  set S_all := Finset.univ.filter fun v : Fin L → Bool => IsLosing (List.ofFn v)
  set S_eq := Finset.univ.filter fun v : Fin L → Bool =>
    IsLosing (List.ofFn v) ∧ (List.ofFn v).head? = (List.ofFn v).getLast?
  set S_diff := Finset.univ.filter fun v : Fin L → Bool =>
    IsLosing (List.ofFn v) ∧ (List.ofFn v).head? ≠ (List.ofFn v).getLast?
  have hunion : S_all = S_eq ∪ S_diff := by
    ext v
    simp only [S_all, S_eq, S_diff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (List.ofFn v).head? = (List.ofFn v).getLast? <;> simp [h]
  have hdisj : Disjoint S_eq S_diff := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2; exact h2.2 h1.2
  have hhead : ∀ v : Fin L → Bool, (List.ofFn v).head? = some (v ⟨0, by omega⟩) := by
    intro v
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [show (0 : ℕ) < L by omega]
  have hlast : ∀ v : Fin L → Bool, (List.ofFn v).getLast? = some (v ⟨L - 1, by omega⟩) := by
    intro v
    rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn]
    simp [show L - 1 < L by omega]
  have hcard_eq : S_eq.card =
      ((Finset.univ : Finset Bool) ×ˢ
        (Finset.univ.filter fun u : Fin (L - 2) → Bool => IsLosing (List.ofFn u))).card := by
    refine Finset.card_bij
      (fun (v : Fin L → Bool) _ =>
        (v ⟨0, by omega⟩, fun i : Fin (L - 2) => v ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_
    · intro v hv
      simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      have hend : v ⟨0, by omega⟩ = v ⟨L - 1, by omega⟩ := by
        have h := hv.2
        rw [hhead, hlast] at h
        exact Option.some.inj h
      have hwrap : List.ofFn v =
          [v ⟨0, by omega⟩] ++ List.ofFn (fun i : Fin (L - 2) => v ⟨i.val + 1, by omega⟩) ++
            [v ⟨0, by omega⟩] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        have hiL : i < L := by simpa using hi1
        rw [List.getElem_ofFn]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases hlasti : i = L - 1
          · subst hlasti
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton, List.length_ofFn]
            have hidx : L - 1 - (1 + (L - 2)) = 0 := by omega
            simp [hidx, hend]
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_singleton, List.getElem_ofFn]
            congr 1; ext; dsimp; omega
      have hl : IsLosing ([v ⟨0, by omega⟩] ++
          List.ofFn (fun i : Fin (L - 2) => v ⟨i.val + 1, by omega⟩) ++ [v ⟨0, by omega⟩]) := by
        rw [← hwrap]; exact hv.1
      exact (isLosing_wrap _ _).mp hl
    · intro v1 hv1 v2 hv2 heq
      have h0 : v1 ⟨0, by omega⟩ = v2 ⟨0, by omega⟩ := congrArg Prod.fst heq
      have hmid := congrArg Prod.snd heq
      have hend1 : v1 ⟨0, by omega⟩ = v1 ⟨L - 1, by omega⟩ := by
        have h := (Finset.mem_filter.mp hv1).2.2
        rw [hhead, hlast] at h; exact Option.some.inj h
      have hend2 : v2 ⟨0, by omega⟩ = v2 ⟨L - 1, by omega⟩ := by
        have h := (Finset.mem_filter.mp hv2).2.2
        rw [hhead, hlast] at h; exact Option.some.inj h
      funext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, h0]
      · by_cases hil : i.val = L - 1
        · have : i = ⟨L - 1, by omega⟩ := Fin.ext hil
          rw [this, ← hend1, ← hend2, h0]
        · have := congrFun hmid ⟨i.val - 1, by omega⟩
          have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = i := by ext; dsimp; omega
          simpa [hidx] using this
    · intro p hp
      rcases p with ⟨a, u⟩
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      let v : Fin L → Bool := fun i =>
        if i.val = 0 then a
        else if h : i.val - 1 < L - 2 then u ⟨i.val - 1, h⟩
        else a
      have hwrap : List.ofFn v = [a] ++ List.ofFn u ++ [a] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        have hiL : i < L := by simpa using hi1
        rw [List.getElem_ofFn]
        by_cases h0 : i = 0
        · subst h0; simp [v]
        · by_cases hl : i = L - 1
          · subst hl
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton, List.length_ofFn, v, h0,
              ↓reduceIte]
            have hnot : ¬ (L - 1 - 1 < L - 2) := by omega
            have hidx : L - 1 - (1 + (L - 2)) = 0 := by omega
            simp [hnot, hidx]
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            have hlt : i - 1 < L - 2 := by omega
            simp [v, h0, hlt]
      refine ⟨v, ?_, ?_⟩
      · simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [hwrap]; exact (isLosing_wrap a (List.ofFn u)).mpr hp
        · rw [hhead, hlast]
          have hne : L - 1 ≠ 0 := by omega
          have hnot : ¬ (L - 1 - 1 < L - 2) := by omega
          simp [v, hne, hnot]
      · refine Prod.ext (by simp [v]) (funext fun i => ?_)
        simp [v, i.isLt]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_product,
    Finset.card_univ, Fintype.card_bool]

/-- Telescoping expansion of `P(2k + 1)` in terms of end-differing losing counts `Q(2j + 1)`:
`losingCount (2k + 1) = ∑ j ∈ range (k + 1), 2 ^ (k - j) * endDiffLosingCount (2j + 1)`. -/
theorem losingCount_odd_telescope (k : ℕ) :
    losingCount (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1), 2 ^ (k - j) * endDiffLosingCount (2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, pow_zero, one_mul]
    unfold losingCount endDiffLosingCount
    have he1 : (Finset.univ.filter fun v : Fin 1 → Bool => IsLosing (List.ofFn v)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hpal : IsPalindrome (List.ofFn v) := by
        rw [List.ofFn_succ, List.ofFn_zero]
        exact isPalindrome_singleton (v 0)
      exact not_isLosing_of_isPalindrome hpal
    have he2 : (Finset.univ.filter fun v : Fin 1 → Bool =>
        IsLosing (List.ofFn v) ∧ (List.ofFn v).head? ≠ (List.ofFn v).getLast?) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      have hpal : IsPalindrome (List.ofFn v) := by
        rw [List.ofFn_succ, List.ofFn_zero]
        exact isPalindrome_singleton (v 0)
      exact not_isLosing_of_isPalindrome hpal h.1
    rw [he1, he2]
  | succ m ih =>
    have hrec := losingCount_recurrence (2 * (m + 1) + 1) (by omega)
    have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
    rw [hsub, ih] at hrec
    rw [hrec, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + 1 - j = (m - j) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-- **Reduction of the Profile Conjecture to End-Differing Words:** The profile-band conjecture holds for every
odd-length losing word if and only if it holds for every odd-length losing word whose first
and last letters differ. -/
theorem palindromeProfileConjecture_iff_endDiff :
    PalindromeProfileConjecture ↔
      ∀ k : ℕ, ∀ w : List Bool, w.length = 2 * k + 1 →
        w.head? ≠ w.getLast? → IsLosing w →
        ∀ j ≤ k, |profileDiff w j| ≤ 1 := by
  constructor
  · intro hconj k w hw _ hl j hj
    exact hconj k w hw hl j hj
  · intro hend k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hw hl j hj
      by_cases hdiff : w.head? ≠ w.getLast?
      · exact hend k w hw hdiff hl j hj
      · push Not at hdiff
        cases k with
        | zero =>
          cases w with
          | nil => simp at hw
          | cons b t =>
            have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
            subst ht
            exact absurd (isPalindrome_singleton b) hl.1
        | succ m =>
          have hlen2 : 2 ≤ w.length := by omega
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
              rw [h1, h2] at hdiff
              exact (Option.some.inj hdiff).symm
            rw [hba] at hw_eq
            rw [hw_eq] at hl hw ⊢
            have hvlen : v.length = 2 * m + 1 := by simp at hw; omega
            have hvl : IsLosing v := (isLosing_wrap a v).mp hl
            cases j with
            | zero => simp [profileDiff_zero]
            | succ j' =>
              have hwrap : ([a] ++ v ++ [a]) = a :: v ++ [a] := by simp
              rw [hwrap, profileDiff_wrap]
              exact ih m (by omega) v hvlen hvl j' (by omega)

/-! ### Small-length structural results (`L ≤ 3`) -/

theorem isPalindrome_of_length_le_one {w : List Bool} (hw : w.length ≤ 1) :
    IsPalindrome w := by
  cases w with
  | nil => exact isPalindrome_nil
  | cons a t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
    subst ht
    exact isPalindrome_singleton a

theorem isWinning_of_length_two {w : List Bool} (hw : w.length = 2) (hnp : ¬ IsPalindrome w) :
    IsWinning w := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases t with
    | nil => simp at hw
    | cons b t' =>
      have ht' : t' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
      subst ht'
      exact isWinning_of_move hnp ⟨0, by simp, rfl⟩ (Or.inl (isPalindrome_singleton b))

theorem isWinning_of_length_three {w : List Bool} (hw : w.length = 3) (hnp : ¬ IsPalindrome w) :
    IsWinning w := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases t with
    | nil => simp at hw
    | cons b t' =>
      cases t' with
      | nil => simp at hw
      | cons c t'' =>
        have ht'' : t'' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hw; omega)
        subst ht''
        have hac : a ≠ c := by
          intro h; subst h; exact hnp (by unfold IsPalindrome; simp)
        by_cases hab : a = b
        · subst hab
          exact isWinning_of_move hnp ⟨2, by simp, rfl⟩ (Or.inl (by unfold IsPalindrome; simp))
        · have hbc : b = c := by cases a <;> cases b <;> cases c <;> simp_all
          subst hbc
          exact isWinning_of_move hnp ⟨0, by simp, rfl⟩ (Or.inl (by unfold IsPalindrome; simp))

theorem not_isLosing_of_length_le_three {w : List Bool} (hw : w.length ≤ 3) :
    ¬ IsLosing w := by
  intro hl
  by_cases h1 : w.length ≤ 1
  · exact hl.1 (isPalindrome_of_length_le_one h1)
  · by_cases h2 : w.length = 2
    · exact hl.2 (isWinning_of_length_two h2 hl.1)
    · have h3 : w.length = 3 := by omega
      exact hl.2 (isWinning_of_length_three h3 hl.1)

theorem losingCount_eq_zero_of_le_three {L : ℕ} (hL : L ≤ 3) : losingCount L = 0 := by
  unfold losingCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  exact not_isLosing_of_length_le_three (by simp [hL])

end PalindromeGame
