/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Count

import Mathlib.Tactic

/-!
# The Palindrome Game: Core Definitions, Profile, Symmetries, and Conjecture

Faithful Lean 4 formalization of the palindrome deletion game on binary words `List Bool`
(`false` = `0`, `true` = `1`):

- Two players alternate deleting a single letter from a non-palindrome binary word.
- The player whose deletion leaves a palindrome wins.
- `IsWinning w` and `IsLosing w` are defined by well-founded recursion on `w.length`.
- `profileDiff w j` is the prefix-vs-suffix excess of `1`s among the leading and trailing `j`
  letters, equivalently the walk `∑_{i < j} (w_i - w_{L - 1 - i})`.
- Reversal and bit-complement symmetries preserve winning/losing status and negate `profileDiff`.
- `PalindromeProfileConjecture` (YE02, open) states that every losing word of odd length `2k + 1`
  keeps `|profileDiff w j| ≤ 1` for all `0 ≤ j ≤ k`.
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

theorem isWinningBool_eq_true_iff (w : List Bool) :
    isWinningBool w = true ↔ IsWinning w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [isWinningBool, IsWinning]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hnp, i, hi⟩
      refine ⟨hnp, i, ?_⟩
      rcases hi with hpal | hnw
      · exact Or.inl hpal
      · right
        intro hw
        have hlt := i.isLt
        have hlen : (w.eraseIdx i.val).length < n := by
          rw [List.length_eraseIdx_of_lt hlt]; omega
        have := (ih _ hlen _ rfl).mpr hw
        rw [this] at hnw
        exact Bool.noConfusion hnw
    · rintro ⟨hnp, i, hi⟩
      refine ⟨hnp, i, ?_⟩
      rcases hi with hpal | hnw
      · exact Or.inl hpal
      · right
        have hlt := i.isLt
        have hlen : (w.eraseIdx i.val).length < n := by
          rw [List.length_eraseIdx_of_lt hlt]; omega
        cases hb : isWinningBool (w.eraseIdx i.val) with
        | false => rfl
        | true => exact absurd ((ih _ hlen _ rfl).mp hb) hnw

instance instDecidablePredIsWinning : DecidablePred IsWinning :=
  fun w => decidable_of_iff (isWinningBool w = true) (isWinningBool_eq_true_iff w)

instance instDecidablePredIsLosing : DecidablePred IsLosing :=
  fun w => inferInstanceAs (Decidable (¬ IsPalindrome w ∧ ¬ IsWinning w))

/-! ### Basic properties of `DeletesTo`, `IsWinning`, and `IsLosing` -/

theorem DeletesTo.length {w w' : List Bool} (h : DeletesTo w w') :
    w'.length + 1 = w.length := by
  rcases h with ⟨i, hi, rfl⟩
  rw [List.length_eraseIdx_of_lt hi]
  omega

theorem DeletesTo.length_lt {w w' : List Bool} (h : DeletesTo w w') :
    w'.length < w.length := by
  have := h.length; omega

theorem deletesTo_iff_exists_split {w w' : List Bool} :
    DeletesTo w w' ↔ ∃ u b v, w = u ++ [b] ++ v ∧ w' = u ++ v := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨w.take i, w[i], w.drop (i + 1), ?_, ?_⟩
    · simp only [List.append_assoc, List.singleton_append]
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    · rw [List.eraseIdx_eq_take_drop_succ]
  · rintro ⟨u, b, v, rfl, rfl⟩
    refine ⟨u.length, ?_, ?_⟩
    · simp
    · simp [List.eraseIdx_append_of_length_le]

theorem not_isWinning_of_isPalindrome {w : List Bool} (h : IsPalindrome w) :
    ¬ IsWinning w := by
  rw [IsWinning]; exact fun hw => hw.1 h

theorem not_isLosing_of_isPalindrome {w : List Bool} (h : IsPalindrome w) :
    ¬ IsLosing w :=
  fun hl => hl.1 h

theorem isPalindrome_or_isWinning_or_isLosing (w : List Bool) :
    IsPalindrome w ∨ IsWinning w ∨ IsLosing w := by
  by_cases hp : IsPalindrome w
  · exact Or.inl hp
  · by_cases hw : IsWinning w
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr ⟨hp, hw⟩)

theorem isWinning_iff {w : List Bool} :
    IsWinning w ↔
      ¬ IsPalindrome w ∧ ∃ w', DeletesTo w w' ∧ (IsPalindrome w' ∨ IsLosing w') := by
  rw [IsWinning]
  constructor
  · rintro ⟨hnp, ⟨i, hi⟩, h⟩
    refine ⟨hnp, w.eraseIdx i, ⟨i, hi, rfl⟩, ?_⟩
    by_cases hp : IsPalindrome (w.eraseIdx i)
    · exact Or.inl hp
    · rcases h with hpal | hnw
      · exact Or.inl hpal
      · exact Or.inr ⟨hp, hnw⟩
  · rintro ⟨hnp, w', ⟨i, hi, rfl⟩, h⟩
    refine ⟨hnp, ⟨i, hi⟩, ?_⟩
    rcases h with hpal | hl
    · exact Or.inl hpal
    · exact Or.inr hl.2

theorem isWinning_of_move {w w' : List Bool} (hnp : ¬ IsPalindrome w)
    (hm : DeletesTo w w') (h : IsPalindrome w' ∨ IsLosing w') : IsWinning w :=
  isWinning_iff.mpr ⟨hnp, w', hm, h⟩

theorem isLosing_iff {w : List Bool} :
    IsLosing w ↔ ¬ IsPalindrome w ∧ ∀ w', DeletesTo w w' → IsWinning w' := by
  unfold IsLosing
  rw [isWinning_iff]
  constructor
  · rintro ⟨hnp, hnw⟩
    refine ⟨hnp, fun w' hm => ?_⟩
    by_contra hw'
    apply hnw
    refine ⟨hnp, w', hm, ?_⟩
    by_cases hp' : IsPalindrome w'
    · exact Or.inl hp'
    · exact Or.inr ⟨hp', hw'⟩
  · rintro ⟨hnp, hall⟩
    refine ⟨hnp, fun ⟨_, w', hm, h⟩ => ?_⟩
    have hw' := hall w' hm
    rcases h with hp' | hl'
    · exact not_isWinning_of_isPalindrome hp' hw'
    · exact hl'.2 hw'

theorem IsLosing.move_winning {w w' : List Bool} (hl : IsLosing w) (hm : DeletesTo w w') :
    IsWinning w' :=
  (isLosing_iff.mp hl).2 w' hm

theorem isPalindrome_nil : IsPalindrome [] := rfl

theorem isPalindrome_singleton (b : Bool) : IsPalindrome [b] := rfl

theorem isPalindrome_replicate (n : ℕ) (b : Bool) : IsPalindrome (List.replicate n b) := by
  unfold IsPalindrome
  simp

theorem isPalindrome_cons_append_singleton (a : Bool) (w : List Bool) :
    IsPalindrome (a :: w ++ [a]) ↔ IsPalindrome w := by
  unfold IsPalindrome
  simp

/-! ### Prefix-vs-suffix 1s profile and mirror mismatches -/

/-- Number of `1`s (`true`) in a binary word. -/
def countOnes (w : List Bool) : ℕ :=
  w.count true

/-- Number of `0`s (`false`) in a binary word. -/
def countZeros (w : List Bool) : ℕ :=
  w.count false

/-- Integer value `0` or `1` of a single bit. -/
def bitVal (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Exact prefix-vs-suffix 1s profile:
`profileDiff w j = (1s in leading j letters) - (1s in trailing j letters)`. -/
def profileDiff (w : List Bool) (j : ℕ) : ℤ :=
  (countOnes (w.take j) : ℤ) - (countOnes (w.drop (w.length - j)) : ℤ)

/-- Number of mismatched mirror pairs `(w_i, w_{L - 1 - i})` for `0 ≤ i < L / 2`. -/
def mirrorMismatches (w : List Bool) : ℕ :=
  ((Finset.range (w.length / 2)).filter fun i => w[i]? ≠ w[w.length - 1 - i]?).card

theorem countOnes_nil : countOnes [] = 0 := rfl

theorem countOnes_singleton (b : Bool) : (countOnes [b] : ℤ) = bitVal b := by
  cases b <;> rfl

theorem countOnes_cons (b : Bool) (w : List Bool) :
    (countOnes (b :: w) : ℤ) = bitVal b + (countOnes w : ℤ) := by
  unfold countOnes bitVal
  cases b
  · simp
  · simp; ring

theorem countOnes_append (u v : List Bool) :
    countOnes (u ++ v) = countOnes u + countOnes v := by
  unfold countOnes
  exact List.count_append

theorem countOnes_reverse (w : List Bool) :
    countOnes w.reverse = countOnes w := by
  unfold countOnes
  exact List.count_reverse

theorem countOnes_add_countZeros (w : List Bool) :
    countOnes w + countZeros w = w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [countOnes, countZeros] at ih ⊢ <;> omega

theorem countOnes_le_length (w : List Bool) : countOnes w ≤ w.length := by
  have := countOnes_add_countZeros w; omega

theorem countOnes_eq_length_iff (w : List Bool) :
    countOnes w = w.length ↔ ∀ b ∈ w, b = true := by
  induction w with
  | nil => simp [countOnes]
  | cons a t ih =>
    cases a
    · simp only [countOnes, List.count_cons, List.length_cons, List.mem_cons, forall_eq_or_imp,
        Bool.false_eq_true, false_and, iff_false]
      have hle := countOnes_le_length t
      unfold countOnes at hle
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [countOnes, List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp, true_and]
      exact ih

theorem countOnes_eq_zero_iff (w : List Bool) :
    countOnes w = 0 ↔ ∀ b ∈ w, b = false := by
  unfold countOnes
  rw [List.count_eq_zero]
  constructor
  · intro h b hb
    cases b
    · rfl
    · exact absurd hb h
  · intro h ht
    exact Bool.noConfusion (h true ht)

theorem profileDiff_zero (w : List Bool) : profileDiff w 0 = 0 := by
  simp [profileDiff, countOnes]

theorem profileDiff_succ {w : List Bool} {j : ℕ} (hj : j < w.length) :
    profileDiff w (j + 1) =
      profileDiff w j + bitVal w[j] - bitVal w[w.length - 1 - j] := by
  unfold profileDiff
  have htake : w.take (j + 1) = w.take j ++ [w[j]] := List.take_succ_eq_append_getElem hj
  have hidx : w.length - (j + 1) < w.length := by omega
  have hidx_eq : w.length - (j + 1) = w.length - 1 - j := by omega
  have hdrop : w.drop (w.length - (j + 1)) = w[w.length - 1 - j] :: w.drop (w.length - j) := by
    have h1 : w[w.length - (j + 1)] :: w.drop (w.length - (j + 1) + 1) =
        w.drop (w.length - (j + 1)) := List.cons_getElem_drop_succ
    have h2 : w.length - (j + 1) + 1 = w.length - j := by omega
    rw [h2] at h1
    simpa [hidx_eq] using h1.symm
  rw [htake, hdrop, countOnes_append, Nat.cast_add, countOnes_singleton, countOnes_cons]
  ring

theorem profileDiff_eq_sum {w : List Bool} {j : ℕ} (hj : j ≤ w.length) :
    profileDiff w j =
      ∑ i ∈ Finset.range j,
        (bitVal (w.getD i false) - bitVal (w.getD (w.length - 1 - i) false)) := by
  induction j with
  | zero => simp [profileDiff_zero]
  | succ m ih =>
    have hm : m < w.length := by omega
    have hm2 : w.length - 1 - m < w.length := by omega
    rw [profileDiff_succ hm, ih (by omega), Finset.sum_range_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
      List.getElem?_eq_getElem hm2, Option.getD_some]
    ring

theorem abs_profileDiff_step {w : List Bool} {j : ℕ} (hj : j < w.length) :
    |profileDiff w (j + 1) - profileDiff w j| ≤ 1 := by
  rw [profileDiff_succ hj]
  have h1 : profileDiff w j + bitVal w[j] - bitVal w[w.length - 1 - j] - profileDiff w j =
      bitVal w[j] - bitVal w[w.length - 1 - j] := by ring
  rw [h1]
  cases w[j] <;> cases w[w.length - 1 - j] <;> simp [bitVal]

theorem profileDiff_of_isPalindrome {w : List Bool} (hp : IsPalindrome w) (j : ℕ) :
    profileDiff w j = 0 := by
  unfold profileDiff
  have hrev : (w.take j).reverse = w.drop (w.length - j) := by
    calc (w.take j).reverse
        = w.reverse.drop (w.length - j) := by
            rw [List.reverse_take]
      _ = w.drop (w.length - j) := by rw [← hp]
  rw [← hrev, countOnes_reverse, sub_self]

theorem not_isPalindrome_of_profileDiff_ne_zero {w : List Bool} {j : ℕ}
    (h : profileDiff w j ≠ 0) : ¬ IsPalindrome w :=
  fun hp => h (profileDiff_of_isPalindrome hp j)

theorem isPalindrome_iff_mirrorMismatches_eq_zero (w : List Bool) :
    IsPalindrome w ↔ mirrorMismatches w = 0 := by
  unfold IsPalindrome mirrorMismatches
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range, not_not]
  constructor
  · intro h i hi
    have h1 : i < w.length := by omega
    have h2 : w.length - 1 - i < w.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    congr 1
    have hrev := congrArg (fun l : List Bool => l[i]?) h
    rw [List.getElem?_eq_getElem h1, List.getElem?_reverse (by omega)] at hrev
    rw [List.getElem?_eq_getElem h2] at hrev
    exact Option.some.inj hrev
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    rw [List.getElem_reverse]
    by_cases hlt : i < w.length / 2
    · have := h hlt
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    · by_cases hgt : w.length - 1 - i < w.length / 2
      · have := h hgt
        have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
        rw [hidx, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi1] at this
        exact (Option.some.inj this).symm
      · have heq : w.length - 1 - i = i := by omega
        simp [heq]

theorem profileDiff_half_modEq_mirrorMismatches (w : List Bool) :
    (mirrorMismatches w : ℤ) ≡ profileDiff w (w.length / 2) [ZMOD 2] := by
  have hk : w.length / 2 ≤ w.length := Nat.div_le_self _ _
  rw [profileDiff_eq_sum hk, mirrorMismatches]
  rw [Finset.card_filter, Nat.cast_sum]
  rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [← Finset.sum_sub_distrib]
  apply Int.emod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro i hi
  have hi' : i < w.length / 2 := Finset.mem_range.mp hi
  have h1 : i < w.length := by omega
  have h2 : w.length - 1 - i < w.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, ne_eq, Option.some.injEq]
  cases w[i] <;> cases w[w.length - 1 - i] <;> simp [bitVal]

/-! ### Reversal and bit-complement symmetries -/

/-- Bitwise complement (`0 ↔ 1`) of a binary word. -/
def complement (w : List Bool) : List Bool :=
  w.map (! ·)

@[simp]
theorem complement_length (w : List Bool) : (complement w).length = w.length :=
  List.length_map _

@[simp]
theorem complement_nil : complement [] = [] := rfl

@[simp]
theorem complement_cons (b : Bool) (w : List Bool) :
    complement (b :: w) = (!b) :: complement w := rfl

@[simp]
theorem complement_append (u v : List Bool) :
    complement (u ++ v) = complement u ++ complement v :=
  List.map_append

@[simp]
theorem complement_reverse (w : List Bool) :
    complement w.reverse = (complement w).reverse :=
  List.map_reverse

@[simp]
theorem complement_complement (w : List Bool) :
    complement (complement w) = w := by
  unfold complement
  rw [List.map_map]
  simp [Function.comp_def]

theorem countOnes_complement (w : List Bool) :
    countOnes (complement w) = w.length - countOnes w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    have hle := countOnes_le_length t
    cases b <;> simp [countOnes] at ih hle ⊢ <;> omega

theorem isPalindrome_reverse (w : List Bool) :
    IsPalindrome w.reverse ↔ IsPalindrome w := by
  unfold IsPalindrome
  constructor
  · intro h; simpa using congrArg List.reverse h
  · intro h; simp [h.symm]

theorem isPalindrome_complement (w : List Bool) :
    IsPalindrome (complement w) ↔ IsPalindrome w := by
  unfold IsPalindrome
  rw [← complement_reverse]
  constructor
  · intro h
    have := congrArg complement h
    simpa using this
  · intro h; rw [← h]

theorem DeletesTo.reverse {w w' : List Bool} (h : DeletesTo w w') :
    DeletesTo w.reverse w'.reverse := by
  rw [deletesTo_iff_exists_split] at h ⊢
  rcases h with ⟨u, b, v, rfl, rfl⟩
  refine ⟨v.reverse, b, u.reverse, ?_, ?_⟩
  · simp [List.append_assoc]
  · simp

theorem DeletesTo.complement {w w' : List Bool} (h : DeletesTo w w') :
    DeletesTo (PalindromeGame.complement w) (PalindromeGame.complement w') := by
  rw [deletesTo_iff_exists_split] at h ⊢
  rcases h with ⟨u, b, v, rfl, rfl⟩
  refine ⟨PalindromeGame.complement u, !b, PalindromeGame.complement v, ?_, ?_⟩
  · simp [List.append_assoc]
  · simp

theorem isWinning_reverse_aux (n : ℕ) :
    ∀ w : List Bool, w.length = n → (IsWinning w.reverse ↔ IsWinning w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    constructor
    · intro hw
      rw [isWinning_iff] at hw ⊢
      rcases hw with ⟨hnp, u, hm, hu⟩
      refine ⟨fun hp => hnp ((isPalindrome_reverse w).mpr hp), u.reverse, ?_, ?_⟩
      · simpa using hm.reverse
      · have hulen : u.length < n := by have := hm.length; simp [hlen] at this; omega
        rcases hu with hpal | hl
        · exact Or.inl ((isPalindrome_reverse u).mpr hpal)
        · right
          refine ⟨fun hp => hl.1 ((isPalindrome_reverse u).mp hp), fun hw' => hl.2 ?_⟩
          have hrev := ih u.length hulen u rfl
          exact hrev.mp hw'
    · intro hw
      rw [isWinning_iff] at hw ⊢
      rcases hw with ⟨hnp, u, hm, hu⟩
      refine ⟨fun hp => hnp ((isPalindrome_reverse w).mp hp), u.reverse, hm.reverse, ?_⟩
      have hulen : u.length < n := by have := hm.length; omega
      rcases hu with hpal | hl
      · exact Or.inl ((isPalindrome_reverse u).mpr hpal)
      · right
        refine ⟨fun hp => hl.1 ((isPalindrome_reverse u).mp hp), fun hw' => hl.2 ?_⟩
        exact (ih u.length hulen u rfl).mp hw'

theorem isWinning_reverse (w : List Bool) : IsWinning w.reverse ↔ IsWinning w :=
  isWinning_reverse_aux w.length w rfl

theorem isLosing_reverse (w : List Bool) : IsLosing w.reverse ↔ IsLosing w := by
  unfold IsLosing
  rw [isPalindrome_reverse, isWinning_reverse]

theorem isWinning_complement_aux (n : ℕ) :
    ∀ w : List Bool, w.length = n → (IsWinning (complement w) ↔ IsWinning w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    constructor
    · intro hw
      rw [isWinning_iff] at hw ⊢
      rcases hw with ⟨hnp, u, hm, hu⟩
      refine ⟨fun hp => hnp ((isPalindrome_complement w).mpr hp), complement u, ?_, ?_⟩
      · simpa using hm.complement
      · have hulen : u.length < n := by have := hm.length; simp [hlen] at this; omega
        rcases hu with hpal | hl
        · exact Or.inl ((isPalindrome_complement u).mpr hpal)
        · right
          refine ⟨fun hp => hl.1 ((isPalindrome_complement u).mp hp), fun hw' => hl.2 ?_⟩
          exact (ih u.length hulen u rfl).mp hw'
    · intro hw
      rw [isWinning_iff] at hw ⊢
      rcases hw with ⟨hnp, u, hm, hu⟩
      refine ⟨fun hp => hnp ((isPalindrome_complement w).mp hp), complement u, hm.complement, ?_⟩
      have hulen : u.length < n := by have := hm.length; omega
      rcases hu with hpal | hl
      · exact Or.inl ((isPalindrome_complement u).mpr hpal)
      · right
        refine ⟨fun hp => hl.1 ((isPalindrome_complement u).mp hp), fun hw' => hl.2 ?_⟩
        exact (ih u.length hulen u rfl).mp hw'

theorem isWinning_complement (w : List Bool) :
    IsWinning (complement w) ↔ IsWinning w :=
  isWinning_complement_aux w.length w rfl

theorem isLosing_complement (w : List Bool) :
    IsLosing (complement w) ↔ IsLosing w := by
  unfold IsLosing
  rw [isPalindrome_complement, isWinning_complement]

theorem profileDiff_reverse (w : List Bool) (j : ℕ) :
    profileDiff w.reverse j = - profileDiff w j := by
  unfold profileDiff
  have h1 : w.reverse.take j = (w.drop (w.length - j)).reverse := by
    rw [List.take_reverse]
  have h2 : w.reverse.drop (w.reverse.length - j) = (w.take j).reverse := by
    rw [List.length_reverse, List.drop_reverse]
    by_cases hj : j ≤ w.length
    · have : w.length - (w.length - j) = j := by omega
      rw [this]
    · have h0 : w.length - j = 0 := by omega
      rw [h0, Nat.sub_zero, List.take_length, List.take_of_length_le (by omega)]
  rw [h1, h2, countOnes_reverse, countOnes_reverse]
  ring

theorem profileDiff_complement (w : List Bool) (j : ℕ) :
    profileDiff (complement w) j = - profileDiff w j := by
  unfold profileDiff
  have h1 : (complement w).take j = complement (w.take j) := by
    unfold complement; rw [List.map_take]
  have h2 : (complement w).drop ((complement w).length - j) =
      complement (w.drop (w.length - j)) := by
    unfold complement; rw [List.length_map, List.map_drop]
  rw [h1, h2, countOnes_complement, countOnes_complement]
  have hle1 : countOnes (w.take j) ≤ (w.take j).length := countOnes_le_length _
  have hle2 : countOnes (w.drop (w.length - j)) ≤ (w.drop (w.length - j)).length :=
    countOnes_le_length _
  have hlen : (w.take j).length = (w.drop (w.length - j)).length := by
    simp; omega
  omega

theorem mirrorMismatches_reverse (w : List Bool) :
    mirrorMismatches w.reverse = mirrorMismatches w := by
  unfold mirrorMismatches
  simp only [List.length_reverse]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hi
  have h1 : i < w.length := by omega
  have h2 : w.length - 1 - i < w.length := by omega
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
  have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
  rw [hidx]
  exact ne_comm

theorem mirrorMismatches_complement (w : List Bool) :
    mirrorMismatches (complement w) = mirrorMismatches w := by
  unfold mirrorMismatches
  simp only [complement_length]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hi
  have h1 : i < w.length := by omega
  have h2 : w.length - 1 - i < w.length := by omega
  unfold complement
  rw [List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp

/-! ### Subgame closures and candidate-generation completeness -/

/-- Deleting one letter never increases the number of `1`s (low-weight subgame closure). -/
theorem DeletesTo.countOnes_le {w w' : List Bool} (h : DeletesTo w w') :
    countOnes w' ≤ countOnes w := by
  rw [deletesTo_iff_exists_split] at h
  rcases h with ⟨u, b, v, rfl, rfl⟩
  simp only [countOnes_append, List.append_assoc]
  omega

/-- Deleting one letter never increases the number of `0`s (low-coweight subgame closure). -/
theorem DeletesTo.countZeros_le {w w' : List Bool} (h : DeletesTo w w') :
    countZeros w' ≤ countZeros w := by
  have h1 := countOnes_add_countZeros w
  have h2 := countOnes_add_countZeros w'
  rw [deletesTo_iff_exists_split] at h
  rcases h with ⟨u, b, v, rfl, rfl⟩
  simp only [countZeros, List.count_append, List.append_assoc]
  omega

/-- Number of maximal constant runs (blocks of identical consecutive letters) in `w`. -/
def runCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + runCount (b :: t)

private theorem runCount_cons_le_succ (a : Bool) (w : List Bool) :
    runCount (a :: w) ≤ 1 + runCount w := by
  cases w with
  | nil => simp [runCount]
  | cons b t =>
    simp only [runCount]
    split_ifs <;> omega

private theorem runCount_le_cons (a : Bool) (w : List Bool) :
    runCount w ≤ runCount (a :: w) := by
  cases w with
  | nil => simp [runCount]
  | cons b t =>
    simp only [runCount]
    split_ifs <;> omega

private theorem runCount_cons_erase_middle (a b : Bool) (v : List Bool) :
    runCount (a :: v) ≤ runCount (a :: b :: v) := by
  cases v with
  | nil =>
    simp only [runCount]
    split_ifs <;> omega
  | cons c t =>
    simp only [runCount]
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all
    omega

/-- Deleting one letter never increases the number of runs (run-bounded subgame closure). -/
theorem DeletesTo.runCount_le {w w' : List Bool} (h : DeletesTo w w') :
    runCount w' ≤ runCount w := by
  rw [deletesTo_iff_exists_split] at h
  rcases h with ⟨u, b, v, rfl, rfl⟩
  induction u with
  | nil =>
    simpa using runCount_le_cons b v
  | cons a t ih =>
    cases t with
    | nil =>
      simpa using runCount_cons_erase_middle a b v
    | cons c t' =>
      simp only [List.cons_append, runCount] at ih ⊢
      omega

/-- Completeness of single-letter insertion candidate generation (`aim.c`):
for every losing word `w = a :: t`, its tail `t` is winning, so `t` deletes to some
palindrome or losing word of length `w.length - 2`. -/
theorem IsLosing.tail_deletes_to_pal_or_losing {a : Bool} {t : List Bool}
    (hl : IsLosing (a :: t)) :
    ∃ u, DeletesTo t u ∧ (IsPalindrome u ∨ IsLosing u) := by
  have hm : DeletesTo (a :: t) t := ⟨0, by simp, by simp⟩
  have hwt : IsWinning t := hl.move_winning hm
  exact (isWinning_iff.mp hwt).2

/-! ### Exact word counts and the open Profile-Band Conjecture (YE02) -/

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

/-- **The Palindrome Game Profile Conjecture (YE02, open):**
every losing binary word of odd length `2k + 1` keeps `|profileDiff w j| ≤ 1` for all `j ≤ k`. -/
def PalindromeProfileConjecture : Prop :=
  ∀ k : ℕ, PalindromeProfileConjectureAt k

/-- Equivalent contrapositive form: if an odd-length word has a prefix and suffix of the same
length `j ≤ k` whose 1-counts differ by at least 2, then the first player wins. -/
theorem palindromeProfileConjectureAt_iff_winning (k : ℕ) :
    PalindromeProfileConjectureAt k ↔
      ∀ w : List Bool, w.length = 2 * k + 1 →
        (∃ j ≤ k, 2 ≤ |profileDiff w j|) → IsWinning w := by
  constructor
  · intro hconj w hw ⟨j, hj, hge⟩
    have hnp : ¬ IsPalindrome w :=
      not_isPalindrome_of_profileDiff_ne_zero (fun h0 => by rw [h0] at hge; norm_num at hge)
    by_contra hnw
    have hle := hconj w hw ⟨hnp, hnw⟩ j hj
    omega
  · intro hwin w hw hl j hj
    by_contra hlt
    have hge : 2 ≤ |profileDiff w j| := by omega
    exact hl.2 (hwin w hw ⟨j, hj, hge⟩)

end PalindromeGame
