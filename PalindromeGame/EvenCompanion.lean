/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.HalfWeight

import Mathlib.Tactic

/-!
# The Conditional Even-Length Companion Theorem (S4)

Unconditional pure-kernel Lean 4 proof of the conditional implication (S4):

If `PalindromeProfileConjectureAt (k - 1)` holds (for `k ≥ 1`), then every binary word `w`
of even length `2k` whose profile `d_0, ..., d_k` reaches `+3` or `-3`, or reaches both `+2`
and `-2`, is losing (`IsLosing w`).

Equivalently, under `PalindromeProfileConjectureAt (k - 1)`, every winning even word of length
`2k` keeps its profile inside `[-2, 2]` and never touches both `-2` and `+2`.
-/

@[expose] public section

namespace PalindromeGame

/-! ### Exact profile shift under left-half deletion -/

theorem profileDiff_eraseIdx_left_of_le {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjp : j ≤ p) :
    profileDiff (w.eraseIdx p) j = profileDiff w j := by
  unfold profileDiff
  have hp_lt : p < w.length := by omega
  have hlen : (w.eraseIdx p).length = 2 * k - 1 := by
    rw [List.length_eraseIdx_of_lt hp_lt]; omega
  have htake : (w.eraseIdx p).take j = w.take j := by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by simp; omega)]
    rw [List.take_take, Nat.min_eq_left hjp]
  have hdrop : (w.eraseIdx p).drop ((w.eraseIdx p).length - j) = w.drop (w.length - j) := by
    rw [hlen, hw, List.eraseIdx_eq_take_drop_succ, List.drop_append]
    have hge : (w.take p).length ≤ 2 * k - 1 - j := by simp; omega
    rw [List.drop_eq_nil_of_le hge, List.nil_append, List.drop_drop]
    have hlenp : (w.take p).length = p := by simp; omega
    rw [hlenp]
    have hidx : p + 1 + (2 * k - 1 - j - p) = 2 * k - j := by omega
    rw [hidx]
  rw [htake, hdrop]

theorem profileDiff_eraseIdx_left_of_lt {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjk : j ≤ k - 1) (hpj : p < j) :
    profileDiff (w.eraseIdx p) j =
      profileDiff w j + bitVal (w[j]'(by omega)) - bitVal (w[p]'(by omega)) := by
  unfold profileDiff
  have hp_lt : p < w.length := by omega
  have hj_lt : j < w.length := by omega
  have hlen : (w.eraseIdx p).length = 2 * k - 1 := by
    rw [List.length_eraseIdx_of_lt hp_lt]; omega
  have hdrop : (w.eraseIdx p).drop ((w.eraseIdx p).length - j) = w.drop (w.length - j) := by
    rw [hlen, hw, List.eraseIdx_eq_take_drop_succ, List.drop_append]
    have hge : (w.take p).length ≤ 2 * k - 1 - j := by simp; omega
    rw [List.drop_eq_nil_of_le hge, List.nil_append, List.drop_drop]
    have hlenp : (w.take p).length = p := by simp; omega
    rw [hlenp]
    have hidx : p + 1 + (2 * k - 1 - j - p) = 2 * k - j := by omega
    rw [hidx]
  have htake : (w.eraseIdx p).take j = (w.take (j + 1)).eraseIdx p := by
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
    have hlenp : (w.take p).length = p := by simp; omega
    rw [List.take_append, hlenp, List.take_take, Nat.min_eq_right (by omega : p ≤ j)]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by omega : p ≤ j + 1)]
    · rw [List.drop_take]
      have hsub : j + 1 - (p + 1) = j - p := by omega
      rw [hsub]
  have hp_take : p < (w.take (j + 1)).length := by simp; omega
  have hc1 := countOnes_eraseIdx hp_take
  have hget : (w.take (j + 1))[p]'hp_take = w[p]'hp_lt := by
    rw [List.getElem_take]
  rw [hget] at hc1
  have htake_succ : w.take (j + 1) = w.take j ++ [w[j]'hj_lt] :=
    List.take_succ_eq_append_getElem hj_lt
  have hc2 : (countOnes (w.take (j + 1)) : ℤ) =
      (countOnes (w.take j) : ℤ) + bitVal (w[j]'hj_lt) := by
    rw [htake_succ, countOnes_append, Nat.cast_add, countOnes_singleton]
  rw [htake, hdrop]
  omega

/-- Monotonicity of profile shift under left-half deletion: deleting a `0` from the left half
shifts every inner profile value (`j ≤ k - 1`) upward by `0` or `+1`; deleting a `1` shifts
every inner profile value downward by `0` or `-1`. -/
theorem profileDiff_eraseIdx_left_bounds {w : List Bool} {k p j : ℕ}
    (hw : w.length = 2 * k) (hp : p < k) (hjk : j ≤ k - 1) :
    (w[p]'(by omega) = false →
      profileDiff w j ≤ profileDiff (w.eraseIdx p) j ∧
      profileDiff (w.eraseIdx p) j ≤ profileDiff w j + 1) ∧
    (w[p]'(by omega) = true →
      profileDiff w j - 1 ≤ profileDiff (w.eraseIdx p) j ∧
      profileDiff (w.eraseIdx p) j ≤ profileDiff w j) := by
  by_cases hjp : j ≤ p
  · rw [profileDiff_eraseIdx_left_of_le hw hp hjp]
    exact ⟨fun _ => ⟨le_refl _, by omega⟩, fun _ => ⟨by omega, le_refl _⟩⟩
  · have hpj : p < j := by omega
    rw [profileDiff_eraseIdx_left_of_lt hw hp hjk hpj]
    constructor
    · intro h0
      rw [h0]
      cases w[j]'(by omega) <;> simp [bitVal]
    · intro h1
      rw [h1]
      cases w[j]'(by omega) <;> simp [bitVal]

/-! ### Conditional Even-Length Companion Theorem (S4) -/

/-- **Conditional Even-Length Companion (S4):** If `PalindromeProfileConjectureAt (k - 1)` holds
(`k ≥ 1`), then every binary word of even length `2k` whose profile reaches `±3` or reaches
both `+2` and `-2` is losing (`IsLosing w`). -/
theorem even_companion_losing {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k)
    (hprof : (∃ j ≤ k, 3 ≤ |profileDiff w j|) ∨
      ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2))) :
    IsLosing w := by
  by_cases hhalf : 2 ≤ |profileDiff w k|
  · exact halfWeight_even_losing hw hhalf
  · have hhalf_le : |profileDiff w k| ≤ 1 := by omega
    have hhalf_bounds := abs_le.mp hhalf_le
    have hnp : ¬ IsPalindrome w := by
      rcases hprof with ⟨j, _, hj⟩ | ⟨⟨j1, _, hj1⟩, _⟩
      · exact not_isPalindrome_of_profileDiff_ne_zero (fun h0 => by rw [h0] at hj; norm_num at hj)
      · exact not_isPalindrome_of_profileDiff_ne_zero (j := j1) (by omega)
    have hinner : (∃ j ≤ k - 1, 3 ≤ |profileDiff w j|) ∨
        ((∃ j1 ≤ k - 1, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k - 1, profileDiff w j2 ≤ -2)) := by
      rcases hprof with ⟨j, hj, h3⟩ | ⟨⟨j1, hj1, hpos⟩, ⟨j2, hj2, hneg⟩⟩
      · left
        have hjlt : j ≠ k := by intro h; subst h; omega
        exact ⟨j, by omega, h3⟩
      · right
        have h1lt : j1 ≠ k := by intro h; subst h; omega
        have h2lt : j2 ≠ k := by intro h; subst h; omega
        exact ⟨⟨j1, by omega, hpos⟩, ⟨j2, by omega, hneg⟩⟩
    have hleft_step : ∀ u : List Bool, u.length = 2 * k →
        ((∃ j ≤ k - 1, 3 ≤ |profileDiff u j|) ∨
          ((∃ j1 ≤ k - 1, 2 ≤ profileDiff u j1) ∧ (∃ j2 ≤ k - 1, profileDiff u j2 ≤ -2))) →
        ∀ p < k, IsWinning (u.eraseIdx p) := by
      intro u hu hiu p hp
      have hwin_iff := (palindromeProfileConjectureAt_iff_winning (k - 1)).mp hconj
      apply hwin_iff (u.eraseIdx p)
      · rw [List.length_eraseIdx_of_lt (by omega)]; omega
      · cases hbp : u[p]'(by omega) with
        | false =>
          rcases hiu with ⟨j, hj, h3⟩ | ⟨⟨j1, hj1, hpos⟩, _⟩
          · refine ⟨j, hj, ?_⟩
            have hb := (profileDiff_eraseIdx_left_bounds hu hp hj).1 hbp
            rcases le_abs.mp h3 with hpos3 | hneg3
            · exact le_abs.mpr (Or.inl (by omega))
            · exact le_abs.mpr (Or.inr (by omega))
          · refine ⟨j1, hj1, ?_⟩
            have hb := (profileDiff_eraseIdx_left_bounds hu hp hj1).1 hbp
            exact le_abs.mpr (Or.inl (by omega))
        | true =>
          rcases hiu with ⟨j, hj, h3⟩ | ⟨_, ⟨j2, hj2, hneg⟩⟩
          · refine ⟨j, hj, ?_⟩
            have hb := (profileDiff_eraseIdx_left_bounds hu hp hj).2 hbp
            rcases le_abs.mp h3 with hpos3 | hneg3
            · exact le_abs.mpr (Or.inl (by omega))
            · exact le_abs.mpr (Or.inr (by omega))
          · refine ⟨j2, hj2, ?_⟩
            have hb := (profileDiff_eraseIdx_left_bounds hu hp hj2).2 hbp
            exact le_abs.mpr (Or.inr (by omega))
    rw [isLosing_iff]
    refine ⟨hnp, fun w' hm => ?_⟩
    rcases hm with ⟨p, hp, rfl⟩
    by_cases hlt : p < k
    · exact hleft_step w hw hinner p hlt
    · have hp' : 2 * k - 1 - p < k := by omega
      have hrev_inner : (∃ j ≤ k - 1, 3 ≤ |profileDiff w.reverse j|) ∨
          ((∃ j1 ≤ k - 1, 2 ≤ profileDiff w.reverse j1) ∧
           (∃ j2 ≤ k - 1, profileDiff w.reverse j2 ≤ -2)) := by
        rcases hinner with ⟨j, hj, h3⟩ | ⟨⟨j1, hj1, hpos⟩, ⟨j2, hj2, hneg⟩⟩
        · left
          refine ⟨j, hj, ?_⟩
          rw [profileDiff_reverse, abs_neg]
          exact h3
        · right
          refine ⟨⟨j2, hj2, ?_⟩, ⟨j1, hj1, ?_⟩⟩
          · rw [profileDiff_reverse]; omega
          · rw [profileDiff_reverse]; omega
      have hwin_rev := hleft_step w.reverse (by simp [hw]) hrev_inner (2 * k - 1 - p) hp'
      have heq : w.reverse.eraseIdx (2 * k - 1 - p) = (w.eraseIdx p).reverse := by
        have := eraseIdx_reverse (w := w) (i := p) hp
        simpa [hw] using this.symm
      rw [heq, isWinning_reverse] at hwin_rev
      exact hwin_rev

/-- **Conditional Even-Length Companion, Winning Form (S4):** Under
`PalindromeProfileConjectureAt (k - 1)` (`k ≥ 1`), every winning word of even length `2k`
keeps `|profileDiff w j| ≤ 2` for all `j ≤ k` and never attains both `+2` and `-2`. -/
theorem even_companion_winning {k : ℕ} (hk : 1 ≤ k)
    (hconj : PalindromeProfileConjectureAt (k - 1))
    {w : List Bool} (hw : w.length = 2 * k) (hwin : IsWinning w) :
    (∀ j ≤ k, |profileDiff w j| ≤ 2) ∧
    ¬ ((∃ j1 ≤ k, 2 ≤ profileDiff w j1) ∧ (∃ j2 ≤ k, profileDiff w j2 ≤ -2)) := by
  constructor
  · intro j hj
    by_contra hgt
    have hl := even_companion_losing hk hconj hw (Or.inl ⟨j, hj, by omega⟩)
    exact hl.2 hwin
  · intro hboth
    have hl := even_companion_losing hk hconj hw (Or.inr hboth)
    exact hl.2 hwin

end PalindromeGame
