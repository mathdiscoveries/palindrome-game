/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.Defs

import Mathlib.Tactic

/-!
# Pure-Kernel Bitmask DP Engine and SWAR Popcount Verifier

Provides an `O(L^2)` GMP-bitmask dynamic programming solver (`gameState L`) and
profile-band automaton (`outOfBandMask L`) together with an `O(L)` SWAR bit-population counter
(`swarPopcount L`), ALL proved 100% sound and complete against the faithful `List Bool` game
definitions (`IsPalindrome`, `IsWinning`, `IsLosing`, `profileDiff`, `losingCount`).

Because every operation reduces via GMP integer arithmetic inside Lean's kernel (`rfl`),
exhaustive checks of `PalindromeProfileConjectureAt k` and exact `losingCount L` evaluations
run purely in the kernel using only Lean's standard axioms.
-/

@[expose] public section

namespace PalindromeGame

private theorem lt_two_pow_of_testBit_eq_false {a n : ℕ}
    (h : ∀ k ≥ n, a.testBit k = false) : a < 2 ^ n := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.eq_of_testBit_eq fun k => by simpa using h k (Nat.zero_le k)
    subst ha0; decide
  | succ n ih =>
    have hdiv : a / 2 < 2 ^ n := ih fun k hk => by
      rw [← Nat.testBit_succ]; exact h (k + 1) (by omega)
    rw [pow_succ]; omega

private theorem div_mul_add_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) / m = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem mod_mul_add_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) % m = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem pred_mul_add_eq {q m : ℕ} (hq : 1 ≤ q) : (q - 1) * m + m = q * m := by
  cases q with
  | zero => omega
  | succ q' => simp [Nat.add_mul]

private theorem two_pow_double_eq {w : ℕ} (hw : 0 < w) : 2 ^ (2 * w) = 2 * 2 ^ (2 * w - 1) := by
  have h : 2 * w = (2 * w - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [pow_succ, mul_comm]

/-! ### Bit-vector encoding between `List Bool` and `ℕ` -/

/-- Encode a binary word `w` as a natural number (LSB = index 0). -/
def wordToBits : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * wordToBits t

/-- Decode the low `L` bits of `x` into a binary word of length `L`. -/
def bitsToWord (L x : ℕ) : List Bool :=
  (List.range L).map fun i => x.testBit i

/-- Delete bit `i` from natural number `x` (keeping bits `< i` and shifting bits `> i` down). -/
def delBit (i x : ℕ) : ℕ :=
  (x % 2 ^ i) + (x / 2 ^ (i + 1)) * 2 ^ i

@[simp]
theorem bitsToWord_length (L x : ℕ) : (bitsToWord L x).length = L := by
  simp [bitsToWord]

theorem bitsToWord_getElem (L x i : ℕ) (hi : i < L) :
    (bitsToWord L x)[i]'(by simp [hi]) = x.testBit i := by
  simp [bitsToWord]

theorem wordToBits_lt (w : List Bool) : wordToBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToBits]
  | cons b t ih =>
    cases b
    · simp only [wordToBits, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons, pow_succ]
      omega
    · simp only [wordToBits, ↓reduceIte, List.length_cons, pow_succ]
      omega

theorem testBit_wordToBits (w : List Bool) (i : ℕ) :
    (wordToBits w).testBit i = if h : i < w.length then w[i] else false := by
  induction w generalizing i with
  | nil => simp [wordToBits]
  | cons b t ih =>
    cases i with
    | zero =>
      cases b <;> simp [wordToBits, Nat.testBit_zero]
    | succ m =>
      have hdiv : wordToBits (b :: t) / 2 = wordToBits t := by
        cases b
        · simp [wordToBits]
        · simp [wordToBits]; omega
      rw [Nat.testBit_succ, hdiv, ih m]
      simp

theorem bitsToWord_wordToBits (w : List Bool) :
    bitsToWord w.length (wordToBits w) = w := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [bitsToWord_getElem w.length (wordToBits w) i (by simpa using hi1), testBit_wordToBits]
  simp [hi2]

theorem wordToBits_bitsToWord {L x : ℕ} (hx : x < 2 ^ L) :
    wordToBits (bitsToWord L x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_wordToBits]
  by_cases hi : i < L
  · have hi' : i < (bitsToWord L x).length := by simpa using hi
    simp only [hi', ↓reduceDIte]
    exact bitsToWord_getElem L x i hi
  · have hi' : ¬ (i < (bitsToWord L x).length) := by simpa using hi
    simp only [hi', ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem testBit_delBit (i x k : ℕ) :
    (delBit i x).testBit k = if k < i then x.testBit k else x.testBit (k + 1) := by
  unfold delBit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < i
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ k := by positivity
    have h1 : (x % 2 ^ i + x / 2 ^ (i + 1) * 2 ^ i) / 2 ^ k =
        (x % 2 ^ i) / 2 ^ k + x / 2 ^ (i + 1) * 2 ^ (i - k) := by
      have hmul : x / 2 ^ (i + 1) * 2 ^ i = (x / 2 ^ (i + 1) * 2 ^ (i - k)) * 2 ^ k := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos]
    have heven : 2 ∣ 2 ^ (i - k) := dvd_pow_self 2 (by omega)
    have hmod : ((x % 2 ^ i) / 2 ^ k + x / 2 ^ (i + 1) * 2 ^ (i - k)) % 2 =
        ((x % 2 ^ i) / 2 ^ k) % 2 := by
      rcases heven with ⟨c, hc⟩
      rw [hc]
      have : x / 2 ^ (i + 1) * (2 * c) = 2 * (x / 2 ^ (i + 1) * c) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    have hmod2 : ((x % 2 ^ i) / 2 ^ k) % 2 = (x / 2 ^ k) % 2 := by
      have hdiv : x / 2 ^ k = (x % 2 ^ i) / 2 ^ k + (x / 2 ^ i) * 2 ^ (i - k) := by
        have hdecomp : x = x % 2 ^ i + (x / 2 ^ i) * 2 ^ i := (Nat.mod_add_div' x (2 ^ i)).symm
        conv_lhs => rw [hdecomp]
        have hmul : x / 2 ^ i * 2 ^ i = (x / 2 ^ i * 2 ^ (i - k)) * 2 ^ k := by
          rw [hpow]; ring
        rw [hmul, Nat.add_mul_div_right _ _ hpos]
      rw [hdiv]
      rcases heven with ⟨c, hc⟩
      rw [hc]
      have : x / 2 ^ i * (2 * c) = 2 * (x / 2 ^ i * c) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [h1, hmod, hmod2]
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := by positivity
    have hdiv1 : (x % 2 ^ i + x / 2 ^ (i + 1) * 2 ^ i) / 2 ^ i = x / 2 ^ (i + 1) := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt x hpos), zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul, ← pow_add]
    have hexp : i + 1 + (k - i) = k + 1 := by omega
    rw [hexp]

theorem delBit_lt {L i x : ℕ} (hi : i < L) (hx : x < 2 ^ L) :
    delBit i x < 2 ^ (L - 1) := by
  apply lt_two_pow_of_testBit_eq_false
  intro k hk
  rw [testBit_delBit]
  split_ifs with h
  · omega
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

theorem wordToBits_eraseIdx {w : List Bool} {i : ℕ} (hi : i < w.length) :
    wordToBits (w.eraseIdx i) = delBit i (wordToBits w) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_wordToBits, testBit_delBit, testBit_wordToBits, testBit_wordToBits]
  have hlen : (w.eraseIdx i).length = w.length - 1 := List.length_eraseIdx_of_lt hi
  by_cases hki : k < i
  · simp only [hki, ↓reduceIte]
    have h1 : k < (w.eraseIdx i).length := by omega
    have h2 : k < w.length := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact List.getElem_eraseIdx_of_lt h1 hki
  · simp only [hki, ↓reduceIte]
    by_cases hklen : k < w.length - 1
    · have h1 : k < (w.eraseIdx i).length := by omega
      have h2 : k + 1 < w.length := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact List.getElem_eraseIdx_of_ge h1 (by omega)
    · have h1 : ¬ (k < (w.eraseIdx i).length) := by omega
      have h2 : ¬ (k + 1 < w.length) := by omega
      simp only [h1, h2, ↓reduceDIte]

/-! ### Fast `O(r)` periodic bitmask builder `repDoub` -/

/-- Mask of `n` low `1`-bits: `2^n - 1`. -/
def onesMask (n : ℕ) : ℕ :=
  (1 <<< n) - 1

/-- Full `2^L`-bit mask of all `1`s. -/
def fullMask (L : ℕ) : ℕ :=
  onesMask (1 <<< L)

/-- Repeat a `w`-bit pattern `m` (`m < 2^w`) across `2^r` consecutive blocks of width `w`
in `r` bitwise doubling steps. -/
def repDoub (w m : ℕ) : ℕ → ℕ
  | 0 => m
  | r + 1 => repDoub (2 * w) (m ||| (m <<< w)) r

theorem onesMask_eq (n : ℕ) : onesMask n = 2 ^ n - 1 := by
  simp [onesMask, Nat.shiftLeft_eq]

theorem onesMask_lt (n : ℕ) : onesMask n < 2 ^ n := by
  rw [onesMask_eq]
  have : 0 < 2 ^ n := by positivity
  omega

theorem testBit_onesMask (n x : ℕ) :
    (onesMask n).testBit x = decide (x < n) := by
  rw [onesMask_eq]
  exact Nat.testBit_two_pow_sub_one n x

theorem fullMask_lt (L : ℕ) : fullMask L < 2 ^ (2 ^ L) := by
  simpa [fullMask, Nat.shiftLeft_eq] using onesMask_lt (2 ^ L)

theorem testBit_fullMask (L x : ℕ) :
    (fullMask L).testBit x = decide (x < 2 ^ L) := by
  simpa [fullMask, Nat.shiftLeft_eq] using testBit_onesMask (2 ^ L) x

theorem repDoub_lt (w m r : ℕ) (hm : m < 2 ^ w) :
    repDoub w m r < 2 ^ (w * 2 ^ r) := by
  induction r generalizing w m with
  | zero => simpa [repDoub] using hm
  | succ r ih =>
    simp only [repDoub]
    have h1 : m < 2 ^ (2 * w) := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m <<< w < 2 ^ (2 * w) := by
      rw [Nat.shiftLeft_eq, show 2 * w = w + w by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
    have hor : m ||| (m <<< w) < 2 ^ (2 * w) := Nat.or_lt_two_pow h1 h2
    have hres := ih (2 * w) (m ||| (m <<< w)) hor
    have hexp : 2 * w * 2 ^ r = w * 2 ^ (r + 1) := by rw [pow_succ]; ring
    rwa [hexp] at hres

theorem testBit_repDoub (w m r x : ℕ) (hw : 0 < w) (hm : m < 2 ^ w) :
    (repDoub w m r).testBit x = (decide (x < w * 2 ^ r) && m.testBit (x % w)) := by
  induction r generalizing w m x with
  | zero =>
    simp only [repDoub, pow_zero, mul_one]
    by_cases hx : x < w
    · simp [hx, Nat.mod_eq_of_lt hx]
    · simp only [hx, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ r ih =>
    simp only [repDoub]
    have h1 : m < 2 ^ (2 * w) := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m <<< w < 2 ^ (2 * w) := by
      rw [Nat.shiftLeft_eq, show 2 * w = w + w by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
    have hor : m ||| (m <<< w) < 2 ^ (2 * w) := Nat.or_lt_two_pow h1 h2
    rw [ih (2 * w) (m ||| (m <<< w)) x (by omega) hor]
    have hexp : 2 * w * 2 ^ r = w * 2 ^ (r + 1) := by rw [pow_succ]; ring
    rw [hexp]
    have hstep : ∀ y < 2 * w, (m ||| (m <<< w)).testBit y = m.testBit (y % w) := by
      intro y hy
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : y < w
      · have hnot : ¬ (w ≤ y) := by omega
        simp [hnot, Nat.mod_eq_of_lt hlt]
      · have hge : w ≤ y := by omega
        have hm0 : m.testBit y = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge))
        have hmod : y % w = y - w := by
          have : y = w + (y - w) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hm0, hge, hmod]
    have hmod_lt : x % (2 * w) < 2 * w := Nat.mod_lt x (by omega)
    rw [hstep (x % (2 * w)) hmod_lt]
    have hmod_mod : (x % (2 * w)) % w = x % w := Nat.mod_mod_of_dvd x ⟨2, by ring⟩
    rw [hmod_mod]

/-! ### Single-bit mask `bitMask` and palindrome mask `palMask` -/

/-- `2^L`-bit mask whose `x`-th bit is `1` iff `x < 2^L` and `x.testBit k = true`. -/
def bitMask (L k : ℕ) : ℕ :=
  repDoub (1 <<< (k + 1)) (onesMask (1 <<< k) <<< (1 <<< k)) (L - 1 - k)

theorem bitMask_lt {L k : ℕ} (hk : k < L) : bitMask L k < 2 ^ (2 ^ L) := by
  unfold bitMask
  have hbase : onesMask (1 <<< k) <<< (1 <<< k) < 2 ^ (1 <<< (k + 1)) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have hlt := onesMask_lt (2 ^ k)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [h2, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  have hlt := repDoub_lt (1 <<< (k + 1)) _ (L - 1 - k) hbase
  have hexp : (1 <<< (k + 1)) * 2 ^ (L - 1 - k) = 2 ^ L := by
    rw [Nat.shiftLeft_eq, one_mul, ← pow_add]; congr 1; omega
  rwa [hexp] at hlt

theorem testBit_bitMask {L k : ℕ} (hk : k < L) (x : ℕ) :
    (bitMask L k).testBit x = (decide (x < 2 ^ L) && x.testBit k) := by
  unfold bitMask
  have hbase : onesMask (1 <<< k) <<< (1 <<< k) < 2 ^ (1 <<< (k + 1)) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have hlt := onesMask_lt (2 ^ k)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    rw [h2, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  have hwpos : 0 < 1 <<< (k + 1) := by rw [Nat.shiftLeft_eq]; positivity
  rw [testBit_repDoub _ _ _ x hwpos hbase]
  have hexp : (1 <<< (k + 1)) * 2 ^ (L - 1 - k) = 2 ^ L := by
    rw [Nat.shiftLeft_eq, one_mul, ← pow_add]; congr 1; omega
  rw [hexp]
  congr 1
  rw [Nat.testBit_shiftLeft, testBit_onesMask]
  simp only [Nat.shiftLeft_eq, one_mul]
  set y := x % 2 ^ (k + 1)
  have hylt : y < 2 ^ (k + 1) := Nat.mod_lt x (by positivity)
  have hyk : y.testBit k = x.testBit k := by
    rw [Nat.testBit_mod_two_pow]
    simp [show k < k + 1 by omega]
  rw [← hyk, Nat.testBit_eq_decide_div_mod_eq]
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  by_cases hge : 2 ^ k ≤ y
  · have hlt2 : y - 2 ^ k < 2 ^ k := by omega
    have hdiv : y / 2 ^ k = 1 := by
      have h1 : 1 ≤ y / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have h2 : y / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      omega
    simp [hge, hlt2, hdiv]
  · have hdiv : y / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hdiv]

/-- `2^L`-bit mask of words whose bits at positions `a` and `b` coincide. -/
def eqBitMask (L a b : ℕ) : ℕ :=
  let full := fullMask L
  let ma := bitMask L a
  let mb := bitMask L b
  (ma &&& mb) ||| ((full ^^^ ma) &&& (full ^^^ mb))

theorem eqBitMask_lt {L a b : ℕ} (ha : a < L) (hb : b < L) :
    eqBitMask L a b < 2 ^ (2 ^ L) := by
  unfold eqBitMask
  have hf := fullMask_lt L
  have hma := bitMask_lt ha
  have hmb := bitMask_lt hb
  exact Nat.or_lt_two_pow
    (Nat.and_lt_two_pow _ hmb)
    (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hf hmb))

theorem testBit_eqBitMask {L a b : ℕ} (ha : a < L) (hb : b < L) (x : ℕ) :
    (eqBitMask L a b).testBit x =
      (decide (x < 2 ^ L) && (x.testBit a == x.testBit b)) := by
  unfold eqBitMask
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      testBit_fullMask, testBit_bitMask ha, testBit_bitMask hb]
  by_cases hx : x < 2 ^ L
  · simp only [hx, decide_true, Bool.true_and]
    cases x.testBit a <;> cases x.testBit b <;> rfl
  · simp [hx]

/-- Auxiliary loop building the palindrome mask for `m` outer mirror pairs. -/
def palMaskAux (L : ℕ) : ℕ → ℕ
  | 0 => fullMask L
  | m + 1 => palMaskAux L m &&& eqBitMask L m (L - 1 - m)

/-- Exact `2^L`-bit mask of all length-`L` palindromes. -/
def palMask (L : ℕ) : ℕ :=
  palMaskAux L (L / 2)

theorem palMaskAux_lt (L m : ℕ) : palMaskAux L m < 2 ^ (2 ^ L) := by
  induction m with
  | zero => exact fullMask_lt L
  | succ m ih =>
    simp only [palMaskAux]
    exact Nat.lt_of_le_of_lt Nat.and_le_left ih

theorem testBit_palMaskAux (L m x : ℕ) (hm : m ≤ L / 2) (hx : x < 2 ^ L) :
    (palMaskAux L m).testBit x =
      decide (∀ i < m, x.testBit i = x.testBit (L - 1 - i)) := by
  induction m with
  | zero =>
    simp [palMaskAux, testBit_fullMask, hx]
  | succ m ih =>
    simp only [palMaskAux, Nat.testBit_and]
    rw [ih (by omega), testBit_eqBitMask (by omega) (by omega) x]
    simp only [hx, decide_true, Bool.true_and]
    have hbeq : (x.testBit m == x.testBit (L - 1 - m)) =
        decide (x.testBit m = x.testBit (L - 1 - m)) := by
      cases x.testBit m <;> cases x.testBit (L - 1 - m) <;> rfl
    rw [hbeq, ← Bool.decide_and]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨hprev, hcur⟩ i hi
      by_cases hlt : i < m
      · exact hprev i hlt
      · have : i = m := by omega
        subst this; exact hcur
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall m (by omega)⟩

theorem palMask_lt (L : ℕ) : palMask L < 2 ^ (2 ^ L) :=
  palMaskAux_lt L (L / 2)

theorem testBit_palMask (L x : ℕ) (hx : x < 2 ^ L) :
    (palMask L).testBit x = decide (IsPalindrome (bitsToWord L x)) := by
  unfold palMask
  rw [testBit_palMaskAux L (L / 2) x (le_refl _) hx]
  apply decide_eq_decide.mpr
  rw [isPalindrome_iff_mirrorMismatches_eq_zero]
  unfold mirrorMismatches
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range, bitsToWord_length, not_not]
  constructor
  · intro h i hi
    have h1 : i < L := by omega
    have h2 : L - 1 - i < L := by omega
    rw [List.getElem?_eq_getElem (by simp [h1]), List.getElem?_eq_getElem (by simp [h2]),
        bitsToWord_getElem L x i h1, bitsToWord_getElem L x (L - 1 - i) h2, h i hi]
  · intro h i hi
    have h1 : i < L := by omega
    have h2 : L - 1 - i < L := by omega
    have heq := h hi
    rw [List.getElem?_eq_getElem (by simp [h1]), List.getElem?_eq_getElem (by simp [h2]),
        bitsToWord_getElem L x i h1, bitsToWord_getElem L x (L - 1 - i) h2] at heq
    exact Option.some.inj heq

/-! ### Top-down `O(L)` bit-spreading and `insertBitMask` -/

/-- Spread `2^(r+k)` chunks of width `W` from stride `2 * W * 2^k` to stride `2 * W` in `k`
bitwise passes. -/
def spreadLoop (r W : ℕ) : ℕ → ℕ → ℕ
  | 0, M => M
  | k + 1, M =>
    let B := W * (1 <<< k)
    let loM := repDoub (4 * B) (onesMask B) r
    let hiM := loM <<< B
    let M' := (M &&& loM) ||| ((M &&& hiM) <<< B)
    spreadLoop (r + 1) W k M'

/-- Given a `2^(L-1)`-bit mask `M` over length-`(L-1)` words, compute the `2^L`-bit mask of all
length-`L` words whose deletion at position `i` lies in `M`. -/
def insertBitMask (L i M : ℕ) : ℕ :=
  let W := 1 <<< i
  let S := spreadLoop 0 W (L - 1 - i) M
  S ||| (S <<< W)

private theorem spreadStep_spec (r B M M0 : ℕ) (hB : 0 < B)
    (hM0 : M0 < 2 ^ (2 ^ r * (2 * B)))
    (hM : ∀ x, M.testBit x =
      (decide (x % (4 * B) < 2 * B) && M0.testBit ((x / (4 * B)) * (2 * B) + x % (2 * B)))) :
    let loM := repDoub (4 * B) (onesMask B) r
    let hiM := loM <<< B
    let M' := (M &&& loM) ||| ((M &&& hiM) <<< B)
    ∀ x, M'.testBit x =
      (decide (x % (2 * B) < B) && M0.testBit ((x / (2 * B)) * B + x % B)) := by
  intro loM hiM M' x
  have hones : onesMask B < 2 ^ (4 * B) :=
    lt_of_lt_of_le (onesMask_lt B) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlo : ∀ y, loM.testBit y = (decide (y < 4 * B * 2 ^ r) && decide (y % (4 * B) < B)) := by
    intro y
    rw [testBit_repDoub (4 * B) (onesMask B) r y (by omega) hones, testBit_onesMask]
  have hhi : ∀ y, hiM.testBit y =
      (decide (B ≤ y) && decide (y - B < 4 * B * 2 ^ r) && decide ((y - B) % (4 * B) < B)) := by
    intro y
    simp only [hiM, Nat.testBit_shiftLeft, hlo]
    cases decide (B ≤ y) <;> simp
  have hdiv4 : x = (x / (4 * B)) * (4 * B) + x % (4 * B) := by
    have := Nat.div_add_mod x (4 * B); linarith
  have hrem_orig : x % (4 * B) < 4 * B := Nat.mod_lt x (by omega)
  generalize hq_eq : x / (4 * B) = q at hdiv4
  generalize hrem_eq : x % (4 * B) = rem at hdiv4 hrem_orig
  have hrem : rem < 4 * B := hrem_orig
  simp only [M', Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hq : q < 2 ^ r
  · have hxlt : x < 4 * B * 2 ^ r := by nlinarith
    by_cases h0 : rem < B
    · have hlo_x : loM.testBit x = true := by simp [hlo, hxlt, hrem_eq, h0]
      have hhi_shift : (decide (B ≤ x) && (M.testBit (x - B) && hiM.testBit (x - B))) = false := by
        by_cases hBx : B ≤ x
        · have hhi_f : hiM.testBit (x - B) = false := by
            rw [hhi]
            by_cases h2B : B ≤ x - B
            · have h2Bx : 2 * B ≤ x := by omega
              have hqpos : 1 ≤ q := by nlinarith
              have hqsplit : (q - 1) * (4 * B) + 4 * B = q * (4 * B) := pred_mul_add_eq hqpos
              have heq : x - B - B = (q - 1) * (4 * B) + (2 * B + rem) := by omega
              have hsub_mod : (x - B - B) % (4 * B) = 2 * B + rem := by
                rw [heq, mod_mul_add_of_lt (by omega)]
              have hnot : ¬ (2 * B + rem < B) := by omega
              simp [h2B, hsub_mod, hnot]
            · simp [h2B]
          simp [hhi_f]
        · simp [hBx]
      have heq2 : x = (2 * q) * (2 * B) + rem := by linarith
      have heq1 : x = (4 * q) * B + rem := by linarith
      have hmod2 : x % (2 * B) = rem := by rw [heq2, mod_mul_add_of_lt (by omega)]
      have hdiv2 : x / (2 * B) = 2 * q := by rw [heq2, div_mul_add_of_lt (by omega)]
      have hmod1 : x % B = rem := by rw [heq1, mod_mul_add_of_lt (by omega)]
      rw [hlo_x, Bool.and_true, hhi_shift, Bool.or_false, hM x, hrem_eq, hq_eq, hmod2, hdiv2, hmod1]
      have hlt2 : rem < 2 * B := by omega
      have hidx : q * (2 * B) + rem = 2 * q * B + rem := by ring
      simp [hlt2, h0, hidx]
    · by_cases h1 : rem < 2 * B
      · have hlo_x : loM.testBit x = false := by simp [hlo, hrem_eq, h0]
        have hhi_shift : (decide (B ≤ x) && (M.testBit (x - B) && hiM.testBit (x - B))) = false := by
          have hBx : B ≤ x := by nlinarith
          have hhi_f : hiM.testBit (x - B) = false := by
            rw [hhi]
            by_cases h2B : B ≤ x - B
            · have h2Bx : 2 * B ≤ x := by omega
              have hqpos : 1 ≤ q := by nlinarith
              have hqsplit : (q - 1) * (4 * B) + 4 * B = q * (4 * B) := pred_mul_add_eq hqpos
              have heq : x - B - B = (q - 1) * (4 * B) + (2 * B + rem) := by omega
              have hmod : (x - B - B) % (4 * B) = 2 * B + rem := by
                rw [heq, mod_mul_add_of_lt (by omega)]
              have hnot : ¬ (2 * B + rem < B) := by omega
              simp [h2B, hmod, hnot]
            · simp [h2B]
          simp [hBx, hhi_f]
        have heq2 : x = (2 * q) * (2 * B) + rem := by linarith
        have hmod2 : x % (2 * B) = rem := by rw [heq2, mod_mul_add_of_lt (by omega)]
        rw [hlo_x, Bool.and_false, hhi_shift, Bool.false_or, hmod2]
        simp [h0]
      · by_cases h2 : rem < 3 * B
        · have hlo_x : loM.testBit x = false := by
            have hnot : ¬ (rem < B) := by omega
            simp [hlo, hrem_eq, hnot]
          have hBx : B ≤ x := by nlinarith
          have h2Bx : B ≤ x - B := by omega
          have hxsub_lt : x - B - B < 4 * B * 2 ^ r := by omega
          have heq_sub2 : x - B - B = q * (4 * B) + (rem - 2 * B) := by omega
          have hxsub_mod : (x - B - B) % (4 * B) = rem - 2 * B := by
            rw [heq_sub2, mod_mul_add_of_lt (by omega)]
          have hhi_t : hiM.testBit (x - B) = true := by
            rw [hhi, hxsub_mod]
            have hltB : rem - 2 * B < B := by omega
            simp [h2Bx, hxsub_lt, hltB]
          have hMsub : M.testBit (x - B) = M0.testBit (q * (2 * B) + (rem - B)) := by
            rw [hM (x - B)]
            have heq : x - B = q * (4 * B) + (rem - B) := by omega
            have heq2' : x - B = (2 * q) * (2 * B) + (rem - B) := by linarith
            have hmod4 : (x - B) % (4 * B) = rem - B := by
              rw [heq, mod_mul_add_of_lt (by omega)]
            have hdiv4' : (x - B) / (4 * B) = q := by
              rw [heq, div_mul_add_of_lt (by omega)]
            have hmod2' : (x - B) % (2 * B) = rem - B := by
              rw [heq2', mod_mul_add_of_lt (by omega)]
            rw [hmod4, hdiv4', hmod2']
            have hlt2B : rem - B < 2 * B := by omega
            simp [hlt2B]
          have h2q1 : (2 * q + 1) * (2 * B) = q * (4 * B) + 2 * B := by ring
          have h4q2 : (4 * q + 2) * B = q * (4 * B) + 2 * B := by ring
          have heq2 : x = (2 * q + 1) * (2 * B) + (rem - 2 * B) := by omega
          have heq1 : x = (4 * q + 2) * B + (rem - 2 * B) := by omega
          have hmod2 : x % (2 * B) = rem - 2 * B := by rw [heq2, mod_mul_add_of_lt (by omega)]
          have hdiv2 : x / (2 * B) = 2 * q + 1 := by rw [heq2, div_mul_add_of_lt (by omega)]
          have hmod1 : x % B = rem - 2 * B := by rw [heq1, mod_mul_add_of_lt (by omega)]
          rw [hlo_x, Bool.and_false, Bool.false_or, hhi_t, Bool.and_true, hMsub, hmod2, hdiv2, hmod1]
          have hltB : rem - 2 * B < B := by omega
          have hqB : (2 * q + 1) * B = q * (2 * B) + B := by ring
          have hidx : q * (2 * B) + (rem - B) = (2 * q + 1) * B + (rem - 2 * B) := by omega
          simp [hBx, hltB, hidx]
        · have hlo_x : loM.testBit x = false := by
            have hnot : ¬ (rem < B) := by omega
            simp [hlo, hrem_eq, hnot]
          have hBx : B ≤ x := by nlinarith
          have h2Bx : B ≤ x - B := by omega
          have heq_sub2 : x - B - B = q * (4 * B) + (rem - 2 * B) := by omega
          have hxsub_mod : (x - B - B) % (4 * B) = rem - 2 * B := by
            rw [heq_sub2, mod_mul_add_of_lt (by omega)]
          have hhi_f : hiM.testBit (x - B) = false := by
            rw [hhi, hxsub_mod]
            have hnot : ¬ (rem - 2 * B < B) := by omega
            simp [hnot]
          have h2q1 : (2 * q + 1) * (2 * B) = q * (4 * B) + 2 * B := by ring
          have heq2 : x = (2 * q + 1) * (2 * B) + (rem - 2 * B) := by omega
          have hmod2 : x % (2 * B) = rem - 2 * B := by rw [heq2, mod_mul_add_of_lt (by omega)]
          have hnotB : ¬ (rem - 2 * B < B) := by omega
          rw [hlo_x, Bool.and_false, hhi_f, Bool.and_false, Bool.and_false, Bool.false_or, hmod2]
          simp [hnotB]
  · have hxge : 4 * B * 2 ^ r ≤ x := by nlinarith
    have hlo_x : loM.testBit x = false := by
      have hnot : ¬ (x < 4 * B * 2 ^ r) := by omega
      simp [hlo, hnot]
    have hhi_shift : (decide (B ≤ x) && (M.testBit (x - B) && hiM.testBit (x - B))) = false := by
      have hhi_f : hiM.testBit (x - B) = false := by
        rw [hhi]
        by_cases h2B : B ≤ x - B
        · by_cases hlt : x - B - B < 4 * B * 2 ^ r
          · have h2r_le : 2 ^ r ≤ q := by omega
            have hqeq : q = 2 ^ r := by
              by_contra hne
              have hge1 : 2 ^ r + 1 ≤ q := by omega
              have hmul : (2 ^ r + 1) * (4 * B) ≤ q * (4 * B) := Nat.mul_le_mul_right _ hge1
              have hring : (2 ^ r + 1) * (4 * B) = 4 * B * 2 ^ r + 4 * B := by ring
              omega
            have hremlt : rem < 2 * B := by
              have hmul : q * (4 * B) = 4 * B * 2 ^ r := by rw [hqeq]; ring
              omega
            have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
            have hsplit : (2 ^ r - 1) * (4 * B) + 4 * B = 2 ^ r * (4 * B) := pred_mul_add_eq h1
            have hsub_eq : x - B - B = (2 ^ r - 1) * (4 * B) + (2 * B + rem) := by
              rw [hqeq] at hdiv4; omega
            have hmod : (x - B - B) % (4 * B) = 2 * B + rem := by
              rw [hsub_eq, mod_mul_add_of_lt (by omega)]
            have hnot : ¬ (2 * B + rem < B) := by omega
            simp [hmod, hnot]
          · simp [hlt]
        · simp [h2B]
      simp [hhi_f]
    have hrhs_f : M0.testBit ((x / (2 * B)) * B + x % B) = false := by
      have hq2 : 2 ^ (r + 1) ≤ x / (2 * B) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [pow_succ]; nlinarith
      have hge : 2 ^ r * (2 * B) ≤ (x / (2 * B)) * B + x % B := by
        have h1 : 2 ^ (r + 1) * B ≤ (x / (2 * B)) * B := Nat.mul_le_mul_right B hq2
        have h2 : 2 ^ r * (2 * B) = 2 ^ (r + 1) * B := by rw [pow_succ]; ring
        omega
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hM0 (Nat.pow_le_pow_right (by decide) hge))
    rw [hlo_x, Bool.and_false, hhi_shift, Bool.false_or, hrhs_f, Bool.and_false]

private theorem testBit_spreadLoop (r W k M M0 : ℕ) (hW : 0 < W)
    (hM0 : M0 < 2 ^ (2 ^ (r + k) * W))
    (hM : ∀ x, M.testBit x =
      (decide (x % (2 * W * 2 ^ k) < W * 2 ^ k) &&
        M0.testBit ((x / (2 * W * 2 ^ k)) * (W * 2 ^ k) + x % (W * 2 ^ k)))) :
    ∀ x, (spreadLoop r W k M).testBit x =
      (decide (x % (2 * W) < W) && M0.testBit ((x / (2 * W)) * W + x % W)) := by
  induction k generalizing r M with
  | zero =>
    simpa [spreadLoop] using hM
  | succ k ih =>
    simp only [spreadLoop]
    set B := W * (1 <<< k)
    have hBeq : B = W * 2 ^ k := by simp [B, Nat.shiftLeft_eq]
    have hBpos : 0 < B := by rw [hBeq]; positivity
    have h4B : 4 * B = 2 * W * 2 ^ (k + 1) := by rw [hBeq, pow_succ]; ring
    have h2B : 2 * B = W * 2 ^ (k + 1) := by rw [hBeq, pow_succ]; ring
    have hM0' : M0 < 2 ^ (2 ^ r * (2 * B)) := by
      have hexp : 2 ^ r * (2 * B) = 2 ^ (r + (k + 1)) * W := by
        rw [hBeq, show r + (k + 1) = r + k + 1 by omega, pow_add, pow_succ]; ring
      rwa [hexp]
    have hM' : ∀ x, M.testBit x =
        (decide (x % (4 * B) < 2 * B) && M0.testBit ((x / (4 * B)) * (2 * B) + x % (2 * B))) := by
      intro x; rw [h4B, h2B]; exact hM x
    have hstep := spreadStep_spec r B M M0 hBpos hM0' hM'
    apply ih (r + 1) _ (by rwa [show r + 1 + k = r + (k + 1) by omega])
    intro x
    have h2W : 2 * W * 2 ^ k = 2 * B := by rw [hBeq]; ring
    rw [h2W, ← hBeq]
    exact hstep x

theorem testBit_insertBitMask {L i M : ℕ} (hi : i < L) (hM : M < 2 ^ (2 ^ (L - 1))) (x : ℕ) :
    (insertBitMask L i M).testBit x = M.testBit (delBit i x) := by
  unfold insertBitMask
  set W := 1 <<< i
  have hWeq : W = 2 ^ i := by simp [W, Nat.shiftLeft_eq]
  have hWpos : 0 < W := by rw [hWeq]; positivity
  have hM0 : M < 2 ^ (2 ^ (0 + (L - 1 - i)) * W) := by
    have hexp : 2 ^ (0 + (L - 1 - i)) * W = 2 ^ (L - 1) := by
      rw [hWeq, zero_add, ← pow_add]; congr 1; omega
    rwa [hexp]
  have hinit : ∀ y, M.testBit y =
      (decide (y % (2 * W * 2 ^ (L - 1 - i)) < W * 2 ^ (L - 1 - i)) &&
        M.testBit ((y / (2 * W * 2 ^ (L - 1 - i))) * (W * 2 ^ (L - 1 - i)) +
          y % (W * 2 ^ (L - 1 - i)))) := by
    intro y
    have hN : W * 2 ^ (L - 1 - i) = 2 ^ (L - 1) := by
      rw [hWeq, ← pow_add]; congr 1; omega
    have h2N : 2 * W * 2 ^ (L - 1 - i) = 2 * 2 ^ (L - 1) := by rw [← hN]; ring
    rw [h2N, hN]
    by_cases hy : y < 2 ^ (L - 1)
    · have hy2 : y < 2 * 2 ^ (L - 1) := by omega
      simp [Nat.mod_eq_of_lt hy2, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hy2, hy]
    · have hm0 : M.testBit y = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm0]
      by_cases hlt : y % (2 * 2 ^ (L - 1)) < 2 ^ (L - 1)
      · have hqpos : 1 ≤ y / (2 * 2 ^ (L - 1)) := by
          have hdm := Nat.div_add_mod y (2 * 2 ^ (L - 1))
          by_contra h0
          have hq0 : y / (2 * 2 ^ (L - 1)) = 0 := Nat.eq_zero_of_not_pos h0
          rw [hq0, mul_zero, zero_add] at hdm
          omega
        have hge : 2 ^ (L - 1) ≤ (y / (2 * 2 ^ (L - 1))) * 2 ^ (L - 1) + y % 2 ^ (L - 1) := by
          have := Nat.mul_le_mul_right (2 ^ (L - 1)) hqpos
          omega
        have hm1 : M.testBit ((y / (2 * 2 ^ (L - 1))) * 2 ^ (L - 1) + y % 2 ^ (L - 1)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hge))
        simp [hlt, hm1]
      · simp [hlt]
  have hS := testBit_spreadLoop 0 W (L - 1 - i) M M hWpos hM0 hinit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, hS x]
  have hdel : delBit i x = (x / (2 * W)) * W + x % W := by
    unfold delBit
    have h2W : 2 * W = 2 ^ (i + 1) := by rw [hWeq, pow_succ]; ring
    rw [h2W, hWeq]; ring
  rw [hdel]
  by_cases hlow : x % (2 * W) < W
  · have hshift : (decide (W ≤ x) && (spreadLoop 0 W (L - 1 - i) M).testBit (x - W)) = false := by
      by_cases hWx : W ≤ x
      · rw [hS (x - W)]
        have hmod : (x - W) % (2 * W) = x % (2 * W) + W := by
          have hdm := Nat.div_add_mod x (2 * W)
          have hqpos : 1 ≤ x / (2 * W) := by
            by_contra h0
            have hq0 : x / (2 * W) = 0 := Nat.eq_zero_of_not_pos h0
            rw [hq0, mul_zero, zero_add] at hdm
            omega
          have hdecomp : x = (x / (2 * W)) * (2 * W) + x % (2 * W) := by linarith
          have hsplit : (x / (2 * W) - 1) * (2 * W) + 2 * W = (x / (2 * W)) * (2 * W) :=
            pred_mul_add_eq hqpos
          have heq : x - W = (x / (2 * W) - 1) * (2 * W) + (x % (2 * W) + W) := by omega
          rw [heq, mod_mul_add_of_lt (by omega)]
        have hnot : ¬ ((x - W) % (2 * W) < W) := by rw [hmod]; omega
        simp [hnot]
      · simp [hWx]
    simp [hlow, hshift]
  · have hWx : W ≤ x := by
      have := Nat.mod_le x (2 * W); omega
    have hdecomp : x = (x / (2 * W)) * (2 * W) + x % (2 * W) := by
      have := Nat.div_add_mod x (2 * W); linarith
    have hrem_lt : x % (2 * W) < 2 * W := Nat.mod_lt x (by omega)
    have hsub_eq : x - W = (x / (2 * W)) * (2 * W) + (x % (2 * W) - W) := by omega
    have hsub_mod2 : (x - W) % (2 * W) = x % (2 * W) - W := by
      rw [hsub_eq, mod_mul_add_of_lt (by omega)]
    have hsub_div2 : (x - W) / (2 * W) = x / (2 * W) := by
      rw [hsub_eq, div_mul_add_of_lt (by omega)]
    have hsub_mod1 : (x - W) % W = x % W := by
      have : x = (x - W) + W := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mod_right]
    rw [hS (x - W), hsub_mod2, hsub_div2, hsub_mod1]
    have hltW : x % (2 * W) - W < W := by omega
    simp [hlow, hWx, hltW]

theorem insertBitMask_lt {L i M : ℕ} (hi : i < L) (hM : M < 2 ^ (2 ^ (L - 1))) :
    insertBitMask L i M < 2 ^ (2 ^ L) := by
  apply lt_two_pow_of_testBit_eq_false
  intro x hx
  rw [testBit_insertBitMask hi hM x]
  have hge : 2 ^ (L - 1) ≤ delBit i x := by
    unfold delBit
    have h2 : 2 ^ L = 2 ^ (L - 1 - i) * 2 ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    have hdiv : 2 ^ (L - 1 - i) ≤ x / 2 ^ (i + 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← h2]; exact hx
    have hmul : 2 ^ (L - 1) ≤ (x / 2 ^ (i + 1)) * 2 ^ i := by
      have := Nat.mul_le_mul_right (2 ^ i) hdiv
      rw [← pow_add] at this
      have hexp : L - 1 - i + i = L - 1 := by omega
      rwa [hexp] at this
    omega
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hge))

/-! ### Complete bitmask DP solver `gameState` -/

/-- OR of `insertBitMask L j goodPrev` over `0 ≤ j < m`. -/
def winMaskFromAux (L goodPrev : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => winMaskFromAux L goodPrev m ||| insertBitMask L m goodPrev

/-- One length-extension step of the bitmask DP: from `(palMask L, winMask L, loseMask L)`
compute `(palMask (L + 1), winMask (L + 1), loseMask (L + 1))`. -/
def nextGameState (L : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let goodPrev := st.1 ||| st.2.2
  let p := palMask (L + 1)
  let wRaw := winMaskFromAux (L + 1) goodPrev (L + 1)
  let w := wRaw &&& (fullMask (L + 1) ^^^ p)
  let l := fullMask (L + 1) ^^^ (p ||| w)
  (p, w, l)

/-- Exact bitmask DP computing `(palMask L, winMask L, loseMask L)` for all `2^L` words of
length `L` in `O(L^3)` total GMP bitwise operations. -/
def gameState : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | L + 1 => nextGameState L (gameState L)

theorem gameState_zero : gameState 0 = (1, 0, 0) := rfl

theorem gameState_succ (L : ℕ) : gameState (L + 1) = nextGameState L (gameState L) := rfl

theorem winMaskFromAux_lt {L goodPrev m : ℕ} (hm : m ≤ L) (hg : goodPrev < 2 ^ (2 ^ (L - 1))) :
    winMaskFromAux L goodPrev m < 2 ^ (2 ^ L) := by
  induction m with
  | zero => simp [winMaskFromAux]
  | succ m ih =>
    simp only [winMaskFromAux]
    exact Nat.or_lt_two_pow (ih (by omega)) (insertBitMask_lt (by omega) hg)

theorem testBit_winMaskFromAux {L goodPrev m : ℕ} (hm : m ≤ L)
    (hg : goodPrev < 2 ^ (2 ^ (L - 1))) (x : ℕ) :
    (winMaskFromAux L goodPrev m).testBit x =
      decide (∃ i < m, goodPrev.testBit (delBit i x) = true) := by
  induction m with
  | zero => simp [winMaskFromAux]
  | succ m ih =>
    simp only [winMaskFromAux, Nat.testBit_or]
    rw [ih (by omega), testBit_insertBitMask (by omega) hg x]
    have hb : goodPrev.testBit (delBit m x) = decide (goodPrev.testBit (delBit m x) = true) := by
      cases goodPrev.testBit (delBit m x) <;> rfl
    rw [hb, ← Bool.decide_or]
    apply decide_eq_decide.mpr
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hlt : i < m
      · exact Or.inl ⟨i, hlt, h⟩
      · have : i = m := by omega
        subst this; exact Or.inr h

/-- Soundness and completeness of `gameState L`: all three bitmasks are `< 2^(2^L)` and match
`IsPalindrome`, `IsWinning`, and `IsLosing` bit-for-bit on every word of length `L`. -/
theorem gameState_spec (L : ℕ) :
    let st := gameState L
    st.1 < 2 ^ (2 ^ L) ∧ st.2.1 < 2 ^ (2 ^ L) ∧ st.2.2 < 2 ^ (2 ^ L) ∧
    ∀ x < 2 ^ L,
      st.1.testBit x = decide (IsPalindrome (bitsToWord L x)) ∧
      st.2.1.testBit x = decide (IsWinning (bitsToWord L x)) ∧
      st.2.2.testBit x = decide (IsLosing (bitsToWord L x)) := by
  induction L with
  | zero =>
    refine ⟨by norm_num [gameState], by norm_num [gameState], by norm_num [gameState], ?_⟩
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    have hpal : IsPalindrome (bitsToWord 0 0) := isPalindrome_nil
    have hnw : ¬ IsWinning (bitsToWord 0 0) := not_isWinning_of_isPalindrome hpal
    have hnl : ¬ IsLosing (bitsToWord 0 0) := not_isLosing_of_isPalindrome hpal
    simp [gameState, hpal, hnw, hnl]
  | succ L ih =>
    rcases ih with ⟨hpPrev, _, hlPrev, hspecPrev⟩
    set pPrev := (gameState L).1
    set lPrev := (gameState L).2.2
    set goodPrev := pPrev ||| lPrev
    have hgood_lt : goodPrev < 2 ^ (2 ^ L) := Nat.or_lt_two_pow hpPrev hlPrev
    set p := palMask (L + 1)
    set wRaw := winMaskFromAux (L + 1) goodPrev (L + 1)
    set w := wRaw &&& (fullMask (L + 1) ^^^ p)
    set l := fullMask (L + 1) ^^^ (p ||| w)
    have hplt : p < 2 ^ (2 ^ (L + 1)) := palMask_lt (L + 1)
    have hflt : fullMask (L + 1) < 2 ^ (2 ^ (L + 1)) := fullMask_lt (L + 1)
    have hwlt : w < 2 ^ (2 ^ (L + 1)) := Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hflt hplt)
    have hllt : l < 2 ^ (2 ^ (L + 1)) := Nat.xor_lt_two_pow hflt (Nat.or_lt_two_pow hplt hwlt)
    refine ⟨hplt, hwlt, hllt, fun x hx => ?_⟩
    have hp_bit : p.testBit x = decide (IsPalindrome (bitsToWord (L + 1) x)) :=
      testBit_palMask (L + 1) x hx
    have hwRaw_bit : wRaw.testBit x =
        decide (∃ i < L + 1, goodPrev.testBit (delBit i x) = true) :=
      testBit_winMaskFromAux (L := L + 1) (le_refl _) (by simpa using hgood_lt) x
    have hw_equiv : (∃ i < L + 1, goodPrev.testBit (delBit i x) = true) ↔
        ∃ u, DeletesTo (bitsToWord (L + 1) x) u ∧ (IsPalindrome u ∨ IsLosing u) := by
      constructor
      · rintro ⟨i, hi, hgb⟩
        have hdel_lt : delBit i x < 2 ^ L := by
          simpa using delBit_lt hi hx
        have hu_eq : (bitsToWord (L + 1) x).eraseIdx i = bitsToWord L (delBit i x) := by
          have h1 := wordToBits_eraseIdx (w := bitsToWord (L + 1) x) (i := i) (by simp [hi])
          rw [wordToBits_bitsToWord hx] at h1
          have hlen : ((bitsToWord (L + 1) x).eraseIdx i).length = L := by
            rw [List.length_eraseIdx_of_lt (by simp [hi]), bitsToWord_length]; omega
          rw [← bitsToWord_wordToBits ((bitsToWord (L + 1) x).eraseIdx i), hlen, h1]
        refine ⟨bitsToWord L (delBit i x), ⟨i, by simp [hi], hu_eq.symm⟩, ?_⟩
        simp only [goodPrev, Nat.testBit_or, Bool.or_eq_true] at hgb
        have hs := hspecPrev (delBit i x) hdel_lt
        rw [hs.1, hs.2.2] at hgb
        simpa [decide_eq_true_eq] using hgb
      · rintro ⟨u, ⟨i, hi, rfl⟩, hu⟩
        have hi' : i < L + 1 := by simpa using hi
        have hdel_lt : delBit i x < 2 ^ L := by
          simpa using delBit_lt hi' hx
        have hu_eq : (bitsToWord (L + 1) x).eraseIdx i = bitsToWord L (delBit i x) := by
          have h1 := wordToBits_eraseIdx (w := bitsToWord (L + 1) x) (i := i) hi
          rw [wordToBits_bitsToWord hx] at h1
          have hlen : ((bitsToWord (L + 1) x).eraseIdx i).length = L := by
            rw [List.length_eraseIdx_of_lt hi, bitsToWord_length]; omega
          rw [← bitsToWord_wordToBits ((bitsToWord (L + 1) x).eraseIdx i), hlen, h1]
        refine ⟨i, hi', ?_⟩
        simp only [goodPrev, Nat.testBit_or, Bool.or_eq_true]
        have hs := hspecPrev (delBit i x) hdel_lt
        rw [hs.1, hs.2.2]
        rw [hu_eq] at hu
        simpa [decide_eq_true_eq] using hu
    have hw_bit : w.testBit x = decide (IsWinning (bitsToWord (L + 1) x)) := by
      simp only [w, Nat.testBit_and, Nat.testBit_xor, testBit_fullMask, hx, decide_true,
        hp_bit, hwRaw_bit]
      have hdec : (decide (∃ i < L + 1, goodPrev.testBit (delBit i x) = true) &&
          (true ^^ decide (IsPalindrome (bitsToWord (L + 1) x)))) =
          decide (¬ IsPalindrome (bitsToWord (L + 1) x) ∧
            ∃ i < L + 1, goodPrev.testBit (delBit i x) = true) := by
        by_cases h1 : ∃ i < L + 1, goodPrev.testBit (delBit i x) = true <;>
          by_cases h2 : IsPalindrome (bitsToWord (L + 1) x) <;>
          simp [h2]
      rw [hdec]
      apply decide_eq_decide.mpr
      rw [isWinning_iff, ← hw_equiv]
    have hl_bit : l.testBit x = decide (IsLosing (bitsToWord (L + 1) x)) := by
      simp only [l, Nat.testBit_xor, Nat.testBit_or, testBit_fullMask, hx, decide_true,
        hp_bit, hw_bit]
      unfold IsLosing
      by_cases hpal : IsPalindrome (bitsToWord (L + 1) x) <;>
        by_cases hwin : IsWinning (bitsToWord (L + 1) x) <;>
        simp [hpal, hwin]
    exact ⟨hp_bit, hw_bit, hl_bit⟩

theorem isLosing_iff_gameState (w : List Bool) :
    IsLosing w ↔ (gameState w.length).2.2.testBit (wordToBits w) = true := by
  have hspec := (gameState_spec w.length).2.2.2 (wordToBits w) (wordToBits_lt w)
  rw [bitsToWord_wordToBits] at hspec
  rw [hspec.2.2, decide_eq_true_eq]

theorem isWinning_iff_gameState (w : List Bool) :
    IsWinning w ↔ (gameState w.length).2.1.testBit (wordToBits w) = true := by
  have hspec := (gameState_spec w.length).2.2.2 (wordToBits w) (wordToBits_lt w)
  rw [bitsToWord_wordToBits] at hspec
  rw [hspec.2.1, decide_eq_true_eq]

/-! ### Profile-band automaton `outOfBandMask` -/

/-- Exact 4-state bitmask automaton tracking `(d_j = -1, d_j = 0, d_j = +1, exited [-1, 1])`
for all `2^L` binary words of length `L` simultaneously. -/
def profileBandLoop (L : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, fullMask L, 0, 0)
  | j + 1 =>
    let (mN, mZ, mP, mB) := profileBandLoop L j
    let full := fullMask L
    let bL := bitMask L j
    let bR := bitMask L (L - 1 - j)
    let nbL := full ^^^ bL
    let nbR := full ^^^ bR
    let stepPos := bL &&& nbR
    let stepNeg := nbL &&& bR
    let stepZero := (bL &&& bR) ||| (nbL &&& nbR)
    let mB' := mB ||| (mP &&& stepPos) ||| (mN &&& stepNeg)
    let mP' := (mP &&& stepZero) ||| (mZ &&& stepPos)
    let mZ' := (mZ &&& stepZero) ||| (mP &&& stepNeg) ||| (mN &&& stepPos)
    let mN' := (mN &&& stepZero) ||| (mZ &&& stepNeg)
    (mN', mZ', mP', mB')

/-- Exact `2^L`-bit mask of all length-`L` words whose profile leaves `[-1, 1]` at some
depth `j ≤ L / 2`. -/
def outOfBandMask (L : ℕ) : ℕ :=
  (profileBandLoop L (L / 2)).2.2.2

theorem profileBandLoop_spec (L j : ℕ) (hj : j ≤ L / 2) (x : ℕ) (hx : x < 2 ^ L) :
    let st := profileBandLoop L j
    let w := bitsToWord L x
    let inBand := ∀ r ≤ j, |profileDiff w r| ≤ 1
    st.1.testBit x = decide (inBand ∧ profileDiff w j = -1) ∧
    st.2.1.testBit x = decide (inBand ∧ profileDiff w j = 0) ∧
    st.2.2.1.testBit x = decide (inBand ∧ profileDiff w j = 1) ∧
    st.2.2.2.testBit x = decide (¬ inBand) := by
  induction j with
  | zero =>
    have h0 : profileDiff (bitsToWord L x) 0 = 0 := profileDiff_zero _
    have hin : ∀ r ≤ 0, |profileDiff (bitsToWord L x) r| ≤ 1 := by
      intro r hr
      have : r = 0 := by omega
      subst this; simp [h0]
    simp [profileBandLoop, testBit_fullMask, hx, h0]
  | succ m ih =>
    have hm : m ≤ L / 2 := by omega
    rcases ih hm with ⟨hN, hZ, hP, hB⟩
    set w := bitsToWord L x
    have hm_lt : m < w.length := by simp [w]; omega
    have hm_ltL : m < L := by omega
    have hm_rltL : L - 1 - m < L := by omega
    have hstep := profileDiff_succ (w := w) hm_lt
    have hwL : w[m]'hm_lt = x.testBit m := bitsToWord_getElem L x m hm_ltL
    have hwR : w[w.length - 1 - m]'(by omega) = x.testBit (L - 1 - m) := by
      have hlen : w.length = L := bitsToWord_length L x
      simp only [hlen]
      exact bitsToWord_getElem L x (L - 1 - m) hm_rltL
    rw [hwL, hwR] at hstep
    have hbitL : (bitMask L m).testBit x = x.testBit m := by
      rw [testBit_bitMask hm_ltL x]; simp [hx]
    have hbitR : (bitMask L (L - 1 - m)).testBit x = x.testBit (L - 1 - m) := by
      rw [testBit_bitMask hm_rltL x]; simp [hx]
    have hin_succ : (∀ r ≤ m + 1, |profileDiff w r| ≤ 1) ↔
        (∀ r ≤ m, |profileDiff w r| ≤ 1) ∧ |profileDiff w (m + 1)| ≤ 1 := by
      constructor
      · intro h; exact ⟨fun r hr => h r (by omega), h (m + 1) (le_refl _)⟩
      · rintro ⟨h1, h2⟩ r hr
        by_cases hle : r ≤ m
        · exact h1 r hle
        · have : r = m + 1 := by omega
          subst this; exact h2
    simp only [profileBandLoop, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      testBit_fullMask, hx, decide_true, hbitL, hbitR, hN, hZ, hP, hB, hin_succ]
    by_cases hin : ∀ r ≤ m, |profileDiff w r| ≤ 1
    · have hcur : |profileDiff w m| ≤ 1 := hin m (le_refl m)
      have habs := abs_le.mp hcur
      have hcases : profileDiff w m = -1 ∨ profileDiff w m = 0 ∨ profileDiff w m = 1 := by omega
      rcases hcases with hd | hd | hd <;>
        cases hxL : x.testBit m <;> cases hxR : x.testBit (L - 1 - m) <;>
        simp_all [bitVal]
    · simp [hin]

/-- Bridge theorem: if `loseMask (2k + 1)` and `outOfBandMask (2k + 1)` are bitwise disjoint,
then `PalindromeProfileConjectureAt k` holds for ALL `2^(2k + 1)` binary words. -/
theorem conjectureAt_of_mask_disjoint (k : ℕ)
    (h : ((gameState (2 * k + 1)).2.2 &&& outOfBandMask (2 * k + 1)) = 0) :
    PalindromeProfileConjectureAt k := by
  intro w hw hl j hj
  set x := wordToBits w
  have hx : x < 2 ^ (2 * k + 1) := by rw [← hw]; exact wordToBits_lt w
  have hbit0 : (((gameState (2 * k + 1)).2.2 &&& outOfBandMask (2 * k + 1)).testBit x) = false := by
    rw [h]; simp
  rw [Nat.testBit_and] at hbit0
  have hl_bit : (gameState (2 * k + 1)).2.2.testBit x = true := by
    have := (isLosing_iff_gameState w).mp hl
    rwa [hw] at this
  rw [hl_bit, Bool.true_and] at hbit0
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hob := (profileBandLoop_spec (2 * k + 1) k (by omega) x hx).2.2.2
  have hob' : (outOfBandMask (2 * k + 1)).testBit x =
      decide (¬ ∀ r ≤ k, |profileDiff (bitsToWord (2 * k + 1) x) r| ≤ 1) := by
    unfold outOfBandMask
    rw [hdiv]
    exact hob
  rw [hob', decide_eq_false_iff_not, not_not] at hbit0
  have hbw : bitsToWord (2 * k + 1) x = w := by rw [← hw]; exact bitsToWord_wordToBits w
  rw [hbw] at hbit0
  exact hbit0 j hj

/-! ### Exact `O(L)` SWAR bit-population counter for `losingCount L` -/

/-- One SWAR reduction step combining adjacent `2^s`-bit fields into `2^(s+1)`-bit sums. -/
def swarStep (L s M : ℕ) : ℕ :=
  let w := 1 <<< s
  let mask := repDoub (2 * w) (onesMask w) (L - 1 - s)
  (M &&& mask) + ((M >>> w) &&& mask)

/-- Recursive SWAR popcount over `L` levels for a `2^L`-bit mask `M`. -/
def swarPopcountAux (L : ℕ) : ℕ → ℕ → ℕ
  | 0, M => M
  | s + 1, M => swarStep L s (swarPopcountAux L s M)

/-- Exact population count of a `2^L`-bit mask in `L` GMP arithmetic steps. -/
def swarPopcount (L M : ℕ) : ℕ :=
  swarPopcountAux L L M

private theorem testBit_add_of_disjoint_fields {w A B : ℕ} (hw : 0 < w)
    (hA : ∀ q, (A / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) < 2 ^ (2 * w - 1))
    (hB : ∀ q, (B / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) < 2 ^ (2 * w - 1)) :
    ∀ q, ((A + B) / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) =
      (A / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) + (B / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) := by
  intro q
  suffices hcarry : ∀ n, (A + B) / 2 ^ (n * (2 * w)) = A / 2 ^ (n * (2 * w)) + B / 2 ^ (n * (2 * w)) by
    have h0 := hcarry q
    have hA_lt := hA q
    have hB_lt := hB q
    have h2 := two_pow_double_eq hw
    have hsum_lt : (A / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) +
        (B / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) < 2 ^ (2 * w) := by omega
    rw [h0, Nat.add_mod, Nat.mod_eq_of_lt hsum_lt]
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hexp : (m + 1) * (2 * w) = m * (2 * w) + 2 * w := by ring
    rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih]
    set a := A / 2 ^ (m * (2 * w))
    set b := B / 2 ^ (m * (2 * w))
    set M := 2 ^ (2 * w)
    have ha : a % M < 2 ^ (2 * w - 1) := hA m
    have hb : b % M < 2 ^ (2 * w - 1) := hB m
    have h2 : M = 2 * 2 ^ (2 * w - 1) := two_pow_double_eq hw
    have hsum : a % M + b % M < M := by omega
    have hdecomp : a + b = (a / M + b / M) * M + (a % M + b % M) := by
      have h1 := Nat.div_add_mod a M
      have h2' := Nat.div_add_mod b M
      linarith
    rw [hdecomp, div_mul_add_of_lt hsum]

private theorem field_and_mask_eq {L s M : ℕ} (hs : s < L) (hM : M < 2 ^ (2 ^ L)) (q : ℕ) :
    let w := 1 <<< s
    let mask := repDoub (2 * w) (onesMask w) (L - 1 - s)
    ((M &&& mask) / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) =
      (M / 2 ^ (q * (2 * w))) % 2 ^ w := by
  intro w mask
  have hWeq : w = 2 ^ s := by simp [w, Nat.shiftLeft_eq]
  have hWpos : 0 < w := by rw [hWeq]; positivity
  have hones : onesMask w < 2 ^ (2 * w) :=
    lt_of_lt_of_le (onesMask_lt w) (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      testBit_repDoub (2 * w) (onesMask w) (L - 1 - s) _ (by omega) hones, testBit_onesMask]
  have hexp : 2 * w * 2 ^ (L - 1 - s) = 2 ^ L := by
    rw [hWeq, show 2 * 2 ^ s = 2 ^ (s + 1) by rw [pow_succ]; ring, ← pow_add]
    congr 1; omega
  rw [hexp]
  by_cases hb1 : b < w
  · have hb2 : b < 2 * w := by omega
    have hmod : (b + q * (2 * w)) % (2 * w) = b := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb2]
    rw [hmod]
    by_cases hltL : b + q * (2 * w) < 2 ^ L
    · simp [hb1, hb2, hltL]
    · have hm0 : M.testBit (b + q * (2 * w)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hb1, hb2, hltL, hm0]
  · by_cases hb2 : b < 2 * w
    · have hmod : (b + q * (2 * w)) % (2 * w) = b := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb2]
      rw [hmod]
      simp [hb1, hb2]
    · simp [hb1, hb2]

private theorem swarPopcountAux_spec (L s M : ℕ) (hs : s ≤ L) (hM : M < 2 ^ (2 ^ L)) :
    swarPopcountAux L s M < 2 ^ (2 ^ L) ∧
    ∀ q, ((swarPopcountAux L s M) / 2 ^ (q * 2 ^ s)) % 2 ^ (2 ^ s) =
      ((Finset.range (2 ^ s)).filter fun j => M.testBit (q * 2 ^ s + j)).card := by
  induction s with
  | zero =>
    refine ⟨hM, fun q => ?_⟩
    simp only [swarPopcountAux, pow_zero, mul_one, pow_one, Finset.range_one]
    have hbit : (M / 2 ^ q) % 2 = if M.testBit q then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : (M / 2 ^ q) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (M / 2 ^ q) % 2 = 1
      · simp [h1]
      · have h0 : (M / 2 ^ q) % 2 = 0 := by omega
        simp [h0]
    rw [hbit]
    cases h : M.testBit q <;> simp [Finset.filter_singleton, h]
  | succ s ih =>
    rcases ih (by omega) with ⟨hprev_lt, hprev_field⟩
    set P := swarPopcountAux L s M
    set w := 1 <<< s
    have hWeq : w = 2 ^ s := by simp [w, Nat.shiftLeft_eq]
    have hWpos : 0 < w := by rw [hWeq]; positivity
    have h2W : 2 * w = 2 ^ (s + 1) := by rw [hWeq, pow_succ]; ring
    set mask := repDoub (2 * w) (onesMask w) (L - 1 - s)
    set A := P &&& mask
    set B := (P >>> w) &&& mask
    have hA_field : ∀ q, (A / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) =
        ((Finset.range (2 ^ s)).filter fun j => M.testBit ((2 * q) * 2 ^ s + j)).card := by
      intro q
      have hf := field_and_mask_eq (L := L) (s := s) (M := P) (by omega) hprev_lt q
      dsimp only at hf
      change (A / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) = _
      rw [hf, show (1 <<< s) = 2 ^ s from hWeq]
      have heq : q * (2 * 2 ^ s) = (2 * q) * 2 ^ s := by ring
      rw [heq]
      exact hprev_field (2 * q)
    have hB_field : ∀ q, (B / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) =
        ((Finset.range (2 ^ s)).filter fun j => M.testBit ((2 * q + 1) * 2 ^ s + j)).card := by
      intro q
      have hshift_lt : P >>> w < 2 ^ (2 ^ L) := by
        rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hprev_lt
      have hf := field_and_mask_eq (L := L) (s := s) (M := P >>> w) (by omega) hshift_lt q
      dsimp only at hf
      change (B / 2 ^ (q * (2 * w))) % 2 ^ (2 * w) = _
      rw [hf, show (1 <<< s) = 2 ^ s from hWeq, Nat.shiftRight_eq_div_pow, hWeq,
          Nat.div_div_eq_div_mul, ← pow_add]
      have heq : 2 ^ s + q * (2 * 2 ^ s) = (2 * q + 1) * 2 ^ s := by ring
      rw [heq]
      exact hprev_field (2 * q + 1)
    have hcard_lt : ∀ f : ℕ → Bool,
        ((Finset.range (2 ^ s)).filter fun j => f j = true).card < 2 ^ (2 * w - 1) := by
      intro f
      have hle : ((Finset.range (2 ^ s)).filter fun j => f j = true).card ≤ 2 ^ s := by
        simpa using Finset.card_filter_le (Finset.range (2 ^ s)) (fun j => f j = true)
      have hpow_lt : 2 ^ s < 2 ^ (2 * 2 ^ s - 1) := by
        apply Nat.pow_lt_pow_right (by decide)
        have h1 : s < 2 ^ s := Nat.lt_two_pow_self
        have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        omega
      rw [hWeq]
      exact lt_of_le_of_lt hle hpow_lt
    have hAB := testBit_add_of_disjoint_fields (A := A) (B := B) hWpos
      (fun q => by rw [hA_field q]; exact hcard_lt _)
      (fun q => by rw [hB_field q]; exact hcard_lt _)
    have hfield_succ : ∀ q, ((A + B) / 2 ^ (q * 2 ^ (s + 1))) % 2 ^ (2 ^ (s + 1)) =
        ((Finset.range (2 ^ (s + 1))).filter fun j => M.testBit (q * 2 ^ (s + 1) + j)).card := by
      intro q
      conv_lhs => rw [← h2W]
      rw [hAB q, hA_field q, hB_field q]
      have hsplit : Finset.range (2 ^ (s + 1)) =
          Finset.range (2 ^ s) ∪ (Finset.range (2 ^ s)).image (fun j => j + 2 ^ s) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro ha
          rw [pow_succ] at ha
          by_cases hlt : a < 2 ^ s
          · exact Or.inl hlt
          · exact Or.inr ⟨a - 2 ^ s, by omega, by omega⟩
        · rintro (h1 | ⟨j, hj, rfl⟩)
          · rw [pow_succ]; omega
          · rw [pow_succ]; omega
      have hdisj : Disjoint (Finset.range (2 ^ s))
          ((Finset.range (2 ^ s)).image (fun j => j + 2 ^ s)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_range, Finset.mem_image] at ha1 ha2
        rcases ha2 with ⟨j, _, rfl⟩
        omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      · congr 1; ext j
        have heq : 2 * q * 2 ^ s + j = q * 2 ^ (s + 1) + j := by rw [pow_succ]; ring
        simp [heq]
      · refine Finset.card_bij (fun j _ => j + 2 ^ s) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
          have heq : q * 2 ^ (s + 1) + (j + 2 ^ s) = (2 * q + 1) * 2 ^ s + j := by
            rw [pow_succ]; ring
          exact ⟨⟨j, hj.1, rfl⟩, by rw [heq]; exact hj.2⟩
        · intro a _ b _ hab; omega
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hy
          rcases hy with ⟨⟨j, hj, rfl⟩, hbit⟩
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          have heq : (2 * q + 1) * 2 ^ s + j = q * 2 ^ (s + 1) + (j + 2 ^ s) := by
            rw [pow_succ]; ring
          exact ⟨hj, by rw [heq]; exact hbit⟩
    have hlt_succ : A + B < 2 ^ (2 ^ L) := by
      have hqnum : 2 ^ L = 2 ^ (L - 1 - s) * (2 * w) := by
        rw [h2W, ← pow_add]; congr 1; omega
      have hones : onesMask w < 2 ^ (2 * w) :=
        lt_of_lt_of_le (onesMask_lt w) (Nat.pow_le_pow_right (by decide) (by omega))
      have hmask_lt : mask < 2 ^ (2 ^ L) := by
        have := repDoub_lt (2 * w) (onesMask w) (L - 1 - s) hones
        have hexp : 2 * w * 2 ^ (L - 1 - s) = 2 ^ L := by rw [hqnum]; ring
        rwa [hexp] at this
      have hAlt : A < 2 ^ (2 ^ L) := Nat.and_lt_two_pow _ hmask_lt
      have hBlt : B < 2 ^ (2 ^ L) := Nat.and_lt_two_pow _ hmask_lt
      suffices hdiv0 : (A + B) / 2 ^ (2 ^ L) = 0 by
        exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hdiv0
      have hcarry : ∀ n, (A + B) / 2 ^ (n * (2 * w)) =
          A / 2 ^ (n * (2 * w)) + B / 2 ^ (n * (2 * w)) := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          have hexp : (m + 1) * (2 * w) = m * (2 * w) + 2 * w := by ring
          rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              ← Nat.div_div_eq_div_mul, ihm]
          set a := A / 2 ^ (m * (2 * w))
          set b := B / 2 ^ (m * (2 * w))
          set K := 2 ^ (2 * w)
          have ha : a % K < 2 ^ (2 * w - 1) := by rw [hA_field m]; exact hcard_lt _
          have hb : b % K < 2 ^ (2 * w - 1) := by rw [hB_field m]; exact hcard_lt _
          have h2 : K = 2 * 2 ^ (2 * w - 1) := two_pow_double_eq hWpos
          have hsum : a % K + b % K < K := by omega
          have hdecomp : a + b = (a / K + b / K) * K + (a % K + b % K) := by
            have h1 := Nat.div_add_mod a K
            have h2' := Nat.div_add_mod b K
            linarith
          rw [hdecomp, div_mul_add_of_lt hsum]
      rw [hqnum, hcarry (2 ^ (L - 1 - s)), ← hqnum, Nat.div_eq_of_lt hAlt, Nat.div_eq_of_lt hBlt]
    exact ⟨hlt_succ, hfield_succ⟩

theorem swarPopcount_eq_card (L M : ℕ) (hM : M < 2 ^ (2 ^ L)) :
    swarPopcount L M = ((Finset.range (2 ^ L)).filter fun x => M.testBit x = true).card := by
  unfold swarPopcount
  have hspec := swarPopcountAux_spec L L M (le_refl L) hM
  have h0 := hspec.2 0
  simp only [zero_mul, pow_zero, Nat.div_one, zero_add] at h0
  rw [Nat.mod_eq_of_lt hspec.1] at h0
  exact h0

/-- Exact bridge theorem: `losingCount L` equals `swarPopcount L (gameState L).2.2`. -/
theorem losingCount_eq_swarPopcount (L : ℕ) :
    losingCount L = swarPopcount L (gameState L).2.2 := by
  have hspec := gameState_spec L
  rw [swarPopcount_eq_card L (gameState L).2.2 hspec.2.2.1]
  unfold losingCount
  refine Finset.card_bij (fun (v : Fin L → Bool) _ => wordToBits (List.ofFn v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
    refine ⟨by simpa using wordToBits_lt (List.ofFn v), ?_⟩
    have := (isLosing_iff_gameState (List.ofFn v)).mp hv
    simpa using this
  · intro v1 _ v2 _ heq
    have hlist : List.ofFn v1 = List.ofFn v2 := by
      have h1 := bitsToWord_wordToBits (List.ofFn v1)
      have h2 := bitsToWord_wordToBits (List.ofFn v2)
      simp only [List.length_ofFn] at h1 h2
      rw [← h1, ← h2, heq]
    funext i
    have := congrArg (fun l : List Bool => l[i.val]?) hlist
    simpa [List.getElem?_ofFn, i.isLt] using this
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    let v : Fin L → Bool := fun i => x.testBit i.val
    have hof : List.ofFn v = bitsToWord L x := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [List.getElem_ofFn, bitsToWord_getElem L x i (by simpa using hi1)]
    refine ⟨v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hof, isLosing_iff_gameState, bitsToWord_length, wordToBits_bitsToWord hx.1]
      exact hx.2
    · rw [hof, wordToBits_bitsToWord hx.1]

end PalindromeGame
