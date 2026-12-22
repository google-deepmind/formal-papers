module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `p`-Divisibility Arithmetic and the Language `{0, 1, +, |_p}`

This module formalizes the `p`-divisibility relation `Nat.PDvd p n m` (`∃ k : ℕ, m = n * p ^ k`),
positive-existential definability of natural-number multiplication from `(0, 1, +, |_p)` for every
prime `p` (following Pheidas 1987 and Denef 1979), and the computable first-order language
`FirstOrder.Language.pDivisibility` (`{0, 1, +, |_p}`) together with its canonical `ℕ`-structure
`FirstOrder.Language.pDivStructure p`.

It is proved under standard Lean axioms.

## Main declarations

- `Nat.PDvd`, `Nat.pDvd_def`, `Nat.pDvd_iff`, `Nat.pDvd_refl`, `Nat.PDvd.trans`, `Nat.PDvd.dvd`,
  `Nat.pDvd_one_left_iff`, `Nat.pDvd_zero_left_iff`, `Nat.PDvd.pos_of_pos`.
- `Nat.PDvdPowMul`, `Nat.pDvdPowMul_def`, `Nat.pDvdPowMul_iff`,
  `Nat.PDvdChooseTwo`, `Nat.pDvdChooseTwo_def`, `Nat.pDvdChooseTwo_iff`,
  `Nat.PDvdMulRel`, `Nat.pDvdMulRel_def`, `Nat.pDvdMulRel_iff`.
- `FirstOrder.PDivRel`, `FirstOrder.Language.pDivisibility`,
  `FirstOrder.Language.instComputableLanguagePDivisibility`,
  `FirstOrder.Language.pDivStructure`.

## References

* Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete
  subgroups*, arXiv:2408.13900 (2024) (source licensed under CC BY 4.0).
-/
public section

universe u v w

/-! ### 1. The `p`-Divisibility Relation and Positive-Existential Multiplication on `ℕ` -/

namespace Nat

/-- The *`p`-divisibility relation* `n |_p m` on natural numbers asserts that `m = n * p ^ k` for
some natural exponent `k : ℕ`. -/
def PDvd (p n m : ℕ) : Prop :=
  ∃ k : ℕ, m = n * p ^ k

theorem pDvd_def (p n m : ℕ) : PDvd p n m = (∃ k : ℕ, m = n * p ^ k) := by rfl

@[grind =]
theorem pDvd_iff {p n m : ℕ} : PDvd p n m ↔ ∃ k : ℕ, m = n * p ^ k := Iff.rfl

/-- `PDvd p` is reflexive on `ℕ`. -/
@[simp]
theorem pDvd_refl (p n : ℕ) : PDvd p n n := ⟨0, by simp⟩

/-- `PDvd p` is transitive on `ℕ`. -/
theorem PDvd.trans {p a b c : ℕ} (h₁ : PDvd p a b) (h₂ : PDvd p b c) : PDvd p a c := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, by rw [Nat.pow_add, Nat.mul_assoc]⟩

/-- `PDvd p n m` implies ordinary divisibility `n ∣ m`. -/
theorem PDvd.dvd {p n m : ℕ} (h : PDvd p n m) : n ∣ m := by
  rcases h with ⟨k, rfl⟩
  exact ⟨p ^ k, rfl⟩

@[simp]
theorem pDvd_one_left_iff {p u : ℕ} : PDvd p 1 u ↔ ∃ k : ℕ, u = p ^ k := by
  simp [pDvd_iff]

@[simp]
theorem pDvd_zero_left_iff {p m : ℕ} : PDvd p 0 m ↔ m = 0 := by
  simp [pDvd_iff]

/-- If `0 < p` and `0 < n`, then `PDvd p n m` implies `0 < m`. -/
theorem PDvd.pos_of_pos {p n m : ℕ} (hp : 0 < p) (hn : 0 < n) (h : PDvd p n m) : 0 < m := by
  rcases h with ⟨k, rfl⟩
  exact Nat.mul_pos hn (Nat.pow_pos hp)

/-- Positive-existential relation in `(0, 1, +, |_p)` characterizing that `u` is a power of `p`
and `z = a * u`. -/
def PDvdPowMul (p a u z : ℕ) : Prop :=
  PDvd p 1 u ∧ ∃ w : ℕ, PDvd p (p * a + 1) w ∧ PDvd p (p * a + 2) (w + u) ∧ w = p * z + u

theorem pDvdPowMul_def (p a u z : ℕ) :
    PDvdPowMul p a u z =
      (PDvd p 1 u ∧ ∃ w : ℕ,
        PDvd p (p * a + 1) w ∧ PDvd p (p * a + 2) (w + u) ∧ w = p * z + u) := by rfl

private lemma exp_eq_of_linear_pow_eq {p X k m n : ℕ} (hp : p.Prime) (hX : 1 ≤ X)
    (hndvd : ¬ p ∣ X) (heq : X * p ^ m + p ^ k = (X + 1) * p ^ n) : m = k := by
  have hp1 : 1 < p := hp.one_lt
  have hexp_n : (X + 1) * p ^ n = X * p ^ n + p ^ n := by ring
  have hnot_both_gt : ¬ (n < m ∧ n < k) := by
    rintro ⟨hnm, hnk⟩
    have h₁ : X * p ^ n < X * p ^ m :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp1 hnm) (by omega)
    have h₂ : p ^ n < p ^ k := Nat.pow_lt_pow_right hp1 hnk
    omega
  have hnot_both_lt : ¬ (m < n ∧ k < n) := by
    rintro ⟨hmn, hkn⟩
    have h₁ : X * p ^ m < X * p ^ n :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp1 hmn) (by omega)
    have h₂ : p ^ k < p ^ n := Nat.pow_lt_pow_right hp1 hkn
    omega
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rcases lt_trichotomy k n with hkn | rfl | hnk
    · exact False.elim (hnot_both_lt ⟨hmn, hkn⟩)
    · have hmul : X * p ^ m = X * p ^ k := by omega
      exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by omega) hmul)
    · exfalso
      have hdvd_rhs : p ^ (m + 1) ∣ (X + 1) * p ^ n :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) (X + 1)
      have hdvd_pk : p ^ (m + 1) ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
      have hdvd_lhs : p ^ (m + 1) ∣ X * p ^ m := by
        rw [← heq] at hdvd_rhs; exact (Nat.dvd_add_left hdvd_pk).mp hdvd_rhs
      rw [Nat.pow_succ, mul_comm X (p ^ m)] at hdvd_lhs
      exact hndvd ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp hdvd_lhs)
  · exact (Nat.pow_right_injective hp.two_le (by omega : p ^ k = p ^ m)).symm
  · rcases lt_trichotomy k n with hkn | rfl | hnk
    · exfalso
      have hdvd_rhs : p ^ (k + 1) ∣ (X + 1) * p ^ n :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) (X + 1)
      have hdvd_xm : p ^ (k + 1) ∣ X * p ^ m :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) X
      have hdvd_pk : p ^ (k + 1) ∣ p ^ k := by
        rw [← heq] at hdvd_rhs; exact (Nat.dvd_add_right hdvd_xm).mp hdvd_rhs
      have hle : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd_pk
      have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self k)
      omega
    · have hmul : X * p ^ m = X * p ^ k := by omega
      exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (by omega) hmul)
    · exact False.elim (hnot_both_gt ⟨hnm, hnk⟩)

/-- For every prime `p`, `PDvdPowMul p a u z` holds if and only if `u` is a power of `p` and
`z = a * u`. -/
theorem pDvdPowMul_iff {p a u z : ℕ} (hp : p.Prime) :
    PDvdPowMul p a u z ↔ (∃ k : ℕ, u = p ^ k) ∧ z = a * u := by
  constructor
  · rintro ⟨hu1, w, ⟨m, hw⟩, ⟨n, hwu⟩, hwz⟩
    obtain ⟨k, rfl⟩ := pDvd_one_left_iff.mp hu1
    refine ⟨⟨k, rfl⟩, ?_⟩
    have hndvd : ¬ p ∣ (p * a + 1) := fun hd ↦
      hp.not_dvd_one ((Nat.dvd_add_right ⟨a, rfl⟩).mp hd)
    have heq : (p * a + 1) * p ^ m + p ^ k = (p * a + 1 + 1) * p ^ n := by
      calc (p * a + 1) * p ^ m + p ^ k = w + p ^ k := by rw [hw]
        _ = (p * a + 2) * p ^ n := hwu
        _ = (p * a + 1 + 1) * p ^ n := rfl
    have hmk : m = k := exp_eq_of_linear_pow_eq hp (by omega) hndvd heq
    subst hmk
    have hw' : p * z + p ^ m = p * (a * p ^ m) + p ^ m := by
      calc p * z + p ^ m = w := hwz.symm
        _ = (p * a + 1) * p ^ m := hw
        _ = p * (a * p ^ m) + p ^ m := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel hw')
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    exact ⟨pDvd_one_left_iff.mpr ⟨k, rfl⟩, (p * a + 1) * p ^ k, ⟨k, rfl⟩, ⟨k, by ring⟩, by ring⟩

private def geomSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => B * geomSum B s + 1

private def triSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => B * triSum B s + s

private def choose2 : ℕ → ℕ
  | 0 => 0
  | s + 1 => choose2 s + s

private def quadSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => B * quadSum B s + choose2 s

private lemma sub_one_mul_geomSum (B : ℕ) (hB : 1 ≤ B) (s : ℕ) :
    (B - 1) * geomSum B s + 1 = B ^ s := by
  induction s with
  | zero => simp [geomSum]
  | succ s ih =>
    have hB' : B - 1 + 1 = B := by omega
    calc (B - 1) * geomSum B (s + 1) + 1
        = B * ((B - 1) * geomSum B s) + (B - 1 + 1) := by dsimp [geomSum]; ring
      _ = B * ((B - 1) * geomSum B s + 1) := by rw [hB']; ring
      _ = B ^ (s + 1) := by rw [ih, Nat.pow_succ']

private lemma sub_one_mul_triSum (B : ℕ) (hB : 1 ≤ B) (s : ℕ) :
    (B - 1) * triSum B s + s = geomSum B s := by
  induction s with
  | zero => simp [triSum, geomSum]
  | succ s ih =>
    have hB' : (B - 1) * s + (s + 1) = B * s + 1 := by
      have : B - 1 + 1 = B := by omega
      calc (B - 1) * s + (s + 1) = (B - 1 + 1) * s + 1 := by ring
        _ = B * s + 1 := by rw [this]
    calc (B - 1) * triSum B (s + 1) + (s + 1)
        = B * ((B - 1) * triSum B s) + ((B - 1) * s + (s + 1)) := by dsimp [triSum]; ring
      _ = B * ((B - 1) * triSum B s + s) + 1 := by rw [hB']; ring
      _ = geomSum B (s + 1) := by rw [ih]; rfl

private lemma two_mul_choose2 (s : ℕ) : 2 * choose2 s = s * (s - 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change 2 * (choose2 s + s) = (s + 1) * s
    rcases s with _ | s
    · rfl
    · simp only [Nat.add_sub_cancel] at ih; ring_nf at ih ⊢; omega

private lemma sub_one_mul_quadSum (B : ℕ) (hB : 1 ≤ B) (s : ℕ) :
    (B - 1) * quadSum B s + choose2 s = triSum B s := by
  induction s with
  | zero => simp [quadSum, choose2, triSum]
  | succ s ih =>
    have hB' : (B - 1) * choose2 s + choose2 s = B * choose2 s := by
      have : B - 1 + 1 = B := by omega
      calc (B - 1) * choose2 s + choose2 s = (B - 1 + 1) * choose2 s := by ring
        _ = B * choose2 s := by rw [this]
    calc (B - 1) * quadSum B (s + 1) + choose2 (s + 1)
        = B * ((B - 1) * quadSum B s) + ((B - 1) * choose2 s + choose2 s) + s := by
            dsimp [quadSum, choose2]; ring
      _ = B * ((B - 1) * quadSum B s + choose2 s) + s := by rw [hB']; ring
      _ = triSum B (s + 1) := by rw [ih]; rfl

private lemma pow_eq_pow_of_sub_one_mul {p k m W : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (heq : (p ^ k - 1) * W + 1 = p ^ m) :
    ∃ s : ℕ, m = k * s ∧ p ^ m = (p ^ k) ^ s ∧ W = geomSum (p ^ k) s := by
  let q := m / k
  let r := m % k
  have hdiv : k * q + r = m := Nat.div_add_mod m k
  have hr_lt : r < k := Nat.mod_lt m (by omega)
  have hpk_ge : 2 ≤ p ^ k := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hk)
  have hgeom : (p ^ k - 1) * geomSum (p ^ k) q + 1 = p ^ (k * q) := by
    rw [sub_one_mul_geomSum (p ^ k) (by omega) q, ← Nat.pow_mul]
  have hpm : p ^ m = (p ^ k - 1) * (geomSum (p ^ k) q * p ^ r) + p ^ r := by
    calc p ^ m = p ^ (k * q) * p ^ r := by rw [← hdiv, Nat.pow_add]
      _ = ((p ^ k - 1) * geomSum (p ^ k) q + 1) * p ^ r := by rw [← hgeom]
      _ = (p ^ k - 1) * (geomSum (p ^ k) q * p ^ r) + p ^ r := by ring
  have hpr_pos : 1 ≤ p ^ r := Nat.pow_pos hp.pos
  have hdvd : (p ^ k - 1) ∣ (p ^ r - 1) := by
    have hsub : p ^ m - 1 = (p ^ k - 1) * (geomSum (p ^ k) q * p ^ r) + (p ^ r - 1) := by omega
    have hdvd_pm : (p ^ k - 1) ∣ (p ^ m - 1) := ⟨W, by omega⟩
    rw [hsub] at hdvd_pm
    exact (Nat.dvd_add_right ⟨geomSum (p ^ k) q * p ^ r, rfl⟩).mp hdvd_pm
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hpr_gt : 1 < p ^ r := Nat.one_lt_pow hr_ne hp.one_lt
    have hpr_lt_pk : p ^ r < p ^ k := Nat.pow_lt_pow_right hp.one_lt hr_lt
    have hle : p ^ k - 1 ≤ p ^ r - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hm_eq : m = k * q := by omega
  have hpm_pow : p ^ m = (p ^ k) ^ q := by rw [hm_eq, Nat.pow_mul]
  refine ⟨q, hm_eq, hpm_pow, ?_⟩
  have hW_eq : (p ^ k - 1) * W + 1 = (p ^ k - 1) * geomSum (p ^ k) q + 1 := by
    rw [heq, hpm_pow, sub_one_mul_geomSum (p ^ k) (by omega) q]
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hW_eq)

private lemma sq_lt_sixteen_pow (x : ℕ) : x ^ 2 < 16 ^ x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rcases x with _ | x
    · decide
    · have hstep : (x + 2) ^ 2 ≤ 4 * (x + 1) ^ 2 := by ring_nf; omega
      calc (x + 2) ^ 2 ≤ 4 * (x + 1) ^ 2 := hstep
        _ < 4 * 16 ^ (x + 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 16 * 16 ^ (x + 1) := Nat.mul_le_mul_right _ (by decide)
        _ = 16 ^ (x + 2) := by ring

/-- Positive-existential relation in `(0, 1, +, |_p)` defining `2 * y = x * (x - 1)` via
simultaneous evaluation of `triSum` at bases `u₁` and `u₂ = u₁ ^ 2`. -/
def PDvdChooseTwo (p x y : ℕ) : Prop :=
  ∃ u₀ v₀ W₀ T₀ u₁ u₂ v₁ v₂ W₁ W₂ T₁ T₂ R₁ R₂ : ℕ,
    PDvd p 1 u₀ ∧ 16 ≤ u₀ ∧ x + 2 ≤ u₀ ∧ PDvd p 1 v₀ ∧
    (∃ Z, PDvdPowMul p W₀ u₀ Z ∧ Z + 1 = v₀ + W₀) ∧
    (∃ Z, PDvdPowMul p T₀ u₀ Z ∧ Z + x = W₀ + T₀) ∧
    PDvd p 1 u₁ ∧ v₀ + 2 * y + 4 ≤ u₁ ∧
    PDvdPowMul p u₁ u₁ u₂ ∧ PDvd p 1 v₁ ∧ PDvdPowMul p v₁ v₁ v₂ ∧
    (∃ Z, PDvdPowMul p W₁ u₁ Z ∧ Z + 1 = v₁ + W₁) ∧
    (∃ Z, PDvdPowMul p W₂ u₂ Z ∧ Z + 1 = v₂ + W₂) ∧
    (∃ Z, PDvdPowMul p T₁ u₁ Z ∧ Z + x = W₁ + T₁) ∧
    (∃ Z, PDvdPowMul p T₂ u₂ Z ∧ Z + x = W₂ + T₂) ∧
    (∃ Z, PDvdPowMul p R₁ u₁ Z ∧ Z + y = T₁ + R₁) ∧
    (∃ Z, PDvdPowMul p R₂ u₂ Z ∧ Z + y = T₂ + R₂)

theorem pDvdChooseTwo_def (p x y : ℕ) :
    PDvdChooseTwo p x y =
      ∃ u₀ v₀ W₀ T₀ u₁ u₂ v₁ v₂ W₁ W₂ T₁ T₂ R₁ R₂ : ℕ,
        PDvd p 1 u₀ ∧ 16 ≤ u₀ ∧ x + 2 ≤ u₀ ∧ PDvd p 1 v₀ ∧
        (∃ Z, PDvdPowMul p W₀ u₀ Z ∧ Z + 1 = v₀ + W₀) ∧
        (∃ Z, PDvdPowMul p T₀ u₀ Z ∧ Z + x = W₀ + T₀) ∧
        PDvd p 1 u₁ ∧ v₀ + 2 * y + 4 ≤ u₁ ∧
        PDvdPowMul p u₁ u₁ u₂ ∧ PDvd p 1 v₁ ∧ PDvdPowMul p v₁ v₁ v₂ ∧
        (∃ Z, PDvdPowMul p W₁ u₁ Z ∧ Z + 1 = v₁ + W₁) ∧
        (∃ Z, PDvdPowMul p W₂ u₂ Z ∧ Z + 1 = v₂ + W₂) ∧
        (∃ Z, PDvdPowMul p T₁ u₁ Z ∧ Z + x = W₁ + T₁) ∧
        (∃ Z, PDvdPowMul p T₂ u₂ Z ∧ Z + x = W₂ + T₂) ∧
        (∃ Z, PDvdPowMul p R₁ u₁ Z ∧ Z + y = T₁ + R₁) ∧
        (∃ Z, PDvdPowMul p R₂ u₂ Z ∧ Z + y = T₂ + R₂) := by rfl

private lemma sub_one_mul_iff_powMul {p A u B C : ℕ} (hp : p.Prime)
    (hu : ∃ k : ℕ, u = p ^ k) :
    (∃ Z, PDvdPowMul p A u Z ∧ Z + B = C + A) ↔ (u - 1) * A + B = C := by
  obtain ⟨k, hku⟩ := hu
  have hu_pos : 1 ≤ u := hku ▸ Nat.pow_pos hp.pos
  have hexp : (u - 1) * A + A = A * u := by
    have : u - 1 + 1 = u := by omega
    calc (u - 1) * A + A = (u - 1 + 1) * A := by ring
      _ = A * u := by rw [this, Nat.mul_comm]
  exact ⟨fun ⟨Z, hpm, hZ⟩ ↦ by have := ((pDvdPowMul_iff hp).mp hpm).2; omega,
    fun heq ↦ ⟨A * u, (pDvdPowMul_iff hp).mpr ⟨⟨k, hku⟩, rfl⟩, by omega⟩⟩

private lemma int_cast_mul_pred (s : ℕ) :
    ((s * (s - 1) : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
  rcases s with _ | s
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

private lemma choose2_div_finish {x y u₁ R₁ R₂ q₁ q₂ s c₂ : ℕ} (hu₁ : 4 ≤ u₁)
    (hbd : x ^ 2 + 2 * y < u₁ - 1) (hs : s = (u₁ - 1) * (u₁ + 1) * c₂ + x)
    (eq1 : (u₁ - 1) * R₁ + y = (u₁ - 1) * q₁ + choose2 s + (u₁ + 1) * c₂)
    (eq2 : (u₁ - 1) * (u₁ + 1) * R₂ + y = (u₁ - 1) * (u₁ + 1) * q₂ + choose2 s + c₂) :
    2 * y = x * (x - 1) := by
  let d : ℤ := ((u₁ - 1 : ℕ) : ℤ)
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hu1_int : ((u₁ + 1 : ℕ) : ℤ) = d + 2 := by dsimp [d]; omega
  have eq1_z : d * (R₁ : ℤ) + (y : ℤ) = d * (q₁ : ℤ) + (choose2 s : ℤ) + (d + 2) * (c₂ : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) eq1; push_cast [← hu1_int] at h ⊢; linarith
  have eq2_z : d * (d + 2) * (R₂ : ℤ) + (y : ℤ) =
      d * (d + 2) * (q₂ : ℤ) + (choose2 s : ℤ) + (c₂ : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) eq2; push_cast [← hu1_int] at h ⊢; linarith
  have hd_dvd_c2 : d ∣ (c₂ : ℤ) :=
    ⟨(R₁ : ℤ) - (q₁ : ℤ) - (d + 2) * ((R₂ : ℤ) - (q₂ : ℤ)) - (c₂ : ℤ), by linarith⟩
  have hd_dvd_ych : d ∣ ((y : ℤ) - (choose2 s : ℤ)) := by
    obtain ⟨qc, hqc⟩ := hd_dvd_c2
    exact ⟨(d + 2) * ((q₂ : ℤ) - (R₂ : ℤ)) + qc, by linarith⟩
  have hd_dvd_2ych : d ∣ (2 * (y : ℤ) - (s : ℤ) * ((s : ℤ) - 1)) := by
    obtain ⟨qy, hqy⟩ := hd_dvd_ych
    have h2ch : 2 * (choose2 s : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
      rw [← int_cast_mul_pred s, ← two_mul_choose2 s]; push_cast; rfl
    exact ⟨2 * qy, by linarith⟩
  have hs_z : (s : ℤ) = d * ((d + 2) * (c₂ : ℤ)) + (x : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hs; push_cast [← hu1_int] at h ⊢; linarith
  obtain ⟨q1, hq1⟩ := hd_dvd_2ych
  have hd_dvd_diff : d ∣ (2 * (y : ℤ) - (x : ℤ) * ((x : ℤ) - 1)) :=
    ⟨q1 + ((d + 2) * (c₂ : ℤ)) * (d * ((d + 2) * (c₂ : ℤ)) + 2 * (x : ℤ) - 1),
      by rw [hs_z] at hq1; ring_nf at hq1 ⊢; linarith⟩
  obtain ⟨qd, hqd⟩ := hd_dvd_diff
  have hxx_nonneg : 0 ≤ (x : ℤ) * ((x : ℤ) - 1) := by
    rw [← int_cast_mul_pred x]; exact Nat.cast_nonneg _
  have hxx_le_sq : (x : ℤ) * ((x : ℤ) - 1) ≤ (x : ℤ) ^ 2 := by
    rcases x with _ | x
    · simp
    · push_cast
      nlinarith
  have hbd_z : (x : ℤ) ^ 2 + 2 * (y : ℤ) < d := by
    have h : ((x ^ 2 + 2 * y : ℕ) : ℤ) < ((u₁ - 1 : ℕ) : ℤ) := Nat.cast_lt.mpr hbd
    push_cast at h; exact h
  have hqd0 : qd = 0 := by
    have hy_nn : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have hlt_pos : 2 * (y : ℤ) - (x : ℤ) * ((x : ℤ) - 1) < d := by linarith
    have hgt_neg : -d < 2 * (y : ℤ) - (x : ℤ) * ((x : ℤ) - 1) := by linarith
    rw [hqd] at hlt_pos hgt_neg
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : d * qd ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    · have : d * 1 ≤ d * qd := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
  have hfinal_z : ((2 * y : ℕ) : ℤ) = ((x * (x - 1) : ℕ) : ℤ) := by
    rw [int_cast_mul_pred x]; push_cast; rw [hqd0, mul_zero] at hqd; linarith
  exact Nat.cast_injective hfinal_z

/-- For every prime `p`, `PDvdChooseTwo p x y` holds if and only if `2 * y = x * (x - 1)`. -/
theorem pDvdChooseTwo_iff {p x y : ℕ} (hp : p.Prime) :
    PDvdChooseTwo p x y ↔ 2 * y = x * (x - 1) := by
  constructor
  · rintro ⟨u₀, v₀, W₀, T₀, u₁, u₂, v₁, v₂, W₁, W₂, T₁, T₂, R₁, R₂,
      hu₀_pow, hu₀_16, hxu₀, hv₀_pow, hW₀, hT₀, hu₁_pow, hu₁_bd, hu₂_pm, hv₁_pow, hv₂_pm,
      hW₁, hW₂, hT₁, hT₂, hR₁, hR₂⟩
    obtain ⟨k₀, hk₀_eq⟩ := pDvd_one_left_iff.mp hu₀_pow
    obtain ⟨m₀, hm₀_eq⟩ := pDvd_one_left_iff.mp hv₀_pow
    obtain ⟨k₁, hk₁_eq⟩ := pDvd_one_left_iff.mp hu₁_pow
    obtain ⟨m₁, hm₁_eq⟩ := pDvd_one_left_iff.mp hv₁_pow
    have hu₂_eq : u₂ = u₁ * u₁ := ((pDvdPowMul_iff hp).mp hu₂_pm).2
    have hu₂_pow' : ∃ k, u₂ = p ^ k := ⟨k₁ + k₁, by rw [hu₂_eq, hk₁_eq, Nat.pow_add]⟩
    have hv₂_eq : v₂ = v₁ * v₁ := ((pDvdPowMul_iff hp).mp hv₂_pm).2
    rw [sub_one_mul_iff_powMul hp ⟨k₀, hk₀_eq⟩] at hW₀ hT₀
    rw [sub_one_mul_iff_powMul hp ⟨k₁, hk₁_eq⟩] at hW₁ hT₁ hR₁
    rw [sub_one_mul_iff_powMul hp hu₂_pow'] at hW₂ hT₂ hR₂
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra hk0; have : k₀ = 0 := by omega
      subst this; simp at hk₀_eq; omega
    have hk₁_pos : 1 ≤ k₁ := by
      by_contra hk0; have : k₁ = 0 := by omega
      subst this; simp at hk₁_eq; omega
    have hW₀_pow : (p ^ k₀ - 1) * W₀ + 1 = p ^ m₀ := by rw [← hk₀_eq, ← hm₀_eq]; exact hW₀
    obtain ⟨s₀, _, hv₀_s₀, hW₀_s₀⟩ := pow_eq_pow_of_sub_one_mul hp hk₀_pos hW₀_pow
    have hv₀_pow_s₀ : v₀ = u₀ ^ s₀ := by rw [hm₀_eq, hk₀_eq]; exact hv₀_s₀
    have hW₀_geom : W₀ = geomSum u₀ s₀ := by rw [hk₀_eq]; exact hW₀_s₀
    have hx_le_s₀ : x ≤ s₀ := by
      have htri₀ := sub_one_mul_triSum u₀ (by omega) s₀
      have hmod : ((u₀ - 1) * T₀ + x) % (u₀ - 1) = ((u₀ - 1) * triSum u₀ s₀ + s₀) % (u₀ - 1) := by
        rw [hT₀, hW₀_geom, htri₀]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod ▸ Nat.mod_le s₀ (u₀ - 1)
    have hv₀_gt_sq : x ^ 2 < v₀ :=
      calc x ^ 2 < 16 ^ x := sq_lt_sixteen_pow x
        _ ≤ u₀ ^ x := Nat.pow_le_pow_left hu₀_16 x
        _ ≤ u₀ ^ s₀ := Nat.pow_le_pow_right (by omega) hx_le_s₀
        _ = v₀ := hv₀_pow_s₀.symm
    have hbd : x ^ 2 + 2 * y < u₁ - 1 := by omega
    have hu₁_le_u₂ : u₁ ≤ u₂ := by rw [hu₂_eq]; exact Nat.le_mul_self u₁
    have hW₁_pow : (p ^ k₁ - 1) * W₁ + 1 = p ^ m₁ := by rw [← hk₁_eq, ← hm₁_eq]; exact hW₁
    obtain ⟨s, _, hv₁_s, hW₁_s⟩ := pow_eq_pow_of_sub_one_mul hp hk₁_pos hW₁_pow
    have hv₁_pow_s : v₁ = u₁ ^ s := by rw [hm₁_eq, hk₁_eq]; exact hv₁_s
    have hW₁_geom : W₁ = geomSum u₁ s := by rw [hk₁_eq]; exact hW₁_s
    have hW₂_s : W₂ = geomSum u₂ s := by
      have hv₂_s : v₂ = u₂ ^ s := by rw [hv₂_eq, hv₁_pow_s, hu₂_eq, Nat.mul_pow]
      have hgeom₂ := sub_one_mul_geomSum u₂ (by omega) s
      have hmul : (u₂ - 1) * W₂ + 1 = (u₂ - 1) * geomSum u₂ s + 1 := by rw [hW₂, hv₂_s, hgeom₂]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u₂ - 1) (Nat.add_right_cancel hmul)
    let c₂ := s / (u₂ - 1)
    have hx_le_sq : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
    have hs_decomp : s = (u₂ - 1) * c₂ + x := by
      have htri₂ := sub_one_mul_triSum u₂ (by omega) s
      have hmod : ((u₂ - 1) * T₂ + x) % (u₂ - 1) = ((u₂ - 1) * triSum u₂ s + s) % (u₂ - 1) := by
        rw [hT₂, hW₂_s, htri₂]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x < u₂ - 1)] at hmod
      calc s = (u₂ - 1) * (s / (u₂ - 1)) + s % (u₂ - 1) := (Nat.div_add_mod s (u₂ - 1)).symm
        _ = (u₂ - 1) * c₂ + x := by rw [← hmod]
    have hT₂_eq : T₂ = triSum u₂ s + c₂ := by
      have htri₂ := sub_one_mul_triSum u₂ (by omega) s
      have hmul : (u₂ - 1) * T₂ + x = (u₂ - 1) * (triSum u₂ s + c₂) + x :=
        calc (u₂ - 1) * T₂ + x = W₂ := hT₂
          _ = (u₂ - 1) * triSum u₂ s + s := hW₂_s ▸ htri₂.symm
          _ = (u₂ - 1) * (triSum u₂ s + c₂) + x := by rw [hs_decomp]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u₂ - 1) (Nat.add_right_cancel hmul)
    have hu₂_sub : u₂ - 1 = (u₁ - 1) * (u₁ + 1) := by
      have h1 : u₁ - 1 + 1 = u₁ := by omega
      have hsq : (u₁ - 1) * (u₁ + 1) + 1 = u₂ :=
        calc (u₁ - 1) * (u₁ + 1) + 1 = (u₁ - 1) * u₁ + (u₁ - 1 + 1) := by ring
          _ = (u₁ - 1) * u₁ + u₁ := by rw [h1]
          _ = (u₁ - 1 + 1) * u₁ := by ring
          _ = u₂ := by rw [h1, hu₂_eq]
      omega
    have hT₁_eq : T₁ = triSum u₁ s + (u₁ + 1) * c₂ := by
      have htri₁ := sub_one_mul_triSum u₁ (by omega) s
      have hmul : (u₁ - 1) * T₁ + x = (u₁ - 1) * (triSum u₁ s + (u₁ + 1) * c₂) + x :=
        calc (u₁ - 1) * T₁ + x = W₁ := hT₁
          _ = (u₁ - 1) * triSum u₁ s + s := hW₁_geom ▸ htri₁.symm
          _ = (u₁ - 1) * triSum u₁ s + ((u₁ - 1) * (u₁ + 1) * c₂ + x) := by rw [hs_decomp, hu₂_sub]
          _ = (u₁ - 1) * (triSum u₁ s + (u₁ + 1) * c₂) + x := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u₁ - 1) (Nat.add_right_cancel hmul)
    have hquad₁ := sub_one_mul_quadSum u₁ (by omega) s
    have hquad₂ := sub_one_mul_quadSum u₂ (by omega) s
    have hs' : s = (u₁ - 1) * (u₁ + 1) * c₂ + x := by rw [← hu₂_sub]; exact hs_decomp
    have eq1 : (u₁ - 1) * R₁ + y = (u₁ - 1) * quadSum u₁ s + choose2 s + (u₁ + 1) * c₂ := by
      rw [hR₁, hT₁_eq, ← hquad₁]
    have eq2 : (u₁ - 1) * (u₁ + 1) * R₂ + y =
        (u₁ - 1) * (u₁ + 1) * quadSum u₂ s + choose2 s + c₂ := by
      rw [← hu₂_sub, hR₂, hT₂_eq, ← hquad₂]
    exact choose2_div_finish (by omega) hbd hs' eq1 eq2
  · intro hy
    have hy_eq : y = choose2 x := by have := two_mul_choose2 x; omega
    let k₀ := max 4 (x + 2)
    let u₀ := p ^ k₀
    have hu₀_pow : ∃ k, u₀ = p ^ k := ⟨k₀, rfl⟩
    have hu₀_16 : 16 ≤ u₀ :=
      calc 16 = 2 ^ 4 := by decide
        _ ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
        _ ≤ p ^ k₀ := Nat.pow_le_pow_right hp.pos (le_max_left 4 (x + 2))
    have hxu₀ : x + 2 ≤ u₀ :=
      le_trans (le_max_right 4 (x + 2)) (le_of_lt (Nat.lt_pow_self hp.one_lt))
    let v₀ := u₀ ^ x
    have hv₀_pow : PDvd p 1 v₀ :=
      pDvd_one_left_iff.mpr ⟨k₀ * x, by dsimp [v₀, u₀]; rw [Nat.pow_mul]⟩
    let k₁ := v₀ + 2 * y + 4
    let u₁ := p ^ k₁
    have hu₁_pow : ∃ k, u₁ = p ^ k := ⟨k₁, rfl⟩
    have hu₁_bd : v₀ + 2 * y + 4 ≤ u₁ := le_of_lt (Nat.lt_pow_self hp.one_lt)
    let u₂ := u₁ * u₁
    have hu₁_le_u₂ : u₁ ≤ u₂ := Nat.le_mul_self u₁
    have hu₂_pow : ∃ k, u₂ = p ^ k := ⟨k₁ + k₁, (Nat.pow_add p k₁ k₁).symm⟩
    let v₁ := u₁ ^ x
    have hv₁_pow : PDvd p 1 v₁ :=
      pDvd_one_left_iff.mpr ⟨k₁ * x, by dsimp [v₁, u₁]; rw [Nat.pow_mul]⟩
    let v₂ := v₁ * v₁
    have hv₂_eq : v₂ = u₂ ^ x := by dsimp [v₂, v₁, u₂]; rw [Nat.mul_pow]
    refine ⟨u₀, v₀, geomSum u₀ x, triSum u₀ x, u₁, u₂, v₁, v₂, geomSum u₁ x, geomSum u₂ x,
      triSum u₁ x, triSum u₂ x, quadSum u₁ x, quadSum u₂ x,
      pDvd_one_left_iff.mpr hu₀_pow, hu₀_16, hxu₀, hv₀_pow,
      (sub_one_mul_iff_powMul hp hu₀_pow).mpr (sub_one_mul_geomSum u₀ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₀_pow).mpr (sub_one_mul_triSum u₀ (by omega) x),
      pDvd_one_left_iff.mpr hu₁_pow, hu₁_bd,
      (pDvdPowMul_iff hp).mpr ⟨hu₁_pow, rfl⟩, hv₁_pow,
      (pDvdPowMul_iff hp).mpr
        ⟨⟨k₁ * x, by change (p ^ k₁) ^ x = p ^ (k₁ * x); rw [Nat.pow_mul]⟩, rfl⟩,
      (sub_one_mul_iff_powMul hp hu₁_pow).mpr (sub_one_mul_geomSum u₁ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₂_pow).mpr
        (by rw [hv₂_eq]; exact sub_one_mul_geomSum u₂ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₁_pow).mpr (sub_one_mul_triSum u₁ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₂_pow).mpr (sub_one_mul_triSum u₂ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₁_pow).mpr
        (by rw [hy_eq]; exact sub_one_mul_quadSum u₁ (by omega) x),
      (sub_one_mul_iff_powMul hp hu₂_pow).mpr
        (by rw [hy_eq]; exact sub_one_mul_quadSum u₂ (by omega) x)⟩

/-- Positive-existential relation in `(0, 1, +, |_p)` defining multiplication `z = a * b` via
binomial identities on `PDvdChooseTwo`. -/
def PDvdMulRel (p a b z : ℕ) : Prop :=
  ∃ y₁ y₂ y₃ : ℕ,
    PDvdChooseTwo p a y₁ ∧ PDvdChooseTwo p b y₂ ∧ PDvdChooseTwo p (a + b) y₃ ∧ y₃ = y₁ + y₂ + z

theorem pDvdMulRel_def (p a b z : ℕ) :
    PDvdMulRel p a b z =
      ∃ y₁ y₂ y₃ : ℕ, PDvdChooseTwo p a y₁ ∧ PDvdChooseTwo p b y₂ ∧
        PDvdChooseTwo p (a + b) y₃ ∧ y₃ = y₁ + y₂ + z := by rfl

private lemma add_mul_pred_identity (a b : ℕ) :
    (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    rw [this]; simp only [Nat.add_sub_cancel]; ring

/-- For every prime `p`, `PDvdMulRel p a b z` holds if and only if `z = a * b`. -/
theorem pDvdMulRel_iff {p a b z : ℕ} (hp : p.Prime) :
    PDvdMulRel p a b z ↔ z = a * b := by
  constructor
  · rintro ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hsum⟩
    rw [pDvdChooseTwo_iff hp] at hy₁ hy₂ hy₃
    have hid := add_mul_pred_identity a b
    omega
  · rintro rfl
    refine ⟨choose2 a, choose2 b, choose2 (a + b),
      (pDvdChooseTwo_iff hp).mpr (two_mul_choose2 a),
      (pDvdChooseTwo_iff hp).mpr (two_mul_choose2 b),
      (pDvdChooseTwo_iff hp).mpr (two_mul_choose2 (a + b)), ?_⟩
    have h₁ := two_mul_choose2 a
    have h₂ := two_mul_choose2 b
    have h₃ := two_mul_choose2 (a + b)
    have hid := add_mul_pred_identity a b
    omega

end Nat

/-! ### 2. First-Order Language of `p`-Divisibility -/

namespace FirstOrder

/-- Relation symbols of `Language.pDivisibility`, consisting of a single binary relation `pDvd`. -/
inductive PDivRel : ℕ → Type
  /-- The binary `p`-divisibility relation symbol `|_p`. -/
  | pDvd : PDivRel 2
  deriving DecidableEq

namespace Language

/-- The first-order language `{0, 1, +, |_p}` extending Presburger arithmetic by a single binary
divisibility relation symbol `PDivRel.pDvd`. -/
@[expose]
def pDivisibility : Language.{0, 0} where
  Functions := presburgerFunc
  Relations := PDivRel

private lemma computablePred_mem_pairList' (l : List (ℕ × ℕ)) :
    ComputablePred fun p : ℕ × ℕ ↦ p ∈ l := by
  have hmem : Primrec fun p : ℕ × ℕ ↦ l.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (l.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

private lemma computablePred_finiteSymRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  refine (computablePred_mem_pairList' (l.map fun s ↦ (s.1, enc s.1 s.2))).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩
  simp only [List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩,
    fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

/-- `Language.pDivisibility` (`{0, 1, +, |_p}`) is a computable first-order language. -/
@[no_expose]
instance instComputableLanguagePDivisibility : ComputableLanguage Language.pDivisibility where
  encodeFunc {_} f := match f with | .zero => 0 | .one => 1 | .add => 2
  encodeFunc_injective {_} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel {_} r := match r with | .pDvd => 0
  encodeRel_injective {_} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange :=
    computablePred_finiteSymRange presburgerFunc
      (fun _ f ↦ match f with | .zero => 0 | .one => 1 | .add => 2)
      [⟨0, .zero⟩, ⟨0, .one⟩, ⟨2, .add⟩] (fun _ f ↦ by cases f <;> simp)
  computablePred_relRange :=
    computablePred_finiteSymRange PDivRel (fun _ r ↦ match r with | .pDvd => 0)
      [⟨2, .pDvd⟩] (fun _ r ↦ by cases r; simp)

/-- The canonical `Language.pDivisibility`-structure `(ℕ, 0, 1, +, |_p)` for a base `p : ℕ`. -/
@[expose, instance_reducible]
def pDivStructure (p : ℕ) : Language.pDivisibility.Structure ℕ where
  funMap {_} f ts := match f with
    | .zero => 0
    | .one => 1
    | .add => ts 0 + ts 1
  RelMap {_} r ts := match r with
    | .pDvd => Nat.PDvd p (ts 0) (ts 1)


end Language

end FirstOrder
