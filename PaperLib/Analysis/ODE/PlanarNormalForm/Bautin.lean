module

public import PaperLib.Analysis.ODE.PlanarNormalForm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Planar Hopf Bautin Second Lyapunov Coefficient and Benchmark Oscillator Witnesses

Fifth-order Poincaré–Birkhoff normal-form Bautin second Lyapunov coefficient `Re(c₂)` and concrete
active/sharpness planar oscillator witnesses:

1. **Bautin second Lyapunov coefficient (`ODE.bautinSecondLyapunov`)**: formal bivariate normal-form
   homological solver through order five (`ODE.bautinSecondLyapunov_quadratic` for quadratic
   fields, `ODE.bautinSecondLyapunov_quintic` for purely quintic fields).
2. **Active & sharpness witnesses**: the linear center (`ODE.linearCenterField`,
   `Re(c₁) = Re(c₂) = 0`), supercritical and subcritical cubic Hopf oscillators
   (`ODE.supercriticalHopfField`, `ODE.subcriticalHopfField`, `Re(c₁) = ∓1`), and the quintic
   Bautin oscillator (`ODE.bautinQuinticField`, `Re(c₁) = 0, Re(c₂) = 1 ≠ 0`).

## Main declarations

* `ODE.bautinSecondLyapunov`, `ODE.bautinSecondLyapunov_quadratic`,
  `ODE.bautinSecondLyapunov_quintic`.
* `ODE.stdHopfMatrix`, `ODE.isHopfLinear_stdHopfMatrix`, `ODE.linearCenterField`,
  `ODE.supercriticalHopfField`, `ODE.subcriticalHopfField`, `ODE.bautinQuinticField`,
  `ODE.linearCenterField_lyapunov_witness`, `ODE.supercriticalHopfField_lyapunov_witness`,
  `ODE.subcriticalHopfField_lyapunov_witness`, `ODE.bautinQuinticField_lyapunov_witness`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Matrix Set Topology
open scoped Nat

namespace ODE

/-! ### 1. Fifth-Order Bautin Second Lyapunov Coefficient -/

section BautinCoefficient

/-- Formal truncated bivariate polynomial multiplication `P * Q` at degree `(i, j)`. -/
private def polyMul5 (P Q : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1), P i₁ j₁ * Q (i - i₁) (j - j₁)

/-- Formal bivariate polynomial power `P ^ n` evaluated at monomial `(i, j)`. -/
private def polyPow5 (P : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1, i, j => polyMul5 (polyPow5 P n) P i j

private def polyAdd5 (P Q : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := P i j + Q i j

private def polyConj5 (P : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := starRingEnd ℂ (P j i)

private def polyResonanceEval (a Z Zb : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 2 5, ∑ p ∈ Finset.range (d + 1),
    a p (d - p) * polyMul5 (polyPow5 Z p) (polyPow5 Zb (d - p)) i j

private lemma polyMul5_delta_left (P : ℕ → ℕ → ℂ) (i j : ℕ) :
    polyMul5 (fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0) P i j = P i j := by
  rw [polyMul5, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]
  · intro h; simp at h

private lemma polyMul5_delta_right (P : ℕ → ℕ → ℂ) (i j : ℕ) :
    polyMul5 P (fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0) i j = P i j := by
  rw [polyMul5, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      have hb_lt : b < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hbj
      have hne : j - b ≠ 0 := by omega
      simp [hne]
    · intro h; simp at h
  · intro a ha hai
    have ha_lt : a < i := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hai
    have hne : i - a ≠ 0 := by omega
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hne]
  · intro h; simp at h

private lemma polyPow5_zero (P : ℕ → ℕ → ℂ) (i j : ℕ) :
    polyPow5 P 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

private lemma polyPow5_one (P : ℕ → ℕ → ℂ) (i j : ℕ) : polyPow5 P 1 i j = P i j := by
  rw [polyPow5, show polyPow5 P 0 = fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0 from rfl]
  exact polyMul5_delta_left P i j

private lemma polyPow5_two (P : ℕ → ℕ → ℂ) (i j : ℕ) : polyPow5 P 2 i j = polyMul5 P P i j := by
  rw [polyPow5, show polyPow5 P 1 = P from funext fun a ↦ funext fun b ↦ polyPow5_one P a b]

private lemma polyMul5_eq_zero_of_lt {P Q : ℕ → ℕ → ℂ} {m n i j : ℕ}
    (hP : ∀ i₁ j₁, i₁ + j₁ < m → P i₁ j₁ = 0)
    (hQ : ∀ i₂ j₂, i₂ + j₂ < n → Q i₂ j₂ = 0) (hij : i + j < m + n) :
    polyMul5 P Q i j = 0 := by
  rw [polyMul5]
  refine Finset.sum_eq_zero fun i₁ hi₁ ↦ Finset.sum_eq_zero fun j₁ hj₁ ↦ ?_
  have hi1 : i₁ ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
  have hj1 : j₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  by_cases h1 : i₁ + j₁ < m
  · rw [hP i₁ j₁ h1, zero_mul]
  · have h2 : (i - i₁) + (j - j₁) < n := by omega
    rw [hQ (i - i₁) (j - j₁) h2, mul_zero]

private lemma polyPow5_eq_zero_of_lt {P : ℕ → ℕ → ℂ} (hP0 : P 0 0 = 0) :
    ∀ p i j, i + j < p → polyPow5 P p i j = 0 := by
  intro p
  induction p with
  | zero => intro i j hij; omega
  | succ p ih =>
    intro i j hij
    rw [polyPow5]
    refine polyMul5_eq_zero_of_lt (m := p) (n := 1) ih (fun a b hab ↦ ?_) hij
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact hP0

private lemma polyMul5_pow_eq_zero_of_lt {P Q : ℕ → ℕ → ℂ} (hP0 : P 0 0 = 0) (hQ0 : Q 0 0 = 0)
    {p q i j : ℕ} (hij : i + j < p + q) :
    polyMul5 (polyPow5 P p) (polyPow5 Q q) i j = 0 :=
  polyMul5_eq_zero_of_lt (polyPow5_eq_zero_of_lt hP0 p) (polyPow5_eq_zero_of_lt hQ0 q) hij

private lemma polyPow5_unit_fst (p i j : ℕ) :
    polyPow5 (fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0) p i j =
      if i = p ∧ j = 0 then 1 else 0 := by
  induction p generalizing i j with
  | zero => rfl
  | succ p ih =>
    rw [polyPow5, polyMul5]
    simp_rw [ih]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single 0]
      · simp [show i = p + 1 ↔ i - p = 1 from by omega]
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h
      have hp : i < p := by simpa using h
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : i - p ≠ 1 := by omega
      simp [hne]

private lemma polyPow5_unit_snd (q i j : ℕ) :
    polyPow5 (fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0) q i j =
      if i = 0 ∧ j = q then 1 else 0 := by
  induction q generalizing i j with
  | zero => rfl
  | succ q ih =>
    rw [polyPow5, polyMul5]
    simp_rw [ih]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single q]
      · simp only [Nat.sub_zero]
        by_cases hj : j = q + 1
        · subst hj; simp
        · have hne : j - q ≠ 1 := by omega
          simp [hj, hne]
      · intro b _ hbq; simp [hbq]
      · intro h
        have hq : j < q := by simpa using h
        have hne : j - q ≠ 1 := by omega
        simp [hne]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h; simp at h

private lemma polyMul5_unit (p q i j : ℕ) :
    polyMul5
        (polyPow5 (fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0) p)
        (polyPow5 (fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0) q) i j =
      if i = p ∧ j = q then 1 else 0 := by
  rw [polyMul5]
  simp_rw [polyPow5_unit_fst, polyPow5_unit_snd]
  by_cases hi : p ≤ i
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single 0]
      · simp [show i - p = 0 ↔ i = p from by omega]
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    · intro a _ ha; refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ha]
    · intro h; exact absurd (Nat.lt_succ_of_le hi) (by simpa using h)
  · have hlt : i < p := not_le.mp hi
    have heq : (if i = p ∧ j = q then (1 : ℂ) else 0) = 0 := by
      simp [ne_of_lt hlt]
    rw [heq]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp [show a ≠ p by omega]

private lemma polyResonanceEval_quadratic {a Z Zb : ℕ → ℕ → ℂ}
    (hhot : ∀ p r : ℕ, 3 ≤ p + r → p + r ≤ 5 → a p r = 0) (i j : ℕ) :
    polyResonanceEval a Z Zb i j =
      a 2 0 * polyMul5 Z Z i j + a 1 1 * polyMul5 Z Zb i j + a 0 2 * polyMul5 Zb Zb i j := by
  have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
  have hsum : ∀ d ∈ ({3, 4, 5} : Finset ℕ),
      (∑ p ∈ Finset.range (d + 1),
        a p (d - p) * polyMul5 (polyPow5 Z p) (polyPow5 Zb (d - p)) i j) = 0 := by
    intro d hd
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsum_d : p + (d - p) = d := Nat.add_sub_cancel' hpd
    have hd' : d = 3 ∨ d = 4 ∨ d = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      exact hd
    rw [hhot p (d - p) (by omega) (by omega), zero_mul]
  have hs2 : (∑ p ∈ Finset.range 3,
      a p (2 - p) * polyMul5 (polyPow5 Z p) (polyPow5 Zb (2 - p)) i j) =
      a 0 2 * polyMul5 (polyPow5 Z 0) (polyPow5 Zb 2) i j +
      a 1 1 * polyMul5 (polyPow5 Z 1) (polyPow5 Zb 1) i j +
      a 2 0 * polyMul5 (polyPow5 Z 2) (polyPow5 Zb 0) i j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
  have hp0 : ∀ P : ℕ → ℕ → ℂ, polyPow5 P 0 = fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0 :=
    fun _ ↦ rfl
  have hp1 : ∀ P : ℕ → ℕ → ℂ, polyPow5 P 1 = P :=
    fun P ↦ funext fun a ↦ funext fun b ↦ polyPow5_one P a b
  have hp2 : ∀ P : ℕ → ℕ → ℂ, polyPow5 P 2 = polyMul5 P P :=
    fun P ↦ funext fun a ↦ funext fun b ↦ polyPow5_two P a b
  rw [polyResonanceEval, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum 3 (by decide), hsum 4 (by decide), hsum 5 (by decide)]
  simp only [add_zero]
  rw [hs2]
  simp only [hp0, hp1, hp2, polyMul5_delta_left, polyMul5_delta_right]
  ring

private lemma polyMul5_21 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 2 1 = P 0 1 * Q 2 0 + P 1 0 * Q 1 1 + P 1 1 * Q 1 0 + P 2 0 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma polyMul5_30 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 3 0 = P 1 0 * Q 2 0 + P 2 0 * Q 1 0 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]

private lemma polyMul5_12 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 1 2 = P 0 1 * Q 1 1 + P 0 2 * Q 1 0 + P 1 0 * Q 0 2 + P 1 1 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma polyMul5_03 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 0 3 = P 0 1 * Q 0 2 + P 0 2 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]

private lemma polyMul5_31 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 3 1 = P 0 1 * Q 3 0 + P 1 0 * Q 2 1 + P 1 1 * Q 2 0 +
      P 2 0 * Q 1 1 + P 2 1 * Q 1 0 + P 3 0 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma polyMul5_22 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 2 2 = P 0 1 * Q 2 1 + P 0 2 * Q 2 0 + P 1 0 * Q 1 2 +
      P 1 1 * Q 1 1 + P 1 2 * Q 1 0 + P 2 0 * Q 0 2 + P 2 1 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma polyMul5_13 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 1 3 = P 0 1 * Q 1 2 + P 0 2 * Q 1 1 + P 0 3 * Q 1 0 +
      P 1 0 * Q 0 3 + P 1 1 * Q 0 2 + P 1 2 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma polyMul5_32 {P Q : ℕ → ℕ → ℂ} (hP : P 0 0 = 0) (hQ : Q 0 0 = 0) :
    polyMul5 P Q 3 2 = P 0 1 * Q 3 1 + P 0 2 * Q 3 0 + P 1 0 * Q 2 2 +
      P 1 1 * Q 2 1 + P 1 2 * Q 2 0 + P 2 0 * Q 1 2 + P 2 1 * Q 1 1 +
      P 2 2 * Q 1 0 + P 3 0 * Q 0 2 + P 3 1 * Q 0 1 := by
  simp only [polyMul5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, hP, hQ, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- **Poincaré–Birkhoff fifth-order Bautin second Lyapunov coefficient** `Re(c₂)` for a planar
vector field `f` at a Hopf equilibrium `p₀` (`tr J = 0, det J = ω^2`) where `Re(c₁) = 0`. -/
def bautinSecondLyapunov (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) : ℝ :=
  let a : ℕ → ℕ → ℂ := hopfComplexTaylorCoeff f p₀ e₁ J ω
  let Iom : ℂ := Complex.I * (ω : ℂ)
  let p₂₀ : ℂ := a 2 0 / Iom
  let p₁₁ : ℂ := a 1 1 / (-Iom)
  let p₀₂ : ℂ := a 0 2 / (-(3 : ℂ) * Iom)
  let phi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 2 ∧ j = 0 then p₂₀
    else if i = 1 ∧ j = 1 then p₁₁
    else if i = 0 ∧ j = 2 then p₀₂
    else 0
  let Z2 : ℕ → ℕ → ℂ := polyAdd5 (fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0) phi2
  let Z2b : ℕ → ℕ → ℂ := polyConj5 Z2
  let R3 : ℕ → ℕ → ℂ := polyResonanceEval a Z2 Z2b
  let c₁ : ℂ := R3 2 1
  let p₃₀ : ℂ := R3 3 0 / ((2 : ℂ) * Iom)
  let p₁₂ : ℂ := R3 1 2 / (-(2 : ℂ) * Iom)
  let p₀₃ : ℂ := R3 0 3 / (-(4 : ℂ) * Iom)
  let phi3 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 0 then p₃₀
    else if i = 1 ∧ j = 2 then p₁₂
    else if i = 0 ∧ j = 3 then p₀₃
    else 0
  let Z3 : ℕ → ℕ → ℂ := polyAdd5 Z2 phi3
  let Z3b : ℕ → ℕ → ℂ := polyConj5 Z3
  let c₁b : ℂ := starRingEnd ℂ c₁
  let dphi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then (2 : ℂ) * p₂₀ * c₁
    else if i = 2 ∧ j = 2 then p₁₁ * (c₁ + c₁b)
    else if i = 1 ∧ j = 3 then (2 : ℂ) * p₀₂ * c₁b
    else 0
  let R4 : ℕ → ℕ → ℂ := fun i j ↦ polyResonanceEval a Z3 Z3b i j - dphi2 i j
  let p₃₁ : ℂ := R4 3 1 / Iom
  let p₂₂ : ℂ := R4 2 2 / (-Iom)
  let p₁₃ : ℂ := R4 1 3 / (-(3 : ℂ) * Iom)
  let phi4 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then p₃₁
    else if i = 2 ∧ j = 2 then p₂₂
    else if i = 1 ∧ j = 3 then p₁₃
    else 0
  let Z4 : ℕ → ℕ → ℂ := polyAdd5 Z3 phi4
  let Z4b : ℕ → ℕ → ℂ := polyConj5 Z4
  let R5 : ℂ := polyResonanceEval a Z4 Z4b 3 2
  R5.re

/-- Closed-form algebraic evaluation of `ODE.bautinSecondLyapunov` for purely quadratic planar
vector fields (where all Taylor coefficients of order `3, 4, 5` vanish). -/
theorem bautinSecondLyapunov_quadratic (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ)
    (hhot : ∀ p r : ℕ, 3 ≤ p + r → p + r ≤ 5 →
      hopfComplexTaylorCoeff f p₀ e₁ J ω p r = 0) :
    let a₂₀ := hopfComplexTaylorCoeff f p₀ e₁ J ω 2 0
    let a₁₁ := hopfComplexTaylorCoeff f p₀ e₁ J ω 1 1
    let a₀₂ := hopfComplexTaylorCoeff f p₀ e₁ J ω 0 2
    let Iom : ℂ := Complex.I * (ω : ℂ)
    let p₂₀ := a₂₀ / Iom
    let p₁₁ := a₁₁ / (-Iom)
    let p₀₂ := a₀₂ / (-(3 : ℂ) * Iom)
    let p₂₀b := starRingEnd ℂ p₂₀
    let p₁₁b := starRingEnd ℂ p₁₁
    let p₀₂b := starRingEnd ℂ p₀₂
    let c₁ := 2 * a₂₀ * p₁₁ + a₁₁ * (p₂₀ + p₁₁b) + 2 * a₀₂ * p₀₂b
    let p₃₀ := (2 * a₂₀ * p₂₀ + a₁₁ * p₀₂b) / (2 * Iom)
    let p₁₂ := (2 * a₂₀ * p₀₂ + a₁₁ * (p₁₁ + p₂₀b) + 2 * a₀₂ * p₁₁b) / (-2 * Iom)
    let p₀₃ := (a₁₁ * p₀₂ + 2 * a₀₂ * p₂₀b) / (-4 * Iom)
    let p₃₀b := starRingEnd ℂ p₃₀
    let p₁₂b := starRingEnd ℂ p₁₂
    let p₀₃b := starRingEnd ℂ p₀₃
    let c₁b := starRingEnd ℂ c₁
    let p₃₁ := (a₂₀ * (2 * p₂₀ * p₁₁) + a₁₁ * (p₁₂b + p₃₀ + p₂₀ * p₁₁b + p₁₁ * p₀₂b) +
      a₀₂ * (2 * p₀₃b + 2 * p₀₂b * p₁₁b) - 2 * p₂₀ * c₁) / Iom
    let p₂₂ := (a₂₀ * (2 * p₁₂ + 2 * p₂₀ * p₀₂ + p₁₁ ^ 2) +
      a₁₁ * (p₂₀ * p₂₀b + p₁₁ * p₁₁b + p₀₂ * p₀₂b) +
      a₀₂ * (2 * p₁₂b + 2 * p₀₂b * p₂₀b + p₁₁b ^ 2) - p₁₁ * (c₁ + c₁b)) / (-Iom)
    let p₁₃ := (a₂₀ * (2 * p₀₃ + 2 * p₁₁ * p₀₂) +
      a₁₁ * (p₃₀b + p₁₂ + p₁₁ * p₂₀b + p₀₂ * p₁₁b) +
      a₀₂ * (2 * p₁₁b * p₂₀b) - 2 * p₀₂ * c₁b) / (-3 * Iom)
    let p₂₂b := starRingEnd ℂ p₂₂
    let p₁₃b := starRingEnd ℂ p₁₃
    bautinSecondLyapunov f p₀ e₁ J ω =
      (2 * a₂₀ * (p₂₂ + p₂₀ * p₁₂ + p₀₂ * p₃₀) +
        a₁₁ * (p₂₂b + p₃₁ + p₁₁ * p₁₂b + p₀₂ * p₀₃b + p₃₀ * p₂₀b + p₁₂ * p₀₂b) +
        2 * a₀₂ * (p₁₃b + p₁₁b * p₁₂b + p₂₀b * p₀₃b)).re := by
  dsimp only [bautinSecondLyapunov]
  set a := hopfComplexTaylorCoeff f p₀ e₁ J ω
  set Iom : ℂ := Complex.I * (ω : ℂ)
  set p₂₀ := a 2 0 / Iom
  set p₁₁ := a 1 1 / (-Iom)
  set p₀₂ := a 0 2 / (-(3 : ℂ) * Iom)
  let phi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 2 ∧ j = 0 then p₂₀
    else if i = 1 ∧ j = 1 then p₁₁
    else if i = 0 ∧ j = 2 then p₀₂
    else 0
  let Z2 : ℕ → ℕ → ℂ := polyAdd5 (fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0) phi2
  let Z2b : ℕ → ℕ → ℂ := polyConj5 Z2
  have hZ2_00 : Z2 0 0 = 0 := by simp [Z2, polyAdd5, phi2]
  have hZ2b_00 : Z2b 0 0 = 0 := by simp [Z2b, polyConj5, hZ2_00]
  have hc1 : polyResonanceEval a Z2 Z2b 2 1 =
      2 * a 2 0 * p₁₁ + a 1 1 * (p₂₀ + starRingEnd ℂ p₁₁) + 2 * a 0 2 * starRingEnd ℂ p₀₂ := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_21 hZ2_00 hZ2_00,
      polyMul5_21 hZ2_00 hZ2b_00, polyMul5_21 hZ2b_00 hZ2b_00]
    simp [Z2, Z2b, polyAdd5, polyConj5, phi2]
    ring
  have hr30 : polyResonanceEval a Z2 Z2b 3 0 =
      2 * a 2 0 * p₂₀ + a 1 1 * starRingEnd ℂ p₀₂ := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_30 hZ2_00 hZ2_00,
      polyMul5_30 hZ2_00 hZ2b_00, polyMul5_30 hZ2b_00 hZ2b_00]
    simp [Z2, Z2b, polyAdd5, polyConj5, phi2]
    ring
  have hr12 : polyResonanceEval a Z2 Z2b 1 2 =
      2 * a 2 0 * p₀₂ + a 1 1 * (p₁₁ + starRingEnd ℂ p₂₀) + 2 * a 0 2 * starRingEnd ℂ p₁₁ := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_12 hZ2_00 hZ2_00,
      polyMul5_12 hZ2_00 hZ2b_00, polyMul5_12 hZ2b_00 hZ2b_00]
    simp [Z2, Z2b, polyAdd5, polyConj5, phi2]
    ring
  have hr03 : polyResonanceEval a Z2 Z2b 0 3 =
      a 1 1 * p₀₂ + 2 * a 0 2 * starRingEnd ℂ p₂₀ := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_03 hZ2_00 hZ2_00,
      polyMul5_03 hZ2_00 hZ2b_00, polyMul5_03 hZ2b_00 hZ2b_00]
    simp [Z2, Z2b, polyAdd5, polyConj5, phi2]
    ring
  set c₁ := 2 * a 2 0 * p₁₁ + a 1 1 * (p₂₀ + starRingEnd ℂ p₁₁) + 2 * a 0 2 * starRingEnd ℂ p₀₂
  set p₃₀ := (2 * a 2 0 * p₂₀ + a 1 1 * starRingEnd ℂ p₀₂) / (2 * Iom)
  set p₁₂ := (2 * a 2 0 * p₀₂ + a 1 1 * (p₁₁ + starRingEnd ℂ p₂₀) +
    2 * a 0 2 * starRingEnd ℂ p₁₁) / (-2 * Iom)
  set p₀₃ := (a 1 1 * p₀₂ + 2 * a 0 2 * starRingEnd ℂ p₂₀) / (-4 * Iom)
  let phi3 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 0 then polyResonanceEval a Z2 Z2b 3 0 / ((2 : ℂ) * Iom)
    else if i = 1 ∧ j = 2 then polyResonanceEval a Z2 Z2b 1 2 / (-(2 : ℂ) * Iom)
    else if i = 0 ∧ j = 3 then polyResonanceEval a Z2 Z2b 0 3 / (-(4 : ℂ) * Iom)
    else 0
  let Z3 : ℕ → ℕ → ℂ := polyAdd5 Z2 phi3
  let Z3b : ℕ → ℕ → ℂ := polyConj5 Z3
  have hZ3_00 : Z3 0 0 = 0 := by simp [Z3, polyAdd5, hZ2_00, phi3]
  have hZ3b_00 : Z3b 0 0 = 0 := by simp [Z3b, polyConj5, hZ3_00]
  have hr31 : polyResonanceEval a Z3 Z3b 3 1 =
      a 2 0 * (2 * p₂₀ * p₁₁) +
      a 1 1 * (starRingEnd ℂ p₁₂ + p₃₀ + p₂₀ * starRingEnd ℂ p₁₁ + p₁₁ * starRingEnd ℂ p₀₂) +
      a 0 2 * (2 * starRingEnd ℂ p₀₃ + 2 * starRingEnd ℂ p₀₂ * starRingEnd ℂ p₁₁) := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_31 hZ3_00 hZ3_00,
      polyMul5_31 hZ3_00 hZ3b_00, polyMul5_31 hZ3b_00 hZ3b_00]
    simp [Z3, Z3b, Z2, polyAdd5, polyConj5, phi2, phi3, hr30, hr12, hr03, p₃₀, p₁₂, p₀₃]
    ring
  have hr22 : polyResonanceEval a Z3 Z3b 2 2 =
      a 2 0 * (2 * p₁₂ + 2 * p₂₀ * p₀₂ + p₁₁ ^ 2) +
      a 1 1 * (p₂₀ * starRingEnd ℂ p₂₀ + p₁₁ * starRingEnd ℂ p₁₁ + p₀₂ * starRingEnd ℂ p₀₂) +
      a 0 2 * (2 * starRingEnd ℂ p₁₂ + 2 * starRingEnd ℂ p₀₂ * starRingEnd ℂ p₂₀ +
        starRingEnd ℂ p₁₁ ^ 2) := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_22 hZ3_00 hZ3_00,
      polyMul5_22 hZ3_00 hZ3b_00, polyMul5_22 hZ3b_00 hZ3b_00]
    simp [Z3, Z3b, Z2, polyAdd5, polyConj5, phi2, phi3, hr12, p₁₂]
    ring
  have hr13 : polyResonanceEval a Z3 Z3b 1 3 =
      a 2 0 * (2 * p₀₃ + 2 * p₁₁ * p₀₂) +
      a 1 1 * (starRingEnd ℂ p₃₀ + p₁₂ + p₁₁ * starRingEnd ℂ p₂₀ + p₀₂ * starRingEnd ℂ p₁₁) +
      a 0 2 * (2 * starRingEnd ℂ p₁₁ * starRingEnd ℂ p₂₀) := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_13 hZ3_00 hZ3_00,
      polyMul5_13 hZ3_00 hZ3b_00, polyMul5_13 hZ3b_00 hZ3b_00]
    simp [Z3, Z3b, Z2, polyAdd5, polyConj5, phi2, phi3, hr30, hr12, hr03, p₃₀, p₁₂, p₀₃]
    ring
  let dphi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then (2 : ℂ) * p₂₀ * polyResonanceEval a Z2 Z2b 2 1
    else if i = 2 ∧ j = 2 then
      p₁₁ * (polyResonanceEval a Z2 Z2b 2 1 + starRingEnd ℂ (polyResonanceEval a Z2 Z2b 2 1))
    else if i = 1 ∧ j = 3 then
      (2 : ℂ) * p₀₂ * starRingEnd ℂ (polyResonanceEval a Z2 Z2b 2 1)
    else 0
  let phi4 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then (polyResonanceEval a Z3 Z3b 3 1 - dphi2 3 1) / Iom
    else if i = 2 ∧ j = 2 then (polyResonanceEval a Z3 Z3b 2 2 - dphi2 2 2) / (-Iom)
    else if i = 1 ∧ j = 3 then (polyResonanceEval a Z3 Z3b 1 3 - dphi2 1 3) / (-(3 : ℂ) * Iom)
    else 0
  let Z4 : ℕ → ℕ → ℂ := polyAdd5 Z3 phi4
  let Z4b : ℕ → ℕ → ℂ := polyConj5 Z4
  have hZ4_00 : Z4 0 0 = 0 := by simp [Z4, polyAdd5, hZ3_00, phi4]
  have hZ4b_00 : Z4b 0 0 = 0 := by simp [Z4b, polyConj5, hZ4_00]
  have h4_01 : phi4 0 1 = 0 := by simp [phi4]
  have h4_10 : phi4 1 0 = 0 := by simp [phi4]
  have h4_02 : phi4 0 2 = 0 := by simp [phi4]
  have h4_11 : phi4 1 1 = 0 := by simp [phi4]
  have h4_20 : phi4 2 0 = 0 := by simp [phi4]
  have h4_03 : phi4 0 3 = 0 := by simp [phi4]
  have h4_12 : phi4 1 2 = 0 := by simp [phi4]
  have h4_21 : phi4 2 1 = 0 := by simp [phi4]
  have h4_30 : phi4 3 0 = 0 := by simp [phi4]
  have hR5 : polyResonanceEval a Z4 Z4b 3 2 =
      2 * a 2 0 * (phi4 2 2 + p₂₀ * p₁₂ + p₀₂ * p₃₀) +
      a 1 1 * (starRingEnd ℂ (phi4 2 2) + phi4 3 1 + p₁₁ * starRingEnd ℂ p₁₂ +
        p₀₂ * starRingEnd ℂ p₀₃ + p₃₀ * starRingEnd ℂ p₂₀ + p₁₂ * starRingEnd ℂ p₀₂) +
      2 * a 0 2 * (starRingEnd ℂ (phi4 1 3) + starRingEnd ℂ p₁₁ * starRingEnd ℂ p₁₂ +
        starRingEnd ℂ p₂₀ * starRingEnd ℂ p₀₃) := by
    rw [polyResonanceEval_quadratic hhot, polyMul5_32 hZ4_00 hZ4_00,
      polyMul5_32 hZ4_00 hZ4b_00, polyMul5_32 hZ4b_00 hZ4b_00]
    simp [Z4, Z4b, Z3, Z2, polyAdd5, polyConj5, phi2, phi3, hr30, hr12, hr03, p₃₀, p₁₂, p₀₃,
      h4_01, h4_10, h4_02, h4_11, h4_20, h4_03, h4_12, h4_21, h4_30]
    ring
  have hphi31 : phi4 3 1 =
      (a 2 0 * (2 * p₂₀ * p₁₁) + a 1 1 * (starRingEnd ℂ p₁₂ + p₃₀ + p₂₀ * starRingEnd ℂ p₁₁ +
        p₁₁ * starRingEnd ℂ p₀₂) +
      a 0 2 * (2 * starRingEnd ℂ p₀₃ + 2 * starRingEnd ℂ p₀₂ * starRingEnd ℂ p₁₁) -
      2 * p₂₀ * c₁) / Iom := by
    simp only [phi4, dphi2, hr31, hc1]; rfl
  have hphi22 : phi4 2 2 =
      (a 2 0 * (2 * p₁₂ + 2 * p₂₀ * p₀₂ + p₁₁ ^ 2) +
      a 1 1 * (p₂₀ * starRingEnd ℂ p₂₀ + p₁₁ * starRingEnd ℂ p₁₁ + p₀₂ * starRingEnd ℂ p₀₂) +
      a 0 2 * (2 * starRingEnd ℂ p₁₂ + 2 * starRingEnd ℂ p₀₂ * starRingEnd ℂ p₂₀ +
        starRingEnd ℂ p₁₁ ^ 2) - p₁₁ * (c₁ + starRingEnd ℂ c₁)) / (-Iom) := by
    simp only [phi4, dphi2, hr22, hc1]; rfl
  have hphi13 : phi4 1 3 =
      (a 2 0 * (2 * p₀₃ + 2 * p₁₁ * p₀₂) +
      a 1 1 * (starRingEnd ℂ p₃₀ + p₁₂ + p₁₁ * starRingEnd ℂ p₂₀ + p₀₂ * starRingEnd ℂ p₁₁) +
      a 0 2 * (2 * starRingEnd ℂ p₁₁ * starRingEnd ℂ p₂₀) - 2 * p₀₂ * starRingEnd ℂ c₁) /
        (-3 * Iom) := by
    simp [phi4, dphi2, hr13, hc1]
  change (polyResonanceEval a Z4 Z4b 3 2).re = _
  rw [hR5, hphi31, hphi22, hphi13]

/-- For planar vector fields whose quadratic, cubic, and quartic Taylor terms vanish at `p₀`,
`ODE.bautinSecondLyapunov` reduces directly to `Re(a₃₂)`. -/
theorem bautinSecondLyapunov_quintic (f : (ℝ × ℝ) → (ℝ × ℝ)) (p₀ e₁ : ℝ × ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ)
    (hlow : ∀ p r : ℕ, 2 ≤ p + r → p + r ≤ 4 →
      hopfComplexTaylorCoeff f p₀ e₁ J ω p r = 0) :
    bautinSecondLyapunov f p₀ e₁ J ω = (hopfComplexTaylorCoeff f p₀ e₁ J ω 3 2).re := by
  dsimp only [bautinSecondLyapunov]
  set a := hopfComplexTaylorCoeff f p₀ e₁ J ω
  have ha20 : a 2 0 = 0 := hlow 2 0 (by omega) (by omega)
  have ha11 : a 1 1 = 0 := hlow 1 1 (by omega) (by omega)
  have ha02 : a 0 2 = 0 := hlow 0 2 (by omega) (by omega)
  have hres_lt : ∀ Z Zb : ℕ → ℕ → ℂ, Z 0 0 = 0 → Zb 0 0 = 0 →
      ∀ i j : ℕ, i + j ≤ 4 → polyResonanceEval a Z Zb i j = 0 := by
    intro Z Zb hZ0 hZb0 i j hij
    rw [polyResonanceEval]
    refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsum : p + (d - p) = d := Nat.add_sub_cancel' hpd
    have hd_mem : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
      have hd' := Finset.mem_Icc.mp hd
      omega
    rcases hd_mem with rfl | rfl | rfl | rfl
    · rw [hlow p (2 - p) (by omega) (by omega), zero_mul]
    · rw [hlow p (3 - p) (by omega) (by omega), zero_mul]
    · rw [hlow p (4 - p) (by omega) (by omega), zero_mul]
    · rw [polyMul5_pow_eq_zero_of_lt hZ0 hZb0 (by omega), mul_zero]
  let Z0 : ℕ → ℕ → ℂ := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let Z0b : ℕ → ℕ → ℂ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hZ0_00 : Z0 0 0 = 0 := by simp [Z0]
  have hZ0b_00 : Z0b 0 0 = 0 := by simp [Z0b]
  let phi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 2 ∧ j = 0 then a 2 0 / (Complex.I * (ω : ℂ))
    else if i = 1 ∧ j = 1 then a 1 1 / -(Complex.I * (ω : ℂ))
    else if i = 0 ∧ j = 2 then a 0 2 / (-(3 : ℂ) * (Complex.I * (ω : ℂ)))
    else 0
  let Z2 : ℕ → ℕ → ℂ := polyAdd5 Z0 phi2
  let Z2b : ℕ → ℕ → ℂ := polyConj5 Z2
  have hphi2 : phi2 = fun _ _ ↦ 0 := by
    ext i j; simp only [phi2, ha20, ha11, ha02]; split_ifs <;> simp
  have hZ2 : Z2 = Z0 := by
    ext i j; simp [Z2, polyAdd5, hphi2]
  have hZ2b : Z2b = Z0b := by
    ext i j; simp only [Z2b, polyConj5, hZ2, Z0, Z0b]; split_ifs with h1 h2 <;> simp_all
  have hc1_0 : polyResonanceEval a Z2 Z2b 2 1 = 0 := by
    rw [hZ2, hZ2b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 2 1 (by omega)
  have hr30_0 : polyResonanceEval a Z2 Z2b 3 0 = 0 := by
    rw [hZ2, hZ2b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 3 0 (by omega)
  have hr12_0 : polyResonanceEval a Z2 Z2b 1 2 = 0 := by
    rw [hZ2, hZ2b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 1 2 (by omega)
  have hr03_0 : polyResonanceEval a Z2 Z2b 0 3 = 0 := by
    rw [hZ2, hZ2b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 0 3 (by omega)
  let phi3 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 0 then polyResonanceEval a Z2 Z2b 3 0 / ((2 : ℂ) * (Complex.I * (ω : ℂ)))
    else if i = 1 ∧ j = 2 then polyResonanceEval a Z2 Z2b 1 2 / (-(2 : ℂ) * (Complex.I * (ω : ℂ)))
    else if i = 0 ∧ j = 3 then polyResonanceEval a Z2 Z2b 0 3 / (-(4 : ℂ) * (Complex.I * (ω : ℂ)))
    else 0
  let Z3 : ℕ → ℕ → ℂ := polyAdd5 Z2 phi3
  let Z3b : ℕ → ℕ → ℂ := polyConj5 Z3
  have hphi3 : phi3 = fun _ _ ↦ 0 := by
    ext i j; simp only [phi3, hr30_0, hr12_0, hr03_0]; split_ifs <;> simp
  have hZ3 : Z3 = Z0 := by
    ext i j; simp [Z3, polyAdd5, hZ2, hphi3]
  have hZ3b : Z3b = Z0b := by
    ext i j; simp only [Z3b, polyConj5, hZ3, Z0, Z0b]; split_ifs with h1 h2 <;> simp_all
  have hr31_0 : polyResonanceEval a Z3 Z3b 3 1 = 0 := by
    rw [hZ3, hZ3b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 3 1 (by omega)
  have hr22_0 : polyResonanceEval a Z3 Z3b 2 2 = 0 := by
    rw [hZ3, hZ3b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 2 2 (by omega)
  have hr13_0 : polyResonanceEval a Z3 Z3b 1 3 = 0 := by
    rw [hZ3, hZ3b]; exact hres_lt Z0 Z0b hZ0_00 hZ0b_00 1 3 (by omega)
  let dphi2 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then
      (2 : ℂ) * (a 2 0 / (Complex.I * (ω : ℂ))) * polyResonanceEval a Z2 Z2b 2 1
    else if i = 2 ∧ j = 2 then
      (a 1 1 / -(Complex.I * (ω : ℂ))) *
        (polyResonanceEval a Z2 Z2b 2 1 + starRingEnd ℂ (polyResonanceEval a Z2 Z2b 2 1))
    else if i = 1 ∧ j = 3 then
      (2 : ℂ) * (a 0 2 / (-(3 : ℂ) * (Complex.I * (ω : ℂ)))) *
        starRingEnd ℂ (polyResonanceEval a Z2 Z2b 2 1)
    else 0
  let phi4 : ℕ → ℕ → ℂ := fun i j ↦
    if i = 3 ∧ j = 1 then
      (polyResonanceEval a Z3 Z3b 3 1 - dphi2 3 1) / (Complex.I * (ω : ℂ))
    else if i = 2 ∧ j = 2 then
      (polyResonanceEval a Z3 Z3b 2 2 - dphi2 2 2) / -(Complex.I * (ω : ℂ))
    else if i = 1 ∧ j = 3 then
      (polyResonanceEval a Z3 Z3b 1 3 - dphi2 1 3) / (-(3 : ℂ) * (Complex.I * (ω : ℂ)))
    else 0
  let Z4 : ℕ → ℕ → ℂ := polyAdd5 Z3 phi4
  let Z4b : ℕ → ℕ → ℂ := polyConj5 Z4
  have hdphi2 : dphi2 = fun _ _ ↦ 0 := by
    ext i j; simp only [dphi2, hc1_0]; split_ifs <;> simp
  have hphi4 : phi4 = fun _ _ ↦ 0 := by
    ext i j; simp only [phi4, hr31_0, hr22_0, hr13_0, hdphi2]; split_ifs <;> simp
  have hZ4 : Z4 = Z0 := by
    ext i j; simp [Z4, polyAdd5, hZ3, hphi4]
  have hZ4b : Z4b = Z0b := by
    ext i j; simp only [Z4b, polyConj5, hZ4, Z0, Z0b]; split_ifs with h1 h2 <;> simp_all
  have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
  have hR5 : polyResonanceEval a Z0 Z0b 3 2 = a 3 2 := by
    rw [polyResonanceEval, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs234 : ∀ d ∈ ({2, 3, 4} : Finset ℕ),
        (∑ p ∈ Finset.range (d + 1),
          a p (d - p) * polyMul5 (polyPow5 Z0 p) (polyPow5 Z0b (d - p)) 3 2) = 0 := by
      intro d hd
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hd' : d = 2 ∨ d = 3 ∨ d = 4 := by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hd with rfl | hd
          · exact Or.inr (Or.inl rfl)
          · rw [Finset.mem_singleton.mp hd]; exact Or.inr (Or.inr rfl)
      rcases hd' with rfl | rfl | rfl <;> rw [hlow p _ (by omega) (by omega), zero_mul]
    rw [hs234 2 (by decide), hs234 3 (by decide), hs234 4 (by decide)]
    simp only [zero_add]
    have hunit : ∀ p ∈ Finset.range 6,
        a p (5 - p) * polyMul5 (polyPow5 Z0 p) (polyPow5 Z0b (5 - p)) 3 2 =
          if p = 3 then a 3 2 else 0 := fun p _ ↦ by
      rw [polyMul5_unit]
      by_cases hp : p = 3
      · subst hp; simp
      · have hne : ¬(3 = p ∧ 2 = 5 - p) := fun h ↦ hp h.1.symm
        simp [hp, hne]
    rw [Finset.sum_congr rfl hunit, Finset.sum_ite_eq']
    simp
  change (polyResonanceEval a Z4 Z4b 3 2).re = (a 3 2).re
  rw [hZ4, hZ4b, hR5]

end BautinCoefficient

/-! ### 2. Active and Sharpness Witnesses -/

section Witnesses

/-- Concrete planar linear center field `(x, y) ↦ (-ω * y, ω * x)`. -/
@[expose] def linearCenterField (ω : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (-ω * p.2, ω * p.1)

theorem linearCenterField_def (ω : ℝ) (p : ℝ × ℝ) :
    linearCenterField ω p = (-ω * p.2, ω * p.1) := rfl

@[simp, grind =] theorem linearCenterField_apply (ω x y : ℝ) :
    linearCenterField ω (x, y) = (-ω * y, ω * x) := rfl

/-- Standard supercritical cubic Hopf oscillator `(x, y) ↦ (-y - x (x^2 + y^2), x - y (x^2 + y^2))`.
-/
@[expose] def supercriticalHopfField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2))

theorem supercriticalHopfField_def (p : ℝ × ℝ) :
    supercriticalHopfField p =
      (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2)) := rfl

@[simp, grind =] theorem supercriticalHopfField_apply (x y : ℝ) :
    supercriticalHopfField (x, y) = (-y - x * (x ^ 2 + y ^ 2), x - y * (x ^ 2 + y ^ 2)) := rfl

/-- Standard subcritical cubic Hopf oscillator `(x, y) ↦ (-y + x (x^2 + y^2), x + y (x^2 + y^2))`.
-/
@[expose] def subcriticalHopfField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + p.2 * (p.1 ^ 2 + p.2 ^ 2))

theorem subcriticalHopfField_def (p : ℝ × ℝ) :
    subcriticalHopfField p =
      (-p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + p.2 * (p.1 ^ 2 + p.2 ^ 2)) := rfl

@[simp, grind =] theorem subcriticalHopfField_apply (x y : ℝ) :
    subcriticalHopfField (x, y) = (-y + x * (x ^ 2 + y ^ 2), x + y * (x ^ 2 + y ^ 2)) := rfl

/-- Standard quintic Bautin oscillator `(x, y) ↦ (-y + x (x^2 + y^2)^2, x + y (x^2 + y^2)^2)` with
vanishing first Lyapunov coefficient and nonzero second Lyapunov coefficient. -/
@[expose] def bautinQuinticField (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2) ^ 2, p.1 + p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ 2)

theorem bautinQuinticField_def (p : ℝ × ℝ) :
    bautinQuinticField p =
      (-p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2) ^ 2, p.1 + p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) := rfl

@[simp, grind =] theorem bautinQuinticField_apply (x y : ℝ) :
    bautinQuinticField (x, y) = (-y + x * (x ^ 2 + y ^ 2) ^ 2, x + y * (x ^ 2 + y ^ 2) ^ 2) :=
  rfl

/-- Canonical `2 × 2` planar Hopf rotation matrix `[[0, -ω], [ω, 0]]`. -/
@[expose] def stdHopfMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -ω) else (if j = 0 then ω else 0)

theorem stdHopfMatrix_def (ω : ℝ) :
    stdHopfMatrix ω =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -ω) else (if j = 0 then ω else 0) :=
  rfl

@[simp, grind =] theorem stdHopfMatrix_zero_zero (ω : ℝ) : stdHopfMatrix ω 0 0 = 0 := rfl

@[simp, grind =] theorem stdHopfMatrix_zero_one (ω : ℝ) : stdHopfMatrix ω 0 1 = -ω := rfl

@[simp, grind =] theorem stdHopfMatrix_one_zero (ω : ℝ) : stdHopfMatrix ω 1 0 = ω := rfl

@[simp, grind =] theorem stdHopfMatrix_one_one (ω : ℝ) : stdHopfMatrix ω 1 1 = 0 := rfl

/-- For `0 < ω`, `ODE.stdHopfMatrix ω` is a planar Hopf linearization with frequency `ω`. -/
theorem isHopfLinear_stdHopfMatrix {ω : ℝ} (hω : 0 < ω) :
    IsHopfLinear (stdHopfMatrix ω) ω := by
  refine ⟨hω, ?_, ?_⟩
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two]; ring

private lemma continuousLinearMap_iteratedFDeriv_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    iteratedFDeriv ℝ n L x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  ext w
  rw [iteratedFDeriv_succ_apply_right]
  have hf : fderiv ℝ (L : E → F) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  simp

private lemma hopfJet_stdHopfMatrix_eq (f : (ℝ × ℝ) → (ℝ × ℝ)) {ω : ℝ} (hω : 0 < ω)
    (j k : ℕ) :
    hopfJetFst f (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
      (iteratedFDeriv ℝ (j + k) f (0, 0) fun i : Fin (j + k) ↦
        if (i : ℕ) < j then (1, 0) else (0, 1)).1 ∧
    hopfJetSnd f (0, 0) (1, 0) (stdHopfMatrix ω) ω j k =
      (iteratedFDeriv ℝ (j + k) f (0, 0) fun i : Fin (j + k) ↦
        if (i : ℕ) < j then (1, 0) else (0, 1)).2 := by
  have he2 : hopfBasisSecond (stdHopfMatrix ω) ω (1, 0) = (0, 1) := by
    ext <;> simp [hopfBasisSecond_apply, inv_mul_cancel₀ hω.ne']
  have hdet : hopfBasisDet (stdHopfMatrix ω) ω (1, 0) = 1 := by
    rw [hopfBasisDet_def, he2]; norm_num
  constructor
  · rw [hopfJetFst_def, hopfCoordFst_def, he2, hdet]; simp
  · rw [hopfJetSnd_def, hopfCoordSnd_def, he2, hdet]; simp

private lemma iteratedFDeriv_prod_fst {f : (ℝ × ℝ) → (ℝ × ℝ)} {n : ℕ}
    (hf : ContDiff ℝ n f) (p₀ : ℝ × ℝ) (m : Fin n → ℝ × ℝ) :
    (iteratedFDeriv ℝ n f p₀ m).1 = iteratedFDeriv ℝ n (fun p ↦ (f p).1) p₀ m := by
  have h1 : (fun p ↦ (f p).1) = (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ f := rfl
  rw [h1, (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

private lemma iteratedFDeriv_prod_snd {f : (ℝ × ℝ) → (ℝ × ℝ)} {n : ℕ}
    (hf : ContDiff ℝ n f) (p₀ : ℝ × ℝ) (m : Fin n → ℝ × ℝ) :
    (iteratedFDeriv ℝ n f p₀ m).2 = iteratedFDeriv ℝ n (fun p ↦ (f p).2) p₀ m := by
  have h2 : (fun p ↦ (f p).2) = (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ f := rfl
  rw [h2, (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

private lemma iteratedDeriv_monomial_zero (c : ℝ) (p q j k : ℕ) :
    iteratedDeriv j (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ c * s ^ p * t ^ q) 0) 0 =
      if j = p ∧ k = q then c * (p.factorial : ℝ) * (q.factorial : ℝ) else 0 := by
  have hk : (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ c * s ^ p * t ^ q) 0) =
      fun s : ℝ ↦ (c * (if k = q then (q.factorial : ℝ) else 0)) * s ^ p := by
    funext s
    rw [iteratedDeriv_const_mul_field (c * s ^ p) (fun t : ℝ ↦ t ^ q), iteratedDeriv_fun_pow_zero]
    simp only [Nat.cast_ite, Nat.cast_zero]
    ring
  rw [hk, iteratedDeriv_const_mul_field (c * (if k = q then (q.factorial : ℝ) else 0))
    (fun s : ℝ ↦ s ^ p), iteratedDeriv_fun_pow_zero]
  by_cases hj : j = p <;> by_cases hk' : k = q <;> simp [hj, hk']; ring

private lemma iteratedDeriv_poly4_zero (j k : ℕ)
    (c₁ c₂ c₃ c₄ : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ) (h : ℝ → ℝ → ℝ)
    (hh : h = fun s t ↦ c₁ * s ^ p₁ * t ^ q₁ + c₂ * s ^ p₂ * t ^ q₂ +
      c₃ * s ^ p₃ * t ^ q₃ + c₄ * s ^ p₄ * t ^ q₄) :
    iteratedDeriv j (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ h s t) 0) 0 =
      (if j = p₁ ∧ k = q₁ then c₁ * (p₁.factorial : ℝ) * (q₁.factorial : ℝ) else 0) +
      (if j = p₂ ∧ k = q₂ then c₂ * (p₂.factorial : ℝ) * (q₂.factorial : ℝ) else 0) +
      (if j = p₃ ∧ k = q₃ then c₃ * (p₃.factorial : ℝ) * (q₃.factorial : ℝ) else 0) +
      (if j = p₄ ∧ k = q₄ then c₄ * (p₄.factorial : ℝ) * (q₄.factorial : ℝ) else 0) := by
  have hlin : ∀ s : ℝ, iteratedDeriv k (fun t ↦ h s t) 0 =
      iteratedDeriv k (fun t ↦ c₁ * s ^ p₁ * t ^ q₁) 0 +
      iteratedDeriv k (fun t ↦ c₂ * s ^ p₂ * t ^ q₂) 0 +
      iteratedDeriv k (fun t ↦ c₃ * s ^ p₃ * t ^ q₃) 0 +
      iteratedDeriv k (fun t ↦ c₄ * s ^ p₄ * t ^ q₄) 0 := fun s ↦ by
    rw [hh]
    have t1 : ContDiffAt ℝ k (fun t : ℝ ↦ c₁ * s ^ p₁ * t ^ q₁) 0 := by fun_prop
    have t2 : ContDiffAt ℝ k (fun t : ℝ ↦ c₂ * s ^ p₂ * t ^ q₂) 0 := by fun_prop
    have t3 : ContDiffAt ℝ k (fun t : ℝ ↦ c₃ * s ^ p₃ * t ^ q₃) 0 := by fun_prop
    have t4 : ContDiffAt ℝ k (fun t : ℝ ↦ c₄ * s ^ p₄ * t ^ q₄) 0 := by fun_prop
    rw [iteratedDeriv_fun_add ((t1.add t2).add t3) t4,
      iteratedDeriv_fun_add (t1.add t2) t3, iteratedDeriv_fun_add t1 t2]
  have monoCont : ∀ c : ℝ, ∀ p q : ℕ,
      ContDiffAt ℝ j (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ c * s ^ p * t ^ q) 0) 0 := by
    intro c p q
    have : (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ c * s ^ p * t ^ q) 0) =
        fun s ↦ (c * s ^ p) * iteratedDeriv k (fun t : ℝ ↦ t ^ q) 0 := by
      funext s; exact iteratedDeriv_const_mul_field _ _
    rw [this]; fun_prop
  simp_rw [hlin]
  have s1 := monoCont c₁ p₁ q₁
  have s2 := monoCont c₂ p₂ q₂
  have s3 := monoCont c₃ p₃ q₃
  have s4 := monoCont c₄ p₄ q₄
  rw [iteratedDeriv_fun_add ((s1.add s2).add s3) s4,
    iteratedDeriv_fun_add (s1.add s2) s3, iteratedDeriv_fun_add s1 s2,
    iteratedDeriv_monomial_zero, iteratedDeriv_monomial_zero,
    iteratedDeriv_monomial_zero, iteratedDeriv_monomial_zero]

private lemma bautinQuinticField_contDiff : ContDiff ℝ ⊤ bautinQuinticField := by
  rw [show bautinQuinticField = fun p : ℝ × ℝ ↦
      (-p.2 + p.1 * (p.1 ^ 2 + p.2 ^ 2) ^ 2, p.1 + p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ 2) from
    funext bautinQuinticField_def]
  exact (contDiff_snd.neg.add (contDiff_fst.mul (((contDiff_fst.pow 2).add
    (contDiff_snd.pow 2)).pow 2))).prodMk
    (contDiff_fst.add (contDiff_snd.mul (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2)))

private lemma cubicHopfField_hasFDerivAt (c : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (-p.2 + c * p.1 * (p.1 ^ 2 + p.2 ^ 2),
      p.1 + c * p.2 * (p.1 ^ 2 + p.2 ^ 2))) (prodMatrixCLM (stdHopfMatrix 1)) (0, 0) := by
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2).fun_add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by simp
  have h1 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_neg).fun_add
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul c).fun_mul hsq)
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_add
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul c).fun_mul hsq)
  refine (h1.prodMk h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  ext <;> simp

private lemma cubicHopfField_jets (c : ℝ) (j k : ℕ) (hjk : 2 ≤ j + k) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (-p.2 + c * p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + c * p.2 * (p.1 ^ 2 + p.2 ^ 2))
    hopfJetFst F (0, 0) (1, 0) (stdHopfMatrix 1) 1 j k =
      (if j = 3 ∧ k = 0 then 6 * c else if j = 1 ∧ k = 2 then 2 * c else 0) ∧
    hopfJetSnd F (0, 0) (1, 0) (stdHopfMatrix 1) 1 j k =
      (if j = 2 ∧ k = 1 then 2 * c else if j = 0 ∧ k = 3 then 6 * c else 0) := by
  intro F
  have hF_cd : ContDiff ℝ ⊤ F :=
    (contDiff_snd.neg.add ((contDiff_const.mul contDiff_fst).mul
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).prodMk
      (contDiff_fst.add ((contDiff_const.mul contDiff_snd).mul
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  have hF1_cd : ContDiff ℝ (j + k) (fun p ↦ (F p).1) :=
    (contDiff_fst.comp hF_cd).of_le le_top
  have hF2_cd : ContDiff ℝ (j + k) (fun p ↦ (F p).2) :=
    (contDiff_snd.comp hF_cd).of_le le_top
  rw [(hopfJet_stdHopfMatrix_eq F one_pos j k).1,
    (hopfJet_stdHopfMatrix_eq F one_pos j k).2,
    iteratedFDeriv_prod_fst (hF_cd.of_le le_top),
    iteratedFDeriv_prod_snd (hF_cd.of_le le_top),
    iteratedFDeriv_add_smul_eq_iteratedDeriv hF1_cd (0, 0) (1, 0) (0, 1),
    iteratedFDeriv_add_smul_eq_iteratedDeriv hF2_cd (0, 0) (1, 0) (0, 1)]
  have hpt : ∀ s t : ℝ, (0, 0) + s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (s, t) :=
    fun s t ↦ by ext <;> simp
  simp_rw [hpt]
  constructor
  · rw [iteratedDeriv_poly4_zero j k (-1) c c 0 0 1 3 0 1 2 0 0
      (fun s t ↦ (F (s, t)).1) (by ext s t; simp [F]; ring)]
    have h01 : ¬(j = 0 ∧ k = 1) := by omega
    simp only [h01, ↓reduceIte, zero_mul, zero_add]
    by_cases h30 : j = 3 ∧ k = 0 <;> by_cases h12 : j = 1 ∧ k = 2 <;>
      simp [h30, h12] <;> norm_num <;> ring
  · rw [iteratedDeriv_poly4_zero j k 1 c c 0 1 0 2 1 0 3 0 0
      (fun s t ↦ (F (s, t)).2) (by ext s t; simp [F]; ring)]
    have h10 : ¬(j = 1 ∧ k = 0) := by omega
    simp only [h10, ↓reduceIte, zero_mul, zero_add]
    by_cases h21 : j = 2 ∧ k = 1 <;> by_cases h03 : j = 0 ∧ k = 3 <;>
      simp [h21, h03] <;> norm_num <;> ring

/-- **Sharpness witness (`linearCenterField`)**: for `0 < ω`, the linear center has Hopf
linearization `J = [[0, -ω], [ω, 0]]` and both `firstLyapunovGH = 0` and
`bautinSecondLyapunov = 0`. -/
theorem linearCenterField_lyapunov_witness {ω : ℝ} (hω : 0 < ω) :
    let J := stdHopfMatrix ω
    IsHopfLinear J ω ∧
      HasFDerivAt (linearCenterField ω) (prodMatrixCLM J) (0, 0) ∧
      firstLyapunovGH (linearCenterField ω) (0, 0) (1, 0) J ω = 0 ∧
      bautinSecondLyapunov (linearCenterField ω) (0, 0) (1, 0) J ω = 0 := by
  intro J
  have hclm : linearCenterField ω = prodMatrixCLM J := by
    funext ⟨x, y⟩; ext <;> simp [J, linearCenterField_apply]
  have hJ : IsHopfLinear J ω := isHopfLinear_stdHopfMatrix hω
  have hfd : HasFDerivAt (linearCenterField ω) (prodMatrixCLM J) (0, 0) := by
    rw [hclm]; exact (prodMatrixCLM J).hasFDerivAt
  have hjet0 : ∀ j k : ℕ, 2 ≤ j + k →
      hopfJetFst (linearCenterField ω) (0, 0) (1, 0) J ω j k = 0 ∧
      hopfJetSnd (linearCenterField ω) (0, 0) (1, 0) J ω j k = 0 := by
    intro j k hjk
    have h2 : iteratedFDeriv ℝ (j + k) (linearCenterField ω) (0, 0) = 0 := by
      rw [hclm]
      exact continuousLinearMap_iteratedFDeriv_eq_zero (prodMatrixCLM J) hjk (0, 0)
    simp [hopfJetFst_def, hopfJetSnd_def, h2, hopfCoordFst_def, hopfCoordSnd_def]
  have hcoeff0 : ∀ p r : ℕ, 2 ≤ p + r →
      hopfComplexTaylorCoeff (linearCenterField ω) (0, 0) (1, 0) J ω p r = 0 := by
    intro p r hpr
    apply hopfComplexTaylorCoeff_eq_zero_of_iteratedFDeriv_eq_zero
    rw [hclm]
    exact continuousLinearMap_iteratedFDeriv_eq_zero (prodMatrixCLM J) hpr (0, 0)
  refine ⟨hJ, hfd, ?_, ?_⟩
  · rw [firstLyapunovGH_def]
    simp [(hjet0 3 0 (by omega)).1, (hjet0 1 2 (by omega)).1, (hjet0 2 1 (by omega)).2,
      (hjet0 0 3 (by omega)).2, (hjet0 1 1 (by omega)).1, (hjet0 2 0 (by omega)).1,
      (hjet0 0 2 (by omega)).1, (hjet0 1 1 (by omega)).2, (hjet0 2 0 (by omega)).2,
      (hjet0 0 2 (by omega)).2]
  · rw [bautinSecondLyapunov_quintic _ _ _ _ _ fun p r h1 _ ↦ hcoeff0 p r h1]
    rw [hcoeff0 3 2 (by omega), Complex.zero_re]

/-- **Active supercritical Hopf witness**: `supercriticalHopfField` has Hopf linearization
`J = [[0, -1], [1, 0]]` at `(0, 0)` with `firstLyapunovGH = -1 < 0`. -/
theorem supercriticalHopfField_lyapunov_witness :
    let J := stdHopfMatrix 1
    IsHopfLinear J 1 ∧
      HasFDerivAt supercriticalHopfField (prodMatrixCLM J) (0, 0) ∧
      firstLyapunovGH supercriticalHopfField (0, 0) (1, 0) J 1 = -1 ∧
      firstLyapunovGH supercriticalHopfField (0, 0) (1, 0) J 1 < 0 := by
  intro J
  have hfeq : supercriticalHopfField = fun p : ℝ × ℝ ↦
      (-p.2 + (-1) * p.1 * (p.1 ^ 2 + p.2 ^ 2),
        p.1 + (-1) * p.2 * (p.1 ^ 2 + p.2 ^ 2)) := by
    funext ⟨x, y⟩; ext <;> simp <;> ring
  have hJ : IsHopfLinear J 1 := isHopfLinear_stdHopfMatrix one_pos
  have hfd : HasFDerivAt supercriticalHopfField (prodMatrixCLM J) (0, 0) := by
    rw [hfeq]; exact cubicHopfField_hasFDerivAt (-1)
  have hj : ∀ j k : ℕ, 2 ≤ j + k →
      hopfJetFst supercriticalHopfField (0, 0) (1, 0) J 1 j k =
        (if j = 3 ∧ k = 0 then 6 * (-1 : ℝ) else if j = 1 ∧ k = 2 then 2 * (-1 : ℝ) else 0) ∧
      hopfJetSnd supercriticalHopfField (0, 0) (1, 0) J 1 j k =
        (if j = 2 ∧ k = 1 then 2 * (-1 : ℝ) else if j = 0 ∧ k = 3 then 6 * (-1 : ℝ) else 0) := by
    intro j k h
    dsimp only [J]
    rw [hfeq]
    exact cubicHopfField_jets (-1) j k h
  have hlyap : firstLyapunovGH supercriticalHopfField (0, 0) (1, 0) J 1 = -1 := by
    rw [firstLyapunovGH_def]
    simp only [(hj 3 0 (by omega)).1, (hj 1 2 (by omega)).1, (hj 2 1 (by omega)).2,
      (hj 0 3 (by omega)).2, (hj 1 1 (by omega)).1, (hj 2 0 (by omega)).1,
      (hj 0 2 (by omega)).1, (hj 1 1 (by omega)).2, (hj 2 0 (by omega)).2,
      (hj 0 2 (by omega)).2]
    norm_num
  exact ⟨hJ, hfd, hlyap, by linarith⟩

/-- **Active subcritical Hopf witness**: `subcriticalHopfField` has Hopf linearization
`J = [[0, -1], [1, 0]]` at `(0, 0)` with `firstLyapunovGH = 1 > 0`. -/
theorem subcriticalHopfField_lyapunov_witness :
    let J := stdHopfMatrix 1
    IsHopfLinear J 1 ∧
      HasFDerivAt subcriticalHopfField (prodMatrixCLM J) (0, 0) ∧
      firstLyapunovGH subcriticalHopfField (0, 0) (1, 0) J 1 = 1 ∧
      0 < firstLyapunovGH subcriticalHopfField (0, 0) (1, 0) J 1 := by
  intro J
  have hfeq : subcriticalHopfField = fun p : ℝ × ℝ ↦
      (-p.2 + 1 * p.1 * (p.1 ^ 2 + p.2 ^ 2),
        p.1 + 1 * p.2 * (p.1 ^ 2 + p.2 ^ 2)) := by
    funext ⟨x, y⟩; ext <;> simp
  have hJ : IsHopfLinear J 1 := isHopfLinear_stdHopfMatrix one_pos
  have hfd : HasFDerivAt subcriticalHopfField (prodMatrixCLM J) (0, 0) := by
    rw [hfeq]; exact cubicHopfField_hasFDerivAt 1
  have hj : ∀ j k : ℕ, 2 ≤ j + k →
      hopfJetFst subcriticalHopfField (0, 0) (1, 0) J 1 j k =
        (if j = 3 ∧ k = 0 then 6 * (1 : ℝ) else if j = 1 ∧ k = 2 then 2 * (1 : ℝ) else 0) ∧
      hopfJetSnd subcriticalHopfField (0, 0) (1, 0) J 1 j k =
        (if j = 2 ∧ k = 1 then 2 * (1 : ℝ) else if j = 0 ∧ k = 3 then 6 * (1 : ℝ) else 0) := by
    intro j k h
    dsimp only [J]
    rw [hfeq]
    exact cubicHopfField_jets 1 j k h
  have hlyap : firstLyapunovGH subcriticalHopfField (0, 0) (1, 0) J 1 = 1 := by
    rw [firstLyapunovGH_def]
    simp only [(hj 3 0 (by omega)).1, (hj 1 2 (by omega)).1, (hj 2 1 (by omega)).2,
      (hj 0 3 (by omega)).2, (hj 1 1 (by omega)).1, (hj 2 0 (by omega)).1,
      (hj 0 2 (by omega)).1, (hj 1 1 (by omega)).2, (hj 2 0 (by omega)).2,
      (hj 0 2 (by omega)).2]
    norm_num
  exact ⟨hJ, hfd, hlyap, by linarith⟩

private lemma bautinQuinticField_jets (j k : ℕ) (hjk : 2 ≤ j + k) :
    hopfJetFst bautinQuinticField (0, 0) (1, 0) (stdHopfMatrix 1) 1 j k =
      (if j = 5 ∧ k = 0 then 120 else if j = 3 ∧ k = 2 then 24 else
        if j = 1 ∧ k = 4 then 24 else 0) ∧
    hopfJetSnd bautinQuinticField (0, 0) (1, 0) (stdHopfMatrix 1) 1 j k =
      (if j = 4 ∧ k = 1 then 24 else if j = 2 ∧ k = 3 then 24 else
        if j = 0 ∧ k = 5 then 120 else 0) := by
  have hF_cd := bautinQuinticField_contDiff
  have hF1_cd : ContDiff ℝ (j + k) (fun p ↦ (bautinQuinticField p).1) :=
    (contDiff_fst.comp hF_cd).of_le le_top
  have hF2_cd : ContDiff ℝ (j + k) (fun p ↦ (bautinQuinticField p).2) :=
    (contDiff_snd.comp hF_cd).of_le le_top
  rw [(hopfJet_stdHopfMatrix_eq bautinQuinticField one_pos j k).1,
    (hopfJet_stdHopfMatrix_eq bautinQuinticField one_pos j k).2,
    iteratedFDeriv_prod_fst (hF_cd.of_le le_top),
    iteratedFDeriv_prod_snd (hF_cd.of_le le_top),
    iteratedFDeriv_add_smul_eq_iteratedDeriv hF1_cd (0, 0) (1, 0) (0, 1),
    iteratedFDeriv_add_smul_eq_iteratedDeriv hF2_cd (0, 0) (1, 0) (0, 1)]
  have hpt : ∀ s t : ℝ, (0, 0) + s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (s, t) :=
    fun s t ↦ by ext <;> simp
  simp_rw [hpt]
  constructor
  · rw [iteratedDeriv_poly4_zero j k (-1) 1 2 1 0 1 5 0 3 2 1 4
      (fun s t ↦ (bautinQuinticField (s, t)).1)
      (by ext s t; simp only [bautinQuinticField_apply]; ring)]
    have h01 : ¬(j = 0 ∧ k = 1) := by omega
    simp only [h01, ↓reduceIte, zero_add]
    by_cases h50 : j = 5 ∧ k = 0 <;> by_cases h32 : j = 3 ∧ k = 2 <;>
      by_cases h14 : j = 1 ∧ k = 4 <;> simp [h50, h32, h14] <;> norm_num
  · rw [iteratedDeriv_poly4_zero j k 1 1 2 1 1 0 4 1 2 3 0 5
      (fun s t ↦ (bautinQuinticField (s, t)).2)
      (by ext s t; simp only [bautinQuinticField_apply]; ring)]
    have h10 : ¬(j = 1 ∧ k = 0) := by omega
    simp only [h10, ↓reduceIte, zero_add]
    by_cases h41 : j = 4 ∧ k = 1 <;> by_cases h23 : j = 2 ∧ k = 3 <;>
      by_cases h05 : j = 0 ∧ k = 5 <;> simp [h41, h23, h05] <;> norm_num

/-- **Active Bautin quintic witness**: `bautinQuinticField` has Hopf linearization
`J = [[0, -1], [1, 0]]` at `(0, 0)`, vanishing first Lyapunov coefficient
`firstLyapunovGH = 0`, and nonzero second Lyapunov coefficient `bautinSecondLyapunov = 1 ≠ 0`. -/
theorem bautinQuinticField_lyapunov_witness :
    let J := stdHopfMatrix 1
    IsHopfLinear J 1 ∧
      HasFDerivAt bautinQuinticField (prodMatrixCLM J) (0, 0) ∧
      firstLyapunovGH bautinQuinticField (0, 0) (1, 0) J 1 = 0 ∧
      bautinSecondLyapunov bautinQuinticField (0, 0) (1, 0) J 1 = 1 ∧
      bautinSecondLyapunov bautinQuinticField (0, 0) (1, 0) J 1 ≠ 0 := by
  intro J
  have hJ : IsHopfLinear J 1 := isHopfLinear_stdHopfMatrix one_pos
  have hfd : HasFDerivAt bautinQuinticField (prodMatrixCLM J) (0, 0) := by
    have hsum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, 0) := by
      refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2).fun_add
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2)).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun q ↦ by simp
    have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ 2)
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      refine (hsum.pow 2).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun q ↦ by simp
    have h1 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_neg).fun_add
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_mul hsq)
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_mul hsq)
    refine ((h1.prodMk h2).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)).congr_fderiv ?_
    · ext <;> simp [bautinQuinticField_def]
    · refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> simp [J]
  have hlow_jets : ∀ j k : ℕ, 2 ≤ j + k → j + k ≤ 4 →
      hopfJetFst bautinQuinticField (0, 0) (1, 0) J 1 j k = 0 ∧
      hopfJetSnd bautinQuinticField (0, 0) (1, 0) J 1 j k = 0 := by
    intro j k hlo hhi
    obtain ⟨h1, h2⟩ := bautinQuinticField_jets j k hlo
    dsimp only [J]
    rw [h1, h2]
    constructor <;> split_ifs <;> first | rfl | omega
  have hlyap1 : firstLyapunovGH bautinQuinticField (0, 0) (1, 0) J 1 = 0 := by
    rw [firstLyapunovGH_def]
    simp [(hlow_jets 3 0 (by omega) (by omega)).1, (hlow_jets 1 2 (by omega) (by omega)).1,
      (hlow_jets 2 1 (by omega) (by omega)).2, (hlow_jets 0 3 (by omega) (by omega)).2,
      (hlow_jets 1 1 (by omega) (by omega)).1, (hlow_jets 2 0 (by omega) (by omega)).1,
      (hlow_jets 0 2 (by omega) (by omega)).1, (hlow_jets 1 1 (by omega) (by omega)).2,
      (hlow_jets 2 0 (by omega) (by omega)).2, (hlow_jets 0 2 (by omega) (by omega)).2]
  have hlow_coeff : ∀ p r : ℕ, 2 ≤ p + r → p + r ≤ 4 →
      hopfComplexTaylorCoeff bautinQuinticField (0, 0) (1, 0) J 1 p r = 0 := by
    intro p r hlo hhi
    exact hopfComplexTaylorCoeff_eq_zero_of_jets_zero
      (bautinQuinticField_contDiff.of_le le_top).contDiffAt
      fun j k hjk ↦ hlow_jets j k (by omega) (by omega)
  have hlyap2 : bautinSecondLyapunov bautinQuinticField (0, 0) (1, 0) J 1 = 1 := by
    rw [bautinSecondLyapunov_quintic _ _ _ _ _ hlow_coeff]
    rw [hopfComplexTaylorCoeff_three_two (bautinQuinticField_contDiff.of_le le_top).contDiffAt]
    have j50 := bautinQuinticField_jets 5 0 (by omega)
    have j41 := bautinQuinticField_jets 4 1 (by omega)
    have j32 := bautinQuinticField_jets 3 2 (by omega)
    have j23 := bautinQuinticField_jets 2 3 (by omega)
    have j14 := bautinQuinticField_jets 1 4 (by omega)
    have j05 := bautinQuinticField_jets 0 5 (by omega)
    dsimp only [J]
    simp only [j50.1, j50.2, j41.1, j41.2, j32.1, j32.2, j23.1, j23.2, j14.1, j14.2,
      j05.1, j05.2]
    norm_num
  exact ⟨hJ, hfd, hlyap1, hlyap2, by linarith⟩

end Witnesses

end ODE

end
