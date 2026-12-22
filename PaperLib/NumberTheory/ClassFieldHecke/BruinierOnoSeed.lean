/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Modular

/-!
# Maass–Poincaré Seed, $\Gamma_0(N)$ Cosets, and Cusp Asymptotics

Textbook foundations (proved unconditionally under standard Lean axioms) for the elementary $s = 2$
Maass–Poincaré seed on $\mathbb{H}$, canonical bottom-row cosets of $\Gamma_\infty \backslash
\Gamma_0(N)$ for arbitrary level $N \in \mathbb{N}$, the associated Maass–Poincaré series
`poincareInf N`, its $\Gamma_0(N)$-invariance, level-$6$ Atkin–Lehner identities, and cusp
asymptotics as $\mathrm{Im}\,\tau \to \infty$.

## References

* K. Bringmann, A. Folsom, K. Ono, and L. Rolen, *Harmonic Maass Forms and Mock Modular Forms:
  Theory and Applications*, AMS Colloquium Publications 64 (2017), DOI `10.1090/coll/064`.
* J. H. Bruinier and K. Ono, *Algebraic formulas for the coefficients of half-integral weight
  harmonic weak Maass forms*, Adv. Math. 246 (2013), 198–219, DOI `10.1016/j.aim.2013.05.028`.
* H. Rademacher, *The Fourier Coefficients of the Modular Invariant $J(\tau)$*, Amer. J. Math.
  60 (1938), 501–512, DOI `10.2307/2371313`.
-/

open Complex Filter Finset Real Set Topology UpperHalfPlane TauCeti
open scoped BigOperators MatrixGroups Modular UpperHalfPlane

local notation "𝕢" => Function.Periodic.qParam

namespace PaperLib.NumberTheory.ClassFieldHecke

/-! ### 1. Elementary $s = 2$ Maass Seed Function -/

/-- Radial profile $\phi(u) = 2(\cosh u - \sinh u / u)$ for the $s = 2$ Maass–Poincaré seed. -/
public noncomputable def maassPhi (u : ℝ) : ℝ :=
  2 * (Real.cosh u - Real.sinh u / u)

public theorem maassPhi_def (u : ℝ) : maassPhi u = 2 * (Real.cosh u - Real.sinh u / u) := by rfl

/-- Elementary $s = 2$ Maass seed $\psi(x + iy) = 2(\cosh(2\pi y) - \frac{\sinh(2\pi y)}{2\pi y})
e^{-2\pi i x}$ on $\mathbb{H}$. -/
public noncomputable def poincareSeed (τ : ℍ) : ℂ :=
  (maassPhi (2 * Real.pi * τ.im) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (τ.re : ℂ))

public theorem poincareSeed_def (τ : ℍ) :
    poincareSeed τ =
      (maassPhi (2 * Real.pi * τ.im) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (τ.re : ℂ)) := by rfl

/-- First derivative of `maassPhi`. -/
public noncomputable def maassPhiDeriv (u : ℝ) : ℝ :=
  2 * (Real.sinh u - Real.cosh u / u + Real.sinh u / u ^ 2)

public theorem maassPhiDeriv_def (u : ℝ) :
    maassPhiDeriv u = 2 * (Real.sinh u - Real.cosh u / u + Real.sinh u / u ^ 2) := by rfl

public theorem hasDerivAt_maassPhi {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt maassPhi (maassPhiDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh t / t)
      ((Real.cosh u * u - Real.sinh u * 1) / u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (hasDerivAt_id u) hu
  have h2 := ((Real.hasDerivAt_cosh u).sub h1).const_mul (2 : ℝ)
  refine h2.congr_deriv ?_
  rw [maassPhiDeriv]
  field_simp [hu]
  ring

public theorem hasDerivAt_maassPhiDeriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt maassPhiDeriv ((1 + 2 / u ^ 2) * maassPhi u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh t / t)
      ((Real.sinh u * u - Real.cosh u * 1) / u ^ 2) u :=
    (Real.hasDerivAt_cosh u).div (hasDerivAt_id u) hu
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinh t / t ^ 2)
      ((Real.cosh u * u ^ 2 - Real.sinh u * (2 * u)) / (u ^ 2) ^ 2) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    exact (Real.hasDerivAt_sinh u).div hsq (pow_ne_zero 2 hu)
  have h3 := (((Real.hasDerivAt_sinh u).sub h1).add h2).const_mul (2 : ℝ)
  refine h3.congr_deriv ?_
  rw [maassPhi]
  field_simp [hu]
  ring

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t ↦ by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf_deriv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
  have h0 : f 0 ≤ f u := hmono Set.self_mem_Ici hu hu
  simp only [f, zero_mul, Real.sinh_zero, sub_self, sub_nonneg] at h0
  exact h0

public theorem maassPhi_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ maassPhi u := by
  rw [maassPhi_def]
  have h := sinh_le_mul_cosh hu.le
  have hdiv : Real.sinh u / u ≤ Real.cosh u := (div_le_iff₀ hu).mpr (by linarith)
  linarith

public theorem maassPhi_le {u : ℝ} (hu : 0 < u) :
    maassPhi u ≤ (2 / 3) * u ^ 2 * Real.cosh u := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 3 / 3) * Real.cosh t - (t * Real.cosh t - Real.sinh t)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (t * (t * Real.cosh t - Real.sinh t) + (t ^ 3 / 3) * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      have hp := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      refine hp.congr_deriv ?_; ring
    have h2 := h1.mul (Real.hasDerivAt_cosh t)
    have h3 := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    refine (h2.sub h3).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        have h1 : 0 ≤ t * Real.cosh t - Real.sinh t := sub_nonneg.mpr (sinh_le_mul_cosh ht0)
        have h2 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
        nlinarith [pow_nonneg ht0 3])
  have h0 : g 0 ≤ g u := hmono Set.self_mem_Ici hu.le hu.le
  simp only [g, zero_pow (by decide : 3 ≠ 0), zero_div, zero_mul, Real.sinh_zero, sub_self,
    sub_nonneg] at h0
  rw [maassPhi_def]
  have hdiv : Real.cosh u - Real.sinh u / u ≤ (u ^ 2 / 3) * Real.cosh u := by
    have hq := div_le_div_of_nonneg_right h0 hu.le
    have hl : (u * Real.cosh u - Real.sinh u) / u = Real.cosh u - Real.sinh u / u := by
      field_simp [hu.ne']
    have hr : (u ^ 3 / 3 * Real.cosh u) / u = (u ^ 2 / 3) * Real.cosh u := by
      field_simp [hu.ne']
    linarith
  linarith

public theorem abs_maassPhi_le {u : ℝ} (hu : 0 < u) :
    |maassPhi u| ≤ (2 / 3) * u ^ 2 * Real.cosh u := by
  rw [abs_of_nonneg (maassPhi_nonneg hu)]
  exact maassPhi_le hu

public theorem abs_maassPhiDeriv_le {u : ℝ} (hu : 0 < u) :
    |maassPhiDeriv u| ≤ (8 / 3) * u * Real.cosh u := by
  have hrew : maassPhiDeriv u = 2 * Real.sinh u - maassPhi u / u := by
    rw [maassPhiDeriv, maassPhi]; field_simp [hu.ne']; ring
  rw [hrew]
  have h1 : |2 * Real.sinh u| ≤ 2 * u * Real.cosh u := by
    rw [abs_of_nonneg (by linarith [Real.sinh_nonneg_iff.mpr hu.le])]
    linarith [sinh_le_mul_cosh hu.le]
  have h2 : |maassPhi u / u| ≤ (2 / 3) * u * Real.cosh u := by
    rw [abs_of_nonneg (div_nonneg (maassPhi_nonneg hu) hu.le)]
    rw [div_le_iff₀ hu]
    linarith [maassPhi_le hu]
  calc |2 * Real.sinh u - maassPhi u / u|
      ≤ |2 * Real.sinh u| + |maassPhi u / u| := abs_sub _ _
    _ ≤ 2 * u * Real.cosh u + (2 / 3) * u * Real.cosh u := add_le_add h1 h2
    _ = (8 / 3) * u * Real.cosh u := by ring

public theorem abs_maassPhiSecond_le {u : ℝ} (hu : 0 < u) :
    |(1 + 2 / u ^ 2) * maassPhi u| ≤ (2 / 3) * (u ^ 2 + 2) * Real.cosh u := by
  have hnn : 0 ≤ (1 + 2 / u ^ 2) * maassPhi u :=
    mul_nonneg (by positivity) (maassPhi_nonneg hu)
  rw [abs_of_nonneg hnn]
  have hle := mul_le_mul_of_nonneg_left (maassPhi_le hu) (by positivity : 0 ≤ 1 + 2 / u ^ 2)
  refine hle.trans_eq ?_
  field_simp [hu.ne']

public theorem poincareSeed_T_zpow_smul (m : ℤ) (τ : ℍ) :
    poincareSeed (ModularGroup.T ^ m • τ) = poincareSeed τ := by
  have hcoe : ((ModularGroup.T ^ m • τ : ℍ) : ℂ) = (m : ℂ) + (τ : ℂ) := by
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    simp
  have hre : (ModularGroup.T ^ m • τ).re = (m : ℝ) + τ.re := by
    change (((ModularGroup.T ^ m • τ : ℍ) : ℂ)).re = (m : ℝ) + ((τ : ℂ)).re
    rw [hcoe]; simp
  have him : (ModularGroup.T ^ m • τ).im = τ.im := by
    change (((ModularGroup.T ^ m • τ : ℍ) : ℂ)).im = ((τ : ℂ)).im
    rw [hcoe]; simp
  rw [poincareSeed_def, poincareSeed_def, hre, him]
  congr 1
  push_cast
  rw [mul_add, Complex.exp_add]
  have h1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
    have heq : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, one_mul]

public theorem poincareSeed_T_smul (τ : ℍ) :
    poincareSeed (ModularGroup.T • τ) = poincareSeed τ := by
  simpa using poincareSeed_T_zpow_smul 1 τ

public theorem tendsto_poincareSeed_sub_principal_atImInfty :
    Tendsto
      (fun τ : ℍ ↦ poincareSeed τ -
        (1 - 1 / (2 * (Real.pi : ℂ) * (τ.im : ℂ))) * (𝕢 (1 : ℝ) (τ : ℂ))⁻¹)
      atImInfty (𝓝 0) := by
  have hdiff : ∀ τ : ℍ,
      poincareSeed τ - (1 - 1 / (2 * (Real.pi : ℂ) * (τ.im : ℂ))) * (𝕢 (1 : ℝ) (τ : ℂ))⁻¹ =
        ((1 + 1 / (2 * Real.pi * τ.im)) * Real.exp (-2 * Real.pi * τ.im) : ℝ) *
          Complex.exp (-2 * Real.pi * Complex.I * (τ.re : ℂ)) := by
    intro τ
    have hqinv : (𝕢 (1 : ℝ) (τ : ℂ))⁻¹ =
        (Real.exp (2 * Real.pi * τ.im) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (τ.re : ℂ)) := by
      rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_neg,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I :=
        (Complex.re_add_im (τ : ℂ)).symm
      rw [hτ]
      push_cast
      linear_combination -(2 * (Real.pi : ℂ) * (τ.im : ℂ)) * Complex.I_sq
    rw [poincareSeed_def, hqinv, ← mul_assoc, ← sub_mul]
    congr 1
    have hyR : (0 : ℝ) < 2 * Real.pi * τ.im := by positivity [Real.pi_pos, τ.im_pos]
    have hreal : maassPhi (2 * Real.pi * τ.im) -
        (1 - 1 / (2 * Real.pi * τ.im)) * Real.exp (2 * Real.pi * τ.im) =
        (1 + 1 / (2 * Real.pi * τ.im)) * Real.exp (-2 * Real.pi * τ.im) := by
      rw [maassPhi_def, Real.cosh_eq, Real.sinh_eq]
      field_simp [hyR.ne']
      ring
    exact_mod_cast hreal
  simp_rw [hdiff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ τ : ℍ in atImInfty,
      ‖(((1 + 1 / (2 * Real.pi * τ.im)) * Real.exp (-2 * Real.pi * τ.im) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (τ.re : ℂ))‖ ≤
        2 * Real.exp (-2 * Real.pi * τ.im) := by
    filter_upwards [(UpperHalfPlane.atImInfty_mem {z : ℍ | 1 / (2 * Real.pi) ≤ z.im}).mpr
      ⟨1 / (2 * Real.pi), fun _ h ↦ h⟩] with τ hτ
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi * τ.im := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := mul_le_mul_of_nonneg_left hτ hpos.le
      rwa [mul_one_div_cancel hpos.ne'] at hmul
    have hinv : 1 / (2 * Real.pi * τ.im) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact h2pi
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [τ.im_pos, Real.pi_pos]),
      show -2 * (Real.pi : ℂ) * Complex.I * (τ.re : ℂ) =
        ((-2 * Real.pi * τ.re : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith [Real.exp_pos (-2 * Real.pi * τ.im)]
  have hlim : Tendsto (fun τ : ℍ ↦ 2 * Real.exp (-2 * Real.pi * τ.im)) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ 2 * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun y : ℝ ↦ -2 * Real.pi * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    exact h1.comp tendsto_comap
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-! ### 2. $\Gamma_0(N)$ Coset Representatives and Lattice Bounds -/

private lemma mem_gamma0_iff_dvd (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 :=
  (CongruenceSubgroup.Gamma0_mem (N := N) (A := γ)).trans
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N)

/-- Canonical bottom-row predicate for right cosets $\Gamma_\infty \backslash \Gamma_0(N)$. -/
public def IsGamma0BottomRow (N : ℕ) (c : ℕ) (d : ℤ) : Prop :=
  (c = 0 ∧ d = 1) ∨ (0 < c ∧ N ∣ c ∧ Int.gcd (c : ℤ) d = 1)

public theorem isGamma0BottomRow_iff (N : ℕ) (c : ℕ) (d : ℤ) :
    IsGamma0BottomRow N c d ↔
      (c = 0 ∧ d = 1) ∨ (0 < c ∧ N ∣ c ∧ Int.gcd (c : ℤ) d = 1) := Iff.rfl

/-- Canonical bottom-row coset representative for $\Gamma_\infty \backslash \Gamma_0(N)$. -/
@[ext]
public structure Gamma0Coset (N : ℕ) where
  /-- Lower-left matrix entry $c \in \mathbb{N}$. -/
  c : ℕ
  /-- Lower-right matrix entry $d \in \mathbb{Z}$. -/
  d : ℤ
  /-- Canonical bottom-row normalization and level-$N$ divisibility. -/
  cond : IsGamma0BottomRow N c d

private lemma isGamma0BottomRow_witness {N : ℕ} (hN : 0 < N) :
    IsGamma0BottomRow N 0 1 ∧ IsGamma0BottomRow N N 1 ∧ ¬ IsGamma0BottomRow 6 3 1 :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hN, dvd_rfl, by simp⟩, by
    rintro (⟨h0, _⟩ | ⟨_, ⟨k, hk⟩, _⟩) <;> omega⟩

private def gamma0Coset_witness {N : ℕ} (hN : 0 < N) : Gamma0Coset N :=
  ⟨N, 1, (isGamma0BottomRow_witness hN).2.1⟩

/-- Canonical $\Gamma_0(N)$ matrix representative with bottom row `(p.c, p.d)`. -/
public def gamma0CosetRep {N : ℕ} (p : Gamma0Coset N) : SL(2, ℤ) :=
  if h0 : p.c = 0 then
    1
  else
    ⟨!![Int.gcdB (p.c : ℤ) p.d, -Int.gcdA (p.c : ℤ) p.d; (p.c : ℤ), p.d], by
      have hgcd : Int.gcd (p.c : ℤ) p.d = 1 := by
        rcases p.cond with ⟨hc0, _⟩ | ⟨_, _, hg⟩
        · exact absurd hc0 h0
        · exact hg
      have hbez := Int.gcd_eq_gcd_ab (p.c : ℤ) p.d
      rw [hgcd, Nat.cast_one] at hbez
      simp only [Matrix.det_fin_two_of]
      linarith⟩

@[simp]
public theorem gamma0CosetRep_bot_left {N : ℕ} (p : Gamma0Coset N) :
    (gamma0CosetRep p) 1 0 = (p.c : ℤ) := by
  by_cases h0 : p.c = 0 <;> simp [gamma0CosetRep, h0]

@[simp]
public theorem gamma0CosetRep_bot_right {N : ℕ} (p : Gamma0Coset N) :
    (gamma0CosetRep p) 1 1 = p.d := by
  by_cases h0 : p.c = 0
  · rcases p.cond with ⟨_, hd1⟩ | ⟨hcpos, _, _⟩
    · simp [gamma0CosetRep, h0, hd1]
    · omega
  · simp [gamma0CosetRep, h0]

public theorem gamma0CosetRep_mem_gamma0 {N : ℕ} (p : Gamma0Coset N) :
    gamma0CosetRep p ∈ CongruenceSubgroup.Gamma0 N := by
  rw [mem_gamma0_iff_dvd, gamma0CosetRep_bot_left]
  rcases p.cond with ⟨hc0, _⟩ | ⟨_, hN, _⟩
  · simp [hc0]
  · exact Int.ofNat_dvd.mpr hN

private lemma SL2_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact γ.prop

private lemma SL2_gcd_bot_row (γ : SL(2, ℤ)) : Int.gcd (γ 1 0) (γ 1 1) = 1 := by
  have hdet := SL2_det_eq_one γ
  have hdvd : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ 1 := by
    have h1 : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left (γ 1 0) (γ 1 1)
    have h2 : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ γ 1 1 := Int.gcd_dvd_right (γ 1 0) (γ 1 1)
    have hsub : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 :=
      dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    rwa [hdet] at hsub
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)

private lemma SL_neg_smul_eq (g : SL(2, ℤ)) (τ : ℍ) : (-g) • τ = g • τ := by
  simp

public theorem poincareSeed_eq_of_bot_row_eq {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : γ₁ 1 0 = γ₂ 1 0) (h11 : γ₁ 1 1 = γ₂ 1 1) (τ : ℍ) :
    poincareSeed (γ₁ • τ) = poincareSeed (γ₂ • τ) := by
  set h : SL(2, ℤ) := γ₁ * γ₂⁻¹
  have hh10 : h 1 0 = 0 := by
    have hmul : h 1 0 = γ₁ 1 0 * (γ₂⁻¹) 0 0 + γ₁ 1 1 * (γ₂⁻¹) 1 0 := by
      simp only [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hi00 : (γ₂⁻¹) 0 0 = γ₂ 1 1 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ₂]; simp
    have hi10 : (γ₂⁻¹) 1 0 = -γ₂ 1 0 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ₂]; simp
    rw [hmul, hi00, hi10, h10, h11]; ring
  have hdet := SL2_det_eq_one h
  rw [hh10, mul_zero, sub_zero] at hdet
  have hsign : (h 0 0 = 1 ∧ h 1 1 = 1) ∨ (h 0 0 = -1 ∧ h 1 1 = -1) :=
    Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  have hγ1 : γ₁ = h * γ₂ := by simp [h]
  rw [hγ1, mul_smul]
  rcases hsign with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hT : h = ModularGroup.T ^ (h 0 1) := by
      ext i j; rw [ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [ha, hd, hh10]
    rw [hT, poincareSeed_T_zpow_smul]
  · have hT : h = -(ModularGroup.T ^ (-h 0 1)) := by
      ext i j; rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [ha, hd, hh10]
    rw [hT, SL_neg_smul_eq, poincareSeed_T_zpow_smul]

public theorem poincareSeed_eq_of_bot_row_neg {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : γ₁ 1 0 = -γ₂ 1 0) (h11 : γ₁ 1 1 = -γ₂ 1 1) (τ : ℍ) :
    poincareSeed (γ₁ • τ) = poincareSeed (γ₂ • τ) := by
  have h := poincareSeed_eq_of_bot_row_eq (γ₁ := γ₁) (γ₂ := -γ₂)
    (by change γ₁ 1 0 = -γ₂ 1 0; exact h10)
    (by change γ₁ 1 1 = -γ₂ 1 1; exact h11) τ
  rwa [SL_neg_smul_eq] at h

private def gamma0CosetOf {N : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    Gamma0Coset N :=
  if hc0 : γ 1 0 = 0 then
    ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  else if hcpos : 0 < γ 1 0 then
    ⟨(γ 1 0).toNat, γ 1 1, Or.inr ⟨by omega, by
      have hN : (N : ℤ) ∣ γ 1 0 := (mem_gamma0_iff_dvd N γ).mp hγ
      exact Int.ofNat_dvd.mp (by rwa [Int.toNat_of_nonneg (le_of_lt hcpos)]), by
      rw [Int.toNat_of_nonneg (le_of_lt hcpos)]
      exact SL2_gcd_bot_row γ⟩⟩
  else
    ⟨(-γ 1 0).toNat, -γ 1 1, Or.inr ⟨by omega, by
      have hN : (N : ℤ) ∣ -γ 1 0 := dvd_neg.mpr ((mem_gamma0_iff_dvd N γ).mp hγ)
      exact Int.ofNat_dvd.mp (by rwa [Int.toNat_of_nonneg (by omega)]), by
      rw [Int.toNat_of_nonneg (by omega), Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]
      exact SL2_gcd_bot_row γ⟩⟩

private lemma gamma0CosetRep_gamma0CosetOf_bot_row {N : ℕ} {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma0 N) :
    let r := gamma0CosetRep (gamma0CosetOf g hg)
    (r 1 0 = g 1 0 ∧ r 1 1 = g 1 1) ∨ (r 1 0 = -g 1 0 ∧ r 1 1 = -g 1 1) := by
  intro r
  by_cases hc0 : g 1 0 = 0
  · have hdet := SL2_det_eq_one g
    rw [hc0, mul_zero, sub_zero] at hdet
    have hr1 : r = 1 := by simp [r, gamma0CosetOf, hc0, gamma0CosetRep]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact Or.inl ⟨by simp [hr1, hc0], by simp [hr1, hd]⟩
    · exact Or.inr ⟨by simp [hr1, hc0], by simp [hr1, hd]⟩
  · by_cases hcpos : 0 < g 1 0
    · refine Or.inl ⟨?_, ?_⟩
      · rw [show r 1 0 = ((gamma0CosetOf g hg).c : ℤ) from gamma0CosetRep_bot_left _]
        simp [gamma0CosetOf, hc0, hcpos, Int.toNat_of_nonneg hcpos.le]
      · rw [show r 1 1 = (gamma0CosetOf g hg).d from gamma0CosetRep_bot_right _]
        simp [gamma0CosetOf, hc0, hcpos]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [show r 1 0 = ((gamma0CosetOf g hg).c : ℤ) from gamma0CosetRep_bot_left _]
        simp [gamma0CosetOf, hc0, hcpos, Int.toNat_of_nonneg (by omega : 0 ≤ -g 1 0)]
      · rw [show r 1 1 = (gamma0CosetOf g hg).d from gamma0CosetRep_bot_right _]
        simp [gamma0CosetOf, hc0, hcpos]

private lemma poincareSeed_gamma0CosetOf {N : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (τ : ℍ) :
    poincareSeed (gamma0CosetRep (gamma0CosetOf γ hγ) • τ) = poincareSeed (γ • τ) := by
  rcases gamma0CosetRep_gamma0CosetOf_bot_row hγ with ⟨h10, h11⟩ | ⟨h10, h11⟩
  · exact poincareSeed_eq_of_bot_row_eq h10 h11 τ
  · exact poincareSeed_eq_of_bot_row_neg h10 h11 τ

private lemma gamma0CosetOf_eq_of_bot_row_eq {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma0 N) (hγ₂ : γ₂ ∈ CongruenceSubgroup.Gamma0 N)
    (h10 : γ₁ 1 0 = γ₂ 1 0) (h11 : γ₁ 1 1 = γ₂ 1 1) :
    gamma0CosetOf γ₁ hγ₁ = gamma0CosetOf γ₂ hγ₂ := by
  by_cases hc0 : γ₂ 1 0 = 0
  · have hc0' : γ₁ 1 0 = 0 := by omega
    simp only [gamma0CosetOf, hc0, hc0', ↓reduceDIte]
  · by_cases hcpos : 0 < γ₂ 1 0
    · have h1 : γ₁ 1 0 ≠ 0 := by omega
      have h2 : 0 < γ₁ 1 0 := by omega
      simp only [gamma0CosetOf, hc0, hcpos, h1, h2, ↓reduceDIte]
      exact Gamma0Coset.ext (by simp [h10]) h11
    · have h1 : γ₁ 1 0 ≠ 0 := by omega
      have h2 : ¬(0 < γ₁ 1 0) := by omega
      simp only [gamma0CosetOf, hc0, hcpos, h1, h2, ↓reduceDIte]
      exact Gamma0Coset.ext (by simp [h10]) (by simp [h11])

private lemma gamma0CosetOf_eq_of_bot_row_neg {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : γ₁ ∈ CongruenceSubgroup.Gamma0 N) (hγ₂ : γ₂ ∈ CongruenceSubgroup.Gamma0 N)
    (h10 : γ₁ 1 0 = -γ₂ 1 0) (h11 : γ₁ 1 1 = -γ₂ 1 1) :
    gamma0CosetOf γ₁ hγ₁ = gamma0CosetOf γ₂ hγ₂ := by
  by_cases hc0 : γ₂ 1 0 = 0
  · have hc0' : γ₁ 1 0 = 0 := by omega
    simp only [gamma0CosetOf, hc0, hc0', ↓reduceDIte]
  · by_cases hcpos : 0 < γ₂ 1 0
    · have h1 : γ₁ 1 0 ≠ 0 := by omega
      have h2 : ¬(0 < γ₁ 1 0) := by omega
      simp only [gamma0CosetOf, hc0, hcpos, h1, h2, ↓reduceDIte]
      exact Gamma0Coset.ext (by simp [h10]) (by simp [h11])
    · have h1 : γ₁ 1 0 ≠ 0 := by omega
      have h2 : 0 < γ₁ 1 0 := by omega
      simp only [gamma0CosetOf, hc0, hcpos, h1, h2, ↓reduceDIte]
      exact Gamma0Coset.ext (by simp [h10]) (by simp [h11])

private lemma gamma0CosetOf_rep {N : ℕ} (p : Gamma0Coset N) :
    gamma0CosetOf (gamma0CosetRep p) (gamma0CosetRep_mem_gamma0 p) = p := by
  have h10 : (gamma0CosetRep p) 1 0 = (p.c : ℤ) := gamma0CosetRep_bot_left p
  have h11 : (gamma0CosetRep p) 1 1 = p.d := gamma0CosetRep_bot_right p
  rcases p.cond with ⟨hc0, hd1⟩ | ⟨hcpos, _, _⟩
  · have h0 : (gamma0CosetRep p) 1 0 = 0 := by simp [h10, hc0]
    simp only [gamma0CosetOf, h0, ↓reduceDIte]
    exact Gamma0Coset.ext hc0.symm hd1.symm
  · have hne : (gamma0CosetRep p) 1 0 ≠ 0 := by rw [h10]; omega
    have hpos : 0 < (gamma0CosetRep p) 1 0 := by rw [h10]; omega
    simp only [gamma0CosetOf, hne, hpos, ↓reduceDIte]
    exact Gamma0Coset.ext (by simp [h10]) h11

private lemma gamma0CosetMul_cancel {N : ℕ} (p : Gamma0Coset N) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    gamma0CosetOf (gamma0CosetRep (gamma0CosetOf (gamma0CosetRep p * γ)
        ((CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 p) hγ)) * γ⁻¹)
      ((CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 _)
        ((CongruenceSubgroup.Gamma0 N).inv_mem hγ)) = p := by
  set g := gamma0CosetRep p * γ
  have hg := (CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 p) hγ
  set r := gamma0CosetRep (gamma0CosetOf g hg)
  have hmul_entry : ∀ (A B : SL(2, ℤ)) (j : Fin 2),
      (A * B) 1 j = A 1 0 * B 0 j + A 1 1 * B 1 j := fun A B j ↦ by
    change (A.val * B.val) 1 j = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmul_bot :
      ((r * γ⁻¹) 1 0 = (g * γ⁻¹) 1 0 ∧ (r * γ⁻¹) 1 1 = (g * γ⁻¹) 1 1) ∨
      ((r * γ⁻¹) 1 0 = -(g * γ⁻¹) 1 0 ∧ (r * γ⁻¹) 1 1 = -(g * γ⁻¹) 1 1) := by
    rcases gamma0CosetRep_gamma0CosetOf_bot_row hg with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · exact Or.inl ⟨by rw [hmul_entry, hmul_entry, show r 1 0 = g 1 0 from h10,
          show r 1 1 = g 1 1 from h11],
        by rw [hmul_entry, hmul_entry, show r 1 0 = g 1 0 from h10,
          show r 1 1 = g 1 1 from h11]⟩
    · exact Or.inr ⟨by rw [hmul_entry, hmul_entry, show r 1 0 = -g 1 0 from h10,
          show r 1 1 = -g 1 1 from h11]; ring,
        by rw [hmul_entry, hmul_entry, show r 1 0 = -g 1 0 from h10,
          show r 1 1 = -g 1 1 from h11]; ring⟩
  have hg_inv : g * γ⁻¹ = gamma0CosetRep p := by simp [g]
  rcases hmul_bot with ⟨h10, h11⟩ | ⟨h10, h11⟩
  · rw [hg_inv] at h10 h11
    exact (gamma0CosetOf_eq_of_bot_row_eq _ (gamma0CosetRep_mem_gamma0 p) h10 h11).trans
      (gamma0CosetOf_rep p)
  · rw [hg_inv] at h10 h11
    exact (gamma0CosetOf_eq_of_bot_row_neg _ (gamma0CosetRep_mem_gamma0 p) h10 h11).trans
      (gamma0CosetOf_rep p)

private def gamma0CosetMulEquiv {N : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    Gamma0Coset N ≃ Gamma0Coset N where
  toFun p := gamma0CosetOf (gamma0CosetRep p * γ)
    ((CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 p) hγ)
  invFun p := gamma0CosetOf (gamma0CosetRep p * γ⁻¹)
    ((CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 p)
      ((CongruenceSubgroup.Gamma0 N).inv_mem hγ))
  left_inv p := gamma0CosetMul_cancel p γ hγ
  right_inv p := by
    simpa [inv_inv] using gamma0CosetMul_cancel p γ⁻¹ ((CongruenceSubgroup.Gamma0 N).inv_mem hγ)

/-! #### Lattice Summability and Uniform Bounds -/

public theorem normSq_linear_ge {x y M y₀ : ℝ} (hx : |x| ≤ M) (hy : y₀ ≤ y) (hy₀ : 0 < y₀)
    (c d : ℝ) :
    (y₀ ^ 2 / (2 * (y₀ ^ 2 + 2 * M ^ 2 + 2))) * (c ^ 2 + d ^ 2) ≤
      (c * x + d) ^ 2 + c ^ 2 * y ^ 2 := by
  have hden : 0 < y₀ ^ 2 + 2 * M ^ 2 + 2 := by positivity
  set t : ℝ := y₀ ^ 2 / (y₀ ^ 2 + 2 * M ^ 2 + 2)
  have ht_pos : 0 < t := by positivity
  have h1mt_pos : 0 < 1 - t := by
    have : t < 1 := (div_lt_one hden).mpr (by nlinarith [sq_nonneg M])
    linarith
  have hyoung : t * d ^ 2 - (t / (1 - t)) * c ^ 2 * x ^ 2 ≤ (c * x + d) ^ 2 := by
    have hsq : 0 ≤ (1 - t) * (d + c * x / (1 - t)) ^ 2 := by positivity
    have hid : (c * x + d) ^ 2 - (t * d ^ 2 - (t / (1 - t)) * c ^ 2 * x ^ 2) =
        (1 - t) * (d + c * x / (1 - t)) ^ 2 := by
      field_simp [h1mt_pos.ne']
      ring
    linarith
  have hx2 : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx]
  have hratio : (t / (1 - t)) * M ^ 2 ≤ y₀ ^ 2 / 2 := by
    have h1mt : 1 - t = (2 * M ^ 2 + 2) / (y₀ ^ 2 + 2 * M ^ 2 + 2) := by
      simp only [t]; field_simp [hden.ne']; ring
    rw [h1mt]
    have hdiv : t / ((2 * M ^ 2 + 2) / (y₀ ^ 2 + 2 * M ^ 2 + 2)) = y₀ ^ 2 / (2 * M ^ 2 + 2) := by
      simp only [t]; field_simp [hden.ne', (by positivity : (0 : ℝ) < 2 * M ^ 2 + 2).ne']
    rw [hdiv]
    have hpos2 : (0 : ℝ) < 2 * M ^ 2 + 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos2 two_pos]
    nlinarith [sq_nonneg y₀]
  have hy2 : y₀ ^ 2 ≤ y ^ 2 := by nlinarith
  have hcoeff1 : y₀ ^ 2 / (2 * (y₀ ^ 2 + 2 * M ^ 2 + 2)) ≤ t := by
    simp only [t]; rw [div_le_div_iff₀ (by positivity) hden]; nlinarith [sq_nonneg y₀]
  have hcoeff2 : y₀ ^ 2 / (2 * (y₀ ^ 2 + 2 * M ^ 2 + 2)) ≤ y₀ ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg y₀, sq_nonneg M]
  have hcx : (t / (1 - t)) * c ^ 2 * x ^ 2 ≤ (y₀ ^ 2 / 2) * c ^ 2 := by
    calc (t / (1 - t)) * c ^ 2 * x ^ 2
        = c ^ 2 * ((t / (1 - t)) * x ^ 2) := by ring
      _ ≤ c ^ 2 * ((t / (1 - t)) * M ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (by positivity)) (sq_nonneg c)
      _ ≤ c ^ 2 * (y₀ ^ 2 / 2) := mul_le_mul_of_nonneg_left hratio (sq_nonneg c)
      _ = (y₀ ^ 2 / 2) * c ^ 2 := by ring
  nlinarith [sq_nonneg c, sq_nonneg d]

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n ↦ (n : ℤ)) (fun n ↦ -((n + 1 : ℕ) : ℤ))
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr ((-k - 1).toNat)
  left_inv s := by
    rcases s with n | n
    · simp
    · simp only [Sum.elim_inr, show ¬(0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) by omega, ↓reduceIte]
      congr 1; omega
  right_inv k := by
    by_cases h : 0 ≤ k
    · simp [h, Int.toNat_of_nonneg h]
    · simp only [h, ↓reduceIte, Sum.elim_inr]; omega

private lemma summable_inv_sq_add_sq_sq_pos :
    Summable fun p : {p : ℕ × ℤ // 0 < p.1} ↦
      (((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2)⁻¹ := by
  have hs1 : Summable fun c : ℕ ↦ ((c : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.mpr one_lt_two
  have hnat : Summable fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        Nat.succ_injective).mul_left (4 : ℝ))
    have h1 : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (1 + (n : ℝ) ^ 2) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    change ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h1 h2]
    linarith
  have hs2 : Summable fun d : ℤ ↦ ((1 : ℝ) + (d : ℝ) ^ 2)⁻¹ := by
    rw [← natSumNatEquivInt.summable_iff]
    refine Summable.sum _ ?_ ?_
    · exact hnat.congr fun n ↦ rfl
    · refine (hnat.comp_injective Nat.succ_injective).congr fun n ↦ ?_
      simp only [Function.comp_apply, natSumNatEquivInt, Equiv.coe_fn_mk, Sum.elim_inr,
        Int.cast_neg, Int.cast_natCast]
      push_cast; ring
  have hprod : Summable fun p : ℕ × ℤ ↦ ((p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹ :=
    hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    (hprod.comp_injective Subtype.val_injective)
  have hc1 : (1 : ℝ) ≤ (p.val.1 : ℝ) := by exact_mod_cast p.property
  have hc2 : (1 : ℝ) ≤ (p.val.1 : ℝ) ^ 2 := by nlinarith
  have hle : (p.val.1 : ℝ) ^ 2 * (1 + (p.val.2 : ℝ) ^ 2) ≤
      ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (p.val.1 : ℝ), sq_nonneg (p.val.2 : ℝ)]
  change (((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2)⁻¹ ≤
    ((p.val.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.val.2 : ℝ) ^ 2)⁻¹
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hle

public theorem summable_gamma0Coset_inv_sq_add_sq_sq (N : ℕ) :
    Summable fun p : {p : Gamma0Coset N // 0 < p.c} ↦
      (((p.val.c : ℝ) ^ 2 + (p.val.d : ℝ) ^ 2) ^ 2)⁻¹ := by
  let f : {p : Gamma0Coset N // 0 < p.c} → {p : ℕ × ℤ // 0 < p.1} :=
    fun p ↦ ⟨(p.val.c, p.val.d), p.property⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have hc : a.val.c = b.val.c := congrArg (fun z : {p : ℕ × ℤ // 0 < p.1} ↦ z.val.1) h
    have hd : a.val.d = b.val.d := congrArg (fun z : {p : ℕ × ℤ // 0 < p.1} ↦ z.val.2) h
    exact Subtype.ext (Gamma0Coset.ext hc hd)
  exact (summable_inv_sq_add_sq_sq_pos.comp_injective hf).congr fun _ ↦ rfl

private lemma hasSum_telescoping_inv_mul_succ (M : ℕ) (hM : 1 ≤ M) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + M : ℕ) : ℝ) - 1 / ((j + M + 1 : ℕ) : ℝ))
      (1 / (M : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by
    have h1 : (0 : ℝ) < ((j + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + M)
    have h2 : ((j + M : ℕ) : ℝ) ≤ ((j + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2))]
  have hsum : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, ((1 : ℝ) / ((j + M : ℕ) : ℝ) - 1 / ((j + M + 1 : ℕ) : ℝ))) =
        1 / (M : ℝ) - 1 / ((N + M : ℕ) : ℝ) := by
    intro N
    have h := Finset.sum_range_sub' (fun j : ℕ ↦ (1 : ℝ) / ((j + M : ℕ) : ℝ)) N
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + M : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)
    exact tendsto_const_nhds.div_atTop h1
  simpa using tendsto_const_nhds.sub hlim

private lemma tsum_nat_inv_sq_add_sq_le {A : ℝ} (hA : 1 ≤ A) :
    (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹) ≤ 9 / A ^ 3 := by
  have hA0 : 0 < A := by linarith
  have hs : Summable fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective)
    have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg A]
    exact inv_anti₀ h1 hle
  set M : ℕ := Nat.floor A
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hA)
  have hM_le : (M : ℝ) ≤ A := Nat.floor_le hA0.le
  have hA_lt : A < (M : ℝ) + 1 := Nat.lt_floor_add_one A
  have hA_lt2M : A < 2 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  rw [← hs.sum_add_tsum_nat_add M]
  have hfin : (∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹) ≤ 1 / A ^ 3 := by
    calc (∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹)
        ≤ ∑ _m ∈ Finset.range M, (A ^ 4)⁻¹ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hle : A ^ 4 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2 := by
            nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg A]
          exact inv_anti₀ (by positivity) hle
      _ = (M : ℝ) / A ^ 4 := by simp [div_eq_mul_inv]
      _ ≤ A / A ^ 4 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ = 1 / A ^ 3 := by field_simp [hA0.ne']
  have htail : (∑' j : ℕ, ((((j + M + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹) ≤ 8 / A ^ 3 := by
    have htel := (hasSum_telescoping_inv_mul_succ M hM1).mul_left ((1 : ℝ) / (M : ℝ) ^ 2)
    have hle_sum := Summable.tsum_le_tsum
      (f := fun j : ℕ ↦ ((((j + M + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹)
      (g := fun j : ℕ ↦ (1 / (M : ℝ) ^ 2) * (1 / ((j + M : ℕ) : ℝ) - 1 / ((j + M + 1 : ℕ) : ℝ)))
      (fun j ↦ ?_) ((summable_nat_add_iff M).mpr hs) htel.summable
    · rw [htel.tsum_eq] at hle_sum
      refine hle_sum.trans ?_
      have hM3 : 1 / (M : ℝ) ^ 2 * (1 / (M : ℝ)) = 1 / (M : ℝ) ^ 3 := by ring
      rw [hM3, div_le_div_iff₀ (by positivity) (by positivity)]
      have hA3 : A ^ 3 ≤ (2 * (M : ℝ)) ^ 3 := pow_le_pow_left₀ hA0.le hA_lt2M.le 3
      linarith [show (2 * (M : ℝ)) ^ 3 = 8 * (M : ℝ) ^ 3 by ring]
    · have h1 : (0 : ℝ) < ((j + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + M)
      have h2 : (0 : ℝ) < ((j + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + M + 1)
      have hsub : (1 : ℝ) / ((j + M : ℕ) : ℝ) - 1 / ((j + M + 1 : ℕ) : ℝ) =
          1 / (((j + M : ℕ) : ℝ) * ((j + M + 1 : ℕ) : ℝ)) := by
        field_simp [h1.ne', h2.ne']; push_cast; ring
      rw [hsub]
      have hprod : (M : ℝ) ^ 2 * (((j + M : ℕ) : ℝ) * ((j + M + 1 : ℕ) : ℝ)) ≤
          (((j + M + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2 := by
        have hm_le : (M : ℝ) ≤ ((j + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ j + M + 1)
        have hjm_le : ((j + M : ℕ) : ℝ) ≤ ((j + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        have hp1 : (M : ℝ) ^ 2 ≤ ((j + M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hp2 : ((j + M : ℕ) : ℝ) * ((j + M + 1 : ℕ) : ℝ) ≤ ((j + M + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith
        have hp3 : ((j + M + 1 : ℕ) : ℝ) ^ 2 * ((j + M + 1 : ℕ) : ℝ) ^ 2 ≤
            (((j + M + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2 := by nlinarith [sq_nonneg A]
        nlinarith [mul_nonneg (sq_nonneg (M : ℝ)) (mul_nonneg h1.le h2.le)]
      rw [one_div_mul_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hprod
  have hsum_add : (∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹) +
      (∑' j : ℕ, ((((j + M + 1 : ℕ) : ℝ) ^ 2 + A ^ 2) ^ 2)⁻¹) ≤ 1 / A ^ 3 + 8 / A ^ 3 :=
    add_le_add hfin htail
  have hring : (1 : ℝ) / A ^ 3 + 8 / A ^ 3 = 9 / A ^ 3 := by ring
  exact hsum_add.trans_eq hring

private lemma tsum_int_inv_normSq_sq_le {c : ℕ} (hc : 1 ≤ c) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (∑' d : ℤ, y ^ 2 / (((c : ℝ) * x + (d : ℝ)) ^ 2 + (c : ℝ) ^ 2 * y ^ 2) ^ 2) ≤
      20 / ((c : ℝ) ^ 3 * y) := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hy0 : 0 < y := by linarith
  have hA : (1 : ℝ) ≤ (c : ℝ) * y := by nlinarith
  set m₀ : ℤ := Int.floor (-(c : ℝ) * x)
  set θ : ℝ := (c : ℝ) * x + (m₀ : ℝ)
  have hθ_le : θ ≤ 0 := by
    have := Int.floor_le (-(c : ℝ) * x)
    linarith
  have hθ_gt : -1 < θ := by
    have := Int.lt_floor_add_one (-(c : ℝ) * x)
    linarith
  let f : ℤ → ℝ := fun k ↦ y ^ 2 / (((k : ℝ) + θ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2
  have hshift :
      (∑' d : ℤ, y ^ 2 / (((c : ℝ) * x + (d : ℝ)) ^ 2 + (c : ℝ) ^ 2 * y ^ 2) ^ 2) =
        ∑' k : ℤ, f k := by
    rw [← Equiv.tsum_eq (Equiv.addRight m₀)]
    refine tsum_congr fun k ↦ ?_
    change y ^ 2 / (((c : ℝ) * x + ((k + m₀ : ℤ) : ℝ)) ^ 2 + (c : ℝ) ^ 2 * y ^ 2) ^ 2 = f k
    simp only [Int.cast_add, f, θ]
    congr 2; ring
  rw [hshift]
  have hf_le_nat : ∀ n : ℕ,
      f (n + 2 : ℕ) ≤ y ^ 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2)⁻¹ := by
    intro n
    simp only [f, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg y)
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + θ := by push_cast; linarith
    have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((n + 2 : ℕ) : ℝ) + θ) ^ 2 := by nlinarith
    have hsum_le : ((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2 ≤
        (((n + 2 : ℕ) : ℝ) + θ) ^ 2 + ((c : ℝ) * y) ^ 2 := by linarith
    exact pow_le_pow_left₀ (by positivity) hsum_le 2
  have hf_le_neg : ∀ n : ℕ,
      f (-(n + 1 : ℕ) : ℤ) ≤ y ^ 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2)⁻¹ := by
    intro n
    simp only [f, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (sq_nonneg y)
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ -(((-(n + 1 : ℕ) : ℤ) : ℝ) + θ) := by push_cast; linarith
    have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((-(n + 1 : ℕ) : ℤ) : ℝ) + θ) ^ 2 := by nlinarith
    have hsum_le : ((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2 ≤
        (((-(n + 1 : ℕ) : ℤ) : ℝ) + θ) ^ 2 + ((c : ℝ) * y) ^ 2 := by linarith
    exact pow_le_pow_left₀ (by positivity) hsum_le 2
  have hs_ref : Summable fun n : ℕ ↦
      y ^ 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2)⁻¹ := by
    refine Summable.mul_left (y ^ 2) ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective)
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((c : ℝ) * y)])
  have hs_pos2 : Summable fun n : ℕ ↦ f (n + 2 : ℕ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hf_le_nat hs_ref
  have hs_pos : Summable fun n : ℕ ↦ f (n : ℕ) :=
    (summable_nat_add_iff 2).mp (by simpa [Nat.cast_add] using hs_pos2)
  have hs_neg : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ) : ℤ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hf_le_neg hs_ref
  have hsplit : (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℕ)) + ∑' n : ℕ, f (-(n + 1 : ℕ) : ℤ) := by
    rw [← Equiv.tsum_eq natSumNatEquivInt]
    have hsl : Summable ((fun s : ℕ ⊕ ℕ ↦ f (natSumNatEquivInt s)) ∘ Sum.inl) := hs_pos
    have hsr : Summable ((fun s : ℕ ⊕ ℕ ↦ f (natSumNatEquivInt s)) ∘ Sum.inr) := hs_neg
    exact Summable.tsum_sum hsl hsr
  rw [hsplit, ← hs_pos.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have hf_pt : ∀ k : ℤ, f k ≤ 1 / ((c : ℝ) ^ 3 * y) := fun k ↦ by
    simp only [f]
    have hden : ((c : ℝ) * y) ^ 4 ≤ (((k : ℝ) + θ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) + θ), sq_nonneg ((c : ℝ) * y)]
    calc y ^ 2 / (((k : ℝ) + θ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2
        ≤ y ^ 2 / ((c : ℝ) * y) ^ 4 := div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hden
      _ = 1 / ((c : ℝ) ^ 4 * y ^ 2) := by field_simp [hy0.ne', (by linarith : (0 : ℝ) < c).ne']
      _ ≤ 1 / ((c : ℝ) ^ 3 * y) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hcy : (c : ℝ) ^ 3 * y ≤ (c : ℝ) ^ 4 * y ^ 2 := by
            have hcp : (0 : ℝ) ≤ (c : ℝ) ^ 3 := by positivity
            have h1 : (c : ℝ) ^ 3 * y ≤ (c : ℝ) ^ 3 * ((c : ℝ) * y ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hcp
            linarith
          exact hcy
  have hsum_ref : (∑' n : ℕ, y ^ 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2)⁻¹) ≤
      9 / ((c : ℝ) ^ 3 * y) := by
    rw [tsum_mul_left]
    calc y ^ 2 * ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ) ^ 2 + ((c : ℝ) * y) ^ 2) ^ 2)⁻¹
        ≤ y ^ 2 * (9 / ((c : ℝ) * y) ^ 3) :=
          mul_le_mul_of_nonneg_left (tsum_nat_inv_sq_add_sq_le hA) (sq_nonneg y)
      _ = 9 / ((c : ℝ) ^ 3 * y) := by field_simp [hy0.ne', (by linarith : (0 : ℝ) < c).ne']
  have hpos2_le : (∑' n : ℕ, f ((n + 2 : ℕ) : ℤ)) ≤ 9 / ((c : ℝ) ^ 3 * y) :=
    (Summable.tsum_le_tsum hf_le_nat hs_pos2 hs_ref).trans hsum_ref
  have hneg_le : (∑' n : ℕ, f (-(n + 1 : ℕ) : ℤ)) ≤ 9 / ((c : ℝ) ^ 3 * y) :=
    (Summable.tsum_le_tsum hf_le_neg hs_neg hs_ref).trans hsum_ref
  have h0 : f 0 ≤ 1 / ((c : ℝ) ^ 3 * y) := hf_pt 0
  have h1 : f 1 ≤ 1 / ((c : ℝ) ^ 3 * y) := hf_pt 1
  simp only [Nat.cast_zero, Nat.cast_one]
  have hring : (1 : ℝ) / ((c : ℝ) ^ 3 * y) + 1 / ((c : ℝ) ^ 3 * y) +
      9 / ((c : ℝ) ^ 3 * y) + 9 / ((c : ℝ) ^ 3 * y) = 20 / ((c : ℝ) ^ 3 * y) := by ring
  linarith [h0, h1, hpos2_le, hneg_le, hring]

public theorem tsum_nonzero_lattice_le_div_y (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (∑' q : {q : ℤ × ℤ // q.1 ≠ 0},
        y ^ 2 / (((q.val.1 : ℝ) * x + (q.val.2 : ℝ)) ^ 2 + (q.val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) ≤
      (40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y := by
  have hy0 : 0 < y := by linarith
  have hs3 : Summable fun c : ℕ ↦ (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).comp_injective Nat.succ_injective
  let g : ℕ × ℤ → ℝ := fun p ↦
    y ^ 2 / ((((p.1 + 1 : ℕ) : ℝ) * x + (p.2 : ℝ)) ^ 2 + ((p.1 + 1 : ℕ) : ℝ) ^ 2 * y ^ 2) ^ 2
  have hrow : ∀ c : ℕ, (∑' d : ℤ, g (c, d)) ≤ 20 / (((c + 1 : ℕ) : ℝ) ^ 3 * y) := fun c ↦
    tsum_int_inv_normSq_sq_le (Nat.succ_pos c) x hy
  have hg_sum : Summable g := by
    set α : ℝ := y ^ 2 / (2 * (y ^ 2 + 2 * |x| ^ 2 + 2))
    have hα : 0 < α := by positivity
    let emb : ℕ × ℤ → {z : ℕ × ℤ // 0 < z.1} := fun p ↦ ⟨(p.1 + 1, p.2), Nat.succ_pos p.1⟩
    have hemb : Function.Injective emb := fun a b h ↦ by
      have hfst : a.1 + 1 = b.1 + 1 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.1) h
      have hsnd : a.2 = b.2 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.2) h
      exact Prod.ext (Nat.succ.inj hfst) hsnd
    have hmaj : Summable fun p : ℕ × ℤ ↦
        (y ^ 2 / α ^ 2) * ((((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)⁻¹ :=
      (summable_inv_sq_add_sq_sq_pos.comp_injective hemb).mul_left (y ^ 2 / α ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hmaj
    have hlb : α * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤
        (((p.1 + 1 : ℕ) : ℝ) * x + (p.2 : ℝ)) ^ 2 + ((p.1 + 1 : ℕ) : ℝ) ^ 2 * y ^ 2 :=
      normSq_linear_ge le_rfl le_rfl hy0 ((p.1 + 1 : ℕ) : ℝ) (p.2 : ℝ)
    have hsq : α ^ 2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤
        ((((p.1 + 1 : ℕ) : ℝ) * x + (p.2 : ℝ)) ^ 2 + ((p.1 + 1 : ℕ) : ℝ) ^ 2 * y ^ 2) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hlb 2
      rwa [mul_pow] at hpow
    change y ^ 2 / ((((p.1 + 1 : ℕ) : ℝ) * x + (p.2 : ℝ)) ^ 2 +
        ((p.1 + 1 : ℕ) : ℝ) ^ 2 * y ^ 2) ^ 2 ≤
      (y ^ 2 / α ^ 2) * ((((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)⁻¹
    have hrhs : (y ^ 2 / α ^ 2) * ((((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)⁻¹ =
        y ^ 2 / (α ^ 2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) := by
      field_simp
    rw [hrhs]
    exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hsq
  have hpos_le : (∑' p : ℕ × ℤ, g p) ≤ (20 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y := by
    rw [hg_sum.tsum_prod' (fun c ↦ hg_sum.prod_factor c)]
    have hs_rhs : Summable fun c : ℕ ↦ 20 / (((c + 1 : ℕ) : ℝ) ^ 3 * y) := by
      have := hs3.mul_left (20 / y)
      refine this.congr fun c ↦ ?_; ring
    have hs_row : Summable fun c : ℕ ↦ ∑' d : ℤ, g (c, d) :=
      Summable.of_nonneg_of_le (fun c ↦ tsum_nonneg fun _ ↦ by positivity) hrow hs_rhs
    calc (∑' c : ℕ, ∑' d : ℤ, g (c, d))
        ≤ ∑' c : ℕ, 20 / (((c + 1 : ℕ) : ℝ) ^ 3 * y) :=
          Summable.tsum_le_tsum hrow hs_row hs_rhs
      _ = (20 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y := by
          have : (fun c : ℕ ↦ 20 / (((c + 1 : ℕ) : ℝ) ^ 3 * y)) =
              fun c : ℕ ↦ (20 / y) * (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹ := funext fun c ↦ by ring
          rw [this, tsum_mul_left]; ring
  let e : (ℕ × ℤ) ⊕ (ℕ × ℤ) ≃ {q : ℤ × ℤ // q.1 ≠ 0} :=
    { toFun := Sum.elim
        (fun p ↦ ⟨(((p.1 + 1 : ℕ) : ℤ), p.2), by omega⟩)
        (fun p ↦ ⟨(-((p.1 + 1 : ℕ) : ℤ), -p.2), by omega⟩)
      invFun := fun q ↦
        if h : 0 < q.val.1 then Sum.inl (q.val.1.toNat - 1, q.val.2)
        else Sum.inr ((-q.val.1).toNat - 1, -q.val.2)
      left_inv := fun s ↦ by rcases s with ⟨c, d⟩ | ⟨c, d⟩ <;> simp
      right_inv := fun ⟨⟨a, b⟩, ha⟩ ↦ by
        apply Subtype.ext
        by_cases h : 0 < a
        · simp only [h, ↓reduceDIte, Sum.elim_inl]; ext <;> simp; omega
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext <;> simp; omega }
  rw [← Equiv.tsum_eq e]
  have h1 : (fun p : ℕ × ℤ ↦ y ^ 2 / ((((e (Sum.inl p)).val.1 : ℝ) * x +
      ((e (Sum.inl p)).val.2 : ℝ)) ^ 2 + ((e (Sum.inl p)).val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) = g := by
    funext ⟨c, d⟩; simp [e, g]
  have h2 : (fun p : ℕ × ℤ ↦ y ^ 2 / ((((e (Sum.inr p)).val.1 : ℝ) * x +
      ((e (Sum.inr p)).val.2 : ℝ)) ^ 2 + ((e (Sum.inr p)).val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) = g := by
    funext ⟨c, d⟩
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, Int.cast_neg, Int.cast_natCast, g]
    congr 2; ring
  have hsum_e : (∑' s : (ℕ × ℤ) ⊕ (ℕ × ℤ),
      y ^ 2 / ((((e s).val.1 : ℝ) * x + ((e s).val.2 : ℝ)) ^ 2 +
          ((e s).val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) =
      (∑' p : ℕ × ℤ, g p) + ∑' p : ℕ × ℤ, g p := by
    have hs_l : Summable ((fun s : (ℕ × ℤ) ⊕ (ℕ × ℤ) ↦ y ^ 2 / ((((e s).val.1 : ℝ) * x +
        ((e s).val.2 : ℝ)) ^ 2 + ((e s).val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) ∘ Sum.inl) := by
      simpa only [Function.comp_def, h1] using hg_sum
    have hs_r : Summable ((fun s : (ℕ × ℤ) ⊕ (ℕ × ℤ) ↦ y ^ 2 / ((((e s).val.1 : ℝ) * x +
        ((e s).val.2 : ℝ)) ^ 2 + ((e s).val.1 : ℝ) ^ 2 * y ^ 2) ^ 2) ∘ Sum.inr) := by
      simpa only [Function.comp_def, h2] using hg_sum
    rw [Summable.tsum_sum hs_l hs_r, h1, h2]
  rw [hsum_e]
  have hring : (20 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y +
      (20 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y =
      (40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / y := by ring
  linarith [hpos_le, hring]

/-! ### 3. The $\Gamma_0(N)$ Maass–Poincaré Series `poincareInf` -/

/-- General twisted Maass–Poincaré series
$\sum_{p \in \Gamma_\infty \backslash \Gamma_0(N)} \psi((\gamma_p g) \cdot \tau)$ for
$g \in \mathrm{GL}_2(\mathbb{R})$. -/
public noncomputable def poincareSeriesAt (N : ℕ) (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ :=
  ∑' p : Gamma0Coset N,
    poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p) * g) • τ)

public theorem poincareSeriesAt_def (N : ℕ) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    poincareSeriesAt N g τ =
      ∑' p : Gamma0Coset N,
        poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p) * g) • τ) := by rfl

/-- The $\Gamma_0(N)$ weight-$0$, $s = 2$ Maass–Poincaré series at the cusp $\infty$. -/
public noncomputable def poincareInf (N : ℕ) (τ : ℍ) : ℂ :=
  ∑' p : Gamma0Coset N, poincareSeed (gamma0CosetRep p • τ)

public theorem poincareInf_def (N : ℕ) (τ : ℍ) :
    poincareInf N τ = ∑' p : Gamma0Coset N, poincareSeed (gamma0CosetRep p • τ) := by rfl

public theorem poincareSeriesAt_one (N : ℕ) (τ : ℍ) :
    poincareSeriesAt N 1 τ = poincareInf N τ := by
  simp only [poincareSeriesAt, poincareInf, mul_one]; rfl

public theorem poincareInf_smul_eq_poincareSeriesAt (N : ℕ) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    poincareInf N (g • τ) = poincareSeriesAt N g τ := by
  simp only [poincareInf, poincareSeriesAt]
  refine tsum_congr fun p ↦ ?_
  rw [mul_smul]; rfl

public theorem poincareInf_smul_gamma0 {N : ℕ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (τ : ℍ) :
    poincareInf N (γ • τ) = poincareInf N τ := by
  rw [poincareInf_def, poincareInf_def]
  conv_rhs => rw [← Equiv.tsum_eq (gamma0CosetMulEquiv γ hγ)]
  refine tsum_congr fun p ↦ ?_
  have h := poincareSeed_gamma0CosetOf
    ((CongruenceSubgroup.Gamma0 N).mul_mem (gamma0CosetRep_mem_gamma0 p) hγ) τ
  simpa only [gamma0CosetMulEquiv, Equiv.coe_fn_mk, mul_smul] using h.symm

/-! #### Level-$6$ Atkin–Lehner Group Identities for `poincareInf 6` -/

private lemma mapGL_val_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ).val) i j = (γ i j : ℝ) := rfl

public theorem det_mapGL_val (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ).val).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [mapGL_val_apply]
  exact_mod_cast SL2_det_eq_one γ

private lemma GL2_smul_eq_of_scale {g₁ g₂ : GL (Fin 2) ℝ} {r : ℝ} (hr : r ≠ 0)
    (hmat : (g₁ : Matrix (Fin 2) (Fin 2) ℝ) = r • (g₂ : Matrix (Fin 2) (Fin 2) ℝ))
    (hg₁ : 0 < g₁.val.det) (hg₂ : 0 < g₂.val.det) (τ : ℍ) :
    g₁ • τ = g₂ • τ := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rwa [Matrix.GeneralLinearGroup.val_det_apply]),
    UpperHalfPlane.coe_smul_of_det_pos (by rwa [Matrix.GeneralLinearGroup.val_det_apply])]
  have hnum : UpperHalfPlane.num g₁ τ = (r : ℂ) * UpperHalfPlane.num g₂ τ := by
    simp only [UpperHalfPlane.num, hmat, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  have hden : UpperHalfPlane.denom g₁ τ = (r : ℂ) * UpperHalfPlane.denom g₂ τ := by
    simp only [UpperHalfPlane.denom, hmat, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr)]

public theorem W6_smul_W6 (τ : ℍ) : bruinierOnoW6 • (bruinierOnoW6 • τ) = τ := by
  rw [← mul_smul]
  have hmat : ((bruinierOnoW6 * bruinierOnoW6 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (-6 : ℝ) • ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW6]
  have hd : 0 < (bruinierOnoW6 * bruinierOnoW6).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, Units.val_mul, det_bruinierOnoW6]
    norm_num
  simpa using GL2_smul_eq_of_scale (r := -6) (by norm_num) hmat hd (by simp) τ

public theorem W2_smul_W2 (τ : ℍ) : bruinierOnoW2 • (bruinierOnoW2 • τ) = τ := by
  rw [← mul_smul]
  have hmat : ((bruinierOnoW2 * bruinierOnoW2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (-2 : ℝ) • ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW2] <;> norm_num
  have hd : 0 < (bruinierOnoW2 * bruinierOnoW2).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, Units.val_mul, det_bruinierOnoW2]
    norm_num
  simpa using GL2_smul_eq_of_scale (r := -2) (by norm_num) hmat hd (by simp) τ

public theorem W3_smul_W3 (τ : ℍ) : bruinierOnoW3 • (bruinierOnoW3 • τ) = τ := by
  rw [← mul_smul]
  have hmat : ((bruinierOnoW3 * bruinierOnoW3 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (-3 : ℝ) • ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW3] <;> norm_num
  have hd : 0 < (bruinierOnoW3 * bruinierOnoW3).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, Units.val_mul, det_bruinierOnoW3]
    norm_num
  simpa using GL2_smul_eq_of_scale (r := -3) (by norm_num) hmat hd (by simp) τ

public theorem poincareInf_W6_W2 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW6 • (bruinierOnoW2 • τ)) = poincareInf 6 (bruinierOnoW3 • τ) := by
  rw [bruinierOnoW3_smul_eq]
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 6 := by
    rw [mem_gamma0_iff_dvd]; simp
  exact (poincareInf_smul_gamma0 hT _).symm

private lemma poincareInf_mul_eq_of_scale {N : ℕ} {W₁ W₂ W₃ : GL (Fin 2) ℝ}
    (hW₁ : 0 < W₁.val.det) (hW₂ : 0 < W₂.val.det) (hW₃ : 0 < W₃.val.det) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) {r : ℝ} (hr : r ≠ 0)
    (hmat : (W₁ : Matrix (Fin 2) (Fin 2) ℝ) * (W₂ : Matrix (Fin 2) (Fin 2) ℝ) =
      r • ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *
        (W₃ : Matrix (Fin 2) (Fin 2) ℝ)))
    (τ : ℍ) : poincareInf N (W₁ • (W₂ • τ)) = poincareInf N (W₃ • τ) := by
  have hd1 : 0 < (W₁ * W₂).val.det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]; exact mul_pos hW₁ hW₂
  have hd2 : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ * W₃).val.det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_mapGL_val, one_mul]; exact hW₃
  have hmat' : ((W₁ * W₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      r • ((Matrix.SpecialLinearGroup.mapGL ℝ γ * W₃ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mapGL_val_apply, Matrix.map_apply] using hij
  have hact : W₁ • (W₂ • τ) = γ • (W₃ • τ) := by
    rw [← mul_smul]
    have hγsmul : γ • (W₃ • τ) = (Matrix.SpecialLinearGroup.mapGL ℝ γ * W₃) • τ := by
      rw [mul_smul]; rfl
    rw [hγsmul]
    exact GL2_smul_eq_of_scale hr hmat' hd1 hd2 τ
  rw [hact, poincareInf_smul_gamma0 hγ]

public theorem det_pos_W6 : 0 < bruinierOnoW6.val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW6]; norm_num

public theorem det_pos_W2 : 0 < bruinierOnoW2.val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW2]; norm_num

public theorem det_pos_W3 : 0 < bruinierOnoW3.val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW3]; norm_num

public theorem poincareInf_W2_W6 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW2 • (bruinierOnoW6 • τ)) = poincareInf 6 (bruinierOnoW3 • τ) := by
  let γ : SL(2, ℤ) := ⟨!![5, -3; 12, -7], by rw [Matrix.det_fin_two_of]; norm_num⟩
  exact poincareInf_mul_eq_of_scale det_pos_W2 det_pos_W6 det_pos_W3 (γ := γ)
    (by rw [mem_gamma0_iff_dvd]; exact ⟨2, by simp [γ]⟩) (r := 2) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW2, val_bruinierOnoW6,
        val_bruinierOnoW3] <;> norm_num) τ

public theorem poincareInf_W6_W3 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW6 • (bruinierOnoW3 • τ)) = poincareInf 6 (bruinierOnoW2 • τ) := by
  let γ : SL(2, ℤ) := ⟨!![-1, 0; 6, -1], by rw [Matrix.det_fin_two_of]; norm_num⟩
  exact poincareInf_mul_eq_of_scale det_pos_W6 det_pos_W3 det_pos_W2 (γ := γ)
    (by rw [mem_gamma0_iff_dvd]; exact ⟨1, by simp [γ]⟩) (r := 3) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW6, val_bruinierOnoW3,
        val_bruinierOnoW2] <;> norm_num) τ

public theorem poincareInf_W3_W6 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW3 • (bruinierOnoW6 • τ)) = poincareInf 6 (bruinierOnoW2 • τ) := by
  let γ : SL(2, ℤ) := ⟨!![7, -3; 12, -5], by rw [Matrix.det_fin_two_of]; norm_num⟩
  exact poincareInf_mul_eq_of_scale det_pos_W3 det_pos_W6 det_pos_W2 (γ := γ)
    (by rw [mem_gamma0_iff_dvd]; exact ⟨2, by simp [γ]⟩) (r := 3) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW3, val_bruinierOnoW6,
        val_bruinierOnoW2] <;> norm_num) τ

public theorem poincareInf_W2_W3 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW2 • (bruinierOnoW3 • τ)) = poincareInf 6 (bruinierOnoW6 • τ) := by
  let γ : SL(2, ℤ) := ⟨!![1, 0; 6, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩
  exact poincareInf_mul_eq_of_scale det_pos_W2 det_pos_W3 det_pos_W6 (γ := γ)
    (by rw [mem_gamma0_iff_dvd]; exact ⟨1, by simp [γ]⟩) (r := 1) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW2, val_bruinierOnoW3,
        val_bruinierOnoW6] <;> norm_num) τ

public theorem poincareInf_W3_W2 (τ : ℍ) :
    poincareInf 6 (bruinierOnoW3 • (bruinierOnoW2 • τ)) = poincareInf 6 (bruinierOnoW6 • τ) := by
  let γ : SL(2, ℤ) := ⟨!![-1, -1; 0, -1], by rw [Matrix.det_fin_two_of]; norm_num⟩
  exact poincareInf_mul_eq_of_scale det_pos_W3 det_pos_W2 det_pos_W6 (γ := γ)
    (by rw [mem_gamma0_iff_dvd]; exact ⟨0, by simp [γ]⟩) (r := 1) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW3, val_bruinierOnoW2,
        val_bruinierOnoW6] <;> norm_num) τ

private lemma conj_smul_eq_of_mat {W : GL (Fin 2) ℝ} (hW : 0 < W.val.det) (γ γ' : SL(2, ℤ))
    (hmat : (W : Matrix (Fin 2) (Fin 2) ℝ) * (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
      (γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) * (W : Matrix (Fin 2) (Fin 2) ℝ))
    (τ : ℍ) : W • (γ • τ) = γ' • (W • τ) := by
  have hd1 : 0 < (W * Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_mapGL_val, mul_one]; exact hW
  have hd2 : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ' * W).val.det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_mapGL_val, one_mul]; exact hW
  have hmat' : ((W * Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      ((Matrix.SpecialLinearGroup.mapGL ℝ γ' * W : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      mapGL_val_apply, Matrix.map_apply] using hij
  have hl : W • (γ • τ) = (W * Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ := by rw [mul_smul]; rfl
  have hr : γ' • (W • τ) = (Matrix.SpecialLinearGroup.mapGL ℝ γ' * W) • τ := by rw [mul_smul]; rfl
  rw [hl, hr]
  exact GL2_smul_eq_of_scale (r := 1) one_ne_zero (by simpa using hmat') hd1 hd2 τ

/-- Explicit $\Gamma_0(6)$ conjugation by $W_6$: $W_6 \gamma W_6^{-1} \in \Gamma_0(6)$. -/
public theorem exists_conj_W6_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ γ' ∈ CongruenceSubgroup.Gamma0 6, ∀ τ : ℍ,
      bruinierOnoW6 • (γ • τ) = γ' • (bruinierOnoW6 • τ) := by
  obtain ⟨k, hk⟩ := (mem_gamma0_iff_dvd 6 γ).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (6 * k) = 1 := by
    have := SL2_det_eq_one γ; rwa [hk] at this
  let γ' : SL(2, ℤ) := ⟨!![γ 1 1, -k; -6 * γ 0 1, γ 0 0], by
    simp only [Matrix.det_fin_two_of]; linarith⟩
  refine ⟨γ', by rw [mem_gamma0_iff_dvd]; exact ⟨-γ 0 1, by simp [γ']⟩,
    fun τ ↦ conj_smul_eq_of_mat det_pos_W6 γ γ' ?_ τ⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW6, γ', hk, mul_comm]

/-- Explicit $\Gamma_0(6)$ conjugation by $W_2$: $W_2 \gamma W_2^{-1} \in \Gamma_0(6)$. -/
public theorem exists_conj_W2_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ γ' ∈ CongruenceSubgroup.Gamma0 6, ∀ τ : ℍ,
      bruinierOnoW2 • (γ • τ) = γ' • (bruinierOnoW2 • τ) := by
  obtain ⟨k, hk⟩ := (mem_gamma0_iff_dvd 6 γ).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (6 * k) = 1 := by
    have := SL2_det_eq_one γ; rwa [hk] at this
  let a := γ 0 0; let b := γ 0 1; let d := γ 1 1
  let γ' : SL(2, ℤ) :=
    ⟨!![-2 * a - 6 * b + 6 * k + 3 * d, a + 2 * b - 3 * k - d;
        6 * (-a - 3 * b + 2 * k + d), 3 * a + 6 * b - 6 * k - 2 * d], by
      simp only [Matrix.det_fin_two_of]; linear_combination hdet⟩
  refine ⟨γ', by rw [mem_gamma0_iff_dvd]; exact ⟨-a - 3 * b + 2 * k + d, by simp [γ']⟩,
    fun τ ↦ conj_smul_eq_of_mat det_pos_W2 γ γ' ?_ τ⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW2, γ', a, b, d, hk] <;> ring

/-- Explicit $\Gamma_0(6)$ conjugation by $W_3$: $W_3 \gamma W_3^{-1} \in \Gamma_0(6)$. -/
public theorem exists_conj_W3_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ γ' ∈ CongruenceSubgroup.Gamma0 6, ∀ τ : ℍ,
      bruinierOnoW3 • (γ • τ) = γ' • (bruinierOnoW3 • τ) := by
  obtain ⟨k, hk⟩ := (mem_gamma0_iff_dvd 6 γ).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (6 * k) = 1 := by
    have := SL2_det_eq_one γ; rwa [hk] at this
  let a := γ 0 0; let b := γ 0 1; let d := γ 1 1
  let γ' : SL(2, ℤ) :=
    ⟨!![-3 * a - 6 * b + 12 * k + 4 * d, 2 * a + 3 * b - 8 * k - 2 * d;
        6 * (-a - 2 * b + 3 * k + d), 4 * a + 6 * b - 12 * k - 3 * d], by
      simp only [Matrix.det_fin_two_of]; linear_combination hdet⟩
  refine ⟨γ', by rw [mem_gamma0_iff_dvd]; exact ⟨-a - 2 * b + 3 * k + d, by simp [γ']⟩,
    fun τ ↦ conj_smul_eq_of_mat det_pos_W3 γ γ' ?_ τ⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, val_bruinierOnoW3, γ', a, b, d, hk] <;> ring

/-! #### Coset Split and Cusp Asymptotics of `poincareInf` -/

/-- Split `Gamma0Coset N` into the identity coset `(0, 1)` and positive-`c` cosets. -/
public def gamma0CosetSplitEquiv (N : ℕ) :
    Unit ⊕ {p : Gamma0Coset N // 0 < p.c} ≃ Gamma0Coset N where
  toFun
    | Sum.inl () => ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    | Sum.inr p => p.val
  invFun := fun p ↦ if h : 0 < p.c then Sum.inr ⟨p, h⟩ else Sum.inl ()
  left_inv := fun s ↦ by
    rcases s with ⟨⟩ | ⟨p, hp⟩
    · simp
    · simp [hp]
  right_inv := fun p ↦ by
    by_cases h : 0 < p.c
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rcases p.cond with ⟨hc, hd⟩ | ⟨hpos, _, _⟩
      · exact Gamma0Coset.ext hc.symm hd.symm
      · omega

public theorem poincareInf_split_of_summable (N : ℕ) (g : GL (Fin 2) ℝ) (τ : ℍ)
    (hsr : Summable fun p : {p : Gamma0Coset N // 0 < p.c} ↦
      poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * g) • τ)) :
    poincareInf N (g • τ) = poincareSeed (g • τ) +
      ∑' p : {p : Gamma0Coset N // 0 < p.c},
        poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * g) • τ) := by
  rw [poincareInf_def, ← Equiv.tsum_eq (gamma0CosetSplitEquiv N)]
  have hsl : Summable ((fun s : Unit ⊕ {p : Gamma0Coset N // 0 < p.c} ↦
      poincareSeed (gamma0CosetRep (gamma0CosetSplitEquiv N s) • (g • τ))) ∘ Sum.inl) :=
    (hasSum_fintype _).summable
  have hsr' : Summable ((fun s : Unit ⊕ {p : Gamma0Coset N // 0 < p.c} ↦
      poincareSeed (gamma0CosetRep (gamma0CosetSplitEquiv N s) • (g • τ))) ∘ Sum.inr) := by
    refine hsr.congr fun p ↦ ?_
    change poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * g) • τ) =
      poincareSeed (gamma0CosetRep p.val • (g • τ))
    rw [mul_smul]; rfl
  rw [Summable.tsum_sum hsl hsr']
  have hl_eq : ∑' _ : Unit, poincareSeed
      (gamma0CosetRep (⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩ : Gamma0Coset N) • (g • τ)) =
      poincareSeed (g • τ) := by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    have h1 : gamma0CosetRep (⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩ : Gamma0Coset N) = 1 := by
      simp [gamma0CosetRep]
    rw [h1, one_smul]
  have hr_eq : (∑' p : {p : Gamma0Coset N // 0 < p.c},
      poincareSeed (gamma0CosetRep p.val • (g • τ))) =
      ∑' p : {p : Gamma0Coset N // 0 < p.c},
        poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * g) • τ) :=
    tsum_congr fun p ↦ by rw [mul_smul]; rfl
  simp only [gamma0CosetSplitEquiv, Equiv.coe_fn_mk, hl_eq, hr_eq]

private lemma norm_poincareSeed_le_of_im_le_one {w : ℍ} (hw : w.im ≤ 1) :
    ‖poincareSeed w‖ ≤ ((2 / 3) * (2 * Real.pi) ^ 2 * Real.cosh (2 * Real.pi)) * w.im ^ 2 := by
  rw [poincareSeed_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show -2 * (Real.pi : ℂ) * Complex.I * (w.re : ℂ) =
      ((-2 * Real.pi * w.re : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpos : 0 < 2 * Real.pi * w.im := by positivity [Real.pi_pos, w.im_pos]
  have hch : Real.cosh (2 * Real.pi * w.im) ≤ Real.cosh (2 * Real.pi) := by
    rw [Real.cosh_le_cosh, abs_of_pos hpos, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  calc |maassPhi (2 * Real.pi * w.im)|
      ≤ (2 / 3) * (2 * Real.pi * w.im) ^ 2 * Real.cosh (2 * Real.pi * w.im) :=
        abs_maassPhi_le hpos
    _ ≤ (2 / 3) * (2 * Real.pi * w.im) ^ 2 * Real.cosh (2 * Real.pi) := by gcongr
    _ = ((2 / 3) * (2 * Real.pi) ^ 2 * Real.cosh (2 * Real.pi)) * w.im ^ 2 := by ring

private lemma summable_nonzero_lattice_inv_normSq_sq (τ : ℍ) :
    Summable fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦
      τ.im ^ 2 / (((q.val.1 : ℝ) * τ.re + (q.val.2 : ℝ)) ^ 2 +
          (q.val.1 : ℝ) ^ 2 * τ.im ^ 2) ^ 2 := by
  set α : ℝ := τ.im ^ 2 / (2 * (τ.im ^ 2 + 2 * |τ.re| ^ 2 + 2))
  have hα : 0 < α := by positivity
  let e2 : {q : ℤ × ℤ // q.1 ≠ 0} → {z : ℕ × ℤ // 0 < z.1} ⊕ {z : ℕ × ℤ // 0 < z.1} :=
    fun q ↦ if h : 0 < q.val.1 then Sum.inl ⟨(q.val.1.toNat, q.val.2), by omega⟩
      else Sum.inr ⟨((-q.val.1).toNat, -q.val.2), by omega⟩
  have he2 : Function.Injective e2 := fun a b h ↦ by
    simp only [e2] at h
    split_ifs at h with ha hb
    · have h1 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.1) (Sum.inl.inj h)
      have h2 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.2) (Sum.inl.inj h)
      dsimp only at h1 h2; exact Subtype.ext (Prod.ext (by omega) h2)
    · have h1 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.1) (Sum.inr.inj h)
      have h2 := congrArg (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ z.val.2) (Sum.inr.inj h)
      dsimp only at h1 h2; exact Subtype.ext (Prod.ext (by omega) (by omega))
  have hmaj : Summable (fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦
      (τ.im ^ 2 / α ^ 2) * (((q.val.1 : ℝ) ^ 2 + (q.val.2 : ℝ) ^ 2) ^ 2)⁻¹) := by
    have hsum : Summable (Sum.elim
        (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ (((z.val.1 : ℝ) ^ 2 + (z.val.2 : ℝ) ^ 2) ^ 2)⁻¹)
        (fun z : {z : ℕ × ℤ // 0 < z.1} ↦ (((z.val.1 : ℝ) ^ 2 + (z.val.2 : ℝ) ^ 2) ^ 2)⁻¹)) :=
      Summable.sum _ summable_inv_sq_add_sq_sq_pos summable_inv_sq_add_sq_sq_pos
    refine ((hsum.comp_injective he2).mul_left (τ.im ^ 2 / α ^ 2)).congr fun q ↦ ?_
    simp only [Function.comp_apply, e2]
    split_ifs with hq
    · simp only [Sum.elim_inl]
      rw [show ((q.val.1.toNat : ℕ) : ℝ) =
          (q.val.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg hq.le]
    · simp only [Sum.elim_inr, Int.cast_neg]
      rw [show (((-q.val.1).toNat : ℕ) : ℝ) = -(q.val.1 : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (by have := q.property; omega)]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj
  have hsq : α ^ 2 * ((q.val.1 : ℝ) ^ 2 + (q.val.2 : ℝ) ^ 2) ^ 2 ≤
      (((q.val.1 : ℝ) * τ.re + (q.val.2 : ℝ)) ^ 2 + (q.val.1 : ℝ) ^ 2 * τ.im ^ 2) ^ 2 := by
    have hlb := normSq_linear_ge (x := τ.re) (y := τ.im) (M := |τ.re|) (y₀ := τ.im)
      le_rfl le_rfl τ.im_pos (q.val.1 : ℝ) (q.val.2 : ℝ)
    have hpow := pow_le_pow_left₀ (by positivity) hlb 2
    rwa [mul_pow] at hpow
  have hposq : 0 < (q.val.1 : ℝ) ^ 2 + (q.val.2 : ℝ) ^ 2 := by
    have hne : (q.val.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr q.property
    nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (q.val.2 : ℝ)]
  rw [show (τ.im ^ 2 / α ^ 2) * (((q.val.1 : ℝ) ^ 2 + (q.val.2 : ℝ) ^ 2) ^ 2)⁻¹ =
    τ.im ^ 2 / (α ^ 2 * ((q.val.1 : ℝ) ^ 2 + (q.val.2 : ℝ) ^ 2) ^ 2) by field_simp]
  exact div_le_div_of_nonneg_left (sq_nonneg τ.im) (by positivity) hsq

private lemma norm_tsum_lattice_bound {ι : Type*} {K : ℝ} (hK : 0 ≤ K) {τ : ℍ} (hτ : 1 ≤ τ.im)
    {emb : ι → {q : ℤ × ℤ // q.1 ≠ 0}} (hemb : Function.Injective emb) {f : ι → ℂ}
    (hpt : ∀ i, ‖f i‖ ≤ K * (τ.im ^ 2 /
      ((((emb i).val.1 : ℝ) * τ.re + ((emb i).val.2 : ℝ)) ^ 2 +
        ((emb i).val.1 : ℝ) ^ 2 * τ.im ^ 2) ^ 2)) :
    ‖∑' i, f i‖ ≤ (K * (40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹)) / τ.im := by
  let Fq : {q : ℤ × ℤ // q.1 ≠ 0} → ℝ := fun q ↦
    τ.im ^ 2 / (((q.val.1 : ℝ) * τ.re + (q.val.2 : ℝ)) ^ 2 + (q.val.1 : ℝ) ^ 2 * τ.im ^ 2) ^ 2
  have hFq_sum : Summable Fq := summable_nonzero_lattice_inv_normSq_sq τ
  have hsm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    ((hFq_sum.comp_injective hemb).mul_left K)
  calc ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hsm
    _ ≤ ∑' i, K * Fq (emb i) :=
        Summable.tsum_le_tsum hpt hsm ((hFq_sum.comp_injective hemb).mul_left K)
    _ = K * ∑' i, Fq (emb i) := tsum_mul_left
    _ ≤ K * ∑' q, Fq q :=
        mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hFq_sum (fun _ ↦ by positivity) hemb) hK
    _ ≤ K * ((40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹) / τ.im) :=
        mul_le_mul_of_nonneg_left (tsum_nonzero_lattice_le_div_y τ.re hτ) hK
    _ = (K * (40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹)) / τ.im := by ring

public theorem tendsto_poincareInf_sub_principal_atImInfty (N : ℕ) :
    Tendsto (fun τ : ℍ ↦ poincareInf N τ -
        (1 - 1 / (2 * (Real.pi : ℂ) * (τ.im : ℂ))) * (𝕢 (1 : ℝ) (τ : ℂ))⁻¹)
      atImInfty (𝓝 0) := by
  set K : ℝ := (2 / 3) * (2 * Real.pi) ^ 2 * Real.cosh (2 * Real.pi)
  let emb : {p : Gamma0Coset N // 0 < p.c} → {q : ℤ × ℤ // q.1 ≠ 0} :=
    fun p ↦ ⟨((p.val.c : ℤ), p.val.d), by have := p.property; omega⟩
  have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Gamma0Coset.ext
    (Int.ofNat.inj (congrArg (fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦ q.val.1) h))
    (congrArg (fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦ q.val.2) h))
  have hpt : ∀ (τ : ℍ) (_ : 1 ≤ τ.im) (p : {p : Gamma0Coset N // 0 < p.c}),
      ‖poincareSeed (gamma0CosetRep p.val • τ)‖ ≤ K * (τ.im ^ 2 /
        ((((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)) ^ 2 +
          ((emb p).val.1 : ℝ) ^ 2 * τ.im ^ 2) ^ 2) := by
    intro τ hτ p
    set γ := gamma0CosetRep p.val
    set gγ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
    have hden_ns : Complex.normSq (UpperHalfPlane.denom gγ τ) =
        ((p.val.c : ℝ) * τ.re + (p.val.d : ℝ)) ^ 2 + (p.val.c : ℝ) ^ 2 * τ.im ^ 2 := by
      have hre : (UpperHalfPlane.denom gγ τ).re = (p.val.c : ℝ) * τ.re + (p.val.d : ℝ) := by
        simp [UpperHalfPlane.denom, gγ, γ, gamma0CosetRep_bot_left, gamma0CosetRep_bot_right]
      have him : (UpperHalfPlane.denom gγ τ).im = (p.val.c : ℝ) * τ.im := by
        simp [UpperHalfPlane.denom, gγ, γ, gamma0CosetRep_bot_left, gamma0CosetRep_bot_right]
      rw [Complex.normSq_apply, hre, him]; ring
    have him_eq : (γ • τ).im = τ.im / (((p.val.c : ℝ) * τ.re + (p.val.d : ℝ)) ^ 2 +
        (p.val.c : ℝ) ^ 2 * τ.im ^ 2) := by
      have h := UpperHalfPlane.im_smul_eq_div_normSq gγ τ
      rw [Matrix.GeneralLinearGroup.val_det_apply, det_mapGL_val, abs_one, one_mul, hden_ns] at h
      exact h
    have him_le : (γ • τ).im ≤ 1 := by
      rw [him_eq]
      have hc1 : (1 : ℝ) ≤ (p.val.c : ℝ) := by exact_mod_cast p.property
      have h1 : τ.im ≤ τ.im ^ 2 := by nlinarith
      have h2 : τ.im ^ 2 ≤ (p.val.c : ℝ) ^ 2 * τ.im ^ 2 := by
        have hc2 : (1 : ℝ) ≤ (p.val.c : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg τ.im]
      exact (div_le_one (by positivity)).mpr
        (by nlinarith [sq_nonneg ((p.val.c : ℝ) * τ.re + (p.val.d : ℝ))])
    calc ‖poincareSeed (γ • τ)‖ ≤ K * (γ • τ).im ^ 2 := norm_poincareSeed_le_of_im_le_one him_le
      _ = _ := by rw [him_eq, div_pow]; simp only [emb, Int.cast_natCast]
  have hev1 : ∀ᶠ τ : ℍ in atImInfty, (1 : ℝ) ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem {z : ℍ | (1 : ℝ) ≤ z.im}).mpr ⟨1, fun _ h ↦ h⟩
  have htail_lim : Tendsto (fun τ : ℍ ↦ ∑' p : {p : Gamma0Coset N // 0 < p.c},
      poincareSeed (gamma0CosetRep p.val • τ)) atImInfty (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [hev1] with τ hτ
      exact norm_tsum_lattice_bound (by positivity) hτ hemb (hpt τ hτ))
      (tendsto_const_nhds.div_atTop Filter.tendsto_comap)
  have hsum := tendsto_poincareSeed_sub_principal_atImInfty.add htail_lim
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev1] with τ hτ
  have hsr : Summable fun p : {p : Gamma0Coset N // 0 < p.c} ↦
      poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * 1) • τ) := by
    refine Summable.of_norm_bounded (((summable_nonzero_lattice_inv_normSq_sq τ).comp_injective
      hemb).mul_left K) fun p ↦ ?_
    rw [show (Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val) * 1) • τ =
      gamma0CosetRep p.val • τ by rw [mul_one]; rfl]
    exact hpt τ hτ p
  have hsp := poincareInf_split_of_summable N 1 τ hsr
  simp only [one_smul, mul_one] at hsp
  have hsp' : poincareInf N τ = poincareSeed τ +
      ∑' p : {p : Gamma0Coset N // 0 < p.c}, poincareSeed (gamma0CosetRep p.val • τ) := by
    simpa only [show ∀ p : {p : Gamma0Coset N // 0 < p.c},
      (Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p.val)) • τ =
        gamma0CosetRep p.val • τ from fun _ ↦ rfl] using hsp
  rw [hsp']; ring

private lemma tendsto_poincareInf_W_atImInfty {N : ℕ} (hN : 0 < N)
    (W : GL (Fin 2) ℝ) (Wint : Matrix (Fin 2) (Fin 2) ℤ)
    (hWcoe : (W : Matrix (Fin 2) (Fin 2) ℝ) = Wint.map (Int.cast : ℤ → ℝ))
    (hWpos : 0 < W.val.det) (hWleN : W.val.det ≤ N)
    (hWN : ∀ p : Gamma0Coset N,
      let c' : ℤ := (p.c : ℤ) * Wint 0 0 + p.d * Wint 1 0
      c' ≠ 0 ∧ (N : ℤ) ∣ c') :
    Tendsto (fun τ : ℍ ↦ poincareInf N (W • τ)) atImInfty (𝓝 0) := by
  set K : ℝ := ((2 / 3) * (2 * Real.pi) ^ 2 * Real.cosh (2 * Real.pi)) * W.val.det ^ 2
  have hdetWint : Wint.det ≠ 0 := fun h0 ↦ by
    have : W.val.det = 0 := by
      rw [hWcoe, Matrix.det_fin_two]; simp only [Matrix.map_apply]
      rw [Matrix.det_fin_two] at h0; exact_mod_cast h0
    linarith
  let emb : Gamma0Coset N → {q : ℤ × ℤ // q.1 ≠ 0} := fun p ↦
    ⟨((p.c : ℤ) * Wint 0 0 + p.d * Wint 1 0, (p.c : ℤ) * Wint 0 1 + p.d * Wint 1 1), (hWN p).1⟩
  have hemb : Function.Injective emb := fun a b h ↦ by
    have h1 := congrArg (fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦ q.val.1) h
    have h2 := congrArg (fun q : {q : ℤ × ℤ // q.1 ≠ 0} ↦ q.val.2) h
    dsimp only [emb] at h1 h2
    have hc_mul : ((a.c : ℤ) - (b.c : ℤ)) * Wint.det = 0 := by
      rw [Matrix.det_fin_two]; linear_combination Wint 1 1 * h1 - Wint 1 0 * h2
    have hd_mul : (a.d - b.d) * Wint.det = 0 := by
      rw [Matrix.det_fin_two]; linear_combination -Wint 0 1 * h1 + Wint 0 0 * h2
    exact Gamma0Coset.ext
      (Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hc_mul).resolve_right hdetWint)))
      (sub_eq_zero.mp ((mul_eq_zero.mp hd_mul).resolve_right hdetWint))
  have hev1 : ∀ᶠ τ : ℍ in atImInfty, (1 : ℝ) ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem {z : ℍ | (1 : ℝ) ≤ z.im}).mpr ⟨1, fun _ h ↦ h⟩
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop Filter.tendsto_comap :
      Tendsto (fun τ : ℍ ↦ (K * (40 * ∑' c : ℕ, (((c + 1 : ℕ) : ℝ) ^ 3)⁻¹)) / τ.im)
        atImInfty (𝓝 0))
  filter_upwards [hev1] with τ hτ
  rw [poincareInf_def]
  refine norm_tsum_lattice_bound (by positivity) hτ hemb fun p ↦ ?_
  set M : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (gamma0CosetRep p) * W
  rw [show gamma0CosetRep p • (W • τ) = M • τ by rw [mul_smul]; rfl]
  have hM_det : M.val.det = W.val.det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_mapGL_val, one_mul]
  have hM1 : ∀ j : Fin 2, M 1 j = (((p.c : ℤ) * Wint 0 j + p.d * Wint 1 j : ℤ) : ℝ) := by
    intro j
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
        ((gamma0CosetRep p) 1 0 : ℝ) * (W : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        ((gamma0CosetRep p) 1 1 : ℝ) * (W : Matrix (Fin 2) (Fin 2) ℝ) 1 j := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show M 1 j = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 j from rfl, hmul,
      gamma0CosetRep_bot_left, gamma0CosetRep_bot_right, hWcoe]
    simp
  have hden_ns : Complex.normSq (UpperHalfPlane.denom M τ) =
      (((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)) ^ 2 +
          ((emb p).val.1 : ℝ) ^ 2 * τ.im ^ 2 := by
    have hre : (UpperHalfPlane.denom M τ).re =
        ((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ) := by
      simp [UpperHalfPlane.denom, hM1 0, hM1 1, emb]
    have him : (UpperHalfPlane.denom M τ).im = ((emb p).val.1 : ℝ) * τ.im := by
      simp [UpperHalfPlane.denom, hM1 0, emb]
    rw [Complex.normSq_apply, hre, him]; ring
  have him_eq : (M • τ).im = W.val.det * τ.im /
      ((((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)) ^ 2 +
          ((emb p).val.1 : ℝ) ^ 2 * τ.im ^ 2) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq M τ
    rwa [Matrix.GeneralLinearGroup.val_det_apply, hM_det, abs_of_pos hWpos, hden_ns] at h
  have hc_geN : (N : ℝ) ≤ |((emb p).val.1 : ℝ)| := by
    obtain ⟨k, hk⟩ := (hWN p).2
    have hk0 : k ≠ 0 := fun h0 ↦ (hWN p).1 (by rw [hk, h0, mul_zero])
    have hNI : (N : ℤ) ≤ |(emb p).val.1| := by
      change (N : ℤ) ≤ |(p.c : ℤ) * Wint 0 0 + p.d * Wint 1 0|
      rw [hk, abs_mul, Int.abs_natCast]; nlinarith [Int.one_le_abs hk0]
    exact_mod_cast hNI
  have him_le : (M • τ).im ≤ 1 := by
    rw [him_eq]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hc2 : (N : ℝ) ≤ ((emb p).val.1 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hN1, hc_geN]
    have h1 : W.val.det * τ.im ≤ (N : ℝ) * τ.im ^ 2 :=
      (mul_le_mul_of_nonneg_right hWleN τ.im_pos.le).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [hτ]) (by positivity))
    have hden_pos : 0 < (((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)) ^ 2 +
        ((emb p).val.1 : ℝ) ^ 2 * τ.im ^ 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      nlinarith [sq_nonneg (((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)), τ.im_pos]
    exact (div_le_one hden_pos).mpr
      (by nlinarith [sq_nonneg (((emb p).val.1 : ℝ) * τ.re + ((emb p).val.2 : ℝ)), sq_nonneg τ.im])
  calc ‖poincareSeed (M • τ)‖
      ≤ ((2 / 3) * (2 * Real.pi) ^ 2 * Real.cosh (2 * Real.pi)) * (M • τ).im ^ 2 :=
        norm_poincareSeed_le_of_im_le_one him_le
    _ = _ := by rw [him_eq, div_pow, mul_pow]; simp only [K]; ring

public theorem tendsto_poincareInf_W6_atImInfty :
    Tendsto (fun τ : ℍ ↦ poincareInf 6 (bruinierOnoW6 • τ)) atImInfty (𝓝 0) := by
  refine tendsto_poincareInf_W_atImInfty (N := 6) (by decide) bruinierOnoW6 !![0, -1; 6, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_bruinierOnoW6]) det_pos_W6
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW6]; norm_num) fun p ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_add]
  refine ⟨fun h0 ↦ ?_, ⟨p.d, by ring⟩⟩
  rcases p.cond with ⟨_, hd1⟩ | ⟨_, h6, hgcd⟩
  · omega
  · rw [show p.d = 0 by omega, Int.gcd_zero_right, Int.natAbs_natCast] at hgcd
    obtain ⟨k, hk⟩ := h6; omega

public theorem tendsto_poincareInf_W2_atImInfty :
    Tendsto (fun τ : ℍ ↦ poincareInf 6 (bruinierOnoW2 • τ)) atImInfty (𝓝 0) := by
  refine tendsto_poincareInf_W_atImInfty (N := 6) (by decide) bruinierOnoW2 !![2, -1; 6, -2]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_bruinierOnoW2]) det_pos_W2
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW2]; norm_num) fun p ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases p.cond with ⟨hc0, hd1⟩ | ⟨_, ⟨k, hk⟩, hgcd⟩
  · rw [hc0, hd1]; exact ⟨by decide, ⟨1, by decide⟩⟩
  · have hc : (p.c : ℤ) = 6 * (k : ℤ) := by exact_mod_cast hk
    refine ⟨fun h0 ↦ ?_, ⟨2 * (k : ℤ) + p.d, by rw [hc]; ring⟩⟩
    have h2c : (2 : ℤ) ∣ (p.c : ℤ) := ⟨3 * (k : ℤ), by rw [hc]; ring⟩
    have h2d : (2 : ℤ) ∣ p.d := ⟨-(k : ℤ), by rw [hc] at h0; omega⟩
    have h2g := Int.dvd_gcd h2c h2d; rw [hgcd] at h2g; norm_num at h2g

public theorem tendsto_poincareInf_W3_atImInfty :
    Tendsto (fun τ : ℍ ↦ poincareInf 6 (bruinierOnoW3 • τ)) atImInfty (𝓝 0) := by
  refine tendsto_poincareInf_W_atImInfty (N := 6) (by decide) bruinierOnoW3 !![3, -2; 6, -3]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [val_bruinierOnoW3]) det_pos_W3
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW3]; norm_num) fun p ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases p.cond with ⟨hc0, hd1⟩ | ⟨_, ⟨k, hk⟩, hgcd⟩
  · rw [hc0, hd1]; exact ⟨by decide, ⟨1, by decide⟩⟩
  · have hc : (p.c : ℤ) = 6 * (k : ℤ) := by exact_mod_cast hk
    refine ⟨fun h0 ↦ ?_, ⟨3 * (k : ℤ) + p.d, by rw [hc]; ring⟩⟩
    have h3c : (3 : ℤ) ∣ (p.c : ℤ) := ⟨2 * (k : ℤ), by rw [hc]; ring⟩
    have h3d : (3 : ℤ) ∣ p.d := ⟨-(k : ℤ), by rw [hc] at h0; omega⟩
    have h3g := Int.dvd_gcd h3c h3d; rw [hgcd] at h3g; norm_num at h3g

end PaperLib.NumberTheory.ClassFieldHecke
