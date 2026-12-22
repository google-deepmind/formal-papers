/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PlanarNormalForm.Bautin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Hopf Variational ODEs and Trigonometric Period Integrals

Linear rotation integrating factors, explicit second-order trigonometric solutions, and elementary
Fourier period integrals over `[0, 2π / ω]` supporting the Poincaré–Andronov–Hopf bifurcation
proof in `PaperLib.Analysis.ODE.PlanarNormalForm.HopfBifurcation`:

1. **Planar rotation integrating factor (`ODE.rotApply`)**: algebraic group law and exact
   integrating-factor identity for the inhomogeneous planar harmonic oscillator
   `w'(t) = L_{J₀}(w(t)) + h(t)` where `J₀ = stdHopfMatrix ω`.
2. **Exact variation-of-constants and uniqueness**: closed-form integral formula
   `ODE.eq_rotApply_of_hasDerivAt`, uniqueness `ODE.eqOn_Icc_of_hasDerivAt_stdHopfMatrix`, and
   period-average identity `ODE.integral_eq_of_hasDerivAt_stdHopfMatrix`.
3. **Elementary Fourier period integrals (`[0, 2π]`, `[0, 2π / ω]`)**: exact integral values for
   all trigonometric monomials `cos(ω t) ^ a * sin(ω t) ^ b` of total degree `≤ 4` and matrix
   averaging formula `ODE.integral_rotApply_mul_rotApply`.
4. **Explicit second-order Hopf variation (`ODE.u2HopfSol`)**: closed-form `2π / ω`-periodic
   solution of the second-order Hopf variational ODE and exact third-order period integral
   `ODE.integral_hopf_third_variation_fst`.

## Main declarations

* `ODE.rotApply`, `ODE.rotApply_zero`, `ODE.rotApply_two_pi`, `ODE.rotApply_add`,
  `ODE.hasDerivAt_rotApply_neg`, `ODE.eq_rotApply_of_hasDerivAt`,
  `ODE.eqOn_Icc_of_hasDerivAt_stdHopfMatrix`, `ODE.integral_eq_of_hasDerivAt_stdHopfMatrix`.
* `ODE.integral_rotApply_mul_rotApply`.
* `ODE.u2HopfSol`, `ODE.continuous_u2HopfSol`, `ODE.u2HopfSol_zero`, `ODE.hasDerivAt_u2HopfSol`,
  `ODE.integral_hopf_third_variation_fst`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ODE

/-! ### 1. Planar Rotation Integrating Factor and Linear Variation of Constants -/

section RotationIntegratingFactor

/-- Planar counterclockwise rotation by angle `θ`:
`(x, y) ↦ (x cos θ - y sin θ, x sin θ + y cos θ)`. -/
def rotApply (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

theorem rotApply_def (θ : ℝ) (v : ℝ × ℝ) :
    rotApply θ v = (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2) :=
  rfl

@[fun_prop] theorem continuous_rotApply {α : Type*} [TopologicalSpace α]
    {θ : α → ℝ} {v : α → ℝ × ℝ} (hθ : Continuous θ) (hv : Continuous v) :
    Continuous fun x ↦ rotApply (θ x) (v x) := by
  dsimp only [rotApply]; fun_prop

@[simp, grind =] theorem rotApply_zero (v : ℝ × ℝ) : rotApply 0 v = v := by
  ext <;> simp [rotApply_def]

@[simp, grind =] theorem rotApply_two_pi (v : ℝ × ℝ) : rotApply (2 * Real.pi) v = v := by
  ext <;> simp [rotApply_def]

@[simp, grind =] theorem rotApply_neg_two_pi (v : ℝ × ℝ) : rotApply (-(2 * Real.pi)) v = v := by
  ext <;> simp [rotApply_def]

theorem rotApply_add (a b : ℝ) (v : ℝ × ℝ) :
    rotApply a (rotApply b v) = rotApply (a + b) v := by
  ext <;> simp only [rotApply_def, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotApply_neg_cancel (θ : ℝ) (v : ℝ × ℝ) :
    rotApply θ (rotApply (-θ) v) = v := by
  rw [rotApply_add, add_neg_cancel, rotApply_zero]

@[simp] theorem rotApply_cancel_neg (θ : ℝ) (v : ℝ × ℝ) :
    rotApply (-θ) (rotApply θ v) = v := by
  rw [rotApply_add, neg_add_cancel, rotApply_zero]

@[simp] theorem rotApply_add_apply (θ : ℝ) (u v : ℝ × ℝ) :
    rotApply θ (u + v) = rotApply θ u + rotApply θ v := by
  ext <;> simp [rotApply_def] <;> ring

@[simp] theorem rotApply_sub_apply (θ : ℝ) (u v : ℝ × ℝ) :
    rotApply θ (u - v) = rotApply θ u - rotApply θ v := by
  ext <;> simp [rotApply_def] <;> ring

@[simp] theorem rotApply_smul (θ c : ℝ) (v : ℝ × ℝ) :
    rotApply θ (c • v) = c • rotApply θ v := by
  ext <;> simp [rotApply_def] <;> ring

/-- **Integrating factor derivative rule**: differentiating `s ↦ rotApply (-ω * s) (w s)` yields
`rotApply (-ω * t) (w' - prodMatrixCLM (stdHopfMatrix ω) (w t))`. -/
theorem hasDerivAt_rotApply_neg (ω : ℝ) {w : ℝ → ℝ × ℝ} {w' : ℝ × ℝ} {t : ℝ}
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ rotApply (-ω * s) (w s))
      (rotApply (-ω * t) (w' - prodMatrixCLM (stdHopfMatrix ω) (w t))) t := by
  have hw1 : HasDerivAt (fun s ↦ (w s).1) w'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have hw2 : HasDerivAt (fun s ↦ (w s).2) w'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have harg : HasDerivAt (fun s : ℝ ↦ -ω * s) (-ω) t := by
    simpa using (hasDerivAt_id t).const_mul (-ω)
  have hcos := (Real.hasDerivAt_cos (-ω * t)).comp t harg
  have hsin := (Real.hasDerivAt_sin (-ω * t)).comp t harg
  have h1 := ((hcos.fun_mul hw1).fun_sub (hsin.fun_mul hw2))
  have h2 := ((hsin.fun_mul hw1).fun_add (hcos.fun_mul hw2))
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp [rotApply_def, prodMatrixCLM_apply] <;> ring

/-- Derivative of forward rotation `s ↦ rotApply (ω * s) (z s)`. -/
theorem hasDerivAt_rotApply (ω : ℝ) {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ rotApply (ω * s) (z s))
      (prodMatrixCLM (stdHopfMatrix ω) (rotApply (ω * t) (z t)) + rotApply (ω * t) z') t := by
  have hz1 : HasDerivAt (fun s ↦ (z s).1) z'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz
  have hz2 : HasDerivAt (fun s ↦ (z s).2) z'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos := (Real.hasDerivAt_cos (ω * t)).comp t harg
  have hsin := (Real.hasDerivAt_sin (ω * t)).comp t harg
  have h1 := ((hcos.fun_mul hz1).fun_sub (hsin.fun_mul hz2))
  have h2 := ((hsin.fun_mul hz1).fun_add (hcos.fun_mul hz2))
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp [rotApply_def, prodMatrixCLM_apply] <;> ring

/-- **Variation-of-constants formula for the planar harmonic oscillator**: every `C¹` solution on
`[0, T]` (`0 ≤ T`) of `w'(s) = L_{stdHopfMatrix ω}(w(s)) + h(s)` with continuous forcing `h` obeys
`w t = rotApply (ω * t) (w 0 + ∫ s in (0 : ℝ)..t, rotApply (-ω * s) (h s))`. -/
theorem eq_rotApply_of_hasDerivAt (ω : ℝ) {T : ℝ} {w h : ℝ → ℝ × ℝ}
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (prodMatrixCLM (stdHopfMatrix ω) (w s) + h s) s)
    (hh : ContinuousOn h (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = rotApply (ω * t) (w 0 + ∫ s in (0 : ℝ)..t, rotApply (-ω * s) (h s)) := by
  let g : ℝ → ℝ × ℝ := fun s ↦ rotApply (-ω * s) (h s)
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hcos : ContinuousOn (fun s ↦ Real.cos (-ω * s)) (Icc 0 T) := by fun_prop
    have hsin : ContinuousOn (fun s ↦ Real.sin (-ω * s)) (Icc 0 T) := by fun_prop
    have hh1 : ContinuousOn (fun s ↦ (h s).1) (Icc 0 T) := continuous_fst.comp_continuousOn hh
    have hh2 : ContinuousOn (fun s ↦ (h s).2) (Icc 0 T) := continuous_snd.comp_continuousOn hh
    exact ((hcos.mul hh1).sub (hsin.mul hh2)).prodMk ((hsin.mul hh1).add (hcos.mul hh2))
  have hint : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r ↦ rotApply (-ω * r) (w r)) (g s) s := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simpa [g, add_sub_cancel_left] using hasDerivAt_rotApply_neg ω (hw s hsT)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hint
    ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have h0 : rotApply (-ω * 0) (w 0) = w 0 := by simp
  rw [h0] at hi
  have hi' := eq_add_of_sub_eq hi.symm
  rw [add_comm] at hi'
  have hrot := congrArg (rotApply (ω * t)) hi'
  dsimp only [g] at hrot
  rw [neg_mul, rotApply_neg_cancel] at hrot
  exact hrot

/-- **Uniqueness on `[0, T]`** for `w'(s) = L_{stdHopfMatrix ω}(w(s)) + h(s)`. -/
theorem eqOn_Icc_of_hasDerivAt_stdHopfMatrix (ω : ℝ) {T : ℝ}
    {w₁ w₂ h : ℝ → ℝ × ℝ}
    (hw₁ : ∀ s ∈ Icc 0 T, HasDerivAt w₁ (prodMatrixCLM (stdHopfMatrix ω) (w₁ s) + h s) s)
    (hw₂ : ∀ s ∈ Icc 0 T, HasDerivAt w₂ (prodMatrixCLM (stdHopfMatrix ω) (w₂ s) + h s) s)
    (h0 : w₁ 0 = w₂ 0) :
    EqOn w₁ w₂ (Icc 0 T) := fun t ht ↦ by
  have hd : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun r ↦ w₁ r - w₂ r) (prodMatrixCLM (stdHopfMatrix ω) (w₁ s - w₂ s) + 0) s := by
    intro s hs
    refine ((hw₁ s hs).fun_sub (hw₂ s hs)).congr_deriv ?_
    rw [map_sub, add_zero]
    abel
  have hres := eq_rotApply_of_hasDerivAt ω hd continuousOn_const ht
  have hint0 : ∫ s in (0 : ℝ)..t, rotApply (-ω * s) 0 = 0 := by
    have hzero : (fun s : ℝ ↦ rotApply (-ω * s) 0) = fun _ ↦ 0 := funext fun s ↦ by
      ext <;> simp [rotApply_def]
    rw [hzero, intervalIntegral.integral_zero]
  have hrot0 : rotApply (ω * t) 0 = 0 := by ext <;> simp [rotApply_def]
  rw [h0, sub_self, hint0, add_zero, hrot0] at hres
  exact sub_eq_zero.mp hres

/-- **Period-average identity**: if `w'(s) = L_{stdHopfMatrix ω}(w(s)) + h(s)` on `[0, T]` (`0 < ω`,
`0 ≤ T`) and `w 0 = 0`, `w T = 0`, then
`∫ s in 0..T, w s = (ω⁻¹ ^ 2) • prodMatrixCLM (stdHopfMatrix ω) (∫ s in 0..T, h s)`. -/
theorem integral_eq_of_hasDerivAt_stdHopfMatrix {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T)
    {w h : ℝ → ℝ × ℝ}
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (prodMatrixCLM (stdHopfMatrix ω) (w s) + h s) s)
    (hh : ContinuousOn h (Icc 0 T)) (hw0 : w 0 = 0) (hwT : w T = 0) :
    ∫ s in (0 : ℝ)..T, w s =
      (ω⁻¹ ^ 2) • prodMatrixCLM (stdHopfMatrix ω) (∫ s in (0 : ℝ)..T, h s) := by
  have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs ↦ (hw s hs).continuousAt.continuousWithinAt
  have hw_int : IntervalIntegrable w volume 0 T := hw_cont.intervalIntegrable_of_Icc hT
  have hh_int : IntervalIntegrable h volume 0 T := hh.intervalIntegrable_of_Icc hT
  have hL_cont : ContinuousOn (fun s ↦ prodMatrixCLM (stdHopfMatrix ω) (w s)) (Icc 0 T) :=
    (prodMatrixCLM (stdHopfMatrix ω)).continuous.comp_continuousOn hw_cont
  have hL_int : IntervalIntegrable (fun s ↦ prodMatrixCLM (stdHopfMatrix ω) (w s)) volume 0 T :=
    hL_cont.intervalIntegrable_of_Icc hT
  have hderiv : ∀ s ∈ uIcc 0 T,
      HasDerivAt w (prodMatrixCLM (stdHopfMatrix ω) (w s) + h s) s := fun s hs ↦ by
    rw [uIcc_of_le hT] at hs; exact hw s hs
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hL_int.add hh_int)
  rw [hwT, hw0, sub_zero,
    intervalIntegral.integral_add hL_int hh_int,
    (prodMatrixCLM (stdHopfMatrix ω)).intervalIntegral_comp_comm hw_int] at hint
  have hLw : prodMatrixCLM (stdHopfMatrix ω) (∫ s in (0 : ℝ)..T, w s) =
      -(∫ s in (0 : ℝ)..T, h s) := eq_neg_of_add_eq_zero_left hint
  have hsq : prodMatrixCLM (stdHopfMatrix ω)
        (prodMatrixCLM (stdHopfMatrix ω) (∫ s in (0 : ℝ)..T, w s)) =
      -(ω ^ 2) • (∫ s in (0 : ℝ)..T, w s) :=
    prodMatrixCLM_prodMatrixCLM_of_isHopfLinear (isHopfLinear_stdHopfMatrix hω) _
  rw [hLw, map_neg] at hsq
  have hinv := congrArg (fun v : ℝ × ℝ ↦ (-(ω ^ 2))⁻¹ • v) hsq.symm
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hω.ne')), one_smul] at hinv
  have hcoef : (-(ω ^ 2))⁻¹ = -(ω⁻¹ ^ 2) := by field_simp [hω.ne']
  rw [hinv, hcoef, neg_smul, smul_neg, neg_neg]

end RotationIntegratingFactor

/-! ### 2. Elementary Trigonometric Period Integrals -/

section TrigIntegrals

private lemma integral_zero_two_pi_eq_of_antideriv {f F : ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ x : ℝ, HasDerivAt F (f x) x) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), f u = F (2 * Real.pi) - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hf.intervalIntegrable _ _)

private lemma integral_cos_two_pi : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u = 0 := by
  rw [integral_zero_two_pi_eq_of_antideriv Real.continuous_cos Real.hasDerivAt_sin]
  simp

private lemma integral_sin_two_pi : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u = 0 := by
  rw [integral_zero_two_pi_eq_of_antideriv Real.continuous_sin fun x ↦
    (Real.hasDerivAt_cos x).fun_neg.congr_deriv (by ring)]
  simp

private lemma integral_cos_sq_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun u ↦ u / 2 + Real.sin u * Real.cos u / 2
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 2) u := fun u ↦ by
    have hd := ((hasDerivAt_id u).div_const 2).fun_add
      (((Real.hasDerivAt_sin u).fun_mul (Real.hasDerivAt_cos u)).div_const 2)
    refine hd.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq u
    linarith [hcs]
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.cos u ^ 2) hF]
  simp only [F]; simp

private lemma integral_sin_sq_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun u ↦ u / 2 - Real.sin u * Real.cos u / 2
  have hF : ∀ u : ℝ, HasDerivAt F (Real.sin u ^ 2) u := fun u ↦ by
    have hd := ((hasDerivAt_id u).div_const 2).fun_sub
      (((Real.hasDerivAt_sin u).fun_mul (Real.hasDerivAt_cos u)).div_const 2)
    refine hd.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq u
    linarith [hcs]
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.sin u ^ 2) hF]
  simp only [F]; simp

private lemma integral_cos_mul_sin_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u * Real.sin u = 0 := by
  let F : ℝ → ℝ := fun u ↦ -(Real.cos u ^ 2) / 2
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u * Real.sin u) u := fun u ↦ by
    have hd := (((Real.hasDerivAt_cos u).pow 2).fun_neg).div_const 2
    refine hd.congr_deriv ?_
    ring
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u * Real.sin u) hF]
  simp [F]

private lemma integral_cos_pow_three_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 3 = 0 := by
  let F : ℝ → ℝ := fun u ↦ Real.sin u - Real.sin u ^ 3 / 3
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 3) u := fun u ↦ by
    have hd := (Real.hasDerivAt_sin u).fun_sub (((Real.hasDerivAt_sin u).pow 3).div_const 3)
    refine hd.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq u
    linear_combination -Real.cos u * hcs
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.cos u ^ 3) hF]
  simp [F]

private lemma integral_sin_pow_three_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 3 = 0 := by
  let F : ℝ → ℝ := fun u ↦ -Real.cos u + Real.cos u ^ 3 / 3
  have hF : ∀ u : ℝ, HasDerivAt F (Real.sin u ^ 3) u := fun u ↦ by
    have hd := (Real.hasDerivAt_cos u).fun_neg.fun_add
      (((Real.hasDerivAt_cos u).pow 3).div_const 3)
    refine hd.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq u
    linear_combination -Real.sin u * hcs
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.sin u ^ 3) hF]
  simp [F]

private lemma integral_cos_sq_mul_sin_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 2 * Real.sin u = 0 := by
  let F : ℝ → ℝ := fun u ↦ -(Real.cos u ^ 3) / 3
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 2 * Real.sin u) u := fun u ↦ by
    have hd := (((Real.hasDerivAt_cos u).pow 3).fun_neg).div_const 3
    refine hd.congr_deriv ?_; ring
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u ^ 2 * Real.sin u) hF]
  simp [F]

private lemma integral_cos_mul_sin_sq_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u * Real.sin u ^ 2 = 0 := by
  let F : ℝ → ℝ := fun u ↦ Real.sin u ^ 3 / 3
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u * Real.sin u ^ 2) u := fun u ↦ by
    have hd := ((Real.hasDerivAt_sin u).pow 3).div_const 3
    refine hd.congr_deriv ?_; ring
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u * Real.sin u ^ 2) hF]
  simp [F]

private lemma integral_cos_pow_four_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 4 = 3 * Real.pi / 4 := by
  let F : ℝ → ℝ := fun u ↦
    3 / 8 * u + 1 / 4 * Real.sin u * Real.cos u ^ 3 + 3 / 8 * Real.sin u * Real.cos u
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 4) u := fun u ↦ by
    have hd := (((hasDerivAt_id u).const_mul (3 / 8 : ℝ)).fun_add
      ((((Real.hasDerivAt_sin u).const_mul (1 / 4 : ℝ)).fun_mul
        ((Real.hasDerivAt_cos u).pow 3)))).fun_add
      (((Real.hasDerivAt_sin u).const_mul (3 / 8 : ℝ)).fun_mul (Real.hasDerivAt_cos u))
    refine hd.congr_deriv ?_
    simp only [Pi.pow_apply]
    have hcs := Real.cos_sq_add_sin_sq u
    linear_combination -(3 / 8 + 3 / 4 * Real.cos u ^ 2) * hcs
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.cos u ^ 4) hF]
  simp only [F]; simp; ring

private lemma integral_sin_pow_four_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 4 = 3 * Real.pi / 4 := by
  let F : ℝ → ℝ := fun u ↦
    3 / 8 * u - 1 / 4 * Real.sin u ^ 3 * Real.cos u - 3 / 8 * Real.sin u * Real.cos u
  have hF : ∀ u : ℝ, HasDerivAt F (Real.sin u ^ 4) u := fun u ↦ by
    have hd := (((hasDerivAt_id u).const_mul (3 / 8 : ℝ)).fun_sub
      ((((Real.hasDerivAt_sin u).pow 3).const_mul (1 / 4 : ℝ)).fun_mul
        (Real.hasDerivAt_cos u))).fun_sub
      (((Real.hasDerivAt_sin u).const_mul (3 / 8 : ℝ)).fun_mul (Real.hasDerivAt_cos u))
    refine hd.congr_deriv ?_
    simp only [Pi.pow_apply]
    have hcs := Real.cos_sq_add_sin_sq u
    linear_combination -(3 / 8 + 3 / 4 * Real.sin u ^ 2) * hcs
  rw [integral_zero_two_pi_eq_of_antideriv (by fun_prop : Continuous fun u ↦ Real.sin u ^ 4) hF]
  simp only [F]; simp; ring

private lemma integral_cos_sq_mul_sin_sq_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 2 * Real.sin u ^ 2 = Real.pi / 4 := by
  let F : ℝ → ℝ := fun u ↦
    u / 8 - 1 / 8 * Real.sin u * Real.cos u * (Real.cos u ^ 2 - Real.sin u ^ 2)
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 2 * Real.sin u ^ 2) u := fun u ↦ by
    have hd := ((hasDerivAt_id u).div_const 8).fun_sub
      (((((Real.hasDerivAt_sin u).const_mul (1 / 8 : ℝ)).fun_mul
        (Real.hasDerivAt_cos u))).fun_mul
        (((Real.hasDerivAt_cos u).pow 2).fun_sub ((Real.hasDerivAt_sin u).pow 2)))
    refine hd.congr_deriv ?_
    dsimp only [Pi.pow_apply]
    have hcs : (Real.cos u ^ 2 + Real.sin u ^ 2) ^ 2 = 1 := by
      rw [Real.cos_sq_add_sin_sq u, one_pow]
    linear_combination -(1 / 8) * hcs
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u ^ 2 * Real.sin u ^ 2) hF]
  simp only [F]; simp; ring

private lemma integral_cos_pow_three_mul_sin_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 3 * Real.sin u = 0 := by
  let F : ℝ → ℝ := fun u ↦ -(Real.cos u ^ 4) / 4
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u ^ 3 * Real.sin u) u := fun u ↦ by
    have hd := (((Real.hasDerivAt_cos u).pow 4).fun_neg).div_const 4
    refine hd.congr_deriv ?_; ring
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u ^ 3 * Real.sin u) hF]
  simp [F]

private lemma integral_cos_mul_sin_pow_three_two_pi :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u * Real.sin u ^ 3 = 0 := by
  let F : ℝ → ℝ := fun u ↦ Real.sin u ^ 4 / 4
  have hF : ∀ u : ℝ, HasDerivAt F (Real.cos u * Real.sin u ^ 3) u := fun u ↦ by
    have hd := ((Real.hasDerivAt_sin u).pow 4).div_const 4
    refine hd.congr_deriv ?_; ring
  rw [integral_zero_two_pi_eq_of_antideriv
    (by fun_prop : Continuous fun u ↦ Real.cos u * Real.sin u ^ 3) hF]
  simp [F]

private lemma integral_period_rescaled {ω : ℝ} (hω : 0 < ω) (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), g (ω * t) =
      ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
  have h := intervalIntegral.integral_comp_mul_left g hω.ne' (a := 0) (b := 2 * Real.pi / ω)
  simpa only [mul_zero, mul_div_cancel₀ _ hω.ne', smul_eq_mul] using h

private lemma integral_add_cont {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (g₁ u + g₂ u) =
      (∫ u in (0 : ℝ)..(2 * Real.pi), g₁ u) + (∫ u in (0 : ℝ)..(2 * Real.pi), g₂ u) :=
  intervalIntegral.integral_add (hg₁.intervalIntegrable _ _) (hg₂.intervalIntegrable _ _)

private lemma integral_poly4_trig {ω : ℝ} (hω : 0 < ω)
    (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 c40 c31 c22 c13 c04 : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      (c00 +
        c10 * Real.cos (ω * t) + c01 * Real.sin (ω * t) +
        c20 * Real.cos (ω * t) ^ 2 + c11 * (Real.cos (ω * t) * Real.sin (ω * t)) +
          c02 * Real.sin (ω * t) ^ 2 +
        c30 * Real.cos (ω * t) ^ 3 + c21 * (Real.cos (ω * t) ^ 2 * Real.sin (ω * t)) +
          c12 * (Real.cos (ω * t) * Real.sin (ω * t) ^ 2) + c03 * Real.sin (ω * t) ^ 3 +
        c40 * Real.cos (ω * t) ^ 4 + c31 * (Real.cos (ω * t) ^ 3 * Real.sin (ω * t)) +
          c22 * (Real.cos (ω * t) ^ 2 * Real.sin (ω * t) ^ 2) +
          c13 * (Real.cos (ω * t) * Real.sin (ω * t) ^ 3) + c04 * Real.sin (ω * t) ^ 4) =
      (Real.pi / ω) * (2 * c00 + c20 + c02 + 3 / 4 * c40 + 1 / 4 * c22 + 3 / 4 * c04) := by
  let f : ℝ → ℝ := fun u ↦
    c00 +
      c10 * Real.cos u + c01 * Real.sin u +
      c20 * Real.cos u ^ 2 + c11 * (Real.cos u * Real.sin u) + c02 * Real.sin u ^ 2 +
      c30 * Real.cos u ^ 3 + c21 * (Real.cos u ^ 2 * Real.sin u) +
        c12 * (Real.cos u * Real.sin u ^ 2) + c03 * Real.sin u ^ 3 +
      c40 * Real.cos u ^ 4 + c31 * (Real.cos u ^ 3 * Real.sin u) +
        c22 * (Real.cos u ^ 2 * Real.sin u ^ 2) +
        c13 * (Real.cos u * Real.sin u ^ 3) + c04 * Real.sin u ^ 4
  change ∫ t in (0 : ℝ)..(2 * Real.pi / ω), f (ω * t) = _
  rw [integral_period_rescaled hω f]
  dsimp only [f]
  repeat rw [integral_add_cont (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi,
    integral_cos_mul_sin_two_pi, integral_sin_sq_two_pi, integral_cos_pow_three_two_pi,
    integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi,
    integral_sin_pow_three_two_pi, integral_cos_pow_four_two_pi,
    integral_cos_pow_three_mul_sin_two_pi, integral_cos_sq_mul_sin_sq_two_pi,
    integral_cos_mul_sin_pow_three_two_pi, integral_sin_pow_four_two_pi]
  ring

/-- **Matrix averaging over a full rotation period**: for any `2 × 2` real matrix `A₁`,
`(∫ s in 0..(2π / ω), rotApply (-ω * s) (prodMatrixCLM A₁ (cos(ωs), sin(ωs)))).1` equals
`(π / ω) * A₁.trace`. -/
theorem integral_rotApply_mul_rotApply {ω : ℝ} (hω : 0 < ω) (A₁ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi / ω),
        rotApply (-ω * s) (prodMatrixCLM A₁ (Real.cos (ω * s), Real.sin (ω * s)))).1 =
      (Real.pi / ω) * A₁.trace := by
  have hint_cont : Continuous (fun s : ℝ ↦
      rotApply (-ω * s) (prodMatrixCLM A₁ (Real.cos (ω * s), Real.sin (ω * s)))) := by
    fun_prop
  have hf := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (hint_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi / ω))
  simp only [ContinuousLinearMap.coe_fst'] at hf
  rw [← hf]
  have hpt : (fun s : ℝ ↦
      (rotApply (-ω * s) (prodMatrixCLM A₁ (Real.cos (ω * s), Real.sin (ω * s)))).1) =
      fun s ↦ 0 + 0 * Real.cos (ω * s) + 0 * Real.sin (ω * s) +
        A₁ 0 0 * Real.cos (ω * s) ^ 2 +
        (A₁ 0 1 + A₁ 1 0) * (Real.cos (ω * s) * Real.sin (ω * s)) +
        A₁ 1 1 * Real.sin (ω * s) ^ 2 +
        0 * Real.cos (ω * s) ^ 3 + 0 * (Real.cos (ω * s) ^ 2 * Real.sin (ω * s)) +
        0 * (Real.cos (ω * s) * Real.sin (ω * s) ^ 2) + 0 * Real.sin (ω * s) ^ 3 +
        0 * Real.cos (ω * s) ^ 4 + 0 * (Real.cos (ω * s) ^ 3 * Real.sin (ω * s)) +
        0 * (Real.cos (ω * s) ^ 2 * Real.sin (ω * s) ^ 2) +
        0 * (Real.cos (ω * s) * Real.sin (ω * s) ^ 3) + 0 * Real.sin (ω * s) ^ 4 := by
    funext s
    simp only [rotApply_def, prodMatrixCLM_apply, Real.cos_neg, Real.sin_neg, neg_mul,
      sub_neg_eq_add]
    ring
  rw [hpt, integral_poly4_trig hω, Matrix.trace_fin_two]
  ring

end TrigIntegrals

/-! ### 3. Second-Order Hopf Variation and Third-Order Period Integral -/

section HopfVariation

/-- Explicit `2π / ω`-periodic solution `u₂(t)` of the second-order Hopf variational ODE
`u₂'(t) = J₀ u₂(t) + B(u₁(t), u₁(t))` with `u₂(0) = 0`, where `u₁(t) = (cos(ωt), sin(ωt))` and
`B((x₁, y₁), (x₂, y₂)) = (F₂₀ x₁ x₂ + F₁₁(x₁ y₂ + x₂ y₁) + F₀₂ y₁ y₂, G₂₀ x₁ x₂ + ...)`. -/
def u2HopfSol (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t : ℝ) : ℝ × ℝ :=
  let c0x := -(G₂₀ + G₀₂) / (2 * ω)
  let c0y := (F₂₀ + F₀₂) / (2 * ω)
  let a2x := ((G₂₀ - G₀₂) / 2 - 2 * F₁₁) / (3 * ω)
  let a2y := -((F₂₀ - F₀₂) / 2 + 2 * G₁₁) / (3 * ω)
  let b2x := (2 * ((F₂₀ - F₀₂) / 2) + G₁₁) / (3 * ω)
  let b2y := (2 * ((G₂₀ - G₀₂) / 2) - F₁₁) / (3 * ω)
  let a1x := -(c0x + a2x)
  let a1y := -(c0y + a2y)
  (c0x + a1x * Real.cos (ω * t) - a1y * Real.sin (ω * t) +
      a2x * Real.cos (2 * (ω * t)) + b2x * Real.sin (2 * (ω * t)),
    c0y + a1y * Real.cos (ω * t) + a1x * Real.sin (ω * t) +
      a2y * Real.cos (2 * (ω * t)) + b2y * Real.sin (2 * (ω * t)))

theorem u2HopfSol_def (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t : ℝ) :
    u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t =
      let c0x := -(G₂₀ + G₀₂) / (2 * ω)
      let c0y := (F₂₀ + F₀₂) / (2 * ω)
      let a2x := ((G₂₀ - G₀₂) / 2 - 2 * F₁₁) / (3 * ω)
      let a2y := -((F₂₀ - F₀₂) / 2 + 2 * G₁₁) / (3 * ω)
      let b2x := (2 * ((F₂₀ - F₀₂) / 2) + G₁₁) / (3 * ω)
      let b2y := (2 * ((G₂₀ - G₀₂) / 2) - F₁₁) / (3 * ω)
      let a1x := -(c0x + a2x)
      let a1y := -(c0y + a2y)
      (c0x + a1x * Real.cos (ω * t) - a1y * Real.sin (ω * t) +
          a2x * Real.cos (2 * (ω * t)) + b2x * Real.sin (2 * (ω * t)),
        c0y + a1y * Real.cos (ω * t) + a1x * Real.sin (ω * t) +
          a2y * Real.cos (2 * (ω * t)) + b2y * Real.sin (2 * (ω * t))) := rfl

@[fun_prop] theorem continuous_u2HopfSol {α : Type*} [TopologicalSpace α]
    (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω : ℝ) {t : α → ℝ} (ht : Continuous t) :
    Continuous fun x ↦ u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω (t x) := by
  simp only [u2HopfSol_def]
  fun_prop

@[simp] theorem u2HopfSol_zero (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω : ℝ) :
    u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω 0 = (0, 0) := by
  ext <;> simp [u2HopfSol]

@[simp] theorem u2HopfSol_two_pi_div {ω : ℝ} (hω : ω ≠ 0) (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ : ℝ) :
    u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω (2 * Real.pi / ω) = (0, 0) := by
  have h1 : ω * (2 * Real.pi / ω) = 2 * Real.pi := mul_div_cancel₀ _ hω
  have hc4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [Real.cos_two_mul, Real.cos_two_pi]; norm_num
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [Real.sin_two_mul, Real.sin_two_pi]; norm_num
  ext <;> simp only [u2HopfSol, h1, Real.cos_two_pi, Real.sin_two_pi, hc4, hs4] <;> ring

/-- `u2HopfSol` satisfies `u₂'(t) = L_{stdHopfMatrix ω}(u₂(t)) + B(u₁(t), u₁(t))` identically. -/
theorem hasDerivAt_u2HopfSol {ω : ℝ} (hω : ω ≠ 0) (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ t : ℝ) :
    let u₁ : ℝ × ℝ := (Real.cos (ω * t), Real.sin (ω * t))
    let B : ℝ × ℝ :=
      (F₂₀ * u₁.1 ^ 2 + 2 * F₁₁ * (u₁.1 * u₁.2) + F₀₂ * u₁.2 ^ 2,
       G₂₀ * u₁.1 ^ 2 + 2 * G₁₁ * (u₁.1 * u₁.2) + G₀₂ * u₁.2 ^ 2)
    HasDerivAt (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω)
      (prodMatrixCLM (stdHopfMatrix ω) (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω t) + B) t := by
  intro u₁ B
  set c0x := -(G₂₀ + G₀₂) / (2 * ω)
  set c0y := (F₂₀ + F₀₂) / (2 * ω)
  set a2x := ((G₂₀ - G₀₂) / 2 - 2 * F₁₁) / (3 * ω)
  set a2y := -((F₂₀ - F₀₂) / 2 + 2 * G₁₁) / (3 * ω)
  set b2x := (2 * ((F₂₀ - F₀₂) / 2) + G₁₁) / (3 * ω)
  set b2y := (2 * ((G₂₀ - G₀₂) / 2) - F₁₁) / (3 * ω)
  set a1x := -(c0x + a2x)
  set a1y := -(c0y + a2y)
  have h1w : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h2w : HasDerivAt (fun s ↦ 2 * (ω * s)) (2 * ω) t := by
    simpa using h1w.const_mul 2
  have hc1 := h1w.cos
  have hs1 := h1w.sin
  have hc2 := h2w.cos
  have hs2 := h2w.sin
  have hx : HasDerivAt (fun s ↦ (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1)
      ((a1x * (-Real.sin (ω * t) * ω) - a1y * (Real.cos (ω * t) * ω)) +
        (a2x * (-Real.sin (2 * (ω * t)) * (2 * ω)) + b2x * (Real.cos (2 * (ω * t)) * (2 * ω))))
      t := by
    exact (((((hasDerivAt_const t c0x).fun_add (hc1.const_mul a1x)).fun_sub
      (hs1.const_mul a1y)).fun_add (hc2.const_mul a2x)).fun_add
      (hs2.const_mul b2x)).congr_deriv (by ring)
  have hy : HasDerivAt (fun s ↦ (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2)
      ((a1y * (-Real.sin (ω * t) * ω) + a1x * (Real.cos (ω * t) * ω)) +
        (a2y * (-Real.sin (2 * (ω * t)) * (2 * ω)) + b2y * (Real.cos (2 * (ω * t)) * (2 * ω))))
      t := by
    exact (((((hasDerivAt_const t c0y).fun_add (hc1.const_mul a1y)).fun_add
      (hs1.const_mul a1x)).fun_add (hc2.const_mul a2y)).fun_add
      (hs2.const_mul b2y)).congr_deriv (by ring)
  refine (hx.prodMk hy).congr_deriv ?_
  have hcos2 : Real.cos (2 * (ω * t)) = Real.cos (ω * t) ^ 2 - Real.sin (ω * t) ^ 2 := by
    rw [Real.cos_two_mul, show Real.sin (ω * t) ^ 2 = 1 - Real.cos (ω * t) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (ω * t)]]
    ring
  have hsin2 : Real.sin (2 * (ω * t)) = 2 * Real.sin (ω * t) * Real.cos (ω * t) :=
    Real.sin_two_mul (ω * t)
  have hsin_sq : Real.sin (ω * t) ^ 2 = 1 - Real.cos (ω * t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (ω * t)]
  ext
  · simp only [Prod.fst_add, prodMatrixCLM_apply, stdHopfMatrix_zero_zero,
      stdHopfMatrix_zero_one, zero_mul, zero_add, u2HopfSol]
    dsimp only [c0x, c0y, a2x, a2y, b2x, b2y, a1x, a1y, B, u₁]
    rw [hcos2, hsin2, hsin_sq]
    field_simp [hω]
    ring
  · simp only [Prod.snd_add, prodMatrixCLM_apply, stdHopfMatrix_one_zero,
      stdHopfMatrix_one_one, zero_mul, add_zero, u2HopfSol]
    dsimp only [c0x, c0y, a2x, a2y, b2x, b2y, a1x, a1y, B, u₁]
    rw [hcos2, hsin2, hsin_sq]
    field_simp [hω]
    ring

/-- **Third-order Hopf period integral**: integrating
`rotApply (-ω * s) (3 B(u₁, u₂) + C(u₁, u₁, u₁))` over `[0, 2π / ω]` has first coordinate
`(12 * π / ω) * Re(c₁)`. -/
theorem integral_hopf_third_variation_fst {ω : ℝ} (hω : 0 < ω)
    (F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ F₃₀ F₂₁ F₁₂ F₀₃ G₃₀ G₂₁ G₁₂ G₀₃ : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi / ω),
        rotApply (-ω * s)
          (3 • ((F₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
                  F₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                    Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
                  F₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2,
                G₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
                  G₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                    Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
                  G₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2) : ℝ × ℝ) +
            (F₃₀ * Real.cos (ω * s) ^ 3 + 3 * F₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
              3 * F₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + F₀₃ * Real.sin (ω * s) ^ 3,
             G₃₀ * Real.cos (ω * s) ^ 3 + 3 * G₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
              3 * G₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + G₀₃ * Real.sin (ω * s) ^ 3))).1 =
      (12 * Real.pi / ω) *
        ((1 / 16 : ℝ) * (F₃₀ + F₁₂ + G₂₁ + G₀₃) +
          (1 / (16 * ω)) * (F₁₁ * (F₂₀ + F₀₂) - G₁₁ * (G₂₀ + G₀₂) - F₂₀ * G₂₀ + F₀₂ * G₀₂)) := by
  have hint_cont : Continuous (fun s : ℝ ↦
      rotApply (-ω * s)
        (3 • ((F₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
                F₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                  Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
                F₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2,
              G₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
                G₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                  Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
                G₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2) : ℝ × ℝ) +
          (F₃₀ * Real.cos (ω * s) ^ 3 + 3 * F₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
            3 * F₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + F₀₃ * Real.sin (ω * s) ^ 3,
           G₃₀ * Real.cos (ω * s) ^ 3 + 3 * G₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
            3 * G₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + G₀₃ * Real.sin (ω * s) ^ 3))) := by
    dsimp only [u2HopfSol]; fun_prop
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (hint_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi / ω))
  simp only [ContinuousLinearMap.coe_fst'] at hcomm
  rw [← hcomm]
  set c0x := -(G₂₀ + G₀₂) / (2 * ω)
  set c0y := (F₂₀ + F₀₂) / (2 * ω)
  set a2x := ((G₂₀ - G₀₂) / 2 - 2 * F₁₁) / (3 * ω)
  set a2y := -((F₂₀ - F₀₂) / 2 + 2 * G₁₁) / (3 * ω)
  set b2x := (2 * ((F₂₀ - F₀₂) / 2) + G₁₁) / (3 * ω)
  set b2y := (2 * ((G₂₀ - G₀₂) / 2) - F₁₁) / (3 * ω)
  set a1x := -(c0x + a2x)
  set a1y := -(c0y + a2y)
  let p00 : ℝ := 0
  let p10 : ℝ := 0
  let p01 : ℝ := 0
  let p20 : ℝ := 3 * F₂₀ * (c0x - a2x) + 3 * F₁₁ * (c0y - a2y)
  let p11 : ℝ := 3 * F₁₁ * (c0x - a2x) + 3 * F₀₂ * (c0y - a2y) +
    3 * G₂₀ * (c0x - a2x) + 3 * G₁₁ * (c0y - a2y)
  let p02 : ℝ := 3 * G₁₁ * (c0x - a2x) + 3 * G₀₂ * (c0y - a2y)
  let p30 : ℝ := 3 * F₂₀ * a1x + 3 * F₁₁ * a1y
  let p21 : ℝ := -3 * F₂₀ * a1y + 6 * F₁₁ * a1x + 3 * F₀₂ * a1y +
    3 * G₂₀ * a1x + 3 * G₁₁ * a1y
  let p12 : ℝ := -3 * F₁₁ * a1y + 3 * F₀₂ * a1x - 3 * G₂₀ * a1y +
    6 * G₁₁ * a1x + 3 * G₀₂ * a1y
  let p03 : ℝ := -3 * G₁₁ * a1y + 3 * G₀₂ * a1x
  let p40 : ℝ := F₃₀ + 6 * F₂₀ * a2x + 6 * F₁₁ * a2y
  let p31 : ℝ := 3 * F₂₁ + G₃₀ + 6 * F₂₀ * b2x + 6 * F₁₁ * a2x + 6 * F₁₁ * b2y +
    6 * F₀₂ * a2y + 6 * G₂₀ * a2x + 6 * G₁₁ * a2y
  let p22 : ℝ := 3 * F₁₂ + 3 * G₂₁ + 6 * F₁₁ * b2x + 6 * F₀₂ * b2y +
    6 * G₂₀ * b2x + 6 * G₁₁ * a2x + 6 * G₁₁ * b2y + 6 * G₀₂ * a2y
  let p13 : ℝ := F₀₃ + 3 * G₁₂ + 6 * G₁₁ * b2x + 6 * G₀₂ * b2y
  let p04 : ℝ := G₀₃
  have hpt : (fun s : ℝ ↦ (rotApply (-ω * s)
      (3 • ((F₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
              F₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
              F₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2,
            G₂₀ * Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1 +
              G₁₁ * (Real.cos (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2 +
                Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).1) +
              G₀₂ * Real.sin (ω * s) * (u2HopfSol F₂₀ F₁₁ F₀₂ G₂₀ G₁₁ G₀₂ ω s).2) : ℝ × ℝ) +
        (F₃₀ * Real.cos (ω * s) ^ 3 + 3 * F₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
          3 * F₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + F₀₃ * Real.sin (ω * s) ^ 3,
         G₃₀ * Real.cos (ω * s) ^ 3 + 3 * G₂₁ * Real.cos (ω * s) ^ 2 * Real.sin (ω * s) +
          3 * G₁₂ * Real.cos (ω * s) * Real.sin (ω * s) ^ 2 + G₀₃ * Real.sin (ω * s) ^ 3))).1) =
      fun s ↦
        p00 +
        p10 * Real.cos (ω * s) + p01 * Real.sin (ω * s) +
        p20 * Real.cos (ω * s) ^ 2 + p11 * (Real.cos (ω * s) * Real.sin (ω * s)) +
          p02 * Real.sin (ω * s) ^ 2 +
        p30 * Real.cos (ω * s) ^ 3 + p21 * (Real.cos (ω * s) ^ 2 * Real.sin (ω * s)) +
          p12 * (Real.cos (ω * s) * Real.sin (ω * s) ^ 2) + p03 * Real.sin (ω * s) ^ 3 +
        p40 * Real.cos (ω * s) ^ 4 + p31 * (Real.cos (ω * s) ^ 3 * Real.sin (ω * s)) +
          p22 * (Real.cos (ω * s) ^ 2 * Real.sin (ω * s) ^ 2) +
          p13 * (Real.cos (ω * s) * Real.sin (ω * s) ^ 3) + p04 * Real.sin (ω * s) ^ 4 := by
    funext s
    simp only [rotApply_def, Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, u2HopfSol]
    have hcos2 : Real.cos (2 * (ω * s)) = 2 * Real.cos (ω * s) ^ 2 - 1 := Real.cos_two_mul (ω * s)
    have hsin2 : Real.sin (2 * (ω * s)) = 2 * Real.sin (ω * s) * Real.cos (ω * s) :=
      Real.sin_two_mul (ω * s)
    rw [hcos2, hsin2]
    dsimp only [p00, p10, p01, p20, p11, p02, p30, p21, p12, p03, p40, p31, p22, p13, p04]
    ring
  rw [hpt, integral_poly4_trig hω]
  dsimp only [p00, p20, p02, p40, p22, p04, c0x, c0y, a2x, a2y, b2x, b2y]
  field_simp [hω.ne']
  ring

end HopfVariation

end ODE

end
