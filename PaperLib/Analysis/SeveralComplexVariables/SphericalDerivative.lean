/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LogOneAddNormSq

/-!
# Spherical Derivative and Levi Form of `log (1 + ‖f‖²)`

This module introduces the spherical derivative `Complex.sphericalDeriv` of a scalar-valued
function on a complex normed space `E` and proves that it equals the supremum of the square root
of the Levi form `TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z` over unit tangent vectors.

## Main declarations

* `Complex.sphericalDeriv`, `Complex.sphericalDeriv_def`, `Complex.sphericalDeriv_nonneg`,
  `Complex.sphericalDeriv_eq_zero_iff`, `Complex.sphericalDeriv_pos_iff`,
  `Complex.sphericalDeriv_comp_affine`, `Complex.sphericalDeriv_complex_eq`: the spherical
  derivative `‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2)` and its complex-affine rescaling law.
* `Complex.re_leviForm_log_one_add_norm_sq_self`,
  `Complex.sqrt_re_leviForm_log_one_add_norm_sq`,
  `Complex.sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv`: Levi-form identity
  `L_z(log (1 + ‖f‖²), v) = ‖Df(z) v‖² / (1 + ‖f z‖²)²` and supremum formula
  `sup_{‖v‖ = 1} √L_z(log (1 + ‖f‖²), v) = f^♯(z)`.
* `Complex.re_leviForm_log_one_add_norm_sq_of_differentiableOn`,
  `Complex.sSup_sqrt_re_leviForm_log_one_add_norm_sq_of_differentiableOn`: finite-dimensional
  specializations for `DifferentiableOn ℂ f U`.
* `Complex.sphericalDeriv_finTwo_proj_zero`: nontriviality witness on `ℂ² =
  EuclideanSpace ℂ (Fin 2)`.

## References

* P. V. Dovbush, *Generalization of Lohwater-Pommerenke's Theorem*, arXiv:2303.10246 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped ComplexConjugate

namespace Complex

section SphericalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **spherical derivative** `f^♯(z)` of `f : E → ℂ` at `z`: the operator norm
`‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2)`. -/
noncomputable def sphericalDeriv (f : E → ℂ) (z : E) : ℝ :=
  ‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2)

theorem sphericalDeriv_def (f : E → ℂ) (z : E) :
    sphericalDeriv f z = ‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2) :=
  rfl

@[simp]
theorem sphericalDeriv_nonneg (f : E → ℂ) (z : E) : 0 ≤ sphericalDeriv f z := by
  rw [sphericalDeriv_def]
  positivity

theorem sphericalDeriv_eq_zero_iff (f : E → ℂ) (z : E) :
    sphericalDeriv f z = 0 ↔ fderiv ℂ f z = 0 := by
  have hden : (0 : ℝ) < 1 + ‖f z‖ ^ 2 := by positivity
  rw [sphericalDeriv_def, div_eq_zero_iff, or_iff_left hden.ne', norm_eq_zero]

theorem sphericalDeriv_pos_iff (f : E → ℂ) (z : E) :
    0 < sphericalDeriv f z ↔ fderiv ℂ f z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sphericalDeriv_nonneg f z), ne_comm, ne_eq,
    sphericalDeriv_eq_zero_iff]

/-- Complex-affine rescaling law: for `g(ζ) = f(z + ρ • ζ)` with `f` differentiable at
`z + ρ • ζ`, `g^♯(ζ) = ‖ρ‖ * f^♯(z + ρ • ζ)`. -/
theorem sphericalDeriv_comp_affine {f : E → ℂ} {z : E} (ρ : ℂ) {ζ : E}
    (hf : DifferentiableAt ℂ f (z + ρ • ζ)) :
    sphericalDeriv (fun w ↦ f (z + ρ • w)) ζ = ‖ρ‖ * sphericalDeriv f (z + ρ • ζ) := by
  have haff : HasFDerivAt (fun w : E ↦ z + ρ • w) (ρ • ContinuousLinearMap.id ℂ E) ζ := by
    simpa using ((hasFDerivAt_id ζ).const_smul ρ).const_add z
  have hcomp : HasFDerivAt (fun w ↦ f (z + ρ • w))
      ((fderiv ℂ f (z + ρ • ζ)).comp (ρ • ContinuousLinearMap.id ℂ E)) ζ :=
    hf.hasFDerivAt.comp ζ haff
  have hder : fderiv ℂ (fun w ↦ f (z + ρ • w)) ζ = ρ • fderiv ℂ f (z + ρ • ζ) := by
    rw [hcomp.fderiv]
    ext v
    simp
  rw [sphericalDeriv_def, sphericalDeriv_def, hder, norm_smul, mul_div_assoc]

/-- On `ℂ`, `Complex.sphericalDeriv f z` reduces to `‖deriv f z‖ / (1 + ‖f z‖ ^ 2)`. -/
theorem sphericalDeriv_complex_eq (f : ℂ → ℂ) (z : ℂ) :
    sphericalDeriv f z = ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) := by
  rw [sphericalDeriv_def, ← norm_deriv_eq_norm_fderiv]

end SphericalDerivative

section LeviFormIdentity

private lemma contDiffAt_real_log_one_add_norm_sq (u : ℂ) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) u := by
  have hnorm_sq : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa using (contDiff_id (𝕜 := ℝ) (E := ℂ)).norm_sq ℝ
  exact ((contDiffAt_const (c := (1 : ℝ))).add (hnorm_sq.contDiffAt (x := u))).log
    (by positivity)

private lemma re_leviForm_log_one_add_norm_sq_unit (u : ℂ) :
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) u 1 1).re =
      1 / (1 + ‖u‖ ^ 2) ^ 2 := by
  let ψ : ℂ → ℝ := fun w ↦ Real.log (1 + ‖w‖ ^ 2)
  have hψ : ContDiffAt ℝ 2 ψ u := contDiffAt_real_log_one_add_norm_sq u
  have hlap :=
    TauCeti.laplacian_log_one_add_norm_sq_of_analyticAt (analyticAt_id : AnalyticAt ℂ id u)
  have hdid : deriv (id : ℂ → ℂ) u = 1 := (hasDerivAt_id u).deriv
  simp only [id_eq, hdid, norm_one, one_pow, mul_one] at hlap
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) u :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap_eq : Laplacian.laplacian ψ u =
      fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) u 1 + fderiv ℝ (fun w ↦ fderiv ℝ ψ w I) u I :=
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd_diff
  have hderiv_apply (v : ℂ) :
      fderiv ℝ (fderiv ℝ ψ) u v v = fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) u v := by
    rw [fderiv_clm_apply hfd_diff (differentiableAt_const v)]
    simp
  rw [TauCeti.re_leviForm_apply, smul_eq_mul, mul_one, hderiv_apply 1, hderiv_apply I,
    ← hlap_eq, hlap]
  ring

private lemma re_leviForm_log_one_add_norm_sq_complex (u c : ℂ) :
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) u c c).re =
      ‖c‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 2 := by
  let L := TauCeti.leviForm (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) u
  have hc : c = c • (1 : ℂ) := (smul_eq_mul c 1 |>.trans (mul_one c)).symm
  have hL : L c c = (starRingEnd ℂ c * c) * L 1 1 := by
    conv_lhs => rw [hc]
    have h1 : L (c • 1) (c • 1) = c • L (c • 1) 1 := map_smul (L (c • 1)) c 1
    have h2 : L (c • 1) = starRingEnd ℂ c • L 1 := map_smulₛₗ L c 1
    rw [h1, h2, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hmul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    norm_cast
  rw [show (TauCeti.leviForm (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) u c c).re = (L c c).re from rfl,
    hL, hmul, Complex.re_ofReal_mul, re_leviForm_log_one_add_norm_sq_unit u]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Levi form of `log (1 + ‖f‖²)`**: for `f : E → ℂ` of complex class `C²` at `z`,
`(TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re =
  ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2`. -/
theorem re_leviForm_log_one_add_norm_sq_self {f : E → ℂ} {z : E} (hf : ContDiffAt ℂ 2 f z)
    (v : E) :
    (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re =
      ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 := by
  have hcomp := TauCeti.leviForm_comp_apply (contDiffAt_real_log_one_add_norm_sq (f z)) hf v v
  change (TauCeti.leviForm ((fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) ∘ f) z v v).re = _
  rw [hcomp]
  exact re_leviForm_log_one_add_norm_sq_complex (f z) (fderiv ℂ f z v)

/-- Square-root formula for the Levi form of `log (1 + ‖f‖²)`. -/
theorem sqrt_re_leviForm_log_one_add_norm_sq {f : E → ℂ} {z : E} (hf : ContDiffAt ℂ 2 f z)
    (v : E) :
    Real.sqrt (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re =
      ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) := by
  rw [re_leviForm_log_one_add_norm_sq_self hf v, ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (by positivity))]

/-- **Supremum Levi-form formula for the spherical derivative**: for any `f : E → ℂ` of complex
class `C²` at `z` in an arbitrary complex normed space `E`,
`sSup ((fun v ↦ Real.sqrt (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re) ''
  sphere 0 1) = sphericalDeriv f z`. -/
theorem sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv {f : E → ℂ} {z : E}
    (hf : ContDiffAt ℂ 2 f z) :
    sSup ((fun v ↦ Real.sqrt (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re) ''
        Metric.sphere (0 : E) 1) = sphericalDeriv f z := by
  have hcongr :
      (fun v ↦ Real.sqrt (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re) ''
          Metric.sphere (0 : E) 1 =
        (fun v ↦ ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2)) '' Metric.sphere (0 : E) 1 := by
    ext r
    simp only [mem_image]
    simp_rw [sqrt_re_leviForm_log_one_add_norm_sq hf]
  rw [hcongr, sphericalDeriv_def]
  let c : ℝ := 1 + ‖f z‖ ^ 2
  have hc : 0 < c := by positivity
  let S : Set ℝ := (fun v : E ↦ ‖fderiv ℂ f z v‖) '' Metric.sphere (0 : E) 1
  have hT : (fun v ↦ ‖fderiv ℂ f z v‖ / c) '' Metric.sphere (0 : E) 1 =
      (fun t : ℝ ↦ t / c) '' S := by
    rw [Set.image_image]
  have hsSup_S : sSup S = ‖fderiv ℂ f z‖ :=
    ContinuousLinearMap.sSup_sphere_eq_norm (fderiv ℂ f z)
  rw [hT, ← hsSup_S]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hbdd : BddAbove S := by
      refine ⟨‖fderiv ℂ f z‖, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
      simpa [hv1] using (fderiv ℂ f z).le_opNorm v
    have hbdd_div : BddAbove ((fun t : ℝ ↦ t / c) '' S) := by
      refine ⟨‖fderiv ℂ f z‖ / c, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact div_le_div_of_nonneg_right (hsSup_S ▸ le_csSup hbdd ht) hc.le
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact div_le_div_of_nonneg_right (le_csSup hbdd ht) hc.le
    · rw [div_le_iff₀ hc]
      refine csSup_le hS fun t ht ↦ ?_
      rw [← div_le_iff₀ hc]
      exact le_csSup hbdd_div (mem_image_of_mem _ ht)

/-- Specialization of `re_leviForm_log_one_add_norm_sq_self` to finite-dimensional domains. -/
theorem re_leviForm_log_one_add_norm_sq_of_differentiableOn [FiniteDimensional ℂ E] {U : Set E}
    {f : E → ℂ} {z : E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz : z ∈ U) (v : E) :
    (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re =
      ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 :=
  re_leviForm_log_one_add_norm_sq_self
    ((hf.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hz)) v

/-- Specialization of `sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv` to
finite-dimensional domains. -/
theorem sSup_sqrt_re_leviForm_log_one_add_norm_sq_of_differentiableOn [FiniteDimensional ℂ E]
    {U : Set E} {f : E → ℂ} {z : E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz : z ∈ U) :
    sSup ((fun v ↦ Real.sqrt (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re) ''
        Metric.sphere (0 : E) 1) = sphericalDeriv f z :=
  sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv
    ((hf.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hz))

end LeviFormIdentity

section Witness

/-- **Nontriviality witness for `Complex.sphericalDeriv`**: on `ℂ² = EuclideanSpace ℂ (Fin 2)`,
the first coordinate projection `z ↦ z 0` has spherical derivative `1` at the origin. -/
theorem sphericalDeriv_finTwo_proj_zero :
    sphericalDeriv (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) 0 = 1 := by
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hL : HasFDerivAt (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) L 0 := L.hasFDerivAt
  have hnorm : ‖L‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simpa [L] using PiLp.norm_apply_le v 0
    · have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
      have hle := L.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      simpa [L, he] using hle
  rw [sphericalDeriv_def, hL.fderiv, hnorm]
  simp

end Witness

end Complex
