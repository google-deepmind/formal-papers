module

public import PaperLib.Analysis.Distribution.SphereSingleLayer

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TestFunction.Convergence

/-!
# Radial Derivatives, Distributional Radial Operator, and Taylor Jet Extension

This module develops pointwise radial derivatives `TemperedDistribution.radialDeriv` and their
formal polar `L²` transpose `TemperedDistribution.radialDerivAdjoint`, the global origin-avoiding
distributional radial derivative `TemperedDistribution.sphereRadialDerivCLM` on `𝓢'(E, ℂ)`,
continuous linear radial Taylor jet extensions `SphereTestFunction.jetExtendWithCLM` and
`SphereTestFunction.jetExtendCLM`, and the smooth integral Taylor remainder
`TemperedDistribution.radialJetRemainder`.

## Main declarations

* `TemperedDistribution.radialDeriv`, `TemperedDistribution.radialDerivAdjoint`: pointwise radial
  directional derivative and formal `L²` transpose, ray-derivative identity, orthonormal-basis
  divergence formula, and telescope identity.
* `TemperedDistribution.originAvoidCutoff`, `TemperedDistribution.sphereRadialDerivCLM`,
  `TemperedDistribution.euclideanRadialDerivCLM`: origin-avoiding cutoff, basis-free and coordinate
  distributional radial derivatives, and spherical transpose pairing formulas.
* `SchwartzMap.radialDerivSphereRestrictCLM`, `SchwartzMap.radialDerivAdjointSphereRestrictCLM`,
  `SphereTestFunction.jetExtendWithCLM`, `SphereTestFunction.jetExtendCLM`,
  `TemperedDistribution.radialJetRemainder`: continuous linear radial jet restrictions, radial
  Taylor jet extensions, and integral Taylor remainder.

## References

* David Lee, *A generalized Liouville theorem via division*, arXiv:2607.00863 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Pointwise radial derivative and formal polar transpose -/

namespace TemperedDistribution
section RadialDeriv

/-- Pointwise radial directional derivative `fderiv ℝ f ξ (radialProj ξ)` on a real inner product
space `E` (taking value `0` at `ξ = 0`). -/
def radialDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℂ) (ξ : E) : ℂ :=
  fderiv ℝ f ξ (radialProj ξ)

/-- Definitional unfolding of `radialDeriv`. -/
theorem radialDeriv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℂ) (ξ : E) : radialDeriv f ξ = fderiv ℝ f ξ (radialProj ξ) := rfl

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
theorem radialDeriv_zero (f : E → ℂ) : radialDeriv f 0 = 0 := by
  have hrp0 : radialProj (0 : E) = 0 := by
    have h0 : ‖radialProj (0 : E)‖ = 0 := by
      have h : radialProj (0 : E) = ‖(0 : E)‖⁻¹ • (0 : E) := rfl
      rw [h, smul_zero, norm_zero]
    exact norm_eq_zero.mp h0
  rw [radialDeriv_def, hrp0, map_zero]

/-- At any point `u` on the unit sphere, `radialDeriv f u` evaluates `fderiv ℝ f u` at `u`. -/
theorem radialDeriv_of_mem_sphere (f : E → ℂ) {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) :
    radialDeriv f u = fderiv ℝ f u u := by rw [radialDeriv_def, radialProj_of_mem_sphere hu]

private theorem iterate_radialDeriv_congr_on_open {f g : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hfg : ∀ η ∈ U, f η = g η) (k : ℕ) :
    ∀ ξ ∈ U, (radialDeriv^[k] f) ξ = (radialDeriv^[k] g) ξ := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro ξ hξ
    have hev : (radialDeriv^[k] f) =ᶠ[𝓝 ξ] (radialDeriv^[k] g) :=
      Filter.eventually_of_mem (hU.mem_nhds hξ) ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', radialDeriv_def,
      radialDeriv_def, hev.fderiv_eq]

/-- Expansion of `radialDeriv f ξ` in any finite orthonormal basis `b` of `E` for `ξ ≠ 0` when `f`
is differentiable at `ξ`. -/
theorem radialDeriv_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℂ} {ξ : E} (hξ : ξ ≠ 0) (hf : DifferentiableAt ℝ f ξ) :
    radialDeriv f ξ = ∑ i : ι, ((⟪ξ, b i⟫ / ‖ξ‖ : ℝ) : ℂ) * fderiv ℝ f ξ (b i) := by
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hnormC : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  have h1 : lineDeriv ℝ f ξ (‖ξ‖ • radialProj ξ) = ((‖ξ‖ : ℝ) : ℂ) * radialDeriv f ξ := by
    rw [hf.lineDeriv_eq_fderiv, map_smul, Complex.real_smul, radialDeriv_def]
  have hrp : ‖ξ‖ • radialProj ξ = ξ := by
    have hdef : radialProj ξ = ‖ξ‖⁻¹ • ξ := rfl
    rw [hdef, smul_inv_smul₀ hnorm]
  have h2 : lineDeriv ℝ f ξ (‖ξ‖ • radialProj ξ) =
      ∑ i : ι, (⟪ξ, b i⟫ : ℂ) * fderiv ℝ f ξ (b i) := by
    rw [hrp, hf.lineDeriv_eq_fderiv]
    conv_lhs => arg 2; rw [← b.sum_repr ξ]
    simp [OrthonormalBasis.repr_apply_apply, map_sum, map_smul, Complex.real_smul,
      real_inner_comm]
  apply mul_left_cancel₀ hnormC; rw [← h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; field_simp [hnormC]

/-- Coordinate expansion of `radialDeriv f ξ` on `EuclideanSpace ℝ (Fin d)` for `ξ ≠ 0` and
`DifferentiableAt ℝ f ξ`. -/
theorem radialDeriv_euclidean_eq_sum {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) (hf : DifferentiableAt ℝ f ξ) :
    radialDeriv f ξ =
      ∑ j : Fin d, ((ξ j / ‖ξ‖ : ℝ) : ℂ) *
        fderiv ℝ f ξ (EuclideanSpace.single j (1 : ℝ)) := by
  rw [radialDeriv_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ) hξ hf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private theorem contDiffOn_norm_compl_zero : ContDiffOn ℝ ∞ (fun ξ : E ↦ ‖ξ‖) ({0}ᶜ) :=
  fun _ hξ ↦ (contDiffAt_norm ℝ hξ).contDiffWithinAt

/-- `radialDeriv` preserves `C^∞` regularity on `{0}ᶜ`. -/
theorem contDiffOn_radialDeriv {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) :
    ContDiffOn ℝ ∞ (radialDeriv f) ({0}ᶜ) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) ({0}ᶜ) :=
    (hf.fderivWithin isOpen_compl_singleton.uniqueDiffOn (m := ∞) le_rfl).congr fun η hη ↦
      (fderivWithin_of_isOpen isOpen_compl_singleton hη).symm
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℂ)).contDiff.contDiffOn.comp
    (hfd.prodMk contDiffOn_radialProj) (Set.mapsTo_univ _ _)

/-- Iterated `radialDeriv` preserves `C^∞` regularity on `{0}ᶜ`. -/
theorem contDiffOn_iterate_radialDeriv {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (radialDeriv^[k] f) ({0}ᶜ) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ']; exact contDiffOn_radialDeriv ih

/-- First-order ray-derivative identity: along `s ↦ s • u` with `u ∈ Metric.sphere 0 1` and
`0 < r`, `deriv (fun s ↦ f (s • u)) r = radialDeriv f (r • u)`. -/
theorem deriv_comp_smul_eq_radialDeriv {f : E → ℂ} {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f (r • u)) :
    deriv (fun s : ℝ ↦ f (s • u)) r = radialDeriv f (r • u) := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  have hproj : radialProj (r • u) = u := by
    have hdef : radialProj (r • u) = ‖r • u‖⁻¹ • (r • u) := rfl
    rw [hdef, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one, inv_smul_smul₀ hr.ne']
  have hd : deriv (fun s : ℝ ↦ f (s • u)) r = fderiv ℝ f (r • u) u := by
    simpa [Function.comp_def] using
      (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const u)).deriv
  rw [hd, radialDeriv_def, hproj]

/-- Iterated ray-derivative identity: for `u ∈ Metric.sphere 0 1`, `0 < r`, and
`ContDiffOn ℝ ∞ f ({0}ᶜ)`, `iteratedDeriv k (fun s ↦ f (s • u)) r = (radialDeriv^[k] f) (r • u)`. -/
theorem iteratedDeriv_comp_smul_eq_iterate_radialDeriv {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    iteratedDeriv k (fun s : ℝ ↦ f (s • u)) r = (radialDeriv^[k] f) (r • u) := by
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hev : (fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ f (t • u)) s) =ᶠ[𝓝 r]
        fun s : ℝ ↦ (radialDeriv^[k] f) (s • u) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ ih hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', hev.deriv_eq]
    refine deriv_comp_smul_eq_radialDeriv hu hr ?_
    exact ((contDiffOn_iterate_radialDeriv hf k).contDiffAt
      (isOpen_compl_singleton.mem_nhds (smul_ne_zero hr.ne' hu_ne))).differentiableAt (by simp)

end InnerProduct

/-- Formal polar `L²` transpose of `radialDeriv` on a real inner product space `E` (representing
the formal `L²` polar transpose when `E` is finite-dimensional), given by
`-radialDeriv f ξ - (((finrank ℝ E - 1) / ‖ξ‖ : ℝ) : ℂ) * f ξ`. -/
def radialDerivAdjoint (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℂ) (ξ : E) : ℂ :=
  -radialDeriv f ξ - ((((Module.finrank ℝ E : ℝ) - 1) / ‖ξ‖ : ℝ) : ℂ) * f ξ

/-- Definitional unfolding of `radialDerivAdjoint`. -/
theorem radialDerivAdjoint_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℂ) (ξ : E) :
    radialDerivAdjoint E f ξ =
      -radialDeriv f ξ - ((((Module.finrank ℝ E : ℝ) - 1) / ‖ξ‖ : ℝ) : ℂ) * f ξ := rfl

section Adjoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
theorem radialDerivAdjoint_zero (f : E → ℂ) : radialDerivAdjoint E f 0 = 0 := by
  simp [radialDerivAdjoint_def]

/-- `radialDerivAdjoint E` preserves `C^∞` regularity on `{0}ᶜ`. -/
theorem contDiffOn_radialDerivAdjoint {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) :
    ContDiffOn ℝ ∞ (radialDerivAdjoint E f) ({0}ᶜ) := by
  have hcoef : ContDiffOn ℝ ∞
      (fun ξ : E ↦ ((((Module.finrank ℝ E : ℝ) - 1) / ‖ξ‖ : ℝ) : ℂ)) ({0}ᶜ) := fun ξ hξ ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (contDiffAt_const.div (contDiffAt_norm ℝ hξ) (norm_ne_zero_iff.mpr hξ))).contDiffWithinAt
  exact (contDiffOn_radialDeriv hf).neg.sub (hcoef.mul hf)

/-- Iterated `radialDerivAdjoint E` preserves `C^∞` regularity on `{0}ᶜ`. -/
theorem contDiffOn_iterate_radialDerivAdjoint {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) (k : ℕ) :
    ContDiffOn ℝ ∞ ((radialDerivAdjoint E)^[k] f) ({0}ᶜ) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ']; exact contDiffOn_radialDerivAdjoint ih

private theorem hasFDerivAt_norm_inv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ξ : F} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun η : F ↦ ‖η‖⁻¹) (-(‖ξ‖ ^ 3)⁻¹ • innerSL ℝ ξ) ξ := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hrpow := Real.hasDerivAt_rpow_const (x := ‖ξ‖ ^ 2) (p := -(1 / 2 : ℝ))
    (Or.inl (pow_ne_zero 2 hpos.ne'))
  have hcomp :=
    (hrpow.comp_hasFDerivAt ξ (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η : F ↦ by
        change ‖η‖⁻¹ = (‖η‖ ^ 2) ^ (-(1 / 2 : ℝ))
        rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η),
          show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one])
  refine hcomp.congr_fderiv ?_; ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  have hpow3 : (‖ξ‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖ξ‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hpos.le,
      show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) - 1) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hpow3]; ring

/-- **Orthonormal-basis divergence formula** for `radialDerivAdjoint E`: for any orthonormal basis
`b` of `E`, `ξ ≠ 0`, and `DifferentiableAt ℝ f ξ`,
`radialDerivAdjoint E f ξ = -∑ i, fderiv ℝ (fun η ↦ (⟪η, b i⟫ / ‖η‖) * f η) ξ (b i)`. -/
theorem radialDerivAdjoint_eq_neg_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : E → ℂ} {ξ : E} (hξ : ξ ≠ 0)
    (hf : DifferentiableAt ℝ f ξ) :
    radialDerivAdjoint E f ξ =
      -∑ i : ι, fderiv ℝ (fun η : E ↦ ((⟪η, b i⟫ / ‖η‖ : ℝ) : ℂ) * f η) ξ (b i) := by
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  have hparseval : ∑ i : ι, ⟪ξ, b i⟫ ^ 2 = ‖ξ‖ ^ 2 := by
    calc ∑ i : ι, ⟪ξ, b i⟫ ^ 2
        = ∑ i : ι, ⟪ξ, b i⟫ * ⟪b i, ξ⟫ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) ξ, sq]
      _ = ⟪ξ, ξ⟫ := b.sum_inner_mul_inner ξ ξ
      _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  have hterm : ∀ i : ι,
      fderiv ℝ (fun η : E ↦ ((⟪η, b i⟫ / ‖η‖ : ℝ) : ℂ) * f η) ξ (b i) =
        (((‖ξ‖⁻¹ - (‖ξ‖ ^ 3)⁻¹ * ⟪ξ, b i⟫ ^ 2 : ℝ) : ℂ) * f ξ) +
          ((⟪ξ, b i⟫ / ‖ξ‖ : ℝ) : ℂ) * fderiv ℝ f ξ (b i) := by
    intro i
    have hinner : HasFDerivAt (fun η : E ↦ ⟪η, b i⟫) (innerSL ℝ (b i)) ξ := by
      convert (innerSL ℝ (b i)).hasFDerivAt using 1; ext η; exact real_inner_comm (b i) η
    have hci : HasFDerivAt (fun η : E ↦ ((⟪η, b i⟫ / ‖η‖ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp
          (⟪ξ, b i⟫ • (-(‖ξ‖ ^ 3)⁻¹ • innerSL ℝ ξ) + ‖ξ‖⁻¹ • innerSL ℝ (b i))) ξ :=
      (Complex.ofRealCLM.hasFDerivAt.comp ξ
        (hinner.mul (hasFDerivAt_norm_inv hξ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ by simp [div_eq_mul_inv])
    have hmul := hci.mul hf.hasFDerivAt
    have hfun : (fun η : E ↦ ((⟪η, b i⟫ / ‖η‖ : ℝ) : ℂ) * f η) =
        (fun η : E ↦ ((⟪η, b i⟫ / ‖η‖ : ℝ) : ℂ)) * f := rfl
    rw [hfun, hmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_mul_norm, b.norm_eq_one i, mul_one,
      smul_eq_mul]
    push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← radialDeriv_eq_sum_orthonormalBasis b hξ hf]
  have hsum_coef :
      (∑ i : ι, ((‖ξ‖⁻¹ - (‖ξ‖ ^ 3)⁻¹ * ⟪ξ, b i⟫ ^ 2 : ℝ) : ℂ)) =
        ((((Module.finrank ℝ E : ℝ) - 1) / ‖ξ‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hparseval, hcard]
    field_simp [hnorm]
  rw [hsum_coef, radialDerivAdjoint_def]; ring

/-- Euclidean coordinate divergence formula for `radialDerivAdjoint`:
`radialDerivAdjoint (EuclideanSpace ℝ (Fin d)) f ξ = -∑ j, ∂_{e_j} ((ξ_j / ‖ξ‖) * f ξ)`. -/
theorem radialDerivAdjoint_euclidean_eq_neg_sum {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0)
    (hf : DifferentiableAt ℝ f ξ) :
    radialDerivAdjoint (EuclideanSpace ℝ (Fin d)) f ξ =
      -∑ j : Fin d, fderiv ℝ (fun η : EuclideanSpace ℝ (Fin d) ↦
        ((η j / ‖η‖ : ℝ) : ℂ) * f η) ξ (EuclideanSpace.single j (1 : ℝ)) := by
  rw [radialDerivAdjoint_eq_neg_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ) hξ hf]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun η : EuclideanSpace ℝ (Fin d) ↦
      ((⟪η, EuclideanSpace.basisFun (Fin d) ℝ j⟫ / ‖η‖ : ℝ) : ℂ) * f η) =
      fun η ↦ ((η j / ‖η‖ : ℝ) : ℂ) * f η := by
    ext η; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [hfun, EuclideanSpace.basisFun_apply]

variable [FiniteDimensional ℝ E]

/-- **Radial telescope identity**: on a nontrivial finite-dimensional real inner product space `E`
of dimension `d = Module.finrank ℝ E`, for `ContDiffOn ℝ ∞ f ({0}ᶜ)`, `k : ℕ`, and `ξ ≠ 0`,
`(radialDerivAdjoint E)^[k] f ξ` equals
`(-1)^k * (‖ξ‖^(d - 1))⁻¹ * radialDeriv^[k] (‖·‖^(d - 1) * f) ξ`. -/
theorem iterate_radialDerivAdjoint_eq [Nontrivial E] {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ)) (k : ℕ) {ξ : E} (hξ : ξ ≠ 0) :
    (radialDerivAdjoint E)^[k] f ξ =
      (-1 : ℂ) ^ k * (((‖ξ‖ : ℝ) ^ (Module.finrank ℝ E - 1))⁻¹ : ℂ) *
        (radialDeriv^[k]
          (fun η : E ↦ (((‖η‖ : ℝ) ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ) * f η)) ξ := by
  let m : ℕ := Module.finrank ℝ E - 1
  have hm_cast : (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub Module.finrank_pos, Nat.cast_one]
  have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero.pow m)
  have hstep : ∀ {g : E → ℂ}, ContDiffOn ℝ ∞ g ({0}ᶜ) → ∀ {η : E}, η ≠ 0 →
      (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * radialDerivAdjoint E g η =
        -radialDeriv (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ) * g ζ) η := by
    intro g hg η hη
    let r : ℝ := ‖η‖; let u : E := radialProj η
    have hr : 0 < r := norm_pos_iff.mpr hη
    have hu : u ∈ Metric.sphere (0 : E) 1 := radialProj_mem_sphere hη
    have hru : r • u = η := by
      dsimp [r, u]
      have hdef : radialProj η = ‖η‖⁻¹ • η := rfl
      rw [hdef, smul_inv_smul₀ hr.ne']
    have hray := deriv_comp_smul_eq_radialDeriv hu hr
      (((hpow_smooth.mul hg).contDiffAt
        (isOpen_compl_singleton.mem_nhds (by rw [hru]; exact hη))).differentiableAt (by simp))
    have hcongr : (fun s : ℝ ↦ (((‖s • u‖ : ℝ) ^ m : ℝ) : ℂ) * g (s • u)) =ᶠ[𝓝 r]
        fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ) * g (s • u) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s (hs : 0 < s) ↦ by
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp hu, mul_one]
    have hd1 : HasDerivAt (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ))
        (((m : ℝ) * r ^ (m - 1) : ℝ) : ℂ) r :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pow m r)
    have hd2 : HasDerivAt (fun s : ℝ ↦ g (s • u)) (radialDeriv g η) r := by
      have hg_diff : DifferentiableAt ℝ g (r • u) :=
        (hg.contDiffAt (isOpen_compl_singleton.mem_nhds (by rw [hru]; exact hη))).differentiableAt
          (by simp)
      have h := hg_diff.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const u)
      have heq : fderiv ℝ g (r • u) u = radialDeriv g η := by
        have hp : radialProj (r • u) = u := by
          have hdef : radialProj (r • u) = ‖r • u‖⁻¹ • (r • u) := rfl
          rw [hdef, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu,
            mul_one, inv_smul_smul₀ hr.ne']
        rw [← hru, radialDeriv_def, hp]
      simpa [Function.comp_def, heq] using h
    have hmul_deriv : deriv (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ) * g (s • u)) r =
        (((m : ℝ) * r ^ (m - 1) : ℝ) : ℂ) * g η + ((r ^ m : ℝ) : ℂ) * radialDeriv g η := by
      have h := (hd1.mul hd2).deriv
      rwa [hru] at h
    rw [hru] at hray
    rw [← hray, hcongr.deriv_eq, hmul_deriv, radialDerivAdjoint_def, ← hm_cast]
    cases m with
    | zero => simp [r]
    | succ n =>
      push_cast [Nat.add_sub_cancel]
      change (r : ℂ) ^ (n + 1) * (-radialDeriv g η - (((n : ℂ) + 1) / (r : ℂ)) * g η) =
        -((((n : ℂ) + 1) * (r : ℂ) ^ n) * g η + (r : ℂ) ^ (n + 1) * radialDeriv g η)
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp [hrC]; ring
  let Ff : E → ℂ := fun ζ ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ) * f ζ
  have hind : ∀ j : ℕ, ∀ η : E, η ≠ 0 →
      (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * ((radialDerivAdjoint E)^[j] f η) =
        (-1 : ℂ) ^ j * (radialDeriv^[j] Ff) η := by
    intro j
    induction j with
    | zero => intro η _; simp [Ff]
    | succ j ih =>
      intro η hη
      rw [Function.iterate_succ_apply', hstep (contDiffOn_iterate_radialDerivAdjoint hf j) hη]
      have hloc := iterate_radialDeriv_congr_on_open isOpen_compl_singleton
        (fun ζ (hζ : ζ ≠ 0) ↦ ih ζ hζ) 1 η hη
      simp only [Function.iterate_one] at hloc; rw [hloc, radialDeriv_def]
      have hsmul : fderiv ℝ (fun ζ : E ↦ (-1 : ℂ) ^ j * (radialDeriv^[j] Ff) ζ) η (radialProj η) =
          (-1 : ℂ) ^ j * radialDeriv (radialDeriv^[j] Ff) η := by
        change fderiv ℝ (((-1 : ℂ) ^ j) • radialDeriv^[j] Ff) η (radialProj η) = _
        rw [fderiv_const_smul, smul_apply, smul_eq_mul, radialDeriv_def]
        exact ((contDiffOn_iterate_radialDeriv (hpow_smooth.mul hf) j).contDiffAt
          (isOpen_compl_singleton.mem_nhds hη)).differentiableAt (by simp)
      have hiter : radialDeriv (radialDeriv^[j] Ff) η = (radialDeriv^[j + 1] Ff) η :=
        (Function.iterate_succ_apply' radialDeriv j Ff).symm ▸ rfl
      rw [hsmul, hiter, pow_succ]; ring
  have hpow_ne : (((‖ξ‖ : ℝ) ^ m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero m (norm_ne_zero_iff.mpr hξ))
  apply mul_left_cancel₀ hpow_ne
  have h := hind k ξ hξ; dsimp only [Ff, m] at h hpow_ne ⊢
  rw [h]; push_cast at hpow_ne ⊢; field_simp [hpow_ne]

end Adjoint
end RadialDeriv
end TemperedDistribution

/-! ### Distributional radial derivative and multi-layer distributions -/

namespace TemperedDistribution
section OriginCutoff

/-- Smooth origin-avoiding weight `1 - b(ξ)` equal to `0` for `‖ξ‖ ≤ 1 / 8` and `1` for
`‖ξ‖ ≥ 1 / 4`. -/
def originAvoidCutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ξ : E) : ℝ :=
  1 - (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)) ξ

/-- Definitional unfolding of `TemperedDistribution.originAvoidCutoff`. -/
theorem originAvoidCutoff_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ξ : E) :
    originAvoidCutoff E ξ =
      1 - (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)) ξ := rfl

/-- `originAvoidCutoff E ξ = 0` whenever `‖ξ‖ ≤ 1 / 8`. -/
theorem originAvoidCutoff_eq_zero_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ : E} (hξ : ‖ξ‖ ≤ 1 / 8) :
    originAvoidCutoff E ξ = 0 := by
  rw [originAvoidCutoff_def, ContDiffBump.one_of_mem_closedBall _ (by simpa using hξ), sub_self]

/-- `originAvoidCutoff E ξ = 1` whenever `1 / 4 ≤ ‖ξ‖`. -/
theorem originAvoidCutoff_eq_one_of_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ : E} (hξ : 1 / 4 ≤ ‖ξ‖) :
    originAvoidCutoff E ξ = 1 := by
  rw [originAvoidCutoff_def, ContDiffBump.zero_of_le_dist _ (by simpa using hξ), sub_zero]

/-- `originAvoidCutoff E` is infinitely differentiable on any real inner product space `E`. -/
@[fun_prop]
theorem contDiff_originAvoidCutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (originAvoidCutoff E) :=
  contDiff_const.sub (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).contDiff

private theorem hasTemperateGrowth_originAvoid_inner_div_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    (fun ξ : E ↦ ((originAvoidCutoff E ξ * (⟪ξ, v⟫ / ‖ξ‖) : ℝ) : ℂ)).HasTemperateGrowth := by
  let f : E → ℝ := fun ξ ↦ originAvoidCutoff E ξ * (⟪ξ, v⟫ / ‖ξ‖)
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))
          fun η hη ↦ by
            dsimp [f]
            rw [originAvoidCutoff_eq_zero_of_norm_le (mem_ball_zero_iff.mp hη).le, zero_mul])
    · exact (contDiff_originAvoidCutoff E).contDiffAt.mul
        ((((innerSL ℝ v).contDiff.contDiffAt.congr_of_eventuallyEq
          (.of_forall fun η ↦ real_inner_comm v η))).div
          (contDiffAt_norm ℝ hξ) (norm_ne_zero_iff.mpr hξ))
  let m : E → ℝ := fun ξ ↦ ⟪ξ, v⟫ / ‖ξ‖
  have hm_smooth : ContDiffOn ℝ ∞ m ({0}ᶜ) := fun ξ hξ ↦
    ((((innerSL ℝ v).contDiff.contDiffAt.congr_of_eventuallyEq
      (.of_forall fun η ↦ real_inner_comm v η))).div
      (contDiffAt_norm ℝ hξ) (norm_ne_zero_iff.mpr hξ)).contDiffWithinAt
  have htg_real : f.HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le hf_smooth fun n ↦ ?_
    exact TauCeti.exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq (N := n) (d := 0) le_rfl
      (hf_smooth.of_le (mod_cast le_top)) (hm_smooth.of_le (mod_cast le_top))
      (fun t ht ξ _ ↦ by
        simp only [m, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le, zpow_zero,
          one_smul]; field_simp [ht.ne'])
      (R := 1 / 4) (fun ξ hξ ↦ by
        dsimp [f, m]; rw [originAvoidCutoff_eq_one_of_le_norm hξ.le, one_mul]) n le_rfl
  exact Complex.hasTemperateGrowth_ofReal.comp htg_real

end OriginCutoff
end TemperedDistribution

namespace SchwartzMap
open TemperedDistribution
section RadialCutoffOperators

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global smooth Schwartz radial derivative operator using `originAvoidCutoff E`. -/
def radialDerivCutoffCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ∑ i : Fin (Module.finrank ℝ E),
    (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦
      ((TemperedDistribution.originAvoidCutoff E ξ *
        (⟪ξ, stdOrthonormalBasis ℝ E i⟫ / ‖ξ‖) : ℝ) : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (stdOrthonormalBasis ℝ E i))

private theorem iterate_radialDerivCutoffCLM_eq_of_lt_norm (k : ℕ) (φ : 𝓢(E, ℂ)) :
    ∀ {ξ : E}, 1 / 4 < ‖ξ‖ →
      (((radialDerivCutoffCLM E) ^ k) φ : E → ℂ) ξ = (radialDeriv^[k] (φ : E → ℂ)) ξ := by
  induction k with
  | zero => intro ξ _; rfl
  | succ k ih =>
    intro ξ hξ; have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hξ
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    nth_rw 1 [radialDerivCutoffCLM]; rw [sum_apply, sum_apply]
    have hsum : (∑ i : Fin (Module.finrank ℝ E),
        ((SchwartzMap.smulLeftCLM ℂ (fun η : E ↦
          ((TemperedDistribution.originAvoidCutoff E η *
            (⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖) : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (stdOrthonormalBasis ℝ E i))
            (((radialDerivCutoffCLM E) ^ k) φ)) ξ) =
        ∑ i : Fin (Module.finrank ℝ E),
          ((⟪ξ, stdOrthonormalBasis ℝ E i⟫ / ‖ξ‖ : ℝ) : ℂ) *
            fderiv ℝ (radialDeriv^[k] (φ : E → ℂ)) ξ (stdOrthonormalBasis ℝ E i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
          (TemperedDistribution.hasTemperateGrowth_originAvoid_inner_div_norm _),
          TemperedDistribution.originAvoidCutoff_eq_one_of_le_norm hξ.le, one_mul, smul_eq_mul]
        congr 1; change (∂_{stdOrthonormalBasis ℝ E i} (((radialDerivCutoffCLM E) ^ k) φ)) ξ = _
        have hev : ((((radialDerivCutoffCLM E) ^ k) φ : 𝓢(E, ℂ)) : E → ℂ) =ᶠ[𝓝 ξ]
            radialDeriv^[k] (φ : E → ℂ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hξ)
            fun _ hη ↦ ih hη
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
    rw [hsum, ← radialDeriv_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E) hξ0
      (((contDiffOn_iterate_radialDeriv (φ.smooth ⊤).contDiffOn k).contDiffAt
        (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)),
      Function.iterate_succ_apply']

/-- Formal Schwartz transpose of `radialDerivCutoffCLM E`. -/
def radialDerivAdjointSchwartzCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  -(∑ i : Fin (Module.finrank ℝ E),
    (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) (stdOrthonormalBasis ℝ E i)).comp
      (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦
        ((TemperedDistribution.originAvoidCutoff E ξ *
          (⟪ξ, stdOrthonormalBasis ℝ E i⟫ / ‖ξ‖) : ℝ) : ℂ))))

private theorem iterate_radialDerivAdjointSchwartzCLM_eq_of_lt_norm (k : ℕ) (φ : 𝓢(E, ℂ)) :
    ∀ {ξ : E}, 1 / 4 < ‖ξ‖ →
      (((radialDerivAdjointSchwartzCLM E) ^ k) φ : E → ℂ) ξ =
        ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) ξ := by
  induction k with
  | zero => intro ξ _; rfl
  | succ k ih =>
    intro ξ hξ; have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hξ
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    nth_rw 1 [radialDerivAdjointSchwartzCLM]
    rw [neg_apply, neg_apply, sum_apply, sum_apply, Function.iterate_succ_apply',
      radialDerivAdjoint_eq_neg_sum_orthonormalBasis (stdOrthonormalBasis ℝ E) hξ0
        (((contDiffOn_iterate_radialDerivAdjoint (φ.smooth ⊤).contDiffOn k).contDiffAt
          (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp))]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ContinuousLinearMap.comp_apply]
    change (∂_{stdOrthonormalBasis ℝ E i}
      (SchwartzMap.smulLeftCLM ℂ (fun η : E ↦
        ((TemperedDistribution.originAvoidCutoff E η *
          (⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖) : ℝ) : ℂ))
        (((radialDerivAdjointSchwartzCLM E) ^ k) φ))) ξ = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hev : (SchwartzMap.smulLeftCLM ℂ (fun η : E ↦
          ((TemperedDistribution.originAvoidCutoff E η *
            (⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖) : ℝ) : ℂ))
          (((radialDerivAdjointSchwartzCLM E) ^ k) φ) : E → ℂ) =ᶠ[𝓝 ξ]
        fun η : E ↦ ((⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖ : ℝ) : ℂ) *
          ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) η := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with η hη
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (TemperedDistribution.hasTemperateGrowth_originAvoid_inner_div_norm _),
        TemperedDistribution.originAvoidCutoff_eq_one_of_le_norm hη.le, one_mul, ih hη, smul_eq_mul]
    rw [hev.fderiv_eq]

/-- Continuous `ℂ`-linear map sending `φ ∈ 𝓢(E, ℂ)` to the compactly supported Schwartz function
`ξ ↦ (sphereCutoff E ξ : ℂ) * ((radialDerivAdjoint E)^[k] φ) ξ`. -/
def sphereCutoffRadialDerivAdjointCLM (k : ℕ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (sphereCutoff E ξ : ℂ))).comp
    ((radialDerivAdjointSchwartzCLM E) ^ k)

@[simp, grind =]
theorem sphereCutoffRadialDerivAdjointCLM_apply (k : ℕ) (φ : 𝓢(E, ℂ)) (ξ : E) :
    sphereCutoffRadialDerivAdjointCLM E k φ ξ =
      (sphereCutoff E ξ : ℂ) * ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) ξ := by
  have htg : (fun η : E ↦ (sphereCutoff E η : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasCompactSupport_sphereCutoff.hasTemperateGrowth contDiff_sphereCutoff)
  rw [sphereCutoffRadialDerivAdjointCLM, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  by_cases hle : ‖ξ‖ ≤ 1 / 2
  · simp [sphereCutoff_eq_zero_of_norm_le hle]
  · rw [iterate_radialDerivAdjointSchwartzCLM_eq_of_lt_norm E k φ (by linarith [not_le.mp hle])]

variable {E}

/-- Continuous `ℂ`-linear restriction of `radialDeriv^[k] φ` to `Metric.sphere (0 : E) 1`. -/
def radialDerivSphereRestrictCLM (k : ℕ) : 𝓢(E, ℂ) →L[ℂ] SphereTestFunction E :=
  restrictToSphereCLM.comp ((radialDerivCutoffCLM E) ^ k)

@[simp, grind =]
theorem radialDerivSphereRestrictCLM_apply (k : ℕ) (φ : 𝓢(E, ℂ)) (u : Metric.sphere (0 : E) 1) :
    radialDerivSphereRestrictCLM k φ u = (radialDeriv^[k] (φ : E → ℂ)) u.val := by
  rw [radialDerivSphereRestrictCLM, ContinuousLinearMap.comp_apply, restrictToSphereCLM_apply,
    iterate_radialDerivCutoffCLM_eq_of_lt_norm E k φ
      (by have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property; linarith)]

/-- Continuous `ℂ`-linear restriction of `(radialDerivAdjoint E)^[k] φ` to `Metric.sphere 0 1`. -/
def radialDerivAdjointSphereRestrictCLM (k : ℕ) : 𝓢(E, ℂ) →L[ℂ] SphereTestFunction E :=
  restrictToSphereCLM.comp ((radialDerivAdjointSchwartzCLM E) ^ k)

@[simp, grind =]
theorem radialDerivAdjointSphereRestrictCLM_apply (k : ℕ) (φ : 𝓢(E, ℂ))
    (u : Metric.sphere (0 : E) 1) :
    radialDerivAdjointSphereRestrictCLM k φ u = ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) u.val := by
  rw [radialDerivAdjointSphereRestrictCLM, ContinuousLinearMap.comp_apply,
    restrictToSphereCLM_apply, iterate_radialDerivAdjointSchwartzCLM_eq_of_lt_norm E k φ
      (by have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property; linarith)]

end RadialCutoffOperators
end SchwartzMap

namespace TemperedDistribution
section SphereRadialDeriv

/-- Global continuous `ℂ`-linear distributional radial derivative on `𝓢'(E, ℂ)`, defined via the
smooth origin-avoiding weight `originAvoidCutoff E` by
`∑ i, smulLeftCLM ℂ (originAvoidCutoff E * (⟪·, e_i⟫ / ‖·‖)) ∘ ∂_{e_i}`. -/
def sphereRadialDerivCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  ∑ i : Fin (Module.finrank ℝ E),
    (smulLeftCLM ℂ (fun ξ : E ↦
      ((originAvoidCutoff E ξ * (⟪ξ, stdOrthonormalBasis ℝ E i⟫ / ‖ξ‖) : ℝ) : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, ℂ) (stdOrthonormalBasis ℝ E i))

/-- Definitional unfolding of `TemperedDistribution.sphereRadialDerivCLM`. -/
theorem sphereRadialDerivCLM_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    sphereRadialDerivCLM E =
      ∑ i : Fin (Module.finrank ℝ E),
        (smulLeftCLM ℂ (fun ξ : E ↦
          ((originAvoidCutoff E ξ * (⟪ξ, stdOrthonormalBasis ℝ E i⟫ / ‖ξ‖) : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, ℂ) (stdOrthonormalBasis ℝ E i)) := rfl

section Properties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sphereRadialDerivCLM_apply_eq_adjoint (T : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    sphereRadialDerivCLM E T φ = T (SchwartzMap.radialDerivAdjointSchwartzCLM E φ) := by
  rw [sphereRadialDerivCLM_def, SchwartzMap.radialDerivAdjointSchwartzCLM,
    sum_apply, sum_apply, neg_apply, map_neg, sum_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply, lineDerivOp_apply_apply]

private theorem iterate_sphereRadialDerivCLM_apply_eq_adjoint (k : ℕ) (T : 𝓢'(E, ℂ))
    (φ : 𝓢(E, ℂ)) :
    ((sphereRadialDerivCLM E)^[k] T) φ =
      T (((SchwartzMap.radialDerivAdjointSchwartzCLM E) ^ k) φ) := by
  induction k generalizing T φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, sphereRadialDerivCLM_apply_eq_adjoint, pow_succ',
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- `sphereRadialDerivCLM E` does not enlarge distributional support. -/
theorem dsupport_sphereRadialDerivCLM_subset (T : 𝓢'(E, ℂ)) :
    Distribution.dsupport (sphereRadialDerivCLM E T) ⊆ Distribution.dsupport T := by
  have hvan : Distribution.IsVanishingOn (sphereRadialDerivCLM E T) (Distribution.dsupport T)ᶜ := by
    intro φ hφ; rw [sphereRadialDerivCLM_apply_eq_adjoint]
    refine Distribution.TemperedDistribution.isVanishingOn_compl_dsupport T _ ?_
    refine (closure_minimal (fun ξ hξ ↦ ?_) isClosed_closure).trans hφ
    by_contra hnot
    have hev : (φ : E → ℂ) =ᶠ[𝓝 ξ] 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot)
        fun _ hη ↦ image_eq_zero_of_notMem_tsupport hη
    refine hξ ?_
    rw [SchwartzMap.radialDerivAdjointSchwartzCLM, neg_apply, neg_apply, sum_apply, sum_apply,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [ContinuousLinearMap.comp_apply]
    change (∂_{stdOrthonormalBasis ℝ E i} (SchwartzMap.smulLeftCLM ℂ (fun η : E ↦
      ((originAvoidCutoff E η * (⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖) : ℝ) : ℂ)) φ)) ξ = 0
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hev_i : (SchwartzMap.smulLeftCLM ℂ (fun η : E ↦
        ((originAvoidCutoff E η * (⟪η, stdOrthonormalBasis ℝ E i⟫ / ‖η‖) : ℝ) : ℂ)) φ :
        E → ℂ) =ᶠ[𝓝 ξ] (0 : E → ℂ) := by
      filter_upwards [hev] with η hη
      change _ = (0 : ℂ); have hη0 : φ η = 0 := hη
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_originAvoid_inner_div_norm _), hη0, smul_zero]
    rw [hev_i.fderiv_eq]; simp
  simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
    Distribution.isClosed_dsupport.isOpen_compl).mp hvan).symm.subset_compl_left

/-- Iterates of `sphereRadialDerivCLM E` do not enlarge distributional support. -/
theorem dsupport_iterate_sphereRadialDerivCLM_subset (k : ℕ) (T : 𝓢'(E, ℂ)) :
    Distribution.dsupport ((sphereRadialDerivCLM E)^[k] T) ⊆ Distribution.dsupport T := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact (dsupport_sphereRadialDerivCLM_subset _).trans ih

private theorem apply_eq_sphereCutoff_mul_of_dsupport_subset_annulus {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ {ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}) (ψ : 𝓢(E, ℂ)) :
    T ψ = T (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (sphereCutoff E ξ : ℂ)) ψ) := by
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let α : ℝ → ℝ := fun t ↦ 1 - t * b0 t
  have hα_smooth : ContDiff ℝ ∞ α := contDiff_const.sub (contDiff_id.mul b0.contDiff)
  have hα_lower : ∀ t : ℝ, 3 / 4 ≤ α t := fun t ↦ by
    by_cases ht : |t| < 1 / 4
    · have hb1 : b0 t ≤ 1 := b0.le_one
      have hb0 : 0 ≤ b0 t := b0.nonneg
      rw [abs_lt] at ht; dsimp [α]; nlinarith
    · have hb : b0 t = 0 := b0.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.mp ht)
      dsimp [α]; rw [hb]; linarith
  let Λ : ℝ → E → ℝ := fun t ξ ↦ sphereBump1D (1 + α t * (‖ξ‖ - 1))
  have hΛ_zero_in : ∀ t : ℝ, ∀ ξ : E, ‖ξ‖ ≤ 1 / 4 → Λ t ξ = 0 := fun t ξ hξ ↦ by
    have hαt := hα_lower t; refine sphereBump1D.zero_of_le_dist ?_
    rw [Real.dist_eq, show sphereBump1D.rOut = 1 / 2 by rfl]
    have hneg : α t * (‖ξ‖ - 1) ≤ -(9 / 16 : ℝ) := by nlinarith
    rw [show 1 + α t * (‖ξ‖ - 1) - 1 = α t * (‖ξ‖ - 1) by ring, abs_of_nonpos (by linarith)]
    linarith
  have hΛ_zero_out : ∀ t : ℝ, ∀ ξ : E, 3 ≤ ‖ξ‖ → Λ t ξ = 0 := fun t ξ hξ ↦ by
    have hαt := hα_lower t; refine sphereBump1D.zero_of_le_dist ?_
    rw [Real.dist_eq, show sphereBump1D.rOut = 1 / 2 by rfl]
    have hpos : (3 / 2 : ℝ) ≤ α t * (‖ξ‖ - 1) := by nlinarith
    rw [show 1 + α t * (‖ξ‖ - 1) - 1 = α t * (‖ξ‖ - 1) by ring, abs_of_nonneg (by linarith)]
    linarith
  have hΛ_smooth : ContDiff ℝ ∞ (fun q : ℝ × E ↦ Λ q.1 q.2) := by
    rw [contDiff_iff_contDiffAt]; rintro ⟨t₀, ξ₀⟩
    by_cases hξ₀ : ξ₀ = 0
    · subst hξ₀
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod (Metric.isOpen_ball (x := (0 : E)) (ε := 1 / 4))).mem_nhds
        ⟨trivial, Metric.mem_ball_self (by norm_num)⟩] with ⟨t, ξ⟩ hmem
      exact hΛ_zero_in t ξ (mem_ball_zero_iff.mp hmem.2).le
    · exact sphereBump1D.contDiff.contDiffAt.comp (t₀, ξ₀)
        (contDiffAt_const.add ((hα_smooth.contDiffAt.comp (t₀, ξ₀) contDiff_fst.contDiffAt).mul
          (((contDiffAt_norm ℝ hξ₀).comp (t₀, ξ₀) contDiff_snd.contDiffAt).sub contDiffAt_const)))
  let K : Set E := Metric.closedBall (0 : E) 3
  have hK : IsCompact K := isCompact_closedBall (0 : E) 3
  have hsupp_mul : ∀ (t : ℝ) (g : E → ℝ), Function.support (fun ξ : E ↦ Λ t ξ * g ξ) ⊆ K :=
    fun t g ξ hξ ↦ mem_closedBall_zero_iff.mpr <| by
      by_contra hlt; exact hξ (by
        change Λ t ξ * g ξ = 0; rw [hΛ_zero_out t ξ (not_le.mp hlt).le, zero_mul])
  let φRe : ℝ → 𝓓((⊤ : Opens E), ℝ) := fun t ↦
    ⟨fun ξ ↦ Λ t ξ * (ψ ξ).re, ((hΛ_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
        (mod_cast le_top)).mul (Complex.reCLM.contDiff.comp (ψ.smooth ⊤)),
      HasCompactSupport.of_support_subset_isCompact hK (hsupp_mul t _), fun _ _ ↦ trivial⟩
  let φIm : ℝ → 𝓓((⊤ : Opens E), ℝ) := fun t ↦
    ⟨fun ξ ↦ Λ t ξ * (ψ ξ).im, ((hΛ_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le
        (mod_cast le_top)).mul (Complex.imCLM.contDiff.comp (ψ.smooth ⊤)),
      HasCompactSupport.of_support_subset_isCompact hK (hsupp_mul t _), fun _ _ ↦ trivial⟩
  have hRe_cont : Continuous φRe :=
    TestFunction.continuous_of_contDiff_uncurry hK (fun _ _ ↦ trivial)
      (fun t ↦ closure_minimal (hsupp_mul t _) isClosed_closedBall)
      ((hΛ_smooth.of_le (mod_cast le_top)).mul
        (Complex.reCLM.contDiff.comp ((ψ.smooth ⊤).comp contDiff_snd)))
  have hIm_cont : Continuous φIm :=
    TestFunction.continuous_of_contDiff_uncurry hK (fun _ _ ↦ trivial)
      (fun t ↦ closure_minimal (hsupp_mul t _) isClosed_closedBall)
      ((hΛ_smooth.of_le (mod_cast le_top)).mul
        (Complex.imCLM.contDiff.comp ((ψ.smooth ⊤).comp contDiff_snd)))
  let F : ℝ → ℂ := fun t ↦
    toDistribution (⊤ : Opens E) T (φRe t) + Complex.I * toDistribution (⊤ : Opens E) T (φIm t)
  let ψΛ : ℝ → 𝓢(E, ℂ) := fun t ↦
    (HasCompactSupport.of_support_subset_isCompact hK fun ξ hξ ↦ mem_closedBall_zero_iff.mpr <| by
      by_contra hlt; exact hξ (by
        change (Λ t ξ : ℂ) * ψ ξ = 0
        rw [hΛ_zero_out t ξ (not_le.mp hlt).le, Complex.ofReal_zero, zero_mul])).toSchwartzMap
      (((Complex.ofRealCLM.contDiff.comp
        (hΛ_smooth.comp (contDiff_const.prodMk contDiff_id))).of_le (mod_cast le_top)).mul
        (ψ.smooth ⊤))
  have hF_eq_schwartz : ∀ t : ℝ, F t = T (ψΛ t) := fun t ↦ by
    dsimp only [F]
    rw [toDistribution_apply, toDistribution_apply, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext ξ
    simp only [add_apply, smul_apply, TestFunction.toSchwartzMapCLM_apply,
      TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      ψΛ, HasCompactSupport.toSchwartzMap_toFun, φRe, φIm, smul_eq_mul]
    change ((Λ t ξ * (ψ ξ).re : ℝ) : ℂ) + Complex.I * ((Λ t ξ * (ψ ξ).im : ℝ) : ℂ) =
      (Λ t ξ : ℂ) * ψ ξ
    calc ((Λ t ξ * (ψ ξ).re : ℝ) : ℂ) + Complex.I * ((Λ t ξ * (ψ ξ).im : ℝ) : ℂ)
        = (Λ t ξ : ℂ) * (((ψ ξ).re : ℂ) + ((ψ ξ).im : ℂ) * Complex.I) := by push_cast; ring
      _ = (Λ t ξ : ℂ) * ψ ξ := by rw [Complex.re_add_im]
  have hF_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 8), F t = T ψ := by
    rintro t ⟨ht0, ht1⟩; rw [hF_eq_schwartz t]
    have hb1 : b0 t = 1 := b0.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht1.le)
    have hαt : α t = 1 - t := by dsimp [α]; rw [hb1, mul_one]
    have h1mt : 0 < 1 - t := by linarith
    symm; refine apply_eq_apply_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const))
        continuous_const).mem_nhdsSet.mpr (hT.trans fun ξ hξ ↦ by
          change |‖ξ‖ - 1| < (1 / 4) / (1 - t)
          have hbound : |‖ξ‖ - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          exact hbound.trans_lt ((lt_div_iff₀ h1mt).mpr (by
            nlinarith [abs_nonneg (‖ξ‖ - 1)])))) fun ξ hξ ↦ ?_)
    dsimp only [ψΛ]; rw [HasCompactSupport.toSchwartzMap_toFun]
    have hΛ1 : Λ t ξ = 1 := sphereBump1D.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq,
        show 1 + α t * (‖ξ‖ - 1) - 1 = (1 - t) * (‖ξ‖ - 1) by rw [hαt]; ring,
        abs_mul, abs_of_pos h1mt, show sphereBump1D.rIn = 1 / 4 by rfl]
      exact ((lt_div_iff₀' h1mt).mp hξ).le)
    simp [hΛ1]
  have hF0 : F 0 = T (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (sphereCutoff E ξ : ℂ)) ψ) := by
    rw [hF_eq_schwartz 0]; congr 1; ext ξ
    have htg : (fun η : E ↦ (sphereCutoff E η : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        (hasCompactSupport_sphereCutoff.hasTemperateGrowth contDiff_sphereCutoff)
    dsimp only [ψΛ]
    rw [HasCompactSupport.toSchwartzMap_toFun, SchwartzMap.smulLeftCLM_apply_apply htg,
      smul_eq_mul]
    simp [Λ, α, sphereCutoff_def]
  have hF_cont : Continuous F :=
    ((toDistribution (⊤ : Opens E) T).continuous.comp hRe_cont).add
      (continuous_const.mul ((toDistribution (⊤ : Opens E) T).continuous.comp hIm_cont))
  have htend1 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto F (𝓝[>] 0) (𝓝 (T ψ)) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)) fun t ht ↦ (hF_pos t ht).symm)
  exact (tendsto_nhds_unique htend1 htend2).symm.trans hF0

/-- **Basis-free transpose pairing formula on the annulus**: whenever
`Distribution.dsupport T ⊆ {ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}`, `(sphereRadialDerivCLM E)^[k] T φ`
equals `T (SchwartzMap.sphereCutoffRadialDerivAdjointCLM E k φ)`. -/
theorem iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_annulus {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ {ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}) (k : ℕ)
    (φ : 𝓢(E, ℂ)) :
    ((sphereRadialDerivCLM E)^[k] T) φ =
      T (SchwartzMap.sphereCutoffRadialDerivAdjointCLM E k φ) := by
  rw [iterate_sphereRadialDerivCLM_apply_eq_adjoint,
    apply_eq_sphereCutoff_mul_of_dsupport_subset_annulus hT]; rfl

/-- First-order specialization of
`iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_annulus`. -/
theorem sphereRadialDerivCLM_apply_of_dsupport_subset_annulus {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ {ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}) (φ : 𝓢(E, ℂ)) :
    sphereRadialDerivCLM E T φ = T (SchwartzMap.sphereCutoffRadialDerivAdjointCLM E 1 φ) :=
  iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_annulus hT 1 φ

/-- **Basis-free transpose pairing formula on the unit sphere**: whenever
`Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1`, `(sphereRadialDerivCLM E)^[k] T φ` equals
`T (SchwartzMap.sphereCutoffRadialDerivAdjointCLM E k φ)`. -/
theorem iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_sphere {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1) (k : ℕ) (φ : 𝓢(E, ℂ)) :
    ((sphereRadialDerivCLM E)^[k] T) φ =
      T (SchwartzMap.sphereCutoffRadialDerivAdjointCLM E k φ) :=
  iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_annulus
    (hT.trans fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ; exact ⟨by linarith, by linarith⟩) k φ

/-- **Spherical transpose pairing for `SphereDistribution E`**: for any `S : SphereDistribution E`,
`k : ℕ`, and `φ : 𝓢(E, ℂ)`, `((sphereRadialDerivCLM E)^[k] S.toTemperedDistribution) φ` evaluates
`S` on the spherical restriction `SchwartzMap.radialDerivAdjointSphereRestrictCLM k φ` of
`(radialDerivAdjoint E)^[k] φ`. -/
theorem iterate_sphereRadialDerivCLM_toTemperedDistribution_apply (S : SphereDistribution E)
    (k : ℕ) (φ : 𝓢(E, ℂ)) :
    ((sphereRadialDerivCLM E)^[k] S.toTemperedDistribution) φ =
      S (SchwartzMap.radialDerivAdjointSphereRestrictCLM k φ) := by
  rw [iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_sphere
    S.dsupport_toTemperedDistribution_subset, SphereDistribution.toTemperedDistribution_apply]
  congr 1; ext ⟨u, hu⟩; simp [sphereCutoff_eq_one_of_mem_sphere hu]

/-- First-order specialization of `iterate_sphereRadialDerivCLM_toTemperedDistribution_apply`. -/
theorem sphereRadialDerivCLM_toTemperedDistribution_apply (S : SphereDistribution E)
    (φ : 𝓢(E, ℂ)) :
    sphereRadialDerivCLM E S.toTemperedDistribution φ =
      S (SchwartzMap.radialDerivAdjointSphereRestrictCLM 1 φ) :=
  iterate_sphereRadialDerivCLM_toTemperedDistribution_apply S 1 φ

/-- Standard-coordinate distributional radial derivative on `EuclideanSpace ℝ (Fin d)`, defined by
`∑ j : Fin d, smulLeftCLM ℂ (originAvoidCutoff * (ξ_j / ‖ξ‖)) ∘ ∂_{e_j}`. -/
def euclideanRadialDerivCLM (d : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ j : Fin d,
    (smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ * (ξ j / ‖ξ‖) : ℝ) : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)
        (EuclideanSpace.single j (1 : ℝ)))

/-- Definitional unfolding of `TemperedDistribution.euclideanRadialDerivCLM`. -/
theorem euclideanRadialDerivCLM_def (d : ℕ) :
    euclideanRadialDerivCLM d =
      ∑ j : Fin d,
        (smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ * (ξ j / ‖ξ‖) : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)
            (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- On `{ξ | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}`, `euclideanRadialDerivCLM d` coincides with
`sphereRadialDerivCLM (EuclideanSpace ℝ (Fin d))` to all orders `k`. -/
theorem iterate_euclideanRadialDerivCLM_eq_of_dsupport_subset_annulus {d : ℕ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hT : Distribution.dsupport T ⊆
      {ξ : EuclideanSpace ℝ (Fin d) | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}) (k : ℕ) :
    ((euclideanRadialDerivCLM d)^[k] T) =
      ((sphereRadialDerivCLM (EuclideanSpace ℝ (Fin d)))^[k] T) := by
  have hstep : ∀ {U : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)},
      Distribution.dsupport U ⊆
        {ξ : EuclideanSpace ℝ (Fin d) | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4} →
        euclideanRadialDerivCLM d U = sphereRadialDerivCLM (EuclideanSpace ℝ (Fin d)) U := by
    intro U hU; ext φ; rw [sphereRadialDerivCLM_apply_of_dsupport_subset_annulus hU]
    have hcoef_tg : ∀ j : Fin d,
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ *
            (ξ j / ‖ξ‖) : ℝ) : ℂ)).HasTemperateGrowth := by
      intro j
      have hinner : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ * (ξ j / ‖ξ‖) : ℝ) : ℂ)) =
          fun ξ ↦ ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ *
            (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ / ‖ξ‖) : ℝ) : ℂ) := by
        ext ξ; simp [EuclideanSpace.inner_single_right]
      rw [hinner]
      exact hasTemperateGrowth_originAvoid_inner_div_norm (EuclideanSpace.single j (1 : ℝ))
    let Aeucl : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := -∑ j : Fin d,
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) (EuclideanSpace.single j (1 : ℝ))
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) ξ * (ξ j / ‖ξ‖) : ℝ) : ℂ)) φ)
    have hpair : euclideanRadialDerivCLM d U φ = U Aeucl := by
      rw [euclideanRadialDerivCLM_def, sum_apply, sum_apply]
      dsimp [Aeucl]; rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [lineDerivOp_apply_apply]
    rw [hpair, apply_eq_sphereCutoff_mul_of_dsupport_subset_annulus hU]; congr 1; ext ξ
    have htg_sc : (fun η : EuclideanSpace ℝ (Fin d) ↦
        (sphereCutoff (EuclideanSpace ℝ (Fin d)) η : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        (hasCompactSupport_sphereCutoff.hasTemperateGrowth contDiff_sphereCutoff)
    rw [SchwartzMap.smulLeftCLM_apply_apply htg_sc,
      SchwartzMap.sphereCutoffRadialDerivAdjointCLM_apply, smul_eq_mul, Function.iterate_one]
    by_cases hle : ‖ξ‖ ≤ 1 / 2
    · simp [sphereCutoff_eq_zero_of_norm_le hle]
    · have hlt : 1 / 4 < ‖ξ‖ := by linarith [not_le.mp hle]
      have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hlt
      congr 1; dsimp [Aeucl]
      rw [neg_apply, sum_apply, radialDerivAdjoint_euclidean_eq_neg_sum hξ0 (φ.differentiableAt)]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (SchwartzMap.smulLeftCLM ℂ (fun η : EuclideanSpace ℝ (Fin d) ↦
          ((originAvoidCutoff (EuclideanSpace ℝ (Fin d)) η * (η j / ‖η‖) : ℝ) : ℂ)) φ :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 ξ]
          fun η : EuclideanSpace ℝ (Fin d) ↦ ((η j / ‖η‖ : ℝ) : ℂ) * φ η := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with η hη
        rw [SchwartzMap.smulLeftCLM_apply_apply (hcoef_tg j),
          originAvoidCutoff_eq_one_of_le_norm hη.le, one_mul, smul_eq_mul]
      change (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
        (EuclideanSpace.single j (1 : ℝ)) _) ξ = _
      rw [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hstep ((dsupport_iterate_sphereRadialDerivCLM_subset k T).trans hT)

end Properties
end SphereRadialDeriv
end TemperedDistribution

/-! ### Radial Taylor jet extension and integral Taylor remainder -/

section SharedHelpers

private theorem iteratedDeriv_ofReal_comp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv m f) t :=
      (hf.differentiable_iteratedDeriv m (by
        exact_mod_cast (ENat.natCast_lt_top m : (m : ℕ∞) < ⊤))).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

private theorem iteratedDeriv_sub_one_pow_complex (m k : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ ((s - 1 : ℂ) ^ k)) t =
      ((k.descFactorial m : ℂ) * (t - 1 : ℂ) ^ (k - m)) := by
  have hreal : (fun s : ℝ ↦ ((s - 1 : ℂ) ^ k)) =
      fun s : ℝ ↦ (((s - 1) ^ k : ℝ) : ℂ) := by ext s; push_cast; rfl
  have hf : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - 1) ^ k) := (contDiff_id.sub contDiff_const).pow k
  rw [hreal, iteratedDeriv_ofReal_comp_eq hf m t]
  have hsub : iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ k) t =
      (k.descFactorial m : ℝ) * (t - 1) ^ (k - m) := by
    have h1 := congrFun (iteratedDeriv_comp_sub_const (f := fun u : ℝ ↦ u ^ k) (n := m) (s := 1)) t
    change iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ k) t =
      iteratedDeriv m (fun u : ℝ ↦ u ^ k) (t - 1) at h1
    rw [h1]
    exact iteratedDeriv_pow k m
  rw [hsub]; push_cast; rfl

private theorem iteratedDeriv_sub_one_pow_div_factorial_one (j k : ℕ) :
    iteratedDeriv j (fun s : ℝ ↦ (((s - 1) ^ k / k.factorial : ℝ) : ℂ)) 1 =
      if j = k then 1 else 0 := by
  have hfun : (fun s : ℝ ↦ (((s - 1) ^ k / k.factorial : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((s - 1 : ℂ) ^ k) / (k.factorial : ℂ) := by ext s; push_cast; rfl
  rw [hfun, iteratedDeriv_div_const, iteratedDeriv_sub_one_pow_complex]
  have hsub0 : ((1 : ℝ) : ℂ) - 1 = 0 := by norm_num
  rw [hsub0]
  by_cases hjk : j = k
  · subst hjk; simp [Nat.descFactorial_self, Nat.factorial_ne_zero j]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]


namespace SphereTestFunction
open TemperedDistribution
section JetExtend

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Cutoff radial Taylor monomial `ξ ↦ ((‖ξ‖ - 1)^k / k!)` localized away from `0` and `∞`. -/
def cutoffRadialMonomial {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) (k : ℕ) : E → ℂ :=
  let r : ℝ := Classical.choose
    (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 fun h0 ↦ (hΛ.2.2.1 h0).2 rfl)
  have hr : 0 < r := (Classical.choose_spec
    (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 fun h0 ↦ (hΛ.2.2.1 h0).2 rfl)).1
  let bIn : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let bOut : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  fun ξ ↦ ((bOut ξ * (1 - bIn ξ) * ((‖ξ‖ - 1) ^ k / k.factorial) : ℝ) : ℂ)

private theorem hasTemperateGrowth_cutoffRadialMonomial {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (k : ℕ) : (cutoffRadialMonomial hΛ k).HasTemperateGrowth := by
  let h0 : (0 : E) ∉ tsupport Λ := fun h0 ↦ (hΛ.2.2.1 h0).2 rfl
  let r : ℝ := Classical.choose (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0)
  have hr : 0 < r :=
    (Classical.choose_spec (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0)).1
  let bIn : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let bOut : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let g : E → ℝ := fun ξ ↦ bOut ξ * (1 - bIn ξ) * ((‖ξ‖ - 1) ^ k / k.factorial)
  have hg_comp : HasCompactSupport g := bOut.hasCompactSupport.mono fun ξ hξ h0' ↦
    hξ (by dsimp [g]; rw [h0', zero_mul, zero_mul])
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds 0 (show (0 : ℝ) < r / 4 by positivity)] with η hη
      have hb1 : bIn η = 1 := bIn.one_of_mem_closedBall (Metric.ball_subset_closedBall hη)
      dsimp [g]; rw [hb1, sub_self, mul_zero, zero_mul]
    · exact (bOut.contDiff.contDiffAt.mul (contDiffAt_const.sub bIn.contDiff.contDiffAt)).mul
        ((((contDiffAt_norm ℝ hξ).sub contDiffAt_const).pow k).div_const _)
  exact Complex.hasTemperateGrowth_ofReal.comp (hg_comp.hasTemperateGrowth hg_smooth)

private theorem cutoffRadialMonomial_eq_on_tsupport {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (k : ℕ) {ξ : E} (hξ : ξ ∈ tsupport Λ) :
    cutoffRadialMonomial hΛ k ξ = (((‖ξ‖ - 1) ^ k / k.factorial : ℝ) : ℂ) := by
  let h0 : (0 : E) ∉ tsupport Λ := fun h0 ↦ (hΛ.2.2.1 h0).2 rfl
  let hspec := Classical.choose_spec (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0)
  let r : ℝ := Classical.choose (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0)
  let bIn : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by linarith [hspec.1], by linarith [hspec.1]⟩
  let bOut : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  have hlt2 : ‖ξ‖ < 2 := mem_ball_zero_iff.mp (hΛ.2.2.1 hξ).1
  have hge_r : r ≤ ‖ξ‖ := by
    by_contra hlt; exact hspec.2 (mem_ball_zero_iff.mpr (not_le.mp hlt)) hξ
  have hbOut : bOut ξ = 1 := bOut.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hlt2.le)
  have hbIn : bIn ξ = 0 := bIn.zero_of_le_dist (by
    rw [dist_zero_right]; change r / 2 ≤ ‖ξ‖; linarith [hspec.1])
  change ((bOut ξ * (1 - bIn ξ) * ((‖ξ‖ - 1) ^ k / k.factorial) : ℝ) : ℂ) = _
  rw [hbOut, hbIn, sub_zero, mul_one, one_mul]

/-- Continuous `ℂ`-linear radial Taylor jet extension
`(Fin (N + 1) → SphereTestFunction E) →L[ℂ] 𝓢(E, ℂ)` associated with an admissible sphere cutoff
`Λ`, mapping `τ` to `ξ ↦ ∑ k, ((‖ξ‖ - 1)^k / k!) * extendWithCLM hΛ (τ k) ξ`. -/
def jetExtendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) (N : ℕ) :
    (Fin (N + 1) → SphereTestFunction E) →L[ℂ] 𝓢(E, ℂ) :=
  ∑ k : Fin (N + 1),
    (SchwartzMap.smulLeftCLM ℂ (cutoffRadialMonomial hΛ k.val)).comp
      ((extendWithCLM hΛ).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) ↦ SphereTestFunction E) k))

@[simp, grind =]
theorem jetExtendWithCLM_apply {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) (N : ℕ)
    (τ : Fin (N + 1) → SphereTestFunction E) (ξ : E) :
    jetExtendWithCLM hΛ N τ ξ =
      ∑ k : Fin (N + 1), (((‖ξ‖ - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) *
        extendWithCLM hΛ (τ k) ξ := by
  rw [jetExtendWithCLM, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoffRadialMonomial hΛ k.val),
    smul_eq_mul]
  by_cases hξ : ξ ∈ tsupport Λ
  · rw [cutoffRadialMonomial_eq_on_tsupport hΛ k.val hξ]
  · have hzero : extendWithCLM hΛ (τ k) ξ = 0 := by
      rw [extendWithCLM_apply]
      exact image_eq_zero_of_notMem_tsupport
        fun hm ↦ hξ (tsupport_sphereRadialExtend_subset Λ (τ k) hm)
    simp [hzero]

/-- Canonical radial Taylor jet extension `(Fin (N + 1) → SphereTestFunction E) →L[ℂ] 𝓢(E, ℂ)`
formed with `sphereCutoff E`. -/
def jetExtendCLM (N : ℕ) : (Fin (N + 1) → SphereTestFunction E) →L[ℂ] 𝓢(E, ℂ) :=
  jetExtendWithCLM isSphereCutoff_sphereCutoff N

/-- Definitional unfolding of `SphereTestFunction.jetExtendCLM`. -/
theorem jetExtendCLM_def (N : ℕ) :
    jetExtendCLM (E := E) N = jetExtendWithCLM isSphereCutoff_sphereCutoff N := rfl

@[simp, grind =]
theorem jetExtendCLM_apply (N : ℕ) (τ : Fin (N + 1) → SphereTestFunction E) (ξ : E) :
    jetExtendCLM N τ ξ =
      ∑ k : Fin (N + 1), (((‖ξ‖ - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * extendCLM (τ k) ξ :=
  jetExtendWithCLM_apply isSphereCutoff_sphereCutoff N τ ξ

/-- **Spherical jet reproduction**: if an admissible sphere cutoff `Λ` equals `1` on a
neighborhood of `Metric.sphere 0 1`, then `(radialDeriv^[j] (jetExtendWithCLM hΛ N τ)) u =
τ ⟨j, hj⟩ ⟨u, hu⟩` for all `j ≤ N` and `u ∈ Metric.sphere 0 1`. -/
theorem iterate_radialDeriv_jetExtendWithCLM_of_mem_sphere {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (hΛ_nhds : Λ =ᶠ[𝓝ˢ (Metric.sphere (0 : E) 1)] 1) (N : ℕ)
    (τ : Fin (N + 1) → SphereTestFunction E) {j : ℕ} (hj : j < N + 1) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) :
    (radialDeriv^[j] (jetExtendWithCLM hΛ N τ : E → ℂ)) u = τ ⟨j, hj⟩ ⟨u, hu⟩ := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
    ((jetExtendWithCLM hΛ N τ).smooth ⊤).contDiffOn hu j one_pos
  rw [one_smul] at hray
  rw [← hray]
  have hnhds_u : Λ =ᶠ[𝓝 u] 1 := hΛ_nhds.filter_mono (nhds_le_nhdsSet hu)
  have hsmul_cont : ContinuousAt (fun s : ℝ ↦ s • u) 1 :=
    (continuousAt_id.smul continuousAt_const).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hev_ray : (fun s : ℝ ↦ jetExtendWithCLM hΛ N τ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ ∑ k : Fin (N + 1),
        (((s - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩ := by
    have hsmul1 : (fun s : ℝ ↦ s • u) 1 = u := one_smul ℝ u
    filter_upwards [isOpen_Ioi.mem_nhds one_pos, hsmul_cont.eventually (hsmul1 ▸ hnhds_u)] with
      s (hs : 0 < s) hΛs
    rw [jetExtendWithCLM_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsu_ne : s • u ≠ 0 := smul_ne_zero hs.ne' hu_ne
    have hsu_norm : ‖s • u‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
    have hΛ1 : Λ (s • u) = 1 := hΛs
    rw [hsu_norm, extendWithCLM_apply, sphereRadialExtend_of_ne Λ (τ k) hsu_ne, hΛ1,
      Complex.ofReal_one, one_mul]
    congr 2; ext; dsimp; rw [hsu_norm, inv_smul_smul₀ hs.ne']
  rw [hev_ray.iteratedDeriv_eq j]
  have hsum_deriv : ∀ (s : Finset (Fin (N + 1))),
      iteratedDeriv j (fun r : ℝ ↦ ∑ k ∈ s,
        (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) 1 =
      ∑ k ∈ s, iteratedDeriv j
        (fun r : ℝ ↦ (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hf : ContDiff ℝ ∞ (fun r : ℝ ↦
          (((r - 1) ^ a.val / a.val.factorial : ℝ) : ℂ) * τ a ⟨u, hu⟩) :=
        (Complex.ofRealCLM.contDiff.comp
          (((contDiff_id.sub contDiff_const).pow a.val).div_const _)).mul contDiff_const
      have hg : ContDiff ℝ ∞ (fun r : ℝ ↦
          ∑ k ∈ s, (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) :=
        ContDiff.sum fun k _ ↦ (Complex.ofRealCLM.contDiff.comp
          (((contDiff_id.sub contDiff_const).pow k.val).div_const _)).mul contDiff_const
      have hadd := iteratedDeriv_add (x := 1) (n := j)
        (hf.contDiffAt.of_le (mod_cast le_top)) (hg.contDiffAt.of_le (mod_cast le_top))
      have hsum_fun : (fun r : ℝ ↦ (((r - 1) ^ a.val / a.val.factorial : ℝ) : ℂ) * τ a ⟨u, hu⟩ +
          ∑ k ∈ s, (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) =
          (fun r : ℝ ↦ (((r - 1) ^ a.val / a.val.factorial : ℝ) : ℂ) * τ a ⟨u, hu⟩) +
          (fun r : ℝ ↦ ∑ k ∈ s, (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) := rfl
      rw [hsum_fun, hadd, ih]
  rw [hsum_deriv Finset.univ]
  have hterm : ∀ k : Fin (N + 1),
      iteratedDeriv j (fun r : ℝ ↦ (((r - 1) ^ k.val / k.val.factorial : ℝ) : ℂ) * τ k ⟨u, hu⟩) 1 =
        if k = ⟨j, hj⟩ then τ k ⟨u, hu⟩ else 0 := by
    intro k; rw [iteratedDeriv_mul_const_field, iteratedDeriv_sub_one_pow_div_factorial_one]
    by_cases hk : k = ⟨j, hj⟩
    · subst hk; simp
    · have hne : j ≠ k.val := fun heq ↦ hk (Fin.ext heq.symm)
      simp [hk, hne]
  simp_rw [hterm]; simp

/-- Canonical cutoff specialization of `iterate_radialDeriv_jetExtendWithCLM_of_mem_sphere`. -/
theorem iterate_radialDeriv_jetExtendCLM_of_mem_sphere (N : ℕ)
    (τ : Fin (N + 1) → SphereTestFunction E) {j : ℕ} (hj : j < N + 1) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) :
    (radialDeriv^[j] (jetExtendCLM N τ : E → ℂ)) u = τ ⟨j, hj⟩ ⟨u, hu⟩ := by
  refine iterate_radialDeriv_jetExtendWithCLM_of_mem_sphere isSphereCutoff_sphereCutoff ?_ N τ hj hu
  refine Filter.eventuallyEq_of_mem
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhdsSet.mpr fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩)
    fun ξ hξ ↦ sphereCutoff_eq_one_of_norm_mem_Icc hξ.1.le hξ.2.le

@[simp]
theorem radialDerivSphereRestrictCLM_jetExtendCLM (N : ℕ)
    (τ : Fin (N + 1) → SphereTestFunction E) (k : Fin (N + 1)) :
    SchwartzMap.radialDerivSphereRestrictCLM k.val (jetExtendCLM N τ) = τ k := by
  ext ⟨u, hu⟩; rw [SchwartzMap.radialDerivSphereRestrictCLM_apply]
  exact iterate_radialDeriv_jetExtendCLM_of_mem_sphere N τ k.isLt hu

end JetExtend
end SphereTestFunction
end SharedHelpers

namespace TemperedDistribution
section RadialJetRemainder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integral radial Taylor remainder of order `N` for `φ : 𝓢(E, ℂ)` away from `0`:
`(1 / N.factorial : ℂ) * ∫ t in 0..1, ((1 - t)^N : ℝ) • (radialDeriv^[N + 1] φ)
(((1 - t) + t * ‖ξ‖) • radialProj ξ)`. -/
def radialJetRemainder (N : ℕ) (φ : 𝓢(E, ℂ)) (ξ : E) : ℂ :=
  (1 / N.factorial : ℂ) *
    ∫ t in (0 : ℝ)..1,
      ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] (φ : E → ℂ))
        (((1 - t) + t * ‖ξ‖) • radialProj ξ)

/-- Definitional unfolding of `radialJetRemainder`. -/
theorem radialJetRemainder_def (N : ℕ) (φ : 𝓢(E, ℂ)) (ξ : E) :
    radialJetRemainder N φ ξ =
      (1 / N.factorial : ℂ) *
        ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] (φ : E → ℂ))
            (((1 - t) + t * ‖ξ‖) • radialProj ξ) := rfl

/-- `radialJetRemainder N φ` is infinitely differentiable on `{0}ᶜ`. -/
theorem contDiffOn_radialJetRemainder (N : ℕ) (φ : 𝓢(E, ℂ)) :
    ContDiffOn ℝ ∞ (radialJetRemainder N φ) ({0}ᶜ) := by
  let S : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Set.uIcc (0 : ℝ) 1
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hr : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ radialProj p.1) S :=
    contDiffOn_radialProj.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hnorm_fst : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ ‖p.1‖) S :=
    contDiffOn_norm_compl_zero.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hγ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ ((1 - p.2) + p.2 * ‖p.1‖) • radialProj p.1) S :=
    ((contDiff_const.sub contDiff_snd).contDiffOn.add
      (contDiff_snd.contDiffOn.mul hnorm_fst)).smul hr
  have hmaps : Set.MapsTo (fun p : E × ℝ ↦ ((1 - p.2) + p.2 * ‖p.1‖) • radialProj p.1)
      S ({0}ᶜ) := by
    rintro ⟨ξ, t⟩ ⟨hξ, ht⟩; rw [huIcc] at ht
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hcoef_pos : 0 < (1 - t) + t * ‖ξ‖ := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · linarith
      · linarith [sub_pos.mpr ht1, mul_nonneg ht.1 hξ_pos.le]
    exact smul_ne_zero hcoef_pos.ne' fun h0 ↦ by
      have := radialProj_mem_sphere hξ; rw [h0] at this; simp at this
  have hker : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun (ξ : E) (t : ℝ) ↦
      ((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] (φ : E → ℂ))
        (((1 - t) + t * ‖ξ‖) • radialProj ξ)) S :=
    ((((contDiff_const.sub contDiff_snd).pow N).contDiffOn).smul
      ((contDiffOn_iterate_radialDeriv (φ.smooth ⊤).contDiffOn (N + 1)).comp hγ hmaps)).of_le
      (by simp)
  exact contDiffOn_const.mul (hker.parametric_intervalIntegral isOpen_compl_singleton)

private theorem taylor_unit_interval_integral {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (N : ℕ) :
    h 1 - ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k h 0 =
      (1 / N.factorial : ℂ) * ∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • iteratedDeriv (N + 1) h t := by
  have htaylor := taylor_integral_remainder (f := h) (x := 1) (x₀ := 0) (n := N)
    ((hh.of_le (mod_cast le_top : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn)
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  rw [taylor_within_apply] at htaylor
  have hsum : (∑ k ∈ Finset.range (N + 1),
      (((k.factorial : ℝ)⁻¹ * (1 - 0) ^ k) •
        iteratedDerivWithin k h (Set.uIcc 0 1) 0)) =
      ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k h 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_zero, one_pow, mul_one,
      iteratedDerivWithin_eq_iteratedDeriv hu (hh.contDiffAt.of_le (mod_cast le_top))
        (Set.left_mem_uIcc), Complex.real_smul]
    push_cast; rfl
  have hint : (∫ t in (0 : ℝ)..1,
      (((1 - t) ^ N / (N.factorial : ℝ)) •
        iteratedDerivWithin (N + 1) h (Set.uIcc 0 1) t)) =
      (1 / N.factorial : ℂ) *
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • iteratedDeriv (N + 1) h t := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (((1 - t) ^ N / (N.factorial : ℝ)) •
          iteratedDerivWithin (N + 1) h (Set.uIcc 0 1) t) =
        (1 / N.factorial : ℂ) * (((1 - t) ^ N : ℝ) • iteratedDeriv (N + 1) h t) := by
      intro t ht
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hh.contDiffAt.of_le (mod_cast le_top)) ht,
        Complex.real_smul, Complex.real_smul]
      push_cast; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rwa [hsum, hint] at htaylor

/-- **Integral radial Taylor remainder formula**: when `E` is finite-dimensional, for any
admissible sphere cutoff `Λ` (`IsSphereCutoff Λ`), `N : ℕ`, `φ : 𝓢(E, ℂ)`, and nonzero `ξ` with
`Λ ξ = 1`, `φ ξ - jetExtendWithCLM hΛ N (fun k ↦ radialDerivSphereRestrictCLM k.1 φ) ξ =
((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ`. -/
theorem sub_jetExtendWithCLM_eq_norm_sub_one_pow_mul [FiniteDimensional ℝ E] {Λ : E → ℝ}
    (hΛ : IsSphereCutoff Λ) (N : ℕ) (φ : 𝓢(E, ℂ)) {ξ : E} (hξ : ξ ≠ 0) (hΛξ : Λ ξ = 1) :
    φ ξ - SphereTestFunction.jetExtendWithCLM hΛ N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) ξ =
      ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ := by
  let r : ℝ := ‖ξ‖; let u : E := radialProj ξ
  have hr : 0 < r := norm_pos_iff.mpr hξ
  have hu : u ∈ Metric.sphere (0 : E) 1 := radialProj_mem_sphere hξ
  have hru : r • u = ξ := by
    dsimp [r, u]
    have hdef : radialProj ξ = ‖ξ‖⁻¹ • ξ := rfl
    rw [hdef, smul_inv_smul₀ hr.ne']
  let g : ℝ → ℂ := fun s ↦ φ (s • u)
  have hg_smooth : ContDiff ℝ ∞ g := (φ.smooth ⊤).comp (contDiff_id.smul contDiff_const)
  let h : ℝ → ℂ := fun t ↦ g (1 + (r - 1) * t)
  have hh_smooth : ContDiff ℝ ∞ h :=
    hg_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hh_deriv : ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m h t = ((r - 1 : ℝ) : ℂ) ^ m * iteratedDeriv m g (1 + (r - 1) * t) := by
    intro m; induction m with
    | zero => intro t; simp [h]
    | succ m ih =>
      intro t; rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field]
      have hd : HasDerivAt (fun s : ℝ ↦ iteratedDeriv m g (1 + (r - 1) * s))
          (deriv (iteratedDeriv m g) (1 + (r - 1) * t) * (r - 1)) t := by
        have hg_m : DifferentiableAt ℝ (iteratedDeriv m g) (1 + (r - 1) * t) :=
          (hg_smooth.differentiable_iteratedDeriv m (by
            exact_mod_cast (ENat.natCast_lt_top m : (m : ℕ∞) < ⊤))).differentiableAt
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (r - 1) * s) (r - 1) t :=
          (((hasDerivAt_id t).const_mul (r - 1)).const_add 1).congr_deriv (by ring)
        have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv m g (1 + (r - 1) * s))
            ((deriv (iteratedDeriv m g) (1 + (r - 1) * t)) * ((r - 1 : ℝ) : ℂ)) t := by
          have hc : HasDerivAt ((iteratedDeriv m g) ∘ (fun s : ℝ ↦ 1 + (r - 1) * s))
              ((r - 1) • deriv (iteratedDeriv m g) (1 + (r - 1) * t)) t :=
            HasDerivAt.scomp t hg_m.hasDerivAt hlin
          exact hc.congr_deriv (by rw [Complex.real_smul, mul_comm])
        simpa using hcomp
      rw [hd.deriv, ← iteratedDeriv_succ, pow_succ]; push_cast; ring
  have htaylor := taylor_unit_interval_integral hh_smooth N
  have hh1 : h 1 = φ ξ := by dsimp [h, g]; rw [mul_one, add_sub_cancel, hru]
  have hsum_eq : (∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k h 0) =
      SphereTestFunction.jetExtendWithCLM hΛ N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) ξ := by
    rw [SphereTestFunction.jetExtendWithCLM_apply, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k h 0) (N + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hh_deriv k.val 0, mul_zero, add_zero,
      iteratedDeriv_comp_smul_eq_iterate_radialDeriv (φ.smooth ⊤).contDiffOn hu k.val one_pos,
      one_smul, SphereTestFunction.extendWithCLM_apply, sphereRadialExtend_of_ne Λ _ hξ, hΛξ,
      Complex.ofReal_one, one_mul, SchwartzMap.radialDerivSphereRestrictCLM_apply]
    dsimp [r, u]
    have hproj_eq : (⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩ : Metric.sphere (0 : E) 1) =
        ⟨radialProj ξ, hu⟩ := by ext; rfl
    change _ = _ * (radialDeriv^[k.val] (⇑φ)) (⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩ :
      Metric.sphere (0 : E) 1).val
    rw [hproj_eq]; push_cast; ring
  have hint_eq : (1 / N.factorial : ℂ) *
      (∫ t in (0 : ℝ)..1, ((1 - t) ^ N : ℝ) • iteratedDeriv (N + 1) h t) =
      ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (((1 - t) ^ N : ℝ) • iteratedDeriv (N + 1) h t) =
        ((r - 1 : ℝ) : ℂ) ^ (N + 1) *
          (((1 - t) ^ N : ℝ) • (radialDeriv^[N + 1] (φ : E → ℂ))
            (((1 - t) + t * r) • u)) := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + (r - 1) * t := by
        rw [show 1 + (r - 1) * t = (1 - t) + t * r by ring]
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · linarith
        · linarith [sub_pos.mpr ht1, mul_nonneg ht.1 hr.le]
      rw [hh_deriv (N + 1) t,
        iteratedDeriv_comp_smul_eq_iterate_radialDeriv (φ.smooth ⊤).contDiffOn hu (N + 1) hpos,
        show 1 + (r - 1) * t = (1 - t) + t * r by ring, Complex.real_smul, Complex.real_smul]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      radialJetRemainder_def]
    dsimp [r, u]; ring
  rwa [hh1, hsum_eq, hint_eq] at htaylor

/-- Canonical cutoff specialization of `sub_jetExtendWithCLM_eq_norm_sub_one_pow_mul` on
`{ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}`. -/
theorem sub_jetExtendCLM_eq_norm_sub_one_pow_mul [FiniteDimensional ℝ E] (N : ℕ) (φ : 𝓢(E, ℂ))
    {ξ : E} (h₁ : 3 / 4 ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 5 / 4) :
    φ ξ - SphereTestFunction.jetExtendCLM N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) ξ =
      ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ :=
  sub_jetExtendWithCLM_eq_norm_sub_one_pow_mul isSphereCutoff_sphereCutoff N φ
    (fun h0 ↦ by subst h0; norm_num at h₁) (sphereCutoff_eq_one_of_norm_mem_Icc h₁ h₂)

end RadialJetRemainder
end TemperedDistribution
