module

public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exactness-Relaxed Hyperinterpolation, Discrete Least Squares, and Weighted $\ell^2$ Error

Builds on `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral` to develop
the discrete weighted least-squares projection `Quadrature.lsApprox`, exactness-relaxed
(unfettered) hyperinterpolation and least-squares $L^2(\mu)$ error bounds, best uniform subspace
error attainment on compact spaces (`Quadrature.bestSubspaceError`), weighted discrete $\ell^2$
seminorms and relative errors (`Quadrature.weightedL2Norm`, `Quadrature.weightedRelL2Error`), and
non-vacuity `Fin 2` witnesses.

## Main declarations

* `Quadrature.lsApprox`, `Quadrature.lsApproxLinear`, `Quadrature.lsApprox_mem_span`,
  `Quadrature.lsApprox_coeff_mulVec_eq`, `Quadrature.lsApprox_coeff_mulVec_eq_iff`,
  `Quadrature.quadInner_sub_lsApprox_right`, `Quadrature.lsApprox_eq_self_of_mem_span`,
  `Quadrature.lsApprox_idempotent`, `Quadrature.quadInner_lsApprox_pythagorean`,
  `Quadrature.quadInner_lsApprox_self_le`,
  `Quadrature.lsApprox_eq_hyperinterp_of_isQuadOrthonormal`,
  `Quadrature.exists_hyperinterp_ne_of_linearIndependent_of_mzRelConst_pos`.
* `Quadrature.l2_error_sub_hyperinterp_le_of_exact_subspace`,
  `Quadrature.l2_error_sub_hyperinterp_le_of_sum_weights`.
* `Quadrature.l2_error_sub_lsApprox_le_l2CondNumber`,
  `Quadrature.l2_error_sub_lsApprox_le_of_weakMZBounds`,
  `Quadrature.l2_error_sub_lsApprox_le_of_weakMZRelError`,
  `Quadrature.l2_error_sub_lsApprox_le_mzLowerConst_of_sum_weights`,
  `Quadrature.l2_error_sub_lsApprox_le_of_weakMZBounds_of_sum_weights`,
  `Quadrature.l2_error_sub_lsApprox_le_of_weakMZRelError_of_sum_weights`.
* `Quadrature.bestSubspaceError`, `Quadrature.exists_bestSubspaceApproximant`,
  `Quadrature.spanContinuous`, and `bestSubspaceError` error theorems.
* `Quadrature.weightedL2Norm`, `Quadrature.weightedRelL2Error`,
  `Quadrature.tendsto_weightedRelL2Error_div`.
* `Quadrature.lsApprox_eq_hyperinterp_finTwo_uniform`,
  `Quadrature.lsApprox_ne_hyperinterp_finTwo_asymmetric`,
  `Quadrature.bestSubspaceError_finTwo_witness`.

## References

* Congpei An, Alvise Sommariva, Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
  constants in polynomial approximation by orthogonal bases*, arXiv:2601.04708 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace Quadrature

/-! ### 1. Discrete Weighted Least-Squares Projection (`def:approx-discrete-ls`,
`prop:approx-discrete-ls-projection`) -/

section DiscreteLeastSquares

variable {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Discrete weighted least-squares projection operator associated with cubature rule `(w, x)`
and finite basis family `Φ`, defined via the inverse Gram matrix `(massMatrix w x Φ)⁻¹`. -/
noncomputable def lsApprox (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ)
    (a : α) : ℝ :=
  ∑ j : ι, ((massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k)) j * Φ j a

theorem lsApprox_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) :
    lsApprox w x Φ f = fun a ↦
      ∑ j : ι, ((massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k)) j * Φ j a := rfl

@[simp, grind =]
theorem lsApprox_apply (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) (a : α) :
    lsApprox w x Φ f a =
      ∑ j : ι, ((massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k)) j * Φ j a := rfl

/-- Function-space linear combination expansion of `Quadrature.lsApprox`. -/
theorem lsApprox_eq_sum_smul (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) :
    lsApprox w x Φ f =
      ∑ j : ι, ((massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k)) j • Φ j := by
  ext a; simp [Finset.sum_apply, smul_eq_mul]

/-- Zero preservation of `Quadrature.lsApprox`. -/
@[simp, grind =]
theorem lsApprox_zero (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    lsApprox w x Φ 0 = 0 := by
  ext a
  rw [lsApprox_apply, show (fun k ↦ quadInner w x 0 (Φ k)) = 0 from by ext k; simp,
    Matrix.mulVec_zero]
  simp

/-- Additivity of `Quadrature.lsApprox`. -/
theorem lsApprox_add (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f g : α → ℝ) :
    lsApprox w x Φ (f + g) = lsApprox w x Φ f + lsApprox w x Φ g := by
  ext a
  have hb : (fun k ↦ quadInner w x (f + g) (Φ k)) =
      (fun k ↦ quadInner w x f (Φ k)) + (fun k ↦ quadInner w x g (Φ k)) := by
    ext k; exact quadInner_add_left w x f g (Φ k)
  simp only [lsApprox_apply, Pi.add_apply, hb, Matrix.mulVec_add, add_mul,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `Quadrature.lsApprox`. -/
theorem lsApprox_smul (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (c : ℝ) (f : α → ℝ) :
    lsApprox w x Φ (c • f) = c • lsApprox w x Φ f := by
  ext a
  have hb : (fun k ↦ quadInner w x (c • f) (Φ k)) =
      c • (fun k ↦ quadInner w x f (Φ k)) := by
    ext k; exact quadInner_smul_left w x c f (Φ k)
  simp only [lsApprox_apply, Pi.smul_apply, smul_eq_mul, hb, Matrix.mulVec_smul, mul_assoc,
    Finset.mul_sum]

/-- Subtraction linearity of `Quadrature.lsApprox`. -/
theorem lsApprox_sub (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f g : α → ℝ) :
    lsApprox w x Φ (f - g) = lsApprox w x Φ f - lsApprox w x Φ g := by
  rw [sub_eq_add_neg, lsApprox_add, ← neg_one_smul ℝ g, lsApprox_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Bundled `ℝ`-linear map realizing the discrete weighted least-squares operator on `α → ℝ`. -/
noncomputable def lsApproxLinear (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun := lsApprox w x Φ
  map_add' := lsApprox_add w x Φ
  map_smul' := lsApprox_smul w x Φ

theorem lsApproxLinear_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (lsApproxLinear w x Φ : (α → ℝ) → (α → ℝ)) = lsApprox w x Φ := rfl

@[simp, grind =]
theorem lsApproxLinear_apply (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) :
    lsApproxLinear w x Φ f = lsApprox w x Φ f := rfl

/-- The least-squares approximant `lsApprox w x Φ f` belongs to `Submodule.span ℝ (Set.range Φ)`.
-/
theorem lsApprox_mem_span (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (f : α → ℝ) :
    lsApprox w x Φ f ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [lsApprox_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- When `massMatrix w x Φ` is positive definite, the least-squares coefficient vector
`c = (massMatrix w x Φ)⁻¹ *ᵥ b` satisfies the normal equations `massMatrix w x Φ *ᵥ c = b`. -/
theorem lsApprox_coeff_mulVec_eq {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) :
    massMatrix w x Φ *ᵥ ((massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k)) =
      fun k ↦ quadInner w x f (Φ k) := by
  have hdet : IsUnit (massMatrix w x Φ).det :=
    (massMatrix w x Φ).isUnit_iff_isUnit_det.mp hG.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of the discrete normal equations: under positive definiteness of `massMatrix`,
`massMatrix w x Φ *ᵥ c = b` holds if and only if `c = (massMatrix w x Φ)⁻¹ *ᵥ b`. -/
theorem lsApprox_coeff_mulVec_eq_iff {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) (c : ι → ℝ) :
    massMatrix w x Φ *ᵥ c = (fun k ↦ quadInner w x f (Φ k)) ↔
      c = (massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k) := by
  have hdet : IsUnit (massMatrix w x Φ).det :=
    (massMatrix w x Φ).isUnit_iff_isUnit_det.mp hG.isUnit
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ lsApprox_coeff_mulVec_eq hG f⟩
  calc c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
    _ = ((massMatrix w x Φ)⁻¹ * massMatrix w x Φ) *ᵥ c := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (massMatrix w x Φ)⁻¹ *ᵥ (massMatrix w x Φ *ᵥ c) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k) := by rw [hc]

omit [DecidableEq ι] in
/-- Existence and uniqueness of the solution to the discrete weighted least-squares normal
equations when `massMatrix w x Φ` is positive definite. -/
theorem existsUnique_lsApprox_coeff {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) :
    ∃! c : ι → ℝ, massMatrix w x Φ *ᵥ c = fun k ↦ quadInner w x f (Φ k) := by
  classical
  exact ⟨(massMatrix w x Φ)⁻¹ *ᵥ fun k ↦ quadInner w x f (Φ k),
    lsApprox_coeff_mulVec_eq hG f, fun c hc ↦ (lsApprox_coeff_mulVec_eq_iff hG f c).mp hc⟩

/-- **Discrete Galerkin orthogonality**: when `(massMatrix w x Φ).PosDef`, the residual
`f - lsApprox w x Φ f` is `quadInner`-orthogonal to `Submodule.span ℝ (Set.range Φ)`. -/
theorem quadInner_sub_lsApprox_right {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) :
    quadInner w x (f - lsApprox w x Φ f) p = 0 := by
  have hbasis : ∀ i : ι, quadInner w x (f - lsApprox w x Φ f) (Φ i) = 0 := fun i ↦ by
    have hmul : quadInner w x (lsApprox w x Φ f) (Φ i) = quadInner w x f (Φ i) :=
      (massMatrix_mulVec_apply w x Φ _ i).symm.trans
        (congrFun (lsApprox_coeff_mulVec_eq hG f) i)
    rw [quadInner_sub_left, hmul, sub_self]
  induction hp using Submodule.span_induction with
  | mem _ hg => obtain ⟨i, rfl⟩ := hg; exact hbasis i
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [quadInner_add_right, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [quadInner_smul_right, ih, mul_zero]

/-- **Exact subspace reproduction**: when `(massMatrix w x Φ).PosDef`, `lsApprox w x Φ p = p`
for every `p ∈ Submodule.span ℝ (Set.range Φ)`. -/
theorem lsApprox_eq_self_of_mem_span {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) :
    lsApprox w x Φ p = p := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, rfl⟩ := hp
  have hp_eq : (∑ j : ι, c j • Φ j) = fun a ↦ ∑ j : ι, c j * Φ j a := by
    ext a; simp [Finset.sum_apply, smul_eq_mul]
  have hb : (fun k ↦ quadInner w x (∑ j : ι, c j • Φ j) (Φ k)) =
      massMatrix w x Φ *ᵥ c := by
    ext k; rw [hp_eq, massMatrix_mulVec_apply]
  have hdet : IsUnit (massMatrix w x Φ).det :=
    (massMatrix w x Φ).isUnit_iff_isUnit_det.mp hG.isUnit
  have hinv : (massMatrix w x Φ)⁻¹ *ᵥ (massMatrix w x Φ *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext a; rw [lsApprox_apply, hb, hinv, hp_eq]

/-- **Idempotence**: when `(massMatrix w x Φ).PosDef`, `lsApprox w x Φ` is a projection onto
`Submodule.span ℝ (Set.range Φ)`. -/
theorem lsApprox_idempotent {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) :
    lsApprox w x Φ (lsApprox w x Φ f) = lsApprox w x Φ f :=
  lsApprox_eq_self_of_mem_span hG (lsApprox_mem_span w x Φ f)

/-- **Discrete Pythagorean identity**: when `(massMatrix w x Φ).PosDef`, `quadInner w x f f`
splits orthogonally into the projection energy and the residual energy. -/
theorem quadInner_lsApprox_pythagorean {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) :
    quadInner w x f f =
      quadInner w x (lsApprox w x Φ f) (lsApprox w x Φ f) +
        quadInner w x (f - lsApprox w x Φ f) (f - lsApprox w x Φ f) := by
  have h1 := quadInner_sub_lsApprox_right hG f (lsApprox_mem_span w x Φ f)
  conv_lhs => rw [(add_sub_cancel (lsApprox w x Φ f) f).symm]
  rw [quadInner_add_left, quadInner_add_right, quadInner_add_right, h1,
    quadInner_comm _ _ _ (f - _), h1, add_zero, zero_add]

/-- **Discrete Bessel inequality**: under nonnegative weights `∀ l, 0 ≤ w l` and
`(massMatrix w x Φ).PosDef`, `quadInner w x (lsApprox w x Φ f) (lsApprox w x Φ f) ≤
quadInner w x f f`. -/
theorem quadInner_lsApprox_self_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α}
    {Φ : ι → α → ℝ} (hG : (massMatrix w x Φ).PosDef) (f : α → ℝ) :
    quadInner w x (lsApprox w x Φ f) (lsApprox w x Φ f) ≤ quadInner w x f f := by
  linarith [quadInner_lsApprox_pythagorean hG f,
    quadInner_self_nonneg hw x (f - lsApprox w x Φ f)]

/-- When `Φ` is quadrature-orthonormal (`massMatrix w x Φ = 1`), discrete weighted least
squares coincides identically with Sloan's hyperinterpolation operator. -/
theorem lsApprox_eq_hyperinterp_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hΦ : IsQuadOrthonormal w x Φ) :
    lsApprox w x Φ = hyperinterp w x Φ := by
  have hG1 : massMatrix w x Φ = 1 := (massMatrix_eq_one_iff_isQuadOrthonormal w x Φ).mpr hΦ
  ext f a; rw [lsApprox_apply, hG1, inv_one, Matrix.one_mulVec, hyperinterp_apply]

/-- Pointwise form of `lsApprox_eq_hyperinterp_of_isQuadOrthonormal`. -/
theorem lsApprox_apply_eq_hyperinterp_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hΦ : IsQuadOrthonormal w x Φ) (f : α → ℝ) :
    lsApprox w x Φ f = hyperinterp w x Φ f :=
  congrFun (lsApprox_eq_hyperinterp_of_isQuadOrthonormal hΦ) f

/-- Linear-map coincidence `lsApproxLinear = hyperinterpLinear` under `IsQuadOrthonormal`. -/
theorem lsApproxLinear_eq_hyperinterpLinear_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hΦ : IsQuadOrthonormal w x Φ) :
    lsApproxLinear w x Φ = hyperinterpLinear w x Φ := by
  ext f a; exact congrFun (lsApprox_apply_eq_hyperinterp_of_isQuadOrthonormal hΦ f) a

/-- If `Φ` is linearly independent and `0 < mzRelConst w x Φ`, there exists
`p ∈ Submodule.span ℝ (Set.range Φ)` for which `hyperinterp w x Φ p ≠ p`. -/
theorem exists_hyperinterp_ne_of_linearIndependent_of_mzRelConst_pos [Nonempty ι]
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} (hlin : LinearIndependent ℝ Φ)
    (hpos : 0 < mzRelConst w x Φ) :
    ∃ p ∈ Submodule.span ℝ (Set.range Φ), hyperinterp w x Φ p ≠ p := by
  have hnot_orth : ¬ IsQuadOrthonormal w x Φ := fun h ↦
    hpos.ne' (mzRelConst_eq_zero_of_isQuadOrthonormal h)
  have hG_ne : massMatrix w x Φ ≠ 1 :=
    mt (massMatrix_eq_one_iff_isQuadOrthonormal w x Φ).mp hnot_orth
  have hex : ∃ j k : ι, massMatrix w x Φ j k ≠ (1 : Matrix ι ι ℝ) j k := by
    by_contra h; push Not at h; exact hG_ne (Matrix.ext fun j k ↦ h j k)
  obtain ⟨j, k, hjk⟩ := hex
  refine ⟨Φ k, Submodule.subset_span ⟨k, rfl⟩, fun heq ↦ hjk ?_⟩
  have hsum_eq : ∑ i : ι, quadInner w x (Φ k) (Φ i) • Φ i =
      ∑ i : ι, (if i = k then (1 : ℝ) else 0) • Φ i := by
    calc ∑ i : ι, quadInner w x (Φ k) (Φ i) • Φ i
        = hyperinterp w x Φ (Φ k) := by
          simp [hyperinterp_eq_sum_smul, hyperinterpCoeff_apply]
      _ = Φ k := heq
      _ = ∑ i : ι, (if i = k then (1 : ℝ) else 0) • Φ i := by simp
  have hzero : ∑ i : ι,
      (quadInner w x (Φ k) (Φ i) - if i = k then (1 : ℝ) else 0) • Φ i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hlin _ hzero j
  rw [sub_eq_zero] at hcoeff
  rw [massMatrix_apply, Matrix.one_apply, hcoeff]

/-- Under `(massMatrix w x Φ).PosDef`, `LinearIndependent ℝ Φ`, and `0 < mzRelConst w x Φ`,
`lsApprox w x Φ ≠ hyperinterp w x Φ`. -/
theorem lsApprox_ne_hyperinterp_of_posDef_of_linearIndependent_of_mzRelConst_pos [Nonempty ι]
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} (hG : (massMatrix w x Φ).PosDef)
    (hlin : LinearIndependent ℝ Φ) (hpos : 0 < mzRelConst w x Φ) :
    lsApprox w x Φ ≠ hyperinterp w x Φ := by
  obtain ⟨p, hp, hne⟩ := exists_hyperinterp_ne_of_linearIndependent_of_mzRelConst_pos hlin hpos
  intro heq; apply hne
  rw [← congrFun heq p, lsApprox_eq_self_of_mem_span hG hp]

end DiscreteLeastSquares

/-! ### 2. Private $L^2(\mu)$ Helpers for Error Bounds -/

section L2Helpers

private lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ)
    (hv_meas : AEStronglyMeasurable v μ) (hu : Integrable (fun a ↦ u a ^ 2) μ)
    (hv : Integrable (fun a ↦ v a ^ 2) μ) :
    Integrable (fun a ↦ u a * v a) μ := by
  refine Integrable.mono' ((hu.add hv).div_const 2) (hu_meas.mul hv_meas) ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|u a| - |v a|), sq_abs (u a), sq_abs (v a)]

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu : Integrable (fun a ↦ u a ^ 2) μ) (hv : Integrable (fun a ↦ v a ^ 2) μ) :
    (∫ a, u a * v a ∂μ) ^ 2 ≤ (∫ a, u a ^ 2 ∂μ) * (∫ a, v a ^ 2 ∂μ) := by
  have huv := integrable_mul_of_integrable_sq hu_meas hv_meas hu hv
  set A := ∫ a, u a ^ 2 ∂μ
  set B := ∫ a, u a * v a ∂μ
  set C := ∫ a, v a ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    have hnn : 0 ≤ ∫ a, (t * u a + v a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun a ↦ (t * u a + v a) ^ 2) =
        fun a ↦ (t ^ 2 * u a ^ 2 + (2 * t) * (u a * v a)) + v a ^ 2 := by
      ext a; ring
    have h12 : Integrable (fun a ↦ t ^ 2 * u a ^ 2 + (2 * t) * (u a * v a)) μ :=
      (hu.const_mul (t ^ 2)).add (huv.const_mul (2 * t))
    rw [hexp, integral_add h12 hv, integral_add (hu.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have ht := hquad (-(C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at ht
      have hsimpl : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hBne]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have ht := hquad (-B / A)
    have hmul := mul_nonneg ht hApos.le
    have hid : ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A = C * A - B ^ 2 := by
      field_simp [hApos.ne']; ring
    rw [hid] at hmul; linarith [mul_comm C A]

private lemma integrable_sq_add_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu : Integrable (fun a ↦ u a ^ 2) μ) (hv : Integrable (fun a ↦ v a ^ 2) μ) :
    Integrable (fun a ↦ (u a + v a) ^ 2) μ := by
  have huv := integrable_mul_of_integrable_sq hu_meas hv_meas hu hv
  have hfun : (fun a ↦ (u a + v a) ^ 2) = fun a ↦ (u a ^ 2 + 2 * (u a * v a)) + v a ^ 2 := by
    ext a; ring
  rw [hfun]; exact (hu.add (huv.const_mul 2)).add hv

private lemma sqrt_integral_sq_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu : Integrable (fun a ↦ u a ^ 2) μ) (hv : Integrable (fun a ↦ v a ^ 2) μ) :
    Real.sqrt (∫ a, (u a + v a) ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, u a ^ 2 ∂μ) + Real.sqrt (∫ a, v a ^ 2 ∂μ) := by
  have huv := integrable_mul_of_integrable_sq hu_meas hv_meas hu hv
  have hexp : ∫ a, (u a + v a) ^ 2 ∂μ =
      (∫ a, u a ^ 2 ∂μ) + 2 * (∫ a, u a * v a ∂μ) + (∫ a, v a ^ 2 ∂μ) := by
    have hfun : (fun a ↦ (u a + v a) ^ 2) =
        fun a ↦ (u a ^ 2 + 2 * (u a * v a)) + v a ^ 2 := by
      ext a; ring
    have h12 : Integrable (fun a ↦ u a ^ 2 + 2 * (u a * v a)) μ := hu.add (huv.const_mul 2)
    rw [hfun, integral_add h12 hv, integral_add hu (huv.const_mul 2), integral_const_mul]
  have hcs : |∫ a, u a * v a ∂μ| ≤
      Real.sqrt (∫ a, u a ^ 2 ∂μ) * Real.sqrt (∫ a, v a ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sq_integral_mul_le hu_meas hv_meas hu hv)
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  calc ∫ a, (u a + v a) ^ 2 ∂μ
      = (∫ a, u a ^ 2 ∂μ) + 2 * (∫ a, u a * v a ∂μ) + (∫ a, v a ^ 2 ∂μ) := hexp
    _ ≤ Real.sqrt (∫ a, u a ^ 2 ∂μ) ^ 2 +
          2 * (Real.sqrt (∫ a, u a ^ 2 ∂μ) * Real.sqrt (∫ a, v a ^ 2 ∂μ)) +
          Real.sqrt (∫ a, v a ^ 2 ∂μ) ^ 2 := by
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        linarith [(le_abs_self _).trans hcs]
    _ = (Real.sqrt (∫ a, u a ^ 2 ∂μ) + Real.sqrt (∫ a, v a ^ 2 ∂μ)) ^ 2 := by ring

private lemma aesm_of_mem_span_of_one_mem {α ι : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {g : α → ℝ} (hg : g ∈ Submodule.span ℝ (Set.range Φ)) :
    AEStronglyMeasurable g μ := by
  have := Fintype.ofFinite ι
  rw [Submodule.mem_span_range_iff_exists_fun] at hone
  obtain ⟨c, hc⟩ := hone
  have h1 (a : α) : ∑ j : ι, c j * Φ j a = 1 := by
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc a
  have hΦ_meas (i : ι) : AEStronglyMeasurable (Φ i) μ := by
    have hfun : Φ i = ∑ j : ι, fun a ↦ c j * (Φ j a * Φ i a) := by
      ext a; simp only [Finset.sum_apply, ← mul_assoc, ← Finset.sum_mul, h1 a, one_mul]
    rw [hfun]
    exact (integrable_finsetSum' Finset.univ fun j _ ↦
      (hΦ.integrable_mul j i).const_mul (c j)).aestronglyMeasurable
  induction hg using Submodule.span_induction with
  | mem _ hmem => obtain ⟨i, rfl⟩ := hmem; exact hΦ_meas i
  | zero => exact aestronglyMeasurable_zero
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul r _ _ ih => exact ih.const_smul r

private lemma integrable_sq_of_mem_span {α ι : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    {g : α → ℝ} (hg : g ∈ Submodule.span ℝ (Set.range Φ)) :
    Integrable (fun a ↦ g a ^ 2) μ := by
  have := Fintype.ofFinite ι
  rw [Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, rfl⟩ := hg
  have hfun : (fun a ↦ (∑ j : ι, c j • Φ j) a ^ 2) =
      fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2 := by
    ext a; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun]
  exact integrable_sq_sum_smul hΦ c

private lemma sqrt_integral_sq_sub_le_const_add {α ι : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {f p g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) (hg : g ∈ Submodule.span ℝ (Set.range Φ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - g a) ^ 2 ∂μ) ≤
      Real.sqrt (μ.real Set.univ) * M + Real.sqrt (∫ a, (p a - g a) ^ 2 ∂μ) := by
  have hp_meas := aesm_of_mem_span_of_one_mem hΦ hone hp
  have hg_meas := aesm_of_mem_span_of_one_mem hΦ hone hg
  have hfp_int : Integrable (fun a ↦ (f a - p a) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (M ^ 2)) ((hf_meas.sub hp_meas).pow 2) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound a) 2
  have hpg_int : Integrable (fun a ↦ (p a - g a) ^ 2) μ :=
    integrable_sq_of_mem_span hΦ (sub_mem hp hg)
  have hsplit : (fun a ↦ (f a - g a) ^ 2) = fun a ↦ ((f a - p a) + (p a - g a)) ^ 2 := by
    ext a; ring_nf
  have htri : Real.sqrt (∫ a, (f a - g a) ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, (f a - p a) ^ 2 ∂μ) + Real.sqrt (∫ a, (p a - g a) ^ 2 ∂μ) := by
    rw [hsplit]
    exact sqrt_integral_sq_add_le (hf_meas.sub hp_meas) (hp_meas.sub hg_meas) hfp_int hpg_int
  have h1 : Real.sqrt (∫ a, (f a - p a) ^ 2 ∂μ) ≤ Real.sqrt (μ.real Set.univ) * M := by
    have hle : ∫ a, (f a - p a) ^ 2 ∂μ ≤ μ.real Set.univ * M ^ 2 := by
      simpa [integral_const, smul_eq_mul] using
        integral_mono hfp_int (integrable_const (M ^ 2)) fun a ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound a) 2
    calc Real.sqrt (∫ a, (f a - p a) ^ 2 ∂μ)
        ≤ Real.sqrt (μ.real Set.univ * M ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (μ.real Set.univ) * M := by
          rw [Real.sqrt_mul MeasureTheory.measureReal_nonneg, Real.sqrt_sq hM]
  linarith

private lemma sqrt_integral_sq_le_const_add_two_span {α ι : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    {e g₁ g₂ : α → ℝ} (hg₁ : g₁ ∈ Submodule.span ℝ (Set.range Φ))
    (hg₂ : g₂ ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ a, |e a| ≤ M + |g₁ a| + |g₂ a|) :
    Real.sqrt (∫ a, e a ^ 2 ∂μ) ≤
      Real.sqrt (μ.real Set.univ) * M + Real.sqrt (∫ a, g₁ a ^ 2 ∂μ) +
        Real.sqrt (∫ a, g₂ a ^ 2 ∂μ) := by
  by_cases hint : Integrable (fun a ↦ e a ^ 2) μ
  · set a₁ : α → ℝ := fun _ ↦ M
    set a₂ : α → ℝ := fun a ↦ |g₁ a|
    set a₃ : α → ℝ := fun a ↦ |g₂ a|
    have ha₁_meas : AEStronglyMeasurable a₁ μ := aestronglyMeasurable_const
    have ha₂_int : Integrable (fun a ↦ a₂ a ^ 2) μ := by
      simpa [a₂, sq_abs] using integrable_sq_of_mem_span hΦ hg₁
    have ha₃_int : Integrable (fun a ↦ a₃ a ^ 2) μ := by
      simpa [a₃, sq_abs] using integrable_sq_of_mem_span hΦ hg₂
    have ha₂_meas : AEStronglyMeasurable a₂ μ := by
      simpa [a₂, Real.sqrt_sq_eq_abs] using
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (integrable_sq_of_mem_span hΦ hg₁).aestronglyMeasurable
    have ha₃_meas : AEStronglyMeasurable a₃ μ := by
      simpa [a₃, Real.sqrt_sq_eq_abs] using
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (integrable_sq_of_mem_span hΦ hg₂).aestronglyMeasurable
    have ha₁_int : Integrable (fun a ↦ a₁ a ^ 2) μ := integrable_const (M ^ 2)
    have ha₁₂_int := integrable_sq_add_of_sq ha₁_meas ha₂_meas ha₁_int ha₂_int
    have ha₁₂₃_int := integrable_sq_add_of_sq (ha₁_meas.add ha₂_meas) ha₃_meas ha₁₂_int ha₃_int
    have hsq (a : α) : e a ^ 2 ≤ (a₁ a + a₂ a + a₃ a) ^ 2 := by
      rw [← sq_abs (e a)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt a) 2
    have h1 : Real.sqrt (∫ a, a₁ a ^ 2 ∂μ) = Real.sqrt (μ.real Set.univ) * M := by
      simp only [a₁, integral_const, smul_eq_mul]
      rw [Real.sqrt_mul MeasureTheory.measureReal_nonneg, Real.sqrt_sq hM]
    calc Real.sqrt (∫ a, e a ^ 2 ∂μ)
        ≤ Real.sqrt (∫ a, (a₁ a + a₂ a + a₃ a) ^ 2 ∂μ) :=
          Real.sqrt_le_sqrt (integral_mono hint ha₁₂₃_int hsq)
      _ ≤ Real.sqrt (∫ a, (a₁ a + a₂ a) ^ 2 ∂μ) + Real.sqrt (∫ a, a₃ a ^ 2 ∂μ) :=
          sqrt_integral_sq_add_le (ha₁_meas.add ha₂_meas) ha₃_meas ha₁₂_int ha₃_int
      _ ≤ Real.sqrt (∫ a, a₁ a ^ 2 ∂μ) + Real.sqrt (∫ a, a₂ a ^ 2 ∂μ) +
            Real.sqrt (∫ a, a₃ a ^ 2 ∂μ) := by
          gcongr; exact sqrt_integral_sq_add_le ha₁_meas ha₂_meas ha₁_int ha₂_int
      _ = Real.sqrt (μ.real Set.univ) * M + Real.sqrt (∫ a, g₁ a ^ 2 ∂μ) +
            Real.sqrt (∫ a, g₂ a ^ 2 ∂μ) := by
          simp [a₂, a₃, sq_abs, h1]
  · rw [integral_undef hint, Real.sqrt_zero]; positivity

private lemma hyperinterp_sub_norm_le {α κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α]
    {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α} {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) {η : ℝ}
    (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η) (g : α → ℝ) :
    Real.sqrt (∫ a, (hyperinterp w x Φ g a) ^ 2 ∂μ) ≤
      Real.sqrt (1 + η) * Real.sqrt (quadInner w x g g) := by
  let b : ι → ℝ := fun j ↦ quadInner w x g (Φ j)
  have hb_int : ∫ a, (hyperinterp w x Φ g a) ^ 2 ∂μ = b ⬝ᵥ b := by
    simpa [b, hyperinterp_apply] using integral_sq_sum_smul hΦ b
  have hinner_eq : quadInner w x g (hyperinterp w x Φ g) = b ⬝ᵥ b := by
    rw [hyperinterp_eq_sum_smul, quadInner_sum_right, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadInner_smul_right, hyperinterpCoeff_apply]
  have hcs : (b ⬝ᵥ b) ^ 2 ≤
      quadInner w x g g * quadInner w x (hyperinterp w x Φ g) (hyperinterp w x Φ g) := by
    rw [← hinner_eq]; exact sq_quadInner_le hw x g (hyperinterp w x Φ g)
  have hup := hrel.hasWeakMZBounds.le_upper (hyperinterp_mem_span w x Φ g)
  rw [hb_int] at hup
  have hS_nn : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (b j)
  have hquad_nn : 0 ≤ quadInner w x g g := quadInner_self_nonneg hw x g
  rcases eq_or_lt_of_le hS_nn with h0 | hpos
  · rw [hb_int, ← h0, Real.sqrt_zero]; positivity
  · have hmul : (b ⬝ᵥ b) * (b ⬝ᵥ b) ≤ (quadInner w x g g * (1 + η)) * (b ⬝ᵥ b) := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using
        hcs.trans (mul_le_mul_of_nonneg_left hup hquad_nn)
    have hle_prod : b ⬝ᵥ b ≤ (1 + η) * quadInner w x g g := by
      linarith [le_of_mul_le_mul_right hmul hpos, mul_comm (quadInner w x g g) (1 + η)]
    calc Real.sqrt (∫ a, (hyperinterp w x Φ g a) ^ 2 ∂μ)
        = Real.sqrt (b ⬝ᵥ b) := by rw [hb_int]
      _ ≤ Real.sqrt ((1 + η) * quadInner w x g g) := Real.sqrt_le_sqrt hle_prod
      _ = Real.sqrt (1 + η) * Real.sqrt (quadInner w x g g) := Real.sqrt_mul' (1 + η) hquad_nn

private lemma hyperinterp_eq_self_of_exact {α κ ι : Type*} [Fintype κ] [Fintype ι]
    [MeasurableSpace α] {w : κ → ℝ} {x : κ → α} {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) {W : Submodule ℝ (α → ℝ)}
    (hW : W ≤ Submodule.span ℝ (Set.range Φ))
    (hexact : ∀ u ∈ W, ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      quadInner w x u v = ∫ a, u a * v a ∂μ)
    {q : α → ℝ} (hq : q ∈ W) :
    hyperinterp w x Φ q = q := by
  classical
  have hq_span : q ∈ Submodule.span ℝ (Set.range Φ) := hW hq
  rw [Submodule.mem_span_range_iff_exists_fun] at hq_span
  obtain ⟨γ, rfl⟩ := hq_span
  have hcoeff (j : ι) : quadInner w x (∑ k : ι, γ k • Φ k) (Φ j) = γ j := by
    rw [hexact _ hq (Φ j) (Submodule.subset_span ⟨j, rfl⟩)]
    have hfun : (fun a ↦ (∑ k : ι, γ k • Φ k) a * Φ j a) =
        fun a ↦ ∑ k : ι, γ k * (Φ k a * Φ j a) := by
      ext a; simp [Finset.sum_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [hfun, integral_finsetSum Finset.univ fun k _ ↦ (hΦ.integrable_mul k j).const_mul (γ k)]
    simp_rw [integral_const_mul, hΦ.integral_mul_eq_ite]
    simp
  ext a
  rw [hyperinterp_apply]
  simp_rw [hcoeff]
  simp [Finset.sum_apply, smul_eq_mul]

private lemma sqrt_one_add_le_inv_sqrt_one_sub {η : ℝ} (hη : η < 1) :
    Real.sqrt (1 + η) ≤ 1 / Real.sqrt (1 - η) := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hle : 1 + η ≤ 1 / (1 - η) := by rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg η]
  calc Real.sqrt (1 + η)
      ≤ Real.sqrt (1 / (1 - η)) := Real.sqrt_le_sqrt hle
    _ = 1 / Real.sqrt (1 - η) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma lsApprox_sub_norm_le {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace α] {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α}
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    (hAstar : 0 < mzLowerConst w x Φ) {g : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_bound : ∀ l, |g (x l)| ≤ M) :
    Real.sqrt (∫ a, (lsApprox w x Φ g a) ^ 2 ∂μ) ≤
      Real.sqrt ((∑ l : κ, w l) / mzLowerConst w x Φ) * M := by
  have hG : (massMatrix w x Φ).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos w x Φ).mpr hAstar
  have hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
      (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
    (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hle_num : mzLowerConst w x Φ * ∫ a, (lsApprox w x Φ g a) ^ 2 ∂μ ≤
      M ^ 2 * ∑ l : κ, w l :=
    (hMZ.lower_le (lsApprox_mem_span w x Φ g)).trans
      ((quadInner_lsApprox_self_le hw hG g).trans (quadInner_self_le_const_mul hw x hg_bound))
  have hle_div : ∫ a, (lsApprox w x Φ g a) ^ 2 ∂μ ≤
      ((∑ l : κ, w l) / mzLowerConst w x Φ) * M ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hAstar]
    linarith [mul_comm (M ^ 2) (∑ l : κ, w l),
      mul_comm (mzLowerConst w x Φ) (∫ a, (lsApprox w x Φ g a) ^ 2 ∂μ)]
  have hsum_nn : 0 ≤ ∑ l : κ, w l := Finset.sum_nonneg fun l _ ↦ hw l
  calc Real.sqrt (∫ a, (lsApprox w x Φ g a) ^ 2 ∂μ)
      ≤ Real.sqrt (((∑ l : κ, w l) / mzLowerConst w x Φ) * M ^ 2) := Real.sqrt_le_sqrt hle_div
    _ = Real.sqrt ((∑ l : κ, w l) / mzLowerConst w x Φ) * M := by
        rw [Real.sqrt_mul (div_nonneg hsum_nn hAstar.le), Real.sqrt_sq hM]

end L2Helpers

/-! ### 3. Unfettered Hyperinterpolation $L^2(\mu)$ Error Bounds
(`thm:approx-unfettered-hyperinterp`) -/

section UnfetteredHyperinterpolation

variable {α κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α]

/-- **Partially exact unfettered hyperinterpolation $L^2(\mu)$ error bound**: when `W ≤ span Φ`
contains `1`, `(w, x)` is exact on `W × span Φ`, and `(w, x)` satisfies `HasWeakMZRelError` on
`span Φ` with `η < 1`, the $L^2(\mu)$ error of `hyperinterp w x Φ f` against any `q ∈ W` within
uniform distance `M` is at most `(1 + 1 / √(1 - η)) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_hyperinterp_le_of_exact_subspace {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) {W : Submodule ℝ (α → ℝ)}
    (hW : W ≤ Submodule.span ℝ (Set.range Φ))
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ W)
    (hexact : ∀ u ∈ W, ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      quadInner w x u v = ∫ a, u a * v a ∂μ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (hη : η < 1) {f q : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hq : q ∈ W)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, |f a - q a| ≤ M) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * M := by
  have hone_span : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ) := hW hone
  have hsum_w : ∑ l : κ, w l = μ.real Set.univ := by
    simpa [quadInner_apply] using hexact (fun _ ↦ 1) hone (fun _ ↦ 1) hone_span
  have hq_fixed : hyperinterp w x Φ q = q := hyperinterp_eq_self_of_exact hΦ hW hexact hq
  have htri := sqrt_integral_sq_sub_le_const_add hΦ hone_span hf_meas (hW hq)
    (hyperinterp_mem_span w x Φ f) hM hbound
  have h2_eq (a : α) : q a - hyperinterp w x Φ f a = hyperinterp w x Φ (q - f) a := by
    rw [hyperinterp_sub, hq_fixed]; rfl
  have hquad_qf : quadInner w x (q - f) (q - f) ≤ M ^ 2 * μ.real Set.univ := by
    rw [← hsum_w]
    exact quadInner_self_le_const_mul hw x fun l ↦ by
      simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
  have h2 : Real.sqrt (∫ a, (q a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * M := by
    simp_rw [h2_eq]
    calc Real.sqrt (∫ a, (hyperinterp w x Φ (q - f) a) ^ 2 ∂μ)
        ≤ Real.sqrt (1 + η) * Real.sqrt (quadInner w x (q - f) (q - f)) :=
          hyperinterp_sub_norm_le hw hΦ hrel (q - f)
      _ ≤ (1 / Real.sqrt (1 - η)) * Real.sqrt (M ^ 2 * μ.real Set.univ) := by
          gcongr; exact sqrt_one_add_le_inv_sqrt_one_sub hη
      _ = (1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * M := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]; ring
  linarith

/-- **Unfettered / QMC hyperinterpolation $L^2(\mu)$ error bound with aliasing residual**:
under exactness on constants `∑ l, w l = μ.real Set.univ` and `HasWeakMZRelError` with `η ≥ 0`,
`‖f - hyperinterp w x Φ f‖_{L^2(μ)} ≤ (1 + √(1 + η)) * √(μ.real Set.univ) * M +
‖p - hyperinterp w x Φ p‖_{L^2(μ)}` for every `p ∈ span Φ` within uniform distance `M` of `f`. -/
theorem l2_error_sub_hyperinterp_le_of_sum_weights {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (_hη : 0 ≤ η) {f p : α → ℝ} (_hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (1 + η)) * Real.sqrt (μ.real Set.univ) * M +
        Real.sqrt (∫ a, (p a - hyperinterp w x Φ p a) ^ 2 ∂μ) := by
  have hpt (a : α) : |f a - hyperinterp w x Φ f a| ≤
      M + |p a - hyperinterp w x Φ p a| + |hyperinterp w x Φ (p - f) a| := by
    have hsub := congrFun (hyperinterp_sub w x Φ p f) a
    dsimp only [Pi.sub_apply] at hsub
    have hid : f a - hyperinterp w x Φ f a =
        (f a - p a) + (p a - hyperinterp w x Φ p a) + hyperinterp w x Φ (p - f) a := by
      linarith
    rw [hid]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    exact le_trans (abs_add_le _ _) (add_le_add (hbound a) le_rfl)
  have htri := sqrt_integral_sq_le_const_add_two_span hΦ
    (sub_mem hp (hyperinterp_mem_span w x Φ p)) (hyperinterp_mem_span w x Φ (p - f)) hM hpt
  dsimp only [Pi.sub_apply] at htri
  have hquad_pf : quadInner w x (p - f) (p - f) ≤ M ^ 2 * μ.real Set.univ := by
    rw [← hsum]
    exact quadInner_self_le_const_mul hw x fun l ↦ by
      simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
  have h3 : Real.sqrt (∫ a, (hyperinterp w x Φ (p - f) a) ^ 2 ∂μ) ≤
      Real.sqrt (1 + η) * Real.sqrt (μ.real Set.univ) * M := by
    calc Real.sqrt (∫ a, (hyperinterp w x Φ (p - f) a) ^ 2 ∂μ)
        ≤ Real.sqrt (1 + η) * Real.sqrt (quadInner w x (p - f) (p - f)) :=
          hyperinterp_sub_norm_le hw hΦ hrel (p - f)
      _ ≤ Real.sqrt (1 + η) * Real.sqrt (M ^ 2 * μ.real Set.univ) := by gcongr
      _ = Real.sqrt (1 + η) * Real.sqrt (μ.real Set.univ) * M := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]; ring
  linarith

end UnfetteredHyperinterpolation

/-! ### 4. Discrete Weighted Least-Squares $L^2(\mu)$ Error Bounds
(`prop:approx-discrete-ls-error`) -/

section DiscreteLSError

variable {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace α]

/-- **General discrete least-squares $L^2(\mu)$ error bound via `l2CondNumber`**:
when `0 < mzLowerConst w x Φ` and `1 ∈ span Φ` (without assuming exactness on constants),
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + √(cond_2(G_Φ))) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_l2CondNumber {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ)
    (hAstar : 0 < mzLowerConst w x Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (massMatrix w x Φ).l2CondNumber) * Real.sqrt (μ.real Set.univ) * M := by
  have hG : (massMatrix w x Φ).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos w x Φ).mpr hAstar
  have hp_fixed : lsApprox w x Φ p = p := lsApprox_eq_self_of_mem_span hG hp
  have htri := sqrt_integral_sq_sub_le_const_add hΦ hone hf_meas hp
    (lsApprox_mem_span w x Φ f) hM hbound
  have hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
      (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
    (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hsum_le : ∑ l : κ, w l ≤ mzUpperConst w x Φ * μ.real Set.univ := by
    simpa [quadInner_apply] using hMZ.le_upper hone
  have hdiv_le : (∑ l : κ, w l) / mzLowerConst w x Φ ≤
      (massMatrix w x Φ).l2CondNumber * μ.real Set.univ := by
    rw [l2CondNumber_massMatrix_eq_div w x Φ hAstar, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_le hAstar.le
  have h2_eq (a : α) : p a - lsApprox w x Φ f a = lsApprox w x Φ (p - f) a := by
    rw [lsApprox_sub, hp_fixed]; rfl
  have h2 : Real.sqrt (∫ a, (p a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      Real.sqrt (massMatrix w x Φ).l2CondNumber * Real.sqrt (μ.real Set.univ) * M := by
    simp_rw [h2_eq]
    calc Real.sqrt (∫ a, (lsApprox w x Φ (p - f) a) ^ 2 ∂μ)
        ≤ Real.sqrt ((∑ l : κ, w l) / mzLowerConst w x Φ) * M :=
          lsApprox_sub_norm_le hw hΦ hAstar hM fun l ↦ by
            simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
      _ ≤ Real.sqrt ((massMatrix w x Φ).l2CondNumber * μ.real Set.univ) * M := by gcongr
      _ = Real.sqrt (massMatrix w x Φ).l2CondNumber * Real.sqrt (μ.real Set.univ) * M := by
          rw [Real.sqrt_mul (Matrix.l2CondNumber_nonneg _), mul_assoc]
  linarith

/-- **Weak MZ bounds form of general least-squares $L^2(\mu)$ error (via `l2CondNumber`)**:
under `HasWeakMZBounds w x μ (span Φ) A B` with `0 < A` and `1 ∈ span Φ`,
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + √(cond_2(G_Φ))) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_l2CondNumber_of_weakMZBounds {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) {A B : ℝ}
    (hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B) (hA : 0 < A)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (massMatrix w x Φ).l2CondNumber) * Real.sqrt (μ.real Set.univ) * M :=
  l2_error_sub_lsApprox_le_l2CondNumber hw hΦ
    (hA.trans_le ((hasWeakMZBounds_span_iff hΦ).mp hMZ).1) hone hf_meas hp hM hbound

/-- **Weak MZ bounds form of general least-squares $L^2(\mu)$ error (via `B / A`)**:
under `HasWeakMZBounds w x μ (span Φ) A B` with `0 < A` and `1 ∈ span Φ`,
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + √(B / A)) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_of_weakMZBounds {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ)
    {A B : ℝ} (hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B)
    (hA : 0 < A) (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (B / A)) * Real.sqrt (μ.real Set.univ) * M := by
  obtain ⟨hAle, hBle⟩ := (hasWeakMZBounds_span_iff hΦ).mp hMZ
  have hAstar : 0 < mzLowerConst w x Φ := hA.trans_le hAle
  have hcond_le : (massMatrix w x Φ).l2CondNumber ≤ B / A := by
    rw [l2CondNumber_massMatrix_eq_div w x Φ hAstar]
    exact div_le_div₀ (by linarith [mzLowerConst_le_mzUpperConst w x Φ]) hBle hA hAle
  have hbase := l2_error_sub_lsApprox_le_l2CondNumber hw hΦ hAstar hone hf_meas hp hM hbound
  have hsqrt_le : Real.sqrt (massMatrix w x Φ).l2CondNumber ≤ Real.sqrt (B / A) :=
    Real.sqrt_le_sqrt hcond_le
  have hmul : 0 ≤ Real.sqrt (μ.real Set.univ) * M := by positivity
  nlinarith

/-- **Weak MZ relative-error form of general least-squares $L^2(\mu)$ error**:
under `HasWeakMZRelError w x μ (span Φ) η` with `η < 1` and `1 ∈ span Φ`,
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + √((1 + η) / (1 - η))) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_of_weakMZRelError {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (hη : η < 1) (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt ((1 + η) / (1 - η))) * Real.sqrt (μ.real Set.univ) * M :=
  l2_error_sub_lsApprox_le_of_weakMZBounds hw hΦ hrel.hasWeakMZBounds (sub_pos.mpr hη)
    hone hf_meas hp hM hbound

/-- **Refined least-squares $L^2(\mu)$ error bound under exactness on constants (via `A*(Φ)`)**:
assuming `∑ l, w l = μ.real Set.univ` and `0 < mzLowerConst w x Φ` (without assuming `1 ∈ span Φ`
or `η < 1`), `‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + 1 / √(A*(Φ))) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_mzLowerConst_of_sum_weights {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    (hAstar : 0 < mzLowerConst w x Φ) {f p : α → ℝ} (_hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (mzLowerConst w x Φ)) * Real.sqrt (μ.real Set.univ) * M := by
  have hG : (massMatrix w x Φ).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos w x Φ).mpr hAstar
  have hp_fixed : lsApprox w x Φ p = p := lsApprox_eq_self_of_mem_span hG hp
  have hpt (a : α) :
      |f a - lsApprox w x Φ f a| ≤ M + |lsApprox w x Φ (p - f) a| + |(0 : α → ℝ) a| := by
    have hsub := congrFun (lsApprox_sub w x Φ p f) a
    rw [hp_fixed] at hsub; dsimp only [Pi.sub_apply] at hsub
    have hid : f a - lsApprox w x Φ f a = (f a - p a) + lsApprox w x Φ (p - f) a := by linarith
    rw [hid]
    simpa using le_trans (abs_add_le (f a - p a) (lsApprox w x Φ (p - f) a))
      (add_le_add (hbound a) le_rfl)
  have htri := sqrt_integral_sq_le_const_add_two_span hΦ
    (lsApprox_mem_span w x Φ (p - f)) (Submodule.zero_mem _) hM hpt
  have h2 : Real.sqrt (∫ a, (lsApprox w x Φ (p - f) a) ^ 2 ∂μ) ≤
      (1 / Real.sqrt (mzLowerConst w x Φ)) * Real.sqrt (μ.real Set.univ) * M := by
    calc Real.sqrt (∫ a, (lsApprox w x Φ (p - f) a) ^ 2 ∂μ)
        ≤ Real.sqrt ((∑ l : κ, w l) / mzLowerConst w x Φ) * M :=
          lsApprox_sub_norm_le hw hΦ hAstar hM fun l ↦ by
            simpa [Pi.sub_apply, abs_sub_comm] using hbound (x l)
      _ = (1 / Real.sqrt (mzLowerConst w x Φ)) * Real.sqrt (μ.real Set.univ) * M := by
          rw [hsum, Real.sqrt_div MeasureTheory.measureReal_nonneg]; ring
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, Real.sqrt_zero, add_zero] at htri
  linarith

/-- **Refined least-squares $L^2(\mu)$ error bound under exactness on constants (via `A`)**:
assuming `∑ l, w l = μ.real Set.univ` and `HasWeakMZBounds w x μ (span Φ) A B` with `0 < A`,
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + 1 / √A) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_of_weakMZBounds_of_sum_weights {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ) {A B : ℝ}
    (hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B) (hA : 0 < A)
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt A) * Real.sqrt (μ.real Set.univ) * M := by
  have hAle : A ≤ mzLowerConst w x Φ := ((hasWeakMZBounds_span_iff hΦ).mp hMZ).1
  have hbase := l2_error_sub_lsApprox_le_mzLowerConst_of_sum_weights hw hΦ hsum
    (hA.trans_le hAle) hf_meas hp hM hbound
  have hinv_le : 1 / Real.sqrt (mzLowerConst w x Φ) ≤ 1 / Real.sqrt A :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt hAle)
  have hmul : 0 ≤ Real.sqrt (μ.real Set.univ) * M := by positivity
  nlinarith

/-- **Refined least-squares $L^2(\mu)$ error bound under exactness on constants (via `η < 1`)**:
assuming `∑ l, w l = μ.real Set.univ` and `HasWeakMZRelError w x μ (span Φ) η` with `η < 1`,
`‖f - lsApprox w x Φ f‖_{L^2(μ)} ≤ (1 + 1 / √(1 - η)) * √(μ.real Set.univ) * M`. -/
theorem l2_error_sub_lsApprox_le_of_weakMZRelError_of_sum_weights {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ) {η : ℝ}
    (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η) (hη : η < 1)
    {f p : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, |f a - p a| ≤ M) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * M :=
  l2_error_sub_lsApprox_le_of_weakMZBounds_of_sum_weights hw hΦ hsum hrel.hasWeakMZBounds
    (sub_pos.mpr hη) hf_meas hp hM hbound

end DiscreteLSError

/-! ### 5. Best Uniform Subspace Error on Compact Spaces -/

section BestSubspaceError

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]

/-- Best uniform approximation error `inf_{p ∈ W} ‖f - p‖` of `f : C(α, ℝ)` from a linear
subspace `W : Submodule ℝ C(α, ℝ)` on a compact space `α`. -/
noncomputable def bestSubspaceError (W : Submodule ℝ C(α, ℝ)) (f : C(α, ℝ)) : ℝ :=
  sInf (Set.range fun p : W ↦ ‖f - p.val‖)

theorem bestSubspaceError_def (W : Submodule ℝ C(α, ℝ)) (f : C(α, ℝ)) :
    bestSubspaceError W f = sInf (Set.range fun p : W ↦ ‖f - p.val‖) := rfl

/-- The best uniform subspace approximation error is nonnegative. -/
theorem bestSubspaceError_nonneg (W : Submodule ℝ C(α, ℝ)) (f : C(α, ℝ)) :
    0 ≤ bestSubspaceError W f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Any `p ∈ W` bounds `bestSubspaceError W f` above by `‖f - p‖`. -/
theorem bestSubspaceError_le_of_mem {W : Submodule ℝ C(α, ℝ)} (f : C(α, ℝ)) {p : C(α, ℝ)}
    (hp : p ∈ W) : bestSubspaceError W f ≤ ‖f - p‖ :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

/-- The best uniform subspace approximation error of `0` is `0`. -/
@[simp, grind =]
theorem bestSubspaceError_zero (W : Submodule ℝ C(α, ℝ)) :
    bestSubspaceError W 0 = 0 := by
  refine le_antisymm ?_ (bestSubspaceError_nonneg W 0)
  simpa using bestSubspaceError_le_of_mem (0 : C(α, ℝ)) W.zero_mem

/-- Testing against `0 ∈ W` bounds `bestSubspaceError W f` above by `‖f‖`. -/
theorem bestSubspaceError_le_norm (W : Submodule ℝ C(α, ℝ)) (f : C(α, ℝ)) :
    bestSubspaceError W f ≤ ‖f‖ := by
  simpa using bestSubspaceError_le_of_mem f W.zero_mem

/-- Monotonicity in the subspace: if `W₁ ≤ W₂`, then
`bestSubspaceError W₂ f ≤ bestSubspaceError W₁ f`. -/
theorem bestSubspaceError_mono {W₁ W₂ : Submodule ℝ C(α, ℝ)} (hW : W₁ ≤ W₂) (f : C(α, ℝ)) :
    bestSubspaceError W₂ f ≤ bestSubspaceError W₁ f := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩; exact bestSubspaceError_le_of_mem f (hW p.property)

/-- **Attainment of best uniform subspace approximation**: on any compact space `α`, every
finite-dimensional subspace `W : Submodule ℝ C(α, ℝ)` contains a best uniform approximant `p`
satisfying `‖f - p‖ = bestSubspaceError W f`. -/
theorem exists_bestSubspaceApproximant (W : Submodule ℝ C(α, ℝ)) [FiniteDimensional ℝ W]
    (f : C(α, ℝ)) :
    ∃ p ∈ W, ‖f - p‖ = bestSubspaceError W f := by
  let K : Set W := Metric.closedBall 0 (2 * ‖f‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * ‖f‖)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : ContinuousOn (fun v : W ↦ ‖f - v.val‖) K := by fun_prop
  obtain ⟨p₀, -, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hp₀_le_norm : ‖f - p₀.val‖ ≤ ‖f‖ := by
    have h0K : (0 : W) ∈ K := Metric.mem_closedBall_self (by positivity)
    simpa using hp₀_min h0K
  have hp₀_all : ∀ v : W, ‖f - p₀.val‖ ≤ ‖f - v.val‖ := fun v ↦ by
    by_cases hv : v ∈ K
    · exact hp₀_min hv
    · have hv_gt : 2 * ‖f‖ < ‖v.val‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.val‖ - ‖f‖ ≤ ‖f - v.val‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le v.val f
      linarith
  refine ⟨p₀.val, p₀.property, le_antisymm ?_ (bestSubspaceError_le_of_mem f p₀.property)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩; exact hp₀_all q

/-- Subadditivity of `bestSubspaceError` on finite-dimensional subspaces. -/
theorem bestSubspaceError_add_le (W : Submodule ℝ C(α, ℝ)) [FiniteDimensional ℝ W]
    (f g : C(α, ℝ)) :
    bestSubspaceError W (f + g) ≤ bestSubspaceError W f + bestSubspaceError W g := by
  obtain ⟨p, hp, hpf⟩ := exists_bestSubspaceApproximant W f
  obtain ⟨q, hq, hqg⟩ := exists_bestSubspaceApproximant W g
  calc bestSubspaceError W (f + g)
      ≤ ‖(f + g) - (p + q)‖ := bestSubspaceError_le_of_mem (f + g) (add_mem hp hq)
    _ = ‖(f - p) + (g - q)‖ := by rw [add_sub_add_comm]
    _ ≤ ‖f - p‖ + ‖g - q‖ := norm_add_le _ _
    _ = bestSubspaceError W f + bestSubspaceError W g := by rw [hpf, hqg]

/-- Vanishing of `bestSubspaceError W f` characterizes membership `f ∈ W` when
`[FiniteDimensional ℝ W]`. -/
theorem bestSubspaceError_eq_zero_iff (W : Submodule ℝ C(α, ℝ)) [FiniteDimensional ℝ W]
    (f : C(α, ℝ)) :
    bestSubspaceError W f = 0 ↔ f ∈ W := by
  constructor
  · intro h
    obtain ⟨p, hp, hperr⟩ := exists_bestSubspaceApproximant W f
    exact (sub_eq_zero.mp (norm_eq_zero.mp (hperr.trans h))) ▸ hp
  · intro hf
    exact le_antisymm (by simpa using bestSubspaceError_le_of_mem f hf)
      (bestSubspaceError_nonneg W f)

section CompactSpanBridges

omit [CompactSpace α] in
/-- The continuous function subspace in `C(α, ℝ)` spanned by a continuous family `Φ`. -/
noncomputable def spanContinuous {ι : Type*} (Φ : ι → α → ℝ)
    (hΦ_cont : ∀ i : ι, Continuous (Φ i)) : Submodule ℝ C(α, ℝ) :=
  Submodule.span ℝ (Set.range fun i ↦ (⟨Φ i, hΦ_cont i⟩ : C(α, ℝ)))

omit [CompactSpace α] in
theorem spanContinuous_def {ι : Type*} (Φ : ι → α → ℝ)
    (hΦ_cont : ∀ i : ι, Continuous (Φ i)) :
    spanContinuous Φ hΦ_cont =
      Submodule.span ℝ (Set.range fun i ↦ (⟨Φ i, hΦ_cont i⟩ : C(α, ℝ))) := rfl

omit [CompactSpace α] in
/-- Membership in `spanContinuous Φ hΦ_cont` coincides with pointwise-function membership in
`Submodule.span ℝ (Set.range Φ)`. -/
theorem mem_spanContinuous_iff {ι : Type*} (Φ : ι → α → ℝ)
    (hΦ_cont : ∀ i : ι, Continuous (Φ i)) (p : C(α, ℝ)) :
    p ∈ spanContinuous Φ hΦ_cont ↔ (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ) := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem _ hmem => obtain ⟨i, rfl⟩ := hmem; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  · intro hp
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hp
    obtain ⟨c, hc⟩ := hp
    let q : C(α, ℝ) := c.sum fun i r ↦ r • (⟨Φ i, hΦ_cont i⟩ : C(α, ℝ))
    have hq_mem : q ∈ spanContinuous Φ hΦ_cont :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hq_eq : q = p := by
      ext a
      have ha := congrFun hc a
      change (c.sum fun i r ↦ r • (⟨Φ i, hΦ_cont i⟩ : C(α, ℝ))) a = p a
      rw [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
      simpa [Finsupp.sum, Finset.sum_apply, smul_eq_mul] using ha
    exact hq_eq ▸ hq_mem

omit [CompactSpace α] in
private lemma finiteDimensional_of_coe_mem_span {ι : Type*} [Finite ι] {Φ : ι → α → ℝ}
    {W : Submodule ℝ C(α, ℝ)} (hW : ∀ q ∈ W, (q : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ)) :
    FiniteDimensional ℝ W := by
  let coeLM : W →ₗ[ℝ] Submodule.span ℝ (Set.range Φ) :=
    { toFun := fun q ↦ ⟨(q.val : α → ℝ), hW q.val q.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoe_inj : Function.Injective coeLM := fun _ _ h ↦
    Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range Φ)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range Φ)
  exact FiniteDimensional.of_injective coeLM hcoe_inj

private lemma exists_bestSubspaceApproximant_mem_span {ι : Type*} [Finite ι] {Φ : ι → α → ℝ}
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) :
    ∃ p : C(α, ℝ), (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ) ∧
      ∀ a, |f a - p a| ≤ bestSubspaceError V f := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_coe_mem_span hV
  obtain ⟨p, hp, hp_err⟩ := exists_bestSubspaceApproximant V f
  exact ⟨p, hV p hp, fun a ↦ by
    rw [← hp_err]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - p) a⟩

/-- Subspace comparison (`E_{V_Φ}(f) ≤ E_W(f)`): for any `W : Submodule ℝ C(α, ℝ)` contained
pointwise in `Submodule.span ℝ (Set.range Φ)`, `bestSubspaceError (spanContinuous Φ hΦ_cont) f ≤
bestSubspaceError W f`. -/
theorem bestSubspaceError_spanContinuous_le {ι : Type*} (Φ : ι → α → ℝ)
    (hΦ_cont : ∀ i : ι, Continuous (Φ i)) {W : Submodule ℝ C(α, ℝ)}
    (hW : ∀ q ∈ W, (q : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ)) (f : C(α, ℝ)) :
    bestSubspaceError (spanContinuous Φ hΦ_cont) f ≤ bestSubspaceError W f :=
  bestSubspaceError_mono (fun q hq ↦ (mem_spanContinuous_iff Φ hΦ_cont q).mpr (hW q hq)) f

/-- **Best uniform error (`E_k(f)`) form of partially exact hyperinterpolation**. -/
theorem l2_error_sub_hyperinterp_le_bestSubspaceError_of_exact_subspace
    {κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) {W : Submodule ℝ C(α, ℝ)}
    (hW : ∀ q ∈ W, (q : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (hone : (1 : C(α, ℝ)) ∈ W)
    (hexact : ∀ u ∈ W, ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      quadInner w x u v = ∫ a, u a * v a ∂μ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (hη : η < 1) (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * bestSubspaceError W f := by
  have : FiniteDimensional ℝ W := finiteDimensional_of_coe_mem_span hW
  obtain ⟨q, hq, hq_err⟩ := exists_bestSubspaceApproximant W f
  let W' : Submodule ℝ (α → ℝ) := W.map (FunLike.coeLinearMap ℝ C(α, ℝ))
  have hW' : W' ≤ Submodule.span ℝ (Set.range Φ) := by rintro _ ⟨u, hu, rfl⟩; exact hW u hu
  have hone' : (fun _ : α ↦ (1 : ℝ)) ∈ W' := ⟨1, hone, by ext a; rfl⟩
  have hexact' : ∀ u ∈ W', ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      quadInner w x u v = ∫ a, u a * v a ∂μ := by rintro _ ⟨u, hu, rfl⟩ v hv; exact hexact u hu v hv
  exact l2_error_sub_hyperinterp_le_of_exact_subspace hw hΦ hW' hone' hexact' hrel hη
    hf_meas ⟨q, hq, rfl⟩ (bestSubspaceError_nonneg W f) fun a ↦ by
      rw [← hq_err]; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - q) a

/-- **Best uniform error (`E_n(f)`) form of unfettered hyperinterpolation for a given best
approximant `pStar`**, retaining the aliasing residual `‖pStar - hyperinterp w x Φ pStar‖_{L^2}`.
-/
theorem l2_error_sub_hyperinterp_le_of_isBestSubspaceApproximant_of_sum_weights
    {κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (hη : 0 ≤ η) {V : Submodule ℝ C(α, ℝ)}
    (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) {pStar : C(α, ℝ)} (hpStar : pStar ∈ V)
    (hpStar_err : ‖f - pStar‖ = bestSubspaceError V f) :
    Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (1 + η)) * Real.sqrt (μ.real Set.univ) * bestSubspaceError V f +
        Real.sqrt (∫ a, (pStar a - hyperinterp w x Φ pStar a) ^ 2 ∂μ) :=
  l2_error_sub_hyperinterp_le_of_sum_weights hw hΦ hsum hrel hη hf_meas
    (hV pStar hpStar) (bestSubspaceError_nonneg V f) fun a ↦ by
      rw [← hpStar_err]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - pStar) a

/-- **Best uniform error (`E_n(f)`) attainment form of unfettered hyperinterpolation**:
there exists a best uniform approximant `pStar ∈ V` attaining `bestSubspaceError V f` with the
aliasing residual `‖pStar - hyperinterp w x Φ pStar‖_{L^2(μ)}`. -/
theorem l2_error_sub_hyperinterp_le_bestSubspaceError_of_sum_weights
    {κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η)
    (hη : 0 ≤ η) {V : Submodule ℝ C(α, ℝ)}
    (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    ∃ pStar ∈ V, ‖f - pStar‖ = bestSubspaceError V f ∧
      Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt (1 + η)) * Real.sqrt (μ.real Set.univ) * bestSubspaceError V f +
          Real.sqrt (∫ a, (pStar a - hyperinterp w x Φ pStar a) ^ 2 ∂μ) := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_coe_mem_span hV
  obtain ⟨pStar, hpStar, hpStar_err⟩ := exists_bestSubspaceApproximant V f
  exact ⟨pStar, hpStar, hpStar_err,
    l2_error_sub_hyperinterp_le_of_isBestSubspaceApproximant_of_sum_weights hw hΦ hsum hrel hη
      hV f hf_meas hpStar hpStar_err⟩

/-- Specialization of `l2_error_sub_hyperinterp_le_bestSubspaceError_of_sum_weights` to
`V = spanContinuous Φ hΦ_cont` (`E_n(f)`). -/
theorem l2_error_sub_hyperinterp_le_bestSubspaceError_spanContinuous_of_sum_weights
    {κ ι : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} (hΦ_cont : ∀ i : ι, Continuous (Φ i)) {μ : Measure α}
    [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ)
    (hsum : ∑ l : κ, w l = μ.real Set.univ) {η : ℝ}
    (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η) (hη : 0 ≤ η)
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    ∃ pStar ∈ spanContinuous Φ hΦ_cont,
      ‖f - pStar‖ = bestSubspaceError (spanContinuous Φ hΦ_cont) f ∧
      Real.sqrt (∫ a, (f a - hyperinterp w x Φ f a) ^ 2 ∂μ) ≤
        (1 + Real.sqrt (1 + η)) * Real.sqrt (μ.real Set.univ) *
            bestSubspaceError (spanContinuous Φ hΦ_cont) f +
          Real.sqrt (∫ a, (pStar a - hyperinterp w x Φ pStar a) ^ 2 ∂μ) :=
  l2_error_sub_hyperinterp_le_bestSubspaceError_of_sum_weights hw hΦ hsum hrel hη
    (fun p hp ↦ (mem_spanContinuous_iff Φ hΦ_cont p).mp hp) f hf_meas

section CompactLSBridges

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace α]

/-- **Best uniform error (`bestSubspaceError V f`) form of discrete least-squares bound via
`l2CondNumber`**. -/
theorem l2_error_sub_lsApprox_le_l2CondNumber_bestSubspaceError {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) (hAstar : 0 < mzLowerConst w x Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (massMatrix w x Φ).l2CondNumber) * Real.sqrt (μ.real Set.univ) *
        bestSubspaceError V f := by
  obtain ⟨p, hp, hbound⟩ := exists_bestSubspaceApproximant_mem_span hV f
  exact l2_error_sub_lsApprox_le_l2CondNumber hw hΦ hAstar hone hf_meas hp
    (bestSubspaceError_nonneg V f) hbound

/-- **Best uniform error (`bestSubspaceError V f`) form of discrete least-squares bound via
`B / A`**. -/
theorem l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZBounds {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) {A B : ℝ}
    (hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B) (hA : 0 < A)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt (B / A)) * Real.sqrt (μ.real Set.univ) * bestSubspaceError V f := by
  obtain ⟨p, hp, hbound⟩ := exists_bestSubspaceApproximant_mem_span hV f
  exact l2_error_sub_lsApprox_le_of_weakMZBounds hw hΦ hMZ hA hone hf_meas hp
    (bestSubspaceError_nonneg V f) hbound

/-- **Best uniform error (`bestSubspaceError V f`) form of discrete least-squares bound via
`(1 + η) / (1 - η)`**. -/
theorem l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZRelError {w : κ → ℝ} {x : κ → α}
    {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ] (hw : ∀ l, 0 ≤ w l)
    (hΦ : IsL2Orthonormal μ Φ) {η : ℝ}
    (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η) (hη : η < 1)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + Real.sqrt ((1 + η) / (1 - η))) * Real.sqrt (μ.real Set.univ) *
        bestSubspaceError V f :=
  l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZBounds hw hΦ hrel.hasWeakMZBounds
    (sub_pos.mpr hη) hone hV f hf_meas

/-- **Refined `bestSubspaceError V f` bound for discrete least squares via `1 / √(A*(Φ))`** under
`∑ l, w l = μ.real Set.univ`. -/
theorem l2_error_sub_lsApprox_le_mzLowerConst_bestSubspaceError_of_sum_weights
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    (hAstar : 0 < mzLowerConst w x Φ) {V : Submodule ℝ C(α, ℝ)}
    (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (mzLowerConst w x Φ)) * Real.sqrt (μ.real Set.univ) *
        bestSubspaceError V f := by
  obtain ⟨p, hp, hbound⟩ := exists_bestSubspaceApproximant_mem_span hV f
  exact l2_error_sub_lsApprox_le_mzLowerConst_of_sum_weights hw hΦ hsum hAstar hf_meas hp
    (bestSubspaceError_nonneg V f) hbound

/-- **Refined `bestSubspaceError V f` bound for discrete least squares via `1 / √A`** under
`∑ l, w l = μ.real Set.univ`. -/
theorem l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZBounds_of_sum_weights
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    {A B : ℝ} (hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B) (hA : 0 < A)
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt A) * Real.sqrt (μ.real Set.univ) * bestSubspaceError V f := by
  obtain ⟨p, hp, hbound⟩ := exists_bestSubspaceApproximant_mem_span hV f
  exact l2_error_sub_lsApprox_le_of_weakMZBounds_of_sum_weights hw hΦ hsum hMZ hA hf_meas hp
    (bestSubspaceError_nonneg V f) hbound

/-- **Refined `bestSubspaceError V f` bound for discrete least squares via `1 / √(1 - η)`** under
`∑ l, w l = μ.real Set.univ` and `η < 1`. -/
theorem l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZRelError_of_sum_weights
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hw : ∀ l, 0 ≤ w l) (hΦ : IsL2Orthonormal μ Φ) (hsum : ∑ l : κ, w l = μ.real Set.univ)
    {η : ℝ} (hrel : HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η) (hη : η < 1)
    {V : Submodule ℝ C(α, ℝ)} (hV : ∀ p ∈ V, (p : α → ℝ) ∈ Submodule.span ℝ (Set.range Φ))
    (f : C(α, ℝ)) (hf_meas : AEStronglyMeasurable f μ) :
    Real.sqrt (∫ a, (f a - lsApprox w x Φ f a) ^ 2 ∂μ) ≤
      (1 + 1 / Real.sqrt (1 - η)) * Real.sqrt (μ.real Set.univ) * bestSubspaceError V f :=
  l2_error_sub_lsApprox_le_bestSubspaceError_of_weakMZBounds_of_sum_weights hw hΦ hsum
    hrel.hasWeakMZBounds (sub_pos.mpr hη) hV f hf_meas

end CompactLSBridges

end CompactSpanBridges

end BestSubspaceError

/-! ### 6. Weighted Discrete $\ell^2_u$ Norm and Relative Error
(`def:approx-weighted-l2-norm`, `prop:approx-weighted-l2-error`) -/

section WeightedL2Error

section BasicWeightedL2

variable {α κ : Type*} [Fintype κ]

/-- Weighted discrete $\ell^2_w$ seminorm `√(quadInner w x v v)` at nodes `x` with weights `w`. -/
noncomputable def weightedL2Norm (w : κ → ℝ) (x : κ → α) (v : α → ℝ) : ℝ :=
  Real.sqrt (quadInner w x v v)

theorem weightedL2Norm_def (w : κ → ℝ) (x : κ → α) (v : α → ℝ) :
    weightedL2Norm w x v = Real.sqrt (quadInner w x v v) := rfl

/-- Weighted discrete $\ell^2_w$ relative error `weightedL2Norm w x (p - f) / weightedL2Norm w x f`.
-/
noncomputable def weightedRelL2Error (w : κ → ℝ) (x : κ → α) (f p : α → ℝ) : ℝ :=
  weightedL2Norm w x (fun a ↦ p a - f a) / weightedL2Norm w x f

theorem weightedRelL2Error_def (w : κ → ℝ) (x : κ → α) (f p : α → ℝ) :
    weightedRelL2Error w x f p =
      weightedL2Norm w x (fun a ↦ p a - f a) / weightedL2Norm w x f := rfl

/-- Nonnegativity of `Quadrature.weightedL2Norm`. -/
theorem weightedL2Norm_nonneg (w : κ → ℝ) (x : κ → α) (v : α → ℝ) :
    0 ≤ weightedL2Norm w x v := Real.sqrt_nonneg _

/-- Squared-norm identity `weightedL2Norm w x v ^ 2 = quadInner w x v v` for `∀ l, 0 ≤ w l`. -/
theorem weightedL2Norm_sq {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α) (v : α → ℝ) :
    weightedL2Norm w x v ^ 2 = quadInner w x v v := Real.sq_sqrt (quadInner_self_nonneg hw x v)

/-- Zero vanishing of `Quadrature.weightedL2Norm`. -/
@[simp, grind =] theorem weightedL2Norm_zero (w : κ → ℝ) (x : κ → α) :
    weightedL2Norm w x 0 = 0 := by simp [weightedL2Norm_def]

/-- Sign invariance of `Quadrature.weightedL2Norm`. -/
@[simp, grind =] theorem weightedL2Norm_neg (w : κ → ℝ) (x : κ → α) (v : α → ℝ) :
    weightedL2Norm w x (-v) = weightedL2Norm w x v := by simp [weightedL2Norm_def, quadInner_apply]

/-- Symmetry of `weightedL2Norm w x (u - v)`. -/
theorem weightedL2Norm_sub_comm (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) :
    weightedL2Norm w x (u - v) = weightedL2Norm w x (v - u) := by
  rw [← weightedL2Norm_neg w x (u - v), neg_sub]

/-- Absolute homogeneity of `Quadrature.weightedL2Norm`. -/
@[simp, grind =] theorem weightedL2Norm_smul (w : κ → ℝ) (x : κ → α) (c : ℝ) (v : α → ℝ) :
    weightedL2Norm w x (c • v) = |c| * weightedL2Norm w x v := by
  rw [weightedL2Norm_def, weightedL2Norm_def, quadInner_smul_left, quadInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Pointwise scalar-multiplication form of `weightedL2Norm_smul`. -/
theorem weightedL2Norm_const_mul (w : κ → ℝ) (x : κ → α) (c : ℝ) (v : α → ℝ) :
    weightedL2Norm w x (fun a ↦ c * v a) = |c| * weightedL2Norm w x v :=
  weightedL2Norm_smul w x c v

/-- Triangle inequality for `Quadrature.weightedL2Norm` under nonnegative weights. -/
theorem weightedL2Norm_add_le {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α) (u v : α → ℝ) :
    weightedL2Norm w x (u + v) ≤ weightedL2Norm w x u + weightedL2Norm w x v :=
  quadInner_add_self_le hw x u v

/-- Under `∀ l, 0 < w l`, `weightedL2Norm w x v = 0` iff `v` vanishes at all `x l`. -/
theorem weightedL2Norm_eq_zero_iff_of_pos {w : κ → ℝ} (hw : ∀ l, 0 < w l) (x : κ → α)
    (v : α → ℝ) :
    weightedL2Norm w x v = 0 ↔ ∀ l : κ, v (x l) = 0 := by
  have hw_nn : ∀ l, 0 ≤ w l := fun l ↦ (hw l).le
  rw [weightedL2Norm_def, Real.sqrt_eq_zero (quadInner_self_nonneg hw_nn x v), quadInner_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ by
      rw [mul_assoc]; exact mul_nonneg (hw_nn l) (mul_self_nonneg _)]
  refine ⟨fun h l ↦ ?_, fun h l _ ↦ by simp [h l]⟩
  have hl := h l (Finset.mem_univ l)
  rw [mul_assoc, mul_eq_zero, mul_self_eq_zero] at hl
  exact hl.resolve_left (hw l).ne'

/-- Nonnegativity of `Quadrature.weightedRelL2Error`. -/
theorem weightedRelL2Error_nonneg (w : κ → ℝ) (x : κ → α) (f p : α → ℝ) :
    0 ≤ weightedRelL2Error w x f p :=
  div_nonneg (weightedL2Norm_nonneg w x _) (weightedL2Norm_nonneg w x _)

/-- Self-error vanishing: `weightedRelL2Error w x f f = 0`. -/
@[simp, grind =] theorem weightedRelL2Error_self (w : κ → ℝ) (x : κ → α) (f : α → ℝ) :
    weightedRelL2Error w x f f = 0 := by
  simp [weightedRelL2Error_def, show (fun _ : α ↦ (0 : ℝ)) = 0 from rfl]

/-- Totalized-denominator behavior: `weightedRelL2Error w x 0 p = 0`. -/
@[simp, grind =] theorem weightedRelL2Error_zero_left (w : κ → ℝ) (x : κ → α) (p : α → ℝ) :
    weightedRelL2Error w x 0 p = 0 := by simp [weightedRelL2Error_def]

/-- Scale invariance of `Quadrature.weightedRelL2Error` under nonzero scalar `c`. -/
theorem weightedRelL2Error_smul (w : κ → ℝ) (x : κ → α) {c : ℝ} (hc : c ≠ 0) (f p : α → ℝ) :
    weightedRelL2Error w x (c • f) (c • p) = weightedRelL2Error w x f p := by
  have hsub : (fun a ↦ (c • p) a - (c • f) a) = c • fun a ↦ p a - f a := by
    ext a; simp [smul_eq_mul, mul_sub]
  rw [weightedRelL2Error_def, weightedRelL2Error_def, hsub, weightedL2Norm_smul,
    weightedL2Norm_smul]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Pointwise scalar-multiplication invariance of `weightedRelL2Error`. -/
theorem weightedRelL2Error_const_mul (w : κ → ℝ) (x : κ → α) {c : ℝ} (hc : c ≠ 0)
    (f p : α → ℝ) :
    weightedRelL2Error w x (fun a ↦ c * f a) (fun a ↦ c * p a) = weightedRelL2Error w x f p :=
  weightedRelL2Error_smul w x hc f p

/-- Under `∀ l, 0 < w l` and `0 < weightedL2Norm w x f`, `weightedRelL2Error w x f p = 0` iff
`∀ l, p (x l) = f (x l)`. -/
theorem weightedRelL2Error_eq_zero_iff {w : κ → ℝ} (hw : ∀ l, 0 < w l) (x : κ → α)
    {f p : α → ℝ} (hf : 0 < weightedL2Norm w x f) :
    weightedRelL2Error w x f p = 0 ↔ ∀ l : κ, p (x l) = f (x l) := by
  rw [weightedRelL2Error_def, div_eq_zero_iff, or_iff_left hf.ne',
    weightedL2Norm_eq_zero_iff_of_pos hw x]
  simp_rw [sub_eq_zero]

/-- Exactness coincidence for `weightedL2Norm` against `L^2(μ)`. -/
theorem weightedL2Norm_eq_sqrt_integral_sq [MeasurableSpace α] (w : κ → ℝ) (x : κ → α)
    (μ : Measure α) {v : α → ℝ} (hexact : quadInner w x v v = ∫ a, v a ^ 2 ∂μ) :
    weightedL2Norm w x v = Real.sqrt (∫ a, v a ^ 2 ∂μ) := by rw [weightedL2Norm_def, hexact]

/-- Exactness coincidence for `weightedRelL2Error` against `‖p - f‖_{L^2(μ)} / ‖f‖_{L^2(μ)}`. -/
theorem weightedRelL2Error_eq_div [MeasurableSpace α] (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    {f p : α → ℝ}
    (herr : quadInner w x (fun a ↦ p a - f a) (fun a ↦ p a - f a) = ∫ a, (p a - f a) ^ 2 ∂μ)
    (href : quadInner w x f f = ∫ a, f a ^ 2 ∂μ) :
    weightedRelL2Error w x f p =
      Real.sqrt (∫ a, (p a - f a) ^ 2 ∂μ) / Real.sqrt (∫ a, f a ^ 2 ∂μ) := by
  rw [weightedRelL2Error_def, weightedL2Norm_eq_sqrt_integral_sq w x μ herr,
    weightedL2Norm_eq_sqrt_integral_sq w x μ href]

end BasicWeightedL2

/-- **Convergence of weighted discrete relative error**: whenever `(w r, x r)` converges on
`(p - f)^2` and `f^2` to `∫ (p - f)^2 ∂μ` and `∫ f^2 ∂μ > 0`, `weightedRelL2Error (w r) (x r) f p`
converges to `Real.sqrt (∫ (p - f)^2 ∂μ) / Real.sqrt (∫ f^2 ∂μ)`. -/
theorem tendsto_weightedRelL2Error_div {α : Type*} [MeasurableSpace α] {κ : ℕ → Type*}
    [∀ r, Fintype (κ r)] (w : (r : ℕ) → κ r → ℝ) (x : (r : ℕ) → κ r → α) (μ : Measure α)
    (f p : α → ℝ)
    (herr : Filter.Tendsto
      (fun r ↦ quadInner (w r) (x r) (fun a ↦ p a - f a) (fun a ↦ p a - f a))
      Filter.atTop (nhds (∫ a, (p a - f a) ^ 2 ∂μ)))
    (href : Filter.Tendsto (fun r ↦ quadInner (w r) (x r) f f) Filter.atTop
      (nhds (∫ a, f a ^ 2 ∂μ)))
    (hf_pos : 0 < ∫ a, f a ^ 2 ∂μ) :
    Filter.Tendsto (fun r ↦ weightedRelL2Error (w r) (x r) f p) Filter.atTop
      (nhds (Real.sqrt (∫ a, (p a - f a) ^ 2 ∂μ) / Real.sqrt (∫ a, f a ^ 2 ∂μ))) :=
  ((Real.continuous_sqrt.continuousAt.tendsto).comp herr).div
    ((Real.continuous_sqrt.continuousAt.tendsto).comp href) (Real.sqrt_pos.mpr hf_pos).ne'

end WeightedL2Error

/-! ### 7. Non-Vacuity `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

private def finTwoBasis (k a : Fin 2) : ℝ := if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)

private lemma finTwoBasis_linearIndependent : LinearIndependent ℝ finTwoBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, finTwoBasis,
    Pi.zero_apply] at h0 h1
  norm_num at h0 h1
  intro i; fin_cases i <;> dsimp <;> linarith

/-- **Positive `Fin 2` witness (`η* = 0`)**: with uniform weights `1 / 2` and orthogonal basis
`{1, (-1)^a}`, `mzRelConst = 0` and `lsApprox = hyperinterp`. -/
theorem lsApprox_eq_hyperinterp_finTwo_uniform :
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let Φ : Fin 2 → Fin 2 → ℝ := fun k a ↦ if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)
    IsQuadOrthonormal w id Φ ∧ mzRelConst w id Φ = 0 ∧ (massMatrix w id Φ).PosDef ∧
      lsApprox w id Φ = hyperinterp w id Φ := by
  dsimp only
  have horth := isQuadOrthonormal_finTwo
  have hlow := mzLowerConst_eq_one_of_isQuadOrthonormal horth
  have hpd : (massMatrix (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id
      (fun k a : Fin 2 ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ) ^ (a : ℕ))).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos _ _ _).mpr (by rw [hlow]; exact zero_lt_one)
  exact ⟨horth, mzRelConst_eq_zero_of_isQuadOrthonormal horth, hpd,
    lsApprox_eq_hyperinterp_of_isQuadOrthonormal horth⟩

/-- **Separation `Fin 2` witness (`η* = 1/2 > 0`)**: on asymmetric weights `(1/4, 3/4)` with
`{1, (-1)^a}`, `massMatrix` is positive definite (`mzRelConst = 1/2 > 0`), `lsApprox` differs
from `hyperinterp`, and `lsApprox` remains an idempotent projection onto the span. -/
theorem lsApprox_ne_hyperinterp_finTwo_asymmetric :
    let w : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 / 4 else 3 / 4
    let Φ : Fin 2 → Fin 2 → ℝ := fun k a ↦ if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)
    (massMatrix w id Φ).PosDef ∧ mzRelConst w id Φ = 1 / 2 ∧
      lsApprox w id Φ ≠ hyperinterp w id Φ ∧
      ∀ f : Fin 2 → ℝ, lsApprox w id Φ (lsApprox w id Φ f) = lsApprox w id Φ f := by
  dsimp only
  obtain ⟨_, _, _, hrel, hpd, _, _⟩ := weakMZ_finTwo_asymmetric_witness
  have hne := lsApprox_ne_hyperinterp_of_posDef_of_linearIndependent_of_mzRelConst_pos
    hpd finTwoBasis_linearIndependent (by rw [hrel]; norm_num)
  exact ⟨hpd, hrel, hne, fun f ↦ lsApprox_idempotent hpd f⟩

/-- **Compact-space `bestSubspaceError` witness on `Fin 2`**: on the discrete compact space
`Fin 2`, approximating `f a = (-1)^a` by constant functions `W = span {1}` attains
`bestSubspaceError W f = 1` at `0 ∈ W`. -/
theorem bestSubspaceError_finTwo_witness :
    let W : Submodule ℝ C(Fin 2, ℝ) := Submodule.span ℝ {(1 : C(Fin 2, ℝ))}
    let f : C(Fin 2, ℝ) := ⟨fun a : Fin 2 ↦ (-1 : ℝ) ^ (a : ℕ), continuous_of_discreteTopology⟩
    bestSubspaceError W f = 1 ∧ ∃ p ∈ W, ‖f - p‖ = 1 := by
  dsimp only
  set W : Submodule ℝ C(Fin 2, ℝ) := Submodule.span ℝ {(1 : C(Fin 2, ℝ))}
  set f : C(Fin 2, ℝ) := ⟨fun a : Fin 2 ↦ (-1 : ℝ) ^ (a : ℕ), continuous_of_discreteTopology⟩
  have hnorm_f : ‖f‖ = 1 := le_antisymm
    ((ContinuousMap.norm_le f zero_le_one).mpr fun a ↦ by fin_cases a <;> simp [f])
    (by simpa [f] using ContinuousMap.norm_coe_le_norm f 0)
  have herr_le : bestSubspaceError W f ≤ 1 := by simpa [hnorm_f] using bestSubspaceError_le_norm W f
  have hfin : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_singleton _)
  obtain ⟨p, hp, hperr⟩ := exists_bestSubspaceApproximant W f
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp
  have h1_le : 1 ≤ bestSubspaceError W f := by
    rw [← hperr, ← hc]
    have ha0 : |1 - c| ≤ ‖f - c • (1 : C(Fin 2, ℝ))‖ := by
      simpa [f, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - c • (1 : C(Fin 2, ℝ))) 0
    have ha1 : |-1 - c| ≤ ‖f - c • (1 : C(Fin 2, ℝ))‖ := by
      simpa [f, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - c • (1 : C(Fin 2, ℝ))) 1
    have hsum : (2 : ℝ) ≤ |1 - c| + |-1 - c| :=
      (show (2 : ℝ) = |(1 - c) - (-1 - c)| by norm_num).trans_le (abs_sub _ _)
    linarith
  exact ⟨le_antisymm herr_le h1_le, 0, W.zero_mem, by simpa using hnorm_f⟩

end Witnesses

end Quadrature

end
