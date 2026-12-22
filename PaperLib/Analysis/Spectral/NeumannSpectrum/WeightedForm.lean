/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Matrix-Weighted Dirichlet and Weighted `L²` Variational Forms

Defines uniformly elliptic matrix fields `A : ℝ^n → Mat_{n×n}(ℝ)` and uniformly bounded positive
scalar weights `f : ℝ^n → ℝ` on open subsets `Ω ⊆ ℝ^n`, together with the associated
matrix-weighted Dirichlet bilinear form `a_{A, Ω}`, weighted `L²_{1/f}(Ω)` bilinear form
`b_{f, Ω}`, coercive shifted continuous bilinear form on `W^{1,2}(Ω) = TauCeti.W1p volume Ω 2`,
Courant–Fischer min-max eigenvalues, and generalized eigenspaces.

## Main declarations

* `NeumannSpectrum.IsUniformlyEllipticMatrix`, `NeumannSpectrum.IsUniformlyBoundedPosWeight`:
  uniform ellipticity for symmetric matrix fields `A` and uniform positive upper/lower bounds
  for scalar weights `f` on an open set `Ω ⊆ ℝ^n`.
* `NeumannSpectrum.weightedDirichletBilin`, `NeumannSpectrum.weightedL2Bilin`,
  `NeumannSpectrum.weightedFormNormSq`, `NeumannSpectrum.weightedShiftedCLM`,
  `NeumannSpectrum.weightedEigenvalue`, `NeumannSpectrum.weightedGenEigenspace`: matrix-weighted
  Dirichlet form, `L²_{1/f}` form, equivalent Sobolev norm squared, coercive shifted continuous
  bilinear form, Courant–Fischer eigenvalues, and generalized eigenspaces on `W^{1,2}(Ω)`.
* `NeumannSpectrum.weightedDirichletBilin_symm`, `NeumannSpectrum.weightedDirichletBilin_bounds`,
  `NeumannSpectrum.weightedDirichletBilin_nonneg`, `NeumannSpectrum.weightedL2Bilin_symm`,
  `NeumannSpectrum.weightedL2Bilin_bounds`, `NeumannSpectrum.weightedL2Bilin_isPosDefOn_top`,
  `NeumannSpectrum.weightedFormNormSq_equiv`, `NeumannSpectrum.weightedShiftedCLM_symm`,
  `NeumannSpectrum.isCoercive_weightedShiftedCLM`, `NeumannSpectrum.weightedEigenvalue_nonneg`:
  symmetry, coercivity, Sobolev norm equivalence, and nonnegativity of weighted eigenvalues.

## References

* Corentin Léna, Jonathan Rohleder, *Estimates for the lowest Neumann eigenvalues of
  parallelograms and domains of constant width*, arXiv:2305.11799 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

namespace NeumannSpectrum

open Filter _root_.MeasureTheory Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

section WeightedForms

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Action of a real `n × n` matrix `M` on `EuclideanSpace ℝ (Fin n)`. -/
private def matVecEuclid (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

private theorem matVecEuclid_add (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matVecEuclid M (u + v) = matVecEuclid M u + matVecEuclid M v := by
  ext i; simp [matVecEuclid, Matrix.mulVec_add]

private theorem matVecEuclid_smul (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    matVecEuclid M (c • u) = c • matVecEuclid M u := by
  ext i; simp [matVecEuclid, Matrix.mulVec_smul]

private theorem continuous_finset_sum_fn {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_matVecEuclid :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      matVecEuclid p.1 p.2) := by
  have hexp :
      (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦ matVecEuclid p.1 p.2) =
        fun p ↦ ∑ i : Fin n, (p.1 *ᵥ p.2.ofLp) i • EuclideanSpace.single i (1 : ℝ) := by
    funext p; ext k; simp [matVecEuclid, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  rw [hexp]; refine continuous_finset_sum_fn Finset.univ fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine (continuous_finset_sum_fn (M := ℝ) (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_).smul
    continuous_const
  exact ((continuous_apply_apply i j).comp continuous_fst).mul
    ((EuclideanSpace.proj j).continuous.comp continuous_snd)

private theorem inner_matVecEuclid_transpose (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecEuclid M u, v⟫_ℝ = ⟪u, matVecEuclid Mᵀ v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVecEuclid,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem inner_matVecEuclid_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecEuclid M u, v⟫_ℝ = ⟪matVecEuclid M v, u⟫_ℝ := by
  rw [inner_matVecEuclid_transpose, hM, real_inner_comm]

private theorem integral_norm_mul_le_norm_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f g : Lp E 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  let nf : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have h1 : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ⟪nf, ng⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hf hg
    dsimp only [nf, ng]; rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnf : ‖nf‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm (⇑f)]
    exact Lp.aestronglyMeasurable f
  have hng : ‖ng‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm (⇑g)]
    exact Lp.aestronglyMeasurable g
  rw [h1, ← hnf, ← hng]; exact real_inner_le_norm _ _

private theorem norm_gradient_le_norm (u : W1p volume Ω 2) : ‖W1p.gradient u‖ ≤ ‖u‖ := by
  nlinarith [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, norm_nonneg u,
    norm_nonneg (W1p.gradient u), sq_nonneg ‖W1p.value u‖]

private theorem norm_value_le_norm (u : W1p volume Ω 2) : ‖W1p.value u‖ ≤ ‖u‖ := by
  nlinarith [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, norm_nonneg u,
    norm_nonneg (W1p.value u), sq_nonneg ‖W1p.gradient u‖]

/-- A matrix-valued coefficient `A : ℝ^n → Mat_{n×n}(ℝ)` is uniformly elliptic on `Ω` if it is
measurable on `Ω`, symmetric pointwise on `Ω`, and satisfies uniform quadratic coercivity and
operator upper bounds `α_min ‖v‖² ≤ ⟪A(x) v, v⟫` and `‖A(x) v‖ ≤ α_max ‖v‖` with
`0 < α_min ≤ α_max`. -/
@[expose] def IsUniformlyEllipticMatrix (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (A x)ᵀ = A x) ∧
    ∃ α_min α_max : ℝ, 0 < α_min ∧ α_min ≤ α_max ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ v : EuclideanSpace ℝ (Fin n),
        α_min * ‖v‖ ^ 2 ≤ ⟪WithLp.toLp 2 (A x *ᵥ v.ofLp), v⟫_ℝ ∧
        ‖WithLp.toLp 2 (A x *ᵥ v.ofLp)‖ ≤ α_max * ‖v‖

@[simp, grind =]
theorem isUniformlyEllipticMatrix_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyEllipticMatrix Ω A ↔
      AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (A x)ᵀ = A x) ∧
        ∃ α_min α_max : ℝ, 0 < α_min ∧ α_min ≤ α_max ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ v : EuclideanSpace ℝ (Fin n),
            α_min * ‖v‖ ^ 2 ≤ ⟪WithLp.toLp 2 (A x *ᵥ v.ofLp), v⟫_ℝ ∧
            ‖WithLp.toLp 2 (A x *ᵥ v.ofLp)‖ ≤ α_max * ‖v‖ :=
  Iff.rfl

/-- A scalar weight `f : ℝ^n → ℝ` is uniformly bounded and positive on `Ω` if it is measurable on
`Ω` and satisfies `c ≤ f(x) ≤ C` almost everywhere on `Ω` for some `0 < c ≤ C`. -/
@[expose] def IsUniformlyBoundedPosWeight (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), c ≤ f x ∧ f x ≤ C

@[simp, grind =]
theorem isUniformlyBoundedPosWeight_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsUniformlyBoundedPosWeight Ω f ↔
      AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), c ≤ f x ∧ f x ≤ C :=
  Iff.rfl

private theorem integrable_weightedDirichlet_integrand
    (hA : IsUniformlyEllipticMatrix Ω A) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ ⟪WithLp.toLp 2 (A x *ᵥ (W1p.gradient u x).ofLp), W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set _)) := by
  obtain ⟨hmeasA, _, _, α_max, _, _, hbounds⟩ := (isUniformlyEllipticMatrix_iff Ω A).mp hA
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ⟪matVecEuclid (A x) (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    continuous_inner.comp_aestronglyMeasurable
      ((continuous_matVecEuclid.comp_aestronglyMeasurable
        (hmeasA.prodMk (Lp.aestronglyMeasurable (W1p.gradient u)))).prodMk
        (Lp.aestronglyMeasurable (W1p.gradient v)))
  refine (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
    (Lp.memLp (W1p.gradient v)).norm).const_mul α_max).mono' hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hbounds x hx (W1p.gradient u x)).2 (norm_nonneg _))).trans_eq
    (by simp only [Pi.mul_apply, ← mul_assoc])

private theorem integrable_weightedL2_integrand
    (hf : IsUniformlyBoundedPosWeight Ω f) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ (f x)⁻¹ * (W1p.value u x * W1p.value v x))
      (volume.restrict (Ω : Set _)) := by
  obtain ⟨hmeasf, c, _, hc, _, hbounds⟩ := (isUniformlyBoundedPosWeight_iff Ω f).mp hf
  have hmeas : AEStronglyMeasurable (fun x ↦ (f x)⁻¹ * (W1p.value u x * W1p.value v x))
      (volume.restrict (Ω : Set _)) :=
    (measurable_inv.comp_aemeasurable hmeasf.aemeasurable).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.value u)).mul (Lp.aestronglyMeasurable (W1p.value v)))
  refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
    (Lp.memLp (W1p.value v)).norm).const_mul c⁻¹).mono' hmeas ?_
  filter_upwards [hbounds] with x hx
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hx.1))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hx.1) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The matrix-weighted Dirichlet bilinear form
`a_{A, Ω}(u, v) = ∫_Ω ⟪A(x) ∇u(x), ∇v(x)⟫ dx` on `W^{1,2}(Ω)`. -/
def weightedDirichletBilin (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) : LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪WithLp.toLp 2 (A x *ᵥ (W1p.gradient u x).ofLp), W1p.gradient v x⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrable_weightedDirichlet_integrand hA u₁ v)
          (integrable_weightedDirichlet_integrand hA u₂ v))
      exact (W1p.gradient_add_ae u₁ u₂).mono fun x hx ↦ by
        change ⟪matVecEuclid (A x) (W1p.gradient (u₁ + u₂) x), _⟫_ℝ =
          ⟪matVecEuclid (A x) (W1p.gradient u₁ x), _⟫_ℝ +
            ⟪matVecEuclid (A x) (W1p.gradient u₂ x), _⟫_ℝ
        rw [hx, Pi.add_apply, matVecEuclid_add, inner_add_left])
    (fun c u v ↦ by
      refine (integral_congr_ae ?_).trans
        ((integral_const_mul c _).trans (smul_eq_mul c _).symm)
      exact (W1p.gradient_smul_ae c u).mono fun x hx ↦ by
        change ⟪matVecEuclid (A x) (W1p.gradient (c • u) x), _⟫_ℝ =
          c * ⟪matVecEuclid (A x) (W1p.gradient u x), _⟫_ℝ
        rw [hx, Pi.smul_apply, matVecEuclid_smul, real_inner_smul_left])
    (fun u v₁ v₂ ↦ by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrable_weightedDirichlet_integrand hA u v₁)
          (integrable_weightedDirichlet_integrand hA u v₂))
      exact (W1p.gradient_add_ae v₁ v₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply, inner_add_right])
    (fun c u v ↦ by
      refine (integral_congr_ae ?_).trans
        ((integral_const_mul c _).trans (smul_eq_mul c _).symm)
      exact (W1p.gradient_smul_ae c v).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_right])

/-- Definitional unfolding of `weightedDirichletBilin`. -/
theorem weightedDirichletBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (u v : W1p volume Ω 2) :
    weightedDirichletBilin Ω A hA u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪WithLp.toLp 2 (A x *ᵥ (W1p.gradient u x).ofLp), W1p.gradient v x⟫_ℝ :=
  LinearMap.mk₂_apply _ _ u v

@[simp, grind =]
theorem weightedDirichletBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (u v : W1p volume Ω 2) :
    weightedDirichletBilin Ω A hA u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪WithLp.toLp 2 (A x *ᵥ (W1p.gradient u x).ofLp), W1p.gradient v x⟫_ℝ :=
  weightedDirichletBilin_def Ω A hA u v

/-- Symmetry of the matrix-weighted Dirichlet bilinear form `a_{A, Ω}`. -/
theorem weightedDirichletBilin_symm
    (hA : IsUniformlyEllipticMatrix Ω A) : (weightedDirichletBilin Ω A hA).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩; simp only [weightedDirichletBilin_apply]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact inner_matVecEuclid_symm (hA.2.1 x hx) (W1p.gradient u x) (W1p.gradient v x)

/-- Coercivity and boundedness of `weightedDirichletBilin Ω A hA` in terms of `‖∇u‖_{L²(Ω)}`. -/
theorem weightedDirichletBilin_bounds (hA : IsUniformlyEllipticMatrix Ω A) :
    ∃ α_min α_max : ℝ, 0 < α_min ∧ α_min ≤ α_max ∧
      (∀ u : W1p volume Ω 2, α_min * ‖W1p.gradient u‖ ^ 2 ≤ weightedDirichletBilin Ω A hA u u) ∧
      (∀ u v : W1p volume Ω 2,
        |weightedDirichletBilin Ω A hA u v| ≤ α_max * ‖W1p.gradient u‖ * ‖W1p.gradient v‖) := by
  obtain ⟨_, _, α_min, α_max, hαmin, hαle, hbounds⟩ := (isUniformlyEllipticMatrix_iff Ω A).mp hA
  refine ⟨α_min, α_max, hαmin, hαle, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [weightedDirichletBilin_apply, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
      ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul α_min)
      (integrable_weightedDirichlet_integrand hA u u) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hbounds x hx (W1p.gradient u x)).1
  · rw [weightedDirichletBilin_apply, ← Real.norm_eq_abs]
    calc ‖∫ x in (Ω : Set _), ⟪matVecEuclid (A x) (W1p.gradient u x), W1p.gradient v x⟫_ℝ‖
        ≤ ∫ x in (Ω : Set _), ‖⟪matVecEuclid (A x) (W1p.gradient u x), W1p.gradient v x⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Ω : Set _), α_max * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
          refine integral_mono_ae (integrable_weightedDirichlet_integrand hA u v).norm
            (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
              (Lp.memLp (W1p.gradient v)).norm).const_mul α_max) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          rw [Real.norm_eq_abs]
          exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (hbounds x hx (W1p.gradient u x)).2 (norm_nonneg _))).trans_eq
            (by simp only [← mul_assoc])
      _ = α_max * ∫ x in (Ω : Set _), ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ :=
          integral_const_mul α_max _
      _ ≤ α_max * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (integral_norm_mul_le_norm_mul (W1p.gradient u) (W1p.gradient v))
            (hαmin.le.trans hαle)

/-- Nonnegativity of `weightedDirichletBilin Ω A hA u u`. -/
theorem weightedDirichletBilin_nonneg (hA : IsUniformlyEllipticMatrix Ω A) (u : W1p volume Ω 2) :
    0 ≤ weightedDirichletBilin Ω A hA u u := by
  obtain ⟨α_min, _, hαmin, _, hlow, _⟩ := weightedDirichletBilin_bounds hA
  exact (mul_nonneg hαmin.le (sq_nonneg _)).trans (hlow u)

/-- The weighted `L²_{1/f}(Ω)` bilinear form
`b_{f, Ω}(u, v) = ∫_Ω f(x)⁻¹ u(x) v(x) dx` on `W^{1,2}(Ω)`. -/
def weightedL2Bilin (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsUniformlyBoundedPosWeight Ω f) :
    LinearMap.BilinForm ℝ (W1p volume Ω 2) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f x)⁻¹ * (W1p.value u x * W1p.value v x))
    (fun u₁ u₂ v ↦ by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrable_weightedL2_integrand hf u₁ v)
          (integrable_weightedL2_integrand hf u₂ v))
      exact (W1p.value_add_ae u₁ u₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply]; ring)
    (fun c u v ↦ by
      refine (integral_congr_ae ?_).trans
        ((integral_const_mul c _).trans (smul_eq_mul c _).symm)
      exact (W1p.value_smul_ae c u).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrable_weightedL2_integrand hf u v₁)
          (integrable_weightedL2_integrand hf u v₂))
      exact (W1p.value_add_ae v₁ v₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply]; ring)
    (fun c u v ↦ by
      refine (integral_congr_ae ?_).trans
        ((integral_const_mul c _).trans (smul_eq_mul c _).symm)
      exact (W1p.value_smul_ae c v).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `weightedL2Bilin`. -/
theorem weightedL2Bilin_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsUniformlyBoundedPosWeight Ω f) (u v : W1p volume Ω 2) :
    weightedL2Bilin Ω f hf u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f x)⁻¹ * (W1p.value u x * W1p.value v x) :=
  LinearMap.mk₂_apply _ _ u v

@[simp, grind =]
theorem weightedL2Bilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsUniformlyBoundedPosWeight Ω f) (u v : W1p volume Ω 2) :
    weightedL2Bilin Ω f hf u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f x)⁻¹ * (W1p.value u x * W1p.value v x) :=
  weightedL2Bilin_def Ω f hf u v

/-- Symmetry of the weighted `L²_{1/f}(Ω)` bilinear form `b_{f, Ω}`. -/
theorem weightedL2Bilin_symm
    (hf : IsUniformlyBoundedPosWeight Ω f) : (weightedL2Bilin Ω f hf).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩; simp only [weightedL2Bilin_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Coercivity and boundedness of `weightedL2Bilin Ω f hf` in terms of `‖u‖_{L²(Ω)}`. -/
theorem weightedL2Bilin_bounds (hf : IsUniformlyBoundedPosWeight Ω f) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      (∀ u : W1p volume Ω 2, C⁻¹ * ‖W1p.value u‖ ^ 2 ≤ weightedL2Bilin Ω f hf u u) ∧
      (∀ u v : W1p volume Ω 2,
        |weightedL2Bilin Ω f hf u v| ≤ c⁻¹ * ‖W1p.value u‖ * ‖W1p.value v‖) := by
  obtain ⟨_, c, C, hc, hcC, hbounds⟩ := (isUniformlyBoundedPosWeight_iff Ω f).mp hf
  refine ⟨c, C, hc, hcC, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [weightedL2Bilin_apply, ← W1p.integral_value_sq_eq_norm_value_sq u, ← integral_const_mul]
    refine integral_mono_ae (((Lp.memLp (W1p.value u)).integrable_sq).const_mul C⁻¹)
      (integrable_weightedL2_integrand hf u u) ?_
    filter_upwards [hbounds] with x hx
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (lt_of_lt_of_le hc hx.1) hx.2) (sq_nonneg _)
  · rw [weightedL2Bilin_apply, ← Real.norm_eq_abs]
    calc ‖∫ x in (Ω : Set _), (f x)⁻¹ * (W1p.value u x * W1p.value v x)‖
        ≤ ∫ x in (Ω : Set _), ‖(f x)⁻¹ * (W1p.value u x * W1p.value v x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Ω : Set _), c⁻¹ * (‖W1p.value u x‖ * ‖W1p.value v x‖) := by
          refine integral_mono_ae (integrable_weightedL2_integrand hf u v).norm
            (((Lp.memLp (W1p.value u)).norm.integrable_mul
              (Lp.memLp (W1p.value v)).norm).const_mul c⁻¹) ?_
          filter_upwards [hbounds] with x hx
          simp only [Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hx.1))]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hx.1)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = c⁻¹ * ∫ x in (Ω : Set _), ‖W1p.value u x‖ * ‖W1p.value v x‖ :=
          integral_const_mul c⁻¹ _
      _ ≤ c⁻¹ * ‖W1p.value u‖ * ‖W1p.value v‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (integral_norm_mul_le_norm_mul (W1p.value u) (W1p.value v)) (inv_nonneg.mpr hc.le)

/-- Strict positive definiteness of `weightedL2Bilin Ω f hf` on all of `W^{1,2}(Ω)`. -/
theorem weightedL2Bilin_isPosDefOn_top
    (hf : IsUniformlyBoundedPosWeight Ω f) : (weightedL2Bilin Ω f hf).IsPosDefOn ⊤ := by
  obtain ⟨c, C, hc, hcC, hlow, _⟩ := weightedL2Bilin_bounds hf
  intro u _ hu
  have hval_ne : W1p.value u ≠ 0 := fun h0 ↦ hu (W1p.ext_value (by
    simpa using h0))
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (lt_of_lt_of_le hc hcC))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne))) (hlow u)

/-- The shifted weighted quadratic form `a_{A, Ω}(u, u) + b_{f, Ω}(u, u)` on `W^{1,2}(Ω)`. -/
@[expose] def weightedFormNormSq (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (u : W1p volume Ω 2) : ℝ :=
  weightedDirichletBilin Ω A hA u u + weightedL2Bilin Ω f hf u u

/-- Definitional unfolding of `weightedFormNormSq`. -/
theorem weightedFormNormSq_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (u : W1p volume Ω 2) :
    weightedFormNormSq Ω A f hA hf u =
      weightedDirichletBilin Ω A hA u u + weightedL2Bilin Ω f hf u u := rfl

@[simp, grind =]
theorem weightedFormNormSq_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (u : W1p volume Ω 2) :
    weightedFormNormSq Ω A f hA hf u =
      weightedDirichletBilin Ω A hA u u + weightedL2Bilin Ω f hf u u := rfl

/-- Equivalence of `weightedFormNormSq Ω A f` with the squared `W^{1,2}(Ω)` norm `‖u‖²`. -/
theorem weightedFormNormSq_equiv
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ u : W1p volume Ω 2,
        c₁ * ‖u‖ ^ 2 ≤ weightedFormNormSq Ω A f hA hf u ∧
        weightedFormNormSq Ω A f hA hf u ≤ c₂ * ‖u‖ ^ 2 := by
  obtain ⟨α_min, α_max, hαmin, hαle, hAlow, hAup⟩ := weightedDirichletBilin_bounds hA
  obtain ⟨c, C, hc, hcC, hflow, hfup⟩ := weightedL2Bilin_bounds hf
  refine ⟨min α_min C⁻¹, max α_max c⁻¹, lt_min hαmin (inv_pos.mpr (lt_of_lt_of_le hc hcC)),
    (min_le_left _ _).trans (hαle.trans (le_max_left _ _)), fun u ↦ ⟨?_, ?_⟩⟩
  · rw [weightedFormNormSq_apply, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    nlinarith [min_le_left α_min C⁻¹, min_le_right α_min C⁻¹, hAlow u, hflow u,
      sq_nonneg ‖W1p.gradient u‖, sq_nonneg ‖W1p.value u‖]
  · rw [weightedFormNormSq_apply, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    have hAu := (le_abs_self _).trans (hAup u u); have hfu := (le_abs_self _).trans (hfup u u)
    rw [mul_assoc, ← sq] at hAu hfu
    nlinarith [le_max_left α_max c⁻¹, le_max_right α_max c⁻¹,
      sq_nonneg ‖W1p.gradient u‖, sq_nonneg ‖W1p.value u‖]

private theorem weightedShifted_oneSidedBound
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ u v : W1p volume Ω 2,
        (weightedDirichletBilin Ω A hA + weightedL2Bilin Ω f hf) u v ≤ c₀ * ‖u‖ * ‖v‖ := by
  obtain ⟨α_min, α_max, hαmin, hαle, _, hAup⟩ := weightedDirichletBilin_bounds hA
  obtain ⟨c, _, hc, _, _, hfup⟩ := weightedL2Bilin_bounds hf
  have hαmax : 0 < α_max := lt_of_lt_of_le hαmin hαle
  refine ⟨α_max + c⁻¹, by positivity, fun u v ↦ ?_⟩; simp only [LinearMap.add_apply]
  have h1 : weightedDirichletBilin Ω A hA u v ≤ α_max * ‖u‖ * ‖v‖ :=
    ((le_abs_self _).trans (hAup u v)).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_gradient_le_norm u)
        (norm_gradient_le_norm v) (norm_nonneg _) (norm_nonneg u)) hαmax.le)
  have h2 : weightedL2Bilin Ω f hf u v ≤ c⁻¹ * ‖u‖ * ‖v‖ :=
    ((le_abs_self _).trans (hfup u v)).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_value_le_norm u)
        (norm_value_le_norm v) (norm_nonneg _) (norm_nonneg u)) (inv_nonneg.mpr hc.le))
  linarith [show (α_max + c⁻¹) * ‖u‖ * ‖v‖ = α_max * ‖u‖ * ‖v‖ + c⁻¹ * ‖u‖ * ‖v‖ by ring]

/-- The continuous shifted weighted bilinear form `(u, v) ↦ a_{A, Ω}(u, v) + b_{f, Ω}(u, v)` on
`W^{1,2}(Ω)`. -/
def weightedShiftedCLM (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedDirichletBilin Ω A hA + weightedL2Bilin Ω f hf).mkContinuousOfOneSidedBound
    (weightedShifted_oneSidedBound hA hf).choose
    (weightedShifted_oneSidedBound hA hf).choose_spec.2

@[simp, grind =]
theorem weightedShiftedCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (u v : W1p volume Ω 2) :
    weightedShiftedCLM Ω A f hA hf u v =
      weightedDirichletBilin Ω A hA u v + weightedL2Bilin Ω f hf u v :=
  LinearMap.mkContinuousOfOneSidedBound_apply _ _ _ u v

/-- Symmetry of `weightedShiftedCLM Ω A f hA hf`. -/
theorem weightedShiftedCLM_symm
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (u v : W1p volume Ω 2) :
    weightedShiftedCLM Ω A f hA hf u v = weightedShiftedCLM Ω A f hA hf v u := by
  simp only [weightedShiftedCLM_apply, (weightedDirichletBilin_symm hA).eq u v,
    (weightedL2Bilin_symm hf).eq u v]

/-- Coercivity of `weightedShiftedCLM Ω A f hA hf` on `W^{1,2}(Ω)`. -/
theorem isCoercive_weightedShiftedCLM
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f) :
    IsCoercive (weightedShiftedCLM Ω A f hA hf) := by
  obtain ⟨c₁, _, hc₁, _, hequiv⟩ := weightedFormNormSq_equiv hA hf
  exact IsCoercive.isCoercive_mkContinuousOfOneSidedBound
    (weightedDirichletBilin Ω A hA + weightedL2Bilin Ω f hf)
    (weightedShifted_oneSidedBound hA hf).choose_spec.2 hc₁ fun u ↦ (hequiv u).1

/-- The `k`-th (`0`-indexed) Courant–Fischer min-max eigenvalue of the weighted pair
`(a_{A, Ω}, b_{f, Ω})` on `W^{1,2}(Ω)`. -/
@[expose] def weightedEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (k : ℕ) : ℝ :=
  LinearMap.BilinForm.courantFischer
    (weightedDirichletBilin Ω A hA) (weightedL2Bilin Ω f hf) ⊤ k

/-- Definitional unfolding of `weightedEigenvalue`. -/
theorem weightedEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (k : ℕ) :
    weightedEigenvalue Ω A f hA hf k =
      LinearMap.BilinForm.courantFischer
        (weightedDirichletBilin Ω A hA) (weightedL2Bilin Ω f hf) ⊤ k := rfl

/-- Every weighted variational eigenvalue is nonnegative. -/
theorem weightedEigenvalue_nonneg
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (k : ℕ) : 0 ≤ weightedEigenvalue Ω A f hA hf k := by
  rw [weightedEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  refine Real.sInf_nonneg ?_; rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]; refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩; rw [LinearMap.BilinForm.rayleighQuotient_def]
  exact div_nonneg (weightedDirichletBilin_nonneg hA u)
    ((weightedL2Bilin_isPosDefOn_top hf).isNonnegOn u trivial)

/-- The generalized eigenspace of `(a_{A, Ω}, b_{f, Ω})` on `W^{1,2}(Ω)` for eigenvalue `μ`:
the subspace of `u ∈ W^{1,2}(Ω)` satisfying `a_{A, Ω}(u, v) = μ b_{f, Ω}(u, v)` for all
`v ∈ W^{1,2}(Ω)`. -/
@[expose] def weightedGenEigenspace (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (μ : ℝ) : Submodule ℝ (W1p volume Ω 2) :=
  (weightedDirichletBilin Ω A hA).genEigenspace (weightedL2Bilin Ω f hf) ⊤ μ

/-- Definitional unfolding of `weightedGenEigenspace`. -/
theorem weightedGenEigenspace_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (μ : ℝ) :
    weightedGenEigenspace Ω A f hA hf μ =
      (weightedDirichletBilin Ω A hA).genEigenspace (weightedL2Bilin Ω f hf) ⊤ μ := rfl

@[simp, grind =]
theorem mem_weightedGenEigenspace_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : IsUniformlyEllipticMatrix Ω A) (hf : IsUniformlyBoundedPosWeight Ω f)
    (μ : ℝ) (u : W1p volume Ω 2) :
    u ∈ weightedGenEigenspace Ω A f hA hf μ ↔
      ∀ v : W1p volume Ω 2,
        weightedDirichletBilin Ω A hA u v = μ * weightedL2Bilin Ω f hf u v := by
  rw [weightedGenEigenspace_def, LinearMap.BilinForm.mem_genEigenspace_iff]
  exact ⟨fun h v ↦ h.2 v trivial, fun h ↦ ⟨trivial, fun v _ ↦ h v⟩⟩

end WeightedForms

end NeumannSpectrum

end
