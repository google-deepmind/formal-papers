module

public import PaperLib.Probability.HermiteProjectionGames.OperatorValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Pullback

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Concentration.EfronStein

/-!
# Degree-`k` Hermite Chaos Projectors and Hermite Projection Games

This file constructs the degree-`k` Hermite chaos subspaces `ProbabilityTheory.hermiteChaosSubspace`
and orthogonal projectors `ProbabilityTheory.hermiteProj` (`Π_k`) on
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`, together with bounded-coefficient Hermite
projection games `ProbabilityTheory.hermiteGame` (`A = ∑' k, c k • Π_k`) and their induced
operators `ProbabilityTheory.hermiteGameOp : Lp ℝ ⊤ γ →L[ℝ] Lp ℝ 1 γ`.

## Main declarations

* `ProbabilityTheory.stdGaussianHermiteBasis`: orthonormal multi-index Hermite Hilbert basis of
  `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`.
* `ProbabilityTheory.hermiteChaosSubspace`, `ProbabilityTheory.hermiteProj`: finite-dimensional
  degree-`k` Hermite chaos subspace and orthogonal projector `Π_k`, with explicit expansion
  `hermiteProj_eq_sum`, Parseval identity `hasSum_norm_sq_hermiteProj`, and explicit degree-1 and
  univariate degree-3 evaluations.
* `ProbabilityTheory.hermiteProj_comp_orthogonal`: rotation equivariance of `Π_k` for all
  `T : Matrix.orthogonalGroup (Fin n) ℝ`.
* `ProbabilityTheory.exists_orthogonal_hermiteProj_one_eq_smul_coord`: alignment of `Π_1 f` with
  coordinate `0` by an orthogonal matrix `T ∈ O(n)`.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Polynomial TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section GaussianHermiteBasis

/-- Measurable equivalence between `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`. -/
def toLpMeasurableEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toEquiv := WithLp.equiv 2 (Fin n → ℝ) |>.symm
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable

@[simp]
theorem toLpMeasurableEquiv_apply (n : ℕ) (x : Fin n → ℝ) :
    toLpMeasurableEquiv n x = WithLp.toLp 2 x := rfl

@[simp]
theorem toLpMeasurableEquiv_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (toLpMeasurableEquiv n).symm x = x.ofLp := rfl

/-- `toLpMeasurableEquiv n` preserves measure from `Measure.pi (fun _ ↦ gaussianReal 0 1)` to
`stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_toLp (n : ℕ) :
    MeasurePreserving (toLpMeasurableEquiv n)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ⟨(toLpMeasurableEquiv n).measurable, map_pi_eq_stdGaussian⟩

/-- `(toLpMeasurableEquiv n).symm` (`WithLp.ofLp`) has law `Measure.pi (fun _ ↦ gaussianReal 0 1)`
under `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem hasLaw_ofLp_stdGaussian (n : ℕ) :
    HasLaw (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (measurePreserving_toLp n).symm.hasLaw

/-- Linear isometry equivalence between `Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))`
and `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def piToStdGaussianL2Equiv (n : ℕ) :
    Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_toLp n).symm (measurePreserving_toLp n)
    (ae_of_all _ fun _ ↦ rfl)

/-- The orthonormal multi-index Hermite Hilbert basis of
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def stdGaussianHermiteBasis (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℝ (Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
  (gaussianHermitePiBasis ℝ (Fin n)).mapₗᵢ (piToStdGaussianL2Equiv n)

/-- Pointwise a.e. formula for `stdGaussianHermiteBasis n α`:
`∏ i, aeval (x i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)`. -/
theorem coeFn_stdGaussianHermiteBasis (n : ℕ) (α : Fin n → ℕ) :
    ⇑(stdGaussianHermiteBasis n α) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
      fun x : EuclideanSpace ℝ (Fin n) ↦
        ∏ i, aeval (x i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) := by
  rw [stdGaussianHermiteBasis, HilbertBasis.mapₗᵢ_apply, piToStdGaussianL2Equiv]
  have h1 : ⇑(Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_toLp n).symm
      (measurePreserving_toLp n) (ae_of_all _ fun _ ↦ rfl)
      (gaussianHermitePiBasis ℝ (Fin n) α)) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
      ⇑(gaussianHermitePiBasis ℝ (Fin n) α) ∘ (toLpMeasurableEquiv n).symm :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_toLp n).symm
      (measurePreserving_toLp n) (ae_of_all _ fun _ ↦ rfl) (gaussianHermitePiBasis ℝ (Fin n) α)
  refine h1.trans ?_
  have hae := (measurePreserving_toLp n).symm.quasiMeasurePreserving.ae_eq_comp
    (coeFn_gaussianHermitePiBasis ℝ (Fin n) α)
  filter_upwards [hae] with x hx
  simpa [Function.comp_def, RCLike.algebraMap_eq_ofReal] using hx

/-- The `α`-th Hermite coordinate of `f ∈ L²(stdGaussian (EuclideanSpace ℝ (Fin n)))` as an
integral against the normalized multi-index Hermite polynomial. -/
theorem stdGaussianHermiteBasis_repr_apply (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (α : Fin n → ℕ) :
    (stdGaussianHermiteBasis n).repr f α =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (∏ i, aeval (x i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) * f x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stdGaussianHermiteBasis n α] with x hx
  simp [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- A measurable function `f : EuclideanSpace ℝ (Fin n) → ℝ` bounded in absolute value by `C`
defines an element of `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def boundedMeasurableToLpTwo (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  MemLp.toLp f (MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x))

theorem boundedMeasurableToLpTwo_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    boundedMeasurableToLpTwo n f hf hC =
      MemLp.toLp f (MemLp.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)) :=
  rfl

@[simp]
theorem coeFn_boundedMeasurableToLpTwo (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    boundedMeasurableToLpTwo n f hf hC =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] f :=
  MemLp.coeFn_toLp _

end GaussianHermiteBasis

section HermiteProjectors

/-- The finite set of multi-indices `α : Fin n → ℕ` with total degree `∑ i, α i = k`. -/
def degreeMultiIndexFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter (fun α ↦ ∑ i, α i = k)

@[simp]
theorem mem_degreeMultiIndexFinset_iff {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ degreeMultiIndexFinset n k ↔ ∑ i, α i = k := by
  simp only [degreeMultiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum i
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The finite-dimensional degree-`k` Hermite chaos subspace of
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def hermiteChaosSubspace (n k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
  Submodule.span ℝ ((stdGaussianHermiteBasis n) '' (degreeMultiIndexFinset n k : Set (Fin n → ℕ)))

instance finiteDimensional_hermiteChaosSubspace (n k : ℕ) :
    FiniteDimensional ℝ (hermiteChaosSubspace n k) :=
  FiniteDimensional.span_of_finite ℝ
    ((degreeMultiIndexFinset n k).finite_toSet.image (stdGaussianHermiteBasis n))

instance completeSpace_hermiteChaosSubspace (n k : ℕ) :
    CompleteSpace (hermiteChaosSubspace n k) :=
  FiniteDimensional.completeSpace ℝ (hermiteChaosSubspace n k)

/-- The degree-`k` Hermite projector `Π_k` on `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`,
defined as the orthogonal projection onto `hermiteChaosSubspace n k`. -/
noncomputable def hermiteProj (n k : ℕ) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (hermiteChaosSubspace n k).starProjection

private theorem inner_stdGaussianHermiteBasis_self (n : ℕ) (α : Fin n → ℕ) :
    ⟪stdGaussianHermiteBasis n α, stdGaussianHermiteBasis n α⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, (stdGaussianHermiteBasis n).orthonormal.norm_eq_one α, one_pow]

private theorem inner_stdGaussianHermiteBasis_of_ne (n : ℕ) {α β : Fin n → ℕ} (h : α ≠ β) :
    ⟪stdGaussianHermiteBasis n α, stdGaussianHermiteBasis n β⟫ = 0 :=
  (stdGaussianHermiteBasis n).orthonormal.inner_eq_zero h

/-- Explicit orthonormal expansion of `hermiteProj n k f`:
`Π_k f = ∑ α ∈ degreeMultiIndexFinset n k, ((stdGaussianHermiteBasis n).repr f α) • Ψ_α`. -/
theorem hermiteProj_eq_sum (n k : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k f =
      ∑ α ∈ degreeMultiIndexFinset n k,
        ((stdGaussianHermiteBasis n).repr f α) • stdGaussianHermiteBasis n α := by
  classical
  let S : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ∑ α ∈ degreeMultiIndexFinset n k,
      ((stdGaussianHermiteBasis n).repr f α) • stdGaussianHermiteBasis n α
  have hS_mem : S ∈ hermiteChaosSubspace n k := by
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨α, hα, rfl⟩
  have hS_ortho : ∀ v ∈ hermiteChaosSubspace n k, ⟪f - S, v⟫ = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ ⟪f - S, w⟫ = 0)
      (fun w hw ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
    obtain ⟨β, hβ, rfl⟩ := hw
    have hinner : ⟪S, stdGaussianHermiteBasis n β⟫ = ⟪stdGaussianHermiteBasis n β, f⟫ := by
      simp only [S, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single β]
      · rw [inner_stdGaussianHermiteBasis_self, mul_one,
          (stdGaussianHermiteBasis n).repr_apply_apply]
      · intro α _ hαβ
        rw [inner_stdGaussianHermiteBasis_of_ne n hαβ, mul_zero]
      · intro hnβ
        exact absurd hβ hnβ
    rw [inner_sub_left, hinner, real_inner_comm, sub_self]
  exact (hermiteChaosSubspace n k).eq_starProjection_of_mem_of_inner_eq_zero hS_mem hS_ortho

/-- Degree-`j` and degree-`k` Hermite projections are orthogonal whenever `j ≠ k`. -/
theorem inner_hermiteProj_eq_zero_of_ne (n : ℕ) {j k : ℕ} (hjk : j ≠ k)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⟪hermiteProj n j f, hermiteProj n k g⟫ = 0 := by
  rw [hermiteProj_eq_sum n j f, hermiteProj_eq_sum n k g]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
  have hαβ : α ≠ β := by
    intro h
    rw [mem_degreeMultiIndexFinset_iff] at hα hβ
    subst h
    exact hjk (hβ.symm.trans hα)
  rw [inner_stdGaussianHermiteBasis_of_ne n hαβ.symm, mul_zero, mul_zero]

/-- `hermiteProj n k` is idempotent: `Π_k (Π_k f) = Π_k f`. -/
@[simp]
theorem hermiteProj_hermiteProj (n k : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k (hermiteProj n k f) = hermiteProj n k f :=
  Submodule.starProjection_mem_subspace_eq_self ⟨hermiteProj n k f, Submodule.coe_mem _⟩

/-- `hermiteProj n k` is self-adjoint. -/
theorem inner_hermiteProj_left (n k : ℕ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⟪hermiteProj n k f, g⟫ = ⟪f, hermiteProj n k g⟫ :=
  Submodule.inner_starProjection_left_eq_right (hermiteChaosSubspace n k) f g

/-- `⟪Π_k f, g⟫ = ⟪Π_k f, Π_k g⟫`. -/
theorem inner_hermiteProj_eq_inner_self (n k : ℕ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⟪hermiteProj n k f, g⟫ = ⟪hermiteProj n k f, hermiteProj n k g⟫ := by
  rw [← inner_hermiteProj_left n k (hermiteProj n k f) g, hermiteProj_hermiteProj]

/-- `hermiteProj n k` is nonexpansive: `‖Π_k f‖ ≤ ‖f‖`. -/
theorem norm_hermiteProj_le (n k : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ‖hermiteProj n k f‖ ≤ ‖f‖ :=
  (hermiteChaosSubspace n k).norm_starProjection_apply_le f

/-- `‖hermiteProj n k‖ ≤ 1`. -/
theorem opNorm_hermiteProj_le_one (n k : ℕ) : ‖hermiteProj n k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_hermiteProj_le n k f).trans_eq (one_mul _).symm

/-- Squared norm of `hermiteProj n k f` in terms of Hermite coefficients. -/
theorem norm_hermiteProj_sq_eq (n k : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ‖hermiteProj n k f‖ ^ 2 =
      ∑ α ∈ degreeMultiIndexFinset n k, ((stdGaussianHermiteBasis n).repr f α) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hermiteProj_eq_sum n k f]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_eq_single α]
  · rw [inner_stdGaussianHermiteBasis_self, mul_one, sq]
  · intro β _ hβα
    rw [inner_stdGaussianHermiteBasis_of_ne n hβα, mul_zero, mul_zero]
  · intro hnα
    exact absurd hα hnα

/-- Inner product of two degree-`k` projections in terms of Hermite coefficients. -/
theorem inner_hermiteProj_eq_sum (n k : ℕ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⟪hermiteProj n k f, hermiteProj n k g⟫ =
      ∑ α ∈ degreeMultiIndexFinset n k,
        (stdGaussianHermiteBasis n).repr f α * (stdGaussianHermiteBasis n).repr g α := by
  rw [hermiteProj_eq_sum n k f, hermiteProj_eq_sum n k g]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_eq_single α]
  · rw [inner_stdGaussianHermiteBasis_self, mul_one, mul_comm]
  · intro β _ hβα
    rw [inner_stdGaussianHermiteBasis_of_ne n hβα, mul_zero, mul_zero]
  · intro hnα
    exact absurd hα hnα

private theorem sum_degreeMultiIndexFinset_eq_tsum {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (n k : ℕ) (φ : (Fin n → ℕ) → M) :
    ∑ α ∈ degreeMultiIndexFinset n k, φ α =
      ∑' α : (fun α : Fin n → ℕ ↦ ∑ i, α i) ⁻¹' {k}, φ α := by
  have heq : ((fun α : Fin n → ℕ ↦ ∑ i, α i) ⁻¹' {k}) = ↑(degreeMultiIndexFinset n k) := by
    ext α
    simp
  exact (Finset.tsum_subtype (degreeMultiIndexFinset n k) φ).symm.trans
    ((Set.equivOfEq heq).tsum_eq (fun α ↦ φ α)).symm

/-- Every `f ∈ L²(stdGaussian (EuclideanSpace ℝ (Fin n)))` equals the sum of its degree-`k`
Hermite projections `∑' k, Π_k f`. -/
theorem hasSum_hermiteProj (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun k ↦ hermiteProj n k f) f := by
  have hrepr := (stdGaussianHermiteBasis n).hasSum_repr f
  refine (hrepr.tsum_fiberwise (fun α : Fin n → ℕ ↦ ∑ i, α i)).congr_fun fun k ↦ ?_
  rw [hermiteProj_eq_sum n k f, sum_degreeMultiIndexFinset_eq_tsum]

/-- Parseval's identity across Hermite degrees: `∑' k, ‖Π_k f‖² = ‖f‖²`. -/
theorem hasSum_norm_sq_hermiteProj (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun k ↦ ‖hermiteProj n k f‖ ^ 2) (‖f‖ ^ 2) := by
  have hnorm : HasSum (fun α : Fin n → ℕ ↦ ((stdGaussianHermiteBasis n).repr f α) ^ 2)
      (‖f‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using
      (stdGaussianHermiteBasis n).hasSum_norm_inner_sq f
  refine (hnorm.tsum_fiberwise (fun α : Fin n → ℕ ↦ ∑ i, α i)).congr_fun fun k ↦ ?_
  rw [norm_hermiteProj_sq_eq n k f, sum_degreeMultiIndexFinset_eq_tsum]

/-- Polarized Parseval identity across Hermite degrees:
`∑' k, ⟪Π_k f, Π_k g⟫ = ⟪f, g⟫`. -/
theorem hasSum_inner_hermiteProj (n : ℕ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun k ↦ ⟪hermiteProj n k f, hermiteProj n k g⟫) ⟪f, g⟫ := by
  have hinner : HasSum
      (fun α : Fin n → ℕ ↦
        (stdGaussianHermiteBasis n).repr f α * (stdGaussianHermiteBasis n).repr g α)
      ⟪f, g⟫ := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm] using
      (stdGaussianHermiteBasis n).hasSum_inner_mul_inner f g
  refine (hinner.tsum_fiberwise (fun α : Fin n → ℕ ↦ ∑ i, α i)).congr_fun fun k ↦ ?_
  rw [inner_hermiteProj_eq_sum n k f g, sum_degreeMultiIndexFinset_eq_tsum]

end HermiteProjectors

section DegreeOneAndThree

/-- The `i`-th degree-1 Hermite coefficient `∫ x, x i * f x ∂γ` of
`f ∈ L²(stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def hermiteOneCoeff (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (i : Fin n) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), x i * f x ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem hermiteOneCoeff_def (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (i : Fin n) :
    hermiteOneCoeff n f i =
      ∫ x : EuclideanSpace ℝ (Fin n), x i * f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  rfl

theorem repr_single_one_eq_hermiteOneCoeff (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (i : Fin n) :
    (stdGaussianHermiteBasis n).repr f (Pi.single i 1) = hermiteOneCoeff n f i := by
  rw [stdGaussianHermiteBasis_repr_apply, hermiteOneCoeff]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hprod : (∏ j : Fin n, aeval (x.ofLp j) (hermite ((Pi.single i 1 : Fin n → ℕ) j)) /
      Real.sqrt (((Pi.single i 1 : Fin n → ℕ) j).factorial : ℝ)) = x.ofLp i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, hermite_zero]
    · simp
  rw [hprod]

theorem degreeMultiIndexFinset_one_eq (n : ℕ) :
    degreeMultiIndexFinset n 1 = Finset.univ.image (fun i : Fin n ↦ Pi.single i 1) := by
  ext α
  simp only [mem_degreeMultiIndexFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hsum
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), α i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin n, α i = 0 := Finset.sum_eq_zero h
      omega
    obtain ⟨i, _, hi⟩ := hex
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      have hle : α j ≤ 1 :=
        hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have h1 : α j = 1 := by omega
      simp [h1]
    · have hle : α i + α j ≤ 1 := by
        rw [← hsum]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          (Finset.mem_univ j) (Ne.symm hji)
      have h0 : α j = 0 := by omega
      simp [Pi.single_eq_of_ne hji, h0]
  · rintro ⟨i, rfl⟩
    simp

private theorem injOn_piSingle_one (n : ℕ) :
    Set.InjOn (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℕ)) (Finset.univ : Finset (Fin n)) := by
  intro i _ j _ hij
  by_contra hne
  have h := congrFun hij i
  simp [Pi.single_eq_of_ne hne] at h

/-- Pointwise a.e. formula for `hermiteProj n 1 f`:
`⇑(Π_1 f) =ᵐ[γ] fun x ↦ ∑ i : Fin n, hermiteOneCoeff n f i * x i`. -/
theorem coeFn_hermiteProj_one (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⇑(hermiteProj n 1 f) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, hermiteOneCoeff n f i * x i := by
  rw [hermiteProj_eq_sum n 1 f, degreeMultiIndexFinset_one_eq n,
    Finset.sum_image (injOn_piSingle_one n)]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n ↦
      ((stdGaussianHermiteBasis n).repr f (Pi.single i 1)) •
        stdGaussianHermiteBasis n (Pi.single i 1)),
    ae_all_iff.2 fun i : Fin n ↦ Lp.coeFn_smul
      ((stdGaussianHermiteBasis n).repr f (Pi.single i 1))
      (stdGaussianHermiteBasis n (Pi.single i 1)),
    ae_all_iff.2 fun i : Fin n ↦ coeFn_stdGaussianHermiteBasis n (Pi.single i 1)]
    with x h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i, Pi.smul_apply, smul_eq_mul, h3 i, repr_single_one_eq_hermiteOneCoeff]
  have hprod : (∏ j : Fin n, aeval (x j) (hermite ((Pi.single i 1 : Fin n → ℕ) j)) /
      Real.sqrt (((Pi.single i 1 : Fin n → ℕ) j).factorial : ℝ)) = x i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, hermite_zero]
    · simp
  rw [hprod]

/-- Squared `L²` norm of `hermiteProj n 1 f`: `‖Π_1 f‖² = ∑ i, hermiteOneCoeff n f i ^ 2`. -/
theorem norm_hermiteProj_one_sq (n : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ‖hermiteProj n 1 f‖ ^ 2 = ∑ i : Fin n, hermiteOneCoeff n f i ^ 2 := by
  rw [norm_hermiteProj_sq_eq n 1 f, degreeMultiIndexFinset_one_eq n,
    Finset.sum_image (injOn_piSingle_one n)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_single_one_eq_hermiteOneCoeff]

/-- Inner product of two degree-1 projections:
`⟪Π_1 f, Π_1 g⟫ = ∑ i, hermiteOneCoeff n f i * hermiteOneCoeff n g i`. -/
theorem inner_hermiteProj_one (n : ℕ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⟪hermiteProj n 1 f, hermiteProj n 1 g⟫ =
      ∑ i : Fin n, hermiteOneCoeff n f i * hermiteOneCoeff n g i := by
  rw [inner_hermiteProj_eq_sum n 1 f g, degreeMultiIndexFinset_one_eq n,
    Finset.sum_image (injOn_piSingle_one n)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [repr_single_one_eq_hermiteOneCoeff, repr_single_one_eq_hermiteOneCoeff]

/-- Univariate degree-3 Hermite coefficient along coordinate `0`:
`∫ x, (x 0 ^ 3 - 3 * x 0) * f x ∂γ`. -/
noncomputable def hermiteThreeUnivarCoeff (n : ℕ) [NeZero n]
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n),
    (x 0 ^ 3 - 3 * x 0) * f x ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem hermiteThreeUnivarCoeff_def (n : ℕ) [NeZero n]
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteThreeUnivarCoeff n f =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (x 0 ^ 3 - 3 * x 0) * f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  rfl

theorem repr_single_three_eq_hermiteThreeUnivarCoeff (n : ℕ) [NeZero n]
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    (stdGaussianHermiteBasis n).repr f (Pi.single 0 3) =
      hermiteThreeUnivarCoeff n f / √6 := by
  rw [stdGaussianHermiteBasis_repr_apply, hermiteThreeUnivarCoeff, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h3fact : Real.sqrt (((3 : ℕ).factorial : ℕ) : ℝ) = √6 := by norm_num
  have hprod : (∏ j : Fin n, aeval (x.ofLp j) (hermite ((Pi.single 0 3 : Fin n → ℕ) j)) /
      Real.sqrt (((Pi.single 0 3 : Fin n → ℕ) j).factorial : ℝ)) =
      (x.ofLp 0 ^ 3 - 3 * x.ofLp 0) / √6 := by
    rw [Finset.prod_eq_single (0 : Fin n)]
    · simp [h3fact]
      ring
    · intro j _ hj0
      simp [Pi.single_eq_of_ne hj0, hermite_zero]
    · simp
  rw [hprod]
  ring

end DegreeOneAndThree

section OrthogonalEquivariance

/-- Convert an orthogonal matrix `T : Matrix.orthogonalGroup (Fin n) ℝ` into a linear isometry
equivalence of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def orthogonalToLinearIsometryEquiv {n : ℕ}
    (T : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := T.val.toEuclideanLin
  invFun := (Matrix.transpose T.val).toEuclideanLin
  left_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 T.property, Matrix.toLpLin_one,
      LinearMap.id_apply]
  right_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 T.property, Matrix.toLpLin_one,
      LinearMap.id_apply]
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪T.val.toEuclideanLin x, T.val.toEuclideanLin x⟫ = ⟪x, x⟫
    have hadj : T.val.toEuclideanLin.adjoint = (Matrix.transpose T.val).toEuclideanLin :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint T.val).symm
    rw [← LinearMap.adjoint_inner_left, hadj, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 T.property,
      Matrix.toLpLin_one, LinearMap.id_apply]

@[simp]
theorem orthogonalToLinearIsometryEquiv_apply {n : ℕ}
    (T : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    orthogonalToLinearIsometryEquiv T x i = ∑ j : Fin n, T.val i j * x j := by
  simp [orthogonalToLinearIsometryEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Every linear isometry equivalence `E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`
preserves `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_stdGaussian_equiv {n : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving E (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ⟨E.continuous.measurable, stdGaussian_map E⟩

/-- Precomposition by a linear isometry equivalence `E` induces a linear isometry equivalence on
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def rotateLp {n : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_stdGaussian_equiv E)
    (measurePreserving_stdGaussian_equiv E.symm) (ae_of_all _ fun x ↦ by simp)

theorem coeFn_rotateLp {n : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⇑(rotateLp E f) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] fun x ↦ f (E x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_stdGaussian_equiv E)
    (measurePreserving_stdGaussian_equiv E.symm) (ae_of_all _ fun x ↦ by simp) f

@[simp]
theorem rotateLp_symm_apply {n : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    rotateLp E (rotateLp E.symm f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rotateLp E (rotateLp E.symm f),
    (measurePreserving_stdGaussian_equiv E).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rotateLp E.symm f)] with x h1 h2
  rw [h1]
  exact h2.trans (by simp)

/-- For any `c : Fin n → ℝ` and index `i₀ : Fin n`, there exists an orthogonal matrix
`T : Matrix.orthogonalGroup (Fin n) ℝ` aligning `c` with coordinate `i₀`:
`∑ i, c i * (orthogonalToLinearIsometryEquiv T x) i = √(∑ i, c i ^ 2) * x i₀`. -/
theorem exists_orthogonalGroup_mulVec_eq_norm_mul_coord {n : ℕ} (c : Fin n → ℝ) (i₀ : Fin n) :
    ∃ T : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, c i * (orthogonalToLinearIsometryEquiv T x) i =
        √(∑ i : Fin n, c i ^ 2) * x i₀ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  have hv_norm : ‖v‖ = √(∑ i : Fin n, c i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Real.norm_eq_abs]
  by_cases hv : v = 0
  · refine ⟨1, fun x ↦ ?_⟩
    have hc0 : ∀ i, c i = 0 := fun i ↦ by
      have h := congrFun (congrArg WithLp.ofLp hv) i
      simpa [v] using h
    simp [hc0]
  · let u : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hvu : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.2 hv) v).symm
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then u else 0
    have hw_ortho : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict w) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha hb
      simp [w, hu_norm]
    obtain ⟨b, hb⟩ := hw_ortho.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hbi₀ : b i₀ = u := by
      have h := hb i₀ (Set.mem_singleton i₀)
      simpa [w] using h
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let Tmat : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix b.toBasis
    have hTmat : Tmat ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      e.toMatrix_orthonormalBasis_mem_orthogonal b
    refine ⟨⟨Tmat, hTmat⟩, fun x ↦ ?_⟩
    have hTij : ∀ i j : Fin n, Tmat i j = (b j) i := fun i j ↦ by
      simp [Tmat, e, Module.Basis.toMatrix_apply]
    have hlin : orthogonalToLinearIsometryEquiv ⟨Tmat, hTmat⟩ x = ∑ j : Fin n, x j • b j := by
      ext i
      rw [orthogonalToLinearIsometryEquiv_apply]
      change ∑ j : Fin n, Tmat i j * x j = (∑ j : Fin n, x j • b j).ofLp i
      simp only [hTij, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hinner : ∑ i : Fin n, c i * (orthogonalToLinearIsometryEquiv ⟨Tmat, hTmat⟩ x) i =
        ⟪v, orthogonalToLinearIsometryEquiv ⟨Tmat, hTmat⟩ x⟫ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner, hlin, hvu, real_inner_smul_left, inner_sum]
    have hsum_bi : ∑ j : Fin n, x j * ⟪b i₀, b j⟫ = x i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [b.orthonormal.norm_eq_one i₀]
      · intro j _ hji₀
        simp [b.orthonormal.inner_eq_zero hji₀.symm]
      · simp
    simp_rw [real_inner_smul_right, ← hbi₀, hsum_bi, hv_norm]

/-- Every monomial `∏ i, (x i) ^ (α i)` is square-integrable under `stdGaussian`. -/
private theorem memLp_monomial_stdGaussian (n : ℕ) (α : Fin n → ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, (x i) ^ (α i)) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, (x i) ^ (α i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).pow_const (α i)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hcomp : Integrable (fun y : Fin n → ℝ ↦ (∏ i : Fin n, (y i) ^ (α i)) ^ 2)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    have hprod : (fun y : Fin n → ℝ ↦ (∏ i : Fin n, (y i) ^ (α i)) ^ 2) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, (y i) ^ (2 * α i) := by
      ext y
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    rw [hprod]
    exact Integrable.fintype_prod (μ := fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
      (f := fun i (t : ℝ) ↦ t ^ (2 * α i))
      (fun i ↦ integrable_pow_gaussianReal 0 1 (2 * α i))
  exact ((measurePreserving_toLp n).integrable_comp_emb
    (toLpMeasurableEquiv n).measurableEmbedding).1 hcomp

private theorem memLp_mvPoly (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using memLp_const a
  | add P Q hP hQ =>
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) (P + Q)) =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P) +
        (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) Q) := by
      ext x; simp
    rw [heq]
    exact hP.add hQ
  | mul_X P i _ =>
    have hsum : (fun x : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (fun j ↦ x j) (P * MvPolynomial.X i)) =
        fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ α ∈ (P * MvPolynomial.X i).support,
            (P * MvPolynomial.X i).coeff α * ∏ j : Fin n, (x j) ^ (α j) := by
      ext x
      rw [MvPolynomial.eval_eq']
    rw [hsum]
    have hgen : ∀ s : Finset (Fin n →₀ ℕ),
        MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ α ∈ s, (P * MvPolynomial.X i).coeff α * ∏ j : Fin n, (x j) ^ (α j)) 2
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [memLp_const (0 : ℝ)]
      | @insert α s hα ih =>
        simp_rw [Finset.sum_insert hα]
        exact ((memLp_monomial_stdGaussian n α).const_mul _).add ih
    exact hgen (P * MvPolynomial.X i).support

/-- Map from multivariate polynomials `MvPolynomial (Fin n) ℝ` into
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
private noncomputable def mvPolyToLp (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) where
  toFun P := MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P)
    (memLp_mvPoly n P)
  map_add' P Q := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mvPoly n (P + Q)),
      MemLp.coeFn_toLp (memLp_mvPoly n P), MemLp.coeFn_toLp (memLp_mvPoly n Q),
      Lp.coeFn_add
        (MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P)
          (memLp_mvPoly n P))
        (MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) Q)
          (memLp_mvPoly n Q))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, map_add]
  map_smul' c P := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mvPoly n (c • P)),
      MemLp.coeFn_toLp (memLp_mvPoly n P),
      Lp.coeFn_smul c
        (MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P)
          (memLp_mvPoly n P))] with x h1 h2 h3
    change (MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) (c • P))
      (memLp_mvPoly n (c • P))) x =
      (c • MemLp.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P)
        (memLp_mvPoly n P) : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) x
    rw [h1, h3, Pi.smul_apply, h2]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul]

private theorem coeFn_mvPolyToLp (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    ⇑(mvPolyToLp n P) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
      fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ x i) P :=
  MemLp.coeFn_toLp (memLp_mvPoly n P)

/-- Image in `L²(stdGaussian (EuclideanSpace ℝ (Fin n)))` of multivariate polynomials of total
degree at most `m`. -/
private noncomputable def polyLeSubmodule (n m : ℕ) :
    Submodule ℝ (Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) where
  carrier := { f | ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ m ∧ f = mvPolyToLp n P }
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ), by simp [map_add]⟩
  smul_mem' := by
    rintro c _ ⟨P, hP, rfl⟩
    exact ⟨c • P, (MvPolynomial.totalDegree_smul_le c P).trans hP, by simp [map_smul]⟩

private theorem totalDegree_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem totalDegree_prod_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

private theorem totalDegree_pow_le {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    (P ^ d).totalDegree ≤ d * P.totalDegree := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ih le_rfl)

private theorem totalDegree_C_mul_le' {n : ℕ} (a : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.C a * P).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_mul (MvPolynomial.C a) P).trans (by simp)

private theorem totalDegree_subst_le {n : ℕ} (M : Fin n → Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) P).totalDegree ≤
      P.totalDegree := by
  let subst : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j)
  change (subst P).totalDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_sum_le P.support _).trans (Finset.sup_le fun α hα ↦ ?_)
  have hα_deg : ∑ i : Fin n, α i ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hα
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  have hmon : MvPolynomial.monomial α (P.coeff α) =
      MvPolynomial.C (P.coeff α) * ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^
        (α i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hmon, map_mul]
  have hC : subst (MvPolynomial.C (P.coeff α)) = MvPolynomial.C (P.coeff α) := by
    simp [subst]
  rw [hC]
  refine (totalDegree_C_mul_le' _ _).trans ?_
  rw [map_prod]
  refine (totalDegree_prod_le Finset.univ _).trans ?_
  calc ∑ i : Fin n, (subst ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (α i))).totalDegree
      ≤ ∑ i : Fin n, α i * (subst (MvPolynomial.X i)).totalDegree := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_pow]
          exact totalDegree_pow_le _ _
    _ ≤ ∑ i : Fin n, α i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
          simp only [subst, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
          refine (totalDegree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
          exact (totalDegree_C_mul_le' _ _).trans (by simp)
    _ = ∑ i : Fin n, α i := by simp
    _ ≤ P.totalDegree := hα_deg

private theorem rotateLp_mem_polyLeSubmodule {n m : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hf : f ∈ polyLeSubmodule n m) :
    rotateLp E f ∈ polyLeSubmodule n m := by
  rcases hf with ⟨P, hP, rfl⟩
  let M : Fin n → Fin n → ℝ := fun i j ↦ (E (EuclideanSpace.basisFun (Fin n) ℝ j)) i
  let subst : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j)
  have hdeg : (subst P).totalDegree ≤ P.totalDegree := totalDegree_subst_le M P
  have hrot : rotateLp E (mvPolyToLp n P) = mvPolyToLp n (subst P) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_rotateLp E (mvPolyToLp n P),
      (measurePreserving_stdGaussian_equiv E).quasiMeasurePreserving.ae_eq_comp
        (coeFn_mvPolyToLp n P),
      coeFn_mvPolyToLp n (subst P)] with x h1 h2 h3
    change (mvPolyToLp n P) (E x) = MvPolynomial.eval (fun i ↦ (E x) i) P at h2
    rw [h1, h2, h3]
    have hring : (MvPolynomial.eval (fun i ↦ x i)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext r
      simp
    change MvPolynomial.eval₂ (RingHom.id ℝ) (fun i ↦ (E x) i) P =
      MvPolynomial.eval (fun i ↦ x i)
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) P)
    rw [MvPolynomial.eval_eval₂, hring]
    refine MvPolynomial.eval₂_congr (RingHom.id ℝ) (fun i ↦ (E x) i)
      (fun i ↦ MvPolynomial.eval (fun i ↦ x i)
        (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j))
      (fun {i} {_} _ _ ↦ ?_)
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx : x = ∑ j : Fin n, x j • EuclideanSpace.basisFun (Fin n) ℝ j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hx, map_sum]
    change (∑ j : Fin n, E (x j • EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i =
      ∑ j : Fin n, (E (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i * x j
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact ⟨subst P, hdeg.trans hP, hrot⟩

private noncomputable def univarToMv (n : ℕ) (i : Fin n) (q : ℝ[X]) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff d) * MvPolynomial.X i ^ d

private theorem eval_univarToMv (n : ℕ) (i : Fin n) (q : ℝ[X]) (x : Fin n → ℝ) :
    MvPolynomial.eval x (univarToMv n i q) = q.eval (x i) := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [univarToMv, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem totalDegree_univarToMv_le (n : ℕ) (i : Fin n) (q : ℝ[X]) :
    (univarToMv n i q).totalDegree ≤ q.natDegree := by
  refine (totalDegree_sum_le (Finset.range (q.natDegree + 1)) _).trans
    (Finset.sup_le fun d hd ↦ ?_)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hd
  refine (totalDegree_C_mul_le' _ _).trans ?_
  exact (totalDegree_pow_le (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) d).trans
    (by simpa using hd)

private theorem hermiteChaosSubspace_le_polyLeSubmodule {n k m : ℕ} (hkm : k ≤ m) :
    hermiteChaosSubspace n k ≤ polyLeSubmodule n m := by
  rw [hermiteChaosSubspace, Submodule.span_le]
  rintro f ⟨α, hα, rfl⟩
  rw [Finset.mem_coe, mem_degreeMultiIndexFinset_iff] at hα
  let H : ℕ → ℝ[X] := fun s ↦ (hermite s : ℤ[X]).map (Int.castRingHom ℝ)
  let P : MvPolynomial (Fin n) ℝ :=
    ∏ i : Fin n, MvPolynomial.C (1 / Real.sqrt ((α i).factorial : ℝ)) *
      univarToMv n i (H (α i))
  have hdeg : P.totalDegree ≤ m := by
    refine (totalDegree_prod_le Finset.univ _).trans ?_
    have h1 : ∑ i : Fin n, (MvPolynomial.C (1 / Real.sqrt ((α i).factorial : ℝ)) *
        univarToMv n i (H (α i))).totalDegree ≤
        ∑ i : Fin n, (univarToMv n i (H (α i))).totalDegree :=
      Finset.sum_le_sum fun i _ ↦ totalDegree_C_mul_le' _ _
    have h2 : ∑ i : Fin n, (univarToMv n i (H (α i))).totalDegree ≤
        ∑ i : Fin n, (H (α i)).natDegree :=
      Finset.sum_le_sum fun i _ ↦ totalDegree_univarToMv_le n i (H (α i))
    have h3 : ∑ i : Fin n, (H (α i)).natDegree = ∑ i : Fin n, α i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, natDegree_hermite]
    omega
  have heq : stdGaussianHermiteBasis n α = mvPolyToLp n P := by
    refine Lp.ext ?_
    filter_upwards [coeFn_stdGaussianHermiteBasis n α, coeFn_mvPolyToLp n P] with x h1 h2
    rw [h1, h2]
    simp only [P, map_prod, map_mul, MvPolynomial.eval_C, eval_univarToMv]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [one_div_mul_eq_div]
    congr 1
    simp only [H, Polynomial.eval_map, Polynomial.aeval_def,
      RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]
  exact ⟨P, hdeg, heq⟩

private theorem X_pow_eq_sum_hermite : ∀ d : ℕ, ∃ c : ℕ → ℝ,
    (Polynomial.X : ℝ[X]) ^ d =
      ∑ r ∈ Finset.range (d + 1),
        Polynomial.C (c r) * ((hermite r : ℤ[X]).map (Int.castRingHom ℝ)) := by
  intro d
  let H : ℕ → ℝ[X] := fun s ↦ (hermite s : ℤ[X]).map (Int.castRingHom ℝ)
  change ∃ c : ℕ → ℝ, (Polynomial.X : ℝ[X]) ^ d =
    ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * H r
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | k
    · refine ⟨fun _ ↦ 1, ?_⟩
      simp [H, Polynomial.hermite_zero]
    · have hmon : (H (k + 1)).Monic :=
        (Polynomial.hermite_monic (k + 1)).map (Int.castRingHom ℝ)
      have hdeg : (H (k + 1)).natDegree = k + 1 := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, natDegree_hermite]
      let q : ℝ[X] := (Polynomial.X : ℝ[X]) ^ (k + 1) - H (k + 1)
      have hq_deg : q.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hnk | hnk
        · subst hnk
          have hlead : (H (k + 1)).coeff (k + 1) = 1 := by
            conv_lhs => arg 2; rw [← hdeg]
            exact hmon.leadingCoeff
          simp [hlead]
        · have hne : n ≠ k + 1 := Nat.ne_of_gt hnk
          have hdeg' : (H (k + 1)).natDegree < n := by omega
          have h0 : (H (k + 1)).coeff n = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg'
          simp [hne, h0]
      have hq_sum : q = ∑ r ∈ Finset.range (k + 1),
          Polynomial.C (q.coeff r) * (Polynomial.X : ℝ[X]) ^ r := by
        conv_lhs => rw [q.as_sum_range' (k + 1) (Nat.lt_succ_of_le hq_deg)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial]
      choose c hc using fun r (hr : r ≤ k) ↦ ih r (Nat.lt_succ_of_le hr)
      let cExt : (r : ℕ) → r ≤ k → ℕ → ℝ := fun r hr s ↦ if s < r + 1 then c r hr s else 0
      let coeff : ℕ → ℝ := fun s ↦
        if s = k + 1 then 1
        else ∑ r ∈ Finset.range (k + 1), if hr : r ≤ k then q.coeff r * cExt r hr s else 0
      refine ⟨coeff, ?_⟩
      have hq_exp : q = ∑ s ∈ Finset.range (k + 1),
          Polynomial.C (∑ r ∈ Finset.range (k + 1),
            if hr : r ≤ k then q.coeff r * cExt r hr s else 0) * H s := by
        conv_lhs => rw [hq_sum]
        have hterm : ∀ r ∈ Finset.range (k + 1),
            Polynomial.C (q.coeff r) * (Polynomial.X : ℝ[X]) ^ r =
              ∑ s ∈ Finset.range (k + 1),
                Polynomial.C (if hr : r ≤ k then q.coeff r * cExt r hr s else 0) * H s := by
          intro r hr
          have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          have hcr : (Polynomial.X : ℝ[X]) ^ r =
              ∑ s ∈ Finset.range (r + 1), Polynomial.C (c r hrk s) * H s := hc r hrk
          rw [hcr, Finset.mul_sum]
          have hsub : Finset.range (r + 1) ⊆ Finset.range (k + 1) :=
            Finset.range_mono (Nat.succ_le_succ hrk)
          have hzero : ∀ s ∈ Finset.range (k + 1), s ∉ Finset.range (r + 1) →
              Polynomial.C (if hr : r ≤ k then q.coeff r * cExt r hr s else 0) * H s = 0 := by
            intro s _ hns
            rw [Finset.mem_range, not_lt] at hns
            simp only [hrk, ↓reduceDIte, cExt, not_lt.2 hns, ↓reduceIte, mul_zero, map_zero,
              zero_mul]
          rw [← Finset.sum_subset hsub hzero]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsr : s < r + 1 := Finset.mem_range.1 hs
          simp only [hrk, ↓reduceDIte, cExt, hsr, ↓reduceIte, map_mul]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [map_sum, Finset.sum_mul]
      have hX : (Polynomial.X : ℝ[X]) ^ (k + 1) = q + H (k + 1) := by
        simp [q]
      rw [hX, hq_exp]
      conv_rhs => rw [Finset.sum_range_succ]
      have hsub1 : ∑ s ∈ Finset.range (k + 1), Polynomial.C (coeff s) * H s =
          ∑ s ∈ Finset.range (k + 1),
            Polynomial.C (∑ r ∈ Finset.range (k + 1),
              if hr : r ≤ k then q.coeff r * cExt r hr s else 0) * H s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ k + 1 := Nat.ne_of_lt (Finset.mem_range.1 hs)
        simp [coeff, hne]
      rw [← hsub1]
      simp [coeff]

private noncomputable def chaosLeSubmodule (n k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) where
  carrier := { f | ∀ m, k < m → hermiteProj n m f = 0 }
  zero_mem' := fun m _ ↦ map_zero _
  add_mem' := fun hx hy m hm ↦ by rw [map_add, hx m hm, hy m hm, add_zero]
  smul_mem' := fun c x hx m hm ↦ by rw [map_smul, hx m hm, smul_zero]

private theorem chaosLeSubmodule_sum_range {n k : ℕ}
    {f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hf : f ∈ chaosLeSubmodule n k) :
    f = ∑ j ∈ Finset.range (k + 1), hermiteProj n j f := by
  have hsum : HasSum (fun j : ℕ ↦ hermiteProj n j f)
      (∑ j ∈ Finset.range (k + 1), hermiteProj n j f) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ hf m ?_
    rw [Finset.mem_range, not_lt] at hm
    omega
  exact (hasSum_hermiteProj n f).unique hsum

private theorem starProjection_eq_of_mem_of_ortho
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] {x w : H}
    (hw : w ∈ K) (hperp : ∀ v ∈ K, ⟪v, x - w⟫ = 0) :
    (K.starProjection x : H) = w := by
  have hp_mem : (K.starProjection x : H) ∈ K := K.starProjection_apply_mem x
  have hpw : (K.starProjection x : H) - w ∈ K := K.sub_mem hp_mem hw
  have h1 : ⟪(K.starProjection x : H) - w, x - (K.starProjection x : H)⟫ = 0 :=
    (K.sub_starProjection_mem_orthogonal x) ((K.starProjection x : H) - w) hpw
  have h2 : ⟪(K.starProjection x : H) - w, x - w⟫ = 0 := hperp ((K.starProjection x : H) - w) hpw
  have hsq : ‖(K.starProjection x : H) - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hdiff : ⟪(K.starProjection x : H) - w, (K.starProjection x : H) - w⟫ =
        ⟪(K.starProjection x : H) - w, x - w⟫ -
          ⟪(K.starProjection x : H) - w, x - (K.starProjection x : H)⟫ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [hdiff, h2, h1, sub_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

private theorem inner_eq_zero_of_mem_chaosLeSubmodule {n j k : ℕ} (hjk : j < k)
    {u f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ chaosLeSubmodule n j) (hf : f ∈ hermiteChaosSubspace n k) :
    ⟪f, u⟫ = 0 := by
  rw [chaosLeSubmodule_sum_range hu, inner_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hrk : k ≠ r := by omega
  have hfk : hermiteProj n k f = f := (hermiteChaosSubspace n k).starProjection_eq_self_iff.2 hf
  rw [← hfk]
  exact inner_hermiteProj_eq_zero_of_ne n hrk f u

private theorem polyLeSubmodule_le_chaosLeSubmodule (n m : ℕ) :
    polyLeSubmodule n m ≤ chaosLeSubmodule n m := by
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem (chaosLeSubmodule n m) fun α hα ↦ ?_
  have hα_deg : ∑ i : Fin n, α i ≤ m := by
    have h := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    exact h.trans hP
  have hmon : MvPolynomial.monomial α (P.coeff α) =
      P.coeff α • ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (α i) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hmon, map_smul]
  refine Submodule.smul_mem (chaosLeSubmodule n m) _ ?_
  choose c hc using fun i : Fin n ↦ X_pow_eq_sum_hermite (α i)
  let S := Fintype.piFinset (fun i : Fin n ↦ Finset.range (α i + 1))
  let monP : MvPolynomial (Fin n) ℝ :=
    ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (α i)
  let term : (Fin n → ℕ) → Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun β ↦
    ((∏ i : Fin n, c i (β i)) * ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)) •
      stdGaussianHermiteBasis n β
  have h3 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ β ∈ S, (term β) x =
        ((∏ i : Fin n, c i (β i)) * ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)) *
          (stdGaussianHermiteBasis n β) x :=
    (ae_ball_iff S.countable_toSet).2 fun β _ ↦ by
      filter_upwards [Lp.coeFn_smul
        ((∏ i : Fin n, c i (β i)) * ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ))
        (stdGaussianHermiteBasis n β)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have h4 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ β ∈ S, (stdGaussianHermiteBasis n β) x =
        ∏ i, aeval (x i) (hermite (β i)) / Real.sqrt ((β i).factorial : ℝ) :=
    (ae_ball_iff S.countable_toSet).2 fun β _ ↦ coeFn_stdGaussianHermiteBasis n β
  have hLp_eq : mvPolyToLp n monP = ∑ β ∈ S, term β := by
    refine Lp.ext ?_
    filter_upwards [coeFn_mvPolyToLp n monP, Lp.coeFn_fun_finsetSum S term, h3, h4]
      with x hx1 hx2 hx3 hx4
    rw [hx1, hx2]
    simp only [monP, map_prod, map_pow, MvPolynomial.eval_X]
    have hfac : ∀ i : Fin n, (x i) ^ (α i) =
        ∑ r ∈ Finset.range (α i + 1), c i r * aeval (x i) (hermite r) := fun i ↦ by
      have hi := congrArg (Polynomial.eval (x i)) (hc i)
      rw [Polynomial.eval_finsetSum] at hi
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
        Polynomial.eval_pow, Polynomial.eval_X] at hi
      simpa only [Polynomial.aeval_def, RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)] using
        hi
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [hx3 β hβ, hx4 β hβ, Finset.prod_mul_distrib, mul_assoc]
    refine congrArg ((∏ i : Fin n, c i (β i)) * ·) ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : Real.sqrt ((β i).factorial : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.factorial_pos (β i)))
    exact (mul_div_cancel₀ _ hpos).symm
  change mvPolyToLp n monP ∈ chaosLeSubmodule n m
  rw [hLp_eq]
  refine Submodule.sum_mem (chaosLeSubmodule n m) fun β hβ ↦ ?_
  rw [Fintype.mem_piFinset] at hβ
  have hβ_deg : ∑ i : Fin n, β i ≤ m := by
    refine (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (hβ i))).trans
      hα_deg
  refine Submodule.smul_mem (chaosLeSubmodule n m) _ fun k hk ↦ ?_
  rw [hermiteProj_eq_sum n k (stdGaussianHermiteBasis n β)]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [mem_degreeMultiIndexFinset_iff] at hγ
  have hne : β ≠ γ := by
    intro h
    subst h
    omega
  have hrep : (stdGaussianHermiteBasis n).repr (stdGaussianHermiteBasis n β) γ = 0 := by
    rw [(stdGaussianHermiteBasis n).repr_apply_apply,
      inner_stdGaussianHermiteBasis_of_ne n hne.symm]
  simp [hrep]

/-- Orthogonal precomposition `rotateLp E` preserves every degree-`k` Hermite chaos subspace
`hermiteChaosSubspace n k`. -/
theorem rotateLp_mem_hermiteChaosSubspace {n k : ℕ}
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hf : f ∈ hermiteChaosSubspace n k) :
    rotateLp E f ∈ hermiteChaosSubspace n k := by
  let g := rotateLp E f
  have hg_poly : g ∈ polyLeSubmodule n k :=
    rotateLp_mem_polyLeSubmodule E (hermiteChaosSubspace_le_polyLeSubmodule le_rfl hf)
  have hg_le : g ∈ chaosLeSubmodule n k := polyLeSubmodule_le_chaosLeSubmodule n k hg_poly
  have hg_sum : g = ∑ j ∈ Finset.range (k + 1), hermiteProj n j g :=
    chaosLeSubmodule_sum_range hg_le
  have hg_lo : ∀ j ∈ Finset.range k, hermiteProj n j g = 0 := by
    intro j hj
    have hjk : j < k := Finset.mem_range.1 hj
    have hmem_j : (hermiteProj n j g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∈
        hermiteChaosSubspace n j := SetLike.coe_mem _
    have hrot_le : rotateLp E.symm (hermiteProj n j g) ∈ chaosLeSubmodule n j :=
      polyLeSubmodule_le_chaosLeSubmodule n j
        (rotateLp_mem_polyLeSubmodule E.symm
          (hermiteChaosSubspace_le_polyLeSubmodule le_rfl hmem_j))
    have hperp : ⟪f, rotateLp E.symm (hermiteProj n j g)⟫ = 0 :=
      inner_eq_zero_of_mem_chaosLeSubmodule hjk hrot_le hf
    have hadj : ⟪g, hermiteProj n j g⟫ = ⟪f, rotateLp E.symm (hermiteProj n j g)⟫ := by
      calc ⟪g, hermiteProj n j g⟫
          = ⟪rotateLp E f, rotateLp E (rotateLp E.symm (hermiteProj n j g))⟫ := by
              rw [rotateLp_symm_apply]
        _ = ⟪f, rotateLp E.symm (hermiteProj n j g)⟫ :=
              (rotateLp E).inner_map_map f (rotateLp E.symm (hermiteProj n j g))
    have hsq : ‖hermiteProj n j g‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_hermiteProj_left, hermiteProj_hermiteProj,
        hadj, hperp]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hg_eq : g = hermiteProj n k g := by
    conv_lhs => rw [hg_sum]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero hg_lo, zero_add]
  have hmem_k : (hermiteProj n k g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∈
      hermiteChaosSubspace n k := SetLike.coe_mem _
  rwa [← hg_eq] at hmem_k

/-- Precomposition by a linear isometry equivalence `E` commutes with every degree-`k` Hermite
projector `hermiteProj n k`. -/
theorem hermiteProj_rotateLp (n k : ℕ)
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k (rotateLp E f) = rotateLp E (hermiteProj n k f) := by
  refine starProjection_eq_of_mem_of_ortho (hermiteChaosSubspace n k)
    (rotateLp_mem_hermiteChaosSubspace E (SetLike.coe_mem _)) fun v hv ↦ ?_
  have hv' : rotateLp E.symm v ∈ hermiteChaosSubspace n k :=
    rotateLp_mem_hermiteChaosSubspace E.symm hv
  have hadj : ⟪v, rotateLp E f - rotateLp E (hermiteProj n k f)⟫ =
      ⟪rotateLp E.symm v, f - hermiteProj n k f⟫ := by
    rw [← map_sub]
    calc ⟪v, rotateLp E (f - hermiteProj n k f)⟫
        = ⟪rotateLp E (rotateLp E.symm v), rotateLp E (f - hermiteProj n k f)⟫ := by
            rw [rotateLp_symm_apply]
      _ = ⟪rotateLp E.symm v, f - hermiteProj n k f⟫ :=
            (rotateLp E).inner_map_map _ _
  rw [hadj]
  exact (hermiteChaosSubspace n k).sub_starProjection_mem_orthogonal f (rotateLp E.symm v) hv'

/-- Precomposition by an orthogonal matrix `T : Matrix.orthogonalGroup (Fin n) ℝ` commutes with
every degree-`k` Hermite projector `hermiteProj n k`. -/
theorem hermiteProj_comp_orthogonal (n k : ℕ) (T : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k (rotateLp (orthogonalToLinearIsometryEquiv T) f) =
      rotateLp (orthogonalToLinearIsometryEquiv T) (hermiteProj n k f) :=
  hermiteProj_rotateLp n k (orthogonalToLinearIsometryEquiv T) f

/-- For any `[NeZero n]` and `f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`, there exists
an orthogonal matrix `T : Matrix.orthogonalGroup (Fin n) ℝ` aligning `Π_1 (f ∘ T)` with coordinate
`0` and nonnegative coefficient `‖Π_1 f‖`. -/
theorem exists_orthogonal_hermiteProj_one_eq_smul_coord (n : ℕ) [NeZero n]
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : Matrix.orthogonalGroup (Fin n) ℝ,
      hermiteOneCoeff n (rotateLp (orthogonalToLinearIsometryEquiv T) f) 0 = ‖hermiteProj n 1 f‖ ∧
        ∀ i : Fin n, i ≠ 0 →
          hermiteOneCoeff n (rotateLp (orthogonalToLinearIsometryEquiv T) f) i = 0 := by
  let c : Fin n → ℝ := fun i ↦ hermiteOneCoeff n f i
  obtain ⟨T, hT⟩ := exists_orthogonalGroup_mulVec_eq_norm_mul_coord c (0 : Fin n)
  let E := orthogonalToLinearIsometryEquiv T
  let M : Matrix (Fin n) (Fin n) ℝ := T.val
  have hcoeff : ∀ k : Fin n, hermiteOneCoeff n (rotateLp E f) k = ∑ i : Fin n, M i k * c i := by
    intro k
    rw [hermiteOneCoeff]
    have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ x k * (rotateLp E f) x) =ᵐ[stdGaussian
        (EuclideanSpace ℝ (Fin n))] fun x ↦ x k * f (E x) := by
      filter_upwards [coeFn_rotateLp E f] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    have hcomp : ∫ y : EuclideanSpace ℝ (Fin n), (E.symm y) k * f y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ x : EuclideanSpace ℝ (Fin n), x k * f (E x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin n) ↦ x k * f (E x)) =
          fun x ↦ (E.symm (E x)) k * f (E x) := by
        ext x
        rw [E.symm_apply_apply]
      rw [h1]
      have hmp : MeasurePreserving (E.toHomeomorph.toMeasurableEquiv)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        measurePreserving_stdGaussian_equiv E
      exact (hmp.integral_comp' (fun y : EuclideanSpace ℝ (Fin n) ↦ (E.symm y) k * f y)).symm
    rw [← hcomp]
    have hsymm_apply : ∀ y : EuclideanSpace ℝ (Fin n),
        (E.symm y) k = ∑ i : Fin n, M i k * y i := fun y ↦ by
      change ((Matrix.transpose T.val).toEuclideanLin y).ofLp k = ∑ i : Fin n, M i k * y.ofLp i
      rw [Matrix.toLpLin_apply]
      simp [M, Matrix.mulVec, dotProduct]
    have hint : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        M i k * (y i * f y)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
      have hmon : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∏ j : Fin n, (y j) ^ ((Pi.single i 1 : Fin n → ℕ) j)) =
          fun y : EuclideanSpace ℝ (Fin n) ↦ y i := by
        ext y
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      have hy : MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) 2
          (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        hmon ▸ memLp_monomial_stdGaussian n (Pi.single i 1)
      exact (hy.integrable_mul (Lp.memLp f)).const_mul (M i k)
    have hsum_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (E.symm y) k * f y) =
        fun y ↦ ∑ i : Fin n, M i k * (y i * f y) := by
      ext y
      rw [hsymm_apply y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_fn, integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    rfl
  refine ⟨T, ?_, fun k hk ↦ ?_⟩
  · have h0 := hT (EuclideanSpace.basisFun (Fin n) ℝ 0)
    have hnorm : √(∑ i : Fin n, c i ^ 2) = ‖hermiteProj n 1 f‖ := by
      rw [← norm_hermiteProj_one_sq n f, Real.sqrt_sq (norm_nonneg _)]
    have hbasis0 : (EuclideanSpace.basisFun (Fin n) ℝ 0) 0 = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hbasis0, mul_one] at h0
    rw [hcoeff 0, ← hnorm, ← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orthogonalToLinearIsometryEquiv_apply]
    have hbasis : ∑ j : Fin n, T.val i j * (EuclideanSpace.basisFun (Fin n) ℝ 0) j = M i 0 := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [M, EuclideanSpace.basisFun_apply]
      · intro j _ hj0
        simp [EuclideanSpace.basisFun_apply, hj0]
      · simp
    rw [hbasis, mul_comm]
  · have hk0 := hT (EuclideanSpace.basisFun (Fin n) ℝ k)
    have hbasis0 : (EuclideanSpace.basisFun (Fin n) ℝ k) 0 = 0 := by
      simp [EuclideanSpace.basisFun_apply, hk.symm]
    rw [hbasis0, mul_zero] at hk0
    rw [hcoeff k, ← hk0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orthogonalToLinearIsometryEquiv_apply]
    have hbasis : ∑ j : Fin n, T.val i j * (EuclideanSpace.basisFun (Fin n) ℝ k) j = M i k := by
      rw [Finset.sum_eq_single k]
      · simp [M, EuclideanSpace.basisFun_apply]
      · intro j _ hjk
        simp [EuclideanSpace.basisFun_apply, hjk]
      · simp
    rw [hbasis, mul_comm]

/-- Constant function `1` in `L²(stdGaussian)` equals the `0`-th multi-index Hermite basis
vector. -/
theorem constLp_one_eq_stdGaussianHermiteBasis_zero (n : ℕ) :
    Lp.const 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) (1 : ℝ) = stdGaussianHermiteBasis n 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_const 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) (1 : ℝ),
    coeFn_stdGaussianHermiteBasis n 0] with x h1 h2
  rw [h1, h2]
  simp

end OrthogonalEquivariance

end ProbabilityTheory
