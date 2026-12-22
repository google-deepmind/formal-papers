module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# Suboptimality Ratio of Subspace-Restricted Projective Measurements

Finite-dimensional Hilbert-space infrastructure for rank-one projective measurements, nonselective
projective measurement channels, the Hilbert–Schmidt (Frobenius) selective Procrustes identity,
subspace-supported operators and restriction/lifting, aligned orthogonal-complement extensions,
ambient and subspace-restricted projective measurement optima, the subspace suboptimality ratio
$R(n, r)$, and Conjecture 5 of Senen-Cerda (2024).

## Main declarations

- `QuantumInformation.conjOp`, `QuantumInformation.conjUnitary`, `QuantumInformation.toFinsupp`,
  `QuantumInformation.IsRankOnePMFamily`, `QuantumInformation.ofOrthonormalBasis`,
  `QuantumInformation.exists_unit_eq_rankOne_of_isStarProjection_finrank_one`,
  `QuantumInformation.isProjectiveMeasurement_toFinsupp`,
  `QuantumInformation.rankOne_sandwich_eq_trace_mul`,
  `QuantumInformation.trace_mul_rankOne_mul_rankOne`
- `QuantumInformation.pmChannel`, `QuantumInformation.isPositive_pmChannel`,
  `QuantumInformation.trace_pmChannel`, `QuantumInformation.isDensityOperator_pmChannel`,
  `QuantumInformation.trace_mul_pmChannel_comm`, `QuantumInformation.re_trace_mul_pmChannel_nonneg`,
  `QuantumInformation.re_trace_mul_pmChannel_le_one`,
  `QuantumInformation.re_trace_mul_pmChannel_eq_sum_mul`,
  `QuantumInformation.frobeniusNormSq`, `QuantumInformation.frobeniusNormSq_nonneg`,
  `QuantumInformation.frobeniusNormSq_sub_rankOne_proj`,
  `QuantumInformation.sum_born_mul_frobeniusNormSq_sub`
- `QuantumInformation.IsSupportedOnSubspace`, `QuantumInformation.restrictSubmodule`,
  `QuantumInformation.liftSubmodule`, `QuantumInformation.liftSubmodule_restrictSubmodule`,
  `QuantumInformation.isPositive_restrictSubmodule`, `QuantumInformation.trace_restrictSubmodule`,
  `QuantumInformation.isDensityOperator_restrictSubmodule`,
  `QuantumInformation.trace_mul_liftSubmodule`, `QuantumInformation.subspaceExtendPM`,
  `QuantumInformation.re_trace_mul_pmChannel_subspaceExtendPM`
- `QuantumInformation.ambientPMOpt`, `QuantumInformation.subspacePMOpt`,
  `QuantumInformation.subspacePMOpt_le_ambientPMOpt`,
  `QuantumInformation.ambientPMOpt_map_linearIsometryEquiv`,
  `QuantumInformation.subspacePMOpt_map_linearIsometryEquiv`,
  `QuantumInformation.subspacePMOpt_top_eq_ambientPMOpt`,
  `QuantumInformation.subspacePMOpt_eq_ambientPMOpt_of_finrank_eq_one`,
  `QuantumInformation.inv_finrank_le_subspacePMOpt`
- `QuantumInformation.subspaceSuboptimalityRatio`,
  `QuantumInformation.ambientPMOpt_le_subspaceSuboptimalityRatio_mul`,
  `QuantumInformation.re_trace_mul_pmChannel_le_subspaceSuboptimalityRatio_mul`,
  `QuantumInformation.SubspacePMSuboptimalityConjecture`

## References

* Albert Senen-Cerda, *The suboptimality ratio of projective measurements restricted to low-rank
  subspaces*, arXiv:2412.12413 (2024) (CC BY 4.0).
-/

public section

open Module
open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace QuantumInformation

/-! ### Unitary Conjugation and Rank-One Projective Measurements -/

section ConjOp

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Conjugation $e \circ A \circ e^{-1}$ of an endomorphism along a `LinearIsometryEquiv`. -/
@[expose] def conjOp (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) : K →ₗ[ℂ] K :=
  e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap

theorem conjOp_def (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) :
    conjOp e A = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap := rfl

@[simp, grind =]
theorem conjOp_apply (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) (x : K) :
    conjOp e A x = e (A (e.symm x)) := rfl

@[simp]
theorem conjOp_zero (e : H ≃ₗᵢ[ℂ] K) : conjOp e (0 : H →ₗ[ℂ] H) = 0 :=
  LinearMap.ext fun _ ↦ by simp

@[simp]
theorem conjOp_one (e : H ≃ₗᵢ[ℂ] K) : conjOp e (1 : H →ₗ[ℂ] H) = 1 :=
  LinearMap.ext fun _ ↦ by simp

@[simp]
theorem conjOp_mul (e : H ≃ₗᵢ[ℂ] K) (A B : H →ₗ[ℂ] H) :
    conjOp e (A * B) = conjOp e A * conjOp e B := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem conjOp_symm_conjOp (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) :
    conjOp e.symm (conjOp e A) = A := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem conjOp_adjoint [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) :
    LinearMap.adjoint (conjOp e A) = conjOp e (LinearMap.adjoint A) := by
  rw [conjOp_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, LinearIsometryEquiv.symm_symm,
    LinearMap.comp_assoc, conjOp_def]

@[simp]
theorem trace_conjOp [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ K (conjOp e A) = LinearMap.trace ℂ H A := by
  have hid : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := LinearMap.ext fun _ ↦ by simp
  rw [conjOp_def, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hid, LinearMap.comp_id]

theorem isDensityOperator_conjOp_iff [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (ρ : H →ₗ[ℂ] H) :
    IsDensityOperator (conjOp e ρ) ↔ IsDensityOperator ρ := by
  rw [isDensityOperator_iff, isDensityOperator_iff, conjOp_def,
    LinearMap.isPositive_linearIsometryEquiv_conj_iff, ← conjOp_def, trace_conjOp]

/-- Conjugation of an operator family by a `LinearIsometryEquiv`. -/
@[expose] def conjUnitary {ι : Type*} (e : H ≃ₗᵢ[ℂ] K) (P : ι → (H →ₗ[ℂ] H)) : ι → (K →ₗ[ℂ] K) :=
  fun i ↦ conjOp e (P i)

theorem conjUnitary_def {ι : Type*} (e : H ≃ₗᵢ[ℂ] K) (P : ι → (H →ₗ[ℂ] H)) :
    conjUnitary e P = fun i ↦ conjOp e (P i) := rfl

@[simp, grind =]
theorem conjUnitary_apply {ι : Type*} (e : H ≃ₗᵢ[ℂ] K) (P : ι → (H →ₗ[ℂ] H)) (i : ι) :
    conjUnitary e P i = conjOp e (P i) := rfl

end ConjOp

/-- A finite family $P : \iota \to (H \to_{\mathbb{C}} H)$ of rank-one orthogonal projections
summing to $1$ with pairwise orthogonal ranges. -/
@[expose] def IsRankOnePMFamily {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (P : ι → (H →ₗ[ℂ] H)) : Prop :=
  (∀ i, IsStarProjection (P i)) ∧ (∀ i, Module.finrank ℂ (LinearMap.range (P i)) = 1) ∧
    (∀ ⦃i j⦄, i ≠ j → P i * P j = 0) ∧ (∑ i, P i = 1)

theorem isRankOnePMFamily_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (P : ι → (H →ₗ[ℂ] H)) :
    IsRankOnePMFamily P = ((∀ i, IsStarProjection (P i)) ∧
      (∀ i, Module.finrank ℂ (LinearMap.range (P i)) = 1) ∧
      (∀ ⦃i j⦄, i ≠ j → P i * P j = 0) ∧ (∑ i, P i = 1)) := rfl

@[simp, grind =]
theorem isRankOnePMFamily_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (P : ι → (H →ₗ[ℂ] H)) :
    IsRankOnePMFamily P ↔ (∀ i, IsStarProjection (P i)) ∧
      (∀ i, Module.finrank ℂ (LinearMap.range (P i)) = 1) ∧
      (∀ ⦃i j⦄, i ≠ j → P i * P j = 0) ∧ (∑ i, P i = 1) := Iff.rfl

section BasisAndFinsupp

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Rank-one projective measurement family $i \mapsto |b_i\rangle\langle b_i|$ from an
orthonormal basis. -/
@[expose] noncomputable def ofOrthonormalBasis (b : OrthonormalBasis ι ℂ H) : ι → (H →ₗ[ℂ] H) :=
  fun i ↦ (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H)

theorem ofOrthonormalBasis_def (b : OrthonormalBasis ι ℂ H) :
    ofOrthonormalBasis b = fun i ↦ (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := rfl

@[simp, grind =]
theorem ofOrthonormalBasis_apply (b : OrthonormalBasis ι ℂ H) (i : ι) :
    ofOrthonormalBasis b i = (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := rfl

/-- Conversion of a finite-indexed operator family to `Finsupp`. -/
@[expose] noncomputable def toFinsupp (P : ι → (H →ₗ[ℂ] H)) : ι →₀ (H →ₗ[ℂ] H) :=
  Finsupp.equivFunOnFinite.symm P

theorem toFinsupp_def (P : ι → (H →ₗ[ℂ] H)) : toFinsupp P = Finsupp.equivFunOnFinite.symm P := rfl

@[simp, grind =]
theorem toFinsupp_apply (P : ι → (H →ₗ[ℂ] H)) (i : ι) : toFinsupp P i = P i := rfl

end BasisAndFinsupp

section RankOnePMProps

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [Fintype ι]

lemma IsRankOnePMFamily.isStarProjection {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) (i : ι) : IsStarProjection (P i) := hP.1 i

lemma IsRankOnePMFamily.finrank_range_eq_one {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) (i : ι) : Module.finrank ℂ (LinearMap.range (P i)) = 1 := hP.2.1 i

lemma IsRankOnePMFamily.mul_eq_zero_of_ne {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) {i j : ι} (hij : i ≠ j) : P i * P j = 0 := hP.2.2.1 hij

lemma IsRankOnePMFamily.sum_eq_one {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) : ∑ i, P i = 1 := hP.2.2.2

lemma IsRankOnePMFamily.isPositive {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) (i : ι) : (P i).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP.isStarProjection i)).isPositive

lemma IsRankOnePMFamily.isSymmetric {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) (i : ι) : (P i).IsSymmetric := (hP.isPositive i).isSymmetric

private lemma isStarProjection_rankOne {u : H} (hu : ‖u‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp fun x y ↦ ?_⟩
  · simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    ring

omit [FiniteDimensional ℂ H] in
private lemma range_rankOne_eq_span {u : H} (hu : ‖u‖ = 1) :
    LinearMap.range (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) = ℂ ∙ u :=
  le_antisymm (fun _ ⟨_, hx⟩ ↦ hx ▸ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton u)))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨u, by
      simp [inner_self_eq_norm_sq_to_K, hu]⟩))

/-- Every rank-one orthogonal projection $P$ on $H$ equals $|u\rangle\langle u|$ for some unit
vector $u \in H$. -/
theorem exists_unit_eq_rankOne_of_isStarProjection_finrank_one {P : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hrank : Module.finrank ℂ (LinearMap.range P) = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ P = (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) := by
  have hne_bot : LinearMap.range P ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hrank; exact zero_ne_one hrank
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hspan : ℂ ∙ u = LinearMap.range P := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((LinearMap.range P).smul_mem _ hv_mem)))
    (by rw [finrank_span_singleton hu_ne, hrank])
  refine ⟨u, hu_norm, LinearMap.IsStarProjection.ext hP (isStarProjection_rankOne hu_norm) ?_⟩
  rw [range_rankOne_eq_span hu_norm, hspan]

/-- The index cardinality of a rank-one projective measurement family equals $\dim H$. -/
theorem IsRankOnePMFamily.card_eq_finrank {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) : Fintype.card ι = Module.finrank ℂ H := by
  have htr : ∀ i : ι, LinearMap.trace ℂ H (P i) = 1 := fun i ↦ by
    obtain ⟨u, hu, hPi⟩ := exists_unit_eq_rankOne_of_isStarProjection_finrank_one
      (hP.isStarProjection i) (hP.finrank_range_eq_one i)
    rw [hPi, trace_rankOne_self_eq_norm_sq, hu]; simp
  exact Nat.cast_injective (calc
    (Fintype.card ι : ℂ) = ∑ _ : ι, (1 : ℂ) := by simp
    _ = ∑ i : ι, LinearMap.trace ℂ H (P i) := Finset.sum_congr rfl fun i _ ↦ (htr i).symm
    _ = LinearMap.trace ℂ H (∑ i : ι, P i) := (map_sum (LinearMap.trace ℂ H) P _).symm
    _ = LinearMap.trace ℂ H (1 : H →ₗ[ℂ] H) := by rw [hP.sum_eq_one]
    _ = (Module.finrank ℂ H : ℂ) := LinearMap.trace_id ℂ H)

/-- Rank-one projectors of a finite orthonormal basis form a `IsRankOnePMFamily`. -/
theorem isRankOnePMFamily_ofOrthonormalBasis (b : OrthonormalBasis ι ℂ H) :
    IsRankOnePMFamily (ofOrthonormalBasis b) := by
  rw [isRankOnePMFamily_iff]
  refine ⟨fun i ↦ isStarProjection_rankOne (b.orthonormal.1 i), fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hne : b i ≠ 0 := b.toBasis.ne_zero i
    rw [ofOrthonormalBasis_apply, range_rankOne_eq_span (b.orthonormal.1 i),
      finrank_span_singleton hne]
  · exact LinearMap.ext fun x ↦ by simp [ofOrthonormalBasis_apply, b.orthonormal.2 hij]
  · refine LinearMap.ext fun x ↦ ?_
    have hframe := LinearMap.congr_fun (congrArg ContinuousLinearMap.toLinearMap
      (FiniteFrame.frameOp_orthonormalBasis b)) x
    rw [ContinuousLinearMap.coe_coe, FiniteFrame.frameOp_apply] at hframe; simpa using hframe

private lemma isRankOnePMFamily_conjUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (e : H ≃ₗᵢ[ℂ] K)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    IsRankOnePMFamily (conjUnitary e P) := by
  rw [isRankOnePMFamily_iff]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [IsIdempotentElem, conjUnitary_apply, ← conjOp_mul,
      (hP.isStarProjection i).isIdempotentElem.eq]
  · rw [LinearMap.isSelfAdjoint_iff', conjUnitary_apply, conjOp_adjoint,
      (LinearMap.isSelfAdjoint_iff'.mp (hP.isStarProjection i).isSelfAdjoint)]
  · have hrange : LinearMap.range (conjOp e (P i)) =
        (LinearMap.range (P i)).map e.toLinearMap := by
      rw [conjOp_def, LinearMap.range_comp, LinearMap.range_comp,
        LinearEquiv.range e.symm.toLinearEquiv, Submodule.map_top]
    rw [conjUnitary_apply, hrange, (Submodule.equivMapOfInjective e.toLinearMap e.injective
      (LinearMap.range (P i))).finrank_eq.symm, hP.finrank_range_eq_one i]
  · rw [conjUnitary_apply, conjUnitary_apply, ← conjOp_mul, hP.mul_eq_zero_of_ne hij, conjOp_zero]
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, conjUnitary_apply, conjOp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, hP.sum_eq_one]; simp

/-- Unitary conjugation preserves and reflects `IsRankOnePMFamily`. -/
theorem isRankOnePMFamily_conjUnitary_iff {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (e : H ≃ₗᵢ[ℂ] K) (P : ι → (H →ₗ[ℂ] H)) :
    IsRankOnePMFamily (conjUnitary e P) ↔ IsRankOnePMFamily P := by
  refine ⟨fun h ↦ ?_, isRankOnePMFamily_conjUnitary e⟩
  have hsymm : conjUnitary e.symm (conjUnitary e P) = P :=
    funext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  rw [← hsymm]; exact isRankOnePMFamily_conjUnitary e.symm h

/-- Bridge from `IsRankOnePMFamily` to `ProjectiveMeasurement.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_toFinsupp {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) : IsProjectiveMeasurement (toFinsupp P) := by
  rw [isProjectiveMeasurement_iff]
  refine ⟨fun i ↦ hP.isStarProjection i, fun i j hij ↦ hP.mul_eq_zero_of_ne hij, ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa using hP.sum_eq_one

/-- Rank-one sandwich identity: $P A P = \mathrm{Tr}(P A)\,P$. -/
theorem rankOne_sandwich_eq_trace_mul {P : H →ₗ[ℂ] H} (hP : IsStarProjection P)
    (hrank : Module.finrank ℂ (LinearMap.range P) = 1) (A : H →ₗ[ℂ] H) :
    P * A * P = LinearMap.trace ℂ H (P * A) • P := by
  obtain ⟨u, _, rfl⟩ := exists_unit_eq_rankOne_of_isStarProjection_finrank_one hP hrank
  rw [LinearMap.trace_mul_comm ℂ _ A, trace_mul_rankOne_self A u]
  exact LinearMap.ext fun _ ↦ by simp [smul_smul, mul_comm]

/-- Trace factorization for rank-one sandwiches:
$\mathrm{Tr}(\tau P \rho P) = \mathrm{Tr}(P \tau)\,\mathrm{Tr}(P \rho)$. -/
theorem trace_mul_rankOne_mul_rankOne {P : H →ₗ[ℂ] H} (hP : IsStarProjection P)
    (hrank : Module.finrank ℂ (LinearMap.range P) = 1) (τ ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (τ * (P * ρ * P)) =
      LinearMap.trace ℂ H (P * τ) * LinearMap.trace ℂ H (P * ρ) := by
  rw [rankOne_sandwich_eq_trace_mul hP hrank ρ, mul_smul_comm, map_smul, smul_eq_mul,
    LinearMap.trace_mul_comm ℂ τ P, mul_comm]

end RankOnePMProps

/-! ### Nonselective Projective Measurement Channel and Selective Procrustes Identity -/

section PMChannelAndProcrustes

/-- Nonselective projective measurement channel $\mathcal{P}[A] = \sum_i P_i A P_i$. -/
@[expose] def pmChannel {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ∑ i, P i * A * P i

theorem pmChannel_def {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) : pmChannel P A = ∑ i, P i * A * P i := rfl

@[simp, grind =]
theorem pmChannel_apply {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) (x : H) :
    pmChannel P A x = ∑ i, P i (A (P i x)) := by simp [pmChannel_def]

@[simp]
theorem pmChannel_zero {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) : pmChannel P (0 : H →ₗ[ℂ] H) = 0 := by simp [pmChannel_def]

theorem pmChannel_add {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (A B : H →ₗ[ℂ] H) :
    pmChannel P (A + B) = pmChannel P A + pmChannel P B := by
  simp [pmChannel_def, mul_add, add_mul, Finset.sum_add_distrib]

theorem pmChannel_smul {H ι : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (c : ℂ) (A : H →ₗ[ℂ] H) :
    pmChannel P (c • A) = c • pmChannel P A := by simp [pmChannel_def, Finset.smul_sum]

theorem pmChannel_conjUnitary {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype ι] (e : H ≃ₗᵢ[ℂ] K)
    (P : ι → (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) :
    pmChannel (conjUnitary e P) (conjOp e A) = conjOp e (pmChannel P A) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [pmChannel_apply, conjUnitary_apply, conjOp_apply, e.symm_apply_apply]
  rw [← map_sum]

section ChannelProps

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [Fintype ι]

/-- Positivity preservation of `pmChannel`. -/
theorem isPositive_pmChannel {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {A : H →ₗ[ℂ] H} (hA : A.IsPositive) : (pmChannel P A).IsPositive := by
  rw [pmChannel_def]
  refine LinearMap.isPositive_sum Finset.univ fun i _ ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [mul_apply_eq_comp]; rw [hP.isSymmetric i, hA.isSymmetric, ← hP.isSymmetric i]
  · simp only [mul_apply_eq_comp]; rw [hP.isSymmetric i]; exact hA.re_inner_nonneg_left (P i x)

/-- Trace preservation of `pmChannel`. -/
theorem trace_pmChannel {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    (A : H →ₗ[ℂ] H) : LinearMap.trace ℂ H (pmChannel P A) = LinearMap.trace ℂ H A := by
  rw [pmChannel_def, map_sum]
  have hterm : ∀ i : ι, LinearMap.trace ℂ H (P i * A * P i) = LinearMap.trace ℂ H (P i * A) :=
    fun i ↦ by
      rw [LinearMap.trace_mul_comm ℂ (P i * A) (P i), ← mul_assoc,
        (hP.isStarProjection i).isIdempotentElem.eq]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, ← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-- Preservation of density operators under `pmChannel`. -/
theorem isDensityOperator_pmChannel {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) : IsDensityOperator (pmChannel P ρ) :=
  ⟨isPositive_pmChannel hP hρ.isPositive, (trace_pmChannel hP ρ).trans hρ.trace_eq_one⟩

omit [FiniteDimensional ℂ H] in
/-- Trace symmetry of `pmChannel`:
$\mathrm{Tr}(\rho\,\mathcal{P}[\tau]) = \mathrm{Tr}(\tau\,\mathcal{P}[\rho])$. -/
theorem trace_mul_pmChannel_comm (P : ι → (H →ₗ[ℂ] H)) (ρ τ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (ρ * pmChannel P τ) = LinearMap.trace ℂ H (τ * pmChannel P ρ) := by
  simp only [pmChannel_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL : ρ * (P i * τ * P i) = (ρ * P i) * (τ * P i) := by noncomm_ring
  have hR : τ * (P i * ρ * P i) = (τ * P i) * (ρ * P i) := by noncomm_ring
  rw [hL, hR, LinearMap.trace_mul_comm]

/-- Born-product expansion:
$\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) =
  \sum_i \mathrm{Re}\,\mathrm{Tr}(P_i \tau)\,\mathrm{Re}\,\mathrm{Tr}(P_i \rho)$. -/
theorem re_trace_mul_pmChannel_eq_sum_mul {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (τ : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re =
      ∑ i, (LinearMap.trace ℂ H (P i * τ)).re * (LinearMap.trace ℂ H (P i * ρ)).re := by
  rw [pmChannel_def, Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_mul_rankOne_mul_rankOne (hP.isStarProjection i) (hP.finrank_range_eq_one i) τ ρ]
  have him : (LinearMap.trace ℂ H (P i * ρ)).im = 0 :=
    im_trace_mul_eq_zero_of_isPositive (hP.isPositive i) hρ
  simp [Complex.mul_re, him]

theorem re_trace_mul_pmChannel_nonneg {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {ρ τ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (hτ : τ.IsPositive) :
    0 ≤ (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re :=
  re_trace_mul_nonneg_of_isPositive hτ (isPositive_pmChannel hP hρ)

private lemma sum_re_trace_mul_eq_one {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ∑ i : ι, (LinearMap.trace ℂ H (P i * ρ)).re = 1 := by
  rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul, hP.sum_eq_one, one_mul,
    hρ.trace_eq_one, Complex.one_re]

theorem re_trace_mul_pmChannel_le_one {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤ 1 := by
  rw [re_trace_mul_pmChannel_eq_sum_mul hP hρ.isPositive τ]
  have hwτ : ∀ i : ι, 0 ≤ (LinearMap.trace ℂ H (P i * τ)).re :=
    fun i ↦ re_trace_mul_nonneg_of_isPositive (hP.isPositive i) hτ.isPositive
  have hwρ : ∀ i : ι, 0 ≤ (LinearMap.trace ℂ H (P i * ρ)).re :=
    fun i ↦ re_trace_mul_nonneg_of_isPositive (hP.isPositive i) hρ.isPositive
  have hle_one : ∀ i : ι, (LinearMap.trace ℂ H (P i * τ)).re ≤ 1 := fun i ↦ by
    rw [← sum_re_trace_mul_eq_one hP hτ]
    exact Finset.single_le_sum (fun j _ ↦ hwτ j) (Finset.mem_univ i)
  calc
    ∑ i : ι, (LinearMap.trace ℂ H (P i * τ)).re * (LinearMap.trace ℂ H (P i * ρ)).re
        ≤ ∑ i : ι, 1 * (LinearMap.trace ℂ H (P i * ρ)).re :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_one i) (hwρ i)
    _ = 1 := by simpa using sum_re_trace_mul_eq_one hP hρ

end ChannelProps

section FrobeniusAndProcrustes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Squared Hilbert–Schmidt (Frobenius) norm $\|A\|_F^2 = \mathrm{Re}\,\mathrm{Tr}(A A^\dagger)$,
factored onto `TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
noncomputable def frobeniusNormSq (A : H →ₗ[ℂ] H) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H A ^ 2

theorem frobeniusNormSq_def (A : H →ₗ[ℂ] H) :
    frobeniusNormSq A = (LinearMap.trace ℂ H (A * LinearMap.adjoint A)).re := by
  have hsq :
      ((TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H A ^ 2 : ℝ) : ℂ) =
        LinearMap.trace ℂ H (A * LinearMap.adjoint A) := by
    have h1 := congrArg ((↑) : ℝ → ℂ)
      (TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (stdOrthonormalBasis ℂ H) A)
    have h2 := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq A (stdOrthonormalBasis ℂ H)
    simp only [← Module.End.mul_eq_comp, LinearMap.trace_mul_comm] at h2
    exact h1.trans (by simpa [Complex.ofReal_sum] using h2.symm)
  rw [frobeniusNormSq, ← hsq, Complex.ofReal_re]

@[simp, grind =]
theorem frobeniusNormSq_zero : frobeniusNormSq (0 : H →ₗ[ℂ] H) = 0 := by simp [frobeniusNormSq_def]

@[simp, grind =]
theorem frobeniusNormSq_adjoint (A : H →ₗ[ℂ] H) :
    frobeniusNormSq (LinearMap.adjoint A) = frobeniusNormSq A := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, LinearMap.adjoint_adjoint,
    LinearMap.trace_mul_comm]

theorem frobeniusNormSq_nonneg (A : H →ₗ[ℂ] H) : 0 ≤ frobeniusNormSq A :=
  sq_nonneg _

/-- Frobenius expansion against a rank-one orthogonal projection:
$\|\tau - P\|_F^2 = \|\tau\|_F^2 + 1 - 2\,\mathrm{Re}\,\mathrm{Tr}(\tau P)$. -/
theorem frobeniusNormSq_sub_rankOne_proj {P : H →ₗ[ℂ] H} (hP : IsStarProjection P)
    (hrank : Module.finrank ℂ (LinearMap.range P) = 1) (τ : H →ₗ[ℂ] H) :
    frobeniusNormSq (τ - P) =
      frobeniusNormSq τ + 1 - 2 * (LinearMap.trace ℂ H (τ * P)).re := by
  have hPadj : LinearMap.adjoint P = P := LinearMap.isSelfAdjoint_iff'.mp hP.isSelfAdjoint
  have hPidem : P * P = P := hP.isIdempotentElem.eq
  have hPtr : LinearMap.trace ℂ H P = 1 := by
    obtain ⟨u, hu, rfl⟩ := exists_unit_eq_rankOne_of_isStarProjection_finrank_one hP hrank
    rw [trace_rankOne_self_eq_norm_sq, hu]; simp
  have hexpand : (τ - P) * LinearMap.adjoint (τ - P) =
      τ * LinearMap.adjoint τ - τ * P - LinearMap.adjoint (τ * P) + P := by
    change (τ - P) * star (τ - P) = τ * star τ - τ * P - star (τ * P) + P
    rw [star_sub, star_mul, LinearMap.star_eq_adjoint P, hPadj]
    noncomm_ring [hPidem]
  rw [frobeniusNormSq_def, hexpand, map_add, map_sub, map_sub, LinearMap.trace_adjoint, hPtr,
    Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.conj_re, Complex.one_re,
    frobeniusNormSq_def]
  ring

/-- Selective Procrustes identity:
$\sum_i \mathrm{Re}\,\mathrm{Tr}(P_i \rho)\,\|\tau - P_i\|_F^2 =
  \|\tau\|_F^2 + 1 - 2\,\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho])$. -/
theorem sum_born_mul_frobeniusNormSq_sub {ι : Type*} [Fintype ι] {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (τ : H →ₗ[ℂ] H) :
    ∑ i, (LinearMap.trace ℂ H (P i * ρ)).re * frobeniusNormSq (τ - P i) =
      frobeniusNormSq τ + 1 - 2 * (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re := by
  have hterm : ∀ i : ι, (LinearMap.trace ℂ H (P i * ρ)).re * frobeniusNormSq (τ - P i) =
      (LinearMap.trace ℂ H (P i * ρ)).re * (frobeniusNormSq τ + 1) -
        2 * ((LinearMap.trace ℂ H (P i * τ)).re * (LinearMap.trace ℂ H (P i * ρ)).re) :=
    fun i ↦ by
      rw [frobeniusNormSq_sub_rankOne_proj (hP.isStarProjection i) (hP.finrank_range_eq_one i) τ,
        LinearMap.trace_mul_comm ℂ τ (P i)]
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_re_trace_mul_eq_one hP hρ, one_mul, ← Finset.mul_sum,
    re_trace_mul_pmChannel_eq_sum_mul hP hρ.isPositive τ]

end FrobeniusAndProcrustes

end PMChannelAndProcrustes

/-! ### Subspace Support, Operator Restriction/Lifting, and Aligned Extension -/

section SubspaceRestrictionAndExtension

/-- An operator $\rho : H \to_{\mathbb{C}} H$ is supported on $\mathcal{S} \le H$ if $\rho$
vanishes on $\mathcal{S}^\perp$. -/
@[expose] def IsSupportedOnSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (ρ : H →ₗ[ℂ] H) : Prop :=
  ∀ v ∈ Sᗮ, ρ v = 0

theorem isSupportedOnSubspace_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (ρ : H →ₗ[ℂ] H) :
    IsSupportedOnSubspace S ρ = ∀ v ∈ Sᗮ, ρ v = 0 := rfl

@[simp, grind =]
theorem isSupportedOnSubspace_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (ρ : H →ₗ[ℂ] H) :
    IsSupportedOnSubspace S ρ ↔ ∀ v ∈ Sᗮ, ρ v = 0 := Iff.rfl

section SupportProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma IsSupportedOnSubspace.apply_eq_zero_of_mem_orthogonal {S : Submodule ℂ H}
    {ρ : H →ₗ[ℂ] H} (h : IsSupportedOnSubspace S ρ) {v : H} (hv : v ∈ Sᗮ) : ρ v = 0 := h v hv

theorem IsSupportedOnSubspace.comp_starProjection_eq {S : Submodule ℂ H}
    [S.HasOrthogonalProjection] {ρ : H →ₗ[ℂ] H} (h : IsSupportedOnSubspace S ρ) :
    ρ ∘ₗ S.starProjection.toLinearMap = ρ := by
  refine LinearMap.ext fun x ↦ ?_
  have hsub := h.apply_eq_zero_of_mem_orthogonal (S.sub_starProjection_mem_orthogonal x)
  rw [map_sub] at hsub; exact (sub_eq_zero.mp hsub).symm

theorem IsSupportedOnSubspace.apply_mem_of_isSymmetric [FiniteDimensional ℂ H]
    {S : Submodule ℂ H} {ρ : H →ₗ[ℂ] H} (h : IsSupportedOnSubspace S ρ)
    (hρ : ρ.IsSymmetric) (x : H) : ρ x ∈ S := by
  rw [← S.orthogonal_orthogonal]
  intro w hw; rw [← hρ w x, h.apply_eq_zero_of_mem_orthogonal hw, inner_zero_left]

theorem isSupportedOnSubspace_top (ρ : H →ₗ[ℂ] H) :
    IsSupportedOnSubspace (⊤ : Submodule ℂ H) ρ := by
  intro v hv; rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv; simp [hv]

theorem isSupportedOnSubspace_rankOne {S : Submodule ℂ H} {u : H} (hu : u ∈ S) :
    IsSupportedOnSubspace S (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) := by
  intro v hv; simp [hv u hu]

theorem isSupportedOnSubspace_conjOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (e : H ≃ₗᵢ[ℂ] K) {S : Submodule ℂ H} {ρ : H →ₗ[ℂ] H}
    (h : IsSupportedOnSubspace S ρ) :
    IsSupportedOnSubspace (S.map e.toLinearMap) (conjOp e ρ) := by
  intro v hv
  have hv' : e.symm v ∈ Sᗮ := fun u hu ↦ by
    have hinner := hv (e u) (Submodule.mem_map_of_mem hu)
    rw [← e.apply_symm_apply v, e.inner_map_map] at hinner; exact hinner
  simp [h.apply_eq_zero_of_mem_orthogonal hv']

end SupportProps

section RestrictAndLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compression $\rho|_{\mathcal{S}} = j_{\mathcal{S}}^\dagger \circ \rho \circ j_{\mathcal{S}}$
to a subspace $\mathcal{S} \le H$. -/
@[expose] noncomputable def restrictSubmodule (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (ρ : H →ₗ[ℂ] H) : S →ₗ[ℂ] S :=
  S.orthogonalProjectionOnto.toLinearMap ∘ₗ ρ ∘ₗ S.subtype

theorem restrictSubmodule_def (S : Submodule ℂ H) [S.HasOrthogonalProjection] (ρ : H →ₗ[ℂ] H) :
    restrictSubmodule S ρ = S.orthogonalProjectionOnto.toLinearMap ∘ₗ ρ ∘ₗ S.subtype := rfl

@[simp, grind =]
theorem restrictSubmodule_apply (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (ρ : H →ₗ[ℂ] H) (x : S) : restrictSubmodule S ρ x = S.orthogonalProjectionOnto (ρ x) := rfl

@[simp] theorem restrictSubmodule_zero (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
    restrictSubmodule S (0 : H →ₗ[ℂ] H) = 0 := LinearMap.ext fun _ ↦ by simp

theorem inner_restrictSubmodule (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (ρ : H →ₗ[ℂ] H) (x y : S) : ⟪x, restrictSubmodule S ρ y⟫_ℂ = ⟪(x : H), ρ y⟫_ℂ :=
  S.inner_orthogonalProjectionOnto_eq_of_mem_left x (ρ y)

theorem isPositive_restrictSubmodule (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) : (restrictSubmodule S ρ).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [← inner_conj_symm (𝕜 := ℂ) ((restrictSubmodule S ρ) x) y, inner_restrictSubmodule]
    have hsym : starRingEnd ℂ ⟪(y : H), ρ (x : H)⟫_ℂ = ⟪ρ (x : H), (y : H)⟫_ℂ :=
      inner_conj_symm _ _
    rw [hsym, hρ.isSymmetric, inner_restrictSubmodule]
  · rw [inner_re_symm, inner_restrictSubmodule, inner_re_symm]
    exact hρ.re_inner_nonneg_left x

theorem trace_restrictSubmodule [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {ρ : H →ₗ[ℂ] H} (hsupp : IsSupportedOnSubspace S ρ) :
    LinearMap.trace ℂ S (restrictSubmodule S ρ) = LinearMap.trace ℂ H ρ := by
  have h1 : restrictSubmodule S ρ =
      (S.orthogonalProjectionOnto.toLinearMap ∘ₗ ρ) ∘ₗ S.subtype := LinearMap.ext fun _ ↦ rfl
  have h2 : S.subtype ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ ρ) =
      S.starProjection.toLinearMap ∘ₗ ρ := LinearMap.ext fun _ ↦ rfl
  rw [h1, LinearMap.trace_comp_comm', h2, LinearMap.trace_comp_comm',
    hsupp.comp_starProjection_eq]

theorem isDensityOperator_restrictSubmodule [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hsupp : IsSupportedOnSubspace S ρ) :
    IsDensityOperator (restrictSubmodule S ρ) :=
  ⟨isPositive_restrictSubmodule S hρ.isPositive,
    (trace_restrictSubmodule S hsupp).trans hρ.trace_eq_one⟩

/-- Zero-extension $\sigma \mapsto j_{\mathcal{S}} \circ \sigma \circ j_{\mathcal{S}}^\dagger$
from $\mathcal{S}$ to $H$. -/
@[expose] noncomputable def liftSubmodule (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (σ : S →ₗ[ℂ] S) : H →ₗ[ℂ] H :=
  S.subtype ∘ₗ σ ∘ₗ S.orthogonalProjectionOnto.toLinearMap

theorem liftSubmodule_def (S : Submodule ℂ H) [S.HasOrthogonalProjection] (σ : S →ₗ[ℂ] S) :
    liftSubmodule S σ = S.subtype ∘ₗ σ ∘ₗ S.orthogonalProjectionOnto.toLinearMap := rfl

@[simp, grind =]
theorem liftSubmodule_apply (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (σ : S →ₗ[ℂ] S) (x : H) : liftSubmodule S σ x = (σ (S.orthogonalProjectionOnto x) : H) := rfl

@[simp] theorem liftSubmodule_zero (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
    liftSubmodule S (0 : S →ₗ[ℂ] S) = 0 := LinearMap.ext fun _ ↦ by simp

@[simp] theorem liftSubmodule_one (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
    liftSubmodule S (1 : S →ₗ[ℂ] S) = S.starProjection.toLinearMap := LinearMap.ext fun _ ↦ rfl

theorem liftSubmodule_mul (S : Submodule ℂ H) [S.HasOrthogonalProjection] (σ₁ σ₂ : S →ₗ[ℂ] S) :
    liftSubmodule S σ₁ * liftSubmodule S σ₂ = liftSubmodule S (σ₁ * σ₂) :=
  LinearMap.ext fun _ ↦ by simp

theorem liftSubmodule_restrictSubmodule [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) (hsupp : IsSupportedOnSubspace S ρ) :
    liftSubmodule S (restrictSubmodule S ρ) = ρ := by
  refine LinearMap.ext fun x ↦ ?_
  have hproj : ρ (S.starProjection x) = ρ x := LinearMap.congr_fun hsupp.comp_starProjection_eq x
  have hmem : ρ x ∈ S := hsupp.apply_mem_of_isSymmetric hρ x
  calc
    liftSubmodule S (restrictSubmodule S ρ) x = S.starProjection (ρ (S.starProjection x)) := rfl
    _ = S.starProjection (ρ x) := by rw [hproj]
    _ = ρ x := S.starProjection_eq_self_iff.mpr hmem

theorem trace_mul_liftSubmodule [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (τ : H →ₗ[ℂ] H) (σ : S →ₗ[ℂ] S) :
    LinearMap.trace ℂ H (τ * liftSubmodule S σ) =
      LinearMap.trace ℂ S (restrictSubmodule S τ * σ) := by
  have h1 : τ * liftSubmodule S σ =
      (τ ∘ₗ S.subtype ∘ₗ σ) ∘ₗ S.orthogonalProjectionOnto.toLinearMap := LinearMap.ext fun _ ↦ rfl
  have h2 : restrictSubmodule S τ * σ =
      S.orthogonalProjectionOnto.toLinearMap ∘ₗ (τ ∘ₗ S.subtype ∘ₗ σ) := LinearMap.ext fun _ ↦ rfl
  rw [h1, h2, LinearMap.trace_comp_comm']

end RestrictAndLift

section AlignedExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma adjoint_subtype_eq (S : Submodule ℂ H) :
    LinearMap.adjoint S.subtype = S.orthogonalProjectionOnto.toLinearMap := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  change ⟪S.orthogonalProjectionOnto x, y⟫_ℂ = ⟪x, (y : H)⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (S.orthogonalProjectionOnto x) y,
    S.inner_orthogonalProjectionOnto_eq_of_mem_left y x, inner_conj_symm]

private lemma liftSubmodule_adjoint (S : Submodule ℂ H) (σ : S →ₗ[ℂ] S) :
    LinearMap.adjoint (liftSubmodule S σ) = liftSubmodule S (LinearMap.adjoint σ) := by
  rw [liftSubmodule_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    adjoint_subtype_eq, ← adjoint_subtype_eq, LinearMap.adjoint_adjoint, adjoint_subtype_eq,
    LinearMap.comp_assoc, liftSubmodule_def]

private lemma liftSubmodule_mul_orthogonal (S : Submodule ℂ H)
    (σ₁ : S →ₗ[ℂ] S) (σ₂ : Sᗮ →ₗ[ℂ] Sᗮ) :
    liftSubmodule S σ₁ * liftSubmodule Sᗮ σ₂ = 0 :=
  LinearMap.ext fun _ ↦ by
    simp [S.orthogonalProjectionOnto_apply_of_mem_orthogonal (Sᗮ.coe_mem _)]

private lemma liftSubmodule_orthogonal_mul (S : Submodule ℂ H)
    (σ₁ : S →ₗ[ℂ] S) (σ₂ : Sᗮ →ₗ[ℂ] Sᗮ) :
    liftSubmodule Sᗮ σ₂ * liftSubmodule S σ₁ = 0 :=
  LinearMap.ext fun x ↦ by
    have hx : (σ₁ (S.orthogonalProjectionOnto x) : H) ∈ Sᗮᗮ :=
      S.le_orthogonal_orthogonal (S.coe_mem _)
    simp [Sᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]

/-- Aligned extension of a rank-one PM family on $\mathcal{S}$ by the standard basis PM on
$\mathcal{S}^\perp$ to a rank-one PM family on $H$. -/
@[expose] noncomputable def subspaceExtendPM (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)) :
    Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H) :=
  fun k ↦ Sum.elim (fun i ↦ liftSubmodule S (Q i))
    (fun j ↦ liftSubmodule Sᗮ (ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ) j))
    ((finSumFinEquiv.trans
      (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k)

theorem subspaceExtendPM_def (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)) :
    subspaceExtendPM S Q = fun k ↦ Sum.elim (fun i ↦ liftSubmodule S (Q i))
      (fun j ↦ liftSubmodule Sᗮ (ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ) j))
      ((finSumFinEquiv.trans
        (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k) := rfl

@[simp, grind =]
theorem subspaceExtendPM_apply (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)) (k : Fin (Module.finrank ℂ H)) :
    subspaceExtendPM S Q k = Sum.elim (fun i ↦ liftSubmodule S (Q i))
      (fun j ↦ liftSubmodule Sᗮ (ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ) j))
      ((finSumFinEquiv.trans
        (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k) := rfl

private lemma isStarProjection_liftSubmodule {U : Submodule ℂ H} {T : U →ₗ[ℂ] U}
    (hT : IsStarProjection T) : IsStarProjection (liftSubmodule U T) := by
  refine ⟨?_, ?_⟩
  · change liftSubmodule U T * liftSubmodule U T = liftSubmodule U T
    rw [liftSubmodule_mul, hT.isIdempotentElem.eq]
  · rw [LinearMap.isSelfAdjoint_iff', liftSubmodule_adjoint,
      (LinearMap.isSelfAdjoint_iff'.mp hT.isSelfAdjoint)]

private lemma finrank_range_liftSubmodule {U : Submodule ℂ H} (T : U →ₗ[ℂ] U) :
    Module.finrank ℂ (LinearMap.range (liftSubmodule U T)) =
      Module.finrank ℂ (LinearMap.range T) := by
  have hproj : LinearMap.range U.orthogonalProjectionOnto.toLinearMap = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ ⟨(y : H), Subtype.ext (U.starProjection_eq_self_iff.mpr y.property)⟩
  have hrange : LinearMap.range (liftSubmodule U T) = (LinearMap.range T).map U.subtype := by
    rw [liftSubmodule_def, LinearMap.range_comp, LinearMap.range_comp, hproj, Submodule.map_top]
  rw [hrange, (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (LinearMap.range T)).finrank_eq.symm]

theorem isRankOnePMFamily_subspaceExtendPM (S : Submodule ℂ H)
    {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) :
    IsRankOnePMFamily (subspaceExtendPM S Q) := by
  let R := ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ)
  have hR : IsRankOnePMFamily R := isRankOnePMFamily_ofOrthonormalBasis _
  let e := finSumFinEquiv.trans
    (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv
  rw [isRankOnePMFamily_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, ?_⟩
  · rcases h : e.symm k with i | j
    · rw [subspaceExtendPM_apply, h, Sum.elim_inl]; exact isStarProjection_liftSubmodule (hQ.1 i)
    · rw [subspaceExtendPM_apply, h, Sum.elim_inr]; exact isStarProjection_liftSubmodule (hR.1 j)
  · rcases h : e.symm k with i | j
    · rw [subspaceExtendPM_apply, h, Sum.elim_inl, finrank_range_liftSubmodule, hQ.2.1 i]
    · rw [subspaceExtendPM_apply, h, Sum.elim_inr, finrank_range_liftSubmodule, hR.2.1 j]
  · have hne : e.symm k₁ ≠ e.symm k₂ := fun heq ↦ hk (e.symm.injective heq)
    simp only [subspaceExtendPM_apply]
    rcases h₁ : e.symm k₁ with i₁ | j₁ <;> rcases h₂ : e.symm k₂ with i₂ | j₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [liftSubmodule_mul, hQ.mul_eq_zero_of_ne (fun heq ↦ hne (by simp [h₁, h₂, heq])),
        liftSubmodule_zero]
    · exact liftSubmodule_mul_orthogonal S _ _
    · exact liftSubmodule_orthogonal_mul S _ _
    · rw [liftSubmodule_mul, hR.mul_eq_zero_of_ne (fun heq ↦ hne (by simp [h₁, h₂, heq])),
        liftSubmodule_zero]
  · simp only [subspaceExtendPM_apply]
    rw [Fintype.sum_equiv e.symm _
      (Sum.elim (fun i ↦ liftSubmodule S (Q i)) (fun j ↦ liftSubmodule Sᗮ (R j)))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum1 : ∑ i, liftSubmodule S (Q i) = S.starProjection.toLinearMap :=
      LinearMap.ext fun _ ↦ by simp [← liftSubmodule_one S, ← hQ.sum_eq_one]
    have hsum2 : ∑ j, liftSubmodule Sᗮ (R j) = Sᗮ.starProjection.toLinearMap :=
      LinearMap.ext fun _ ↦ by simp [← liftSubmodule_one Sᗮ, ← hR.sum_eq_one]
    rw [hsum1, hsum2]; exact LinearMap.ext S.starProjection_add_starProjection_orthogonal

private lemma liftSubmodule_sandwich (U : Submodule ℂ H) (T : U →ₗ[ℂ] U) (A : H →ₗ[ℂ] H) :
    liftSubmodule U T * A * liftSubmodule U T = liftSubmodule U (T * restrictSubmodule U A * T) :=
  LinearMap.ext fun _ ↦ rfl

theorem re_trace_mul_pmChannel_subspaceExtendPM (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)) {ρ : H →ₗ[ℂ] H}
    (hsupp : IsSupportedOnSubspace S ρ) (τ : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (τ * pmChannel (subspaceExtendPM S Q) ρ)).re =
      (LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re := by
  let R := ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ)
  let e := finSumFinEquiv.trans
    (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv
  have hperp : restrictSubmodule Sᗮ ρ = 0 :=
    LinearMap.ext fun y ↦ by simp [hsupp.apply_eq_zero_of_mem_orthogonal y.property]
  have hpm : pmChannel (subspaceExtendPM S Q) ρ =
      liftSubmodule S (pmChannel Q (restrictSubmodule S ρ)) := by
    rw [pmChannel_def, Fintype.sum_equiv e.symm _
      (Sum.elim (fun i ↦ liftSubmodule S (Q i) * ρ * liftSubmodule S (Q i))
        (fun j ↦ liftSubmodule Sᗮ (R j) * ρ * liftSubmodule Sᗮ (R j)))
      (fun k ↦ by simp only [subspaceExtendPM_apply]; cases e.symm k <;> rfl),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i, liftSubmodule S (Q i) * ρ * liftSubmodule S (Q i) =
        liftSubmodule S (pmChannel Q (restrictSubmodule S ρ)) :=
      LinearMap.ext fun _ ↦ by simp [liftSubmodule_sandwich, pmChannel_def]
    have h2 : ∑ j, liftSubmodule Sᗮ (R j) * ρ * liftSubmodule Sᗮ (R j) = 0 :=
      LinearMap.ext fun _ ↦ by simp [liftSubmodule_sandwich, hperp]
    rw [h1, h2, add_zero]
  rw [hpm, trace_mul_liftSubmodule]

end AlignedExtension

end SubspaceRestrictionAndExtension

/-! ### Ambient and Subspace Measurement Optima, Unitary Invariance, and Base Cases -/

/-- Maximum expected overlap $\sup_{\mathcal{P}} \mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho])$
over all rank-one projective measurement families $\mathcal{P}$ on $H$. -/
@[expose] noncomputable def ambientPMOpt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  sSup { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
    IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re }

theorem ambientPMOpt_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ τ : H →ₗ[ℂ] H) :
    ambientPMOpt H ρ τ = sSup { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re } := rfl

/-- Maximum expected overlap $\sup_{\mathcal{Q}}
\mathrm{Re}\,\mathrm{Tr}(\tau|_{\mathcal{S}}\,\mathcal{Q}[\rho|_{\mathcal{S}}])$ over all
rank-one projective measurement families $\mathcal{Q}$ on $\mathcal{S} \le H$. -/
@[expose] noncomputable def subspacePMOpt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  sSup { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
    IsRankOnePMFamily Q ∧
      r = (LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re }

theorem subspacePMOpt_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) :
    subspacePMOpt H S ρ τ = sSup { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
      IsRankOnePMFamily Q ∧
        r = (LinearMap.trace ℂ S
          (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } := rfl

private def topSubmoduleEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (⊤ : Submodule ℂ H) ≃ₗᵢ[ℂ] H where
  toLinearEquiv := Submodule.topEquiv
  norm_map' _ := rfl

section SubspaceAndAmbientOptima

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem subspacePMOpt_eq_ambientPMOpt_restrictSubmodule (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) :
    subspacePMOpt H S ρ τ = ambientPMOpt S (restrictSubmodule S ρ) (restrictSubmodule S τ) := rfl

private lemma nonempty_ambientPMOpt_set (ρ τ : H →ₗ[ℂ] H) :
    { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re }.Nonempty :=
  ⟨_, ofOrthonormalBasis (stdOrthonormalBasis ℂ H), isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩

private lemma norm_inner_self_le_opNorm {u : H} (hu : ‖u‖ = 1) (A : H →ₗ[ℂ] H) :
    ‖⟪u, A u⟫_ℂ‖ ≤ ‖A.toContinuousLinearMap‖ := by
  calc
    ‖⟪u, A u⟫_ℂ‖ ≤ ‖u‖ * ‖A u‖ := norm_inner_le_norm u (A u)
    _ = ‖A.toContinuousLinearMap u‖ := by simp [hu]
    _ ≤ ‖A.toContinuousLinearMap‖ * ‖u‖ := A.toContinuousLinearMap.le_opNorm u
    _ = ‖A.toContinuousLinearMap‖ := by simp [hu]

theorem bddAbove_ambientPMOpt_set (ρ τ : H →ₗ[ℂ] H) :
    BddAbove { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re } := by
  refine ⟨(Module.finrank ℂ H : ℝ) * (‖τ.toContinuousLinearMap‖ * ‖ρ.toContinuousLinearMap‖), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [pmChannel_def, Finset.mul_sum, map_sum, Complex.re_sum]
  have hterm : ∀ i : Fin (Module.finrank ℂ H),
      (LinearMap.trace ℂ H (τ * (P i * ρ * P i))).re ≤
        ‖τ.toContinuousLinearMap‖ * ‖ρ.toContinuousLinearMap‖ := fun i ↦ by
    obtain ⟨u, hu, hPi⟩ := exists_unit_eq_rankOne_of_isStarProjection_finrank_one
      (hP.isStarProjection i) (hP.finrank_range_eq_one i)
    rw [trace_mul_rankOne_mul_rankOne (hP.isStarProjection i) (hP.finrank_range_eq_one i) τ ρ,
      hPi, LinearMap.trace_mul_comm ℂ _ τ, LinearMap.trace_mul_comm ℂ _ ρ,
      trace_mul_rankOne_self τ u, trace_mul_rankOne_self ρ u]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul (norm_inner_self_le_opNorm hu τ) (norm_inner_self_le_opNorm hu ρ)
      (norm_nonneg _) (norm_nonneg _)
  calc
    ∑ i : Fin (Module.finrank ℂ H), (LinearMap.trace ℂ H (τ * (P i * ρ * P i))).re
        ≤ ∑ _ : Fin (Module.finrank ℂ H),
            ‖τ.toContinuousLinearMap‖ * ‖ρ.toContinuousLinearMap‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Module.finrank ℂ H : ℝ) * (‖τ.toContinuousLinearMap‖ * ‖ρ.toContinuousLinearMap‖) := by
          simp

theorem bddAbove_subspacePMOpt_set (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) :
    BddAbove { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
      IsRankOnePMFamily Q ∧
        r = (LinearMap.trace ℂ S
          (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } :=
  bddAbove_ambientPMOpt_set (restrictSubmodule S ρ) (restrictSubmodule S τ)

private lemma ambientPMOpt_eq_zero_of_forall {ρ τ : H →ₗ[ℂ] H}
    (h : ∀ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re = 0) :
    ambientPMOpt H ρ τ = 0 := by
  have hset : { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re } = {0} := by
    ext r; simp only [h, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦
      ⟨ofOrthonormalBasis (stdOrthonormalBasis ℂ H), isRankOnePMFamily_ofOrthonormalBasis _, hr⟩⟩
  rw [ambientPMOpt_def, hset, csSup_singleton]

@[simp, grind =]
theorem ambientPMOpt_zero_left (τ : H →ₗ[ℂ] H) : ambientPMOpt H 0 τ = 0 :=
  ambientPMOpt_eq_zero_of_forall fun _ ↦ by simp

@[simp, grind =]
theorem ambientPMOpt_zero_right (ρ : H →ₗ[ℂ] H) : ambientPMOpt H ρ 0 = 0 :=
  ambientPMOpt_eq_zero_of_forall fun _ ↦ by simp

@[simp, grind =] theorem subspacePMOpt_zero_left (S : Submodule ℂ H) (τ : H →ₗ[ℂ] H) :
    subspacePMOpt H S 0 τ = 0 := by
  rw [subspacePMOpt_eq_ambientPMOpt_restrictSubmodule, restrictSubmodule_zero,
    ambientPMOpt_zero_left]

@[simp, grind =] theorem subspacePMOpt_zero_right (S : Submodule ℂ H) (ρ : H →ₗ[ℂ] H) :
    subspacePMOpt H S ρ 0 = 0 := by
  rw [subspacePMOpt_eq_ambientPMOpt_restrictSubmodule, restrictSubmodule_zero,
    ambientPMOpt_zero_right]

theorem re_trace_mul_pmChannel_le_ambientPMOpt {ι : Type*} [Fintype ι]
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) (ρ τ : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤ ambientPMOpt H ρ τ := by
  let e := Fintype.equivFinOfCardEq hP.card_eq_finrank
  let P' : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H) := fun k ↦ P (e.symm k)
  have hP' : IsRankOnePMFamily P' := by
    rw [isRankOnePMFamily_iff]
    refine ⟨fun k ↦ hP.isStarProjection _, fun k ↦ hP.finrank_range_eq_one _,
      fun k₁ k₂ hk ↦ hP.mul_eq_zero_of_ne (fun heq ↦ hk (e.symm.injective heq)), ?_⟩
    rw [Fintype.sum_equiv e.symm _ P (fun _ ↦ rfl)]; exact hP.sum_eq_one
  have hpm : pmChannel P' ρ = pmChannel P ρ := by
    rw [pmChannel_def, pmChannel_def, Fintype.sum_equiv e.symm _ (fun i ↦ P i * ρ * P i)
      (fun _ ↦ rfl)]
  rw [ambientPMOpt_def, ← hpm]
  exact le_csSup (bddAbove_ambientPMOpt_set ρ τ) ⟨P', hP', rfl⟩

theorem re_trace_mul_pmChannel_le_subspacePMOpt {ι : Type*} [Fintype ι] (S : Submodule ℂ H)
    {Q : ι → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) (ρ τ : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re ≤
      subspacePMOpt H S ρ τ :=
  re_trace_mul_pmChannel_le_ambientPMOpt hQ (restrictSubmodule S ρ) (restrictSubmodule S τ)

theorem ambientPMOpt_nonneg {ρ τ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (hτ : τ.IsPositive) :
    0 ≤ ambientPMOpt H ρ τ := by
  let P₀ := ofOrthonormalBasis (stdOrthonormalBasis ℂ H)
  have hP₀ : IsRankOnePMFamily P₀ := isRankOnePMFamily_ofOrthonormalBasis _
  exact (re_trace_mul_pmChannel_nonneg hP₀ hρ hτ).trans
    (re_trace_mul_pmChannel_le_ambientPMOpt hP₀ ρ τ)

theorem ambientPMOpt_le_one {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ) : ambientPMOpt H ρ τ ≤ 1 := by
  rw [ambientPMOpt_def]
  refine csSup_le (nonempty_ambientPMOpt_set ρ τ) ?_
  rintro _ ⟨P, hP, rfl⟩; exact re_trace_mul_pmChannel_le_one hP hρ hτ

theorem subspacePMOpt_nonneg (S : Submodule ℂ H) {ρ τ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (hτ : τ.IsPositive) : 0 ≤ subspacePMOpt H S ρ τ :=
  ambientPMOpt_nonneg (isPositive_restrictSubmodule S hρ) (isPositive_restrictSubmodule S hτ)

theorem subspacePMOpt_le_one (S : Submodule ℂ H) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    subspacePMOpt H S ρ τ ≤ 1 :=
  ambientPMOpt_le_one (isDensityOperator_restrictSubmodule S hρ hρ_supp)
    (isDensityOperator_restrictSubmodule S hτ hτ_supp)

theorem subspacePMOpt_le_ambientPMOpt (S : Submodule ℂ H) (hdim : 1 ≤ Module.finrank ℂ S)
    {ρ : H →ₗ[ℂ] H} (hsupp : IsSupportedOnSubspace S ρ) (τ : H →ₗ[ℂ] H) :
    subspacePMOpt H S ρ τ ≤ ambientPMOpt H ρ τ := by
  let Q₀ := ofOrthonormalBasis (stdOrthonormalBasis ℂ S)
  have hne : { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Q ∧
      r = (LinearMap.trace ℂ S
        (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re }.Nonempty := by
    have _ : Fin (Module.finrank ℂ S) := ⟨0, hdim⟩
    exact ⟨_, Q₀, isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩
  rw [subspacePMOpt_def]
  refine csSup_le hne ?_
  rintro _ ⟨Q, hQ, rfl⟩
  rw [← re_trace_mul_pmChannel_subspaceExtendPM S Q hsupp τ]
  exact re_trace_mul_pmChannel_le_ambientPMOpt (isRankOnePMFamily_subspaceExtendPM S hQ) ρ τ

private lemma ambientPMOpt_map_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (f : E ≃ₗᵢ[ℂ] F) (σ η : E →ₗ[ℂ] E) :
    ambientPMOpt E σ η ≤ ambientPMOpt F (conjOp f σ) (conjOp f η) := by
  rw [ambientPMOpt_def]
  refine csSup_le (nonempty_ambientPMOpt_set σ η) ?_
  rintro _ ⟨P, hP, rfl⟩
  have htr : (LinearMap.trace ℂ E (η * pmChannel P σ)).re =
      (LinearMap.trace ℂ F (conjOp f η * pmChannel (conjUnitary f P) (conjOp f σ))).re := by
    rw [pmChannel_conjUnitary, ← conjOp_mul, trace_conjOp]
  rw [htr]
  exact re_trace_mul_pmChannel_le_ambientPMOpt
    ((isRankOnePMFamily_conjUnitary_iff f P).mpr hP) (conjOp f σ) (conjOp f η)

/-- Unitary invariance of `ambientPMOpt` under `LinearIsometryEquiv`. -/
theorem ambientPMOpt_map_linearIsometryEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (e : H ≃ₗᵢ[ℂ] K) (ρ τ : H →ₗ[ℂ] H) :
    ambientPMOpt K (conjOp e ρ) (conjOp e τ) = ambientPMOpt H ρ τ :=
  le_antisymm (by simpa using ambientPMOpt_map_le e.symm (conjOp e ρ) (conjOp e τ))
    (ambientPMOpt_map_le e ρ τ)

private def submoduleMapEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (S : Submodule ℂ H) : S ≃ₗᵢ[ℂ] S.map e.toLinearMap where
  toFun x := ⟨e x, Submodule.mem_map_of_mem x.property⟩
  invFun y := ⟨e.symm y, by rcases Submodule.mem_map.mp y.property with ⟨x, hx, hxy⟩; simp [← hxy,
      hx]⟩
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' c x := Subtype.ext (e.map_smul c x)
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  norm_map' x := e.norm_map x

private lemma restrictSubmodule_map_conjOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (e : H ≃ₗᵢ[ℂ] K) (S : Submodule ℂ H) (A : H →ₗ[ℂ] H) :
    restrictSubmodule (S.map e.toLinearMap) (conjOp e A) =
      conjOp (submoduleMapEquiv e S) (restrictSubmodule S A) := by
  let eS := submoduleMapEquiv e S
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun z ↦ ?_
  obtain ⟨x', rfl⟩ := eS.surjective x; obtain ⟨z', rfl⟩ := eS.surjective z
  have h1 : ⟪eS z', restrictSubmodule (S.map e.toLinearMap) (conjOp e A) (eS x')⟫_ℂ =
      ⟪(z' : H), A (x' : H)⟫_ℂ := by
    rw [inner_restrictSubmodule]
    change ⟪e (z' : H), e (A (e.symm (e (x' : H))))⟫_ℂ = ⟪(z' : H), A (x' : H)⟫_ℂ
    rw [e.symm_apply_apply, e.inner_map_map]
  have h2 : ⟪eS z', conjOp eS (restrictSubmodule S A) (eS x')⟫_ℂ =
      ⟪(z' : H), A (x' : H)⟫_ℂ := by
    rw [conjOp_apply, eS.symm_apply_apply, eS.inner_map_map, inner_restrictSubmodule]
  exact h1.trans h2.symm

/-- Unitary invariance of `subspacePMOpt` under `LinearIsometryEquiv`. -/
theorem subspacePMOpt_map_linearIsometryEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (e : H ≃ₗᵢ[ℂ] K) (S : Submodule ℂ H)
    (ρ τ : H →ₗ[ℂ] H) :
    subspacePMOpt K (S.map e.toLinearMap) (conjOp e ρ) (conjOp e τ) =
      subspacePMOpt H S ρ τ := by
  rw [subspacePMOpt_eq_ambientPMOpt_restrictSubmodule,
    subspacePMOpt_eq_ambientPMOpt_restrictSubmodule,
    restrictSubmodule_map_conjOp, restrictSubmodule_map_conjOp,
    ambientPMOpt_map_linearIsometryEquiv]

/-- Full-space base case: `subspacePMOpt H ⊤ ρ τ = ambientPMOpt H ρ τ`. -/
theorem subspacePMOpt_top_eq_ambientPMOpt (ρ τ : H →ₗ[ℂ] H) :
    subspacePMOpt H ⊤ ρ τ = ambientPMOpt H ρ τ := by
  let eTop := topSubmoduleEquiv H
  have hres : ∀ A : H →ₗ[ℂ] H, restrictSubmodule (⊤ : Submodule ℂ H) A = conjOp eTop.symm A :=
    fun A ↦ LinearMap.ext fun x ↦ ext_inner_left ℂ fun z ↦ by
      rw [inner_restrictSubmodule, conjOp_apply, ← eTop.inner_map_map, eTop.apply_symm_apply]; rfl
  rw [subspacePMOpt_eq_ambientPMOpt_restrictSubmodule, hres ρ, hres τ,
    ambientPMOpt_map_linearIsometryEquiv]

/-- On a one-dimensional subspace $\mathcal{S}$, every density operator supported on $\mathcal{S}$
restricts to $\mathrm{id}_{\mathcal{S}}$. -/
theorem restrictSubmodule_eq_one_of_finrank_eq_one (S : Submodule ℂ H)
    (hdim : Module.finrank ℂ S = 1) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hsupp : IsSupportedOnSubspace S ρ) :
    restrictSubmodule S ρ = 1 := by
  let b := stdOrthonormalBasis ℂ S; let e₀ : S := b ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 _; have hne : e₀ ≠ 0 := b.toBasis.ne_zero _
  have hspan : ℂ ∙ e₀ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne, hdim])
  let c : ℂ := ⟪e₀, restrictSubmodule S ρ e₀⟫_ℂ
  have hsmul : restrictSubmodule S ρ = c • (1 : S →ₗ[ℂ] S) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ ℂ ∙ e₀)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : restrictSubmodule S ρ e₀ ∈ ℂ ∙ e₀)
    have hdc : d = c := by
      have hc' : c = ⟪e₀, d • e₀⟫_ℂ := by change ⟪e₀, restrictSubmodule S ρ e₀⟫_ℂ = _; rw [← hd]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he₀] at hc'; simpa using hc'.symm
    subst hdc; simp only [map_smul, ← hd, LinearMap.smul_apply, one_apply_eq_self]
  have htr : c = 1 := by
    have h1 := (isDensityOperator_restrictSubmodule S hρ hsupp).trace_eq_one
    rw [hsmul, map_smul, Module.End.one_eq_id, LinearMap.trace_id, hdim] at h1; simpa using h1
  rw [hsmul, htr, one_smul]

theorem subspacePMOpt_eq_one_of_finrank_eq_one (S : Submodule ℂ H)
    (hdim : Module.finrank ℂ S = 1) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    subspacePMOpt H S ρ τ = 1 := by
  refine le_antisymm (subspacePMOpt_le_one S hρ hρ_supp hτ hτ_supp) ?_
  let Q₀ := ofOrthonormalBasis (stdOrthonormalBasis ℂ S)
  have hQ₀ : IsRankOnePMFamily Q₀ := isRankOnePMFamily_ofOrthonormalBasis _
  have hle := re_trace_mul_pmChannel_le_subspacePMOpt S hQ₀ ρ τ
  rw [restrictSubmodule_eq_one_of_finrank_eq_one S hdim hρ hρ_supp,
    restrictSubmodule_eq_one_of_finrank_eq_one S hdim hτ hτ_supp] at hle
  have hpm : pmChannel Q₀ (1 : S →ₗ[ℂ] S) = 1 := by
    simp only [pmChannel_def, mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ (hQ₀.isStarProjection i).isIdempotentElem.eq,
      hQ₀.sum_eq_one]
  rw [hpm, one_mul, Module.End.one_eq_id, LinearMap.trace_id, hdim] at hle; simpa using hle

/-- One-dimensional subspace base case: `subspacePMOpt H S ρ τ = ambientPMOpt H ρ τ`. -/
theorem subspacePMOpt_eq_ambientPMOpt_of_finrank_eq_one (S : Submodule ℂ H)
    (hdim : Module.finrank ℂ S = 1) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    subspacePMOpt H S ρ τ = ambientPMOpt H ρ τ := by
  have hsub := subspacePMOpt_eq_one_of_finrank_eq_one S hdim hρ hρ_supp hτ hτ_supp
  have hamb : ambientPMOpt H ρ τ = 1 := le_antisymm (ambientPMOpt_le_one hρ hτ)
    (hsub ▸ subspacePMOpt_le_ambientPMOpt S (by omega) hρ_supp τ)
  rw [hsub, hamb]

private noncomputable def dftFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℕ) (b : OrthonormalBasis (Fin r) ℂ E) (k : Fin r) : E :=
  ((1 / Real.sqrt r : ℝ) : ℂ) •
    ∑ j : Fin r, Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / r) • b j

private lemma inner_dftFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℕ) (b : OrthonormalBasis (Fin r) ℂ E) (j k : Fin r) :
    ⟪b j, dftFun r b k⟫_ℂ =
      ((1 / Real.sqrt r : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / r) := by
  simp only [dftFun, inner_smul_right, inner_sum]
  rw [Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro j' _ hj'; simp [b.orthonormal.2 hj'.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma dftFun_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (hr : 1 ≤ r) (b : OrthonormalBasis (Fin r) ℂ E) :
    Orthonormal ℂ (dftFun r b) := by
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orthonormal_iff_ite]
  intro k m
  rw [← b.sum_inner_mul_inner (dftFun r b k) (dftFun r b m)]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) - (k : ℤ)) / r)
  have hterm : ∀ j : Fin r,
      ⟪dftFun r b k, b j⟫_ℂ * ⟪b j, dftFun r b m⟫_ℂ = ((1 / r : ℝ) : ℂ) * ζ ^ (j : ℕ) :=
    fun j ↦ by
      rw [(inner_conj_symm (𝕜 := ℂ) (dftFun r b k) (b j)).symm, inner_dftFun, inner_dftFun,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / r) =
          -(2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / r) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      have hscale : ((1 / Real.sqrt r : ℝ) : ℂ) * ((1 / Real.sqrt r : ℝ) : ℂ) =
          ((1 / r : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg r)]
      have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / r)) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (j : ℕ) / r) = ζ ^ (j : ℕ) := by
        rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [hconj, mul_mul_mul_comm, hscale, hexp]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  by_cases hkm : k = m
  · subst hkm; have hζ1 : ζ = 1 := (by simp [ζ]); rw [hζ1]; simp [hr_ne]
  · have hζ_pow : ζ ^ r = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : (r : ℂ) * (2 * Real.pi * Complex.I * ((m : ℤ) - (k : ℤ)) / r) =
          ((m : ℤ) - (k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; field_simp [hr_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiff : ((m : ℤ) - (k : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((m : ℤ) - (k : ℤ) : ℂ) =
            (2 * Real.pi * Complex.I) * ((n : ℂ) * (r : ℂ)) := by
          calc
            (2 * Real.pi * Complex.I) * ((m : ℤ) - (k : ℤ) : ℂ)
                = (2 * Real.pi * Complex.I * ((m : ℤ) - (k : ℤ)) / r) * r := by
                  field_simp [hr_ne]
            _ = (n * (2 * Real.pi * Complex.I)) * r := by rw [hn]
            _ = (2 * Real.pi * Complex.I) * ((n : ℂ) * (r : ℂ)) := by ring
        simpa using mul_left_cancel₀ h2pi h1
      have hdiff_int : (m : ℤ) - (k : ℤ) = n * (r : ℤ) := by exact_mod_cast hdiff
      have hm_lt : (m : ℤ) < r := Int.ofNat_lt.mpr m.isLt
      have hk_lt : (k : ℤ) < r := Int.ofNat_lt.mpr k.isLt
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have hle : n * (r : ℤ) ≤ -1 * (r : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg r)
        omega
      · exact hkm (Fin.ext (by omega))
      · have hge : 1 * (r : ℤ) ≤ n * (r : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg r)
        omega
    rw [geom_sum_eq hζ_ne r, hζ_pow, sub_self, zero_div, mul_zero, ite_eq_right]
    exact fun h ↦ False.elim (hkm h)

private noncomputable def dftOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ} (hr : 1 ≤ r)
    (hdim : Module.finrank ℂ E = r) (b : OrthonormalBasis (Fin r) ℂ E) :
    OrthonormalBasis (Fin r) ℂ E :=
  OrthonormalBasis.mk (dftFun_orthonormal hr b) (by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card (dftFun_orthonormal hr b).linearIndependent, Fintype.card_fin, hdim])

private lemma norm_sq_inner_dftOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ} (hr : 1 ≤ r)
    (hdim : Module.finrank ℂ E = r) (b : OrthonormalBasis (Fin r) ℂ E) (j k : Fin r) :
    ‖⟪b j, dftOrthonormalBasis hr hdim b k⟫_ℂ‖ ^ 2 = 1 / (r : ℝ) := by
  have hb : ⟪b j, dftOrthonormalBasis hr hdim b k⟫_ℂ =
      ((1 / Real.sqrt r : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (k : ℕ) * (j : ℕ) / r : ℝ)) * Complex.I) := by
    rw [dftOrthonormalBasis, OrthonormalBasis.coe_mk, inner_dftFun]; congr 2; push_cast; ring
  rw [hb, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg r)), one_div_pow,
    Real.sq_sqrt (Nat.cast_nonneg r)]

/-- Discrete-Fourier lower bound: $\frac{1}{r} \le \mathrm{ambientPMOpt}(E, \sigma, \eta)$. -/
theorem inv_finrank_le_ambientPMOpt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hdim : 1 ≤ Module.finrank ℂ E)
    {σ η : E →ₗ[ℂ] E} (hσ : IsDensityOperator σ) (hη : IsDensityOperator η) :
    1 / (Module.finrank ℂ E : ℝ) ≤ ambientPMOpt E σ η := by
  set r := Module.finrank ℂ E
  have hsym := hσ.isPositive.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ E = r)
  let F := dftOrthonormalBasis hdim rfl b
  let P := ofOrthonormalBasis F
  have hP : IsRankOnePMFamily P := isRankOnePMFamily_ofOrthonormalBasis F
  have hdiag : ∀ k : Fin r, ⟪F k, σ (F k)⟫_ℂ = ((1 / (r : ℝ) : ℝ) : ℂ) := fun k ↦ by
    rw [← b.sum_inner_mul_inner (F k) (σ (F k))]
    have hterm : ∀ j : Fin r, ⟪F k, b j⟫_ℂ * ⟪b j, σ (F k)⟫_ℂ =
        (hsym.eigenvalues rfl j : ℂ) * ((1 / (r : ℝ) : ℝ) : ℂ) := fun j ↦ by
      have heig : ⟪b j, σ (F k)⟫_ℂ = (hsym.eigenvalues rfl j : ℂ) * ⟪b j, F k⟫_ℂ := by
        simpa [b, OrthonormalBasis.repr_apply_apply, mul_comm] using
          hsym.eigenvectorBasis_apply_self_apply rfl (F k) j
      rw [(inner_conj_symm (𝕜 := ℂ) (F k) (b j)).symm, heig]
      have hsq : ((‖⟪b j, F k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((1 / (r : ℝ) : ℝ) : ℂ) :=
        congrArg ((↑) : ℝ → ℂ) (norm_sq_inner_dftOrthonormalBasis hdim rfl b j k)
      have hnorm : starRingEnd ℂ ⟪b j, F k⟫_ℂ * ⟪b j, F k⟫_ℂ = ((1 / (r : ℝ) : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]; simpa using hsq
      rw [mul_left_comm, hnorm]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul]
    have htr : ∑ j : Fin r, (hsym.eigenvalues rfl j : ℂ) = 1 := by
      have hre := hsym.re_trace_eq_sum_eigenvalues (rfl : Module.finrank ℂ E = r)
      rw [hσ.trace_eq_one] at hre
      have hcast : ((∑ j : Fin r, hsym.eigenvalues rfl j : ℝ) : ℂ) = 1 := by rw [← hre]; simp
      simpa using hcast
    rw [htr, one_mul]
  have hpm : pmChannel P σ = ((1 / (r : ℝ) : ℝ) : ℂ) • (1 : E →ₗ[ℂ] E) := by
    rw [pmChannel_def]
    have hterm : ∀ k : Fin r, P k * σ * P k = ((1 / (r : ℝ) : ℝ) : ℂ) • P k := fun k ↦ by
      rw [rankOne_sandwich_eq_trace_mul (hP.isStarProjection k) (hP.finrank_range_eq_one k) σ]
      simp only [P, ofOrthonormalBasis_apply]
      rw [LinearMap.trace_mul_comm ℂ _ σ, trace_mul_rankOne_self σ (F k), hdiag k]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.smul_sum, hP.sum_eq_one]
  have hle := re_trace_mul_pmChannel_le_ambientPMOpt hP σ η
  rw [hpm, mul_smul_comm, mul_one, map_smul, hη.trace_eq_one, smul_eq_mul, mul_one,
    Complex.ofReal_re] at hle
  exact hle

/-- Discrete-Fourier lower bound:
$\frac{1}{r} \le \mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$. -/
theorem inv_finrank_le_subspacePMOpt (S : Submodule ℂ H) (hdim : 1 ≤ Module.finrank ℂ S)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    1 / (Module.finrank ℂ S : ℝ) ≤ subspacePMOpt H S ρ τ :=
  inv_finrank_le_ambientPMOpt hdim (isDensityOperator_restrictSubmodule S hρ hρ_supp)
    (isDensityOperator_restrictSubmodule S hτ hτ_supp)

end SubspaceAndAmbientOptima

/-! ### Suboptimality Ratio, Open Conjecture, and Non-Vacuity Witnesses -/

section SuboptimalityRatioAndConjecture

/-- Worst-case ratio $R(n, r)$ between ambient and subspace-restricted rank-one PM optima over
$r$-dimensional subspaces $\mathcal{S} \le \mathbb{C}^n$ and states supported on $\mathcal{S}$. -/
@[expose] noncomputable def subspaceSuboptimalityRatio (n r : ℕ) : ℝ :=
  sSup { q : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
    IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
    q = ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ /
      subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ }

theorem subspaceSuboptimalityRatio_def (n r : ℕ) :
    subspaceSuboptimalityRatio n r =
      sSup { q : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
        (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
        Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
        IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
        q = ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ /
          subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ } := rfl

private lemma finrank_pos_of_isDensityOperator_supported {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {S : Submodule ℂ H} {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hsupp : IsSupportedOnSubspace S ρ) : 1 ≤ Module.finrank ℂ S := by
  by_contra hlt
  have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hρ.ne_zero (LinearMap.ext fun _ ↦
    hsupp.apply_eq_zero_of_mem_orthogonal (by rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial))

theorem bddAbove_subspaceSuboptimalityRatio_set (n r : ℕ) :
    BddAbove { q : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
      IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
      q = ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ /
        subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ } := by
  refine ⟨(r : ℝ), ?_⟩
  rintro q ⟨S, ρ, τ, hr, hρ, hρ_supp, hτ, hτ_supp, rfl⟩
  have hdim : 1 ≤ Module.finrank ℂ S := finrank_pos_of_isDensityOperator_supported hρ hρ_supp
  have hinv := inv_finrank_le_subspacePMOpt S hdim hρ hρ_supp hτ hτ_supp
  rw [hr] at hinv
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ :=
    lt_of_lt_of_le (one_div_pos.mpr hr_pos) hinv
  rw [div_le_iff₀ hsub_pos]
  calc
    ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ ≤ 1 := ambientPMOpt_le_one hρ hτ
    _ = (r : ℝ) * (1 / (r : ℝ)) := by field_simp [hr_pos.ne']
    _ ≤ (r : ℝ) * subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg r)

private lemma subspaceSuboptimalityRatio_eq_zero_of_empty {n r : ℕ}
    (hempty : ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r → IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
      IsDensityOperator τ → IsSupportedOnSubspace S τ → False) :
    subspaceSuboptimalityRatio n r = 0 := by
  have hset : { q : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
      IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
      q = ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ /
        subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ } = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun S ρ τ hr hρ hρ_supp hτ hτ_supp _ ↦ hempty S ρ τ hr hρ hρ_supp hτ hτ_supp
  rw [subspaceSuboptimalityRatio_def, hset, Real.sSup_empty]

@[simp, grind =]
theorem subspaceSuboptimalityRatio_zero_right (n : ℕ) : subspaceSuboptimalityRatio n 0 = 0 :=
  subspaceSuboptimalityRatio_eq_zero_of_empty fun _ _ _ hr hρ hρ_supp _ _ ↦ by
    have hdim := finrank_pos_of_isDensityOperator_supported hρ hρ_supp; omega

theorem subspaceSuboptimalityRatio_eq_zero_of_lt {n r : ℕ} (hnr : n < r) :
    subspaceSuboptimalityRatio n r = 0 :=
  subspaceSuboptimalityRatio_eq_zero_of_empty fun S _ _ hr _ _ _ _ ↦ by
    have hle : Module.finrank ℂ S ≤ n := by simpa using Submodule.finrank_le S
    omega

theorem ambientPMOpt_le_subspaceSuboptimalityRatio_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (hdim : 1 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    ambientPMOpt H ρ τ ≤
      subspaceSuboptimalityRatio (Module.finrank ℂ H) (Module.finrank ℂ S) *
        subspacePMOpt H S ρ τ := by
  set n := Module.finrank ℂ H; set r := Module.finrank ℂ S
  let e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := (stdOrthonormalBasis ℂ H).repr
  let S' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := S.map e.toLinearMap
  have hS'_dim : Module.finrank ℂ S' = r :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm
  have hratio_le : ambientPMOpt H ρ τ / subspacePMOpt H S ρ τ ≤
      subspaceSuboptimalityRatio n r := by
    rw [← ambientPMOpt_map_linearIsometryEquiv e ρ τ,
      ← subspacePMOpt_map_linearIsometryEquiv e S ρ τ, subspaceSuboptimalityRatio_def]
    exact le_csSup (bddAbove_subspaceSuboptimalityRatio_set n r)
      ⟨S', conjOp e ρ, conjOp e τ, hS'_dim, (isDensityOperator_conjOp_iff e ρ).mpr hρ,
        isSupportedOnSubspace_conjOp e hρ_supp, (isDensityOperator_conjOp_iff e τ).mpr hτ,
        isSupportedOnSubspace_conjOp e hτ_supp, rfl⟩
  exact (div_le_iff₀ (lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hdim))
    (inv_finrank_le_subspacePMOpt S hdim hρ hρ_supp hτ hτ_supp))).mp hratio_le

/-- Transfer inequality to an arbitrary $n$-dimensional Hilbert space $H$:
$\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) \le
  R(n, r)\,\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$. -/
theorem re_trace_mul_pmChannel_le_subspaceSuboptimalityRatio_mul {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (S : Submodule ℂ H) (hdim : 1 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤
      subspaceSuboptimalityRatio (Module.finrank ℂ H) (Module.finrank ℂ S) *
        subspacePMOpt H S ρ τ :=
  (re_trace_mul_pmChannel_le_ambientPMOpt hP ρ τ).trans
    (ambientPMOpt_le_subspaceSuboptimalityRatio_mul S hdim hρ hρ_supp hτ hτ_supp)

/-- Canonical open conjecture predicate (Senen-Cerda 2024, Conjecture 5):
there exists a universal constant $C \ge 1$ such that $R(n, r) \le C$ for all $1 \le r \le n$. -/
@[expose] def SubspacePMSuboptimalityConjecture : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n → subspaceSuboptimalityRatio n r ≤ C

theorem subspaceSuboptimalityConjecture_def : SubspacePMSuboptimalityConjecture =
    (∃ C : ℝ, 1 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n → subspaceSuboptimalityRatio n r ≤ C) := rfl

@[simp, grind =]
theorem subspaceSuboptimalityConjecture_iff : SubspacePMSuboptimalityConjecture ↔
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n → subspaceSuboptimalityRatio n r ≤ C := Iff.rfl

theorem re_trace_mul_pmChannel_le_of_subspacePMSuboptimalityConjecture
    (hConj : SubspacePMSuboptimalityConjecture) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H), 1 ≤ Module.finrank ℂ S →
      ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
      IsDensityOperator τ → IsSupportedOnSubspace S τ →
      ∀ {P : ι → (H →ₗ[ℂ] H)}, IsRankOnePMFamily P →
      (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤ C * subspacePMOpt H S ρ τ := by
  obtain ⟨C, hC1, hC⟩ := subspaceSuboptimalityConjecture_iff.mp hConj
  refine ⟨C, hC1, fun {H ι} _ _ _ _ S hdim {ρ τ} hρ hρ_supp hτ hτ_supp {P} hP ↦ ?_⟩
  exact (re_trace_mul_pmChannel_le_subspaceSuboptimalityRatio_mul
    S hdim hρ hρ_supp hτ hτ_supp hP).trans (mul_le_mul_of_nonneg_right
      (hC (Module.finrank ℂ H) (Module.finrank ℂ S) hdim (Submodule.finrank_le S))
      (subspacePMOpt_nonneg S hρ.isPositive hτ.isPositive))

private lemma exists_coordSubspace_pureState (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ := by
  let E := EuclideanSpace ℂ (Fin n)
  let v : Fin r → E := fun i ↦ EuclideanSpace.basisFun (Fin n) ℂ (Fin.castLE hrn i)
  have hv_ortho : Orthonormal ℂ v := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.comp
    (Fin.castLE hrn) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hS_dim : Module.finrank ℂ S = r := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  exact ⟨S, (InnerProductSpace.rankOne ℂ (v ⟨0, hr1⟩) (v ⟨0, hr1⟩) : E →ₗ[ℂ] E), hS_dim,
    isDensityOperator_rankOne (hv_ortho.1 ⟨0, hr1⟩),
    isSupportedOnSubspace_rankOne (Submodule.subset_span ⟨⟨0, hr1⟩, rfl⟩)⟩

theorem one_le_subspaceSuboptimalityRatio {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    1 ≤ subspaceSuboptimalityRatio n r := by
  obtain ⟨S, ρ, hS_dim, hρ, hρ_supp⟩ := exists_coordSubspace_pureState n r hr1 hrn
  have hdim : 1 ≤ Module.finrank ℂ S := hS_dim ▸ hr1
  have hinv := inv_finrank_le_subspacePMOpt S hdim hρ hρ_supp hρ hρ_supp
  rw [hS_dim] at hinv
  have hsub_pos : 0 < subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ ρ :=
    lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hr1)) hinv
  have hle : 1 ≤ ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ ρ /
      subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ ρ :=
    (one_le_div hsub_pos).mpr (subspacePMOpt_le_ambientPMOpt S hdim hρ_supp ρ)
  rw [subspaceSuboptimalityRatio_def]
  exact hle.trans (le_csSup (bddAbove_subspaceSuboptimalityRatio_set n r)
    ⟨S, ρ, ρ, hS_dim, hρ, hρ_supp, hρ, hρ_supp, rfl⟩)

theorem subspaceSuboptimalityRatio_self {n : ℕ} (hn : 1 ≤ n) :
    subspaceSuboptimalityRatio n n = 1 := by
  refine le_antisymm ?_ (one_le_subspaceSuboptimalityRatio hn le_rfl)
  obtain ⟨S₀, ρ₀, hS₀_dim, hρ₀, hρ₀_supp⟩ := exists_coordSubspace_pureState n n hn le_rfl
  rw [subspaceSuboptimalityRatio_def]
  refine csSup_le ⟨_, S₀, ρ₀, ρ₀, hS₀_dim, hρ₀, hρ₀_supp, hρ₀, hρ₀_supp, rfl⟩ ?_
  rintro q ⟨S, ρ, τ, hS_dim, hρ, hρ_supp, hτ, hτ_supp, rfl⟩
  have hStop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hS_dim)
  subst hStop
  have hsub_pos : 0 < subspacePMOpt (EuclideanSpace ℂ (Fin n)) ⊤ ρ τ := by
    have hinv := inv_finrank_le_subspacePMOpt (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (by simpa using hn) hρ hρ_supp hτ hτ_supp
    exact lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hn)) (by simpa using hinv)
  rw [subspacePMOpt_top_eq_ambientPMOpt] at hsub_pos ⊢; rw [div_self hsub_pos.ne']

theorem subspaceSuboptimalityRatio_one {n : ℕ} (hn : 1 ≤ n) :
    subspaceSuboptimalityRatio n 1 = 1 := by
  refine le_antisymm ?_ (one_le_subspaceSuboptimalityRatio le_rfl hn)
  obtain ⟨S₀, ρ₀, hS₀_dim, hρ₀, hρ₀_supp⟩ := exists_coordSubspace_pureState n 1 le_rfl hn
  rw [subspaceSuboptimalityRatio_def]
  refine csSup_le ⟨_, S₀, ρ₀, ρ₀, hS₀_dim, hρ₀, hρ₀_supp, hρ₀, hρ₀_supp, rfl⟩ ?_
  rintro q ⟨S, ρ, τ, hS_dim, hρ, hρ_supp, hτ, hτ_supp, rfl⟩
  have hsub := subspacePMOpt_eq_one_of_finrank_eq_one S hS_dim hρ hρ_supp hτ hτ_supp
  have hamb : ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ = 1 :=
    hsub ▸ (subspacePMOpt_eq_ambientPMOpt_of_finrank_eq_one S hS_dim hρ hρ_supp hτ hτ_supp).symm
  rw [hamb, hsub, div_one]

-- Concrete $\mathbb{C}^2$ non-vacuity witness showing $R(2, 2) = R(2, 1) = 1$.
example : ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
    (ρ τ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
    IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧ IsDensityOperator τ ∧
    IsSupportedOnSubspace S τ ∧ 1 ≤ subspacePMOpt (EuclideanSpace ℂ (Fin 2)) S ρ τ ∧
    subspaceSuboptimalityRatio 2 2 = 1 ∧ subspaceSuboptimalityRatio 2 1 = 1 := by
  obtain ⟨S, ρ, hS_dim, hρ, hρ_supp⟩ := exists_coordSubspace_pureState 2 1 le_rfl (by decide)
  exact ⟨S, ρ, ρ, hρ, hρ_supp, hρ, hρ_supp,
    (subspacePMOpt_eq_one_of_finrank_eq_one S hS_dim hρ hρ_supp hρ hρ_supp).ge,
    subspaceSuboptimalityRatio_self (by decide), subspaceSuboptimalityRatio_one (by decide)⟩
end SuboptimalityRatioAndConjecture
end QuantumInformation
