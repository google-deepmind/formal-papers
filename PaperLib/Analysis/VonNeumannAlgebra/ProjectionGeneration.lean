module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Spectral Projection Generation, Cyclic Commutants, and Direct-Sum Central Lifting

This module develops four foundational structural results for concrete von Neumann algebras and
Hilbert-space $*$-representations:

1. **Spectral projection generation (`VonNeumannAlgebra.mem_closure_span_starProjection`):** every
   operator in a concrete von Neumann algebra `M : VonNeumannAlgebra H` belongs to the
   operator-norm closure of the $\mathbb{C}$-linear span of the $*$-projections in `M`.
   Consequently, membership in `M.commutant`
   (`VonNeumannAlgebra.mem_commutant_iff_forall_isStarProjection`) and membership in `M`
   (`VonNeumannAlgebra.mem_iff_forall_commutant_isStarProjection`) are characterized by commutation
   with $*$-projections in `M` and `M.commutant`, respectively. Moreover, any finite family of
   pairwise commuting $*$-projections in `M` admits a finite partition of unity by pairwise
   orthogonal nonzero $*$-projections in `M`
   (`VonNeumannAlgebra.exists_orthogonal_projection_partition`,
   `VonNeumannAlgebra.exists_orthogonal_projection_partition_finset`).
2. **Cyclic commutant commutativity (`VonNeumannAlgebra.comm_of_commCStarAlgebra_of_denseRange`)
   and irreducibility (`VonNeumannAlgebra.adjoin_range_eq_top_of_isIrreducible`):** for a unital
   $*$-representation $\pi : A \to \mathcal{B}(H)$ of a commutative $C^*$-algebra admitting a cyclic
   vector $\xi$, the commutant $\pi(A)'$ is commutative; for any irreducible unital
   $*$-representation $\pi$, the generated von Neumann algebra $\pi(A)''$ equals $\top$.
3. **Hilbert direct-sum representation, compression, and central cover lifting:** for a family
   $\pi_i : A \to \mathcal{B}(H_i)$ of unital $*$-representations, the Hilbert direct sum
   `VonNeumannAlgebra.directSumRep π` on `lp H 2` and canonical summand isometries
   `VonNeumannAlgebra.summandIsometry H i` satisfy summand compression membership
   (`VonNeumannAlgebra.summand_compression_mem_adjoin`), vanishing detection
   (`VonNeumannAlgebra.eq_zero_of_forall_summand_compression_eq_zero`), and central cover lifting
   (`VonNeumannAlgebra.exists_directSumCentralLift`).
4. **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℂ (Fin 2)`:** explicit spectral
   projection generation and projection partitioning on `diagVonNeumannAlgebra`, commutativity of
   the commutant of `diagTwoStarAlgHom`, and sharpness via the non-cyclic scalar representation
   whose commutant is all of $\mathcal{B}(\mathbb{C}^2)$ and non-commutative.

## Main declarations

- `VonNeumannAlgebra.mem_closure_span_starProjection`,
  `VonNeumannAlgebra.mem_commutant_iff_forall_isStarProjection`,
  `VonNeumannAlgebra.mem_iff_forall_commutant_isStarProjection`,
  `VonNeumannAlgebra.exists_orthogonal_projection_partition`,
  `VonNeumannAlgebra.exists_orthogonal_projection_partition_finset`.
- `VonNeumannAlgebra.comm_of_commCStarAlgebra_of_denseRange`,
  `VonNeumannAlgebra.adjoin_range_eq_top_of_isIrreducible`.
- `VonNeumannAlgebra.summandIsometry`, `VonNeumannAlgebra.directSumRep`,
  `VonNeumannAlgebra.summand_compression_mem_adjoin`,
  `VonNeumannAlgebra.eq_zero_of_forall_summand_compression_eq_zero`,
  `VonNeumannAlgebra.exists_directSumCentralLift`.
- `VonNeumannAlgebra.scalarTwoStarAlgHom`,
  `VonNeumannAlgebra.not_denseRange_scalarTwoStarAlgHom`,
  `VonNeumannAlgebra.exists_noncomm_mem_commutant_scalarTwoStarAlgHom`,
  `VonNeumannAlgebra.diagTwoDirectSumWitness`.

## References

* Hridoyananda Saikia, *Choquet-Type Relations and a State Space Level Amendment of Arveson's
  Hyperrigidity Conjecture*, arXiv:2608.17868 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace InnerProduct ComplexOrder CStarAlgebra lp

namespace VonNeumannAlgebra

/-! ### Section 1: Spectral Projection Generation and Orthogonal Projection Partitions -/

section SpectralGeneration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def posPartFun (r : ℝ) : ℝ → ℝ := fun t ↦ max (t - r) 0

private def negPartFun (r : ℝ) : ℝ → ℝ := fun t ↦ max (r - t) 0

private lemma continuous_posPartFun (r : ℝ) : Continuous (posPartFun r) :=
  (continuous_id.sub continuous_const).max continuous_const

private lemma continuous_negPartFun (r : ℝ) : Continuous (negPartFun r) :=
  (continuous_const.sub continuous_id).max continuous_const

private lemma posPartFun_nonneg (r t : ℝ) : 0 ≤ posPartFun r t := le_max_right _ _

private lemma negPartFun_nonneg (r t : ℝ) : 0 ≤ negPartFun r t := le_max_right _ _

private lemma posPartFun_sub_negPartFun (r t : ℝ) : posPartFun r t - negPartFun r t = t - r := by
  rcases le_total t r with h | h <;> simp [posPartFun, negPartFun, h]

private lemma negPartFun_mul_posPartFun (r t : ℝ) : negPartFun r t * posPartFun r t = 0 := by
  rcases le_total t r with h | h <;> simp [posPartFun, negPartFun, h]

private lemma posPartFun_sq_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (t : ℝ) :
    posPartFun r₂ t * posPartFun r₂ t ≤ posPartFun r₁ t * posPartFun r₁ t :=
  mul_self_le_mul_self (posPartFun_nonneg r₂ t) (max_le_max_right 0 (sub_le_sub_left hr t))

private lemma isStarProjection_nonneg {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) : 0 ≤ Q :=
  (show star Q * Q = Q by rw [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq]) ▸
    star_mul_self_nonneg Q

private noncomputable def upperSpectralProj (S : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  let U := (cfc (posPartFun r) S).range.topologicalClosure
  let _ : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  U.starProjection

private lemma upperSpectralProj_mem {M : VonNeumannAlgebra H} {S : H →L[ℂ] H}
    (hS : S ∈ M) (r : ℝ) : upperSpectralProj S r ∈ M :=
  M.starProjection_topologicalClosure_range_mem (M.cfc_mem (posPartFun r) hS)

private lemma isStarProjection_upperSpectralProj (S : H →L[ℂ] H) (r : ℝ) :
    IsStarProjection (upperSpectralProj S r) := isStarProjection_starProjection

private lemma commute_upperSpectralProj {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (r : ℝ) :
    Commute S (upperSpectralProj S r) := by
  let A := cfc (posPartFun r) S; let U := A.range.topologicalClosure
  let _ : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hSA : S * A = A * S := by
    rw [← cfc_id' ℝ S, ← cfc_mul (fun t : ℝ ↦ t) (posPartFun r) S continuous_id.continuousOn
      (continuous_posPartFun r).continuousOn, cfc_congr (g := fun t : ℝ ↦ posPartFun r t * t)
      (fun t _ ↦ mul_comm _ _), cfc_mul (posPartFun r) (fun t : ℝ ↦ t) S
      (continuous_posPartFun r).continuousOn continuous_id.continuousOn, cfc_id' ℝ S]
  have hinv : ∀ x ∈ U, S x ∈ U := fun x hx ↦
    (Submodule.topologicalClosure_minimal (s := (A : H →ₗ[ℂ] H).range)
      (t := U.comap (S : H →ₗ[ℂ] H)) (by
        rintro _ ⟨y, rfl⟩; change (S * A) y ∈ U; rw [hSA]
        exact Submodule.le_topologicalClosure _ ⟨S y, rfl⟩)
      ((Submodule.isClosed_topologicalClosure _).preimage S.continuous)) hx
  exact ((Submodule.isReducing_coe_iff_commute_starProjection (U := U) (A := S)).mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨hinv, by rw [hS.adjoint_eq]; exact hinv⟩)).symm

private lemma sub_smul_eq_cfc_sub_cfc {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (r : ℝ) :
    S - (r : ℂ) • (1 : H →L[ℂ] H) = cfc (posPartFun r) S - cfc (negPartFun r) S := by
  have hsub : S - (r : ℂ) • (1 : H →L[ℂ] H) = cfc (fun t : ℝ ↦ t - r) S := by
    rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ r) S continuous_id.continuousOn continuousOn_const,
      cfc_id' ℝ S, cfc_const r S, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [hsub, ← cfc_sub (posPartFun r) (negPartFun r) S (continuous_posPartFun r).continuousOn
    (continuous_negPartFun r).continuousOn]
  exact cfc_congr fun t _ ↦ (posPartFun_sub_negPartFun r t).symm

private lemma sub_smul_mul_upperSpectralProj {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (r : ℝ) :
    (S - (r : ℂ) • (1 : H →L[ℂ] H)) * upperSpectralProj S r = cfc (posPartFun r) S := by
  let A := cfc (posPartFun r) S; let B := cfc (negPartFun r) S
  let U := A.range.topologicalClosure
  let _ : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P := U.starProjection
  have hPA : P * A = A := by
    ext x; rw [mul_apply_eq_comp]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hAP : A * P = A := by
    have h1 := congrArg star hPA
    rwa [star_mul, (isStarProjection_starProjection (U := U)).isSelfAdjoint.star_eq,
      (IsSelfAdjoint.cfc (f := posPartFun r) (a := S)).star_eq] at h1
  have hBA : B * A = 0 := by
    rw [← cfc_mul (negPartFun r) (posPartFun r) S (continuous_negPartFun r).continuousOn
      (continuous_posPartFun r).continuousOn,
      cfc_congr (g := fun _ : ℝ ↦ (0 : ℝ)) fun t _ ↦ negPartFun_mul_posPartFun r t,
      cfc_const_zero]
  have hBP : B * P = 0 := by
    have hker : U ≤ LinearMap.ker (B : H →ₗ[ℂ] H) := Submodule.topologicalClosure_minimal
      (s := (A : H →ₗ[ℂ] H).range) (t := LinearMap.ker (B : H →ₗ[ℂ] H))
      (by rintro _ ⟨x, rfl⟩; change (B * A) x = 0; rw [hBA, zero_apply]) B.isClosed_ker
    ext v; rw [mul_apply_eq_comp, zero_apply]
    exact LinearMap.mem_ker.mp (hker (U.starProjection_apply_mem v))
  change (S - (r : ℂ) • (1 : H →L[ℂ] H)) * P = A
  rw [sub_smul_eq_cfc_sub_cfc hS r, sub_mul, hAP, hBP, sub_zero]

private lemma sub_smul_mul_one_sub_upperSpectralProj {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (r : ℝ) :
    (S - (r : ℂ) • (1 : H →L[ℂ] H)) * (1 - upperSpectralProj S r) = -cfc (negPartFun r) S := by
  rw [mul_sub, mul_one, sub_smul_mul_upperSpectralProj hS r, sub_smul_eq_cfc_sub_cfc hS r]; abel

private lemma topologicalClosure_range_eq_orthogonal_ker {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A.range.topologicalClosure = (LinearMap.ker (A : H →ₗ[ℂ] H))ᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]; congr 1; ext v
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
  simp_rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]
  exact ⟨fun h ↦ ext_inner_left ℂ fun x ↦ by simpa using h x, fun h x ↦ by simp [h]⟩

private lemma upperSpectralProj_antitone {S : H →L[ℂ] H} (_hS : IsSelfAdjoint S)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    StarProjection.ProjLe (upperSpectralProj S r₂) (upperSpectralProj S r₁) := by
  let A₁ := cfc (posPartFun r₁) S; let A₂ := cfc (posPartFun r₂) S
  let U₁ := A₁.range.topologicalClosure; let U₂ := A₂.range.topologicalClosure
  let _ : CompleteSpace U₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let _ : CompleteSpace U₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hA1_sa : IsSelfAdjoint A₁ := IsSelfAdjoint.cfc
  have hA2_sa : IsSelfAdjoint A₂ := IsSelfAdjoint.cfc
  have hsq : A₂ * A₂ ≤ A₁ * A₁ := by
    rw [← cfc_mul (posPartFun r₂) (posPartFun r₂) S (continuous_posPartFun r₂).continuousOn
      (continuous_posPartFun r₂).continuousOn,
      ← cfc_mul (posPartFun r₁) (posPartFun r₁) S (continuous_posPartFun r₁).continuousOn
      (continuous_posPartFun r₁).continuousOn]
    exact cfc_mono (a := S) (fun t _ ↦ posPartFun_sq_le hr t)
      (hf := ((continuous_posPartFun r₂).mul (continuous_posPartFun r₂)).continuousOn)
      (hg := ((continuous_posPartFun r₁).mul (continuous_posPartFun r₁)).continuousOn)
  have hker : LinearMap.ker (A₁ : H →ₗ[ℂ] H) ≤ LinearMap.ker (A₂ : H →ₗ[ℂ] H) := fun x hx ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hpos := (ContinuousLinearMap.isPositive_iff_complex _).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hsq)) x
    have hin : ⟪(A₁ * A₁ - A₂ * A₂) x, x⟫_ℂ = -((‖A₂ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_left, hx, map_zero,
        inner_zero_left, zero_sub, ← ContinuousLinearMap.adjoint_inner_right, hA2_sa.adjoint_eq,
        inner_self_eq_norm_sq_to_K]; simp
    have hre := hpos.2; rw [hin] at hre
    simp only [map_neg, RCLike.re_to_complex, Complex.ofReal_re] at hre
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A₂ x)])
  have hU : A₂.range.topologicalClosure ≤ A₁.range.topologicalClosure := by
    rw [topologicalClosure_range_eq_orthogonal_ker hA2_sa,
      topologicalClosure_range_eq_orthogonal_ker hA1_sa]
    exact Submodule.orthogonal_le hker
  exact (Submodule.projLe_starProjection_iff (U := U₂) (V := U₁)).mpr hU

private lemma upperSpectralProj_eq_one_of_lt {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {r : ℝ} (hr : r < -‖S‖) : upperSpectralProj S r = 1 := by
  let A := cfc (posPartFun r) S; let U := A.range.topologicalClosure
  let _ : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rcases subsingleton_or_nontrivial H with _ | _
  · exact Subsingleton.elim _ _
  · have hpos : ∀ t ∈ spectrum ℝ S, 0 < t - r := fun t ht ↦ by
      have habs : |t| ≤ ‖S‖ := by
        simpa [Complex.norm_real] using spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ ht)
      linarith [neg_le_of_abs_le habs]
    have hcont : ContinuousOn (fun t : ℝ ↦ (t - r)⁻¹) (spectrum ℝ S) :=
      ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ne_of_gt (hpos t ht)
    have hmul : A * cfc (fun t : ℝ ↦ (t - r)⁻¹) S = 1 := by
      rw [← cfc_mul (posPartFun r) (fun t : ℝ ↦ (t - r)⁻¹) S
        (continuous_posPartFun r).continuousOn hcont,
        cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun t ht ↦ by
          have hpt := hpos t ht
          simp only [posPartFun, max_eq_left hpt.le]; exact mul_inv_cancel₀ hpt.ne',
        cfc_const_one (R := ℝ) (a := S) hS]
    have hU : U = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      have hv : v = A (cfc (fun t : ℝ ↦ (t - r)⁻¹) S v) := by
        simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hmul v).symm
      rw [hv]; exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    change U.starProjection = 1
    ext v; exact Submodule.starProjection_eq_self_iff.mpr (hU ▸ Submodule.mem_top)

private lemma upperSpectralProj_eq_zero_of_gt {S : H →L[ℂ] H} (_hS : IsSelfAdjoint S)
    {r : ℝ} (hr : ‖S‖ < r) : upperSpectralProj S r = 0 := by
  let A := cfc (posPartFun r) S; let U := A.range.topologicalClosure
  let _ : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rcases subsingleton_or_nontrivial H with _ | _
  · exact Subsingleton.elim _ _
  · have hA0 : A = 0 := (cfc_const_zero (R := ℝ) S).symm ▸ cfc_congr fun t ht ↦ by
      have habs : |t| ≤ ‖S‖ := by
        simpa [Complex.norm_real] using spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ ht)
      simp [posPartFun, show t - r ≤ 0 by linarith [le_of_abs_le habs]]
    have hU : U = ⊥ := eq_bot_iff.mpr (Submodule.topologicalClosure_minimal
      (s := (A : H →ₗ[ℂ] H).range) (t := ⊥) (by rintro _ ⟨x, rfl⟩; simp [hA0])
      (⊥ : Submodule ℂ H).isClosed_of_finiteDimensional)
    change U.starProjection = 0
    ext v; rw [zero_apply, Submodule.starProjection_apply_eq_zero_iff, hU, Submodule.mem_orthogonal]
    intro u hu; rw [Submodule.mem_bot] at hu; rw [hu, inner_zero_left]

private lemma norm_slice_le_of_proj {S P₁ P₂ A₁ B₂ : H →L[ℂ] H} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hle : StarProjection.ProjLe P₂ P₁) (hS₁ : Commute S P₁) (hS₂ : Commute S P₂)
    (hA₁ : (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * P₁ = A₁) (hA₁_nonneg : 0 ≤ A₁)
    (hB₂ : (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * (1 - P₂) = -B₂) (hB₂_nonneg : 0 ≤ B₂) :
    ‖(S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * (P₁ - P₂)‖ ≤ r₂ - r₁ := by
  let Q := P₁ - P₂
  have hQ : IsStarProjection Q := hle.isStarProjection_sub hP₂ hP₁
  have hQ_nonneg : 0 ≤ Q := isStarProjection_nonneg hQ
  have hSQ : Commute S Q := hS₁.sub_right hS₂
  have hP12 : Commute P₁ P₂ := (hle.commute hP₂ hP₁).symm
  have hPQ : P₁ * Q = Q := by
    dsimp [Q]; rw [mul_sub, hP₁.isIdempotentElem.eq, hle.mul_eq_right hP₂ hP₁]
  have h1PQ : (1 - P₂) * Q = Q := by
    dsimp [Q]
    rw [sub_mul, one_mul, mul_sub, hle.mul_eq, hP₂.isIdempotentElem.eq, sub_self, sub_zero]
  have hAQ : Commute A₁ Q := hA₁ ▸
    (hSQ.sub_left ((Commute.one_left Q).smul_left (r₁ : ℂ))).mul_left
      ((Commute.refl P₁).sub_right hP12)
  have hBQ : Commute B₂ Q := by
    rw [show B₂ = -((S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * (1 - P₂)) by rw [hB₂, neg_neg]]
    exact ((hSQ.sub_left ((Commute.one_left Q).smul_left (r₂ : ℂ))).mul_left
      ((Commute.one_left Q).sub_left (hP12.symm.sub_right (Commute.refl P₂)))).neg_left
  have hT_nonneg : 0 ≤ (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * Q := by
    have heq : (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * Q = Q * A₁ * Q := by
      calc (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * Q
        _ = (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * (P₁ * Q) := by rw [hPQ]
        _ = ((S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * P₁) * Q := (mul_assoc _ _ _).symm
        _ = A₁ * (Q * Q) := by rw [hA₁, hQ.isIdempotentElem.eq]
        _ = Q * A₁ * Q := by rw [← mul_assoc, hAQ.eq]
    exact heq ▸ conjugate_nonneg_of_nonneg hA₁_nonneg hQ_nonneg
  have hδ : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hr
  have hneg : (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * Q = -(Q * B₂ * Q) := by
    calc (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * Q
      _ = (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * ((1 - P₂) * Q) := by rw [h1PQ]
      _ = ((S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * (1 - P₂)) * Q := (mul_assoc _ _ _).symm
      _ = -(B₂ * (Q * Q)) := by rw [hB₂, neg_mul, hQ.isIdempotentElem.eq]
      _ = -(Q * B₂ * Q) := by rw [← mul_assoc, hBQ.eq]
  have hnonpos : (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * Q ≤ 0 := by
    rw [hneg, neg_nonpos]; exact conjugate_nonneg_of_nonneg hB₂_nonneg hQ_nonneg
  have hQ_le_one : Q ≤ 1 := sub_nonneg.mp
    (isStarProjection_nonneg ((StarProjection.projLe_one_right Q).isStarProjection_sub hQ (.one _)))
  have hsmul_le : (r₂ - r₁) • Q ≤ algebraMap ℝ (H →L[ℂ] H) (r₂ - r₁) := by
    rw [Algebra.algebraMap_eq_smul_one, ← sub_nonneg, ← smul_sub]
    exact smul_nonneg hδ (sub_nonneg.mpr hQ_le_one)
  have hsum : (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * Q =
      (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) * Q + (r₂ - r₁) • Q := by
    rw [show S - (r₁ : ℂ) • (1 : H →L[ℂ] H) =
      (S - (r₂ : ℂ) • (1 : H →L[ℂ] H)) + ((r₂ - r₁ : ℝ) : ℂ) • (1 : H →L[ℂ] H) by
      rw [Complex.ofReal_sub, sub_smul]; abel_nf, add_mul, smul_mul_assoc, one_mul]; rfl
  have hT_le : (S - (r₁ : ℂ) • (1 : H →L[ℂ] H)) * Q ≤ algebraMap ℝ (H →L[ℂ] H) (r₂ - r₁) := by
    rw [hsum]
    exact (add_le_add_left hnonpos ((r₂ - r₁) • Q)).trans
      ((zero_add ((r₂ - r₁) • Q)).le.trans hsmul_le)
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hδ hT_nonneg).mpr hT_le

omit [CompleteSpace H] in
private lemma norm_sum_sq_of_orthogonal {ι : Type*} (s : Finset ι) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hpyth : ‖v a + ∑ i ∈ s, v i‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ i ∈ s, v i‖ ^ 2 := by
      have h1 := norm_add_sq (𝕜 := ℂ) (v a) (∑ i ∈ s, v i)
      rw [RCLike.re_eq_complex_re, h0, Complex.zero_re] at h1; linarith
    rw [hpyth, ih (fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma mem_closure_span_starProjection_of_isSelfAdjoint
    {M : VonNeumannAlgebra H} {S : H →L[ℂ] H} (hSM : S ∈ M) (hS : IsSelfAdjoint S) :
    S ∈ closure (Submodule.span ℂ
      {P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P} : Set (H →L[ℂ] H)) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let n : ℕ := Nat.floor ((2 * ‖S‖ + 2) / ε) + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  let δ : ℝ := (2 * ‖S‖ + 2) / n
  have hδ_pos : 0 < δ := div_pos (by positivity) hn_pos
  have hδ_lt : δ < ε := by
    have hlt : (2 * ‖S‖ + 2) / ε < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hε] at hlt; exact (div_lt_iff₀ hn_pos).mpr (by simpa [mul_comm] using hlt)
  let r : ℕ → ℝ := fun k ↦ (-‖S‖ - 1) + (k : ℝ) * δ
  let P : ℕ → H →L[ℂ] H := fun k ↦ upperSpectralProj S (r k)
  let Q : Fin n → H →L[ℂ] H := fun k ↦ P k - P (k + 1)
  have hr_mono : ∀ {a b : ℕ}, a ≤ b → r a ≤ r b := fun hab ↦ by dsimp [r]; gcongr
  have hP_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (P b) (P a) :=
    fun hab ↦ upperSpectralProj_antitone hS (hr_mono hab)
  have hP_proj : ∀ k, IsStarProjection (P k) := fun k ↦ isStarProjection_upperSpectralProj S (r k)
  have hP0 : P 0 = 1 := upperSpectralProj_eq_one_of_lt hS (by simp [r])
  have hPn : P n = 0 := upperSpectralProj_eq_zero_of_gt hS
    (by have hrn : r n = ‖S‖ + 1 := by dsimp [r, δ]; rw [mul_div_cancel₀ _ hn_pos.ne']; ring
        linarith)
  have hQ_mem : ∀ k : Fin n, Q k ∈ M :=
    fun k ↦ sub_mem (upperSpectralProj_mem hSM (r k)) (upperSpectralProj_mem hSM (r (k + 1)))
  have hQ_proj : ∀ k : Fin n, IsStarProjection (Q k) := fun k ↦
    (hP_le (Nat.le_succ k)).isStarProjection_sub (hP_proj (k + 1)) (hP_proj k)
  have hQ_sum : ∑ k : Fin n, Q k = 1 := by
    have htel := Finset.sum_range_sub' P n
    rw [← Fin.sum_univ_eq_sum_range] at htel; simpa [Q, hP0, hPn] using htel
  have hQ_orth : ∀ j k : Fin n, j ≠ k → Q j * Q k = 0 := by
    have hlt_orth : ∀ {j k : Fin n}, j < k → Q j * Q k = 0 := fun {j k} hjk ↦ by
      dsimp [Q]
      rw [sub_mul, mul_sub, mul_sub,
        (hP_le hjk.le).mul_eq_right (hP_proj k) (hP_proj j),
        (hP_le (Nat.le_of_lt (Nat.lt_succ_of_lt hjk))).mul_eq_right (hP_proj (k + 1)) (hP_proj j),
        (hP_le hjk).mul_eq_right (hP_proj k) (hP_proj (j + 1)),
        (hP_le (Nat.le_succ_of_le hjk)).mul_eq_right (hP_proj (k + 1)) (hP_proj (j + 1)), sub_self]
    intro j k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_orth h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hQ_proj k) (hQ_proj j) (hlt_orth h)
  let Y : H →L[ℂ] H := ∑ k : Fin n, (r k : ℂ) • Q k
  refine ⟨Y, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨hQ_mem k, hQ_proj k⟩), ?_⟩
  rw [dist_eq_norm]
  let T : Fin n → H →L[ℂ] H := fun k ↦ (S - (r k : ℂ) • (1 : H →L[ℂ] H)) * Q k
  have hT_comm : ∀ k : Fin n, Commute (S - (r k : ℂ) • (1 : H →L[ℂ] H)) (Q k) := fun k ↦
    ((commute_upperSpectralProj hS (r k)).sub_right
      (commute_upperSpectralProj hS (r (k + 1)))).sub_left
      ((Commute.one_left (Q k)).smul_left (r k : ℂ))
  have hT_norm : ∀ k : Fin n, ‖T k‖ ≤ δ := fun k ↦ by
    have hr_diff : r (k + 1) - r k = δ := by dsimp [r]; push_cast; ring
    simpa [T, P, Q, hr_diff] using norm_slice_le_of_proj (hr_mono (Nat.le_succ k))
      (hP_proj k) (hP_proj (k + 1)) (hP_le (Nat.le_succ k))
      (commute_upperSpectralProj hS (r k)) (commute_upperSpectralProj hS (r (k + 1)))
      (sub_smul_mul_upperSpectralProj hS (r k)) (cfc_nonneg fun t _ ↦ posPartFun_nonneg (r k) t)
      (sub_smul_mul_one_sub_upperSpectralProj hS (r (k + 1)))
      (cfc_nonneg fun t _ ↦ negPartFun_nonneg (r (k + 1)) t)
  have hD_eq : S - Y = ∑ k : Fin n, T k := by
    calc S - Y = S * (∑ k : Fin n, Q k) - ∑ k : Fin n, (r k : ℂ) • Q k := by rw [hQ_sum, mul_one]
      _ = ∑ k : Fin n, T k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [T]; rw [sub_mul, smul_mul_assoc, one_mul]
  refine (ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v ↦ ?_).trans_lt hδ_lt
  have hDv : (S - Y) v = ∑ k : Fin n, T k (Q k v) := by
    rw [hD_eq, sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [T]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (Q k) (Q k),
      (hQ_proj k).isIdempotentElem.eq]
  have hQ_v_orth : ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ, j ≠ k →
      ⟪Q j v, Q k v⟫_ℂ = 0 := fun j _ k _ hjk ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hQ_proj j).isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hQ_orth j k hjk,
      zero_apply, inner_zero_right]
  have hT_orth : ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ, j ≠ k →
      ⟪T j (Q j v), T k (Q k v)⟫_ℂ = 0 := fun j _ k _ hjk ↦ by
    have hQT : ∀ m : Fin n, Q m (T m v) = T m (Q m v) := fun m ↦ by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp (T m) (Q m)]; congr 1
      dsimp [T]; rw [← mul_assoc]; exact congrArg (· * Q m) (hT_comm m).eq.symm
    rw [← hQT j, ← hQT k, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (hQ_proj j).isSelfAdjoint.star_eq,
      ← mul_apply_eq_comp, hQ_orth j k hjk, zero_apply, inner_zero_right]
  have hsq_le : ‖(S - Y) v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    calc ‖(S - Y) v‖ ^ 2 = ‖∑ k : Fin n, T k (Q k v)‖ ^ 2 := by rw [hDv]
      _ = ∑ k : Fin n, ‖T k (Q k v)‖ ^ 2 := norm_sum_sq_of_orthogonal Finset.univ _ hT_orth
      _ ≤ ∑ k : Fin n, (δ * ‖Q k v‖) ^ 2 := Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
          (norm_nonneg _) (((T k).le_opNorm (Q k v)).trans
            (mul_le_mul_of_nonneg_right (hT_norm k) (norm_nonneg _))) 2
      _ = δ ^ 2 * ‖∑ k : Fin n, Q k v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, norm_sum_sq_of_orthogonal Finset.univ _ hQ_v_orth]
      _ = (δ * ‖v‖) ^ 2 := by
          rw [show ∑ k : Fin n, Q k v = v by rw [← sum_apply, hQ_sum, one_apply_eq_self]]; ring
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hδ_pos.le (norm_nonneg v))).2

/-- **Spectral projection generation of concrete von Neumann algebras.** Every operator `T` in a
concrete von Neumann algebra `M` lies in the operator-norm closure of the complex linear span of the
$*$-projections in `M`. -/
theorem mem_closure_span_starProjection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H} (hT : T ∈ M) :
    T ∈ closure (Submodule.span ℂ
      {P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P} : Set (H →L[ℂ] H)) := by
  let K : Submodule ℂ (H →L[ℂ] H) :=
    (Submodule.span ℂ {P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P}).topologicalClosure
  change T ∈ (K : Set (H →L[ℂ] H))
  let S₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (T + star T)
  let S₂ : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (T - star T)
  have hS₁_sa : IsSelfAdjoint S₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [S₁]
  have hS₂_sa : IsSelfAdjoint S₂ := by
    calc star S₂ = star (-(2⁻¹ : ℂ) * Complex.I) • star (T - star T) := star_smul _ _
      _ = ((2⁻¹ : ℂ) * Complex.I) • (star T - T) := by simp [Complex.conj_I]
      _ = (-(2⁻¹ : ℂ) * Complex.I) • (T - star T) := by
          rw [← neg_sub T (star T), smul_neg, ← neg_smul]; ring_nf
  have h1 : S₁ ∈ K := mem_closure_span_starProjection_of_isSelfAdjoint
    (SMulMemClass.smul_mem _ (add_mem hT (star_mem hT))) hS₁_sa
  have h2 : S₂ ∈ K := mem_closure_span_starProjection_of_isSelfAdjoint
    (SMulMemClass.smul_mem _ (sub_mem hT (star_mem hT))) hS₂_sa
  have hT_eq : S₁ + Complex.I • S₂ = T := by
    dsimp [S₁, S₂]
    have hc : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = 2⁻¹ := by
      rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [smul_smul, hc, ← smul_add, show (T + star T) + (T - star T) = (2 : ℂ) • T by
      rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  exact hT_eq ▸ K.add_mem h1 (K.smul_mem Complex.I h2)

/-- An operator `T` belongs to the commutant `M.commutant` if and only if `T` commutes with every
$*$-projection `P ∈ M`. -/
theorem mem_commutant_iff_forall_isStarProjection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H} :
    T ∈ M.commutant ↔ ∀ P : H →L[ℂ] H, P ∈ M → IsStarProjection P → Commute T P := by
  refine ⟨fun hT P hP _ ↦ (mem_commutant_iff.mp hT P hP).symm, fun h ↦ ?_⟩
  rw [mem_commutant_iff]; intro X hX
  let C : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {A : H →L[ℂ] H | Commute T A}
      add_mem' := fun {A B} hA hB ↦ hA.add_right hB
      zero_mem' := Commute.zero_right T
      smul_mem' := fun c {A} hA ↦ hA.smul_right c }
  have hC_closed : IsClosed (C : Set (H →L[ℂ] H)) :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hspan : Submodule.span ℂ {P : H →L[ℂ] H | P ∈ M ∧ IsStarProjection P} ≤ C :=
    Submodule.span_le.mpr fun P ⟨hPM, hPproj⟩ ↦ h P hPM hPproj
  exact (closure_minimal hspan hC_closed (mem_closure_span_starProjection hX)).symm

/-- An operator `T` belongs to a concrete von Neumann algebra `M` if and only if `T` commutes with
every $*$-projection `P ∈ M.commutant`. -/
theorem mem_iff_forall_commutant_isStarProjection {M : VonNeumannAlgebra H} {T : H →L[ℂ] H} :
    T ∈ M ↔ ∀ P : H →L[ℂ] H, P ∈ M.commutant → IsStarProjection P → Commute T P := by
  conv_lhs => rw [← M.commutant_commutant]
  exact mem_commutant_iff_forall_isStarProjection

private lemma filter_nonzero_orthogonal_partition {M : VonNeumannAlgebra H}
    {α : Type*} [Fintype α] (F : α → H →L[ℂ] H)
    (hF_mem : ∀ a, F a ∈ M) (hF_proj : ∀ a, IsStarProjection (F a))
    (hF_orth : ∀ a b, a ≠ b → F a * F b = 0) (hF_sum : ∑ a, F a = 1) :
    ∃ (m : ℕ) (Q : Fin m → H →L[ℂ] H),
      (∀ j, Q j ∈ M ∧ IsStarProjection (Q j) ∧ Q j ≠ 0) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Q j₁ * Q j₂ = 0) ∧ (∑ j, Q j = 1) ∧
      (∀ t : Finset α, ∃ s : Finset (Fin m), ∑ a ∈ t, F a = ∑ j ∈ s, Q j) ∧
      (∀ X : H →L[ℂ] H, (∀ a, Commute X (F a)) → ∀ j, Commute X (Q j)) := by
  classical
  let s₀ : Finset α := Finset.univ.filter (fun a ↦ F a ≠ 0)
  let e : ↥s₀ ≃ Fin (Fintype.card ↥s₀) := Fintype.equivFin ↥s₀
  let Q : Fin (Fintype.card ↥s₀) → H →L[ℂ] H := fun j ↦ F (e.symm j).val
  refine ⟨Fintype.card ↥s₀, Q,
    fun j ↦ ⟨hF_mem _, hF_proj _, (Finset.mem_filter.mp (e.symm j).property).2⟩,
    fun j₁ j₂ hj ↦ hF_orth _ _ fun hval ↦ hj (e.symm.injective (Subtype.ext hval)), ?_,
    fun t ↦ ?_, fun X hX j ↦ hX (e.symm j).val⟩
  · have hsum_s0 : ∑ a ∈ s₀, F a = ∑ a : α, F a :=
      Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ by
        rw [Finset.mem_filter, not_and, not_not] at ha; exact ha (Finset.mem_univ a)
    calc ∑ j : Fin (Fintype.card ↥s₀), Q j = ∑ a : ↥s₀, F a.val :=
          Fintype.sum_equiv e.symm _ (fun a ↦ F a.val) (fun _ ↦ rfl)
      _ = ∑ a ∈ s₀, F a := Finset.sum_coe_sort s₀ F
      _ = 1 := hsum_s0.trans hF_sum
  · refine ⟨(t ∩ s₀).attach.image (fun x ↦ e ⟨x.val, (Finset.mem_inter.mp x.property).2⟩), ?_⟩
    have hsum_inter : ∑ a ∈ t, F a = ∑ a ∈ t ∩ s₀, F a := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun a hat ha ↦ by
        have hnot : a ∉ s₀ := fun has₀ ↦ ha (Finset.mem_inter.mpr ⟨hat, has₀⟩)
        rw [Finset.mem_filter, not_and, not_not] at hnot; exact hnot (Finset.mem_univ a)
    rw [hsum_inter]
    refine Finset.sum_bij (fun a ha ↦ e ⟨a, (Finset.mem_inter.mp ha).2⟩)
      (fun a ha ↦ Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext_iff.mp (e.injective h))
      (fun j hj ↦ by obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp hj; exact ⟨a, ha, rfl⟩)
      (fun a ha ↦ by dsimp [Q]; rw [Equiv.symm_apply_apply])

private lemma exists_orthogonal_projection_partition_aux {M : VonNeumannAlgebra H} :
    ∀ (n : ℕ) (P : Fin n → H →L[ℂ] H),
      (∀ i, P i ∈ M) → (∀ i, IsStarProjection (P i)) → (∀ i j, Commute (P i) (P j)) →
      ∃ (m : ℕ) (Q : Fin m → H →L[ℂ] H),
        (∀ j, Q j ∈ M ∧ IsStarProjection (Q j) ∧ Q j ≠ 0) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Q j₁ * Q j₂ = 0) ∧ (∑ j, Q j = 1) ∧
        (∀ i, ∃ s : Finset (Fin m), P i = ∑ j ∈ s, Q j) ∧
        (∀ X : H →L[ℂ] H, (∀ i, Commute X (P i)) → ∀ j, Commute X (Q j))
  | 0, P, _, _, _ => by
    obtain ⟨m, Q, hQ1, hQ2, hQ3, _, hQ5⟩ := filter_nonzero_orthogonal_partition (M := M)
      (fun _ : Unit ↦ (1 : H →L[ℂ] H)) (fun _ ↦ one_mem M) (fun _ ↦ .one _)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (by simp)
    exact ⟨m, Q, hQ1, hQ2, hQ3, fun i ↦ Fin.elim0 i, fun X _ ↦ hQ5 X fun _ ↦ Commute.one_right X⟩
  | n + 1, P, hP_mem, hP_proj, hP_comm => by
    classical
    obtain ⟨m₀, Q₀, hQ₀_mem, hQ₀_orth, hQ₀_sum, hQ₀_rep, hQ₀_comm⟩ :=
      exists_orthogonal_projection_partition_aux n (P ∘ Fin.castSucc)
        (fun i ↦ hP_mem i.castSucc) (fun i ↦ hP_proj i.castSucc)
        (fun i j ↦ hP_comm i.castSucc j.castSucc)
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩; let R : H →L[ℂ] H := P last
    have hRQ₀ : ∀ j : Fin m₀, Commute R (Q₀ j) := hQ₀_comm R fun i ↦ hP_comm last i.castSucc
    let G : Bool → H →L[ℂ] H := fun b ↦ if b then R else 1 - R
    let F : Fin m₀ × Bool → H →L[ℂ] H := fun p ↦ Q₀ p.1 * G p.2
    have hG_mem : ∀ b, G b ∈ M := by
      rintro (_ | _) <;> [exact sub_mem (one_mem M) (hP_mem last); exact hP_mem last]
    have hG_proj : ∀ b, IsStarProjection (G b) := by
      rintro (_ | _) <;>
        [exact (StarProjection.projLe_one_right R).isStarProjection_sub (hP_proj last) (.one _);
         exact hP_proj last]
    have hG_comm : ∀ j b, Commute (Q₀ j) (G b) := fun j ↦ by
      rintro (_ | _) <;>
        [exact (Commute.one_right (Q₀ j)).sub_right (hRQ₀ j).symm; exact (hRQ₀ j).symm]
    have hF_orth : ∀ p₁ p₂, p₁ ≠ p₂ → F p₁ * F p₂ = 0 := by
      rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hne; dsimp [F]
      rcases eq_or_ne j₁ j₂ with rfl | hj
      · have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (Prod.mk j₁) h)
        have hGb : G b₁ * G b₂ = 0 := by
          rcases b₁ with _ | _ <;> rcases b₂ with _ | _
          · exact False.elim (hb rfl)
          · dsimp [G]; rw [sub_mul, one_mul, (hP_proj last).isIdempotentElem.eq, sub_self]
          · dsimp [G]; rw [mul_sub, mul_one, (hP_proj last).isIdempotentElem.eq, sub_self]
          · exact False.elim (hb rfl)
        rw [mul_assoc, ← mul_assoc (G b₁) (Q₀ j₁) (G b₂), ← (hG_comm j₁ b₁).eq,
          ← mul_assoc (Q₀ j₁) (Q₀ j₁ * G b₁) (G b₂), ← mul_assoc (Q₀ j₁) (Q₀ j₁) (G b₁),
          (hQ₀_mem j₁).2.1.isIdempotentElem.eq, mul_assoc (Q₀ j₁) (G b₁) (G b₂), hGb, mul_zero]
      · rw [← mul_assoc (Q₀ j₁ * G b₁) (Q₀ j₂) (G b₂), mul_assoc (Q₀ j₁) (G b₁) (Q₀ j₂),
          ← (hG_comm j₂ b₁).eq, ← mul_assoc (Q₀ j₁) (Q₀ j₂) (G b₁), hQ₀_orth j₁ j₂ hj,
          zero_mul, zero_mul]
    have hF_sum : ∑ p : Fin m₀ × Bool, F p = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, F, G, ↓reduceIte, Bool.false_eq_true, ← mul_add,
        add_sub_cancel, mul_one, hQ₀_sum]
    obtain ⟨m, Q, hQ1, hQ2, hQ3, hQ4, hQ5⟩ := filter_nonzero_orthogonal_partition (M := M) F
      (fun p ↦ mul_mem (hQ₀_mem p.1).1 (hG_mem p.2))
      (fun p ↦ (hQ₀_mem p.1).2.1.mul (hG_proj p.2) (hG_comm p.1 p.2)) hF_orth hF_sum
    refine ⟨m, Q, hQ1, hQ2, hQ3, fun i ↦ ?_, fun X hX ↦ hQ5 X ?_⟩
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · obtain ⟨s, hs⟩ := hQ4 (Finset.univ ×ˢ {true})
        exact ⟨s, by
          rw [← hs, Finset.sum_product_right, Finset.sum_singleton]
          simp only [F, G, ↓reduceIte, ← Finset.sum_mul, hQ₀_sum, one_mul]; rfl⟩
      · obtain ⟨s₀, hs₀⟩ := hQ₀_rep i₀; obtain ⟨s, hs⟩ := hQ4 (s₀ ×ˢ Finset.univ)
        exact ⟨s, by
          rw [← hs, Finset.sum_product]; simp_rw [Fintype.sum_bool]
          simp only [F, G, ↓reduceIte, Bool.false_eq_true, ← mul_add, add_sub_cancel, mul_one]
          exact hs₀⟩
    · rintro ⟨j, b⟩; have hXQ₀ : Commute X (Q₀ j) := hQ₀_comm X (fun i ↦ hX i.castSucc) j
      cases b <;> dsimp [F, G] <;>
        [exact hXQ₀.mul_right ((Commute.one_right X).sub_right (hX last));
         exact hXQ₀.mul_right (hX last)]

/-- **Finite orthogonal projection partition.** Given a finite family `P : Fin n → H →L[ℂ] H` of
pairwise commuting $*$-projections in a concrete von Neumann algebra `M`, there exists a finite
family `Q : Fin m → H →L[ℂ] H` of pairwise orthogonal nonzero $*$-projections in `M` summing to `1`
such that every `P i` is the sum of a subset of `{Q j}`. -/
theorem exists_orthogonal_projection_partition {M : VonNeumannAlgebra H} {n : ℕ}
    (P : Fin n → H →L[ℂ] H) (hP_mem : ∀ i, P i ∈ M)
    (hP_proj : ∀ i, IsStarProjection (P i)) (hP_comm : ∀ i j, Commute (P i) (P j)) :
    ∃ (m : ℕ) (Q : Fin m → H →L[ℂ] H),
      (∀ j, Q j ∈ M ∧ IsStarProjection (Q j) ∧ Q j ≠ 0) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Q j₁ * Q j₂ = 0) ∧ (∑ j, Q j = 1) ∧
      (∀ i, ∃ s : Finset (Fin m), P i = ∑ j ∈ s, Q j) := by
  obtain ⟨m, Q, h1, h2, h3, h4, _⟩ :=
    exists_orthogonal_projection_partition_aux n P hP_mem hP_proj hP_comm
  exact ⟨m, Q, h1, h2, h3, h4⟩

/-- **Finite orthogonal projection partition (`Finset` form).** Given a finite set
`S : Finset (H →L[ℂ] H)` of pairwise commuting $*$-projections in a concrete von Neumann algebra
`M`, there exists a finite family `Q : Fin m → H →L[ℂ] H` of pairwise orthogonal nonzero
$*$-projections in `M` summing to `1` such that every `P ∈ S` is the sum of a subset of `{Q j}`.
-/
theorem exists_orthogonal_projection_partition_finset {M : VonNeumannAlgebra H}
    (S : Finset (H →L[ℂ] H)) (hS_mem : ∀ P ∈ S, P ∈ M)
    (hS_proj : ∀ P ∈ S, IsStarProjection P) (hS_comm : ∀ P₁ ∈ S, ∀ P₂ ∈ S, Commute P₁ P₂) :
    ∃ (m : ℕ) (Q : Fin m → H →L[ℂ] H),
      (∀ j, Q j ∈ M ∧ IsStarProjection (Q j) ∧ Q j ≠ 0) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Q j₁ * Q j₂ = 0) ∧ (∑ j, Q j = 1) ∧
      (∀ P ∈ S, ∃ s : Finset (Fin m), P = ∑ j ∈ s, Q j) := by
  classical
  let e : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin ↥S
  obtain ⟨m, Q, h1, h2, h3, h4⟩ := exists_orthogonal_projection_partition (fun i ↦ (e.symm i).val)
    (fun i ↦ hS_mem _ (e.symm i).property) (fun i ↦ hS_proj _ (e.symm i).property)
    (fun i j ↦ hS_comm _ (e.symm i).property _ (e.symm j).property)
  exact ⟨m, Q, h1, h2, h3, fun P hP ↦
    ⟨(h4 (e ⟨P, hP⟩)).choose, by simpa using (h4 (e ⟨P, hP⟩)).choose_spec⟩⟩

end SpectralGeneration

/-! ### Section 2: Cyclic Commutant Commutativity and Irreducibility -/

section CyclicCommutant

/-- **Cyclic commutant commutativity for commutative $C^*$-algebras.** If
$\pi : A \to \mathcal{B}(H)$ is a unital $*$-representation of a commutative $C^*$-algebra $A$
admitting a cyclic vector $\xi \in H$ (`DenseRange (fun a : A ↦ π a ξ)`), then the commutant
$\pi(A)'$ is commutative. -/
theorem comm_of_commCStarAlgebra_of_denseRange {A H : Type*} [CommCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    {S T : H →L[ℂ] H}
    (hS : S ∈ π.toNonUnitalStarAlgHom.commutant)
    (hT : T ∈ π.toNonUnitalStarAlgHom.commutant) :
    S * T = T * S := by
  let e : A →ₗ[ℝ] H :=
    { toFun := fun a ↦ π a ξ, map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]; rfl }
  let f : A →ₗ[ℝ] H :=
    { toFun := fun a ↦ π (star a) ξ, map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by rw [← algebraMap_smul ℂ r a, star_smul, map_smul]; simp }
  have hnorm : ∀ a : A, ‖f a‖ = ‖e a‖ := fun a ↦ by
    have h1 : ‖π (star a) ξ‖ ^ 2 = (⟪ξ, π (a * star a) ξ⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), map_mul, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star]; rfl
    have h2 : ‖π a ξ‖ ^ 2 = (⟪ξ, π (star a * a) ξ⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), map_mul, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]; rfl
    rw [mul_comm a (star a)] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)
  let J : H →ₗᵢ[ℝ] H := f.extendOfIsometry hcyc hnorm
  have hJ_apply : ∀ a : A, J (π a ξ) = π (star a) ξ :=
    fun a ↦ f.extendOfIsometry_eq hcyc hnorm a
  have hJ_invol : ∀ z : H, J (J z) = z := fun z ↦
    hcyc.induction (fun x ⟨a, ha⟩ ↦ by subst ha; rw [hJ_apply a, hJ_apply (star a), star_star])
      (isClosed_eq (J.continuous.comp J.continuous) continuous_id) z
  have hJ_rep : ∀ (a : A) (z : H), J (π a z) = π (star a) (J z) := fun a z ↦
    hcyc.induction (fun x ⟨b, hb⟩ ↦ by
      subst hb
      rw [← mul_apply_eq_comp, ← map_mul, hJ_apply (a * b), star_mul, mul_comm (star b) (star a),
        map_mul, mul_apply_eq_comp, hJ_apply b])
      (isClosed_eq (J.continuous.comp (π a).continuous)
        ((π (star a)).continuous.comp J.continuous)) z
  have hJ_I : ∀ z : H, J (Complex.I • z) = (-Complex.I) • J z := fun z ↦
    hcyc.induction (fun x ⟨a, ha⟩ ↦ by
      subst ha
      rw [show Complex.I • π a ξ = π (Complex.I • a) ξ by simp, hJ_apply (Complex.I • a),
        show π (star (Complex.I • a)) ξ = (-Complex.I) • π (star a) ξ by simp, hJ_apply a])
      (isClosed_eq (J.continuous.comp (continuous_const.smul continuous_id))
        (continuous_const.smul J.continuous)) z
  have hJ_inner_re : ∀ u v : H, (⟪J u, J v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := fun u v ↦ by
    have hadd := congrArg (· ^ 2) (J.norm_map (u + v))
    have hsub := congrArg (· ^ 2) (J.norm_map (u - v))
    rw [J.map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), J.norm_map, J.norm_map] at hadd
    rw [J.map_sub, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), J.norm_map, J.norm_map] at hsub
    simp only [RCLike.re_eq_complex_re] at hadd hsub; linarith
  have hJ_comm_sa : ∀ {R : H →L[ℂ] H}, R ∈ π.toNonUnitalStarAlgHom.commutant →
      IsSelfAdjoint R → ∀ z : H, J (R (J z)) = R z := by
    intro R hR hR_sa z
    have hR_adj : R† = R := hR_sa.adjoint_eq
    have hR_comm : ∀ x : A, R * π x = π x * R :=
      fun x ↦ NonUnitalStarAlgHom.mem_commutant_iff.mp hR x
    have hJRξ : J (R ξ) = R ξ := by
      have horth : ∀ a : A, (⟪J (R ξ) - R ξ, π a ξ⟫_ℂ).re = 0 := fun a ↦ by
        have h_eq : (⟪J (R ξ), π a ξ⟫_ℂ).re = (⟪R ξ, π a ξ⟫_ℂ).re := by
          calc (⟪J (R ξ), π a ξ⟫_ℂ).re
            _ = (⟪J (R ξ), J (π (star a) ξ)⟫_ℂ).re := by rw [hJ_apply (star a), star_star]
            _ = (⟪R ξ, π (star a) ξ⟫_ℂ).re := hJ_inner_re (R ξ) (π (star a) ξ)
            _ = (⟪ξ, R (π (star a) ξ)⟫_ℂ).re := by
                rw [← ContinuousLinearMap.adjoint_inner_right, hR_adj]
            _ = (⟪ξ, π (star a) (R ξ)⟫_ℂ).re := by
                rw [← mul_apply_eq_comp, hR_comm (star a), mul_apply_eq_comp]
            _ = (⟪π a ξ, R ξ⟫_ℂ).re := by
                rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                  ← map_star, star_star]
            _ = (⟪R ξ, π a ξ⟫_ℂ).re := by rw [← inner_conj_symm (R ξ) (π a ξ), Complex.conj_re]
        rw [inner_sub_left, Complex.sub_re, h_eq, sub_self]
      have hall : ∀ w : H, (⟪J (R ξ) - R ξ, w⟫_ℂ).re = 0 := hcyc.induction
        (fun x ⟨a, ha⟩ ↦ ha ▸ horth a)
        (isClosed_eq (Complex.continuous_re.comp (continuous_inner.comp
          (continuous_const.prodMk continuous_id))) continuous_const)
      have h1 := hall (J (R ξ) - R ξ)
      rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h1
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
    refine hcyc.induction (fun x ⟨b, hb⟩ ↦ by
      subst hb; dsimp only
      rw [hJ_apply b, ← mul_apply_eq_comp, hR_comm (star b), mul_apply_eq_comp,
        hJ_rep (star b) (R ξ), star_star, hJRξ, ← mul_apply_eq_comp, ← hR_comm b,
        mul_apply_eq_comp])
      (isClosed_eq (J.continuous.comp (R.continuous.comp J.continuous)) R.continuous) z
  have hJ_comm : ∀ {R : H →L[ℂ] H}, R ∈ π.toNonUnitalStarAlgHom.commutant →
      ∀ z : H, J (R (J z)) = (R†) z := fun {R} hR z ↦ by
    let R₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (R + R†)
    let R₂ : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (R - R†)
    have hR_adj_mem : R† ∈ π.toNonUnitalStarAlgHom.commutant :=
      (ContinuousLinearMap.star_eq_adjoint R) ▸ star_mem hR
    have hhalf : starRingEnd ℂ (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
    have hci : starRingEnd ℂ (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      rw [map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I]; ring
    have hR₁_sa : IsSelfAdjoint R₁ := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
        ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      simp only [R₁, smul_apply, add_apply, inner_smul_left, inner_smul_right, inner_add_left,
        inner_add_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, hhalf]
      ring
    have hR₂_sa : IsSelfAdjoint R₂ := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
        ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      simp only [R₂, smul_apply, sub_apply, inner_smul_left, inner_smul_right, inner_sub_left,
        inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, hci]
      ring
    have hc : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = 2⁻¹ := by
      rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    have hR_eq : R = R₁ + Complex.I • R₂ := by
      dsimp [R₁, R₂]
      rw [smul_smul, hc, ← smul_add, show (R + R†) + (R - R†) = (2 : ℂ) • R by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hRadj_eq : R† = R₁ - Complex.I • R₂ := by
      dsimp [R₁, R₂]
      rw [smul_smul, hc, ← smul_sub, show (R + R†) - (R - R†) = (2 : ℂ) • R† by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    calc J (R (J z)) = J (R₁ (J z) + Complex.I • R₂ (J z)) := by rw [hR_eq]; rfl
      _ = J (R₁ (J z)) + J (Complex.I • R₂ (J z)) := J.map_add _ _
      _ = R₁ z + (-Complex.I) • R₂ z := by
          rw [hJ_comm_sa (SMulMemClass.smul_mem _ (add_mem hR hR_adj_mem)) hR₁_sa z, hJ_I,
            hJ_comm_sa (SMulMemClass.smul_mem _ (sub_mem hR hR_adj_mem)) hR₂_sa z]
      _ = (R†) z := by rw [hRadj_eq]; simp [sub_eq_add_neg]
  ext z
  have hS_adj : S† ∈ π.toNonUnitalStarAlgHom.commutant :=
    (ContinuousLinearMap.star_eq_adjoint S) ▸ star_mem hS
  have hT_adj : T† ∈ π.toNonUnitalStarAlgHom.commutant :=
    (ContinuousLinearMap.star_eq_adjoint T) ▸ star_mem hT
  have hST_eq : ((S† * T†)†) z = (T * S) z := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]; rfl
  calc (S * T) z = ((S†)†) (((T†)†) z) := by
        rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]; rfl
    _ = J ((S†) (J (J ((T†) (J z))))) := by rw [← hJ_comm hT_adj z, ← hJ_comm hS_adj _]
    _ = J ((S† * T†) (J z)) := by rw [hJ_invol]; rfl
    _ = ((S† * T†)†) z := hJ_comm (mul_mem hS_adj hT_adj) z
    _ = (T * S) z := hST_eq

/-- If a unital $*$-representation $\pi : A \to \mathcal{B}(H)$ of a $C^*$-algebra $A$ is
topologically irreducible, then the generated concrete von Neumann algebra $\pi(A)''$ equals
$\top$. -/
theorem adjoin_range_eq_top_of_isIrreducible {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : π.toNonUnitalStarAlgHom.IsIrreducible) :
    adjoin (Set.range π) = ⊤ :=
  (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top.mp hπ).2

end CyclicCommutant

/-! ### Section 3: Hilbert Direct-Sum Representation, Compression, and Central Cover Lifting -/

section DirectSumCentralLift

/-- Canonical isometric embedding of the `i`-th Hilbert summand `H i` into the Hilbert direct sum
`lp H 2`. -/
noncomputable def summandIsometry {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] (i : ι) :
    H i →L[ℂ] lp H 2 := by
  classical
  exact lp.singleContinuousLinearMap ℂ H 2 i

/-- Definitional unfolding of `VonNeumannAlgebra.summandIsometry`. -/
theorem summandIsometry_def {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [DecidableEq ι] (i : ι) :
    summandIsometry H i = lp.singleContinuousLinearMap ℂ H 2 i := by
  dsimp [summandIsometry]; congr 1; funext a b; exact Subsingleton.elim _ _

/-- Applying `summandIsometry H i` to `x` yields `lp.single 2 i x`. -/
@[simp, grind =]
theorem summandIsometry_apply {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [DecidableEq ι] (i : ι) (x : H i) :
    summandIsometry H i x = lp.single 2 i x := by
  rw [summandIsometry_def, lp.singleContinuousLinearMap_apply]

/-- The adjoint of `summandIsometry H i` is coordinate evaluation `lp.evalCLM ℂ H 2 i`. -/
@[simp]
theorem adjoint_summandIsometry {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (i : ι) :
    (summandIsometry H i).adjoint = lp.evalCLM ℂ H 2 i := by
  classical
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [summandIsometry_apply, lp.evalCLM_apply]; exact (lp.inner_single_right i y x).symm

/-- Applying `(summandIsometry H i).adjoint` to `y : lp H 2` extracts the `i`-th coordinate
`y i`. -/
theorem adjoint_summandIsometry_apply {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (i : ι) (y : lp H 2) :
    (summandIsometry H i).adjoint y = y i := by rw [adjoint_summandIsometry, lp.evalCLM_apply]

/-- Composing `(summandIsometry H i).adjoint` with `summandIsometry H i` yields the identity on
`H i`. -/
theorem adjoint_summandIsometry_comp_self {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (i : ι) :
    (summandIsometry H i).adjoint ∘L summandIsometry H i = ContinuousLinearMap.id ℂ (H i) := by
  classical
  ext x
  simp

/-- Distinct summand isometries have orthogonal ranges:
`(summandIsometry H i).adjoint ∘L summandIsometry H j = 0` for `i ≠ j`. -/
theorem adjoint_summandIsometry_comp_of_ne {ι : Type*} (H : ι → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] {i j : ι} (hij : i ≠ j) :
    (summandIsometry H i).adjoint ∘L summandIsometry H j = 0 := by
  classical
  ext x
  rw [ContinuousLinearMap.comp_apply, summandIsometry_apply, adjoint_summandIsometry_apply,
    lp.single_apply_ne 2 j x hij, zero_apply]

/-- The Hilbert direct sum $\bigoplus_{i} \pi_i : A \to \mathcal{B}(\ell^2(\iota, H))$ of a
family of unital $*$-representations $\pi_i : A \to \mathcal{B}(H_i)$. -/
noncomputable def directSumRep {A : Type*} [CStarAlgebra A] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) :
    A →⋆ₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  toFun a :=
    lp.mapCLM 2 (fun i ↦ π i a) (norm_nonneg a)
      (fun i ↦ NonUnitalStarAlgHom.norm_apply_le (π i) a)
  map_one' := by ext x i; simp
  map_mul' a b := by ext x i; simp
  map_zero' := by ext x i; simp
  map_add' a b := by ext x i; simp
  commutes' c := by ext x i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    have h1 : star (lp.mapCLM 2 (fun i ↦ π i a) (norm_nonneg a)
        (fun i ↦ NonUnitalStarAlgHom.norm_apply_le (π i) a)) =
        lp.mapCLM 2 (fun i ↦ star (π i a)) (norm_nonneg a)
          (fun i ↦ by rw [norm_star]; exact NonUnitalStarAlgHom.norm_apply_le (π i) a) :=
      lp.star_mapCLM _ _ _ _ _
    rw [h1]; ext x i; simp [map_star]

/-- Definitional unfolding of `VonNeumannAlgebra.directSumRep`. -/
theorem directSumRep_def {A : Type*} [CStarAlgebra A] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (a : A) :
    directSumRep π a = lp.mapCLM 2 (fun i ↦ π i a) (norm_nonneg a)
      (fun i ↦ NonUnitalStarAlgHom.norm_apply_le (π i) a) := rfl

/-- Coordinatewise action of `directSumRep π a` on `lp H 2`. -/
@[simp, grind =]
theorem directSumRep_apply_apply {A : Type*} [CStarAlgebra A] {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i))
    (a : A) (x : lp H 2) (i : ι) :
    directSumRep π a x i = π i a (x i) := rfl

/-- Intertwining between `directSumRep π a` and `π i a` via `summandIsometry H i`. -/
theorem directSumRep_comp_summandIsometry {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (a : A) (i : ι) :
    directSumRep π a ∘L summandIsometry H i = summandIsometry H i ∘L π i a := by
  classical
  ext x j
  rcases eq_or_ne j i with rfl | hj <;> simp [Pi.single_eq_of_ne, *]

/-- Intertwining between `(summandIsometry H i).adjoint` and `directSumRep π a`. -/
theorem adjoint_summandIsometry_comp_directSumRep {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (a : A) (i : ι) :
    (summandIsometry H i).adjoint ∘L directSumRep π a = π i a ∘L (summandIsometry H i).adjoint := by
  ext x; simp

/-- **Summand compression membership.** For any operator `Y` in the von Neumann algebra generated
by `directSumRep π`, its compression `(summandIsometry H i).adjoint ∘L Y ∘L summandIsometry H i`
belongs to the von Neumann algebra generated by `π i`. -/
theorem summand_compression_mem_adjoin {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i))
    {Y : lp H 2 →L[ℂ] lp H 2} (hY : Y ∈ adjoin (Set.range (directSumRep π))) (i : ι) :
    (summandIsometry H i).adjoint ∘L Y ∘L summandIsometry H i ∈ adjoin (Set.range (π i)) := by
  let V := summandIsometry H i
  rw [← (adjoin (Set.range (π i))).commutant_commutant, mem_commutant_iff]; intro R hR
  have hR_comm : ∀ a : A, R ∘L π i a = π i a ∘L R := fun a ↦ by
    have hmem := mem_commutant_iff.mp hR (π i a) (subset_adjoin _ ⟨a, rfl⟩)
    simpa [ContinuousLinearMap.mul_def] using hmem.symm
  let Rtilde : lp H 2 →L[ℂ] lp H 2 := V ∘L R ∘L V.adjoint
  have hRtilde_comm : Rtilde ∈ (adjoin (Set.range (directSumRep π))).commutant := by
    change Rtilde ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    change Rtilde ∘L directSumRep π a = directSumRep π a ∘L Rtilde
    calc Rtilde ∘L directSumRep π a
      _ = V ∘L R ∘L (V.adjoint ∘L directSumRep π a) := by
          simp only [Rtilde, ContinuousLinearMap.comp_assoc]
      _ = V ∘L (R ∘L π i a) ∘L V.adjoint := by
          dsimp [V]; rw [adjoint_summandIsometry_comp_directSumRep]
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (V ∘L π i a) ∘L R ∘L V.adjoint := by
          rw [hR_comm a]; simp only [ContinuousLinearMap.comp_assoc]
      _ = directSumRep π a ∘L Rtilde := by
          dsimp [V]; rw [← directSumRep_comp_summandIsometry]; rfl
  have hYR : Y ∘L Rtilde = Rtilde ∘L Y := mem_commutant_iff.mp hRtilde_comm Y hY
  change R ∘L (V.adjoint ∘L Y ∘L V) = (V.adjoint ∘L Y ∘L V) ∘L R
  calc R ∘L (V.adjoint ∘L Y ∘L V)
    _ = ((V.adjoint ∘L V) ∘L R ∘L V.adjoint) ∘L Y ∘L V := by
        rw [adjoint_summandIsometry_comp_self, ContinuousLinearMap.id_comp]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = V.adjoint ∘L (Y ∘L Rtilde) ∘L V := by
        rw [hYR]; simp only [Rtilde, ContinuousLinearMap.comp_assoc]
    _ = (V.adjoint ∘L Y ∘L V) ∘L R := by
        simp only [Rtilde, ContinuousLinearMap.comp_assoc]
        rw [adjoint_summandIsometry_comp_self, ContinuousLinearMap.comp_id]

/-- **Vanishing detection on summands.** An operator `Y ∈ adjoin (Set.range (directSumRep π))`
whose compression `(summandIsometry H i).adjoint ∘L Y ∘L summandIsometry H i` vanishes for every
`i : ι` is equal to `0`. -/
theorem eq_zero_of_forall_summand_compression_eq_zero {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i))
    {Y : lp H 2 →L[ℂ] lp H 2} (hY : Y ∈ adjoin (Set.range (directSumRep π)))
    (hcomp : ∀ i, (summandIsometry H i).adjoint ∘L Y ∘L summandIsometry H i = 0) :
    Y = 0 := by
  classical
  refine lp.ext_continuousLinearMap (p := 2) (by simp) fun i ↦ ?_
  let V := summandIsometry H i; let Pi : lp H 2 →L[ℂ] lp H 2 := V ∘L V.adjoint
  have hPi_comm : Pi ∈ (adjoin (Set.range (directSumRep π))).commutant := by
    change Pi ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    change Pi ∘L directSumRep π a = directSumRep π a ∘L Pi
    calc Pi ∘L directSumRep π a
      _ = V ∘L (V.adjoint ∘L directSumRep π a) := by
          simp only [Pi, ContinuousLinearMap.comp_assoc]
      _ = (V ∘L π i a) ∘L V.adjoint := by
          dsimp [V]; rw [adjoint_summandIsometry_comp_directSumRep]
          simp only [ContinuousLinearMap.comp_assoc]
      _ = directSumRep π a ∘L Pi := by
          dsimp [V]; rw [← directSumRep_comp_summandIsometry]; rfl
  have hYPi : Y * Pi = Pi * Y := mem_commutant_iff.mp hPi_comm Y hY
  refine ContinuousLinearMap.ext fun x ↦ ?_; simp only [ContinuousLinearMap.comp_apply, zero_apply]
  have hx : V x = Pi (V x) := by
    change V x = V ((V.adjoint ∘L V) x)
    rw [adjoint_summandIsometry_comp_self, ContinuousLinearMap.id_apply]
  calc Y (lp.single 2 i x) = Y (V x) := by rw [← summandIsometry_apply H i x]
    _ = (Y * Pi) (V x) := by rw [mul_apply_eq_comp, ← hx]
    _ = (Pi * Y) (V x) := by rw [hYPi]
    _ = 0 := by change V (((V.adjoint ∘L Y ∘L V) x)) = 0; rw [hcomp i, zero_apply, map_zero]

private lemma centralLift_commutant_compression {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι)
    {T₁ T₂ : lp H 2 →L[ℂ] lp H 2}
    (hT₁ : T₁ ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant)
    (hT₂ : T₂ ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) :
    (summandIsometry H i).adjoint ∘L T₁.adjoint ∘L T₂ ∘L summandIsometry H i ∈
      (π i).toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a; let V := summandIsometry H i
  have hT₁_adj : T₁.adjoint ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant :=
    (ContinuousLinearMap.star_eq_adjoint T₁) ▸ star_mem hT₁
  have h12 : (T₁.adjoint ∘L T₂) ∘L directSumRep π a = directSumRep π a ∘L (T₁.adjoint ∘L T₂) := by
    simpa [ContinuousLinearMap.mul_def] using
      NonUnitalStarAlgHom.mem_commutant_iff.mp (mul_mem hT₁_adj hT₂) a
  change (V.adjoint ∘L T₁.adjoint ∘L T₂ ∘L V) ∘L π i a =
    π i a ∘L (V.adjoint ∘L T₁.adjoint ∘L T₂ ∘L V)
  calc (V.adjoint ∘L T₁.adjoint ∘L T₂ ∘L V) ∘L π i a
    _ = V.adjoint ∘L (T₁.adjoint ∘L T₂) ∘L (directSumRep π a ∘L V) := by
        simp only [ContinuousLinearMap.comp_assoc]; rw [← directSumRep_comp_summandIsometry]
    _ = (V.adjoint ∘L directSumRep π a) ∘L (T₁.adjoint ∘L T₂) ∘L V := by
        rw [← ContinuousLinearMap.comp_assoc (T₁.adjoint ∘L T₂) (directSumRep π a) V, h12]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = π i a ∘L (V.adjoint ∘L T₁.adjoint ∘L T₂ ∘L V) := by
        rw [adjoint_summandIsometry_comp_directSumRep]
        change (π i a ∘L V.adjoint) ∘L (T₁.adjoint ∘L T₂) ∘L V = _
        simp only [ContinuousLinearMap.comp_assoc]

private lemma norm_sum_centralLift_unitary {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι)
    {u : H i →L[ℂ] H i} (hu_mem : u ∈ adjoin (Set.range (π i))) (hu_unit : star u * u = 1)
    {n : ℕ} (T : Fin n → lp H 2 →L[ℂ] lp H 2)
    (hT : ∀ k, T k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) (ξ : Fin n → H i) :
    ‖∑ k : Fin n, T k (summandIsometry H i (u (ξ k)))‖ =
      ‖∑ k : Fin n, T k (summandIsometry H i (ξ k))‖ := by
  let V := summandIsometry H i
  have hsq : ⟪∑ k : Fin n, T k (V (u (ξ k))), ∑ k : Fin n, T k (V (u (ξ k)))⟫_ℂ =
      ⟪∑ k : Fin n, T k (V (ξ k)), ∑ k : Fin n, T k (V (ξ k))⟫_ℂ := by
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let R := V.adjoint ∘L (T j).adjoint ∘L T k ∘L V
    have hR_mem := centralLift_commutant_compression π i (hT j) (hT k)
    have hRu : u * R = R * u := by
      rw [NonUnitalStarAlgHom.commutant_def] at hR_mem
      simpa [R, V] using mem_commutant_iff.mp hR_mem u hu_mem
    have h1 : ⟪T j (V (u (ξ j))), T k (V (u (ξ k)))⟫_ℂ = ⟪u (ξ j), R (u (ξ k))⟫_ℂ := by
      simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪T j (V (ξ j)), T k (V (ξ k))⟫_ℂ = ⟪ξ j, R (ξ k)⟫_ℂ := by
      simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2, ← mul_apply_eq_comp, ← hRu, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hu_unit, one_apply_eq_self]
  have hre := congrArg RCLike.re hsq
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

private lemma norm_sum_centralLift_le {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι)
    {Y : H i →L[ℂ] H i} (hY : Y ∈ adjoin (Set.range (π i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (T : Fin n → lp H 2 →L[ℂ] lp H 2)
      (_ : ∀ k, T k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) (ξ : Fin n → H i),
      ‖∑ k : Fin n, T k (summandIsometry H i (Y (ξ k)))‖ ≤
        C * ‖∑ k : Fin n, T k (summandIsometry H i (ξ k))‖ := by
  let Mi := adjoin (Set.range (π i))
  obtain ⟨u, c, hY_eq, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨Y, hY⟩ : Mi.toStarSubalgebra)
  have hY_val : Y = ∑ m : Fin 4, c m • ((u m : Mi.toStarSubalgebra) : H i →L[ℂ] H i) := by
    simpa using congrArg Subtype.val hY_eq
  refine ⟨∑ m : Fin 4, ‖c m‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun n T hT ξ ↦ ?_⟩
  have hsum_eq : ∑ k : Fin n, T k (summandIsometry H i (Y (ξ k))) = ∑ m : Fin 4, c m • ∑ k : Fin n,
      T k (summandIsometry H i (((u m : Mi.toStarSubalgebra) : H i →L[ℂ] H i) (ξ k))) := by
    rw [hY_val]; simp_rw [sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_comm
  rw [hsum_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_smul, norm_sum_centralLift_unitary π i (u m : Mi.toStarSubalgebra).property
    (congrArg Subtype.val (Unitary.coe_star_mul_self (u m))) T hT ξ]

private lemma exists_fin_rep_mem_span_centralLift {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι)
    {w : lp H 2} (hw : w ∈ Submodule.span ℂ {v : lp H 2 |
      ∃ T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant,
        ∃ ξ : H i, v = T (summandIsometry H i ξ)}) :
    ∃ (n : ℕ) (T : Fin n → lp H 2 →L[ℂ] lp H 2) (ξ : Fin n → H i),
      (∀ k, T k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) ∧
      w = ∑ k : Fin n, T k (summandIsometry H i (ξ k)) := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨T₀, hT₀, ξ₀, rfl⟩ := hv; exact ⟨1, fun _ ↦ T₀, fun _ ↦ ξ₀, fun _ ↦ hT₀, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, T₁, ξ₁, hT₁, rfl⟩ := hx; obtain ⟨n₂, T₂, ξ₂, hT₂, rfl⟩ := hy
    exact ⟨n₁ + n₂, Fin.append T₁ T₂, Fin.append ξ₁ ξ₂,
      Fin.addCases (fun j ↦ by simpa using hT₁ j) (fun j ↦ by simpa using hT₂ j),
      by rw [Fin.sum_univ_add]; simp⟩
  | smul c x _ hx =>
    obtain ⟨n, T, ξ, hT, rfl⟩ := hx
    exact ⟨n, fun k ↦ c • T k, ξ, fun k ↦ SMulMemClass.smul_mem c (hT k),
      by simp [Finset.smul_sum]⟩

private lemma exists_centralLiftOp {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι)
    {Y : H i →L[ℂ] H i} (hY : Y ∈ adjoin (Set.range (π i))) :
    let K₀ : Submodule ℂ (lp H 2) := Submodule.span ℂ {v : lp H 2 |
      ∃ T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant,
        ∃ ξ : H i, v = T (summandIsometry H i ξ)}
    let K : Submodule ℂ (lp H 2) := K₀.topologicalClosure
    let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ∃ Φ : lp H 2 →L[ℂ] lp H 2,
      Φ ∘L K.starProjection = Φ ∧
      ∀ T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant, ∀ ξ : H i,
        Φ (T (summandIsometry H i ξ)) = T (summandIsometry H i (Y ξ)) := by
  intro K₀ K hK_comp
  let V := summandIsometry H i
  obtain ⟨C, -, hC_bound⟩ := norm_sum_centralLift_le π i hY
  let φ₀Fun : K₀ → lp H 2 := fun w ↦
    let h := exists_fin_rep_mem_span_centralLift π i w.property
    ∑ k : Fin h.choose, h.choose_spec.choose k (V (Y (h.choose_spec.choose_spec.choose k)))
  have hφ₀_eq : ∀ (w : K₀) (n : ℕ) (T : Fin n → lp H 2 →L[ℂ] lp H 2)
      (_ : ∀ k, T k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) (ξ : Fin n → H i),
      (w : lp H 2) = ∑ k : Fin n, T k (V (ξ k)) →
      φ₀Fun w = ∑ k : Fin n, T k (V (Y (ξ k))) := fun w n T hT ξ hw ↦ by
    let h := exists_fin_rep_mem_span_centralLift π i w.property
    let n₀ := h.choose; let T₀ := h.choose_spec.choose; let ξ₀ := h.choose_spec.choose_spec.choose
    let T' : Fin (n₀ + n) → lp H 2 →L[ℂ] lp H 2 := Fin.append T₀ (fun k ↦ -T k)
    let ξ' : Fin (n₀ + n) → H i := Fin.append ξ₀ ξ
    have hT' : ∀ k, T' k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant :=
      Fin.addCases (fun j ↦ by simpa [T'] using h.choose_spec.choose_spec.choose_spec.1 j)
        (fun j ↦ by simpa [T'] using neg_mem (hT j))
    have hsum0 : ∑ k : Fin (n₀ + n), T' k (V (ξ' k)) = 0 := by
      rw [Fin.sum_univ_add]
      simp only [T', ξ', Fin.append_left, Fin.append_right, neg_apply, Finset.sum_neg_distrib]
      rw [← h.choose_spec.choose_spec.choose_spec.2, ← hw, add_neg_cancel]
    have hbound := hC_bound (n₀ + n) T' hT' ξ'
    rw [hsum0, norm_zero, mul_zero, norm_le_zero_iff, Fin.sum_univ_add] at hbound
    simp only [T', ξ', Fin.append_left, Fin.append_right, neg_apply,
      Finset.sum_neg_distrib] at hbound
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hbound)
  let φ₀ : K₀ →ₗ[ℂ] lp H 2 :=
    { toFun := φ₀Fun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨n₁, T₁, ξ₁, hT₁, hw₁⟩ := exists_fin_rep_mem_span_centralLift π i w₁.property
        obtain ⟨n₂, T₂, ξ₂, hT₂, hw₂⟩ := exists_fin_rep_mem_span_centralLift π i w₂.property
        have hw12 : ((w₁ + w₂ : K₀) : lp H 2) =
            ∑ k : Fin (n₁ + n₂), (Fin.append T₁ T₂) k (V ((Fin.append ξ₁ ξ₂) k)) := by
          rw [Submodule.coe_add, hw₁, hw₂, Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, V]
        have hT12 : ∀ k : Fin (n₁ + n₂),
            (Fin.append T₁ T₂) k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant :=
          Fin.addCases (motive := fun k ↦
            (Fin.append T₁ T₂) k ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant)
            (fun j ↦ by simpa using hT₁ j) (fun j ↦ by simpa using hT₂ j)
        rw [hφ₀_eq (w₁ + w₂) (n₁ + n₂) (Fin.append T₁ T₂) hT12 (Fin.append ξ₁ ξ₂) hw12,
          Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, hφ₀_eq w₁ n₁ T₁ hT₁ ξ₁ hw₁,
          hφ₀_eq w₂ n₂ T₂ hT₂ ξ₂ hw₂]
      map_smul' := fun c w ↦ by
        obtain ⟨n, T, ξ, hT, hw⟩ := exists_fin_rep_mem_span_centralLift π i w.property
        rw [hφ₀_eq (c • w) n (fun k ↦ c • T k) (fun k ↦ SMulMemClass.smul_mem c (hT k)) ξ
          (by rw [SetLike.val_smul, hw, Finset.smul_sum]; simp only [smul_apply, V]),
          RingHom.id_apply, hφ₀_eq w n T hT ξ hw, Finset.smul_sum]; simp only [smul_apply] }
  let incl : K₀ →ₗ[ℂ] K := Submodule.inclusion (Submodule.le_topologicalClosure K₀)
  refine ⟨φ₀.extendOfNorm incl ∘L K.orthogonalProjectionOnto, ?_, fun T hT ξ ↦ ?_⟩
  · ext v; simp only [ContinuousLinearMap.comp_apply]
    rw [show K.starProjection v = (K.orthogonalProjectionOnto v : lp H 2) from rfl,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · have hvK₀ : T (V ξ) ∈ K₀ := Submodule.subset_span ⟨T, hT, ξ, rfl⟩
    have hincl : DenseRange incl := fun x ↦ by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨y, hyK₀, hyx⟩ := Metric.mem_closure_iff.mp x.property ε hε
      exact ⟨incl ⟨y, hyK₀⟩, ⟨⟨y, hyK₀⟩, rfl⟩, hyx⟩
    have hnorm : ∀ w : K₀, ‖φ₀ w‖ ≤ C * ‖incl w‖ := fun w ↦ by
      obtain ⟨n, T', ξ', hT', hw⟩ := exists_fin_rep_mem_span_centralLift π i w.property
      change ‖φ₀Fun w‖ ≤ C * ‖(w : lp H 2)‖; rw [hφ₀_eq w n T' hT' ξ' hw, hw]
      exact hC_bound n T' hT' ξ'
    simp only [ContinuousLinearMap.comp_apply]
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T (V ξ),
      Submodule.le_topologicalClosure K₀ hvK₀⟩, show (⟨T (V ξ),
      Submodule.le_topologicalClosure K₀ hvK₀⟩ : K) = incl ⟨T (V ξ), hvK₀⟩ from rfl,
      LinearMap.extendOfNorm_eq hincl ⟨C, hnorm⟩ ⟨T (V ξ), hvK₀⟩]
    change φ₀Fun ⟨T (V ξ), hvK₀⟩ = T (V (Y ξ))
    rw [hφ₀_eq ⟨T (V ξ), hvK₀⟩ 1 (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ ξ)
      (by simp only [Fin.sum_univ_one])]; simp only [Fin.sum_univ_one]

/-- **Central cover projection and central lifting for direct-sum representations.** For each
summand `i : ι` of a Hilbert direct-sum representation `directSumRep π`, let `Z` be the orthogonal
projection onto the closed subspace generated by $\{T V_i \xi : T \in (\bigoplus \pi)(A)',\,
\xi \in H_i\}$. Then:
1. `Z` lies in the generated von Neumann algebra `adjoin (Set.range (directSumRep π))`;
2. there exists a non-unital $*$-algebra homomorphism
   `Ψ : (adjoin (Set.range (π i))).toStarSubalgebra →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2)`
   taking values in `adjoin (Set.range (directSumRep π))` such that `Ψ 1 = Z`,
   `Ψ ⟨π i a, subset_adjoin (Set.range (π i)) ⟨a, rfl⟩⟩ = Z ∘L directSumRep π a` for all `a : A`,
   and `(summandIsometry H i).adjoint ∘L Ψ Y ∘L summandIsometry H i = (Y : H i →L[ℂ] H i)` for all
   `Y ∈ adjoin (Set.range (π i))`. -/
theorem exists_directSumCentralLift {A : Type*} [CStarAlgebra A] {ι : Type*}
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) (i : ι) :
    let K₀ : Submodule ℂ (lp H 2) := Submodule.span ℂ {v : lp H 2 |
      ∃ T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant,
        ∃ ξ : H i, v = T (summandIsometry H i ξ)}
    let K : Submodule ℂ (lp H 2) := K₀.topologicalClosure
    let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let Z : lp H 2 →L[ℂ] lp H 2 := K.starProjection
    Z ∈ adjoin (Set.range (directSumRep π)) ∧
      ∃ Ψ : (adjoin (Set.range (π i))).toStarSubalgebra →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2),
        (∀ Y, Ψ Y ∈ adjoin (Set.range (directSumRep π))) ∧
        Ψ 1 = Z ∧
        (∀ a, Ψ ⟨π i a, subset_adjoin (Set.range (π i)) ⟨a, rfl⟩⟩ = Z ∘L directSumRep π a) ∧
        (∀ Y, (summandIsometry H i).adjoint ∘L Ψ Y ∘L summandIsometry H i =
          (Y : H i →L[ℂ] H i)) := by
  intro K₀ K hK_comp Z
  let V := summandIsometry H i
  let M := adjoin (Set.range (directSumRep π)); let Mi := adjoin (Set.range (π i))
  have hK_inv : ∀ R ∈ M.commutant, ∀ v ∈ K, R v ∈ K := fun R (hR : R ∈
      (directSumRep π).toNonUnitalStarAlgHom.commutant) ↦
    Submodule.topologicalClosure_minimal (s := K₀) (t := K.comap (R : lp H 2 →ₗ[ℂ] lp H 2))
      (Submodule.span_le.mpr fun v ⟨T, hT, ξ, hv⟩ ↦ by
        subst hv; change R (T (V ξ)) ∈ K; rw [← mul_apply_eq_comp]
        exact Submodule.le_topologicalClosure K₀
          (Submodule.subset_span ⟨R * T, mul_mem hR hT, ξ, rfl⟩))
      ((Submodule.isClosed_topologicalClosure _).preimage R.continuous)
  have hZ_comm : ∀ R ∈ M.commutant, Commute Z R := fun R hR ↦
    (Submodule.isReducing_coe_iff_commute_starProjection (U := K) (A := R)).mp
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
        ⟨hK_inv R hR, (ContinuousLinearMap.star_eq_adjoint R) ▸ hK_inv (star R) (star_mem hR)⟩)
  have hZ_mem : Z ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]; exact fun R hR ↦ (hZ_comm R hR).symm.eq
  have hZ_comm_rep : ∀ a : A, Commute Z (directSumRep π a) := fun a ↦ by
    have hK_rep : ∀ a' : A, ∀ v ∈ K, directSumRep π a' v ∈ K := fun a' ↦
      Submodule.topologicalClosure_minimal (s := K₀)
        (t := K.comap (directSumRep π a' : lp H 2 →ₗ[ℂ] lp H 2))
        (Submodule.span_le.mpr fun v ⟨T, hT, ξ, hv⟩ ↦ by
          subst hv; change directSumRep π a' (T (V ξ)) ∈ K
          have hcomm : directSumRep π a' * T = T * directSumRep π a' := by
            simpa using (NonUnitalStarAlgHom.mem_commutant_iff.mp hT a').symm
          rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]
          change T ((directSumRep π a' ∘L V) ξ) ∈ K
          rw [directSumRep_comp_summandIsometry, ContinuousLinearMap.comp_apply]
          exact Submodule.le_topologicalClosure K₀ (Submodule.subset_span ⟨T, hT, π i a' ξ, rfl⟩))
        ((Submodule.isClosed_topologicalClosure _).preimage (directSumRep π a').continuous)
    exact (Submodule.isReducing_coe_iff_commute_starProjection (U := K) (A := directSumRep π a)).mp
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hK_rep a, fun v hv ↦ by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; exact hK_rep (star a) v hv⟩)
  let ΨFun : Mi.toStarSubalgebra → (lp H 2 →L[ℂ] lp H 2) :=
    fun Y ↦ (exists_centralLiftOp π i Y.property).choose
  have hΨ_compZ : ∀ Y, ΨFun Y ∘L Z = ΨFun Y :=
    fun Y ↦ (exists_centralLiftOp π i Y.property).choose_spec.1
  have hΨ_apply : ∀ (Y : Mi.toStarSubalgebra) (T : lp H 2 →L[ℂ] lp H 2)
      (_ : T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant) (ξ : H i),
      ΨFun Y (T (V ξ)) = T (V ((Y : H i →L[ℂ] H i) ξ)) :=
    fun Y T hT ξ ↦ (exists_centralLiftOp π i Y.property).choose_spec.2 T hT ξ
  have hΨ_ext : ∀ {A B : lp H 2 →L[ℂ] lp H 2}, A ∘L Z = A → B ∘L Z = B →
      (∀ T ∈ (directSumRep π).toNonUnitalStarAlgHom.commutant, ∀ ξ : H i,
        A (T (V ξ)) = B (T (V ξ))) → A = B := fun {A B} hAZ hBZ hgen ↦
    ContinuousLinearMap.ext fun v ↦ by
      rw [← hAZ, ← hBZ]
      exact (Submodule.topologicalClosure_minimal (s := K₀) (t := LinearMap.eqLocus A B)
        (Submodule.span_le.mpr fun w ⟨T, hT, ξ, hw⟩ ↦ by subst hw; exact hgen T hT ξ)
        (isClosed_eq A.continuous B.continuous)) (K.starProjection_apply_mem v)
  have hZ_compZ : Z ∘L Z = Z := by
    rw [← ContinuousLinearMap.mul_def]
    exact (isStarProjection_starProjection (U := K)).isIdempotentElem.eq
  have hΨ_one : ΨFun 1 = Z := hΨ_ext (hΨ_compZ 1) hZ_compZ fun T hT ξ ↦ by
    rw [hΨ_apply 1 T hT ξ]
    exact (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure K₀ (Submodule.subset_span ⟨T, hT, ξ, rfl⟩))).symm
  have hΨ_zero : ΨFun 0 = 0 := hΨ_ext (hΨ_compZ 0) (ContinuousLinearMap.zero_comp Z)
    fun T hT ξ ↦ by rw [hΨ_apply 0 T hT ξ]; simp
  have hΨ_add : ∀ Y₁ Y₂ : Mi.toStarSubalgebra, ΨFun (Y₁ + Y₂) = ΨFun Y₁ + ΨFun Y₂ :=
    fun Y₁ Y₂ ↦ hΨ_ext (hΨ_compZ (Y₁ + Y₂))
      (by rw [ContinuousLinearMap.add_comp, hΨ_compZ Y₁, hΨ_compZ Y₂])
      fun T hT ξ ↦ by rw [hΨ_apply (Y₁ + Y₂) T hT ξ]; simp [hΨ_apply Y₁ T hT ξ, hΨ_apply Y₂ T hT ξ]
  have hΨ_smul : ∀ (c : ℂ) (Y : Mi.toStarSubalgebra), ΨFun (c • Y) = c • ΨFun Y :=
    fun c Y ↦ hΨ_ext (hΨ_compZ (c • Y)) (by rw [ContinuousLinearMap.smul_comp, hΨ_compZ Y])
      fun T hT ξ ↦ by rw [hΨ_apply (c • Y) T hT ξ]; simp [hΨ_apply Y T hT ξ]
  have hΨ_mul : ∀ Y₁ Y₂ : Mi.toStarSubalgebra, ΨFun (Y₁ * Y₂) = ΨFun Y₁ * ΨFun Y₂ := fun Y₁ Y₂ ↦
    hΨ_ext (hΨ_compZ (Y₁ * Y₂)) (by
      change ΨFun Y₁ ∘L (ΨFun Y₂ ∘L Z) = ΨFun Y₁ ∘L ΨFun Y₂; rw [hΨ_compZ Y₂])
      fun T hT ξ ↦ by
        rw [hΨ_apply (Y₁ * Y₂) T hT ξ, mul_apply_eq_comp, hΨ_apply Y₂ T hT ξ,
          hΨ_apply Y₁ T hT ((Y₂ : H i →L[ℂ] H i) ξ)]; rfl
  have hZ_left : ∀ Y : Mi.toStarSubalgebra, Z ∘L ΨFun Y = ΨFun Y := fun Y ↦
    hΨ_ext (by rw [ContinuousLinearMap.comp_assoc, hΨ_compZ Y]) (hΨ_compZ Y) fun T hT ξ ↦ by
      rw [ContinuousLinearMap.comp_apply, hΨ_apply Y T hT ξ]
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure K₀ (Submodule.subset_span ⟨T, hT, _, rfl⟩))
  have hΨ_star : ∀ Y : Mi.toStarSubalgebra, ΨFun (star Y) = star (ΨFun Y) := fun Y ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro u v
    let Mright (x : lp H 2) : Submodule ℂ (lp H 2) :=
      { carrier := {y : lp H 2 | ⟪ΨFun (star Y) x, y⟫_ℂ = ⟪x, ΨFun Y y⟫_ℂ}
        add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
          simp only [Set.mem_ofPred_eq, inner_add_right, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        zero_mem' := by simp
        smul_mem' := fun c {y} hy ↦ by
          simp only [Set.mem_ofPred_eq, inner_smul_right, map_smul] at hy ⊢; rw [hy] }
    have hK_inner : ∀ x ∈ K, ∀ y ∈ K, ⟪ΨFun (star Y) x, y⟫_ℂ = ⟪x, ΨFun Y y⟫_ℂ := fun x hx ↦
      Submodule.topologicalClosure_minimal (s := K₀) (t := Mright x)
        (Submodule.span_le.mpr fun w ⟨T₂, hT₂, ξ₂, hw⟩ ↦ by
          subst hw
          let Mleft : Submodule ℂ (lp H 2) :=
            { carrier := {z : lp H 2 |
                ⟪ΨFun (star Y) z, T₂ (V ξ₂)⟫_ℂ = ⟪z, ΨFun Y (T₂ (V ξ₂))⟫_ℂ}
              add_mem' := fun {x₁ x₂} h₁ h₂ ↦ by
                simp only [Set.mem_ofPred_eq, map_add, inner_add_left] at h₁ h₂ ⊢; rw [h₁, h₂]
              zero_mem' := by simp
              smul_mem' := fun c {z} hz ↦ by
                simp only [Set.mem_ofPred_eq, map_smul, inner_smul_left] at hz ⊢; rw [hz] }
          exact Submodule.topologicalClosure_minimal (s := K₀) (t := Mleft)
            (Submodule.span_le.mpr fun z ⟨T₁, hT₁, ξ₁, hz⟩ ↦ by
              subst hz
              change ⟪ΨFun (star Y) (T₁ (V ξ₁)), T₂ (V ξ₂)⟫_ℂ =
                ⟪T₁ (V ξ₁), ΨFun Y (T₂ (V ξ₂))⟫_ℂ
              rw [hΨ_apply (star Y) T₁ hT₁ ξ₁, hΨ_apply Y T₂ hT₂ ξ₂]
              let R := V.adjoint ∘L T₁.adjoint ∘L T₂ ∘L V
              have hR_mem := centralLift_commutant_compression π i hT₁ hT₂
              have hRY : R * (Y : H i →L[ℂ] H i) = (Y : H i →L[ℂ] H i) * R := by
                rw [NonUnitalStarAlgHom.commutant_def] at hR_mem
                exact (mem_commutant_iff.mp hR_mem (Y : H i →L[ℂ] H i) Y.property).symm
              calc ⟪T₁ (V (((star Y : Mi.toStarSubalgebra) : H i →L[ℂ] H i) ξ₁)), T₂ (V ξ₂)⟫_ℂ
                _ = ⟪(Y : H i →L[ℂ] H i).adjoint ξ₁, R ξ₂⟫_ℂ := by
                    simp [R, ContinuousLinearMap.adjoint_inner_right]; rfl
                _ = ⟪ξ₁, (R * (Y : H i →L[ℂ] H i)) ξ₂⟫_ℂ := by
                    rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← hRY]
                _ = ⟪T₁ (V ξ₁), T₂ (V ((Y : H i →L[ℂ] H i) ξ₂))⟫_ℂ := by
                    simp [R, ContinuousLinearMap.adjoint_inner_right])
            (isClosed_eq ((ΨFun (star Y)).continuous.inner continuous_const)
              (continuous_id.inner continuous_const)) hx)
        (isClosed_eq (continuous_const.inner continuous_id)
          (continuous_const.inner (ΨFun Y).continuous))
    have hZ_sa : Z.adjoint = Z :=
      (isStarProjection_starProjection (U := K)).isSelfAdjoint.adjoint_eq
    calc ⟪ΨFun (star Y) u, v⟫_ℂ
      _ = ⟪(Z ∘L (ΨFun (star Y) ∘L Z)) u, v⟫_ℂ := by rw [hΨ_compZ (star Y), hZ_left (star Y)]
      _ = ⟪ΨFun (star Y) (Z u), Z v⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_right, hZ_sa]
      _ = ⟪Z u, ΨFun Y (Z v)⟫_ℂ :=
          hK_inner (Z u) (K.starProjection_apply_mem u) (Z v) (K.starProjection_apply_mem v)
      _ = ⟪u, (Z ∘L (ΨFun Y ∘L Z)) v⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_right, hZ_sa]
      _ = ⟪u, ΨFun Y v⟫_ℂ := by rw [hΨ_compZ Y, hZ_left Y]
  let Ψ : Mi.toStarSubalgebra →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) :=
    { toFun := ΨFun, map_mul' := hΨ_mul, map_zero' := hΨ_zero, map_add' := hΨ_add,
      map_smul' := hΨ_smul, map_star' := hΨ_star }
  refine ⟨hZ_mem, Ψ, fun Y ↦ ?_, hΨ_one, fun a ↦ ?_, fun Y ↦ ?_⟩
  · change ΨFun Y ∈ M; rw [← M.commutant_commutant, mem_commutant_iff]; intro R hR
    have hRZ : R ∘L Z = Z ∘L R := by
      rw [← ContinuousLinearMap.mul_def, (hZ_comm R hR).symm.eq, ContinuousLinearMap.mul_def]
    have h1 : (R ∘L ΨFun Y) ∘L Z = R ∘L ΨFun Y := by rw [ContinuousLinearMap.comp_assoc, hΨ_compZ Y]
    have h2 : (ΨFun Y ∘L R) ∘L Z = ΨFun Y ∘L R := by
      rw [ContinuousLinearMap.comp_assoc, hRZ, ← ContinuousLinearMap.comp_assoc, hΨ_compZ Y]
    change R ∘L ΨFun Y = ΨFun Y ∘L R; refine hΨ_ext h1 h2 fun T hT ξ ↦ ?_
    change R (ΨFun Y (T (V ξ))) = ΨFun Y (R (T (V ξ)))
    rw [hΨ_apply Y T hT ξ, ← mul_apply_eq_comp, ← hΨ_apply Y (R * T) (mul_mem hR hT) ξ,
      mul_apply_eq_comp]
  · have hZda : directSumRep π a ∘L Z = Z ∘L directSumRep π a := by
      rw [← ContinuousLinearMap.mul_def, (hZ_comm_rep a).symm.eq, ContinuousLinearMap.mul_def]
    refine hΨ_ext (hΨ_compZ ⟨π i a, subset_adjoin (Set.range (π i)) ⟨a, rfl⟩⟩)
      (by rw [ContinuousLinearMap.comp_assoc, hZda, ← ContinuousLinearMap.comp_assoc, hZ_compZ])
      fun T hT ξ ↦ ?_
    change ΨFun ⟨π i a, subset_adjoin (Set.range (π i)) ⟨a, rfl⟩⟩ (T (V ξ)) =
      Z (directSumRep π a (T (V ξ)))
    rw [hΨ_apply ⟨π i a, subset_adjoin (Set.range (π i)) ⟨a, rfl⟩⟩ T hT ξ]
    have hcomm : directSumRep π a * T = T * directSumRep π a := by
      simpa using (NonUnitalStarAlgHom.mem_commutant_iff.mp hT a).symm
    have hTda : directSumRep π a (T (V ξ)) = T (V (π i a ξ)) := by
      change (directSumRep π a * T) (V ξ) = T (V (π i a ξ)); rw [hcomm, mul_apply_eq_comp]
      change T ((directSumRep π a ∘L V) ξ) = T (V (π i a ξ))
      rw [directSumRep_comp_summandIsometry, ContinuousLinearMap.comp_apply]
    rw [hTda]; exact (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure K₀ (Submodule.subset_span ⟨T, hT, π i a ξ, rfl⟩))).symm
  · ext ξ; have happ := hΨ_apply Y 1 (one_mem _) ξ; simp only [one_apply_eq_self] at happ
    change V.adjoint (ΨFun Y (V ξ)) = (Y : H i →L[ℂ] H i) ξ
    rw [happ, ← ContinuousLinearMap.comp_apply, adjoint_summandIsometry_comp_self,
      ContinuousLinearMap.id_apply]

end DirectSumCentralLift

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteWitnesses

/-- The unital scalar $*$-representation `c ↦ c • 1` of `ℂ` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def scalarTwoStarAlgHom :
    ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun c := c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  map_one' := one_smul ℂ _
  map_mul' c₁ c₂ := by rw [smul_mul_smul_comm, mul_one]
  map_zero' := zero_smul ℂ _
  map_add' c₁ c₂ := by ext v; simp [add_smul]
  commutes' c := by ext v; simp [Algebra.algebraMap_eq_smul_one]
  map_star' c := by rw [star_smul, star_one]

/-- Definitional unfolding of `VonNeumannAlgebra.scalarTwoStarAlgHom`. -/
theorem scalarTwoStarAlgHom_def (c : ℂ) :
    scalarTwoStarAlgHom c =
      c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by ext v; rfl

/-- Action of `scalarTwoStarAlgHom c` on a vector `v : EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =]
theorem scalarTwoStarAlgHom_apply (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    scalarTwoStarAlgHom c v = c • v := by
  rw [scalarTwoStarAlgHom_def, smul_apply, one_apply_eq_self]

/-- Every operator on `EuclideanSpace ℂ (Fin 2)` belongs to the commutant of
`scalarTwoStarAlgHom`. -/
@[simp]
theorem commutant_scalarTwoStarAlgHom :
    scalarTwoStarAlgHom.toNonUnitalStarAlgHom.commutant = ⊤ := by
  ext T; simp only [NonUnitalStarAlgHom.mem_commutant_iff, mem_top, iff_true]
  intro c; ext v i; simp

/-- No vector `ξ : EuclideanSpace ℂ (Fin 2)` is cyclic for `scalarTwoStarAlgHom`, because the
orbit `ℂ · ξ` is a one-dimensional closed proper subspace. -/
theorem not_denseRange_scalarTwoStarAlgHom (ξ : EuclideanSpace ℂ (Fin 2)) :
    ¬ DenseRange (fun c : ℂ ↦ scalarTwoStarAlgHom c ξ) := by
  intro hcyc
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {ξ}
  have hsub : Set.range (fun c : ℂ ↦ scalarTwoStarAlgHom c ξ) ⊆ (K : Set _) := by
    rintro _ ⟨c, rfl⟩; dsimp only; rw [scalarTwoStarAlgHom_apply]
    exact Submodule.smul_mem K c (Submodule.subset_span (Set.mem_singleton ξ))
  have htop : K = ⊤ := SetLike.coe_injective (Set.eq_univ_iff_forall.mpr fun v ↦
    closure_minimal hsub K.isClosed_of_finiteDimensional (hcyc v))
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp
    (htop ▸ Submodule.mem_top : (PiLp.single 2 (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) ∈ K)
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
    (htop ▸ Submodule.mem_top : (PiLp.single 2 (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) ∈ K)
  have h00 : c₀ * ξ 0 = 1 := by simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hc₀
  have h10 : c₁ * ξ 0 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hc₁
  have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h10).resolve_right (right_ne_zero_of_mul_eq_one h00)
  have h11 : c₁ * ξ 1 = 1 := by simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hc₁
  rw [hc₁0, zero_mul] at h11; exact zero_ne_one h11

/-- Sharpness witness for `comm_of_commCStarAlgebra_of_denseRange`: on the `[Nontrivial]` space
`EuclideanSpace ℂ (Fin 2)`, `scalarTwoStarAlgHom` is a unital $*$-representation of the commutative
$C^*$-algebra `ℂ` lacking a cyclic vector, and its commutant is non-commutative. -/
theorem exists_noncomm_mem_commutant_scalarTwoStarAlgHom :
    ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      S ∈ scalarTwoStarAlgHom.toNonUnitalStarAlgHom.commutant ∧
      T ∈ scalarTwoStarAlgHom.toNonUnitalStarAlgHom.commutant ∧ S * T ≠ T * S := by
  let S := diagTwoStarAlgHom ![1, 0]
  let swapLM : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  let T := swapLM.toContinuousLinearMap
  refine ⟨S, T, by simp, by simp, fun heq ↦ ?_⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (1 : Fin 2) (1 : ℂ)
  have hST : (S * T) e₁ 0 = 1 := by simp [S, T, swapLM, e₁]
  have hTS : (T * S) e₁ 0 = 0 := by simp [S, T, swapLM, e₁]
  exact one_ne_zero (hST.symm.trans
    ((congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (DFunLike.congr_fun heq e₁)).trans hTS))

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the diagonal representation
`diagTwoStarAlgHom` of `Fin 2 → ℂ` has a cyclic vector, so its commutant is commutative, and
the identity representation on `EuclideanSpace ℂ (Fin 2)` generates `⊤`. -/
theorem diagTwoDirectSumWitness :
    (∀ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      S ∈ diagTwoStarAlgHom.toNonUnitalStarAlgHom.commutant →
      T ∈ diagTwoStarAlgHom.toNonUnitalStarAlgHom.commutant → S * T = T * S) ∧
    (adjoin (Set.range (StarAlgHom.id ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) = ⊤) := by
  refine ⟨fun S T hS hT ↦ ?_, adjoin_range_eq_top_of_isIrreducible _ StarAlgHom.isIrreducible_id⟩
  refine comm_of_commCStarAlgebra_of_denseRange diagTwoStarAlgHom (WithLp.toLp 2 ![1, 1]) ?_ hS hT
  intro v; refine subset_closure ⟨fun i ↦ v i, ?_⟩; ext i; fin_cases i <;> simp

end ConcreteWitnesses

end VonNeumannAlgebra
