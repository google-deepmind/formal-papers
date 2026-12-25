/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Invariant-Subspace Extension, Cyclic-Separating Transport, and Tracial Commutation

This module provides (under standard Lean axioms) operator-algebraic building blocks for the
invariant-subspace
extension, cyclic-separating transport, and tracial commutation steps used in the
`ConnesEmbeddingProblem → KirchbergQWEPConjecture` implication.

## Main declarations

* `VonNeumannAlgebra.nonneg_of_forall_inner_nonneg`,
  `VonNeumannAlgebra.inner_nonneg_of_nonneg`,
  `VonNeumannAlgebra.eq_zero_of_forall_inner_self_eq_zero`: complex Hilbert-space operator
  positivity and polarization vanishing helpers.
* `VonNeumannAlgebra.restrictSubspaceHom`, `VonNeumannAlgebra.restrictSubspaceHom_apply_coe`:
  unital `*-homomorphism` restricting a von Neumann algebra to a closed invariant subspace.
* `VonNeumannAlgebra.vonNeumannAlgebra_extension_of_invariant_subspace`,
  `VonNeumannAlgebra.exists_ucp_extension_of_invariant_subspace`,
  `VonNeumannAlgebra.starAlgEquiv_of_separating_invariant_subspace`,
  `VonNeumannAlgebra.exists_cyclic_separating_starAlgEquiv`: invariant-subspace extension and
  WOT-continuous cyclic-separating transport.
* `VonNeumannAlgebra.mem_of_commute_rightMul`: elementary tracial commutation theorem.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal ENNReal
open Filter Topology TopologicalSpace

namespace VonNeumannAlgebra

/-! ### Section 0: Small Complex-Operator Positivity & Polarization Helpers -/

section OpHelpers

/-- A bounded linear operator `T` on a complex inner product space is nonnegative (`0 ≤ T`) if
`0 ≤ ⟪v, T v⟫_ℂ` for all vectors `v`. -/
theorem nonneg_of_forall_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hT : ∀ v : H, (0 : ℂ) ≤ ⟪v, T v⟫_ℂ) : (0 : H →L[ℂ] H) ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hv := Complex.nonneg_iff.mp (hT v)
  have hconj : ⟪T v, v⟫_ℂ = starRingEnd ℂ ⟪v, T v⟫_ℂ := (inner_conj_symm _ _).symm
  have hre : (⟪T v, v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re := by rw [hconj, Complex.conj_re]
  have him : (⟪T v, v⟫_ℂ).im = 0 := by rw [hconj, Complex.conj_im, ← hv.2, neg_zero]
  refine ⟨?_, show 0 ≤ (⟪T v, v⟫_ℂ).re from hre.symm ▸ hv.1⟩
  exact Complex.ext (by simp) (by simp [him])

/-- If a bounded linear operator `T` on a complex inner product space satisfies `0 ≤ T`, then
`0 ≤ ⟪v, T v⟫_ℂ` for every vector `v`. -/
theorem inner_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hT : (0 : H →L[ℂ] H) ≤ T) (v : H) : (0 : ℂ) ≤ ⟪v, T v⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right v

/-- Polarization vanishing: a bounded linear operator `T` on a complex inner product space vanishes
if `⟪v, T v⟫_ℂ = 0` for every vector `v`. -/
theorem eq_zero_of_forall_inner_self_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hT : ∀ v : H, ⟪v, T v⟫_ℂ = 0) : T = 0 :=
  ContinuousLinearMap.coe_inj.mp <| (inner_map_self_eq_zero T.toLinearMap).mp fun v ↦ by
    rw [← inner_conj_symm, ContinuousLinearMap.coe_coe, hT v, map_zero]

private lemma inner_self_eq_ofReal_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  simp

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private def vectorStateMapCP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) : (H →L[ℂ] H) →CP ℂ where
  toLinearMap :=
    { toFun := fun T ↦ ⟪v, T v⟫_ℂ
      map_add' := fun _ _ ↦ by rw [add_apply, inner_add_right]
      map_smul' := fun _ _ ↦ by rw [smul_apply, inner_smul_right]; rfl }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have hterm (i j : Fin k) : star (w i) * ⟪v, (star R * R) i j v⟫_ℂ * w j =
        ∑ r : Fin k, ⟪w i • R r i v, w j • R r j v⟫_ℂ := by
      have hmul : (star R * R) i j = ∑ r : Fin k, star (R r i) * R r j := by
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
      rw [hmul, FunLike.coe_sum, Finset.sum_apply, inner_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      change starRingEnd ℂ (w i) * ⟪R r i v, R r j v⟫_ℂ * w j = _
      ring
    have hsum : (∑ i : Fin k, ∑ j : Fin k, star (w i) * ⟪v, (star R * R) i j v⟫_ℂ * w j) =
        ∑ r : Fin k, ⟪∑ i : Fin k, w i • R r i v, ∑ j : Fin k, w j • R r j v⟫_ℂ := by
      simp_rw [hterm, sum_inner, inner_sum]
      trans ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, ⟪w i • R r i v, w j • R r j v⟫_ℂ
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    change 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (w i) * ⟪v, (star R * R) i j v⟫_ℂ * w j
    rw [hsum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [inner_self_eq_ofReal_norm_sq]
    exact ofReal_nonneg_complex (sq_nonneg _)

private lemma add_cp_nonneg {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ ψ : A →CP B) :
    ∃ χ : A →CP B, ∀ a : A, χ a = φ a + ψ a := by
  refine ⟨{ toLinearMap := φ.toLinearMap + ψ.toLinearMap
            map_cstarMatrix_nonneg' := fun k M hM ↦ by
              change 0 ≤ M.map (φ.toLinearMap + ψ.toLinearMap)
              rw [CStarMatrix.map_add_linearMap]
              exact add_nonneg (φ.map_cstarMatrix_nonneg' k M hM)
                (ψ.map_cstarMatrix_nonneg' k M hM) }, fun _ ↦ rfl⟩

private lemma inner_coe_orthogonalProjectionOnto_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [CompleteSpace K]
    (u : K) (z : H) :
    ⟪(u : H), (K.orthogonalProjectionOnto z : H)⟫_ℂ = ⟪(u : H), z⟫_ℂ := by
  have h0 : ⟪(u : H), z - K.starProjection z⟫_ℂ = 0 := by
    rw [← inner_conj_symm, K.starProjection_inner_eq_zero z u u.property, map_zero]
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

private lemma inner_coe_orthogonalProjectionOnto_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [CompleteSpace K]
    (z : H) (u : K) :
    ⟪(K.orthogonalProjectionOnto z : H), (u : H)⟫_ℂ = ⟪z, (u : H)⟫_ℂ := by
  have h0 := K.starProjection_inner_eq_zero z u u.property
  rw [inner_sub_left, sub_eq_zero] at h0
  exact h0.symm

end OpHelpers

/-! ### Section 1: Invariant-Subspace Extension and Cyclic-Separating Transport -/

section InvariantSubspace

/-- Restriction of a von Neumann algebra `N` to a closed `N`-invariant subspace `K ≤ H` as a unital
`*-homomorphism` `N →⋆ₐ[ℂ] (K →L[ℂ] K)`. -/
def restrictSubspaceHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K) : N →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun a := K.orthogonalProjectionOnto.comp (a.val.comp K.subtypeL)
  map_one' := by
    ext v
    change (K.orthogonalProjectionOnto (v : H) : H) = v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  map_mul' a b := by
    ext v
    change (K.orthogonalProjectionOnto (a.val (b.val v)) : H) =
      (K.orthogonalProjectionOnto (a.val (K.orthogonalProjectionOnto (b.val v) : H)) : H)
    have hbv : b.val v ∈ K := hK b.val b.property v v.property
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b.val v, hbv⟩]
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp
  commutes' c := by
    ext v
    change (K.orthogonalProjectionOnto (c • (v : H)) : H) = c • (v : H)
    rw [map_smul, Submodule.coe_smul_of_tower,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    have hau : a.val v ∈ K := hK a.val a.property v v.property
    have hsu : (star a).val u ∈ K := hK (star a).val (star a).property u u.property
    change ⟪(K.orthogonalProjectionOnto ((star a).val u) : H), (v : H)⟫_ℂ = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(star a).val u, hsu⟩]
    change ⟪(star a.val) (u : H), (v : H)⟫_ℂ =
      ⟪(u : H), (K.orthogonalProjectionOnto (a.val v) : H)⟫_ℂ
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a.val v, hau⟩,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Evaluation of `restrictSubspaceHom N K hK a` on a vector `v : K` coincides with `a.1 v` in
the ambient Hilbert space `H`. -/
theorem restrictSubspaceHom_apply_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K) (a : N) (v : K) :
    (restrictSubspaceHom N K hK a v : H) = a.val v := by
  change (K.orthogonalProjectionOnto (a.val v) : H) = a.val v
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a.val v, hK a.val a.property v
        v.property⟩)

private lemma starProjection_comm_of_invariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K) (a : N) :
    a.val * K.starProjection = K.starProjection * a.val := by
  have h1 : ∀ v : H, a.val (K.starProjection v) =
      K.starProjection (a.val (K.starProjection v)) := by
    intro v
    have hmem : a.val (K.starProjection v) ∈ K :=
        hK a.val a.property _ (K.starProjection_apply_mem v)
    exact (K.starProjection_eq_self_iff.mpr hmem).symm
  have hL : K.starProjection * a.val * K.starProjection = a.val * K.starProjection := by
    ext v; exact (h1 v).symm
  have hL_star : K.starProjection * (star a).val * K.starProjection =
      (star a).val * K.starProjection := by
    ext v
    have hmem : (star a).val (K.starProjection v) ∈ K :=
      hK (star a).val (star a).property _ (K.starProjection_apply_mem v)
    exact K.starProjection_eq_self_iff.mpr hmem
  have hR : K.starProjection * a.val * K.starProjection = K.starProjection * a.val := by
    have hst := congrArg star hL_star
    have hP : star K.starProjection = K.starProjection := by
      rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      exact K.inner_starProjection_left_eq_right u v
    simpa [star_mul, hP, mul_assoc] using hst
  rw [← hL, hR]

private lemma compress_commutant_mem_commutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K)
    {T : H →L[ℂ] H} (hT : T ∈ N.commutant) :
    K.orthogonalProjectionOnto.comp (T.comp K.subtypeL) ∈
      (VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))).commutant := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
  intro S hS
  have hS_range : S ∈ Set.range (restrictSubspaceHom N K hK) := by
    rcases hS with hS | hS
    · exact hS
    · rcases Set.mem_star.mp hS with ⟨a, ha⟩
      exact ⟨star a, by rw [map_star, ha, star_star]⟩
  rcases hS_range with ⟨a, rfl⟩
  ext v
  have hcomm_aT : a.val * T = T * a.val :=
      VonNeumannAlgebra.mem_commutant_iff.mp hT a.val a.property
  have hcomm_aP : a.val * K.starProjection = K.starProjection * a.val :=
    starProjection_comm_of_invariant N K hK a
  change (K.orthogonalProjectionOnto (a.val (K.orthogonalProjectionOnto (T v) : H)) : H) =
    (K.orthogonalProjectionOnto (T (restrictSubspaceHom N K hK a v : H)) : H)
  rw [restrictSubspaceHom_apply_coe]
  have h1 : (K.orthogonalProjectionOnto (T v) : H) = K.starProjection (T v) := rfl
  have h2 : a.val (K.starProjection (T v)) = K.starProjection (a.val (T v)) :=
    congrArg (fun L : H →L[ℂ] H ↦ L (T v)) hcomm_aP
  have h3 : a.val (T v) = T (a.val v) := congrArg (fun L : H →L[ℂ] H ↦ L v) hcomm_aT
  have hmem : K.starProjection (T (a.val v)) ∈ K := K.starProjection_apply_mem _
  rw [h1, h2, h3]
  change (K.orthogonalProjectionOnto (K.starProjection (T (a.val v))) : H) =
    K.starProjection (T (a.val v))
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)

private lemma norm_sum_commutant_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K)
    {m : ℕ} (b' : Fin m → N.commutant) (v : Fin m → K)
    (y : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))) :
    ‖∑ i : Fin m, (b' i).val (y.val (v i) : H)‖ ≤
        ‖y.val‖ * ‖∑ i : Fin m, (b' i).val (v i : H)‖ := by
  let E := PiLp 2 (fun _ : Fin m ↦ K)
  let B_entry (i j : Fin m) : K →L[ℂ] K :=
    K.orthogonalProjectionOnto.comp (((star (b' i).val) * (b' j).val).comp K.subtypeL)
  have hB_comm (i j : Fin m) : B_entry i j * y.val = y.val * B_entry i j := by
    have hmem : (star (b' i).val) * (b' j).val ∈ N.commutant :=
      mul_mem (star_mem (b' i).property) (b' j).property
    exact (VonNeumannAlgebra.mem_commutant_iff.mp
      (compress_commutant_mem_commutant N K hK hmem) y.val y.property).symm
  let B_lin : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin m, B_entry i j (x.ofLp j)
      map_add' := fun x₁ x₂ ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
        change ∑ j : Fin m, B_entry i j (x₁.ofLp j + x₂.ofLp j) =
          (∑ j : Fin m, B_entry i j (x₁.ofLp j)) + ∑ j : Fin m, B_entry i j (x₂.ofLp j)
        simp only [map_add, Finset.sum_add_distrib])
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by
        change ∑ j : Fin m, B_entry i j (c • x.ofLp j) =
          c • ∑ j : Fin m, B_entry i j (x.ofLp j)
        simp only [map_smul, Finset.smul_sum]) }
  let B_op : E →L[ℂ] E := B_lin.mkContinuous (∑ i : Fin m, ∑ j : Fin m, ‖B_entry i j‖) fun x ↦ by
    have hbound (i : Fin m) : ‖(B_lin x).ofLp i‖ ≤ (∑ j : Fin m, ‖B_entry i j‖) * ‖x‖ := by
      calc ‖∑ j : Fin m, B_entry i j (x.ofLp j)‖
          ≤ ∑ j : Fin m, ‖B_entry i j (x.ofLp j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ‖B_entry i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
            (B_entry i j).le_opNorm (x.ofLp j) |>.trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
        _ = (∑ j : Fin m, ‖B_entry i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    have hnorm_le : ‖B_lin x‖ ≤ ∑ i : Fin m, ‖(B_lin x).ofLp i‖ := by
      have hsq : ‖B_lin x‖ ^ 2 ≤ (∑ i : Fin m, ‖(B_lin x).ofLp i‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)).mp hsq
    calc ‖B_lin x‖ ≤ ∑ i : Fin m, ‖(B_lin x).ofLp i‖ := hnorm_le
      _ ≤ ∑ i : Fin m, (∑ j : Fin m, ‖B_entry i j‖) * ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (∑ i : Fin m, ∑ j : Fin m, ‖B_entry i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hB_inner (x : E) :
      ⟪x, B_op x⟫_ℂ = ((‖∑ i : Fin m, (b' i).val (x.ofLp i : H)‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have hterm (i : Fin m) :
        ⟪x.ofLp i, (B_op x).ofLp i⟫_ℂ =
          ∑ j : Fin m, ⟪(b' i).val (x.ofLp i : H), (b' j).val (x.ofLp j : H)⟫_ℂ := by
      change ⟪x.ofLp i, ∑ j : Fin m, B_entry i j (x.ofLp j)⟫_ℂ = _
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪(x.ofLp i : H),
        (K.orthogonalProjectionOnto (((star (b' i).val) * (b' j).val) (x.ofLp j : H)) : H)⟫_ℂ = _
      rw [inner_coe_orthogonalProjectionOnto_right, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp_rw [hterm]
    rw [← inner_self_eq_ofReal_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_sum]
  have hB_nonneg : 0 ≤ B_op := nonneg_of_forall_inner_nonneg fun x ↦ by
    rw [hB_inner x]
    exact ofReal_nonneg_complex (sq_nonneg _)
  let Y_lin : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ y.val (x.ofLp i)
      map_add' := fun x₁ x₂ ↦ WithLp.ofLp_injective 2 (funext fun i ↦
        map_add y.val (x₁.ofLp i) (x₂.ofLp i))
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (funext fun i ↦
        map_smul y.val c (x.ofLp i)) }
  let Y_op : E →L[ℂ] E := Y_lin.mkContinuous ‖y.val‖ fun x ↦ by
    have hsq : ‖Y_lin x‖ ^ 2 ≤ (‖y.val‖ * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖y.val (x.ofLp i)‖ ≤ ‖y.val‖ * ‖x.ofLp i‖ := y.val.le_opNorm (x.ofLp i)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hi 2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hY_norm : ‖Y_op‖ ≤ ‖y.val‖ := Y_lin.mkContinuous_norm_le (norm_nonneg y.val) _
  have hBY : Commute B_op Y_op := by
    rw [commute_iff_eq]
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    change ∑ j : Fin m, B_entry i j (y.val (x.ofLp j)) =
      y.val (∑ j : Fin m, B_entry i j (x.ofLp j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (fun L : K →L[ℂ] K ↦ L (x.ofLp j)) (hB_comm i j)
  let S : E →L[ℂ] E := CFC.sqrt B_op
  have hS_sq : S * S = B_op := CFC.sqrt_mul_sqrt_self B_op hB_nonneg
  have hS_sa : star S = S := (CFC.sqrt_nonneg B_op).isSelfAdjoint.star_eq
  have hSY : Commute S Y_op := hBY.cfcₙ_nnreal NNReal.sqrt
  let vE : E := WithLp.toLp 2 v
  have hS_norm (x : E) : ‖S x‖ ^ 2 = ‖∑ i : Fin m, (b' i).val (x.ofLp i : H)‖ ^ 2 := by
    have h2 : ⟪S x, S x⟫_ℂ = ⟪x, B_op x⟫_ℂ := by
      rw [← hS_sq, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hS_sa]
    have h3 : ((‖S x‖ ^ 2 : ℝ) : ℂ) =
        ((‖∑ i : Fin m, (b' i).val (x.ofLp i : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_eq_ofReal_norm_sq, h2, hB_inner x]
    exact Complex.ofReal_injective h3
  have hsq : ‖∑ i : Fin m, (b' i).val (y.val (v i) : H)‖ ^ 2 ≤
      (‖y.val‖ * ‖∑ i : Fin m, (b' i).val (v i : H)‖) ^ 2 := by
    calc ‖∑ i : Fin m, (b' i).val (y.val (v i) : H)‖ ^ 2
        = ‖S (Y_op vE)‖ ^ 2 := (hS_norm (Y_op vE)).symm
      _ = ‖Y_op (S vE)‖ ^ 2 := by
          rw [show S (Y_op vE) = Y_op (S vE) from congrArg (fun L : E →L[ℂ] E ↦ L vE) hSY.eq]
      _ ≤ (‖Y_op‖ * ‖S vE‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Y_op.le_opNorm (S vE)) 2
      _ ≤ (‖y.val‖ * ‖S vE‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hY_norm (norm_nonneg _)) 2
      _ = (‖y.val‖ * ‖∑ i : Fin m, (b' i).val (v i : H)‖) ^ 2 := by
          rw [mul_pow, mul_pow, hS_norm vE]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Invariant-subspace extension theorem**: if `K ≤ H` is a closed `N`-invariant subspace, the
von Neumann algebra `N_K := (N|_K)''` lifts back to `N` via a non-unital `*-homomorphism`
`E : N_K →⋆ₙₐ[ℂ] N` agreeing with `y` on `K`. -/
theorem vonNeumannAlgebra_extension_of_invariant_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K) :
    ∃ E : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK)) →⋆ₙₐ[ℂ] N,
      ∀ (y : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))) (v : K),
        (E y : H →L[ℂ] H) v = (y : K →L[ℂ] K) v := by
  classical
  let N_K := VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))
  let W₀ : Submodule ℂ H :=
    Submodule.span ℂ {w : H | ∃ (b' : N.commutant) (v : K), w = b'.val v.val}
  let W : Submodule ℂ H := W₀.topologicalClosure
  have hW_closed : IsClosed (W : Set H) := W₀.isClosed_topologicalClosure
  have _ : CompleteSpace W := hW_closed.completeSpace_coe
  have _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hmem_W (b' : N.commutant) (v : K) : b'.val v.val ∈ W :=
    W₀.le_topologicalClosure (Submodule.subset_span ⟨b', v, rfl⟩)
  let F := (N.commutant × K) →₀ ℂ
  let e : F →ₗ[ℂ] W :=
    Finsupp.linearCombination ℂ fun p : N.commutant × K ↦ (⟨p.1.val p.2.val, hmem_W p.1 p.2⟩ : W)
  have he_dense : DenseRange e := by
    rw [denseRange_iff_closure_range]
    ext ⟨w, hw⟩
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hw_cl : w ∈ closure (W₀ : Set H) := hw
    obtain ⟨u, huW₀, hdist⟩ := Metric.mem_closure_iff.mp hw_cl ε hε
    have hu_range : (⟨u, W₀.le_topologicalClosure huW₀⟩ : W) ∈ Set.range e := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ huW₀
      · rintro _ ⟨b', v, rfl⟩
        refine ⟨Finsupp.single (b', v) 1, Subtype.ext ?_⟩
        dsimp only [e]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_single_index (by simp), one_smul]
      · exact ⟨0, Subtype.ext (by simp)⟩
      · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
        exact ⟨fx + fy, Subtype.ext (by rw [map_add, hfx, hfy]; rfl)⟩
      · rintro c x _ ⟨fx, hfx⟩
        exact ⟨c • fx, Subtype.ext (by rw [map_smul, hfx]; rfl)⟩
    rcases hu_range with ⟨f, hf⟩
    exact ⟨e f, ⟨f, rfl⟩, by simpa [hf, Subtype.dist_eq] using hdist⟩
  let fMap (y : N_K) : F →ₗ[ℂ] W :=
    Finsupp.linearCombination ℂ fun p : N.commutant × K ↦
      (⟨p.1.val (y.val p.2 : H), hmem_W p.1 (y.val p.2)⟩ : W)
  have hf_bound (y : N_K) (x : F) : ‖fMap y x‖ ≤ ‖y.val‖ * ‖e x‖ := by
    let equiv : Fin x.support.card ≃ x.support := (Fintype.equivFinOfCardEq (by simp)).symm
    let b' : Fin x.support.card → N.commutant := fun i ↦ (equiv i).val.1
    let v : Fin x.support.card → K := fun i ↦ x (equiv i).val • (equiv i).val.2
    have hfx : (fMap y x : H) = ∑ i : Fin x.support.card, (b' i).val (y.val (v i) : H) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        ← Finset.sum_coe_sort x.support, ← Fintype.sum_equiv equiv _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [b', v, map_smul]
    have hex : (e x : H) = ∑ i : Fin x.support.card, (b' i).val (v i : H) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        ← Finset.sum_coe_sort x.support, ← Fintype.sum_equiv equiv _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [b', v, map_smul]
    change ‖(fMap y x : H)‖ ≤ ‖y.val‖ * ‖(e x : H)‖
    rw [hfx, hex]
    exact norm_sum_commutant_apply_le N K hK b' v y
  let extW (y : N_K) : W →L[ℂ] W := (fMap y).extendOfNorm e
  have hextW_apply (y : N_K) (b' : N.commutant) (v : K) :
      (extW y ⟨b'.val v.val, hmem_W b' v⟩ : H) = b'.val (y.val v : H) := by
    have h1 := LinearMap.extendOfNorm_eq he_dense ⟨‖y.val‖, hf_bound y⟩ (Finsupp.single (b', v) 1)
    have he1 : e (Finsupp.single (b', v) 1) = ⟨b'.val v.val, hmem_W b' v⟩ := by
      dsimp only [e]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_single_index (by simp), one_smul]
    have hf1 : fMap y (Finsupp.single (b', v) 1) = ⟨b'.val (y.val v : H), hmem_W b' (y.val v)⟩ := by
      dsimp only [fMap]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_single_index (by simp), one_smul]
    rw [he1, hf1] at h1
    exact congrArg Subtype.val h1
  let Eop (y : N_K) : H →L[ℂ] H := W.subtypeL.comp ((extW y).comp W.orthogonalProjectionOnto)
  have hEop_on_gen (y : N_K) (b' : N.commutant) (v : K) :
      Eop y (b'.val v.val) = b'.val (y.val v : H) := by
    change (extW y (W.orthogonalProjectionOnto (b'.val v.val)) : H) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b'.val v.val, hmem_W b' v⟩]
    exact hextW_apply y b' v
  have hEop_on_orth (y : N_K) {w : H} (hw : w ∈ Wᗮ) : Eop y w = 0 := by
    change (extW y (W.orthogonalProjectionOnto w) : H) = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hw, map_zero]; rfl
  have hW_dense_apply (T₁ T₂ : H →L[ℂ] H)
      (hgen : ∀ (b' : N.commutant) (v : K), T₁ (b'.val v.val) = T₂ (b'.val v.val))
      (horth : ∀ w ∈ Wᗮ, T₁ w = T₂ w) : T₁ = T₂ := by
    have hW₀ : ∀ u ∈ W₀, T₁ u = T₂ u := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨b', v, rfl⟩; exact hgen b' v
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, map_smul, hx]
    have hW : ∀ u ∈ W, T₁ u = T₂ u := fun u hu ↦
      closure_minimal (s := (W₀ : Set H)) (t := {u : H | T₁ u = T₂ u})
        (fun x hx ↦ hW₀ x hx) (isClosed_eq T₁.continuous T₂.continuous) hu
    ext z
    have hdecomp : z = W.starProjection z + (z - W.starProjection z) := by abel
    rw [hdecomp, map_add, map_add, hW _ (W.starProjection_apply_mem z),
      horth _ (W.sub_starProjection_mem_orthogonal z)]
  have hEop_mem (y : N_K) : Eop y ∈ N := by
    rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro c' hc'
    refine hW_dense_apply (c' * Eop y) (Eop y * c') ?_ ?_
    · intro b' v
      change c' (Eop y (b'.val v.val)) = Eop y (c' (b'.val v.val))
      rw [hEop_on_gen y b' v]
      have h2 := hEop_on_gen y ⟨c' * b'.val, mul_mem hc' b'.property⟩ v
      simpa [mul_apply_eq_comp] using h2.symm
    · intro w hw
      have hcw : c' w ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hW₀_orth : ∀ z ∈ W₀, ⟪z, c' w⟫_ℂ = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨b', v, rfl⟩
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
            have hmem : (star c' * b'.val) v.val ∈ W :=
              hmem_W ⟨star c' * b'.val, mul_mem (star_mem hc') b'.property⟩ v
            exact (Submodule.mem_orthogonal W _).mp hw _ hmem
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
        exact closure_minimal (s := (W₀ : Set H)) (t := {z : H | ⟪z, c' w⟫_ℂ = 0})
          (fun z hz ↦ hW₀_orth z hz)
          (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const) hu
      change c' (Eop y w) = Eop y (c' w)
      rw [hEop_on_orth y hw, map_zero, hEop_on_orth y hcw]
  let E : N_K →⋆ₙₐ[ℂ] N :=
    { toFun := fun y ↦ ⟨Eop y, hEop_mem y⟩
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <| hW_dense_apply _ _
        (fun b' v ↦ by
          change Eop (y₁ * y₂) (b'.val v.val) = Eop y₁ (Eop y₂ (b'.val v.val))
          rw [hEop_on_gen (y₁ * y₂) b' v, hEop_on_gen y₂ b' v, hEop_on_gen y₁ b' (y₂.val v)]
          rfl)
        (fun w hw ↦ by
          change Eop (y₁ * y₂) w = Eop y₁ (Eop y₂ w)
          rw [hEop_on_orth _ hw, hEop_on_orth _ hw, map_zero])
      map_zero' := Subtype.ext <| hW_dense_apply _ _
        (fun b' v ↦ by change Eop 0 (b'.val v.val) = 0; rw [hEop_on_gen 0 b' v]; simp)
        (fun w hw ↦ by rw [hEop_on_orth 0 hw]; rfl)
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| hW_dense_apply _ _
        (fun b' v ↦ by
          change Eop (y₁ + y₂) (b'.val v.val) = Eop y₁ (b'.val v.val) + Eop y₂ (b'.val v.val)
          rw [hEop_on_gen, hEop_on_gen, hEop_on_gen]
          change b'.val (y₁.val v + y₂.val v : H) = _
          rw [map_add])
        (fun w hw ↦ by
          change Eop (y₁ + y₂) w = Eop y₁ w + Eop y₂ w
          rw [hEop_on_orth _ hw, hEop_on_orth _ hw, hEop_on_orth _ hw, add_zero])
      map_smul' := fun c y ↦ Subtype.ext <| hW_dense_apply _ _
        (fun b' v ↦ by
          change Eop (c • y) (b'.val v.val) = c • Eop y (b'.val v.val)
          rw [hEop_on_gen, hEop_on_gen]
          change b'.val (c • (y.val v : H)) = _
          rw [map_smul])
        (fun w hw ↦ by
          change Eop (c • y) w = c • Eop y w
          rw [hEop_on_orth _ hw, hEop_on_orth _ hw, smul_zero])
      map_star' := fun y ↦ Subtype.ext <| by
        have hpair (b₁' b₂' : N.commutant) (v₁ v₂ : K) :
            ⟪Eop (star y) (b₁'.val v₁.val), b₂'.val v₂.val⟫_ℂ =
              ⟪b₁'.val v₁.val, Eop y (b₂'.val v₂.val)⟫_ℂ := by
          rw [hEop_on_gen (star y) b₁' v₁, hEop_on_gen y b₂' v₂]
          let B : K →L[ℂ] K :=
            K.orthogonalProjectionOnto.comp (((star b₂'.val) * b₁'.val).comp K.subtypeL)
          have hL : ⟪b₁'.val ((star y).val v₁ : H), b₂'.val v₂.val⟫_ℂ =
              ⟪B ((star y).val v₁), v₂⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
            change ⟪((star b₂'.val) * b₁'.val) ((star y).val v₁ : H), (v₂ : H)⟫_ℂ =
              ⟪(K.orthogonalProjectionOnto
                (((star b₂'.val) * b₁'.val) ((star y).val v₁ : H)) : H), (v₂ : H)⟫_ℂ
            exact (inner_coe_orthogonalProjectionOnto_left K _ v₂).symm
          have hR : ⟪b₁'.val v₁.val, b₂'.val (y.val v₂ : H)⟫_ℂ = ⟪B v₁, y.val v₂⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
            change ⟪((star b₂'.val) * b₁'.val) v₁.val, (y.val v₂ : H)⟫_ℂ =
              ⟪(K.orthogonalProjectionOnto (((star b₂'.val) * b₁'.val) v₁.val) : H),
                  (y.val v₂ : H)⟫_ℂ
            exact (inner_coe_orthogonalProjectionOnto_left K _ (y.val v₂)).symm
          rw [hL, hR]
          have hstar_comm : B * (star y).val = (star y).val * B :=
            (VonNeumannAlgebra.mem_commutant_iff.mp
              (compress_commutant_mem_commutant N K hK (mul_mem
                  (star_mem b₂'.property) b₁'.property))
              (star y).val (star y).property).symm
          calc ⟪B ((star y).val v₁), v₂⟫_ℂ
              = ⟪(star y).val (B v₁), v₂⟫_ℂ := by
                  rw [show B ((star y).val v₁) = (star y).val (B v₁) from
                    congrArg (fun L : K →L[ℂ] K ↦ L v₁) hstar_comm]
            _ = ⟪B v₁, y.val v₂⟫_ℂ := by
                  change ⟪(star y.val) (B v₁), v₂⟫_ℂ = _
                  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        have hlin : (Eop (star y)) = (Eop y).adjoint := by
          refine hW_dense_apply _ _ ?_ ?_
          · intro b₁' v₁
            refine ext_inner_right ℂ fun z ↦ ?_
            rw [ContinuousLinearMap.adjoint_inner_left]
            have hW₀_z : ∀ z ∈ W₀,
                ⟪Eop (star y) (b₁'.val v₁.val), z⟫_ℂ = ⟪b₁'.val v₁.val, Eop y z⟫_ℂ := by
              intro z hz
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
              · rintro _ ⟨b₂', v₂, rfl⟩; exact hpair b₁' b₂' v₁ v₂
              · simp
              · intro x₁ x₂ _ _ hx₁ hx₂
                rw [inner_add_right, map_add, inner_add_right, hx₁, hx₂]
              · intro c x _ hx
                rw [inner_smul_right, map_smul, inner_smul_right, hx]
            have hW_z : ∀ z ∈ W, ⟪Eop (star y) (b₁'.val v₁.val), z⟫_ℂ =
                ⟪b₁'.val v₁.val, Eop y z⟫_ℂ :=
              fun z hz ↦ closure_minimal (s := (W₀ : Set H))
                (t := {w : H | ⟪Eop (star y) (b₁'.val v₁.val), w⟫_ℂ = ⟪b₁'.val v₁.val, Eop y w⟫_ℂ})
                (fun w hw ↦ hW₀_z w hw)
                (isClosed_eq (Continuous.inner continuous_const continuous_id)
                  (Continuous.inner continuous_const (Eop y).continuous)) hz
            have hdecomp : z = W.starProjection z + (z - W.starProjection z) := by abel
            rw [hdecomp, inner_add_right, map_add, inner_add_right,
              hW_z _ (W.starProjection_apply_mem z),
              hEop_on_orth y (W.sub_starProjection_mem_orthogonal z), inner_zero_right]
            have hmemL : Eop (star y) (b₁'.val v₁.val) ∈ W := by
              rw [hEop_on_gen]; exact hmem_W b₁' ((star y).val v₁)
            rw [Submodule.inner_right_of_mem_orthogonal hmemL
              (W.sub_starProjection_mem_orthogonal z)]
          · intro w hw
            refine ext_inner_right ℂ fun z ↦ ?_
            rw [hEop_on_orth _ hw, inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
            have hmemR : Eop y z ∈ W := (extW y (W.orthogonalProjectionOnto z)).property
            exact (Submodule.inner_left_of_mem_orthogonal hmemR hw).symm
        exact hlin.trans (ContinuousLinearMap.star_eq_adjoint (Eop y)).symm }
  refine ⟨E, fun y v ↦ ?_⟩
  exact hEop_on_gen y 1 v

/-- If `K ≤ H` is a nontrivial closed `N`-invariant subspace, `N_K := (N|_K)''` admits a unital
completely positive extension `Ψ : N_K →CP N` agreeing with `y` on `K`. -/
theorem exists_ucp_extension_of_invariant_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] [Nontrivial K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K) :
    ∃ Ψ : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK)) →CP N,
      Ψ 1 = 1 ∧
      ∀ (y : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))) (v : K),
        (Ψ y : H →L[ℂ] H) v = (y : K →L[ℂ] K) v := by
  obtain ⟨E, hE⟩ := vonNeumannAlgebra_extension_of_invariant_subspace N K hK
  obtain ⟨w, hw⟩ := exists_ne (0 : K)
  let v₀ : K := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [inner_self_eq_ofReal_norm_sq, hv₀_norm]; simp
  let p : N := 1 - E 1
  have hp_star : star p = p := by
    simp only [p, star_sub, star_one, ← map_star]
  have hp_sq : p * p = p := by
    have hE1 : E 1 * E 1 = E 1 := by rw [← map_mul, mul_one]
    simp only [p, mul_sub, sub_mul, one_mul, mul_one, hE1]
    abel
  let N_K := VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))
  let φ₁ : N_K →CP N := CompletelyPositiveMap.ofNonUnitalStarAlgHom E
  let stateCP : N_K →CP ℂ :=
    PaperLib.Analysis.OperatorAlgebraClassification.comp (vectorStateMapCP v₀)
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
        N_K.toStarSubalgebra.subtype.toNonUnitalStarAlgHom)
  let ofIdCP : ℂ →CP N :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom (StarAlgHom.ofId ℂ N).toNonUnitalStarAlgHom
  let φ₂ : N_K →CP N := PaperLib.Analysis.OperatorAlgebraClassification.comp
    (PaperLib.Analysis.OperatorAlgebraClassification.conj p)
    ((PaperLib.Analysis.OperatorAlgebraClassification.comp ofIdCP stateCP))
  have hφ₂_apply (y : N_K) : φ₂ y = ⟪v₀, y.val v₀⟫_ℂ • p := by
    change star p * (algebraMap ℂ N ⟪v₀, y.val v₀⟫_ℂ) * p = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hp_star, hp_sq]
  obtain ⟨Ψ, hΨ⟩ := add_cp_nonneg φ₁ φ₂
  refine ⟨Ψ, ?_, fun y v ↦ ?_⟩
  · rw [hΨ 1, hφ₂_apply 1]
    change E 1 + ⟪v₀, v₀⟫_ℂ • (1 - E 1) = 1
    rw [hv₀_inner, one_smul, add_sub_cancel]
  · rw [hΨ y, hφ₂_apply y]
    change (E y).val v + ⟪v₀, y.val v₀⟫_ℂ • ((1 : H →L[ℂ] H) v - (E 1).val v) = (y.val v : H)
    rw [hE y v, hE 1 v]
    simp

/-- If `K ≤ H` is a closed `N`-invariant subspace that is separating for `N`, then restriction to
`K` yields a unital `*-isomorphism` `N_K ≃⋆ₐ[ℂ] N`. -/
theorem starAlgEquiv_of_separating_invariant_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hK : ∀ a ∈ N, ∀ v ∈ K, a v ∈ K)
    (hsep : ∀ a : N, (∀ v : K, a.val v = 0) → a = 0) :
    ∃ e : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK)) ≃⋆ₐ[ℂ] N,
      ∀ (y : VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))) (v : K),
        (e y : H →L[ℂ] H) v = (y : K →L[ℂ] K) v := by
  obtain ⟨E, hE⟩ := vonNeumannAlgebra_extension_of_invariant_subspace N K hK
  let N_K := VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom N K hK))
  have hE_one : E 1 = 1 := by
    have h0 : 1 - E 1 = 0 := hsep (1 - E 1) fun v ↦ by
      change (1 : H →L[ℂ] H) v - (E 1).val v = 0
      rw [hE 1 v]; simp
    exact (sub_eq_zero.mp h0).symm
  let r : N → N_K := fun a ↦ ⟨restrictSubspaceHom N K hK a,
    VonNeumannAlgebra.subset_adjoin (s := Set.range (restrictSubspaceHom N K hK)) ⟨a, rfl⟩⟩
  let e : N_K ≃⋆ₐ[ℂ] N :=
    { toFun := E
      invFun := r
      left_inv := fun y ↦ Subtype.ext <| by
        ext v
        change (restrictSubspaceHom N K hK (E y) v : H) = (y.val v : H)
        rw [restrictSubspaceHom_apply_coe, hE y v]
      right_inv := fun a ↦ by
        have h0 : E (r a) - a = 0 := hsep (E (r a) - a) fun v ↦ by
          change (E (r a)).val v - a.val v = 0
          rw [hE (r a) v, restrictSubspaceHom_apply_coe, sub_self]
        exact sub_eq_zero.mp h0
      map_mul' := E.map_mul'
      map_add' := E.map_add'
      map_smul' := E.map_smul'
      map_star' := E.map_star' }
  exact ⟨e, hE⟩

open scoped Pointwise in
private lemma exists_separating_starAlgEquiv {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K] [Nontrivial K]
    (M : VonNeumannAlgebra K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (_ : SeparableSpace E)
      (M_diag : VonNeumannAlgebra E) (ΩE : E),
      ‖ΩE‖ = 1 ∧ M_diag.IsSeparatingVector ΩE ∧
      ∃ (diagEquiv : M ≃⋆ₐ[ℂ] M_diag) (s : K → E),
        ∀ (a : M) (u v : K), ⟪u, a.val v⟫_ℂ = ⟪s u, (diagEquiv a).val (s v)⟫_ℂ := by
  classical
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : SeparableSpace (lp (fun _ : ℕ ↦ K) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let amp : (K →L[ℂ] K) →⋆ₐ[ℂ] lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 :=
    lp.ampliationStarAlgHom ℕ ℂ K
  let M_diag : VonNeumannAlgebra (lp (fun _ : ℕ ↦ K) 2) :=
    VonNeumannAlgebra.adjoin (Set.range fun a : M ↦ amp a.val)
  have hdiag_mem (a : M) : amp a.val ∈ M_diag :=
    VonNeumannAlgebra.subset_adjoin (s := Set.range fun a : M ↦ amp a.val) ⟨a, rfl⟩
  have hstar_range : star (Set.range fun a : M ↦ amp a.val) ⊆ Set.range fun a : M ↦ amp a.val := by
    rintro S hS
    rcases Set.mem_star.mp hS with ⟨a, ha⟩
    exact ⟨star a, by simpa [map_star] using congrArg star ha⟩
  let matUnit (m n : ℕ) : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 :=
    (lp.singleContinuousLinearMap (𝕜 := ℂ) (E := fun _ : ℕ ↦ K) 2 m).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ K) 2 n)
  have hmatUnit_comm (m n : ℕ) : matUnit m n ∈ M_diag.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_adjoin_iff_of_star_subset hstar_range]
    rintro _ ⟨a, rfl⟩
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change amp a.val (lp.single 2 m (x n)) = lp.single 2 m ((amp a.val x) n)
    rw [lp.ampliationStarAlgHom_apply, lp.ampliation_single, lp.ampliation_apply_apply]
  have hdiag_comm (b' : M.commutant) : amp b'.val ∈ M_diag.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_adjoin_iff_of_star_subset hstar_range]
    rintro _ ⟨a, rfl⟩
    rw [← map_mul, ← map_mul, VonNeumannAlgebra.mem_commutant_iff.mp b'.property a.val a.property]
  have hM_diag_eq (T : M_diag) : ∃ a : M, T.val = amp a.val := by
    let a : K →L[ℂ] K :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ K) 2 0).comp
        (T.val.comp (lp.singleContinuousLinearMap (𝕜 := ℂ) (E := fun _ : ℕ ↦ K) 2 0))
    have hT_single (m : ℕ) (v : K) :
        T.val (lp.single (E := fun _ : ℕ ↦ K) 2 m v) = lp.single 2 m (a v) := by
      ext n
      have hcomm1 := VonNeumannAlgebra.mem_commutant_iff.mp (hmatUnit_comm 0 n) T.val T.property
      have h1 : matUnit m 0 (lp.single (E := fun _ : ℕ ↦ K) 2 0 v) = lp.single 2 m v := by
        simp [matUnit, lp.evalCLM_apply]
      have hstep : (T.val (lp.single (E := fun _ : ℕ ↦ K) 2 m v)) n =
          (matUnit 0 n (T.val (matUnit m 0 (lp.single 2 0 v)))) 0 := by
        rw [h1]
        simp [matUnit, lp.evalCLM_apply]
      rw [hstep]
      have hpull : matUnit 0 n (T.val (matUnit m 0 (lp.single (E := fun _ : ℕ ↦ K) 2 0 v))) =
          T.val (matUnit 0 n (matUnit m 0 (lp.single 2 0 v))) :=
        (congrArg (fun L : lp (fun _ : ℕ ↦ K) 2 →L[ℂ] lp (fun _ : ℕ ↦ K) 2 ↦
          L (matUnit m 0 (lp.single 2 0 v))) hcomm1).symm
      rw [hpull]
      by_cases hnm : n = m
      · subst hnm
        have hid : matUnit 0 n (matUnit n 0 (lp.single (E := fun _ : ℕ ↦ K) 2 0 v)) =
            lp.single 2 0 v := by
          simp [matUnit, lp.evalCLM_apply]
        rw [hid]
        simp [a, lp.evalCLM_apply]
      · have h0 : matUnit 0 n (matUnit m 0 (lp.single (E := fun _ : ℕ ↦ K) 2 0 v)) = 0 := by
          simp [matUnit, lp.evalCLM_apply, hnm]
        rw [h0, map_zero T.val, FunLike.coe_zero, Pi.zero_apply, lp.single_apply,
          Pi.single_eq_of_ne hnm]
    have hT_eq : T.val = amp a := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
      have hL := hx.map T.val T.val.continuous
      have hR := hx.map (amp a) (amp a).continuous
      have hterm : (⇑T.val ∘ fun n : ℕ ↦ lp.single 2 n (x n)) =
          (⇑(amp a) ∘ fun n : ℕ ↦ lp.single 2 n (x n)) := funext fun n ↦ by
        change T.val (lp.single 2 n (x n)) = amp a (lp.single 2 n (x n))
        rw [hT_single n (x n), lp.ampliationStarAlgHom_apply, lp.ampliation_single]
      exact (hterm ▸ hL).unique hR
    have ha_mem : a ∈ M := by
      rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro b' hb'
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp (hdiag_comm ⟨b', hb'⟩) T.val T.property
      rw [hT_eq, ← map_mul, ← map_mul] at hcomm
      have hcomm' : lp.ampliation ℕ 2 (a * b') = lp.ampliation ℕ 2 (b' * a) := by
        simpa only [amp, lp.ampliationStarAlgHom_apply] using hcomm
      exact (lp.ampliation_injective (ι := ℕ) (p := 2) hcomm').symm
    exact ⟨⟨a, ha_mem⟩, hT_eq⟩
  let diagHom : M →⋆ₐ[ℂ] M_diag :=
    { toFun := fun a ↦ ⟨amp a.val, hdiag_mem a⟩
      map_one' := Subtype.ext (map_one amp)
      map_mul' := fun a b ↦ Subtype.ext (map_mul amp a.val b.val)
      map_zero' := Subtype.ext (map_zero amp)
      map_add' := fun a b ↦ Subtype.ext (map_add amp a.val b.val)
      commutes' := fun c ↦ Subtype.ext (amp.commutes c)
      map_star' := fun a ↦ Subtype.ext (map_star amp a.val) }
  let diagEquiv : M ≃⋆ₐ[ℂ] M_diag :=
    StarAlgEquiv.ofBijective diagHom
      ⟨fun a b hab ↦ Subtype.ext <|
        lp.ampliation_injective (ι := ℕ) (p := 2)
          (by simpa [diagHom, amp, lp.ampliationStarAlgHom_apply] using congrArg Subtype.val hab),
       fun T ↦ by
        obtain ⟨a, ha⟩ := hM_diag_eq T
        exact ⟨a, Subtype.ext ha.symm⟩⟩
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq K
  let u : ℕ → K := fun n ↦ (((1 + ‖seq n‖)⁻¹ : ℝ) : ℂ) • seq n
  have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by
    rw [norm_smul]
    have hpos : (0 : ℝ) < 1 + ‖seq n‖ := by positivity
    have hnormc : ‖(((1 + ‖seq n‖)⁻¹ : ℝ) : ℂ)‖ = (1 + ‖seq n‖)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnormc, inv_mul_le_iff₀ hpos, mul_one]
    linarith [norm_nonneg (seq n)]
  have hΩ'_mem : Memℓp (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) • u n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (n + 1))]
    have h1 : (1 / 2 : ℝ) ^ (n + 1) * ‖u n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      mul_le_of_le_one_right (by positivity) (hu_norm n)
    have h2 : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
      have hp : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, pow_succ']
        norm_num
      rw [hp]
      have hpow : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2
  let Ω' : lp (fun _ : ℕ ↦ K) 2 := ⟨fun n ↦ (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) • u n, hΩ'_mem⟩
  have hΩ'_ne : Ω' ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : K)
    obtain ⟨n₀, hn₀⟩ := hseq.exists_dist_lt w (norm_pos_iff.mpr hw)
    have hseq_ne : seq n₀ ≠ 0 := by
      intro h0
      rw [h0, dist_zero_right] at hn₀
      exact lt_irrefl _ hn₀
    intro hΩ0
    have hn : Ω' n₀ = 0 := congrArg (fun x : lp (fun _ : ℕ ↦ K) 2 ↦ x n₀) hΩ0
    change (((1 / 2 : ℝ) ^ (n₀ + 1) : ℝ) : ℂ) • ((((1 + ‖seq n₀‖)⁻¹ : ℝ) : ℂ) • seq n₀) = 0 at hn
    rw [smul_eq_zero, smul_eq_zero] at hn
    rcases hn with hc1 | hc2 | hseq0
    · exact (by positivity : (0 : ℝ) < (1 / 2) ^ (n₀ + 1)).ne' (Complex.ofReal_eq_zero.mp hc1)
    · exact (inv_ne_zero (by positivity : (1 + ‖seq n₀‖ : ℝ) ≠ 0)) (Complex.ofReal_eq_zero.mp hc2)
    · exact hseq_ne hseq0
  let ΩE : lp (fun _ : ℕ ↦ K) 2 := ((‖Ω'‖⁻¹ : ℝ) : ℂ) • Ω'
  have hΩE_norm : ‖ΩE‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΩ'_ne)]
  have hΩE_sep : M_diag.IsSeparatingVector ΩE := by
    rw [VonNeumannAlgebra.isSeparatingVector_iff]
    intro T hT hTΩ
    obtain ⟨a, ha⟩ := hM_diag_eq ⟨T, hT⟩
    change T = amp a.val at ha
    have ha0 : a.val = 0 := by
      have hseq0 : ∀ n : ℕ, a.val (seq n) = 0 := by
        intro n
        have hn : (amp a.val ΩE) n = 0 := by
          rw [← ha]
          exact congrArg (fun x : lp (fun _ : ℕ ↦ K) 2 ↦ x n) hTΩ
        rw [lp.ampliationStarAlgHom_apply, lp.ampliation_apply_apply] at hn
        change a.val (((‖Ω'‖⁻¹ : ℝ) : ℂ) • ((((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) •
          ((((1 + ‖seq n‖)⁻¹ : ℝ) : ℂ) • seq n))) = 0 at hn
        simp only [map_smul, smul_eq_zero] at hn
        rcases hn with hc1 | hc2 | hc3 | h0
        · exact False.elim
            ((inv_ne_zero (norm_ne_zero_iff.mpr hΩ'_ne)) (Complex.ofReal_eq_zero.mp hc1))
        · exact False.elim ((by positivity : (0 : ℝ) < (1 / 2) ^ (n + 1)).ne'
            (Complex.ofReal_eq_zero.mp hc2))
        · exact False.elim ((inv_ne_zero (by positivity : (1 + ‖seq n‖ : ℝ) ≠ 0))
            (Complex.ofReal_eq_zero.mp hc3))
        · exact h0
      ext v
      have hcl := closure_minimal (s := Set.range seq) (t := {w : K | a.val w = 0})
        (by rintro _ ⟨n, rfl⟩; exact hseq0 n)
        (isClosed_eq a.val.continuous continuous_const)
      have hv : v ∈ closure (Set.range seq) := by rw [hseq.closure_eq]; trivial
      exact hcl hv
    rw [ha, ha0]
    exact map_zero amp
  exact ⟨lp (fun _ : ℕ ↦ K) 2, inferInstance, inferInstance, inferInstance, inferInstance,
    M_diag, ΩE, hΩE_norm, hΩE_sep, diagEquiv, lp.single (E := fun _ : ℕ ↦ K) 2 0,
    fun a u v ↦ by
      change ⟪u, a.val v⟫_ℂ = ⟪lp.single 2 0 u, amp a.val (lp.single 2 0 v)⟫_ℂ
      rw [lp.ampliationStarAlgHom_apply, lp.ampliation_single, lp.inner_eq_tsum]
      have hterm : (fun n : ℕ ↦ ⟪(lp.single (E := fun _ : ℕ ↦ K) 2 0 u) n,
            (lp.single (E := fun _ : ℕ ↦ K) 2 0 (a.val v)) n⟫_ℂ) =
          fun n : ℕ ↦ if n = 0 then ⟪u, a.val v⟫_ℂ else 0 := by
        funext n
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      rw [hterm, tsum_ite_eq]⟩

/-- Every von Neumann algebra on a nontrivial separable complex Hilbert space is `*-isomorphic`
to a von Neumann algebra on a separable complex Hilbert space admitting a cyclic and separating
unit vector, via a `*-isomorphism` that is WOT-continuous on norm-bounded sequences. -/
theorem exists_cyclic_separating_starAlgEquiv {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K] [Nontrivial K]
    (M : VonNeumannAlgebra K) :
    ∃ (H₀ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (_ : SeparableSpace H₀)
      (N₀ : VonNeumannAlgebra H₀) (Ω₀ : H₀),
      ‖Ω₀‖ = 1 ∧ N₀.IsCyclicVector Ω₀ ∧ N₀.IsSeparatingVector Ω₀ ∧
      ∃ e₀ : N₀ ≃⋆ₐ[ℂ] M,
        ∀ (y : ℕ → N₀) (y₀ : N₀) (C : ℝ), (∀ n, ‖(y n).val‖ ≤ C) →
          (∀ ξ η : H₀, Tendsto (fun n ↦ ⟪ξ, (y n).val η⟫_ℂ) atTop (𝓝 ⟪ξ, y₀.val η⟫_ℂ)) →
          ∀ u v : K, Tendsto (fun n ↦ ⟪u, (e₀ (y n)).val v⟫_ℂ) atTop (𝓝 ⟪u, (e₀ y₀).val v⟫_ℂ) := by
  obtain ⟨E, _, _, _, _, M_diag, ΩE, hΩE_norm, hΩE_sep, diagEquiv, s, hs⟩ :=
    exists_separating_starAlgEquiv M
  let H₀Sub : Submodule ℂ E := M_diag.cyclicSubspace ΩE
  have hH₀_closed : IsClosed (H₀Sub : Set E) := M_diag.isClosed_cyclicSubspace ΩE
  have _ : CompleteSpace H₀Sub := hH₀_closed.completeSpace_coe
  have _ : H₀Sub.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace H₀Sub
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : SeparableSpace H₀Sub := inferInstance
  have hH₀_inv : ∀ T ∈ M_diag, ∀ v ∈ H₀Sub, T v ∈ H₀Sub := by
    intro T hT v hv
    have hv_cl : v ∈ closure ((fun x : E →L[ℂ] E ↦ x ΩE) '' (M_diag : Set (E →L[ℂ] E))) := by
      have hv' : v ∈ (H₀Sub : Set E) := hv
      rwa [VonNeumannAlgebra.coe_cyclicSubspace] at hv'
    have hmem : T v ∈ closure ((fun x : E →L[ℂ] E ↦ x ΩE) '' (M_diag : Set (E →L[ℂ] E))) := by
      have hsub : T '' ((fun x : E →L[ℂ] E ↦ x ΩE) '' (M_diag : Set (E →L[ℂ] E))) ⊆
          (fun x : E →L[ℂ] E ↦ x ΩE) '' (M_diag : Set (E →L[ℂ] E)) := by
        rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        exact ⟨T * S, mul_mem hT hS, rfl⟩
      exact (closure_mono hsub) (image_closure_subset_closure_image T.continuous ⟨v, hv_cl, rfl⟩)
    change T v ∈ (H₀Sub : Set E)
    rwa [VonNeumannAlgebra.coe_cyclicSubspace]
  let Ω₀ : H₀Sub := ⟨ΩE, M_diag.self_mem_cyclicSubspace ΩE⟩
  have hH₀_sep : ∀ T : M_diag, (∀ v : H₀Sub, T.val v = 0) → T = 0 := fun T hT ↦
    Subtype.ext (VonNeumannAlgebra.isSeparatingVector_iff.mp hΩE_sep T.property (hT Ω₀))
  obtain ⟨e, he⟩ := starAlgEquiv_of_separating_invariant_subspace M_diag H₀Sub hH₀_inv hH₀_sep
  let N₀ : VonNeumannAlgebra H₀Sub :=
    VonNeumannAlgebra.adjoin (Set.range (restrictSubspaceHom M_diag H₀Sub hH₀_inv))
  have hΩ₀_norm : ‖Ω₀‖ = 1 := hΩE_norm
  have hΩ₀_cyc : N₀.IsCyclicVector Ω₀ := by
    rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
    intro v _
    change v ∈ (N₀.cyclicSubspace Ω₀ : Set H₀Sub)
    rw [VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff]
    intro ε hε
    have hv_cl : (v : E) ∈
        closure ((fun x : E →L[ℂ] E ↦ x ΩE) '' (M_diag : Set (E →L[ℂ] E))) := by
      have := v.property; rwa [← SetLike.mem_coe, VonNeumannAlgebra.coe_cyclicSubspace] at this
    obtain ⟨_, ⟨S, hS, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl ε hε
    let y : N₀ := ⟨restrictSubspaceHom M_diag H₀Sub hH₀_inv ⟨S, hS⟩,
      VonNeumannAlgebra.subset_adjoin
        (s := Set.range (restrictSubspaceHom M_diag H₀Sub hH₀_inv)) ⟨⟨S, hS⟩, rfl⟩⟩
    refine ⟨y.val Ω₀, ⟨y.val, y.property, rfl⟩, ?_⟩
    have hyΩ : (y.val Ω₀ : E) = S ΩE :=
        restrictSubspaceHom_apply_coe M_diag H₀Sub hH₀_inv ⟨S, hS⟩ Ω₀
    simpa [Subtype.dist_eq, hyΩ] using hdist
  have hΩ₀_sep : N₀.IsSeparatingVector Ω₀ := by
    rw [VonNeumannAlgebra.isSeparatingVector_iff]
    intro y hy hyΩ
    have he0 : (e ⟨y, hy⟩).val ΩE = 0 := by
      have h1 := he ⟨y, hy⟩ Ω₀
      rw [hyΩ] at h1
      exact h1
    have hey0 : e ⟨y, hy⟩ = 0 :=
      Subtype.ext (VonNeumannAlgebra.isSeparatingVector_iff.mp hΩE_sep (e ⟨y, hy⟩).property he0)
    have h0 : (⟨y, hy⟩ : N₀) = 0 := e.injective (show e ⟨y, hy⟩ = e 0 by rw [hey0, map_zero])
    exact congrArg Subtype.val h0
  let e₀ : N₀ ≃⋆ₐ[ℂ] M := e.trans diagEquiv.symm
  have he_norm (a : N₀) : ‖(e a).val‖ = ‖a.val‖ :=
    NonUnitalStarAlgHom.norm_map e.toStarAlgHom.toNonUnitalStarAlgHom e.injective a
  have he₀_wot : ∀ (y : ℕ → N₀) (y₀ : N₀) (C : ℝ), (∀ n, ‖(y n).val‖ ≤ C) →
      (∀ ξ η : H₀Sub, Tendsto (fun n ↦ ⟪ξ, (y n).val η⟫_ℂ) atTop (𝓝 ⟪ξ, y₀.val η⟫_ℂ)) →
      ∀ u v : K, Tendsto (fun n ↦ ⟪u, (e₀ (y n)).val v⟫_ℂ) atTop (𝓝 ⟪u, (e₀ y₀).val v⟫_ℂ) := by
    intro y y₀ C hyC hy_wot u v
    have hinner_eq (a : N₀) : ⟪u, (e₀ a).val v⟫_ℂ = ⟪s u, (e a).val (s v)⟫_ℂ := by
      have h1 := hs (diagEquiv.symm (e a)) u v
      simpa only [e₀, StarAlgEquiv.trans_apply, diagEquiv.apply_symm_apply] using h1
    simp_rw [hinner_eq]
    have hb'_eq (a : N₀) (b' : M_diag.commutant) :
        ⟪s u, (e a).val (b'.val ΩE)⟫_ℂ =
          ⟪H₀Sub.orthogonalProjectionOnto ((star b'.val) (s u)), a.val Ω₀⟫_ℂ := by
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp b'.property (e a).val (e a).property
      have h1 : (e a).val (b'.val ΩE) = b'.val ((e a).val ΩE) :=
        congrArg (fun L : E →L[ℂ] E ↦ L ΩE) hcomm
      rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        show (e a).val ΩE = (a.val Ω₀ : E) from he a Ω₀]
      exact (inner_coe_orthogonalProjectionOnto_left H₀Sub ((star b'.val) (s u)) (a.val Ω₀)).symm
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B : ℝ := max 1 (|C| + ‖y₀.val‖) * (‖s u‖ + 1)
    have hB_pos : 0 < B := by positivity
    have hcomm_cyc : M_diag.commutant.IsCyclicVector ΩE :=
      VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩE_sep
    have hsv_cl : s v ∈ closure ((fun x : E →L[ℂ] E ↦ x ΩE) ''
        (M_diag.commutant : Set (E →L[ℂ] E))) := by
      have htop : s v ∈ (M_diag.commutant.cyclicSubspace ΩE : Set E) := by
        rw [VonNeumannAlgebra.isCyclicVector_iff.mp hcomm_cyc]; trivial
      rwa [VonNeumannAlgebra.coe_cyclicSubspace] at htop
    obtain ⟨_, ⟨b', hb', rfl⟩, hdist_b'⟩ :=
      Metric.mem_closure_iff.mp hsv_cl (ε / (2 * B)) (by positivity)
    have hbv : ‖s v - b' ΩE‖ < ε / (2 * B) := by
      simpa [dist_eq_norm] using hdist_b'
    let ξ : H₀Sub := H₀Sub.orthogonalProjectionOnto ((star b') (s u))
    have hlim_b' : Tendsto (fun n ↦ ⟪s u, (e (y n)).val (b' ΩE)⟫_ℂ) atTop
        (𝓝 ⟪s u, (e y₀).val (b' ΩE)⟫_ℂ) := by
      simpa only [hb'_eq _ ⟨b', hb'⟩] using hy_wot ξ Ω₀
    filter_upwards [Metric.tendsto_nhds.mp hlim_b' (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm] at hn ⊢
    have hsplit : ⟪s u, (e (y n)).val (s v)⟫_ℂ - ⟪s u, (e y₀).val (s v)⟫_ℂ =
        ⟪s u, ((e (y n)).val - (e y₀).val) (s v - b' ΩE)⟫_ℂ +
          (⟪s u, (e (y n)).val (b' ΩE)⟫_ℂ - ⟪s u, (e y₀).val (b' ΩE)⟫_ℂ) := by
      simp only [sub_apply, map_sub, inner_sub_right]
      ring
    have hdiff_norm : ‖(e (y n)).val - (e y₀).val‖ ≤ max 1 (|C| + ‖y₀.val‖) := by
      have h1 : ‖(e (y n)).val - (e y₀).val‖ ≤ ‖(e (y n)).val‖ + ‖(e y₀).val‖ := norm_sub_le _ _
      rw [he_norm (y n), he_norm y₀] at h1
      have hyn : ‖(y n).val‖ ≤ |C| := (hyC n).trans (le_abs_self C)
      linarith [le_max_right (1 : ℝ) (|C| + ‖y₀.val‖)]
    have ht1 : ‖⟪s u, ((e (y n)).val - (e y₀).val) (s v - b' ΩE)⟫_ℂ‖ ≤ ε / 2 := by
      have h1 : ‖⟪s u, ((e (y n)).val - (e y₀).val) (s v - b' ΩE)⟫_ℂ‖ ≤
          ‖s u‖ * (‖(e (y n)).val - (e y₀).val‖ * ‖s v - b' ΩE‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      have h2 : ‖s u‖ * (‖(e (y n)).val - (e y₀).val‖ * ‖s v - b' ΩE‖) ≤ B * ‖s v - b' ΩE‖ := by
        have hsu : ‖s u‖ ≤ ‖s u‖ + 1 := by linarith
        have hprod : ‖s u‖ * ‖(e (y n)).val - (e y₀).val‖ ≤ B := by
          dsimp only [B]
          rw [mul_comm (max 1 (|C| + ‖y₀.val‖))]
          exact mul_le_mul hsu hdiff_norm (norm_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_right hprod (norm_nonneg (s v - b' ΩE))
        linarith
      have h3 : B * ‖s v - b' ΩE‖ ≤ B * (ε / (2 * B)) :=
        mul_le_mul_of_nonneg_left hbv.le hB_pos.le
      have h4 : B * (ε / (2 * B)) = ε / 2 := by field_simp [hB_pos.ne']
      linarith
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨H₀Sub, inferInstance, inferInstance, inferInstance, inferInstance, N₀, Ω₀,
    hΩ₀_norm, hΩ₀_cyc, hΩ₀_sep, e₀, he₀_wot⟩

end InvariantSubspace

/-! ### Section 2: Elementary Tracial Commutation Theorem -/

section TracialCommutation

/-- **Elementary tracial commutation theorem**: if `Ω` is cyclic and tracial for a von Neumann
algebra `N`, then any bounded operator `T` commuting with right multiplication by `N` (i.e.,
`⟪a Ω, T (b c Ω)⟫ = ⟪a c* Ω, T (b Ω)⟫` for all `a, b, c ∈ N`) belongs to `N`. -/
theorem mem_of_commute_rightMul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (N : VonNeumannAlgebra K) (Ω : K) (hcyc : N.IsCyclicVector Ω)
    (htr : ∀ a b : N, ⟪Ω, (a * b).val Ω⟫_ℂ = ⟪Ω, (b * a).val Ω⟫_ℂ) (T : K →L[ℂ] K)
    (hcomm : ∀ a b c : N, ⟪a.val Ω, T ((b * c).val Ω)⟫_ℂ = ⟪(a * star c).val Ω, T (b.val Ω)⟫_ℂ) :
    T ∈ N := by
  have hstar_norm (a : N) : ‖(star a).val Ω‖ = ‖a.val Ω‖ := by
    have h1 : ⟪(star a).val Ω, (star a).val Ω⟫_ℂ = ⟪a.val Ω, a.val Ω⟫_ℂ := by
      calc ⟪(star a).val Ω, (star a).val Ω⟫_ℂ
          = ⟪Ω, (a * star a).val Ω⟫_ℂ := by
              change ⟪(star a.val) Ω, (star a.val) Ω⟫_ℂ = ⟪Ω, a.val ((star a.val) Ω)⟫_ℂ
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪Ω, (star a * a).val Ω⟫_ℂ := htr a (star a)
        _ = ⟪a.val Ω, a.val Ω⟫_ℂ := by
              change ⟪Ω, (star a.val) (a.val Ω)⟫_ℂ = _
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hsq : ‖(star a).val Ω‖ ^ 2 = ‖a.val Ω‖ ^ 2 := by
      have h2 : ((‖(star a).val Ω‖ ^ 2 : ℝ) : ℂ) = ((‖a.val Ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_self_eq_ofReal_norm_sq, h1, inner_self_eq_ofReal_norm_sq]
      exact Complex.ofReal_injective h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdense : ∀ u : K, ∃ seq : ℕ → N, Tendsto (fun k ↦ (seq k).val Ω) atTop (nhds u) := by
    intro u
    have hu : u ∈ closure ((fun x : K →L[ℂ] K ↦ x Ω) '' (N : Set (K →L[ℂ] K))) := by
      have htop : u ∈ (N.cyclicSubspace Ω : Set K) := by
        rw [VonNeumannAlgebra.isCyclicVector_iff.mp hcyc]; trivial
      rwa [VonNeumannAlgebra.coe_cyclicSubspace] at htop
    have happrox (k : ℕ) : ∃ a : N, ‖a.val Ω - u‖ < (k + 1 : ℝ)⁻¹ := by
      obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hu (k + 1 : ℝ)⁻¹ (by positivity)
      exact ⟨⟨a, ha⟩, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
    choose seq hseq using happrox
    refine ⟨seq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ((k + 1 : ℝ)⁻¹) ≤ ((N₀ + 1 : ℝ)⁻¹) := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.add_le_add_right hk 1
    calc ‖(seq k).val Ω - u‖ < (k + 1 : ℝ)⁻¹ := hseq k
      _ ≤ (N₀ + 1 : ℝ)⁻¹ := hle
      _ = 1 / ((N₀ : ℝ) + 1) := by rw [one_div]
      _ < ε := hN₀
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro x' hx'
  obtain ⟨c, hc⟩ := hdense (x' Ω)
  have hc_star_cauchy : CauchySeq (fun k ↦ (star (c k)).val Ω) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq ε hε
    refine ⟨N₀, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff : (star (c j)).val Ω - (star (c k)).val Ω = (star (c j - c k)).val Ω := by
      simp
    rw [hdiff, hstar_norm (c j - c k)]
    simpa [dist_eq_norm] using hN₀ j hj k hk
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc_star_cauchy
  have hw_eq : w = (star x') Ω := by
    refine ext_inner_left ℂ fun u ↦ ?_
    obtain ⟨a_seq, ha_seq⟩ := hdense u
    have hinner_a (a : N) : ⟪a.val Ω, w⟫_ℂ = ⟪a.val Ω, (star x') Ω⟫_ℂ := by
      have hlim : Tendsto (fun k ↦ ⟪a.val Ω, (star (c k)).val Ω⟫_ℂ) atTop (nhds ⟪a.val Ω, w⟫_ℂ) :=
        tendsto_const_nhds.inner hw
      have hterm (k : ℕ) : ⟪a.val Ω, (star (c k)).val Ω⟫_ℂ = ⟪(c k).val Ω, (star a).val Ω⟫_ℂ := by
        calc ⟪a.val Ω, (star (c k)).val Ω⟫_ℂ
            = ⟪Ω, (star a * star (c k)).val Ω⟫_ℂ := by
                change ⟪a.val Ω, (star (c k)).val Ω⟫_ℂ = ⟪Ω, (star a.val) ((star (c k)).val Ω)⟫_ℂ
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪Ω, (star (c k) * star a).val Ω⟫_ℂ := htr (star a) (star (c k))
          _ = ⟪(c k).val Ω, (star a).val Ω⟫_ℂ := by
                change ⟪Ω, (star (c k).val) ((star a).val Ω)⟫_ℂ = _
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have hlim2 : Tendsto (fun k ↦ ⟪(c k).val Ω, (star a).val Ω⟫_ℂ) atTop
          (nhds ⟪x' Ω, (star a).val Ω⟫_ℂ) := hc.inner tendsto_const_nhds
      simp_rw [hterm] at hlim
      have heq := tendsto_nhds_unique hlim hlim2
      rw [heq]
      have hcomm_ax : a.val * x' = x' * a.val :=
          VonNeumannAlgebra.mem_commutant_iff.mp hx' a.val a.property
      calc ⟪x' Ω, (star a).val Ω⟫_ℂ
          = ⟪a.val (x' Ω), Ω⟫_ℂ := by
              change ⟪x' Ω, (star a.val) Ω⟫_ℂ = _
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪x' (a.val Ω), Ω⟫_ℂ := by
              rw [show a.val (x' Ω) = x' (a.val Ω) from congrArg (fun L : K →L[ℂ] K ↦ L Ω) hcomm_ax]
        _ = ⟪a.val Ω, (star x') Ω⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hL : Tendsto (fun k ↦ ⟪(a_seq k).val Ω, w⟫_ℂ) atTop (nhds ⟪u, w⟫_ℂ) :=
      ha_seq.inner tendsto_const_nhds
    have hR : Tendsto (fun k ↦ ⟪(a_seq k).val Ω, (star x') Ω⟫_ℂ) atTop (nhds ⟪u, (star x') Ω⟫_ℂ) :=
      ha_seq.inner tendsto_const_nhds
    simp_rw [hinner_a] at hL
    exact tendsto_nhds_unique hL hR
  rw [hw_eq] at hw
  have hinner_ab (a b : N) : ⟪a.val Ω, T (x' (b.val Ω))⟫_ℂ = ⟪a.val Ω, x' (T (b.val Ω))⟫_ℂ := by
    have hcomm_bx : b.val * x' = x' * b.val :=
        VonNeumannAlgebra.mem_commutant_iff.mp hx' b.val b.property
    have hcomm_asx : a.val * star x' = star x' * a.val :=
      VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hx') a.val a.property
    have hL : Tendsto (fun k ↦ ⟪a.val Ω, T ((b * c k).val Ω)⟫_ℂ) atTop
        (nhds ⟪a.val Ω, T (x' (b.val Ω))⟫_ℂ) := by
      have h1 : Tendsto (fun k ↦ T (b.val ((c k).val Ω))) atTop (nhds (T (b.val (x' Ω)))) :=
        (T.continuous.comp b.val.continuous).continuousAt.tendsto.comp hc
      have h2 : b.val (x' Ω) = x' (b.val Ω) := congrArg (fun L : K →L[ℂ] K ↦ L Ω) hcomm_bx
      rw [h2] at h1
      exact tendsto_const_nhds.inner h1
    have hR : Tendsto (fun k ↦ ⟪(a * star (c k)).val Ω, T (b.val Ω)⟫_ℂ) atTop
        (nhds ⟪(star x') (a.val Ω), T (b.val Ω)⟫_ℂ) := by
      have h1 : Tendsto (fun k ↦ a.val ((star (c k)).val Ω)) atTop (nhds (a.val ((star x') Ω))) :=
        a.val.continuous.continuousAt.tendsto.comp hw
      have h2 : a.val ((star x') Ω) = (star x') (a.val Ω) :=
        congrArg (fun L : K →L[ℂ] K ↦ L Ω) hcomm_asx
      rw [h2] at h1
      exact h1.inner tendsto_const_nhds
    simp_rw [hcomm a b] at hL
    have heq := tendsto_nhds_unique hL hR
    rw [heq, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  ext v
  obtain ⟨b_seq, hb_seq⟩ := hdense v
  refine ext_inner_left ℂ fun u ↦ ?_
  obtain ⟨a_seq, ha_seq⟩ := hdense u
  have hinner_u (b : N) : ⟪u, x' (T (b.val Ω))⟫_ℂ = ⟪u, T (x' (b.val Ω))⟫_ℂ := by
    have hL : Tendsto (fun k ↦ ⟪(a_seq k).val Ω, x' (T (b.val Ω))⟫_ℂ) atTop
        (nhds ⟪u, x' (T (b.val Ω))⟫_ℂ) := ha_seq.inner tendsto_const_nhds
    have hR : Tendsto (fun k ↦ ⟪(a_seq k).val Ω, T (x' (b.val Ω))⟫_ℂ) atTop
        (nhds ⟪u, T (x' (b.val Ω))⟫_ℂ) := ha_seq.inner tendsto_const_nhds
    simp_rw [← hinner_ab _ b] at hL
    exact tendsto_nhds_unique hL hR
  have hL : Tendsto (fun k ↦ ⟪u, x' (T ((b_seq k).val Ω))⟫_ℂ) atTop (nhds ⟪u, x' (T v)⟫_ℂ) :=
    tendsto_const_nhds.inner ((x'.continuous.comp T.continuous).continuousAt.tendsto.comp hb_seq)
  have hR : Tendsto (fun k ↦ ⟪u, T (x' ((b_seq k).val Ω))⟫_ℂ) atTop (nhds ⟪u, T (x' v)⟫_ℂ) :=
    tendsto_const_nhds.inner ((T.continuous.comp x'.continuous).continuousAt.tendsto.comp hb_seq)
  simp_rw [hinner_u] at hL
  exact tendsto_nhds_unique hL hR

end TracialCommutation

end VonNeumannAlgebra
