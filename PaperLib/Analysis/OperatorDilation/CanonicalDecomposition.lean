/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Canonical Contraction Decomposition, Power Partial Isometries, and Wold Decomposition

This module develops the single-operator structure theory of contractions, power partial
isometries, isometries, and unilateral shifts on a Hilbert space `H` over `RCLike 𝕜`:
1. `signedPow` and `defectOp = (1 - T† ∘L T).posSqrt`, with isometric-vector criteria.
2. `IsCompletelyNonUnitary`, unitary/adjoint invariance, reducing restrictions, and purity.
3. Sz.-Nagy–Foias canonical subspaces `canonicalUnitarySubspace` and `canonicalCnuSubspace`,
   norm/defect/range formulas, reducing orthogonal decomposition, uniqueness, and reducing
   subspace restriction formulas.
4. `IsPowerPartialIsometry`, contractivity, range projections, and canonical subspace formulas.
5. `IsWoldShift`, uniqueness `W = ker V†`, telescoping defects, Wold decomposition, and the
   five-way unilateral-shift equivalence (including `InnerProductSpace.lpRightShift`).

## Main declarations

* `ContinuousLinearMap.signedPow`, `ContinuousLinearMap.defectOp`,
  `ContinuousLinearMap.ker_defectOp_eq_ker_one_sub`,
  `ContinuousLinearMap.norm_apply_eq_norm_iff_one_sub_adjoint_comp_self_apply_eq_zero`,
  `ContinuousLinearMap.norm_apply_eq_norm_iff_defectOp_apply_eq_zero`.
* `ContinuousLinearMap.mem_unitary_restrict_of_isReducing`,
  `ContinuousLinearMap.IsCompletelyNonUnitary`, `ContinuousLinearMap.IsCompletelyNonUnitary.conj`,
  `ContinuousLinearMap.isCompletelyNonUnitary_adjoint_iff`,
  `ContinuousLinearMap.IsCompletelyNonUnitary.restrict`,
  `ContinuousLinearMap.IsCompletelyNonUnitary.of_tendsto_adjoint_pow`,
  `ContinuousLinearMap.IsCompletelyNonUnitary.of_opNorm_lt_one`,
  `ContinuousLinearMap.not_isCompletelyNonUnitary_of_mem_unitary`.
* `ContinuousLinearMap.canonicalUnitarySubspace`, `ContinuousLinearMap.canonicalCnuSubspace`,
  `ContinuousLinearMap.canonicalCnuSubspace_eq_topologicalClosure_iSup`,
  `ContinuousLinearMap.mem_canonicalUnitarySubspace_iff_norm`,
  `ContinuousLinearMap.mem_canonicalUnitarySubspace_iff_signedPow`,
  `ContinuousLinearMap.canonicalUnitarySubspace_eq_iInf_ker_defectOp`,
  `ContinuousLinearMap.canonicalUnitarySubspace_isReducing`,
  `ContinuousLinearMap.canonicalCnuSubspace_isReducing`,
  `ContinuousLinearMap.mem_unitary_restrict_canonicalUnitarySubspace`,
  `ContinuousLinearMap.isCompletelyNonUnitary_restrict_canonicalCnuSubspace`,
  `ContinuousLinearMap.isHilbertSum_canonicalDecomposition`,
  `ContinuousLinearMap.canonicalUnitarySubspace_sup_canonicalCnuSubspace`,
  `ContinuousLinearMap.isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot`,
  `ContinuousLinearMap.mem_unitary_iff_canonicalUnitarySubspace_eq_top`,
  `ContinuousLinearMap.canonicalDecomposition_unique`,
  `ContinuousLinearMap.map_canonicalUnitarySubspace_restrict`,
  `ContinuousLinearMap.map_canonicalUnitarySubspace_restrict_eq_iInf`,
  `ContinuousLinearMap.map_canonicalCnuSubspace_restrict`,
  `ContinuousLinearMap.map_canonicalCnuSubspace_restrict_eq_topologicalClosure`.
* `ContinuousLinearMap.IsPowerPartialIsometry`,
  `ContinuousLinearMap.IsPowerPartialIsometry.opNorm_le_one`,
  `ContinuousLinearMap.IsPowerPartialIsometry.adjoint_pow_comp_pow_eq_starProjection`,
  `ContinuousLinearMap.IsPowerPartialIsometry.pow_comp_adjoint_pow_eq_starProjection`,
  `ContinuousLinearMap.IsPowerPartialIsometry.canonicalUnitarySubspace_eq`,
  `ContinuousLinearMap.IsPowerPartialIsometry.canonicalCnuSubspace_eq`.
* `ContinuousLinearMap.IsWoldShift`,
  `ContinuousLinearMap.IsWoldShift.wandering_eq_ker_adjoint`,
  `ContinuousLinearMap.isometry_one_sub_pow_comp_adjoint_pow_eq_sum`,
  `ContinuousLinearMap.orthogonalFamily_map_pow_ker_adjoint`,
  `ContinuousLinearMap.range_one_sub_pow_comp_adjoint_pow_of_isometry`,
  `ContinuousLinearMap.canonicalUnitarySubspace_of_isometry`,
  `ContinuousLinearMap.canonicalCnuSubspace_of_isometry_eq_range`,
  `ContinuousLinearMap.canonicalCnuSubspace_of_isometry`,
  `ContinuousLinearMap.isWoldShift_restrict_canonicalCnuSubspace_of_isometry`,
  `ContinuousLinearMap.isWoldShift_iff_isometry_and_isCompletelyNonUnitary`,
  `ContinuousLinearMap.isWoldShift_iff_isometry_and_iInf_range_eq_bot`,
  `ContinuousLinearMap.isWoldShift_iff_isometry_and_tendsto_adjoint_pow`,
  `ContinuousLinearMap.isWoldShift_iff_exists_unitary_lpRightShift`,
  `ContinuousLinearMap.isWoldShift_lpRightShift`.

## References

* Satyabrata Majee, Amit Maji, *Wold-type decomposition for Un-twisted contractions*,
  arXiv:2207.02115 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Helpers

private lemma one_comp_eq (A : H →L[𝕜] H) : (1 : H →L[𝕜] H) ∘L A = A := one_mul A

private lemma comp_one_eq (A : H →L[𝕜] H) : A ∘L (1 : H →L[𝕜] H) = A := mul_one A

private lemma opNorm_pow_le (A : H →L[𝕜] H) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma opNorm_pow_le_one {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) (n : ℕ) : ‖A ^ n‖ ≤ 1 :=
  (opNorm_pow_le A n).trans (pow_le_one₀ (norm_nonneg A) hA)

private lemma isometry_pow {A : H →L[𝕜] H} (hA : Isometry A) (n : ℕ) : Isometry (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isometry_id
  | succ k ih => rw [pow_succ]; exact ih.comp hA

private lemma opNorm_le_one_of_isometry {A : H →L[𝕜] H} (hA : Isometry A) : ‖A‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, hA.norm_map_of_map_zero (map_zero A)]

private lemma coe_pow_restrict {A : H →L[𝕜] H} {M : Submodule 𝕜 H}
    (hM : ∀ x ∈ M, A x ∈ M) (n : ℕ) (x : M) : (((A.restrict hM) ^ n) x : H) = (A ^ n) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, coe_restrict_apply, ih,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]

private lemma opNorm_restrict_le {A : H →L[𝕜] H} {M : Submodule 𝕜 H}
    (hM : ∀ x ∈ M, A x ∈ M) : ‖A.restrict hM‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    rw [← Submodule.norm_coe, coe_restrict_apply]; exact A.le_opNorm (x : H)

private lemma starProjection_congr {K₁ K₂ : Submodule 𝕜 H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection :=
  ContinuousLinearMap.ext fun x ↦ (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h ▸ K₁.starProjection_apply_mem x) fun y hy ↦
      (Submodule.mem_orthogonal' K₁ _).mp (K₁.sub_starProjection_mem_orthogonal x) y (h ▸ hy)).symm

/-- A bounded operator `V : H →L[𝕜] H` is a **unilateral shift** if `V` is an isometry admitting a
closed generating wandering subspace `W ≤ H`. -/
def IsWoldShift (V : H →L[𝕜] H) : Prop :=
  Isometry V ∧ ∃ W : Submodule 𝕜 H, IsClosed (W : Set H) ∧
    OrthogonalFamily 𝕜 (fun n : ℕ ↦ ↥(W.map (V ^ n).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) ∧
    (⨆ n : ℕ, W.map (V ^ n).toLinearMap).topologicalClosure = ⊤

@[grind =]
theorem isWoldShift_iff {V : H →L[𝕜] H} :
    V.IsWoldShift ↔ Isometry V ∧ ∃ W : Submodule 𝕜 H, IsClosed (W : Set H) ∧
      OrthogonalFamily 𝕜 (fun n : ℕ ↦ ↥(W.map (V ^ n).toLinearMap))
        (fun _ ↦ Submodule.subtypeₗᵢ _) ∧
      (⨆ n : ℕ, W.map (V ^ n).toLinearMap).topologicalClosure = ⊤ := Iff.rfl

/-- Every unilateral shift is an isometry. -/
theorem IsWoldShift.isometry {V : H →L[𝕜] H} (hV : V.IsWoldShift) : Isometry V := hV.1

end Helpers

section SignedPowAndDefect

variable [CompleteSpace H]

/-- **Signed integer powers** `T^{[m]}` (`T ^ m` for `m ≥ 0`, `(T†) ^ |m|` for `m < 0`). -/
noncomputable def signedPow (T : H →L[𝕜] H) : ℤ → H →L[𝕜] H
  | Int.ofNat m => T ^ m
  | Int.negSucc m => (T†) ^ (m + 1)

theorem signedPow_def (T : H →L[𝕜] H) (m : ℤ) :
    signedPow T m = match m with | Int.ofNat n => T ^ n | Int.negSucc n => (T†) ^ (n + 1) := by rfl

@[simp, grind =] theorem signedPow_zero (T : H →L[𝕜] H) : signedPow T 0 = 1 := by rfl

@[simp, grind =] theorem signedPow_ofNat (T : H →L[𝕜] H) (m : ℕ) : signedPow T (m : ℤ) = T ^ m := by
  rfl

@[simp, grind =]
theorem signedPow_neg_ofNat (T : H →L[𝕜] H) (m : ℕ) : signedPow T (-(m : ℤ)) = (T†) ^ m := by
  cases m <;> rfl

@[simp]
theorem adjoint_signedPow (T : H →L[𝕜] H) (m : ℤ) : (signedPow T m)† = signedPow T (-m) := by
  cases m with
  | ofNat n =>
    change (signedPow T (n : ℤ))† = signedPow T (-(n : ℤ))
    rw [signedPow_ofNat, signedPow_neg_ofNat]; exact star_pow T n
  | negSucc n =>
    change ((T†) ^ (n + 1))† = signedPow T (-Int.negSucc n)
    rw [Int.neg_negSucc, signedPow_ofNat]
    simpa only [star_eq_adjoint, adjoint_adjoint] using star_pow (T†) (n + 1)

private lemma opNorm_signedPow_le_one {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) (m : ℤ) :
    ‖signedPow T m‖ ≤ 1 := by
  cases m with
  | ofNat n => exact opNorm_pow_le_one hT n
  | negSucc n =>
    exact opNorm_pow_le_one (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (n + 1)

/-- The **single-operator defect** `D_T = (1 - T† ∘L T)^{1/2}` (defaulting to `0` off `0 ≤ ·`). -/
noncomputable def defectOp (T : H →L[𝕜] H) : H →L[𝕜] H := (1 - T† ∘L T).posSqrt

theorem defectOp_def (T : H →L[𝕜] H) : defectOp T = (1 - T† ∘L T).posSqrt := by
  rfl

/-- `defectOp T` is a positive operator. -/
theorem isPositive_defectOp (T : H →L[𝕜] H) : (defectOp T).IsPositive :=
  isPositive_posSqrt (1 - T† ∘L T)

private lemma one_sub_adjoint_comp_self_nonneg {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - T† ∘L T := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨(IsSelfAdjoint.one (H →L[𝕜] H)).sub (isPositive_adjoint_comp_self T).isSelfAdjoint,
    fun x ↦ ?_⟩
  have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (by simpa only [one_mul] using T.le_of_opNorm_le hT x)
  rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]; linarith

/-- For a contraction `‖T‖ ≤ 1`, `ker (defectOp T) = ker (1 - T† ∘L T)`. -/
theorem ker_defectOp_eq_ker_one_sub {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    LinearMap.ker (defectOp T).toLinearMap = LinearMap.ker (1 - T† ∘L T).toLinearMap :=
  ker_posSqrt (one_sub_adjoint_comp_self_nonneg hT)

/-- For a contraction `‖T‖ ≤ 1`, `‖T x‖ = ‖x‖` if and only if `defectOp T x = 0`. -/
theorem norm_apply_eq_norm_iff_defectOp_apply_eq_zero {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1)
    (x : H) : ‖T x‖ = ‖x‖ ↔ defectOp T x = 0 := by
  have hsq : ‖defectOp T x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
    rw [defectOp_def, norm_posSqrt_apply_sq (one_sub_adjoint_comp_self_nonneg hT),
      sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub, adjoint_inner_left,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  rw [← norm_eq_zero, ← sq_eq_zero_iff, hsq, sub_eq_zero, eq_comm,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- For a contraction `‖T‖ ≤ 1`, `‖T x‖ = ‖x‖` if and only if `(1 - T† ∘L T) x = 0`. -/
theorem norm_apply_eq_norm_iff_one_sub_adjoint_comp_self_apply_eq_zero {T : H →L[𝕜] H}
    (hT : ‖T‖ ≤ 1) (x : H) : ‖T x‖ = ‖x‖ ↔ (1 - T† ∘L T) x = 0 := by
  rw [norm_apply_eq_norm_iff_defectOp_apply_eq_zero hT]
  change x ∈ LinearMap.ker (defectOp T).toLinearMap ↔
    x ∈ LinearMap.ker (1 - T† ∘L T).toLinearMap
  rw [ker_defectOp_eq_ker_one_sub hT]

end SignedPowAndDefect

section CanonicalAndCnu

variable [CompleteSpace H]

/-- Restriction of `T ∈ unitary (H →L[𝕜] H)` to a closed `T`-reducing subspace is unitary. -/
theorem mem_unitary_restrict_of_isReducing {T : H →L[𝕜] H} (hT : T ∈ unitary (H →L[𝕜] H))
    {L : Submodule 𝕜 H} [CompleteSpace L] (hL : ∀ x ∈ L, T x ∈ L) (hred : L.IsReducing T) :
    T.restrict hL ∈ unitary (L →L[𝕜] L) := by
  have hL' : ∀ x ∈ L, (T†) x ∈ L :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hred).2
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hT
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;> ext x <;>
    simp only [ContinuousLinearMap.mul_def, star_eq_adjoint, adjoint_restrict hL hL', comp_apply,
      coe_restrict_apply, one_apply_eq_self]
  · exact congr($h1 (x : H))
  · exact congr($h2 (x : H))

/-- `T` is **completely non-unitary** (c.n.u.) if it has no nonzero closed `T`-reducing subspace on
which `T` restricts to a unitary operator. -/
def IsCompletelyNonUnitary (T : H →L[𝕜] H) : Prop :=
  ∀ L : Submodule 𝕜 H, ∀ (hLc : IsClosed (L : Set H)) (hL : ∀ x ∈ L, T x ∈ L),
    let _ : CompleteSpace L := hLc.completeSpace_coe
    L.IsReducing T → T.restrict hL ∈ unitary (L →L[𝕜] L) → L = ⊥

@[grind =]
theorem isCompletelyNonUnitary_iff {T : H →L[𝕜] H} :
    T.IsCompletelyNonUnitary ↔
      ∀ L : Submodule 𝕜 H, ∀ (hLc : IsClosed (L : Set H)) (hL : ∀ x ∈ L, T x ∈ L),
        let _ : CompleteSpace L := hLc.completeSpace_coe
        L.IsReducing T → T.restrict hL ∈ unitary (L →L[𝕜] L) → L = ⊥ := Iff.rfl

private lemma isCompletelyNonUnitary_iff_completeSpace {T : H →L[𝕜] H} :
    T.IsCompletelyNonUnitary ↔
      ∀ (L : Submodule 𝕜 H) [CompleteSpace L] (hL : ∀ x ∈ L, T x ∈ L),
        L.IsReducing T → T.restrict hL ∈ unitary (L →L[𝕜] L) → L = ⊥ :=
  ⟨fun h L _ hL hred hu ↦ h L (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed hL hred hu,
   fun h L hLc hL hred hu ↦ by let _ := hLc.completeSpace_coe; exact h L hL hred hu⟩

@[simp]
theorem isCompletelyNonUnitary_adjoint_iff {T : H →L[𝕜] H} :
    (T†).IsCompletelyNonUnitary ↔ T.IsCompletelyNonUnitary := by
  suffices ∀ S : H →L[𝕜] H, S.IsCompletelyNonUnitary → (S†).IsCompletelyNonUnitary from
    ⟨fun h ↦ by simpa only [adjoint_adjoint] using this (T†) h, this T⟩
  intro S hS; rw [isCompletelyNonUnitary_iff_completeSpace] at hS ⊢
  intro L _ hL' hred' hu'
  have hred : L.IsReducing S := (ContinuousLinearMap.isReducing_adjoint_iff (U := L)).mp hred'
  have hL : ∀ x ∈ L, S x ∈ L := hred.mem_invtSubmodule
  exact hS L hL hred (by rwa [← Unitary.star_mem_iff, star_eq_adjoint, adjoint_restrict hL hL'])

/-- Every pure operator (`(T† ^ n) x → 0` for all `x`) is completely non-unitary. -/
theorem IsCompletelyNonUnitary.of_tendsto_adjoint_pow {T : H →L[𝕜] H}
    (hpure : ∀ x, Tendsto (fun n : ℕ ↦ ((T†) ^ n) x) atTop (𝓝 0)) :
    T.IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_completeSpace]; intro L _ hL hred hu
  have hL' : ∀ x ∈ L, (T†) x ∈ L :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hred).2
  have hu_adj : (T.restrict hL)† ∈ unitary (L →L[𝕜] L) := by
    rw [← star_eq_adjoint]; exact Unitary.star_mem hu
  rw [eq_bot_iff]; intro x hx
  have hconst : ∀ n : ℕ, ‖((T†) ^ n) x‖ = ‖x‖ := fun n ↦ by
    have hpow : ((((T.restrict hL)†) ^ n) ⟨x, hx⟩ : H) = ((T†) ^ n) x := by
      rw [adjoint_restrict hL hL']; exact coe_pow_restrict hL' n ⟨x, hx⟩
    rw [← hpow]; exact norm_map_of_mem_unitary (Submonoid.pow_mem _ hu_adj n) ⟨x, hx⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖((T†) ^ n) x‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hpure x).norm
  have hlimx : Tendsto (fun n : ℕ ↦ ‖((T†) ^ n) x‖) atTop (𝓝 ‖x‖) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  exact norm_eq_zero.mp (tendsto_nhds_unique hlimx hlim0)

/-- Every strict contraction (`‖T‖ < 1`) is completely non-unitary. -/
theorem IsCompletelyNonUnitary.of_opNorm_lt_one {T : H →L[𝕜] H} (hT : ‖T‖ < 1) :
    T.IsCompletelyNonUnitary := by
  refine IsCompletelyNonUnitary.of_tendsto_adjoint_pow fun x ↦ ?_
  have hadj : ‖T†‖ < 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT
  refine squeeze_zero_norm (a := fun n : ℕ ↦ ‖T†‖ ^ n * ‖x‖)
    (fun n ↦ (((T†) ^ n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (opNorm_pow_le (T†) n) (norm_nonneg x))) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hadj).mul_const ‖x‖

/-- On a nontrivial Hilbert space, no unitary operator is completely non-unitary. -/
theorem not_isCompletelyNonUnitary_of_mem_unitary [Nontrivial H] {T : H →L[𝕜] H}
    (hT : T ∈ unitary (H →L[𝕜] H)) : ¬ T.IsCompletelyNonUnitary := by
  intro hcnu
  have htop_cl : IsClosed ((⊤ : Submodule 𝕜 H) : Set H) := by simp
  let _ : CompleteSpace (⊤ : Submodule 𝕜 H) := htop_cl.completeSpace_coe
  have htop : ∀ x ∈ (⊤ : Submodule 𝕜 H), T x ∈ (⊤ : Submodule 𝕜 H) := fun _ _ ↦ trivial
  exact top_ne_bot (hcnu ⊤ htop_cl htop Submodule.isReducing_top
    (mem_unitary_restrict_of_isReducing hT htop Submodule.isReducing_top))

/-- The **canonical unitary subspace**
`ℋ_u(T) = ⨅ m : ℕ, ker (1 - (T† ^ m)(T ^ m)) ⊓ ker (1 - (T ^ m)(T† ^ m))` of `T : H →L[𝕜] H`. -/
noncomputable def canonicalUnitarySubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  ⨅ m : ℕ, LinearMap.ker (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊓
    LinearMap.ker (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap

/-- The **canonical c.n.u. subspace** `ℋ_{¬u}(T) = (canonicalUnitarySubspace T)ᗮ`. -/
noncomputable def canonicalCnuSubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  (canonicalUnitarySubspace T)ᗮ

theorem canonicalUnitarySubspace_def (T : H →L[𝕜] H) :
    canonicalUnitarySubspace T = ⨅ m : ℕ, LinearMap.ker (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊓
      LinearMap.ker (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap := by rfl

theorem canonicalCnuSubspace_def (T : H →L[𝕜] H) :
    canonicalCnuSubspace T = (canonicalUnitarySubspace T)ᗮ := by rfl

/-- `canonicalUnitarySubspace T` is a closed subspace of `H`. -/
theorem isClosed_canonicalUnitarySubspace (T : H →L[𝕜] H) :
    IsClosed (canonicalUnitarySubspace T : Set H) := by
  have heq : (canonicalUnitarySubspace T : Set H) =
      ⋂ m : ℕ, (((1 - ((T†) ^ m) ∘L (T ^ m)).ker : Set H) ∩
        ((1 - (T ^ m) ∘L ((T†) ^ m)).ker : Set H)) := by ext x; simp [canonicalUnitarySubspace_def]
  rw [heq]; exact isClosed_iInter fun m ↦
    ((1 - ((T†) ^ m) ∘L (T ^ m)).isClosed_ker).inter ((1 - (T ^ m) ∘L ((T†) ^ m)).isClosed_ker)

/-- `canonicalCnuSubspace T` is a closed subspace of `H`. -/
theorem isClosed_canonicalCnuSubspace (T : H →L[𝕜] H) : IsClosed (canonicalCnuSubspace T : Set H) :=
  Submodule.isClosed_orthogonal (canonicalUnitarySubspace T)

/-- `canonicalUnitarySubspace T` is complete as a Hilbert subspace of `H`. -/
instance instCompleteSpaceCanonicalUnitarySubspace (T : H →L[𝕜] H) :
    CompleteSpace (canonicalUnitarySubspace T) :=
  (isClosed_canonicalUnitarySubspace T).completeSpace_coe

/-- `canonicalCnuSubspace T` is complete as a Hilbert subspace of `H`. -/
instance instCompleteSpaceCanonicalCnuSubspace (T : H →L[𝕜] H) :
    CompleteSpace (canonicalCnuSubspace T) := (isClosed_canonicalCnuSubspace T).completeSpace_coe

@[simp]
theorem canonicalUnitarySubspace_adjoint (T : H →L[𝕜] H) :
    canonicalUnitarySubspace (T†) = canonicalUnitarySubspace T := by
  simp only [canonicalUnitarySubspace_def, adjoint_adjoint]; exact iInf_congr fun _ ↦ inf_comm _ _

@[simp]
theorem canonicalCnuSubspace_adjoint (T : H →L[𝕜] H) :
    canonicalCnuSubspace (T†) = canonicalCnuSubspace T := by
  rw [canonicalCnuSubspace_def, canonicalCnuSubspace_def, canonicalUnitarySubspace_adjoint]

private lemma conj_one_sub_adjoint_pow_comp_pow {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (S : H →L[𝕜] H) (m : ℕ) (x : H) :
    (1 - (((e.conjStarAlgEquiv S)†) ^ m) ∘L (e.conjStarAlgEquiv S ^ m)) (e x) =
      e ((1 - ((S†) ^ m) ∘L (S ^ m)) x) := by
  change (1 - (star (e.conjStarAlgEquiv S)) ^ m * (e.conjStarAlgEquiv S) ^ m) (e x) =
    e ((1 - (star S) ^ m * S ^ m) x)
  rw [← map_star, ← map_pow, ← map_pow, ← map_mul, ← map_one e.conjStarAlgEquiv, ← map_sub]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma canonicalUnitarySubspace_conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (T : H →L[𝕜] H) :
    canonicalUnitarySubspace (e.conjStarAlgEquiv T) =
      (canonicalUnitarySubspace T).map e.toLinearMap := by
  have h1 := conj_one_sub_adjoint_pow_comp_pow e T
  have h2 : ∀ (m : ℕ) (x : H),
      (1 - (e.conjStarAlgEquiv T ^ m) ∘L (((e.conjStarAlgEquiv T)†) ^ m)) (e x) =
        e ((1 - (T ^ m) ∘L ((T†) ^ m)) x) := fun m x ↦ by
    have h := conj_one_sub_adjoint_pow_comp_pow e (T†) m x
    have heq : e.conjStarAlgEquiv (T†) = (e.conjStarAlgEquiv T)† := map_star e.conjStarAlgEquiv T
    rwa [adjoint_adjoint, heq, adjoint_adjoint] at h
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [canonicalUnitarySubspace_def, Submodule.mem_iInf, Submodule.mem_inf,
    LinearMap.mem_ker, coe_coe, Submodule.mem_map, h1, h2]
  refine ⟨fun hx ↦ ⟨x, fun m ↦ ⟨e.injective ((hx m).1.trans (map_zero e).symm),
    e.injective ((hx m).2.trans (map_zero e).symm)⟩, rfl⟩, ?_⟩
  rintro ⟨z, hz, hze⟩; obtain rfl : z = x := e.injective hze
  exact fun m ↦ ⟨by rw [(hz m).1, map_zero], by rw [(hz m).2, map_zero]⟩

/-- Closed-span range characterization of `canonicalCnuSubspace T`. -/
theorem canonicalCnuSubspace_eq_topologicalClosure_iSup (T : H →L[𝕜] H) :
    canonicalCnuSubspace T = (⨆ m : ℕ,
      LinearMap.range (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊔
        LinearMap.range (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap).topologicalClosure := by
  have hsa : ∀ (S : H →L[𝕜] H) (m : ℕ),
      (1 - ((S†) ^ m) ∘L (S ^ m))† = 1 - ((S†) ^ m) ∘L (S ^ m) := fun S m ↦ by
    rw [show (S†) ^ m = (S ^ m)† from (star_pow S m).symm]
    exact ((IsSelfAdjoint.one (H →L[𝕜] H)).sub
      (isPositive_adjoint_comp_self (S ^ m)).isSelfAdjoint).adjoint_eq
  set U : Submodule 𝕜 H := ⨆ m : ℕ,
    LinearMap.range (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊔
      LinearMap.range (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap
  have hU_orth : Uᗮ = canonicalUnitarySubspace T := by
    rw [← Submodule.iInf_orthogonal, canonicalUnitarySubspace_def]; refine iInf_congr fun m ↦ ?_
    rw [← Submodule.inf_orthogonal, ContinuousLinearMap.orthogonal_range,
      ContinuousLinearMap.orthogonal_range, hsa T m]
    simpa only [adjoint_adjoint] using congrArg (fun A : H →L[𝕜] H ↦
      LinearMap.ker (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊓ LinearMap.ker A.toLinearMap)
      (hsa (T†) m)
  rw [canonicalCnuSubspace_def, ← hU_orth, Submodule.orthogonal_orthogonal_eq_closure]

/-- Orthogonal Hilbert-sum decomposition `H = canonicalUnitarySubspace T ⊕ canonicalCnuSubspace T`.
-/
theorem isHilbertSum_canonicalDecomposition (T : H →L[𝕜] H) :
    IsHilbertSum 𝕜
      (fun b : Bool ↦ ↥(cond b (canonicalUnitarySubspace T) (canonicalCnuSubspace T)))
      (fun b ↦ (cond b (canonicalUnitarySubspace T) (canonicalCnuSubspace T)).subtypeₗᵢ) :=
  (canonicalUnitarySubspace T).isHilbertSumOrthogonal

/-- Algebraic direct-sum completeness `canonicalUnitarySubspace T ⊔ canonicalCnuSubspace T = ⊤`. -/
theorem canonicalUnitarySubspace_sup_canonicalCnuSubspace (T : H →L[𝕜] H) :
    canonicalUnitarySubspace T ⊔ canonicalCnuSubspace T = ⊤ :=
  Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- An operator `T : H →L[𝕜] H` is unitary if and only if `canonicalUnitarySubspace T = ⊤`. -/
theorem mem_unitary_iff_canonicalUnitarySubspace_eq_top {T : H →L[𝕜] H} :
    T ∈ unitary (H →L[𝕜] H) ↔ canonicalUnitarySubspace T = ⊤ := by
  have hpow : ∀ {S : H →L[𝕜] H}, S† ∘L S = 1 → ∀ m : ℕ, ((S†) ^ m) ∘L (S ^ m) = 1 :=
    fun {S} hS m ↦ by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_comp_eq]
      | succ k ih =>
        calc ((S†) ^ (k + 1)) ∘L (S ^ (k + 1))
            = ((S†) ^ k) ∘L (S† ∘L S) ∘L (S ^ k) := by
              rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
              simp only [comp_assoc]
          _ = 1 := by rw [hS, one_comp_eq, ih]
  constructor
  · intro hT
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hT
    have h1' : T† ∘L T = 1 := h1
    have h2' : (T†)† ∘L (T†) = 1 := by simpa only [adjoint_adjoint] using (show T ∘L T† = 1 from h2)
    rw [canonicalUnitarySubspace_def, eq_top_iff]; intro x _
    have hp2 := hpow h2'; simp only [adjoint_adjoint] at hp2; simp [hpow h1', hp2]
  · intro htop
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;> ext x <;>
      have hx : x ∈ canonicalUnitarySubspace T := htop ▸ trivial
    · rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx
      have h := LinearMap.mem_ker.mp (hx 1).1
      rw [pow_one, pow_one, coe_coe, sub_apply, one_apply_eq_self, comp_apply, sub_eq_zero] at h
      exact h.symm
    · rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx
      have h := LinearMap.mem_ker.mp (hx 1).2
      rw [pow_one, pow_one, coe_coe, sub_apply, one_apply_eq_self, comp_apply, sub_eq_zero] at h
      exact h.symm

private lemma coe_one_sub_adjoint_pow_comp_pow_restrict {S : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM_inv : ∀ x ∈ M, S x ∈ M) (hM_adj : ∀ x ∈ M, (S†) x ∈ M)
    (m : ℕ) (x : M) :
    (((1 - (((S.restrict hM_inv)†) ^ m) ∘L ((S.restrict hM_inv) ^ m)) x) : H) =
      (1 - ((S†) ^ m) ∘L (S ^ m)) x := by
  simp only [sub_apply, one_apply_eq_self, comp_apply, Submodule.coe_sub]
  rw [adjoint_restrict hM_inv hM_adj, coe_pow_restrict hM_adj m, coe_pow_restrict hM_inv m]

/-- **Reducing-restriction formula for `canonicalUnitarySubspace` (intersection form).** -/
theorem map_canonicalUnitarySubspace_restrict {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : M.IsReducing T) (hM_inv : ∀ x ∈ M, T x ∈ M) :
    (canonicalUnitarySubspace (T.restrict hM_inv)).map M.subtype =
      M ⊓ canonicalUnitarySubspace T := by
  have hM_adj : ∀ x ∈ M, (T†) x ∈ M :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2
  set R := T.restrict hM_inv
  have hker1 : ∀ (m : ℕ) (x : M),
      (1 - ((R†) ^ m) ∘L (R ^ m)) x = 0 ↔ (1 - ((T†) ^ m) ∘L (T ^ m)) x = 0 := fun m x ↦ by
    rw [← Subtype.coe_inj, coe_one_sub_adjoint_pow_comp_pow_restrict hM_inv hM_adj m x,
      Submodule.coe_zero]
  have hker2 : ∀ (m : ℕ) (x : M),
      (1 - (R ^ m) ∘L ((R†) ^ m)) x = 0 ↔ (1 - (T ^ m) ∘L ((T†) ^ m)) x = 0 := fun m x ↦ by
    have hc := coe_one_sub_adjoint_pow_comp_pow_restrict hM_adj
      (by simpa only [adjoint_adjoint] using hM_inv) m x
    rw [← adjoint_restrict hM_inv hM_adj] at hc
    simp only [adjoint_adjoint] at hc
    rw [← Subtype.coe_inj, Submodule.coe_zero, hc]
  ext y
  simp only [Submodule.mem_map, Submodule.coe_subtype, canonicalUnitarySubspace_def,
    Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, coe_coe]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.property, fun m ↦ ⟨(hker1 m x).mp (hx m).1,
      (hker2 m x).mp (hx m).2⟩⟩,
    by rintro ⟨hyM, hy⟩; exact ⟨⟨y, hyM⟩, fun m ↦ ⟨(hker1 m ⟨y, hyM⟩).mpr (hy m).1,
      (hker2 m ⟨y, hyM⟩).mpr (hy m).2⟩, rfl⟩⟩

/-- **Reducing-restriction formula for `canonicalUnitarySubspace` (restricted-kernel form).** -/
theorem map_canonicalUnitarySubspace_restrict_eq_iInf {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : M.IsReducing T) (hM_inv : ∀ x ∈ M, T x ∈ M) :
    (canonicalUnitarySubspace (T.restrict hM_inv)).map M.subtype = ⨅ m : ℕ,
      (LinearMap.ker ((1 - ((T†) ^ m) ∘L (T ^ m)) ∘L M.subtypeL).toLinearMap).map M.subtype ⊓
        (LinearMap.ker ((1 - (T ^ m) ∘L ((T†) ^ m)) ∘L M.subtypeL).toLinearMap).map M.subtype := by
  rw [map_canonicalUnitarySubspace_restrict hM hM_inv, canonicalUnitarySubspace_def]; ext y
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, coe_coe,
    Submodule.mem_map, Submodule.coe_subtype, comp_apply, Submodule.subtypeL_apply]
  refine ⟨fun ⟨hyM, hy⟩ m ↦ ⟨⟨⟨y, hyM⟩, (hy m).1, rfl⟩, ⟨⟨y, hyM⟩, (hy m).2, rfl⟩⟩, fun hy ↦ ?_⟩
  obtain ⟨⟨x₀, _, rfl⟩, _⟩ := hy 0; refine ⟨x₀.property, fun m ↦ ?_⟩
  rcases hy m with ⟨⟨_, hx₁, h₁⟩, ⟨_, hx₂, h₂⟩⟩; rw [h₁] at hx₁; rw [h₂] at hx₂; exact ⟨hx₁, hx₂⟩

/-- **Reducing-restriction formula for `canonicalCnuSubspace` (intersection form).** -/
theorem map_canonicalCnuSubspace_restrict {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : M.IsReducing T) (hM_inv : ∀ x ∈ M, T x ∈ M) :
    (canonicalCnuSubspace (T.restrict hM_inv)).map M.subtype = M ⊓ canonicalCnuSubspace T := by
  have hcommT : M.starProjection ∘L T = T ∘L M.starProjection :=
    (M.isReducing_coe_iff_commute_starProjection (A := T)).mp hM
  have hcommTadj : M.starProjection ∘L T† = T† ∘L M.starProjection := by
    simpa only [adjoint_comp, (isSelfAdjoint_starProjection M).adjoint_eq] using
      (congrArg ContinuousLinearMap.adjoint hcommT).symm
  have hcp : ∀ m : ℕ, M.starProjection ∘L (T ^ m) = (T ^ m) ∘L M.starProjection :=
    fun m ↦ (show Commute M.starProjection T from hcommT).pow_right m
  have hca : ∀ m : ℕ, M.starProjection ∘L ((T†) ^ m) = ((T†) ^ m) ∘L M.starProjection :=
    fun m ↦ (show Commute M.starProjection (T†) from hcommTadj).pow_right m
  have hproj_mem : ∀ x ∈ canonicalUnitarySubspace T,
      M.starProjection x ∈ M ⊓ canonicalUnitarySubspace T := fun x hx ↦ by
    rw [Submodule.mem_inf]; refine ⟨M.starProjection_apply_mem x, ?_⟩
    rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx ⊢; intro m
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp (hx m)
    rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, comp_apply] at hx1 hx2
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩ <;>
      rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, comp_apply]
    · have hc1 := congr($(hcp m) x); have hc2 := congr($(hca m) ((T ^ m) x))
      simp only [comp_apply] at hc1 hc2; rw [← hc1, ← hc2, ← map_sub, hx1, map_zero]
    · have hc1 := congr($(hca m) x); have hc2 := congr($(hcp m) (((T†) ^ m) x))
      simp only [comp_apply] at hc1 hc2; rw [← hc1, ← hc2, ← map_sub, hx2, map_zero]
  have hu_map := map_canonicalUnitarySubspace_restrict hM hM_inv
  ext y; simp only [Submodule.mem_map, Submodule.coe_subtype, canonicalCnuSubspace_def,
    Submodule.mem_inf, Submodule.mem_orthogonal]
  refine ⟨?_, fun ⟨hyM, hy⟩ ↦ ⟨⟨y, hyM⟩, fun w hw ↦ hy w (by
    have h : (w : H) ∈ M ⊓ canonicalUnitarySubspace T := by rw [← hu_map]; exact ⟨w, hw, rfl⟩
    exact (Submodule.mem_inf.mp h).2), rfl⟩⟩
  rintro ⟨z, hz, rfl⟩; refine ⟨z.property, fun u hu ↦ ?_⟩
  have hpu : M.starProjection u ∈ (canonicalUnitarySubspace (T.restrict hM_inv)).map M.subtype := by
    rw [hu_map]; exact hproj_mem u hu
  rcases hpu with ⟨w, hw, hw_eq⟩
  calc ⟪u, (z : H)⟫_𝕜 = ⟪u, M.starProjection (z : H)⟫_𝕜 := by
        rw [M.starProjection_eq_self_iff.mpr z.property]
    _ = ⟪M.starProjection u, (z : H)⟫_𝕜 := (M.inner_starProjection_left_eq_right u z).symm
    _ = ⟪(w : H), (z : H)⟫_𝕜 := by rw [← hw_eq]; rfl
    _ = 0 := hz w hw

/-- **Reducing-restriction formula for `canonicalCnuSubspace` (closed-span image form).** -/
theorem map_canonicalCnuSubspace_restrict_eq_topologicalClosure {T : H →L[𝕜] H}
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM : M.IsReducing T) (hM_inv : ∀ x ∈ M, T x ∈ M) :
    (canonicalCnuSubspace (T.restrict hM_inv)).map M.subtype = (⨆ m : ℕ,
      M.map (1 - ((T†) ^ m) ∘L (T ^ m)).toLinearMap ⊔
        M.map (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap).topologicalClosure := by
  have hM_adj : ∀ x ∈ M, (T†) x ∈ M :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2
  set R := T.restrict hM_inv
  have hmap_aux : ∀ {S : H →L[𝕜] H} (hS : ∀ x ∈ M, S x ∈ M) (hSa : ∀ x ∈ M, (S†) x ∈ M) (m : ℕ),
      (LinearMap.range (1 - (((S.restrict hS)†) ^ m) ∘L ((S.restrict hS) ^ m)).toLinearMap).map
        M.subtype = M.map (1 - ((S†) ^ m) ∘L (S ^ m)).toLinearMap := fun {S} hS hSa m ↦ by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe, Submodule.coe_subtype]
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩
              exact ⟨x, x.property, (coe_one_sub_adjoint_pow_comp_pow_restrict hS hSa m x).symm⟩,
           by rintro ⟨u, hu, rfl⟩
              exact ⟨_, ⟨⟨u, hu⟩, rfl⟩, coe_one_sub_adjoint_pow_comp_pow_restrict hS hSa m ⟨u, hu⟩⟩⟩
  have hmap2 : ∀ m : ℕ,
      (LinearMap.range (1 - (R ^ m) ∘L ((R†) ^ m)).toLinearMap).map M.subtype =
        M.map (1 - (T ^ m) ∘L ((T†) ^ m)).toLinearMap := fun m ↦ by
    have h := hmap_aux hM_adj (by simpa only [adjoint_adjoint] using hM_inv) m
    rw [← adjoint_restrict hM_inv hM_adj] at h; simpa only [adjoint_adjoint] using h
  set S : Submodule 𝕜 M := ⨆ m : ℕ,
    LinearMap.range (1 - ((R†) ^ m) ∘L (R ^ m)).toLinearMap ⊔
      LinearMap.range (1 - (R ^ m) ∘L ((R†) ^ m)).toLinearMap
  have hcl : (S.topologicalClosure).map M.subtype = (S.map M.subtype).topologicalClosure := by
    refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _
      (Submodule.map_mono (Submodule.le_topologicalClosure S))
      (M.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
        (Submodule.isClosed_topologicalClosure S)))
    rw [Submodule.map_le_iff_le_comap]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.map_le_iff_le_comap.mp (Submodule.le_topologicalClosure (S.map M.subtype)))
      ((Submodule.isClosed_topologicalClosure _).preimage M.subtypeL.continuous)
  rw [canonicalCnuSubspace_eq_topologicalClosure_iSup R, hcl, Submodule.map_iSup]
  congr 1; refine iSup_congr fun m ↦ ?_; rw [Submodule.map_sup, hmap_aux hM_inv hM_adj m, hmap2 m]

private lemma mem_unitary_restrict_of_le_canonicalUnitarySubspace {T : H →L[𝕜] H}
    {L : Submodule 𝕜 H} [CompleteSpace L] (hred : L.IsReducing T) (hL : ∀ x ∈ L, T x ∈ L)
    (hle : L ≤ canonicalUnitarySubspace T) : T.restrict hL ∈ unitary (L →L[𝕜] L) := by
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top, eq_top_iff]
  have hmap := map_canonicalUnitarySubspace_restrict hred hL
  rw [inf_eq_left.mpr hle] at hmap; intro x _
  have hx : (x : H) ∈ (canonicalUnitarySubspace (T.restrict hL)).map L.subtype := by
    rw [hmap]; exact x.property
  rcases hx with ⟨z, hz, hzx⟩; rwa [← Subtype.ext hzx]

/-- Conjugation by a linear isometric equivalence preserves `IsCompletelyNonUnitary`. -/
theorem IsCompletelyNonUnitary.conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {T : H →L[𝕜] H}
    (hT : T.IsCompletelyNonUnitary) : (e.conjStarAlgEquiv T).IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_completeSpace] at hT ⊢; intro L' _ hL' hred' hu'
  have hmap' := map_canonicalUnitarySubspace_restrict hred' hL'
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu', Submodule.map_top,
    Submodule.range_subtype] at hmap'
  have hL'_le : L' ≤ canonicalUnitarySubspace (e.conjStarAlgEquiv T) := inf_eq_left.mp hmap'.symm
  let L : Submodule 𝕜 H := L'.map e.symm.toLinearMap
  let _ : CompleteSpace L := (e.symm.toHomeomorph.isClosedMap _
    (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed).completeSpace_coe
  have hL'_adj : ∀ y ∈ L', ((e.conjStarAlgEquiv T)†) y ∈ L' :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hred').2
  have hL_inv : ∀ x ∈ L, T x ∈ L := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.conjStarAlgEquiv T y, hL' y hy, by simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]⟩
  have hL_adj : ∀ x ∈ L, (T†) x ∈ L := by
    rintro _ ⟨y, hy, rfl⟩; refine ⟨((e.conjStarAlgEquiv T)†) y, hL'_adj y hy, ?_⟩
    change e.symm (star (e.conjStarAlgEquiv T) y) = (star T) (e.symm y); rw [← map_star]; simp
  have hL_red : L.IsReducing T :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hL_inv, hL_adj⟩
  have hL_le : L ≤ canonicalUnitarySubspace T := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (canonicalUnitarySubspace T).map e.toLinearMap := by
      rw [← canonicalUnitarySubspace_conj]; exact hL'_le hy
    rcases hy' with ⟨x, hx, hxy⟩; have hxe : x = e.symm y := e.injective (by simpa using hxy)
    change e.symm y ∈ canonicalUnitarySubspace T; rwa [← hxe]
  have hL_bot : L = ⊥ := hT L hL_inv hL_red
    (mem_unitary_restrict_of_le_canonicalUnitarySubspace hL_red hL_inv hL_le)
  rw [eq_bot_iff]; intro y hy
  have hmem : e.symm y ∈ L := ⟨y, hy, rfl⟩
  rw [hL_bot, Submodule.mem_bot] at hmem; simpa using congrArg e hmem

/-- `IsCompletelyNonUnitary` is invariant under unitary equivalence. -/
theorem isCompletelyNonUnitary_congr {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (T : H →L[𝕜] H) :
    (e.conjStarAlgEquiv T).IsCompletelyNonUnitary ↔ T.IsCompletelyNonUnitary :=
  ⟨fun h ↦ by convert h.conj e.symm; ext x; simp, fun h ↦ h.conj e⟩

/-- Complete non-unitarity passes to restrictions on closed `T`-reducing subspaces. -/
theorem IsCompletelyNonUnitary.restrict {T : H →L[𝕜] H} (hT : T.IsCompletelyNonUnitary)
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM_inv : ∀ x ∈ M, T x ∈ M) (hM : M.IsReducing T) :
    (T.restrict hM_inv).IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_completeSpace] at hT ⊢; intro L _ hL hred hu
  have hM_adj : ∀ x ∈ M, (T†) x ∈ M :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2
  have hL_adj : ∀ x ∈ L, ((T.restrict hM_inv)†) x ∈ L :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hred).2
  let L₀ : Submodule 𝕜 H := L.map M.subtype
  let _ : CompleteSpace L₀ := (M.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
    (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed).completeSpace_coe
  have hL₀_inv : ∀ y ∈ L₀, T y ∈ L₀ := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨(T.restrict hM_inv) x, hL x hx, rfl⟩
  have hL₀_adj : ∀ y ∈ L₀, (T†) y ∈ L₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨((T.restrict hM_inv)†) x, hL_adj x hx, by rw [adjoint_restrict hM_inv hM_adj]; rfl⟩
  have hL₀_red : L₀.IsReducing T :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hL₀_inv, hL₀_adj⟩
  have hL_le : L ≤ canonicalUnitarySubspace (T.restrict hM_inv) := by
    have hmap := map_canonicalUnitarySubspace_restrict hred hL
    rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu, Submodule.map_top,
      Submodule.range_subtype] at hmap
    exact inf_eq_left.mp hmap.symm
  have hL₀_le : L₀ ≤ canonicalUnitarySubspace T := (Submodule.map_mono hL_le).trans
    ((map_canonicalUnitarySubspace_restrict hM hM_inv).trans_le inf_le_right)
  have hL₀_bot : L₀ = ⊥ := hT L₀ hL₀_inv hL₀_red
    (mem_unitary_restrict_of_le_canonicalUnitarySubspace hL₀_red hL₀_inv hL₀_le)
  rw [eq_bot_iff]; intro x hx
  have hx0 : ((x : M) : H) ∈ L₀ := ⟨x, hx, rfl⟩
  rw [hL₀_bot, Submodule.mem_bot] at hx0; rw [Submodule.mem_bot]; exact Subtype.ext hx0

/-- **Norm characterization of `canonicalUnitarySubspace T`** for `‖T‖ ≤ 1`. -/
theorem mem_canonicalUnitarySubspace_iff_norm {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) (x : H) :
    x ∈ canonicalUnitarySubspace T ↔
      ∀ n : ℕ, 1 ≤ n → ‖(T ^ n) x‖ = ‖x‖ ∧ ‖((T†) ^ n) x‖ = ‖x‖ := by
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT
  have hpow1 : ∀ m : ℕ, (1 - ((T†) ^ m) ∘L (T ^ m)) x = 0 ↔ ‖(T ^ m) x‖ = ‖x‖ := fun m ↦ by
    have h := (norm_apply_eq_norm_iff_one_sub_adjoint_comp_self_apply_eq_zero
      (opNorm_pow_le_one hT m) x).symm
    rwa [show (T ^ m)† = (T†) ^ m from star_pow T m] at h
  have hpow2 : ∀ m : ℕ, (1 - (T ^ m) ∘L ((T†) ^ m)) x = 0 ↔ ‖((T†) ^ m) x‖ = ‖x‖ := fun m ↦ by
    have h := (norm_apply_eq_norm_iff_one_sub_adjoint_comp_self_apply_eq_zero
      (opNorm_pow_le_one hTadj m) x).symm
    have hst : (((T†) ^ m)†) = T ^ m := by
      simpa only [star_eq_adjoint, adjoint_adjoint] using star_pow (T†) m
    rwa [hst] at h
  rw [canonicalUnitarySubspace_def, Submodule.mem_iInf]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, coe_coe, hpow1, hpow2]
  refine ⟨fun hx n _ ↦ hx n, fun hx m ↦ ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm <;> [simp; exact hx m hm]

/-- **Signed-power norm characterization of `canonicalUnitarySubspace T`** for `‖T‖ ≤ 1`. -/
theorem mem_canonicalUnitarySubspace_iff_signedPow {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) (x : H) :
    x ∈ canonicalUnitarySubspace T ↔ ∀ m : ℤ, ‖signedPow T m x‖ = ‖x‖ := by
  rw [mem_canonicalUnitarySubspace_iff_norm hT]
  refine ⟨fun hx m ↦ ?_, fun hx n _ ↦ ⟨hx (n : ℤ), by simpa using hx (-(n : ℤ))⟩⟩
  cases m with
  | ofNat n => rcases n.eq_zero_or_pos with rfl | hn <;> [simp; exact (hx n hn).1]
  | negSucc n => exact (hx (n + 1) (Nat.succ_pos n)).2

/-- **Defect-kernel characterization of `canonicalUnitarySubspace T`** for `‖T‖ ≤ 1`. -/
theorem canonicalUnitarySubspace_eq_iInf_ker_defectOp {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    canonicalUnitarySubspace T =
      ⨅ m : ℤ, LinearMap.ker (defectOp (signedPow T m)).toLinearMap := by
  ext x; rw [mem_canonicalUnitarySubspace_iff_signedPow hT, Submodule.mem_iInf]
  exact forall_congr' fun m ↦
    norm_apply_eq_norm_iff_defectOp_apply_eq_zero (opNorm_signedPow_le_one hT m) x

/-- For a contraction `‖T‖ ≤ 1`, `canonicalUnitarySubspace T` is invariant under `T`. -/
theorem mapsTo_canonicalUnitarySubspace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    ∀ x ∈ canonicalUnitarySubspace T, T x ∈ canonicalUnitarySubspace T := by
  intro x hx
  have hTTx : (T†) (T x) = x := by
    have hx' := hx; rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx'
    have h1 := LinearMap.mem_ker.mp (hx' 1).1
    rw [pow_one, pow_one, coe_coe, sub_apply, one_apply_eq_self, comp_apply, sub_eq_zero] at h1
    exact h1.symm
  rw [mem_canonicalUnitarySubspace_iff_norm hT] at hx ⊢
  have hTx_norm : ‖T x‖ = ‖x‖ := by simpa only [pow_one] using (hx 1 le_rfl).1
  intro n hn; refine ⟨?_, ?_⟩
  · rw [show (T ^ n) (T x) = (T ^ (n + 1)) x by
      rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply],
      (hx (n + 1) (Nat.le_add_right_of_le hn)).1, hTx_norm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show ((T†) ^ (k + 1)) (T x) = ((T†) ^ k) x by
      rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply, hTTx], hTx_norm]
    rcases k.eq_zero_or_pos with rfl | hk <;> [simp; exact (hx k hk).2]

/-- For a contraction `‖T‖ ≤ 1`, `canonicalUnitarySubspace T` reduces `T`. -/
theorem canonicalUnitarySubspace_isReducing {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    (canonicalUnitarySubspace T).IsReducing T := by
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT
  refine ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨mapsTo_canonicalUnitarySubspace hT, fun x hx ↦ ?_⟩
  rw [← canonicalUnitarySubspace_adjoint] at hx ⊢; exact mapsTo_canonicalUnitarySubspace hTadj x hx

/-- For a contraction `‖T‖ ≤ 1`, `canonicalCnuSubspace T` reduces `T`. -/
theorem canonicalCnuSubspace_isReducing {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    (canonicalCnuSubspace T).IsReducing T := by
  rw [canonicalCnuSubspace_def, Submodule.isReducing_orthogonal_iff]
  exact canonicalUnitarySubspace_isReducing hT

/-- For a contraction `‖T‖ ≤ 1`, `canonicalCnuSubspace T` is invariant under `T`. -/
theorem mapsTo_canonicalCnuSubspace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    ∀ x ∈ canonicalCnuSubspace T, T x ∈ canonicalCnuSubspace T :=
  (canonicalCnuSubspace_isReducing hT).mem_invtSubmodule

/-- For a contraction `‖T‖ ≤ 1`, the restriction of `T` to `canonicalUnitarySubspace T` is
unitary. -/
theorem mem_unitary_restrict_canonicalUnitarySubspace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T.restrict (mapsTo_canonicalUnitarySubspace hT) ∈
      unitary (canonicalUnitarySubspace T →L[𝕜] canonicalUnitarySubspace T) :=
  mem_unitary_restrict_of_le_canonicalUnitarySubspace (canonicalUnitarySubspace_isReducing hT)
    (mapsTo_canonicalUnitarySubspace hT) le_rfl

/-- For `‖T‖ ≤ 1`, the restriction of `T` to `canonicalCnuSubspace T` is c.n.u. -/
theorem isCompletelyNonUnitary_restrict_canonicalCnuSubspace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    (T.restrict (mapsTo_canonicalCnuSubspace hT)).IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_completeSpace]; intro L _ hL hred hu
  set R := T.restrict (mapsTo_canonicalCnuSubspace hT)
  have hmapL := map_canonicalUnitarySubspace_restrict hred hL
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu, Submodule.map_top,
    Submodule.range_subtype] at hmapL
  have hR_bot : canonicalUnitarySubspace R = ⊥ := by
    have hmapR : (canonicalUnitarySubspace R).map (canonicalCnuSubspace T).subtype = ⊥ :=
      (map_canonicalUnitarySubspace_restrict (canonicalCnuSubspace_isReducing hT)
        (mapsTo_canonicalCnuSubspace hT)).trans
        (by rw [canonicalCnuSubspace_def, inf_comm, Submodule.inf_orthogonal_eq_bot])
    rw [eq_bot_iff]; intro x hx
    have hx0 : (x : H) ∈ (canonicalUnitarySubspace R).map (canonicalCnuSubspace T).subtype :=
      ⟨x, hx, rfl⟩
    rw [hmapR, Submodule.mem_bot] at hx0; exact Subtype.ext hx0
  exact le_bot_iff.mp ((inf_eq_left.mp hmapL.symm).trans_eq hR_bot)

/-- A contraction `‖T‖ ≤ 1` is c.n.u. if and only if `canonicalUnitarySubspace T = ⊥`. -/
theorem isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot {T : H →L[𝕜] H}
    (hT : ‖T‖ ≤ 1) : T.IsCompletelyNonUnitary ↔ canonicalUnitarySubspace T = ⊥ := by
  refine ⟨fun hcnu ↦ (isCompletelyNonUnitary_iff_completeSpace.mp hcnu) (canonicalUnitarySubspace T)
      (mapsTo_canonicalUnitarySubspace hT) (canonicalUnitarySubspace_isReducing hT)
      (mem_unitary_restrict_canonicalUnitarySubspace hT), fun hbot ↦ ?_⟩
  rw [isCompletelyNonUnitary_iff_completeSpace]; intro L _ hL hred hu
  have hmap := map_canonicalUnitarySubspace_restrict hred hL
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu, hbot, inf_bot_eq,
    Submodule.map_top, Submodule.range_subtype] at hmap; exact hmap

/-- **Uniqueness of the Sz.-Nagy–Foias canonical decomposition.** -/
theorem canonicalDecomposition_unique {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1)
    {M₁ M₂ : Submodule 𝕜 H} [CompleteSpace M₁] [CompleteSpace M₂]
    (hortho : M₁.IsOrtho M₂) (hsup : (M₁ ⊔ M₂).topologicalClosure = ⊤)
    (hM₁_inv : ∀ x ∈ M₁, T x ∈ M₁) (hM₂_inv : ∀ x ∈ M₂, T x ∈ M₂)
    (hM₁ : M₁.IsReducing T) (hM₂ : M₂.IsReducing T)
    (hu : T.restrict hM₁_inv ∈ unitary (M₁ →L[𝕜] M₁))
    (hcnu : (T.restrict hM₂_inv).IsCompletelyNonUnitary) :
    M₁ = canonicalUnitarySubspace T ∧ M₂ = canonicalCnuSubspace T := by
  have hM₂_orth : M₂ᗮ = M₁ := by
    have hbot : M₁ᗮ ⊓ M₂ᗮ = ⊥ := by
      rw [Submodule.inf_orthogonal, ← Submodule.orthogonal_closure, hsup,
        Submodule.top_orthogonal_eq_bot]
    refine le_antisymm (fun z hz ↦ ?_) hortho
    have hsub : z - M₁.starProjection z ∈ M₁ᗮ ⊓ M₂ᗮ := Submodule.mem_inf.mpr
      ⟨M₁.sub_starProjection_mem_orthogonal z,
        M₂ᗮ.sub_mem hz (hortho (M₁.starProjection_apply_mem z))⟩
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
    rw [hsub]; exact M₁.starProjection_apply_mem z
  have hsup_alg : M₁ ⊔ M₂ = ⊤ := by
    rw [← hM₂_orth, sup_comm]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hM₁_le : M₁ ≤ canonicalUnitarySubspace T := by
    have hmap₁ := map_canonicalUnitarySubspace_restrict hM₁ hM₁_inv
    rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu, Submodule.map_top,
      Submodule.range_subtype] at hmap₁; exact inf_eq_left.mp hmap₁.symm
  have hM₂_disj : M₂ ⊓ canonicalUnitarySubspace T = ⊥ := by
    have hbot₂ := (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
      ((opNorm_restrict_le hM₂_inv).trans hT)).mp hcnu
    have hmap₂ := map_canonicalUnitarySubspace_restrict hM₂ hM₂_inv
    rw [hbot₂, Submodule.map_bot] at hmap₂; exact hmap₂.symm
  have hM₁_eq : M₁ = canonicalUnitarySubspace T := le_antisymm hM₁_le fun x hx ↦ by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
      Submodule.mem_sup.mp (show x ∈ M₁ ⊔ M₂ from hsup_alg ▸ trivial)
    have hm₂_u : m₂ ∈ M₂ ⊓ canonicalUnitarySubspace T := Submodule.mem_inf.mpr ⟨hm₂, by
      simpa only [add_sub_cancel_left] using (canonicalUnitarySubspace T).sub_mem hx (hM₁_le hm₁)⟩
    rw [hM₂_disj, Submodule.mem_bot] at hm₂_u; simpa [hm₂_u] using hm₁
  refine ⟨hM₁_eq, ?_⟩
  rw [canonicalCnuSubspace_def, ← hM₁_eq, ← hM₂_orth, Submodule.orthogonal_orthogonal]

end CanonicalAndCnu

section PowerPartialIsometry

variable [CompleteSpace H]

private lemma opNorm_le_one_of_isPartialIsometry {u : H →L[𝕜] H} (hu : u.IsPartialIsometry) :
    ‖u‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
  rw [one_mul, ← DFunLike.congr_fun u.comp_starProjection_orthogonal_ker x, comp_apply,
    hu.norm_map (Submodule.starProjection_apply_mem _ x)]
  exact u.kerᗮ.norm_starProjection_apply_le x

/-- `T : H →L[𝕜] H` is a **power partial isometry** if `(T ^ n).IsPartialIsometry` for `n ≥ 1`. -/
def IsPowerPartialIsometry (T : H →L[𝕜] H) : Prop := ∀ n : ℕ, 1 ≤ n → (T ^ n).IsPartialIsometry

@[grind =]
theorem isPowerPartialIsometry_iff {T : H →L[𝕜] H} :
    T.IsPowerPartialIsometry ↔ ∀ n : ℕ, 1 ≤ n → (T ^ n).IsPartialIsometry := Iff.rfl

/-- `T` is a power partial isometry iff `(T ^ n).IsPartialIsometry` for all `n : ℕ`. -/
theorem isPowerPartialIsometry_iff_forall_nat {T : H →L[𝕜] H} :
    T.IsPowerPartialIsometry ↔ ∀ n : ℕ, (T ^ n).IsPartialIsometry := by
  refine ⟨fun hT n ↦ ?_, fun hT n _ ↦ hT n⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero]; exact (LinearIsometry.id : H →ₗᵢ[𝕜] H).isPartialIsometry_toContinuousLinearMap
  · exact hT n hn

/-- Every power partial isometry is a contraction (`‖T‖ ≤ 1`). -/
theorem IsPowerPartialIsometry.opNorm_le_one {T : H →L[𝕜] H} (hT : T.IsPowerPartialIsometry) :
    ‖T‖ ≤ 1 := by simpa only [pow_one] using opNorm_le_one_of_isPartialIsometry (hT 1 le_rfl)

@[simp]
theorem isPowerPartialIsometry_adjoint_iff {T : H →L[𝕜] H} :
    (T†).IsPowerPartialIsometry ↔ T.IsPowerPartialIsometry := by
  rw [isPowerPartialIsometry_iff, isPowerPartialIsometry_iff]; refine forall₂_congr fun n _ ↦ ?_
  rw [show (T†) ^ n = (T ^ n)† from (star_pow T n).symm, isPartialIsometry_adjoint_iff]

/-- Every Hilbert-space isometry is a power partial isometry. -/
theorem IsPowerPartialIsometry.of_isometry {V : H →L[𝕜] H} (hV : Isometry V) :
    V.IsPowerPartialIsometry := by
  rw [isPowerPartialIsometry_iff_forall_nat]; intro n
  rw [isPartialIsometry_iff, (isometry_iff_adjoint_comp_self (V ^ n)).mp (isometry_pow hV n),
    comp_one_eq]

/-- Every orthogonal projection (`IsStarProjection P`) is a power partial isometry. -/
theorem _root_.IsStarProjection.isPowerPartialIsometry {P : H →L[𝕜] H}
    (hP : IsStarProjection P) : P.IsPowerPartialIsometry := by
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hP.isIdempotentElem.pow_succ_eq k, isPartialIsometry_iff, hP.isSelfAdjoint.adjoint_eq]
  change P * (P * P) = P; rw [hP.isIdempotentElem.eq, hP.isIdempotentElem.eq]

/-- For a power partial isometry `T`, `range (T ^ n)` is closed for every `n : ℕ`. -/
theorem IsPowerPartialIsometry.isClosed_range_pow {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    IsClosed (LinearMap.range (T ^ n).toLinearMap : Set H) :=
  (isPowerPartialIsometry_iff_forall_nat.mp hT n).isClosed_range

/-- For a power partial isometry `T`, `range (T† ^ n)` is closed for every `n : ℕ`. -/
theorem IsPowerPartialIsometry.isClosed_range_adjoint_pow {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    IsClosed (LinearMap.range ((T†) ^ n).toLinearMap : Set H) :=
  (isPowerPartialIsometry_adjoint_iff.mpr hT).isClosed_range_pow n

/-- For a power partial isometry `T`, `range (T ^ n)` admits an orthogonal projection. -/
theorem IsPowerPartialIsometry.hasOrthogonalProjection_range_pow {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    (LinearMap.range (T ^ n).toLinearMap).HasOrthogonalProjection :=
  let _ := (hT.isClosed_range_pow n).completeSpace_coe; inferInstance

/-- For a power partial isometry `T`, `range (T† ^ n)` admits an orthogonal projection. -/
theorem IsPowerPartialIsometry.hasOrthogonalProjection_range_adjoint_pow {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    (LinearMap.range ((T†) ^ n).toLinearMap).HasOrthogonalProjection :=
  (isPowerPartialIsometry_adjoint_iff.mpr hT).hasOrthogonalProjection_range_pow n

/-- Final-projection identity `(T ^ n)(T† ^ n) = P_{range (T ^ n)}` for a power partial isometry
(stated via `(range (T ^ n)).topologicalClosure = range (T ^ n)` with zero extra typeclass
binders). -/
theorem IsPowerPartialIsometry.pow_comp_adjoint_pow_eq_closure_starProjection
    {T : H →L[𝕜] H} (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    (T ^ n) ∘L ((T†) ^ n) =
      (LinearMap.range (T ^ n).toLinearMap).topologicalClosure.starProjection := by
  rw [show (T†) ^ n = (T ^ n)† from (star_pow T n).symm]
  exact (isPowerPartialIsometry_iff_forall_nat.mp hT n).comp_adjoint_eq_starProjection

/-- Initial-projection identity `(T† ^ n)(T ^ n) = P_{range (T† ^ n)}` for a power partial
isometry (with zero extra typeclass binders). -/
theorem IsPowerPartialIsometry.adjoint_pow_comp_pow_eq_closure_starProjection
    {T : H →L[𝕜] H} (hT : T.IsPowerPartialIsometry) (n : ℕ) :
    ((T†) ^ n) ∘L (T ^ n) =
      (LinearMap.range ((T†) ^ n).toLinearMap).topologicalClosure.starProjection := by
  simpa only [adjoint_adjoint] using
    (isPowerPartialIsometry_adjoint_iff.mpr
      hT).pow_comp_adjoint_pow_eq_closure_starProjection n

/-- Final-projection identity `(T ^ n)(T† ^ n) = P_{range (T ^ n)}` for a power partial isometry. -/
theorem IsPowerPartialIsometry.pow_comp_adjoint_pow_eq_starProjection {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ)
    [(LinearMap.range (T ^ n).toLinearMap).HasOrthogonalProjection] :
    (T ^ n) ∘L ((T†) ^ n) = (LinearMap.range (T ^ n).toLinearMap).starProjection := by
  rw [hT.pow_comp_adjoint_pow_eq_closure_starProjection n]
  exact starProjection_congr (hT.isClosed_range_pow n).submodule_topologicalClosure_eq

/-- Initial-projection identity `(T† ^ n)(T ^ n) = P_{range (T† ^ n)}` for a power partial
isometry. -/
theorem IsPowerPartialIsometry.adjoint_pow_comp_pow_eq_starProjection {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) (n : ℕ)
    [(LinearMap.range ((T†) ^ n).toLinearMap).HasOrthogonalProjection] :
    ((T†) ^ n) ∘L (T ^ n) = (LinearMap.range ((T†) ^ n).toLinearMap).starProjection := by
  simpa only [adjoint_adjoint] using
    (isPowerPartialIsometry_adjoint_iff.mpr hT).pow_comp_adjoint_pow_eq_starProjection n

/-- **Canonical unitary subspace of a power partial isometry.** -/
theorem IsPowerPartialIsometry.canonicalUnitarySubspace_eq {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) : canonicalUnitarySubspace T =
      ⨅ n : ℕ, LinearMap.range ((T†) ^ n).toLinearMap ⊓ LinearMap.range (T ^ n).toLinearMap := by
  have hker_proj : ∀ (K : Submodule 𝕜 H) [K.HasOrthogonalProjection],
      LinearMap.ker (1 - K.starProjection).toLinearMap = K := fun K _ ↦ by
    ext x; rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff]
  rw [canonicalUnitarySubspace_def]; refine iInf_congr fun n ↦ ?_
  let _ := hT.hasOrthogonalProjection_range_pow n
  let _ := hT.hasOrthogonalProjection_range_adjoint_pow n
  rw [hT.adjoint_pow_comp_pow_eq_starProjection n, hT.pow_comp_adjoint_pow_eq_starProjection n,
    hker_proj, hker_proj]

/-- **Canonical c.n.u. subspace of a power partial isometry** (stated with zero extra typeclass
binders via orthogonal projection kernels on the closed ranges). -/
theorem IsPowerPartialIsometry.canonicalCnuSubspace_eq_ker_starProjection {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry) :
    canonicalCnuSubspace T = (⨆ n : ℕ,
      LinearMap.ker
        (LinearMap.range ((T†) ^ n).toLinearMap).topologicalClosure.starProjection.toLinearMap ⊔
      LinearMap.ker
        (LinearMap.range (T ^ n).toLinearMap).topologicalClosure.starProjection.toLinearMap
      ).topologicalClosure := by
  have hran_proj : ∀ (K : Submodule 𝕜 H) [K.HasOrthogonalProjection],
      LinearMap.range (1 - K.starProjection).toLinearMap =
        LinearMap.ker K.starProjection.toLinearMap := fun K _ ↦ by
    rw [(Submodule.starProjection_orthogonal' K).symm, Submodule.range_starProjection,
      Submodule.ker_starProjection]
  rw [canonicalCnuSubspace_eq_topologicalClosure_iSup]; congr 1; refine iSup_congr fun n ↦ ?_
  rw [hT.adjoint_pow_comp_pow_eq_closure_starProjection n,
    hT.pow_comp_adjoint_pow_eq_closure_starProjection n, hran_proj, hran_proj]

/-- **Canonical c.n.u. subspace of a power partial isometry.** -/
theorem IsPowerPartialIsometry.canonicalCnuSubspace_eq {T : H →L[𝕜] H}
    (hT : T.IsPowerPartialIsometry)
    [∀ n : ℕ, (LinearMap.range ((T†) ^ n).toLinearMap).HasOrthogonalProjection]
    [∀ n : ℕ, (LinearMap.range (T ^ n).toLinearMap).HasOrthogonalProjection] :
    canonicalCnuSubspace T = (⨆ n : ℕ,
      LinearMap.ker (LinearMap.range ((T†) ^ n).toLinearMap).starProjection.toLinearMap ⊔
        LinearMap.ker (LinearMap.range (T ^ n).toLinearMap).starProjection.toLinearMap
      ).topologicalClosure := by
  rw [hT.canonicalCnuSubspace_eq_ker_starProjection]; congr 1; refine iSup_congr fun n ↦ ?_
  have h1 : (LinearMap.range ((T†) ^ n).toLinearMap).topologicalClosure.starProjection =
      (LinearMap.range ((T†) ^ n).toLinearMap).starProjection :=
    starProjection_congr (hT.isClosed_range_adjoint_pow n).submodule_topologicalClosure_eq
  have h2 : (LinearMap.range (T ^ n).toLinearMap).topologicalClosure.starProjection =
      (LinearMap.range (T ^ n).toLinearMap).starProjection :=
    starProjection_congr (hT.isClosed_range_pow n).submodule_topologicalClosure_eq
  rw [h1, h2]

end PowerPartialIsometry

section WoldDecomposition

variable [CompleteSpace H]

private lemma adjoint_pow_comp_pow_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) (n : ℕ) :
    ((V†) ^ n) ∘L (V ^ n) = 1 := by
  rw [show (V†) ^ n = (V ^ n)† from (star_pow V n).symm]
  exact (isometry_iff_adjoint_comp_self (V ^ n)).mp (isometry_pow hV n)

private lemma adjoint_pow_apply_pow_eq_zero_of_lt {V : H →L[𝕜] H} (hV : Isometry V)
    {w : H} (hw : w ∈ LinearMap.ker (V†).toLinearMap) {k n : ℕ} (hlt : k < n) :
    ((V†) ^ n) ((V ^ k) w) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : ((V†) ^ k) ((V ^ k) w) = w := congr($(adjoint_pow_comp_pow_of_isometry hV k) w)
  have h0 : (V†) w = 0 := LinearMap.mem_ker.mp hw
  have hsplit : ((V†) ^ (k + d + 1)) ((V ^ k) w) = ((V†) ^ d) ((V†) (((V†) ^ k) ((V ^ k) w))) := by
    rw [show k + d + 1 = d + (1 + k) by omega, pow_add, pow_add, pow_one,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_apply, comp_apply]
  rw [hsplit, h1, h0, map_zero]

/-- **Uniqueness of the wandering subspace:** any closed generating wandering subspace equals
`ker V†`. -/
theorem IsWoldShift.wandering_eq_ker_adjoint {V : H →L[𝕜] H} {W : Submodule 𝕜 H}
    (hW_closed : IsClosed (W : Set H))
    (hortho : OrthogonalFamily 𝕜 (fun n : ℕ ↦ ↥(W.map (V ^ n).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _))
    (hspan : (⨆ n : ℕ, W.map (V ^ n).toLinearMap).topologicalClosure = ⊤) :
    W = LinearMap.ker (V†).toLinearMap := by
  let _ : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_le : W ≤ LinearMap.ker (V†).toLinearMap := by
    rw [← V.orthogonal_range]; rintro w hw _ ⟨x, rfl⟩
    have hx_mem : x ∈ (⨆ n : ℕ, W.map (V ^ n).toLinearMap).topologicalClosure := hspan ▸ trivial
    have hsub : (⨆ n : ℕ, W.map (V ^ n).toLinearMap : Submodule 𝕜 H) ≤
        LinearMap.ker ((innerSL 𝕜 w).comp V).toLinearMap := iSup_le fun n ↦ by
      rintro _ ⟨u, hu, rfl⟩; simp only [LinearMap.mem_ker, coe_coe, comp_apply, innerSL_apply_apply]
      have h1 : V ((V ^ n) u) ∈ W.map (V ^ (n + 1)).toLinearMap :=
        ⟨u, hu, by rw [pow_succ', ContinuousLinearMap.mul_def]; rfl⟩
      rw [inner_eq_zero_symm]
      exact hortho (Nat.succ_ne_zero n) ⟨V ((V ^ n) u), h1⟩ ⟨w, ⟨w, hw, by simp⟩⟩
    simpa only [LinearMap.mem_ker, coe_coe, comp_apply, innerSL_apply_apply,
      inner_eq_zero_symm] using (Submodule.topologicalClosure_minimal _ hsub
      (((innerSL 𝕜 w).comp V).isClosed_ker)) hx_mem
  refine le_antisymm hW_le fun z hz ↦ ?_
  set z' : H := z - W.starProjection z
  have hz'_ker : z' ∈ V.rangeᗮ := by
    rw [V.orthogonal_range]; exact (V†).ker.sub_mem hz (hW_le (W.starProjection_apply_mem z))
  have hz'_orth_all : z' ∈ (⨆ n : ℕ, W.map (V ^ n).toLinearMap)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro n; rcases n with _ | k
    · rw [pow_zero]; have hid : (1 : H →L[𝕜] H).toLinearMap = LinearMap.id := rfl
      rw [hid, Submodule.map_id]; exact W.sub_starProjection_mem_orthogonal z
    · rintro _ ⟨u, _, rfl⟩
      exact hz'_ker _ ⟨(V ^ k) u, by rw [pow_succ', ContinuousLinearMap.mul_def]; rfl⟩
  rw [← Submodule.orthogonal_closure, hspan, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hz'_orth_all
  rw [sub_eq_zero.mp hz'_orth_all]; exact W.starProjection_apply_mem z

/-- **Telescoping defect identity:**
`1 - (V ^ n)(V† ^ n) = ∑ k ∈ Finset.range n, (V ^ k)(1 - V V†)(V† ^ k)`. -/
theorem isometry_one_sub_pow_comp_adjoint_pow_eq_sum (V : H →L[𝕜] H) (n : ℕ) :
    1 - (V ^ n) ∘L ((V†) ^ n) = ∑ k ∈ Finset.range n, (V ^ k) ∘L (1 - V ∘L V†) ∘L ((V†) ^ k) := by
  have hterm : ∀ k : ℕ, (V ^ k) ∘L (1 - V ∘L V†) ∘L ((V†) ^ k) =
      (V ^ k) ∘L ((V†) ^ k) - (V ^ (k + 1)) ∘L ((V†) ^ (k + 1)) := fun k ↦ by
    change (V ^ k) * (1 - V * V†) * ((V†) ^ k) =
      (V ^ k) * ((V†) ^ k) - (V ^ (k + 1)) * ((V†) ^ (k + 1))
    rw [mul_sub, sub_mul, mul_one, pow_succ V k, pow_succ' (V†) k]; simp only [mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ (V ^ k) ∘L ((V†) ^ k)) n, pow_zero, pow_zero, one_comp_eq]

/-- For any isometry `V`, the subspaces `V ^ n (ker V†)` (`n : ℕ`) are pairwise orthogonal. -/
theorem orthogonalFamily_map_pow_ker_adjoint {V : H →L[𝕜] H} (hV : Isometry V) :
    OrthogonalFamily 𝕜 (fun n : ℕ ↦ ↥((LinearMap.ker (V†).toLinearMap).map (V ^ n).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) := by
  have hstep : ∀ {m n : ℕ}, m < n →
      ∀ (x : ↥((LinearMap.ker (V†).toLinearMap).map (V ^ m).toLinearMap))
        (y : ↥((LinearMap.ker (V†).toLinearMap).map (V ^ n).toLinearMap)),
        ⟪(x : H), (y : H)⟫_𝕜 = 0 := by
    intro m n hlt x y; rcases x.property with ⟨u, hu, hux⟩; rcases y.property with ⟨v, _, hvy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; rw [← hux, ← hvy]
    change ⟪(V ^ m) u, (V ^ (m + k + 1)) v⟫_𝕜 = 0
    have hpow : (V ^ (m + k + 1)) v = (V ^ m) (V ((V ^ k) v)) := by
      rw [show m + k + 1 = m + (k + 1) by omega, pow_add, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_apply, comp_apply]
    have hVm := (isometry_iff_adjoint_comp_self (V ^ m)).mp (isometry_pow hV m)
    have h0 : (V†) u = 0 := LinearMap.mem_ker.mp hu
    rw [hpow, ← adjoint_inner_right (V ^ m), ← comp_apply, hVm, one_apply_eq_self,
      ← adjoint_inner_left V, h0, inner_zero_left]
  intro m n hne x y
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep hlt x y
  · rw [inner_eq_zero_symm]; exact hstep hgt y x

/-- For an isometry `V`, `range (1 - (V ^ n)(V† ^ n)) = ⨆ k ∈ Finset.range n, V ^ k (ker V†)`. -/
theorem range_one_sub_pow_comp_adjoint_pow_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) (n : ℕ) :
    LinearMap.range (1 - (V ^ n) ∘L ((V†) ^ n)).toLinearMap =
      ⨆ k ∈ Finset.range n, (LinearMap.ker (V†).toLinearMap).map (V ^ k).toLinearMap := by
  have hVV : V† ∘L V = 1 := (isometry_iff_adjoint_comp_self V).mp hV
  have h1_mem : ∀ x : H, (1 - V ∘L V†) x ∈ LinearMap.ker (V†).toLinearMap := fun x ↦ by
    rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, comp_apply, map_sub,
      show (V†) (V ((V†) x)) = (V†) x from congr($hVV ((V†) x)), sub_self]
  refine le_antisymm ?_ (iSup₂_le fun k hk ↦ ?_)
  · rintro _ ⟨x, rfl⟩; change (1 - (V ^ n) ∘L ((V†) ^ n)) x ∈ _
    rw [isometry_one_sub_pow_comp_adjoint_pow_eq_sum V n, sum_apply]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    exact (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) ↦
      (LinearMap.ker (V†).toLinearMap).map (V ^ j).toLinearMap) k hk)
      ⟨(1 - V ∘L V†) (((V†) ^ k) x), h1_mem (((V†) ^ k) x), rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hadj := adjoint_pow_apply_pow_eq_zero_of_lt hV hw (Finset.mem_range.mp hk)
    exact ⟨(V ^ k) w, by
      simp only [coe_coe, sub_apply, one_apply_eq_self, comp_apply, hadj, map_zero, sub_zero]⟩

/-- **Wold–von Neumann unitary subspace of an isometry:**
`canonicalUnitarySubspace V = ⨅ n : ℕ, range (V ^ n)`. -/
theorem canonicalUnitarySubspace_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) :
    canonicalUnitarySubspace V = ⨅ n : ℕ, LinearMap.range (V ^ n).toLinearMap := by
  rw [(IsPowerPartialIsometry.of_isometry hV).canonicalUnitarySubspace_eq]
  refine iInf_congr fun n ↦ ?_
  have hsurj : LinearMap.range ((V†) ^ n).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    fun x ↦ ⟨(V ^ n) x, congr($(adjoint_pow_comp_pow_of_isometry hV n) x)⟩
  rw [hsurj, top_inf_eq]

/-- **Wold–von Neumann c.n.u. subspace of an isometry (defect-range form).** -/
theorem canonicalCnuSubspace_of_isometry_eq_range {V : H →L[𝕜] H} (hV : Isometry V) :
    canonicalCnuSubspace V =
      (⨆ n : ℕ, LinearMap.range (1 - (V ^ n) ∘L ((V†) ^ n)).toLinearMap).topologicalClosure := by
  rw [canonicalCnuSubspace_eq_topologicalClosure_iSup]; congr 1; refine iSup_congr fun n ↦ ?_
  have h1 : 1 - ((V†) ^ n) ∘L (V ^ n) = 0 := by rw [adjoint_pow_comp_pow_of_isometry hV n, sub_self]
  rw [h1, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, bot_sup_eq]

/-- **Wold–von Neumann c.n.u. subspace of an isometry (wandering-span form).** -/
theorem canonicalCnuSubspace_of_isometry {V : H →L[𝕜] H} (hV : Isometry V) :
    canonicalCnuSubspace V =
      (⨆ n : ℕ, (LinearMap.ker (V†).toLinearMap).map (V ^ n).toLinearMap).topologicalClosure := by
  rw [canonicalCnuSubspace_of_isometry_eq_range hV]
  congr 1; simp_rw [range_one_sub_pow_comp_adjoint_pow_of_isometry hV]
  refine le_antisymm (iSup_le fun n ↦ iSup₂_le fun k _ ↦
    le_iSup (fun j ↦ (LinearMap.ker (V†).toLinearMap).map (V ^ j).toLinearMap) k) (iSup_le fun k ↦
      le_iSup_of_le (k + 1) (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k)) le_rfl))

/-- `V` is a unilateral shift if and only if `V` is a c.n.u. isometry. -/
theorem isWoldShift_iff_isometry_and_isCompletelyNonUnitary {V : H →L[𝕜] H} :
    V.IsWoldShift ↔ Isometry V ∧ V.IsCompletelyNonUnitary := by
  constructor
  · rintro ⟨hV, W, hW_closed, hortho, hspan⟩
    obtain rfl := IsWoldShift.wandering_eq_ker_adjoint hW_closed hortho hspan
    have hcnu_top : canonicalCnuSubspace V = ⊤ := (canonicalCnuSubspace_of_isometry hV).trans hspan
    rw [canonicalCnuSubspace_def, Submodule.orthogonal_eq_top_iff] at hcnu_top
    exact ⟨hV, (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
      (opNorm_le_one_of_isometry hV)).mpr hcnu_top⟩
  · rintro ⟨hV, hcnu⟩
    have hu_bot := (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
      (opNorm_le_one_of_isometry hV)).mp hcnu
    have hcnu_top : canonicalCnuSubspace V = ⊤ := by
      rw [canonicalCnuSubspace_def, Submodule.orthogonal_eq_top_iff]; exact hu_bot
    exact ⟨hV, LinearMap.ker (V†).toLinearMap, (V†).isClosed_ker,
      orthogonalFamily_map_pow_ker_adjoint hV,
      (canonicalCnuSubspace_of_isometry hV).symm.trans hcnu_top⟩

/-- `V` is a unilateral shift if and only if `V` is an isometry and `⨅ n, range (V ^ n) = ⊥`. -/
theorem isWoldShift_iff_isometry_and_iInf_range_eq_bot {V : H →L[𝕜] H} :
    V.IsWoldShift ↔ Isometry V ∧ ⨅ n : ℕ, LinearMap.range (V ^ n).toLinearMap = ⊥ := by
  rw [isWoldShift_iff_isometry_and_isCompletelyNonUnitary]; refine and_congr_right fun hV ↦ ?_
  rw [isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot (opNorm_le_one_of_isometry hV),
    canonicalUnitarySubspace_of_isometry hV]

/-- `V` is a unilateral shift if and only if `V` is a pure isometry (`(V† ^ n) x → 0`). -/
theorem isWoldShift_iff_isometry_and_tendsto_adjoint_pow {V : H →L[𝕜] H} :
    V.IsWoldShift ↔ Isometry V ∧ ∀ x, Tendsto (fun n ↦ ((V†) ^ n) x) atTop (𝓝 0) := by
  rw [isWoldShift_iff_isometry_and_isCompletelyNonUnitary]
  refine and_congr_right fun hV ↦ ⟨fun hcnu x ↦ ?_, IsCompletelyNonUnitary.of_tendsto_adjoint_pow⟩
  have hnorm_adj : ∀ n : ℕ, ‖(V†) ^ n‖ ≤ 1 := fun n ↦ opNorm_pow_le_one
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using opNorm_le_one_of_isometry hV) n
  let S : Submodule 𝕜 H := ⨆ k : ℕ, (LinearMap.ker (V†).toLinearMap).map (V ^ k).toLinearMap
  have hS_dense : S.topologicalClosure = ⊤ := by
    rw [← canonicalCnuSubspace_of_isometry hV, canonicalCnuSubspace_def,
      Submodule.orthogonal_eq_top_iff]
    exact (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
      (opNorm_le_one_of_isometry hV)).mp hcnu
  let P : Submodule 𝕜 H :=
    { carrier := {y : H | Tendsto (fun n ↦ ((V†) ^ n) y) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change Tendsto _ _ _ at ha hb ⊢; simpa only [map_add, add_zero] using ha.add hb
      smul_mem' := fun c {a} ha ↦ by
        change Tendsto _ _ _ at ha ⊢; simpa only [map_smul, smul_zero] using ha.const_smul c }
  have hS_lim : S ≤ P := iSup_le fun k ↦ by
    rintro _ ⟨w, hw, rfl⟩; change Tendsto (fun n : ℕ ↦ ((V†) ^ n) ((V ^ k) w)) atTop (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    exact (adjoint_pow_apply_pow_eq_zero_of_lt hV hw hn).symm
  rw [Metric.tendsto_atTop]; intro ε hε
  have hx_cl : x ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hS_dense]; trivial
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (by positivity)
  rw [dist_eq_norm] at hxy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hS_lim hyS) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  have hny : ‖((V†) ^ n) y‖ < ε / 2 := by simpa only [dist_zero_right] using hN n hn
  calc ‖((V†) ^ n) x‖ = ‖((V†) ^ n) (x - y) + ((V†) ^ n) y‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖((V†) ^ n) (x - y)‖ + ‖((V†) ^ n) y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖((V†) ^ n) y‖ := by
        gcongr; simpa only [one_mul] using ((V†) ^ n).le_of_opNorm_le (hnorm_adj n) (x - y)
    _ < ε / 2 + ε / 2 := add_lt_add hxy hny
    _ = ε := add_halves ε

/-- Unitary conjugation preserves `IsWoldShift`. -/
theorem IsWoldShift.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {V : H →L[𝕜] H} (hV : V.IsWoldShift) :
    (e.conjStarAlgEquiv V).IsWoldShift := by
  obtain ⟨hiso, hcnu⟩ := isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp hV
  exact isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr
    ⟨e.isometry.comp (hiso.comp e.symm.isometry), hcnu.conj e⟩

/-- Restriction of a unilateral shift `V` to a closed `V`-reducing subspace is a unilateral shift.
-/
theorem IsWoldShift.restrict {V : H →L[𝕜] H} (hV : V.IsWoldShift)
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM_inv : ∀ x ∈ M, V x ∈ M) (hM : M.IsReducing V) :
    (V.restrict hM_inv).IsWoldShift := by
  obtain ⟨hiso, hcnu⟩ := isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp hV
  refine isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr ⟨?_, hcnu.restrict hM_inv hM⟩
  exact AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [← Submodule.norm_coe, coe_restrict_apply, hiso.norm_map_of_map_zero (map_zero V),
      Submodule.norm_coe]

/-- **Wold–von Neumann c.n.u. part:** `V` restricted to `canonicalCnuSubspace V` is a unilateral
shift for every isometry `V`. -/
theorem isWoldShift_restrict_canonicalCnuSubspace_of_isometry {V : H →L[𝕜] H}
    (hV : Isometry V)
    (hV_norm : ‖V‖ ≤ 1 := (IsPowerPartialIsometry.of_isometry hV).opNorm_le_one) :
    (V.restrict (mapsTo_canonicalCnuSubspace hV_norm)).IsWoldShift := by
  refine isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr ⟨?_,
    isCompletelyNonUnitary_restrict_canonicalCnuSubspace hV_norm⟩
  exact AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [← Submodule.norm_coe, coe_restrict_apply, hV.norm_map_of_map_zero (map_zero V),
      Submodule.norm_coe]

/-- For any Hilbert space `E`, `InnerProductSpace.lpRightShift 𝕜 E` is a unilateral shift. -/
theorem isWoldShift_lpRightShift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    (InnerProductSpace.lpRightShift 𝕜 E).IsWoldShift := by
  rw [isWoldShift_iff_isometry_and_iInf_range_eq_bot]
  refine ⟨AddMonoidHomClass.isometry_of_norm _ InnerProductSpace.norm_lpRightShift_apply, ?_⟩
  rw [eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]; refine lp.ext (funext fun k ↦ ?_)
  rcases (Submodule.mem_iInf _).mp hc (k + 1) with ⟨d, rfl⟩
  exact InnerProductSpace.lpRightShift_pow_apply_of_lt d (Nat.lt_succ_self k)

/-- `V` is a unilateral shift iff `V` is unitarily equivalent to `lpRightShift 𝕜 ↥(ker V†)`. -/
theorem isWoldShift_iff_exists_unitary_lpRightShift {V : H →L[𝕜] H} :
    V.IsWoldShift ↔
      ∃ U : lp (fun _ : ℕ ↦ ↥(LinearMap.ker (V†).toLinearMap)) 2 ≃ₗᵢ[𝕜] H,
        (U : lp (fun _ : ℕ ↦ ↥(LinearMap.ker (V†).toLinearMap)) 2 →L[𝕜] H) ∘L
          InnerProductSpace.lpRightShift 𝕜 ↥(LinearMap.ker (V†).toLinearMap) =
          V ∘L (U : lp (fun _ : ℕ ↦ ↥(LinearMap.ker (V†).toLinearMap)) 2 →L[𝕜] H) := by
  let W : Submodule 𝕜 H := LinearMap.ker (V†).toLinearMap
  let _ : CompleteSpace W := (V†).isClosed_ker.completeSpace_coe
  constructor
  · intro hshift
    have hV : Isometry V := hshift.isometry
    let Φ : ℕ → W →ₗᵢ[𝕜] H := fun n ↦
      { toLinearMap := (V ^ n).toLinearMap.comp W.subtype
        norm_map' := fun w ↦ by
          change ‖(V ^ n) (w : H)‖ = ‖w‖
          rw [(isometry_pow hV n).norm_map_of_map_zero (map_zero _), Submodule.norm_coe] }
    have hΦ_ortho : OrthogonalFamily 𝕜 (fun _ : ℕ ↦ W) Φ := fun m n hne u v ↦
      orthogonalFamily_map_pow_ker_adjoint hV hne
        ⟨(V ^ m) u, ⟨u, u.property, rfl⟩⟩ ⟨(V ^ n) v, ⟨v, v.property, rfl⟩⟩
    have hcnu := (isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp hshift).2
    have hspan : (⨆ n : ℕ, LinearMap.range (Φ n).toLinearMap).topologicalClosure = ⊤ := by
      have hran : ∀ n : ℕ, LinearMap.range (Φ n).toLinearMap = W.map (V ^ n).toLinearMap :=
        fun n ↦ by ext x; simp [Φ]
      simp_rw [hran]; rw [← canonicalCnuSubspace_of_isometry hV, canonicalCnuSubspace_def,
        Submodule.orthogonal_eq_top_iff]
      exact (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
        (opNorm_le_one_of_isometry hV)).mp hcnu
    let U : lp (fun _ : ℕ ↦ W) 2 ≃ₗᵢ[𝕜] H := LinearIsometryEquiv.ofSurjective
      hΦ_ortho.linearIsometry
      (LinearMap.range_eq_top.mp (hΦ_ortho.range_linearIsometry.trans hspan))
    refine ⟨U, ContinuousLinearMap.ext fun f ↦ ?_⟩
    set L₁ := (U : lp (fun _ : ℕ ↦ W) 2 →L[𝕜] H) ∘L InnerProductSpace.lpRightShift 𝕜 W
    set L₂ := V ∘L (U : lp (fun _ : ℕ ↦ W) 2 →L[𝕜] H)
    have hf : HasSum (fun n : ℕ ↦ lp.single 2 n (f n)) f :=
      lp.hasSum_single ENNReal.ofNat_ne_top f
    have hsingle : ∀ n : ℕ, L₁ (lp.single 2 n (f n)) = L₂ (lp.single 2 n (f n)) := fun n ↦ by
      have hU_single : ∀ (k : ℕ) (w : W), U (lp.single 2 k w) = (V ^ k) (w : H) := fun k w ↦ by
        change hΦ_ortho.linearIsometry (lp.single 2 k w) = (V ^ k) (w : H)
        rw [OrthogonalFamily.linearIsometry_apply_single]; rfl
      simp only [L₁, L₂, comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.lpRightShift_single,
        hU_single]
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    exact (hf.mapL L₁).unique ((hf.mapL L₂).congr_fun hsingle)
  · rintro ⟨U, hU⟩
    have hV_eq : V = U.conjStarAlgEquiv (InnerProductSpace.lpRightShift 𝕜 W) := by
      ext x; rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      simpa only [comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply] using (congr($hU (U.symm x))).symm
    rw [hV_eq]; exact isWoldShift_lpRightShift.conj U

end WoldDecomposition

section NonVacuityWitnesses

private lemma adjoint_smulRight_innerSL [CompleteSpace H] (u v : H) :
    ((innerSL 𝕜 u).smulRight v)† = (innerSL 𝕜 v).smulRight u := by
  symm; rw [eq_adjoint_iff]; intro x y
  simp only [smulRight_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right]
  rw [inner_conj_symm x v, mul_comm]

/-- Infinite-dimensional witness: `InnerProductSpace.lpRightShift 𝕜 𝕜` on `ℓ²(ℕ, 𝕜)` is a
unilateral shift, a power partial isometry, and c.n.u., and is not unitary. -/
theorem lpRightShift_unilateralShift_not_mem_unitary_witness :
    (InnerProductSpace.lpRightShift 𝕜 𝕜).IsWoldShift ∧
      (InnerProductSpace.lpRightShift 𝕜 𝕜).IsPowerPartialIsometry ∧
      (InnerProductSpace.lpRightShift 𝕜 𝕜).IsCompletelyNonUnitary ∧
      InnerProductSpace.lpRightShift 𝕜 𝕜 ∉
        unitary (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have hshift : (InnerProductSpace.lpRightShift 𝕜 𝕜).IsWoldShift :=
    isWoldShift_lpRightShift
  obtain ⟨hiso, hcnu⟩ := isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp hshift
  let c₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜)
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) := ⟨c₀, 0, fun h ↦ by
    have h0 : (c₀ : ℕ → 𝕜) 0 = (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 0 := congrArg (fun c ↦ c 0) h
    simp [c₀] at h0⟩
  exact ⟨hshift, IsPowerPartialIsometry.of_isometry hiso, hcnu,
    fun hu ↦ not_isCompletelyNonUnitary_of_mem_unitary hu hcnu⟩

/-- Nilpotent rank-1 shift on `EuclideanSpace 𝕜 (Fin 2)`: power partial isometry, not isometry. -/
theorem exists_isPowerPartialIsometry_not_isometry_witness :
    ∃ T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      T.IsPowerPartialIsometry ∧ T ^ 2 = 0 ∧ ¬ Isometry T := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := (innerSL 𝕜 e₀).smulRight e₁
  have he00 : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [e₀]
  have he11 : ⟪e₁, e₁⟫_𝕜 = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_𝕜 = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hT_pi : T.IsPartialIsometry := by
    rw [isPartialIsometry_iff]; refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [comp_apply, T, adjoint_smulRight_innerSL, smulRight_apply, innerSL_apply_apply,
      inner_smul_right, he11, mul_one, he00]
  have hT_sq : T ^ 2 = 0 := ContinuousLinearMap.ext fun x ↦ by
    change T (T x) = 0; simp [T, he01]
  refine ⟨T, fun n hn ↦ ?_, hT_sq, fun hiso ↦ ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · simpa only [pow_one] using hT_pi
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
      have h0 : T ^ (k + 2) = 0 := by rw [pow_add, hT_sq, mul_zero]
      rw [h0, isPartialIsometry_iff]; simp
  · have hnorm : ‖T e₁‖ = ‖e₁‖ := hiso.norm_map_of_map_zero (map_zero T) e₁
    have hTe1 : T e₁ = 0 := by simp [T, he01]
    have hne1 : ‖e₁‖ = 1 := by simp [e₁]
    rw [hTe1, norm_zero, hne1] at hnorm; norm_num at hnorm

/-- Partial isometry on `EuclideanSpace 𝕜 (Fin 2)` whose square is not a partial isometry. -/
theorem exists_isPartialIsometry_not_isPowerPartialIsometry_witness :
    ∃ T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      T.IsPartialIsometry ∧ ¬ T.IsPowerPartialIsometry := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  let u : EuclideanSpace 𝕜 (Fin 2) := (3 / 5 : 𝕜) • e₀ + (4 / 5 : 𝕜) • e₁
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := (innerSL 𝕜 e₀).smulRight u
  have he00 : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [e₀]
  have he11 : ⟪e₁, e₁⟫_𝕜 = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_𝕜 = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he10 : ⟪e₁, e₀⟫_𝕜 = 0 := by rw [← inner_conj_symm, he01, map_zero]
  have hu0 : ⟪e₀, u⟫_𝕜 = 3 / 5 := by
    simp only [u, inner_add_right, inner_smul_right, he00, he01]; ring
  have huu : ⟪u, u⟫_𝕜 = 1 := by
    simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he00, he11, he01, he10, map_div₀, map_ofNat]; norm_num
  have hT_pi : T.IsPartialIsometry := by
    rw [isPartialIsometry_iff]; refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [comp_apply, T, adjoint_smulRight_innerSL, smulRight_apply, innerSL_apply_apply,
      inner_smul_right, huu, mul_one, he00]
  refine ⟨T, hT_pi, fun hppi ↦ ?_⟩
  have hT2_eq : T ^ 2 = (3 / 5 : 𝕜) • T := ContinuousLinearMap.ext fun x ↦ by
    change T (T x) = (3 / 5 : 𝕜) • T x
    simp only [T, smulRight_apply, innerSL_apply_apply, map_smul, hu0, smul_smul]; rw [mul_comm]
  have hT2_pi : (T ^ 2).IsPartialIsometry := hppi 2 (by omega)
  have hstar_c : (starRingEnd 𝕜) (3 / 5 : 𝕜) = 3 / 5 := by simp only [map_div₀, map_ofNat]
  have hadj_c : ((3 / 5 : 𝕜) • T)† = (3 / 5 : 𝕜) • T† := by rw [map_smulₛₗ, hstar_c]
  rw [isPartialIsometry_iff, hT2_eq, hadj_c] at hT2_pi
  have heval := congr($hT2_pi e₀)
  have hTe0 : T e₀ = u := by simp only [T, smulRight_apply, innerSL_apply_apply, he00, one_smul]
  have hTadju : (T†) u = e₀ := by
    simp only [T, adjoint_smulRight_innerSL, smulRight_apply, innerSL_apply_apply, huu, one_smul]
  simp only [comp_apply, smul_apply, map_smul, hTe0, hTadju, smul_smul] at heval
  have hinner := congrArg (fun v ↦ ⟪v, u⟫_𝕜) heval
  simp only [inner_smul_left, huu, mul_one, map_mul, hstar_c] at hinner; norm_num at hinner

end NonVacuityWitnesses

end ContinuousLinearMap
