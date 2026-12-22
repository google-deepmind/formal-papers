module

public import PaperLib.Analysis.GeneralizedFrame.Operators

/-!
# Exact Generalized Frames, Inverse Loewner Bounds, Dual Pairs, and Cascade Duals

Generalized frame (g-frame) operator extensions over `𝕜` (`[RCLike 𝕜]`): exact g-frames,
Loewner operator characterizations and inverse frame bounds, dual frame and dual g-frame pairs,
the Cascade Dual Frame Theorem, tight-fiber canonical dual identification, `EuclideanSpace ℂ
(Fin 2)` witnesses, and a sharpness counterexample on `ℂ` with `ι = ℕ`.

## Main declarations

- Exact g-frames: `IsExactGFrame`, `isExactGFrame_def`, `isExactGFrame_iff`,
  `IsExactGFrame.isGFrame`, `IsExactGFrame.not_isGFrame_erase`, `IsExactGFrame.ne_zero`,
  `isExactGFrame_comp_equiv_iff`, `IsGFrame.isExactGFrame_of_unique`,
  `IsGRieszBasis.isExactGFrame`, `IsGOrthonormalBasis.isExactGFrame`,
  `isExactGFrame_scalarGFamily_basisFun_finTwo`, `not_isExactGFrame_const_id_finTwo`,
  `exists_exact_and_redundant_tight_gframe_finTwo`.
- Loewner bounds & inverse: `isGFrameWithBounds_iff_gFrameCLM`,
  `isGFrameWithBounds_of_hasSum_gFrameCLM`, `smul_id_le_gFrameCLM_iff`,
  `gFrameCLM_le_smul_id_iff`, `isGFrameWithBounds_iff_smul_id_le_gFrameCLM`,
  `gFrameCLM_canonicalDualGFrame`, `re_inner_ringInverse_gFrameCLM_self`,
  `IsGFrameWithBounds.inv_smul_id_le_ringInverse_gFrameCLM`,
  `IsGFrameWithBounds.ringInverse_gFrameCLM_le_inv_smul_id`.
- Dual pairs: `IsDualFramePair`, `isDualFramePair_def`, `isDualFramePair_iff`,
  `IsDualFramePair.symm`, `IsHilbertFrame.isDualFramePair_dualFamily`,
  `IsDualFramePair.lower_frame_bound_of_isBesselFamily`, `IsDualGFramePair`,
  `isDualGFramePair_def`, `isDualGFramePair_iff`, `isDualGFramePair_iff_forall_hasSum`,
  `IsDualGFramePair.symm`, `IsGFrame.isDualGFramePair_canonicalDualGFrame`,
  `isDualGFramePair_scalarGFamily_iff`, `isDualGFramePair_comp_equiv_iff`.
- Cascade duals: `IsGBesselWithBound.cascade_isBesselFamily`,
  `IsGFrameWithBounds.cascade_isHilbertFrame`, `IsDualGFramePair.cascade_isDualFramePair`,
  `IsDualGFramePair.cascade_isDualFramePair_of_isHilbertFrame`, `IsTightFrame.frameCLM_eq_smul_id`,
  `IsTightFrame.dualFamily_eq_inv_smul`, `gFrameCLM_cascade_eq_smul_of_isTight`,
  `canonicalDual_cascade_eq_of_isTight`,
  `IsGFrameWithBounds.isDualFramePair_canonicalDual_cascade_of_isTight`.
- Witnesses & counterexample: `exists_cascade_dualFramePair_witness_euclideanFinTwo`,
  `exists_cascade_unbounded_dual_not_isBessel_complex_nat`.

## References

* Sayyed Mehrab Ramezani, *Soft g-frames in soft Hilbert spaces*, arXiv:2307.14390 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Exact generalized frames -/

section ExactGFrame

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i}

/-- `Λ` is an exact g-frame if it is a g-frame and deleting any index `j` breaks g-frameness. -/
def IsExactGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  IsGFrame Λ ∧ ∀ j : ι, ¬ IsGFrame (fun i : {i : ι // i ≠ j} ↦ Λ i.val)

/-- Definitional equation for `InnerProductSpace.IsExactGFrame`. -/
theorem isExactGFrame_def (Λ : ∀ i : ι, H →L[𝕜] K i) : IsExactGFrame Λ =
    (IsGFrame Λ ∧ ∀ j : ι, ¬ IsGFrame (fun i : {i : ι // i ≠ j} ↦ Λ i.val)) := by rfl

/-- Characterization of `InnerProductSpace.IsExactGFrame`. -/
@[simp, grind =] theorem isExactGFrame_iff : IsExactGFrame Λ ↔
    IsGFrame Λ ∧ ∀ j : ι, ¬ IsGFrame (fun i : {i : ι // i ≠ j} ↦ Λ i.val) := by rfl

/-- Every exact g-frame is a g-frame. -/
theorem IsExactGFrame.isGFrame (hΛ : IsExactGFrame Λ) : IsGFrame Λ := hΛ.1

/-- Deleting any single index from an exact g-frame leaves a non-g-frame. -/
theorem IsExactGFrame.not_isGFrame_erase (hΛ : IsExactGFrame Λ) (j : ι) :
    ¬ IsGFrame (fun i : {i : ι // i ≠ j} ↦ Λ i.val) := hΛ.2 j

/-- Every constituent operator `Λ j` of an exact g-frame is nonzero. -/
theorem IsExactGFrame.ne_zero (hΛ : IsExactGFrame Λ) (j : ι) : Λ j ≠ 0 := by
  intro hj0; obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hΛ.isGFrame
  refine hΛ.not_isGFrame_erase j (isGFrame_iff.mpr ⟨A, B, isGFrameWithBounds_iff.mpr
    ⟨hAB.lower_pos, hAB.le, fun f ↦ ?_⟩⟩)
  have hsub : HasSum (fun i : {i : ι // i ≠ j} ↦ ‖Λ i.val f‖ ^ 2) (∑' i : ι, ‖Λ i f‖ ^ 2) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {i : ι | i ≠ j}) ?_).mpr
      (hAB.summable f).hasSum
    intro i hi; by_contra hij; have heq : i = j := not_ne_iff.mp hij; simp [heq, hj0] at hi
  exact ⟨hsub.summable, hsub.tsum_eq.symm ▸ hAB.lower_le f, hsub.tsum_eq.symm ▸ hAB.le_upper f⟩

private def equivSubtypeNe {α β : Type*} (σ : α ≃ β) (a : α) :
    {x : α // x ≠ a} ≃ {y : β // y ≠ σ a} where
  toFun x := ⟨σ x.val, fun h ↦ x.property (σ.injective h)⟩
  invFun y := ⟨σ.symm y.val, fun h ↦ y.property (σ.symm_apply_eq.mp h)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.val)

/-- Invariance of `IsExactGFrame` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isExactGFrame_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) :
    IsExactGFrame (fun j ↦ Λ (σ j)) ↔ IsExactGFrame Λ := by
  rw [isExactGFrame_iff, isExactGFrame_iff, isGFrame_comp_equiv_iff σ]
  refine and_congr_right fun _ ↦ ⟨fun h j hG ↦ ?_, fun h j' hG ↦ ?_⟩
  · refine h (σ.symm j) ((isGFrame_comp_equiv_iff (Λ := fun y : {y : ι // y ≠ j} ↦ Λ y.val)
      (equivSubtypeNe σ.symm j).symm).mpr ?_)
    simpa [equivSubtypeNe] using hG
  · exact h (σ j') ((isGFrame_comp_equiv_iff (equivSubtypeNe σ j')).mp hG)

/-- Over a `Unique` index type on a nontrivial space `H`, every g-frame is exact. -/
theorem IsGFrame.isExactGFrame_of_unique [Unique ι] [Nontrivial H] (hΛ : IsGFrame Λ) :
    IsExactGFrame Λ := by
  refine ⟨hΛ, fun j hsub ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : H); obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hsub
  have hempty : IsEmpty {i : ι // i ≠ j} := ⟨fun x ↦ x.property (Subsingleton.elim x.val j)⟩
  have hle := hAB.lower_le f; simp only [tsum_empty] at hle
  linarith [mul_pos hAB.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hf))]

end ExactGFrame

section ExactGFrameComplete

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)] {Λ : ∀ i : ι, H →L[𝕜] K i}

/-- Every g-Riesz basis with nontrivial fibers is an exact g-frame. -/
theorem IsGRieszBasis.isExactGFrame [∀ i, Nontrivial (K i)] (hΛ : IsGRieszBasis Λ) :
    IsExactGFrame Λ := by
  refine ⟨hΛ.isGFrame, fun j hsub ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : K j); let w : H := (canonicalDualGFrame Λ j).adjoint v
  have hbio := isGBiorthonormal_iff.mp hΛ.isGBiorthonormal_canonicalDualGFrame
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h1 : ⟪(Λ j).adjoint v, w⟫_𝕜 = 0 := by rw [hw0, inner_zero_right]
    rw [hbio.1 j v v] at h1; exact hv ((inner_self_eq_zero (𝕜 := 𝕜)).mp h1)
  have hzero : ∀ i : {i : ι // i ≠ j}, Λ i.val w = 0 := fun i ↦
    (inner_self_eq_zero (𝕜 := 𝕜)).mp <| by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hbio.2 i.val j i.property (Λ i.val w) v
  exact hw_ne ((isGComplete_iff.mp hsub.isGComplete) w hzero)

/-- Every g-orthonormal basis with nontrivial fibers is an exact g-frame. -/
theorem IsGOrthonormalBasis.isExactGFrame [∀ i, Nontrivial (K i)] (hΛ : IsGOrthonormalBasis Λ) :
    IsExactGFrame Λ := hΛ.isGRieszBasis.isExactGFrame

end ExactGFrameComplete

section ExactGFrameWitnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The standard scalar g-orthonormal basis on `EuclideanSpace 𝕜 (Fin 2)` is an exact g-frame. -/
theorem isExactGFrame_scalarGFamily_basisFun_finTwo :
    IsExactGFrame
      (scalarGFamily 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜 : Fin 2 → EuclideanSpace 𝕜 (Fin 2))) :=
  (isGOrthonormalBasis_scalarGFamily_basisFun_finTwo (𝕜 := 𝕜)).isExactGFrame

/-- Two copies of `id` on `EuclideanSpace 𝕜 (Fin 2)` do not form an exact g-frame. -/
theorem not_isExactGFrame_const_id_finTwo :
    ¬ IsExactGFrame (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) := by
  intro hex; refine hex.not_isGFrame_erase 0 (isGFrame_iff.mpr ⟨1, 1, isGFrameWithBounds_iff.mpr
    ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩⟩)
  have hsum : (∑' _ : {i : Fin 2 // i ≠ 0},
      ‖ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)) f‖ ^ 2) = 1 * ‖f‖ ^ 2 := by
    have hcard : Fintype.card {i : Fin 2 // i ≠ 0} = 1 := by decide
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; simp
  exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩

/-- Witness on `EuclideanSpace 𝕜 (Fin 2)` separating exact and redundant tight g-frames. -/
theorem exists_exact_and_redundant_tight_gframe_finTwo :
    (∃ Λ : Fin 2 → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜), IsParsevalGFrame Λ ∧ IsExactGFrame Λ) ∧
    (∃ Λ : Fin 2 → (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      IsTightGFrame Λ ∧ ¬ IsExactGFrame Λ) :=
  ⟨⟨scalarGFamily 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜),
      isGOrthonormalBasis_scalarGFamily_basisFun_finTwo.isParsevalGFrame,
      isExactGFrame_scalarGFamily_basisFun_finTwo⟩,
    ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2)),
      isTightGFrameWithBound_const_id_finTwo.isTightGFrame, not_isExactGFrame_const_id_finTwo⟩⟩

end ExactGFrameWitnesses

/-! ### Loewner characterizations and inverse frame bounds -/

section OperatorBoundsAndInverse

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)] {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

private lemma isSelfAdjoint_ofReal_smul_id (c : ℝ) :
    IsSelfAdjoint ((c : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
  rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
    RCLike.star_def, RCLike.conj_ofReal]

omit [CompleteSpace H] in
private lemma re_inner_ofReal_smul_self (c : ℝ) (f : H) :
    RCLike.re ⟪(c : 𝕜) • f, f⟫_𝕜 = c * ‖f‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma smul_id_le_iff_of_isSelfAdjoint {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    (c : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ S ↔ ∀ f : H, c * ‖f‖ ^ 2 ≤ RCLike.re ⟪S f, f⟫_𝕜 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  have hsub (f : H) : (S - (c : 𝕜) • ContinuousLinearMap.id 𝕜 H).reApplyInnerSelf f =
      RCLike.re ⟪S f, f⟫_𝕜 - c * ‖f‖ ^ 2 := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, map_sub, re_inner_ofReal_smul_self]
  exact ⟨fun ⟨_, hpos⟩ f ↦ sub_nonneg.mp ((hsub f).symm ▸ hpos f), fun hle ↦
    ⟨hS.sub (isSelfAdjoint_ofReal_smul_id c), fun f ↦ (hsub f).symm ▸ sub_nonneg.mpr (hle f)⟩⟩

private lemma le_smul_id_iff_of_isSelfAdjoint {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (c : ℝ) :
    S ≤ (c : 𝕜) • ContinuousLinearMap.id 𝕜 H ↔ ∀ f : H, RCLike.re ⟪S f, f⟫_𝕜 ≤ c * ‖f‖ ^ 2 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  have hsub (f : H) : ((c : 𝕜) • ContinuousLinearMap.id 𝕜 H - S).reApplyInnerSelf f =
      c * ‖f‖ ^ 2 - RCLike.re ⟪S f, f⟫_𝕜 := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, map_sub, re_inner_ofReal_smul_self]
  exact ⟨fun ⟨_, hpos⟩ f ↦ sub_nonneg.mp ((hsub f).symm ▸ hpos f), fun hle ↦
    ⟨(isSelfAdjoint_ofReal_smul_id c).sub hS, fun f ↦ (hsub f).symm ▸ sub_nonneg.mpr (hle f)⟩⟩

/-- Characterization of `(A, B)`-g-frames via a positive bounded operator `S` with
`(A : 𝕜) • id ≤ S ≤ (B : 𝕜) • id` representing `∑ i, (Λ i).adjoint (Λ i f)`. -/
theorem isGFrameWithBounds_iff_gFrameCLM (hA : 0 < A) (hAB : A ≤ B) :
    IsGFrameWithBounds Λ A B ↔ ∃ S : H →L[𝕜] H, S.IsPositive ∧
      (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ S ∧ S ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H ∧
      ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f) := by
  refine ⟨fun hΛ ↦ ⟨gFrameCLM Λ, isPositive_gFrameCLM Λ, hΛ.smul_id_le_gFrameCLM,
      hΛ.gFrameCLM_le_smul_id, hasSum_gFrameCLM hΛ.isGBessel⟩, ?_⟩
  rintro ⟨S, hSpos, hlow, hupp, hsum⟩; rw [isGFrameWithBounds_iff]; refine ⟨hA, hAB, fun f ↦ ?_⟩
  have h2 := (RCLike.reCLM (K := 𝕜)).hasSum ((innerSL 𝕜 f).hasSum (hsum f))
  simp_rw [RCLike.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq] at h2; rw [inner_re_symm] at h2
  exact ⟨h2.summable,
    h2.tsum_eq.symm ▸ (smul_id_le_iff_of_isSelfAdjoint hSpos.isSelfAdjoint A).mp hlow f,
    h2.tsum_eq.symm ▸ (le_smul_id_iff_of_isSelfAdjoint hSpos.isSelfAdjoint B).mp hupp f⟩

/-- Direct sufficient condition for `IsGFrameWithBounds Λ A B` from a `HasSum` operator
representation bounded between `(A : 𝕜) • id` and `(B : 𝕜) • id`. -/
theorem isGFrameWithBounds_of_hasSum_gFrameCLM (hA : 0 < A) (hAB : A ≤ B) {S : H →L[𝕜] H}
    (hlow : (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ S)
    (hupp : S ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H)
    (hsum : ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f)) : IsGFrameWithBounds Λ A B := by
  have hApos : (0 : H →L[𝕜] H) ≤ (A : 𝕜) • ContinuousLinearMap.id 𝕜 H :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_id.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hA.le))
  exact (isGFrameWithBounds_iff_gFrameCLM hA hAB).mpr
    ⟨S, ContinuousLinearMap.nonneg_iff_isPositive.mp (hApos.trans hlow), hlow, hupp, hsum⟩

/-- Loewner lower bound characterization for `gFrameCLM Λ` of a g-Bessel family `Λ`. -/
theorem smul_id_le_gFrameCLM_iff (hΛ : IsGBessel Λ) (A : ℝ) :
    (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ gFrameCLM Λ ↔
      ∀ f : H, A * ‖f‖ ^ 2 ≤ ∑' i, ‖Λ i f‖ ^ 2 := by
  simp_rw [smul_id_le_iff_of_isSelfAdjoint (isSelfAdjoint_gFrameCLM Λ), re_inner_gFrameCLM_self hΛ]

/-- Loewner upper bound characterization for `gFrameCLM Λ` of a g-Bessel family `Λ`. -/
theorem gFrameCLM_le_smul_id_iff (hΛ : IsGBessel Λ) (B : ℝ) :
    gFrameCLM Λ ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H ↔
      ∀ f : H, (∑' i, ‖Λ i f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  simp_rw [le_smul_id_iff_of_isSelfAdjoint (isSelfAdjoint_gFrameCLM Λ), re_inner_gFrameCLM_self hΛ]

/-- Equivalence between `IsGFrameWithBounds Λ A B` and Loewner bounds on `gFrameCLM Λ`. -/
theorem isGFrameWithBounds_iff_smul_id_le_gFrameCLM (hΛ : IsGBessel Λ) (hA : 0 < A) (hAB : A ≤ B) :
    IsGFrameWithBounds Λ A B ↔ (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ gFrameCLM Λ ∧
      gFrameCLM Λ ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [smul_id_le_gFrameCLM_iff hΛ, gFrameCLM_le_smul_id_iff hΛ, isGFrameWithBounds_iff]
  exact ⟨fun ⟨_, _, hf⟩ ↦ ⟨fun f ↦ (hf f).2.1, fun f ↦ (hf f).2.2⟩,
    fun ⟨hlow, hupp⟩ ↦ ⟨hA, hAB, fun f ↦ ⟨hΛ.summable f, hlow f, hupp f⟩⟩⟩

/-- The g-frame operator of `canonicalDualGFrame Λ` equals `Ring.inverse (gFrameCLM Λ)`. -/
theorem gFrameCLM_canonicalDualGFrame (hΛ : IsGFrame Λ) :
    gFrameCLM (canonicalDualGFrame Λ) = Ring.inverse (gFrameCLM Λ) := by
  have hsyn : gSynthesisCLM (canonicalDualGFrame Λ) =
      (Ring.inverse (gFrameCLM Λ)).comp (gSynthesisCLM Λ) := by
    rw [gSynthesisCLM_def, gAnalysisCLM_canonicalDualGFrame hΛ, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
      ← gSynthesisCLM_def]
  rw [gFrameCLM_def, hsyn, ContinuousLinearMap.comp_assoc, gAnalysisCLM_canonicalDualGFrame hΛ,
    ← ContinuousLinearMap.comp_assoc (gSynthesisCLM Λ), ← gFrameCLM_def,
    gFrameCLM_comp_ringInverse hΛ, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- Real quadratic form identity for `Ring.inverse (gFrameCLM Λ)` of a g-frame `Λ`. -/
theorem re_inner_ringInverse_gFrameCLM_self (hΛ : IsGFrame Λ) (f : H) :
    RCLike.re ⟪Ring.inverse (gFrameCLM Λ) f, f⟫_𝕜 = ∑' i, ‖canonicalDualGFrame Λ i f‖ ^ 2 := by
  rw [← gFrameCLM_canonicalDualGFrame hΛ, re_inner_gFrameCLM_self hΛ.canonicalDualGFrame.isGBessel]

/-- Loewner lower bound `(B⁻¹ : 𝕜) • id ≤ Ring.inverse (gFrameCLM Λ)` for an `(A, B)`-g-frame. -/
theorem IsGFrameWithBounds.inv_smul_id_le_ringInverse_gFrameCLM (hΛ : IsGFrameWithBounds Λ A B) :
    (B⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ Ring.inverse (gFrameCLM Λ) := by
  rw [← gFrameCLM_canonicalDualGFrame hΛ.isGFrame]
  simpa only [RCLike.ofReal_inv] using hΛ.canonicalDualGFrame.smul_id_le_gFrameCLM

/-- Loewner upper bound `Ring.inverse (gFrameCLM Λ) ≤ (A⁻¹ : 𝕜) • id` for an `(A, B)`-g-frame. -/
theorem IsGFrameWithBounds.ringInverse_gFrameCLM_le_inv_smul_id (hΛ : IsGFrameWithBounds Λ A B) :
    Ring.inverse (gFrameCLM Λ) ≤ (A⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [← gFrameCLM_canonicalDualGFrame hΛ.isGFrame]
  simpa only [RCLike.ofReal_inv] using hΛ.canonicalDualGFrame.gFrameCLM_le_smul_id

end OperatorBoundsAndInverse

/-! ### Classical dual frame pairs -/

section DualFramePair

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Two families `u, v : ι → H` form a dual frame pair if both are Hilbert frames and
`HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f` for all `f : H`. -/
def IsDualFramePair (u v : ι → H) : Prop :=
  (∃ A₁ B₁, IsHilbertFrame 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂, IsHilbertFrame 𝕜 v A₂ B₂) ∧
    ∀ f : H, HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsDualFramePair`. -/
theorem isDualFramePair_def (u v : ι → H) : IsDualFramePair 𝕜 u v =
    ((∃ A₁ B₁, IsHilbertFrame 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂, IsHilbertFrame 𝕜 v A₂ B₂) ∧
      ∀ f : H, HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f) := by rfl

/-- Characterization of `InnerProductSpace.IsDualFramePair`. -/
@[simp, grind =] theorem isDualFramePair_iff {u v : ι → H} : IsDualFramePair 𝕜 u v ↔
    (∃ A₁ B₁, IsHilbertFrame 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂, IsHilbertFrame 𝕜 v A₂ B₂) ∧
      ∀ f : H, HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f := by rfl

/-- The first family of a dual frame pair is a Hilbert frame. -/
theorem IsDualFramePair.exists_isHilbertFrame_left {u v : ι → H} (h : IsDualFramePair 𝕜 u v) :
    ∃ A₁ B₁, IsHilbertFrame 𝕜 u A₁ B₁ := h.1

/-- The second family of a dual frame pair is a Hilbert frame. -/
theorem IsDualFramePair.exists_isHilbertFrame_right {u v : ι → H} (h : IsDualFramePair 𝕜 u v) :
    ∃ A₂ B₂, IsHilbertFrame 𝕜 v A₂ B₂ := h.2.1

/-- Unconditional reconstruction `HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f` for a dual frame pair. -/
theorem IsDualFramePair.hasSum {u v : ι → H} (h : IsDualFramePair 𝕜 u v) (f : H) :
    HasSum (fun i ↦ ⟪u i, f⟫_𝕜 • v i) f := h.2.2 f

/-- Equivalence of `IsDualFramePair` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isDualFramePair_comp_equiv_iff {ι' : Type*} {u v : ι → H} (σ : ι' ≃ ι) :
    IsDualFramePair 𝕜 (u ∘ σ) (v ∘ σ) ↔ IsDualFramePair 𝕜 u v := by
  simp only [isDualFramePair_iff, isHilbertFrame_comp_equiv_iff σ]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ σ.hasSum_iff (f := fun i ↦ ⟪u i, f⟫_𝕜 • v i)

/-- Automatic uniform lower frame bound `D⁻¹ * ‖y‖ ^ 2 ≤ ∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2` for a dual
family `v` of a `D`-Bessel family `u` (`0 < D`). -/
theorem IsDualFramePair.lower_frame_bound_of_isBesselFamily {u v : ι → H} {D : ℝ}
    (huv : IsDualFramePair 𝕜 u v) (hD : 0 < D) (hu : IsBesselFamily 𝕜 u D) (y : H) :
    D⁻¹ * ‖y‖ ^ 2 ≤ ∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2 := by
  obtain ⟨_, B₂, hv⟩ := huv.exists_isHilbertFrame_right; have hvB := hv.isBesselFamily
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_pow two_ne_zero, mul_zero]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hre : HasSum (fun i ↦ RCLike.re (⟪u i, y⟫_𝕜 * ⟪y, v i⟫_𝕜)) (‖y‖ ^ 2) := by
    have h2 := (RCLike.reCLM (K := 𝕜)).hasSum ((innerSL 𝕜 y).hasSum (huv.hasSum y))
    simpa [RCLike.reCLM_apply, innerSL_apply_apply, inner_smul_right,
      inner_self_eq_norm_sq] using h2
  let M : ℝ := D * ‖y‖ ^ 2 * (B₂ * ‖y‖ ^ 2)
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg hD.le (sq_nonneg _)) (mul_nonneg hvB.nonneg (sq_nonneg _))
  have hnorm_sum : Summable (fun i ↦ ‖⟪u i, y⟫_𝕜‖ * ‖⟪v i, y⟫_𝕜‖) := by
    refine summable_of_sum_le (c := √M) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun F ↦ ?_
    have hsq := (Finset.sum_mul_sq_le_sq_mul_sq F (fun i ↦ ‖⟪u i, y⟫_𝕜‖)
      (fun i ↦ ‖⟪v i, y⟫_𝕜‖)).trans (mul_le_mul
      (((hu.summable y).sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hu.tsum_le y))
      (((hvB.summable y).sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hvB.tsum_le y))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _)))
    nlinarith [Real.sqrt_nonneg M, Real.mul_self_sqrt hM]
  have hle_sum : ‖y‖ ^ 2 ≤ ∑' i, ‖⟪u i, y⟫_𝕜‖ * ‖⟪v i, y⟫_𝕜‖ := by
    rw [← hre.tsum_eq]; exact hre.summable.tsum_le_tsum (fun i ↦
      (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, norm_inner_symm (v i) y])) hnorm_sum
  have hcs_tsum : (∑' i, ‖⟪u i, y⟫_𝕜‖ * ‖⟪v i, y⟫_𝕜‖) ^ 2 ≤
      (∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2) * (∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2) :=
    le_of_tendsto ((continuous_pow 2).continuousAt.tendsto.comp hnorm_sum.hasSum)
      (Eventually.of_forall fun F ↦ (Finset.sum_mul_sq_le_sq_mul_sq F _ _).trans (mul_le_mul
        ((hu.summable y).sum_le_tsum F fun _ _ ↦ sq_nonneg _)
        ((hvB.summable y).sum_le_tsum F fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hpow4 : (‖y‖ ^ 2) ^ 2 ≤ (D * ‖y‖ ^ 2) * ∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2 :=
    (pow_le_pow_left₀ (sq_nonneg _) hle_sum 2).trans
      (hcs_tsum.trans (mul_le_mul_of_nonneg_right (hu.tsum_le y) (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hmul : (D * ‖y‖ ^ 2) * (D⁻¹ * ‖y‖ ^ 2) ≤ (D * ‖y‖ ^ 2) * ∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2 := by
    rw [show (D * ‖y‖ ^ 2) * (D⁻¹ * ‖y‖ ^ 2) = (‖y‖ ^ 2) ^ 2 by field_simp [hD.ne']]
    exact hpow4
  exact le_of_mul_le_mul_left hmul (mul_pos hD (sq_pos_of_pos (norm_pos_iff.mpr hy)))

end DualFramePair

section DualFramePairComplete

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Symmetry of `IsDualFramePair` via `gMixedFrameCLM` and Hilbert-space adjoints. -/
theorem IsDualFramePair.symm {u v : ι → H} (h : IsDualFramePair 𝕜 u v) : IsDualFramePair 𝕜 v u := by
  obtain ⟨A₁, B₁, hu⟩ := h.exists_isHilbertFrame_left
  obtain ⟨A₂, B₂, hv⟩ := h.exists_isHilbertFrame_right
  have hΛ := isGFrame_scalarGFamily_iff.mpr ⟨A₁, B₁, hu⟩
  have hΓ := isGFrame_scalarGFamily_iff.mpr ⟨A₂, B₂, hv⟩
  have hmix1 : gMixedFrameCLM (scalarGFamily 𝕜 v) (scalarGFamily 𝕜 u) = 1 := by
    ext f; have hs1 := hasSum_gMixedFrameCLM hΓ.isGBessel hΛ.isGBessel f
    simp only [scalarGFamily_apply, adjoint_scalarGFamily_apply] at hs1
    exact hs1.unique (h.hasSum f)
  have hmix2 : gMixedFrameCLM (scalarGFamily 𝕜 u) (scalarGFamily 𝕜 v) = 1 := by
    simpa only [adjoint_gMixedFrameCLM, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id] using congr_arg ContinuousLinearMap.adjoint hmix1
  refine ⟨⟨A₂, B₂, hv⟩, ⟨A₁, B₁, hu⟩, fun f ↦ ?_⟩
  have hs2 := hasSum_gMixedFrameCLM hΛ.isGBessel hΓ.isGBessel f
  rw [hmix2, one_apply_eq_self] at hs2
  simpa only [scalarGFamily_apply, adjoint_scalarGFamily_apply] using hs2

/-- Symmetric unconditional reconstruction `HasSum (fun i ↦ ⟪v i, f⟫_𝕜 • u i) f`. -/
theorem IsDualFramePair.hasSum_symm {u v : ι → H} (h : IsDualFramePair 𝕜 u v) (f : H) :
    HasSum (fun i ↦ ⟪v i, f⟫_𝕜 • u i) f := h.symm.hasSum f

/-- Every Hilbert frame and its canonical dual family form a dual frame pair. -/
theorem IsHilbertFrame.isDualFramePair_dualFamily {u : ι → H} {A B : ℝ}
    (hu : IsHilbertFrame 𝕜 u A B) : IsDualFramePair 𝕜 u hu.dualFamily := by
  refine ⟨⟨A, B, hu⟩, ⟨B⁻¹, A⁻¹, hu.isHilbertFrame_dualFamily⟩, fun f ↦ ?_⟩
  simpa [IsBesselFamily.analysisCLM_apply, hu.dualFamily_synthesisCLM_analysisCLM f] using
    hu.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM
      (hu.isBesselFamily.analysisCLM f)

end DualFramePairComplete

/-! ### Generalized dual frame pairs -/

section DualGFramePair

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)] {Λ Γ : ∀ i : ι, H →L[𝕜] K i}

/-- Two families `Λ, Γ` form a dual g-frame pair if both are g-frames and `gMixedFrameCLM Γ Λ = 1`.
-/
def IsDualGFramePair (Λ Γ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  IsGFrame Λ ∧ IsGFrame Γ ∧ gMixedFrameCLM Γ Λ = 1

/-- Definitional equation for `InnerProductSpace.IsDualGFramePair`. -/
theorem isDualGFramePair_def (Λ Γ : ∀ i : ι, H →L[𝕜] K i) :
    IsDualGFramePair Λ Γ = (IsGFrame Λ ∧ IsGFrame Γ ∧ gMixedFrameCLM Γ Λ = 1) := by rfl

/-- Characterization of `InnerProductSpace.IsDualGFramePair`. -/
@[simp, grind =] theorem isDualGFramePair_iff :
    IsDualGFramePair Λ Γ ↔ IsGFrame Λ ∧ IsGFrame Γ ∧ gMixedFrameCLM Γ Λ = 1 := by rfl

/-- The first family of a dual g-frame pair is a g-frame. -/
theorem IsDualGFramePair.isGFrame_left (h : IsDualGFramePair Λ Γ) : IsGFrame Λ := h.1

/-- The second family of a dual g-frame pair is a g-frame. -/
theorem IsDualGFramePair.isGFrame_right (h : IsDualGFramePair Λ Γ) : IsGFrame Γ := h.2.1

/-- Mixed g-frame operator identity `gMixedFrameCLM Γ Λ = 1` for a dual g-frame pair. -/
theorem IsDualGFramePair.gMixedFrameCLM_eq_one (h : IsDualGFramePair Λ Γ) :
    gMixedFrameCLM Γ Λ = 1 := h.2.2

/-- Pointwise series characterization of `IsDualGFramePair`. -/
theorem isDualGFramePair_iff_forall_hasSum : IsDualGFramePair Λ Γ ↔
    IsGFrame Λ ∧ IsGFrame Γ ∧ ∀ f : H, HasSum (fun i ↦ (Γ i).adjoint (Λ i f)) f := by
  rw [isDualGFramePair_iff]
  refine and_congr_right fun hΛ ↦ and_congr_right fun hΓ ↦ ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using hasSum_gMixedFrameCLM hΓ.isGBessel hΛ.isGBessel f
  · ext f; exact (hasSum_gMixedFrameCLM hΓ.isGBessel hΛ.isGBessel f).unique (h f)

/-- Unconditional reconstruction `HasSum (fun i ↦ (Γ i).adjoint (Λ i f)) f`. -/
theorem IsDualGFramePair.hasSum_left (h : IsDualGFramePair Λ Γ) (f : H) :
    HasSum (fun i ↦ (Γ i).adjoint (Λ i f)) f := (isDualGFramePair_iff_forall_hasSum.mp h).2.2 f

/-- Symmetry of `IsDualGFramePair`. -/
theorem IsDualGFramePair.symm (h : IsDualGFramePair Λ Γ) : IsDualGFramePair Γ Λ := by
  refine ⟨h.isGFrame_right, h.isGFrame_left, ?_⟩
  simpa only [adjoint_gMixedFrameCLM, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id] using
    congr_arg ContinuousLinearMap.adjoint h.gMixedFrameCLM_eq_one

/-- Symmetric unconditional reconstruction `HasSum (fun i ↦ (Λ i).adjoint (Γ i f)) f`. -/
theorem IsDualGFramePair.hasSum_right (h : IsDualGFramePair Λ Γ) (f : H) :
    HasSum (fun i ↦ (Λ i).adjoint (Γ i f)) f := h.symm.hasSum_left f

/-- Every g-frame forms a dual g-frame pair with its canonical dual g-frame. -/
theorem IsGFrame.isDualGFramePair_canonicalDualGFrame (hΛ : IsGFrame Λ) :
    IsDualGFramePair Λ (InnerProductSpace.canonicalDualGFrame Λ) :=
  ⟨hΛ, hΛ.canonicalDualGFrame, gMixedFrameCLM_canonicalDualGFrame_left hΛ⟩

/-- Bridge between `IsDualGFramePair` for scalar g-families and `IsDualFramePair`. -/
theorem isDualGFramePair_scalarGFamily_iff {u v : ι → H} :
    IsDualGFramePair (scalarGFamily 𝕜 u) (scalarGFamily 𝕜 v) ↔ IsDualFramePair 𝕜 u v := by
  rw [isDualGFramePair_iff_forall_hasSum, isDualFramePair_iff,
    isGFrame_scalarGFamily_iff, isGFrame_scalarGFamily_iff]
  simp only [scalarGFamily_apply, adjoint_scalarGFamily_apply]

/-- Invariance of `IsDualGFramePair` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isDualGFramePair_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) :
    IsDualGFramePair (fun j ↦ Λ (σ j)) (fun j ↦ Γ (σ j)) ↔ IsDualGFramePair Λ Γ := by
  simp only [isDualGFramePair_iff_forall_hasSum, isGFrame_comp_equiv_iff σ]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ σ.hasSum_iff (f := fun i ↦ (Γ i).adjoint (Λ i f))

end DualGFramePair

/-! ### Cascade Dual Frame Theorem -/

section Cascade

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)] {J : ι → Type*}

/-- If `Λ` is `DΛ`-g-Bessel and each `u i` is `B i`-Bessel with `B i ≤ D` (`0 ≤ D`), then
`p ↦ (Λ p.1).adjoint (u p.1 p.2)` is a `(D * DΛ)`-Bessel family on `H`. -/
theorem IsGBesselWithBound.cascade_isBesselFamily {Λ : ∀ i : ι, H →L[𝕜] K i} {DΛ D : ℝ}
    (hΛ : IsGBesselWithBound Λ DΛ) (hD : 0 ≤ D) {u : ∀ i : ι, J i → K i} {B : ι → ℝ}
    (hu : ∀ i, IsBesselFamily 𝕜 (u i) (B i)) (hBD : ∀ i, B i ≤ D) :
    IsBesselFamily 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2)) (D * DΛ) := by
  rw [isBesselFamily_iff]; refine ⟨mul_nonneg hD hΛ.nonneg, fun f ↦ ?_⟩
  have hfib : ∀ i : ι, Summable (fun j : J i ↦ ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2) := fun i ↦ by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (hu i).summable (Λ i f)
  have hle_fib : ∀ i : ι, (∑' j : J i, ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2) ≤ D * ‖Λ i f‖ ^ 2 :=
    fun i ↦ by
      simp only [ContinuousLinearMap.adjoint_inner_left]
      exact ((hu i).tsum_le (Λ i f)).trans (mul_le_mul_of_nonneg_right (hBD i) (sq_nonneg _))
  have houter : Summable (fun i : ι ↦ ∑' j : J i, ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hle_fib
      ((hΛ.summable f).const_smul D)
  have hsig : Summable (fun p : Σ i : ι, J i ↦ ‖⟪(Λ p.1).adjoint (u p.1 p.2), f⟫_𝕜‖ ^ 2) :=
    (summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hfib, houter⟩
  refine ⟨hsig, ?_⟩; rw [hsig.tsum_sigma' hfib]
  calc (∑' i : ι, ∑' j : J i, ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2)
      ≤ ∑' i : ι, D * ‖Λ i f‖ ^ 2 := houter.tsum_le_tsum hle_fib ((hΛ.summable f).const_smul D)
    _ ≤ D * (DΛ * ‖f‖ ^ 2) := by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hΛ.tsum_le f) hD
    _ = (D * DΛ) * ‖f‖ ^ 2 := by ring

/-- **Cascade frame theorem**: if `Λ` is a `(CΛ, DΛ)`-g-frame and each `u i` is an
`(A i, B i)`-Hilbert frame with uniform `0 < C ≤ A i ≤ B i ≤ D`, then
`p ↦ (Λ p.1).adjoint (u p.1 p.2)` is a `(C * CΛ, D * DΛ)`-Hilbert frame for `H`. -/
theorem IsGFrameWithBounds.cascade_isHilbertFrame {Λ : ∀ i : ι, H →L[𝕜] K i} {CΛ DΛ C D : ℝ}
    (hΛ : IsGFrameWithBounds Λ CΛ DΛ) (hC : 0 < C) (hCD : C ≤ D) {u : ∀ i : ι, J i → K i}
    {A B : ι → ℝ} (hu : ∀ i, IsHilbertFrame 𝕜 (u i) (A i) (B i))
    (hCA : ∀ i, C ≤ A i) (hBD : ∀ i, B i ≤ D) :
    IsHilbertFrame 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2)) (C * CΛ) (D * DΛ) := by
  have hD : 0 ≤ D := (hC.trans_le hCD).le
  have hBess := hΛ.isGBesselWithBound.cascade_isBesselFamily hD (fun i ↦ (hu i).isBesselFamily) hBD
  rw [isHilbertFrame_iff]
  refine ⟨mul_pos hC hΛ.lower_pos, mul_le_mul hCD hΛ.le hΛ.lower_pos.le hD, fun f ↦
    ⟨hBess.summable f, ?_, hBess.tsum_le f⟩⟩
  have hfib : ∀ i : ι, Summable (fun j : J i ↦ ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2) := fun i ↦ by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using (hu i).isBesselFamily.summable (Λ i f)
  have hle_fib : ∀ i : ι, C * ‖Λ i f‖ ^ 2 ≤ ∑' j : J i, ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      simp only [ContinuousLinearMap.adjoint_inner_left]
      exact (mul_le_mul_of_nonneg_right (hCA i) (sq_nonneg _)).trans
        ((isHilbertFrame_iff.mp (hu i)).2.2 (Λ i f)).2.1
  rw [(hBess.summable f).tsum_sigma' hfib]
  calc (C * CΛ) * ‖f‖ ^ 2 = C * (CΛ * ‖f‖ ^ 2) := by ring
    _ ≤ ∑' i : ι, C * ‖Λ i f‖ ^ 2 := by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hΛ.lower_le f) hC.le
    _ ≤ ∑' i : ι, ∑' j : J i, ‖⟪(Λ i).adjoint (u i j), f⟫_𝕜‖ ^ 2 :=
        ((hΛ.summable f).const_smul C).tsum_le_tsum hle_fib ((hBess.summable f).sigma' hfib)

private lemma cascade_isDualFramePair_of_frames {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛΓ : IsDualGFramePair Λ Γ) {u v : ∀ i : ι, J i → K i}
    (huv : ∀ i : ι, IsDualFramePair 𝕜 (u i) (v i)) {AU BU AV BV : ℝ}
    (hU_frame : IsHilbertFrame 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2)) AU BU)
    (hV_frame : IsHilbertFrame 𝕜 (fun p : Σ i : ι, J i ↦ (Γ p.1).adjoint (v p.1 p.2)) AV BV) :
    IsDualFramePair 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2))
      (fun p : Σ i : ι, J i ↦ (Γ p.1).adjoint (v p.1 p.2)) := by
  refine ⟨⟨AU, BU, hU_frame⟩, ⟨AV, BV, hV_frame⟩, fun f ↦ ?_⟩
  have hsum := hV_frame.isBesselFamily.hasSum_synthesisCLM (hU_frame.isBesselFamily.analysisCLM f)
  simp only [IsBesselFamily.analysisCLM_apply] at hsum
  have hfib : ∀ i : ι, HasSum (fun j : J i ↦
      ⟪(Λ i).adjoint (u i j), f⟫_𝕜 • (Γ i).adjoint (v i j)) ((Γ i).adjoint (Λ i f)) := fun i ↦ by
    have hterm : (fun j : J i ↦ ⟪(Λ i).adjoint (u i j), f⟫_𝕜 • (Γ i).adjoint (v i j)) =
        fun j : J i ↦ (Γ i).adjoint (⟪u i j, Λ i f⟫_𝕜 • v i j) := by
      funext j; simp [ContinuousLinearMap.adjoint_inner_left]
    rw [hterm]; exact (Γ i).adjoint.hasSum ((huv i).hasSum (Λ i f))
  exact HasSum.sigma_of_hasSum (hΛΓ.hasSum_left f) hfib hsum.summable

/-- **Cascade Dual Frame Theorem**: given a dual g-frame pair `(Λ, Γ)` and fiberwise dual
frame pairs `(u i, v i)` with uniform bounds `0 < C₁ ≤ A₁ i ≤ B₁ i ≤ D₁` on `u` and
`B₂ i ≤ D₂` on `v`, the cascaded families form a dual frame pair on `H`. -/
theorem IsDualGFramePair.cascade_isDualFramePair {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛΓ : IsDualGFramePair Λ Γ) {u v : ∀ i : ι, J i → K i}
    (huv : ∀ i : ι, IsDualFramePair 𝕜 (u i) (v i))
    {C₁ D₁ D₂ : ℝ} {A₁ B₁ B₂ : ι → ℝ} (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hu : ∀ i : ι, IsHilbertFrame 𝕜 (u i) (A₁ i) (B₁ i))
    (hCA₁ : ∀ i : ι, C₁ ≤ A₁ i) (hB₁D : ∀ i : ι, B₁ i ≤ D₁)
    (hv : ∀ i : ι, IsBesselFamily 𝕜 (v i) (B₂ i)) (hB₂D : ∀ i : ι, B₂ i ≤ D₂) :
    IsDualFramePair 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2))
      (fun p : Σ i : ι, J i ↦ (Γ p.1).adjoint (v p.1 p.2)) := by
  obtain ⟨_, _, hΛ⟩ := isGFrame_iff.mp hΛΓ.isGFrame_left
  obtain ⟨_, _, hΓ⟩ := isGFrame_iff.mp hΛΓ.isGFrame_right
  have hD₁ : 0 < D₁ := hC₁.trans_le hCD₁
  have hv_frame : ∀ i : ι, IsHilbertFrame 𝕜 (v i) D₁⁻¹ (max D₁⁻¹ D₂) := fun i ↦ by
    have hvB := (hv i).mono ((hB₂D i).trans (le_max_right D₁⁻¹ D₂))
    exact isHilbertFrame_iff.mpr ⟨inv_pos.mpr hD₁, le_max_left _ _, fun y ↦ ⟨hvB.summable y,
      (huv i).lower_frame_bound_of_isBesselFamily hD₁ ((hu i).isBesselFamily.mono (hB₁D i)) y,
      hvB.tsum_le y⟩⟩
  exact cascade_isDualFramePair_of_frames hΛΓ huv (hΛ.cascade_isHilbertFrame hC₁ hCD₁ hu hCA₁ hB₁D)
    (hΓ.cascade_isHilbertFrame (inv_pos.mpr hD₁) (le_max_left _ _) hv_frame
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl))

/-- Symmetric form of the Cascade Dual Frame Theorem when both `u i` and `v i` satisfy uniform
two-sided Hilbert frame bounds `0 < C₁ ≤ A₁ i ≤ B₁ i ≤ D₁` and `0 < C₂ ≤ A₂ i ≤ B₂ i ≤ D₂`. -/
theorem IsDualGFramePair.cascade_isDualFramePair_of_isHilbertFrame {Λ Γ : ∀ i : ι, H →L[𝕜] K i}
    (hΛΓ : IsDualGFramePair Λ Γ) {u v : ∀ i : ι, J i → K i}
    (huv : ∀ i : ι, IsDualFramePair 𝕜 (u i) (v i)) {C₁ D₁ C₂ D₂ : ℝ} {A₁ B₁ A₂ B₂ : ι → ℝ}
    (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁) (hu : ∀ i : ι, IsHilbertFrame 𝕜 (u i) (A₁ i) (B₁ i))
    (hCA₁ : ∀ i : ι, C₁ ≤ A₁ i) (hB₁D : ∀ i : ι, B₁ i ≤ D₁)
    (hC₂ : 0 < C₂) (hCD₂ : C₂ ≤ D₂) (hv : ∀ i : ι, IsHilbertFrame 𝕜 (v i) (A₂ i) (B₂ i))
    (hCA₂ : ∀ i : ι, C₂ ≤ A₂ i) (hB₂D : ∀ i : ι, B₂ i ≤ D₂) :
    IsDualFramePair 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2))
      (fun p : Σ i : ι, J i ↦ (Γ p.1).adjoint (v p.1 p.2)) := by
  obtain ⟨_, _, hΛ⟩ := isGFrame_iff.mp hΛΓ.isGFrame_left
  obtain ⟨_, _, hΓ⟩ := isGFrame_iff.mp hΛΓ.isGFrame_right
  exact cascade_isDualFramePair_of_frames hΛΓ huv (hΛ.cascade_isHilbertFrame hC₁ hCD₁ hu hCA₁ hB₁D)
    (hΓ.cascade_isHilbertFrame hC₂ hCD₂ hv hCA₂ hB₂D)

/-- For an `A`-tight frame `u` on a Hilbert space `E`, its frame operator equals `(A : 𝕜) • id`. -/
theorem IsTightFrame.frameCLM_eq_smul_id {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {u : α → E} {A : ℝ} (hu : IsTightFrame 𝕜 u A) :
    (isTightFrame_iff.mp hu).isBesselFamily.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 E := by
  have hu' := isTightFrame_iff.mp hu
  have hsym : ((hu'.isBesselFamily.frameCLM - (A : 𝕜) • ContinuousLinearMap.id 𝕜 E : E →L[𝕜] E) :
      E →ₗ[𝕜] E).IsSymmetric :=
    (hu'.isBesselFamily.isSelfAdjoint_frameCLM.sub (isSelfAdjoint_ofReal_smul_id A)).isSymmetric
  refine sub_eq_zero.mp ?_
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
    ← hsym.inner_map_self_eq_zero]
  intro y
  change ⟪(hu'.isBesselFamily.frameCLM - (A : 𝕜) • ContinuousLinearMap.id 𝕜 E) y, y⟫_𝕜 = 0
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    hu'.isBesselFamily.inner_frameCLM_self, inner_smul_left, RCLike.conj_ofReal,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  have hy := (isHilbertFrame_iff.mp hu').2.2 y; rw [le_antisymm hy.2.2 hy.2.1, sub_self]

/-- For an `A`-tight frame `u`, `(isTightFrame_iff.mp hu).dualFamily j = (A⁻¹ : 𝕜) • u j`. -/
theorem IsTightFrame.dualFamily_eq_inv_smul {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {u : α → E} {A : ℝ}
    (hu : IsTightFrame 𝕜 u A) (j : α) :
    (isTightFrame_iff.mp hu).dualFamily j = (A⁻¹ : 𝕜) • u j := by
  have hu' := isTightFrame_iff.mp hu; have hA : A ≠ 0 := (isHilbertFrame_iff.mp hu').1.ne'
  rw [hu'.dualFamily_apply]; apply hu'.frameEquiv.injective
  rw [hu'.frameEquiv.apply_symm_apply, hu'.frameEquiv_apply, hu.frameCLM_eq_smul_id, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ hA, RCLike.ofReal_one, one_smul]

/-- When `Λ` is a g-frame and each `u i` is `A`-tight, the frame operator of the cascaded
family `p ↦ (Λ p.1).adjoint (u p.1 p.2)` equals `(A : 𝕜) • gFrameCLM Λ`. -/
theorem gFrameCLM_cascade_eq_smul_of_isTight {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) {u : ∀ i : ι, J i → K i} {A A' B' : ℝ}
    (htight : ∀ i : ι, IsTightFrame 𝕜 (u i) A)
    (hcasc : IsHilbertFrame 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2)) A' B') :
    hcasc.isBesselFamily.frameCLM = (A : 𝕜) • gFrameCLM Λ := by
  ext f
  have hsum_w := hcasc.isBesselFamily.hasSum_synthesisCLM (hcasc.isBesselFamily.analysisCLM f)
  simp only [← IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] at hsum_w
  have hfib : ∀ i : ι, HasSum (fun j : J i ↦
      ⟪(Λ i).adjoint (u i j), f⟫_𝕜 • (Λ i).adjoint (u i j)) ((A : 𝕜) • (Λ i).adjoint (Λ i f)) :=
    fun i ↦ by
      have hui := isTightFrame_iff.mp (htight i)
      have hinner_sum := hui.isBesselFamily.hasSum_synthesisCLM
        (hui.isBesselFamily.analysisCLM (Λ i f))
      simp only [IsBesselFamily.analysisCLM_apply, ← IsBesselFamily.frameCLM_apply,
        (htight i).frameCLM_eq_smul_id, smul_apply, ContinuousLinearMap.id_apply] at hinner_sum
      have hterm : (fun j : J i ↦ ⟪(Λ i).adjoint (u i j), f⟫_𝕜 • (Λ i).adjoint (u i j)) =
          fun j : J i ↦ (Λ i).adjoint (⟪u i j, Λ i f⟫_𝕜 • u i j) := by
        funext j; simp [ContinuousLinearMap.adjoint_inner_left]
      rw [hterm, ← map_smul]; exact (Λ i).adjoint.hasSum hinner_sum
  have houter := ((A : 𝕜) • ContinuousLinearMap.id 𝕜 H).hasSum (hasSum_gFrameCLM hΛ.isGBessel f)
  exact (hsum_w.sigma hfib).unique houter

/-- **Tight-fiber canonical dual cascade corollary**: when each `u i` is `A`-tight (`A > 0`),
the canonical dual of the cascaded frame equals the cascade of `canonicalDualGFrame Λ` and
`(isTightFrame_iff.mp (htight i)).dualFamily`. -/
theorem canonicalDual_cascade_eq_of_isTight {Λ : ∀ i : ι, H →L[𝕜] K i}
    (hΛ : IsGFrame Λ) {u : ∀ i : ι, J i → K i} {A A' B' : ℝ}
    (htight : ∀ i : ι, IsTightFrame 𝕜 (u i) A)
    (hcasc : IsHilbertFrame 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2)) A' B') :
    hcasc.dualFamily = fun p : Σ i : ι, J i ↦
      (canonicalDualGFrame Λ p.1).adjoint ((isTightFrame_iff.mp (htight p.1)).dualFamily p.2) := by
  funext ⟨i, j⟩
  have hA : A ≠ 0 := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (htight i))).1.ne'
  rw [hcasc.dualFamily_apply]; apply hcasc.frameEquiv.injective
  rw [hcasc.frameEquiv.apply_symm_apply, hcasc.frameEquiv_apply,
    gFrameCLM_cascade_eq_smul_of_isTight hΛ htight hcasc, smul_apply]
  have hcan : (canonicalDualGFrame Λ i).adjoint ((isTightFrame_iff.mp (htight i)).dualFamily j) =
      (A⁻¹ : 𝕜) • Ring.inverse (gFrameCLM Λ) ((Λ i).adjoint (u i j)) := by
    rw [(htight i).dualFamily_eq_inv_smul, canonicalDualGFrame_def,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
      map_smul, map_smul]
  rw [hcan, map_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hA,
    RCLike.ofReal_one, one_smul]
  exact (DFunLike.congr_fun (gFrameCLM_comp_ringInverse hΛ) ((Λ i).adjoint (u i j))).symm

/-- For a `(CΛ, DΛ)`-g-frame `Λ` and uniformly `A`-tight fiber frames `u i` (`0 < A`), the
cascaded frame and the canonical-dual cascade form a canonical dual frame pair on `H`. -/
theorem IsGFrameWithBounds.isDualFramePair_canonicalDual_cascade_of_isTight
    {Λ : ∀ i : ι, H →L[𝕜] K i} {CΛ DΛ A : ℝ}
    (hΛ : IsGFrameWithBounds Λ CΛ DΛ) (hA : 0 < A)
    {u : ∀ i : ι, J i → K i} (htight : ∀ i : ι, IsTightFrame 𝕜 (u i) A) :
    IsDualFramePair 𝕜 (fun p : Σ i : ι, J i ↦ (Λ p.1).adjoint (u p.1 p.2))
      (fun p : Σ i : ι, J i ↦ (InnerProductSpace.canonicalDualGFrame Λ p.1).adjoint
        ((isTightFrame_iff.mp (htight p.1)).dualFamily p.2)) := by
  have hcasc := hΛ.cascade_isHilbertFrame hA le_rfl (fun i ↦ isTightFrame_iff.mp (htight i))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  rw [← canonicalDual_cascade_eq_of_isTight hΛ.isGFrame htight hcasc]
  exact hcasc.isDualFramePair_dualFamily

end Cascade

/-! ### Domain-authentic witnesses and sharpness counterexample -/

section WitnessesAndCounterexample

private noncomputable def anisoDiagTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, (2 : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma isGFrameWithBounds_const_anisoDiagTwo :
    IsGFrameWithBounds (fun _ : Fin 2 ↦ anisoDiagTwo) 2 8 := by
  rw [isGFrameWithBounds_iff]; refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hnorm : ‖anisoDiagTwo x‖ ^ 2 = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [anisoDiagTwo, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_mul, RCLike.norm_ofNat, mul_pow]; norm_num
  have hsum : (∑' _ : Fin 2, ‖anisoDiagTwo x‖ ^ 2) = 2 * (‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2) := by
    rw [tsum_fintype, Fin.sum_univ_two, hnorm]; ring
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  dsimp only at hsum hx; rw [hsum, hx]
  exact ⟨Summable.of_finite, by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
    by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` combining an anisotropic non-tight
`(2, 8)`-g-frame `Λ` with the redundant `(3 / 2)`-tight Mercedes-Benz fiber frame. -/
theorem exists_cascade_dualFramePair_witness_euclideanFinTwo :
    ∃ (Λ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (CΛ DΛ : ℝ) (hΛ : IsGFrameWithBounds Λ CΛ DΛ),
      let hcasc := hΛ.cascade_isHilbertFrame (J := fun _ ↦ Fin 3)
        (u := fun _ ↦ mercedesBenzFrame) (by norm_num) le_rfl
        (fun _ ↦ isTightFrame_iff.mp isTightFrame_mercedesBenzFrame)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧ ¬ IsTightGFrame Λ ∧
      IsDualGFramePair Λ (canonicalDualGFrame Λ) ∧
      (∀ p : Σ _ : Fin 2, Fin 3, hcasc.dualFamily p = (canonicalDualGFrame Λ p.1).adjoint
        ((isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).dualFamily p.2)) ∧
      IsDualFramePair ℂ (fun p : Σ _ : Fin 2, Fin 3 ↦ (Λ p.1).adjoint (mercedesBenzFrame p.2))
        (fun p : Σ _ : Fin 2, Fin 3 ↦ (canonicalDualGFrame Λ p.1).adjoint
          ((isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).dualFamily p.2)) := by
  refine ⟨fun _ ↦ anisoDiagTwo, 2, 8, isGFrameWithBounds_const_anisoDiagTwo, ?_⟩; dsimp only
  have hnot_tight : ¬ IsTightGFrame (fun _ : Fin 2 ↦ anisoDiagTwo) := by
    rw [isTightGFrame_iff]; rintro ⟨A, hA⟩
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 : (∑' _ : Fin 2, ‖anisoDiagTwo e₀‖ ^ 2) = 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp [anisoDiagTwo, e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have h1 : (∑' _ : Fin 2, ‖anisoDiagTwo e₁‖ ^ 2) = 8 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp [anisoDiagTwo, e₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have he₁ : ‖e₁‖ ^ 2 = 1 := by simp [e₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hA0 := hA.tsum_eq e₀; have hA1 := hA.tsum_eq e₁
    rw [h0, he₀, mul_one] at hA0; rw [h1, he₁, mul_one] at hA1; linarith
  refine ⟨inferInstance, hnot_tight,
    isGFrameWithBounds_const_anisoDiagTwo.isGFrame.isDualGFramePair_canonicalDualGFrame,
    fun p ↦ congr_fun (canonicalDual_cascade_eq_of_isTight
      isGFrameWithBounds_const_anisoDiagTwo.isGFrame (fun _ ↦ isTightFrame_mercedesBenzFrame) _) p,
    isGFrameWithBounds_const_anisoDiagTwo.isDualFramePair_canonicalDual_cascade_of_isTight
      (by norm_num) (fun _ ↦ isTightFrame_mercedesBenzFrame)⟩

private lemma isTightGFrameWithBound_geomNat :
    IsTightGFrameWithBound (fun n : ℕ ↦ (2⁻¹ : ℂ) ^ n • ContinuousLinearMap.id ℂ ℂ) (4 / 3) := by
  rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]; refine ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
  have hgeom : HasSum (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n) (4 / 3) := by
    simpa [show (1 - (4⁻¹ : ℝ))⁻¹ = 4 / 3 by norm_num] using
      hasSum_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
  have hterm : (fun n : ℕ ↦ ‖((2⁻¹ : ℂ) ^ n • ContinuousLinearMap.id ℂ ℂ) z‖ ^ 2) =
      fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n * ‖z‖ ^ 2 := by
    funext n; simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_pow,
      norm_inv, RCLike.norm_ofNat, mul_pow]; rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hsum := hgeom.mul_right (‖z‖ ^ 2); rw [← hterm] at hsum
  exact ⟨hsum.summable, hsum.tsum_eq.ge, hsum.tsum_eq.le⟩

private lemma canonicalDualGFrame_geomNat (n : ℕ) :
    canonicalDualGFrame (fun k : ℕ ↦ (2⁻¹ : ℂ) ^ k • ContinuousLinearMap.id ℂ ℂ) n =
      ((3 / 4 : ℂ) * (2⁻¹ : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ := by
  let Λ : ℕ → (ℂ →L[ℂ] ℂ) := fun k ↦ (2⁻¹ : ℂ) ^ k • ContinuousLinearMap.id ℂ ℂ
  have hS : gFrameCLM Λ = (4 / 3 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hsum1 := hasSum_gFrameCLM isTightGFrameWithBound_geomNat.isGFrame.isGBessel z
    have hgeom : HasSum (fun k : ℕ ↦ ((4⁻¹ : ℝ) ^ k : ℂ)) (4 / 3 : ℂ) := by
      have hr := hasSum_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
      simpa [show (1 - (4⁻¹ : ℝ))⁻¹ = 4 / 3 by norm_num] using Complex.ofRealCLM.hasSum hr
    have hterm : (fun k : ℕ ↦ (Λ k).adjoint (Λ k z)) = fun k : ℕ ↦ ((4⁻¹ : ℝ) ^ k : ℂ) * z := by
      funext k
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id, RCLike.star_def, map_pow, map_inv₀, map_ofNat]
      simp only [Λ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
    have hsum2 : HasSum (fun k : ℕ ↦ (Λ k).adjoint (Λ k z)) ((4 / 3 : ℂ) * z) := by
      rw [hterm]; simpa using hgeom.mul_right z
    exact hsum1.unique hsum2
  let u : (ℂ →L[ℂ] ℂ)ˣ :=
    { val := (4 / 3 : ℂ) • ContinuousLinearMap.id ℂ ℂ
      inv := (3 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ
      val_inv := by ext1; simp [smul_eq_mul]
      inv_val := by ext1; simp [smul_eq_mul] }
  have hSinv : Ring.inverse (gFrameCLM Λ) = (3 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    rw [hS]; exact Ring.inverse_unit u
  ext1; rw [canonicalDualGFrame_apply, hSinv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]; ring

/-- **Sharpness counterexample on `ℂ` with `ι = ℕ`**: removing the uniform upper bound assumption
on the fiber dual families `v n` causes the cascade dual family `p ↦ (Γ p.1).adjoint (v p.1 p.2)`
to fail to be Bessel or a Hilbert frame on `ℂ`. -/
theorem exists_cascade_unbounded_dual_not_isBessel_complex_nat :
    let Λ : ℕ → (ℂ →L[ℂ] ℂ) := fun n ↦ (2⁻¹ : ℂ) ^ n • ContinuousLinearMap.id ℂ ℂ
    let Γ : ℕ → (ℂ →L[ℂ] ℂ) := canonicalDualGFrame Λ
    let u : ℕ → (Fin 2 → ℂ) := fun _ ↦ ![1, 0]
    let v : ℕ → (Fin 2 → ℂ) := fun n ↦ ![1, (4 : ℂ) ^ n]
    let V : (Σ _ : ℕ, Fin 2) → ℂ := fun p ↦ (Γ p.1).adjoint (v p.1 p.2)
    IsDualGFramePair Λ Γ ∧ (∀ n : ℕ, IsTightFrame ℂ (u n) 1) ∧
    (∀ n : ℕ, IsDualFramePair ℂ (u n) (v n)) ∧ (∀ B : ℝ, ¬ IsBesselFamily ℂ V B) ∧
    (∀ A B : ℝ, ¬ IsHilbertFrame ℂ V A B) ∧
    ¬ IsDualFramePair ℂ (fun p : Σ _ : ℕ, Fin 2 ↦ (Λ p.1).adjoint (u p.1 p.2)) V := by
  dsimp only
  let Λ : ℕ → (ℂ →L[ℂ] ℂ) := fun n ↦ (2⁻¹ : ℂ) ^ n • ContinuousLinearMap.id ℂ ℂ
  let Γ : ℕ → (ℂ →L[ℂ] ℂ) := canonicalDualGFrame Λ
  let u : ℕ → (Fin 2 → ℂ) := fun _ ↦ ![1, 0]
  let v : ℕ → (Fin 2 → ℂ) := fun n ↦ ![1, (4 : ℂ) ^ n]
  let V : (Σ _ : ℕ, Fin 2) → ℂ := fun p ↦ (Γ p.1).adjoint (v p.1 p.2)
  have hu : ∀ n : ℕ, IsTightFrame ℂ (u n) 1 := fun _ ↦ by
    rw [isTightFrame_iff, isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun y ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩ <;>
      simp [u, tsum_fintype, Fin.sum_univ_two]
  have huv : ∀ n : ℕ, IsDualFramePair ℂ (u n) (v n) := fun n ↦ by
    refine ⟨⟨1, 1, isTightFrame_iff.mp (hu n)⟩, ⟨1 + (16 : ℝ) ^ n, 1 + (16 : ℝ) ^ n, ?_⟩,
      fun y ↦ ?_⟩
    · rw [isHilbertFrame_iff]; refine ⟨by positivity, le_rfl, fun y ↦ ?_⟩
      have hsum : (∑' j : Fin 2, ‖⟪v n j, y⟫_ℂ‖ ^ 2) = (1 + (16 : ℝ) ^ n) * ‖y‖ ^ 2 := by
        rw [tsum_fintype, Fin.sum_univ_two]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, map_one, mul_one, map_pow, map_ofNat, norm_mul, norm_pow,
          RCLike.norm_ofNat, mul_pow]
        rw [show ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n by
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]; ring
      exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩
    · have hsum : (∑ j : Fin 2, ⟪u n j, y⟫_ℂ • v n j) = y := by
        rw [Fin.sum_univ_two]; simp [u, v]
      have hhs := hasSum_fintype (fun j : Fin 2 ↦ ⟪u n j, y⟫_ℂ • v n j)
      rwa [hsum] at hhs
  have hnotB : ∀ B : ℝ, ¬ IsBesselFamily ℂ V B := fun B hB ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨n, 1⟩ : Σ _ : ℕ, Fin 2)) :=
      fun _ _ h ↦ (Sigma.mk.inj h).1
    have hsum_nat := (hB.summable (1 : ℂ)).comp_injective hinj
    have hge : ∀ n : ℕ, (9 / 16 : ℝ) ≤ ‖⟪V ⟨n, 1⟩, (1 : ℂ)⟫_ℂ‖ ^ 2 := fun n ↦ by
      have hV : V ⟨n, 1⟩ = (((3 / 4 : ℝ) * (2 : ℝ) ^ n : ℝ) : ℂ) := by
        dsimp only [V, Γ, Λ]
        rw [canonicalDualGFrame_geomNat, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id, RCLike.star_def]
        simp only [map_mul, map_div₀, map_pow, map_inv₀, map_ofNat, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, v, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast; rw [mul_assoc, show ((2⁻¹ : ℂ) ^ n * (4 : ℂ) ^ n) = (2 : ℂ) ^ n by
          rw [← mul_pow]; norm_num]
      rw [hV, RCLike.inner_apply, one_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hle0 : (9 / 16 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum_nat.tendsto_atTop_zero
        (Eventually.of_forall hge)
    norm_num at hle0
  refine ⟨isTightGFrameWithBound_geomNat.isGFrame.isDualGFramePair_canonicalDualGFrame,
    hu, huv, hnotB, fun A B hf ↦ hnotB B hf.isBesselFamily,
    fun hpair ↦ let ⟨_, B, hf⟩ := hpair.exists_isHilbertFrame_right; hnotB B hf.isBesselFamily⟩

end WitnessesAndCounterexample

end InnerProductSpace
