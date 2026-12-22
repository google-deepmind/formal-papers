module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame

/-!
# Unit-Norm Frames, Coherence, Equiangular Tight Frames, and Frame Trace Identities

Unit-norm finite frames, finite unit-norm tight frames (FUNTFs), pairwise coherence, equiangular
families, equiangular tight frames (ETFs), spanning and isometric/index-reparametrization
invariance, frame-operator and Gram-matrix trace identities, and the FUNTF trace formula over `𝕜`
(`[RCLike 𝕜]`).

## Main declarations

* Unit-norm families and frames (`PaperLib.FiniteFrame`): `IsUnitNorm`, `isUnitNorm_def`,
  `isUnitNorm_iff`, `IsUnitNorm.norm_eq`, `IsUnitNorm.norm_sq_eq_one`, `IsUnitNorm.ne_zero`,
  `IsUnitNorm.isEqualNorm`, `isUnitNorm_comp_linearIsometry_iff`,
  `isUnitNorm_comp_linearIsometryEquiv_iff`, `isUnitNorm_comp_equiv_iff`, `IsUnitNormFrame`,
  `isUnitNormFrame_def`, `isUnitNormFrame_iff`, `IsUnitNormFrame.isFrame`,
  `IsUnitNormFrame.isUnitNorm`, `IsUnitNormFrame.isEqualNorm`, `unitNormFrameSet`,
  `unitNormFrameSet_def`, `mem_unitNormFrameSet_iff`, `unitNormFrameSet_subset_frameSet`.
* Unit-norm tight frames (`PaperLib.FiniteFrame`): `IsUnitNormTight`, `isUnitNormTight_def`,
  `isUnitNormTight_iff`, `IsUnitNormTight.exists_isTight`, `IsUnitNormTight.isUnitNorm`,
  `IsUnitNormTight.isFrame`, `IsUnitNormTight.isUnitNormFrame`, `IsUnitNormTight.isEqualNorm`,
  `funtfSet`, `funtfSet_def`, `mem_funtfSet_iff`, `funtfSet_subset_unitNormFrameSet`.
* Pairwise coherence, equiangularity, and ETFs (`PaperLib.FiniteFrame`): `coherence`,
  `coherence_def`, `coherence_eq_zero_of_subsingleton`, `coherence_eq_zero_of_card_le_one`,
  `coherence_nonneg`, `norm_inner_le_coherence`, `coherence_le_iff`,
  `coherence_le_iff_of_nontrivial`, `exists_norm_inner_eq_coherence`, `coherence_le_one`,
  `continuous_coherence`, `coherence_comp_linearIsometry`, `coherence_comp_linearIsometryEquiv`,
  `coherence_comp_equiv`, `IsEquiangular`, `isEquiangular_def`, `isEquiangular_iff`,
  `IsEquiangular.isUnitNorm`, `IsEquiangular.forall_norm_inner_eq_coherence`,
  `isEquiangular_iff_forall_norm_inner_eq_coherence`, `IsETF`, `isETF_def`, `isETF_iff`,
  `IsETF.isUnitNormTight`, `IsETF.isEquiangular`, `IsETF.isUnitNorm`, `IsETF.isUnitNormFrame`,
  `IsETF.isFrame`, `isETF_iff_isTight_and_isEquiangular`.
* Spanning, invariance, and trace identities (`PaperLib.FiniteFrame`): `IsFrame.finrank_le_card`,
  `hasBounds_comp_linearIsometryEquiv_iff`, `hasBounds_comp_equiv_iff`,
  `isFrame_comp_linearIsometryEquiv_iff`, `isFrame_comp_equiv_iff`,
  `isTight_comp_linearIsometryEquiv_iff`, `isTight_comp_equiv_iff`,
  `isUnitNormFrame_comp_linearIsometryEquiv_iff`, `isUnitNormFrame_comp_equiv_iff`,
  `isUnitNormTight_comp_linearIsometryEquiv_iff`, `isUnitNormTight_comp_equiv_iff`,
  `isEquiangular_comp_linearIsometry_iff`, `isEquiangular_comp_linearIsometryEquiv_iff`,
  `isEquiangular_comp_equiv_iff`, `isETF_comp_linearIsometryEquiv_iff`, `isETF_comp_equiv_iff`,
  `sum_inner_basis_frameOp_basis`, `sum_re_inner_basis_frameOp_basis`,
  `trace_gram_eq_sum_norm_sq`, `sum_norm_frameOp_basis_sq`,
  `trace_gram_sq_eq_sum_norm_inner_sq`, `sum_norm_frameOp_sub_smul_sq`,
  `sum_norm_frameOp_sub_smul_sq_eq_zero_iff`.
* FUNTF trace formula (`PaperLib.FiniteFrame`): `IsUnitNormTight.tight_eq_card_div_finrank`,
  `IsUnitNormTight.isTight_card_div_finrank`, `IsUnitNormTight.finrank_le_card`,
  `IsUnitNormTight.sum_norm_inner_sq_eq_card_div_finrank`,
  `IsUnitNormTight.orthonormal_of_card_eq_finrank`.

## References

* T. Strohmer, R. W. Heath Jr., *Grassmannian frames with applications to coding and communication*,
  Appl. Comput. Harmon. Anal. 14 (2003), no. 3, 257–275,
  doi:10.1016/s1063-5203(03)00023-x.
* M. A. Sustik, J. A. Tropp, I. S. Dhillon, R. W. Heath Jr., *On the existence of equiangular tight
  frames*, Linear Algebra Appl. 426 (2007), no. 2–3, 619–635,
  doi:10.1016/j.laa.2007.05.043.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Applied and Numerical Harmonic
  Analysis, Birkhäuser/Springer, 2018, doi:10.1007/978-0-8176-4815-2.
* Peter G. Casazza, Ian Campbell, Tin T. Tran, *The core of a Grassmannian frame*,
  arXiv:2202.07062 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### Unit-Norm Families -/

section UnitNormPredicates

variable {E ι : Type*} [NormedAddCommGroup E]

/-- A family `Φ : ι → E` is unit-norm if every vector `Φ i` has norm `1`. -/
def IsUnitNorm (Φ : ι → E) : Prop :=
  ∀ i : ι, ‖Φ i‖ = 1

/-- Definitional equation for `PaperLib.FiniteFrame.IsUnitNorm`. -/
theorem isUnitNorm_def (Φ : ι → E) :
    IsUnitNorm Φ = (∀ i : ι, ‖Φ i‖ = 1) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsUnitNorm`. -/
@[grind =]
theorem isUnitNorm_iff {Φ : ι → E} :
    IsUnitNorm Φ ↔ ∀ i : ι, ‖Φ i‖ = 1 := Iff.rfl

/-- Every vector in a unit-norm family has norm `1`. -/
theorem IsUnitNorm.norm_eq {Φ : ι → E} (h : IsUnitNorm Φ) (i : ι) :
    ‖Φ i‖ = 1 := h i

/-- Every vector in a unit-norm family has squared norm `1`. -/
theorem IsUnitNorm.norm_sq_eq_one {Φ : ι → E} (h : IsUnitNorm Φ) (i : ι) :
    ‖Φ i‖ ^ 2 = 1 := by
  rw [h i, one_pow]

/-- Every vector in a unit-norm family is nonzero. -/
theorem IsUnitNorm.ne_zero {Φ : ι → E} (h : IsUnitNorm Φ) (i : ι) :
    Φ i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h i]; exact one_ne_zero)

/-- Every unit-norm family is equal-norm. -/
theorem IsUnitNorm.isEqualNorm {Φ : ι → E} (h : IsUnitNorm Φ) :
    IsEqualNorm Φ :=
  fun i j ↦ (h i).trans (h j).symm

/-- Unit-normness is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`. -/
theorem isUnitNorm_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) (Φ : ι → E) :
    IsUnitNorm (Φ ∘ σ) ↔ IsUnitNorm Φ := by
  simp only [isUnitNorm_iff, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

end UnitNormPredicates

section UnitNormLinearIsometry

variable {𝕜 E F ι : Type*} [Semiring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F]

/-- Unit-normness is invariant under composition with any `𝕜`-linear isometry. -/
theorem isUnitNorm_comp_linearIsometry_iff (T : E →ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsUnitNorm (fun i ↦ T (Φ i)) ↔ IsUnitNorm Φ := by
  simp only [isUnitNorm_iff, T.norm_map]

/-- Unit-normness is invariant under composition with any `𝕜`-linear isometric equivalence. -/
theorem isUnitNorm_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsUnitNorm (fun i ↦ U (Φ i)) ↔ IsUnitNorm Φ :=
  isUnitNorm_comp_linearIsometry_iff U.toLinearIsometry Φ

end UnitNormLinearIsometry

/-! ### Equiangular Families -/

section Equiangular

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- A family `Φ : ι → E` is equiangular over `𝕜` if it is unit-norm and there exists a constant
`c ≥ 0` such that `‖⟪Φ i, Φ j⟫_𝕜‖ = c` for all distinct indices `i ≠ j`. -/
def IsEquiangular (Φ : ι → E) : Prop :=
  IsUnitNorm Φ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = c

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsEquiangular`. -/
theorem isEquiangular_def (Φ : ι → E) :
    IsEquiangular 𝕜 Φ =
      (IsUnitNorm Φ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = c) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsEquiangular`. -/
@[grind =]
theorem isEquiangular_iff {Φ : ι → E} :
    IsEquiangular 𝕜 Φ ↔
      IsUnitNorm Φ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = c := Iff.rfl

/-- Every equiangular family is unit-norm. -/
theorem IsEquiangular.isUnitNorm {Φ : ι → E} (h : IsEquiangular 𝕜 Φ) :
    IsUnitNorm Φ := h.1

/-- Equiangularity is invariant under composition with any `𝕜`-linear isometry. -/
theorem isEquiangular_comp_linearIsometry_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (T : E →ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsEquiangular 𝕜 (fun i ↦ T (Φ i)) ↔ IsEquiangular 𝕜 Φ := by
  simp only [isEquiangular_iff, isUnitNorm_comp_linearIsometry_iff, T.inner_map_map]

/-- Equiangularity is invariant under composition with any `𝕜`-linear isometric equivalence. -/
theorem isEquiangular_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsEquiangular 𝕜 (fun i ↦ U (Φ i)) ↔ IsEquiangular 𝕜 Φ :=
  isEquiangular_comp_linearIsometry_iff U.toLinearIsometry Φ

/-- Equiangularity is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`. -/
theorem isEquiangular_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) (Φ : ι → E) :
    IsEquiangular 𝕜 (Φ ∘ σ) ↔ IsEquiangular 𝕜 Φ := by
  simp only [isEquiangular_iff, isUnitNorm_comp_equiv_iff]
  refine and_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h (σ i) (σ j) (σ.injective.ne hij)⟩
  simpa only [Function.comp_apply, σ.apply_symm_apply] using h (σ.symm i) (σ.symm j)
    (σ.symm.injective.ne hij)

end Equiangular

/-! ### Unit-Norm Frames, FUNTFs, Pairwise Coherence, and ETFs -/

section FiniteUnitNormAndCoherence

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` is a unit-norm frame over `𝕜` if it is both a frame over `𝕜`
and unit-norm. -/
def IsUnitNormFrame (Φ : ι → E) : Prop :=
  IsFrame 𝕜 Φ ∧ IsUnitNorm Φ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsUnitNormFrame`. -/
theorem isUnitNormFrame_def (Φ : ι → E) :
    IsUnitNormFrame 𝕜 Φ = (IsFrame 𝕜 Φ ∧ IsUnitNorm Φ) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsUnitNormFrame`. -/
@[simp, grind =]
theorem isUnitNormFrame_iff {Φ : ι → E} :
    IsUnitNormFrame 𝕜 Φ ↔ IsFrame 𝕜 Φ ∧ IsUnitNorm Φ := Iff.rfl

/-- Every unit-norm frame is a finite frame. -/
theorem IsUnitNormFrame.isFrame {Φ : ι → E} (h : IsUnitNormFrame 𝕜 Φ) :
    IsFrame 𝕜 Φ := h.1

/-- Every unit-norm frame is unit-norm. -/
theorem IsUnitNormFrame.isUnitNorm {Φ : ι → E} (h : IsUnitNormFrame 𝕜 Φ) :
    IsUnitNorm Φ := h.2

/-- Every unit-norm frame is equal-norm. -/
theorem IsUnitNormFrame.isEqualNorm {Φ : ι → E} (h : IsUnitNormFrame 𝕜 Φ) :
    IsEqualNorm Φ := h.isUnitNorm.isEqualNorm

end FiniteUnitNormAndCoherence

section UnitNormFrameSets

/-- The set of all `ι`-indexed unit-norm frames in `E` over `𝕜`. -/
def unitNormFrameSet (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] : Set (ι → E) :=
  {Φ | IsUnitNormFrame 𝕜 Φ}

/-- Definitional equation for `PaperLib.FiniteFrame.unitNormFrameSet`. -/
theorem unitNormFrameSet_def (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] :
    unitNormFrameSet 𝕜 ι E = {Φ | IsUnitNormFrame 𝕜 Φ} := by rfl

/-- Membership characterization for `PaperLib.FiniteFrame.unitNormFrameSet`. -/
@[simp, grind =]
theorem mem_unitNormFrameSet_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} :
    Φ ∈ unitNormFrameSet 𝕜 ι E ↔ IsUnitNormFrame 𝕜 Φ := Iff.rfl

/-- Every unit-norm frame belongs to `frameSet 𝕜 ι E`. -/
theorem unitNormFrameSet_subset_frameSet {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] :
    unitNormFrameSet 𝕜 ι E ⊆ frameSet 𝕜 ι E :=
  fun _ h ↦ h.isFrame

end UnitNormFrameSets

section FuntfAndCoherence

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` is a finite unit-norm tight frame (FUNTF) over `𝕜` if it is an
`A`-tight frame for some `A : ℝ` and unit-norm. -/
def IsUnitNormTight (Φ : ι → E) : Prop :=
  (∃ A : ℝ, IsTight 𝕜 A Φ) ∧ IsUnitNorm Φ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsUnitNormTight`. -/
theorem isUnitNormTight_def (Φ : ι → E) :
    IsUnitNormTight 𝕜 Φ = ((∃ A : ℝ, IsTight 𝕜 A Φ) ∧ IsUnitNorm Φ) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsUnitNormTight`. -/
@[grind =]
theorem isUnitNormTight_iff {Φ : ι → E} :
    IsUnitNormTight 𝕜 Φ ↔ (∃ A : ℝ, IsTight 𝕜 A Φ) ∧ IsUnitNorm Φ := Iff.rfl

/-- Every FUNTF admits a tight frame bound `A : ℝ`. -/
theorem IsUnitNormTight.exists_isTight {Φ : ι → E} (h : IsUnitNormTight 𝕜 Φ) :
    ∃ A : ℝ, IsTight 𝕜 A Φ := h.1

/-- Every FUNTF is unit-norm. -/
theorem IsUnitNormTight.isUnitNorm {Φ : ι → E} (h : IsUnitNormTight 𝕜 Φ) :
    IsUnitNorm Φ := h.2

/-- Every FUNTF is a finite frame. -/
theorem IsUnitNormTight.isFrame {Φ : ι → E} (h : IsUnitNormTight 𝕜 Φ) :
    IsFrame 𝕜 Φ := by
  obtain ⟨_, hA⟩ := h.exists_isTight
  exact hA.isFrame

/-- Every FUNTF is a unit-norm frame. -/
theorem IsUnitNormTight.isUnitNormFrame {Φ : ι → E} (h : IsUnitNormTight 𝕜 Φ) :
    IsUnitNormFrame 𝕜 Φ :=
  ⟨h.isFrame, h.isUnitNorm⟩

/-- Every FUNTF is equal-norm. -/
theorem IsUnitNormTight.isEqualNorm {Φ : ι → E} (h : IsUnitNormTight 𝕜 Φ) :
    IsEqualNorm Φ :=
  h.isUnitNorm.isEqualNorm

end FuntfAndCoherence

section FuntfSets

/-- The set of all `ι`-indexed finite unit-norm tight frames (FUNTFs) in `E` over `𝕜`. -/
def funtfSet (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] : Set (ι → E) :=
  {Φ | IsUnitNormTight 𝕜 Φ}

/-- Definitional equation for `PaperLib.FiniteFrame.funtfSet`. -/
theorem funtfSet_def (𝕜 ι E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] :
    funtfSet 𝕜 ι E = {Φ | IsUnitNormTight 𝕜 Φ} := by rfl

/-- Membership characterization for `PaperLib.FiniteFrame.funtfSet`. -/
@[simp, grind =]
theorem mem_funtfSet_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} :
    Φ ∈ funtfSet 𝕜 ι E ↔ IsUnitNormTight 𝕜 Φ := Iff.rfl

/-- Every FUNTF belongs to `unitNormFrameSet 𝕜 ι E`. -/
theorem funtfSet_subset_unitNormFrameSet {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] :
    funtfSet 𝕜 ι E ⊆ unitNormFrameSet 𝕜 ι E :=
  fun _ h ↦ h.isUnitNormFrame

end FuntfSets

section CoherenceAndETF

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The pairwise coherence `max_{i ≠ j} ‖⟪Φ i, Φ j⟫_𝕜‖` of a finite family `Φ : ι → E`, set to
`0` when `Fintype.card ι ≤ 1`. -/
def coherence (Φ : ι → E) : ℝ :=
  if h : (Finset.univ : Finset ι).offDiag.Nonempty then
    (Finset.univ : Finset ι).offDiag.sup' h fun p ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖
  else 0

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.coherence`. -/
theorem coherence_def (Φ : ι → E) :
    coherence 𝕜 Φ =
      if h : (Finset.univ : Finset ι).offDiag.Nonempty then
        (Finset.univ : Finset ι).offDiag.sup' h fun p ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖
      else 0 := by rfl

/-- On a subsingleton index type, `coherence 𝕜 Φ` is `0`. -/
theorem coherence_eq_zero_of_subsingleton [Subsingleton ι] (Φ : ι → E) :
    coherence 𝕜 Φ = 0 := by
  have hne : ¬ (Finset.univ : Finset ι).offDiag.Nonempty := by
    rintro ⟨⟨i, j⟩, hij⟩
    exact (Finset.mem_offDiag.mp hij).2.2 (Subsingleton.elim i j)
  rw [coherence_def, dite_eq_right hne]

/-- When `Fintype.card ι ≤ 1`, `coherence 𝕜 Φ` is `0`. -/
theorem coherence_eq_zero_of_card_le_one (hcard : Fintype.card ι ≤ 1) (Φ : ι → E) :
    coherence 𝕜 Φ = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact coherence_eq_zero_of_subsingleton Φ

/-- Pairwise coherence is nonnegative. -/
theorem coherence_nonneg (Φ : ι → E) : 0 ≤ coherence 𝕜 Φ := by
  by_cases h : (Finset.univ : Finset ι).offDiag.Nonempty
  · rw [coherence_def, dite_eq_left h]
    obtain ⟨p, hp⟩ := h
    exact (norm_nonneg _).trans (Finset.le_sup' (fun q : ι × ι ↦ ‖⟪Φ q.1, Φ q.2⟫_𝕜‖) hp)
  · rw [coherence_def, dite_eq_right h]

/-- Every off-diagonal inner-product modulus is bounded above by `coherence 𝕜 Φ`. -/
theorem norm_inner_le_coherence (Φ : ι → E) {i j : ι} (hij : i ≠ j) :
    ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ coherence 𝕜 Φ := by
  have hmem : (i, j) ∈ (Finset.univ : Finset ι).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hne : (Finset.univ : Finset ι).offDiag.Nonempty := ⟨(i, j), hmem⟩
  rw [coherence_def, dite_eq_left hne]
  exact Finset.le_sup' (fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) hmem

/-- For any `C ≥ 0`, `coherence 𝕜 Φ ≤ C` if and only if every off-diagonal inner-product modulus
is at most `C`. -/
theorem coherence_le_iff {Φ : ι → E} {C : ℝ} (hC : 0 ≤ C) :
    coherence 𝕜 Φ ≤ C ↔ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ C := by
  by_cases hne : (Finset.univ : Finset ι).offDiag.Nonempty
  · rw [coherence_def, dite_eq_left hne, Finset.sup'_le_iff]
    refine ⟨fun h i j hij ↦ h (i, j) (Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩),
      fun h p hp ↦ h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2⟩
  · rw [coherence_def, dite_eq_right hne]
    refine ⟨fun _ i j hij ↦ ?_, fun _ ↦ hC⟩
    exact False.elim (hne ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩)

/-- On a nontrivial finite index type, `coherence 𝕜 Φ ≤ C` holds if and only if every off-diagonal
inner-product modulus is at most `C`, without requiring `0 ≤ C`. -/
theorem coherence_le_iff_of_nontrivial [Nontrivial ι] {Φ : ι → E} {C : ℝ} :
    coherence 𝕜 Φ ≤ C ↔ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ C := by
  obtain ⟨i₀, j₀, hne0⟩ := exists_pair_ne ι
  have hne : (Finset.univ : Finset ι).offDiag.Nonempty :=
    ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ j₀, hne0⟩⟩
  rw [coherence_def, dite_eq_left hne, Finset.sup'_le_iff]
  exact ⟨fun h i j hij ↦ h (i, j) (Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩),
    fun h p hp ↦ h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2⟩

/-- On a nontrivial finite index type, `coherence 𝕜 Φ` is attained at some pair `i ≠ j`. -/
theorem exists_norm_inner_eq_coherence [Nontrivial ι] (Φ : ι → E) :
    ∃ i j : ι, i ≠ j ∧ ‖⟪Φ i, Φ j⟫_𝕜‖ = coherence 𝕜 Φ := by
  obtain ⟨i₀, j₀, hne0⟩ := exists_pair_ne ι
  have hne : (Finset.univ : Finset ι).offDiag.Nonempty :=
    ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ j₀, hne0⟩⟩
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖)
  refine ⟨i, j, (Finset.mem_offDiag.mp hij).2.2, ?_⟩
  rw [coherence_def, dite_eq_left hne]
  exact hmax.symm

/-- Every unit-norm family has pairwise coherence at most `1`. -/
theorem coherence_le_one {Φ : ι → E} (hΦ : IsUnitNorm Φ) : coherence 𝕜 Φ ≤ 1 := by
  refine (coherence_le_iff zero_le_one).mpr fun i j _ ↦ ?_
  exact (norm_inner_le_norm (Φ i) (Φ j)).trans_eq (by rw [hΦ.norm_eq i, hΦ.norm_eq j, mul_one])

/-- Pairwise coherence `coherence 𝕜` is continuous on `ι → E`. -/
theorem continuous_coherence : Continuous (coherence 𝕜 : (ι → E) → ℝ) := by
  by_cases hne : (Finset.univ : Finset ι).offDiag.Nonempty
  · have hfn : (coherence 𝕜 : (ι → E) → ℝ) =
        fun Φ ↦ (Finset.univ : Finset ι).offDiag.sup' hne fun p ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ := by
      ext Φ
      rw [coherence_def, dite_eq_left hne]
    rw [hfn]
    refine Continuous.finset_sup'_apply hne fun p _ ↦ ?_
    exact ((continuous_apply p.1).inner (continuous_apply p.2)).norm
  · have hfn : (coherence 𝕜 : (ι → E) → ℝ) = fun _ ↦ 0 := by
      ext Φ
      rw [coherence_def, dite_eq_right hne]
    rw [hfn]
    exact continuous_const

/-- Pairwise coherence is invariant under composition with any `𝕜`-linear isometry. -/
theorem coherence_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (T : E →ₗᵢ[𝕜] F) (Φ : ι → E) :
    coherence 𝕜 (fun i ↦ T (Φ i)) = coherence 𝕜 Φ := by
  simp only [coherence_def, T.inner_map_map]

/-- Pairwise coherence is invariant under composition with any `𝕜`-linear isometric equivalence. -/
theorem coherence_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    coherence 𝕜 (fun i ↦ U (Φ i)) = coherence 𝕜 Φ :=
  coherence_comp_linearIsometry U.toLinearIsometry Φ

/-- Pairwise coherence is invariant under index reparametrization along an equivalence
`σ : ι' ≃ ι`. -/
theorem coherence_comp_equiv {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    coherence 𝕜 (Φ ∘ σ) = coherence 𝕜 Φ := by
  refine le_antisymm ?_ ?_
  · refine (coherence_le_iff (coherence_nonneg Φ)).mpr fun i j hij ↦ ?_
    exact norm_inner_le_coherence Φ (σ.injective.ne hij)
  · refine (coherence_le_iff (coherence_nonneg (Φ ∘ σ))).mpr fun i j hij ↦ ?_
    have h := norm_inner_le_coherence (𝕜 := 𝕜) (Φ ∘ σ) (σ.symm.injective.ne hij)
    simpa only [Function.comp_apply, σ.apply_symm_apply] using h

/-- In an equiangular family on a finite index type, every off-diagonal inner-product modulus
equals `coherence 𝕜 Φ`. -/
theorem IsEquiangular.forall_norm_inner_eq_coherence {Φ : ι → E} (h : IsEquiangular 𝕜 Φ)
    {i j : ι} (hij : i ≠ j) : ‖⟪Φ i, Φ j⟫_𝕜‖ = coherence 𝕜 Φ := by
  obtain ⟨_, c, hc0, hc⟩ := h
  have hle : coherence 𝕜 Φ ≤ c :=
    (coherence_le_iff hc0).mpr fun a b hab ↦ (hc a b hab).le
  have hge : c ≤ coherence 𝕜 Φ :=
    (hc i j hij).symm.trans_le (norm_inner_le_coherence Φ hij)
  exact (hc i j hij).trans (le_antisymm hle hge).symm

/-- On a finite index type, `Φ` is equiangular if and only if it is unit-norm and every
off-diagonal inner-product modulus equals `coherence 𝕜 Φ`. -/
theorem isEquiangular_iff_forall_norm_inner_eq_coherence {Φ : ι → E} :
    IsEquiangular 𝕜 Φ ↔
      IsUnitNorm Φ ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = coherence 𝕜 Φ :=
  ⟨fun h ↦ ⟨h.isUnitNorm, fun _ _ hij ↦ h.forall_norm_inner_eq_coherence hij⟩,
    fun ⟨hu, hcoh⟩ ↦ ⟨hu, coherence 𝕜 Φ, coherence_nonneg Φ, hcoh⟩⟩

variable (𝕜) in
/-- A finite family `Φ : ι → E` is an equiangular tight frame (ETF) over `𝕜` if it is both a
unit-norm tight frame and equiangular. -/
def IsETF (Φ : ι → E) : Prop :=
  IsUnitNormTight 𝕜 Φ ∧ IsEquiangular 𝕜 Φ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsETF`. -/
theorem isETF_def (Φ : ι → E) :
    IsETF 𝕜 Φ = (IsUnitNormTight 𝕜 Φ ∧ IsEquiangular 𝕜 Φ) := by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsETF`. -/
@[simp, grind =]
theorem isETF_iff {Φ : ι → E} :
    IsETF 𝕜 Φ ↔ IsUnitNormTight 𝕜 Φ ∧ IsEquiangular 𝕜 Φ := Iff.rfl

/-- Every equiangular tight frame is a unit-norm tight frame. -/
theorem IsETF.isUnitNormTight {Φ : ι → E} (h : IsETF 𝕜 Φ) :
    IsUnitNormTight 𝕜 Φ := h.1

/-- Every equiangular tight frame is equiangular. -/
theorem IsETF.isEquiangular {Φ : ι → E} (h : IsETF 𝕜 Φ) :
    IsEquiangular 𝕜 Φ := h.2

/-- Every equiangular tight frame is unit-norm. -/
theorem IsETF.isUnitNorm {Φ : ι → E} (h : IsETF 𝕜 Φ) :
    IsUnitNorm Φ := h.isUnitNormTight.isUnitNorm

/-- Every equiangular tight frame is a unit-norm frame. -/
theorem IsETF.isUnitNormFrame {Φ : ι → E} (h : IsETF 𝕜 Φ) :
    IsUnitNormFrame 𝕜 Φ := h.isUnitNormTight.isUnitNormFrame

/-- Every equiangular tight frame is a finite frame. -/
theorem IsETF.isFrame {Φ : ι → E} (h : IsETF 𝕜 Φ) :
    IsFrame 𝕜 Φ := h.isUnitNormTight.isFrame

/-- A finite family is an equiangular tight frame if and only if it is tight for some `A : ℝ`
and equiangular. -/
theorem isETF_iff_isTight_and_isEquiangular {Φ : ι → E} :
    IsETF 𝕜 Φ ↔ (∃ A : ℝ, IsTight 𝕜 A Φ) ∧ IsEquiangular 𝕜 Φ :=
  ⟨fun h ↦ ⟨h.isUnitNormTight.exists_isTight, h.isEquiangular⟩,
    fun ⟨ht, heq⟩ ↦ ⟨⟨ht, heq.isUnitNorm⟩, heq⟩⟩

end CoherenceAndETF

/-! ### Spanning Bound and Frame Invariance -/

section SpanningAndInvariance

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Every finite frame `Φ : ι → E` in a finite-dimensional space satisfies
`finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem IsFrame.finrank_le_card [FiniteDimensional 𝕜 E] {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    finrank 𝕜 E ≤ Fintype.card ι := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨A, B, hAB⟩ := hΦ
  have hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
    set S := Submodule.span 𝕜 (Set.range Φ)
    by_contra hne
    have horth : Sᗮ ≠ ⊥ := by
      intro hbot
      apply hne
      have htop : S ⊔ Sᗮ = ⊤ := S.sup_orthogonal_of_hasOrthogonalProjection
      rwa [hbot, sup_bot_eq] at htop
    obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
    have hzero : ∀ i, ⟪Φ i, x⟫_𝕜 = 0 := fun i ↦
      (Submodule.mem_orthogonal S x).mp hxmem (Φ i) (Submodule.subset_span ⟨i, rfl⟩)
    have hlo := hAB.lower_bound x
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hlo
    have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos hAB.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hx0))
    linarith
  have hsurj : Function.Surjective (Fintype.linearCombination 𝕜 Φ) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hspan
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_surjective hsurj

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects frame bounds `(A, B)`.
-/
theorem hasBounds_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) {A B : ℝ} (Φ : ι → E) :
    HasBounds 𝕜 A B (fun i ↦ U (Φ i)) ↔ HasBounds 𝕜 A B Φ := by
  simp only [hasBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (U x)
    rw [U.norm_map] at hx
    simpa only [U.inner_map_map] using hx
  · have hy := h (U.symm y)
    rw [U.symm.norm_map] at hy
    have hsum : ∑ i, ‖⟪U (Φ i), y⟫_𝕜‖ ^ 2 = ∑ i, ‖⟪Φ i, U.symm y⟫_𝕜‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← U.inner_map_map (Φ i) (U.symm y), U.apply_symm_apply]
    rwa [hsum]

/-- Frame bounds `(A, B)` are invariant under index reparametrization along an equivalence
`σ : ι' ≃ ι`. -/
theorem hasBounds_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) {A B : ℝ} (Φ : ι → E) :
    HasBounds 𝕜 A B (Φ ∘ σ) ↔ HasBounds 𝕜 A B Φ := by
  simp only [hasBounds_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x ↦ ?_
  rw [Equiv.sum_comp σ fun i ↦ ‖⟪Φ i, x⟫_𝕜‖ ^ 2]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects finite frames. -/
theorem isFrame_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsFrame 𝕜 (fun i ↦ U (Φ i)) ↔ IsFrame 𝕜 Φ := by
  simp only [isFrame_iff, hasBounds_comp_linearIsometryEquiv_iff]

/-- The finite-frame property is invariant under index reparametrization along an equivalence
`σ : ι' ≃ ι`. -/
theorem isFrame_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsFrame 𝕜 (Φ ∘ σ) ↔ IsFrame 𝕜 Φ := by
  simp only [isFrame_iff, hasBounds_comp_equiv_iff]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects `A`-tight frames. -/
theorem isTight_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) {A : ℝ} (Φ : ι → E) :
    IsTight 𝕜 A (fun i ↦ U (Φ i)) ↔ IsTight 𝕜 A Φ := by
  simp only [isTight_iff_hasBounds_self, hasBounds_comp_linearIsometryEquiv_iff]

/-- `A`-tightness is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`. -/
theorem isTight_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) {A : ℝ} (Φ : ι → E) :
    IsTight 𝕜 A (Φ ∘ σ) ↔ IsTight 𝕜 A Φ := by
  simp only [isTight_iff_hasBounds_self, hasBounds_comp_equiv_iff]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects unit-norm frames. -/
theorem isUnitNormFrame_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsUnitNormFrame 𝕜 (fun i ↦ U (Φ i)) ↔ IsUnitNormFrame 𝕜 Φ := by
  rw [isUnitNormFrame_iff, isUnitNormFrame_iff, isFrame_comp_linearIsometryEquiv_iff,
    isUnitNorm_comp_linearIsometryEquiv_iff]

/-- The unit-norm frame property is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isUnitNormFrame_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsUnitNormFrame 𝕜 (Φ ∘ σ) ↔ IsUnitNormFrame 𝕜 Φ := by
  rw [isUnitNormFrame_iff, isUnitNormFrame_iff, isFrame_comp_equiv_iff,
    isUnitNorm_comp_equiv_iff]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects FUNTFs. -/
theorem isUnitNormTight_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsUnitNormTight 𝕜 (fun i ↦ U (Φ i)) ↔ IsUnitNormTight 𝕜 Φ := by
  simp only [isUnitNormTight_iff, isTight_comp_linearIsometryEquiv_iff,
    isUnitNorm_comp_linearIsometryEquiv_iff]

/-- The FUNTF property is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isUnitNormTight_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsUnitNormTight 𝕜 (Φ ∘ σ) ↔ IsUnitNormTight 𝕜 Φ := by
  simp only [isUnitNormTight_iff, isTight_comp_equiv_iff, isUnitNorm_comp_equiv_iff]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects ETFs. -/
theorem isETF_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsETF 𝕜 (fun i ↦ U (Φ i)) ↔ IsETF 𝕜 Φ := by
  rw [isETF_iff, isETF_iff, isUnitNormTight_comp_linearIsometryEquiv_iff,
    isEquiangular_comp_linearIsometryEquiv_iff]

/-- The ETF property is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isETF_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsETF 𝕜 (Φ ∘ σ) ↔ IsETF 𝕜 Φ := by
  rw [isETF_iff, isETF_iff, isUnitNormTight_comp_equiv_iff, isEquiangular_comp_equiv_iff]

end SpanningAndInvariance

/-! ### Frame-Operator and Gram-Matrix Trace Identities -/

section TraceIdentities

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Basis trace of the frame operator: `∑ k, ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 = ∑ i, ‖Φ i‖ ^ 2`. -/
theorem sum_inner_basis_frameOp_basis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ : ι → E) :
    ∑ k, ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 = ∑ i, ((‖Φ i‖ ^ 2 : ℝ) : 𝕜) := by
  simp_rw [inner_frameOp_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ k, ⟪b k, Φ i⟫_𝕜 * ⟪Φ i, b k⟫_𝕜
      = ∑ k, ⟪Φ i, b k⟫_𝕜 * ⟪b k, Φ i⟫_𝕜 := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = ⟪Φ i, Φ i⟫_𝕜 := b.sum_inner_mul_inner (Φ i) (Φ i)
    _ = ((‖Φ i‖ ^ 2 : ℝ) : 𝕜) :=
        (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (Φ i)).trans (RCLike.ofReal_pow ‖Φ i‖ 2).symm

/-- Real-part basis trace of the frame operator:
`∑ k, RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 = ∑ i, ‖Φ i‖ ^ 2`. -/
theorem sum_re_inner_basis_frameOp_basis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ : ι → E) :
    ∑ k, RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 = ∑ i, ‖Φ i‖ ^ 2 := by
  rw [← map_sum, sum_inner_basis_frameOp_basis, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact RCLike.ofReal_re (‖Φ i‖ ^ 2)

/-- Trace of the Gram matrix: `(Matrix.gram 𝕜 Φ).trace = ∑ i, ‖Φ i‖ ^ 2`. -/
theorem trace_gram_eq_sum_norm_sq (Φ : ι → E) :
    (Matrix.gram 𝕜 Φ).trace = ∑ i, ((‖Φ i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.gram_apply]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (Φ i)).trans (RCLike.ofReal_pow ‖Φ i‖ 2).symm

/-- Squared Hilbert--Schmidt norm of the frame operator over an orthonormal basis:
`∑ k, ‖frameOp 𝕜 Φ (b k)‖ ^ 2 = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2`. -/
theorem sum_norm_frameOp_basis_sq {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ 𝕜 E)
    (Φ : ι → E) :
    ∑ k, ‖frameOp 𝕜 Φ (b k)‖ ^ 2 = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by
  have hterm : ∀ k : κ, ‖frameOp 𝕜 Φ (b k)‖ ^ 2 =
      RCLike.re (∑ i, ∑ j, ⟪Φ j, b k⟫_𝕜 * ⟪b k, Φ i⟫_𝕜 * ⟪Φ i, Φ j⟫_𝕜) := fun k ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (frameOp 𝕜 Φ (b k))]
    congr 1
    rw [frameOp_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  simp_rw [hterm, ← map_sum]
  have hsum : (∑ k, ∑ i, ∑ j, ⟪Φ j, b k⟫_𝕜 * ⟪b k, Φ i⟫_𝕜 * ⟪Φ i, Φ j⟫_𝕜) =
      ∑ i, ∑ j, ((‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, b.sum_inner_mul_inner (Φ j) (Φ i), ← inner_conj_symm (Φ j) (Φ i),
      RCLike.conj_mul, ← RCLike.ofReal_pow]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact RCLike.ofReal_re (‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2)

/-- Trace of the squared Gram matrix:
`(Matrix.gram 𝕜 Φ * Matrix.gram 𝕜 Φ).trace = ∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2`. -/
theorem trace_gram_sq_eq_sum_norm_inner_sq (Φ : ι → E) :
    (Matrix.gram 𝕜 Φ * Matrix.gram 𝕜 Φ).trace = ∑ i, ∑ j, ((‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.gram_apply, Matrix.gram_apply, mul_comm, ← inner_conj_symm (Φ j) (Φ i),
    RCLike.conj_mul, ← RCLike.ofReal_pow]

/-- Squared Hilbert--Schmidt discrepancy of `frameOp 𝕜 Φ - c • 1` expanded via Gram traces. -/
theorem sum_norm_frameOp_sub_smul_sq [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (c : ℝ) :
    ∑ k, ‖(frameOp 𝕜 Φ - c • (1 : E →L[𝕜] E)) (b k)‖ ^ 2 =
      (∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2) - 2 * c * (∑ i, ‖Φ i‖ ^ 2) +
        (Fintype.card κ : ℝ) * c ^ 2 := by
  have hsmul : c • (1 : E →L[𝕜] E) = (c : 𝕜) • (1 : E →L[𝕜] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  have hterm : ∀ k : κ, ‖(frameOp 𝕜 Φ - c • (1 : E →L[𝕜] E)) (b k)‖ ^ 2 =
      ‖frameOp 𝕜 Φ (b k)‖ ^ 2 -
        2 * c * RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 + c ^ 2 := fun k ↦ by
    rw [sub_apply, hsmul, smul_apply, one_apply_eq_self, norm_sub_sq (𝕜 := 𝕜), inner_smul_right,
      RCLike.re_ofReal_mul, inner_re_symm, norm_smul, RCLike.norm_ofReal,
      b.orthonormal.norm_eq_one k, mul_one, sq_abs]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_norm_frameOp_basis_sq b Φ, sum_re_inner_basis_frameOp_basis b Φ]

/-- The squared Hilbert--Schmidt discrepancy `∑ k, ‖(frameOp 𝕜 Φ - c • 1) (b k)‖ ^ 2` vanishes
if and only if `frameOp 𝕜 Φ = c • 1`. -/
theorem sum_norm_frameOp_sub_smul_sq_eq_zero_iff [SMul ℝ (E →L[𝕜] E)] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) (c : ℝ) :
    (∑ k, ‖(frameOp 𝕜 Φ - c • (1 : E →L[𝕜] E)) (b k)‖ ^ 2 = 0) ↔
      frameOp 𝕜 Φ = c • (1 : E →L[𝕜] E) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hzero : ∀ k : κ, frameOp 𝕜 Φ (b k) = (c • (1 : E →L[𝕜] E)) (b k) := fun k ↦ by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h k (Finset.mem_univ k)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))
  exact ContinuousLinearMap.coe_injective (b.toBasis.ext hzero)

end TraceIdentities

/-! ### Trace Bound Formula for Unit-Norm Tight Frames -/

section FuntfTrace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  [FiniteDimensional 𝕜 E]

/-- In a positive-dimensional finite-dimensional space, any tight frame bound `A` of a FUNTF
`Φ : ι → E` necessarily equals `(Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)`. -/
theorem IsUnitNormTight.tight_eq_card_div_finrank (hd : 0 < finrank 𝕜 E) {Φ : ι → E} {A : ℝ}
    (hΦ : IsUnitNormTight 𝕜 Φ) (hA : IsTight 𝕜 A Φ) :
    A = (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) := by
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := stdOrthonormalBasis 𝕜 E
  have htr1 : ∑ k : Fin (finrank 𝕜 E), RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 =
      (Fintype.card ι : ℝ) := by
    rw [sum_re_inner_basis_frameOp_basis b Φ]
    simp_rw [hΦ.isUnitNorm.norm_sq_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have htr2 : ∑ k : Fin (finrank 𝕜 E), RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 =
      (finrank 𝕜 E : ℝ) * A := by
    have hk : ∀ k : Fin (finrank 𝕜 E), RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 = A := fun k ↦ by
      rw [inner_re_symm, re_inner_frameOp_self, hA.sum_norm_inner_sq (b k),
        b.orthonormal.norm_eq_one k, one_pow, mul_one]
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr hd
  exact (eq_div_iff hd_pos.ne').mpr (by rw [mul_comm, ← htr2, htr1])

/-- In a positive-dimensional finite-dimensional space, every FUNTF `Φ : ι → E` is tight with
frame constant `(Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)`. -/
theorem IsUnitNormTight.isTight_card_div_finrank (hd : 0 < finrank 𝕜 E) {Φ : ι → E}
    (hΦ : IsUnitNormTight 𝕜 Φ) :
    IsTight 𝕜 ((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)) Φ := by
  obtain ⟨A, hA⟩ := hΦ.exists_isTight
  rwa [← hΦ.tight_eq_card_div_finrank hd hA]

/-- Every FUNTF `Φ : ι → E` in a finite-dimensional space satisfies `finrank 𝕜 E ≤ Fintype.card ι`.
-/
theorem IsUnitNormTight.finrank_le_card {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ) :
    finrank 𝕜 E ≤ Fintype.card ι :=
  IsFrame.finrank_le_card hΦ.isFrame

/-- For every FUNTF `Φ : ι → E` in a positive-dimensional finite-dimensional space and every
`i : ι`, `∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)`. -/
theorem IsUnitNormTight.sum_norm_inner_sq_eq_card_div_finrank (hd : 0 < finrank 𝕜 E) {Φ : ι → E}
    (hΦ : IsUnitNormTight 𝕜 Φ) (i : ι) :
    ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) := by
  have ht := (hΦ.isTight_card_div_finrank hd).sum_norm_inner_sq (Φ i)
  rw [hΦ.isUnitNorm.norm_sq_eq_one i, mul_one] at ht
  calc ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2
      = ∑ j, ‖⟪Φ j, Φ i⟫_𝕜‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
    _ = (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) := ht

/-- Any FUNTF `Φ : ι → E` whose cardinality equals `finrank 𝕜 E` is an orthonormal family in `E`.
-/
theorem IsUnitNormTight.orthonormal_of_card_eq_finrank {Φ : ι → E} (hΦ : IsUnitNormTight 𝕜 Φ)
    (hcard : Fintype.card ι = finrank 𝕜 E) :
    Orthonormal 𝕜 Φ := by
  classical
  refine ⟨hΦ.isUnitNorm.norm_eq, fun {i j} hij ↦ ?_⟩
  have hd : 0 < finrank 𝕜 E := by
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hsum := hΦ.sum_norm_inner_sq_eq_card_div_finrank hd i
  have hd_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr hd
  rw [hcard, div_self hd_pos.ne'] at hsum
  have hsplit : ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 + ∑ k ∈ Finset.univ.erase i, ‖⟪Φ i, Φ k⟫_𝕜‖ ^ 2 = 1 := by
    rwa [Finset.add_sum_erase Finset.univ (fun k ↦ ‖⟪Φ i, Φ k⟫_𝕜‖ ^ 2) (Finset.mem_univ i)]
  have hdiag : ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      hΦ.isUnitNorm.norm_eq i, one_pow, one_pow]
  have hoff : ∑ k ∈ Finset.univ.erase i, ‖⟪Φ i, Φ k⟫_𝕜‖ ^ 2 = 0 := by linarith
  have hj : ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hoff j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

end FuntfTrace

end PaperLib.FiniteFrame
