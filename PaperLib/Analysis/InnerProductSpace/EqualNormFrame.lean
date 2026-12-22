module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame

/-!
# Equal-Norm Frames, Trace Laws, Han--Larson Projections, and Schur--Horn Bounds

Finite-indexed equal-norm frames and equal-norm Parseval frames in inner product spaces over `𝕜`
(`[RCLike 𝕜]`), isometric/unitary and permutation invariance, the analysis-map isometry bridge,
the Parseval trace squared-norm law, the Han--Larson orthogonal-projection realization and
complementary-projection equal-norm duality, the Schur--Horn sub-collection rank bound, pairwise
linear independence for `‖Φ i‖ ^ 2 + ‖Φ j‖ ^ 2 > 1`, and concrete `EuclideanSpace ℝ (Fin 2)`
witnesses.

## Main declarations & source correspondence

* `def:equal-norm-frame`:
  `FiniteFrame.IsEqualNorm`, `FiniteFrame.isEqualNorm_def`, `FiniteFrame.isEqualNorm_iff`,
  `FiniteFrame.IsEqualNorm.norm_eq`, `FiniteFrame.isEqualNorm_iff_norm_sq`,
  `FiniteFrame.isEqualNorm_iff_exists_norm_eq`, `FiniteFrame.IsEqualNormParseval`,
  `FiniteFrame.isEqualNormParseval_def`, `FiniteFrame.isEqualNormParseval_iff`,
  `FiniteFrame.IsEqualNormParseval.isParseval`, `FiniteFrame.IsEqualNormParseval.isEqualNorm`,
  `FiniteFrame.IsEqualNormParseval.isFrame`.
* `prop:equal-norm-invariance`:
  `FiniteFrame.isEqualNorm_comp_linearIsometry_iff`, `FiniteFrame.isEqualNorm_comp_unitary_iff`,
  `FiniteFrame.isParseval_comp_linearIsometryEquiv_iff`,
  `FiniteFrame.isEqualNormParseval_comp_linearIsometryEquiv_iff`,
  `FiniteFrame.isParseval_comp_unitary_iff`, `FiniteFrame.isEqualNormParseval_comp_unitary_iff`,
  `FiniteFrame.frameOp_comp_linearIsometryEquiv`, `FiniteFrame.frameOp_comp_unitary`,
  `FiniteFrame.isEqualNorm_comp_equiv_iff`, `FiniteFrame.isParseval_comp_equiv_iff`,
  `FiniteFrame.isEqualNormParseval_comp_equiv_iff`.
* `thm:parseval-trace-norm-law`:
  `FiniteFrame.isParseval_iff_norm_analysisMap_eq`,
  `FiniteFrame.isParseval_iff_inner_analysisMap_eq`,
  `FiniteFrame.IsParseval.analysisIsometry`,
  `FiniteFrame.analysisIsometry_apply`,
  `FiniteFrame.IsParseval.sum_norm_sq_eq_finrank`,
  `FiniteFrame.IsEqualNormParseval.card_mul_norm_sq_eq_finrank`,
  `FiniteFrame.IsEqualNormParseval.norm_sq_eq_finrank_div_card`,
  `FiniteFrame.IsEqualNormParseval.ne_zero_of_finrank_pos`.
* `thm:han-larson-projection`:
  `FiniteFrame.projFrame`, `FiniteFrame.projFrame_def`, `FiniteFrame.projFrame_apply`,
  `FiniteFrame.coe_projFrame`, `FiniteFrame.norm_projFrame_sq`,
  `FiniteFrame.norm_projFrame_sq_eq_re_inner_starProjection`,
  `FiniteFrame.isParseval_projFrame`,
  `FiniteFrame.isEqualNorm_projFrame_iff_forall_norm_sq_eq`,
  `FiniteFrame.norm_starProjection_orthogonal_single_sq`,
  `FiniteFrame.isEqualNorm_projFrame_orthogonal_iff`,
  `FiniteFrame.norm_projFrame_orthogonal_sq_of_isEqualNorm`.
* `thm:schur-horn-rank-bound`:
  `FiniteFrame.IsParseval.sum_norm_sq_le_finrank_span`,
  `FiniteFrame.IsEqualNormParseval.card_mul_finrank_le_finrank_span_mul_card`,
  `FiniteFrame.IsEqualNormParseval.card_mul_finrank_div_card_le_finrank_span`.
* `thm:pairwise-linear-independent`:
  `FiniteFrame.IsParseval.linearIndependent_pair_of_one_lt_add_norm_sq`,
  `FiniteFrame.IsEqualNormParseval.linearIndependent_pair_of_card_lt_two_mul_finrank`.
* `prop:equal-norm-witnesses`:
  `FiniteFrame.mercedesBenzParsevalFrameFinTwo`, `FiniteFrame.splitParsevalFrameFinTwo`,
  `FiniteFrame.tightNonParsevalFrameFinTwo`,
  `FiniteFrame.isEqualNormParseval_mercedesBenzParsevalFrameFinTwo`,
  `FiniteFrame.isParseval_splitParsevalFrameFinTwo`,
  `FiniteFrame.not_isEqualNorm_splitParsevalFrameFinTwo`,
  `FiniteFrame.isEqualNorm_tightNonParsevalFrameFinTwo`,
  `FiniteFrame.isTight_tightNonParsevalFrameFinTwo`,
  `FiniteFrame.not_isEqualNormParseval_tightNonParsevalFrameFinTwo`.

## References

* Peter G. Casazza, Ian Campbell, Tin T. Tran, *The core of a Grassmannian frame*,
  arXiv:2202.07062 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace FiniteFrame

/-! ### Equal-Norm and Equal-Norm Parseval Predicates -/

section EqualNormPredicates

variable {E ι : Type*} [NormedAddCommGroup E]

/-- A family `Φ : ι → E` is equal-norm if all its vectors have the same norm. -/
def IsEqualNorm (Φ : ι → E) : Prop :=
  ∀ i j : ι, ‖Φ i‖ = ‖Φ j‖

/-- Definitional equation for `FiniteFrame.IsEqualNorm`. -/
theorem isEqualNorm_def (Φ : ι → E) :
    IsEqualNorm Φ = (∀ i j : ι, ‖Φ i‖ = ‖Φ j‖) := rfl

/-- Characterization of `FiniteFrame.IsEqualNorm`. -/
@[simp, grind =]
theorem isEqualNorm_iff {Φ : ι → E} :
    IsEqualNorm Φ ↔ ∀ i j : ι, ‖Φ i‖ = ‖Φ j‖ := Iff.rfl

/-- Any two vectors in an equal-norm family have equal norms. -/
theorem IsEqualNorm.norm_eq {Φ : ι → E} (h : IsEqualNorm Φ) (i j : ι) :
    ‖Φ i‖ = ‖Φ j‖ := h i j

/-- Equivalent squared-norm characterization of `FiniteFrame.IsEqualNorm`. -/
theorem isEqualNorm_iff_norm_sq {Φ : ι → E} :
    IsEqualNorm Φ ↔ ∀ i j : ι, ‖Φ i‖ ^ 2 = ‖Φ j‖ ^ 2 := by
  simp only [isEqualNorm_iff]
  refine ⟨fun h i j ↦ congrArg (· ^ 2) (h i j), fun h i j ↦ ?_⟩
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h i j)

/-- A family `Φ` is equal-norm if and only if there is a constant `r ≥ 0` with `‖Φ i‖ = r` for
all `i`. -/
theorem isEqualNorm_iff_exists_norm_eq [Nonempty ι] {Φ : ι → E} :
    IsEqualNorm Φ ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ i : ι, ‖Φ i‖ = r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hr⟩ i j ↦ (hr i).trans (hr j).symm⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨‖Φ i₀‖, norm_nonneg _, fun i ↦ h i i₀⟩

end EqualNormPredicates

section EqualNormParsevalPredicates

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` is an equal-norm Parseval frame over `𝕜` if it is both a Parseval
frame over `𝕜` and equal-norm. -/
def IsEqualNormParseval (Φ : ι → E) : Prop :=
  IsParseval 𝕜 Φ ∧ IsEqualNorm Φ

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsEqualNormParseval`. -/
theorem isEqualNormParseval_def (Φ : ι → E) :
    IsEqualNormParseval 𝕜 Φ = (IsParseval 𝕜 Φ ∧ IsEqualNorm Φ) := rfl

/-- Characterization of `FiniteFrame.IsEqualNormParseval`. -/
@[simp, grind =]
theorem isEqualNormParseval_iff {Φ : ι → E} :
    IsEqualNormParseval 𝕜 Φ ↔ IsParseval 𝕜 Φ ∧ IsEqualNorm Φ := Iff.rfl

/-- An equal-norm Parseval frame is a Parseval frame. -/
theorem IsEqualNormParseval.isParseval {Φ : ι → E} (h : IsEqualNormParseval 𝕜 Φ) :
    IsParseval 𝕜 Φ := h.1

/-- An equal-norm Parseval frame is equal-norm. -/
theorem IsEqualNormParseval.isEqualNorm {Φ : ι → E} (h : IsEqualNormParseval 𝕜 Φ) :
    IsEqualNorm Φ := h.2

/-- Every equal-norm Parseval frame is a finite frame. -/
theorem IsEqualNormParseval.isFrame {Φ : ι → E} (h : IsEqualNormParseval 𝕜 Φ) :
    IsFrame 𝕜 Φ := h.isParseval.isFrame

end EqualNormParsevalPredicates

/-! ### Isometric, Unitary, and Permutation Invariance -/

section Invariance

variable {𝕜 E F ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Equal-normness is invariant under composition with any `𝕜`-linear isometry. -/
theorem isEqualNorm_comp_linearIsometry_iff (T : E →ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsEqualNorm (fun i ↦ T (Φ i)) ↔ IsEqualNorm Φ := by
  simp only [isEqualNorm_iff, T.norm_map]

/-- Equal-normness is invariant under any unitary operator on a complete Hilbert space. -/
theorem isEqualNorm_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (Φ : ι → E) :
    IsEqualNorm (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsEqualNorm Φ := by
  simp only [isEqualNorm_iff, Unitary.norm_map]

/-- Equal-normness is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`.
-/
theorem isEqualNorm_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsEqualNorm (Φ ∘ σ) ↔ IsEqualNorm Φ := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h (σ i) (σ j)⟩
  simpa using h (σ.symm i) (σ.symm j)

section FintypeInvariance

variable [Fintype ι] [Fintype ι']

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects the Parseval frame
property. -/
theorem isParseval_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsParseval 𝕜 (fun i ↦ U (Φ i)) ↔ IsParseval 𝕜 Φ := by
  simp only [isParseval_iff]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (U x)
    rw [U.norm_map] at hx
    refine Eq.trans ?_ hx
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [U.inner_map_map]
  · have hy := h (U.symm y)
    rw [U.symm.norm_map] at hy
    refine Eq.trans ?_ hy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← U.inner_map_map (Φ i) (U.symm y), U.apply_symm_apply]

/-- A linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F` preserves and reflects equal-norm Parseval
frames. -/
theorem isEqualNormParseval_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsEqualNormParseval 𝕜 (fun i ↦ U (Φ i)) ↔ IsEqualNormParseval 𝕜 Φ := by
  rw [isEqualNormParseval_iff, isEqualNormParseval_iff,
    isParseval_comp_linearIsometryEquiv_iff U Φ]
  exact and_congr_right fun _ ↦ isEqualNorm_comp_linearIsometry_iff U.toLinearIsometry Φ

/-- Conjugation of the continuous frame operator under a linear isometric equivalence
`U : E ≃ₗᵢ[𝕜] F`: `S_{U ∘ Φ} = U ∘ S_Φ ∘ U⁻¹`. -/
theorem frameOp_comp_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    frameOp 𝕜 (fun i ↦ U (Φ i)) =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L frameOp 𝕜 Φ ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext y
  simp only [frameOp_apply, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [U.inner_map_eq_flip]
  rfl

/-- A unitary operator `U` on a complete Hilbert space preserves and reflects Parseval frames. -/
theorem isParseval_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (Φ : ι → E) :
    IsParseval 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsParseval 𝕜 Φ :=
  isParseval_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ

/-- A unitary operator `U` on a complete Hilbert space preserves and reflects equal-norm Parseval
frames. -/
theorem isEqualNormParseval_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E))
    (Φ : ι → E) :
    IsEqualNormParseval 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsEqualNormParseval 𝕜 Φ :=
  isEqualNormParseval_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ

/-- Frame operator transformation under a unitary operator `U` on a complete Hilbert space:
`S_{U ∘ Φ} = U ∘ S_Φ ∘ U*`. -/
theorem frameOp_comp_unitary [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (Φ : ι → E) :
    frameOp 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) =
      (U : E →L[𝕜] E) ∘L frameOp 𝕜 Φ ∘L (U : E →L[𝕜] E).adjoint :=
  frameOp_map_clm (U : E →L[𝕜] E) Φ

/-- The Parseval property is invariant under index reparametrization along an equivalence
`σ : ι' ≃ ι`. -/
theorem isParseval_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsParseval 𝕜 (Φ ∘ σ) ↔ IsParseval 𝕜 Φ := by
  simp only [isParseval_iff, Function.comp_apply]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← Equiv.sum_comp σ (fun i ↦ ‖⟪Φ i, x⟫_𝕜‖ ^ 2)]
    exact h x
  · rw [Equiv.sum_comp σ (fun i ↦ ‖⟪Φ i, x⟫_𝕜‖ ^ 2)]
    exact h x

/-- The equal-norm Parseval property is invariant under index reparametrization along an
equivalence `σ : ι' ≃ ι`. -/
theorem isEqualNormParseval_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsEqualNormParseval 𝕜 (Φ ∘ σ) ↔ IsEqualNormParseval 𝕜 Φ := by
  rw [isEqualNormParseval_iff, isEqualNormParseval_iff,
    isParseval_comp_equiv_iff σ Φ, isEqualNorm_comp_equiv_iff σ Φ]

end FintypeInvariance

end Invariance

/-! ### Analysis Isometry Bridge and Trace Squared-Norm Law -/

section AnalysisAndTrace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- A finite family `Φ` is a Parseval frame over `𝕜` if and only if its `TauCeti` analysis map
preserves norms: `∀ x, ‖TauCeti.analysisMap 𝕜 Φ x‖ = ‖x‖`. -/
theorem isParseval_iff_norm_analysisMap_eq (Φ : ι → E) :
    IsParseval 𝕜 Φ ↔ ∀ x : E, ‖TauCeti.analysisMap 𝕜 Φ x‖ = ‖x‖ := by
  simp only [isParseval_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hsq : ‖TauCeti.analysisMap 𝕜 Φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [TauCeti.norm_analysisMap_sq, h x]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  · rw [← TauCeti.norm_analysisMap_sq, h x]

/-- A finite family `Φ` is a Parseval frame over `𝕜` if and only if its `TauCeti` analysis map
preserves inner products:
`∀ x y, ⟪TauCeti.analysisMap 𝕜 Φ x, TauCeti.analysisMap 𝕜 Φ y⟫_𝕜 = ⟪x, y⟫_𝕜`. -/
theorem isParseval_iff_inner_analysisMap_eq (Φ : ι → E) :
    IsParseval 𝕜 Φ ↔
      ∀ x y : E, ⟪TauCeti.analysisMap 𝕜 Φ x, TauCeti.analysisMap 𝕜 Φ y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [isParseval_iff_norm_analysisMap_eq,
    LinearMap.norm_map_iff_inner_map_map (TauCeti.analysisMap 𝕜 Φ)]

/-- The canonical linear isometry `E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι` induced by the analysis map of
a Parseval frame `Φ`. -/
def IsParseval.analysisIsometry {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
  (TauCeti.analysisMap 𝕜 Φ).isometryOfInner ((isParseval_iff_inner_analysisMap_eq Φ).mp hΦ)

/-- Component evaluation of `IsParseval.analysisIsometry`. -/
@[simp, grind =]
theorem analysisIsometry_apply {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) (x : E) (i : ι) :
    hΦ.analysisIsometry x i = ⟪Φ i, x⟫_𝕜 := by
  change (TauCeti.analysisMap 𝕜 Φ x) i = ⟪Φ i, x⟫_𝕜
  exact TauCeti.analysisMap_apply Φ x i

section FiniteDimensionalTrace

variable [FiniteDimensional 𝕜 E]

/-- **Trace squared-norm law for Parseval frames.** In a finite-dimensional inner product space
`E`, the squared norms of the vectors of any Parseval frame sum to `finrank 𝕜 E`. -/
theorem IsParseval.sum_norm_sq_eq_finrank {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ) :
    ∑ i : ι, ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) := by
  classical
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := stdOrthonormalBasis 𝕜 E
  have hexpand : ∀ i : ι, ‖Φ i‖ ^ 2 = ∑ j : Fin (finrank 𝕜 E), ‖⟪Φ i, b j⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [← b.sum_sq_norm_inner_right (Φ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_inner_symm]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hrow : ∀ j : Fin (finrank 𝕜 E),
      ∑ i : ι, ‖⟪Φ i, b j⟫_𝕜‖ ^ 2 = (1 : ℝ) := fun j ↦ by
    rw [isParseval_iff.mp hΦ (b j), b.orthonormal.norm_eq_one j, one_pow]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- In a finite-dimensional inner product space, any equal-norm Parseval frame `Φ : ι → E`
satisfies `(Fintype.card ι : ℝ) * ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ)` for every `i : ι`. -/
theorem IsEqualNormParseval.card_mul_norm_sq_eq_finrank {Φ : ι → E}
    (hΦ : IsEqualNormParseval 𝕜 Φ) (i : ι) :
    (Fintype.card ι : ℝ) * ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) := by
  have hconst : ∀ j : ι, ‖Φ j‖ ^ 2 = ‖Φ i‖ ^ 2 := fun j ↦ by
    rw [hΦ.isEqualNorm.norm_eq j i]
  calc
    (Fintype.card ι : ℝ) * ‖Φ i‖ ^ 2
        = ∑ _ : ι, ‖Φ i‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ j : ι, ‖Φ j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ (hconst j).symm
    _ = (finrank 𝕜 E : ℝ) := hΦ.isParseval.sum_norm_sq_eq_finrank

/-- For an equal-norm Parseval frame on a nonempty index set `ι`, every frame vector has squared
norm `(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`. -/
theorem IsEqualNormParseval.norm_sq_eq_finrank_div_card [Nonempty ι] {Φ : ι → E}
    (hΦ : IsEqualNormParseval 𝕜 Φ) (i : ι) :
    ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact eq_div_of_mul_eq hcard.ne' (by
    rw [mul_comm]
    exact hΦ.card_mul_norm_sq_eq_finrank i)

/-- Every vector of an equal-norm Parseval frame in a positive-dimensional space is nonzero. -/
theorem IsEqualNormParseval.ne_zero_of_finrank_pos {Φ : ι → E}
    (hΦ : IsEqualNormParseval 𝕜 Φ) (hd : 0 < finrank 𝕜 E) (i : ι) :
    Φ i ≠ 0 := by
  have hne : Nonempty ι := ⟨i⟩
  have hsq : 0 < ‖Φ i‖ ^ 2 := by
    rw [hΦ.norm_sq_eq_finrank_div_card i]
    exact div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr Fintype.card_pos)
  intro h0
  rw [h0, norm_zero, sq, mul_zero] at hsq
  exact lt_irrefl 0 hsq

end FiniteDimensionalTrace

end AnalysisAndTrace

/-! ### Han--Larson Orthogonal-Projection Realization and Complementary Duality -/

section HanLarsonProjection

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The Han--Larson projected frame `i ↦ W.orthogonalProjectionOnto (EuclideanSpace.single i 1)`
in a subspace `W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)` admitting orthogonal projection. -/
def projFrame (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection] (i : ι) : W :=
  W.orthogonalProjectionOnto (EuclideanSpace.single i (1 : 𝕜))

/-- Definitional equation for `FiniteFrame.projFrame`. -/
theorem projFrame_def (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection] :
    projFrame W = fun i : ι ↦ W.orthogonalProjectionOnto (EuclideanSpace.single i (1 : 𝕜)) := rfl

/-- Evaluation of `FiniteFrame.projFrame` at `i : ι`. -/
@[simp, grind =]
theorem projFrame_apply (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection]
    (i : ι) :
    projFrame W i = W.orthogonalProjectionOnto (EuclideanSpace.single i (1 : 𝕜)) := rfl

/-- Coercion of `projFrame W i` to the ambient space `EuclideanSpace 𝕜 ι` equals
`W.starProjection (EuclideanSpace.single i 1)`. -/
@[simp]
theorem coe_projFrame (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection]
    (i : ι) :
    (projFrame W i : EuclideanSpace 𝕜 ι) = W.starProjection (EuclideanSpace.single i (1 : 𝕜)) :=
  rfl

/-- Squared norm of `projFrame W i` equals `‖W.starProjection (EuclideanSpace.single i 1)‖ ^ 2`.
-/
theorem norm_projFrame_sq (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection]
    (i : ι) :
    ‖projFrame W i‖ ^ 2 = ‖W.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by
  rw [← coe_projFrame W i]
  rfl

/-- Squared norm of `projFrame W i` expressed as the real-part diagonal entry
`RCLike.re ⟪EuclideanSpace.single i 1, W.starProjection (EuclideanSpace.single i 1)⟫_𝕜`. -/
theorem norm_projFrame_sq_eq_re_inner_starProjection (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι))
    [W.HasOrthogonalProjection] (i : ι) :
    ‖projFrame W i‖ ^ 2 =
      RCLike.re ⟪EuclideanSpace.single i (1 : 𝕜),
        W.starProjection (EuclideanSpace.single i (1 : 𝕜))⟫_𝕜 := by
  rw [norm_projFrame_sq, ← W.coe_orthogonalProjectionOnto_apply]
  change ‖W.orthogonalProjectionOnto (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 = _
  rw [← Submodule.re_inner_starProjection_eq_normSq W, inner_re_symm]
  rfl

/-- **Han--Larson realization theorem.** Orthogonally projecting the standard orthonormal basis
`EuclideanSpace.single i 1` onto any subspace `W` (with orthogonal projection) yields a Parseval
frame `projFrame W` for `W`. -/
theorem isParseval_projFrame (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection] :
    IsParseval 𝕜 (projFrame W) := by
  intro w
  have hinner : ∀ i : ι, ⟪projFrame W i, w⟫_𝕜 = (w : EuclideanSpace 𝕜 ι) i := fun i ↦ by
    rw [projFrame_apply, ← inner_conj_symm,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w,
      EuclideanSpace.inner_single_right, one_mul]
    exact starRingEnd_self_apply _
  simp_rw [hinner]
  rw [← EuclideanSpace.norm_sq_eq]
  rfl

/-- Over a nonempty finite index set `ι`, `projFrame W` is equal-norm if and only if every
diagonal projection entry `‖W.starProjection (EuclideanSpace.single i 1)‖ ^ 2` equals
`(finrank 𝕜 W : ℝ) / (Fintype.card ι : ℝ)`. -/
theorem isEqualNorm_projFrame_iff_forall_norm_sq_eq [Nonempty ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection] :
    IsEqualNorm (projFrame W) ↔
      ∀ i : ι, ‖W.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 =
        (finrank 𝕜 W : ℝ) / (Fintype.card ι : ℝ) := by
  refine ⟨fun heq i ↦ ?_, fun hconst ↦ ?_⟩
  · have hEP : IsEqualNormParseval 𝕜 (projFrame W) := ⟨isParseval_projFrame W, heq⟩
    rw [← norm_projFrame_sq W i]
    exact hEP.norm_sq_eq_finrank_div_card i
  · rw [isEqualNorm_iff_norm_sq]
    intro i j
    rw [norm_projFrame_sq W i, norm_projFrame_sq W j, hconst i, hconst j]

/-- **Complementary projection squared-norm identity.** For every subspace
`W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)` with orthogonal projection and every `i : ι`,
`‖Wᗮ.starProjection (EuclideanSpace.single i 1)‖ ^ 2 =
  1 - ‖W.starProjection (EuclideanSpace.single i 1)‖ ^ 2`. -/
theorem norm_starProjection_orthogonal_single_sq (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι))
    [W.HasOrthogonalProjection] (i : ι) :
    ‖Wᗮ.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 =
      1 - ‖W.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by
  have hpyth := W.norm_sq_eq_add_norm_sq_starProjection (EuclideanSpace.single i (1 : 𝕜))
  have he : ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := ι)).norm_eq_one i
  rw [he, one_pow] at hpyth
  linarith

/-- **Complementary Han--Larson equal-norm duality.** The projected Parseval frame on `W` is
equal-norm if and only if the projected Parseval frame on `Wᗮ` is equal-norm. -/
theorem isEqualNorm_projFrame_orthogonal_iff (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι))
    [W.HasOrthogonalProjection] :
    IsEqualNorm (projFrame W) ↔ IsEqualNorm (projFrame Wᗮ) := by
  simp only [isEqualNorm_iff_norm_sq, norm_projFrame_sq,
    norm_starProjection_orthogonal_single_sq W]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rw [h i j]
  · have hij := h i j
    linarith

/-- If `[Nonempty ι]` and `IsEqualNorm (projFrame W)`, then every vector of `projFrame Wᗮ` has
squared norm `((Fintype.card ι : ℝ) - (finrank 𝕜 W : ℝ)) / (Fintype.card ι : ℝ)`. -/
theorem norm_projFrame_orthogonal_sq_of_isEqualNorm [Nonempty ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) [W.HasOrthogonalProjection]
    (hW : IsEqualNorm (projFrame W)) (i : ι) :
    ‖projFrame Wᗮ i‖ ^ 2 =
      ((Fintype.card ι : ℝ) - (finrank 𝕜 W : ℝ)) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hWi := (isEqualNorm_projFrame_iff_forall_norm_sq_eq W).mp hW i
  rw [norm_projFrame_sq Wᗮ i, norm_starProjection_orthogonal_single_sq W i, hWi]
  field_simp [hcard.ne']

end HanLarsonProjection

/-! ### Schur--Horn Sub-Collection Rank Bound and Pairwise Linear Independence -/

section SchurHornAndPairwise

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Schur--Horn sub-collection rank bound for Parseval frames.** For any Parseval frame
`Φ : ι → E` in a finite-dimensional space `E` and any subset `I : Finset ι`, the sum of squared
norms `∑ i ∈ I, ‖Φ i‖ ^ 2` is at most `finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι)))`. -/
theorem IsParseval.sum_norm_sq_le_finrank_span [FiniteDimensional 𝕜 E] {Φ : ι → E}
    (hΦ : IsParseval 𝕜 Φ) (I : Finset ι) :
    ∑ i ∈ I, ‖Φ i‖ ^ 2 ≤ (finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι))) : ℝ) := by
  classical
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Φ '' (I : Set ι))
  let b : OrthonormalBasis (Fin (finrank 𝕜 V)) 𝕜 V := stdOrthonormalBasis 𝕜 V
  have hexpand : ∀ i ∈ I,
      ‖Φ i‖ ^ 2 = ∑ k : Fin (finrank 𝕜 V), ‖⟪Φ i, (b k : E)⟫_𝕜‖ ^ 2 := fun i hi ↦ by
    let v : V := ⟨Φ i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    have hv : ‖Φ i‖ = ‖v‖ := rfl
    rw [hv, ← b.sum_sq_norm_inner_right v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_inner_symm]
    rfl
  calc
    ∑ i ∈ I, ‖Φ i‖ ^ 2
        = ∑ i ∈ I, ∑ k : Fin (finrank 𝕜 V), ‖⟪Φ i, (b k : E)⟫_𝕜‖ ^ 2 :=
            Finset.sum_congr rfl hexpand
    _ = ∑ k : Fin (finrank 𝕜 V), ∑ i ∈ I, ‖⟪Φ i, (b k : E)⟫_𝕜‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k : Fin (finrank 𝕜 V), ∑ i : ι, ‖⟪Φ i, (b k : E)⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ k : Fin (finrank 𝕜 V), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [isParseval_iff.mp hΦ (b k : E)]
          change ‖b k‖ ^ 2 = 1
          rw [b.orthonormal.norm_eq_one k, one_pow]
    _ = (finrank 𝕜 V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Schur--Horn sub-collection rank bound for equal-norm Parseval frames (multiplicative form).**
For any equal-norm Parseval frame `Φ : ι → E` in a finite-dimensional space `E` and any
`I : Finset ι`,
`(I.card : ℝ) * (finrank 𝕜 E : ℝ) ≤
  (finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι))) : ℝ) * (Fintype.card ι : ℝ)`. -/
theorem IsEqualNormParseval.card_mul_finrank_le_finrank_span_mul_card [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (hΦ : IsEqualNormParseval 𝕜 Φ) (I : Finset ι) :
    (I.card : ℝ) * (finrank 𝕜 E : ℝ) ≤
      (finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι))) : ℝ) * (Fintype.card ι : ℝ) := by
  have hlhs : (I.card : ℝ) * (finrank 𝕜 E : ℝ) =
      (Fintype.card ι : ℝ) * ∑ i ∈ I, ‖Φ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hconst : ∀ i ∈ I, (Fintype.card ι : ℝ) * ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) := fun i _ ↦
      hΦ.card_mul_norm_sq_eq_finrank i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, mul_comm (finrank 𝕜 _ : ℝ)]
  exact mul_le_mul_of_nonneg_left (hΦ.isParseval.sum_norm_sq_le_finrank_span I)
    (Nat.cast_nonneg _)

/-- **Schur--Horn sub-collection rank bound (divided form).** Over a nonempty finite index set
`ι`,
`(I.card : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ≤
  finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι)))`. -/
theorem IsEqualNormParseval.card_mul_finrank_div_card_le_finrank_span [FiniteDimensional 𝕜 E]
    [Nonempty ι] {Φ : ι → E} (hΦ : IsEqualNormParseval 𝕜 Φ) (I : Finset ι) :
    (I.card : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ≤
      (finrank 𝕜 (Submodule.span 𝕜 (Φ '' (I : Set ι))) : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_div_assoc, div_le_iff₀ hcard]
  exact hΦ.card_mul_finrank_le_finrank_span_mul_card I

private lemma norm_inner_unit_self_sq {v : E} (hv : v ≠ 0) :
    ‖⟪v, ((‖v‖⁻¹ : ℝ) : 𝕜) • v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2 := by
  have hnpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hnpos), ← RCLike.ofReal_pow, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _), mul_pow, inv_pow, sq (‖v‖ ^ 2), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hnpos.ne'), one_mul]

/-- **Pairwise linear independence for large-norm Parseval vectors.** If `Φ : ι → E` is a
Parseval frame and distinct indices `i ≠ j` satisfy `1 < ‖Φ i‖ ^ 2 + ‖Φ j‖ ^ 2`, then `![Φ i, Φ j]`
is `𝕜`-linearly independent. -/
theorem IsParseval.linearIndependent_pair_of_one_lt_add_norm_sq {Φ : ι → E} (hΦ : IsParseval 𝕜 Φ)
    {i j : ι} (hij : i ≠ j) (hgt : 1 < ‖Φ i‖ ^ 2 + ‖Φ j‖ ^ 2) :
    LinearIndependent 𝕜 ![Φ i, Φ j] := by
  classical
  rw [linearIndependent_fin2]
  have hbound : ∀ {u : E}, ‖u‖ = 1 →
      ‖⟪Φ i, u⟫_𝕜‖ ^ 2 + ‖⟪Φ j, u⟫_𝕜‖ ^ 2 ≤ 1 := fun {u} hu ↦ by
    have hsum : ∑ k : ι, ‖⟪Φ k, u⟫_𝕜‖ ^ 2 = 1 := by
      rw [isParseval_iff.mp hΦ u, hu, one_pow]
    have hpair : ‖⟪Φ i, u⟫_𝕜‖ ^ 2 + ‖⟪Φ j, u⟫_𝕜‖ ^ 2 ≤ ∑ k : ι, ‖⟪Φ k, u⟫_𝕜‖ ^ 2 := by
      have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ ‖⟪Φ k, u⟫_𝕜‖ ^ 2)
        hsub fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hij] at hle
    exact hpair.trans hsum.le
  have hj0 : Φ j ≠ 0 := by
    intro hj
    rw [hj, norm_zero, zero_pow (by norm_num), add_zero] at hgt
    have hi0 : Φ i ≠ 0 := fun hi ↦ by
      rw [hi, norm_zero, zero_pow (by norm_num)] at hgt
      linarith
    have hnpos : 0 < ‖Φ i‖ := norm_pos_iff.mpr hi0
    let u : E := ((‖Φ i‖⁻¹ : ℝ) : 𝕜) • Φ i
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnpos),
        inv_mul_cancel₀ hnpos.ne']
    have hle := hbound hu
    have hiu : ‖⟪Φ i, u⟫_𝕜‖ ^ 2 = ‖Φ i‖ ^ 2 := norm_inner_unit_self_sq hi0
    have hju : 0 ≤ ‖⟪Φ j, u⟫_𝕜‖ ^ 2 := sq_nonneg _
    linarith
  refine ⟨hj0, fun a ha ↦ ?_⟩
  change a • Φ j = Φ i at ha
  have hnpos : 0 < ‖Φ j‖ := norm_pos_iff.mpr hj0
  let u : E := ((‖Φ j‖⁻¹ : ℝ) : 𝕜) • Φ j
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnpos),
      inv_mul_cancel₀ hnpos.ne']
  have hle := hbound hu
  have hju : ‖⟪Φ j, u⟫_𝕜‖ ^ 2 = ‖Φ j‖ ^ 2 := norm_inner_unit_self_sq hj0
  have hiu : ‖⟪Φ i, u⟫_𝕜‖ ^ 2 = ‖Φ i‖ ^ 2 := by
    rw [← ha, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, hju, ← mul_pow,
      ← norm_smul]
  linarith

/-- **Pairwise linear independence for overcomplete-complement equal-norm Parseval frames.** If
`Φ : ι → E` is an equal-norm Parseval frame in a finite-dimensional space `E` with
`Fintype.card ι < 2 * finrank 𝕜 E` (such as `Fintype.card ι = 2 * d + 1` and
`finrank 𝕜 E = d + 1`), then `![Φ i, Φ j]` is `𝕜`-linearly independent for all `i ≠ j`. -/
theorem IsEqualNormParseval.linearIndependent_pair_of_card_lt_two_mul_finrank
    [FiniteDimensional 𝕜 E] {Φ : ι → E} (hΦ : IsEqualNormParseval 𝕜 Φ)
    (hcard : Fintype.card ι < 2 * finrank 𝕜 E) {i j : ι} (hij : i ≠ j) :
    LinearIndependent 𝕜 ![Φ i, Φ j] := by
  have hne : Nonempty ι := ⟨i⟩
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : (Fintype.card ι : ℝ) < 2 * (finrank 𝕜 E : ℝ) := by exact_mod_cast hcard
  have hgt : 1 < ‖Φ i‖ ^ 2 + ‖Φ j‖ ^ 2 := by
    rw [hΦ.norm_sq_eq_finrank_div_card i, hΦ.norm_sq_eq_finrank_div_card j]
    rw [← add_div, lt_div_iff₀ hpos, one_mul]
    linarith
  exact hΦ.isParseval.linearIndependent_pair_of_one_lt_add_norm_sq hij hgt

end SchurHornAndPairwise

/-! ### Non-Vacuity and Separation Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Normalized Mercedes--Benz `3`-frame in `EuclideanSpace ℝ (Fin 2)` with squared norm `2 / 3`.
-/
def mercedesBenzParsevalFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => Real.sqrt (2 / 3) • WithLp.toLp 2 ![1, 0]
  | 1 => Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]

/-- Redundant `3`-element Parseval frame `(e₀, (1/√2) e₁, (1/√2) e₁)` in
`EuclideanSpace ℝ (Fin 2)` that is not equal-norm. -/
def splitParsevalFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, 1]
  | 2 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, 1]

private lemma norm_sq_finTwo_witness (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `mercedesBenzParsevalFrameFinTwo` is an equal-norm Parseval frame on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isEqualNormParseval_mercedesBenzParsevalFrameFinTwo :
    IsEqualNormParseval ℝ mercedesBenzParsevalFrameFinTwo := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_three, norm_sq_finTwo_witness]
    have h0 : ⟪mercedesBenzParsevalFrameFinTwo 0, x⟫_ℝ = Real.sqrt (2 / 3) * x 0 := by
      simp [mercedesBenzParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    have h1 : ⟪mercedesBenzParsevalFrameFinTwo 1, x⟫_ℝ =
        Real.sqrt (2 / 3) * (-(1 / 2) * x 0 + (Real.sqrt 3 / 2) * x 1) := by
      simp [mercedesBenzParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      ring
    have h2 : ⟪mercedesBenzParsevalFrameFinTwo 2, x⟫_ℝ =
        Real.sqrt (2 / 3) * (-(1 / 2) * x 0 - (Real.sqrt 3 / 2) * x 1) := by
      simp [mercedesBenzParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [h0, h1, h2]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [show Real.sqrt 3 ^ 2 = 3 from hs3]
    ring
  · rw [isEqualNorm_iff_norm_sq]
    have hnorm : ∀ i : Fin 3, ‖mercedesBenzParsevalFrameFinTwo i‖ ^ 2 = 2 / 3 := fun i ↦ by
      have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases i
      · simp only [mercedesBenzParsevalFrameFinTwo, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
          norm_sq_finTwo_witness, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hs23]
        norm_num
      · simp only [mercedesBenzParsevalFrameFinTwo, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
          norm_sq_finTwo_witness, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hs23]
        nlinarith [hs3]
      · simp only [mercedesBenzParsevalFrameFinTwo, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
          norm_sq_finTwo_witness, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hs23]
        nlinarith [hs3]
    intro i j
    rw [hnorm i, hnorm j]

/-- `splitParsevalFrameFinTwo` is a Parseval frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isParseval_splitParsevalFrameFinTwo : IsParseval ℝ splitParsevalFrameFinTwo := fun x ↦ by
  rw [Fin.sum_univ_three, norm_sq_finTwo_witness]
  have h0 : ⟪splitParsevalFrameFinTwo 0, x⟫_ℝ = x 0 := by
    simp [splitParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h1 : ⟪splitParsevalFrameFinTwo 1, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 1 := by
    simp [splitParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  have h2 : ⟪splitParsevalFrameFinTwo 2, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 1 := by
    simp [splitParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  rw [h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Separation witness: `splitParsevalFrameFinTwo` is a Parseval frame yet not equal-norm. -/
theorem not_isEqualNorm_splitParsevalFrameFinTwo : ¬ IsEqualNorm splitParsevalFrameFinTwo := by
  intro heq
  have h01 := congrArg (· ^ 2) (heq.norm_eq 0 1)
  have h0 : ‖splitParsevalFrameFinTwo 0‖ ^ 2 = 1 := by
    simp [splitParsevalFrameFinTwo, norm_sq_finTwo_witness]
  have h1 : ‖splitParsevalFrameFinTwo 1‖ ^ 2 = 1 / 2 := by
    simp [splitParsevalFrameFinTwo, norm_smul, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_finTwo_witness]
  linarith

/-- `4`-tight equal-norm frame `(2 e₀, 2 e₁)` on `EuclideanSpace ℝ (Fin 2)` that is not Parseval. -/
def tightNonParsevalFrameFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- `tightNonParsevalFrameFinTwo` is equal-norm. -/
theorem isEqualNorm_tightNonParsevalFrameFinTwo : IsEqualNorm tightNonParsevalFrameFinTwo := by
  rw [isEqualNorm_iff_norm_sq]
  have hnorm : ∀ i : Fin 2, ‖tightNonParsevalFrameFinTwo i‖ ^ 2 = 4 := fun i ↦ by
    fin_cases i <;> simp [tightNonParsevalFrameFinTwo, norm_sq_finTwo_witness] <;> norm_num
  intro i j
  rw [hnorm i, hnorm j]

/-- `tightNonParsevalFrameFinTwo` is `4`-tight yet not a Parseval frame. -/
theorem isTight_tightNonParsevalFrameFinTwo : IsTight ℝ 4 tightNonParsevalFrameFinTwo := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_two, norm_sq_finTwo_witness]
  have h0 : ⟪tightNonParsevalFrameFinTwo 0, x⟫_ℝ = 2 * x 0 := by
    simp [tightNonParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  have h1 : ⟪tightNonParsevalFrameFinTwo 1, x⟫_ℝ = 2 * x 1 := by
    simp [tightNonParsevalFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  rw [h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Separation witness: `tightNonParsevalFrameFinTwo` is equal-norm (and `4`-tight) yet not
equal-norm Parseval. -/
theorem not_isEqualNormParseval_tightNonParsevalFrameFinTwo :
    ¬ IsEqualNormParseval ℝ tightNonParsevalFrameFinTwo := by
  intro h
  have h1 := h.isParseval (WithLp.toLp 2 ![1, 0])
  have h4 := isTight_tightNonParsevalFrameFinTwo.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0])
  rw [norm_sq_finTwo_witness] at h1 h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h4
  linarith

end Witnesses

end FiniteFrame
