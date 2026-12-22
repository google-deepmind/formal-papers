module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Extremal Spectral Bounds, Rayleigh Quotients, and Inner-Product Invariance

Real spectral extrema, Rayleigh-quotient characterizations, and metric-change invariance under
both algebraic equivalences between complete Hilbert spaces and strictly positive operator weights
over `RCLike 𝕜`.

## Main declarations

* Compactness, boundedness, and nonemptiness: `ContinuousLinearMap.isCompact_spectrum_real`,
  `ContinuousLinearMap.bddBelow_spectrum_real`, `ContinuousLinearMap.bddAbove_spectrum_real`,
  `ContinuousLinearMap.spectrum_real_nonempty`,
  `ContinuousLinearMap.rayleighQuotient_image_nonempty`,
  `ContinuousLinearMap.bddBelow_rayleighQuotient_image`,
  `ContinuousLinearMap.bddAbove_rayleighQuotient_image`.
* Extremal Rayleigh bounds and attainment: `ContinuousLinearMap.le_sInf_rayleighQuotient_iff`,
  `ContinuousLinearMap.sSup_rayleighQuotient_le_iff`,
  `ContinuousLinearMap.isLeast_spectrum_real_sInf`,
  `ContinuousLinearMap.isGreatest_spectrum_real_sSup`,
  `ContinuousLinearMap.sInf_spectrum_eq_sInf_rayleighQuotient`,
  `ContinuousLinearMap.sSup_spectrum_eq_sSup_rayleighQuotient`,
  `ContinuousLinearMap.isLeast_spectrum_sInf_rayleighQuotient`,
  `ContinuousLinearMap.isGreatest_spectrum_sSup_rayleighQuotient`,
  `ContinuousLinearMap.sInf_spectrum_eq_iInf_rayleighQuotient`,
  `ContinuousLinearMap.sSup_spectrum_eq_iSup_rayleighQuotient`,
  `ContinuousLinearMap.sInf_spectrum_eq_sInf_rayleighQuotient_sphere`,
  `ContinuousLinearMap.sSup_spectrum_eq_sSup_rayleighQuotient_sphere`.
* Metric-change invariance: `ContinuousLinearMap.spectrum_real_eq_of_linearEquiv`,
  `ContinuousLinearMap.sInf_rayleighQuotient_eq_of_linearEquiv`,
  `ContinuousLinearMap.sSup_rayleighQuotient_eq_of_linearEquiv`,
  `ContinuousLinearMap.isSelfAdjoint_cfcSqrt_conj_of_comp_eq`,
  `ContinuousLinearMap.sInf_weightedRayleighQuotient_eq_sInf_spectrum`,
  `ContinuousLinearMap.sSup_weightedRayleighQuotient_eq_sSup_spectrum`,
  `ContinuousLinearMap.sInf_weightedRayleighQuotient_eq_of_isStrictlyPositive`,
  `ContinuousLinearMap.sSup_weightedRayleighQuotient_eq_of_isStrictlyPositive`,
  `ContinuousLinearMap.forall_re_inner_weighted_lower_iff_of_isStrictlyPositive`,
  `ContinuousLinearMap.forall_re_inner_weighted_upper_iff_of_isStrictlyPositive`,
  `ContinuousLinearMap.forall_re_inner_weighted_le_iff_of_isStrictlyPositive`.

## References

* Xavier Claeys, *A new perspective on the fictitious space lemma*, arXiv:2207.03865 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

/-! ### Extremal Spectrum and Rayleigh Quotient Identities -/

section RayleighSets

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- On a nontrivial inner product space, the nonzero Rayleigh-quotient image of `T` is nonempty. -/
theorem rayleighQuotient_image_nonempty [Nontrivial H] (T : H →L[𝕜] H) :
    (T.rayleighQuotient '' ({0} : Set H)ᶜ).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨T.rayleighQuotient x, x, hx, rfl⟩

/-- The nonzero Rayleigh-quotient image of `T` is bounded below by `-‖T‖`. -/
theorem bddBelow_rayleighQuotient_image (T : H →L[𝕜] H) :
    BddBelow (T.rayleighQuotient '' ({0} : Set H)ᶜ) :=
  ⟨-‖T‖, by
    rintro _ ⟨x, -, rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1⟩

/-- The nonzero Rayleigh-quotient image of `T` is bounded above by `‖T‖`. -/
theorem bddAbove_rayleighQuotient_image (T : H →L[𝕜] H) :
    BddAbove (T.rayleighQuotient '' ({0} : Set H)ᶜ) :=
  ⟨‖T‖, by
    rintro _ ⟨x, -, rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm x)).2⟩

/-- On a nontrivial inner product space, `c` lies below the infimum of the nonzero Rayleigh
quotients of `T` if and only if `c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜` for all `x : H`. -/
theorem le_sInf_rayleighQuotient_iff [Nontrivial H] (T : H →L[𝕜] H) (c : ℝ) :
    c ≤ sInf (T.rayleighQuotient '' ({0} : Set H)ᶜ) ↔
      ∀ x : H, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [le_csInf_iff (bddBelow_rayleighQuotient_image T) (rayleighQuotient_image_nonempty T)]
  refine ⟨fun h x ↦ ?_, fun h _ ⟨x, hx, hrx⟩ ↦ ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hle := h (T.rayleighQuotient x) ⟨x, hx, rfl⟩
      rw [rayleighQuotient, reApplyInnerSelf_apply, le_div_iff₀ hpos] at hle
      exact hle
  · rw [← hrx, rayleighQuotient, reApplyInnerSelf_apply,
      le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
    exact h x

/-- On a nontrivial inner product space, the supremum of the nonzero Rayleigh quotients of `T`
is at most `c` if and only if `RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2` for all `x : H`. -/
theorem sSup_rayleighQuotient_le_iff [Nontrivial H] (T : H →L[𝕜] H) (c : ℝ) :
    sSup (T.rayleighQuotient '' ({0} : Set H)ᶜ) ≤ c ↔
      ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [csSup_le_iff (bddAbove_rayleighQuotient_image T) (rayleighQuotient_image_nonempty T)]
  refine ⟨fun h x ↦ ?_, fun h _ ⟨x, hx, hrx⟩ ↦ ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hle := h (T.rayleighQuotient x) ⟨x, hx, rfl⟩
      rw [rayleighQuotient, reApplyInnerSelf_apply, div_le_iff₀ hpos] at hle
      exact hle
  · rw [← hrx, rayleighQuotient, reApplyInnerSelf_apply,
      div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
    exact h x

end RayleighSets

section ExtremalSpectrum

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- On a complete Hilbert space, the real spectrum `spectrum ℝ T` is compact. -/
theorem isCompact_spectrum_real (T : H →L[𝕜] H) : IsCompact (spectrum ℝ T) :=
  ContinuousFunctionalCalculus.isCompact_spectrum T

/-- On a complete Hilbert space, `spectrum ℝ T` is bounded below. -/
theorem bddBelow_spectrum_real (T : H →L[𝕜] H) : BddBelow (spectrum ℝ T) :=
  (isCompact_spectrum_real T).bddBelow

/-- On a complete Hilbert space, `spectrum ℝ T` is bounded above. -/
theorem bddAbove_spectrum_real (T : H →L[𝕜] H) : BddAbove (spectrum ℝ T) :=
  (isCompact_spectrum_real T).bddAbove

/-- For a self-adjoint operator on a nontrivial complete Hilbert space, `spectrum ℝ T` is
nonempty. -/
theorem spectrum_real_nonempty [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    (spectrum ℝ T).Nonempty :=
  ContinuousFunctionalCalculus.spectrum_nonempty T hT

/-- The infimum of `spectrum ℝ T` is the least element of `spectrum ℝ T` for any self-adjoint
operator on a nontrivial complete Hilbert space. -/
theorem isLeast_spectrum_real_sInf [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsLeast (spectrum ℝ T) (sInf (spectrum ℝ T)) :=
  (isCompact_spectrum_real T).isClosed.isLeast_csInf (spectrum_real_nonempty hT)
    (bddBelow_spectrum_real T)

/-- The supremum of `spectrum ℝ T` is the greatest element of `spectrum ℝ T` for any self-adjoint
operator on a nontrivial complete Hilbert space. -/
theorem isGreatest_spectrum_real_sSup [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsGreatest (spectrum ℝ T) (sSup (spectrum ℝ T)) :=
  (isCompact_spectrum_real T).isClosed.isGreatest_csSup (spectrum_real_nonempty hT)
    (bddAbove_spectrum_real T)

private lemma le_sInf_spectrum_iff [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    (c : ℝ) :
    c ≤ sInf (spectrum ℝ T) ↔ ∀ x : H, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  have h1 : c ≤ sInf (spectrum ℝ T) ↔ spectrum ℝ T ⊆ Set.Ici c := by
    rw [le_csInf_iff (bddBelow_spectrum_real T) (spectrum_real_nonempty hT)]
    rfl
  rw [h1, ← smul_one_le_iff_spectrum_subset_Ici hT, smul_one_le_iff_lowerFormBoundOn hT,
    lowerFormBoundOn_iff]
  simp only [Submodule.mem_top, forall_true_left]

private lemma sSup_spectrum_le_iff [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    (c : ℝ) :
    sSup (spectrum ℝ T) ≤ c ↔ ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  have h1 : sSup (spectrum ℝ T) ≤ c ↔ spectrum ℝ T ⊆ Set.Iic c := by
    rw [csSup_le_iff (bddAbove_spectrum_real T) (spectrum_real_nonempty hT)]
    rfl
  rw [h1, ← le_smul_one_iff_spectrum_subset_Iic hT, le_smul_one_iff_upperFormBoundOn hT,
    upperFormBoundOn_iff]
  simp only [Submodule.mem_top, forall_true_left]

/-- Minimax spectral identity: for a self-adjoint operator on a complete Hilbert space,
`sInf (spectrum ℝ T) = sInf (T.rayleighQuotient '' {0}ᶜ)`. -/
theorem sInf_spectrum_eq_sInf_rayleighQuotient {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sInf (spectrum ℝ T) = sInf (T.rayleighQuotient '' ({0} : Set H)ᶜ) := by
  rcases subsingleton_or_nontrivial H with hsub | _
  · have hsp : spectrum ℝ T = ∅ := by
      ext μ
      simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact isUnit_of_subsingleton _
    have him : T.rayleighQuotient '' ({0} : Set H)ᶜ = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro x hx
      exact False.elim (hx (Subsingleton.elim x 0))
    rw [hsp, him]
  · refine le_antisymm ?_ ?_
    · rw [le_sInf_rayleighQuotient_iff]
      exact (le_sInf_spectrum_iff hT _).mp le_rfl
    · rw [le_sInf_spectrum_iff hT]
      exact (le_sInf_rayleighQuotient_iff T _).mp le_rfl

/-- Maximin spectral identity: for a self-adjoint operator on a complete Hilbert space,
`sSup (spectrum ℝ T) = sSup (T.rayleighQuotient '' {0}ᶜ)`. -/
theorem sSup_spectrum_eq_sSup_rayleighQuotient {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sSup (spectrum ℝ T) = sSup (T.rayleighQuotient '' ({0} : Set H)ᶜ) := by
  rcases subsingleton_or_nontrivial H with hsub | _
  · have hsp : spectrum ℝ T = ∅ := by
      ext μ
      simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact isUnit_of_subsingleton _
    have him : T.rayleighQuotient '' ({0} : Set H)ᶜ = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro x hx
      exact False.elim (hx (Subsingleton.elim x 0))
    rw [hsp, him]
  · refine le_antisymm ?_ ?_
    · rw [sSup_spectrum_le_iff hT]
      exact (sSup_rayleighQuotient_le_iff T _).mp le_rfl
    · rw [sSup_rayleighQuotient_le_iff]
      exact (sSup_spectrum_le_iff hT _).mp le_rfl

/-- On a nontrivial complete Hilbert space, the Rayleigh-quotient infimum is the least element of
`spectrum ℝ T`. -/
theorem isLeast_spectrum_sInf_rayleighQuotient [Nontrivial H] {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) :
    IsLeast (spectrum ℝ T) (sInf (T.rayleighQuotient '' ({0} : Set H)ᶜ)) := by
  rw [← sInf_spectrum_eq_sInf_rayleighQuotient hT]
  exact isLeast_spectrum_real_sInf hT

/-- On a nontrivial complete Hilbert space, the Rayleigh-quotient supremum is the greatest element
of `spectrum ℝ T`. -/
theorem isGreatest_spectrum_sSup_rayleighQuotient [Nontrivial H] {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) :
    IsGreatest (spectrum ℝ T) (sSup (T.rayleighQuotient '' ({0} : Set H)ᶜ)) := by
  rw [← sSup_spectrum_eq_sSup_rayleighQuotient hT]
  exact isGreatest_spectrum_real_sSup hT

/-- Subtype-infimum form of `sInf_spectrum_eq_sInf_rayleighQuotient`. -/
theorem sInf_spectrum_eq_iInf_rayleighQuotient {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sInf (spectrum ℝ T) = ⨅ x : {x : H // x ≠ 0}, T.rayleighQuotient x := by
  rw [sInf_spectrum_eq_sInf_rayleighQuotient hT]
  exact congrArg sInf (by ext r; simp)

/-- Subtype-supremum form of `sSup_spectrum_eq_sSup_rayleighQuotient`. -/
theorem sSup_spectrum_eq_iSup_rayleighQuotient {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sSup (spectrum ℝ T) = ⨆ x : {x : H // x ≠ 0}, T.rayleighQuotient x := by
  rw [sSup_spectrum_eq_sSup_rayleighQuotient hT]
  exact congrArg sSup (by ext r; simp)

/-- Unit-sphere form of `sInf_spectrum_eq_sInf_rayleighQuotient`. -/
theorem sInf_spectrum_eq_sInf_rayleighQuotient_sphere {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sInf (spectrum ℝ T) = sInf (T.rayleighQuotient '' Metric.sphere (0 : H) 1) := by
  rw [sInf_spectrum_eq_sInf_rayleighQuotient hT,
    T.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one]

/-- Unit-sphere form of `sSup_spectrum_eq_sSup_rayleighQuotient`. -/
theorem sSup_spectrum_eq_sSup_rayleighQuotient_sphere {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sSup (spectrum ℝ T) = sSup (T.rayleighQuotient '' Metric.sphere (0 : H) 1) := by
  rw [sSup_spectrum_eq_sSup_rayleighQuotient hT,
    T.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one]

end ExtremalSpectrum

/-! ### Metric-Change Invariance of Spectra and Rayleigh Extrema -/

section LinearEquivInvariance

/-- If `e : H₁ ≃ₗ[𝕜] H₂` is an algebraic linear bijection intertwining bounded operators
`T₁ : H₁ →L[𝕜] H₁` and `T₂ : H₂ →L[𝕜] H₂` between complete normed spaces, then
`spectrum ℝ T₁ = spectrum ℝ T₂` (via the Bounded Inverse Theorem). -/
theorem spectrum_real_eq_of_linearEquiv {𝕜 H₁ H₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [CompleteSpace H₂]
    [Algebra ℝ 𝕜] [Algebra ℝ (H₁ →L[𝕜] H₁)] [IsScalarTower ℝ 𝕜 (H₁ →L[𝕜] H₁)]
    [Algebra ℝ (H₂ →L[𝕜] H₂)] [IsScalarTower ℝ 𝕜 (H₂ →L[𝕜] H₂)]
    (e : H₁ ≃ₗ[𝕜] H₂) {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    spectrum ℝ T₁ = spectrum ℝ T₂ := by
  ext μ
  simp only [spectrum.mem_iff, not_iff_not, isUnit_iff_bijective]
  have hinter : ∀ x : H₁,
      e ((algebraMap ℝ (H₁ →L[𝕜] H₁) μ - T₁) x) = (algebraMap ℝ (H₂ →L[𝕜] H₂) μ - T₂) (e x) :=
    fun x ↦ by
      rw [sub_apply, sub_apply,
        IsScalarTower.algebraMap_apply ℝ 𝕜 (H₁ →L[𝕜] H₁),
        IsScalarTower.algebraMap_apply ℝ 𝕜 (H₂ →L[𝕜] H₂),
        ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.algebraMap_apply,
        map_sub, map_smul, hconj x]
  refine ⟨fun h1 ↦ ⟨fun y₁ y₂ hy ↦ ?_, fun y ↦ ?_⟩, fun h2 ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun x ↦ ?_⟩⟩
  · have harg : (algebraMap ℝ (H₁ →L[𝕜] H₁) μ - T₁) (e.symm y₁) =
        (algebraMap ℝ (H₁ →L[𝕜] H₁) μ - T₁) (e.symm y₂) :=
      e.injective (by rw [hinter, hinter, e.apply_symm_apply, e.apply_symm_apply, hy])
    have h' := congrArg e (h1.injective harg)
    simpa only [e.apply_symm_apply] using h'
  · obtain ⟨x, hx⟩ := h1.surjective (e.symm y)
    exact ⟨e x, by rw [← hinter, hx, e.apply_symm_apply]⟩
  · exact e.injective (h2.injective (by rw [← hinter, ← hinter, hx]))
  · obtain ⟨y, hy⟩ := h2.surjective (e x)
    refine ⟨e.symm y, e.injective ?_⟩
    rw [hinter, e.apply_symm_apply, hy]

/-- Intertwining self-adjoint operators on two complete Hilbert spaces via a (not necessarily
continuous) `𝕜`-linear bijection share the same Rayleigh-quotient infimum. -/
theorem sInf_rayleighQuotient_eq_of_linearEquiv {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗ[𝕜] H₂) {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    sInf (T₁.rayleighQuotient '' ({0} : Set H₁)ᶜ) =
      sInf (T₂.rayleighQuotient '' ({0} : Set H₂)ᶜ) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H₁)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H₁)
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H₂)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H₂)
  rw [← sInf_spectrum_eq_sInf_rayleighQuotient hT₁,
    ← sInf_spectrum_eq_sInf_rayleighQuotient hT₂,
    spectrum_real_eq_of_linearEquiv e hconj]

/-- Intertwining self-adjoint operators on two complete Hilbert spaces via a (not necessarily
continuous) `𝕜`-linear bijection share the same Rayleigh-quotient supremum. -/
theorem sSup_rayleighQuotient_eq_of_linearEquiv {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗ[𝕜] H₂) {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    sSup (T₁.rayleighQuotient '' ({0} : Set H₁)ᶜ) =
      sSup (T₂.rayleighQuotient '' ({0} : Set H₂)ᶜ) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H₁)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H₁)
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H₂)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H₂)
  rw [← sSup_spectrum_eq_sSup_rayleighQuotient hT₁,
    ← sSup_spectrum_eq_sSup_rayleighQuotient hT₂,
    spectrum_real_eq_of_linearEquiv e hconj]

end LinearEquivInvariance

section WeightedInvariance

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section WithRealAlgebra

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- If `S` is strictly positive and `S ∘L T = T.adjoint ∘L S` (`T` is self-adjoint for `⟪S ·, ·⟫`),
then the similarity transform `CFC.sqrt S ∘L T ∘L invSqrt S` is self-adjoint in `H`. -/
theorem isSelfAdjoint_cfcSqrt_conj_of_comp_eq {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hST : S ∘L T = T.adjoint ∘L S) :
    IsSelfAdjoint (CFC.sqrt S ∘L T ∘L invSqrt S) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_cfcSqrt, adjoint_invSqrt]
  have hS_inv : S ∘L invSqrt S = CFC.sqrt S := by
    calc S ∘L invSqrt S = (CFC.sqrt S ∘L CFC.sqrt S) ∘L invSqrt S := by
          rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
      _ = CFC.sqrt S ∘L (CFC.sqrt S ∘L invSqrt S) := comp_assoc _ _ _
      _ = CFC.sqrt S := by rw [cfcSqrt_comp_invSqrt hS, ← mul_def, mul_one]
  have hinv_S : invSqrt S ∘L S = CFC.sqrt S := by
    calc invSqrt S ∘L S = invSqrt S ∘L (CFC.sqrt S ∘L CFC.sqrt S) := by
          rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
      _ = (invSqrt S ∘L CFC.sqrt S) ∘L CFC.sqrt S := (comp_assoc _ _ _).symm
      _ = CFC.sqrt S := by rw [invSqrt_comp_cfcSqrt hS, ← mul_def, one_mul]
  calc invSqrt S ∘L T.adjoint ∘L CFC.sqrt S
      = invSqrt S ∘L T.adjoint ∘L (S ∘L invSqrt S) := by rw [hS_inv]
    _ = invSqrt S ∘L (T.adjoint ∘L S) ∘L invSqrt S := by simp only [comp_assoc]
    _ = invSqrt S ∘L (S ∘L T) ∘L invSqrt S := by rw [hST]
    _ = (invSqrt S ∘L S) ∘L T ∘L invSqrt S := by simp only [comp_assoc]
    _ = CFC.sqrt S ∘L T ∘L invSqrt S := by rw [hinv_S]

private lemma spectrum_cfcSqrt_conj_eq {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S) :
    spectrum ℝ (CFC.sqrt S ∘L T ∘L invSqrt S) = spectrum ℝ T := by
  refine (spectrum_real_eq_of_linearEquiv (cfcSqrtEquiv hS).symm.toLinearEquiv fun x ↦ ?_)
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, cfcSqrtEquiv_symm_apply, comp_apply,
    invSqrt_apply_cfcSqrt hS]

private lemma weighted_rayleigh_eq_rayleigh_cfcSqrt_conj {S T : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (x : H) :
    (CFC.sqrt S ∘L T ∘L invSqrt S).rayleighQuotient (CFC.sqrt S x) =
      RCLike.re ⟪S (T x), x⟫_𝕜 / RCLike.re ⟪S x, x⟫_𝕜 := by
  have hSadj : S.adjoint = S := hS.nonneg.isSelfAdjoint.adjoint_eq
  have hnum : RCLike.re ⟪CFC.sqrt S (T x), CFC.sqrt S x⟫_𝕜 = RCLike.re ⟪S (T x), x⟫_𝕜 := by
    rw [← inner_apply_eq_inner_cfcSqrt hS.nonneg, ← hSadj, adjoint_inner_left, hSadj]
  have hden : ‖CFC.sqrt S x‖ ^ 2 = RCLike.re ⟪S x, x⟫_𝕜 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hS.nonneg, inner_re_symm]
  rw [rayleighQuotient, reApplyInnerSelf_apply, comp_apply, comp_apply,
    invSqrt_apply_cfcSqrt hS, hnum, hden]

private lemma image_weighted_rayleigh_eq {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S) :
    (fun x : H ↦ RCLike.re ⟪S (T x), x⟫_𝕜 / RCLike.re ⟪S x, x⟫_𝕜) '' ({0} : Set H)ᶜ =
      (CFC.sqrt S ∘L T ∘L invSqrt S).rayleighQuotient '' ({0} : Set H)ᶜ := by
  ext r
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hrx⟩ ↦ ⟨CFC.sqrt S x, ?_, ?_⟩, fun ⟨y, hy, hry⟩ ↦ ⟨invSqrt S y, ?_, ?_⟩⟩
  · intro h0
    exact hx ((cfcSqrtEquiv hS).injective (by simpa only [cfcSqrtEquiv_apply, map_zero] using h0))
  · rwa [weighted_rayleigh_eq_rayleigh_cfcSqrt_conj hS x]
  · intro h0
    exact hy ((cfcSqrtEquiv hS).symm.injective
      (by simpa only [cfcSqrtEquiv_symm_apply, map_zero] using h0))
  · rwa [← weighted_rayleigh_eq_rayleigh_cfcSqrt_conj hS (invSqrt S y),
      cfcSqrt_apply_invSqrt hS y]

/-- For a strictly positive weight `S` with `S ∘L T = T.adjoint ∘L S`, the `S`-weighted Rayleigh
infimum equals `sInf (spectrum ℝ T)`. -/
theorem sInf_weightedRayleighQuotient_eq_sInf_spectrum {S T : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (hST : S ∘L T = T.adjoint ∘L S) :
    sInf ((fun x : H ↦ RCLike.re ⟪S (T x), x⟫_𝕜 / RCLike.re ⟪S x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) = sInf (spectrum ℝ T) := by
  rw [image_weighted_rayleigh_eq hS,
    ← sInf_spectrum_eq_sInf_rayleighQuotient (isSelfAdjoint_cfcSqrt_conj_of_comp_eq hS hST),
    spectrum_cfcSqrt_conj_eq hS]

/-- For a strictly positive weight `S` with `S ∘L T = T.adjoint ∘L S`, the `S`-weighted Rayleigh
supremum equals `sSup (spectrum ℝ T)`. -/
theorem sSup_weightedRayleighQuotient_eq_sSup_spectrum {S T : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (hST : S ∘L T = T.adjoint ∘L S) :
    sSup ((fun x : H ↦ RCLike.re ⟪S (T x), x⟫_𝕜 / RCLike.re ⟪S x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) = sSup (spectrum ℝ T) := by
  rw [image_weighted_rayleigh_eq hS,
    ← sSup_spectrum_eq_sSup_rayleighQuotient (isSelfAdjoint_cfcSqrt_conj_of_comp_eq hS hST),
    spectrum_cfcSqrt_conj_eq hS]

end WithRealAlgebra

/-- **Scalar-product invariance of Rayleigh infima.** If `S₁, S₂` are strictly positive and `T` is
self-adjoint with respect to both (`Sᵢ ∘L T = T.adjoint ∘L Sᵢ`), then the `S₁`-weighted and
`S₂`-weighted Rayleigh infima of `T` coincide. -/
theorem sInf_weightedRayleighQuotient_eq_of_isStrictlyPositive {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂) :
    sInf ((fun x : H ↦ RCLike.re ⟪S₁ (T x), x⟫_𝕜 / RCLike.re ⟪S₁ x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) =
      sInf ((fun x : H ↦ RCLike.re ⟪S₂ (T x), x⟫_𝕜 / RCLike.re ⟪S₂ x, x⟫_𝕜) ''
        ({0} : Set H)ᶜ) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H)
  rw [sInf_weightedRayleighQuotient_eq_sInf_spectrum hS₁ hT₁,
    sInf_weightedRayleighQuotient_eq_sInf_spectrum hS₂ hT₂]

/-- **Scalar-product invariance of Rayleigh suprema.** If `S₁, S₂` are strictly positive and `T` is
self-adjoint with respect to both (`Sᵢ ∘L T = T.adjoint ∘L Sᵢ`), then the `S₁`-weighted and
`S₂`-weighted Rayleigh suprema of `T` coincide. -/
theorem sSup_weightedRayleighQuotient_eq_of_isStrictlyPositive {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂) :
    sSup ((fun x : H ↦ RCLike.re ⟪S₁ (T x), x⟫_𝕜 / RCLike.re ⟪S₁ x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) =
      sSup ((fun x : H ↦ RCLike.re ⟪S₂ (T x), x⟫_𝕜 / RCLike.re ⟪S₂ x, x⟫_𝕜) ''
        ({0} : Set H)ᶜ) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H)
  rw [sSup_weightedRayleighQuotient_eq_sSup_spectrum hS₁ hT₁,
    sSup_weightedRayleighQuotient_eq_sSup_spectrum hS₂ hT₂]

private lemma re_inner_weighted_invSqrt_eq [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {S T : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (y : H) :
    RCLike.re ⟪S (T (invSqrt S y)), invSqrt S y⟫_𝕜 =
      RCLike.re ⟪(CFC.sqrt S ∘L T ∘L invSqrt S) y, y⟫_𝕜 := by
  have hSadj : S.adjoint = S := hS.nonneg.isSelfAdjoint.adjoint_eq
  calc RCLike.re ⟪S (T (invSqrt S y)), invSqrt S y⟫_𝕜
      = RCLike.re ⟪T (invSqrt S y), S (invSqrt S y)⟫_𝕜 := by
          rw [← hSadj, adjoint_inner_left, hSadj]
    _ = RCLike.re ⟪CFC.sqrt S (T (invSqrt S y)), CFC.sqrt S (invSqrt S y)⟫_𝕜 := by
          rw [inner_apply_eq_inner_cfcSqrt hS.nonneg]
    _ = RCLike.re ⟪(CFC.sqrt S ∘L T ∘L invSqrt S) y, y⟫_𝕜 := by
          rw [cfcSqrt_apply_invSqrt hS]; rfl

private lemma re_inner_cfcSqrt_conj_eq [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {S T : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (x : H) :
    RCLike.re ⟪(CFC.sqrt S ∘L T ∘L invSqrt S) (CFC.sqrt S x), CFC.sqrt S x⟫_𝕜 =
      RCLike.re ⟪S (T x), x⟫_𝕜 := by
  have hSadj : S.adjoint = S := hS.nonneg.isSelfAdjoint.adjoint_eq
  calc RCLike.re ⟪(CFC.sqrt S ∘L T ∘L invSqrt S) (CFC.sqrt S x), CFC.sqrt S x⟫_𝕜
      = RCLike.re ⟪CFC.sqrt S (T x), CFC.sqrt S x⟫_𝕜 := by
          simp only [comp_apply, invSqrt_apply_cfcSqrt hS]
    _ = RCLike.re ⟪T x, S x⟫_𝕜 := by
          rw [← inner_apply_eq_inner_cfcSqrt hS.nonneg]
    _ = RCLike.re ⟪S (T x), x⟫_𝕜 := by
          rw [← hSadj, adjoint_inner_left, hSadj]

private lemma forall_re_inner_weighted_lower_iff_spectrum_subset [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hST : S ∘L T = T.adjoint ∘L S) (c_lo : ℝ) :
    (∀ x : H, c_lo * RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪S (T x), x⟫_𝕜) ↔
      spectrum ℝ T ⊆ Set.Ici c_lo := by
  let Ttilde : H →L[𝕜] H := CFC.sqrt S ∘L T ∘L invSqrt S
  have hTtilde : IsSelfAdjoint Ttilde := isSelfAdjoint_cfcSqrt_conj_of_comp_eq hS hST
  have hspec : spectrum ℝ Ttilde = spectrum ℝ T := spectrum_cfcSqrt_conj_eq hS
  have hform : (∀ x : H, c_lo * RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪S (T x), x⟫_𝕜) ↔
      Ttilde.LowerFormBoundOn ⊤ c_lo := by
    rw [lowerFormBoundOn_iff]
    simp only [Submodule.mem_top, forall_true_left]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h (invSqrt S y)
      rw [inner_re_symm (S (invSqrt S y)), inner_invSqrt_apply_invSqrt hS y y,
        ← norm_sq_eq_re_inner (𝕜 := 𝕜), re_inner_weighted_invSqrt_eq hS y] at hx
      exact hx
    · have hy := h (CFC.sqrt S x)
      rwa [norm_sq_eq_re_inner (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hS.nonneg,
        inner_re_symm x (S x), re_inner_cfcSqrt_conj_eq hS x] at hy
  rw [hform, ← smul_one_le_iff_lowerFormBoundOn hTtilde,
    smul_one_le_iff_spectrum_subset_Ici hTtilde, hspec]

private lemma forall_re_inner_weighted_upper_iff_spectrum_subset [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hST : S ∘L T = T.adjoint ∘L S) (c_hi : ℝ) :
    (∀ x : H, RCLike.re ⟪S (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S x, x⟫_𝕜) ↔
      spectrum ℝ T ⊆ Set.Iic c_hi := by
  let Ttilde : H →L[𝕜] H := CFC.sqrt S ∘L T ∘L invSqrt S
  have hTtilde : IsSelfAdjoint Ttilde := isSelfAdjoint_cfcSqrt_conj_of_comp_eq hS hST
  have hspec : spectrum ℝ Ttilde = spectrum ℝ T := spectrum_cfcSqrt_conj_eq hS
  have hform : (∀ x : H, RCLike.re ⟪S (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S x, x⟫_𝕜) ↔
      Ttilde.UpperFormBoundOn ⊤ c_hi := by
    rw [upperFormBoundOn_iff]
    simp only [Submodule.mem_top, forall_true_left]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h (invSqrt S y)
      rw [inner_re_symm (S (invSqrt S y)), inner_invSqrt_apply_invSqrt hS y y,
        ← norm_sq_eq_re_inner (𝕜 := 𝕜), re_inner_weighted_invSqrt_eq hS y] at hx
      exact hx
    · have hy := h (CFC.sqrt S x)
      rwa [norm_sq_eq_re_inner (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hS.nonneg,
        inner_re_symm x (S x), re_inner_cfcSqrt_conj_eq hS x] at hy
  rw [hform, ← le_smul_one_iff_upperFormBoundOn hTtilde,
    le_smul_one_iff_spectrum_subset_Iic hTtilde, hspec]

/-- **Lower quadratic-form bound invariance under change of strictly positive weight.** -/
theorem forall_re_inner_weighted_lower_iff_of_isStrictlyPositive {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂)
    (c_lo : ℝ) :
    (∀ x : H, c_lo * RCLike.re ⟪S₁ x, x⟫_𝕜 ≤ RCLike.re ⟪S₁ (T x), x⟫_𝕜) ↔
      (∀ x : H, c_lo * RCLike.re ⟪S₂ x, x⟫_𝕜 ≤ RCLike.re ⟪S₂ (T x), x⟫_𝕜) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H)
  rw [forall_re_inner_weighted_lower_iff_spectrum_subset hS₁ hT₁ c_lo,
    forall_re_inner_weighted_lower_iff_spectrum_subset hS₂ hT₂ c_lo]

/-- **Upper quadratic-form bound invariance under change of strictly positive weight.** -/
theorem forall_re_inner_weighted_upper_iff_of_isStrictlyPositive {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂)
    (c_hi : ℝ) :
    (∀ x : H, RCLike.re ⟪S₁ (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S₁ x, x⟫_𝕜) ↔
      (∀ x : H, RCLike.re ⟪S₂ (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S₂ x, x⟫_𝕜) := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H)
  rw [forall_re_inner_weighted_upper_iff_spectrum_subset hS₁ hT₁ c_hi,
    forall_re_inner_weighted_upper_iff_spectrum_subset hS₂ hT₂ c_hi]

/-- **Quadratic-form bound invariance under change of strictly positive weight.** If `S₁, S₂` are
strictly positive and `Sᵢ ∘L T = T.adjoint ∘L Sᵢ`, then two-sided `S₁`-weighted Rayleigh bounds
with constants `c_lo, c_hi` hold if and only if the same `S₂`-weighted bounds hold (with no
nontriviality hypothesis on `H`). -/
theorem forall_re_inner_weighted_le_iff_of_isStrictlyPositive {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂)
    (c_lo c_hi : ℝ) :
    (∀ x : H, c_lo * RCLike.re ⟪S₁ x, x⟫_𝕜 ≤ RCLike.re ⟪S₁ (T x), x⟫_𝕜 ∧
        RCLike.re ⟪S₁ (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S₁ x, x⟫_𝕜) ↔
      (∀ x : H, c_lo * RCLike.re ⟪S₂ x, x⟫_𝕜 ≤ RCLike.re ⟪S₂ (T x), x⟫_𝕜 ∧
        RCLike.re ⟪S₂ (T x), x⟫_𝕜 ≤ c_hi * RCLike.re ⟪S₂ x, x⟫_𝕜) := by
  simp only [forall_and]
  rw [forall_re_inner_weighted_lower_iff_of_isStrictlyPositive hS₁ hS₂ hT₁ hT₂ c_lo,
    forall_re_inner_weighted_upper_iff_of_isStrictlyPositive hS₁ hS₂ hT₁ hT₂ c_hi]

end WeightedInvariance

end ContinuousLinearMap
