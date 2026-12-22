module

public import PaperLib.Analysis.GeneralizedFrame.Defs

/-!
# Generalized Frame Operators and Canonical Duals

Operator theory for generalized frames (g-frames), g-Bessel sequences, g-orthonormal bases,
g-Riesz sequences, and g-Riesz bases over an `RCLike` scalar field `𝕜` with arbitrary index
type `ι` and dependent Hilbert-space fibers `K : ι → Type*`.

## Main declarations

- Analysis operator (`InnerProductSpace`): `gAnalysisCLM`, `gAnalysisCLM_apply`,
  `gAnalysisCLM_of_not_isGBessel`, `norm_gAnalysisCLM_apply_sq`,
  `IsGBesselWithBound.opNorm_gAnalysisCLM_le`, `isGComplete_iff_ker_gAnalysisCLM_eq_bot`.
- Synthesis, frame, and mixed frame operators (`InnerProductSpace`): `gSynthesisCLM`,
  `gSynthesisCLM_def`, `adjoint_gSynthesisCLM`, `inner_gSynthesisCLM_left`,
  `gSynthesisCLM_single`, `gSynthesisCLM_sum_single`, `hasSum_gSynthesisCLM`,
  `IsGBesselWithBound.opNorm_gSynthesisCLM_le`, `isGComplete_iff_dense_range_gSynthesisCLM`,
  `gFrameCLM`, `gFrameCLM_def`, `gFrameCLM_apply`, `inner_gFrameCLM_left`,
  `re_inner_gFrameCLM_self`, `hasSum_gFrameCLM`, `isSelfAdjoint_gFrameCLM`,
  `isPositive_gFrameCLM`, `IsGBesselWithBound.opNorm_gFrameCLM_le`,
  `IsGFrameWithBounds.smul_id_le_gFrameCLM`, `IsGFrameWithBounds.gFrameCLM_le_smul_id`,
  `IsGFrameWithBounds.mul_norm_le_norm_gFrameCLM`, `isGFrame_iff_isUnit_gFrameCLM`,
  `IsGOrthonormalBasis.gFrameCLM_eq_id`, `IsGOrthonormalBasis.gSynthesisCLM_comp_gAnalysisCLM`,
  `IsGOrthonormalBasis.gAnalysisCLM_comp_gSynthesisCLM`,
  `IsGOrthonormalBasis.norm_gSynthesisCLM_apply`,
  `IsGOrthonormalBasis.norm_gAnalysisCLM_apply`, `gMixedFrameCLM`, `gMixedFrameCLM_def`,
  `gMixedFrameCLM_apply`, `adjoint_gMixedFrameCLM`, `gMixedFrameCLM_self`,
  `hasSum_gMixedFrameCLM`, `opNorm_gMixedFrameCLM_le`.
- Canonical dual g-frame (`InnerProductSpace`): `gFrameEquiv`, `coe_gFrameEquiv`,
  `coe_gFrameEquiv_symm_eq_ringInverse`, `isSelfAdjoint_ringInverse_gFrameCLM`,
  `isPositive_ringInverse_gFrameCLM`, `IsGFrameWithBounds.opNorm_ringInverse_gFrameCLM_le`,
  `canonicalDualGFrame`, `canonicalDualGFrame_def`, `canonicalDualGFrame_apply`,
  `IsGFrameWithBounds.canonicalDualGFrame`, `IsGFrame.canonicalDualGFrame`,
  `IsGFrameWithBounds.opNorm_canonicalDualGFrame_le`, `gAnalysisCLM_canonicalDualGFrame`,
  `gMixedFrameCLM_canonicalDualGFrame_right`, `gMixedFrameCLM_canonicalDualGFrame_left`,
  `hasSum_canonicalDualGFrame_right`, `hasSum_canonicalDualGFrame_left`.
- g-Riesz sequences, g-Riesz bases, and subspace canonical dual (`InnerProductSpace`):
  `IsGRieszSequenceWithBounds.le_norm_gSynthesisCLM_sq`,
  `IsGRieszSequence.injective_gSynthesisCLM`, `IsGRieszSequence.isClosed_range_gSynthesisCLM`,
  `IsGRieszBasisWithBounds.isGFrameWithBounds`, `IsGRieszBasis.isGFrame`,
  `IsGRieszBasis.bijective_gSynthesisCLM`, `IsGRieszBasis.bijective_gAnalysisCLM`,
  `IsGRieszBasis.isGBiorthonormal_canonicalDualGFrame`, `subspaceDualGFrame`,
  `IsGRieszSequenceWithBounds.isGRieszBasisWithBounds_domRestrict_range`,
  `IsGRieszSequenceWithBounds.isGBesselWithBound_subspaceDualGFrame`,
  `IsGRieszSequence.isGBessel_subspaceDualGFrame`,
  `IsGRieszSequenceWithBounds.opNorm_subspaceDualGFrame_le`,
  `IsGRieszSequence.subspaceDualGFrame_apply_adjoint_self`,
  `IsGRieszSequence.subspaceDualGFrame_apply_adjoint_ne`,
  `IsGRieszSequence.hasSum_subspaceDualGFrame_mem_range`,
  `subspaceDualGFrame_eq_canonicalDualGFrame`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Analysis operator -/

section AnalysisOperator

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {B : ℝ}

private noncomputable def gAnalysisCLMOfBound (hΛ : IsGBesselWithBound Λ B) : H →L[𝕜] lp K 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ Λ i f, hΛ.memℓp f⟩
      map_add' := fun f g ↦ by ext i; exact map_add (Λ i) f g
      map_smul' := fun c f ↦ by ext i; exact map_smul (Λ i) c f }
    (Real.sqrt B) fun f ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [h2]
      simp_rw [Real.rpow_two]
      exact (hΛ.tsum_le f).trans_eq (by rw [mul_pow, Real.sq_sqrt hΛ.nonneg])

/-- The bounded linear g-analysis operator `T_Λ : H →L[𝕜] lp K 2`, defined by `f ↦ (Λ i f)_i`
when `Λ` is a g-Bessel family and `0` otherwise. -/
noncomputable def gAnalysisCLM (Λ : ∀ i : ι, H →L[𝕜] K i) : H →L[𝕜] lp K 2 := by
  classical
  exact if h : IsGBessel Λ then gAnalysisCLMOfBound (isGBessel_iff.mp h).choose_spec else 0

/-- Coordinate evaluation of `gAnalysisCLM` for a g-Bessel family `Λ`. -/
theorem gAnalysisCLM_apply (hΛ : IsGBessel Λ) (f : H) (i : ι) :
    (gAnalysisCLM Λ f : ∀ i, K i) i = Λ i f := by
  classical
  simp only [gAnalysisCLM]
  split_ifs
  rfl

/-- Outside the g-Bessel regime, `gAnalysisCLM Λ` vanishes identically. -/
theorem gAnalysisCLM_of_not_isGBessel (hΛ : ¬ IsGBessel Λ) : gAnalysisCLM Λ = 0 := by
  classical
  simp only [gAnalysisCLM]
  split_ifs
  rfl

/-- Squared `ℓ²`-norm identity `‖gAnalysisCLM Λ f‖ ^ 2 = ∑' i, ‖Λ i f‖ ^ 2` for a g-Bessel
family `Λ`. -/
theorem norm_gAnalysisCLM_apply_sq (hΛ : IsGBessel Λ) (f : H) :
    ‖gAnalysisCLM Λ f‖ ^ 2 = ∑' i, ‖Λ i f‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (gAnalysisCLM Λ f)
  rw [h2] at h
  simpa [Real.rpow_two, gAnalysisCLM_apply hΛ] using h

/-- Operator norm bound `‖gAnalysisCLM Λ‖ ≤ √B` for a `B`-g-Bessel family `Λ`. -/
theorem IsGBesselWithBound.opNorm_gAnalysisCLM_le (hΛ : IsGBesselWithBound Λ B) :
    ‖gAnalysisCLM Λ‖ ≤ Real.sqrt B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (gAnalysisCLM Λ f)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_gAnalysisCLM_apply_sq hΛ.isGBessel, mul_pow, Real.sq_sqrt hΛ.nonneg]
  exact hΛ.tsum_le f

/-- A g-Bessel family `Λ` is g-complete if and only if its analysis operator has trivial kernel. -/
theorem isGComplete_iff_ker_gAnalysisCLM_eq_bot (hΛ : IsGBessel Λ) :
    IsGComplete Λ ↔ LinearMap.ker (gAnalysisCLM Λ).toLinearMap = ⊥ := by
  rw [isGComplete_iff, Submodule.eq_bot_iff]
  refine ⟨fun h f hf ↦ h f fun i ↦ ?_, fun h f hf ↦ h f ?_⟩
  · rw [← gAnalysisCLM_apply hΛ f i]
    have h0 : gAnalysisCLM Λ f = 0 := hf
    simp [h0]
  · rw [LinearMap.mem_ker]
    ext i
    simpa [gAnalysisCLM_apply hΛ] using hf i

end AnalysisOperator

/-! ### Synthesis, frame, and mixed frame operators -/

section SynthesisFrameMixed

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B B₁ B₂ : ℝ}

/-- The bounded linear g-synthesis operator `T_Λ^* : lp K 2 →L[𝕜] H`, defined as the Hilbert
adjoint of `gAnalysisCLM Λ`. -/
noncomputable def gSynthesisCLM (Λ : ∀ i : ι, H →L[𝕜] K i) : lp K 2 →L[𝕜] H :=
  (gAnalysisCLM Λ).adjoint

/-- Definitional equation for `InnerProductSpace.gSynthesisCLM`. -/
theorem gSynthesisCLM_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    gSynthesisCLM Λ = (gAnalysisCLM Λ).adjoint := by rfl

/-- The adjoint of `gSynthesisCLM Λ` is `gAnalysisCLM Λ`. -/
@[simp] theorem adjoint_gSynthesisCLM (Λ : ∀ i : ι, H →L[𝕜] K i) :
    (gSynthesisCLM Λ).adjoint = gAnalysisCLM Λ := (gAnalysisCLM Λ).adjoint_adjoint

/-- Adjointness relation `⟪gSynthesisCLM Λ c, f⟫_𝕜 = ⟪c, gAnalysisCLM Λ f⟫_𝕜`. -/
theorem inner_gSynthesisCLM_left (Λ : ∀ i : ι, H →L[𝕜] K i) (c : lp K 2) (f : H) :
    ⟪gSynthesisCLM Λ c, f⟫_𝕜 = ⟪c, gAnalysisCLM Λ f⟫_𝕜 :=
  (gAnalysisCLM Λ).adjoint_inner_left f c

/-- Action of `gSynthesisCLM Λ` on a single-coordinate sequence `lp.single 2 i v`. -/
theorem gSynthesisCLM_single [DecidableEq ι] (hΛ : IsGBessel Λ) (i : ι) (v : K i) :
    gSynthesisCLM Λ (lp.single 2 i v) = (Λ i).adjoint v := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [inner_gSynthesisCLM_left, lp.inner_single_left, gAnalysisCLM_apply hΛ,
    ContinuousLinearMap.adjoint_inner_left]

/-- Action of `gSynthesisCLM Λ` on a finite sum of single-coordinate sequences. -/
theorem gSynthesisCLM_sum_single [DecidableEq ι] (hΛ : IsGBessel Λ) (s : Finset ι)
    (g : ∀ i, K i) :
    gSynthesisCLM Λ (∑ i ∈ s, lp.single 2 i (g i)) = ∑ i ∈ s, (Λ i).adjoint (g i) := by
  simp [map_sum, gSynthesisCLM_single hΛ]

/-- Unconditional series representation `HasSum (fun i ↦ (Λ i).adjoint (c i)) (gSynthesisCLM Λ c)`
for any g-Bessel family `Λ` and `c : lp K 2`. -/
theorem hasSum_gSynthesisCLM (hΛ : IsGBessel Λ) (c : lp K 2) :
    HasSum (fun i ↦ (Λ i).adjoint (c i)) (gSynthesisCLM Λ c) := by
  classical
  simpa [gSynthesisCLM_single hΛ] using
    (gSynthesisCLM Λ).hasSum (lp.hasSum_single (E := K) (p := 2) ENNReal.ofNat_ne_top c)

/-- Operator norm bound `‖gSynthesisCLM Λ‖ ≤ √B` for a `B`-g-Bessel family `Λ`. -/
theorem IsGBesselWithBound.opNorm_gSynthesisCLM_le (hΛ : IsGBesselWithBound Λ B) :
    ‖gSynthesisCLM Λ‖ ≤ Real.sqrt B := by
  rw [gSynthesisCLM_def, LinearIsometryEquiv.norm_map]; exact hΛ.opNorm_gAnalysisCLM_le

/-- A g-Bessel family `Λ` on Hilbert spaces is g-complete if and only if the synthesis operator
`gSynthesisCLM Λ` has dense range. -/
theorem isGComplete_iff_dense_range_gSynthesisCLM (hΛ : IsGBessel Λ) :
    IsGComplete Λ ↔ Dense (Set.range (gSynthesisCLM Λ)) := by
  have hrange : Set.range (gSynthesisCLM Λ) =
      (LinearMap.range (gSynthesisCLM Λ).toLinearMap : Set H) := by ext f; simp
  rw [isGComplete_iff_ker_gAnalysisCLM_eq_bot hΛ, hrange,
    Submodule.dense_iff_topologicalClosure_eq_top, gSynthesisCLM_def,
    ← ContinuousLinearMap.orthogonal_ker (gAnalysisCLM Λ), Submodule.orthogonal_eq_top_iff]

/-- The bounded linear g-frame operator `S_Λ := T_Λ^* ∘ T_Λ : H →L[𝕜] H`. -/
noncomputable def gFrameCLM (Λ : ∀ i : ι, H →L[𝕜] K i) : H →L[𝕜] H :=
  (gSynthesisCLM Λ).comp (gAnalysisCLM Λ)

/-- Definitional equation for `InnerProductSpace.gFrameCLM`. -/
theorem gFrameCLM_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    gFrameCLM Λ = (gSynthesisCLM Λ).comp (gAnalysisCLM Λ) := by rfl

/-- Pointwise evaluation `gFrameCLM Λ f = gSynthesisCLM Λ (gAnalysisCLM Λ f)`. -/
theorem gFrameCLM_apply (Λ : ∀ i : ι, H →L[𝕜] K i) (f : H) :
    gFrameCLM Λ f = gSynthesisCLM Λ (gAnalysisCLM Λ f) := by rfl

/-- Sesquilinear form identity `⟪gFrameCLM Λ f, g⟫_𝕜 = ⟪gAnalysisCLM Λ f, gAnalysisCLM Λ g⟫_𝕜`. -/
theorem inner_gFrameCLM_left (Λ : ∀ i : ι, H →L[𝕜] K i) (f g : H) :
    ⟪gFrameCLM Λ f, g⟫_𝕜 = ⟪gAnalysisCLM Λ f, gAnalysisCLM Λ g⟫_𝕜 :=
  inner_gSynthesisCLM_left Λ (gAnalysisCLM Λ f) g

/-- Real quadratic form identity `RCLike.re ⟪gFrameCLM Λ f, f⟫_𝕜 = ∑' i, ‖Λ i f‖ ^ 2` for a
g-Bessel family `Λ`. -/
theorem re_inner_gFrameCLM_self (hΛ : IsGBessel Λ) (f : H) :
    RCLike.re ⟪gFrameCLM Λ f, f⟫_𝕜 = ∑' i, ‖Λ i f‖ ^ 2 := by
  rw [inner_gFrameCLM_left, inner_self_eq_norm_sq, norm_gAnalysisCLM_apply_sq hΛ]

/-- Unconditional series representation `HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (gFrameCLM Λ f)`
for a g-Bessel family `Λ`. -/
theorem hasSum_gFrameCLM (hΛ : IsGBessel Λ) (f : H) :
    HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (gFrameCLM Λ f) := by
  simpa [gFrameCLM_apply, gAnalysisCLM_apply hΛ] using hasSum_gSynthesisCLM hΛ (gAnalysisCLM Λ f)

/-- Self-adjointness of `gFrameCLM Λ`. -/
theorem isSelfAdjoint_gFrameCLM (Λ : ∀ i : ι, H →L[𝕜] K i) : IsSelfAdjoint (gFrameCLM Λ) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (gAnalysisCLM Λ)).isSelfAdjoint

/-- Positivity of `gFrameCLM Λ`. -/
theorem isPositive_gFrameCLM (Λ : ∀ i : ι, H →L[𝕜] K i) :
    ContinuousLinearMap.IsPositive (gFrameCLM Λ) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (gAnalysisCLM Λ)

/-- Operator norm bound `‖gFrameCLM Λ‖ ≤ B` for a `B`-g-Bessel family `Λ`. -/
theorem IsGBesselWithBound.opNorm_gFrameCLM_le (hΛ : IsGBesselWithBound Λ B) :
    ‖gFrameCLM Λ‖ ≤ B := by
  rw [gFrameCLM_def, gSynthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul hΛ.opNorm_gAnalysisCLM_le hΛ.opNorm_gAnalysisCLM_le
    (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hΛ.nonneg)

private lemma isSelfAdjoint_ofReal_smul_id (c : ℝ) :
    IsSelfAdjoint ((c : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
  rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
    RCLike.star_def, RCLike.conj_ofReal]

omit [CompleteSpace H] in
private lemma re_inner_ofReal_smul_self (c : ℝ) (f : H) :
    RCLike.re ⟪(c : 𝕜) • f, f⟫_𝕜 = c * ‖f‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Loewner lower bound `(A : 𝕜) • id ≤ gFrameCLM Λ` for an `(A, B)`-g-frame `Λ`. -/
theorem IsGFrameWithBounds.smul_id_le_gFrameCLM (hΛ : IsGFrameWithBounds Λ A B) :
    (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ gFrameCLM Λ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_gFrameCLM Λ).sub (isSelfAdjoint_ofReal_smul_id A), fun f ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(gFrameCLM Λ - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) f, f⟫_𝕜
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
    re_inner_gFrameCLM_self hΛ.isGBessel, re_inner_ofReal_smul_self]
  exact sub_nonneg.mpr (hΛ.lower_le f)

/-- Loewner upper bound `gFrameCLM Λ ≤ (B : 𝕜) • id` for an `(A, B)`-g-frame `Λ`. -/
theorem IsGFrameWithBounds.gFrameCLM_le_smul_id (hΛ : IsGFrameWithBounds Λ A B) :
    gFrameCLM Λ ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_ofReal_smul_id B).sub (isSelfAdjoint_gFrameCLM Λ), fun f ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪((B : 𝕜) • ContinuousLinearMap.id 𝕜 H - gFrameCLM Λ) f, f⟫_𝕜
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, map_sub,
    re_inner_gFrameCLM_self hΛ.isGBessel, re_inner_ofReal_smul_self]
  exact sub_nonneg.mpr (hΛ.le_upper f)

/-- Coercive norm bound `A * ‖f‖ ≤ ‖gFrameCLM Λ f‖` for an `(A, B)`-g-frame `Λ`. -/
theorem IsGFrameWithBounds.mul_norm_le_norm_gFrameCLM (hΛ : IsGFrameWithBounds Λ A B) (f : H) :
    A * ‖f‖ ≤ ‖gFrameCLM Λ f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 : A * ‖f‖ * ‖f‖ ≤ ‖gFrameCLM Λ f‖ * ‖f‖ := by
    calc A * ‖f‖ * ‖f‖ = A * ‖f‖ ^ 2 := by ring
      _ ≤ ∑' i, ‖Λ i f‖ ^ 2 := hΛ.lower_le f
      _ = RCLike.re ⟪gFrameCLM Λ f, f⟫_𝕜 := (re_inner_gFrameCLM_self hΛ.isGBessel f).symm
      _ ≤ ‖gFrameCLM Λ f‖ * ‖f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hf)

/-- A family `Λ` on Hilbert spaces is a g-frame if and only if its g-frame operator `gFrameCLM Λ`
is a unit in `H →L[𝕜] H`. -/
theorem isGFrame_iff_isUnit_gFrameCLM : IsGFrame Λ ↔ IsUnit (gFrameCLM Λ) := by
  refine ⟨fun hΛ ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hΛ
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (gFrameCLM Λ)
      (c := ⟨A, hAB.lower_pos.le⟩) (by exact_mod_cast hAB.lower_pos) fun f ↦ ?_
    calc ‖f‖ ^ 2 * (⟨A, hAB.lower_pos.le⟩ : ℝ≥0) = A * ‖f‖ ^ 2 := by simp [mul_comm]
      _ ≤ ∑' i, ‖Λ i f‖ ^ 2 := hAB.lower_le f
      _ = RCLike.re ⟪gFrameCLM Λ f, f⟫_𝕜 := (re_inner_gFrameCLM_self hAB.isGBessel f).symm
      _ ≤ ‖⟪gFrameCLM Λ f, f⟫_𝕜‖ := RCLike.re_le_norm _
  · have hBess : IsGBessel Λ := by
      by_contra hnot
      have hS0 : gFrameCLM Λ = 0 := by
        rw [gFrameCLM_def, gAnalysisCLM_of_not_isGBessel hnot, ContinuousLinearMap.comp_zero]
      obtain ⟨u, hu'⟩ := hu
      have h01 : (0 : H →L[𝕜] H) = 1 := by
        calc (0 : H →L[𝕜] H) = (u : H →L[𝕜] H) * (u⁻¹ : (H →L[𝕜] H)ˣ) := by
              rw [hu', hS0, zero_mul]
          _ = 1 := by exact_mod_cast u.mul_inv
      refine hnot (isGBessel_iff.mpr ⟨0, isGBesselWithBound_iff.mpr ⟨le_rfl, fun f ↦ ?_⟩⟩)
      have hf0 : f = 0 := by simpa using congr_arg (fun T : H →L[𝕜] H ↦ T f) h01.symm
      simp [hf0]
    obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hBess
    let B : ℝ := max B₀ 1
    have hB_ge_one : 1 ≤ B := le_max_right _ _
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
    have hB : IsGBesselWithBound Λ B := hB₀.mono (le_max_left _ _)
    obtain ⟨u, hu'⟩ := hu
    let Sinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
    let C : ℝ := max (‖Sinv‖ ^ 2 * B) 1
    have hC_ge_one : 1 ≤ C := le_max_right _ _
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
    refine isGFrame_iff.mpr ⟨C⁻¹, B, isGFrameWithBounds_iff.mpr
      ⟨inv_pos.mpr hC_pos, (inv_le_one_of_one_le₀ hC_ge_one).trans hB_ge_one,
        fun f ↦ ⟨hB.summable f, ?_, hB.tsum_le f⟩⟩⟩
    have hcomp : Sinv (gFrameCLM Λ f) = f := by
      have hmul : Sinv * gFrameCLM Λ = 1 := by
        rw [← hu']
        exact u.inv_val
      exact congr_arg (fun T : H →L[𝕜] H ↦ T f) hmul
    have hnorm : ‖f‖ ≤ ‖Sinv‖ * (Real.sqrt B * ‖gAnalysisCLM Λ f‖) := by
      calc ‖f‖ = ‖Sinv (gFrameCLM Λ f)‖ := by rw [hcomp]
        _ ≤ ‖Sinv‖ * ‖gSynthesisCLM Λ (gAnalysisCLM Λ f)‖ := Sinv.le_opNorm _
        _ ≤ ‖Sinv‖ * (‖gSynthesisCLM Λ‖ * ‖gAnalysisCLM Λ f‖) :=
          mul_le_mul_of_nonneg_left ((gSynthesisCLM Λ).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖Sinv‖ * (Real.sqrt B * ‖gAnalysisCLM Λ f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hB.opNorm_gSynthesisCLM_le (norm_nonneg _))
            (norm_nonneg _)
    have hsq : ‖f‖ ^ 2 ≤ C * ∑' i, ‖Λ i f‖ ^ 2 := by
      calc ‖f‖ ^ 2 ≤ (‖Sinv‖ * (Real.sqrt B * ‖gAnalysisCLM Λ f‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg f) hnorm 2
        _ = (‖Sinv‖ ^ 2 * B) * ‖gAnalysisCLM Λ f‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le]; ring
        _ ≤ C * ‖gAnalysisCLM Λ f‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ = C * ∑' i, ‖Λ i f‖ ^ 2 := by rw [norm_gAnalysisCLM_apply_sq hB.isGBessel]
    exact (inv_mul_le_iff₀ hC_pos).mpr hsq

/-- For a g-orthonormal basis `Λ`, the g-frame operator equals the identity `1`. -/
theorem IsGOrthonormalBasis.gFrameCLM_eq_id (hΛ : IsGOrthonormalBasis Λ) :
    gFrameCLM Λ = 1 := by
  obtain ⟨_, _, hparseval⟩ := isGOrthonormalBasis_iff.mp hΛ
  have hsym : ((gFrameCLM Λ - 1 : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
    ((isSelfAdjoint_gFrameCLM Λ).sub (IsSelfAdjoint.one _)).isSymmetric
  have hzero : (gFrameCLM Λ - 1 : H →L[𝕜] H) = 0 := by
    rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
      ← hsym.inner_map_self_eq_zero]
    intro f
    change ⟪(gFrameCLM Λ - 1) f, f⟫_𝕜 = 0
    rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_gFrameCLM_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, norm_gAnalysisCLM_apply_sq hΛ.isGFrame.isGBessel,
      (hparseval f).tsum_eq, sub_self]
  exact sub_eq_zero.mp hzero

/-- For a g-orthonormal basis `Λ`, `(gSynthesisCLM Λ).comp (gAnalysisCLM Λ) = 1`. -/
theorem IsGOrthonormalBasis.gSynthesisCLM_comp_gAnalysisCLM (hΛ : IsGOrthonormalBasis Λ) :
    (gSynthesisCLM Λ).comp (gAnalysisCLM Λ) = 1 := hΛ.gFrameCLM_eq_id

/-- For a g-orthonormal basis `Λ`, `(gAnalysisCLM Λ).comp (gSynthesisCLM Λ) = 1`. -/
theorem IsGOrthonormalBasis.gAnalysisCLM_comp_gSynthesisCLM (hΛ : IsGOrthonormalBasis Λ) :
    (gAnalysisCLM Λ).comp (gSynthesisCLM Λ) = 1 := by
  classical
  obtain ⟨hsame, hne, _⟩ := isGOrthonormalBasis_iff.mp hΛ
  ext1 c
  have hsingle : ∀ (i : ι) (v : K i),
      ((gAnalysisCLM Λ).comp (gSynthesisCLM Λ)) (lp.single 2 i v) = lp.single 2 i v := by
    intro i v
    ext j
    rw [ContinuousLinearMap.comp_apply, gAnalysisCLM_apply hΛ.isGFrame.isGBessel,
      gSynthesisCLM_single hΛ.isGFrame.isGBessel, lp.coeFn_single]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      refine ext_inner_right 𝕜 fun w ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, hsame j v w]
    · rw [Pi.single_eq_of_ne hji]
      refine ext_inner_right 𝕜 fun w ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, hne i j (Ne.symm hji) v w,
        inner_zero_left]
  have hs := lp.hasSum_single (E := K) (p := 2) ENNReal.ofNat_ne_top c
  have hs' := ((gAnalysisCLM Λ).comp (gSynthesisCLM Λ)).hasSum hs
  simp_rw [hsingle] at hs'
  exact hs'.unique hs

/-- For a g-orthonormal basis `Λ`, `gSynthesisCLM Λ` is isometric: `‖gSynthesisCLM Λ c‖ = ‖c‖`. -/
theorem IsGOrthonormalBasis.norm_gSynthesisCLM_apply (hΛ : IsGOrthonormalBasis Λ) (c : lp K 2) :
    ‖gSynthesisCLM Λ c‖ = ‖c‖ := by
  have hsq : ‖gSynthesisCLM Λ c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_gSynthesisCLM_left,
      ← ContinuousLinearMap.comp_apply, hΛ.gAnalysisCLM_comp_gSynthesisCLM,
      one_apply_eq_self, inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (gSynthesisCLM Λ c), norm_nonneg c]

/-- For a g-orthonormal basis `Λ`, `gAnalysisCLM Λ` is isometric: `‖gAnalysisCLM Λ f‖ = ‖f‖`. -/
theorem IsGOrthonormalBasis.norm_gAnalysisCLM_apply (hΛ : IsGOrthonormalBasis Λ) (f : H) :
    ‖gAnalysisCLM Λ f‖ = ‖f‖ := by
  obtain ⟨_, _, hparseval⟩ := isGOrthonormalBasis_iff.mp hΛ
  have hsq : ‖gAnalysisCLM Λ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_gAnalysisCLM_apply_sq hΛ.isGFrame.isGBessel, (hparseval f).tsum_eq]
  nlinarith [norm_nonneg (gAnalysisCLM Λ f), norm_nonneg f]

/-- The bounded linear mixed g-frame operator `S_{Λ, Θ} := T_Λ^* ∘ T_Θ : H →L[𝕜] H`. -/
noncomputable def gMixedFrameCLM (Λ Θ : ∀ i : ι, H →L[𝕜] K i) : H →L[𝕜] H :=
  (gSynthesisCLM Λ).comp (gAnalysisCLM Θ)

/-- Definitional equation for `InnerProductSpace.gMixedFrameCLM`. -/
theorem gMixedFrameCLM_def (Λ Θ : ∀ i : ι, H →L[𝕜] K i) :
    gMixedFrameCLM Λ Θ = (gSynthesisCLM Λ).comp (gAnalysisCLM Θ) := by rfl

/-- Pointwise evaluation `gMixedFrameCLM Λ Θ f = gSynthesisCLM Λ (gAnalysisCLM Θ f)`. -/
theorem gMixedFrameCLM_apply (Λ Θ : ∀ i : ι, H →L[𝕜] K i) (f : H) :
    gMixedFrameCLM Λ Θ f = gSynthesisCLM Λ (gAnalysisCLM Θ f) := by rfl

/-- The adjoint of `gMixedFrameCLM Λ Θ` is `gMixedFrameCLM Θ Λ`. -/
@[simp] theorem adjoint_gMixedFrameCLM (Λ Θ : ∀ i : ι, H →L[𝕜] K i) :
    (gMixedFrameCLM Λ Θ).adjoint = gMixedFrameCLM Θ Λ := by
  rw [gMixedFrameCLM_def, ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM,
    ← gSynthesisCLM_def, gMixedFrameCLM_def]

/-- The mixed g-frame operator of a family with itself equals its g-frame operator. -/
@[simp] theorem gMixedFrameCLM_self (Λ : ∀ i : ι, H →L[𝕜] K i) :
    gMixedFrameCLM Λ Λ = gFrameCLM Λ := by rfl

/-- Unconditional series representation
`HasSum (fun i ↦ (Λ i).adjoint (Θ i f)) (gMixedFrameCLM Λ Θ f)` for g-Bessel families `Λ`, `Θ`. -/
theorem hasSum_gMixedFrameCLM (hΛ : IsGBessel Λ) (hΘ : IsGBessel Θ) (f : H) :
    HasSum (fun i ↦ (Λ i).adjoint (Θ i f)) (gMixedFrameCLM Λ Θ f) := by
  simpa [gMixedFrameCLM_apply, gAnalysisCLM_apply hΘ] using
    hasSum_gSynthesisCLM hΛ (gAnalysisCLM Θ f)

/-- Operator norm bound `‖gMixedFrameCLM Λ Θ‖ ≤ √(B₁ * B₂)` for `B₁`- and `B₂`-g-Bessel
families `Λ` and `Θ`. -/
theorem opNorm_gMixedFrameCLM_le (hΛ : IsGBesselWithBound Λ B₁) (hΘ : IsGBesselWithBound Θ B₂) :
    ‖gMixedFrameCLM Λ Θ‖ ≤ Real.sqrt (B₁ * B₂) := by
  rw [gMixedFrameCLM_def, Real.sqrt_mul hΛ.nonneg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hΛ.opNorm_gSynthesisCLM_le hΘ.opNorm_gAnalysisCLM_le
      (norm_nonneg _) (Real.sqrt_nonneg B₁))

end SynthesisFrameMixed

/-! ### Canonical dual g-frame -/

section CanonicalDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by the g-frame operator `gFrameCLM Λ` of
a g-frame `Λ`. -/
noncomputable def gFrameEquiv (hΛ : IsGFrame Λ) : H ≃L[𝕜] H :=
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (isGFrame_iff_isUnit_gFrameCLM.mp hΛ)
  ContinuousLinearEquiv.ofBijective (gFrameCLM Λ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- The underlying continuous linear map of `gFrameEquiv hΛ` is `gFrameCLM Λ`. -/
@[simp] theorem coe_gFrameEquiv (hΛ : IsGFrame Λ) :
    (gFrameEquiv hΛ : H →L[𝕜] H) = gFrameCLM Λ := by ext f; rfl

/-- Pointwise application of `gFrameEquiv hΛ` agrees with `gFrameCLM Λ`. -/
@[simp] theorem gFrameEquiv_apply (hΛ : IsGFrame Λ) (f : H) :
    gFrameEquiv hΛ f = gFrameCLM Λ f := by rfl

/-- Right-inverse identity `(gFrameCLM Λ).comp (Ring.inverse (gFrameCLM Λ)) = 1` for a
g-frame `Λ`. -/
theorem gFrameCLM_comp_ringInverse (hΛ : IsGFrame Λ) :
    (gFrameCLM Λ).comp (Ring.inverse (gFrameCLM Λ)) = 1 :=
  Ring.mul_inverse_cancel _ (isGFrame_iff_isUnit_gFrameCLM.mp hΛ)

/-- Left-inverse identity `(Ring.inverse (gFrameCLM Λ)).comp (gFrameCLM Λ) = 1` for a
g-frame `Λ`. -/
theorem ringInverse_comp_gFrameCLM (hΛ : IsGFrame Λ) :
    (Ring.inverse (gFrameCLM Λ)).comp (gFrameCLM Λ) = 1 :=
  Ring.inverse_mul_cancel _ (isGFrame_iff_isUnit_gFrameCLM.mp hΛ)

/-- The inverse of `gFrameEquiv hΛ` as a continuous linear map equals
`Ring.inverse (gFrameCLM Λ)`. -/
theorem coe_gFrameEquiv_symm_eq_ringInverse (hΛ : IsGFrame Λ) :
    ((gFrameEquiv hΛ).symm : H →L[𝕜] H) = Ring.inverse (gFrameCLM Λ) := by
  let u : (H →L[𝕜] H)ˣ :=
    { val := gFrameCLM Λ
      inv := ((gFrameEquiv hΛ).symm : H →L[𝕜] H)
      val_inv := by ext f; exact (gFrameEquiv hΛ).apply_symm_apply f
      inv_val := by ext f; exact (gFrameEquiv hΛ).symm_apply_apply f }
  exact (Ring.inverse_unit u).symm

/-- Self-adjointness of `Ring.inverse (gFrameCLM Λ)` for every fiberwise operator family `Λ`. -/
theorem isSelfAdjoint_ringInverse_gFrameCLM (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsSelfAdjoint (Ring.inverse (gFrameCLM Λ)) := by
  by_cases hu : IsUnit (gFrameCLM Λ)
  · have hΛ : IsGFrame Λ := isGFrame_iff_isUnit_gFrameCLM.mpr hu
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    set y : H := Ring.inverse (gFrameCLM Λ) f
    set z : H := Ring.inverse (gFrameCLM Λ) g
    have hy : gFrameCLM Λ y = f := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ, one_apply_eq_self]
    have hz : gFrameCLM Λ z = g := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ, one_apply_eq_self]
    calc ⟪y, g⟫_𝕜 = ⟪y, gFrameCLM Λ z⟫_𝕜 := by rw [hz]
      _ = ⟪gFrameCLM Λ y, z⟫_𝕜 := ((isSelfAdjoint_gFrameCLM Λ).isSymmetric y z).symm
      _ = ⟪f, z⟫_𝕜 := by rw [hy]
  · rw [Ring.inverse_non_unit _ hu]; exact IsSelfAdjoint.zero _

/-- Positivity of `Ring.inverse (gFrameCLM Λ)` for every fiberwise operator family `Λ`. -/
theorem isPositive_ringInverse_gFrameCLM (Λ : ∀ i : ι, H →L[𝕜] K i) :
    ContinuousLinearMap.IsPositive (Ring.inverse (gFrameCLM Λ)) := by
  by_cases hu : IsUnit (gFrameCLM Λ)
  · have hΛ : IsGFrame Λ := isGFrame_iff_isUnit_gFrameCLM.mpr hu
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨isSelfAdjoint_ringInverse_gFrameCLM Λ, fun f ↦ ?_⟩
    set y : H := Ring.inverse (gFrameCLM Λ) f
    have hy : gFrameCLM Λ y = f := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ, one_apply_eq_self]
    change 0 ≤ RCLike.re ⟪y, f⟫_𝕜
    rw [← hy]
    exact (isPositive_gFrameCLM Λ).re_inner_nonneg_right y
  · rw [Ring.inverse_non_unit _ hu]; exact ContinuousLinearMap.isPositive_zero

/-- Operator norm bound `‖Ring.inverse (gFrameCLM Λ)‖ ≤ A⁻¹` for an `(A, B)`-g-frame `Λ`. -/
theorem IsGFrameWithBounds.opNorm_ringInverse_gFrameCLM_le (hΛ : IsGFrameWithBounds Λ A B) :
    ‖Ring.inverse (gFrameCLM Λ)‖ ≤ A⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hΛ.lower_pos.le) fun f ↦ ?_
  have hmul := hΛ.mul_norm_le_norm_gFrameCLM (Ring.inverse (gFrameCLM Λ) f)
  have hid : gFrameCLM Λ (Ring.inverse (gFrameCLM Λ) f) = f := by
    rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ.isGFrame, one_apply_eq_self]
  rw [hid] at hmul
  exact (le_inv_mul_iff₀ hΛ.lower_pos).mpr hmul

/-- The canonical dual g-frame `i ↦ Λ i ∘ S_Λ⁻¹` of a fiberwise operator family `Λ`. -/
noncomputable def canonicalDualGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] K i :=
  (Λ i).comp (Ring.inverse (gFrameCLM Λ))

/-- Definitional equation for `InnerProductSpace.canonicalDualGFrame`. -/
theorem canonicalDualGFrame_def (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) :
    canonicalDualGFrame Λ i = (Λ i).comp (Ring.inverse (gFrameCLM Λ)) := by rfl

/-- Pointwise evaluation `canonicalDualGFrame Λ i f = Λ i (Ring.inverse (gFrameCLM Λ) f)`. -/
@[simp, grind =] theorem canonicalDualGFrame_apply (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) (f : H) :
    canonicalDualGFrame Λ i f = Λ i (Ring.inverse (gFrameCLM Λ) f) := by rfl

/-- The canonical dual of an `(A, B)`-g-frame is a `(B⁻¹, A⁻¹)`-g-frame. -/
theorem IsGFrameWithBounds.canonicalDualGFrame (hΛ : IsGFrameWithBounds Λ A B) :
    IsGFrameWithBounds (InnerProductSpace.canonicalDualGFrame Λ) B⁻¹ A⁻¹ := by
  rw [isGFrameWithBounds_iff]
  refine ⟨inv_pos.mpr hΛ.upper_pos, inv_anti₀ hΛ.lower_pos hΛ.le, fun f ↦ ?_⟩
  set y : H := Ring.inverse (gFrameCLM Λ) f
  have hy : gFrameCLM Λ y = f := by
    rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ.isGFrame, one_apply_eq_self]
  refine ⟨hΛ.summable y, ?_, ?_⟩
  · have hnorm : ‖f‖ ≤ Real.sqrt B * ‖gAnalysisCLM Λ y‖ := by
      calc ‖f‖ = ‖gSynthesisCLM Λ (gAnalysisCLM Λ y)‖ := by rw [← gFrameCLM_apply, hy]
        _ ≤ ‖gSynthesisCLM Λ‖ * ‖gAnalysisCLM Λ y‖ := (gSynthesisCLM Λ).le_opNorm _
        _ ≤ Real.sqrt B * ‖gAnalysisCLM Λ y‖ :=
          mul_le_mul_of_nonneg_right hΛ.isGBesselWithBound.opNorm_gSynthesisCLM_le (norm_nonneg _)
    have hsq : ‖f‖ ^ 2 ≤ B * ∑' i, ‖Λ i y‖ ^ 2 := by
      calc ‖f‖ ^ 2 ≤ (Real.sqrt B * ‖gAnalysisCLM Λ y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg f) hnorm 2
        _ = B * ‖gAnalysisCLM Λ y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hΛ.upper_pos.le]
        _ = B * ∑' i, ‖Λ i y‖ ^ 2 := by rw [norm_gAnalysisCLM_apply_sq hΛ.isGBessel]
    exact (inv_mul_le_iff₀ hΛ.upper_pos).mpr hsq
  · calc (∑' i, ‖Λ i y‖ ^ 2) = RCLike.re ⟪gFrameCLM Λ y, y⟫_𝕜 :=
          (re_inner_gFrameCLM_self hΛ.isGBessel y).symm
      _ = RCLike.re ⟪f, y⟫_𝕜 := by rw [hy]
      _ ≤ ‖f‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm f y)
      _ ≤ ‖f‖ * (‖Ring.inverse (gFrameCLM Λ)‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((Ring.inverse (gFrameCLM Λ)).le_opNorm f) (norm_nonneg f)
      _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hΛ.opNorm_ringInverse_gFrameCLM_le (norm_nonneg f))
            (norm_nonneg f)
      _ = A⁻¹ * ‖f‖ ^ 2 := by ring

/-- The canonical dual of a g-frame is a g-frame. -/
theorem IsGFrame.canonicalDualGFrame (hΛ : IsGFrame Λ) :
    IsGFrame (InnerProductSpace.canonicalDualGFrame Λ) :=
  let ⟨_, _, hAB⟩ := isGFrame_iff.mp hΛ; hAB.canonicalDualGFrame.isGFrame

/-- Uniform fiber operator-norm bound `‖canonicalDualGFrame Λ i‖ ≤ (√A)⁻¹` for an
`(A, B)`-g-frame `Λ`. -/
theorem IsGFrameWithBounds.opNorm_canonicalDualGFrame_le (hΛ : IsGFrameWithBounds Λ A B) (i : ι) :
    ‖InnerProductSpace.canonicalDualGFrame Λ i‖ ≤ (Real.sqrt A)⁻¹ := by
  simpa only [Real.sqrt_inv] using hΛ.canonicalDualGFrame.isGBesselWithBound.opNorm_le i

/-- Factorization `gAnalysisCLM (canonicalDualGFrame Λ) = (gAnalysisCLM Λ).comp S_Λ⁻¹` for a
g-frame `Λ`. -/
theorem gAnalysisCLM_canonicalDualGFrame (hΛ : IsGFrame Λ) :
    gAnalysisCLM (canonicalDualGFrame Λ) = (gAnalysisCLM Λ).comp (Ring.inverse (gFrameCLM Λ)) := by
  ext f i
  simp [gAnalysisCLM_apply hΛ.canonicalDualGFrame.isGBessel, gAnalysisCLM_apply hΛ.isGBessel]

/-- Operator reconstruction `gMixedFrameCLM Λ (canonicalDualGFrame Λ) = 1` for a g-frame `Λ`. -/
theorem gMixedFrameCLM_canonicalDualGFrame_right (hΛ : IsGFrame Λ) :
    gMixedFrameCLM Λ (canonicalDualGFrame Λ) = 1 := by
  rw [gMixedFrameCLM_def, gAnalysisCLM_canonicalDualGFrame hΛ, ← ContinuousLinearMap.comp_assoc,
    ← gFrameCLM_def]
  exact gFrameCLM_comp_ringInverse hΛ

/-- Operator reconstruction `gMixedFrameCLM (canonicalDualGFrame Λ) Λ = 1` for a g-frame `Λ`. -/
theorem gMixedFrameCLM_canonicalDualGFrame_left (hΛ : IsGFrame Λ) :
    gMixedFrameCLM (canonicalDualGFrame Λ) Λ = 1 := by
  have h := congr_arg ContinuousLinearMap.adjoint (gMixedFrameCLM_canonicalDualGFrame_right hΛ)
  simpa only [adjoint_gMixedFrameCLM, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id] using h

/-- Unconditional canonical-dual reconstruction
`HasSum (fun i ↦ (Λ i).adjoint (canonicalDualGFrame Λ i f)) f` for a g-frame `Λ`. -/
theorem hasSum_canonicalDualGFrame_right (hΛ : IsGFrame Λ) (f : H) :
    HasSum (fun i ↦ (Λ i).adjoint (canonicalDualGFrame Λ i f)) f := by
  simpa [gMixedFrameCLM_canonicalDualGFrame_right hΛ] using
    hasSum_gMixedFrameCLM hΛ.isGBessel hΛ.canonicalDualGFrame.isGBessel f

/-- Unconditional adjoint canonical-dual reconstruction
`HasSum (fun i ↦ (canonicalDualGFrame Λ i).adjoint (Λ i f)) f` for a g-frame `Λ`. -/
theorem hasSum_canonicalDualGFrame_left (hΛ : IsGFrame Λ) (f : H) :
    HasSum (fun i ↦ (canonicalDualGFrame Λ i).adjoint (Λ i f)) f := by
  simpa [gMixedFrameCLM_canonicalDualGFrame_left hΛ] using
    hasSum_gMixedFrameCLM hΛ.canonicalDualGFrame.isGBessel hΛ.isGBessel f

end CanonicalDual

/-! ### g-Riesz sequences, g-Riesz bases, and subspace canonical dual -/

section RieszAndSubspaceDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- Lower `ℓ²` synthesis inequality `A * ‖c‖ ^ 2 ≤ ‖gSynthesisCLM Λ c‖ ^ 2` for an
`(A, B)`-g-Riesz sequence `Λ`. -/
theorem IsGRieszSequenceWithBounds.le_norm_gSynthesisCLM_sq
    (hΛ : IsGRieszSequenceWithBounds Λ A B) (c : lp K 2) :
    A * ‖c‖ ^ 2 ≤ ‖gSynthesisCLM Λ c‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hs : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (Λ i).adjoint (c i)) atTop
      (𝓝 (gSynthesisCLM Λ c)) := hasSum_gSynthesisCLM hΛ.isGBessel c
  have hn : HasSum (fun i ↦ ‖c i‖ ^ 2) (‖c‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
  exact le_of_tendsto_of_tendsto (hn.const_mul A)
    ((continuous_pow 2).continuousAt.tendsto.comp hs.norm)
    (Eventually.of_forall fun s ↦ hΛ.lower_le s c)

private lemma IsGRieszSequenceWithBounds.antilipschitz_gSynthesisCLM
    (hΛ : IsGRieszSequenceWithBounds Λ A B) :
    AntilipschitzWith (⟨Real.sqrt A, Real.sqrt_nonneg A⟩ : ℝ≥0)⁻¹ (gSynthesisCLM Λ) := by
  let cA : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg A⟩
  exact (gSynthesisCLM Λ).antilipschitz_of_bound (K := cA⁻¹) fun c ↦ by
    rw [NNReal.coe_inv]
    refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hΛ.lower_pos)).mpr ?_
    rw [← Real.sqrt_sq (norm_nonneg (gSynthesisCLM Λ c)), ← Real.sqrt_sq (norm_nonneg c),
      ← Real.sqrt_mul hΛ.lower_pos.le]
    exact Real.sqrt_le_sqrt (hΛ.le_norm_gSynthesisCLM_sq c)

/-- The synthesis operator of a g-Riesz sequence is injective. -/
theorem IsGRieszSequence.injective_gSynthesisCLM (hΛ : IsGRieszSequence Λ) :
    Function.Injective (gSynthesisCLM Λ) :=
  let ⟨_, _, hAB⟩ := isGRieszSequence_iff.mp hΛ; hAB.antilipschitz_gSynthesisCLM.injective

/-- The synthesis operator of a g-Riesz sequence has closed range in `H`. -/
theorem IsGRieszSequence.isClosed_range_gSynthesisCLM (hΛ : IsGRieszSequence Λ) :
    IsClosed (Set.range (gSynthesisCLM Λ)) :=
  let ⟨_, _, hAB⟩ := isGRieszSequence_iff.mp hΛ
  hAB.antilipschitz_gSynthesisCLM.isClosed_range (gSynthesisCLM Λ).uniformContinuous

/-- Completeness of the range submodule of `gSynthesisCLM Λ` for a g-Riesz sequence `Λ`. -/
theorem IsGRieszSequence.completeSpace_range_gSynthesisCLM (hΛ : IsGRieszSequence Λ) :
    CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap) := by
  have hclosed : IsClosed (LinearMap.range (gSynthesisCLM Λ).toLinearMap : Set H) := by
    rw [LinearMap.coe_range]
    exact hΛ.isClosed_range_gSynthesisCLM
  exact hclosed.completeSpace_coe

/-- The synthesis operator of a g-Riesz basis is bijective. -/
theorem IsGRieszBasis.bijective_gSynthesisCLM (hΛ : IsGRieszBasis Λ) :
    Function.Bijective (gSynthesisCLM Λ) := by
  obtain ⟨A, B, hAB⟩ := isGRieszBasis_iff_exists_bounds.mp hΛ
  have hdense : (LinearMap.range (gSynthesisCLM Λ).toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
    exact (isGComplete_iff_dense_range_gSynthesisCLM
      hAB.isGRieszSequenceWithBounds.isGBessel).mp hAB.isGComplete
  exact (gSynthesisCLM Λ).bijective_iff_dense_range_and_antilipschitz.mpr
    ⟨hdense, _, hAB.isGRieszSequenceWithBounds.antilipschitz_gSynthesisCLM⟩

/-- The analysis operator of a g-Riesz basis is bijective. -/
theorem IsGRieszBasis.bijective_gAnalysisCLM (hΛ : IsGRieszBasis Λ) :
    Function.Bijective (gAnalysisCLM Λ) := by
  have hbij := hΛ.bijective_gSynthesisCLM
  let e : lp K 2 ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective (gSynthesisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let eInvAdj : lp K 2 →L[𝕜] H := (e.symm : H →L[𝕜] lp K 2).adjoint
  have hleft : eInvAdj.comp (gAnalysisCLM Λ) = 1 := by
    have h1 : (gSynthesisCLM Λ).comp (e.symm : H →L[𝕜] lp K 2) = 1 := by
      ext f; exact e.apply_symm_apply f
    have h2 := congr_arg ContinuousLinearMap.adjoint h1
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2
  have hright : (gAnalysisCLM Λ).comp eInvAdj = 1 := by
    have h1 : (e.symm : H →L[𝕜] lp K 2).comp (gSynthesisCLM Λ) = 1 := by
      ext1 c; exact e.symm_apply_apply c
    have h2 := congr_arg ContinuousLinearMap.adjoint h1
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using h2
  exact ⟨Function.LeftInverse.injective (f := gAnalysisCLM Λ) (g := eInvAdj) fun f ↦
      congr_arg (fun T : H →L[𝕜] H ↦ T f) hleft,
    Function.RightInverse.surjective (f := gAnalysisCLM Λ) (g := eInvAdj) fun c ↦
      congr_arg (fun T : lp K 2 →L[𝕜] lp K 2 ↦ T c) hright⟩

/-- Every `(A, B)`-g-Riesz basis is an `(A, B)`-g-frame. -/
theorem IsGRieszBasisWithBounds.isGFrameWithBounds (hΛ : IsGRieszBasisWithBounds Λ A B) :
    IsGFrameWithBounds Λ A B := by
  have hBess := hΛ.isGRieszSequenceWithBounds.isGBesselWithBound
  rw [isGFrameWithBounds_iff]
  refine ⟨hΛ.isGRieszSequenceWithBounds.lower_pos, hΛ.isGRieszSequenceWithBounds.le,
    fun f ↦ ⟨hBess.summable f, ?_, hBess.tsum_le f⟩⟩
  obtain ⟨c, rfl⟩ := hΛ.isGRieszBasis.bijective_gSynthesisCLM.2 f
  rw [← norm_gAnalysisCLM_apply_sq hBess.isGBessel]
  by_cases hUc : ‖gSynthesisCLM Λ c‖ ^ 2 = 0
  · rw [hUc, mul_zero]; exact sq_nonneg _
  have h1 : ‖gSynthesisCLM Λ c‖ ^ 2 ≤ ‖c‖ * ‖gAnalysisCLM Λ (gSynthesisCLM Λ c)‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (gSynthesisCLM Λ c), inner_gSynthesisCLM_left]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : ‖gSynthesisCLM Λ c‖ ^ 2 * (A * ‖gSynthesisCLM Λ c‖ ^ 2) ≤
      ‖gSynthesisCLM Λ c‖ ^ 2 * ‖gAnalysisCLM Λ (gSynthesisCLM Λ c)‖ ^ 2 := by
    calc ‖gSynthesisCLM Λ c‖ ^ 2 * (A * ‖gSynthesisCLM Λ c‖ ^ 2)
        = A * (‖gSynthesisCLM Λ c‖ ^ 2) ^ 2 := by ring
      _ ≤ A * (‖c‖ * ‖gAnalysisCLM Λ (gSynthesisCLM Λ c)‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h1 2)
          hΛ.isGRieszSequenceWithBounds.lower_pos.le
      _ = (A * ‖c‖ ^ 2) * ‖gAnalysisCLM Λ (gSynthesisCLM Λ c)‖ ^ 2 := by ring
      _ ≤ ‖gSynthesisCLM Λ c‖ ^ 2 * ‖gAnalysisCLM Λ (gSynthesisCLM Λ c)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hΛ.isGRieszSequenceWithBounds.le_norm_gSynthesisCLM_sq c)
          (sq_nonneg _)
  exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hUc))

/-- Every g-Riesz basis is a g-frame. -/
theorem IsGRieszBasis.isGFrame (hΛ : IsGRieszBasis Λ) : IsGFrame Λ :=
  let ⟨_, _, hAB⟩ := isGRieszBasis_iff_exists_bounds.mp hΛ
  hAB.isGFrameWithBounds.isGFrame

private lemma IsGRieszBasis.gAnalysisCLM_canonicalDualGFrame_gSynthesisCLM
    (hΛ : IsGRieszBasis Λ) (c : lp K 2) :
    gAnalysisCLM (canonicalDualGFrame Λ) (gSynthesisCLM Λ c) = c := by
  apply hΛ.isGRieszSequence.injective_gSynthesisCLM
  rw [← gMixedFrameCLM_apply, gMixedFrameCLM_canonicalDualGFrame_right hΛ.isGFrame,
    one_apply_eq_self]

/-- For a g-Riesz basis `Λ`, `canonicalDualGFrame Λ i ((Λ i).adjoint v) = v`. -/
theorem IsGRieszBasis.canonicalDualGFrame_apply_adjoint_self (hΛ : IsGRieszBasis Λ)
    (i : ι) (v : K i) : canonicalDualGFrame Λ i ((Λ i).adjoint v) = v := by
  classical
  have hc := hΛ.gAnalysisCLM_canonicalDualGFrame_gSynthesisCLM (lp.single 2 i v)
  have hi := congr_arg (fun x : lp K 2 ↦ (x : ∀ j, K j) i) hc
  simpa [gAnalysisCLM_apply hΛ.isGFrame.canonicalDualGFrame.isGBessel,
    gSynthesisCLM_single hΛ.isGFrame.isGBessel] using hi

/-- For a g-Riesz basis `Λ` and `i ≠ j`, `canonicalDualGFrame Λ i ((Λ j).adjoint v) = 0`. -/
theorem IsGRieszBasis.canonicalDualGFrame_apply_adjoint_ne (hΛ : IsGRieszBasis Λ)
    {i j : ι} (hij : i ≠ j) (v : K j) : canonicalDualGFrame Λ i ((Λ j).adjoint v) = 0 := by
  classical
  have hc := hΛ.gAnalysisCLM_canonicalDualGFrame_gSynthesisCLM (lp.single 2 j v)
  have hi := congr_arg (fun x : lp K 2 ↦ (x : ∀ k, K k) i) hc
  simpa [gAnalysisCLM_apply hΛ.isGFrame.canonicalDualGFrame.isGBessel,
    gSynthesisCLM_single hΛ.isGFrame.isGBessel, Pi.single_eq_of_ne hij] using hi

/-- A g-Riesz basis `Λ` and its canonical dual `canonicalDualGFrame Λ` are g-biorthonormal. -/
theorem IsGRieszBasis.isGBiorthonormal_canonicalDualGFrame (hΛ : IsGRieszBasis Λ) :
    IsGBiorthonormal Λ (canonicalDualGFrame Λ) := by
  rw [isGBiorthonormal_iff]
  refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right, hΛ.canonicalDualGFrame_apply_adjoint_self]
  · rw [ContinuousLinearMap.adjoint_inner_right,
      hΛ.canonicalDualGFrame_apply_adjoint_ne hij.symm, inner_zero_left]

private lemma adjoint_mem_range_gSynthesisCLM (hΛ : IsGBessel Λ) (i : ι) (v : K i) :
    (Λ i).adjoint v ∈ LinearMap.range (gSynthesisCLM Λ).toLinearMap := by
  classical
  exact ⟨lp.single 2 i v, gSynthesisCLM_single hΛ i v⟩

private lemma coe_adjoint_comp_subtypeL_range (hΛ : IsGBessel Λ)
    [CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap)] (i : ι) (v : K i) :
    ((((Λ i).comp (LinearMap.range (gSynthesisCLM Λ).toLinearMap).subtypeL).adjoint v :
      LinearMap.range (gSynthesisCLM Λ).toLinearMap) : H) = (Λ i).adjoint v := by
  let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
  have hmem : (Λ i).adjoint v ∈ M := adjoint_mem_range_gSynthesisCLM hΛ i v
  have heq : ((Λ i).comp M.subtypeL).adjoint v = ⟨(Λ i).adjoint v, hmem⟩ := by
    refine ext_inner_right 𝕜 fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ← ContinuousLinearMap.adjoint_inner_left]
    rfl
  exact congr_arg Subtype.val heq

/-- Restricting an `(A, B)`-g-Riesz sequence `Λ` to the range submodule of `gSynthesisCLM Λ`
yields an `(A, B)`-g-Riesz basis of that closed subspace. -/
theorem IsGRieszSequenceWithBounds.isGRieszBasisWithBounds_domRestrict_range
    (hΛ : IsGRieszSequenceWithBounds Λ A B)
    [CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap)] :
    IsGRieszBasisWithBounds
      (fun j ↦ (Λ j).comp (LinearMap.range (gSynthesisCLM Λ).toLinearMap).subtypeL) A B := by
  let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
  rw [isGRieszBasisWithBounds_iff, isGComplete_iff, isGRieszSequenceWithBounds_iff]
  refine ⟨fun w hw ↦ ?_, hΛ.lower_pos, hΛ.le, fun s g ↦ ?_⟩
  · have hker : (w : H) ∈ LinearMap.ker (gAnalysisCLM Λ).toLinearMap := by
      rw [LinearMap.mem_ker]
      ext j
      simpa [gAnalysisCLM_apply hΛ.isGBessel] using hw j
    have horth : (w : H) ∈ Mᗮ := by
      rw [ContinuousLinearMap.orthogonal_range, adjoint_gSynthesisCLM]
      exact hker
    have hinner : ⟪(w : H), (w : H)⟫_𝕜 = 0 := horth (w : H) w.property
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  · have hsum_coe : ((∑ i ∈ s, ((Λ i).comp M.subtypeL).adjoint (g i) : M) : H) =
        ∑ i ∈ s, (Λ i).adjoint (g i) :=
      (map_sum M.subtypeL _ s).trans
        (Finset.sum_congr rfl fun i _ ↦ coe_adjoint_comp_subtypeL_range hΛ.isGBessel i (g i))
    have hnorm : ‖∑ i ∈ s, ((Λ i).comp M.subtypeL).adjoint (g i)‖ =
        ‖∑ i ∈ s, (Λ i).adjoint (g i)‖ := by
      rw [← hsum_coe]; rfl
    rw [hnorm]
    exact ⟨hΛ.lower_le s g, hΛ.le_upper s g⟩

/-- The subspace canonical dual of a g-Riesz sequence `Λ`, defined on the closed range
`M = range (gSynthesisCLM Λ)` as the canonical dual of the restricted g-Riesz basis composed with
the orthogonal projection onto `M`, and `0` when `¬ IsGRieszSequence Λ`. -/
noncomputable def subspaceDualGFrame (Λ : ∀ i : ι, H →L[𝕜] K i) (i : ι) : H →L[𝕜] K i := by
  classical
  exact if h : IsGRieszSequence Λ then
    let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
    have : CompleteSpace M := h.completeSpace_range_gSynthesisCLM
    (canonicalDualGFrame (fun j ↦ (Λ j).comp M.subtypeL) i).comp
      (M.starProjection.codRestrict M (Submodule.starProjection_apply_mem M))
  else 0

/-- Outside the g-Riesz sequence regime, `subspaceDualGFrame Λ i` vanishes identically. -/
theorem subspaceDualGFrame_of_not_isGRieszSequence (hΛ : ¬ IsGRieszSequence Λ) (i : ι) :
    subspaceDualGFrame Λ i = 0 := by
  classical
  simp only [subspaceDualGFrame]
  split_ifs
  rfl

/-- Factorization of `subspaceDualGFrame Λ i` through orthogonal projection onto
`M = range (gSynthesisCLM Λ)` for a g-Riesz sequence `Λ`. -/
theorem subspaceDualGFrame_eq_comp_starProjection (hΛ : IsGRieszSequence Λ)
    [CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap)] (i : ι) :
    subspaceDualGFrame Λ i =
      (canonicalDualGFrame
        (fun j ↦ (Λ j).comp (LinearMap.range (gSynthesisCLM Λ).toLinearMap).subtypeL) i).comp
        ((LinearMap.range (gSynthesisCLM Λ).toLinearMap).starProjection.codRestrict
          (LinearMap.range (gSynthesisCLM Λ).toLinearMap)
          (Submodule.starProjection_apply_mem _)) := by
  classical
  simp only [subspaceDualGFrame]
  split_ifs
  rfl

/-- The subspace canonical dual of an `(A, B)`-g-Riesz sequence is an `A⁻¹`-g-Bessel family. -/
theorem IsGRieszSequenceWithBounds.isGBesselWithBound_subspaceDualGFrame
    (hΛ : IsGRieszSequenceWithBounds Λ A B) :
    IsGBesselWithBound (subspaceDualGFrame Λ) A⁻¹ := by
  let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
  have : CompleteSpace M := hΛ.isGRieszSequence.completeSpace_range_gSynthesisCLM
  let P : H →L[𝕜] M := M.starProjection.codRestrict M (Submodule.starProjection_apply_mem M)
  have hdual : IsGFrameWithBounds (canonicalDualGFrame (fun j ↦ (Λ j).comp M.subtypeL)) B⁻¹ A⁻¹ :=
    hΛ.isGRieszBasisWithBounds_domRestrict_range.isGFrameWithBounds.canonicalDualGFrame
  rw [isGBesselWithBound_iff]
  refine ⟨inv_nonneg.mpr hΛ.lower_pos.le, fun f ↦ ?_⟩
  have heval : ∀ i, subspaceDualGFrame Λ i f =
      canonicalDualGFrame (fun j ↦ (Λ j).comp M.subtypeL) i (P f) := fun i ↦ by
    rw [subspaceDualGFrame_eq_comp_starProjection hΛ.isGRieszSequence i]; rfl
  simp_rw [heval]
  refine ⟨hdual.summable (P f), (hdual.le_upper (P f)).trans ?_⟩
  have hP : ‖P f‖ ≤ ‖f‖ := M.norm_starProjection_apply_le f
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2)
    (inv_nonneg.mpr hΛ.lower_pos.le)

/-- The subspace canonical dual of a g-Riesz sequence is a g-Bessel family. -/
theorem IsGRieszSequence.isGBessel_subspaceDualGFrame (hΛ : IsGRieszSequence Λ) :
    IsGBessel (subspaceDualGFrame Λ) :=
  let ⟨_, _, hAB⟩ := isGRieszSequence_iff.mp hΛ
  hAB.isGBesselWithBound_subspaceDualGFrame.isGBessel

/-- Uniform fiber operator-norm bound `‖subspaceDualGFrame Λ i‖ ≤ (√A)⁻¹` for an
`(A, B)`-g-Riesz sequence `Λ`. -/
theorem IsGRieszSequenceWithBounds.opNorm_subspaceDualGFrame_le
    (hΛ : IsGRieszSequenceWithBounds Λ A B) (i : ι) :
    ‖subspaceDualGFrame Λ i‖ ≤ (Real.sqrt A)⁻¹ := by
  simpa only [Real.sqrt_inv] using hΛ.isGBesselWithBound_subspaceDualGFrame.opNorm_le i

private lemma starProjection_codRestrict_adjoint (hΛ : IsGBessel Λ)
    [CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap)] (j : ι) (v : K j) :
    (LinearMap.range (gSynthesisCLM Λ).toLinearMap).starProjection.codRestrict
      (LinearMap.range (gSynthesisCLM Λ).toLinearMap)
      (Submodule.starProjection_apply_mem _) ((Λ j).adjoint v) =
    ((Λ j).comp (LinearMap.range (gSynthesisCLM Λ).toLinearMap).subtypeL).adjoint v := by
  apply Subtype.ext
  rw [ContinuousLinearMap.coe_codRestrict_apply,
    Submodule.starProjection_eq_self_iff.mpr (adjoint_mem_range_gSynthesisCLM hΛ j v),
    coe_adjoint_comp_subtypeL_range hΛ j v]

/-- Diagonal biorthonormality `subspaceDualGFrame Λ i ((Λ i).adjoint v) = v` for a g-Riesz
sequence `Λ`. -/
theorem IsGRieszSequence.subspaceDualGFrame_apply_adjoint_self (hΛ : IsGRieszSequence Λ)
    (i : ι) (v : K i) : subspaceDualGFrame Λ i ((Λ i).adjoint v) = v := by
  obtain ⟨A, B, hAB⟩ := isGRieszSequence_iff.mp hΛ
  have : CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap) :=
    hAB.isGRieszSequence.completeSpace_range_gSynthesisCLM
  have hrb := hAB.isGRieszBasisWithBounds_domRestrict_range.isGRieszBasis
  rw [subspaceDualGFrame_eq_comp_starProjection hAB.isGRieszSequence i,
    ContinuousLinearMap.comp_apply, starProjection_codRestrict_adjoint hAB.isGBessel]
  exact hrb.canonicalDualGFrame_apply_adjoint_self i v

/-- Off-diagonal biorthonormality `subspaceDualGFrame Λ i ((Λ j).adjoint v) = 0` for `i ≠ j` and
a g-Riesz sequence `Λ`. -/
theorem IsGRieszSequence.subspaceDualGFrame_apply_adjoint_ne (hΛ : IsGRieszSequence Λ)
    {i j : ι} (hij : i ≠ j) (v : K j) : subspaceDualGFrame Λ i ((Λ j).adjoint v) = 0 := by
  obtain ⟨A, B, hAB⟩ := isGRieszSequence_iff.mp hΛ
  have : CompleteSpace (LinearMap.range (gSynthesisCLM Λ).toLinearMap) :=
    hAB.isGRieszSequence.completeSpace_range_gSynthesisCLM
  have hrb := hAB.isGRieszBasisWithBounds_domRestrict_range.isGRieszBasis
  rw [subspaceDualGFrame_eq_comp_starProjection hAB.isGRieszSequence i,
    ContinuousLinearMap.comp_apply, starProjection_codRestrict_adjoint hAB.isGBessel]
  exact hrb.canonicalDualGFrame_apply_adjoint_ne hij v

/-- Unconditional series reconstruction on the closed range of `gSynthesisCLM Λ` via
`subspaceDualGFrame Λ` for any g-Riesz sequence `Λ`. -/
theorem IsGRieszSequence.hasSum_subspaceDualGFrame_mem_range (hΛ : IsGRieszSequence Λ)
    {f : H} (hf : f ∈ LinearMap.range (gSynthesisCLM Λ).toLinearMap) :
    HasSum (fun i ↦ (Λ i).adjoint (subspaceDualGFrame Λ i f)) f := by
  obtain ⟨A, B, hAB⟩ := isGRieszSequence_iff.mp hΛ
  let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
  have : CompleteSpace M := hAB.isGRieszSequence.completeSpace_range_gSynthesisCLM
  have hFr : IsGFrame (fun j ↦ (Λ j).comp M.subtypeL) :=
    hAB.isGRieszBasisWithBounds_domRestrict_range.isGFrameWithBounds.isGFrame
  let w : M := ⟨f, hf⟩
  have hproj : M.starProjection.codRestrict M (Submodule.starProjection_apply_mem M) f = w := by
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hf
  have hsumM := M.subtypeL.hasSum (hasSum_canonicalDualGFrame_right hFr w)
  have hterm : (fun i ↦ M.subtypeL
      (((Λ i).comp M.subtypeL).adjoint
        (canonicalDualGFrame (fun j ↦ (Λ j).comp M.subtypeL) i w))) =
      (fun i ↦ (Λ i).adjoint (subspaceDualGFrame Λ i f)) := by
    funext i
    rw [Submodule.subtypeL_apply, coe_adjoint_comp_subtypeL_range hAB.isGBessel,
      subspaceDualGFrame_eq_comp_starProjection hAB.isGRieszSequence i,
      ContinuousLinearMap.comp_apply, hproj]
  change HasSum (fun i ↦ M.subtypeL
      (((Λ i).comp M.subtypeL).adjoint
        (canonicalDualGFrame (fun j ↦ (Λ j).comp M.subtypeL) i w))) f at hsumM
  rwa [hterm] at hsumM

/-- For a g-Riesz basis `Λ`, `subspaceDualGFrame Λ` coincides with `canonicalDualGFrame Λ`. -/
theorem subspaceDualGFrame_eq_canonicalDualGFrame (hΛ : IsGRieszBasis Λ) :
    subspaceDualGFrame Λ = canonicalDualGFrame Λ := by
  obtain ⟨A, B, hAB⟩ := isGRieszBasis_iff_exists_bounds.mp hΛ
  let M := LinearMap.range (gSynthesisCLM Λ).toLinearMap
  have : CompleteSpace M := hΛ.isGRieszSequence.completeSpace_range_gSynthesisCLM
  let ΛM := fun j ↦ (Λ j).comp M.subtypeL
  have hFrM : IsGFrame ΛM :=
    hAB.isGRieszSequenceWithBounds.isGRieszBasisWithBounds_domRestrict_range
      |>.isGFrameWithBounds.isGFrame
  have hS_comm : ∀ w : M, M.subtypeL (gFrameCLM ΛM w) = gFrameCLM Λ (M.subtypeL w) := by
    intro w
    have hs1 := M.subtypeL.hasSum (hasSum_gFrameCLM hFrM.isGBessel w)
    have hterm : (fun j ↦ M.subtypeL ((ΛM j).adjoint (ΛM j w))) =
        (fun j ↦ (Λ j).adjoint (Λ j (M.subtypeL w))) := by
      funext j
      exact coe_adjoint_comp_subtypeL_range hΛ.isGFrame.isGBessel j (ΛM j w)
    rw [hterm] at hs1
    exact hs1.unique (hasSum_gFrameCLM hΛ.isGFrame.isGBessel (M.subtypeL w))
  funext i
  ext f
  rw [subspaceDualGFrame_eq_comp_starProjection hΛ.isGRieszSequence i,
    ContinuousLinearMap.comp_apply, canonicalDualGFrame_apply, canonicalDualGFrame_apply]
  set P : H →L[𝕜] M := M.starProjection.codRestrict M (Submodule.starProjection_apply_mem M)
  set w : M := Ring.inverse (gFrameCLM ΛM) (P f)
  have hfM : f ∈ M := by
    obtain ⟨c, rfl⟩ := hΛ.bijective_gSynthesisCLM.2 f
    exact ⟨c, rfl⟩
  have hPf : M.subtypeL (P f) = f := Submodule.starProjection_eq_self_iff.mpr hfM
  have hSw : gFrameCLM Λ (M.subtypeL w) = f := by
    rw [← hS_comm w]
    have hinv : gFrameCLM ΛM w = P f := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hFrM, one_apply_eq_self]
    rw [hinv, hPf]
  have hw_eq : M.subtypeL w = Ring.inverse (gFrameCLM Λ) f := by
    symm
    rw [← hSw, ← ContinuousLinearMap.comp_apply, ringInverse_comp_gFrameCLM hΛ.isGFrame,
      one_apply_eq_self]
  simpa [ΛM, w] using congr_arg (Λ i) hw_eq

end RieszAndSubspaceDual

end InnerProductSpace
