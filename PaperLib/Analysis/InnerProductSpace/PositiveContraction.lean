module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.Normed.ClosedRangeSplitting
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Positive Contractions, Support Projections, and Strong Operator Limits

Support projections of bounded operators, strong convergence of powers of positive contractions
to the orthogonal projection onto the fixed-point subspace `(1 - T).ker`, strong convergence of
antitone sequences of positive operators, and subspace-compression idempotence on complete
Hilbert spaces over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

* `ContinuousLinearMap.supportProjection`, `ContinuousLinearMap.supportProjection_def`,
  `ContinuousLinearMap.supportProjection_apply`,
  `ContinuousLinearMap.isStarProjection_supportProjection`,
  `ContinuousLinearMap.supportProjection_zero`, `ContinuousLinearMap.supportProjection_one`,
  `ContinuousLinearMap.supportProjection_comp_self_of_isSelfAdjoint`,
  `ContinuousLinearMap.self_comp_supportProjection_of_isSelfAdjoint`,
  `ContinuousLinearMap.le_supportProjection_of_isPositive_of_norm_le_one`,
  `ContinuousLinearMap.supportProjection_comp_eq_zero_iff`,
  `ContinuousLinearMap.iInf_ker_eq_bot_iff_hasSum_supportProjection`: orthogonal projection onto
  `T.kerᗮ`, absorption identities for self-adjoint operators, and equivalence between joint
  kernel triviality and strong summability of support projections for pairwise orthogonal
  self-adjoint operators.
* `ContinuousLinearMap.tendsto_pow_ker_one_sub_starProjection`,
  `ContinuousLinearMap.tendsto_sqrt_pow_ker_one_sub_starProjection`: strong convergence of iterates
  `(T ^ m) x` and `(CFC.sqrt T ^ m) x` to `(1 - T).ker.starProjection x` for a positive
  contraction `0 ≤ T ≤ 1`.
* `ContinuousLinearMap.tendsto_of_antitone_isPositive`,
  `ContinuousLinearMap.tendsto_zero_of_antitone_isPositive_of_inner_tendsto`: strong convergence of
  an antitone sequence of positive bounded operators and a sufficient criterion for strong
  convergence to zero.
* `ContinuousLinearMap.compressionSubmodule`, `ContinuousLinearMap.compressionSubmodule_def`,
  `ContinuousLinearMap.compressionSubmodule_apply`,
  `ContinuousLinearMap.compressionSubmodule_sub_sq`,
  `ContinuousLinearMap.isIdempotentElem_compressionSubmodule_iff`,
  `ContinuousLinearMap.ker_compressionSubmodule`,
  `ContinuousLinearMap.ker_one_sub_compressionSubmodule`: compression `M.orthogonalProjectionOnto ∘L
  P ∘L M.subtypeL` of an orthogonal projection `P` to a closed subspace `M`, its defect
  `C - C ^ 2`, and equivalence of idempotence with `M`-invariance under `P`.

## References

* James Tian, *Ordered POVMs and Residual Collapse*, arXiv:2605.17592 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section SupportProjection

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The (domain/right) support projection `T.kerᗮ.starProjection` of a bounded operator
`T : E →L[𝕜] E`, projecting onto the orthogonal complement of `T.ker`. When `IsSelfAdjoint T`,
this coincides with the range support projection onto `T.range.topologicalClosure`. -/
@[expose] def supportProjection (T : E →L[𝕜] E) : E →L[𝕜] E :=
  T.kerᗮ.starProjection

/-- Definitional unfolding of `ContinuousLinearMap.supportProjection`. -/
theorem supportProjection_def (T : E →L[𝕜] E) :
    T.supportProjection = T.kerᗮ.starProjection :=
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.supportProjection`. -/
@[simp, grind =]
theorem supportProjection_apply (T : E →L[𝕜] E) (x : E) :
    T.supportProjection x = T.kerᗮ.starProjection x :=
  rfl

/-- The support projection of any bounded operator is an orthogonal (`star`) projection. -/
theorem isStarProjection_supportProjection (T : E →L[𝕜] E) :
    IsStarProjection T.supportProjection := by
  rw [supportProjection_def]
  exact ⟨T.kerᗮ.isIdempotentElem_starProjection, isSelfAdjoint_starProjection T.kerᗮ⟩

/-- The support projection of `0` is `0`. -/
@[simp]
theorem supportProjection_zero : (0 : E →L[𝕜] E).supportProjection = 0 := by
  simp [supportProjection_def]

/-- The support projection of `1` is `1`. -/
@[simp]
theorem supportProjection_one : (1 : E →L[𝕜] E).supportProjection = 1 := by
  ext x
  have hmem : x ∈ (1 : E →L[𝕜] E).kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hy0 : y = 0 := hy
    simp [hy0]
  change (1 : E →L[𝕜] E).kerᗮ.starProjection x = x
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- If `T` is self-adjoint, left-multiplying `T` by `T.supportProjection` leaves `T` unchanged. -/
theorem supportProjection_comp_self_of_isSelfAdjoint {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    T.supportProjection * T = T := by
  ext x
  have hmem : T x ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hTy : T y = 0 := hy
    have hadj : T.adjoint = T := hT
    calc
      ⟪y, T x⟫_𝕜 = ⟪T.adjoint y, x⟫_𝕜 := (adjoint_inner_left T x y).symm
      _ = ⟪T y, x⟫_𝕜 := by rw [hadj]
      _ = 0 := by simp [hTy]
  change T.kerᗮ.starProjection (T x) = T x
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- If `T` is self-adjoint, right-multiplying `T` by `T.supportProjection` leaves `T` unchanged. -/
theorem self_comp_supportProjection_of_isSelfAdjoint {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    T * T.supportProjection = T := by
  have h1 := supportProjection_comp_self_of_isSelfAdjoint hT
  have hstar : star (T.supportProjection * T) = star T := congrArg star h1
  rw [star_mul, (isStarProjection_supportProjection T).isSelfAdjoint, hT] at hstar
  exact hstar

/-- Any positive contraction `0 ≤ T` with `‖T‖ ≤ 1` satisfies `T ≤ T.supportProjection`. -/
theorem le_supportProjection_of_isPositive_of_norm_le_one {T : E →L[𝕜] E}
    (hT0 : 0 ≤ T) (hT1 : ‖T‖ ≤ 1) : T ≤ T.supportProjection := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hsp := isStarProjection_supportProjection T
  have hsub : IsSelfAdjoint (T.supportProjection - T) := hsp.isSelfAdjoint.sub hsa
  rw [le_def, isPositive_iff']
  refine ⟨hsub, fun x ↦ ?_⟩
  set S := T.supportProjection
  have hSx_orth : x - S x ∈ T.ker := by
    have horth : x - S x ∈ T.kerᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rwa [T.ker.orthogonal_orthogonal] at horth
  have hTx : T x = T (S x) := by
    have h0 : T (x - S x) = 0 := hSx_orth
    rwa [map_sub, sub_eq_zero] at h0
  have hinnerT : ⟪T x, x⟫_𝕜 = ⟪T (S x), S x⟫_𝕜 := by
    calc
      ⟪T x, x⟫_𝕜 = ⟪T (S x), x⟫_𝕜 := by rw [hTx]
      _ = ⟪S x, T.adjoint x⟫_𝕜 := (adjoint_inner_right T (S x) x).symm
      _ = ⟪S x, T x⟫_𝕜 := by rw [(show T.adjoint = T from hsa)]
      _ = ⟪S x, T (S x)⟫_𝕜 := by rw [hTx]
      _ = ⟪T.adjoint (S x), S x⟫_𝕜 := (adjoint_inner_left T (S x) (S x)).symm
      _ = ⟪T (S x), S x⟫_𝕜 := by rw [(show T.adjoint = T from hsa)]
  have hinnerS : ⟪S x, x⟫_𝕜 = (‖S x‖ ^ 2 : 𝕜) := by
    have hSS : S (S x) = S x := congrArg (fun f : E →L[𝕜] E ↦ f x) hsp.isIdempotentElem
    have hSadj : S.adjoint = S := hsp.isSelfAdjoint
    calc
      ⟪S x, x⟫_𝕜 = ⟪S (S x), x⟫_𝕜 := by rw [hSS]
      _ = ⟪S x, S.adjoint x⟫_𝕜 := (adjoint_inner_right S (S x) x).symm
      _ = ⟪S x, S x⟫_𝕜 := by rw [hSadj]
      _ = (‖S x‖ ^ 2 : 𝕜) := inner_self_eq_norm_sq_to_K (S x)
  have hbound : RCLike.re ⟪T (S x), S x⟫_𝕜 ≤ ‖S x‖ ^ 2 := by
    calc
      RCLike.re ⟪T (S x), S x⟫_𝕜 ≤ ‖⟪T (S x), S x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖T (S x)‖ * ‖S x‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖S x‖) * ‖S x‖ := by
        gcongr
        exact T.le_opNorm (S x)
      _ ≤ (1 * ‖S x‖) * ‖S x‖ := by gcongr
      _ = ‖S x‖ ^ 2 := by ring
  have hrealT : ⟪T (S x), S x⟫_𝕜 = (RCLike.re ⟪T (S x), S x⟫_𝕜 : 𝕜) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    have heq := (nonneg_iff_isPositive.mp hT0).inner_left_eq_inner_right (S x) (S x)
    simpa [inner_conj_symm] using heq.symm
  rw [sub_apply, inner_sub_left, hinnerS, hinnerT, hrealT, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_sub, RCLike.ofReal_nonneg]
  linarith

/-- For self-adjoint operators `T₁, T₂`, their support projections are orthogonal iff
`T₁ * T₂ = 0`. -/
theorem supportProjection_comp_eq_zero_iff {T₁ T₂ : E →L[𝕜] E}
    (h1 : IsSelfAdjoint T₁) (h2 : IsSelfAdjoint T₂) :
    T₁.supportProjection * T₂.supportProjection = 0 ↔ T₁ * T₂ = 0 := by
  constructor
  · intro h
    calc
      T₁ * T₂ = (T₁ * T₁.supportProjection) * (T₂.supportProjection * T₂) := by
        rw [self_comp_supportProjection_of_isSelfAdjoint h1,
          supportProjection_comp_self_of_isSelfAdjoint h2]
      _ = T₁ * (T₁.supportProjection * T₂.supportProjection) * T₂ := by
        simp only [mul_assoc]
      _ = 0 := by simp [h]
  · intro h
    ext x
    have h21 : T₂ * T₁ = 0 := by
      have hstar := congrArg star h
      rwa [star_mul, h1, h2, star_zero] at hstar
    have hmem : T₂.supportProjection x ∈ T₁.ker := by
      set u := T₂.supportProjection x
      have hu : u ∈ T₂.kerᗮ := Submodule.starProjection_apply_mem _ x
      change T₁ u = 0
      apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
      have hadj : T₁.adjoint = T₁ := h1
      have hmem2 : T₁ (T₁ u) ∈ T₂.ker := by
        change T₂ (T₁ (T₁ u)) = 0
        have happ := congrArg (fun f : E →L[𝕜] E ↦ f (T₁ u)) h21
        simpa using happ
      calc
        ⟪T₁ u, T₁ u⟫_𝕜 = ⟪T₁.adjoint (T₁ u), u⟫_𝕜 :=
          (adjoint_inner_left (𝕜 := 𝕜) T₁ u (T₁ u)).symm
        _ = ⟪T₁ (T₁ u), u⟫_𝕜 := by rw [hadj]
        _ = 0 := (Submodule.mem_orthogonal T₂.ker u).mp hu (T₁ (T₁ u)) hmem2
    change T₁.supportProjection (T₂.supportProjection x) = 0
    exact Submodule.starProjection_orthogonal_apply_eq_zero hmem

omit [CompleteSpace E] in
private lemma orthogonal_topologicalClosure_eq (U : Submodule 𝕜 E) :
    U.topologicalClosureᗮ = Uᗮ := by
  ext v
  simp only [Submodule.mem_orthogonal]
  constructor
  · intro hv u hu
    exact hv u (Submodule.le_topologicalClosure U hu)
  · intro hv u hu
    have hcl : IsClosed {w : E | ⟪w, v⟫_𝕜 = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact hcl.closure_subset_iff.mpr (fun w hw ↦ hv w hw) hu

omit [CompleteSpace E] in
private lemma orthogonal_iSup_eq_iInf_orthogonal {ι : Type*} (U : ι → Submodule 𝕜 E) :
    (⨆ i, U i)ᗮ = ⨅ i, (U i)ᗮ := by
  ext v
  rw [Submodule.mem_orthogonal, Submodule.mem_iInf]
  constructor
  · intro hv i
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact hv u (Submodule.mem_iSup_of_mem i hu)
  · intro hv u hu
    have hsub : ⨆ i, U i ≤ (Submodule.span 𝕜 {v})ᗮ := by
      refine iSup_le fun i w hw ↦ ?_
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_smul_left, ← inner_conj_symm,
        (Submodule.mem_orthogonal (U i) v).mp (hv i) w hw, map_zero, mul_zero]
    have hvu := (Submodule.mem_orthogonal (Submodule.span 𝕜 {v}) u).mp (hsub hu) v
      (Submodule.mem_span_singleton_self v)
    rw [← inner_conj_symm, hvu, map_zero]

/-- For pairwise orthogonal self-adjoint operators `T : ι → (E →L[𝕜] E)`, joint kernel
triviality `⨅ i, (T i).ker = ⊥` is equivalent to strong summability of their support
projections to `1`. -/
theorem iInf_ker_eq_bot_iff_hasSum_supportProjection {ι : Type*}
    (T : ι → (E →L[𝕜] E)) (hsa : ∀ i, IsSelfAdjoint (T i))
    (horth : ∀ i j, i ≠ j → T i * T j = 0) :
    (⨅ i, (T i).ker) = ⊥ ↔ ∀ x : E, HasSum (fun i ↦ (T i).supportProjection x) x := by
  classical
  let U : ι → Submodule 𝕜 E := fun i ↦ (T i).kerᗮ
  have hUorth : OrthogonalFamily 𝕜 (fun i ↦ ↥(U i)) (fun i ↦ (U i).subtypeₗᵢ) := by
    intro i j hij a b
    have hcomp : (T i).supportProjection * (T j).supportProjection = 0 :=
      (supportProjection_comp_eq_zero_iff (hsa i) (hsa j)).mpr (horth i j hij)
    have ha : (T i).supportProjection (a : E) = (a : E) :=
      Submodule.starProjection_eq_self_iff.mpr a.property
    have hb : (T j).supportProjection (b : E) = (b : E) :=
      Submodule.starProjection_eq_self_iff.mpr b.property
    have hadj : (T i).supportProjection.adjoint = (T i).supportProjection :=
      (isStarProjection_supportProjection (T i)).isSelfAdjoint
    calc
      ⟪(a : E), (b : E)⟫_𝕜 = ⟪(T i).supportProjection a, (T j).supportProjection b⟫_𝕜 := by
        rw [ha, hb]
      _ = ⟪(a : E), (T i).supportProjection.adjoint ((T j).supportProjection b)⟫_𝕜 :=
        (adjoint_inner_right _ _ _).symm
      _ = ⟪(a : E), ((T i).supportProjection * (T j).supportProjection) b⟫_𝕜 := by
        rw [hadj]; rfl
      _ = 0 := by simp [hcomp]
  have htop : (⨅ i, (T i).ker) = ⊥ ↔ ⊤ ≤ (⨆ i, U i).topologicalClosure := by
    constructor
    · intro hinf
      rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff,
        orthogonal_topologicalClosure_eq, orthogonal_iSup_eq_iInf_orthogonal]
      have hUU : (fun i ↦ (U i)ᗮ) = (fun i ↦ (T i).ker) :=
        funext fun i ↦ (T i).ker.orthogonal_orthogonal
      rwa [hUU]
    · intro hsup
      have horth_bot : (⨆ i, U i).topologicalClosureᗮ = ⊥ :=
        Submodule.orthogonal_eq_bot_iff.mpr (top_le_iff.mp hsup)
      rw [orthogonal_topologicalClosure_eq, orthogonal_iSup_eq_iInf_orthogonal] at horth_bot
      have hUU : (fun i ↦ (U i)ᗮ) = (fun i ↦ (T i).ker) :=
        funext fun i ↦ (T i).ker.orthogonal_orthogonal
      rwa [hUU] at horth_bot
  rw [htop]
  constructor
  · intro hsup x
    have hhs : IsHilbertSum 𝕜 (fun i ↦ ↥(U i)) (fun i ↦ (U i).subtypeₗᵢ) :=
      IsHilbertSum.mkInternal U hUorth hsup
    have hsum := hhs.hasSum_linearIsometryEquiv_symm (hhs.linearIsometryEquiv x)
    rw [LinearIsometryEquiv.symm_apply_apply] at hsum
    convert hsum using 2 with i
    have hcoeff : hhs.linearIsometryEquiv x i = (U i).orthogonalProjectionOnto x := by
      apply ext_inner_left 𝕜
      intro v
      have h1 : ⟪v, hhs.linearIsometryEquiv x i⟫_𝕜 =
          ⟪lp.single 2 i v, hhs.linearIsometryEquiv x⟫_𝕜 :=
        (lp.inner_single_left i v (hhs.linearIsometryEquiv x)).symm
      rw [h1, ← hhs.linearIsometryEquiv.symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply, hhs.linearIsometryEquiv_symm_apply_single]
      have horth_inner : ⟪x - (U i).starProjection x, (v : E)⟫_𝕜 = 0 :=
        Submodule.starProjection_inner_eq_zero x (v : E) v.property
      rw [inner_sub_left, sub_eq_zero] at horth_inner
      have hconj := congrArg (starRingEnd 𝕜) horth_inner
      simp
    rw [hcoeff]
    rfl
  · intro hsum
    rw [top_le_iff, eq_top_iff]
    intro x _
    have hx := hsum x
    refine mem_closure_of_tendsto hx (Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.starProjection_apply_mem _ x)

end SupportProjection

section PositiveContractionPowers

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma inner_sq_le_opNorm_mul_re_inner {S : E →L[𝕜] E} (hS0 : 0 ≤ S) (x : E) :
    ‖S x‖ ^ 2 ≤ ‖S‖ * RCLike.re ⟪S x, x⟫_𝕜 := by
  have hSpos : S.IsPositive := nonneg_iff_isPositive.mp hS0
  by_cases hSnorm : ‖S‖ = 0
  · have hSzero : S = 0 := norm_eq_zero.mp hSnorm
    simp [hSzero]
  have hSpos_norm : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hSnorm)
  set t : ℝ := 1 / ‖S‖
  have hquad : 0 ≤ RCLike.re ⟪S (x - (t : 𝕜) • S x), x - (t : 𝕜) • S x⟫_𝕜 :=
    hSpos.re_inner_nonneg_left _
  have hsym : ⟪S (S x), x⟫_𝕜 = ⟪S x, S x⟫_𝕜 :=
    hSpos.inner_left_eq_inner_right (S x) x
  have hexp : RCLike.re ⟪S (x - (t : 𝕜) • S x), x - (t : 𝕜) • S x⟫_𝕜 =
      RCLike.re ⟪S x, x⟫_𝕜 - 2 * t * ‖S x‖ ^ 2 + t ^ 2 * RCLike.re ⟪S (S x), S x⟫_𝕜 := by
    have hlin : S (x - (t : 𝕜) • S x) = S x - (t : 𝕜) • S (S x) := by
      rw [map_sub, map_smul]
    rw [hlin, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsym, inner_self_eq_norm_sq_to_K]
    simp only [map_sub, RCLike.conj_ofReal, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    ring
  have hSyy : RCLike.re ⟪S (S x), S x⟫_𝕜 ≤ ‖S‖ * ‖S x‖ ^ 2 := by
    calc
      RCLike.re ⟪S (S x), S x⟫_𝕜 ≤ ‖⟪S (S x), S x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖S (S x)‖ * ‖S x‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖S x‖) * ‖S x‖ := by gcongr; exact S.le_opNorm (S x)
      _ = ‖S‖ * ‖S x‖ ^ 2 := by ring
  rw [hexp] at hquad
  have hquad' : 0 ≤ RCLike.re ⟪S x, x⟫_𝕜 - 2 * t * ‖S x‖ ^ 2 + t ^ 2 * (‖S‖ * ‖S x‖ ^ 2) := by
    have hmul : t ^ 2 * RCLike.re ⟪S (S x), S x⟫_𝕜 ≤ t ^ 2 * (‖S‖ * ‖S x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSyy (sq_nonneg t)
    linarith
  have hsimp_t : 2 * t * ‖S x‖ ^ 2 - t ^ 2 * (‖S‖ * ‖S x‖ ^ 2) = ‖S x‖ ^ 2 / ‖S‖ := by
    simp only [t]
    field_simp [hSnorm]
    ring
  have hdiv : ‖S x‖ ^ 2 / ‖S‖ ≤ RCLike.re ⟪S x, x⟫_𝕜 := by linarith
  exact (div_le_iff₀' hSpos_norm).mp hdiv

omit [CompleteSpace E] in
private lemma opNorm_le_of_nonneg_le {A B : E →L[𝕜] E} (hA0 : 0 ≤ A) (hab : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  have hB0 : 0 ≤ B := hA0.trans hab
  by_cases hA_zero : ‖A‖ = 0
  · rw [hA_zero]; exact norm_nonneg B
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA_zero)
  have hsq : ‖A‖ ^ 2 ≤ ‖A‖ * ‖B‖ := by
    have h1 : ‖A‖ ≤ Real.sqrt (‖A‖ * ‖B‖) := by
      refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
      have hre : RCLike.re ⟪A x, x⟫_𝕜 ≤ RCLike.re ⟪B x, x⟫_𝕜 := by
        have hd := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hab)).re_inner_nonneg_left x
        rw [sub_apply, inner_sub_left, map_sub] at hd
        linarith
      have hB_bound : RCLike.re ⟪B x, x⟫_𝕜 ≤ ‖B‖ * ‖x‖ ^ 2 := by
        calc
          RCLike.re ⟪B x, x⟫_𝕜 ≤ ‖⟪B x, x⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖B x‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ (‖B‖ * ‖x‖) * ‖x‖ := by gcongr; exact B.le_opNorm x
          _ = ‖B‖ * ‖x‖ ^ 2 := by ring
      have hAx : ‖A x‖ ^ 2 ≤ (Real.sqrt (‖A‖ * ‖B‖) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
        calc
          ‖A x‖ ^ 2 ≤ ‖A‖ * RCLike.re ⟪A x, x⟫_𝕜 := inner_sq_le_opNorm_mul_re_inner hA0 x
          _ ≤ ‖A‖ * (‖B‖ * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hre.trans hB_bound) (norm_nonneg A)
          _ = ‖A‖ * ‖B‖ * ‖x‖ ^ 2 := by ring
      have hsqrt_nonneg : 0 ≤ Real.sqrt (‖A‖ * ‖B‖) * ‖x‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
      nlinarith [norm_nonneg (A x)]
    calc
      ‖A‖ ^ 2 ≤ (Real.sqrt (‖A‖ * ‖B‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg A) h1 2
      _ = ‖A‖ * ‖B‖ := Real.sq_sqrt (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  nlinarith

/-- **Strong convergence of powers of a positive contraction**: for `0 ≤ T ≤ 1` on a complete
Hilbert space, `(T ^ m) x` converges as `m → ∞` to `(1 - T).ker.starProjection x`. -/
theorem tendsto_pow_ker_one_sub_starProjection {T : E →L[𝕜] E}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (x : E) :
    Tendsto (fun m : ℕ ↦ (T ^ m) x) atTop (𝓝 ((1 - T).ker.starProjection x)) := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hTadj : T.adjoint = T := hsa
  have hnorm1 : ‖T‖ ≤ 1 := (opNorm_le_of_nonneg_le hT0 hT1).trans
    ((1 : E →L[𝕜] E).opNorm_le_bound zero_le_one fun u ↦ by simp)
  have hpow_norm : ∀ m : ℕ, ‖T ^ m‖ ≤ 1 := by
    intro m
    induction m with
    | zero => exact (1 : E →L[𝕜] E).opNorm_le_bound zero_le_one fun u ↦ by simp
    | succ m ih =>
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le T (T ^ m)).trans
        ((mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans (by simpa using ih))
  let K := (1 - T).ker
  have hfix : ∀ y ∈ K, Tendsto (fun m : ℕ ↦ (T ^ m) y) atTop (𝓝 y) := by
    intro y hy
    have hy0 : (1 - T) y = 0 := hy
    have hTy : T y = y := (sub_eq_zero.mp (by simpa using hy0)).symm
    have hpow : ∀ m : ℕ, (T ^ m) y = y := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ']; change T ((T ^ m) y) = y; rw [ih, hTy]
    simp [hpow]
  have hrange_zero : ∀ z : E, Tendsto (fun m : ℕ ↦ (T ^ m) ((1 - T) z)) atTop (𝓝 0) := by
    intro z
    have h1T0 : 0 ≤ 1 - T := sub_nonneg.mpr hT1
    have hstep : ∀ m : ℕ, ‖(T ^ m) ((1 - T) z)‖ ^ 2 ≤
        ‖(T ^ m) z‖ ^ 2 - ‖(T ^ (m + 1)) z‖ ^ 2 := by
      intro m
      have h1Tadj : (1 - T).adjoint = 1 - T := by
        change star (1 - T) = 1 - T
        rw [star_sub, star_one, hsa.star_eq]
      have hcomm : Commute T (1 - T) := (Commute.one_right T).sub_right (Commute.refl T)
      have hsq_le : (1 - T) ^ 2 ≤ 1 - T ^ 2 := by
        rw [le_def, ← nonneg_iff_isPositive]
        have hid : (1 - T ^ 2) - (1 - T) ^ 2 = T * (1 - T) + T * (1 - T) := by
          ext w
          simp only [sub_apply, add_apply, sq]
          change w - T (T w) - (1 - T) ((1 - T) w) = T ((1 - T) w) + T ((1 - T) w)
          simp only [sub_apply, map_sub]
          change w - T (T w) - (w - T w - (T w - T (T w))) = T w - T (T w) + (T w - T (T w))
          abel
        rw [hid]
        have hpos : 0 ≤ T * (1 - T) := by
          have hmid : (1 - T) * T * (1 - T) = T * (1 - T) * (1 - T) := by
            rw [hcomm.symm.eq]
          have hdecomp : T * (1 - T) =
              T * (1 - T) * T + (1 - T) * T * (1 - T) := by
            rw [hmid, ← mul_add, add_sub_cancel, mul_one]
          rw [hdecomp]
          have hp1 : 0 ≤ T * (1 - T) * T := by
            rw [nonneg_iff_isPositive]
            have hc := (nonneg_iff_isPositive.mp h1T0).conj_adjoint T
            rwa [hTadj] at hc
          have hp2 : 0 ≤ (1 - T) * T * (1 - T) := by
            rw [nonneg_iff_isPositive]
            have hc := (nonneg_iff_isPositive.mp hT0).conj_adjoint (1 - T)
            rwa [h1Tadj] at hc
          exact add_nonneg hp1 hp2
        exact add_nonneg hpos hpos
      set u := (T ^ m) z
      have hlhs : ‖(T ^ m) ((1 - T) z)‖ ^ 2 = RCLike.re ⟪((1 - T) * (1 - T)) u, u⟫_𝕜 := by
        have hcomm_m : (T ^ m) ((1 - T) z) = (1 - T) u := by
          have hc : Commute (T ^ m) (1 - T) := hcomm.pow_left m
          exact congrArg (fun f : E →L[𝕜] E ↦ f z) hc.eq
        rw [hcomm_m]
        have h1 : ⟪((1 - T) * (1 - T)) u, u⟫_𝕜 = ⟪(1 - T) u, (1 - T) u⟫_𝕜 := by
          calc
            ⟪((1 - T) * (1 - T)) u, u⟫_𝕜 = ⟪(1 - T).adjoint ((1 - T) u), u⟫_𝕜 := by
              rw [h1Tadj]; rfl
            _ = ⟪(1 - T) u, (1 - T) u⟫_𝕜 := adjoint_inner_left _ _ _
        rw [h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hrhs : RCLike.re ⟪(1 - T * T) u, u⟫_𝕜 = ‖u‖ ^ 2 - ‖(T ^ (m + 1)) z‖ ^ 2 := by
        have hTu : T u = (T ^ (m + 1)) z := by rw [pow_succ']; rfl
        have h1 : ⟪(1 - T * T) u, u⟫_𝕜 = ⟪u, u⟫_𝕜 - ⟪T u, T u⟫_𝕜 := by
          change ⟪u - (T * T) u, u⟫_𝕜 = ⟪u, u⟫_𝕜 - ⟪T u, T u⟫_𝕜
          rw [inner_sub_left]
          congr 1
          calc
            ⟪(T * T) u, u⟫_𝕜 = ⟪T.adjoint (T u), u⟫_𝕜 := by rw [hTadj]; rfl
            _ = ⟪T u, T u⟫_𝕜 := adjoint_inner_left _ _ _
        rw [h1, hTu, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, map_sub,
          ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re]
      have hmono : RCLike.re ⟪((1 - T) * (1 - T)) u, u⟫_𝕜 ≤ RCLike.re ⟪(1 - T * T) u, u⟫_𝕜 := by
        have hle' : (1 - T) * (1 - T) ≤ 1 - T * T := by simpa only [sq] using hsq_le
        have hdiff := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle')).re_inner_nonneg_left u
        rw [sub_apply, inner_sub_left, map_sub] at hdiff
        linarith
      linarith
    have hsum_tele : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, ‖(T ^ m) ((1 - T) z)‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖(T ^ N) z‖ ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hN := hstep N
        linarith
    have hsum_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖(T ^ m) ((1 - T) z)‖ ^ 2 ≤ ‖z‖ ^ 2 := fun N ↦
      (hsum_tele N).trans (sub_le_self _ (sq_nonneg _))
    have hsummable : Summable (fun m : ℕ ↦ ‖(T ^ m) ((1 - T) z)‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
    have hsq_tend := hsummable.tendsto_atTop_zero
    have hnorm_tend : Tendsto (fun m : ℕ ↦ ‖(T ^ m) ((1 - T) z)‖) atTop (𝓝 0) := by
      have habs : (fun m : ℕ ↦ ‖(T ^ m) ((1 - T) z)‖) =
          fun m ↦ Real.sqrt (‖(T ^ m) ((1 - T) z)‖ ^ 2) := by
        ext m; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [habs]
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      simpa [Function.comp_def] using hcomp
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have horth_zero : ∀ w ∈ Kᗮ, Tendsto (fun m : ℕ ↦ (T ^ m) w) atTop (𝓝 0) := by
    intro w hw
    have h1Tadj : (1 - T).adjoint = 1 - T := by
      change star (1 - T) = 1 - T
      rw [star_sub, star_one, hsa.star_eq]
    have hcl : Kᗮ = (1 - T).range.topologicalClosure := by
      have hk : (1 - T).ker = (1 - T).rangeᗮ := by
        ext u
        rw [Submodule.mem_orthogonal]
        constructor
        · intro hu y hy
          obtain ⟨z, rfl⟩ := hy
          have hu0 : (1 - T) u = 0 := hu
          calc
            ⟪(1 - T) z, u⟫_𝕜 = ⟪z, (1 - T).adjoint u⟫_𝕜 := (adjoint_inner_right _ _ _).symm
            _ = ⟪z, (1 - T) u⟫_𝕜 := by rw [h1Tadj]
            _ = 0 := by simp [hu0]
        · intro hu
          have h2 : ⟪(1 - T) ((1 - T) u), u⟫_𝕜 = 0 := hu _ ⟨(1 - T) u, rfl⟩
          have h3 : ⟪(1 - T) u, (1 - T) u⟫_𝕜 = 0 := by
            calc
              ⟪(1 - T) u, (1 - T) u⟫_𝕜 = ⟪(1 - T).adjoint ((1 - T) u), u⟫_𝕜 :=
                (adjoint_inner_left _ _ _).symm
              _ = ⟪(1 - T) ((1 - T) u), u⟫_𝕜 := by rw [h1Tadj]
              _ = 0 := h2
          exact inner_self_eq_zero.mp h3
      rw [show K = (1 - T).ker from rfl, hk, Submodule.orthogonal_orthogonal_eq_closure]
    rw [hcl] at hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, hy, hyw⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (half_pos hε)
    obtain ⟨z, rfl⟩ := hy
    have hyw' : dist w ((1 - T) z) < ε / 2 := hyw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrange_zero z) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_dist : ‖(T ^ m) ((1 - T) z)‖ < ε / 2 := by
      simpa [dist_zero_right] using hN m hm
    rw [dist_zero_right]
    calc
      ‖(T ^ m) w‖ = ‖(T ^ m) ((1 - T) z) + (T ^ m) (w - (1 - T) z)‖ := by
        rw [← map_add, add_sub_cancel]
      _ ≤ ‖(T ^ m) ((1 - T) z)‖ + ‖(T ^ m) (w - (1 - T) z)‖ := norm_add_le _ _
      _ ≤ ‖(T ^ m) ((1 - T) z)‖ + ‖T ^ m‖ * ‖w - (1 - T) z‖ := by
        gcongr; exact (T ^ m).le_opNorm _
      _ ≤ ‖(T ^ m) ((1 - T) z)‖ + 1 * dist w ((1 - T) z) := by
        rw [dist_eq_norm]; gcongr; exact hpow_norm m
      _ = ‖(T ^ m) ((1 - T) z)‖ + dist w ((1 - T) z) := by rw [one_mul]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have h1 := hfix (K.starProjection x) (Submodule.starProjection_apply_mem K x)
  have h2 := horth_zero (x - K.starProjection x) (Submodule.sub_starProjection_mem_orthogonal x)
  have hsum : (fun m : ℕ ↦ (T ^ m) x) =
      fun m ↦ (T ^ m) (K.starProjection x) + (T ^ m) (x - K.starProjection x) := by
    ext m; rw [← map_add, add_sub_cancel]
  have hadd := h1.add h2
  rw [add_zero] at hadd
  change Tendsto (fun m : ℕ ↦ (T ^ m) x) atTop (𝓝 (K.starProjection x))
  rwa [hsum]

/-- Strong convergence of `(CFC.sqrt T ^ m) x` to `(1 - T).ker.starProjection x` for a positive
contraction `0 ≤ T ≤ 1` on a complex Hilbert space. -/
theorem tendsto_sqrt_pow_ker_one_sub_starProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (x : H) :
    Tendsto (fun m : ℕ ↦ (CFC.sqrt T ^ m) x) atTop
      (𝓝 ((1 - T).ker.starProjection x)) := by
  have hS0 : 0 ≤ CFC.sqrt T := CFC.sqrt_nonneg T
  have hSsa0 : IsSelfAdjoint (CFC.sqrt T) := (nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hS1 : CFC.sqrt T ≤ 1 := by
    have hnormT : ‖T‖ ≤ 1 := (opNorm_le_of_nonneg_le hT0 hT1).trans
      ((1 : H →L[ℂ] H).opNorm_le_bound zero_le_one fun u ↦ by simp)
    have hsq_norm : ‖CFC.sqrt T‖ ^ 2 = ‖T‖ := by
      calc
        ‖CFC.sqrt T‖ ^ 2 = ‖CFC.sqrt T‖ * ‖CFC.sqrt T‖ := sq _
        _ = ‖star (CFC.sqrt T) * CFC.sqrt T‖ := CStarRing.norm_star_mul_self.symm
        _ = ‖CFC.sqrt T * CFC.sqrt T‖ := by rw [hSsa0.star_eq]
        _ = ‖T‖ := by rw [CFC.sqrt_mul_sqrt_self T hT0]
    have hnormS : ‖CFC.sqrt T‖ ≤ 1 := by nlinarith [norm_nonneg (CFC.sqrt T)]
    have h1Ssa : IsSelfAdjoint (1 - CFC.sqrt T) := by
      change star (1 - CFC.sqrt T) = 1 - CFC.sqrt T
      rw [star_sub, star_one, hSsa0.star_eq]
    rw [le_def, isPositive_iff']
    refine ⟨h1Ssa, fun u ↦ ?_⟩
    simp only [sub_apply, inner_sub_left]
    have hbound : RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ ≤ ‖u‖ ^ 2 := by
      calc
        RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ ≤ ‖⟪CFC.sqrt T u, u⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖CFC.sqrt T u‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖CFC.sqrt T‖ * ‖u‖) * ‖u‖ := by gcongr; exact (CFC.sqrt T).le_opNorm u
        _ ≤ (1 * ‖u‖) * ‖u‖ := by gcongr
        _ = ‖u‖ ^ 2 := by ring
    have h1u : ⟪(1 : H →L[ℂ] H) u, u⟫_ℂ = (‖u‖ ^ 2 : ℂ) := by
      change ⟪u, u⟫_ℂ = (‖u‖ ^ 2 : ℂ)
      rw [inner_self_eq_norm_sq_to_K]
      rfl
    have hrealS : ⟪CFC.sqrt T u, u⟫_ℂ = (RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ : ℂ) := by
      refine (RCLike.conj_eq_iff_re.mp ?_).symm
      have heq := (nonneg_iff_isPositive.mp hS0).inner_left_eq_inner_right u u
      simpa [inner_conj_symm] using heq.symm
    rw [h1u, hrealS, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    have hge : 0 ≤ ‖u‖ ^ 2 - RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ := by linarith
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hge
  have hker : (1 - CFC.sqrt T).ker = (1 - T).ker := by
    ext u
    simp only [LinearMap.mem_ker]
    change u - CFC.sqrt T u = 0 ↔ u - T u = 0
    rw [sub_eq_zero, sub_eq_zero]
    constructor
    · intro hu
      calc
        u = CFC.sqrt T u := hu
        _ = CFC.sqrt T (CFC.sqrt T u) := congrArg (fun v : H ↦ CFC.sqrt T v) hu
        _ = (CFC.sqrt T * CFC.sqrt T) u := rfl
        _ = T u := by rw [CFC.sqrt_mul_sqrt_self T hT0]
    · intro hu
      have hprod : (1 + CFC.sqrt T) * (1 - CFC.sqrt T) = 1 - T := by
        calc
          (1 + CFC.sqrt T) * (1 - CFC.sqrt T) = 1 - CFC.sqrt T * CFC.sqrt T := by noncomm_ring
          _ = 1 - T := by rw [CFC.sqrt_mul_sqrt_self T hT0]
      have hSsa : IsSelfAdjoint (1 - CFC.sqrt T) := by
        change star (1 - CFC.sqrt T) = 1 - CFC.sqrt T
        rw [star_sub, star_one, hSsa0.star_eq]
      have hle : (1 - CFC.sqrt T) * (1 - CFC.sqrt T) ≤ 1 - T := by
        rw [← hprod, le_def, ← nonneg_iff_isPositive]
        have hdiff : (1 + CFC.sqrt T) * (1 - CFC.sqrt T) - (1 - CFC.sqrt T) * (1 - CFC.sqrt T) =
            CFC.sqrt T * (1 - CFC.sqrt T) + CFC.sqrt T * (1 - CFC.sqrt T) := by
          ext w
          simp only [sub_apply, add_apply]
          change ((1 + CFC.sqrt T) ((1 - CFC.sqrt T) w)) -
              ((1 - CFC.sqrt T) ((1 - CFC.sqrt T) w)) =
            CFC.sqrt T ((1 - CFC.sqrt T) w) + CFC.sqrt T ((1 - CFC.sqrt T) w)
          simp only [add_apply, sub_apply]
          change w - CFC.sqrt T w + CFC.sqrt T (w - CFC.sqrt T w) -
              (w - CFC.sqrt T w - CFC.sqrt T (w - CFC.sqrt T w)) =
            CFC.sqrt T (w - CFC.sqrt T w) + CFC.sqrt T (w - CFC.sqrt T w)
          abel
        rw [hdiff]
        have hS10 : 0 ≤ 1 - CFC.sqrt T := sub_nonneg.mpr hS1
        have hcommS : Commute (CFC.sqrt T) (1 - CFC.sqrt T) :=
          (Commute.one_right _).sub_right (Commute.refl _)
        have hmidS : (1 - CFC.sqrt T) * CFC.sqrt T * (1 - CFC.sqrt T) =
            CFC.sqrt T * (1 - CFC.sqrt T) * (1 - CFC.sqrt T) := by
          rw [hcommS.symm.eq]
        have hdecomp : CFC.sqrt T * (1 - CFC.sqrt T) =
            CFC.sqrt T * (1 - CFC.sqrt T) * CFC.sqrt T +
              (1 - CFC.sqrt T) * CFC.sqrt T * (1 - CFC.sqrt T) := by
          rw [hmidS, ← mul_add, add_sub_cancel, mul_one]
        have hsqsa : (CFC.sqrt T).adjoint = CFC.sqrt T := hSsa0
        have hp1 : 0 ≤ CFC.sqrt T * (1 - CFC.sqrt T) * CFC.sqrt T := by
          rw [nonneg_iff_isPositive]
          have hc := (nonneg_iff_isPositive.mp hS10).conj_adjoint (CFC.sqrt T)
          rwa [hsqsa] at hc
        have hp2 : 0 ≤ (1 - CFC.sqrt T) * CFC.sqrt T * (1 - CFC.sqrt T) := by
          rw [nonneg_iff_isPositive]
          have hc := (nonneg_iff_isPositive.mp hS0).conj_adjoint (1 - CFC.sqrt T)
          have h1Sadj : (1 - CFC.sqrt T).adjoint = 1 - CFC.sqrt T := hSsa
          rwa [h1Sadj] at hc
        have hpos_prod : 0 ≤ CFC.sqrt T * (1 - CFC.sqrt T) := by
          rw [hdecomp]
          exact add_nonneg hp1 hp2
        exact add_nonneg hpos_prod hpos_prod
      have hinner :
          RCLike.re ⟪((1 - CFC.sqrt T) * (1 - CFC.sqrt T)) u, u⟫_ℂ ≤
            RCLike.re ⟪(1 - T) u, u⟫_ℂ := by
        have hdiff := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left u
        rw [sub_apply, inner_sub_left, map_sub] at hdiff
        linarith
      have hzero : ⟪(1 - T) u, u⟫_ℂ = 0 := by
        change ⟪u - T u, u⟫_ℂ = 0
        nth_rw 1 [hu]
        rw [sub_self, inner_zero_left]
      have hnorm_sq :
          ‖(1 - CFC.sqrt T) u‖ ^ 2 = RCLike.re ⟪((1 - CFC.sqrt T) * (1 - CFC.sqrt T)) u, u⟫_ℂ := by
        have h1 : ⟪((1 - CFC.sqrt T) * (1 - CFC.sqrt T)) u, u⟫_ℂ =
            ⟪(1 - CFC.sqrt T) u, (1 - CFC.sqrt T) u⟫_ℂ := by
          calc
            ⟪((1 - CFC.sqrt T) * (1 - CFC.sqrt T)) u, u⟫_ℂ =
                ⟪(1 - CFC.sqrt T).adjoint ((1 - CFC.sqrt T) u), u⟫_ℂ := by
              rw [(show (1 - CFC.sqrt T).adjoint = 1 - CFC.sqrt T from hSsa)]; rfl
            _ = ⟪(1 - CFC.sqrt T) u, (1 - CFC.sqrt T) u⟫_ℂ := adjoint_inner_left _ _ _
        rw [h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hzero, map_zero] at hinner
      have hnorm0 : ‖(1 - CFC.sqrt T) u‖ = 0 := by nlinarith [norm_nonneg ((1 - CFC.sqrt T) u)]
      have hsub0 : u - CFC.sqrt T u = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp hsub0
  have hproj_eq : (1 - CFC.sqrt T).ker.starProjection x = (1 - T).ker.starProjection x := by
    simp only [hker]
  rw [← hproj_eq]
  exact tendsto_pow_ker_one_sub_starProjection hS0 hS1 x

omit [CompleteSpace E] in
private lemma re_inner_le_of_le {A B : E →L[𝕜] E} (hab : A ≤ B) (x : E) :
    RCLike.re ⟪A x, x⟫_𝕜 ≤ RCLike.re ⟪B x, x⟫_𝕜 := by
  have hdiff := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hab)).re_inner_nonneg_left x
  rw [sub_apply, inner_sub_left, map_sub] at hdiff
  exact sub_nonneg.mp hdiff

omit [CompleteSpace E] in
private lemma re_inner_nonneg_of_nonneg {A : E →L[𝕜] E} (ha : 0 ≤ A) (x : E) :
    0 ≤ RCLike.re ⟪A x, x⟫_𝕜 :=
  (nonneg_iff_isPositive.mp ha).re_inner_nonneg_left x

end PositiveContractionPowers

section AntitonePositive

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Strong convergence of decreasing positive operators**: an antitone sequence `R : ℕ →
(E →L[𝕜] E)` with `∀ n, 0 ≤ R n` converges strongly to a positive operator `R_∞` with
`0 ≤ R_∞ ≤ R n` for every `n`. -/
theorem tendsto_of_antitone_isPositive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {R : ℕ → (E →L[𝕜] E)} (hant : Antitone R) (hpos : ∀ n : ℕ, 0 ≤ R n) :
    ∃ R_inf : E →L[𝕜] E, 0 ≤ R_inf ∧ (∀ n : ℕ, R_inf ≤ R n) ∧
      ∀ x : E, Tendsto (fun n : ℕ ↦ R n x) atTop (𝓝 (R_inf x)) := by
  have hnorm_le : ∀ m n : ℕ, m ≤ n → ‖R m - R n‖ ≤ ‖R 0‖ := by
    intro m n hmn
    have hsub0 : 0 ≤ R m - R n := sub_nonneg.mpr (hant hmn)
    have hsub_le : R m - R n ≤ R 0 := (sub_le_self (R m) (hpos n)).trans (hant (Nat.zero_le m))
    exact opNorm_le_of_nonneg_le hsub0 hsub_le
  have hconv : ∀ x : E, ∃ y : E, Tendsto (fun n : ℕ ↦ R n x) atTop (𝓝 y) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hR0 : ‖R 0‖ = 0
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      have hm0 : R m = 0 := by
        have h1 : ‖R 0 - R m‖ = 0 :=
          le_antisymm (by simpa [hR0] using hnorm_le 0 m (Nat.zero_le m)) (norm_nonneg _)
        have hRm0 : R 0 = 0 := norm_eq_zero.mp hR0
        rw [hRm0, zero_sub, norm_neg, norm_eq_zero] at h1
        exact h1
      have hn0 : R n = 0 := by
        have h1 : ‖R 0 - R n‖ = 0 :=
          le_antisymm (by simpa [hR0] using hnorm_le 0 n (Nat.zero_le n)) (norm_nonneg _)
        have hRn0 : R 0 = 0 := norm_eq_zero.mp hR0
        rw [hRn0, zero_sub, norm_neg, norm_eq_zero] at h1
        exact h1
      simpa [hm0, hn0] using hε
    have hR0_pos : 0 < ‖R 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR0)
    let f : ℕ → ℝ := fun n ↦ RCLike.re ⟪R n x, x⟫_𝕜
    have hfant : Antitone f := fun m n hmn ↦ re_inner_le_of_le (hant hmn) x
    have hfbdd : BddBelow (Set.range f) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact re_inner_nonneg_of_nonneg (hpos n) x⟩
    have hf_cauchy : CauchySeq f := (tendsto_atTop_ciInf hfant hfbdd).cauchySeq
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hf_cauchy (ε ^ 2 / ‖R 0‖) (div_pos (sq_pos_of_pos hε) hR0_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hpair : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (R a x) (R b x) < ε := by
      intro a b ha hab
      rw [dist_eq_norm]
      have hsub0 : 0 ≤ R a - R b := sub_nonneg.mpr (hant hab)
      have hsq : ‖(R a - R b) x‖ ^ 2 ≤ ‖R a - R b‖ * (f a - f b) := by
        have h1 := inner_sq_le_opNorm_mul_re_inner hsub0 x
        have h2 : RCLike.re ⟪(R a - R b) x, x⟫_𝕜 = f a - f b := by
          rw [sub_apply, inner_sub_left, map_sub]
        rwa [h2] at h1
      have hab_f : f a - f b < ε ^ 2 / ‖R 0‖ := by
        have hd := hN a ha b (ha.trans hab)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfant hab))] at hd
        exact hd
      have hnorm_ab : ‖R a - R b‖ ≤ ‖R 0‖ := hnorm_le a b hab
      have hsq_lt : ‖R a x - R b x‖ ^ 2 < ε ^ 2 := by
        calc
          ‖R a x - R b x‖ ^ 2 = ‖(R a - R b) x‖ ^ 2 := rfl
          _ ≤ ‖R a - R b‖ * (f a - f b) := hsq
          _ ≤ ‖R 0‖ * (f a - f b) :=
            mul_le_mul_of_nonneg_right hnorm_ab (sub_nonneg.mpr (hfant hab))
          _ < ‖R 0‖ * (ε ^ 2 / ‖R 0‖) := mul_lt_mul_of_pos_left hab_f hR0_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hR0
      nlinarith [norm_nonneg (R a x - R b x)]
    rcases le_total m n with hmn | hnm
    · exact hpair m n hm hmn
    · rw [dist_comm]; exact hpair n m hn hnm
  let R_inf := strongLimitOfTendsto R hconv
  have hlim := tendsto_strongLimitOfTendsto R hconv
  have hinf0 : 0 ≤ R_inf := by
    rw [nonneg_iff_isPositive, isPositive_iff']
    refine ⟨?_, fun x ↦ ?_⟩
    · ext x
      apply ext_inner_right 𝕜
      intro y
      have h1 : Tendsto (fun n ↦ ⟪R n x, y⟫_𝕜) atTop (𝓝 ⟪R_inf x, y⟫_𝕜) :=
        (hlim x).inner (tendsto_const_nhds (x := y))
      have h2 : Tendsto (fun n ↦ ⟪x, R n y⟫_𝕜) atTop (𝓝 ⟪x, R_inf y⟫_𝕜) :=
        (tendsto_const_nhds (x := x)).inner (hlim y)
      have h1' : Tendsto (fun n ↦ ⟪x, R n y⟫_𝕜) atTop (𝓝 ⟪R_inf x, y⟫_𝕜) :=
        h1.congr fun n ↦ (nonneg_iff_isPositive.mp (hpos n)).inner_left_eq_inner_right x y
      have heq_inner : ⟪R_inf x, y⟫_𝕜 = ⟪x, R_inf y⟫_𝕜 := tendsto_nhds_unique h1' h2
      calc
        ⟪(star R_inf) x, y⟫_𝕜 = ⟪R_inf.adjoint x, y⟫_𝕜 := rfl
        _ = ⟪x, R_inf y⟫_𝕜 := adjoint_inner_left (𝕜 := 𝕜) R_inf y x
        _ = ⟪R_inf x, y⟫_𝕜 := heq_inner.symm
    · have h1 : Tendsto (fun n ↦ RCLike.re ⟪R n x, x⟫_𝕜) atTop
          (𝓝 (RCLike.re ⟪R_inf x, x⟫_𝕜)) :=
        (RCLike.continuous_re.tendsto _).comp ((hlim x).inner (tendsto_const_nhds (x := x)))
      have hre0 : 0 ≤ RCLike.re ⟪R_inf x, x⟫_𝕜 :=
        ge_of_tendsto' (α := ℝ) h1 fun n ↦ re_inner_nonneg_of_nonneg (hpos n) x
      have hsym_x : ⟪R_inf x, x⟫_𝕜 = (RCLike.re ⟪R_inf x, x⟫_𝕜 : 𝕜) := by
        refine (RCLike.conj_eq_iff_re.mp ?_).symm
        have h1x : Tendsto (fun n ↦ ⟪R n x, x⟫_𝕜) atTop (𝓝 ⟪R_inf x, x⟫_𝕜) :=
          (hlim x).inner (tendsto_const_nhds (x := x))
        have h2x : Tendsto (fun n ↦ starRingEnd 𝕜 ⟪R n x, x⟫_𝕜) atTop
            (𝓝 (starRingEnd 𝕜 ⟪R_inf x, x⟫_𝕜)) :=
          (RCLike.continuous_conj.tendsto _).comp h1x
        have hconj_eq : (fun n ↦ starRingEnd 𝕜 ⟪R n x, x⟫_𝕜) = (fun n ↦ ⟪R n x, x⟫_𝕜) := by
          ext n
          rw [inner_conj_symm]
          exact ((nonneg_iff_isPositive.mp (hpos n)).inner_left_eq_inner_right x x).symm
        rw [hconj_eq] at h2x
        exact tendsto_nhds_unique h2x h1x
      rw [hsym_x]
      exact RCLike.ofReal_nonneg.mpr hre0
  have hinf_le : ∀ n : ℕ, R_inf ≤ R n := by
    intro n
    rw [le_def, isPositive_iff']
    have hsa_n : IsSelfAdjoint (R n) := (nonneg_iff_isPositive.mp (hpos n)).isSelfAdjoint
    have hsa_inf : IsSelfAdjoint R_inf := (nonneg_iff_isPositive.mp hinf0).isSelfAdjoint
    refine ⟨hsa_n.sub hsa_inf, fun x ↦ ?_⟩
    have h1 : Tendsto (fun m ↦ RCLike.re ⟪R (m + n) x, x⟫_𝕜) atTop
        (𝓝 (RCLike.re ⟪R_inf x, x⟫_𝕜)) :=
      ((RCLike.continuous_re.tendsto _).comp ((hlim x).inner (tendsto_const_nhds (x := x)))).comp
        (tendsto_add_atTop_nat n)
    have hle_re := le_of_tendsto' (α := ℝ) h1 fun m ↦
      re_inner_le_of_le (hant (Nat.le_add_left n m)) x
    have hreal : ⟪(R n - R_inf) x, x⟫_𝕜 = (RCLike.re ⟪(R n - R_inf) x, x⟫_𝕜 : 𝕜) := by
      refine (RCLike.conj_eq_iff_re.mp ?_).symm
      have heq : ⟪x, (R n - R_inf) x⟫_𝕜 = ⟪(R n - R_inf) x, x⟫_𝕜 := by
        calc
          ⟪x, (R n - R_inf) x⟫_𝕜 = ⟪(R n - R_inf).adjoint x, x⟫_𝕜 :=
            (adjoint_inner_left (𝕜 := 𝕜) (R n - R_inf) x x).symm
          _ = ⟪(R n - R_inf) x, x⟫_𝕜 := by
            rw [(show (R n - R_inf).adjoint = R n - R_inf from hsa_n.sub hsa_inf)]
      simpa [inner_conj_symm] using heq
    rw [hreal, RCLike.ofReal_nonneg]
    simp only [sub_apply, inner_sub_left, map_sub]
    exact sub_nonneg.mpr hle_re
  exact ⟨R_inf, hinf0, hinf_le, hlim⟩

/-- An antitone sequence of positive bounded operators converges strongly to `0` if
`⟪R n x, x⟫_𝕜 → 0` for every `x : E`. -/
theorem tendsto_zero_of_antitone_isPositive_of_inner_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {R : ℕ → (E →L[𝕜] E)} (hant : Antitone R) (hpos : ∀ n : ℕ, 0 ≤ R n)
    (hinner : ∀ x : E, Tendsto (fun n : ℕ ↦ ⟪R n x, x⟫_𝕜) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n : ℕ ↦ R n x) atTop (𝓝 0) := by
  obtain ⟨R_inf, hinf0, -, hlim⟩ := tendsto_of_antitone_isPositive hant hpos
  have hzero : R_inf = 0 := by
    have h1 : ∀ y : E, ⟪R_inf y, y⟫_𝕜 = 0 := by
      intro y
      have ht : Tendsto (fun n ↦ ⟪R n y, y⟫_𝕜) atTop (𝓝 ⟪R_inf y, y⟫_𝕜) :=
        (hlim y).inner (tendsto_const_nhds (x := y))
      exact tendsto_nhds_unique ht (hinner y)
    ext y
    have hsq := inner_sq_le_opNorm_mul_re_inner hinf0 y
    rw [h1 y, map_zero, mul_zero] at hsq
    have hnorm0 : ‖R_inf y‖ = 0 := by nlinarith [norm_nonneg (R_inf y)]
    exact norm_eq_zero.mp hnorm0
  simpa [hzero] using hlim x

end AntitonePositive

section SubspaceCompression

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Compression `M.orthogonalProjectionOnto ∘L P ∘L M.subtypeL` of a bounded operator `P` to a
closed subspace `M`. -/
@[expose] def compressionSubmodule (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    (P : E →L[𝕜] E) : ↥M →L[𝕜] ↥M :=
  M.orthogonalProjectionOnto ∘L P ∘L M.subtypeL

omit [CompleteSpace E] in
/-- Definitional unfolding of `ContinuousLinearMap.compressionSubmodule`. -/
theorem compressionSubmodule_def (M : Submodule 𝕜 E) [M.HasOrthogonalProjection] (P : E →L[𝕜] E) :
    compressionSubmodule M P = M.orthogonalProjectionOnto ∘L P ∘L M.subtypeL :=
  rfl

omit [CompleteSpace E] in
/-- Pointwise evaluation of `ContinuousLinearMap.compressionSubmodule`. -/
@[simp, grind =]
theorem compressionSubmodule_apply (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    (P : E →L[𝕜] E) (x : ↥M) :
    compressionSubmodule M P x = M.orthogonalProjectionOnto (P x) :=
  rfl

/-- For an orthogonal projection `P`, the compression defect `C - C ^ 2` equals
`M.orthogonalProjectionOnto ∘L P ∘L (1 - M.starProjection) ∘L P ∘L M.subtypeL`. -/
theorem compressionSubmodule_sub_sq (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    compressionSubmodule M P - compressionSubmodule M P ^ 2 =
      M.orthogonalProjectionOnto ∘L P ∘L (1 - M.starProjection) ∘L P ∘L M.subtypeL := by
  ext x : 1
  refine Subtype.ext ?_
  have hPP : P (P (x : E)) = P (x : E) :=
    congrArg (fun f : E →L[𝕜] E ↦ f (x : E)) hP.isIdempotentElem
  have hstar_apply : ∀ y : E, ((M.orthogonalProjectionOnto y : ↥M) : E) = M.starProjection y :=
    fun _ ↦ rfl
  simp only [sub_apply, sq, compressionSubmodule_apply, comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub, hstar_apply]
  change M.starProjection (P (x : E)) - M.starProjection (P (M.starProjection (P (x : E)))) =
    M.starProjection (P (P (x : E) - M.starProjection (P (x : E))))
  have hlin : P (P (x : E) - M.starProjection (P (x : E))) =
      P (P (x : E)) - P (M.starProjection (P (x : E))) := map_sub P _ _
  rw [hlin, hPP, map_sub]

/-- Compression of an orthogonal projection `P` to `M` is idempotent if and only if `M` is
invariant under `P`. -/
theorem isIdempotentElem_compressionSubmodule_iff (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    IsIdempotentElem (compressionSubmodule M P) ↔ ∀ x ∈ M, P x ∈ M := by
  have hMproj : IsStarProjection M.starProjection :=
    ⟨M.isIdempotentElem_starProjection, isSelfAdjoint_starProjection M⟩
  have hPadj : P.adjoint = P := hP.isSelfAdjoint
  have hSadj : M.starProjection.adjoint = M.starProjection := hMproj.isSelfAdjoint
  constructor
  · intro hidem x hx
    have hxM : M.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
    have hPPx : P (P x) = P x := congrArg (fun f : E →L[𝕜] E ↦ f x) hP.isIdempotentElem
    have hC2 : M.starProjection (P (M.starProjection (P x))) = M.starProjection (P x) := by
      have hmul : (compressionSubmodule M P * compressionSubmodule M P) ⟨x, hx⟩ =
          compressionSubmodule M P ⟨x, hx⟩ :=
        congrArg (fun f : ↥M →L[𝕜] ↥M ↦ f ⟨x, hx⟩) hidem.eq
      exact congrArg Subtype.val hmul
    set m := M.starProjection (P x)
    have hm : m ∈ M := Submodule.starProjection_apply_mem M (P x)
    set y := P x - m
    have hy_orth : y ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal (P x)
    have hmy0 : ⟪m, y⟫_𝕜 = 0 := (Submodule.mem_orthogonal M y).mp hy_orth m hm
    have hym0 : ⟪y, m⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, hmy0, map_zero]
    have hPx_decomp : P x = m + y := by simp [y]
    have hPx_sq : ⟪P x, P x⟫_𝕜 = ⟪m, m⟫_𝕜 + ⟪y, y⟫_𝕜 := by
      calc
        ⟪P x, P x⟫_𝕜 = ⟪m + y, m + y⟫_𝕜 := by rw [hPx_decomp]
        _ = ⟪m, m⟫_𝕜 + ⟪m, y⟫_𝕜 + (⟪y, m⟫_𝕜 + ⟪y, y⟫_𝕜) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
        _ = ⟪m, m⟫_𝕜 + ⟪y, y⟫_𝕜 := by rw [hmy0, hym0]; ring
    have hPx_mx : ⟪P x, P x⟫_𝕜 = ⟪m, x⟫_𝕜 := by
      calc
        ⟪P x, P x⟫_𝕜 = ⟪P.adjoint (P x), x⟫_𝕜 :=
          (adjoint_inner_left (𝕜 := 𝕜) P x (P x)).symm
        _ = ⟪P (P x), x⟫_𝕜 := by rw [hPadj]
        _ = ⟪P x, x⟫_𝕜 := by rw [hPPx]
        _ = ⟪P x, M.starProjection x⟫_𝕜 := by rw [hxM]
        _ = ⟪M.starProjection.adjoint (P x), x⟫_𝕜 :=
          (adjoint_inner_left (𝕜 := 𝕜) M.starProjection x (P x)).symm
        _ = ⟪m, x⟫_𝕜 := by rw [hSadj]
    have hmx_mm : ⟪m, x⟫_𝕜 = ⟪m, m⟫_𝕜 := by
      calc
        ⟪m, x⟫_𝕜 = ⟪M.starProjection (P m), x⟫_𝕜 := by rw [hC2]
        _ = ⟪P m, M.starProjection.adjoint x⟫_𝕜 :=
          (adjoint_inner_right (𝕜 := 𝕜) M.starProjection (P m) x).symm
        _ = ⟪P m, x⟫_𝕜 := by rw [hSadj, hxM]
        _ = ⟪m, P.adjoint x⟫_𝕜 := (adjoint_inner_right (𝕜 := 𝕜) P m x).symm
        _ = ⟪m, P x⟫_𝕜 := by rw [hPadj]
        _ = ⟪m, m + y⟫_𝕜 := by rw [hPx_decomp]
        _ = ⟪m, m⟫_𝕜 + ⟪m, y⟫_𝕜 := inner_add_right m m y
        _ = ⟪m, m⟫_𝕜 := by rw [hmy0, add_zero]
    have hyy0 : ⟪y, y⟫_𝕜 = 0 := by
      have hsum : ⟪m, m⟫_𝕜 + ⟪y, y⟫_𝕜 = ⟪m, m⟫_𝕜 := by
        rw [← hPx_sq, hPx_mx, hmx_mm]
      linear_combination hsum
    have hy0 : y = 0 := (inner_self_eq_zero (𝕜 := 𝕜)).mp hyy0
    have hPx_eq : P x = m := sub_eq_zero.mp hy0
    rw [hPx_eq]
    exact hm
  · intro hinv
    rw [IsIdempotentElem]
    ext x : 1
    refine Subtype.ext ?_
    have hmem : P (x : E) ∈ M := hinv x x.property
    have hproj : M.starProjection (P (x : E)) = P (x : E) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    have hPP : P (P (x : E)) = P (x : E) :=
      congrArg (fun f : E →L[𝕜] E ↦ f (x : E)) hP.isIdempotentElem
    change M.starProjection (P (M.starProjection (P (x : E)))) = M.starProjection (P (x : E))
    rw [hproj]
    have hmem2 : P (P (x : E)) ∈ M := hinv (P (x : E)) hmem
    rw [Submodule.starProjection_eq_self_iff.mpr hmem2, hPP]

/-- The kernel of `compressionSubmodule M P` (for an orthogonal projection `P`) is
`Submodule.comap M.subtype P.ker`. -/
theorem ker_compressionSubmodule (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    (compressionSubmodule M P).ker = Submodule.comap M.subtype P.ker := by
  have hMproj : IsStarProjection M.starProjection :=
    ⟨M.isIdempotentElem_starProjection, isSelfAdjoint_starProjection M⟩
  ext x
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  change compressionSubmodule M P x = 0 ↔ P (x : E) = 0
  constructor
  · intro hx
    have h0 : M.starProjection (P (x : E)) = 0 := congrArg Subtype.val hx
    have hPP : P (P (x : E)) = P (x : E) :=
      congrArg (fun f : E →L[𝕜] E ↦ f (x : E)) hP.isIdempotentElem
    have hPadj : P.adjoint = P := hP.isSelfAdjoint
    have hSadj : M.starProjection.adjoint = M.starProjection := hMproj.isSelfAdjoint
    have hxM : M.starProjection (x : E) = (x : E) :=
      Submodule.starProjection_eq_self_iff.mpr x.property
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    calc
      ⟪P (x : E), P (x : E)⟫_𝕜 = ⟪P.adjoint (P (x : E)), (x : E)⟫_𝕜 :=
        (adjoint_inner_left (𝕜 := 𝕜) P (x : E) (P (x : E))).symm
      _ = ⟪P (P (x : E)), (x : E)⟫_𝕜 := by rw [hPadj]
      _ = ⟪P (x : E), (x : E)⟫_𝕜 := by rw [hPP]
      _ = ⟪P (x : E), M.starProjection (x : E)⟫_𝕜 := by rw [hxM]
      _ = ⟪M.starProjection.adjoint (P (x : E)), (x : E)⟫_𝕜 :=
        (adjoint_inner_left (𝕜 := 𝕜) M.starProjection (x : E) (P (x : E))).symm
      _ = ⟪M.starProjection (P (x : E)), (x : E)⟫_𝕜 := by rw [hSadj]
      _ = 0 := by simp [h0]
  · intro hx
    refine Subtype.ext ?_
    change M.starProjection (P (x : E)) = 0
    simp [hx]

/-- The kernel of `1 - compressionSubmodule M P` (for an orthogonal projection `P`) is
`Submodule.comap M.subtype P.range`. -/
theorem ker_one_sub_compressionSubmodule (M : Submodule 𝕜 E) [M.HasOrthogonalProjection]
    {P : E →L[𝕜] E} (hP : IsStarProjection P) :
    (1 - compressionSubmodule M P).ker = Submodule.comap M.subtype P.range := by
  have h1P : IsStarProjection (1 - P) := hP.one_sub
  have hsub : 1 - compressionSubmodule M P = compressionSubmodule M (1 - P) := by
    ext x : 1
    refine Subtype.ext ?_
    have hxM : M.starProjection (x : E) = (x : E) :=
      Submodule.starProjection_eq_self_iff.mpr x.property
    change (x : E) - M.starProjection (P (x : E)) = M.starProjection ((x : E) - P (x : E))
    rw [map_sub, hxM]
  rw [hsub, ker_compressionSubmodule M h1P]
  ext x
  simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  change (x : E) - P (x : E) = 0 ↔ ∃ y : E, P y = (x : E)
  rw [sub_eq_zero]
  constructor
  · intro hx; exact ⟨x, hx.symm⟩
  · rintro ⟨y, hy⟩
    have hPP : P (P y) = P y := congrArg (fun f : E →L[𝕜] E ↦ f y) hP.isIdempotentElem
    calc
      (x : E) = P y := hy.symm
      _ = P (P y) := hPP.symm
      _ = P (x : E) := by rw [hy]

end SubspaceCompression

end ContinuousLinearMap
