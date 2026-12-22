module

public import PaperLib.Probability.RandomMatrixUniversality.AiryNoisePath

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The General-β Stochastic Airy Quadratic Form and Compact-Support Orthogonal Density

Constructs the compactly supported form subspace `airyCompactSubspace` (`L_c*`) and the
finite-codimension `L²`-orthogonal subspaces `airyOrthSubspace h` inside `AiryFormSpace` (`L*`),
proves density of `L_c* ∩ (span h)⊥` inside `L* ∩ (span h)⊥` via a continuous linear right inverse
onto the finite-dimensional range of the constraint map, and develops the general-`β` stochastic
Airy quadratic form `betaAiryForm β B hB` (`H_β(B)`), its compact-support integration-by-parts
formula, its operator norm bound, its Gårding inequality, and its `δ`-weighted Gårding lower bound.

## Main declarations

* `ProbabilityTheory.HasAiryCompactSupport`: predicate that `airyEval u` vanishes on `[L, ∞)` for
  some `L ≥ 0`.
* `ProbabilityTheory.airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero`,
  `ProbabilityTheory.airyDeriv_ae_zero_of_airyEval_eq_zero`: vanishing of `airyEval u` on `[a, b]`
  or `[L, ∞)` forces `airyDeriv u = 0` almost everywhere there.
* `ProbabilityTheory.airyCompactSubspace`: submodule `L_c* ≤ AiryFormSpace` of compactly supported
  form elements, with density `ProbabilityTheory.dense_airyCompactSubspace`.
* `ProbabilityTheory.airyOrthSubspace`: finite-codimension submodule of `u ∈ AiryFormSpace`
  `L²`-orthogonal to `h : Fin r → AiryL2`.
* `ProbabilityTheory.exists_airyCompact_inter_orth_approx`,
  `ProbabilityTheory.closure_airyCompact_inf_airyOrthSubspace`: density of
  `airyCompactSubspace ⊓ airyOrthSubspace h` in `airyOrthSubspace h`.
* `ProbabilityTheory.IsAdmissibleNoise.const_mul`,
  `ProbabilityTheory.IsAdmissibleNoise.add_const`,
  `ProbabilityTheory.IsAdmissibleNoise.congr_Ici`: admissibility closure properties.
* `ProbabilityTheory.betaAiryForm`: the bounded symmetric general-`β` stochastic Airy bilinear
  form `H_β(B)` on `AiryFormSpace`.
* `ProbabilityTheory.betaAiryForm_apply_eq_integral`,
  `ProbabilityTheory.abs_betaAiryForm_apply_le`,
  `ProbabilityTheory.betaAiryForm_compactSupport_eq`: integral expansion, boundedness, and
  compact-support integration by parts for `betaAiryForm`.
* `ProbabilityTheory.betaAiryForm_garding`,
  `ProbabilityTheory.betaAiryForm_eq_delta_integral_add`,
  `ProbabilityTheory.betaAiryForm_garding_delta`,
  `ProbabilityTheory.le_betaAiryForm_of_garding_delta`: standard and `δ`-weighted Gårding bounds.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Pointwise evaluation and `L²`-inclusion helpers -/

/-- For `x ≥ 0`, `airyEval 0 x = 0`. -/
theorem airyEval_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : airyEval 0 x = 0 := by
  rw [airyEval_def, airyDeriv_zero, intervalIntegral.integral_of_le hx]
  have hae : ((0 : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] 0 :=
    ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1) (Lp.coeFn_zero ℝ 2 airyMeasure)
  rw [integral_congr_ae hae]
  simp

/-- Additivity of `airyEval` for `x ≥ 0`. -/
theorem airyEval_add_of_nonneg (u v : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (u + v) x = airyEval u x + airyEval v x := by
  rw [airyEval_def, airyEval_def, airyEval_def, airyDeriv_add]
  exact intervalIntegral_airyL2_add (airyDeriv u) (airyDeriv v) hx

/-- Scalar multiplication for `airyEval` for `x ≥ 0`. -/
theorem airyEval_smul_of_nonneg (c : ℝ) (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (c • u) x = c * airyEval u x := by
  rw [airyEval_def, airyEval_def, airyDeriv_smul, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx]
  have hae : ((c • airyDeriv u : AiryL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)]
      fun t ↦ c * (airyDeriv u : ℝ → ℝ) t :=
    ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1) (Lp.coeFn_smul c (airyDeriv u))
  rw [integral_congr_ae hae, integral_const_mul]

/-- Subtraction for `airyEval` for `x ≥ 0`. -/
theorem airyEval_sub_of_nonneg (u v : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (u - v) x = airyEval u x - airyEval v x := by
  have h := airyEval_add_of_nonneg (u - v) v hx
  rw [sub_add_cancel] at h
  linarith

/-- `airyFormInclusion u` vanishes if and only if `u = 0`. -/
@[simp, grind =]
theorem airyFormInclusion_eq_zero_iff {u : AiryFormSpace} :
    airyFormInclusion u = 0 ↔ u = 0 :=
  ⟨fun h ↦ airyFormInclusion_injective (h.trans airyFormInclusion.map_zero.symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- `‖airyFormInclusion u‖` is strictly positive if and only if `u ≠ 0`. -/
theorem norm_airyFormInclusion_pos_iff {u : AiryFormSpace} :
    0 < ‖airyFormInclusion u‖ ↔ u ≠ 0 := by
  rw [norm_pos_iff, Ne, airyFormInclusion_eq_zero_iff]

/-! ### Compact-support form subspace `L_c*` and derivative vanishing -/

/-- An element `u ∈ AiryFormSpace` has compact support on `[0, ∞)` if `airyEval u` vanishes on
`[L, ∞)` for some `L ≥ 0`. -/
def HasAiryCompactSupport (u : AiryFormSpace) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ≥ L, airyEval u x = 0

/-- Definitional expansion of `ProbabilityTheory.HasAiryCompactSupport`. -/
theorem hasAiryCompactSupport_def (u : AiryFormSpace) :
    HasAiryCompactSupport u = (∃ L : ℝ, 0 ≤ L ∧ ∀ x ≥ L, airyEval u x = 0) := by rfl

/-- Characterization of `ProbabilityTheory.HasAiryCompactSupport`. -/
@[simp, grind =]
theorem hasAiryCompactSupport_iff {u : AiryFormSpace} :
    HasAiryCompactSupport u ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x ≥ L, airyEval u x = 0 := by rfl

/-- If `airyEval u` vanishes on `[a, b]` (`0 ≤ a`), then `airyDeriv u` vanishes almost everywhere
on `(a, b]`. -/
theorem airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x ∈ Icc a b, airyEval u x = 0) :
    (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a b)] 0 := by
  rcases lt_or_ge a b with hab | hba
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hb : 0 ≤ b := ha.trans hab.le
    have hint : IntervalIntegrable (airyDeriv u : ℝ → ℝ) volume 0 b :=
      intervalIntegrable_of_airyL2 (airyDeriv u) le_rfl hb
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hmem
    have hmem_uIcc : x ∈ uIcc (0 : ℝ) b := by
      rw [uIcc_of_le hb]
      exact ⟨ha.trans hmem.1.le, hmem.2.le⟩
    have h0_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) b := by
      rw [uIcc_of_le hb]
      exact ⟨le_rfl, hb⟩
    have hderiv := hx hmem_uIcc 0 h0_uIcc
    have hconst : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, (airyDeriv u : ℝ → ℝ) t) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
      rw [← airyEval_def]
      exact hu y ⟨hy.1.le, hy.2.le⟩
    exact hderiv.unique hconst
  · rw [Ioc_eq_empty_of_le hba, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot

/-- If `airyEval u` vanishes on `[L, ∞)` (`0 ≤ L`), then `airyDeriv u` vanishes almost everywhere
on `(L, ∞)`. -/
theorem airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero (u : AiryFormSpace) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x ≥ L, airyEval u x = 0) :
    (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi L)] 0 := by
  have hunion : Ioi L = ⋃ n : ℕ, Ioc L (L + (n + 1 : ℕ)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (x - L)
    exact ⟨n, hx, by linarith [show (n : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.le_succ n]⟩
  rw [EventuallyEq, hunion, ae_restrict_iUnion_iff]
  intro n
  exact airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero u hL fun x hx ↦ hu x hx.1

/-- If `airyEval u` vanishes on `[L, ∞)` (`0 ≤ L`), then `airyDeriv u` vanishes almost everywhere
on `[L, ∞)`. -/
theorem airyDeriv_ae_zero_of_airyEval_eq_zero (u : AiryFormSpace) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x ≥ L, airyEval u x = 0) :
    (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ici L)] 0 := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero u hL hu

/-- The linear subspace `L_c* ≤ AiryFormSpace` of compactly supported form elements. -/
def airyCompactSubspace : Submodule ℝ AiryFormSpace where
  carrier := {u : AiryFormSpace | HasAiryCompactSupport u}
  zero_mem' := ⟨0, le_rfl, fun _ hx ↦ airyEval_zero_of_nonneg hx⟩
  add_mem' {u v} := by
    rintro ⟨L₁, hL₁, hu⟩ ⟨L₂, hL₂, hv⟩
    refine ⟨max L₁ L₂, le_max_of_le_left hL₁, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := hL₁.trans ((le_max_left L₁ L₂).trans hx)
    rw [airyEval_add_of_nonneg u v hx0,
      hu x ((le_max_left L₁ L₂).trans hx), hv x ((le_max_right L₁ L₂).trans hx), add_zero]
  smul_mem' c {u} := by
    rintro ⟨L, hL, hu⟩
    refine ⟨L, hL, fun x hx ↦ ?_⟩
    rw [airyEval_smul_of_nonneg c u (hL.trans hx), hu x hx, mul_zero]

/-- Definitional expansion of `ProbabilityTheory.airyCompactSubspace`. -/
theorem airyCompactSubspace_def :
    (airyCompactSubspace : Set AiryFormSpace) =
      {u : AiryFormSpace | HasAiryCompactSupport u} := by rfl

/-- Membership in `ProbabilityTheory.airyCompactSubspace`. -/
@[simp]
theorem mem_airyCompactSubspace_iff {u : AiryFormSpace} :
    u ∈ airyCompactSubspace ↔ HasAiryCompactSupport u := by rfl

/-- `airyCompactSubspace` (`L_c*`) is dense in `AiryFormSpace` (`L*`). -/
theorem dense_airyCompactSubspace : Dense (airyCompactSubspace : Set AiryFormSpace) := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨L, _, _, _, v, _, hv_zero, _, hvu⟩ := exists_piecewiseLinear_approx_airyFormSpace u hε
  refine ⟨v, ?_, ⟨L, Nat.cast_nonneg L, hv_zero⟩⟩
  rwa [Metric.mem_ball, dist_eq_norm]

/-! ### Finite-codimension `L²`-orthogonal subspaces and constrained compact-support density -/

/-- The finite-codimension submodule of `u ∈ AiryFormSpace` `L²`-orthogonal to each `h i`. -/
def airyOrthSubspace {r : ℕ} (h : Fin r → AiryL2) : Submodule ℝ AiryFormSpace where
  carrier := {u : AiryFormSpace | ∀ i : Fin r, ⟪airyFormInclusion u, h i⟫_ℝ = 0}
  zero_mem' i := by rw [map_zero, inner_zero_left]
  add_mem' {u v} hu hv i := by rw [map_add, inner_add_left, hu i, hv i, add_zero]
  smul_mem' c {u} hu i := by
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, hu i, mul_zero]

/-- Definitional expansion of `ProbabilityTheory.airyOrthSubspace`. -/
theorem airyOrthSubspace_def {r : ℕ} (h : Fin r → AiryL2) :
    (airyOrthSubspace h : Set AiryFormSpace) =
      {u : AiryFormSpace | ∀ i : Fin r, ⟪airyFormInclusion u, h i⟫_ℝ = 0} := by rfl

/-- Membership in `ProbabilityTheory.airyOrthSubspace`. -/
@[simp]
theorem mem_airyOrthSubspace_iff {r : ℕ} {h : Fin r → AiryL2} {u : AiryFormSpace} :
    u ∈ airyOrthSubspace h ↔ ∀ i : Fin r, ⟪airyFormInclusion u, h i⟫_ℝ = 0 := by rfl

/-- `airyOrthSubspace h` is a closed subspace of `AiryFormSpace`. -/
theorem isClosed_airyOrthSubspace {r : ℕ} (h : Fin r → AiryL2) :
    IsClosed (airyOrthSubspace h : Set AiryFormSpace) := by
  have heq : (airyOrthSubspace h : Set AiryFormSpace) =
      ⋂ i : Fin r, (fun u : AiryFormSpace ↦ ⟪airyFormInclusion u, h i⟫_ℝ) ⁻¹' {0} := by
    ext u
    simp [mem_airyOrthSubspace_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage
    (airyFormInclusion.continuous.inner continuous_const)

/-- Continuous linear map `u ↦ (⟪J u, h i⟫)_{i : Fin r}` whose kernel is `airyOrthSubspace h`. -/
private def airyOrthConstraintCLM {r : ℕ} (h : Fin r → AiryL2) :
    AiryFormSpace →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin r ↦ ((innerSL ℝ).flip (h i)).comp airyFormInclusion

private lemma airyOrthConstraintCLM_apply {r : ℕ} (h : Fin r → AiryL2) (u : AiryFormSpace)
    (i : Fin r) :
    airyOrthConstraintCLM h u i = ⟪airyFormInclusion u, h i⟫_ℝ := rfl

private lemma mem_airyOrthSubspace_iff_constraint_eq_zero {r : ℕ} (h : Fin r → AiryL2)
    {u : AiryFormSpace} :
    u ∈ airyOrthSubspace h ↔ airyOrthConstraintCLM h u = 0 := by
  rw [mem_airyOrthSubspace_iff, funext_iff]
  rfl

/-- **Compact-support orthogonal density**: every `u ∈ airyOrthSubspace h` can be approximated
arbitrarily closely in `AiryFormSpace` norm by elements of
`airyCompactSubspace ⊓ airyOrthSubspace h`. -/
theorem exists_airyCompact_inter_orth_approx {r : ℕ} (h : Fin r → AiryL2)
    {u : AiryFormSpace} (hu : u ∈ airyOrthSubspace h) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ airyCompactSubspace, v ∈ airyOrthSubspace h ∧ ‖v - u‖ < ε := by
  let T := airyOrthConstraintCLM h
  let R : Submodule ℝ (Fin r → ℝ) := LinearMap.range (T : AiryFormSpace →ₗ[ℝ] (Fin r → ℝ))
  let W : Submodule ℝ (Fin r → ℝ) :=
    airyCompactSubspace.map (T : AiryFormSpace →ₗ[ℝ] (Fin r → ℝ))
  have hW_closed : IsClosed (W : Set (Fin r → ℝ)) := W.isClosed_of_finiteDimensional
  have hR_le_W : R ≤ W := by
    rintro _ ⟨x, rfl⟩
    have hx_cl : x ∈ closure (airyCompactSubspace : Set AiryFormSpace) :=
      dense_airyCompactSubspace x
    have hTx_cl : T x ∈ closure (T '' (airyCompactSubspace : Set AiryFormSpace)) :=
      image_closure_subset_closure_image T.continuous ⟨x, hx_cl, rfl⟩
    have himg : T '' (airyCompactSubspace : Set AiryFormSpace) = (W : Set (Fin r → ℝ)) := rfl
    rw [himg, hW_closed.closure_eq] at hTx_cl
    exact hTx_cl
  let f : airyCompactSubspace →L[ℝ] R := T.rangeRestrict.comp airyCompactSubspace.subtypeL
  have hf_surj : LinearMap.range (f : airyCompactSubspace →ₗ[ℝ] R) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨w, hw_mem, hw_eq⟩ := hR_le_W y.property
    exact ⟨⟨w, hw_mem⟩, Subtype.ext hw_eq⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hf_surj
  let S : R →L[ℝ] AiryFormSpace := airyCompactSubspace.subtypeL.comp g
  have hS_mem (y : R) : S y ∈ airyCompactSubspace := (g y).property
  have hTS (y : R) : T (S y) = y.val := by
    have hfg : f (g y) = y := congr($hg y)
    exact congrArg Subtype.val hfg
  have hTu : T u = 0 := (mem_airyOrthSubspace_iff_constraint_eq_zero h).mp hu
  let M : ℝ := 1 + ‖S‖ * ‖T‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ‖S‖ * ‖T‖ := mul_nonneg (norm_nonneg S) (norm_nonneg T)
    linarith
  obtain ⟨u₀, hu₀_dist, hu₀_mem⟩ :=
    Metric.dense_iff.mp dense_airyCompactSubspace u (ε / M) (div_pos hε hM_pos)
  rw [Metric.mem_ball, dist_eq_norm] at hu₀_dist
  let y₀ : R := T.rangeRestrict u₀
  let v : AiryFormSpace := u₀ - S y₀
  refine ⟨v, airyCompactSubspace.sub_mem hu₀_mem (hS_mem y₀), ?_, ?_⟩
  · rw [mem_airyOrthSubspace_iff_constraint_eq_zero]
    change T (u₀ - S y₀) = 0
    rw [map_sub, hTS y₀]
    exact sub_self (T u₀)
  · have hSy₀_norm : ‖S y₀‖ ≤ ‖S‖ * ‖T‖ * ‖u₀ - u‖ := by
      have hy₀_norm : ‖y₀‖ ≤ ‖T‖ * ‖u₀ - u‖ := by
        change ‖T u₀‖ ≤ ‖T‖ * ‖u₀ - u‖
        have hTu₀ : T u₀ = T (u₀ - u) := by rw [map_sub, hTu, sub_zero]
        rw [hTu₀]
        exact T.le_opNorm (u₀ - u)
      calc ‖S y₀‖ ≤ ‖S‖ * ‖y₀‖ := S.le_opNorm y₀
        _ ≤ ‖S‖ * (‖T‖ * ‖u₀ - u‖) := mul_le_mul_of_nonneg_left hy₀_norm (norm_nonneg S)
        _ = ‖S‖ * ‖T‖ * ‖u₀ - u‖ := by ring
    calc ‖v - u‖ = ‖(u₀ - u) - S y₀‖ := by dsimp only [v]; congr 1; abel
      _ ≤ ‖u₀ - u‖ + ‖S y₀‖ := norm_sub_le _ _
      _ ≤ ‖u₀ - u‖ + ‖S‖ * ‖T‖ * ‖u₀ - u‖ := add_le_add_right hSy₀_norm _
      _ = M * ‖u₀ - u‖ := by dsimp only [M]; ring
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hu₀_dist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- The `AiryFormSpace`-closure of `airyCompactSubspace ⊓ airyOrthSubspace h` equals
`airyOrthSubspace h`. -/
theorem closure_airyCompact_inf_airyOrthSubspace {r : ℕ} (h : Fin r → AiryL2) :
    closure ((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
      Set AiryFormSpace) = (airyOrthSubspace h : Set AiryFormSpace) := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx ↦ hx.2) (isClosed_airyOrthSubspace h)
  · intro u hu
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv_c, hv_o, hvu⟩ := exists_airyCompact_inter_orth_approx h hu hε
    refine ⟨v, ⟨hv_c, hv_o⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm]

/-! ### `IsAdmissibleNoise` operations and `airyForm` bounds -/

/-- Multiplying an admissible noise path by a constant `c : ℝ` scales its oscillation constant by
`|c|`. -/
theorem IsAdmissibleNoise.const_mul {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C) (c : ℝ) :
    IsAdmissibleNoise (fun x ↦ c * B x) (|c| * C) :=
  ⟨continuousOn_const.mul hB.continuousOn, mul_nonneg (abs_nonneg c) hB.nonneg,
    fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB.osc_le x hx y hy) (abs_nonneg c)⟩

/-- Adding a constant `c₀ : ℝ` to an admissible noise path preserves its oscillation constant. -/
theorem IsAdmissibleNoise.add_const {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C) (c₀ : ℝ) :
    IsAdmissibleNoise (fun x ↦ B x + c₀) C :=
  ⟨hB.continuousOn.add continuousOn_const, hB.nonneg, fun x hx y hy ↦ by
    simpa only [add_sub_add_right_eq_sub] using hB.osc_le x hx y hy⟩

/-- Admissibility transfers across functions agreeing on `[0, ∞)`. -/
theorem IsAdmissibleNoise.congr_Ici {B₁ B₂ : ℝ → ℝ} {C : ℝ} (h₁ : IsAdmissibleNoise B₁ C)
    (heq : EqOn B₁ B₂ (Ici 0)) : IsAdmissibleNoise B₂ C :=
  ⟨h₁.continuousOn.congr heq.symm, h₁.nonneg, fun x hx y hy ↦ by
    have hx0 : x ∈ Ici (0 : ℝ) := hx
    have hy0 : y ∈ Ici (0 : ℝ) := hx.trans hy.1
    rw [← heq hx0, ← heq hy0]
    exact h₁.osc_le x hx y hy⟩

/-- Linearity of `airyNoiseDeriv` under constant multiplication. -/
theorem airyNoiseDeriv_const_mul (c : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    airyNoiseDeriv (fun y ↦ c * B y) x = c * airyNoiseDeriv B x := by
  rw [airyNoiseDeriv_def, airyNoiseDeriv_def]
  ring

/-- Linearity of `airyNoiseOsc` under constant multiplication. -/
theorem airyNoiseOsc_const_mul (c : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    airyNoiseOsc (fun y ↦ c * B y) x = c * airyNoiseOsc B x := by
  rw [airyNoiseOsc_def, airyNoiseOsc_def, airyNoiseSmooth_def, airyNoiseSmooth_def,
    intervalIntegral.integral_const_mul]
  ring

/-- Invariance of `airyNoiseDeriv` under adding a constant. -/
@[simp]
theorem airyNoiseDeriv_add_const (B : ℝ → ℝ) (c₀ x : ℝ) :
    airyNoiseDeriv (fun y ↦ B y + c₀) x = airyNoiseDeriv B x := by
  rw [airyNoiseDeriv_def, airyNoiseDeriv_def]
  ring

/-- Invariance of `airyNoiseOsc` under adding a constant for `x ≥ 0` when `B` is continuous on
`[0, ∞)`. -/
theorem airyNoiseOsc_add_const {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) (c₀ : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    airyNoiseOsc (fun y ↦ B y + c₀) x = airyNoiseOsc B x := by
  have hint : IntervalIntegrable B volume x (x + 1) :=
    (hB.mono fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact hx.trans ht.1).intervalIntegrable
  rw [airyNoiseOsc_def, airyNoiseOsc_def, airyNoiseSmooth_def, airyNoiseSmooth_def,
    intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `airyForm` is invariant under adding an arbitrary constant `c₀` to the noise path `B`. -/
theorem airyForm_add_const (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (c₀ : ℝ)
    (u v : AiryFormSpace) :
    airyForm (fun x ↦ B x + c₀) (hB.add_const c₀) u v = airyForm B hB u v := by
  rw [airyForm_apply_eq_integral, airyForm_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [airyNoiseDeriv_add_const, airyNoiseOsc_add_const hB.continuousOn c₀ hx.le]

/-- Cauchy--Schwarz bound `∫ |f x| * |g x| ∂airyMeasure ≤ ‖f‖ * ‖g‖` for `f, g : AiryL2`. -/
private lemma integral_abs_mul_abs_airyL2_le (f g : AiryL2) :
    ∫ x, |(f : ℝ → ℝ) x| * |(g : ℝ → ℝ) x| ∂airyMeasure ≤ ‖f‖ * ‖g‖ := by
  have hf_abs : MemLp (fun x ↦ |(f : ℝ → ℝ) x|) 2 airyMeasure := (Lp.memLp f).abs
  have hg_abs : MemLp (fun x ↦ |(g : ℝ → ℝ) x|) 2 airyMeasure := (Lp.memLp g).abs
  let fa : AiryL2 := hf_abs.toLp _
  let ga : AiryL2 := hg_abs.toLp _
  have hinner : ∫ x, |(f : ℝ → ℝ) x| * |(g : ℝ → ℝ) x| ∂airyMeasure = ⟪fa, ga⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hf_abs, MemLp.coeFn_toLp hg_abs] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hnorm_abs (w : AiryL2) (hw_abs : MemLp (fun x ↦ |(w : ℝ → ℝ) x|) 2 airyMeasure) :
      ‖hw_abs.toLp (fun x ↦ |(w : ℝ → ℝ) x|)‖ = ‖w‖ := by
    have hsq : ‖hw_abs.toLp (fun x ↦ |(w : ℝ → ℝ) x|)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hw_abs] with x hx
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hx, abs_mul_abs_self]
    nlinarith [norm_nonneg (hw_abs.toLp (fun x ↦ |(w : ℝ → ℝ) x|)), norm_nonneg w]
  rw [hinner, ← hnorm_abs f hf_abs, ← hnorm_abs g hg_abs]
  exact real_inner_le_norm fa ga

/-- Explicit boundedness estimate `|airyForm B hB u v| ≤ (1 + 6 * C) * ‖u‖ * ‖v‖`. -/
theorem abs_airyForm_apply_le (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    |airyForm B hB u v| ≤ (1 + 6 * C) * ‖u‖ * ‖v‖ := by
  rw [airyForm_apply_eq_integral]
  have hC : 0 ≤ C := hB.nonneg
  have hint_dd : Integrable (fun x ↦ |airyDeriv u x| * |airyDeriv v x|) airyMeasure :=
    (Lp.memLp (airyDeriv u)).abs.integrable_mul (Lp.memLp (airyDeriv v)).abs
  have hint_ww : Integrable (fun x ↦ |airyWeight u x| * |airyWeight v x|) airyMeasure :=
    (Lp.memLp (airyWeight u)).abs.integrable_mul (Lp.memLp (airyWeight v)).abs
  have hint_dw : Integrable (fun x ↦ |airyDeriv u x| * |airyWeight v x|) airyMeasure :=
    (Lp.memLp (airyDeriv u)).abs.integrable_mul (Lp.memLp (airyWeight v)).abs
  have hint_wd : Integrable (fun x ↦ |airyWeight u x| * |airyDeriv v x|) airyMeasure :=
    (Lp.memLp (airyWeight u)).abs.integrable_mul (Lp.memLp (airyDeriv v)).abs
  have hdom : Integrable (fun x ↦
      |airyDeriv u x| * |airyDeriv v x| +
      (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
      (2 * C) * (|airyDeriv u x| * |airyWeight v x|) +
      (2 * C) * (|airyWeight u x| * |airyDeriv v x|)) airyMeasure :=
    ((hint_dd.add (hint_ww.const_mul _)).add (hint_dw.const_mul _)).add (hint_wd.const_mul _)
  have hpt : ∀ᵐ x ∂airyMeasure,
      |airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| ≤
      |airyDeriv u x| * |airyDeriv v x| +
        (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
        (2 * C) * (|airyDeriv u x| * |airyWeight v x|) +
        (2 * C) * (|airyWeight u x| * |airyDeriv v x|) := by
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u, airyWeight_ae_eq v]
      with x (hx : 0 < x) hwu hwv
    have h1x : 0 < 1 + x := by linarith
    have hsq_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h1x
    have hq_sqrt : (1 + x) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (1 + x) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsqrt_le : Real.sqrt (1 + x) ≤ 1 + x := by
      have hsq : Real.sqrt (1 + x) ^ 2 ≤ (1 + x) ^ 2 := by
        rw [Real.sq_sqrt h1x.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + x)]
    have hpot : |x + 2 * airyNoiseDeriv B x| ≤ (1 + 2 * C) * (1 + x) := by
      have hd := abs_airyNoiseDeriv_le hB hx.le
      have hq1 : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := hq_sqrt.trans hsqrt_le
      calc |x + 2 * airyNoiseDeriv B x|
          ≤ |x| + |2 * airyNoiseDeriv B x| := abs_add_le _ _
        _ = x + 2 * |airyNoiseDeriv B x| := by rw [abs_of_pos hx, abs_mul, abs_of_pos two_pos]
        _ ≤ (1 + 2 * C) * (1 + x) := by nlinarith [mul_le_mul_of_nonneg_left hq1 hC]
    have hosc : 2 * |airyNoiseOsc B x| ≤ 2 * C * Real.sqrt (1 + x) := by
      nlinarith [abs_airyNoiseOsc_le hB hx.le, mul_le_mul_of_nonneg_left hq_sqrt hC]
    have hwu_abs : |airyWeight u x| = Real.sqrt (1 + x) * |airyEval u x| := by
      rw [hwu, abs_mul, abs_of_pos hsq_pos]
    have hwv_abs : |airyWeight v x| = Real.sqrt (1 + x) * |airyEval v x| := by
      rw [hwv, abs_mul, abs_of_pos hsq_pos]
    have ht2 : |(x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x| ≤
        (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) := by
      rw [mul_assoc, abs_mul, abs_mul]
      have hww : (1 + x) * (|airyEval u x| * |airyEval v x|) =
          |airyWeight u x| * |airyWeight v x| := by
        rw [hwu_abs, hwv_abs]; nth_rw 1 [← Real.sq_sqrt h1x.le]; ring
      nlinarith [mul_le_mul_of_nonneg_right hpot (mul_nonneg (abs_nonneg (airyEval u x))
        (abs_nonneg (airyEval v x)))]
    have ht3 : |2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x +
          airyEval u x * airyDeriv v x)| ≤
        (2 * C) * (|airyDeriv u x| * |airyWeight v x|) +
        (2 * C) * (|airyWeight u x| * |airyDeriv v x|) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |airyNoiseOsc B x| * |airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x|
          ≤ (2 * C * Real.sqrt (1 + x)) *
              (|airyDeriv u x| * |airyEval v x| + |airyEval u x| * |airyDeriv v x|) :=
            mul_le_mul hosc ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
              (abs_nonneg _) (by positivity)
        _ = (2 * C) * (|airyDeriv u x| * |airyWeight v x|) +
              (2 * C) * (|airyWeight u x| * |airyDeriv v x|) := by rw [hwu_abs, hwv_abs]; ring
    have htri := (abs_sub
      (airyDeriv u x * airyDeriv v x + (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x)
      (2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x))).trans
      (add_le_add (abs_add_le
        (airyDeriv u x * airyDeriv v x)
        ((x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x)) le_rfl)
    rw [abs_mul (airyDeriv u x) (airyDeriv v x)] at htri
    linarith
  have hint_le : |∫ x, (airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) ∂airyMeasure| ≤
      (∫ x, |airyDeriv u x| * |airyDeriv v x| ∂airyMeasure) +
      (1 + 2 * C) * (∫ x, |airyWeight u x| * |airyWeight v x| ∂airyMeasure) +
      (2 * C) * (∫ x, |airyDeriv u x| * |airyWeight v x| ∂airyMeasure) +
      (2 * C) * (∫ x, |airyWeight u x| * |airyDeriv v x| ∂airyMeasure) := by
    calc |∫ x, _ ∂airyMeasure|
        ≤ ∫ x, |airyDeriv u x * airyDeriv v x +
            (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
            2 * airyNoiseOsc B x *
              (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| ∂airyMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (|airyDeriv u x| * |airyDeriv v x| +
            (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
            (2 * C) * (|airyDeriv u x| * |airyWeight v x|) +
            (2 * C) * (|airyWeight u x| * |airyDeriv v x|)) ∂airyMeasure :=
          integral_mono_ae (integrable_airyForm_integrand B hB u v).norm hdom hpt
      _ = _ := by
          have ha1 := integral_add
            ((hint_dd.add (hint_ww.const_mul (1 + 2 * C))).add (hint_dw.const_mul (2 * C)))
            (hint_wd.const_mul (2 * C))
          have ha2 := integral_add
            (hint_dd.add (hint_ww.const_mul (1 + 2 * C))) (hint_dw.const_mul (2 * C))
          have ha3 := integral_add hint_dd (hint_ww.const_mul (1 + 2 * C))
          simp only [Pi.add_apply] at ha1 ha2
          rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul]
  have hcs_dd := integral_abs_mul_abs_airyL2_le (airyDeriv u) (airyDeriv v)
  have hcs_ww := integral_abs_mul_abs_airyL2_le (airyWeight u) (airyWeight v)
  have hcs_dw := integral_abs_mul_abs_airyL2_le (airyDeriv u) (airyWeight v)
  have hcs_wd := integral_abs_mul_abs_airyL2_le (airyWeight u) (airyDeriv v)
  have hdiag : ‖airyDeriv u‖ * ‖airyDeriv v‖ + ‖airyWeight u‖ * ‖airyWeight v‖ ≤ ‖u‖ * ‖v‖ := by
    have hsq : (‖airyDeriv u‖ * ‖airyDeriv v‖ + ‖airyWeight u‖ * ‖airyWeight v‖) ^ 2 ≤
        (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, airyFormSpace_norm_sq_eq u, airyFormSpace_norm_sq_eq v]
      nlinarith [sq_nonneg (‖airyDeriv u‖ * ‖airyWeight v‖ - ‖airyWeight u‖ * ‖airyDeriv v‖)]
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have h1 : ‖airyWeight u‖ * ‖airyWeight v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (norm_airyWeight_le u) (norm_airyWeight_le v) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖airyDeriv u‖ * ‖airyWeight v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (norm_airyDeriv_le u) (norm_airyWeight_le v) (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖airyWeight u‖ * ‖airyDeriv v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (norm_airyWeight_le u) (norm_airyDeriv_le v) (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-! ### The general-`β` Stochastic Airy bilinear form `betaAiryForm` -/

/-- The general-`β` stochastic Airy symmetric bilinear form `H_β(B)` on `AiryFormSpace`,
corresponding formally to `-d²/dx² + x + 2 β^{-1/2} B'(x)`. -/
def betaAiryForm (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  airyForm (fun x ↦ (Real.sqrt β)⁻¹ * B x) (hB.const_mul (Real.sqrt β)⁻¹)

/-- Definitional expansion of `ProbabilityTheory.betaAiryForm`. -/
theorem betaAiryForm_def (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    betaAiryForm β B hB =
      airyForm (fun x ↦ (Real.sqrt β)⁻¹ * B x) (hB.const_mul (Real.sqrt β)⁻¹) := by rfl

/-- Symmetry of `betaAiryForm β B hB`. -/
theorem betaAiryForm_symm (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    betaAiryForm β B hB u v = betaAiryForm β B hB v u :=
  airyForm_symm _ _ u v

/-- `betaAiryForm β B hB` depends only on `B` on `[0, ∞)` and is independent of `C`. -/
theorem betaAiryForm_congr_Ici (β : ℝ) {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (heq : EqOn B₁ B₂ (Ici 0)) (u v : AiryFormSpace) :
    betaAiryForm β B₁ h₁ u v = betaAiryForm β B₂ h₂ u v :=
  airyForm_congr_on (h₁.const_mul _) (h₂.const_mul _)
    (fun _ hx ↦ congrArg ((Real.sqrt β)⁻¹ * ·) (heq hx)) u v

/-- `betaAiryForm β B hB` is independent of the admissibility constant `C`. -/
theorem betaAiryForm_congr_C (β : ℝ) (B : ℝ → ℝ) {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B C₁) (h₂ : IsAdmissibleNoise B C₂) (u v : AiryFormSpace) :
    betaAiryForm β B h₁ u v = betaAiryForm β B h₂ u v :=
  airyForm_congr_C _ (h₁.const_mul _) (h₂.const_mul _) u v

/-- `betaAiryForm β B hB` is invariant under adding a constant `c₀` to `B`. -/
theorem betaAiryForm_add_const (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (c₀ : ℝ) (u v : AiryFormSpace) :
    betaAiryForm β (fun x ↦ B x + c₀) (hB.add_const c₀) u v = betaAiryForm β B hB u v := by
  rw [betaAiryForm_def, betaAiryForm_def]
  have heq : ∀ y ≥ (0 : ℝ),
      (Real.sqrt β)⁻¹ * (B y + c₀) = (Real.sqrt β)⁻¹ * B y + (Real.sqrt β)⁻¹ * c₀ :=
    fun _ _ ↦ mul_add _ _ _
  rw [airyForm_congr_on ((hB.add_const c₀).const_mul _)
      ((hB.const_mul (Real.sqrt β)⁻¹).add_const ((Real.sqrt β)⁻¹ * c₀)) heq u v]
  exact airyForm_add_const _ (hB.const_mul _) _ u v

/-- Integral representation of `betaAiryForm β B hB u v` via the moving-average decomposition
`B = B̃ + B̄` (`airyNoiseDeriv` and `airyNoiseOsc`). -/
theorem betaAiryForm_apply_eq_integral (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    betaAiryForm β B hB u v =
      ∫ x, (airyDeriv u x * airyDeriv v x +
        (x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) ∂airyMeasure := by
  rw [betaAiryForm_def, airyForm_apply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [airyNoiseDeriv_const_mul, airyNoiseOsc_const_mul]
  ring

/-- Integrability of the `betaAiryForm` integrand on `airyMeasure`. -/
theorem integrable_betaAiryForm_integrand (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    Integrable (fun x ↦ airyDeriv u x * airyDeriv v x +
      (x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
      2 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x *
        (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) airyMeasure := by
  refine (integrable_airyForm_integrand (fun x ↦ (Real.sqrt β)⁻¹ * B x)
    (hB.const_mul (Real.sqrt β)⁻¹) u v).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [airyNoiseDeriv_const_mul, airyNoiseOsc_const_mul]
  ring

/-- Explicit boundedness estimate
`|betaAiryForm β B hB u v| ≤ (1 + 6 * (Real.sqrt β)⁻¹ * C) * ‖u‖ * ‖v‖` for `0 < β`. -/
theorem abs_betaAiryForm_apply_le {β : ℝ} (hβ : 0 < β) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    |betaAiryForm β B hB u v| ≤ (1 + 6 * (Real.sqrt β)⁻¹ * C) * ‖u‖ * ‖v‖ := by
  rw [betaAiryForm_def]
  have hpos : 0 < (Real.sqrt β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hβ)
  have hbd := abs_airyForm_apply_le (fun x ↦ (Real.sqrt β)⁻¹ * B x)
    (hB.const_mul (Real.sqrt β)⁻¹) u v
  exact hbd.trans_eq (by rw [abs_of_pos hpos]; ring)

/-- Compactly supported integration-by-parts formula for `betaAiryForm β B hB u v` when `airyEval u`
and `airyEval v` vanish on `[L, ∞)` (`0 ≤ L`). -/
theorem betaAiryForm_compactSupport_eq (β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {L : ℝ} (hL : 0 ≤ L) (u v : AiryFormSpace)
    (hu : ∀ x ≥ L, airyEval u x = 0) (hv : ∀ x ≥ L, airyEval v x = 0) :
    betaAiryForm β B hB u v = ∫ x in Ioc (0 : ℝ) L,
      (airyDeriv u x * airyDeriv v x + x * airyEval u x * airyEval v x -
        2 * (Real.sqrt β)⁻¹ * B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) := by
  rw [betaAiryForm_def, airyForm_compactSupport_eq _ (hB.const_mul _) hL u v hu hv
    (airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero u hL hu)
    (airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero v hL hv)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  ring

/-! ### Explicit Gårding and `δ`-weighted Gårding inequalities -/

/-- **Explicit Gårding inequality** for `betaAiryForm β B hB` (`0 < β`):
`(1 / 2) * ‖u‖ ^ 2 ≤ betaAiryForm β B hB u u + (1 + 4 C² / β + 64 C⁴ / β²) ‖J u‖ ^ 2`. -/
theorem betaAiryForm_garding {β : ℝ} (hβ : 0 < β) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      betaAiryForm β B hB u u +
        (1 + 4 * C ^ 2 / β + 64 * C ^ 4 / β ^ 2) * ‖airyFormInclusion u‖ ^ 2 := by
  rw [betaAiryForm_def]
  have hg := airyForm_garding (fun x ↦ (Real.sqrt β)⁻¹ * B x) (hB.const_mul (Real.sqrt β)⁻¹) u
  rw [airyGardingShift_def] at hg
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hshift_eq : 1 + 4 * (|(Real.sqrt β)⁻¹| * C) ^ 2 + 64 * (|(Real.sqrt β)⁻¹| * C) ^ 4 =
      1 + 4 * C ^ 2 / β + 64 * C ^ 4 / β ^ 2 := by
    simp only [abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow]
    rw [show Real.sqrt β ^ 4 = (Real.sqrt β ^ 2) ^ 2 by ring, hsq]
    field_simp [hβ.ne']
  rwa [hshift_eq] at hg

/-- Integrability of `x ↦ x * (airyEval u x) ^ 2` on `airyMeasure` for `u ∈ AiryFormSpace`. -/
theorem integrable_mul_airyEval_sq (u : AiryFormSpace) :
    Integrable (fun x : ℝ ↦ x * (airyEval u x) ^ 2) airyMeasure := by
  have hw : Integrable (fun x : ℝ ↦ (1 + x) * (airyEval u x) ^ 2) airyMeasure := by
    refine (Lp.memLp (airyWeight u)).integrable_sq.congr ?_
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u] with x (hx : 0 < x) hwx
    rw [hwx, mul_pow, Real.sq_sqrt (by linarith)]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x * (airyEval u x) ^ 2) airyMeasure :=
    aestronglyMeasurable_airyMeasure_of_continuousOn
      ((continuous_id.continuousOn.mul ((continuousOn_airyEval u).pow 2)).mono
        Ioi_subset_Ici_self)
  refine hw.mono' hmeas ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le (sq_nonneg _))]
  nlinarith [sq_nonneg (airyEval u x)]

/-- Decomposition of `betaAiryForm β B hB u u` into a `δ`-weighted Airy energy integral plus
`(1 - δ) ∫_0^∞ x u(x)² dx`. -/
theorem betaAiryForm_eq_delta_integral_add (β δ : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    betaAiryForm β B hB u u =
      (∫ x, ((airyDeriv u x) ^ 2 +
        (δ * x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * (airyEval u x) ^ 2 -
        4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x) ∂airyMeasure) +
      (1 - δ) * ∫ x, x * (airyEval u x) ^ 2 ∂airyMeasure := by
  have hint_full := integrable_betaAiryForm_integrand β B hB u u
  have hint_x := integrable_mul_airyEval_sq u
  have hint_delta : Integrable (fun x ↦ (airyDeriv u x) ^ 2 +
      (δ * x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * (airyEval u x) ^ 2 -
      4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x) airyMeasure := by
    refine (hint_full.sub (hint_x.const_mul (1 - δ))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  rw [betaAiryForm_apply_eq_integral, ← integral_const_mul,
    ← integral_add hint_delta (hint_x.const_mul (1 - δ))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- **`δ`-weighted Gårding estimate**: for `0 < β` and `0 < δ`, the `δ`-weighted Airy quadratic
integral is bounded below by `-(δ + 4 C² / (β δ) + 64 C⁴ / (β² δ)) ‖J u‖²`. -/
theorem betaAiryForm_garding_delta {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    -(δ + 4 * C ^ 2 / (β * δ) + 64 * C ^ 4 / (β ^ 2 * δ)) * ‖airyFormInclusion u‖ ^ 2 ≤
      ∫ x, ((airyDeriv u x) ^ 2 +
        (δ * x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * (airyEval u x) ^ 2 -
        4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x) ∂airyMeasure := by
  have hj_sq : ‖airyFormInclusion u‖ ^ 2 = ∫ x, (airyEval u x) ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [airyFormInclusion_ae_eq u] with x hj
    rw [RCLike.inner_apply, conj_trivial, hj, sq]
  have hint_j : Integrable (fun x ↦ (airyEval u x) ^ 2) airyMeasure := by
    refine (Lp.memLp (airyFormInclusion u)).integrable_sq.congr ?_
    filter_upwards [airyFormInclusion_ae_eq u] with x hj
    rw [hj]
  have hint_rhs : Integrable (fun x ↦ (airyDeriv u x) ^ 2 +
      (δ * x + 2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x) * (airyEval u x) ^ 2 -
      4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x) airyMeasure := by
    refine ((integrable_betaAiryForm_integrand β B hB u u).sub
      ((integrable_mul_airyEval_sq u).const_mul (1 - δ))).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  rw [hj_sq, ← integral_const_mul]
  refine integral_mono_ae (hint_j.const_mul _) hint_rhs ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have h1x : 0 < 1 + x := by linarith
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsβ2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hsδ2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsq1x : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1x.le
  have hq : (1 + x) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (1 + x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hq2 : ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (1 + x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
    norm_num
  -- 1. Moving-average derivative bound via `((√δ / 2) √(1 + x) - 2 C / (√β √δ))² ≥ 0`.
  have hd_est : 2 * (Real.sqrt β)⁻¹ * |airyNoiseDeriv B x| ≤
      (δ / 4) * (1 + x) + 4 * C ^ 2 / (β * δ) := by
    have hd_bd : |airyNoiseDeriv B x| ≤ C * Real.sqrt (1 + x) :=
      (abs_airyNoiseDeriv_le hB hx.le).trans (mul_le_mul_of_nonneg_left hq hB.nonneg)
    have hsq0 := sq_nonneg ((Real.sqrt δ / 2) * Real.sqrt (1 + x) -
      2 * C / (Real.sqrt β * Real.sqrt δ))
    have ht1 : ((Real.sqrt δ / 2) * Real.sqrt (1 + x)) ^ 2 = (δ / 4) * (1 + x) := by
      rw [mul_pow, div_pow, hsδ2, hsq1x]; ring
    have ht2 : (2 * C / (Real.sqrt β * Real.sqrt δ)) ^ 2 = 4 * C ^ 2 / (β * δ) := by
      rw [div_pow, mul_pow, mul_pow, hsβ2, hsδ2]; ring
    have ht3 : 2 * ((Real.sqrt δ / 2) * Real.sqrt (1 + x)) *
        (2 * C / (Real.sqrt β * Real.sqrt δ)) =
        2 * (Real.sqrt β)⁻¹ * (C * Real.sqrt (1 + x)) := by
      field_simp [hsβ.ne', hsδ.ne']
    have hmul : 2 * (Real.sqrt β)⁻¹ * |airyNoiseDeriv B x| ≤
        2 * (Real.sqrt β)⁻¹ * (C * Real.sqrt (1 + x)) :=
      mul_le_mul_of_nonneg_left hd_bd (by positivity)
    nlinarith
  -- 2. Oscillation cross-term bound via Cauchy--Schwarz / Young twice.
  have ho_est : 4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| ≤
      (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 +
        ((δ / 4) * (1 + x) + 64 * C ^ 4 / (β ^ 2 * δ)) * (airyEval u x) ^ 2 := by
    have ho_sq : airyNoiseOsc B x ^ 2 ≤ C ^ 2 * Real.sqrt (1 + x) := by
      have ho_bd := abs_airyNoiseOsc_le hB hx.le
      rw [← sq_abs]
      calc |airyNoiseOsc B x| ^ 2 ≤ (C * (1 + x) ^ ((1 : ℝ) / 4)) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (airyNoiseOsc B x)]) ho_bd
        _ = C ^ 2 * ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 := mul_pow _ _ _
        _ = C ^ 2 * Real.sqrt (1 + x) := by rw [hq2]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hcs1 : 4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| ≤
        (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 +
          (8 / β) * airyNoiseOsc B x ^ 2 * (airyEval u x) ^ 2 := by
      have h0 := sq_nonneg ((1 / Real.sqrt 2) * |airyDeriv u x| -
        2 * Real.sqrt 2 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyEval u x|)
      have h1 : (1 / Real.sqrt 2 * |airyDeriv u x|) ^ 2 = (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 := by
        rw [mul_pow, one_div, inv_pow, hs2, sq_abs]; ring
      have h2 : (2 * Real.sqrt 2 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyEval u x|) ^ 2 =
          (8 / β) * airyNoiseOsc B x ^ 2 * (airyEval u x) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hs2, inv_pow, hsβ2, sq_abs, sq_abs]; ring
      have h3 : 2 * (1 / Real.sqrt 2 * |airyDeriv u x|) *
          (2 * Real.sqrt 2 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyEval u x|) =
          4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
        field_simp [hs2pos.ne', hsβ.ne']; ring
      nlinarith
    have hcs2 : (8 * C ^ 2 / β) * Real.sqrt (1 + x) ≤
        (δ / 4) * (1 + x) + 64 * C ^ 4 / (β ^ 2 * δ) := by
      have h4 := sq_nonneg ((Real.sqrt δ / 2) * Real.sqrt (1 + x) -
        8 * C ^ 2 / (β * Real.sqrt δ))
      have ht1 : ((Real.sqrt δ / 2) * Real.sqrt (1 + x)) ^ 2 = (δ / 4) * (1 + x) := by
        rw [mul_pow, div_pow, hsδ2, hsq1x]; ring
      have ht2 : (8 * C ^ 2 / (β * Real.sqrt δ)) ^ 2 = 64 * C ^ 4 / (β ^ 2 * δ) := by
        rw [div_pow, mul_pow (8 : ℝ), mul_pow β, hsδ2]; ring
      have ht3 : 2 * ((Real.sqrt δ / 2) * Real.sqrt (1 + x)) *
          (8 * C ^ 2 / (β * Real.sqrt δ)) = (8 * C ^ 2 / β) * Real.sqrt (1 + x) := by
        field_simp [hβ.ne', hsδ.ne']
      nlinarith
    have h8 : (8 / β) * airyNoiseOsc B x ^ 2 ≤ (8 * C ^ 2 / β) * Real.sqrt (1 + x) := by
      calc (8 / β) * airyNoiseOsc B x ^ 2
          ≤ (8 / β) * (C ^ 2 * Real.sqrt (1 + x)) :=
            mul_le_mul_of_nonneg_left ho_sq (by positivity)
        _ = (8 * C ^ 2 / β) * Real.sqrt (1 + x) := by ring
    nlinarith [sq_nonneg (airyEval u x)]
  have habs_d : -(2 * (Real.sqrt β)⁻¹ * |airyNoiseDeriv B x|) * (airyEval u x) ^ 2 ≤
      2 * (Real.sqrt β)⁻¹ * airyNoiseDeriv B x * (airyEval u x) ^ 2 := by
    have hle : -|airyNoiseDeriv B x| ≤ airyNoiseDeriv B x := neg_abs_le _
    have hc_nn : 0 ≤ 2 * (Real.sqrt β)⁻¹ := by positivity
    nlinarith [sq_nonneg (airyEval u x), mul_le_mul_of_nonneg_left hle hc_nn]
  have habs_o : -(4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x|) ≤
      -(4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x) := by
    have hle : 4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x ≤
        4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
      have hc_nn : 0 ≤ 4 * (Real.sqrt β)⁻¹ := by positivity
      calc 4 * (Real.sqrt β)⁻¹ * airyNoiseOsc B x * airyDeriv u x * airyEval u x
          = (4 * (Real.sqrt β)⁻¹) * (airyNoiseOsc B x * airyDeriv u x * airyEval u x) := by ring
        _ ≤ (4 * (Real.sqrt β)⁻¹) * |airyNoiseOsc B x * airyDeriv u x * airyEval u x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hc_nn
        _ = 4 * (Real.sqrt β)⁻¹ * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
            rw [abs_mul, abs_mul]; ring
    linarith
  have hdx_nn : 0 ≤ (δ / 2) * x * (airyEval u x) ^ 2 := by positivity
  nlinarith [sq_nonneg (airyDeriv u x), sq_nonneg (airyEval u x)]

/-- Lower bound on `betaAiryForm β B hB u u` retaining `(1 - δ) ∫_0^∞ x u(x)² dx` (`0 < β`,
`0 < δ`). -/
theorem le_betaAiryForm_of_garding_delta {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    (1 - δ) * (∫ x, x * (airyEval u x) ^ 2 ∂airyMeasure) -
        (δ + 4 * C ^ 2 / (β * δ) + 64 * C ^ 4 / (β ^ 2 * δ)) * ‖airyFormInclusion u‖ ^ 2 ≤
      betaAiryForm β B hB u u := by
  rw [betaAiryForm_eq_delta_integral_add β δ B hB u]
  linarith [betaAiryForm_garding_delta hβ hδ B hB u]

end ProbabilityTheory
