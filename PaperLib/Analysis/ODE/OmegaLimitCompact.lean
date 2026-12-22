/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuasiFejer
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Precompact ω-Limit Set Geometry in General Topological and Metric Spaces

Extends the ω-limit set geometry of `ODE.omegaLimitSet` (from `PaperLib.Analysis.ODE.QuasiFejer`)
from bounded trajectories in proper metric spaces to trajectories with compact tail closure
`IsCompact (closure (γ '' Ici t₀))` in arbitrary topological, normal, and pseudometric spaces,
including infinite-dimensional Banach and Hilbert spaces such as `L²(Ω)` and `ℓ²(ℕ)`.

## Main declarations

* `ODE.eventually_mem_of_isOpen_of_isCompact_closure`: any open neighborhood of
  `ODE.omegaLimitSet γ` eventually contains `γ t` as `t → ∞` whenever `closure (γ '' Ici t₀)` is
  compact.
* `ODE.nonempty_omegaLimitSet_of_isCompact_closure`: nonemptiness of `ODE.omegaLimitSet γ`.
* `ODE.isCompact_omegaLimitSet_of_isCompact_closure`: compactness of `ODE.omegaLimitSet γ`.
* `ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure`: convergence of
  `Metric.infDist (γ t) (ODE.omegaLimitSet γ)` to `0` as `t → ∞`.
* `ODE.isConnected_omegaLimitSet_of_isCompact_closure`: connectedness of `ODE.omegaLimitSet γ` for a
  continuous curve on `[t₀, ∞)` in a normal space (in particular, any metric space).
* Witnesses: `ODE.omegaLimitSet_lpTwo_compact_witness`, `ODE.omegaLimitSet_id_eq_empty`,
  `ODE.omegaLimitSet_lpTwo_bounded_eq_empty`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace ODE

section PrecompactOmegaLimit

/-- If the tail closure `closure (γ '' Ici t₀)` is compact in a topological space, then every open
set containing `ODE.omegaLimitSet γ` eventually contains `γ t` as `t → ∞`. -/
theorem eventually_mem_of_isOpen_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Ici t₀)))
    {U : Set X} (hU : IsOpen U) (hsub : omegaLimitSet γ ⊆ U) :
    ∀ᶠ t in atTop, γ t ∈ U := by
  by_contra hnot
  rw [eventually_atTop] at hnot
  push Not at hnot
  let C : {T : ℝ // t₀ ≤ T} → Set X := fun T ↦ closure (γ '' Ici T.val) ∩ Uᶜ
  have hC_closed : ∀ T, IsClosed (C T) := fun _ ↦ isClosed_closure.inter hU.isClosed_compl
  have hC_sub : ∀ T, C T ⊆ closure (γ '' Ici t₀) := fun T ↦
    inter_subset_left.trans (closure_mono (image_mono (Ici_subset_Ici.mpr T.property)))
  have hC_comp : ∀ T, IsCompact (C T) := fun T ↦
    hcomp.of_isClosed_subset (hC_closed T) (hC_sub T)
  have hC_ne : ∀ T, (C T).Nonempty := fun T ↦ by
    obtain ⟨t, ht, hγt⟩ := hnot T.val
    exact ⟨γ t, subset_closure ⟨t, ht, rfl⟩, hγt⟩
  have hC_dir : Directed (· ⊇ ·) C := fun T₁ T₂ ↦ by
    refine ⟨⟨max T₁.val T₂.val, le_max_of_le_left T₁.property⟩,
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left _ _)))),
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right _ _))))⟩
  have : Nonempty {T : ℝ // t₀ ≤ T} := ⟨⟨t₀, le_rfl⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hC_dir hC_ne hC_comp hC_closed
  have hx_notU : x ∉ U := (mem_iInter.mp hx ⟨t₀, le_rfl⟩).2
  have hxΩ : x ∈ omegaLimitSet γ := by
    rw [omegaLimitSet_eq_iInter_closure, mem_iInter]
    intro t
    have hmem := (mem_iInter.mp hx ⟨max t t₀, le_max_right _ _⟩).1
    exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left t t₀))) hmem
  exact hx_notU (hsub hxΩ)

/-- If the tail closure `closure (γ '' Ici t₀)` is compact in a topological space, then
`ODE.omegaLimitSet γ` is nonempty. -/
theorem nonempty_omegaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Ici t₀))) :
    (omegaLimitSet γ).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hev := eventually_mem_of_isOpen_of_isCompact_closure hcomp isOpen_empty
    (hempty ▸ Subset.rfl)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  exact hT T le_rfl

/-- If the tail closure `closure (γ '' Ici t₀)` is compact in a topological space, then
`ODE.omegaLimitSet γ` is compact. -/
theorem isCompact_omegaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Ici t₀))) :
    IsCompact (omegaLimitSet γ) :=
  hcomp.of_isClosed_subset (isClosed_omegaLimitSet γ)
    ((omegaLimitSet_eq_iInter_closure γ).symm ▸ iInter_subset _ t₀)

/-- If the tail closure `closure (γ '' Ici t₀)` is compact in a pseudometric space (in particular,
any metric or normed space without properness), then `Metric.infDist (γ t) (ODE.omegaLimitSet γ)`
tends to `0` as `t → ∞`. -/
theorem tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Ici t₀))) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (omegaLimitSet γ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hopen : IsOpen {x : X | Metric.infDist x (omegaLimitSet γ) < ε} :=
    isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hsub : omegaLimitSet γ ⊆ {x : X | Metric.infDist x (omegaLimitSet γ) < ε} := fun x hx ↦ by
    simpa [Metric.infDist_zero_of_mem hx] using hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_mem_of_isOpen_of_isCompact_closure hcomp hopen hsub)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT t ht

/-- If `γ` is continuous on `[t₀, ∞)` and `closure (γ '' Ici t₀)` is compact in a normal
topological space (in particular, any metric or normed space without properness), then
`ODE.omegaLimitSet γ` is connected. -/
theorem isConnected_omegaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {γ : ℝ → X} {t₀ : ℝ} (hcont : ContinuousOn γ (Ici t₀))
    (hcomp : IsCompact (closure (γ '' Ici t₀))) :
    IsConnected (omegaLimitSet γ) := by
  refine ⟨nonempty_omegaLimitSet_of_isCompact_closure hcomp,
    fun U V hU hV hsub ⟨x, hxΩ, hxU⟩ ⟨y, hyΩ, hyV⟩ ↦ ?_⟩
  by_contra hdisj
  have hnot : ∀ z ∈ omegaLimitSet γ, z ∈ U → z ∉ V := fun z hzΩ hzU hzV ↦
    hdisj ⟨z, hzΩ, hzU, hzV⟩
  have hA_cl : IsClosed (omegaLimitSet γ ∩ U) :=
    (Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, hnot z h.1 h.2⟩,
      fun h ↦ ⟨h.1, (hsub h.1).resolve_right h.2⟩⟩ : omegaLimitSet γ ∩ U = omegaLimitSet γ \ V) ▸
      (isClosed_omegaLimitSet γ).sdiff hV
  have hB_cl : IsClosed (omegaLimitSet γ ∩ V) :=
    (Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, fun hzU ↦ hnot z h.1 hzU h.2⟩,
      fun h ↦ ⟨h.1, (hsub h.1).resolve_left h.2⟩⟩ : omegaLimitSet γ ∩ V = omegaLimitSet γ \ U) ▸
      (isClosed_omegaLimitSet γ).sdiff hU
  obtain ⟨U', V', hU'_open, hV'_open, hAU', hBV', hUV'_disj⟩ := normal_separation hA_cl hB_cl
    (Set.disjoint_left.mpr fun z h1 h2 ↦ hnot z h1.1 h1.2 h2.2)
  have hΩ_sub' : omegaLimitSet γ ⊆ U' ∪ V' := fun z hzΩ ↦
    (hsub hzΩ).elim (fun hzU ↦ Or.inl (hAU' ⟨hzΩ, hzU⟩)) (fun hzV ↦ Or.inr (hBV' ⟨hzΩ, hzV⟩))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (eventually_mem_of_isOpen_of_isCompact_closure hcomp (hU'_open.union hV'_open) hΩ_sub')
  set T : ℝ := max t₀ T₁
  have hhit : ∀ w ∈ omegaLimitSet γ, ∀ W, IsOpen W → w ∈ W → (γ '' Ici T ∩ W).Nonempty :=
    fun w hw W hW hwW ↦ by
      obtain ⟨z, hzW, hzT⟩ := mem_closure_iff_nhds.mp
        (mem_iInter.mp ((omegaLimitSet_eq_iInter_closure γ) ▸ hw) T) W (hW.mem_nhds hwW)
      exact ⟨z, hzT, hzW⟩
  obtain ⟨z, _, hzU', hzV'⟩ :=
    (isPreconnected_Ici.image γ (hcont.mono (Ici_subset_Ici.mpr (le_max_left t₀ T₁))))
      U' V' hU'_open hV'_open
      (by rintro _ ⟨t, ht, rfl⟩; exact hT₁ t ((le_max_right t₀ T₁).trans ht))
      (hhit x hxΩ U' hU'_open (hAU' ⟨hxΩ, hxU⟩))
      (hhit y hyΩ V' hV'_open (hBV' ⟨hyΩ, hyV⟩))
  exact Set.disjoint_left.mp hUV'_disj hzU' hzV'

end PrecompactOmegaLimit

/-! ### Non-Vacuity and Infinite-Dimensional Sharpness Witnesses -/

section Witnesses

/-- Positive infinite-dimensional witness in the Hilbert space `ℓ²(ℕ)` (which is not proper):
the precompact continuous curve `γ t = cos t • e₀` has compact tail closure, hence nonempty,
compact, connected ω-limit set attracting `γ t` in distance and containing both `e₀` and `-e₀`. -/
theorem omegaLimitSet_lpTwo_compact_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ Real.cos t • e₀
    IsCompact (closure (γ '' Ici 0)) ∧
      (omegaLimitSet γ).Nonempty ∧
      IsCompact (omegaLimitSet γ) ∧
      IsConnected (omegaLimitSet γ) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (omegaLimitSet γ)) atTop (𝓝 0) ∧
      e₀ ∈ omegaLimitSet γ ∧ (-e₀) ∈ omegaLimitSet γ := by
  intro e₀ γ
  let K : Set (lp (fun _ : ℕ ↦ ℝ) 2) := (fun r : ℝ ↦ r • e₀) '' Icc (-1) 1
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hγ_sub : γ '' Ici 0 ⊆ K := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨Real.cos t, ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩, rfl⟩
  have hcomp : IsCompact (closure (γ '' Ici 0)) :=
    hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hγ_sub hK_comp.isClosed)
  have hcont : ContinuousOn γ (Ici 0) :=
    (Real.continuous_cos.smul continuous_const).continuousOn
  have h_e₀ : e₀ ∈ omegaLimitSet γ := by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi),
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity), ?_⟩
    have hconst : (γ ∘ fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) = fun _ ↦ e₀ := by
      ext k
      simp [γ, Real.cos_nat_mul_two_pi]
    rw [hconst]
    exact tendsto_const_nhds
  have h_neg_e₀ : -e₀ ∈ omegaLimitSet γ := by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun k : ℕ ↦ Real.pi + (k : ℝ) * (2 * Real.pi),
      tendsto_atTop_add_const_left atTop Real.pi
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)), ?_⟩
    have hconst : (γ ∘ fun k : ℕ ↦ Real.pi + (k : ℝ) * (2 * Real.pi)) = fun _ ↦ -e₀ := by
      ext k
      simp [γ, Real.cos_add_nat_mul_two_pi]
    rw [hconst]
    exact tendsto_const_nhds
  exact ⟨hcomp, nonempty_omegaLimitSet_of_isCompact_closure hcomp,
    isCompact_omegaLimitSet_of_isCompact_closure hcomp,
    isConnected_omegaLimitSet_of_isCompact_closure hcont hcomp,
    tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp, h_e₀, h_neg_e₀⟩

/-- Negative witness on `ℝ`: the unbounded curve `t ↦ t` has empty ω-limit set. -/
theorem omegaLimitSet_id_eq_empty : omegaLimitSet (fun t : ℝ ↦ t) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_omegaLimitSet_iff_exists_seq] at hx
  obtain ⟨t, ht, hlim⟩ := hx
  have hgt : ∀ᶠ k in atTop, x + 1 < t k := ht.eventually (eventually_gt_atTop (x + 1))
  have hlt : ∀ᶠ k in atTop, t k < x + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k, hk1, hk2⟩ := (hgt.and hlt).exists
  linarith

/-- Infinite-dimensional sharpness witness in `ℓ²(ℕ)`: the bounded trajectory
`γ t = e_{⌊max t 0⌋}` has norm identically `1` (hence bounded image), yet `ODE.omegaLimitSet γ = ∅`.
This confirms that boundedness does not imply nonemptiness of the ω-limit set without
`ProperSpace`, so precompactness `IsCompact (closure (γ '' Ici t₀))` is essential. -/
theorem omegaLimitSet_lpTwo_bounded_eq_empty :
    let γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ lp.single 2 ⌊max t 0⌋₊ (1 : ℝ)
    Bornology.IsBounded (γ '' Ici 0) ∧ omegaLimitSet γ = ∅ := by
  intro γ
  refine ⟨?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    simp [γ, Metric.mem_closedBall, dist_zero_right, lp.norm_single]
  · ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_omegaLimitSet_iff_exists_seq] at hx
    obtain ⟨t, ht, hlim⟩ := hx
    have hcoeff : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
      have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
        simpa [Memℓp] using lp.memℓp x |>.summable (by norm_num)
      have hsq : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
        simpa only [Real.rpow_two] using
          (Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero :
            Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0))
      have hrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖x n‖ ^ (2 : ℕ))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
      exact hrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcoeff (1 / 2) (by norm_num)
    have hfloor_ge : ∀ᶠ k in atTop, N ≤ ⌊max (t k) 0⌋₊ := by
      filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ))] with k hk
      exact Nat.le_floor (hk.trans (le_max_left _ _))
    have hdist_lt : ∀ᶠ k in atTop, dist (γ (t k)) x < 1 / 2 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num))
    obtain ⟨k, hkN, hkdist⟩ := (hfloor_ge.and hdist_lt).exists
    set n : ℕ := ⌊max (t k) 0⌋₊
    have hxn : ‖x n‖ < 1 / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hkN
    have hcoord : ‖(γ (t k) - x) n‖ ≤ ‖γ (t k) - x‖ := lp.norm_apply_le_norm (by norm_num) _ n
    have hdiff : (γ (t k) - x) n = 1 - x n := by
      simp [γ, n, lp.single_apply]
    rw [hdiff, Real.norm_eq_abs] at hcoord
    rw [dist_eq_norm] at hkdist
    have habs : 1 - ‖x n‖ ≤ |1 - x n| := by
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (1 : ℝ) (x n), abs_of_pos (zero_lt_one : (0 : ℝ) < 1)]
    linarith

end Witnesses

end ODE
