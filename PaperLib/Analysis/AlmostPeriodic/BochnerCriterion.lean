/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import Mathlib.Analysis.Normed.Group.Bounded

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Bochner, Haraux, and Ruess–Summers Compactness Criteria for Almost Periodic Functions

This module develops the compactness and relative compactness characterizations of Bohr almost
periodic functions `ℝ →ᵇ X`, asymptotically almost periodic functions `ℝ≥0 →ᵇ X`, and periodic or
eventually periodic functions taking values in a complete metric space `X`.

## Main declarations

* **Lipschitz comparison compactness**: `isCompact_closure_range_of_dist_le`,
  `isCompact_range_of_dist_le`, `isCompact_closure_image_of_dist_le`,
  `isCompact_image_of_dist_le`.
* **Bochner's criterion and metric distance closure**: `bochner_almostPeriodic_iff`,
  `IsAlmostPeriodic.dist_real`.
* **Haraux's relative-density and periodicity criteria**: `haraux_almostPeriodic_iff`,
  `haraux_periodic_iff`.
* **Half-line and restriction Bochner criteria**: `bochner_almostPeriodic_tfae`,
  `bochner_almostPeriodic_iff_nonneg`, `bochner_almostPeriodic_iff_restrictNonneg`.
* **Ruess–Summers' criterion**: `ruessSummers_asymptoticallyAlmostPeriodic_iff`.
* **Relatively dense half-line and restriction criteria**: `haraux_almostPeriodic_tfae`,
  `haraux_asymptoticallyAlmostPeriodic_iff`.
* **Periodic and eventually periodic orbit compactness**: `bochner_periodic_tfae`,
  `bochner_eventuallyPeriodic_iff`.
* **Examples**: `isCompact_closure_range_shift_cos`,
  `isCompact_closure_range_shiftNonneg_cos_add_inv`, `isCompact_range_shift_cos`,
  `isCompact_range_shiftNonneg_eventuallyPeriodic`.

## References

* Philippe Cieutat, *On Bochner's Almost-periodicity criterion*, arXiv:2301.00263 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### 1. Lipschitz Comparison Compactness -/

section LipschitzCompactness

private lemma isCompact_closure_of_totallyBounded {G : Type*}
    [PseudoMetricSpace G] [CompleteSpace G] {s : Set G} (hs : TotallyBounded s) :
    IsCompact (closure s) :=
  hs.closure.isCompact_of_isClosed isClosed_closure

private lemma exists_finite_subset_ball_cover {G : Type*} [PseudoMetricSpace G]
    {s : Set G} (hs : TotallyBounded s) (ε : ℝ) (hε : 0 < ε) :
    ∃ F ⊆ s, F.Finite ∧ s ⊆ ⋃ y ∈ F, Metric.ball y ε := by
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.1 hs (ε / 2) (half_pos hε)
  let T' : Set G := {z ∈ T | (s ∩ Metric.ball z (ε / 2)).Nonempty}
  have hT'_fin : T'.Finite := hT_fin.subset (fun _ hz ↦ hz.1)
  choose pick hpick using fun z : T' ↦ z.property.2
  have hT'_coe : Finite T' := hT'_fin.to_subtype
  refine ⟨Set.range pick, fun _ ⟨z, hz⟩ ↦ hz ▸ (hpick z).1, Set.finite_range _, fun x hx ↦ ?_⟩
  obtain ⟨z, hzT, hxz⟩ := Set.mem_iUnion₂.1 (hT_cov hx)
  let z' : T' := ⟨z, hzT, ⟨x, hx, hxz⟩⟩
  refine Set.mem_iUnion₂.2 ⟨pick z', Set.mem_range_self z', Metric.mem_ball.2 ?_⟩
  have hzy : dist z (pick z') < ε / 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.1 (hpick z').2
  exact (dist_triangle x z (pick z')).trans_lt
    (by simpa [add_halves] using add_lt_add (Metric.mem_ball.1 hxz) hzy)

/-- If `u : E → G₁` and `v : E → G₂` satisfy `dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂)` for
all `x₁, x₂ : E`, `G₁` is complete, and `closure (Set.range v)` is compact, then
`closure (Set.range u)` is compact. -/
theorem isCompact_closure_range_of_dist_le {E G₁ G₂ : Type*}
    [PseudoMetricSpace G₁] [CompleteSpace G₁] [PseudoMetricSpace G₂]
    {u : E → G₁} {v : E → G₂} (M : ℝ)
    (hdist : ∀ x₁ x₂ : E, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (closure (Set.range v))) :
    IsCompact (closure (Set.range u)) := by
  refine isCompact_closure_of_totallyBounded (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_)
  rcases le_or_gt M 0 with hM | hMpos
  · rcases isEmpty_or_nonempty E with hE | hE
    · refine ⟨∅, Set.finite_empty, ?_⟩
      simp [Set.range_eq_empty]
    · obtain ⟨x₀⟩ := hE
      refine ⟨{u x₀}, Set.finite_singleton _, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [Set.mem_iUnion₂]
      refine ⟨u x₀, Set.mem_singleton _, Metric.mem_ball.2 ?_⟩
      have hle : dist (u x) (u x₀) ≤ 0 :=
        (hdist x x₀).trans (mul_nonpos_of_nonpos_of_nonneg hM dist_nonneg)
      exact (le_antisymm hle dist_nonneg).trans_lt hε
  · have hv_tb : TotallyBounded (Set.range v) := hv.totallyBounded.subset subset_closure
    obtain ⟨centers, hsub, hfin, hcov⟩ :=
      exists_finite_subset_ball_cover hv_tb (ε / M) (div_pos hε hMpos)
    choose pick hpick_eq using fun y : centers ↦ hsub y.property
    have hfin_coe : Finite centers := hfin.to_subtype
    refine ⟨Set.range (fun y : centers ↦ u (pick y)), Set.finite_range _, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hy_ball⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_range_self x))
    rw [Set.mem_iUnion₂]
    refine ⟨u (pick ⟨y, hy⟩), Set.mem_range_self _, Metric.mem_ball.2 ?_⟩
    have hvy : dist (v x) (v (pick ⟨y, hy⟩)) < ε / M := by
      rw [hpick_eq ⟨y, hy⟩]
      exact Metric.mem_ball.1 hy_ball
    calc
      dist (u x) (u (pick ⟨y, hy⟩))
          ≤ M * dist (v x) (v (pick ⟨y, hy⟩)) := hdist x (pick ⟨y, hy⟩)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hvy hMpos
      _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- If `u : E → G₁` and `v : E → G₂` satisfy `dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂)` for
all `x₁, x₂ : E` and `Set.range v` is compact, then `Set.range u` is compact. -/
theorem isCompact_range_of_dist_le {E G₁ G₂ : Type*}
    [PseudoMetricSpace G₁] [PseudoMetricSpace G₂]
    {u : E → G₁} {v : E → G₂} (M : ℝ)
    (hdist : ∀ x₁ x₂ : E, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (Set.range v)) :
    IsCompact (Set.range u) := by
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  choose x hx using fun n : ℕ ↦ hy n
  obtain ⟨z, ⟨x₀, hx₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    hv.isSeqCompact (fun n : ℕ ↦ Set.mem_range_self (x n))
  rw [← hx₀] at hφ_lim
  refine ⟨u x₀, Set.mem_range_self x₀, φ, hφ_mono, ?_⟩
  have hy_eq : y ∘ φ = fun n ↦ u (x (φ n)) := funext fun n ↦ (hx (φ n)).symm
  rw [hy_eq, tendsto_iff_dist_tendsto_zero]
  have hdist_lim : Filter.Tendsto (fun n ↦ dist (v (x (φ n))) (v x₀)) Filter.atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hφ_lim
  have hmul_lim : Filter.Tendsto (fun n ↦ M * dist (v (x (φ n))) (v x₀)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hdist_lim.const_mul M
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hdist (x (φ n)) x₀) hmul_lim

/-- Image variant of `isCompact_closure_range_of_dist_le` on a subset `s : Set E`. -/
theorem isCompact_closure_image_of_dist_le {E G₁ G₂ : Type*}
    [PseudoMetricSpace G₁] [CompleteSpace G₁] [PseudoMetricSpace G₂]
    {u : E → G₁} {v : E → G₂} (s : Set E) (M : ℝ)
    (hdist : ∀ x₁ ∈ s, ∀ x₂ ∈ s, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (closure (v '' s))) :
    IsCompact (closure (u '' s)) := by
  rw [Set.image_eq_range] at hv ⊢
  exact isCompact_closure_range_of_dist_le M
    (fun x₁ x₂ ↦ hdist x₁.val x₁.property x₂.val x₂.property) hv

/-- Image variant of `isCompact_range_of_dist_le` on a subset `s : Set E`. -/
theorem isCompact_image_of_dist_le {E G₁ G₂ : Type*}
    [PseudoMetricSpace G₁] [PseudoMetricSpace G₂]
    {u : E → G₁} {v : E → G₂} (s : Set E) (M : ℝ)
    (hdist : ∀ x₁ ∈ s, ∀ x₂ ∈ s, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (v '' s)) :
    IsCompact (u '' s) := by
  rw [Set.image_eq_range] at hv ⊢
  exact isCompact_range_of_dist_le M (fun x₁ x₂ ↦ hdist x₁.val x₁.property x₂.val x₂.property) hv

end LipschitzCompactness

/-! ### 2. Bochner's Criterion and Pointwise Metric Distance -/

section BochnerCriterion

private lemma dist_domRestrict_le {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    (f g : α →ᵇ β) (s : Set α) :
    dist (f.domRestrict s) (g.domRestrict s) ≤ dist f g :=
  (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦
    BoundedContinuousFunction.dist_coe_le_dist (x : α)

private lemma dist_pairDist_le {X : Type*} [PseudoMetricSpace X]
    (f₁ g₁ f₂ g₂ : ℝ →ᵇ X) (t₁ t₂ : ℝ) :
    dist (dist (f₁ t₁) (g₁ t₁)) (dist (f₂ t₂) (g₂ t₂)) ≤
      dist (f₁ t₁) (f₂ t₂) + dist (g₁ t₁) (g₂ t₂) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := dist_triangle4_right (f₁ t₁) (g₁ t₁) (f₂ t₂) (g₂ t₂)
  have h2 := dist_triangle4_right (f₂ t₂) (g₂ t₂) (f₁ t₁) (g₁ t₁)
  rw [dist_comm (f₂ t₂) (f₁ t₁), dist_comm (g₂ t₂) (g₁ t₁)] at h2
  exact ⟨by linarith, by linarith⟩

/-- **Bochner's criterion**: a bounded continuous function `u : ℝ →ᵇ X` taking values in a complete
metric space `X` is Bohr almost periodic if and only if its translation orbit
`Set.range (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)` has compact closure in `ℝ →ᵇ X`. -/
theorem bochner_almostPeriodic_iff {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)) := by
  constructor
  · intro hu
    refine isCompact_closure_of_totallyBounded (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_)
    set η : ℝ := ε / 4
    have hη : 0 < η := by positivity
    obtain ⟨ℓ, hℓ, hrel⟩ := isRelativelyDense_iff.1 ((isAlmostPeriodic_iff.1 hu).2 η hη)
    have hK : IsCompact (closure (Set.range (u : ℝ → X))) :=
      isCompact_closure_of_totallyBounded hu.totallyBounded_range
    let I : Set ℝ := Set.Icc 0 ℓ
    have hI_comp : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
    let restr : ℝ → I →ᵇ X := fun τ ↦ (BoundedContinuousFunction.shift τ u).domRestrict I
    have hA_comp : IsCompact (closure (Set.range restr)) := by
      refine BoundedContinuousFunction.arzela_ascoli (closure (Set.range (u : ℝ → X))) hK
        (Set.range restr) ?_ ?_
      · intro f s hf
        obtain ⟨τ, hτ⟩ := hf
        rw [← hτ]
        exact subset_closure ⟨(s : ℝ) + τ, rfl⟩
      · refine fun s₀ ↦ Metric.equicontinuousAt_iff.2 fun ε' hε' ↦ ?_
        obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hu.uniformContinuous ε' hε'
        refine ⟨δ, hδ, fun s hs ⟨_, τ, rfl⟩ ↦ huc ?_⟩
        simp only [ContinuousMap.coe_mk, ContinuousMap.restrict_apply, ContinuousMap.id_apply]
        rw [Real.dist_eq, add_sub_add_right_eq_sub, ← Real.dist_eq, dist_comm, ← Subtype.dist_eq]
        exact hs
    obtain ⟨F, hFA, hF_fin, hF_cov⟩ := exists_finite_subset_ball_cover
      (hA_comp.totallyBounded.subset subset_closure) η hη
    choose τ_of hτ_of using fun f : F ↦ hFA f.property
    have hF_type : Finite F := hF_fin.to_subtype
    refine ⟨Set.range (fun f : F ↦ BoundedContinuousFunction.shift (τ_of f) u),
      Set.finite_range _, ?_⟩
    rintro _ ⟨τ, rfl⟩
    obtain ⟨f, hf_mem, hf_ball⟩ := Set.mem_iUnion₂.1 (hF_cov (Set.mem_range_self τ))
    rw [Set.mem_iUnion₂]
    refine ⟨BoundedContinuousFunction.shift (τ_of ⟨f, hf_mem⟩) u, Set.mem_range_self _,
      Metric.mem_ball.2 (lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2
        fun t ↦ ?_) (by dsimp only [η]; linarith : 3 * η < ε))⟩
    obtain ⟨p, hp_mem, hp_ge, hp_le⟩ := hrel (-t)
    rw [mem_almostPeriods_iff] at hp_mem
    let s : I := ⟨t + p, ⟨by linarith, by linarith⟩⟩
    have h1 : dist (u (t + τ)) (u (t + p + τ)) ≤ η := by
      rw [dist_comm, add_right_comm t p τ]
      exact hp_mem (t + τ)
    have h2 : dist (u (t + p + τ)) (u (t + p + τ_of ⟨f, hf_mem⟩)) < η := by
      have hcoe : dist (restr τ s) (restr (τ_of ⟨f, hf_mem⟩) s) ≤
          dist (restr τ) (restr (τ_of ⟨f, hf_mem⟩)) :=
        BoundedContinuousFunction.dist_coe_le_dist s
      have hball : dist (restr τ) (restr (τ_of ⟨f, hf_mem⟩)) < η := by
        rw [hτ_of ⟨f, hf_mem⟩]
        exact Metric.mem_ball.1 hf_ball
      simpa [restr, s] using hcoe.trans_lt hball
    have h3 : dist (u (t + p + τ_of ⟨f, hf_mem⟩)) (u (t + τ_of ⟨f, hf_mem⟩)) ≤ η := by
      rw [add_right_comm t p (τ_of ⟨f, hf_mem⟩)]
      exact hp_mem (t + τ_of ⟨f, hf_mem⟩)
    calc
      dist (BoundedContinuousFunction.shift τ u t)
          (BoundedContinuousFunction.shift (τ_of ⟨f, hf_mem⟩) u t)
          = dist (u (t + τ)) (u (t + τ_of ⟨f, hf_mem⟩)) := rfl
      _ ≤ dist (u (t + τ)) (u (t + p + τ)) +
            (dist (u (t + p + τ)) (u (t + p + τ_of ⟨f, hf_mem⟩)) +
              dist (u (t + p + τ_of ⟨f, hf_mem⟩)) (u (t + τ_of ⟨f, hf_mem⟩))) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ η + (η + η) := add_le_add h1 (add_le_add h2.le h3)
      _ = 3 * η := by ring
  · intro hcomp
    refine isAlmostPeriodic_iff.2 ⟨u.continuous, fun ε hε ↦ isRelativelyDense_iff.2 ?_⟩
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := exists_finite_subset_ball_cover
      (hcomp.totallyBounded.subset subset_closure) ε hε
    have hF_ne : F.Nonempty := by
      obtain ⟨g, hg, _⟩ := Set.mem_iUnion₂.1 (hF_cov (Set.mem_range_self 0))
      exact ⟨g, hg⟩
    choose τ_of hτ_of using fun g : F ↦ hF_sub g.property
    have hF_fintype : Fintype F := hF_fin.fintype
    have hF_coe_ne : Nonempty F := hF_ne.to_subtype
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun g : F ↦ |τ_of g|)
    have hM_nonneg : 0 ≤ M :=
      (abs_nonneg (τ_of (Classical.arbitrary F))).trans
        (Finset.le_sup' (fun g : F ↦ |τ_of g|) (Finset.mem_univ _))
    refine ⟨2 * M + 1, by linarith, fun α ↦ ?_⟩
    let τ : ℝ := α + M + 1 / 2
    obtain ⟨g, hg_mem, hg_ball⟩ := Set.mem_iUnion₂.1 (hF_cov (Set.mem_range_self τ))
    let g_sub : F := ⟨g, hg_mem⟩
    have hτ_eq : BoundedContinuousFunction.shift (τ_of g_sub) u = g := hτ_of g_sub
    have hdist_lt : dist (BoundedContinuousFunction.shift (τ - τ_of g_sub) u) u < ε := by
      rw [← BoundedContinuousFunction.dist_shift τ (τ_of g_sub) u, hτ_eq]
      exact Metric.mem_ball.1 hg_ball
    have hmem_ap : τ - τ_of g_sub ∈ almostPeriods (u : ℝ → X) ε :=
      (mem_almostPeriods_coe_iff u hε.le (τ - τ_of g_sub)).2 hdist_lt.le
    have habs_le : |τ_of g_sub| ≤ M :=
      Finset.le_sup' (fun x : F ↦ |τ_of x|) (Finset.mem_univ g_sub)
    obtain ⟨h_neg_M, h_pos_M⟩ := abs_le.1 habs_le
    refine ⟨τ - τ_of g_sub, hmem_ap, ?_, ?_⟩ <;> · dsimp only [τ]; linarith

/-- If `u, v : ℝ → X` are Bohr almost periodic functions taking values in a complete metric space
`X`, then `t ↦ dist (u t) (v t)` is Bohr almost periodic. -/
theorem IsAlmostPeriodic.dist_real {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u v : ℝ → X} (hu : IsAlmostPeriodic u) (hv : IsAlmostPeriodic v) :
    IsAlmostPeriodic (fun t : ℝ ↦ dist (u t) (v t)) := by
  let ub : ℝ →ᵇ X := hu.toBoundedContinuousFunction
  let vb : ℝ →ᵇ X := hv.toBoundedContinuousFunction
  let pairDist : (ℝ →ᵇ X) × (ℝ →ᵇ X) → ℝ →ᵇ ℝ := fun p ↦
    { toFun := fun t ↦ dist (p.1 t) (p.2 t)
      continuous_toFun := p.1.continuous.dist p.2.continuous
      map_bounded' := by
        obtain ⟨C₁, hC₁⟩ := p.1.bounded
        obtain ⟨C₂, hC₂⟩ := p.2.bounded
        exact ⟨C₁ + C₂, fun t₁ t₂ ↦
          le_trans (dist_pairDist_le p.1 p.2 p.1 p.2 t₁ t₂) (by
            simpa using add_le_add (hC₁ t₁ t₂) (hC₂ t₁ t₂))⟩ }
  have hpair_cont : Continuous pairDist := by
    rw [Metric.continuous_iff]
    intro p₀ ε hε
    refine ⟨ε / 3, by positivity, fun p hp ↦ lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_)
      (by linarith : 2 * (ε / 3) < ε)⟩
    have hp1 : dist (p.1 t) (p₀.1 t) ≤ ε / 3 :=
      (BoundedContinuousFunction.dist_coe_le_dist t).trans
        ((le_max_left _ _).trans (Metric.mem_ball.1 hp).le)
    have hp2 : dist (p.2 t) (p₀.2 t) ≤ ε / 3 :=
      (BoundedContinuousFunction.dist_coe_le_dist t).trans
        ((le_max_right _ _).trans (Metric.mem_ball.1 hp).le)
    exact (dist_pairDist_le p.1 p.2 p₀.1 p₀.2 t t).trans (by linarith)
  have hKu := (bochner_almostPeriodic_iff ub).1 hu
  have hKv := (bochner_almostPeriodic_iff vb).1 hv
  have himg_comp := (hKu.prod hKv).image hpair_cont
  refine (bochner_almostPeriodic_iff (pairDist (ub, vb))).2 (IsCompact.of_isClosed_subset
    himg_comp isClosed_closure (closure_minimal ?_ himg_comp.isClosed))
  rintro _ ⟨τ, rfl⟩
  refine ⟨(BoundedContinuousFunction.shift τ ub, BoundedContinuousFunction.shift τ vb),
    ⟨subset_closure (Set.mem_range_self τ), subset_closure (Set.mem_range_self τ)⟩, ?_⟩
  ext t
  rfl

end BochnerCriterion

/-! ### 3. Haraux's Criterion and Periodic Compactness Criterion -/

section HarauxCriterion

private lemma uniformEquicontinuousOn_Iic_of_isCompact_closure {X : Type*}
    [MetricSpace X] [CompleteSpace X]
    {S : Set (ℝ≥0 →ᵇ X)} (hS : IsCompact (closure S)) (L : ℝ≥0) :
    ∀ ε > 0, ∃ δ > 0, ∀ g ∈ S, ∀ s₁ s₂ : ℝ≥0,
      s₁ ≤ L → s₂ ≤ L → dist s₁ s₂ < δ → dist (g s₁) (g s₂) < ε := by
  let I : Set ℝ≥0 := Set.Icc 0 L
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have hB_comp : IsCompact (closure ((fun g : ℝ≥0 →ᵇ X ↦ g.domRestrict I) '' S)) :=
    isCompact_closure_image_of_dist_le (u := fun g : ℝ≥0 →ᵇ X ↦ g.domRestrict I) (v := id) S 1
      (fun g₁ _ g₂ _ ↦ by simpa using dist_domRestrict_le g₁ g₂ I) (by simpa using hS)
  intro ε hε
  obtain ⟨F, hFB, hF_fin, hF_cov⟩ := exists_finite_subset_ball_cover
    (hB_comp.totallyBounded.subset subset_closure) (ε / 3) (by positivity)
  have hF_fintype : Fintype F := hF_fin.fintype
  choose δ_fn hδ_pos hδ_uc using fun f : F ↦ Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.val.continuous) (ε / 3) (by positivity)
  let fin_δ : Finset ℝ := insert 1 (Finset.univ.image δ_fn)
  let δ : ℝ := fin_δ.min' (Finset.insert_nonempty _ _)
  have hδ_gt : 0 < δ := by
    refine (Finset.lt_min'_iff fin_δ _).2 fun r hr ↦ ?_
    rcases Finset.mem_insert.1 hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hr_img
      exact hδ_pos f
  refine ⟨δ, hδ_gt, fun g hg s₁ s₂ hs₁ hs₂ hs_dist ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_ball⟩ := Set.mem_iUnion₂.1 (hF_cov ⟨g, hg, rfl⟩)
  let f_sub : F := ⟨f, hf_mem⟩
  let x₁ : I := ⟨s₁, bot_le, hs₁⟩
  let x₂ : I := ⟨s₂, bot_le, hs₂⟩
  have hx_dist : dist x₁ x₂ < δ_fn f_sub := hs_dist.trans_le (Finset.min'_le fin_δ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h1 : dist (g s₁) (f_sub.val x₁) < ε / 3 :=
    (BoundedContinuousFunction.dist_coe_le_dist x₁).trans_lt (Metric.mem_ball.1 hf_ball)
  have h2 : dist (f_sub.val x₁) (f_sub.val x₂) < ε / 3 := hδ_uc f_sub hx_dist
  have h3 : dist (f_sub.val x₂) (g s₂) < ε / 3 := by
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x₂).trans_lt (Metric.mem_ball.1 hf_ball)
  calc
    dist (g s₁) (g s₂)
        ≤ dist (g s₁) (f_sub.val x₁) + (dist (f_sub.val x₁) (f_sub.val x₂) +
            dist (f_sub.val x₂) (g s₂)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

private lemma uniformContinuous_of_isCompact_closure_restrictNonneg_image
    {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) {D : Set ℝ}
    (hD : IsRelativelyDense D)
    (hcomp : IsCompact (closure ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)
      '' D))) :
    UniformContinuous (u : ℝ → X) := by
  obtain ⟨ℓ, hℓ, hrel⟩ := isRelativelyDense_iff.1 hD
  let L : ℝ≥0 := ⟨2 * ℓ, by positivity⟩
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := uniformEquicontinuousOn_Iic_of_isCompact_closure hcomp L ε hε
  have h_le : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → dist t₁ t₂ < min ℓ δ → dist (u t₁) (u t₂) < ε := by
    intro t₁ t₂ ht12 ht
    obtain ⟨τ, hτD, hτ_ge, hτ_le⟩ := hrel (t₁ - ℓ)
    have habs : |t₁ - t₂| < min ℓ δ := Real.dist_eq t₁ t₂ ▸ ht
    have hlt_ℓ : t₂ - t₁ < ℓ := by linarith [(abs_lt.1 habs).1, min_le_left ℓ δ]
    have hlt_δ : t₂ - t₁ < δ := by linarith [(abs_lt.1 habs).1, min_le_right ℓ δ]
    let s₁ : ℝ≥0 := NNReal.mk (t₁ - τ) (by linarith)
    let s₂ : ℝ≥0 := NNReal.mk (t₂ - τ) (by linarith)
    have hs₁_le : s₁ ≤ L := NNReal.coe_le_coe.1 (by change t₁ - τ ≤ 2 * ℓ; linarith)
    have hs₂_le : s₂ ≤ L := NNReal.coe_le_coe.1 (by change t₂ - τ ≤ 2 * ℓ; linarith)
    have hs_dist : dist s₁ s₂ < δ := by
      rw [NNReal.dist_eq]
      change |(t₁ - τ) - (t₂ - τ)| < δ
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hu1 : u t₁ = (BoundedContinuousFunction.shift τ u).restrictNonneg s₁ := by simp [s₁]
    have hu2 : u t₂ = (BoundedContinuousFunction.shift τ u).restrictNonneg s₂ := by simp [s₂]
    rw [hu1, hu2]
    exact huc _ ⟨τ, hτD, rfl⟩ s₁ s₂ hs₁_le hs₂_le hs_dist
  refine ⟨min ℓ δ, lt_min hℓ hδ, fun t₁ t₂ ht ↦ ?_⟩
  rcases le_total t₁ t₂ with h | h
  · exact h_le t₁ t₂ h ht
  · rw [dist_comm]
    exact h_le t₂ t₁ h (dist_comm t₁ t₂ ▸ ht)

private lemma totallyBounded_restrictNonneg_range_of_relDense {X : Type*}
    [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) {D : Set ℝ} (hD : IsRelativelyDense D)
    (hcomp : IsCompact (closure ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)
      '' D))) :
    TotallyBounded
      (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) := by
  have hu_uc := uniformContinuous_of_isCompact_closure_restrictNonneg_image u hD hcomp
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨ℓ, hℓ, hrel⟩ := isRelativelyDense_iff.1 hD
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hu_uc (ε / 3) (by positivity)
  obtain ⟨S_σ, hS_σ_sub, hS_σ_fin, hS_σ_cov⟩ := exists_finite_subset_ball_cover
    (isCompact_Icc (a := (0 : ℝ)) (b := ℓ)).totallyBounded δ hδ
  obtain ⟨S_D, hS_D_sub, hS_D_fin, hS_D_cov⟩ := exists_finite_subset_ball_cover
    (hcomp.totallyBounded.subset subset_closure) (ε / 3) (by positivity)
  choose τ_of hτ_of_mem hτ_of_eq using fun g : S_D ↦ hS_D_sub g.property
  have hfin_SD : Finite S_D := hS_D_fin.to_subtype
  have hfin_Sσ : Finite S_σ := hS_σ_fin.to_subtype
  refine ⟨Set.range (fun p : S_D × S_σ ↦
      (BoundedContinuousFunction.shift (τ_of p.1 + p.2.val) u).restrictNonneg),
    Set.finite_range _, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨τ, hτD, hτ_ge, hτ_le⟩ := hrel (t - ℓ)
  obtain ⟨σ₀, hσ₀_mem, hσ₀_ball⟩ := Set.mem_iUnion₂.1
    (hS_σ_cov (⟨by linarith, by linarith⟩ : t - τ ∈ Set.Icc (0 : ℝ) ℓ))
  obtain ⟨g₀, hg₀_mem, hg₀_ball⟩ := Set.mem_iUnion₂.1 (hS_D_cov ⟨τ, hτD, rfl⟩)
  let p : S_D × S_σ := (⟨g₀, hg₀_mem⟩, ⟨σ₀, hσ₀_mem⟩)
  let σ₀_nn : ℝ≥0 := ⟨σ₀, (hS_σ_sub hσ₀_mem).1⟩
  rw [Set.mem_iUnion₂]
  refine ⟨(BoundedContinuousFunction.shift (τ_of p.1 + p.2.val) u).restrictNonneg,
    Set.mem_range_self p, Metric.mem_ball.2 (lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_)
      (by linarith : 2 * (ε / 3) < ε))⟩
  have hdist_uc : dist (u ((x : ℝ) + t)) (u ((x : ℝ) + (τ + σ₀))) < ε / 3 := by
    refine huc ?_
    have hsub : ((x : ℝ) + t) - ((x : ℝ) + (τ + σ₀)) = (t - τ) - σ₀ := by ring
    rw [Real.dist_eq, hsub, ← Real.dist_eq]
    exact Metric.mem_ball.1 hσ₀_ball
  have hdist_D : dist (u ((x : ℝ) + (τ + σ₀))) (u ((x : ℝ) + (τ_of p.1 + σ₀))) ≤ ε / 3 := by
    have harg1 : (x : ℝ) + (τ + σ₀) = ((x + σ₀_nn : ℝ≥0) : ℝ) + τ := by
      change (x : ℝ) + (τ + σ₀) = ((x : ℝ) + σ₀) + τ
      ring
    have harg2 : (x : ℝ) + (τ_of p.1 + σ₀) = ((x + σ₀_nn : ℝ≥0) : ℝ) + τ_of p.1 := by
      change (x : ℝ) + (τ_of p.1 + σ₀) = ((x : ℝ) + σ₀) + τ_of p.1
      ring
    rw [harg1, harg2]
    refine (BoundedContinuousFunction.dist_coe_le_dist
      (f := (BoundedContinuousFunction.shift τ u).restrictNonneg)
      (g := (BoundedContinuousFunction.shift (τ_of p.1) u).restrictNonneg)
      (x + σ₀_nn)).trans ?_
    have hτ_eq : (BoundedContinuousFunction.shift (τ_of p.1) u).restrictNonneg = g₀ :=
      hτ_of_eq p.1
    rw [hτ_eq]
    exact (Metric.mem_ball.1 hg₀_ball).le
  calc
    dist ((BoundedContinuousFunction.shift t u).restrictNonneg x)
        ((BoundedContinuousFunction.shift (τ_of p.1 + p.2.val) u).restrictNonneg x)
        = dist (u ((x : ℝ) + t)) (u ((x : ℝ) + (τ_of p.1 + σ₀))) := rfl
    _ ≤ dist (u ((x : ℝ) + t)) (u ((x : ℝ) + (τ + σ₀))) +
          dist (u ((x : ℝ) + (τ + σ₀))) (u ((x : ℝ) + (τ_of p.1 + σ₀))) :=
        dist_triangle _ _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hdist_uc.le hdist_D
    _ = 2 * (ε / 3) := by ring

/-- **Haraux's periodic compactness criterion**: a bounded continuous function `u : ℝ →ᵇ X` taking
values in a complete metric space `X` admits a positive period `ω > 0` if and only if its full
translation orbit `Set.range (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)` is compact in
`ℝ →ᵇ X`. -/
theorem haraux_periodic_iff {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    (∃ ω > 0, Function.Periodic u ω) ↔
      IsCompact (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) := by
  refine ⟨fun ⟨ω, hω, hper⟩ ↦ BoundedContinuousFunction.isCompact_range_shift_of_periodic hω hper,
    fun hK ↦ ?_⟩
  let K : Set (ℝ →ᵇ X) := Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u
  have hu_ap : IsAlmostPeriodic u :=
    (bochner_almostPeriodic_iff u).2 (by simpa [K, hK.isClosed.closure_eq] using hK)
  have hΦ_cont : Continuous (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) :=
    BoundedContinuousFunction.continuous_shift_of_uniformContinuous hu_ap.uniformContinuous
  by_contra hno
  push Not at hno
  have hΦ_inj : Function.Injective (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) := by
    intro τ₁ τ₂ hτ
    rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
    · exfalso
      refine hno (τ₂ - τ₁) (sub_pos.2 hlt) fun t ↦ ?_
      have hval := DFunLike.congr_fun hτ (t - τ₁)
      have harg2 : (t - τ₁) + τ₂ = t + (τ₂ - τ₁) := by ring
      simpa [sub_add_cancel, harg2] using hval.symm
    · rfl
    · exfalso
      refine hno (τ₁ - τ₂) (sub_pos.2 hgt) fun t ↦ ?_
      have hval := DFunLike.congr_fun hτ (t - τ₂)
      have harg1 : (t - τ₂) + τ₁ = t + (τ₁ - τ₂) := by ring
      simpa [harg1, sub_add_cancel] using hval
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hK_complete : CompleteSpace K := hK.isClosed.completeSpace_coe
  have hK_baire : BaireSpace K := inferInstance
  let Φ_K : ℝ → K := fun τ ↦ ⟨BoundedContinuousFunction.shift τ u, Set.mem_range_self τ⟩
  have hΦ_K_inj : Function.Injective Φ_K := fun τ₁ τ₂ h ↦ hΦ_inj (congrArg Subtype.val h)
  let F : ℕ → Set K := fun n ↦ Φ_K '' Set.Icc (-(n : ℝ)) (n : ℝ)
  have hF_closed : ∀ n : ℕ, IsClosed (F n) :=
    fun n ↦ (isCompact_Icc.image (hΦ_cont.subtype_mk _)).isClosed
  have hF_union : (⋃ n : ℕ, F n) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun y ↦ ?_
    obtain ⟨τ, hτ⟩ := y.property
    obtain ⟨n, hn⟩ := exists_nat_ge |τ|
    exact Set.mem_iUnion.2 ⟨n, τ, abs_le.1 hn, Subtype.ext hτ⟩
  have h_not_nd : ¬ ∀ n : ℕ, IsNowhereDense (F n) := by
    intro hnd
    have hemp := interior_iUnion_eq_empty_of_isClosed_nat hF_closed hnd
    rw [hF_union, interior_univ] at hemp
    have hne : (Set.univ : Set K).Nonempty := ⟨Φ_K 0, trivial⟩
    exact hne.ne_empty hemp
  push Not at h_not_nd
  obtain ⟨N, hN_not_nd⟩ := h_not_nd
  have hN_int_ne : (interior (F N)).Nonempty := by
    rw [IsNowhereDense, (hF_closed N).closure_eq] at hN_not_nd
    exact Set.ne_empty_iff_nonempty.1 hN_not_nd
  obtain ⟨y₀, hy₀_int⟩ := hN_int_ne
  obtain ⟨τ₀, hτ₀_mem, rfl⟩ := interior_subset hy₀_int
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (Φ_K τ₀) hy₀_int
  obtain ⟨h, hh_ge, hh_ap⟩ := hu_ap.exists_mem_almostPeriods_ge (half_pos hδ) (2 * (N : ℝ) + 1)
  have hshift_lt : dist (BoundedContinuousFunction.shift (τ₀ + h) u)
      (BoundedContinuousFunction.shift τ₀ u) < δ := by
    rw [BoundedContinuousFunction.dist_shift, add_sub_cancel_left]
    exact ((mem_almostPeriods_coe_iff u (half_pos hδ).le h).1 hh_ap).trans_lt (half_lt_self hδ)
  have hball_mem : Φ_K (τ₀ + h) ∈ Metric.ball (Φ_K τ₀) δ := Metric.mem_ball.2 hshift_lt
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := interior_subset (hball hball_mem)
  rw [hΦ_K_inj hτ₁_eq] at hτ₁_mem
  linarith [hτ₀_mem.1, hτ₁_mem.2]

end HarauxCriterion

/-! ### 4. Half-Line and Restriction Bochner Criteria -/

section HalfLineBochner

private lemma range_eq_image_Ici_union_neg_Ici {α : Type*} (f : ℝ → α) :
    Set.range f = f '' Set.Ici 0 ∪ (fun τ : ℝ ↦ f (-τ)) '' Set.Ici 0 := by
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨τ, rfl⟩
    rcases le_total 0 τ with hτ | hτ
    · exact Or.inl ⟨τ, hτ, rfl⟩
    · exact Or.inr ⟨-τ, neg_nonneg.2 hτ, by simp⟩
  · rintro (⟨τ, _, rfl⟩ | ⟨τ, _, rfl⟩)
    · exact ⟨τ, rfl⟩
    · exact ⟨-τ, rfl⟩

private lemma image_Ici_zero_eq_range_coe {α : Type*} (f : ℝ → α) :
    f '' Set.Ici 0 = Set.range (fun τ : ℝ≥0 ↦ f (τ : ℝ)) := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨⟨τ, hτ⟩, h⟩, fun ⟨τ, h⟩ ↦ ⟨τ, τ.val_nonneg, h⟩⟩

/-- **Half-line and restriction Bochner criteria**: for `u : ℝ →ᵇ X` taking values in a complete
metric space `X`, Bohr almost periodicity is equivalent to relative compactness of the forward
translation orbit `{BoundedContinuousFunction.shift τ u | τ ≥ 0}` in `ℝ →ᵇ X`, and also to
relative compactness of `{ (BoundedContinuousFunction.shift τ u).restrictNonneg | τ ∈ ℝ }` in
`ℝ≥0 →ᵇ X`. -/
theorem bochner_almostPeriodic_tfae {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    List.TFAE [
      IsAlmostPeriodic u,
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0)),
      IsCompact (closure
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg))
    ] := by
  tfae_have 1 → 2 := fun hu ↦
    IsCompact.of_isClosed_subset ((bochner_almostPeriodic_iff u).1 hu) isClosed_closure
      (closure_mono (Set.image_subset_range _ _))
  tfae_have 2 → 3 := fun h2 ↦ by
    have hpos : IsCompact (closure
        ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) '' Set.Ici 0)) :=
      isCompact_closure_image_of_dist_le (Set.Ici 0) 1 (fun τ₁ _ τ₂ _ ↦ by
        simpa using BoundedContinuousFunction.lipschitzWith_restrictNonneg.dist_le_mul
          (BoundedContinuousFunction.shift τ₁ u) (BoundedContinuousFunction.shift τ₂ u)) h2
    have hneg : IsCompact (closure
        ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift (-τ) u).restrictNonneg) '' Set.Ici 0)) :=
      isCompact_closure_image_of_dist_le (Set.Ici 0) 1 (fun τ₁ _ τ₂ _ ↦ by
        have h1 := BoundedContinuousFunction.lipschitzWith_restrictNonneg.dist_le_mul
          (BoundedContinuousFunction.shift (-τ₁) u) (BoundedContinuousFunction.shift (-τ₂) u)
        rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.dist_shift_neg] at h1
        simpa using h1) h2
    rw [range_eq_image_Ici_union_neg_Ici
      (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg), closure_union]
    exact hpos.union hneg
  tfae_have 3 → 2 := fun h3 ↦ by
    let H : Set (ℝ≥0 →ᵇ X) :=
      closure (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)
    have hH_comp : CompactSpace H := isCompact_iff_compactSpace.1 h3
    have hK_u : IsCompact (closure (Set.range (u : ℝ → X))) := by
      refine isCompact_closure_range_of_dist_le 1 (fun t₁ t₂ ↦ ?_) h3
      have h1 : dist (u t₁) (u t₂) =
          dist ((BoundedContinuousFunction.shift t₁ u).restrictNonneg 0)
            ((BoundedContinuousFunction.shift t₂ u).restrictNonneg 0) := by simp
      rw [h1, one_mul]
      exact BoundedContinuousFunction.dist_coe_le_dist 0
    let φ : ℝ≥0 → H →ᵇ X := fun τ ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun h : H ↦ h.val τ, (BoundedContinuousFunction.lipschitz_eval_const τ).continuous.comp
          continuous_subtypeVal⟩
    have hφ_comp : IsCompact (closure (Set.range φ)) := by
      refine BoundedContinuousFunction.arzela_ascoli (closure (Set.range (u : ℝ → X))) hK_u
        (Set.range φ) ?_ ?_
      · intro f h hf
        obtain ⟨τ, hτ⟩ := hf
        rw [← hτ, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨g, ⟨t, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.1 h.property ε hε
        refine ⟨u (t + (τ : ℝ)), Set.mem_range_self _, ?_⟩
        simpa [φ, add_comm] using (BoundedContinuousFunction.dist_coe_le_dist τ).trans_lt hg_dist
      · refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ r) tendsto_id
          ((↑) : Set.range φ → H → X) fun h₁ h₂ ⟨_, τ, rfl⟩ ↦ ?_
        exact BoundedContinuousFunction.dist_coe_le_dist τ
    have hcomp_nn : IsCompact
        (closure (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shift (τ : ℝ) u)) := by
      refine isCompact_closure_range_of_dist_le 1 (fun τ₁ τ₂ ↦ ?_) hφ_comp
      rw [one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
      intro t
      let h_t : H := ⟨(BoundedContinuousFunction.shift t u).restrictNonneg,
        subset_closure (Set.mem_range_self t)⟩
      have h_eq : dist (BoundedContinuousFunction.shift (τ₁ : ℝ) u t)
          (BoundedContinuousFunction.shift (τ₂ : ℝ) u t) = dist (φ τ₁ h_t) (φ τ₂ h_t) := by
        simp [φ, h_t, add_comm]
      rw [h_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist h_t
    rwa [image_Ici_zero_eq_range_coe (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)]
  tfae_have 2 → 1 := fun h2 ↦ by
    have hneg : IsCompact
        (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift (-τ) u) '' Set.Ici 0)) :=
      isCompact_closure_image_of_dist_le (Set.Ici 0) 1
        (fun τ₁ _ τ₂ _ ↦ by rw [BoundedContinuousFunction.dist_shift_neg, one_mul]) h2
    refine (bochner_almostPeriodic_iff u).2 ?_
    rw [range_eq_image_Ici_union_neg_Ici (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u),
      closure_union]
    exact h2.union hneg
  tfae_finish

/-- Half-line Bochner criterion: `u : ℝ →ᵇ X` is Bohr almost periodic if and only if
`{BoundedContinuousFunction.shift τ u | τ ≥ 0}` has compact closure in `ℝ →ᵇ X`. -/
theorem bochner_almostPeriodic_iff_nonneg {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0)) :=
  (bochner_almostPeriodic_tfae u).out 1 2

/-- Half-line restriction Bochner criterion: `u : ℝ →ᵇ X` is Bohr almost periodic if and only if
`Set.range (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)` has compact
closure in `ℝ≥0 →ᵇ X`. -/
theorem bochner_almostPeriodic_iff_restrictNonneg {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)) :=
  (bochner_almostPeriodic_tfae u).out 1 3

/-- **Haraux's criterion**: if `D ⊆ ℝ` is relatively dense in `ℝ`, then a bounded continuous
function `u : ℝ →ᵇ X` taking values in a complete metric space `X` is Bohr almost periodic if and
only if `{BoundedContinuousFunction.shift τ u | τ ∈ D}` has compact closure in `ℝ →ᵇ X`. -/
theorem haraux_almostPeriodic_iff {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) {D : Set ℝ} (hD : IsRelativelyDense D) :
    IsAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' D)) := by
  constructor
  · intro hu
    exact IsCompact.of_isClosed_subset ((bochner_almostPeriodic_iff u).1 hu) isClosed_closure
      (closure_mono (Set.image_subset_range _ _))
  · intro hcomp
    have hcomp_restr : IsCompact
        (closure ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) '' D)) :=
      isCompact_closure_image_of_dist_le D 1 (fun τ₁ _ τ₂ _ ↦ by
        simpa using BoundedContinuousFunction.lipschitzWith_restrictNonneg.dist_le_mul
          (BoundedContinuousFunction.shift τ₁ u) (BoundedContinuousFunction.shift τ₂ u)) hcomp
    exact (bochner_almostPeriodic_iff_restrictNonneg u).2
      (isCompact_closure_of_totallyBounded
        (totallyBounded_restrictNonneg_range_of_relDense u hD hcomp_restr))

end HalfLineBochner

/-! ### 5. Ruess–Summers' Criterion -/

section RuessSummersCriterion

private lemma shiftNonneg_nat_add {X : Type*} [PseudoMetricSpace X]
    (g : ℕ → ℝ≥0 →ᵇ X) (hstep : ∀ n : ℕ, BoundedContinuousFunction.shiftNonneg 1 (g (n + 1)) = g n)
    (n k : ℕ) :
    BoundedContinuousFunction.shiftNonneg (k : ℝ≥0) (g (n + k)) = g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0) + 1 := by simp
    rw [hadd, BoundedContinuousFunction.shiftNonneg_add, ← add_assoc, hstep (n + k), ih]

private lemma omegaLimit_shiftNonneg_eq {X : Type*} [MetricSpace X]
    (u : ℝ≥0 →ᵇ X)
    (hK : IsCompact (closure (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u)))
    (s : ℝ≥0) :
    BoundedContinuousFunction.shiftNonneg s ''
        (⋂ n : ℕ, closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) ''
          Set.Ici (n : ℝ≥0))) =
      (⋂ n : ℕ, closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) ''
        Set.Ici (n : ℝ≥0))) := by
  let T : ℝ≥0 → (ℝ≥0 →ᵇ X) → (ℝ≥0 →ᵇ X) := BoundedContinuousFunction.shiftNonneg
  let F : ℕ → Set (ℝ≥0 →ᵇ X) := fun n ↦ closure ((fun τ : ℝ≥0 ↦ T τ u) '' Set.Ici (n : ℝ≥0))
  let Ω : Set (ℝ≥0 →ᵇ X) := ⋂ n : ℕ, F n
  have hF0_eq : F 0 = closure (Set.range fun τ : ℝ≥0 ↦ T τ u) := by simp [F]
  have hF0_comp : IsCompact (F 0) := hF0_eq ▸ hK
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    refine Set.mem_iInter.2 fun n ↦ ?_
    have hcont : Continuous (T s) :=
      (BoundedContinuousFunction.lipschitzWith_shiftNonneg s).continuous
    have himg : T s w ∈ closure (T s '' ((fun τ : ℝ≥0 ↦ T τ u) '' Set.Ici (n : ℝ≥0))) :=
      image_closure_subset_closure_image hcont
        (Set.mem_image_of_mem _ (Set.mem_iInter.1 hw n))
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    refine ⟨s + τ, hτ.trans (le_add_self : τ ≤ s + τ), ?_⟩
    dsimp only [T]
    rw [BoundedContinuousFunction.shiftNonneg_add]
  · intro w hw
    obtain ⟨m, hm⟩ := exists_nat_ge s
    have hex : ∀ n : ℕ, ∃ τ : ℝ≥0, ((n + m : ℕ) : ℝ≥0) ≤ τ ∧
        dist w (T τ u) < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1
        (Set.mem_iInter.1 hw (n + m)) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨τ, hτ, hdist⟩
    choose τ hτ_ge hτ_dist using hex
    let σ : ℕ → ℝ≥0 := fun n ↦ τ n - s
    have hs_le : ∀ n : ℕ, s ≤ τ n := fun n ↦
      hm.trans ((by exact_mod_cast Nat.le_add_left m n : (m : ℝ≥0) ≤ ((n + m : ℕ) : ℝ≥0)).trans
        (hτ_ge n))
    have hσ_ge : ∀ n : ℕ, (n : ℝ≥0) ≤ σ n := by
      intro n
      refine le_tsub_of_add_le_right ?_
      have hsum : (n : ℝ≥0) + s ≤ ((n + m : ℕ) : ℝ≥0) := by
        simpa [Nat.cast_add] using add_le_add_left hm (n : ℝ≥0)
      exact hsum.trans (hτ_ge n)
    let z : ℕ → ℝ≥0 →ᵇ X := fun n ↦ T (σ n) u
    obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ := hF0_comp.isSeqCompact
      (fun n : ℕ ↦ subset_closure ⟨σ n, (by simp : ((0 : ℕ) : ℝ≥0) ≤ σ n), rfl⟩)
    have hz₀_Ω : z₀ ∈ Ω := by
      refine Set.mem_iInter.2 fun k ↦ isClosed_closure.mem_of_tendsto hφ_lim ?_
      refine Filter.eventually_atTop.2 ⟨k, fun n hn ↦ subset_closure ⟨σ (φ n), ?_, rfl⟩⟩
      exact (Nat.cast_le.2 (hn.trans (StrictMono.id_le hφ_mono n))).trans (hσ_ge (φ n))
    refine ⟨z₀, hz₀_Ω, ?_⟩
    have hTs_cont : Continuous (T s) :=
      (BoundedContinuousFunction.lipschitzWith_shiftNonneg s).continuous
    have hlim1 : Filter.Tendsto (fun n ↦ T s (z (φ n))) Filter.atTop (𝓝 (T s z₀)) :=
      hTs_cont.continuousAt.tendsto.comp hφ_lim
    have hlim2 : Filter.Tendsto (fun n ↦ T s (z (φ n))) Filter.atTop (𝓝 w) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have heq : T s (z (φ n)) = T (τ (φ n)) u := by
        dsimp only [z, T]
        rw [← BoundedContinuousFunction.shiftNonneg_add, add_tsub_cancel_of_le (hs_le (φ n))]
      rw [heq, dist_comm]
      exact (hτ_dist (φ n)).le
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Ruess–Summers' criterion**: a bounded continuous function `u : ℝ≥0 →ᵇ X` taking values in a
complete metric space `X` is asymptotically almost periodic if and only if its forward translation
orbit `Set.range (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u)` has compact closure
in `ℝ≥0 →ᵇ X`. -/
theorem ruessSummers_asymptoticallyAlmostPeriodic_iff
    {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ≥0 →ᵇ X) :
    IsAsymptoticallyAlmostPeriodic u ↔
      IsCompact (closure (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u)) := by
  constructor
  · intro hu
    obtain ⟨v, hv_ap, hlim⟩ := (isAsymptoticallyAlmostPeriodic_iff.1 hu).2
    let vb : ℝ →ᵇ X := hv_ap.toBoundedContinuousFunction
    have hSv_comp : IsCompact (closure
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ vb).restrictNonneg)) :=
      (bochner_almostPeriodic_iff_restrictNonneg vb).1 hv_ap
    have hSv_tb : TotallyBounded
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ vb).restrictNonneg) :=
      hSv_comp.totallyBounded.subset subset_closure
    refine isCompact_closure_of_totallyBounded (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (ε / 4) (by positivity)
    have hcont_shift : Continuous (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) :=
      BoundedContinuousFunction.continuous_shiftNonneg_of_uniformContinuous hu.uniformContinuous
    have hIcc_tb : TotallyBounded
        ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' Set.Icc 0 M) :=
      (isCompact_Icc.image hcont_shift).totallyBounded
    obtain ⟨F₁, hF₁_fin, hF₁_cov⟩ := Metric.totallyBounded_iff.1 hIcc_tb ε hε
    obtain ⟨F₂, hF₂_fin, hF₂_cov⟩ := Metric.totallyBounded_iff.1 hSv_tb (ε / 2) (by positivity)
    refine ⟨F₁ ∪ F₂, hF₁_fin.union hF₂_fin, ?_⟩
    rintro _ ⟨τ, rfl⟩
    rcases le_total τ M with hτM | hMτ
    · obtain ⟨g, hg_mem, hg_ball⟩ :=
        Set.mem_iUnion₂.1 (hF₁_cov ⟨τ, ⟨bot_le, hτM⟩, rfl⟩)
      exact Set.mem_iUnion₂.2 ⟨g, Or.inl hg_mem, hg_ball⟩
    · obtain ⟨g, hg_mem, hg_ball⟩ :=
        Set.mem_iUnion₂.1 (hF₂_cov (Set.mem_range_self (τ : ℝ)))
      refine Set.mem_iUnion₂.2 ⟨g, Or.inr hg_mem, Metric.mem_ball.2 ?_⟩
      have hclose : dist (BoundedContinuousFunction.shiftNonneg τ u)
          ((BoundedContinuousFunction.shift (τ : ℝ) vb).restrictNonneg) ≤ ε / 4 := by
        refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_
        have hdist_uv : dist (u (t + τ)) (v ((t + τ : ℝ≥0) : ℝ)) < ε / 4 := by
          simpa [Real.dist_eq] using hM (t + τ) (hMτ.trans le_add_self)
        simpa [vb] using hdist_uv.le
      calc
        dist (BoundedContinuousFunction.shiftNonneg τ u) g
            ≤ dist (BoundedContinuousFunction.shiftNonneg τ u)
                ((BoundedContinuousFunction.shift (τ : ℝ) vb).restrictNonneg) +
              dist ((BoundedContinuousFunction.shift (τ : ℝ) vb).restrictNonneg) g :=
          dist_triangle _ _ _
        _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hclose (Metric.mem_ball.1 hg_ball)
        _ < ε := by linarith
  · intro hK
    let T : ℝ≥0 → (ℝ≥0 →ᵇ X) → (ℝ≥0 →ᵇ X) := BoundedContinuousFunction.shiftNonneg
    let F : ℕ → Set (ℝ≥0 →ᵇ X) := fun n ↦ closure ((fun τ : ℝ≥0 ↦ T τ u) '' Set.Ici (n : ℝ≥0))
    let Ω : Set (ℝ≥0 →ᵇ X) := ⋂ n : ℕ, F n
    have hF0_eq : F 0 = closure (Set.range fun τ : ℝ≥0 ↦ T τ u) := by simp [F]
    have hF0_comp : IsCompact (F 0) := hF0_eq ▸ hK
    have hΩ_closed : IsClosed Ω := isClosed_iInter fun _ ↦ isClosed_closure
    have hΩ_comp : IsCompact Ω :=
      IsCompact.of_isClosed_subset hF0_comp hΩ_closed (Set.iInter_subset F 0)
    have hΩ_surj : ∀ s : ℝ≥0, T s '' Ω = Ω := omegaLimit_shiftNonneg_eq u hK
    have hΩ_attr : ∀ ε > 0, ∃ M : ℝ≥0, ∃ y ∈ Ω, dist (T M u) y < ε := by
      intro ε hε
      by_contra hno
      push Not at hno
      let t_seq : ℕ → ℝ≥0 := fun n ↦ n
      obtain ⟨y₀, _, φ, hφ_mono, hφ_lim⟩ := hF0_comp.isSeqCompact
        (fun n : ℕ ↦ subset_closure ⟨t_seq n, (by simp : ((0 : ℕ) : ℝ≥0) ≤ t_seq n), rfl⟩)
      have hy₀_Ω : y₀ ∈ Ω := by
        refine Set.mem_iInter.2 fun k ↦ isClosed_closure.mem_of_tendsto hφ_lim ?_
        refine Filter.eventually_atTop.2 ⟨k, fun n hn ↦ subset_closure ⟨t_seq (φ n), ?_, rfl⟩⟩
        exact Nat.cast_le.2 (hn.trans (StrictMono.id_le hφ_mono n))
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hφ_lim ε hε
      exact (hno (t_seq (φ n)) y₀ hy₀_Ω).not_gt (hn n le_rfl)
    choose M_seq y_seq hy_Ω hy_dist using fun k : ℕ ↦ hΩ_attr (1 / ((k : ℝ) + 1)) (by positivity)
    have hw_exists : ∀ k : ℕ, ∃ w ∈ Ω, T (M_seq k) w = y_seq k := by
      intro k
      have hmem : y_seq k ∈ T (M_seq k) '' Ω := by
        rw [hΩ_surj (M_seq k)]
        exact hy_Ω k
      exact hmem
    choose w_seq hw_Ω hw_eq using hw_exists
    obtain ⟨w₀, hw₀_Ω, ψ, hψ_mono, hψ_lim⟩ := hΩ_comp.isSeqCompact (fun k : ℕ ↦ hw_Ω k)
    have hw₀_lim : Filter.Tendsto (fun t : ℝ≥0 ↦ dist (u t) (w₀ t)) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.1 hψ_lim (ε / 2) (half_pos hε)
      let k : ℕ := max k₁ k₂
      refine ⟨M_seq (ψ k), fun t ht ↦ ?_⟩
      let s : ℝ≥0 := t - M_seq (ψ k)
      have hts : s + M_seq (ψ k) = t := tsub_add_cancel_of_le ht
      have h1 : dist (u t) (w_seq (ψ k) t) < 1 / ((ψ k : ℝ) + 1) := by
        have hu_eq : u t = T (M_seq (ψ k)) u s := by simp [T, hts]
        have hw_eq' : w_seq (ψ k) t = y_seq (ψ k) s := by
          rw [← hw_eq (ψ k)]
          simp [T, hts]
        rw [hu_eq, hw_eq']
        exact (BoundedContinuousFunction.dist_coe_le_dist s).trans_lt (hy_dist (ψ k))
      have h1' : (1 : ℝ) / ((ψ k : ℝ) + 1) < ε / 2 := by
        have hk_le : (k₁ : ℝ) ≤ (ψ k : ℝ) := by
          exact_mod_cast (le_max_left k₁ k₂).trans (StrictMono.id_le hψ_mono k)
        exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hk₁
      have h2 : dist (w_seq (ψ k) t) (w₀ t) < ε / 2 :=
        (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hk₂ k (le_max_right k₁ k₂))
      have htri : dist (u t) (w₀ t) < ε :=
        ((dist_triangle (u t) (w_seq (ψ k) t) (w₀ t)).trans_lt
          (add_lt_add (h1.trans h1') h2)).trans_eq (add_halves ε)
      simpa [Real.dist_eq] using htri
    have hstep_exists : ∀ w : Ω, ∃ w' : Ω, T 1 w'.val = w.val := by
      intro w
      have hmem : w.val ∈ T 1 '' Ω := by
        rw [hΩ_surj 1]
        exact w.property
      obtain ⟨w', hw'Ω, hw'eq⟩ := hmem
      exact ⟨⟨w', hw'Ω⟩, hw'eq⟩
    choose pred hpred using hstep_exists
    let g : ℕ → Ω := Nat.rec ⟨w₀, hw₀_Ω⟩ (fun _ cur ↦ pred cur)
    have hg_step : ∀ n : ℕ, T 1 (g (n + 1)).val = (g n).val := fun n ↦ hpred (g n)
    have hg_add : ∀ n k : ℕ, T (k : ℝ≥0) (g (n + k)).val = (g n).val :=
      fun n k ↦ shiftNonneg_nat_add (fun m ↦ (g m).val) hg_step n k
    let idx : ℝ → ℕ := fun t ↦ (-⌊t⌋).toNat
    have hidx_nonneg : ∀ t : ℝ, 0 ≤ t + ((idx t : ℕ) : ℝ) := by
      intro t
      have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have hto_real : -(⌊t⌋ : ℝ) ≤ ((idx t : ℕ) : ℝ) := by
        exact_mod_cast Int.self_le_toNat (-⌊t⌋)
      linarith
    let v : ℝ → X := fun t ↦ (g (idx t)).val (NNReal.mk (t + ((idx t : ℕ) : ℝ)) (hidx_nonneg t))
    have hv_cohere : ∀ (t : ℝ) (n : ℕ) (htn : 0 ≤ t + (n : ℝ)),
        v t = (g n).val (NNReal.mk (t + (n : ℝ)) htn) := by
      intro t n htn
      let m : ℕ := max (idx t) n
      let k₁ : ℕ := m - idx t
      let k₂ : ℕ := m - n
      have hm₁ : idx t + k₁ = m := Nat.add_sub_cancel' (le_max_left _ _)
      have hm₂ : n + k₂ = m := Nat.add_sub_cancel' (le_max_right _ _)
      have hm_nonneg : 0 ≤ t + ((m : ℕ) : ℝ) := by
        have : ((idx t : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
        linarith [hidx_nonneg t]
      have heq₁ : (g (idx t)).val (NNReal.mk (t + ((idx t : ℕ) : ℝ)) (hidx_nonneg t)) =
          (g m).val (NNReal.mk (t + ((m : ℕ) : ℝ)) hm_nonneg) := by
        have hsh : BoundedContinuousFunction.shiftNonneg (k₁ : ℝ≥0) (g (idx t + k₁)).val
            (NNReal.mk (t + ((idx t : ℕ) : ℝ)) (hidx_nonneg t)) =
            (g (idx t)).val (NNReal.mk (t + ((idx t : ℕ) : ℝ)) (hidx_nonneg t)) :=
          DFunLike.congr_fun (hg_add (idx t) k₁)
            (NNReal.mk (t + ((idx t : ℕ) : ℝ)) (hidx_nonneg t))
        rw [← hsh, BoundedContinuousFunction.shiftNonneg_apply,
          show g (idx t + k₁) = g m by rw [hm₁]]
        congr 1; ext; push_cast [← hm₁]; ring
      have heq₂ : (g n).val (NNReal.mk (t + (n : ℝ)) htn) =
          (g m).val (NNReal.mk (t + ((m : ℕ) : ℝ)) hm_nonneg) := by
        have hsh : BoundedContinuousFunction.shiftNonneg (k₂ : ℝ≥0) (g (n + k₂)).val
            (NNReal.mk (t + (n : ℝ)) htn) = (g n).val (NNReal.mk (t + (n : ℝ)) htn) :=
          DFunLike.congr_fun (hg_add n k₂) (NNReal.mk (t + (n : ℝ)) htn)
        rw [← hsh, BoundedContinuousFunction.shiftNonneg_apply, show g (n + k₂) = g m by rw [hm₂]]
        congr 1; ext; push_cast [← hm₂]; ring
      exact heq₁.trans heq₂.symm
    have hv_cont : Continuous v := by
      rw [continuous_iff_continuousAt]
      intro t₀
      let n : ℕ := (2 - ⌊t₀⌋).toNat
      have hn_cast : (2 : ℝ) - (⌊t₀⌋ : ℝ) ≤ ((n : ℕ) : ℝ) := by
        exact_mod_cast Int.self_le_toNat (2 - ⌊t₀⌋)
      have ht₀_gt : 1 - ((n : ℕ) : ℝ) < t₀ := by linarith [Int.floor_le t₀, hn_cast]
      have hcont_at : ContinuousAt
          (fun t : ℝ ↦ (g n).val (Real.toNNReal (t + ((n : ℕ) : ℝ)))) t₀ :=
        ((g n).val.continuous.comp
          (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).continuousAt
      refine hcont_at.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht₀_gt] with t ht
      have hpos : 0 ≤ t + ((n : ℕ) : ℝ) := by linarith [Set.mem_Ioi.1 ht]
      rw [hv_cohere t n hpos]
      congr 1
      exact (Real.toNNReal_of_nonneg hpos).symm
    have hv_bdd : ∃ C, ∀ t₁ t₂ : ℝ, dist (v t₁) (v t₂) ≤ C := by
      obtain ⟨Cu, hCu⟩ := u.bounded
      refine ⟨Cu + 2, fun t₁ t₂ ↦ ?_⟩
      let n : ℕ := max (idx t₁) (idx t₂)
      have hn₁ : 0 ≤ t₁ + ((n : ℕ) : ℝ) := by
        have : ((idx t₁ : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
        linarith [hidx_nonneg t₁]
      have hn₂ : 0 ≤ t₂ + ((n : ℕ) : ℝ) := by
        have : ((idx t₂ : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _)
        linarith [hidx_nonneg t₂]
      rw [hv_cohere t₁ n hn₁, hv_cohere t₂ n hn₂]
      obtain ⟨_, ⟨τ, _, rfl⟩, hdist_τ⟩ :=
        Metric.mem_closure_iff.1 (Set.mem_iInter.1 (g n).property 0) 1 zero_lt_one
      let s₁ : ℝ≥0 := NNReal.mk (t₁ + ((n : ℕ) : ℝ)) hn₁
      let s₂ : ℝ≥0 := NNReal.mk (t₂ + ((n : ℕ) : ℝ)) hn₂
      have d1 : dist ((g n).val s₁) (T τ u s₁) ≤ 1 :=
        (BoundedContinuousFunction.dist_coe_le_dist s₁).trans hdist_τ.le
      have d2 : dist (T τ u s₁) (T τ u s₂) ≤ Cu := hCu (s₁ + τ) (s₂ + τ)
      have d3 : dist (T τ u s₂) ((g n).val s₂) ≤ 1 := by
        rw [dist_comm]
        exact (BoundedContinuousFunction.dist_coe_le_dist s₂).trans hdist_τ.le
      calc
        dist ((g n).val s₁) ((g n).val s₂)
            ≤ dist ((g n).val s₁) (T τ u s₁) +
                (dist (T τ u s₁) (T τ u s₂) + dist (T τ u s₂) ((g n).val s₂)) :=
              (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
        _ ≤ 1 + (Cu + 1) := add_le_add d1 (add_le_add d2 d3)
        _ = Cu + 2 := by ring
    let vb : ℝ →ᵇ X := ⟨⟨v, hv_cont⟩, hv_bdd⟩
    have hvb_ap : IsAlmostPeriodic vb := by
      refine (bochner_almostPeriodic_iff_restrictNonneg vb).2
        (IsCompact.of_isClosed_subset hΩ_comp isClosed_closure (closure_minimal ?_ hΩ_closed))
      rintro _ ⟨σ, rfl⟩
      let n : ℕ := idx σ
      let s : ℝ≥0 := NNReal.mk (σ + ((n : ℕ) : ℝ)) (hidx_nonneg σ)
      have heq_shift : (BoundedContinuousFunction.shift σ vb).restrictNonneg = T s (g n).val := by
        ext t
        have hpos : 0 ≤ ((t : ℝ) + σ) + ((n : ℕ) : ℝ) := by
          linarith [t.coe_nonneg, hidx_nonneg σ]
        simp only [BoundedContinuousFunction.restrictNonneg_apply,
          BoundedContinuousFunction.shift_apply, vb, BoundedContinuousFunction.coe_mk, T,
          BoundedContinuousFunction.shiftNonneg_apply]
        rw [hv_cohere ((t : ℝ) + σ) n hpos]
        congr 1; ext; change (t : ℝ) + σ + (n : ℝ) = (t : ℝ) + (σ + (n : ℝ)); ring
      have hmem : T s (g n).val ∈ T s '' Ω := Set.mem_image_of_mem _ (g n).property
      rw [hΩ_surj s] at hmem
      change (BoundedContinuousFunction.shift σ vb).restrictNonneg ∈ Ω
      rwa [heq_shift]
    refine isAsymptoticallyAlmostPeriodic_iff.2 ⟨u.continuous, v, hvb_ap, ?_⟩
    refine hw₀_lim.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    have hv_t : v (t : ℝ) = w₀ t := by
      rw [hv_cohere (t : ℝ) 0 (by simp)]
      have h0 : (g 0).val = w₀ := rfl
      rw [h0]; congr 1; ext; simp
    dsimp only; rw [hv_t]

end RuessSummersCriterion

/-! ### 6. Relatively Dense Half-Line and Restriction Criteria -/

section RelativelyDenseHalfLine

/-- **Relatively dense half-line and restriction criteria**: if `D₁ ⊆ ℝ≥0` is relatively dense in
`ℝ≥0` and `D₂ ⊆ ℝ` is relatively dense in `ℝ`, then a bounded continuous function `u : ℝ →ᵇ X`
taking values in a complete metric space `X` is Bohr almost periodic if and only if
`{BoundedContinuousFunction.shift (τ : ℝ) u | τ ∈ D₁}` has compact closure in `ℝ →ᵇ X`, and also
if and only if `{(BoundedContinuousFunction.shift τ u).restrictNonneg | τ ∈ D₂}` has compact
closure in `ℝ≥0 →ᵇ X`. -/
theorem haraux_almostPeriodic_tfae {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) {D₁ : Set ℝ≥0} (hD₁ : IsRelativelyDenseNonneg D₁)
    {D₂ : Set ℝ} (hD₂ : IsRelativelyDense D₂) :
    List.TFAE [
      IsAlmostPeriodic u,
      IsCompact (closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shift (τ : ℝ) u) '' D₁)),
      IsCompact (closure
        ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) '' D₂))
    ] := by
  tfae_have 1 → 2 := fun hu ↦
    IsCompact.of_isClosed_subset ((bochner_almostPeriodic_iff u).1 hu) isClosed_closure
      (closure_mono (fun _ ⟨τ, _, h⟩ ↦ ⟨τ, h⟩))
  tfae_have 2 → 1 := fun h2 ↦ by
    refine (haraux_almostPeriodic_iff u hD₁.union_neg).2 ?_
    have hpos : IsCompact (closure
        ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) ''
          ((fun t : ℝ≥0 ↦ (t : ℝ)) '' D₁))) := by
      simpa [Set.image_image] using h2
    have hneg : IsCompact (closure
        ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) ''
          ((fun t : ℝ≥0 ↦ -(t : ℝ)) '' D₁))) := by
      have himg : (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) ''
          ((fun t : ℝ≥0 ↦ -(t : ℝ)) '' D₁) =
          (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shift (-(τ : ℝ)) u) '' D₁ := by
        simp [Set.image_image]
      rw [himg]
      exact isCompact_closure_image_of_dist_le D₁ 1 (fun τ₁ _ τ₂ _ ↦ by
        rw [BoundedContinuousFunction.dist_shift_neg, one_mul]) h2
    rw [Set.image_union, closure_union]
    exact hpos.union hneg
  tfae_have 1 → 3 := fun hu ↦
    IsCompact.of_isClosed_subset ((bochner_almostPeriodic_iff_restrictNonneg u).1 hu)
      isClosed_closure (closure_mono (Set.image_subset_range _ _))
  tfae_have 3 → 1 := fun h3 ↦
    (bochner_almostPeriodic_iff_restrictNonneg u).2
      (isCompact_closure_of_totallyBounded
        (totallyBounded_restrictNonneg_range_of_relDense u hD₂ h3))
  tfae_finish

/-- **Haraux's criterion for asymptotic almost periodicity**: if `D ⊆ ℝ≥0` is relatively dense in
`ℝ≥0`, then a bounded continuous function `u : ℝ≥0 →ᵇ X` taking values in a complete metric space
`X` is asymptotically almost periodic if and only if
`{BoundedContinuousFunction.shiftNonneg τ u | τ ∈ D}` has compact closure in `ℝ≥0 →ᵇ X`. -/
theorem haraux_asymptoticallyAlmostPeriodic_iff
    {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ≥0 →ᵇ X)
    {D : Set ℝ≥0} (hD : IsRelativelyDenseNonneg D) :
    IsAsymptoticallyAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' D)) := by
  constructor
  · intro hu
    exact IsCompact.of_isClosed_subset
      ((ruessSummers_asymptoticallyAlmostPeriodic_iff u).1 hu) isClosed_closure
      (closure_mono (Set.image_subset_range _ _))
  · intro hcomp
    obtain ⟨ℓ, hℓ, hrel⟩ := isRelativelyDenseNonneg_iff.1 hD
    have hu_uc : UniformContinuous (u : ℝ≥0 → X) := by
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, huc_tail⟩ :=
        uniformEquicontinuousOn_Iic_of_isCompact_closure hcomp (2 * ℓ) ε hε
      obtain ⟨δ₂, hδ₂, huc_head⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) (2 * ℓ))).uniformContinuousOn_of_continuous
          u.continuous.continuousOn) ε hε
      have h_le : ∀ t₁ t₂ : ℝ≥0, t₁ ≤ t₂ → dist t₁ t₂ < min (ℓ : ℝ) (min δ₁ δ₂) →
          dist (u t₁) (u t₂) < ε := by
        intro t₁ t₂ ht12 ht
        have hlt_ℓ : dist t₁ t₂ < (ℓ : ℝ) := ht.trans_le (min_le_left _ _)
        have hlt_δ₁ : dist t₁ t₂ < δ₁ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hlt_δ₂ : dist t₁ t₂ < δ₂ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rcases le_total t₁ ℓ with ht1_le | hℓ_le
        · have ht₂_le : t₂ ≤ 2 * ℓ := by
            rw [NNReal.dist_eq, abs_sub_lt_iff] at hlt_ℓ
            rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
            linarith [NNReal.coe_le_coe.2 ht1_le, hlt_ℓ.2]
          exact huc_head t₁ ⟨bot_le, ht1_le.trans (by rw [two_mul]; exact le_self_add)⟩
            t₂ ⟨bot_le, ht₂_le⟩ hlt_δ₂
        · obtain ⟨τ, hτD, hτ_ge, hτ_le⟩ := hrel (t₁ - ℓ)
          have hτ_le_t₁ : τ ≤ t₁ := hτ_le.trans_eq (tsub_add_cancel_of_le hℓ_le)
          have hsub_le : t₁ - τ ≤ ℓ :=
            tsub_le_iff_left.2 ((tsub_le_iff_left.1 hτ_ge).trans_eq (add_comm ℓ τ))
          let s₁ : ℝ≥0 := t₁ - τ
          let s₂ : ℝ≥0 := t₂ - τ
          have hs₁_le : s₁ ≤ 2 * ℓ :=
            hsub_le.trans (by rw [two_mul]; exact le_self_add)
          have hs₂_le : s₂ ≤ 2 * ℓ := by
            rw [← NNReal.coe_le_coe, NNReal.coe_sub (hτ_le_t₁.trans ht12), NNReal.coe_mul,
              NNReal.coe_ofNat]
            have hs₁_ℓ : (t₁ : ℝ) - (τ : ℝ) ≤ (ℓ : ℝ) := by
              exact_mod_cast hsub_le
            have ht_diff : (t₂ : ℝ) - (t₁ : ℝ) < (ℓ : ℝ) := by
              rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 ht12)),
                neg_sub] at hlt_ℓ
              exact hlt_ℓ
            linarith
          have hs_dist : dist s₁ s₂ < δ₁ := by
            rwa [NNReal.dist_eq, NNReal.coe_sub hτ_le_t₁, NNReal.coe_sub (hτ_le_t₁.trans ht12),
              sub_sub_sub_cancel_right, ← NNReal.dist_eq]
          have hu1 : u t₁ = BoundedContinuousFunction.shiftNonneg τ u s₁ := by
            simp [s₁, tsub_add_cancel_of_le hτ_le_t₁]
          have hu2 : u t₂ = BoundedContinuousFunction.shiftNonneg τ u s₂ := by
            simp [s₂, tsub_add_cancel_of_le (hτ_le_t₁.trans ht12)]
          rw [hu1, hu2]
          exact huc_tail _ ⟨τ, hτD, rfl⟩ s₁ s₂ hs₁_le hs₂_le hs_dist
      refine ⟨min ℓ (min δ₁ δ₂), lt_min hℓ (lt_min hδ₁ hδ₂), fun t₁ t₂ ht ↦ ?_⟩
      rcases le_total t₁ t₂ with h | h
      · exact h_le t₁ t₂ h ht
      · rw [dist_comm]
        exact h_le t₂ t₁ h (dist_comm t₁ t₂ ▸ ht)
    refine (ruessSummers_asymptoticallyAlmostPeriodic_iff u).2
      (isCompact_closure_of_totallyBounded (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_))
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hu_uc (ε / 3) (by positivity)
    have hcont_shift : Continuous (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) :=
      BoundedContinuousFunction.continuous_shiftNonneg_of_uniformContinuous hu_uc
    obtain ⟨F₁, hF₁_fin, hF₁_cov⟩ := Metric.totallyBounded_iff.1
      (isCompact_Icc.image hcont_shift).totallyBounded ε hε
    obtain ⟨S_σ, hS_σ_sub, hS_σ_fin, hS_σ_cov⟩ := exists_finite_subset_ball_cover
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := ℓ)).totallyBounded δ hδ
    obtain ⟨S_D, hS_D_sub, hS_D_fin, hS_D_cov⟩ := exists_finite_subset_ball_cover
      (hcomp.totallyBounded.subset subset_closure) (ε / 3) (by positivity)
    choose τ_of hτ_of_mem hτ_of_eq using fun g : S_D ↦ hS_D_sub g.property
    have hfin_SD : Finite S_D := hS_D_fin.to_subtype
    have hfin_Sσ : Finite S_σ := hS_σ_fin.to_subtype
    let F₂ : Set (ℝ≥0 →ᵇ X) :=
      Set.range (fun p : S_D × S_σ ↦ BoundedContinuousFunction.shiftNonneg (τ_of p.1 + p.2.val) u)
    refine ⟨F₁ ∪ F₂, hF₁_fin.union (Set.finite_range _), ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t ℓ with htℓ | hℓt
    · obtain ⟨g, hg_mem, hg_ball⟩ :=
        Set.mem_iUnion₂.1 (hF₁_cov ⟨t, ⟨bot_le, htℓ⟩, rfl⟩)
      exact Set.mem_iUnion₂.2 ⟨g, Or.inl hg_mem, hg_ball⟩
    · obtain ⟨τ, hτD, hτ_ge, hτ_le⟩ := hrel (t - ℓ)
      have hτ_le_t : τ ≤ t := hτ_le.trans_eq (tsub_add_cancel_of_le hℓt)
      have hsub_le : t - τ ≤ ℓ :=
        tsub_le_iff_left.2 ((tsub_le_iff_left.1 hτ_ge).trans_eq (add_comm ℓ τ))
      have hσ_mem : t - τ ∈ Set.Icc (0 : ℝ≥0) ℓ := ⟨bot_le, hsub_le⟩
      obtain ⟨σ₀, hσ₀_mem, hσ₀_ball⟩ := Set.mem_iUnion₂.1 (hS_σ_cov hσ_mem)
      obtain ⟨g₀, hg₀_mem, hg₀_ball⟩ := Set.mem_iUnion₂.1 (hS_D_cov ⟨τ, hτD, rfl⟩)
      let p : S_D × S_σ := (⟨g₀, hg₀_mem⟩, ⟨σ₀, hσ₀_mem⟩)
      refine Set.mem_iUnion₂.2 ⟨BoundedContinuousFunction.shiftNonneg (τ_of p.1 + p.2.val) u,
        Or.inr (Set.mem_range_self p), Metric.mem_ball.2 (lt_of_le_of_lt
          ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_)
          (by linarith : 2 * (ε / 3) < ε))⟩
      have hdist_uc : dist (u (x + t)) (u (x + (τ + σ₀))) < ε / 3 := by
        refine huc ?_
        have hsub : ((x + t : ℝ≥0) : ℝ) - ((x + (τ + σ₀) : ℝ≥0) : ℝ) =
            ((t - τ : ℝ≥0) : ℝ) - (σ₀ : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub hτ_le_t]
          ring
        rw [NNReal.dist_eq, hsub, ← NNReal.dist_eq]
        exact Metric.mem_ball.1 hσ₀_ball
      have hdist_D : dist (u (x + (τ + σ₀))) (u (x + (τ_of p.1 + σ₀))) ≤ ε / 3 := by
        have harg1 : x + (τ + σ₀) = (x + σ₀) + τ := by ring
        have harg2 : x + (τ_of p.1 + σ₀) = (x + σ₀) + τ_of p.1 := by ring
        rw [harg1, harg2]
        refine (BoundedContinuousFunction.dist_coe_le_dist
          (f := BoundedContinuousFunction.shiftNonneg τ u)
          (g := BoundedContinuousFunction.shiftNonneg (τ_of p.1) u) (x + σ₀)).trans ?_
        have hτ_eq : BoundedContinuousFunction.shiftNonneg (τ_of p.1) u = g₀ := hτ_of_eq p.1
        rw [hτ_eq]
        exact (Metric.mem_ball.1 hg₀_ball).le
      calc
        dist (BoundedContinuousFunction.shiftNonneg t u x)
            (BoundedContinuousFunction.shiftNonneg (τ_of p.1 + p.2.val) u x)
            = dist (u (x + t)) (u (x + (τ_of p.1 + σ₀))) := rfl
        _ ≤ dist (u (x + t)) (u (x + (τ + σ₀))) +
              dist (u (x + (τ + σ₀))) (u (x + (τ_of p.1 + σ₀))) :=
            dist_triangle _ _ _
        _ ≤ ε / 3 + ε / 3 := add_le_add hdist_uc.le hdist_D
        _ = 2 * (ε / 3) := by ring

end RelativelyDenseHalfLine

/-! ### 7. Bochner's Criterion in the Periodic Case -/

section PeriodicCompactness

/-- **Half-line and restriction compactness criteria for periodicity**: for `u : ℝ →ᵇ X` taking
values in a complete metric space `X`, admitting a positive period `ω > 0` is equivalent to
compactness of `{BoundedContinuousFunction.shift τ u | τ ≥ 0}` in `ℝ →ᵇ X`, and also to
compactness of `Set.range (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)` in
`ℝ≥0 →ᵇ X`. -/
theorem bochner_periodic_tfae {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    List.TFAE [
      ∃ ω > 0, Function.Periodic u ω,
      IsCompact ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0),
      IsCompact (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)
    ] := by
  tfae_have 1 → 2 := fun ⟨ω, hω, hper⟩ ↦
    BoundedContinuousFunction.isCompact_image_shift_Ici_of_periodic hω hper
  tfae_have 2 → 1 := fun h2 ↦ by
    have hneg : IsCompact ((fun τ : ℝ ↦ BoundedContinuousFunction.shift (-τ) u) '' Set.Ici 0) :=
      isCompact_image_of_dist_le (Set.Ici 0) 1
        (fun τ₁ _ τ₂ _ ↦ by rw [BoundedContinuousFunction.dist_shift_neg, one_mul]) h2
    refine (haraux_periodic_iff u).2 ?_
    rw [range_eq_image_Ici_union_neg_Ici (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)]
    exact h2.union hneg
  tfae_have 1 → 3 := fun ⟨ω, hω, hper⟩ ↦ by
    have hcomp := BoundedContinuousFunction.isCompact_range_shift_of_periodic hω hper
    have hrange : Set.range (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) =
        BoundedContinuousFunction.restrictNonneg ''
          Set.range (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) := by
      ext f
      simp
    rw [hrange]
    exact hcomp.image BoundedContinuousFunction.continuous_restrictNonneg
  tfae_have 3 → 1 := fun h3 ↦ by
    have hu_ap : IsAlmostPeriodic u :=
      (bochner_almostPeriodic_iff_restrictNonneg u).2
        (by simpa [h3.isClosed.closure_eq] using h3)
    have hK_cl : IsCompact
        (closure (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)) :=
      (bochner_almostPeriodic_iff u).1 hu_ap
    refine (haraux_periodic_iff u).2 (IsCompact.of_isClosed_subset hK_cl ?_ subset_closure)
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun v hv ↦ ?_) subset_closure
    obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.1 hv
    choose τ hτ using fun n : ℕ ↦ hy_mem n
    have hy_restr : Filter.Tendsto
        (fun n : ℕ ↦ (BoundedContinuousFunction.shift (τ n) u).restrictNonneg)
        Filter.atTop (𝓝 v.restrictNonneg) :=
      (BoundedContinuousFunction.continuous_restrictNonneg.continuousAt.tendsto.comp hy_lim).congr
        fun n ↦ by simp [hτ n]
    obtain ⟨σ, hσ⟩ := h3.isClosed.mem_of_tendsto hy_restr
      (Filter.Eventually.of_forall fun n ↦ Set.mem_range_self (τ n))
    have hv_ap : IsAlmostPeriodic v := by
      refine IsAlmostPeriodic.of_tendstoUniformly
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hy_lim)
      rw [← hτ n]
      exact hu_ap.comp_add_right (τ n)
    have hφ_ap : IsAlmostPeriodic (fun t : ℝ ↦ dist (u (t + σ)) (v t)) :=
      (hu_ap.comp_add_right σ).dist_real hv_ap
    obtain ⟨s, hs_top, hs_lim⟩ := hφ_ap.exists_seq_tendsto_atTop
    have hv_eq : v = BoundedContinuousFunction.shift σ u := by
      ext t
      have hzero : Filter.Tendsto (fun n : ℕ ↦ dist (u ((t + s n) + σ)) (v (t + s n)))
          Filter.atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs_top (Filter.eventually_ge_atTop (-t))] with n hn
        have hn' : -t ≤ s n := hn
        let r : ℝ≥0 := ⟨t + s n, by linarith⟩
        have h_eq : u ((t + s n) + σ) = v (t + s n) := DFunLike.congr_fun hσ r
        rw [h_eq, dist_self]
      exact (eq_of_dist_eq_zero (tendsto_nhds_unique (hs_lim t) hzero)).symm
    rw [hv_eq]
    exact Set.mem_range_self σ
  tfae_finish

/-- **Bochner's criterion for eventual periodicity**: a bounded continuous function `u : ℝ≥0 →ᵇ X`
taking values in a complete metric space `X` is eventually periodic (meaning `∃ ω > 0, ∃ t₀ : ℝ≥0,
∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t`) if and only if
`Set.range (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u)` is compact in `ℝ≥0 →ᵇ X`. -/
theorem bochner_eventuallyPeriodic_iff {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ≥0 →ᵇ X) :
    (∃ ω > 0, ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t) ↔
      IsCompact (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) := by
  constructor
  · rintro ⟨ω, hω, t₀, hper⟩
    have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
    let v : ℝ → X := periodicExtension u t₀ ω hω
    have hv_per : Function.Periodic v (ω : ℝ) := periodicExtension_periodic u t₀ hω
    have hv_ap : IsAlmostPeriodic v :=
      periodicExtension_isAlmostPeriodic hω u.continuous (hper t₀ le_rfl)
    let vb : ℝ →ᵇ X := hv_ap.toBoundedContinuousFunction
    have hu_aap : IsAsymptoticallyAlmostPeriodic u :=
      isAsymptoticallyAlmostPeriodic_of_eventually_periodic hω u.continuous hper
    have hIcc_comp : IsCompact
        ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' Set.Icc 0 t₀) :=
      isCompact_Icc.image (BoundedContinuousFunction.continuous_shiftNonneg_of_uniformContinuous
        hu_aap.uniformContinuous)
    have hIci_vb : IsCompact ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ vb) '' Set.Ici 0) :=
      BoundedContinuousFunction.isCompact_image_shift_Ici_of_periodic hω_pos hv_per
    have hIci_restr : IsCompact
        ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ vb).restrictNonneg) '' Set.Ici 0) := by
      have himg : (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ vb).restrictNonneg) '' Set.Ici 0 =
          BoundedContinuousFunction.restrictNonneg ''
            ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ vb) '' Set.Ici 0) :=
        (Set.image_image _ _ _).symm
      rw [himg]
      exact hIci_vb.image BoundedContinuousFunction.continuous_restrictNonneg
    have hIci_u_eq : (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' Set.Ici t₀ =
        (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ vb).restrictNonneg) '' Set.Ici 0 := by
      ext f
      simp only [Set.mem_image, Set.mem_Ici]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨(τ : ℝ), τ.val_nonneg, ?_⟩
        ext t
        simpa [vb, v] using periodicExtension_eq_of_le hω hper (hτ.trans (le_add_self : τ ≤ t + τ))
      · rintro ⟨τ, hτ, rfl⟩
        let k : ℕ := ⌈(t₀ : ℝ) / (ω : ℝ)⌉₊
        let τ' : ℝ≥0 := NNReal.mk τ hτ + k • ω
        have hτ'_ge : t₀ ≤ τ' := by
          refine le_add_of_le_right (NNReal.coe_le_coe.1 ?_)
          simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, k]
          simpa [div_mul_cancel₀ _ hω_pos.ne'] using
            mul_le_mul_of_nonneg_right (Nat.le_ceil ((t₀ : ℝ) / (ω : ℝ))) hω_pos.le
        refine ⟨τ', hτ'_ge, ?_⟩
        ext t
        have heq := periodicExtension_eq_of_le hω hper (hτ'_ge.trans (le_add_self : τ' ≤ t + τ'))
        have harg : ((t + τ' : ℝ≥0) : ℝ) = ((t : ℝ) + τ) + (k : ℤ) * (ω : ℝ) := by
          simp only [τ', NNReal.coe_add, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
            NNReal.coe_mk, Int.cast_natCast]
          ring
        have hv_shift : v ((t : ℝ) + τ) = v ((t + τ' : ℝ≥0) : ℝ) := by
          rw [harg]
          exact (hv_per.int_mul k ((t : ℝ) + τ)).symm
        exact (hv_shift.trans heq).symm
    have hrange : Set.range (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) =
        (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' Set.Icc 0 t₀ ∪
          (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' Set.Ici t₀ := by
      ext f
      simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_Ici]
      constructor
      · rintro ⟨τ, rfl⟩
        rcases le_total τ t₀ with h | h
        · exact Or.inl ⟨τ, ⟨bot_le, h⟩, rfl⟩
        · exact Or.inr ⟨τ, h, rfl⟩
      · rintro (⟨τ, _, rfl⟩ | ⟨τ, _, rfl⟩)
        · exact ⟨τ, rfl⟩
        · exact ⟨τ, rfl⟩
    rw [hrange, hIci_u_eq]
    exact hIcc_comp.union hIci_restr
  · intro hK
    have hu_aap : IsAsymptoticallyAlmostPeriodic u :=
      (ruessSummers_asymptoticallyAlmostPeriodic_iff u).2
        (by simpa [hK.isClosed.closure_eq] using hK)
    obtain ⟨v, hv_ap, hlim⟩ := (isAsymptoticallyAlmostPeriodic_iff.1 hu_aap).2
    let vb : ℝ →ᵇ X := hv_ap.toBoundedContinuousFunction
    obtain ⟨t_seq, ht_top, ht_lim⟩ := hv_ap.exists_seq_tendsto_atTop
    let s_seq : ℕ → ℝ≥0 := fun n ↦ (t_seq n).toNNReal
    have hu_lim : ∀ x : ℝ,
        Filter.Tendsto (fun n : ℕ ↦ u (x + t_seq n).toNNReal) Filter.atTop (𝓝 (v x)) := by
      intro x
      have harg_top : Filter.Tendsto (fun n : ℕ ↦ (x + t_seq n).toNNReal)
          Filter.atTop Filter.atTop :=
        tendsto_real_toNNReal_atTop.comp (tendsto_const_nhds.add_atTop ht_top)
      have hv_sub : Filter.Tendsto (fun n : ℕ ↦ v ((x + t_seq n).toNNReal : ℝ))
          Filter.atTop (𝓝 (v x)) := by
        refine (ht_lim x).congr' ?_
        filter_upwards [ht_top (Filter.eventually_ge_atTop (-x))] with n hn
        have hn' : -x ≤ t_seq n := hn
        rw [Real.coe_toNNReal _ (by linarith)]
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_triangle (u (x + t_seq n).toNNReal) (v ((x + t_seq n).toNNReal : ℝ)) (v x))
        ?_
      simpa using (hlim.comp harg_top).add (tendsto_iff_dist_tendsto_zero.1 hv_sub)
    have hcomp_v : IsCompact
        ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ vb) '' Set.Ici 0) := by
      rw [image_Ici_zero_eq_range_coe (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ vb)]
      refine isCompact_range_of_dist_le 1 (fun τ₁ τ₂ ↦ ?_) hK
      rw [one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
      intro x
      refine le_of_tendsto ((hu_lim (x + (τ₁ : ℝ))).dist (hu_lim (x + (τ₂ : ℝ)))) ?_
      filter_upwards [ht_top (Filter.eventually_ge_atTop (-x))] with n hn
      have hn' : -x ≤ t_seq n := hn
      let r : ℝ≥0 := ⟨x + t_seq n, by linarith⟩
      have hr1 : (x + (τ₁ : ℝ) + t_seq n).toNNReal = r + τ₁ := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by linarith [τ₁.coe_nonneg])]
        change x + (τ₁ : ℝ) + t_seq n = (x + t_seq n) + (τ₁ : ℝ)
        ring
      have hr2 : (x + (τ₂ : ℝ) + t_seq n).toNNReal = r + τ₂ := by
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by linarith [τ₂.coe_nonneg])]
        change x + (τ₂ : ℝ) + t_seq n = (x + t_seq n) + (τ₂ : ℝ)
        ring
      rw [hr1, hr2]
      exact BoundedContinuousFunction.dist_coe_le_dist
        (f := BoundedContinuousFunction.shiftNonneg τ₁ u)
        (g := BoundedContinuousFunction.shiftNonneg τ₂ u) r
    have hper_ex : ∃ ω > 0, Function.Periodic (⇑vb) ω :=
      ((bochner_periodic_tfae vb).out 2 1).1 hcomp_v
    obtain ⟨ω_real, hω_real, hper_vb⟩ := hper_ex
    let ω : ℝ≥0 := ⟨ω_real, hω_real.le⟩
    have hω_pos : 0 < ω := NNReal.coe_pos.1 hω_real
    obtain ⟨_, ⟨t₀, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
      hK.isSeqCompact (fun n : ℕ ↦ Set.mem_range_self (s_seq n))
    have hu_eq_v : ∀ x : ℝ≥0, u (x + t₀) = v (x : ℝ) := by
      intro x
      have hlim_u : Filter.Tendsto (fun n : ℕ ↦ u (x + s_seq (φ n)))
          Filter.atTop (𝓝 (u (x + t₀))) :=
        (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp
          hφ_lim
      have hlim_v : Filter.Tendsto (fun n : ℕ ↦ u (x + s_seq (φ n)))
          Filter.atTop (𝓝 (v (x : ℝ))) := by
        refine ((hu_lim (x : ℝ)).comp hφ_mono.tendsto_atTop).congr' ?_
        filter_upwards [ht_top.comp hφ_mono.tendsto_atTop (Filter.eventually_ge_atTop (0 : ℝ))]
          with n hn
        dsimp only [Function.comp_apply]
        have hn' : 0 ≤ t_seq (φ n) := hn
        congr 1
        rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ hn',
          Real.coe_toNNReal _ (by linarith [x.coe_nonneg])]
      exact tendsto_nhds_unique hlim_u hlim_v
    refine ⟨ω, hω_pos, t₀, fun t ht ↦ ?_⟩
    let x : ℝ≥0 := t - t₀
    have hxt : x + t₀ = t := tsub_add_cancel_of_le ht
    calc
      u (t + ω) = u ((x + ω) + t₀) := by rw [← hxt]; ring_nf
      _ = v (((x + ω : ℝ≥0) : ℝ)) := hu_eq_v (x + ω)
      _ = v ((x : ℝ) + (ω : ℝ)) := by rw [NNReal.coe_add]
      _ = v (x : ℝ) := hper_vb (x : ℝ)
      _ = u (x + t₀) := (hu_eq_v x).symm
      _ = u t := by rw [hxt]

end PeriodicCompactness

/-! ### 8. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The translation orbit of `Real.cos` has compact closure in `ℝ →ᵇ ℝ` by Bochner's
criterion. -/
theorem isCompact_closure_range_shift_cos :
    IsCompact (closure (Set.range fun τ : ℝ ↦
      BoundedContinuousFunction.shift τ isAlmostPeriodic_cos.toBoundedContinuousFunction)) :=
  (bochner_almostPeriodic_iff isAlmostPeriodic_cos.toBoundedContinuousFunction).1
    isAlmostPeriodic_cos

/-- The translation orbit of `Real.cos` is compact in `ℝ →ᵇ ℝ` by Haraux's periodic
compactness criterion. -/
theorem isCompact_range_shift_cos :
    IsCompact (Set.range fun τ : ℝ ↦
      BoundedContinuousFunction.shift τ isAlmostPeriodic_cos.toBoundedContinuousFunction) :=
  (haraux_periodic_iff isAlmostPeriodic_cos.toBoundedContinuousFunction).1
    ⟨2 * Real.pi, Real.two_pi_pos, Real.cos_periodic⟩

/-- The forward translation orbit of `t ↦ Real.cos t + 1 / (t + 1)` has compact closure in
`ℝ≥0 →ᵇ ℝ` by the Ruess–Summers criterion. -/
theorem isCompact_closure_range_shiftNonneg_cos_add_inv :
    IsCompact (closure (Set.range fun τ : ℝ≥0 ↦
      BoundedContinuousFunction.shiftNonneg τ
        isAsymptoticallyAlmostPeriodic_cos_add_inv.toBoundedContinuousFunction)) :=
  (ruessSummers_asymptoticallyAlmostPeriodic_iff _).1
    isAsymptoticallyAlmostPeriodic_cos_add_inv

/-- Eventually periodic witness on `ℝ≥0`: clamping `t ↦ max 0 (1 - t)` is `1`-periodic on
`[1, ∞)`, so its forward translation orbit is compact in `ℝ≥0 →ᵇ ℝ`. -/
theorem isCompact_range_shiftNonneg_eventuallyPeriodic :
    IsCompact (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ
      { toFun := fun t : ℝ≥0 ↦ max (0 : ℝ) (1 - (t : ℝ))
        continuous_toFun := continuous_const.max (continuous_const.sub NNReal.continuous_coe)
        map_bounded' := ⟨1, fun t₁ t₂ ↦ by
          rw [Real.dist_eq, abs_sub_le_iff]
          constructor <;> linarith [le_max_left (0 : ℝ) (1 - (t₁ : ℝ)),
            le_max_left (0 : ℝ) (1 - (t₂ : ℝ)),
            max_le zero_le_one (sub_le_self (1 : ℝ) t₁.coe_nonneg),
            max_le zero_le_one (sub_le_self (1 : ℝ) t₂.coe_nonneg)]⟩ }) := by
  refine (bochner_eventuallyPeriodic_iff _).1 ⟨1, zero_lt_one, 1, fun t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 ht
  simp [max_eq_left (by linarith : (1 : ℝ) - (t : ℝ) ≤ 0)]

end Witnesses
