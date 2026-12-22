module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton
public import PaperLib.Probability.JumpDirichletHeatKernel.StableStrongMarkov
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Canonical First Exit Times, Exhaustion Limits, and Discrete-Skeleton Laws

This module defines the canonical first exit time `ProbabilityTheory.stableExitTime` for the
isotropic $\alpha$-stable (and Brownian, $\alpha = 2$) path process via compact-closure
exhaustions and rational exit times, and establishes its stopping-time measurability,
almost-sure identification with the pathwise first hitting time of $D^c$, exterior exit location,
finiteness on bounded domains, translation-invariance small-time tail bounds, killed Markov
identity, discrete-chain probability formula, and symmetric killed discrete-skeleton law.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Function

namespace ProbabilityTheory

@[expose] public section

section CanonicalExhaustion

/-- Canonical open bounded compact-closure exhaustion of a set $D \subseteq \mathbb{R}^d$. -/
noncomputable def canonExh {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  if D = Set.univ then Metric.ball 0 ((i : ℝ) + 1)
  else {x | ‖x‖ < (i : ℝ) + 1 ∧ 1 / ((i : ℝ) + 1) < Metric.infDist x Dᶜ}

/-- Definitional unfolding of `canonExh`. -/
lemma canonExh_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    canonExh D i =
      if D = Set.univ then Metric.ball 0 ((i : ℝ) + 1)
      else {x | ‖x‖ < (i : ℝ) + 1 ∧ 1 / ((i : ℝ) + 1) < Metric.infDist x Dᶜ} := rfl

lemma canonExh_isOpen {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    IsOpen (canonExh D i) := by
  rw [canonExh_def]
  split_ifs
  · exact Metric.isOpen_ball
  · exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt Dᶜ))

lemma canonExh_isBounded {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    Bornology.IsBounded (canonExh D i) := by
  rw [canonExh_def]
  split_ifs
  · exact Metric.isBounded_ball
  · refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := (i : ℝ) + 1)).subset fun x hx ↦ ?_
    simpa [Metric.mem_ball, dist_zero_right] using hx.1

lemma canonExh_subset {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (i : ℕ) :
    canonExh D i ⊆ D := by
  rw [canonExh_def]
  split_ifs with h
  · rw [h]; exact Set.subset_univ _
  · have hne : Dᶜ.Nonempty := Set.nonempty_compl.mpr h
    intro x hx
    have hpos : 0 < Metric.infDist x Dᶜ := lt_trans (by positivity) hx.2
    have hnot : x ∉ Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).mpr hpos
    exact not_not.mp hnot

lemma canonExh_closure_subset {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    closure (canonExh D i) ⊆ canonExh D (i + 1) := by
  rw [canonExh_def, canonExh_def]
  split_ifs
  · exact (Metric.closure_ball_subset_closedBall).trans
      (Metric.closedBall_subset_ball (by push_cast; linarith))
  · let K : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ‖x‖ ≤ (i : ℝ) + 1 ∧ 1 / ((i : ℝ) + 1) ≤ Metric.infDist x Dᶜ}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ))
    have hsub : {x : EuclideanSpace ℝ (Fin d) |
        ‖x‖ < (i : ℝ) + 1 ∧ 1 / ((i : ℝ) + 1) < Metric.infDist x Dᶜ} ⊆ K :=
      fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    refine (closure_minimal hsub hK_closed).trans fun x hx ↦ ⟨?_, ?_⟩
    · have h1 : (i : ℝ) + 1 < ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact lt_of_le_of_lt hx.1 h1
    · have hpos1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hlt : (i : ℝ) + 1 < ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hdiv : 1 / (((i + 1 : ℕ) : ℝ) + 1) < 1 / ((i : ℝ) + 1) :=
        one_div_lt_one_div_of_lt hpos1 hlt
      exact lt_of_lt_of_le hdiv hx.2

lemma iUnion_canonExh {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    (⋃ i : ℕ, canonExh D i) = D := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ canonExh_subset hD i) fun x hx ↦ ?_
  rw [Set.mem_iUnion]
  by_cases huniv : D = Set.univ
  · obtain ⟨i, hi⟩ := exists_nat_gt ‖x‖
    refine ⟨i, ?_⟩
    rw [canonExh_def]
    simp only [huniv, ↓reduceIte]
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hi (by linarith)
  · have hne : Dᶜ.Nonempty := Set.nonempty_compl.mpr huniv
    have hpos : 0 < Metric.infDist x Dᶜ :=
      (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hx)
    obtain ⟨i, hi⟩ := exists_nat_gt (max ‖x‖ (1 / Metric.infDist x Dᶜ))
    refine ⟨i, ?_⟩
    rw [canonExh_def]
    simp only [huniv, ↓reduceIte]
    refine ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hi (by linarith)), ?_⟩
    have hinv : 1 / Metric.infDist x Dᶜ < (i : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hi (by linarith))
    rw [div_lt_iff₀ hpos] at hinv
    rw [div_lt_iff₀ (by positivity)]
    linarith

end CanonicalExhaustion

section ExitTimes

/-- Pathwise first exit time $\inf \{s \ge 0 : X_s(\omega) \notin D\} \in [0, \infty]$. -/
noncomputable def trueExitTime (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ stablePathEval d α s ω ∉ D}

/-- Rational-time first exit time $\inf \{q \in \mathbb{Q}_{\ge 0} : X_q(\omega) \notin U\}$. -/
noncomputable def ratExitTime (d : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : ℝ≥0∞ :=
  ⨅ (q : ℚ) (_ : 0 ≤ q) (_ : stablePathEval d α (q : ℝ) ω ∉ U), ENNReal.ofReal (q : ℝ)

/-- Canonical measurable first exit time `stableExitTime d α D` for open sets $D \subseteq
\mathbb{R}^d$, extended by $0$ on non-open sets. -/
noncomputable def stableExitTime (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : ℝ≥0∞ :=
  @ite _ (IsOpen D) (Classical.propDecidable _) (⨆ i : ℕ, ratExitTime d α (canonExh D i) ω) 0

/-- Definitional unfolding of `trueExitTime`. -/
lemma trueExitTime_def (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) :
    trueExitTime d α D ω =
      sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ stablePathEval d α s ω ∉ D} := rfl

/-- Definitional unfolding of `ratExitTime`. -/
lemma ratExitTime_def (d : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) :
    ratExitTime d α U ω =
      ⨅ (q : ℚ) (_ : 0 ≤ q) (_ : stablePathEval d α (q : ℝ) ω ∉ U), ENNReal.ofReal (q : ℝ) := rfl

/-- Evaluation of `stableExitTime` on an open set $D$. -/
@[simp]
lemma stableExitTime_of_isOpen (d : ℕ) (α : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (ω : StablePathSpace d) :
    stableExitTime d α D ω = ⨆ i : ℕ, ratExitTime d α (canonExh D i) ω := by
  classical
  simp [stableExitTime, hD]

@[simp]
lemma stableExitTime_of_not_isOpen (d : ℕ) (α : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ¬ IsOpen D) : stableExitTime d α D = 0 := by
  classical
  ext ω; simp [stableExitTime, hD]

lemma isStableStoppingTime_ratExitTime (d : ℕ) (α : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) : IsStableStoppingTime d α (ratExitTime d α U) := by
  intro s hs
  have heq : {ω | ratExitTime d α U ω < ENNReal.ofReal s} =
      ⋃ (q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < s}), {ω | stablePathEval d α (q.val : ℝ) ω ∉ U} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro hlt
      change ratExitTime d α U ω < ENNReal.ofReal s at hlt
      rw [ratExitTime_def] at hlt
      simp only [iInf_lt_iff] at hlt
      obtain ⟨q, hq0, hnot, hqlt⟩ := hlt
      have hqr : (q : ℝ) < s := (ENNReal.ofReal_lt_ofReal_iff hs).mp hqlt
      exact ⟨⟨q, hq0, hqr⟩, hnot⟩
    · rintro ⟨⟨q, hq0, hqr⟩, hnot⟩
      change ratExitTime d α U ω < ENNReal.ofReal s
      rw [ratExitTime_def]
      refine lt_of_le_of_lt (iInf_le_of_le q (iInf_le_of_le hq0 (iInf_le_of_le hnot le_rfl))) ?_
      exact (ENNReal.ofReal_lt_ofReal_iff hs).mpr hqr
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    measurable_stablePathEval_filtration d α
        (Rat.cast_nonneg.mpr q.property.1) q.property.2.le hU.compl

lemma isStableStoppingTime_stableExitTime (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsStableStoppingTime d α (stableExitTime d α D) := by
  by_cases hD : IsOpen D
  · have heq : stableExitTime d α D = fun ω ↦ ⨆ i : ℕ, ratExitTime d α (canonExh D i) ω := by
      ext ω; exact stableExitTime_of_isOpen d α hD ω
    rw [heq]
    exact IsStableStoppingTime.iSup fun i ↦
      isStableStoppingTime_ratExitTime d α (canonExh_isOpen D i).measurableSet
  · intro s hs
    have heq : {ω | stableExitTime d α D ω < ENNReal.ofReal s} = Set.univ := by
      ext ω
      simp [stableExitTime_of_not_isOpen d α hD, ENNReal.ofReal_pos.mpr hs]
    rw [heq]
    exact MeasurableSet.univ

theorem measurable_stableExitTime (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (stableExitTime d α D) :=
  (isStableStoppingTime_stableExitTime d α D).measurable

lemma trueExitTime_le_ratExitTime (d : ℕ) (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : trueExitTime d α U ω ≤ ratExitTime d α U ω := by
  rw [ratExitTime_def]
  refine le_iInf fun q ↦ le_iInf fun hq ↦ le_iInf fun hnot ↦ ?_
  exact sInf_le ⟨(q : ℝ), Rat.cast_nonneg.mpr hq, rfl, hnot⟩

lemma ratExitTime_le_trueExitTime_of_closure_subset (d : ℕ) (α : ℝ)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hUV : closure U ⊆ V) (ω : StablePathSpace d) :
    ratExitTime d α U ω ≤ trueExitTime d α V ω := by
  rw [trueExitTime_def]
  refine le_sInf ?_
  rintro r ⟨s, hs, rfl, hnotV⟩
  have hnotCl : stablePathEval d α s ω ∈ (closure U)ᶜ := fun hcl ↦ hnotV (hUV hcl)
  have hrc := (continuousWithinAt_stablePathEval d α ω hs).tendsto
    (isClosed_closure.isOpen_compl.mem_nhds hnotCl)
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
  obtain ⟨δ, hδ, hball⟩ := hrc
  have hle_eps : ∀ ε : ℝ, 0 < ε → ratExitTime d α U ω ≤ ENNReal.ofReal (s + ε) := by
    intro ε hε
    obtain ⟨q, hsq, hqlt⟩ := exists_rat_btwn (lt_add_of_pos_right s (lt_min hδ hε))
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans hs hsq.le
    have hq_mem : (q : ℝ) ∈ Metric.ball s δ ∩ Ici s := by
      refine ⟨?_, hsq.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]
      linarith [min_le_left δ ε]
    have hnotU : stablePathEval d α (q : ℝ) ω ∉ U := fun hU ↦
      hball hq_mem (subset_closure hU)
    rw [ratExitTime_def]
    refine le_trans (iInf_le_of_le q (iInf_le_of_le hq0 (iInf_le_of_le hnotU le_rfl))) ?_
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ ε])
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal s)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hle_eps _ (by positivity))

lemma ratExitTime_eval_notMem (d : ℕ) (α : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {ω : StablePathSpace d} (hlt : ratExitTime d α U ω < ⊤) :
    stablePathEval d α (ratExitTime d α U ω).toReal ω ∉ U := by
  intro hmem
  set t₀ : ℝ := (ratExitTime d α U ω).toReal
  have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hrc := (continuousWithinAt_stablePathEval d α ω ht₀).tendsto (hU.mem_nhds hmem)
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
  obtain ⟨δ, hδ, hball⟩ := hrc
  have hlt_δ : ratExitTime d α U ω < ENNReal.ofReal (t₀ + δ) := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right t₀ hδ)
  rw [ratExitTime_def] at hlt_δ
  simp only [iInf_lt_iff] at hlt_δ
  obtain ⟨q, hq0, hnotU, hqlt⟩ := hlt_δ
  have hqr_lt : (q : ℝ) < t₀ + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hqlt
  have hqr_ge : t₀ ≤ (q : ℝ) := by
    have hle : ENNReal.ofReal t₀ ≤ ENNReal.ofReal (q : ℝ) := by
      rw [ENNReal.ofReal_toReal hlt.ne, ratExitTime_def]
      exact iInf_le_of_le q (iInf_le_of_le hq0 (iInf_le_of_le hnotU le_rfl))
    exact (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr hq0)).mp hle
  have hq_mem : (q : ℝ) ∈ Metric.ball t₀ δ ∩ Ici t₀ := by
    refine ⟨?_, hqr_ge⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqr_ge)]
    linarith
  exact hnotU (hball hq_mem)

lemma ratExitTime_mono (d : ℕ) (α : ℝ) {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : U₁ ⊆ U₂) (ω : StablePathSpace d) :
    ratExitTime d α U₁ ω ≤ ratExitTime d α U₂ ω := by
  rw [ratExitTime_def, ratExitTime_def]
  exact le_iInf fun q ↦ le_iInf fun hq ↦ le_iInf fun hnot ↦
    iInf_le_of_le q (iInf_le_of_le hq (iInf_le_of_le (fun h ↦ hnot (hsub h)) le_rfl))

/-- For every open compact-closure exhaustion $U_i \nearrow D$, $\sup_i \tau^{\mathbb{Q}}_{U_i}$
equals `trueExitTime d α D` almost surely and exits $D$ whenever finite. -/
theorem iSup_ratExitTime_ae_eq_trueExitTime {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (U : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hU_open : ∀ i, IsOpen (U i)) (hU_cl : ∀ i, closure (U i) ⊆ U (i + 1))
    (hU_sub : ∀ i, U i ⊆ D) (hU_union : (⋃ i, U i) = D) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x),
      (⨆ i, ratExitTime d α (U i) ω) = trueExitTime d α D ω ∧
      ((⨆ i, ratExitTime d α (U i) ω) < ⊤ →
        stablePathEval d α (⨆ i, ratExitTime d α (U i) ω).toReal ω ∉ D) := by
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun i ↦ subset_closure.trans (hU_cl i)
  have hσ_stop : ∀ i, IsStableStoppingTime d α (ratExitTime d α (U i)) := fun i ↦
    isStableStoppingTime_ratExitTime d α (hU_open i).measurableSet
  have hσ_mono : ∀ ω, Monotone (fun i ↦ ratExitTime d α (U i) ω) := fun ω a b hab ↦
    ratExitTime_mono d α (hU_mono hab) ω
  filter_upwards [stablePathEval_quasiLeftContinuous hα0 hα2 hσ_stop hσ_mono x] with ω hqlc
  have hle : (⨆ i, ratExitTime d α (U i) ω) ≤ trueExitTime d α D ω :=
    iSup_le fun i ↦ ratExitTime_le_trueExitTime_of_closure_subset d α
      ((hU_cl i).trans (hU_sub (i + 1))) ω
  have hnot : (⨆ i, ratExitTime d α (U i) ω) < ⊤ →
      stablePathEval d α (⨆ i, ratExitTime d α (U i) ω).toReal ω ∉ D := by
    intro hlt hmem
    rw [← hU_union, Set.mem_iUnion] at hmem
    obtain ⟨i₀, hi₀⟩ := hmem
    have hev := (hqlc hlt).eventually ((hU_open i₀).mem_nhds hi₀)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let i : ℕ := max i₀ N
    have hi_mem : stablePathEval d α (ratExitTime d α (U i) ω).toReal ω ∈ U i :=
      hU_mono (le_max_left i₀ N) (hN i (le_max_right i₀ N))
    have hi_lt : ratExitTime d α (U i) ω < ⊤ :=
      lt_of_le_of_lt (le_iSup (fun j ↦ ratExitTime d α (U j) ω) i) hlt
    exact ratExitTime_eval_notMem d α (hU_open i) hi_lt hi_mem
  refine ⟨le_antisymm hle ?_, hnot⟩
  by_cases htop : (⨆ i, ratExitTime d α (U i) ω) = ⊤
  · rw [htop] at hle ⊢; exact le_top
  · have hlt : (⨆ i, ratExitTime d α (U i) ω) < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [trueExitTime_def]
    refine le_trans (sInf_le ⟨(⨆ i, ratExitTime d α (U i) ω).toReal,
      ENNReal.toReal_nonneg, rfl, hnot hlt⟩) ?_
    rw [ENNReal.ofReal_toReal htop]

/-- Almost-sure identification of `stableExitTime` with `trueExitTime` on every open set $D$. -/
theorem stableExitTime_ae_eq_trueExitTime {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), stableExitTime d α D ω = trueExitTime d α D ω := by
  filter_upwards [iSup_ratExitTime_ae_eq_trueExitTime hα0 hα2 (canonExh D)
    (canonExh_isOpen D) (canonExh_closure_subset D) (fun i ↦ canonExh_subset hD i)
    (iUnion_canonExh hD) x] with ω hω
  rw [stableExitTime_of_isOpen d α hD]
  exact hω.1

/-- Whenever `stableExitTime d α D` is finite, the process lies in $D^c$ at exit time almost
surely. -/
theorem stableExitTime_ae_eval_notMem {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x),
      stableExitTime d α D ω < ⊤ →
        stablePathEval d α (stableExitTime d α D ω).toReal ω ∉ D := by
  filter_upwards [iSup_ratExitTime_ae_eq_trueExitTime hα0 hα2 (canonExh D)
    (canonExh_isOpen D) (canonExh_closure_subset D) (fun i ↦ canonExh_subset hD i)
    (iUnion_canonExh hD) x] with ω hω
  rw [stableExitTime_of_isOpen d α hD]
  exact hω.2

/-- Almost-sure monotonicity of `stableExitTime` along open compact-closure exhaustions. -/
theorem stableExitTime_exhaustion_ae {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hU_open : ∀ i, IsOpen (U i)) (hU_cl : ∀ i, closure (U i) ⊆ U (i + 1))
    (hU_sub : ∀ i, U i ⊆ D) (hU_union : (⋃ i, U i) = D) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x),
      (⨆ i, stableExitTime d α (U i) ω) = stableExitTime d α D ω := by
  have hall : ∀ᵐ ω ∂(stablePathMeasure d α x),
      ∀ i, stableExitTime d α (U i) ω = trueExitTime d α (U i) ω :=
    ae_all_iff.mpr fun i ↦ stableExitTime_ae_eq_trueExitTime hα0 hα2 (hU_open i) x
  filter_upwards [hall, stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x,
    iSup_ratExitTime_ae_eq_trueExitTime hα0 hα2 U hU_open hU_cl hU_sub hU_union x] with
    ω hUi hDω hsup
  rw [hDω, ← hsup.1]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    rw [hUi i]
    exact le_trans (trueExitTime_le_ratExitTime d α (U i) ω)
      (le_iSup (fun j ↦ ratExitTime d α (U j) ω) i)
  · refine iSup_le fun i ↦ ?_
    refine le_trans (ratExitTime_le_trueExitTime_of_closure_subset d α (hU_cl i) ω) ?_
    rw [← hUi (i + 1)]
    exact le_iSup (fun j ↦ stableExitTime d α (U j) ω) (i + 1)

lemma stableExitTime_ae_mono {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) (x : EuclideanSpace ℝ (Fin d)) :
    stableExitTime d α D₁ ≤ᵐ[stablePathMeasure d α x] stableExitTime d α D₂ := by
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD₁ x,
    stableExitTime_ae_eq_trueExitTime hα0 hα2 hD₂ x] with ω h₁ h₂
  rw [h₁, h₂, trueExitTime_def, trueExitTime_def]
  exact sInf_le_sInf fun r ⟨s, hs, hr, hnot⟩ ↦ ⟨s, hs, hr, fun hmem ↦ hnot (hsub hmem)⟩

lemma stableExitTime_univ_ae {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), stableExitTime d α Set.univ ω = ⊤ := by
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 isOpen_univ x] with ω hω
  rw [hω, trueExitTime_def]
  have hemp : {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧
      stablePathEval d α s ω ∉ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))} = ∅ := by
    ext r; simp
  rw [hemp, sInf_empty]

lemma stableExitTime_eq_zero_of_notMem_ae {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ D) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), stableExitTime d α D ω = 0 := by
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x,
    stablePathEval_zero_ae hα0 hα2 x] with ω hω h0
  rw [hω, ← nonpos_iff_eq_zero, trueExitTime_def]
  exact sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, by rwa [h0]⟩

lemma stableExitTime_pos_of_mem_ae {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), 0 < stableExitTime d α D ω := by
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x,
    stablePathEval_zero_ae hα0 hα2 x] with ω hω h0
  rw [hω, trueExitTime_def]
  have hrc := (continuousWithinAt_stablePathEval d α ω le_rfl).tendsto (hD.mem_nhds (by rwa [h0]))
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
  obtain ⟨δ, hδ, hball⟩ := hrc
  have hle : ENNReal.ofReal δ ≤ sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧
      stablePathEval d α s ω ∉ D} := by
    refine le_sInf ?_
    rintro r ⟨s, hs, rfl, hnot⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    rw [not_le] at hlt
    have hs_mem : s ∈ Metric.ball 0 δ ∩ Ici 0 := by
      refine ⟨?_, hs⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs]
      exact hlt
    exact hnot (hball hs_mem)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hle

end ExitTimes

section BoundedFinitenessAndTranslation

private lemma stablePathMeasure_map_shift (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α 0).map (fun ω : StablePathSpace d ↦ (ω.1 + x, ω.2)) =
      stablePathMeasure d α x := by
  have hm_shift : Measurable (fun ω : StablePathSpace d ↦ (ω.1 + x, ω.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  rw [stablePathMeasure_def, stablePathMeasure_def]
  set μ0 : Measure ((Fin d → C(ℝ≥0, ℝ)) × (ℚ → ℝ)) :=
    (wienerMeasureD d).prod (if α < 2 then stableSubPathLaw α else Measure.dirac 0)
  have hμ0 : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; split_ifs <;> infer_instance
  ext S hS
  rw [Measure.map_apply hm_shift hS, Measure.prod_apply (hm_shift hS), Measure.prod_apply hS,
    lintegral_dirac, lintegral_dirac]
  congr 1
  ext q
  simp

private lemma stablePathEval_shift (d : ℕ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) (ω : StablePathSpace d) :
    stablePathEval d α t (ω.1 + x, ω.2) = stablePathEval d α t ω + x := by
  by_cases hα : α = 2
  · subst hα
    rw [stablePathEval_two_of_nonneg d ht, stablePathEval_two_of_nonneg d ht]
    dsimp only; abel
  · rw [stablePathEval_of_ne_two_of_nonneg d hα ht, stablePathEval_of_ne_two_of_nonneg d hα ht]
    dsimp only; abel

/-- Translation-invariance small-time exit tail comparison against an inscribed ball. -/
theorem stablePathMeasure_exitTime_le_of_ball_subset {d : ℕ} {α r ε : ℝ} (hα0 : 0 < α)
    (hα2 : α ≤ 2) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hball : Metric.ball x r ⊆ D) :
    (stablePathMeasure d α x).real {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε} ≤
      (stablePathMeasure d α 0).real
        {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} := by
  have hm_shift : Measurable (fun ω : StablePathSpace d ↦ (ω.1 + x, ω.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hRHS_ae : (stablePathMeasure d α 0).real
        {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} =
      (stablePathMeasure d α 0).real
        {ω | trueExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} := by
    refine measureReal_congr ?_
    filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 Metric.isOpen_ball 0] with ω hω
    rw [hω]
  have hS_meas : MeasurableSet {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε} :=
    measurableSet_le (measurable_stableExitTime d α D) measurable_const
  have hmap_eq : (stablePathMeasure d α x).real {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε} =
      (stablePathMeasure d α 0).real
        ((fun ω : StablePathSpace d ↦ (ω.1 + x, ω.2)) ⁻¹'
          {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε}) := by
    rw [← stablePathMeasure_map_shift d α x, Measure.real, Measure.map_apply hm_shift hS_meas,
      Measure.real]
  have hae_shift : ∀ᵐ ω ∂(stablePathMeasure d α 0),
      stableExitTime d α D (ω.1 + x, ω.2) = trueExitTime d α D (ω.1 + x, ω.2) := by
    have h1 := stableExitTime_ae_eq_trueExitTime (d := d) hα0 hα2 hD x
    rw [← stablePathMeasure_map_shift d α x] at h1
    exact ae_of_ae_map hm_shift.aemeasurable h1
  have hshift_le : ∀ ω : StablePathSpace d,
      trueExitTime d α (Metric.ball 0 r) ω ≤ trueExitTime d α D (ω.1 + x, ω.2) := by
    intro ω
    rw [trueExitTime_def, trueExitTime_def]
    refine sInf_le_sInf ?_
    rintro u ⟨s, hs, rfl, hnotD⟩
    refine ⟨s, hs, rfl, fun hmem ↦ hnotD (hball ?_)⟩
    rw [stablePathEval_shift d α hs x ω, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  rw [hmap_eq, hRHS_ae]
  have hpre_ae : (stablePathMeasure d α 0).real
        ((fun ω : StablePathSpace d ↦ (ω.1 + x, ω.2)) ⁻¹'
          {ω | stableExitTime d α D ω ≤ ENNReal.ofReal ε}) =
      (stablePathMeasure d α 0).real
        {ω | trueExitTime d α D (ω.1 + x, ω.2) ≤ ENNReal.ofReal ε} := by
    refine measureReal_congr ?_
    filter_upwards [hae_shift] with ω hω
    change (stableExitTime d α D (ω.1 + x, ω.2) ≤ ENNReal.ofReal ε) ↔
      (trueExitTime d α D (ω.1 + x, ω.2) ≤ ENNReal.ofReal ε)
    rw [hω]
  rw [hpre_ae]
  exact measureReal_mono fun ω hω ↦ le_trans (hshift_le ω) hω

/-- Small-time ball exit probability vanishes as $\varepsilon \downarrow 0$. -/
theorem exists_small_ball_exitTime_le {d : ℕ} {α r η : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hr : 0 < r) (hη : 0 < η) :
    ∃ ε > 0, (stablePathMeasure d α 0).real
      {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal ε} < η := by
  let μ := stablePathMeasure d α 0
  let S : ℕ → Set (StablePathSpace d) := fun n ↦
    {ω | stableExitTime d α (Metric.ball 0 r) ω ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))}
  have hanti : Antitone S := by
    intro m n hmn ω hω
    refine le_trans hω (ENNReal.ofReal_le_ofReal ?_)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hmeas : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le (measurable_stableExitTime d α _) measurable_const
  have hinter : (⋂ n, S n) = {ω | stableExitTime d α (Metric.ball 0 r) ω = 0} := by
    ext ω
    simp only [Set.mem_iInter, S]
    constructor
    · intro h
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall h)) bot_le
    · intro h0 n
      change stableExitTime d α (Metric.ball 0 r) ω ≤ _
      rw [h0]; exact bot_le
  have hzero : μ (⋂ n, S n) = 0 := by
    rw [hinter]
    have hpos := stableExitTime_pos_of_mem_ae hα0 hα2 Metric.isOpen_ball
      (Metric.mem_ball_self hr : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 r)
    rw [ae_iff] at hpos
    have hsub : {ω | stableExitTime d α (Metric.ball 0 r) ω = 0} ⊆
        {ω | ¬ 0 < stableExitTime d α (Metric.ball 0 r) ω} := fun ω hω ↦ by
      change ¬ 0 < stableExitTime d α (Metric.ball 0 r) ω
      rw [hω]; exact lt_irrefl 0
    exact measure_mono_null hsub hpos
  have htend : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
    rw [hzero] at h1
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- Almost-sure finiteness of `stableExitTime d α D` for every bounded open set $D$ when $d \ge 1$.
-/
theorem stableExitTime_lt_top_ae {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), stableExitTime d α D ω < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hD_sub : D ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let c : ℝ := ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R),
    isotropicStableKernel d α 1 0 y
  have hc_nn : 0 ≤ c := setIntegral_isotropicStableKernel_nonneg α 1 _ 0
  have hc_lt_one : c < 1 := by
    let z₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if j = ⟨0, hd⟩ then 2 * R + 2 else 0)
    have hz₀_norm : ‖z₀‖ = 2 * R + 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin d, ‖z₀ j‖ ^ 2 = (2 * R + 2) ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [z₀, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * R + 2)]
        · intro j _ hj; simp [z₀, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.sqrt_sq (by linarith)]
    have hball_sub : Metric.ball z₀ 1 ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R))ᶜ := by
      intro y hy hmem
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Metric.mem_ball, dist_zero_right] at hmem
      have htri : ‖z₀‖ ≤ ‖y - z₀‖ + ‖y‖ := by
        have := norm_add_le (z₀ - y) y
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      linarith
    have hint1 : Integrable (fun y ↦ isotropicStableKernel d α 1 0 y) volume :=
      integrable_isotropicStableKernel hα0 hα2 zero_lt_one 0
    have hpos_ball : 0 < ∫ y in Metric.ball z₀ 1, isotropicStableKernel d α 1 0 y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α 1 0 y) hint1.integrableOn]
      have hsupp : Function.support (fun y ↦ isotropicStableKernel d α 1 0 y) = Set.univ := by
        ext y; simp [(isotropicStableKernel_pos hα0 hα2 zero_lt_one 0 y).ne']
      rw [hsupp, Set.univ_inter]
      exact Metric.measure_ball_pos volume z₀ zero_lt_one
    have hcompl_pos : 0 < ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R))ᶜ,
        isotropicStableKernel d α 1 0 y :=
      lt_of_lt_of_le hpos_ball (setIntegral_mono_set hint1.integrableOn
        (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α 1 0 y) hball_sub.eventuallySubset)
    have hsum_eq : c + ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R))ᶜ,
        isotropicStableKernel d α 1 0 y = 1 := by
      rw [integral_add_compl Metric.isOpen_ball.measurableSet hint1,
        integral_isotropicStableKernel_eq_one hα0 hα2 zero_lt_one 0]
    linarith
  have hstep_le : ∀ z ∈ D, ∫ y in D, isotropicStableKernel d α 1 z y ≤ c := by
    intro z hz
    have hsub_ball : D ⊆ Metric.ball z (2 * R) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm]
      have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub hy
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub hz
      calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
        _ < 2 * R := by linarith
    have hintz := integrable_isotropicStableKernel hα0 hα2 zero_lt_one z
    have h1 : ∫ y in D, isotropicStableKernel d α 1 z y ≤
        ∫ y in Metric.ball z (2 * R), isotropicStableKernel d α 1 z y :=
      setIntegral_mono_set hintz.integrableOn
        (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α 1 z y) hsub_ball.eventuallySubset
    refine h1.trans_eq ?_
    dsimp only [c]
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y ↦ (Metric.ball z (2 * R)).indicator (fun y ↦ isotropicStableKernel d α 1 z y) y) z
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hmem_iff : y + z ∈ Metric.ball z (2 * R) ↔ y ∈ Metric.ball 0 (2 * R) := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hy : y ∈ Metric.ball 0 (2 * R)
    · rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy]
      simpa only [zero_add] using isotropicStableKernel_translate α 1 0 y z
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy]
  let A : ℕ → Set (StablePathSpace d) := fun n ↦
    {ω | ∀ j : Fin n, stablePathEval d α ((j : ℝ) + 1) ω ∈ D}
  have hprob_pow : ∀ n : ℕ, (stablePathMeasure d α x).real (A (n + 1)) ≤ c ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    | succ m ih =>
      have hset : A (m + 2) = {ω | (∀ j : Fin (m + 1),
          stablePathEval d α ((j : ℝ) + 1) ω ∈ D) ∧
          stablePathEval d α (((m : ℝ) + 1) + 1) ω ∈ D} := by
        ext ω
        change (∀ j : Fin (m + 2), stablePathEval d α ((j : ℝ) + 1) ω ∈ D) ↔ _
        constructor
        · intro h
          refine ⟨fun j ↦ by simpa [Fin.val_castSucc] using h j.castSucc, ?_⟩
          have hl := h (Fin.last (m + 1))
          simpa [Fin.val_last] using hl
        · rintro ⟨h1, h2⟩
          refine Fin.lastCases ?_ (fun j ↦ by simpa [Fin.val_castSucc] using h1 j)
          simpa [Fin.val_last] using h2
      rw [hset]
      have hcyl := stablePathMeasure_cylinder_markov (d := d) hα0 hα2 (m + 1)
        (fun j : Fin (m + 1) ↦ (j : ℝ) + 1) ((m : ℝ) + 1) 1 (by positivity) zero_lt_one
        (fun j ↦ by positivity)
        (fun j ↦ by
          have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
          have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
          linarith)
        (fun _ ↦ D) (fun _ ↦ hD.measurableSet) D hD.measurableSet x
      rw [hcyl]
      have hA_meas : MeasurableSet (A (m + 1)) := by
        have heq : A (m + 1) = ⋂ j : Fin (m + 1),
            stablePathEval d α ((j : ℝ) + 1) ⁻¹' D := by ext; simp [A]
        rw [heq]
        exact MeasurableSet.iInter fun j ↦ measurable_stablePathEval d α _ hD.measurableSet
      have hint_lhs : IntegrableOn (fun ω ↦ ∫ y in D,
            isotropicStableKernel d α 1 (stablePathEval d α ((m : ℝ) + 1) ω) y)
          (A (m + 1)) (stablePathMeasure d α x) := by
        refine (integrable_const (1 : ℝ)).integrableOn.mono'
          ((measurable_setIntegral_isotropicStableKernel (t := 1) (B := D) hα0 hα2).comp
            (measurable_stablePathEval d α ((m : ℝ) + 1))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (setIntegral_isotropicStableKernel_nonneg α 1 D _)]
        exact setIntegral_isotropicStableKernel_le_one hα0 hα2 zero_lt_one D _
      calc
        ∫ ω in A (m + 1), (∫ y in D,
            isotropicStableKernel d α 1 (stablePathEval d α ((m : ℝ) + 1) ω) y)
            ∂(stablePathMeasure d α x)
            ≤ ∫ _ in A (m + 1), c ∂(stablePathMeasure d α x) := by
          refine setIntegral_mono_on hint_lhs (integrable_const c).integrableOn hA_meas
            fun ω hω ↦ ?_
          have hlast : stablePathEval d α ((m : ℝ) + 1) ω ∈ D := hω (Fin.last m)
          exact hstep_le _ hlast
        _ = (stablePathMeasure d α x).real (A (m + 1)) * c := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ c ^ m * c := mul_le_mul_of_nonneg_right ih hc_nn
        _ = c ^ (m + 1) := by rw [pow_succ]
  have hsub_top : {ω | trueExitTime d α D ω = ⊤} ⊆ ⋂ n : ℕ, A (n + 1) := by
    intro ω hω
    rw [Set.mem_iInter]
    intro n j
    by_contra hnot
    have hle : trueExitTime d α D ω ≤ ENNReal.ofReal ((j : ℝ) + 1) :=
      sInf_le ⟨(j : ℝ) + 1, by positivity, rfl, hnot⟩
    rw [hω] at hle
    exact not_lt.mpr hle ENNReal.ofReal_lt_top
  have hnull_inter : (stablePathMeasure d α x).real (⋂ n : ℕ, A (n + 1)) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hpow_lim : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt_one
    exact ge_of_tendsto hpow_lim (Eventually.of_forall fun n ↦
      (measureReal_mono (Set.iInter_subset (fun k ↦ A (k + 1)) n)).trans (hprob_pow n))
  have hnull_top : (stablePathMeasure d α x) {ω | trueExitTime d α D ω = ⊤} = 0 := by
    have hmeas_inter : MeasurableSet (⋂ n : ℕ, A (n + 1)) := by
      refine MeasurableSet.iInter fun n ↦ ?_
      have heq : A (n + 1) = ⋂ j : Fin (n + 1),
          stablePathEval d α ((j : ℝ) + 1) ⁻¹' D := by ext; simp [A]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ measurable_stablePathEval d α _ hD.measurableSet
    have h0 : (stablePathMeasure d α x) (⋂ n : ℕ, A (n + 1)) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hnull_inter |>.resolve_right (measure_ne_top _ _)
    exact measure_mono_null hsub_top h0
  have hae_true : ∀ᵐ ω ∂(stablePathMeasure d α x), trueExitTime d α D ω < ⊤ := by
    rw [ae_iff]
    have heq : {ω | ¬ trueExitTime d α D ω < ⊤} = {ω | trueExitTime d α D ω = ⊤} := by
      ext ω; simp [lt_top_iff_ne_top]
    rw [heq]; exact hnull_top
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x, hae_true] with ω hω hlt
  rwa [hω]

end BoundedFinitenessAndTranslation

section KilledMarkov

private noncomputable def skelRatExit {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Option {q : ℚ // 0 ≤ q} → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : ξ (some q) ∉ U), ENNReal.ofReal (q.val : ℝ)

private noncomputable def skelExit {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : Option {q : ℚ // 0 ≤ q} → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ i : ℕ, skelRatExit (canonExh D i) ξ

private lemma measurable_skelRatExit {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) : Measurable (skelRatExit U) := by
  refine measurable_of_Iio fun r ↦ ?_
  have heq : skelRatExit U ⁻¹' Iio r =
      ⋃ (q : {q : ℚ // 0 ≤ q}),
        if ENNReal.ofReal (q.val : ℝ) < r then {ξ | ξ (some q) ∉ U} else ∅ := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, skelRatExit, iInf_lt_iff]
    constructor
    · rintro ⟨q, hnot, hlt⟩
      exact ⟨q, by simp [hlt, hnot]⟩
    · rintro ⟨q, hq⟩
      by_cases hlt : ENNReal.ofReal (q.val : ℝ) < r
      · simp only [hlt, ↓reduceIte] at hq
        exact ⟨q, hq, hlt⟩
      · simp [hlt] at hq
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs
  · exact (measurable_pi_apply (some q) :
      Measurable fun ξ : Option {q : ℚ // 0 ≤ q} → EuclideanSpace ℝ (Fin d) ↦ ξ (some q)) hU.compl
  · exact MeasurableSet.empty

private lemma measurable_skelExit {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (skelExit D) :=
  Measurable.iSup fun i ↦ measurable_skelRatExit (canonExh_isOpen D i).measurableSet

private noncomputable def shiftRatExit (d : ℕ) (α s : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : ℝ≥0∞ :=
  ENNReal.ofReal s +
    ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : stablePathEval d α (s + (q.val : ℝ)) ω ∉ U),
      ENNReal.ofReal (q.val : ℝ)

private noncomputable def trueShiftExit (d : ℕ) (α s : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (ω : StablePathSpace d) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ u : ℝ, s ≤ u ∧ r = ENNReal.ofReal u ∧ stablePathEval d α u ω ∉ D}

private lemma isStableStoppingTime_shiftRatExit (d : ℕ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) :
    IsStableStoppingTime d α (shiftRatExit d α s U) := by
  intro u hu
  by_cases hsu : s < u
  · have hrem : 0 < u - s := sub_pos.mpr hsu
    have heq : {ω | shiftRatExit d α s U ω < ENNReal.ofReal u} =
        ⋃ (q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < u - s}),
          {ω | stablePathEval d α (s + (q.val : ℝ)) ω ∉ U} := by
      have hu_eq : ENNReal.ofReal u = ENNReal.ofReal s + ENNReal.ofReal (u - s) := by
        rw [← ENNReal.ofReal_add hs hrem.le, add_sub_cancel]
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · intro hlt
        change shiftRatExit d α s U ω < ENNReal.ofReal u at hlt
        rw [shiftRatExit, hu_eq, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top] at hlt
        simp only [iInf_lt_iff] at hlt
        obtain ⟨q, hnot, hqlt⟩ := hlt
        exact ⟨⟨q.val, q.property, (ENNReal.ofReal_lt_ofReal_iff hrem).mp hqlt⟩, hnot⟩
      · rintro ⟨⟨q, hq0, hqr⟩, hnot⟩
        change shiftRatExit d α s U ω < ENNReal.ofReal u
        rw [shiftRatExit, hu_eq, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
        refine lt_of_le_of_lt (iInf_le_of_le ⟨q, hq0⟩ (iInf_le_of_le hnot le_rfl)) ?_
        exact (ENNReal.ofReal_lt_ofReal_iff hrem).mpr hqr
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦
      measurable_stablePathEval_filtration d α
        (add_nonneg hs (Rat.cast_nonneg.mpr q.property.1)) (by linarith [q.property.2]) hU.compl
  · have heq : {ω | shiftRatExit d α s U ω < ENNReal.ofReal u} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ shiftRatExit d α s U ω < ENNReal.ofReal u
      refine not_lt.mpr (le_trans (ENNReal.ofReal_le_ofReal (not_lt.mp hsu)) ?_)
      exact le_self_add
    rw [heq]; exact @MeasurableSet.empty _ (stableFiltration d α u)

private lemma shiftRatExit_le_trueShiftExit (d : ℕ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hUV : closure U ⊆ V) (ω : StablePathSpace d) :
    shiftRatExit d α s U ω ≤ trueShiftExit d α s V ω := by
  rw [trueShiftExit]
  refine le_sInf ?_
  rintro r ⟨u, hsu, rfl, hnotV⟩
  have hu0 : 0 ≤ u := le_trans hs hsu
  have hnotCl : stablePathEval d α u ω ∈ (closure U)ᶜ := fun hcl ↦ hnotV (hUV hcl)
  have hrc := (continuousWithinAt_stablePathEval d α ω hu0).tendsto
    (isClosed_closure.isOpen_compl.mem_nhds hnotCl)
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
  obtain ⟨δ, hδ, hball⟩ := hrc
  have hle_eps : ∀ ε : ℝ, 0 < ε → shiftRatExit d α s U ω ≤ ENNReal.ofReal (u + ε) := by
    intro ε hε
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (lt_add_of_pos_right (u - s) (lt_min hδ hε))
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans (sub_nonneg.mpr hsu) hqlo.le
    have hsq_mem : s + (q : ℝ) ∈ Metric.ball u δ ∩ Ici u := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left δ ε]
      · change u ≤ s + (q : ℝ); linarith
    have hnotU : stablePathEval d α (s + (q : ℝ)) ω ∉ U := fun hU ↦
      hball hsq_mem (subset_closure hU)
    rw [shiftRatExit]
    calc ENNReal.ofReal s +
          ⨅ (q : {q : ℚ // 0 ≤ q}) (_ : stablePathEval d α (s + (q.val : ℝ)) ω ∉ U),
            ENNReal.ofReal (q.val : ℝ)
        ≤ ENNReal.ofReal s + ENNReal.ofReal (q : ℝ) :=
          add_le_add le_rfl (iInf_le_of_le ⟨q, hq0⟩ (iInf_le_of_le hnotU le_rfl))
      _ = ENNReal.ofReal (s + (q : ℝ)) :=
          (ENNReal.ofReal_add hs (Rat.cast_nonneg.mpr hq0)).symm
      _ ≤ ENNReal.ofReal (u + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ ε])
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal u)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := u)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hle_eps _ (by positivity))

private lemma shiftRatExit_eval_notMem (d : ℕ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {ω : StablePathSpace d}
    (hlt : shiftRatExit d α s U ω < ⊤) :
    stablePathEval d α (shiftRatExit d α s U ω).toReal ω ∉ U := by
  intro hmem
  set t₀ : ℝ := (shiftRatExit d α s U ω).toReal
  have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hst₀ : s ≤ t₀ := by
    have h1 := ENNReal.toReal_mono hlt.ne (le_self_add : ENNReal.ofReal s ≤ shiftRatExit d α s U ω)
    rwa [ENNReal.toReal_ofReal hs] at h1
  have hrc := (continuousWithinAt_stablePathEval d α ω ht₀).tendsto (hU.mem_nhds hmem)
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hrc
  obtain ⟨δ, hδ, hball⟩ := hrc
  have hrem_pos : 0 < (t₀ - s) + δ := by linarith
  have hlt_δ : shiftRatExit d α s U ω < ENNReal.ofReal s + ENNReal.ofReal ((t₀ - s) + δ) := by
    rw [← ENNReal.ofReal_add hs hrem_pos.le, ← ENNReal.ofReal_toReal hlt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [shiftRatExit, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top] at hlt_δ
  simp only [iInf_lt_iff] at hlt_δ
  obtain ⟨q, hnotU, hqlt⟩ := hlt_δ
  have hqr_lt : (q.val : ℝ) < (t₀ - s) + δ := (ENNReal.ofReal_lt_ofReal_iff hrem_pos).mp hqlt
  have hqr_ge : t₀ ≤ s + (q.val : ℝ) := by
    have hle : ENNReal.ofReal t₀ ≤ ENNReal.ofReal (s + (q.val : ℝ)) := by
      rw [ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_add hs (Rat.cast_nonneg.mpr q.property),
        shiftRatExit]
      exact add_le_add le_rfl (iInf_le_of_le q (iInf_le_of_le hnotU le_rfl))
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hs (Rat.cast_nonneg.mpr q.property))).mp hle
  have hsq_mem : s + (q.val : ℝ) ∈ Metric.ball t₀ δ ∩ Ici t₀ := by
    refine ⟨?_, hqr_ge⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqr_ge)]
    linarith
  exact hnotU (hball hsq_mem)

/-- Killed Markov identity for `stableExitTime`: staying inside open $D$ until time $s + t$ and
landing in $B$ factors through staying inside $D$ until time $s$ and applying the killed law
from $X_s$. -/
theorem stablePathMeasure_killed_markov {d : ℕ} {α s t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hs : 0 ≤ s) (ht : 0 < t) {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hB : MeasurableSet B) (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal (s + t) < stableExitTime d α D ω ∧
          stablePathEval d α (s + t) ω ∈ B} =
      ∫ ω in {ω | ENNReal.ofReal s < stableExitTime d α D ω},
        (stablePathMeasure d α (stablePathEval d α s ω)).real
          {ω' | ENNReal.ofReal t < stableExitTime d α D ω' ∧ stablePathEval d α t ω' ∈ B}
        ∂(stablePathMeasure d α x) := by
  let E : Set (StablePathSpace d) := {ω | ENNReal.ofReal s < stableExitTime d α D ω}
  have hE : MeasurableSet[stableFiltrationPlus d α s] E :=
    (isStableStoppingTime_stableExitTime d α D).measurableSet_gt_plus hs
  let F : Set (Option {q : ℚ // 0 ≤ q} → EuclideanSpace ℝ (Fin d)) :=
    {ξ | ENNReal.ofReal t < skelExit D ξ ∧ ξ none ∈ B}
  have hF : MeasurableSet F :=
    (measurableSet_lt measurable_const (measurable_skelExit D)).inter
      (measurable_pi_apply none hB)
  have hmk := stablePathMeasure_markovPlus_skel hα0 hα2 hs ht.le hE hF x
  have hpre0 : ∀ ω : StablePathSpace d,
      skelExit D (stableSkelEval d α 0 t ω) = stableExitTime d α D ω := by
    intro ω
    rw [stableExitTime_of_isOpen d α hD]
    simp only [skelExit, skelRatExit, ratExitTime_def,
      stableSkelEval_apply, skelTime_some, zero_add]
    refine iSup_congr fun i ↦ ?_
    refine le_antisymm ?_ ?_
    · exact le_iInf fun q ↦ le_iInf fun hq ↦ le_iInf fun hnot ↦
        iInf_le_of_le ⟨q, hq⟩ (iInf_le_of_le hnot le_rfl)
    · exact le_iInf fun q ↦ le_iInf fun hnot ↦
        iInf_le_of_le q.val (iInf_le_of_le q.property (iInf_le_of_le hnot le_rfl))
  have hR_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      (stablePathMeasure d α z).real (stableSkelEval d α 0 t ⁻¹' F) =
        (stablePathMeasure d α z).real
          {ω' | ENNReal.ofReal t < stableExitTime d α D ω' ∧ stablePathEval d α t ω' ∈ B} := by
    intro z
    congr 1; ext ω'
    simp [F, hpre0 ω', stableSkelEval_apply, skelTime_none]
  simp_rw [hR_eq] at hmk
  rw [← hmk]
  have hU_mono : Monotone (canonExh D) :=
    monotone_nat_of_le_succ fun i ↦ subset_closure.trans (canonExh_closure_subset D i)
  have hσ_stop : ∀ i, IsStableStoppingTime d α (shiftRatExit d α s (canonExh D i)) := fun i ↦
    isStableStoppingTime_shiftRatExit d α hs (canonExh_isOpen D i).measurableSet
  have hσ_mono : ∀ ω, Monotone (fun i ↦ shiftRatExit d α s (canonExh D i) ω) := fun ω a b hab ↦
    add_le_add le_rfl (le_iInf fun q ↦ le_iInf fun hnot ↦
      iInf_le_of_le q (iInf_le_of_le (fun h ↦ hnot (hU_mono hab h)) le_rfl))
  have hae_shift : ∀ᵐ ω ∂(stablePathMeasure d α x),
      (⨆ i, shiftRatExit d α s (canonExh D i) ω) = trueShiftExit d α s D ω := by
    filter_upwards [stablePathEval_quasiLeftContinuous hα0 hα2 hσ_stop hσ_mono x] with ω hqlc
    have hle : (⨆ i, shiftRatExit d α s (canonExh D i) ω) ≤ trueShiftExit d α s D ω :=
      iSup_le fun i ↦ shiftRatExit_le_trueShiftExit d α hs
        ((canonExh_closure_subset D i).trans (canonExh_subset hD (i + 1))) ω
    refine le_antisymm hle ?_
    by_cases htop : (⨆ i, shiftRatExit d α s (canonExh D i) ω) = ⊤
    · rw [htop]; exact le_top
    · have hlt : (⨆ i, shiftRatExit d α s (canonExh D i) ω) < ⊤ := lt_top_iff_ne_top.mpr htop
      have hge_s : s ≤ (⨆ i, shiftRatExit d α s (canonExh D i) ω).toReal := by
        have h1 := ENNReal.toReal_mono hlt.ne (le_trans le_self_add
          (le_iSup (fun j ↦ shiftRatExit d α s (canonExh D j) ω) 0))
        rwa [ENNReal.toReal_ofReal hs] at h1
      have hnotD : stablePathEval d α (⨆ i, shiftRatExit d α s (canonExh D i) ω).toReal ω ∉ D := by
        intro hmem
        have hmemU : stablePathEval d α (⨆ i, shiftRatExit d α s (canonExh D i) ω).toReal ω ∈
            ⋃ i, canonExh D i := (iUnion_canonExh hD).symm ▸ hmem
        rw [Set.mem_iUnion] at hmemU
        obtain ⟨i₀, hi₀⟩ := hmemU
        have hev := (hqlc hlt).eventually ((canonExh_isOpen D i₀).mem_nhds hi₀)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        let i : ℕ := max i₀ N
        have hi_mem : stablePathEval d α (shiftRatExit d α s (canonExh D i) ω).toReal ω ∈
            canonExh D i :=
          hU_mono (le_max_left i₀ N) (hN i (le_max_right i₀ N))
        have hi_lt : shiftRatExit d α s (canonExh D i) ω < ⊤ :=
          lt_of_le_of_lt (le_iSup (fun j ↦ shiftRatExit d α s (canonExh D j) ω) i) hlt
        exact shiftRatExit_eval_notMem d α hs (canonExh_isOpen D i) hi_lt hi_mem
      rw [trueShiftExit]
      refine le_trans (sInf_le ⟨(⨆ i, shiftRatExit d α s (canonExh D i) ω).toReal,
        hge_s, rfl, hnotD⟩) ?_
      rw [ENNReal.ofReal_toReal htop]
  refine measureReal_congr ?_
  filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x, hae_shift] with ω hτ hsh
  have hsup_eq : ENNReal.ofReal s + skelExit D (stableSkelEval d α s t ω) =
      ⨆ i, shiftRatExit d α s (canonExh D i) ω := by
    rw [skelExit, ENNReal.add_iSup]
    rfl
  have hst_ofReal : ENNReal.ofReal (s + t) = ENNReal.ofReal s + ENNReal.ofReal t :=
    ENNReal.ofReal_add hs ht.le
  change (ENNReal.ofReal (s + t) < stableExitTime d α D ω ∧ stablePathEval d α (s + t) ω ∈ B) ↔
    (ENNReal.ofReal s < stableExitTime d α D ω ∧
      ENNReal.ofReal t < skelExit D (stableSkelEval d α s t ω) ∧
      stablePathEval d α (s + t) ω ∈ B)
  rw [hτ]
  have hshift_eq : ENNReal.ofReal s < trueExitTime d α D ω →
      trueShiftExit d α s D ω = trueExitTime d α D ω := by
    intro hgt
    refine le_antisymm ?_ ?_
    · rw [trueShiftExit, trueExitTime_def]
      refine sInf_le_sInf ?_
      rintro r ⟨u, hu0, rfl, hnotD⟩
      refine ⟨u, ?_, rfl, hnotD⟩
      by_contra hlt_s
      rw [not_le] at hlt_s
      have hle : trueExitTime d α D ω ≤ ENNReal.ofReal u :=
        sInf_le ⟨u, hu0, rfl, hnotD⟩
      have hlt' : ENNReal.ofReal u < ENNReal.ofReal s :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hu0 hlt_s)).mpr hlt_s
      exact not_lt.mpr (le_trans hle hlt'.le) hgt
    · rw [trueShiftExit, trueExitTime_def]
      exact sInf_le_sInf fun r ⟨u, hsu, hr, hnotD⟩ ↦ ⟨u, le_trans hs hsu, hr, hnotD⟩
  constructor
  · rintro ⟨hlt_st, hmemB⟩
    have hgt_s : ENNReal.ofReal s < trueExitTime d α D ω :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hlt_st
    refine ⟨hgt_s, ?_, hmemB⟩
    rw [← ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top (a := ENNReal.ofReal s),
      ← hst_ofReal, hsup_eq, hsh, hshift_eq hgt_s]
    exact hlt_st
  · rintro ⟨hgt_s, hlt_t, hmemB⟩
    refine ⟨?_, hmemB⟩
    rw [← hshift_eq hgt_s, ← hsh, ← hsup_eq, hst_ofReal]
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr hlt_t

end KilledMarkov

section DiscreteSkeletonLaw

/-- Discrete-chain survival integral coincides with the probability that the canonical stable path
stays inside $U$ at all uniform grid times $h, 2h, \dots, mh$. -/
theorem discreteChainIntegral_eq_stablePathMeasure {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteChainIntegral (isotropicStableKernel d α) U h m x volume =
      (stablePathMeasure d α x).real
        {ω | ∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U} := by
  induction m generalizing x with
  | zero =>
    simp [IsEmpty.forall_iff]
  | succ m ih =>
    rw [discreteChainIntegral_succ]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (stablePathMeasure d α z).real
        {ω' | ∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U}
    have hS_meas : MeasurableSet {ω' : StablePathSpace d |
        ∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U} := by
      have heq : {ω' : StablePathSpace d |
          ∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U} =
          ⋂ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ⁻¹' U := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ measurable_stablePathEval d α _ hU
    have hg_meas : Measurable g := measurable_stablePathMeasure_real hS_meas
    have hstep_set : {ω : StablePathSpace d |
        ∀ k : Fin (m + 1), stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U} =
        {ω | stablePathEval d α h ω ∈ U} ∩
          {ω | ∀ j : Fin m, stablePathEval d α (h + ((j : ℝ) + 1) * h) ω ∈ U} := by
      ext ω
      simp only [Set.mem_inter_iff, Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ]
      constructor
      · rintro ⟨h0, hrest⟩
        refine ⟨by simpa using h0, fun j ↦ ?_⟩
        have htime : h + ((j : ℝ) + 1) * h = ((((j : ℕ) + 1 : ℕ) : ℝ) + 1) * h := by push_cast; ring
        rw [htime]; exact hrest j
      · rintro ⟨h0, hrest⟩
        refine ⟨by simpa using h0, fun j ↦ ?_⟩
        have htime : ((((j : ℕ) + 1 : ℕ) : ℝ) + 1) * h = h + ((j : ℝ) + 1) * h := by push_cast; ring
        rw [htime]; exact hrest j
    have hE_meas : MeasurableSet[stableFiltrationPlus d α h] {ω | stablePathEval d α h ω ∈ U} :=
      stableFiltration_le_plus d α h _
        (measurable_stablePathEval_filtration d α hh.le le_rfl hU)
    have hmk := stablePathMeasure_markovPlus_finCylinder hα0 hα2 hh.le hE_meas
      (fun j : Fin m ↦ ((j : ℝ) + 1) * h) (fun j ↦ by positivity)
      (fun _ ↦ U) (fun _ ↦ hU) x
    have hstep_meas : MeasurableSet {ω | stablePathEval d α h ω ∈ U} :=
      measurable_stablePathEval d α h hU
    rw [hstep_set, hmk, ← integral_indicator hstep_meas]
    have hind_eq : (fun ω ↦ {ω | stablePathEval d α h ω ∈ U}.indicator
          (fun ω ↦ g (stablePathEval d α h ω)) ω) =
        fun ω ↦ (U.indicator g) (stablePathEval d α h ω) := by
      ext ω; by_cases hω : stablePathEval d α h ω ∈ U <;> simp [hω]
    rw [show (∫ ω, {ω | stablePathEval d α h ω ∈ U}.indicator
          (fun ω ↦ (stablePathMeasure d α (stablePathEval d α h ω)).real
            {ω' | ∀ j : Fin m, stablePathEval d α (((j : ℝ) + 1) * h) ω' ∈ U}) ω
          ∂(stablePathMeasure d α x)) =
        ∫ ω, (U.indicator g) (stablePathEval d α h ω) ∂(stablePathMeasure d α x) by
      simpa only [g] using congrArg (fun f ↦ ∫ ω, f ω ∂(stablePathMeasure d α x)) hind_eq]
    rw [integral_stablePathEval_eq hα0 hα2 hh (hg_meas.indicator hU) x]
    have hmul_ind : (fun y ↦ isotropicStableKernel d α h x y * U.indicator g y) =
        U.indicator (fun y ↦ isotropicStableKernel d α h x y * g y) := by
      ext y; by_cases hy : y ∈ U <;> simp [hy]
    rw [hmul_ind, integral_indicator hU]
    refine setIntegral_congr_fun hU fun y _ ↦ ?_
    rw [ih y]

/-- Discrete-step killed transition density on $U$ with step size $h > 0$: $m = 0$ is $p(h, x, y)$
and $m + 1$ convolves $p(h, x, \cdot)$ with the $m$-step density over $U$. -/
private noncomputable def discreteKilledKernel (d : ℕ) (α : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, x, y => isotropicStableKernel d α h x y
  | m + 1, x, y => ∫ z in U, isotropicStableKernel d α h x z * discreteKilledKernel d α U h m z y

private lemma discreteKilledKernel_props {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (m : ℕ) :
    Measurable (Function.uncurry (discreteKilledKernel d α U h m)) ∧
    (∀ x y, 0 ≤ discreteKilledKernel d α U h m x y) ∧
    (∀ x y, discreteKilledKernel d α U h m x y ≤ isotropicStableKernel d α h 0 0) := by
  let M : ℝ := isotropicStableKernel d α h 0 0
  have hM_nn : 0 ≤ M := isotropicStableKernel_nonneg α h 0 0
  have hker_le : ∀ x y, isotropicStableKernel d α h x y ≤ M := fun x y ↦
    isotropicStableKernel_le_onDiag hα0 hα2 h x y
  induction m with
  | zero =>
    refine ⟨(measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_const.prodMk measurable_id),
      fun x y ↦ isotropicStableKernel_nonneg α h x y, hker_le⟩
  | succ m ih =>
    obtain ⟨hm, hnn, hle⟩ := ih
    have hprod_m : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        isotropicStableKernel d α h q.1.1 q.2 * discreteKilledKernel d α U h m q.2 q.1.2) :=
      ((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    refine ⟨hprod_m.stronglyMeasurable.integral_prod_right'.measurable,
      fun x y ↦ integral_nonneg fun z ↦
        mul_nonneg (isotropicStableKernel_nonneg α h x z) (hnn z y),
      fun x y ↦ ?_⟩
    have hint : IntegrableOn (fun z ↦ isotropicStableKernel d α h x z *
        discreteKilledKernel d α U h m z y) U volume := by
      refine ((integrable_isotropicStableKernel hα0 hα2 hh x).const_mul M).integrableOn.mono'
        (((measurable_isotropicStableKernel hα0 hα2).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α h x z) (hnn z y)),
        mul_comm M]
      exact mul_le_mul_of_nonneg_left (hle z y) (isotropicStableKernel_nonneg α h x z)
    calc
      ∫ z in U, isotropicStableKernel d α h x z * discreteKilledKernel d α U h m z y
          ≤ ∫ z in U, isotropicStableKernel d α h x z * M :=
        setIntegral_mono_on hint
          ((integrable_isotropicStableKernel hα0 hα2 hh x).mul_const M).integrableOn hU fun z _ ↦
          mul_le_mul_of_nonneg_left (hle z y) (isotropicStableKernel_nonneg α h x z)
      _ = (∫ z in U, isotropicStableKernel d α h x z) * M := integral_mul_const _ _
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right
          (setIntegral_isotropicStableKernel_le_one hα0 hα2 hh U x) hM_nn
      _ = M := one_mul M

private lemma discreteKilledKernel_right_step {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (m : ℕ) :
    ∀ x y, discreteKilledKernel d α U h (m + 1) x y =
      ∫ w in U, discreteKilledKernel d α U h m x w * isotropicStableKernel d α h w y := by
  let M : ℝ := isotropicStableKernel d α h 0 0
  induction m with
  | zero => intro x y; rfl
  | succ m ih =>
    intro x y
    change ∫ z in U, isotropicStableKernel d α h x z *
        discreteKilledKernel d α U h (m + 1) z y = _
    simp_rw [ih]
    let μU : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict U
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun z w ↦
      isotropicStableKernel d α h x z *
        (discreteKilledKernel d α U h m z w * isotropicStableKernel d α h w y)
    obtain ⟨hm, hnn, hle⟩ := discreteKilledKernel_props hα0 hα2 hh hU m
    have hF_m : Measurable (Function.uncurry F) :=
      ((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
        ((hm.comp measurable_id).mul ((measurable_isotropicStableKernel hα0 hα2).comp
          (measurable_const.prodMk (measurable_snd.prodMk measurable_const))))
    have hint_z : Integrable (fun z ↦ isotropicStableKernel d α h x z) μU :=
      (integrable_isotropicStableKernel hα0 hα2 hh x).integrableOn
    have hint_w : Integrable (fun w ↦ isotropicStableKernel d α h w y) μU := by
      have h1 := (integrable_isotropicStableKernel hα0 hα2 hh y).integrableOn (s := U)
      exact h1.congr (ae_of_all _ fun w ↦ isotropicStableKernel_symm α h y w)
    have hF_int : Integrable (Function.uncurry F) (μU.prod μU) := by
      refine ((hint_z.mul_const M).mul_prod hint_w).mono' hF_m.aestronglyMeasurable
        (ae_of_all _ fun ⟨z, w⟩ ↦ ?_)
      dsimp only [Function.uncurry, F]
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α h x z)
        (mul_nonneg (hnn z w) (isotropicStableKernel_nonneg α h w y)))]
      calc isotropicStableKernel d α h x z *
            (discreteKilledKernel d α U h m z w * isotropicStableKernel d α h w y)
          ≤ isotropicStableKernel d α h x z * (M * isotropicStableKernel d α h w y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hle z w) (isotropicStableKernel_nonneg α h w y))
              (isotropicStableKernel_nonneg α h x z)
        _ = isotropicStableKernel d α h x z * M * isotropicStableKernel d α h w y := by ring
    have hpullL : ∀ z, isotropicStableKernel d α h x z *
          (∫ w in U, discreteKilledKernel d α U h m z w * isotropicStableKernel d α h w y) =
        ∫ w, F z w ∂μU := fun z ↦ by
      rw [← integral_const_mul]
    simp_rw [hpullL]
    change ∫ z, (∫ w, F z w ∂μU) ∂μU = _
    rw [integral_integral_swap hF_int]
    refine setIntegral_congr_fun hU fun w _ ↦ ?_
    have hsw : (fun z ↦ F z w) = fun z ↦
        (isotropicStableKernel d α h x z * discreteKilledKernel d α U h m z w) *
          isotropicStableKernel d α h w y := by
      ext z; dsimp only [F]; ring
    rw [hsw, integral_mul_const]
    exact congrArg (· * isotropicStableKernel d α h w y) (ih x w)

private lemma discreteKilledKernel_symm {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) (m : ℕ) :
    ∀ x y, discreteKilledKernel d α U h m x y = discreteKilledKernel d α U h m y x := by
  induction m with
  | zero => exact fun x y ↦ isotropicStableKernel_symm α h x y
  | succ m ih =>
    intro x y
    rw [discreteKilledKernel_right_step hα0 hα2 hh hU m y x]
    change ∫ z in U, isotropicStableKernel d α h x z * discreteKilledKernel d α U h m z y = _
    refine setIntegral_congr_fun hU fun z _ ↦ ?_
    rw [isotropicStableKernel_symm α h x z, ih z y, mul_comm]

private lemma setIntegral_discreteKilledKernel_eq {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U B : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U)
    (hB : MeasurableSet B) (hB_fin : volume B < ⊤) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y in B, discreteKilledKernel d α U h m x y) =
      (stablePathMeasure d α x).real
        {ω | (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U) ∧
          stablePathEval d α (((m : ℝ) + 1) * h) ω ∈ B} := by
  induction m generalizing x with
  | zero =>
    have h1 := stablePathMeasure_eval_law (d := d) hα0 hα2 hh hB x
    simpa [discreteKilledKernel, IsEmpty.forall_iff] using h1.symm
  | succ m ih =>
    let μU : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict U
    let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
    have hfinB : IsFiniteMeasure μB := ⟨by simpa [μB] using hB_fin⟩
    obtain ⟨hm, hnn, hle⟩ := discreteKilledKernel_props hα0 hα2 hh hU m
    have hint_fub : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        isotropicStableKernel d α h x p.2 * discreteKilledKernel d α U h m p.2 p.1)
        (μB.prod μU) := by
      have hprod_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          isotropicStableKernel d α h x p.2 * discreteKilledKernel d α U h m p.2 p.1) :=
        ((measurable_isotropicStableKernel hα0 hα2).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).mul
          (hm.comp (measurable_snd.prodMk measurable_fst))
      refine ((integrable_const (isotropicStableKernel d α h 0 0) (μ := μB)).mul_prod
          (integrable_isotropicStableKernel hα0 hα2 hh x).integrableOn).mono'
        hprod_m.aestronglyMeasurable (ae_of_all _ fun ⟨y, z⟩ ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α h x z) (hnn z y)),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hle z y) (isotropicStableKernel_nonneg α h x z)
    change ∫ y, (∫ z, isotropicStableKernel d α h x z *
      discreteKilledKernel d α U h m z y ∂μU) ∂μB = _
    rw [integral_integral_swap hint_fub]
    change ∫ z in U, (∫ y in B, isotropicStableKernel d α h x z *
      discreteKilledKernel d α U h m z y) = _
    have hpull : ∀ z, (∫ y in B, isotropicStableKernel d α h x z *
          discreteKilledKernel d α U h m z y) =
        isotropicStableKernel d α h x z * ∫ y in B, discreteKilledKernel d α U h m z y :=
      fun z ↦ integral_const_mul _ _
    simp_rw [hpull, ih]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (stablePathMeasure d α z).real
        {ω' | (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U) ∧
          stablePathEval d α (((m : ℝ) + 1) * h) ω' ∈ B}
    have hS_m : MeasurableSet {ω' : StablePathSpace d |
        (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U) ∧
        stablePathEval d α (((m : ℝ) + 1) * h) ω' ∈ B} := by
      have h1 : {ω' : StablePathSpace d |
          ∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U} =
          ⋂ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ⁻¹' U := by ext; simp
      exact (h1 ▸ MeasurableSet.iInter fun k ↦ measurable_stablePathEval d α _ hU).inter
        (measurable_stablePathEval d α _ hB)
    have hg_m : Measurable g := measurable_stablePathMeasure_real hS_m
    have hmul_ind : (∫ z in U, isotropicStableKernel d α h x z * g z) =
        ∫ z, isotropicStableKernel d α h x z * U.indicator g z := by
      rw [← integral_indicator hU]
      congr 1; ext z; by_cases hz : z ∈ U <;> simp [hz]
    rw [show (∫ z in U, isotropicStableKernel d α h x z *
          (stablePathMeasure d α z).real
            {ω' | (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω' ∈ U) ∧
              stablePathEval d α (((m : ℝ) + 1) * h) ω' ∈ B}) =
        ∫ z in U, isotropicStableKernel d α h x z * g z from rfl,
      hmul_ind, ← integral_stablePathEval_eq hα0 hα2 hh (hg_m.indicator hU) x]
    have hind_eq : (fun ω ↦ (U.indicator g) (stablePathEval d α h ω)) =
        {ω | stablePathEval d α h ω ∈ U}.indicator (fun ω ↦ g (stablePathEval d α h ω)) := by
      ext ω; by_cases hω : stablePathEval d α h ω ∈ U <;> simp [hω]
    have hstep_meas : MeasurableSet {ω | stablePathEval d α h ω ∈ U} :=
      measurable_stablePathEval d α h hU
    rw [hind_eq, integral_indicator hstep_meas]
    have hE_m : MeasurableSet[stableFiltrationPlus d α h] {ω | stablePathEval d α h ω ∈ U} :=
      stableFiltration_le_plus d α h _
        (measurable_stablePathEval_filtration d α hh.le le_rfl hU)
    let u : Fin (m + 1) → ℝ := fun j ↦ ((j : ℝ) + 1) * h
    let Bvec : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d)) :=
      Fin.snoc (fun _ : Fin m ↦ U) B
    have hBvec : ∀ j : Fin (m + 1), MeasurableSet (Bvec j) :=
      Fin.lastCases (by simpa [Bvec] using hB) (fun _ ↦ by simpa [Bvec] using hU)
    have hmk := stablePathMeasure_markovPlus_finCylinder hα0 hα2 hh.le hE_m u
      (fun j ↦ by dsimp [u]; positivity) Bvec hBvec x
    have hmatch_R : ∀ z : EuclideanSpace ℝ (Fin d),
        (stablePathMeasure d α z).real {ω' | ∀ j : Fin (m + 1),
          stablePathEval d α (u j) ω' ∈ Bvec j} = g z := by
      intro z
      congr 1; ext ω'
      change (∀ j : Fin (m + 1), stablePathEval d α (u j) ω' ∈ Bvec j) ↔ _
      constructor
      · intro hall
        refine ⟨fun j ↦ ?_, ?_⟩
        · simpa [u, Bvec, Fin.snoc_castSucc, Fin.val_castSucc] using hall j.castSucc
        · simpa [u, Bvec, Fin.snoc_last, Fin.val_last] using hall (Fin.last m)
      · rintro ⟨h1, h2⟩
        refine Fin.lastCases ?_ fun j ↦ ?_
        · simpa [u, Bvec, Fin.snoc_last, Fin.val_last] using h2
        · simpa [u, Bvec, Fin.snoc_castSucc, Fin.val_castSucc] using h1 j
    have hmatch_L : ({ω | stablePathEval d α h ω ∈ U} ∩
          {ω | ∀ j : Fin (m + 1), stablePathEval d α (h + u j) ω ∈ Bvec j}) =
        {ω | (∀ k : Fin (m + 1), stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U) ∧
          stablePathEval d α ((((m + 1 : ℕ) : ℝ) + 1) * h) ω ∈ B} := by
      ext ω
      change (stablePathEval d α h ω ∈ U ∧
          ∀ j : Fin (m + 1), stablePathEval d α (h + u j) ω ∈ Bvec j) ↔ _
      constructor
      · rintro ⟨h0, hall⟩
        constructor
        · intro k
          refine Fin.cases (by simpa using h0) (fun j ↦ ?_) k
          have hj := hall j.castSucc
          simp only [u, Bvec, Fin.snoc_castSucc, Fin.val_castSucc] at hj
          have ht1 : (((j.succ : ℕ) : ℝ) + 1) * h = h + ((j : ℝ) + 1) * h := by
            simp only [Fin.val_succ]; push_cast; ring
          rwa [ht1]
        · have hl := hall (Fin.last m)
          simp only [u, Bvec, Fin.snoc_last, Fin.val_last] at hl
          have ht2 : ((((m + 1 : ℕ) : ℝ) + 1) * h) = h + ((m : ℝ) + 1) * h := by
            push_cast; ring
          rwa [ht2]
      · rintro ⟨hU_all, hB_last⟩
        refine ⟨by simpa using hU_all 0, Fin.lastCases ?_ fun j ↦ ?_⟩
        · simp only [u, Bvec, Fin.snoc_last, Fin.val_last]
          have ht2 : h + ((m : ℝ) + 1) * h = ((((m + 1 : ℕ) : ℝ) + 1) * h) := by
            push_cast; ring
          rwa [ht2]
        · simp only [u, Bvec, Fin.snoc_castSucc, Fin.val_castSucc]
          have ht1 : h + ((j : ℝ) + 1) * h = (((j.succ : ℕ) : ℝ) + 1) * h := by
            simp only [Fin.val_succ]; push_cast; ring
          rw [ht1]; exact hU_all j.succ
    simp_rw [hmatch_R] at hmk
    rw [← hmk, hmatch_L]

/-- Symmetry of the killed discrete-skeleton transition probabilities over finite-measure Borel
sets $A, B \subseteq \mathbb{R}^d$. -/
theorem stablePathMeasure_killed_skeleton_symm {d : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hh : 0 < h) {U A B : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_fin : volume A < ⊤) (hB_fin : volume B < ⊤) (m : ℕ) :
    ∫ x in A, (stablePathMeasure d α x).real
        {ω | (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U) ∧
          stablePathEval d α (((m : ℝ) + 1) * h) ω ∈ B} =
      ∫ y in B, (stablePathMeasure d α y).real
        {ω | (∀ k : Fin m, stablePathEval d α (((k : ℝ) + 1) * h) ω ∈ U) ∧
          stablePathEval d α (((m : ℝ) + 1) * h) ω ∈ A} := by
  simp_rw [← setIntegral_discreteKilledKernel_eq hα0 hα2 hh hU hB hB_fin m,
    ← setIntegral_discreteKilledKernel_eq hα0 hα2 hh hU hA hA_fin m]
  let μA : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict A
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hfinA : IsFiniteMeasure μA := ⟨by simpa [μA] using hA_fin⟩
  have hfinB : IsFiniteMeasure μB := ⟨by simpa [μB] using hB_fin⟩
  obtain ⟨hm, hnn, hle⟩ := discreteKilledKernel_props hα0 hα2 hh hU m
  have hint : Integrable (Function.uncurry (discreteKilledKernel d α U h m)) (μA.prod μB) := by
    refine (integrable_const (isotropicStableKernel d α h 0 0)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (hnn x y)]
    exact hle x y
  change ∫ x, (∫ y, discreteKilledKernel d α U h m x y ∂μB) ∂μA =
    ∫ y, (∫ x, discreteKilledKernel d α U h m y x ∂μA) ∂μB
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  exact discreteKilledKernel_symm hα0 hα2 hh hU m x y

end DiscreteSkeletonLaw

end

end ProbabilityTheory
