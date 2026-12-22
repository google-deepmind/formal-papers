/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ControlFlowReachability

import PaperLib.Analysis.ODE.DifferentialInclusion
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Filippov Measurable Selection, Trajectory Compactness, and Optimal Control Existence

This module establishes Filippov's measurable selection theorem for time-varying Carathéodory
controlled vector fields over real normed groups and compact pseudometrizable control sets,
Filippov's trajectory compactness theorem under velocity-set convexity over finite-dimensional
real normed spaces, compactness of forward reachable sets, existence of Mayer optimal controls,
closedness of backward reachable sets, and concrete existence and non-convexity sharpness
witnesses, proved under standard Lean axioms.

## Main declarations

- **Sec. 1**: `Dynamics.exists_admissibleControl_of_mem_velocity`.
- **Sec. 2**: `Dynamics.exists_subseq_tendstoUniformlyOn_controlFlow`.
- **Sec. 3**: `Dynamics.isCompact_forwardReachableSet_of_isCompact`,
  `Dynamics.isCompact_forwardReachableSet_singleton`,
  `Dynamics.exists_optimalControl_mayer_of_continuousOn`,
  `Dynamics.exists_optimalControl_mayer`, `Dynamics.isClosed_backwardReachableSet`,
  `Dynamics.isClosed_forwardReachableSet_of_isClosed`.
- **Sec. 4**: `Dynamics.exists_optimalControl_mayer_scalar_witness`,
  `Dynamics.not_isClosed_backwardReachableSet_without_convexity`.

## References

* Vincent Liu, Chris Manzie, Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
  Approximations of Reachable Sets for Linear Time-Varying Systems*, arXiv:2401.06352 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Topology

namespace Dynamics

/-! ### 1. Filippov Measurable Selection -/

section FilippovSelection

private lemma continuous_sInf_dist_velocity {E U₀ : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U₀] {g : ℝ → U₀ → E} {U K : Set U₀}
    (hg_cont : ContinuousOn (fun q : ℝ × U₀ ↦ g q.1 q.2) (Set.univ ×ˢ U))
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKU : K ⊆ U) :
    Continuous (fun z : ℝ × E ↦ sInf ((fun u ↦ ‖g z.1 u - z.2‖) '' K)) := by
  let ψ : ℝ × E → ℝ := fun z ↦ sInf ((fun u ↦ ‖g z.1 u - z.2‖) '' K)
  let Φ : (ℝ × E) × K → ℝ := fun p ↦ ‖g p.1.1 p.2.val - p.1.2‖
  have hΦ_cont : Continuous Φ := by
    have hmap : MapsTo (fun p : (ℝ × E) × K ↦ (p.1.1, p.2.val)) Set.univ (Set.univ ×ˢ U) :=
      fun p _ ↦ ⟨mem_univ _, hKU p.2.property⟩
    have hg' : Continuous (fun p : (ℝ × E) × K ↦ g p.1.1 p.2.val) :=
      hg_cont.comp_continuous
        ((continuous_fst.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
        (fun p ↦ hmap (mem_univ p))
    exact (hg'.sub (continuous_snd.comp continuous_fst)).norm
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsub : ∀ u : K, ∃ V ∈ 𝓝 z₀, ∃ W ∈ 𝓝 u,
      ∀ z ∈ V, ∀ u' ∈ W, |Φ (z, u') - Φ (z₀, u)| < ε / 4 := by
    intro u
    have hmem : {p : (ℝ × E) × K | |Φ p - Φ (z₀, u)| < ε / 4} ∈ 𝓝 (z₀, u) := by
      have hcont := (hΦ_cont.continuousAt (x := (z₀, u))).tendsto
      rw [Metric.tendsto_nhds] at hcont
      simpa only [Real.dist_eq] using Filter.eventually_iff.mp (hcont (ε / 4) (by linarith))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨V, hV, W, hW, hVW⟩
    exact ⟨V, hV, W, hW, fun z hz u' hu' ↦ hVW (mk_mem_prod hz hu')⟩
  choose V hV W hW hVW using hsub
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun u : K ↦ interior (W u))
    (fun _ ↦ isOpen_interior) (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_interior_iff_mem_nhds.mpr (hW u)⟩)
  have hV_mem : (⋂ u ∈ t, V u) ∈ 𝓝 z₀ := (Filter.biInter_finset_mem t).mpr fun u _ ↦ hV u
  filter_upwards [hV_mem] with z hz
  have hdiff : ∀ u' : K, |Φ (z, u') - Φ (z₀, u')| < ε / 2 := by
    intro u'
    have hu'_cov : u' ∈ ⋃ u ∈ t, interior (W u) := ht (mem_univ u')
    simp only [mem_iUnion, exists_prop] at hu'_cov
    rcases hu'_cov with ⟨u, hut, hu'W⟩
    have h1 := hVW u z ((mem_iInter₂.mp hz) u hut) u' (interior_subset hu'W)
    have h2 := hVW u z₀ (mem_of_mem_nhds (hV u)) u' (interior_subset hu'W)
    have htri := abs_sub_le (Φ (z, u')) (Φ (z₀, u)) (Φ (z₀, u'))
    rw [abs_sub_comm (Φ (z₀, u)) (Φ (z₀, u'))] at htri
    linarith
  have hbdd : ∀ w : ℝ × E, BddBelow ((fun u ↦ ‖g w.1 u - w.2‖) '' K) := fun _ ↦
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hle1 : ψ z - ε / 2 ≤ ψ z₀ := by
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨u, huK, rfl⟩
    have h1 : ψ z ≤ Φ (z, ⟨u, huK⟩) := csInf_le (hbdd z) ⟨u, huK, rfl⟩
    have h2 := (abs_lt.mp (hdiff ⟨u, huK⟩)).2
    dsimp only [Φ] at h1 h2
    linarith
  have hle2 : ψ z₀ - ε / 2 ≤ ψ z := by
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨u, huK, rfl⟩
    have h1 : ψ z₀ ≤ Φ (z₀, ⟨u, huK⟩) := csInf_le (hbdd z₀) ⟨u, huK, rfl⟩
    have h2 := (abs_lt.mp (hdiff ⟨u, huK⟩)).1
    dsimp only [Φ] at h1 h2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma sInf_dist_velocity_eq_zero_iff {E U₀ : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U₀] {g : ℝ → U₀ → E} {U K : Set U₀}
    (hg_cont : ContinuousOn (fun q : ℝ × U₀ ↦ g q.1 q.2) (Set.univ ×ˢ U))
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKU : K ⊆ U) (s : ℝ) (w : E) :
    sInf ((fun u ↦ ‖g s u - w‖) '' K) = 0 ↔ ∃ u ∈ K, g s u = w := by
  have hbdd : BddBelow ((fun u ↦ ‖g s u - w‖) '' K) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro hsInf
    have hcont : ContinuousOn (fun u ↦ ‖g s u - w‖) K := by
      have hmap : MapsTo (fun u : U₀ ↦ (s, u)) K (Set.univ ×ˢ U) :=
        fun u hu ↦ ⟨mem_univ _, hKU hu⟩
      exact ((hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmap).sub
        continuousOn_const).norm
    obtain ⟨u, huK, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    have hle : ‖g s u - w‖ ≤ sInf ((fun u' ↦ ‖g s u' - w‖) '' K) := by
      refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨u', hu'K, rfl⟩
      exact hmin hu'K
    rw [hsInf] at hle
    exact ⟨u, huK, sub_eq_zero.mp (norm_le_zero_iff.mp hle)⟩
  · rintro ⟨u, huK, rfl⟩
    refine le_antisymm ?_ (le_csInf (hK_ne.image _) ?_)
    · simpa only [sub_self, norm_zero] using csInf_le hbdd ⟨u, huK, rfl⟩
    · rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

private noncomputable def evalControlList {U₀ : Type*} (u₀ : U₀) :
    List (Set U₀ × U₀ × Set ℝ) → ℝ → U₀
  | [], _ => u₀
  | (_, c, A) :: rest, s => by classical exact if s ∈ A then c else evalControlList u₀ rest s

private lemma evalControlList_stronglyMeasurable {U₀ : Type*} [TopologicalSpace U₀] (u₀ : U₀)
    {L : List (Set U₀ × U₀ × Set ℝ)} (hL : ∀ p ∈ L, MeasurableSet p.2.2) :
    StronglyMeasurable (evalControlList u₀ L) := by
  induction L with
  | nil => exact stronglyMeasurable_const
  | cons p rest ih =>
    rcases p with ⟨K, c, A⟩
    have hA : MeasurableSet A := hL (K, c, A) List.mem_cons_self
    have hrest : StronglyMeasurable (evalControlList u₀ rest) :=
      ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    simpa only [evalControlList] using StronglyMeasurable.ite (p := fun s ↦ s ∈ A) hA
      stronglyMeasurable_const hrest

private lemma evalControlList_mem {U₀ : Type*} (u₀ : U₀) {U : Set U₀} (hu₀ : u₀ ∈ U)
    {L : List (Set U₀ × U₀ × Set ℝ)} (hL : ∀ p ∈ L, p.2.1 ∈ p.1 ∧ p.1 ⊆ U) (s : ℝ) :
    evalControlList u₀ L s ∈ U := by
  induction L with
  | nil => exact hu₀
  | cons p rest ih =>
    rcases p with ⟨K, c, A⟩
    have hp := hL (K, c, A) List.mem_cons_self
    have hrest := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    dsimp only [evalControlList]
    split_ifs
    · exact hp.2 hp.1
    · exact hrest

private lemma evalControlList_eq_of_mem {U₀ : Type*} (u₀ : U₀)
    {L : List (Set U₀ × U₀ × Set ℝ)}
    (hdisj : L.Pairwise (fun p q ↦ Disjoint p.2.2 q.2.2))
    {p : Set U₀ × U₀ × Set ℝ} (hp : p ∈ L) {s : ℝ} (hs : s ∈ p.2.2) :
    evalControlList u₀ L s = p.2.1 := by
  induction L with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨Kq, cq, Aq⟩
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [evalControlList, hs]
    · have hnot : s ∉ Aq := fun hsAq ↦ (hdisj.1 p hmem).notMem_of_mem_left hsAq hs
      simp only [evalControlList, hnot, ↓reduceIte]
      exact ih hdisj.2 hmem

private lemma evalControlList_eq_base {U₀ : Type*} (u₀ : U₀)
    {L : List (Set U₀ × U₀ × Set ℝ)} {s : ℝ} (hs : ∀ p ∈ L, s ∉ p.2.2) :
    evalControlList u₀ L s = u₀ := by
  induction L with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨Kq, cq, Aq⟩
    have hnot : s ∉ Aq := hs (Kq, cq, Aq) List.mem_cons_self
    simp only [evalControlList, hnot, ↓reduceIte]
    exact ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)

private lemma refine_cell_exists {E U₀ : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace U₀] {g : ℝ → U₀ → E} {U K : Set U₀} {v₀ : ℝ → E}
    (hg_cont : ContinuousOn (fun q : ℝ × U₀ ↦ g q.1 q.2) (Set.univ ×ˢ U))
    (hv₀_sm : StronglyMeasurable v₀) (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (r : ℝ) (D : List U₀)
    {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hcov : ∀ s ∈ A, ∃ d ∈ D, ∃ u ∈ K ∩ Metric.closedBall d r, g s u = v₀ s) :
    ∃ L : List (Set U₀ × U₀ × Set ℝ),
      L.Pairwise (fun p q ↦ Disjoint p.2.2 q.2.2) ∧
      (⋃ p ∈ L, p.2.2) = A ∧
      ∀ p ∈ L,
        IsCompact p.1 ∧ p.1.Nonempty ∧ p.1 ⊆ K ∧ p.2.1 ∈ p.1 ∧
        (∀ x ∈ p.1, ∀ y ∈ p.1, dist x y ≤ 2 * r) ∧
        MeasurableSet p.2.2 ∧ p.2.2 ⊆ A ∧
        (∀ s ∈ p.2.2, ∃ u ∈ p.1, g s u = v₀ s) := by
  induction D generalizing A with
  | nil =>
    have hA_empty : A = ∅ := by
      ext s; simp only [mem_empty_iff_false, iff_false]
      intro hs
      rcases hcov s hs with ⟨d, hd, _⟩
      cases hd
    subst hA_empty
    exact ⟨[], List.Pairwise.nil, by simp, fun _ hp ↦ by cases hp⟩
  | cons d D' ih =>
    let K' : Set U₀ := K ∩ Metric.closedBall d r
    by_cases hK'_ne : K'.Nonempty
    · have hK'_comp : IsCompact K' := hK_comp.inter_right Metric.isClosed_closedBall
      have hK'U : K' ⊆ U := inter_subset_left.trans hKU
      let c' : U₀ := hK'_ne.some
      have hc' : c' ∈ K' := hK'_ne.some_mem
      let ψ : ℝ × E → ℝ := fun z ↦ sInf ((fun u ↦ ‖g z.1 u - z.2‖) '' K')
      have hψ_cont : Continuous ψ := continuous_sInf_dist_velocity hg_cont hK'_comp hK'_ne hK'U
      have hψ_meas : Measurable (fun s ↦ ψ (s, v₀ s)) :=
        (hψ_cont.comp_stronglyMeasurable
          (continuous_id.stronglyMeasurable.prodMk hv₀_sm)).measurable
      let A' : Set ℝ := A ∩ (fun s ↦ ψ (s, v₀ s)) ⁻¹' {0}
      have hA'_meas : MeasurableSet A' := hA_meas.inter (hψ_meas (measurableSet_singleton 0))
      let R : Set ℝ := A \ A'
      have hR_meas : MeasurableSet R := hA_meas.diff hA'_meas
      have hcov_R : ∀ s ∈ R, ∃ d' ∈ D', ∃ u ∈ K ∩ Metric.closedBall d' r, g s u = v₀ s := by
        intro s ⟨hsA, hs_not⟩
        rcases hcov s hsA with ⟨d', hd', u, hu, hgu⟩
        rcases List.mem_cons.mp hd' with rfl | hd'_mem
        · exfalso; apply hs_not
          refine ⟨hsA, ?_⟩
          rw [mem_preimage, mem_singleton_iff]
          exact (sInf_dist_velocity_eq_zero_iff hg_cont hK'_comp hK'_ne hK'U s (v₀ s)).mpr
            ⟨u, hu, hgu⟩
        · exact ⟨d', hd'_mem, u, hu, hgu⟩
      obtain ⟨L', hL'_disj, hL'_cov, hL'_props⟩ := ih hR_meas hcov_R
      refine ⟨(K', c', A') :: L', ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun q hq ↦ ?_, hL'_disj⟩
        have hqR : q.2.2 ⊆ R := (hL'_props q hq).2.2.2.2.2.2.1
        exact disjoint_sdiff_self_right.mono_right hqR
      · ext s
        simp only [List.mem_cons, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨p, rfl | hp, hs⟩
          · exact hs.1
          · exact ((hL'_props p hp).2.2.2.2.2.2.1 hs).1
        · intro hsA
          by_cases hsA' : s ∈ A'
          · exact ⟨(K', c', A'), Or.inl rfl, hsA'⟩
          · have hsR : s ∈ R := ⟨hsA, hsA'⟩
            rw [← hL'_cov] at hsR
            simp only [mem_iUnion, exists_prop] at hsR
            rcases hsR with ⟨p, hp, hsp⟩
            exact ⟨p, Or.inr hp, hsp⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨hK'_comp, hK'_ne, inter_subset_left, hc', ?_, hA'_meas, inter_subset_left, ?_⟩
          · intro x hx y hy
            have hxd : dist x d ≤ r := Metric.mem_closedBall.mp hx.2
            have hyd : dist y d ≤ r := Metric.mem_closedBall.mp hy.2
            calc dist x y ≤ dist x d + dist d y := dist_triangle x d y
              _ = dist x d + dist y d := by rw [dist_comm d y]
              _ ≤ r + r := add_le_add hxd hyd
              _ = 2 * r := by ring
          · intro s ⟨_, hs0⟩
            rw [mem_preimage, mem_singleton_iff] at hs0
            exact (sInf_dist_velocity_eq_zero_iff hg_cont hK'_comp hK'_ne hK'U s (v₀ s)).mp hs0
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL'_props p hp'
          exact ⟨h1, h2, h3, h4, h5, h6, h7.trans Set.sdiff_subset, h8⟩
    · have hcov' : ∀ s ∈ A, ∃ d' ∈ D', ∃ u ∈ K ∩ Metric.closedBall d' r, g s u = v₀ s := by
        intro s hsA
        rcases hcov s hsA with ⟨d', hd', u, hu, hgu⟩
        rcases List.mem_cons.mp hd' with rfl | hd'_mem
        · exact absurd ⟨u, hu⟩ hK'_ne
        · exact ⟨d', hd'_mem, u, hu, hgu⟩
      exact ih hA_meas hcov'

/-- **Filippov's Measurable Selection Theorem**: if `f` is a regular control flow field on
`[a, b]` with compact nonempty pseudometrizable control set `U`, `y` is continuous on `[a, b]`,
and `v` is an a.e. strongly measurable function on `[a, b]` lying in `f s (y s) '' U` almost
everywhere, then there exists an admissible control `u` on `[a, b]` with `f s (y s) (u s) = v s`
almost everywhere on `[a, b]`. -/
theorem exists_admissibleControl_of_mem_velocity
    {E U₀ : Type*} [NormedAddCommGroup E] [TopologicalSpace U₀]
    [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {y v : ℝ → E} (hy_cont : ContinuousOn y (Icc a b))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc a b)))
    (hv_mem : ∀ᵐ s ∂volume.restrict (Icc a b), v s ∈ (fun u ↦ f s (y s) u) '' U) :
    ∃ u : ℝ → U₀, IsAdmissibleControlOn U a b u ∧
      ∀ᵐ s ∂volume.restrict (Icc a b), f s (y s) (u s) = v s := by
  let : PseudoMetricSpace U₀ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U₀
  have hab : a ≤ b := hf.le
  let p : ℝ → ℝ := fun s ↦ (Set.projIcc a b hab s : ℝ)
  have hp_cont : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  have hp_mem : ∀ s, p s ∈ Icc a b := fun s ↦ (Set.projIcc a b hab s).property
  have hp_eq : ∀ s ∈ Icc a b, p s = s :=
    fun s hs ↦ congrArg Subtype.val (Set.projIcc_of_mem hab hs)
  let g : ℝ → U₀ → E := fun s u ↦ f (p s) (y (p s)) u
  have hg_cont : ContinuousOn (fun q : ℝ × U₀ ↦ g q.1 q.2) (Set.univ ×ˢ U) := by
    have hy_comp : Continuous (fun s : ℝ ↦ y (p s)) := hy_cont.comp_continuous hp_cont hp_mem
    have hmap : MapsTo (fun q : ℝ × U₀ ↦ ((p q.1, y (p q.1)), q.2)) (Set.univ ×ˢ U)
        ((Icc a b ×ˢ Set.univ) ×ˢ U) := fun q hq ↦ ⟨⟨hp_mem q.1, mem_univ _⟩, hq.2⟩
    have hq_cont : Continuous (fun q : ℝ × U₀ ↦ ((p q.1, y (p q.1)), q.2)) :=
      ((hp_cont.comp continuous_fst).prodMk (hy_comp.comp continuous_fst)).prodMk continuous_snd
    exact hf.continuousOn.comp hq_cont.continuousOn hmap
  let v₀ : ℝ → E := hv_meas.mk v
  have hv₀_sm : StronglyMeasurable v₀ := hv_meas.stronglyMeasurable_mk
  have hv₀_ae : v =ᵐ[volume.restrict (Icc a b)] v₀ := hv_meas.ae_eq_mk
  let ψU : ℝ × E → ℝ := fun z ↦ sInf ((fun u ↦ ‖g z.1 u - z.2‖) '' U)
  have hψU_cont : Continuous ψU := continuous_sInf_dist_velocity hg_cont hU_comp hU_ne Subset.rfl
  have hψU_meas : Measurable (fun s ↦ ψU (s, v₀ s)) :=
    (hψU_cont.comp_stronglyMeasurable (continuous_id.stronglyMeasurable.prodMk hv₀_sm)).measurable
  let S₀ : Set ℝ := Icc a b ∩ (fun s ↦ ψU (s, v₀ s)) ⁻¹' {0}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_Icc.inter (hψU_meas (measurableSet_singleton 0))
  have hS₀_ae : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ S₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv₀_ae, hv_mem] with s hs heqv hmem
    refine ⟨hs, ?_⟩
    rw [mem_preimage, mem_singleton_iff]
    refine (sInf_dist_velocity_eq_zero_iff hg_cont hU_comp hU_ne Subset.rfl s (v₀ s)).mpr ?_
    rcases hmem with ⟨u, huU, hgu⟩
    refine ⟨u, huU, ?_⟩
    dsimp only [g]
    rw [hp_eq s hs, show f s (y s) u = v s from hgu, heqv]
  have hS₀_sel : ∀ s ∈ S₀, ∃ u ∈ U, g s u = v₀ s := by
    intro s ⟨_, hs0⟩
    rw [mem_preimage, mem_singleton_iff] at hs0
    exact (sInf_dist_velocity_eq_zero_iff hg_cont hU_comp hU_ne Subset.rfl s (v₀ s)).mp hs0
  have hcover : ∀ r : ℝ, 0 < r → ∃ D : List U₀, U ⊆ ⋃ d ∈ D, Metric.closedBall d r := by
    intro r hr
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hU_comp.totallyBounded r hr
    refine ⟨ht_fin.toFinset.toList, ?_⟩
    intro u hu
    have hu' := ht_cov hu
    simp only [mem_iUnion, exists_prop] at hu' ⊢
    rcases hu' with ⟨d, hd, hball⟩
    exact ⟨d, ht_fin.mem_toFinset.mpr hd |> Finset.mem_toList.mpr,
      Metric.ball_subset_closedBall hball⟩
  let Good (k : ℕ) (L : List (Set U₀ × U₀ × Set ℝ)) : Prop :=
    L.Pairwise (fun p q ↦ Disjoint p.2.2 q.2.2) ∧
    (⋃ p ∈ L, p.2.2) = S₀ ∧
    ∀ p ∈ L,
      IsCompact p.1 ∧ p.1.Nonempty ∧ p.1 ⊆ U ∧ p.2.1 ∈ p.1 ∧
      (∀ x ∈ p.1, ∀ y ∈ p.1, dist x y ≤ (1 / 2 : ℝ) ^ k) ∧
      MeasurableSet p.2.2 ∧ p.2.2 ⊆ S₀ ∧ (∀ s ∈ p.2.2, ∃ u ∈ p.1, g s u = v₀ s)
  have hL0 : ∃ L, Good 0 L := by
    obtain ⟨D, hD⟩ := hcover (1 / 2) (by norm_num)
    have hcov0 : ∀ s ∈ S₀, ∃ d ∈ D, ∃ u ∈ U ∩ Metric.closedBall d (1 / 2), g s u = v₀ s := by
      intro s hs
      rcases hS₀_sel s hs with ⟨u, huU, hgu⟩
      have huD := hD huU
      simp only [mem_iUnion, exists_prop] at huD
      rcases huD with ⟨d, hd, hdball⟩
      exact ⟨d, hd, u, ⟨huU, hdball⟩, hgu⟩
    obtain ⟨L, hdisj, hcovL, hprops⟩ :=
      refine_cell_exists hg_cont hv₀_sm hU_comp Subset.rfl (1 / 2) D hS₀_meas hcov0
    refine ⟨L, hdisj, hcovL, fun p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hprops p hp
    refine ⟨h1, h2, h3, h4, fun x hx y hy ↦ ?_, h6, h7, h8⟩
    simpa only [pow_zero] using (h5 x hx y hy).trans (by norm_num)
  have hstep : ∀ (k : ℕ) (L : List (Set U₀ × U₀ × Set ℝ)), Good k L →
      ∃ L', Good (k + 1) L' ∧
        ∀ s ∈ S₀, ∀ p ∈ L, s ∈ p.2.2 → ∃ q ∈ L', s ∈ q.2.2 ∧ q.1 ⊆ p.1 := by
    intro k L ⟨hL_disj, hL_cov, hL_props⟩
    obtain ⟨D, hD⟩ := hcover ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
    have hrefine : ∀ p : Set U₀ × U₀ × Set ℝ, p ∈ L →
        ∃ Lp : List (Set U₀ × U₀ × Set ℝ),
          Lp.Pairwise (fun q₁ q₂ ↦ Disjoint q₁.2.2 q₂.2.2) ∧
          (⋃ q ∈ Lp, q.2.2) = p.2.2 ∧
          ∀ q ∈ Lp,
            IsCompact q.1 ∧ q.1.Nonempty ∧ q.1 ⊆ p.1 ∧ q.2.1 ∈ q.1 ∧
            (∀ x ∈ q.1, ∀ y ∈ q.1, dist x y ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
            MeasurableSet q.2.2 ∧ q.2.2 ⊆ p.2.2 ∧
            (∀ s ∈ q.2.2, ∃ u ∈ q.1, g s u = v₀ s) := by
      intro p hp
      obtain ⟨hK_c, _, hK_U, _, _, hA_m, _, hA_sel⟩ := hL_props p hp
      have hcovp : ∀ s ∈ p.2.2,
          ∃ d ∈ D, ∃ u ∈ p.1 ∩ Metric.closedBall d ((1 / 2 : ℝ) ^ (k + 2)), g s u = v₀ s := by
        intro s hs
        rcases hA_sel s hs with ⟨u, huK, hgu⟩
        have huD := hD (hK_U huK)
        simp only [mem_iUnion, exists_prop] at huD
        rcases huD with ⟨d, hd, hdball⟩
        exact ⟨d, hd, u, ⟨huK, hdball⟩, hgu⟩
      obtain ⟨Lp, hdisjp, hcovLp, hpropsp⟩ :=
        refine_cell_exists hg_cont hv₀_sm hK_c hK_U ((1 / 2 : ℝ) ^ (k + 2)) D hA_m hcovp
      refine ⟨Lp, hdisjp, hcovLp, fun q hq ↦ ?_⟩
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hpropsp q hq
      refine ⟨q1, q2, q3, q4, fun x hx y hy ↦ ?_, q6, q7, q8⟩
      calc dist x y ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := q5 x hx y hy
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
    let fref : {p // p ∈ L} → List (Set U₀ × U₀ × Set ℝ) :=
        fun p ↦ (hrefine p.val p.property).choose
    have hfref_spec : ∀ p : {p // p ∈ L},
        (fref p).Pairwise (fun q₁ q₂ ↦ Disjoint q₁.2.2 q₂.2.2) ∧
        (⋃ q ∈ fref p, q.2.2) = p.val.2.2 ∧
        ∀ q ∈ fref p,
          IsCompact q.1 ∧ q.1.Nonempty ∧ q.1 ⊆ p.val.1 ∧ q.2.1 ∈ q.1 ∧
          (∀ x ∈ q.1, ∀ y ∈ q.1, dist x y ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
          MeasurableSet q.2.2 ∧ q.2.2 ⊆ p.val.2.2 ∧
          (∀ s ∈ q.2.2, ∃ u ∈ q.1, g s u = v₀ s) := fun p ↦ (hrefine p.val p.property).choose_spec
    let L' : List (Set U₀ × U₀ × Set ℝ) := L.attach.flatMap fref
    refine ⟨L', ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun p _ ↦ (hfref_spec p).1, ?_⟩
        refine List.Pairwise.imp_of_mem (R := fun p₁ p₂ ↦ Disjoint p₁.val.2.2 p₂.val.2.2) ?_ ?_
        · intro p₁ p₂ _ _ hdisj q₁ hq₁ q₂ hq₂
          have h1 := ((hfref_spec p₁).2.2 q₁ hq₁).2.2.2.2.2.2.1
          have h2 := ((hfref_spec p₂).2.2 q₂ hq₂).2.2.2.2.2.2.1
          exact hdisj.mono h1 h2
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simpa using (List.pairwise_iff_getElem.mp hL_disj) i j
            (by simpa using hi) (by simpa using hj) hij
      · ext s
        simp only [L', List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
          mem_iUnion, exists_prop]
        constructor
        · rintro ⟨q, ⟨p, hp, hq⟩, hsq⟩
          exact (hL_props p hp).2.2.2.2.2.2.1 (((hfref_spec ⟨p, hp⟩).2.2 q hq).2.2.2.2.2.2.1 hsq)
        · intro hsS₀
          rw [← hL_cov] at hsS₀
          simp only [mem_iUnion, exists_prop] at hsS₀
          rcases hsS₀ with ⟨p, hp, hsp⟩
          rw [← (hfref_spec ⟨p, hp⟩).2.1] at hsp
          simp only [mem_iUnion, exists_prop] at hsp
          rcases hsp with ⟨q, hq, hsq⟩
          exact ⟨q, ⟨p, hp, hq⟩, hsq⟩
      · intro q hq
        rw [List.mem_flatMap] at hq
        rcases hq with ⟨⟨p, hp⟩, _, hqp⟩
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := (hfref_spec ⟨p, hp⟩).2.2 q hqp
        have hp_props := hL_props p hp
        exact ⟨q1, q2, q3.trans hp_props.2.2.1, q4, q5, q6, q7.trans hp_props.2.2.2.2.2.2.1, q8⟩
    · intro s _ p hp hsp
      have hsp' : s ∈ ⋃ q ∈ fref ⟨p, hp⟩, q.2.2 := by rwa [(hfref_spec ⟨p, hp⟩).2.1]
      simp only [mem_iUnion, exists_prop] at hsp'
      rcases hsp' with ⟨q, hq, hsq⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, hq⟩, hsq,
        ((hfref_spec ⟨p, hp⟩).2.2 q hq).2.2.1⟩
  let u₀ : U₀ := hU_ne.some
  have hu₀ : u₀ ∈ U := hU_ne.some_mem
  let base : {L : List (Set U₀ × U₀ × Set ℝ) // Good 0 L} := ⟨hL0.choose, hL0.choose_spec⟩
  let next : ∀ k : ℕ, {L : List (Set U₀ × U₀ × Set ℝ) // Good k L} →
      {L' : List (Set U₀ × U₀ × Set ℝ) // Good (k + 1) L'} :=
    fun k prev ↦ ⟨(hstep k prev.val prev.property).choose,
        (hstep k prev.val prev.property).choose_spec.1⟩
  let seq : ∀ k : ℕ, {L : List (Set U₀ × U₀ × Set ℝ) // Good k L} := fun k ↦ Nat.rec base next k
  let u_seq : ℕ → ℝ → U₀ := fun k ↦ evalControlList u₀ (seq k).val
  have hu_sm : ∀ k, StronglyMeasurable (u_seq k) := fun k ↦
    evalControlList_stronglyMeasurable u₀ fun p hp ↦ ((seq k).property.2.2 p hp).2.2.2.2.2.1
  have hu_mem : ∀ k s, u_seq k s ∈ U := fun k s ↦
    evalControlList_mem u₀ hu₀ (fun p hp ↦
      ⟨((seq k).property.2.2 p hp).2.2.2.1, ((seq k).property.2.2 p hp).2.2.1⟩) s
  have hu_step_dist : ∀ k s, dist (u_seq (k + 1) s) (u_seq k s) ≤ (1 / 2 : ℝ) ^ k := by
    intro k s
    by_cases hs : s ∈ S₀
    · have hs_cov : s ∈ ⋃ p ∈ (seq k).val, p.2.2 := by rw [(seq k).property.2.1]; exact hs
      simp only [mem_iUnion, exists_prop] at hs_cov
      rcases hs_cov with ⟨p, hp, hsp⟩
      obtain ⟨q, hq, hsq, hqp⟩ := (hstep k (seq k).val (seq k).property).choose_spec.2 s hs p hp hsp
      have heq_k : u_seq k s = p.2.1 := evalControlList_eq_of_mem u₀ (seq k).property.1 hp hsp
      have heq_k1 : u_seq (k + 1) s = q.2.1 :=
        evalControlList_eq_of_mem u₀ (seq (k + 1)).property.1 hq hsq
      rw [heq_k1, heq_k]
      have hc_p : p.2.1 ∈ p.1 := ((seq k).property.2.2 p hp).2.2.2.1
      have hc_q : q.2.1 ∈ p.1 := hqp ((seq (k + 1)).property.2.2 q hq).2.2.2.1
      exact ((seq k).property.2.2 p hp).2.2.2.2.1 q.2.1 hc_q p.2.1 hc_p
    · have hnot_k : ∀ p ∈ (seq k).val, s ∉ p.2.2 := fun p hp hsp ↦
        hs (((seq k).property.2.2 p hp).2.2.2.2.2.2.1 hsp)
      have hnot_k1 : ∀ p ∈ (seq (k + 1)).val, s ∉ p.2.2 := fun p hp hsp ↦
        hs (((seq (k + 1)).property.2.2 p hp).2.2.2.2.2.2.1 hsp)
      dsimp only [u_seq]
      rw [evalControlList_eq_base u₀ hnot_k1, evalControlList_eq_base u₀ hnot_k, dist_self]
      positivity
  have hu_cauchy : ∀ s, CauchySeq (fun k ↦ u_seq k s) := fun s ↦
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k ↦ by
      rw [dist_comm]
      simpa only [one_mul] using hu_step_dist k s
  have hu_conv : ∀ s, ∃ u_val ∈ U, Tendsto (fun k ↦ u_seq k s) atTop (𝓝 u_val) := fun s ↦ by
    obtain ⟨u_val, hu_val, φ, hφ_mono, hφ_lim⟩ := hU_comp.isSeqCompact fun k ↦ hu_mem k s
    exact ⟨u_val, hu_val, tendsto_nhds_of_cauchySeq_of_subseq (hu_cauchy s)
      hφ_mono.tendsto_atTop hφ_lim⟩
  let u : ℝ → U₀ := fun s ↦ (hu_conv s).choose
  have hu_val_mem : ∀ s, u s ∈ U := fun s ↦ (hu_conv s).choose_spec.1
  have hu_tend : ∀ s, Tendsto (fun k ↦ u_seq k s) atTop (𝓝 (u s)) := fun s ↦
    (hu_conv s).choose_spec.2
  have hu_sm : StronglyMeasurable u :=
    stronglyMeasurable_of_tendsto atTop hu_sm (tendsto_pi_nhds.mpr hu_tend)
  refine ⟨u, isAdmissibleControlOn_iff.mpr ⟨fun s _ ↦ hu_val_mem s, hu_sm.aestronglyMeasurable⟩,
    ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hS₀_ae, hv₀_ae] with s hs hsS₀ heqv
  have hw_ex : ∀ k : ℕ, ∃ w_k ∈ U, g s w_k = v₀ s ∧ dist w_k (u_seq k s) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hs_cov : s ∈ ⋃ p ∈ (seq k).val, p.2.2 := by rw [(seq k).property.2.1]; exact hsS₀
    simp only [mem_iUnion, exists_prop] at hs_cov
    rcases hs_cov with ⟨p, hp, hsp⟩
    have hp_props := (seq k).property.2.2 p hp
    rcases hp_props.2.2.2.2.2.2.2 s hsp with ⟨w_k, hw_k, hgw⟩
    have heq_k : u_seq k s = p.2.1 := evalControlList_eq_of_mem u₀ (seq k).property.1 hp hsp
    refine ⟨w_k, hp_props.2.2.1 hw_k, hgw, ?_⟩
    rw [heq_k]
    exact hp_props.2.2.2.2.1 w_k hw_k p.2.1 hp_props.2.2.2.1
  choose w hwU hgw hw_dist using hw_ex
  have hw_tend : Tendsto w atTop (𝓝 (u s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hu_tend s) (ε / 2) (by linarith)
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 : dist (u_seq k s) (u s) < ε / 2 := hN₁ k (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 2 : ℝ) ^ k < ε / 2 := by
      have := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    calc dist (w k) (u s) ≤ dist (w k) (u_seq k s) + dist (u_seq k s) (u s) :=
          dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ k + ε / 2 := add_lt_add_of_le_of_lt (hw_dist k) h1
      _ < ε := by linarith
  have hfg_tend : Tendsto (fun k ↦ g s (w k)) atTop (𝓝 (g s (u s))) := by
    have hg_cont_s : ContinuousOn (fun u' ↦ g s u') U := by
      have hmap : MapsTo (fun u' : U₀ ↦ (s, u')) U (Set.univ ×ˢ U) :=
        fun u' hu' ↦ ⟨mem_univ _, hu'⟩
      exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    exact (hg_cont_s (u s) (hu_val_mem s)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hw_tend, Eventually.of_forall hwU⟩)
  have hfg_const : (fun k ↦ g s (w k)) = fun _ ↦ v₀ s := funext hgw
  rw [hfg_const] at hfg_tend
  have heq_g : g s (u s) = v₀ s := tendsto_nhds_unique hfg_tend tendsto_const_nhds
  dsimp only [g] at heq_g
  rw [hp_eq s hs] at heq_g
  rw [heq_g, ← heqv]

end FilippovSelection

/-! ### 2. Filippov Trajectory Compactness -/

section FilippovCompactness

private lemma exists_subseq_tendstoUniformlyOn_of_lipschitz_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b R L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {y : ℕ → ℝ → E}
    (hy_bdd : ∀ j, ∀ s ∈ Icc a b, ‖y j s‖ ≤ R)
    (hy_lip : ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖y j t - y j s‖ ≤ L * |t - s|) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E), StrictMono φ ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc a b) := by
  have hy_cont : ∀ j, ContinuousOn (y j) (Icc a b) := fun j ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
      exact hy_lip j s hs t ht).continuousOn
  let Y (j : ℕ) : BoundedContinuousFunction (Icc a b) E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc a b ↦ y j t.val, (hy_cont j).comp_continuous continuous_subtypeVal Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) (range Y) ?_ ?_
    · rintro _ t ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy_bdd j t.val t.property
    · rw [Equicontinuous]
      intro t₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      set δ : ℝ := ε / (2 * (L + 1))
      refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ (div_pos hε (by positivity)),
        fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
      change dist (y j t₁.val) (y j t₂.val) < ε
      rw [dist_eq_norm]
      have h1 : |t₁.val - t₀.val| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
      have h2 : |t₂.val - t₀.val| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
      have htri : |t₁.val - t₂.val| ≤ |t₁.val - t₀.val| + |t₂.val - t₀.val| := by
        simpa only [sub_sub_sub_cancel_right] using abs_sub (t₁.val - t₀.val) (t₂.val - t₀.val)
      have hdist : |t₁.val - t₂.val| < 2 * δ := by linarith
      calc ‖y j t₁.val - y j t₂.val‖
        _ ≤ L * |t₁.val - t₂.val| := hy_lip j t₂.val t₂.property t₁.val t₁.property
        _ ≤ (L + 1) * |t₁.val - t₂.val| := by nlinarith [abs_nonneg (t₁.val - t₂.val)]
        _ < (L + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by dsimp only [δ]; field_simp
  obtain ⟨Y_lim, _, φ, hψ_mono, hψ_lim⟩ := hY_compact.isSeqCompact fun j ↦
    subset_closure (mem_range_self j)
  refine ⟨φ, IccExtend hab Y_lim.toContinuousMap, hψ_mono, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩
  rw [dist_comm]
  calc dist (y (φ r) t) (IccExtend hab Y_lim.toContinuousMap t)
    _ = dist (Y (φ r) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) := by simp [Y, IccExtend_of_mem hab _ ht]
    _ ≤ dist (Y (φ r)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
    _ < ε := hN r hr

private lemma tube_uniform_velocity_near_point {E U₀ : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U₀] {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU_comp : IsCompact U)
    {s : ℝ} (hs : s ∈ Icc a b) (y₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ Icc a b, |τ - s| < δ → ∀ x' : E, ‖x' - y₀‖ < δ → ∀ u ∈ U,
      ‖f τ x' u - f s y₀ u‖ < ε := by
  let F : ((ℝ × E) × U₀) → E := fun q ↦ f q.1.1 q.1.2 q.2
  have hF_cont : ContinuousOn F ((Icc a b ×ˢ Set.univ) ×ˢ U) := hf.continuousOn
  have hsub : ∀ u : U, ∃ δu > 0, ∃ W ∈ 𝓝 u,
      ∀ τ ∈ Icc a b, |τ - s| < δu → ∀ x' : E, ‖x' - y₀‖ < δu → ∀ u' : U, u' ∈ W →
        ‖F ((τ, x'), u'.val) - F ((s, y₀), u.val)‖ < ε / 2 := by
    intro u
    have hmem_dom : ((s, y₀), u.val) ∈ (Icc a b ×ˢ Set.univ) ×ˢ U :=
      ⟨⟨hs, mem_univ _⟩, u.property⟩
    have hcont_at : ContinuousWithinAt F ((Icc a b ×ˢ Set.univ) ×ˢ U) ((s, y₀), u.val) :=
      hF_cont ((s, y₀), u.val) hmem_dom
    have hcont_sub : ContinuousAt
        (fun p : ((Icc a b × E) × U) ↦ F ((p.1.1.val, p.1.2), p.2.val))
        ((⟨s, hs⟩, y₀), u) := by
      have hmap : MapsTo (fun p : ((Icc a b × E) × U) ↦ ((p.1.1.val, p.1.2), p.2.val))
          Set.univ ((Icc a b ×ˢ Set.univ) ×ˢ U) :=
              fun p _ ↦ ⟨⟨p.1.1.property, mem_univ _⟩, p.2.property⟩
      have hp_cont : Continuous (fun p : ((Icc a b × E) × U) ↦ ((p.1.1.val, p.1.2), p.2.val)) :=
        (((continuous_subtypeVal.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst)).prodMk
            (continuous_subtypeVal.comp continuous_snd)
      exact (hF_cont.comp_continuous hp_cont (fun p ↦ hmap (mem_univ p))).continuousAt
    rw [Metric.continuousAt_iff'] at hcont_sub
    have hnb := hcont_sub (ε / 2) (by linarith)
    rw [eventually_nhds_iff] at hnb
    rcases hnb with ⟨O, hO_sub, hO_open, hO_mem⟩
    have hprod_mem : O ∈ 𝓝 ((⟨s, hs⟩, y₀), u) := hO_open.mem_nhds hO_mem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_mem
    rcases hprod_mem with ⟨V₁, hV₁, W, hW, hVW⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hV₁
    rcases hV₁ with ⟨V_t, hV_t, V_x, hV_x, hVtx⟩
    obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.mem_nhds_iff.mp hV_t
    obtain ⟨δ₂, hδ₂, hball_x⟩ := Metric.mem_nhds_iff.mp hV_x
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, W, hW, fun τ hτ hτd x' hx'd u' hu'W ↦ ?_⟩
    have ht_mem : (⟨τ, hτ⟩ : Icc a b) ∈ V_t := hball_t (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hτd.trans_le (min_le_left _ _))
    have hx_mem : x' ∈ V_x := hball_x (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hx'd.trans_le (min_le_right _ _))
    have hpair := hO_sub _ (hVW (mk_mem_prod (hVtx (mk_mem_prod ht_mem hx_mem)) hu'W))
    simpa only [dist_eq_norm] using hpair
  choose δu hδu W hW hsub_bd using hsub
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun u : U ↦ interior (W u))
    (fun _ ↦ isOpen_interior) (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_interior_iff_mem_nhds.mpr (hW u)⟩)
  let δ : ℝ := if hne : t.Nonempty then t.inf' hne δu else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro u _
      exact hδu u
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, fun τ hτ hτd x' hx'd u' hu'U ↦ ?_⟩
  have hu'_cov : (⟨u', hu'U⟩ : U) ∈ ⋃ u ∈ t, interior (W u) := ht (mem_univ (⟨u', hu'U⟩ : U))
  simp only [mem_iUnion, exists_prop] at hu'_cov
  rcases hu'_cov with ⟨u, hut, hu'W⟩
  have hne : t.Nonempty := ⟨u, hut⟩
  have hδ_le : δ ≤ δu u := by
    dsimp only [δ]
    split_ifs
    exact Finset.inf'_le δu hut
  have h1 := hsub_bd u τ hτ (hτd.trans_le hδ_le) x' (hx'd.trans_le hδ_le) ⟨u', hu'U⟩
    (interior_subset hu'W)
  have h2 := hsub_bd u s hs (by simpa only [sub_self, abs_zero] using hδu u) y₀
    (by simpa only [sub_self, norm_zero] using hδu u) ⟨u', hu'U⟩ (interior_subset hu'W)
  calc ‖f τ x' u' - f s y₀ u'‖
    _ = ‖(F ((τ, x'), u') - F ((s, y₀), u.val)) - (F ((s, y₀), u') - F ((s, y₀), u.val))‖ := by
        dsimp only [F]; abel_nf
    _ ≤ ‖F ((τ, x'), u') - F ((s, y₀), u.val)‖ + ‖F ((s, y₀), u') - F ((s, y₀), u.val)‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Filippov Trajectory Compactness Theorem**: given a regular control flow field `f` on
`[a, b]` with compact nonempty pseudometrizable control set `U` and convex velocity sets
`f s x '' U`, converging initial states `x_seq j → x`, and admissible controls `u_seq j` on
`[a, b]`, there exist a subsequence `φ` and an admissible control `u_lim` on `[a, b]` such that
`controlFlow f · a (x_seq (φ r)) (u_seq (φ r))` converges uniformly on `[a, b]` to
`controlFlow f · a x u_lim`. -/
theorem exists_subseq_tendstoUniformlyOn_controlFlow
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U a b)
    {x_seq : ℕ → E} {x : E} (hx_tend : Tendsto x_seq atTop (𝓝 x))
    {u_seq : ℕ → ℝ → U₀} (hu_seq : ∀ j, IsAdmissibleControlOn U a b (u_seq j)) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → U₀),
      StrictMono φ ∧ IsAdmissibleControlOn U a b u_lim ∧
        TendstoUniformlyOn (fun r s ↦ controlFlow f s a (x_seq (φ r)) (u_seq (φ r)))
          (fun s ↦ controlFlow f s a x u_lim) atTop (Icc a b) := by
  rcases hf.le.eq_or_lt with rfl | hab
  · obtain ⟨u₀, hu₀⟩ := hU_ne
    refine ⟨id, fun _ ↦ u₀, strictMono_id, isAdmissibleControlOn_const a a hu₀, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_tend ε hε
    refine eventually_atTop.mpr ⟨N, fun r hr s hs ↦ ?_⟩
    have hsa : s = a := le_antisymm hs.2 hs.1
    subst hsa
    simpa only [id_eq, controlFlow_self, dist_comm] using hN r hr
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx_tend 1 zero_lt_one
    let R₀ : ℝ := (‖x‖ + 1) + ∑ j ∈ Finset.range N₀, ‖x_seq j‖
    have hx_bdd : ∀ j, ‖x_seq j‖ ≤ R₀ := fun j ↦ by
      by_cases hj : j < N₀
      · have hle := Finset.single_le_sum (fun i _ ↦ norm_nonneg (x_seq i))
          (Finset.mem_range.mpr hj)
        linarith [norm_nonneg x]
      · have hd : ‖x_seq j - x‖ < 1 := by
          simpa only [dist_eq_norm] using hN₀ j (not_lt.mp hj)
        have htri : ‖x_seq j‖ ≤ ‖x‖ + ‖x_seq j - x‖ := by
          calc ‖x_seq j‖ = ‖x + (x_seq j - x)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x_seq j - x‖ := norm_add_le _ _
        have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N₀) ↦ norm_nonneg (x_seq i)
        linarith
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU_comp
    let y_seq : ℕ → ℝ → E := fun j s ↦ controlFlow f s a (x_seq j) (u_seq j)
    let R : ℝ := R₀ + (M₀ + Lf * R₀) * (b - a) * Real.exp (Lf * (b - a))
    have hy_bdd : ∀ j, ∀ s ∈ Icc a b, ‖y_seq j s‖ ≤ R := fun j s hs ↦ by
      have h1 := norm_controlFlow_le hf hU_comp (hu_seq j) hM₀_nn hM₀ hs
        (left_mem_Icc.mpr hf.le) (x_seq j)
      have h2 : (M₀ + Lf * ‖x_seq j‖) * (b - a) * Real.exp (Lf * (b - a)) ≤
          (M₀ + Lf * R₀) * (b - a) * Real.exp (Lf * (b - a)) := by
        gcongr; exacts [hf.lip_nonneg, hx_bdd j]
      exact h1.trans (add_le_add (hx_bdd j) h2)
    let Mf : ℝ := M₀ + Lf * R
    have hMf_nn : 0 ≤ Mf :=
      add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg
        ((norm_nonneg _).trans (hy_bdd 0 a (left_mem_Icc.mpr hf.le))))
    have hf_bdd : ∀ j, ∀ τ ∈ Icc a b, ‖f τ (y_seq j τ) (u_seq j τ)‖ ≤ Mf := fun j τ hτ ↦
      (hf.norm_le_add_mul hM₀ hτ ((hu_seq j).mem_of_mem_Icc hτ) (y_seq j τ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy_bdd j τ hτ) hf.lip_nonneg))
    have hy_lip : ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖y_seq j t - y_seq j s‖ ≤ Mf * |t - s| := by
      intro j s hs t ht
      have hsub_le : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q →
          ‖y_seq j q - y_seq j p‖ ≤ Mf * (q - p) := by
        intro p hp q hq hpq
        have hint_ab : IntegrableOn (fun τ ↦ f τ (y_seq j τ) (u_seq j τ)) (Icc a b) :=
          (hf.isCaratheodoryLipschitzOn hU_comp (hu_seq j)).integrableOn_comp
            (continuousOn_controlFlow_forward hf hU_comp (hu_seq j)
              (left_mem_Icc.mpr hf.le) (x_seq j))
        have hii_ap : IntervalIntegrable (fun τ ↦ f τ (y_seq j τ) (u_seq j τ)) volume a p :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hp.1).mpr
            (hint_ab.mono_set (Icc_subset_Icc_right hp.2))
        have hii_pq : IntervalIntegrable (fun τ ↦ f τ (y_seq j τ) (u_seq j τ)) volume p q :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
            (hint_ab.mono_set (Icc_subset_Icc hp.1 hq.2))
        have hqp : y_seq j q - y_seq j p = ∫ τ in p..q, f τ (y_seq j τ) (u_seq j τ) := by
          have hp_eq := controlFlow_eq_add_intervalIntegral hf hU_comp (hu_seq j)
            (left_mem_Icc.mpr hf.le) (x_seq j) p hp
          have hq_eq := controlFlow_eq_add_intervalIntegral hf hU_comp (hu_seq j)
            (left_mem_Icc.mpr hf.le) (x_seq j) q hq
          change y_seq j p = x_seq j + ∫ τ in a..p, f τ (y_seq j τ) (u_seq j τ) at hp_eq
          change y_seq j q = x_seq j + ∫ τ in a..q, f τ (y_seq j τ) (u_seq j τ) at hq_eq
          rw [hq_eq, hp_eq, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_add_adjacent_intervals hii_ap hii_pq, add_sub_cancel_left]
        rw [hqp]
        calc ‖∫ τ in p..q, f τ (y_seq j τ) (u_seq j τ)‖
          _ ≤ Mf * |q - p| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
              rw [uIoc_of_le hpq] at hτ
              exact hf_bdd j τ ⟨hp.1.trans hτ.1.le, hτ.2.trans hq.2⟩
          _ = Mf * (q - p) := by rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
      rcases le_total s t with hst | hts
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hsub_le s hs t ht hst
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hsub_le t ht s hs hts
    obtain ⟨φ, y_lim, hφ_mono, hy_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_lipschitz_Icc hf.le hMf_nn hy_bdd hy_lip
    have hy_lim_lip : LipschitzOnWith (Real.toNNReal Mf) y_lim (Icc a b) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro t ht s hs
      rw [Real.coe_toNNReal _ hMf_nn, dist_eq_norm, Real.dist_eq]
      exact le_of_tendsto ((hy_unif.tendsto_at ht).sub (hy_unif.tendsto_at hs)).norm
        (Eventually.of_forall fun r ↦ hy_lip (φ r) s hs t ht)
    have hy_lim_cont : ContinuousOn y_lim (Icc a b) := hy_lim_lip.continuousOn
    have hy_lim_a : y_lim a = x := tendsto_nhds_unique
      (hy_unif.tendsto_at (left_mem_Icc.mpr hf.le))
      ((hx_tend.comp hφ_mono.tendsto_atTop).congr fun r ↦ by simp [y_seq])
    obtain ⟨v, hv_int, hv_rep, hv_deriv⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hf.le hy_lim_lip
    have hv_aestr : AEStronglyMeasurable v (volume.restrict (Icc a b)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hf.le).mp hv_int).aestronglyMeasurable
    have hv_mem : ∀ᵐ s ∂volume.restrict (Icc a b), v s ∈ (fun u ↦ f s (y_lim s) u) '' U := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne_a : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
      have hne_b : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_deriv, hne_a, hne_b]
        with s hs_der hsa hsb hs
      have hdt : HasDerivAt y_lim (v s) s := (hs_der hs).1
      have hs_Ioo : s ∈ Ioo a b := ⟨hs.1.lt_of_ne' hsa, hs.2.lt_of_ne hsb⟩
      let K_s : Set E := (fun u ↦ f s (y_lim s) u) '' U
      have hKs_conv : Convex ℝ K_s := hasConvexVelocitySetOn_iff.mp hconv s hs (y_lim s)
      have hKs_closed : IsClosed K_s := by
        have hf_u : ContinuousOn (fun u ↦ f s (y_lim s) u) U := by
          have hmap : MapsTo (fun u : U₀ ↦ ((s, y_lim s), u)) U ((Icc a b ×ˢ Set.univ) ×ˢ U) :=
            fun u hu ↦ ⟨⟨hs, mem_univ _⟩, hu⟩
          exact hf.continuousOn.comp
            ((continuous_const.prodMk continuous_const).prodMk continuous_id).continuousOn hmap
        exact (hU_comp.image_of_continuousOn hf_u).isClosed
      change v s ∈ K_s
      rw [← hKs_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, htube⟩ := tube_uniform_velocity_near_point hf hU_comp hs (y_lim s)
        (by linarith : 0 < ε / 4)
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (y_lim (s + h) - y_lim s)) (𝓝[>] 0) (𝓝 (v s)) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hdt
        have h2 : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[≠] s) := by
          rw [tendsto_nhdsWithin_iff]
          have h0 : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝 s) := by
            simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := s)).add
              ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
          refine ⟨h0, Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦
            ne_of_gt (lt_add_of_pos_right s hh)⟩
        exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
      have h_ev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖h⁻¹ • (y_lim (s + h) - y_lim s) - v s‖ < ε / 4 := by
        simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hslope (ε / 4) (by linarith)
      let h_cap : ℝ := min (b - s) (min δ (δ / (2 * (Mf + 1))))
      have hh_cap_pos : 0 < h_cap :=
        lt_min (sub_pos.mpr hs_Ioo.2) (lt_min hδ_pos (div_pos hδ_pos (by positivity)))
      obtain ⟨h, hh_slope, hh_Ioo⟩ := (h_ev1.and (Ioo_mem_nhdsGT hh_cap_pos)).exists
      have hh_pos : 0 < h := hh_Ioo.1
      have hsh_Icc : s + h ∈ Icc a b :=
        ⟨hs.1.trans (by linarith), by linarith [hh_Ioo.2.trans_le (min_le_left _ _)]⟩
      have hh_lt_δ : h < δ := hh_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hMf_h : Mf * h < δ / 2 := by
        by_cases hMf0 : Mf = 0
        · rw [hMf0, zero_mul]; exact half_pos hδ_pos
        · have hpos : 0 < Mf := lt_of_le_of_ne hMf_nn (Ne.symm hMf0)
          have hlt : h < δ / (2 * (Mf + 1)) :=
            hh_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have h1 : Mf * h < Mf * (δ / (2 * (Mf + 1))) := mul_lt_mul_of_pos_left hlt hpos
          have hmf1 : 0 < Mf + 1 := by linarith
          have hle1 : Mf / (Mf + 1) ≤ 1 := (div_le_one hmf1).mpr (by linarith)
          have h2 : Mf * (δ / (2 * (Mf + 1))) ≤ δ / 2 := by
            calc Mf * (δ / (2 * (Mf + 1))) = (Mf / (Mf + 1)) * (δ / 2) := by
                  field_simp [hmf1.ne']
              _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
              _ = δ / 2 := one_mul _
          linarith
      let η : ℝ := min (δ / 2) (h * ε / 10)
      have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
      obtain ⟨N, hN⟩ :=
        Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hy_unif) η hη_pos)
      let j := φ N
      have hj_unif : ∀ τ ∈ Icc a b, ‖y_seq j τ - y_lim τ‖ < η := fun τ hτ ↦ by
        have := hN N le_rfl τ hτ; rwa [dist_comm, dist_eq_norm] at this
      have hdiff_quot :
          ‖h⁻¹ • (y_lim (s + h) - y_lim s) - h⁻¹ • (y_seq j (s + h) - y_seq j s)‖ < ε / 4 := by
        have heq : h⁻¹ • (y_lim (s + h) - y_lim s) - h⁻¹ • (y_seq j (s + h) - y_seq j s) =
            h⁻¹ • ((y_lim (s + h) - y_seq j (s + h)) - (y_lim s - y_seq j s)) := by
          rw [← smul_sub]; congr 1; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos]
        have h1 : ‖y_lim (s + h) - y_seq j (s + h)‖ < h * ε / 10 := by
          rw [norm_sub_rev]; exact (hj_unif (s + h) hsh_Icc).trans_le (min_le_right _ _)
        have h2 : ‖y_lim s - y_seq j s‖ < h * ε / 10 := by
          rw [norm_sub_rev]; exact (hj_unif s hs).trans_le (min_le_right _ _)
        calc h⁻¹ * ‖(y_lim (s + h) - y_seq j (s + h)) - (y_lim s - y_seq j s)‖
          _ ≤ h⁻¹ * (‖y_lim (s + h) - y_seq j (s + h)‖ + ‖y_lim s - y_seq j s‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh_pos.le)
          _ < h⁻¹ * (h * ε / 10 + h * ε / 10) :=
              mul_lt_mul_of_pos_left (add_lt_add h1 h2) (inv_pos.mpr hh_pos)
          _ = ε / 5 := by field_simp; ring
          _ < ε / 4 := by linarith
      let g_j : ℝ → E := fun τ ↦ f τ (y_seq j τ) (u_seq j τ)
      let g_s : ℝ → E := fun τ ↦ f s (y_lim s) (u_seq j τ)
      have hgj_int_ab : IntegrableOn g_j (Icc a b) :=
        (hf.isCaratheodoryLipschitzOn hU_comp (hu_seq j)).integrableOn_comp
          (continuousOn_controlFlow_forward hf hU_comp (hu_seq j)
            (left_mem_Icc.mpr hf.le) (x_seq j))
      have hsub_Ioc : Ioc s (s + h) ⊆ Icc a b := fun τ hτ ↦
        ⟨hs.1.trans hτ.1.le, hτ.2.trans hsh_Icc.2⟩
      have hgj_int : IntegrableOn g_j (Ioc s (s + h)) := hgj_int_ab.mono_set hsub_Ioc
      have hgs_int : IntegrableOn g_s (Ioc s (s + h)) := by
        have hf_const : IsControlFlowFieldOn (fun _ _ u ↦ f s (y_lim s) u) U a b 0 := by
          refine isControlFlowFieldOn_iff.mpr ⟨hf.le, le_rfl, ?_, fun _ _ _ _ _ _ ↦ by
            simp only [sub_self, norm_zero, zero_mul, le_refl]⟩
          have hmap : MapsTo (fun q : (ℝ × E) × U₀ ↦ ((s, y_lim s), q.2))
              ((Icc a b ×ˢ Set.univ) ×ˢ U) ((Icc a b ×ˢ Set.univ) ×ˢ U) :=
            fun q hq ↦ ⟨⟨hs, mem_univ _⟩, hq.2⟩
          exact hf.continuousOn.comp
            ((continuous_const.prodMk continuous_const).prodMk continuous_snd).continuousOn hmap
        exact ((hf_const.isCaratheodoryLipschitzOn hU_comp (hu_seq j)).integrableOn_comp
          (continuousOn_const (c := (0 : E)))).mono_set hsub_Ioc
      have hvol_real : volume.real (Ioc s (s + h)) = h := by
        rw [Measure.real_def, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal hh_pos.le]
      have h_avg_eq : h⁻¹ • (y_seq j (s + h) - y_seq j s) = ⨍ τ in Ioc s (s + h), g_j τ := by
        have hsa_eq := controlFlow_eq_add_intervalIntegral hf hU_comp (hu_seq j)
          (left_mem_Icc.mpr hf.le) (x_seq j) s hs
        have hsh_eq := controlFlow_eq_add_intervalIntegral hf hU_comp (hu_seq j)
          (left_mem_Icc.mpr hf.le) (x_seq j) (s + h) hsh_Icc
        have hii_as : IntervalIntegrable g_j volume a s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hgj_int_ab.mono_set (Icc_subset_Icc_right hs.2))
        have hii_sh : IntervalIntegrable g_j volume s (s + h) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hgj_int
        have hdiff_int : y_seq j (s + h) - y_seq j s = ∫ τ in s..(s + h), g_j τ := by
          change y_seq j s = x_seq j + ∫ τ in a..s, g_j τ at hsa_eq
          change y_seq j (s + h) = x_seq j + ∫ τ in a..(s + h), g_j τ at hsh_eq
          rw [hsh_eq, hsa_eq, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_add_adjacent_intervals hii_as hii_sh, add_sub_cancel_left]
        rw [hdiff_int, intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.setAverage_eq, hvol_real]
      let z : E := ⨍ τ in Ioc s (s + h), g_s τ
      have hz_mem : z ∈ K_s := by
        have hvol0 : volume (Ioc s (s + h)) ≠ 0 := by
          rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
        have hvol_top : volume (Ioc s (s + h)) ≠ ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
        refine hKs_conv.set_average_mem hKs_closed hvol0 hvol_top ?_ hgs_int
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact ⟨u_seq j τ, (hu_seq j).mem_of_mem_Icc (hsub_Ioc hτ), rfl⟩
      have h_avg_diff : ‖(⨍ τ in Ioc s (s + h), g_j τ) - z‖ ≤ ε / 4 := by
        have hsub_avg : (⨍ τ in Ioc s (s + h), g_j τ) - z =
            h⁻¹ • ∫ τ in s..(s + h), (g_j τ - g_s τ) := by
          dsimp only [z]
          rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, hvol_real, ← smul_sub,
            ← integral_sub hgj_int hgs_int, ← intervalIntegral.integral_of_le (by linarith)]
        rw [hsub_avg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos]
        have hint_bd : ‖∫ τ in s..(s + h), (g_j τ - g_s τ)‖ ≤ (ε / 4) * h := by
          calc ‖∫ τ in s..(s + h), (g_j τ - g_s τ)‖
            _ ≤ (ε / 4) * |(s + h) - s| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
                rw [uIoc_of_le (by linarith)] at hτ
                have hτ_Icc : τ ∈ Icc a b := hsub_Ioc hτ
                have hτ_dist : |τ - s| < δ := by
                  rw [abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2, hh_lt_δ]
                have hy_dist : ‖y_seq j τ - y_lim s‖ < δ := by
                  have htri : ‖y_seq j τ - y_lim s‖ ≤
                      ‖y_seq j τ - y_lim τ‖ + ‖y_lim τ - y_lim s‖ := by
                    calc ‖y_seq j τ - y_lim s‖ =
                        ‖(y_seq j τ - y_lim τ) + (y_lim τ - y_lim s)‖ := by abel_nf
                      _ ≤ ‖y_seq j τ - y_lim τ‖ + ‖y_lim τ - y_lim s‖ := norm_add_le _ _
                  have h1 : ‖y_seq j τ - y_lim τ‖ < δ / 2 :=
                    (hj_unif τ hτ_Icc).trans_le (min_le_left _ _)
                  have h2 : ‖y_lim τ - y_lim s‖ ≤ Mf * h := by
                    have := hy_lim_lip.dist_le_mul τ hτ_Icc s hs
                    rw [Real.coe_toNNReal _ hMf_nn, dist_eq_norm, Real.dist_eq,
                      abs_of_pos (sub_pos.mpr hτ.1)] at this
                    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hMf_nn)
                  linarith
                exact (htube τ hτ_Icc hτ_dist (y_seq j τ) hy_dist (u_seq j τ)
                  ((hu_seq j).mem_of_mem_Icc hτ_Icc)).le
            _ = (ε / 4) * h := by rw [add_sub_cancel_left, abs_of_pos hh_pos]
        calc h⁻¹ * ‖∫ τ in s..(s + h), (g_j τ - g_s τ)‖
          _ ≤ h⁻¹ * ((ε / 4) * h) := mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hh_pos.le)
          _ = ε / 4 := by field_simp [hh_pos.ne']
      refine ⟨z, hz_mem, ?_⟩
      rw [dist_eq_norm]
      calc ‖v s - z‖
        _ = ‖(v s - h⁻¹ • (y_lim (s + h) - y_lim s)) +
              (h⁻¹ • (y_lim (s + h) - y_lim s) - h⁻¹ • (y_seq j (s + h) - y_seq j s)) +
              ((⨍ τ in Ioc s (s + h), g_j τ) - z)‖ := by
            rw [← h_avg_eq]; abel_nf
        _ ≤ ‖v s - h⁻¹ • (y_lim (s + h) - y_lim s)‖ +
              ‖h⁻¹ • (y_lim (s + h) - y_lim s) - h⁻¹ • (y_seq j (s + h) - y_seq j s)‖ +
              ‖(⨍ τ in Ioc s (s + h), g_j τ) - z‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < ε / 4 + ε / 4 + ε / 4 := by
            have h1 : ‖v s - h⁻¹ • (y_lim (s + h) - y_lim s)‖ < ε / 4 := by
              rw [norm_sub_rev]; exact hh_slope
            linarith
        _ < ε := by linarith
    obtain ⟨u_lim, hu_lim, hfu⟩ := exists_admissibleControl_of_mem_velocity hf hU_comp hU_ne
      hy_lim_cont hv_aestr hv_mem
    have hy_lim_eq : ∀ s ∈ Icc a b, y_lim s = controlFlow f s a x u_lim := by
      refine eq_controlFlow_of_eq_add_intervalIntegral hf hU_comp hu_lim (left_mem_Icc.mpr hf.le)
        hy_lim_cont fun s hs ↦ ?_
      rw [hv_rep s hs, hy_lim_a]
      congr 1
      refine (intervalIntegral.integral_congr_ae ?_).symm
      have hsub_s : uIoc a s ⊆ Icc a b := by
        rw [uIoc_of_le hs.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
      have hres := ae_restrict_of_ae_restrict_of_subset hsub_s hfu
      rw [ae_restrict_iff' measurableSet_uIoc] at hres
      filter_upwards [hres] with τ hτ hτm
      exact hτ hτm
    exact ⟨φ, u_lim, hφ_mono, hu_lim, hy_unif.congr_right hy_lim_eq⟩

end FilippovCompactness

/-! ### 3. Compactness of Reachable Sets, Mayer Optimal Control Existence, and Closedness -/

section ExistenceAndClosedness

/-- Under regular flow regularity, compact nonempty pseudometrizable control set `U`, and convex
velocity sets on `[t, T]`, the forward reachable set from any compact initial set `X` is compact.
-/
theorem isCompact_forwardReachableSet_of_isCompact
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) {X : Set E} (hX : IsCompact X) :
    IsCompact (forwardReachableSet f U t T X) := by
  rw [isCompact_iff_isSeqCompact]
  intro y_seq hy_seq
  have hpick : ∀ j, ∃ x_j ∈ X, ∃ u_j, IsAdmissibleControlOn U t T u_j ∧
      controlFlow f T t x_j u_j = y_seq j := fun j ↦ (mem_forwardReachableSet_iff.mp (hy_seq j))
  choose x_seq hx_seq u_seq hu_seq hy_eq using hpick
  obtain ⟨x, hx, ψ, hψ_mono, hx_tend⟩ := hX.isSeqCompact hx_seq
  obtain ⟨φ, u_lim, hφ_mono, hu_lim, hy_unif⟩ := exists_subseq_tendstoUniformlyOn_controlFlow hf
    hU_comp hU_ne hconv hx_tend fun r ↦ hu_seq (ψ r)
  refine ⟨controlFlow f T t x u_lim,
    mem_forwardReachableSet_iff.mpr ⟨x, hx, u_lim, hu_lim, rfl⟩, ψ ∘ φ, hψ_mono.comp hφ_mono, ?_⟩
  have hT_tend := hy_unif.tendsto_at (right_mem_Icc.mpr hf.le)
  exact hT_tend.congr fun r ↦ hy_eq (ψ (φ r))

/-- Under regular flow regularity, compact nonempty pseudometrizable control set `U`, and convex
velocity sets on `[t, T]`, the forward reachable set from a singleton `{x}` is compact. -/
theorem isCompact_forwardReachableSet_singleton
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) (x : E) :
    IsCompact (forwardReachableSet f U t T {x}) :=
  isCompact_forwardReachableSet_of_isCompact hf hU_comp hU_ne hconv isCompact_singleton

/-- **Filippov–Cesari Existence Theorem for Mayer Optimal Control** (local terminal-cost
continuity): under regular flow regularity, compact nonempty pseudometrizable control set `U`, and
convex velocity sets on `[t, T]`, any terminal cost `g` continuous on `forwardReachableSet f U t T
{x}` attains its minimum over all admissible controls on `[t, T]`. -/
theorem exists_optimalControl_mayer_of_continuousOn
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) (x : E) {g : E → ℝ}
    (hg : ContinuousOn g (forwardReachableSet f U t T {x})) :
    ∃ u_star : ℝ → U₀, IsAdmissibleControlOn U t T u_star ∧
      ∀ u : ℝ → U₀, IsAdmissibleControlOn U t T u →
        g (controlFlow f T t x u_star) ≤ g (controlFlow f T t x u) := by
  have hcomp := isCompact_forwardReachableSet_singleton hf hU_comp hU_ne hconv x
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have hne : (forwardReachableSet f U t T {x}).Nonempty :=
    ⟨controlFlow f T t x (fun _ ↦ u₀),
      mem_forwardReachableSet_iff.mpr ⟨x, mem_singleton x, fun _ ↦ u₀,
        isAdmissibleControlOn_const t T hu₀, rfl⟩⟩
  obtain ⟨y_star, hy_mem, hy_min⟩ := hcomp.exists_isMinOn hne hg
  obtain ⟨x', hx', u_star, hu_star, hy_eq⟩ := mem_forwardReachableSet_iff.mp hy_mem
  rw [mem_singleton_iff] at hx'
  rw [hx'] at hy_eq
  refine ⟨u_star, hu_star, fun u hu ↦ ?_⟩
  rw [hy_eq]
  exact hy_min (mem_forwardReachableSet_iff.mpr ⟨x, mem_singleton x, u, hu, rfl⟩)

/-- **Filippov–Cesari Existence Theorem for Mayer Optimal Control**: under regular flow
regularity, compact nonempty pseudometrizable control set `U`, and convex velocity sets on
`[t, T]`, any continuous terminal cost `g : E → ℝ` attains its minimum over all admissible
controls on `[t, T]`. -/
theorem exists_optimalControl_mayer
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) (x : E) {g : E → ℝ} (hg : Continuous g) :
    ∃ u_star : ℝ → U₀, IsAdmissibleControlOn U t T u_star ∧
      ∀ u : ℝ → U₀, IsAdmissibleControlOn U t T u →
        g (controlFlow f T t x u_star) ≤ g (controlFlow f T t x u) :=
  exists_optimalControl_mayer_of_continuousOn hf hU_comp hU_ne hconv x hg.continuousOn

/-- Under regular flow regularity, compact nonempty pseudometrizable control set `U`, and convex
velocity sets on `[t, T]`, the backward reachable set of any closed target set `X` is closed. -/
theorem isClosed_backwardReachableSet
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) {X : Set E} (hX : IsClosed X) :
    IsClosed (backwardReachableSet f U t T X) := by
  rw [← isSeqClosed_iff_isClosed]
  intro x_seq x hx_seq hx_tend
  choose u_seq hu_seq hx_mem using fun j ↦ mem_backwardReachableSet_iff.mp (hx_seq j)
  obtain ⟨φ, u_lim, _, hu_lim, hy_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_controlFlow hf hU_comp hU_ne hconv hx_tend hu_seq
  have hT_tend := hy_unif.tendsto_at (right_mem_Icc.mpr hf.le)
  have hx_lim_mem : controlFlow f T t x u_lim ∈ X :=
    hX.mem_of_tendsto hT_tend (Eventually.of_forall fun r ↦ hx_mem (φ r))
  exact mem_backwardReachableSet_iff.mpr ⟨u_lim, hu_lim, hx_lim_mem⟩

/-- Under regular flow regularity, compact nonempty pseudometrizable control set `U`, and convex
velocity sets on `[t, T]`, the forward reachable set from any closed initial set `X` is closed. -/
theorem isClosed_forwardReachableSet_of_isClosed
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U t T Lf) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : HasConvexVelocitySetOn f U t T) {X : Set E} (hX : IsClosed X) :
    IsClosed (forwardReachableSet f U t T X) := by
  rw [forwardReachableSet_eq_backwardReachableSet_reverse hf hU_comp X]
  exact isClosed_backwardReachableSet hf.reverse hU_comp hU_ne hconv.reverse hX

end ExistenceAndClosedness

/-! ### 4. Concrete Existence and Non-Convexity Sharpness Witnesses -/

section Witnesses

/-- Concrete scalar Mayer optimal control witness: for `ẋ = u` with `u ∈ [-1, 1]` on `[0, 1]`,
initial state `x₀ = 0`, and terminal cost `g x = x`, the constant control `u_star ≡ -1` is
admissible and globally optimal, achieving terminal state `-1`. -/
theorem exists_optimalControl_mayer_scalar_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let U : Set ℝ := Icc (-1 : ℝ) 1
    IsControlFlowFieldOn f U 0 1 0 ∧
    HasConvexVelocitySetOn f U 0 1 ∧
    IsAdmissibleControlOn U 0 1 (fun _ ↦ (-1 : ℝ)) ∧
    controlFlow f 1 0 (0 : ℝ) (fun _ ↦ (-1 : ℝ)) = -1 ∧
    ∀ u : ℝ → ℝ, IsAdmissibleControlOn U 0 1 u →
      controlFlow f 1 0 (0 : ℝ) (fun _ ↦ (-1 : ℝ)) ≤ controlFlow f 1 0 (0 : ℝ) u := by
  intro f U
  have hf : IsControlFlowFieldOn f U 0 1 0 := isControlFlowFieldOn_iff.mpr
    ⟨zero_le_one, le_rfl, continuous_snd.continuousOn, fun _ _ _ _ _ _ ↦ by
      simp only [f, sub_self, norm_zero, zero_mul, le_refl]⟩
  have hconv : HasConvexVelocitySetOn f U 0 1 := hasConvexVelocitySetOn_iff.mpr fun _ _ _ ↦ by
    simpa only [f, Set.image_id'] using convex_Icc (-1 : ℝ) 1
  have hu_star : IsAdmissibleControlOn U 0 1 (fun _ ↦ (-1 : ℝ)) :=
    isAdmissibleControlOn_const 0 1 ⟨by norm_num, by norm_num⟩
  have hflow_star : controlFlow f 1 0 (0 : ℝ) (fun _ ↦ (-1 : ℝ)) = -1 := by
    refine (eq_controlFlow_of_eq_add_intervalIntegral hf isCompact_Icc hu_star
      (left_mem_Icc.mpr zero_le_one) (y := fun s : ℝ ↦ -s) continuousOn_neg (fun s _ ↦ ?_)
      1 (right_mem_Icc.mpr zero_le_one)).symm.trans (by norm_num)
    simp only [f, zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg,
      mul_one]
  refine ⟨hf, hconv, hu_star, hflow_star, fun u hu ↦ ?_⟩
  rw [hflow_star]
  have hflow_u := controlFlow_eq_add_intervalIntegral hf isCompact_Icc hu
    (left_mem_Icc.mpr zero_le_one) (0 : ℝ) 1 (right_mem_Icc.mpr zero_le_one)
  rw [hflow_u, zero_add]
  have hcar := hf.isCaratheodoryLipschitzOn isCompact_Icc hu
  have hy_cont := continuousOn_controlFlow_forward hf isCompact_Icc hu
    (left_mem_Icc.mpr zero_le_one) (0 : ℝ)
  have hu_ii : IntervalIntegrable u volume 0 1 := by
    simpa only [f] using (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hcar.integrableOn_comp hy_cont)
  have hle : (∫ _ in (0 : ℝ)..1, (-1 : ℝ)) ≤ ∫ τ in (0 : ℝ)..1, u τ :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hu_ii
      fun τ hτ ↦ (hu.mem_of_mem_Icc hτ).1
  simpa only [f, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one]
    using hle

private noncomputable def sawtoothUnitWave (t : ℝ) : ℝ :=
  if Int.floor t % 2 = 0 then 1 else -1

private lemma sawtoothUnitWave_measurable : Measurable sawtoothUnitWave :=
  (measurable_of_countable (fun n : ℤ ↦ if n % 2 = 0 then (1 : ℝ) else -1)).comp
    Int.measurable_floor

private lemma sawtoothUnitWave_mem (t : ℝ) : sawtoothUnitWave t ∈ ({-1, 1} : Set ℝ) := by
  dsimp only [sawtoothUnitWave]; split_ifs <;> simp

private lemma sawtoothUnitWave_norm_le (t : ℝ) : ‖sawtoothUnitWave t‖ ≤ 1 := by
  rcases sawtoothUnitWave_mem t with h | h <;> rw [h] <;> norm_num

private lemma sawtoothUnitWave_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable sawtoothUnitWave volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    sawtoothUnitWave_measurable.aestronglyMeasurable
    (Eventually.of_forall sawtoothUnitWave_norm_le)

private lemma sawtoothUnitWave_periodic (t : ℝ) :
    sawtoothUnitWave (t + 2) = sawtoothUnitWave t := by
  have hfl : Int.floor (t + 2) = Int.floor t + 2 := by exact_mod_cast Int.floor_add_intCast t 2
  have hmod : (Int.floor t + 2) % 2 = Int.floor t % 2 := by omega
  dsimp only [sawtoothUnitWave]; rw [hfl, hmod]

private lemma sawtoothUnitWave_periodic_mul (k : ℕ) (t : ℝ) :
    sawtoothUnitWave (t + 2 * (k : ℝ)) = sawtoothUnitWave t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : t + 2 * ((k + 1 : ℕ) : ℝ) = (t + 2 * (k : ℝ)) + 2 := by push_cast; ring
    rw [hstep, sawtoothUnitWave_periodic, ih]

private lemma intervalIntegral_sawtoothUnitWave_two :
    ∫ t in (0 : ℝ)..2, sawtoothUnitWave t = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (sawtoothUnitWave_intervalIntegrable 0 1) (sawtoothUnitWave_intervalIntegrable 1 2)]
  have h01 : ∫ t in (0 : ℝ)..1, sawtoothUnitWave t = 1 := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → sawtoothUnitWave t = 1 := by
      have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht1 ht
      rw [uIoc_of_le zero_le_one] at ht
      have hfl : Int.floor t = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2.lt_of_ne ht1⟩
      simp [sawtoothUnitWave, hfl]
    rw [intervalIntegral.integral_congr_ae hae]; simp
  have h12 : ∫ t in (1 : ℝ)..2, sawtoothUnitWave t = -1 := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (1 : ℝ) 2 → sawtoothUnitWave t = -1 := by
      have hne : ∀ᵐ t : ℝ, t ≠ 2 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht2 ht
      rw [uIoc_of_le (by norm_num)] at ht
      have hfl : Int.floor t = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1.le, by norm_num; exact ht.2.lt_of_ne ht2⟩
      simp [sawtoothUnitWave, hfl]
    rw [intervalIntegral.integral_congr_ae hae]; norm_num
  rw [h01, h12]; ring

private lemma intervalIntegral_sawtoothUnitWave_two_mul (k : ℕ) :
    ∫ t in (0 : ℝ)..(2 * (k : ℝ)), sawtoothUnitWave t = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi0k := sawtoothUnitWave_intervalIntegrable 0 (2 * (k : ℝ))
    have hik := sawtoothUnitWave_intervalIntegrable (2 * (k : ℝ)) (2 * ((k + 1 : ℕ) : ℝ))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0k hik, ih, zero_add,
      show 2 * ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 by push_cast; ring]
    have hshift : (∫ t in (2 * (k : ℝ))..(2 * (k : ℝ) + 2), sawtoothUnitWave t) =
        ∫ t in (0 : ℝ)..2, sawtoothUnitWave (t + 2 * (k : ℝ)) := by
      simpa only [zero_add, add_comm (2 * (k : ℝ))] using
        (intervalIntegral.integral_comp_add_right sawtoothUnitWave (2 * (k : ℝ))
          (a := 0) (b := 2)).symm
    rw [hshift]
    simp_rw [sawtoothUnitWave_periodic_mul k]
    exact intervalIntegral_sawtoothUnitWave_two

/-- **Non-convexity sharpness witness**: for the 2D planar system
`f s x u = (u, |x₀|)` with disconnected compact control set `U = {-1, 1}` on `[0, 1]`, `f` is a
regular control flow field, yet the backward reachable set
`backwardReachableSet f {-1, 1} 0 1 {0}` is not closed (`0` lies in its closure via rapid
sawtooth controls but not in the set itself). -/
theorem not_isClosed_backwardReachableSet_without_convexity :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ x u ↦ WithLp.toLp 2 ![u, |x 0|]
    let U : Set ℝ := ({-1, 1} : Set ℝ)
    IsControlFlowFieldOn f U 0 1 1 ∧ IsCompact U ∧ U.Nonempty ∧
    ¬ IsClosed (backwardReachableSet f U 0 1 {(0 : EuclideanSpace ℝ (Fin 2))}) := by
  intro f U
  have hf : IsControlFlowFieldOn f U 0 1 1 := by
    refine isControlFlowFieldOn_iff.mpr ⟨zero_le_one, zero_le_one, ?_, ?_⟩
    · refine ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ ?_)).continuousOn
      fin_cases i
      · exact continuous_snd
      · exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_fst)).abs
    · intro _ _ u _ x y
      have hsub : f 0 x u - f 0 y u = WithLp.toLp 2 ![0, |x 0| - |y 0|] := by
        ext i; fin_cases i <;> simp [f]
      change ‖f 0 x u - f 0 y u‖ ≤ 1 * ‖x - y‖
      rw [hsub, one_mul, EuclideanSpace.norm_eq,
        show (∑ i : Fin 2, ‖(WithLp.toLp 2 ![0, |x 0| - |y 0|]) i‖ ^ 2) =
          (|x 0| - |y 0|) ^ 2 by simp [Fin.sum_univ_two], Real.sqrt_sq_eq_abs]
      calc |(|x 0| - |y 0|)| ≤ |x 0 - y 0| := abs_abs_sub_abs_le_abs_sub _ _
        _ = ‖(x - y) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
  have hU_comp : IsCompact U := (Set.toFinite U).isCompact
  have hU_ne : U.Nonempty := ⟨1, by simp [U]⟩
  refine ⟨hf, hU_comp, hU_ne, ?_⟩
  intro hclosed
  have hnot_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ backwardReachableSet f U 0 1 {0} := by
    rw [mem_backwardReachableSet_iff]
    rintro ⟨u, hu, hy1⟩
    rw [mem_singleton_iff] at hy1
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ controlFlow f s 0 0 u
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hy_cont := continuousOn_controlFlow_forward hf hU_comp hu
      (left_mem_Icc.mpr zero_le_one) (0 : EuclideanSpace ℝ (Fin 2))
    have hii01 : IntervalIntegrable (fun τ ↦ f τ (y τ) (u τ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((hf.isCaratheodoryLipschitzOn hU_comp hu).integrableOn_comp hy_cont)
    have hy1_eq : y 1 = 0 + ∫ τ in (0 : ℝ)..1, f τ (y τ) (u τ) :=
      controlFlow_eq_add_intervalIntegral hf hU_comp hu (left_mem_Icc.mpr zero_le_one) 0 1
        (right_mem_Icc.mpr zero_le_one)
    have hy1_coord1 : (∫ τ in (0 : ℝ)..1, |p0 (y τ)|) = 0 := by
      have hp1_int : p1 (y 1) = p1 (0 : EuclideanSpace ℝ (Fin 2)) +
          ∫ τ in (0 : ℝ)..1, p1 (f τ (y τ) (u τ)) := by
        rw [hy1_eq, map_add, p1.intervalIntegral_comp_comm hii01]
      have h0 : p1 (y 1) = 0 := by dsimp only [y]; rw [hy1, map_zero]
      have hp1_f : ∀ τ, p1 (f τ (y τ) (u τ)) = |p0 (y τ)| := fun τ ↦ by simp [p1, p0, f]
      simp_rw [hp1_f, map_zero, zero_add] at hp1_int
      linarith
    have hp0_cont : ContinuousOn (fun τ ↦ |p0 (y τ)|) (Icc 0 1) :=
      (p0.continuous.comp_continuousOn hy_cont).abs
    have hp0_ae : (fun τ ↦ |p0 (y τ)|) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
        (Eventually.of_forall fun τ ↦ abs_nonneg _)
        (hp0_cont.intervalIntegrable_of_Icc zero_le_one)).mp hy1_coord1
    have hp0_zero_Ioo : ∀ τ ∈ Ioo (0 : ℝ) 1, p0 (y τ) = 0 := by
      intro τ hτ
      by_contra hne0
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        ((hp0_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)).eventually
          (Ioi_mem_nhds (abs_pos.mpr hne0)))
      let δ' : ℝ := min δ (min τ (1 - τ))
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hτ.1 (sub_pos.mpr hτ.2))
      have hsub_Ioc : Ioo (τ - δ') (τ + δ') ⊆ Ioc 0 1 := fun t ht ↦
        ⟨by linarith [hδ'_pos, ht.1, min_le_right δ (min τ (1 - τ)), min_le_left τ (1 - τ)],
         by linarith [ht.2, min_le_right δ (min τ (1 - τ)), min_le_right τ (1 - τ)]⟩
      have hvol_pos : (volume : Measure ℝ) (Ioo (τ - δ') (τ + δ')) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_Ioc hp0_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hae_sub
      have hae_false : ∀ᵐ t ∂volume.restrict (Ioo (τ - δ') (τ + δ')), False := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae_sub] with t ht_zero ht_mem
        have hdist : dist t τ < δ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have h1 : δ' ≤ δ := min_le_left _ _
          exact ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
        have h0 : |p0 (y t)| = 0 := ht_zero ht_mem
        exact (hball hdist).ne' h0
      rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
      exact hvol_pos hae_false
    have hderiv_ae := ae_hasDerivAt_controlFlow_forward hf hU_comp hu
      (left_mem_Icc.mpr zero_le_one) (0 : EuclideanSpace ℝ (Fin 2))
    have hpos : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have h_exists : ∃ s ∈ Ioo (0 : ℝ) 1, HasDerivAt y (f s (y s) (u s)) s := by
      by_contra hnone
      push Not at hnone
      have hae0 : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
        have hres := ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1) hderiv_ae
        rw [ae_restrict_iff' measurableSet_Ioo] at hres ⊢
        filter_upwards [hres] with s hs hs_mem
        exact hnone s hs_mem (hs hs_mem)
      rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae0
      exact hpos hae0
    rcases h_exists with ⟨s, hs_Ioo, hs_deriv⟩
    have hderiv_p0 : HasDerivAt (fun τ ↦ p0 (y τ)) (u s) s := by
      have hp0_eq : p0 (f s (y s) (u s)) = u s := by simp [p0, f]
      simpa only [Function.comp_def, hp0_eq] using p0.hasFDerivAt.comp_hasDerivAt s hs_deriv
    have hderiv_zero : HasDerivAt (fun τ ↦ p0 (y τ)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with τ hτ; exact hp0_zero_Ioo τ hτ)
    have hus0 : u s = 0 := hderiv_p0.unique hderiv_zero
    have hus_mem : u s ∈ U := hu.mem_of_mem_Icc (Ioo_subset_Icc_self hs_Ioo)
    simp only [U, mem_insert_iff, mem_singleton_iff] at hus_mem
    rcases hus_mem with h | h <;> linarith
  have hmem_clos :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (backwardReachableSet f U 0 1 {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let n : ℕ := N + 1
    let u_N : ℝ → ℝ := fun τ ↦ sawtoothUnitWave (2 * (n : ℝ) * τ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hu_meas : AEStronglyMeasurable u_N volume :=
      (sawtoothUnitWave_measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hu_adm : IsAdmissibleControlOn U 0 1 u_N :=
      isAdmissibleControlOn_iff.mpr ⟨fun τ _ ↦ sawtoothUnitWave_mem _, hu_meas.restrict⟩
    have hu_ii : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable u_N volume 0 s := fun s _ ↦
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hu_meas.restrict
        (Eventually.of_forall fun τ ↦ sawtoothUnitWave_norm_le _)
    let y0 : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, u_N τ
    have hy0_cont : ContinuousOn y0 (Icc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval' (hu_ii 1 (right_mem_Icc.mpr zero_le_one))
        left_mem_uIcc).mono (by rw [uIcc_of_le zero_le_one])
    have hy0_bdd : ∀ s ∈ Icc (0 : ℝ) 1, |y0 s| ≤ 1 / (n : ℝ) := by
      intro s hs
      have hcomp : y0 s = (2 * (n : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * (n : ℝ) * s),
          sawtoothUnitWave t := by
        dsimp only [y0, u_N]
        rw [intervalIntegral.integral_comp_mul_left (a := 0) (b := s) sawtoothUnitWave
          (show (2 * (n : ℝ)) ≠ 0 by positivity)]
        simp only [mul_zero, smul_eq_mul]
      let T : ℝ := 2 * (n : ℝ) * s
      have hT_nn : 0 ≤ T := mul_nonneg (by positivity) hs.1
      let k : ℕ := Nat.floor (T / 2)
      have hk_le : (2 * (k : ℝ)) ≤ T := by
        have := Nat.floor_le (by positivity : 0 ≤ T / 2); linarith
      have hk_lt : T < 2 * (k : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (T / 2); linarith
      have hsplit : (∫ t in (0 : ℝ)..T, sawtoothUnitWave t) =
          ∫ t in (2 * (k : ℝ))..T, sawtoothUnitWave t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (sawtoothUnitWave_intervalIntegrable 0 (2 * (k : ℝ)))
          (sawtoothUnitWave_intervalIntegrable (2 * (k : ℝ)) T),
          intervalIntegral_sawtoothUnitWave_two_mul, zero_add]
      have hbd_T : |∫ t in (0 : ℝ)..T, sawtoothUnitWave t| ≤ 2 := by
        rw [hsplit]
        calc ‖∫ t in (2 * (k : ℝ))..T, sawtoothUnitWave t‖
          _ ≤ 1 * |T - 2 * (k : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const
              fun t _ ↦ sawtoothUnitWave_norm_le t
          _ ≤ 2 := by rw [one_mul, abs_of_nonneg (by linarith)]; linarith
      rw [hcomp, abs_mul, abs_of_pos (by positivity : 0 < (2 * (n : ℝ))⁻¹)]
      calc (2 * (n : ℝ))⁻¹ * |∫ t in (0 : ℝ)..T, sawtoothUnitWave t|
        _ ≤ (2 * (n : ℝ))⁻¹ * 2 := mul_le_mul_of_nonneg_left hbd_T (by positivity)
        _ = 1 / (n : ℝ) := by field_simp
    have hy0_one : y0 1 = 0 := by
      have hcomp : y0 1 = (2 * (n : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * (n : ℝ)),
          sawtoothUnitWave t := by
        dsimp only [y0, u_N]
        rw [intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) sawtoothUnitWave
          (show (2 * (n : ℝ)) ≠ 0 by positivity)]
        simp only [mul_zero, mul_one, smul_eq_mul]
      rw [hcomp, intervalIntegral_sawtoothUnitWave_two_mul, mul_zero]
    let c_N : ℝ := ∫ τ in (0 : ℝ)..1, |y0 τ|
    have hc_nn : 0 ≤ c_N := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hc_le : c_N ≤ 1 / (n : ℝ) := by
      have hii_abs : IntervalIntegrable (fun τ ↦ |y0 τ|) volume 0 1 :=
        hy0_cont.abs.intervalIntegrable_of_Icc zero_le_one
      calc c_N ≤ ∫ _ in (0 : ℝ)..1, (1 / (n : ℝ)) :=
            intervalIntegral.integral_mono_on zero_le_one hii_abs intervalIntegrable_const hy0_bdd
        _ = 1 / (n : ℝ) := by simp
    let x_N : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -c_N]
    let y_N : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ WithLp.toLp 2 ![y0 s, -c_N + ∫ τ in (0 : ℝ)..s, |y0 τ|]
    have hyN_cont : ContinuousOn y_N (Icc 0 1) := by
      have hy1_cont : ContinuousOn (fun s ↦ -c_N + ∫ τ in (0 : ℝ)..s, |y0 τ|) (Icc 0 1) :=
        continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval'
          (hy0_cont.abs.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc).mono
            (by rw [uIcc_of_le zero_le_one]))
      refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact hy0_cont
      · exact hy1_cont
    have hyN_sol : ∀ s ∈ Icc (0 : ℝ) 1,
        y_N s = x_N + ∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ) := by
      intro s hs
      have hii_s : IntervalIntegrable (fun τ ↦ f τ (y_N τ) (u_N τ)) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (((hf.isCaratheodoryLipschitzOn hU_comp hu_adm).integrableOn_comp hyN_cont).mono_set
            (Icc_subset_Icc_right hs.2))
      ext i
      fin_cases i
      · have hp0 : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            (∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) = ∫ τ in (0 : ℝ)..s, u_N τ := by
          rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hii_s]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by simp [f])
        change (y_N s) 0 = (x_N + ∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) 0
        simp only [PiLp.add_apply]
        have h0' : (∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) 0 = y0 s := hp0
        simp [y_N, x_N, h0']
      · have hp1 : (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            (∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) = ∫ τ in (0 : ℝ)..s, |y0 τ| := by
          rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hii_s]
          refine intervalIntegral.integral_congr_ae
            (Eventually.of_forall fun τ _ ↦ by simp [f, y_N])
        change (y_N s) 1 = (x_N + ∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) 1
        simp only [PiLp.add_apply]
        have h1' : (∫ τ in (0 : ℝ)..s, f τ (y_N τ) (u_N τ)) 1 = ∫ τ in (0 : ℝ)..s, |y0 τ| := hp1
        simp [y_N, x_N, h1']
    have hflow_N : controlFlow f 1 0 x_N u_N = 0 := by
      have heq := eq_controlFlow_of_eq_add_intervalIntegral hf hU_comp hu_adm
        (left_mem_Icc.mpr zero_le_one) hyN_cont hyN_sol 1 (right_mem_Icc.mpr zero_le_one)
      rw [← heq]; ext i; fin_cases i <;> simp [y_N, hy0_one, c_N]
    refine ⟨x_N, mem_backwardReachableSet_iff.mpr ⟨u_N, hu_adm, ?_⟩, ?_⟩
    · rw [hflow_N, mem_singleton_iff]
    · rw [dist_comm, dist_zero_right, EuclideanSpace.norm_eq,
        show (∑ i : Fin 2, ‖x_N i‖ ^ 2) = c_N ^ 2 by simp [x_N, Fin.sum_univ_two],
        Real.sqrt_sq hc_nn]
      exact hc_le.trans_lt (by simpa [n] using hN)
  rw [hclosed.closure_eq] at hmem_clos
  exact hnot_mem hmem_clos

end Witnesses

end Dynamics
