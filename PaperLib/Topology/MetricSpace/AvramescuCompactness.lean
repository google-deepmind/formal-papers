/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Avramescu's Compactness Criterion on Half-Line Bounded Continuous Function Spaces

This module formalizes **equiconvergence at infinity** on spaces of bounded continuous functions
`Set.Ici T →ᵇ F`, proves **Avramescu's compactness criterion** characterizing relatively compact
families in `(Set.Ici T →ᵇ F)` over complete proper metric and normed spaces, and constructs
concrete positive and hypothesis-sharpness witnesses in `Set.Ici (0 : ℝ) →ᵇ ℝ`.

## Main declarations

* `BoundedContinuousFunction.IsEquiconvergentAtTop`: equiconvergence at `Filter.atTop` for
  families `H : Set (Set.Ici T →ᵇ F)`.
* `BoundedContinuousFunction.isEquiconvergentAtTop_def`,
  `BoundedContinuousFunction.isEquiconvergentAtTop_iff`,
  `BoundedContinuousFunction.IsEquiconvergentAtTop.mono`,
  `BoundedContinuousFunction.IsEquiconvergentAtTop.dist_tail_lt`,
  `BoundedContinuousFunction.IsEquiconvergentAtTop.closure`: basic API and permanence laws.
* `BoundedContinuousFunction.totallyBounded_of_isEquiconvergentAtTop`,
  `BoundedContinuousFunction.isCompact_closure_of_isEquiconvergentAtTop`,
  `BoundedContinuousFunction.isCompact_closure_of_isBounded_isEquiconvergentAtTop`:
  Avramescu's total boundedness and relative compactness theorems.
* `BoundedContinuousFunction.invAddOneFamily`,
  `BoundedContinuousFunction.isCompact_closure_invAddOneFamily`,
  `BoundedContinuousFunction.tentBumpSeq`,
  `BoundedContinuousFunction.not_isCompact_closure_range_tentBumpSeq`,
  `BoundedContinuousFunction.oscDecaySeq`,
  `BoundedContinuousFunction.not_isCompact_closure_range_oscDecaySeq`,
  `BoundedContinuousFunction.natConstSeq`,
  `BoundedContinuousFunction.not_isCompact_closure_range_natConstSeq`: positive witness and
  sharpness counterexamples isolating equiconvergence at infinity, equicontinuity, and
  uniform boundedness.

## References

* Bharadwaj B V K, Pallav Kumar Baruah, *Oscillation criteria for higher order coupled systems*,
  arXiv:2303.02914 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace BoundedContinuousFunction

/-! ### 1. Equiconvergence at Infinity -/

section Equiconvergent

variable {T : ℝ} {F : Type*} [MetricSpace F]

/-- A family `H : Set (Set.Ici T →ᵇ F)` is **equiconvergent at infinity** if every `h ∈ H` admits
a finite limit as `t → ∞`, and for every `ε > 0` there exists `T' : Set.Ici T` beyond which every
`h ∈ H` lies within `ε` of its limit. -/
def IsEquiconvergentAtTop (H : Set (Set.Ici T →ᵇ F)) : Prop :=
  (∀ h ∈ H, ∃ L : F, Tendsto h atTop (𝓝 L)) ∧
    ∀ ε > 0, ∃ T' : Set.Ici T, ∀ h ∈ H, ∀ L : F,
      Tendsto h atTop (𝓝 L) → ∀ t ≥ T', dist (h t) L < ε

/-- Definitional unfolding lemma for `IsEquiconvergentAtTop`. -/
theorem isEquiconvergentAtTop_def (H : Set (Set.Ici T →ᵇ F)) :
    IsEquiconvergentAtTop H =
      ((∀ h ∈ H, ∃ L : F, Tendsto h atTop (𝓝 L)) ∧
        ∀ ε > 0, ∃ T' : Set.Ici T, ∀ h ∈ H, ∀ L : F,
          Tendsto h atTop (𝓝 L) → ∀ t ≥ T', dist (h t) L < ε) := by
  dsimp [IsEquiconvergentAtTop]

/-- Logical characterization of `IsEquiconvergentAtTop`. -/
@[simp, grind =]
theorem isEquiconvergentAtTop_iff {H : Set (Set.Ici T →ᵇ F)} :
    IsEquiconvergentAtTop H ↔
      (∀ h ∈ H, ∃ L : F, Tendsto h atTop (𝓝 L)) ∧
        ∀ ε > 0, ∃ T' : Set.Ici T, ∀ h ∈ H, ∀ L : F,
          Tendsto h atTop (𝓝 L) → ∀ t ≥ T', dist (h t) L < ε := by
  dsimp [IsEquiconvergentAtTop]
  rfl

/-- Every subset of an equiconvergent family at infinity is equiconvergent at infinity. -/
theorem IsEquiconvergentAtTop.mono {H₁ H₂ : Set (Set.Ici T →ᵇ F)}
    (hsub : H₁ ⊆ H₂) (hH₂ : IsEquiconvergentAtTop H₂) :
    IsEquiconvergentAtTop H₁ := by
  refine ⟨fun h hh ↦ hH₂.1 h (hsub hh), fun ε hε ↦ ?_⟩
  obtain ⟨T', hT'⟩ := hH₂.2 ε hε
  exact ⟨T', fun h hh L hL t ht ↦ hT' h (hsub hh) L hL t ht⟩

/-- Uniform tail oscillation bound for equiconvergent families. -/
theorem IsEquiconvergentAtTop.dist_tail_lt {H : Set (Set.Ici T →ᵇ F)}
    (hH : IsEquiconvergentAtTop H) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : Set.Ici T, ∀ h ∈ H, ∀ t ≥ T', ∀ s ≥ T', dist (h t) (h s) < ε := by
  obtain ⟨T', hT'⟩ := hH.2 (ε / 2) (half_pos hε)
  refine ⟨T', fun h hh t ht s hs ↦ ?_⟩
  obtain ⟨L, hL⟩ := hH.1 h hh
  calc dist (h t) (h s)
      ≤ dist (h t) L + dist L (h s) := dist_triangle _ _ _
    _ = dist (h t) L + dist (h s) L := by rw [dist_comm L (h s)]
    _ < ε / 2 + ε / 2 := add_lt_add (hT' h hh L hL t ht) (hT' h hh L hL s hs)
    _ = ε := add_halves ε

/-- Equiconvergence at infinity is preserved under uniform closure when the codomain is complete. -/
theorem IsEquiconvergentAtTop.closure [CompleteSpace F] {H : Set (Set.Ici T →ᵇ F)}
    (hH : IsEquiconvergentAtTop H) : IsEquiconvergentAtTop (_root_.closure H) := by
  have hlim : ∀ h ∈ _root_.closure H, ∃ L : F, Tendsto h atTop (𝓝 L) := by
    intro h hh
    obtain ⟨u, huH, hu_lim⟩ := mem_closure_iff_seq_limit.mp hh
    have hL : ∀ n, ∃ L : F, Tendsto (u n) atTop (𝓝 L) := fun n ↦ hH.1 (u n) (huH n)
    choose L hLu using hL
    have hLcauchy : CauchySeq L := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp (hLu m) (ε / 3) (by positivity)
      obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp (hLu n) (ε / 3) (by positivity)
      let t := max t₁ t₂
      have htm : dist (u m t) (L m) < ε / 3 := ht₁ t (le_max_left _ _)
      have htn : dist (u n t) (L n) < ε / 3 := ht₂ t (le_max_right _ _)
      have humn : dist (u m t) (u n t) < ε / 3 :=
        (dist_coe_le_dist t).trans_lt (hN m hm n hn)
      have htri1 : dist (L m) (L n) ≤ dist (L m) (u m t) + dist (u m t) (L n) :=
        dist_triangle _ _ _
      have htri2 : dist (u m t) (L n) ≤ dist (u m t) (u n t) + dist (u n t) (L n) :=
        dist_triangle _ _ _
      rw [dist_comm (L m) (u m t)] at htri1
      linarith
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hLcauchy
    refine ⟨L₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL₀ (ε / 3) (by positivity)
    let N := max N₁ N₂
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hLu N) (ε / 3) (by positivity)
    refine ⟨T₁, fun t ht ↦ ?_⟩
    have h1 : dist (h t) (u N t) < ε / 3 := by
      rw [dist_comm]
      exact (dist_coe_le_dist t).trans_lt (hN₁ N (le_max_left _ _))
    have h2 : dist (u N t) (L N) < ε / 3 := hT₁ t ht
    have h3 : dist (L N) L₀ < ε / 3 := hN₂ N (le_max_right _ _)
    have htri1 : dist (h t) L₀ ≤ dist (h t) (u N t) + dist (u N t) L₀ := dist_triangle _ _ _
    have htri2 : dist (u N t) L₀ ≤ dist (u N t) (L N) + dist (L N) L₀ := dist_triangle _ _ _
    linarith
  refine ⟨hlim, fun ε hε ↦ ?_⟩
  obtain ⟨T', hT'⟩ := hH.2 (ε / 4) (by positivity)
  refine ⟨T', fun h hh L hL t ht ↦ ?_⟩
  obtain ⟨u, huH, hu_lim⟩ := mem_closure_iff_seq_limit.mp hh
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 4) (by positivity)
  obtain ⟨Lu, hLu⟩ := hH.1 (u N) (huH N)
  have hL_diff : dist L Lu ≤ ε / 4 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨s₁, hs₁⟩ := Metric.tendsto_atTop.mp hL (δ / 2) (half_pos hδ)
    obtain ⟨s₂, hs₂⟩ := Metric.tendsto_atTop.mp hLu (δ / 2) (half_pos hδ)
    let s := max s₁ s₂
    have hs1 : dist (h s) L < δ / 2 := hs₁ s (le_max_left _ _)
    have hs2 : dist (u N s) Lu < δ / 2 := hs₂ s (le_max_right _ _)
    have hs3 : dist (h s) (u N s) < ε / 4 := by
      rw [dist_comm]
      exact (dist_coe_le_dist s).trans_lt (hN N le_rfl)
    have htri1 : dist L Lu ≤ dist L (h s) + dist (h s) Lu := dist_triangle _ _ _
    have htri2 : dist (h s) Lu ≤ dist (h s) (u N s) + dist (u N s) Lu := dist_triangle _ _ _
    rw [dist_comm L (h s)] at htri1
    linarith
  have htu : dist (u N t) Lu < ε / 4 := hT' (u N) (huH N) Lu hLu t ht
  have hht : dist (h t) (u N t) < ε / 4 := by
    rw [dist_comm]
    exact (dist_coe_le_dist t).trans_lt (hN N le_rfl)
  have htri1 : dist (h t) L ≤ dist (h t) (u N t) + dist (u N t) L := dist_triangle _ _ _
  have htri2 : dist (u N t) L ≤ dist (u N t) Lu + dist Lu L := dist_triangle _ _ _
  rw [dist_comm Lu L] at htri2
  linarith

end Equiconvergent

/-! ### 2. Avramescu's Compactness Criterion -/

section AvramescuCriterion

variable {T : ℝ} {F : Type*} [MetricSpace F] [ProperSpace F]

/-- **Avramescu's total boundedness criterion**: an equicontinuous, uniformly bounded,
equiconvergent-at-infinity family in `Set.Ici T →ᵇ F` (for a proper metric space `F`) is totally
bounded in the supremum metric. -/
theorem totallyBounded_of_isEquiconvergentAtTop {H : Set (Set.Ici T →ᵇ F)}
    (heq : Equicontinuous (fun (h : H) (t : Set.Ici T) ↦ (h : Set.Ici T →ᵇ F) t))
    (hbdd : ∃ (y₀ : F) (R : ℝ), ∀ h ∈ H, ∀ t : Set.Ici T, dist (h t) y₀ ≤ R)
    (hinf : IsEquiconvergentAtTop H) :
    TotallyBounded H := by
  classical
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨y₀, R, hR⟩ := hbdd
  have hη : 0 < ε / 5 := by positivity
  obtain ⟨T', hT'⟩ := hinf.dist_tail_lt hη
  have heq_pair : ∀ x : Set.Ici T, ∃ U : Set (Set.Ici T),
      x ∈ U ∧ IsOpen U ∧ ∀ y ∈ U, ∀ h ∈ H, dist (h y) (h x) < ε / 5 := by
    intro x
    obtain ⟨δ, hδ_pos, hδ_dist⟩ :=
      (Metric.equicontinuousAt_iff.mp (heq x)) (ε / 5) hη
    exact ⟨Metric.ball x δ, Metric.mem_ball_self hδ_pos, Metric.isOpen_ball,
      fun y hy h hh ↦ by rw [dist_comm]; exact hδ_dist y (Metric.mem_ball.mp hy) ⟨h, hh⟩⟩
  choose U hU using heq_pair
  let K_init : Set (Set.Ici T) := ((↑) : Set.Ici T → ℝ) ⁻¹' Set.Icc T (T' : ℝ)
  have hK_cpt : IsCompact K_init :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  obtain ⟨s_fin, hs_sub⟩ := hK_cpt.elim_finite_subcover U
    (fun x ↦ (hU x).2.1) (fun x _ ↦ mem_iUnion.mpr ⟨x, (hU x).1⟩)
  let pts : Finset (Set.Ici T) := insert T' s_fin
  let B : Set (pts → F) := Set.pi Set.univ fun _ ↦ Metric.closedBall y₀ R
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_closedBall y₀ R
  obtain ⟨centers, hcenters_fin, hcenters_tb⟩ :=
    Metric.totallyBounded_iff.mp hB_cpt.totallyBounded (ε / 5) hη
  let sample : (Set.Ici T →ᵇ F) → (pts → F) := fun h p ↦ h p.val
  let validCenters : Finset (pts → F) :=
    hcenters_fin.toFinset.filter fun c ↦ ∃ h ∈ H, dist (sample h) c < ε / 5
  let pickRep : (pts → F) → (Set.Ici T →ᵇ F) := fun c ↦
    if hc : ∃ h ∈ H, dist (sample h) c < ε / 5 then hc.choose else
      BoundedContinuousFunction.const (Set.Ici T) y₀
  refine ⟨validCenters.image pickRep, (validCenters.image pickRep).finite_toSet, fun h hh ↦ ?_⟩
  have hsample_mem : sample h ∈ B := fun p _ ↦ Metric.mem_closedBall.mpr (hR h hh p.val)
  obtain ⟨c, hc_mem, hhc⟩ := mem_iUnion₂.mp (hcenters_tb hsample_mem)
  rw [Metric.mem_ball] at hhc
  have hc_exists : ∃ h' ∈ H, dist (sample h') c < ε / 5 := ⟨h, hh, hhc⟩
  have hc_valid : c ∈ validCenters :=
    Finset.mem_filter.mpr ⟨hcenters_fin.mem_toFinset.mpr hc_mem, hc_exists⟩
  refine mem_iUnion₂.mpr ⟨pickRep c, Finset.mem_image_of_mem pickRep hc_valid, ?_⟩
  rw [Metric.mem_ball]
  set g := pickRep c
  have hg_spec : g ∈ H ∧ dist (sample g) c < ε / 5 := by
    simpa [g, pickRep, hc_exists] using hc_exists.choose_spec
  have hg_pt : ∀ p : pts, dist (h p.val) (g p.val) < 2 * (ε / 5) := fun p ↦ by
    have hp1 : dist (h p.val) (c p) < ε / 5 :=
      (dist_le_pi_dist (sample h) c p).trans_lt hhc
    have hp2 : dist (g p.val) (c p) < ε / 5 :=
      (dist_le_pi_dist (sample g) c p).trans_lt hg_spec.2
    have htri : dist (h p.val) (g p.val) ≤ dist (h p.val) (c p) + dist (c p) (g p.val) :=
      dist_triangle _ _ _
    rw [dist_comm (c p) (g p.val)] at htri
    linarith
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_)
    (by linarith : 4 * (ε / 5) < ε)
  by_cases ht : t ≤ T'
  · have ht_mem : t ∈ K_init := ⟨t.property, ht⟩
    obtain ⟨x, hx_s, htx⟩ := mem_iUnion₂.mp (hs_sub ht_mem)
    have hx_pts : x ∈ pts := Finset.mem_insert_of_mem hx_s
    have h1 : dist (h t) (h x) < ε / 5 := (hU x).2.2 t htx h hh
    have h2 : dist (g t) (g x) < ε / 5 := (hU x).2.2 t htx g hg_spec.1
    have h3 : dist (h x) (g x) < 2 * (ε / 5) := hg_pt ⟨x, hx_pts⟩
    have htri1 : dist (h t) (g t) ≤ dist (h t) (h x) + dist (h x) (g t) := dist_triangle _ _ _
    have htri2 : dist (h x) (g t) ≤ dist (h x) (g x) + dist (g x) (g t) := dist_triangle _ _ _
    rw [dist_comm (g x) (g t)] at htri2
    linarith
  · have hT'_le : T' ≤ t := le_of_not_ge ht
    have h1 : dist (h t) (h T') < ε / 5 := hT' h hh t hT'_le T' le_rfl
    have h2 : dist (g t) (g T') < ε / 5 := hT' g hg_spec.1 t hT'_le T' le_rfl
    have hT'_pts : T' ∈ pts := Finset.mem_insert_self T' s_fin
    have h3 : dist (h T') (g T') < 2 * (ε / 5) := hg_pt ⟨T', hT'_pts⟩
    have htri1 : dist (h t) (g t) ≤ dist (h t) (h T') + dist (h T') (g t) := dist_triangle _ _ _
    have htri2 : dist (h T') (g t) ≤ dist (h T') (g T') + dist (g T') (g t) := dist_triangle _ _ _
    rw [dist_comm (g T') (g t)] at htri2
    linarith

/-- **Avramescu's compactness criterion**: an equicontinuous, uniformly bounded,
equiconvergent-at-infinity subset `H` of `Set.Ici T →ᵇ F` (for a complete proper metric space `F`)
has compact closure in `Set.Ici T →ᵇ F`. -/
theorem isCompact_closure_of_isEquiconvergentAtTop [CompleteSpace F]
    {H : Set (Set.Ici T →ᵇ F)}
    (heq : Equicontinuous (fun (h : H) (t : Set.Ici T) ↦ (h : Set.Ici T →ᵇ F) t))
    (hbdd : ∃ (y₀ : F) (R : ℝ), ∀ h ∈ H, ∀ t : Set.Ici T, dist (h t) y₀ ≤ R)
    (hinf : IsEquiconvergentAtTop H) :
    IsCompact (closure H) :=
  (totallyBounded_of_isEquiconvergentAtTop heq hbdd hinf).closure.isCompact_of_isClosed
    isClosed_closure

/-- Normed-space specialization of Avramescu's compactness criterion using `Bornology.IsBounded`. -/
theorem isCompact_closure_of_isBounded_isEquiconvergentAtTop {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [CompleteSpace E]
    {H : Set (Set.Ici T →ᵇ E)}
    (heq : Equicontinuous (fun (h : H) (t : Set.Ici T) ↦ (h : Set.Ici T →ᵇ E) t))
    (hbdd : Bornology.IsBounded H) (hinf : IsEquiconvergentAtTop H) :
    IsCompact (closure H) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine isCompact_closure_of_isEquiconvergentAtTop heq ⟨0, R, fun h hh t ↦ ?_⟩ hinf
  have hnorm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hh
  simpa [dist_zero_right] using (norm_coe_le_norm h t).trans hnorm

end AvramescuCriterion

/-! ### 3. Positive Witness and Hypothesis-Sharpness Counterexamples -/

section Witnesses

private noncomputable def invAddOneFun (c : ℝ) : Set.Ici (0 : ℝ) →ᵇ ℝ where
  toFun t := c / ((t : ℝ) + 1)
  continuous_toFun := continuous_const.div (continuous_subtypeVal.add continuous_const) fun t ↦ by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    linarith
  map_bounded' := ⟨2 * |c|, fun s t ↦ by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hs : 1 ≤ (s : ℝ) + 1 := by linarith
    have ht : 1 ≤ (t : ℝ) + 1 := by linarith
    have hpos_s : 0 < (s : ℝ) + 1 := by linarith
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    have h1 : |c / ((s : ℝ) + 1)| ≤ |c| := by
      rw [abs_div, abs_of_pos hpos_s]
      exact div_le_self (abs_nonneg c) hs
    have h2 : |c / ((t : ℝ) + 1)| ≤ |c| := by
      rw [abs_div, abs_of_pos hpos_t]
      exact div_le_self (abs_nonneg c) ht
    calc dist (c / ((s : ℝ) + 1)) (c / ((t : ℝ) + 1))
        = |c / ((s : ℝ) + 1) - c / ((t : ℝ) + 1)| := Real.dist_eq _ _
      _ ≤ |c / ((s : ℝ) + 1)| + |c / ((t : ℝ) + 1)| := abs_sub _ _
      _ ≤ 2 * |c| := by linarith⟩

private lemma tendsto_subtype_val_Ici_atTop :
    Tendsto (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max 0 b, le_max_left 0 b⟩, fun _ ht ↦ (le_max_right 0 b).trans ht⟩

private lemma exists_seq_limit_of_isCompact_closure {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} (hcomp : IsCompact (_root_.closure (range u))) :
    ∃ g ∈ _root_.closure (range u), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 g) :=
  hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)

/-- Explicit compact family `{t ↦ c / (t + 1) : c ∈ [0, 1]}` in `Set.Ici 0 →ᵇ ℝ`. -/
noncomputable def invAddOneFamily : Set (Set.Ici (0 : ℝ) →ᵇ ℝ) :=
  invAddOneFun '' Set.Icc 0 1

/-- Positive witness: `invAddOneFamily` is equicontinuous, bounded, and equiconvergent at `∞`,
hence has compact closure in `Set.Ici 0 →ᵇ ℝ`. -/
theorem isCompact_closure_invAddOneFamily : IsCompact (closure invAddOneFamily) := by
  refine isCompact_closure_of_isBounded_isEquiconvergentAtTop ?_ ?_ ?_
  · intro t
    refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {s} hst ⟨_, c, hc, rfl⟩ ↦ ?_⟩
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property
    have ht1 : 1 ≤ (t : ℝ) + 1 := by linarith
    have hs1 : 1 ≤ (s : ℝ) + 1 := by linarith
    have hpos_s : 0 < (s : ℝ) + 1 := by linarith
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
    have hdiff : |c / ((s : ℝ) + 1) - c / ((t : ℝ) + 1)| ≤ |(s : ℝ) - (t : ℝ)| := by
      have heq : c / ((s : ℝ) + 1) - c / ((t : ℝ) + 1) =
          c * ((t : ℝ) - (s : ℝ)) / (((s : ℝ) + 1) * ((t : ℝ) + 1)) := by
        field_simp [hpos_s.ne', hpos_t.ne']
        ring
      rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hpos_s hpos_t)]
      have hden : 1 ≤ ((s : ℝ) + 1) * ((t : ℝ) + 1) := by nlinarith
      calc |c| * |(t : ℝ) - (s : ℝ)| / (((s : ℝ) + 1) * ((t : ℝ) + 1))
          ≤ |c| * |(t : ℝ) - (s : ℝ)| := div_le_self (by positivity) hden
        _ ≤ 1 * |(t : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ = |(s : ℝ) - (t : ℝ)| := by rw [one_mul, abs_sub_comm]
    dsimp [invAddOneFun]
    rw [Real.dist_eq, abs_sub_comm (c / ((t : ℝ) + 1))]
    rw [Subtype.dist_eq, Real.dist_eq] at hst
    exact hdiff.trans_lt hst
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ ?_
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
    have ht1 : 1 ≤ (t : ℝ) + 1 := by linarith
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    simpa [invAddOneFun, Real.norm_eq_abs, abs_div, abs_of_pos hpos_t] using
      (div_le_self (abs_nonneg c) ht1).trans hc1
  · refine ⟨?_, fun ε hε ↦ ?_⟩
    · rintro _ ⟨c, _, rfl⟩
      refine ⟨0, ?_⟩
      have hinv : Tendsto (fun t : Set.Ici (0 : ℝ) ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_subtype_val_Ici_atTop.atTop_add tendsto_const_nhds)
      simpa [invAddOneFun, div_eq_mul_inv] using
        ((tendsto_const_nhds (x := c)).mul hinv).congr fun _ ↦ by simp
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨⟨N, Nat.cast_nonneg N⟩, ?_⟩
      rintro _ ⟨c, hc, rfl⟩ L hL t ht
      have hL0 : L = 0 := tendsto_nhds_unique hL <| by
        have hinv : Tendsto (fun s : Set.Ici (0 : ℝ) ↦ ((s : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_subtype_val_Ici_atTop.atTop_add tendsto_const_nhds)
        simpa [invAddOneFun, div_eq_mul_inv] using
          ((tendsto_const_nhds (x := c)).mul hinv).congr fun _ ↦ by simp
      subst hL0
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
      have hpos_t : 0 < (t : ℝ) + 1 := by linarith
      have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
      have htN : (N : ℝ) ≤ (t : ℝ) := ht
      have hlt : 1 / ((t : ℝ) + 1) < ε := by
        rw [one_div] at hN
        rw [one_div, inv_lt_comm₀ hpos_t hε]
        linarith
      rw [invAddOneFun, coe_mk, Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos_t]
      exact (div_le_div_of_nonneg_right hc1 hpos_t.le).trans_lt hlt

/-- Tent bump sequence `b_n(t) = max 0 (1 - |t - n|)` in `Set.Ici 0 →ᵇ ℝ`. -/
noncomputable def tentBumpSeq (n : ℕ) : Set.Ici (0 : ℝ) →ᵇ ℝ where
  toFun t := max 0 (1 - |(t : ℝ) - n|)
  continuous_toFun := continuous_const.max
    (continuous_const.sub (continuous_subtypeVal.sub continuous_const).abs)
  map_bounded' := ⟨1, fun s t ↦ by
    have hs0 : 0 ≤ max 0 (1 - |(s : ℝ) - n|) := le_max_left _ _
    have hs1 : max 0 (1 - |(s : ℝ) - n|) ≤ 1 :=
      max_le zero_le_one (by linarith [abs_nonneg ((s : ℝ) - n)])
    have ht0 : 0 ≤ max 0 (1 - |(t : ℝ) - n|) := le_max_left _ _
    have ht1 : max 0 (1 - |(t : ℝ) - n|) ≤ 1 :=
      max_le zero_le_one (by linarith [abs_nonneg ((t : ℝ) - n)])
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith⟩

@[simp, grind =]
theorem tentBumpSeq_apply (n : ℕ) (t : Set.Ici (0 : ℝ)) :
    tentBumpSeq n t = max 0 (1 - |(t : ℝ) - n|) := by
  dsimp [tentBumpSeq]

/-- Sharpness 1: `tentBumpSeq` is equicontinuous, uniformly bounded by `1`, and converges pointwise
to `0` at `∞`, yet is not relatively compact because `dist (tentBumpSeq m) (tentBumpSeq n) ≥ 1`
for `m ≠ n`. -/
theorem not_isCompact_closure_range_tentBumpSeq :
    Equicontinuous
        (fun (h : range tentBumpSeq) (t : Set.Ici (0 : ℝ)) ↦ (h : Set.Ici (0 : ℝ) →ᵇ ℝ) t) ∧
      (∀ n, ‖tentBumpSeq n‖ ≤ 1) ∧ (∀ n, Tendsto (tentBumpSeq n) atTop (𝓝 0)) ∧
      ¬ IsCompact (closure (range tentBumpSeq)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {s} hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have hdiff : |max 0 (1 - |(s : ℝ) - n|) - max 0 (1 - |(t : ℝ) - n|)| ≤ |(s : ℝ) - (t : ℝ)| := by
      rw [max_comm 0 (1 - |(s : ℝ) - n|), max_comm 0 (1 - |(t : ℝ) - n|)]
      calc |max (1 - |(s : ℝ) - n|) 0 - max (1 - |(t : ℝ) - n|) 0|
          ≤ |(1 - |(s : ℝ) - n|) - (1 - |(t : ℝ) - n|)| := abs_max_sub_max_le_abs _ _ _
        _ = abs (|(t : ℝ) - n| - |(s : ℝ) - n|) := by ring_nf
        _ ≤ |((t : ℝ) - n) - ((s : ℝ) - n)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(s : ℝ) - (t : ℝ)| := by
            rw [show ((t : ℝ) - n) - ((s : ℝ) - n) = (t : ℝ) - (s : ℝ) by ring, abs_sub_comm]
    rw [tentBumpSeq_apply, tentBumpSeq_apply, Real.dist_eq,
      abs_sub_comm (max 0 (1 - |(t : ℝ) - n|))]
    rw [Subtype.dist_eq, Real.dist_eq] at hst
    exact hdiff.trans_lt hst
  · intro n
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [abs_nonneg ((t : ℝ) - n)])
  · intro n
    refine tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨⟨(n + 1 : ℕ), Nat.cast_nonneg _⟩, fun t ht ↦ ?_⟩)
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) := ht
    push_cast at hle
    symm
    exact max_eq_left (by rw [abs_of_nonneg (by linarith)]; linarith)
  · intro hcomp
    obtain ⟨_, _, φ, hφ, hlim⟩ := exists_seq_limit_of_isCompact_closure hcomp
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
    have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
    have hge : 1 ≤ dist (tentBumpSeq (φ (N + 1)) ⟨(φ (N + 1) : ℝ), Nat.cast_nonneg _⟩)
        (tentBumpSeq (φ N) ⟨(φ (N + 1) : ℝ), Nat.cast_nonneg _⟩) := by
      have hval1 : tentBumpSeq (φ (N + 1)) ⟨(φ (N + 1) : ℝ), Nat.cast_nonneg _⟩ = 1 := by
        simp [tentBumpSeq_apply]
      have hval2 : tentBumpSeq (φ N) ⟨(φ (N + 1) : ℝ), Nat.cast_nonneg _⟩ = 0 := by
        have hdiff1 : 1 ≤ |(φ (N + 1) : ℝ) - (φ N : ℝ)| := by
          have hstep : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by
            exact_mod_cast hφ (Nat.lt_succ_self N)
          rw [abs_of_nonneg (by linarith)]
          linarith
        simpa [tentBumpSeq_apply] using hdiff1
      rw [hval1, hval2, Real.dist_eq]; norm_num
    exact absurd ((hge.trans (dist_coe_le_dist _)).trans_lt hlt) (lt_irrefl 1)

/-- Oscillatory decaying sequence `s_n(t) = sin (n * t) / (t + 1)` in `Set.Ici 0 →ᵇ ℝ`. -/
noncomputable def oscDecaySeq (n : ℕ) : Set.Ici (0 : ℝ) →ᵇ ℝ where
  toFun t := Real.sin ((n : ℝ) * (t : ℝ)) / ((t : ℝ) + 1)
  continuous_toFun :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal)).div
      (continuous_subtypeVal.add continuous_const) fun t ↦ by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
        linarith
  map_bounded' := ⟨2, fun s t ↦ by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hpos_s : 0 < (s : ℝ) + 1 := by linarith
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    have h1 : |Real.sin ((n : ℝ) * (s : ℝ)) / ((s : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos_s]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (Real.abs_sin_le_one _)
    have h2 : |Real.sin ((n : ℝ) * (t : ℝ)) / ((t : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos_t]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (Real.abs_sin_le_one _)
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith)⟩

@[simp, grind =]
theorem oscDecaySeq_apply (n : ℕ) (t : Set.Ici (0 : ℝ)) :
    oscDecaySeq n t = Real.sin ((n : ℝ) * (t : ℝ)) / ((t : ℝ) + 1) := by
  dsimp [oscDecaySeq]

/-- Sharpness 2: `oscDecaySeq` is uniformly bounded and equiconvergent to `0` at `∞`, yet is not
equicontinuous and not relatively compact in `Set.Ici 0 →ᵇ ℝ`. -/
theorem not_isCompact_closure_range_oscDecaySeq :
    (∀ n, ‖oscDecaySeq n‖ ≤ 1) ∧ IsEquiconvergentAtTop (range oscDecaySeq) ∧
      ¬ IsCompact (closure (range oscDecaySeq)) := by
  refine ⟨fun n ↦ (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    rw [oscDecaySeq_apply, Real.norm_eq_abs, abs_div, abs_of_pos hpos_t]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (Real.abs_sin_le_one _)
  · rintro _ ⟨n, rfl⟩
    refine ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨⟨N, Nat.cast_nonneg N⟩, fun t ht ↦ ?_⟩
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    have h1 : |Real.sin ((n : ℝ) * t) / ((t : ℝ) + 1)| ≤ 1 / ((t : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hpos_t]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos_t.le
    have h2 : 1 / ((t : ℝ) + 1) < ε := by
      rw [one_div] at hN
      rw [one_div, inv_lt_comm₀ hpos_t hε]
      have htN : (N : ℝ) ≤ t := ht
      linarith
    rw [oscDecaySeq_apply, Real.dist_eq, sub_zero]
    exact h1.trans_lt h2
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨⟨N, Nat.cast_nonneg N⟩, ?_⟩
    rintro _ ⟨n, rfl⟩ L hL t ht
    have hL0 : L = 0 := tendsto_nhds_unique hL <| Metric.tendsto_atTop.mpr fun δ hδ ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      refine ⟨⟨M, Nat.cast_nonneg M⟩, fun s hs ↦ ?_⟩
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property
      have hpos_s : 0 < (s : ℝ) + 1 := by linarith
      have hsM : (M : ℝ) ≤ s := hs
      have h1 : |Real.sin ((n : ℝ) * s) / ((s : ℝ) + 1)| ≤ 1 / ((s : ℝ) + 1) := by
        rw [abs_div, abs_of_pos hpos_s]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos_s.le
      have h2 : 1 / ((s : ℝ) + 1) < δ := by
        rw [one_div] at hM
        rw [one_div, inv_lt_comm₀ hpos_s hδ]
        linarith
      rw [oscDecaySeq_apply, Real.dist_eq, sub_zero]
      exact h1.trans_lt h2
    subst hL0
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
    have hpos_t : 0 < (t : ℝ) + 1 := by linarith
    have h1 : |Real.sin ((n : ℝ) * t) / ((t : ℝ) + 1)| ≤ 1 / ((t : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hpos_t]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos_t.le
    have h2 : 1 / ((t : ℝ) + 1) < ε := by
      rw [one_div] at hN
      rw [one_div, inv_lt_comm₀ hpos_t hε]
      have htN : (N : ℝ) ≤ t := ht
      linarith
    rw [oscDecaySeq_apply, Real.dist_eq, sub_zero]
    exact h1.trans_lt h2
  · intro hcomp
    obtain ⟨g, _, ψ, hψ_mono, hglim⟩ := exists_seq_limit_of_isCompact_closure hcomp
    let t₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    have hg0 : g t₀ = 0 := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hglim ε hε
      have h0 : oscDecaySeq (ψ N) t₀ = 0 := by
        rw [oscDecaySeq_apply]
        change Real.sin ((ψ N : ℝ) * 0) / ((0 : ℝ) + 1) = 0
        rw [mul_zero, Real.sin_zero, zero_div]
      have hdist : dist (oscDecaySeq (ψ N) t₀) (g t₀) < ε :=
        (BoundedContinuousFunction.dist_coe_le_dist (f := oscDecaySeq (ψ N)) (g := g) t₀).trans_lt
          (hN N le_rfl)
      rw [h0, dist_comm] at hdist
      exact hdist.le
    obtain ⟨δ, hδ, hgd⟩ :=
      Metric.continuousAt_iff.mp (BoundedContinuousFunction.continuous g).continuousAt
        (1 / 4) (by norm_num)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hglim (1 / 4) (by norm_num)
    have hm_pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
    obtain ⟨K', hK'⟩ := exists_nat_gt (Real.pi / (2 * min δ (1 / 2)))
    let k := max K K'
    have hψk_gt : Real.pi / (2 * min δ (1 / 2)) < (ψ k : ℝ) := by
      have hk_le : K' ≤ ψ k := (le_max_right K K').trans (hψ_mono.id_le k)
      exact hK'.trans_le (Nat.cast_le.mpr hk_le)
    have hψk_pos : 0 < (ψ k : ℝ) :=
      lt_trans (div_pos Real.pi_pos (by positivity)) hψk_gt
    let tk : Set.Ici (0 : ℝ) :=
      ⟨Real.pi / (2 * (ψ k : ℝ)), div_nonneg Real.pi_pos.le (by positivity)⟩
    have htk_lt_min : (tk : ℝ) < min δ (1 / 2) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : Real.pi < (ψ k : ℝ) * (2 * min δ (1 / 2)) :=
        (div_lt_iff₀ (mul_pos zero_lt_two hm_pos)).mp hψk_gt
      linarith
    have htk_lt_δ : (tk : ℝ) < δ := lt_of_lt_of_le htk_lt_min (min_le_left _ _)
    have htk_lt_half : (tk : ℝ) < 1 / 2 := lt_of_lt_of_le htk_lt_min (min_le_right _ _)
    have hgt_abs : |g tk| < 1 / 4 := by
      have hdist_t : dist tk t₀ < δ := by
        simpa [t₀, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg tk.property] using htk_lt_δ
      simpa [hg0, Real.dist_eq] using hgd hdist_t
    have happrox : |oscDecaySeq (ψ k) tk - g tk| < 1 / 4 :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := oscDecaySeq (ψ k)) (g := g) tk).trans_lt
        (hK k (le_max_left K K'))
    have hval : oscDecaySeq (ψ k) tk = 1 / ((tk : ℝ) + 1) := by
      have harg : (ψ k : ℝ) * (tk : ℝ) = Real.pi / 2 := by
        dsimp [tk]
        field_simp [hψk_pos.ne']
      rw [oscDecaySeq_apply, harg, Real.sin_pi_div_two]
    have hlower : 1 / 2 < oscDecaySeq (ψ k) tk := by
      rw [hval]
      have htk0 : (0 : ℝ) ≤ (tk : ℝ) := tk.property
      have hden_pos : 0 < (tk : ℝ) + 1 := by linarith
      have hden_lt : (tk : ℝ) + 1 < 2 := by linarith
      rw [one_div, one_div, inv_lt_inv₀ (by norm_num) hden_pos]
      exact hden_lt
    have hupper : oscDecaySeq (ψ k) tk < 1 / 2 := by
      have hle1 : oscDecaySeq (ψ k) tk ≤ |oscDecaySeq (ψ k) tk| := le_abs_self _
      have hle2 : |oscDecaySeq (ψ k) tk| ≤ |oscDecaySeq (ψ k) tk - g tk| + |g tk| := by
        simpa [sub_add_cancel] using abs_add_le (oscDecaySeq (ψ k) tk - g tk) (g tk)
      linarith
    linarith

/-- Constant integer sequence `c_n(t) = n` in `Set.Ici 0 →ᵇ ℝ`. -/
noncomputable def natConstSeq (n : ℕ) : Set.Ici (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) (n : ℝ)

@[simp, grind =]
theorem natConstSeq_apply (n : ℕ) (t : Set.Ici (0 : ℝ)) :
    natConstSeq n t = (n : ℝ) := by
  simp [natConstSeq]

/-- Sharpness 3: `natConstSeq` is equicontinuous and equiconvergent at `∞`, yet unbounded and not
relatively compact in `Set.Ici 0 →ᵇ ℝ`. -/
theorem not_isCompact_closure_range_natConstSeq :
    Equicontinuous
        (fun (h : range natConstSeq) (t : Set.Ici (0 : ℝ)) ↦ (h : Set.Ici (0 : ℝ) →ᵇ ℝ) t) ∧
      IsEquiconvergentAtTop (range natConstSeq) ∧ ¬ IsCompact (closure (range natConstSeq)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro t
    exact Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun {_} _ ⟨_, n, rfl⟩ ↦ by
      simpa [natConstSeq_apply] using hε⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℝ), tendsto_const_nhds⟩
  · intro ε hε
    refine ⟨⟨0, le_rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩ L hL t _
    have hLn : L = n := tendsto_nhds_unique hL tendsto_const_nhds
    subst hLn
    simpa [natConstSeq_apply] using hε
  · intro hcomp
    obtain ⟨_, _, φ, hφ, hlim⟩ := exists_seq_limit_of_isCompact_closure hcomp
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
    have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
    have h1 : (1 : ℝ) ≤ dist (natConstSeq (φ (N + 1)) ⟨0, le_rfl⟩)
        (natConstSeq (φ N) ⟨0, le_rfl⟩) := by
      have hstep : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by
        exact_mod_cast hφ (Nat.lt_succ_self N)
      rw [natConstSeq_apply, natConstSeq_apply, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    exact absurd ((h1.trans (dist_coe_le_dist _)).trans_lt hlt) (lt_irrefl 1)

end Witnesses

end BoundedContinuousFunction
