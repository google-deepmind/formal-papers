module

public import PaperLib.Analysis.ODE.PlanarSpiral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Planar Focus Wronskian Bounds, Axis Crossings, and Universal Coordinate Oscillation

Nonlinear qualitative oscillation theory for trajectories converging to a planar focus equilibrium
(`M.trace ^ 2 < 4 * M.det`), proved under standard Lean axioms via `Real.arctan`, the Mean Value
Theorem, and infimal axis-crossing times (requiring neither path integrals nor covering-space angle
lifts).

## Main declarations

* **Wronskian bounds & proper orthogonal invariance**:
  `ODE.orthRot_sum_sq`, `ODE.orthRot_wronskian`,
  `ODE.eventually_nhds_wronskian_ge_of_hasFDerivAt`,
  `ODE.exists_wronskian_lower_bound_of_focus`.
* **Half-plane exit & alternating axis crossings**:
  `ODE.not_forall_nonneg_of_wronskian`, `ODE.not_forall_nonpos_of_wronskian`,
  `ODE.exists_axis_crossings_pos_neg_of_wronskian`.
* **Universal `C¹`-observable & coordinate-chart oscillation (`ℝ × ℝ`, `Fin 2 → ℝ`, `Fin n → ℝ`)**:
  `ODE.exists_gt_and_lt_of_planar_focus`,
  `ODE.not_monotoneOn_and_not_antitoneOn_of_planar_focus`,
  `ODE.not_monotone_and_not_antitone_of_planar_focus`,
  `ODE.not_coord_monotoneOn_of_planar_focus`,
  `ODE.exists_gt_and_lt_of_planar_focus_finTwo`,
  `ODE.not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo`,
  `ODE.not_monotone_and_not_antitone_of_planar_focus_finTwo`,
  `ODE.not_coord_monotoneOn_of_planar_focus_finTwo`,
  `ODE.not_coord_monotone_of_planar_focus_finTwo`,
  `ODE.exists_two_coords_oscillate_of_planar_focus_embed`,
  `ODE.exists_two_coords_oscillate_of_planar_focus_embed_of_bijective`,
  `ODE.not_forall_coord_monotone_or_antitone_of_planar_focus_embed`.
* **Concrete positive & sharpness witnesses**:
  `ODE.stableFocusTrajectory`, `ODE.stableFocusMatrix_trajectory_oscillates`,
  `ODE.stableNodeMatrix`, `ODE.stableNodeMatrix_trajectory_strictAnti`.

## References

* Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid Dynamics*,
  arXiv:2301.11743 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology

namespace ODE

/-! ### 1. Wronskian Lower Bound and Proper Orthogonal Rotation Invariance -/

section Wronskian

private lemma prod_norm_sq_le_sum_sq' (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hle
  have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact hp (Prod.ext h1 h2)

/-- Proper orthogonal rotations `(c * y₁ + s * y₂, -s * y₁ + c * y₂)` with `c ^ 2 + s ^ 2 = 1`
preserve the Euclidean radius squared `y₁ ^ 2 + y₂ ^ 2`. -/
theorem orthRot_sum_sq {c s y₁ y₂ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (c * y₁ + s * y₂) ^ 2 + (-s * y₁ + c * y₂) ^ 2 = y₁ ^ 2 + y₂ ^ 2 := by
  linear_combination (y₁ ^ 2 + y₂ ^ 2) * hcs

/-- Proper orthogonal rotations `(c * y₁ + s * y₂, -s * y₁ + c * y₂)` with `c ^ 2 + s ^ 2 = 1`
preserve the planar Wronskian `y₁ * v₂ - y₂ * v₁`. -/
theorem orthRot_wronskian {c s y₁ y₂ v₁ v₂ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (c * y₁ + s * y₂) * (-s * v₁ + c * v₂) - (-s * y₁ + c * y₂) * (c * v₁ + s * v₂) =
      y₁ * v₂ - y₂ * v₁ := by
  linear_combination (y₁ * v₂ - y₂ * v₁) * hcs

/-- **Local Wronskian lower bound near a canonical spiral equilibrium**: if `g 0 = 0` and
`HasFDerivAt g (focusSpiralCLM α ω) 0` with `0 < ω`, then for `p` sufficiently close to `0`,
`(ω / 2) * (p.1 ^ 2 + p.2 ^ 2) ≤ p.1 * (g p).2 - p.2 * (g p).1`. -/
theorem eventually_nhds_wronskian_ge_of_hasFDerivAt {g : ℝ × ℝ → ℝ × ℝ} {α ω : ℝ}
    (hω : 0 < ω) (hg0 : g 0 = 0) (hg' : HasFDerivAt g (focusSpiralCLM α ω) 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      (ω / 2) * (p.1 ^ 2 + p.2 ^ 2) ≤ p.1 * (g p).2 - p.2 * (g p).1 := by
  have hsmall := (Asymptotics.isLittleO_iff.mp hg'.isLittleO) (by positivity : 0 < ω / 4)
  filter_upwards [hsmall] with p hp
  simp only [hg0, sub_zero] at hp
  let r : ℝ × ℝ := g p - focusSpiralCLM α ω p
  have hr_norm : ‖r‖ ≤ (ω / 4) * ‖p‖ := hp
  have hr1 : |p.1 * r.2| ≤ (ω / 4) * ‖p‖ ^ 2 := by
    have hp1 : |p.1| ≤ ‖p‖ := le_max_left |p.1| |p.2|
    have hr2 : |r.2| ≤ (ω / 4) * ‖p‖ := (le_max_right |r.1| |r.2|).trans hr_norm
    rw [abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg r.2, norm_nonneg p]
  have hr2 : |p.2 * r.1| ≤ (ω / 4) * ‖p‖ ^ 2 := by
    have hp2 : |p.2| ≤ ‖p‖ := le_max_right |p.1| |p.2|
    have hr1' : |r.1| ≤ (ω / 4) * ‖p‖ := (le_max_left |r.1| |r.2|).trans hr_norm
    rw [abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg r.1, norm_nonneg p]
  have hg1 : (g p).1 = α * p.1 - ω * p.2 + r.1 := by
    simp only [r, Prod.fst_sub, focusSpiralCLM_apply]; ring
  have hg2 : (g p).2 = ω * p.1 + α * p.2 + r.2 := by
    simp only [r, Prod.snd_sub, focusSpiralCLM_apply]; ring
  rw [hg1, hg2]
  nlinarith [(abs_le.mp hr1).1, (abs_le.mp hr2).2, prod_norm_sq_le_sum_sq' p]

/-- **Asymptotic Wronskian lower bound along a converging spiral trajectory**: if `y` solves
`y'(t) = g(y(t))` and avoids `0` on `[T₀, ∞)` with `y(t) → 0` as `t → +∞`, where `g 0 = 0` and
`HasFDerivAt g (focusSpiralCLM α ω) 0` (`0 < ω`), then eventually (`t ≥ T₁ ≥ T₀`) the planar
Wronskian satisfies `(y t).1 * (g (y t)).2 - (y t).2 * (g (y t)).1 ≥ (ω / 2) * ((y t).1 ^ 2 +
(y t).2 ^ 2) > 0`. -/
theorem exists_wronskian_lower_bound_of_focus {y : ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ × ℝ}
    {α ω T₀ : ℝ} (hω : 0 < ω) (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g (focusSpiralCLM α ω) 0)
    (hy_deriv : ∀ t ≥ T₀, HasDerivAt y (g (y t)) t)
    (hy_ne : ∀ t ≥ T₀, y t ≠ 0) (hy_lim : Tendsto y atTop (𝓝 0)) :
    ∃ T₁ ≥ T₀, ∀ t ≥ T₁,
      HasDerivAt (fun s ↦ (y s).1) (g (y t)).1 t ∧
      HasDerivAt (fun s ↦ (y s).2) (g (y t)).2 t ∧
      0 < (ω / 2) * ((y t).1 ^ 2 + (y t).2 ^ 2) ∧
      (ω / 2) * ((y t).1 ^ 2 + (y t).2 ^ 2) ≤
        (y t).1 * (g (y t)).2 - (y t).2 * (g (y t)).1 := by
  have hev := hy_lim.eventually (eventually_nhds_wronskian_ge_of_hasFDerivAt hω hg0 hg')
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  refine ⟨max T₀ S, le_max_left T₀ S, fun t ht ↦ ?_⟩
  have ht₀ : T₀ ≤ t := (le_max_left T₀ S).trans ht
  have htS : S ≤ t := (le_max_right T₀ S).trans ht
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht₀),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht₀),
    mul_pos (half_pos hω) (sum_sq_pos_of_ne_zero (hy_ne t ht₀)),
    hS t htS⟩

end Wronskian

/-! ### 2. Half-Plane Exit and Axis-Crossing Sign Alternation -/

section AxisCrossings

/-- **Upper half-plane exit under positive Wronskian**: if `u₁, u₂` are differentiable on
`[T₁, ∞)` with `u₁(t) ^ 2 + u₂(t) ^ 2 > 0` and
`u₁(t) u₂'(t) - u₂(t) u₁'(t) ≥ (ω / 2) (u₁(t) ^ 2 + u₂(t) ^ 2)` (`0 < ω`), then `u₂` cannot remain
nonnegative on `[T, ∞)` for any `T ≥ T₁`. -/
theorem not_forall_nonneg_of_wronskian {u₁ u₂ u₁' u₂' : ℝ → ℝ} {ω T₁ : ℝ}
    (hω : 0 < ω)
    (hu₁ : ∀ t ≥ T₁, HasDerivAt u₁ (u₁' t) t)
    (hu₂ : ∀ t ≥ T₁, HasDerivAt u₂ (u₂' t) t)
    (hne : ∀ t ≥ T₁, 0 < u₁ t ^ 2 + u₂ t ^ 2)
    (hwron : ∀ t ≥ T₁, (ω / 2) * (u₁ t ^ 2 + u₂ t ^ 2) ≤ u₁ t * u₂' t - u₂ t * u₁' t)
    {T : ℝ} (hT : T₁ ≤ T) :
    ¬ ∀ t ≥ T, 0 ≤ u₂ t := by
  intro hnonneg
  have hu₂_pos : ∀ t > T, 0 < u₂ t := fun t ht ↦ by
    have ht_ge : T ≤ t := ht.le
    have ht₁ : T₁ ≤ t := hT.trans ht_ge
    rcases (hnonneg t ht_ge).eq_or_lt with heq | hpos
    · exfalso
      have hmin : IsLocalMin u₂ t := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact heq.symm.trans_le (hnonneg s hs.le)
      have hd0 : u₂' t = 0 := hmin.hasDerivAt_eq_zero (hu₂ t ht₁)
      have hw := hwron t ht₁
      have hn := hne t ht₁
      rw [← heq] at hw hn
      rw [hd0] at hw
      nlinarith
    · exact hpos
  let θ : ℝ → ℝ := fun t ↦ Real.arctan (-u₁ t / u₂ t)
  have hθ_deriv : ∀ t ≥ T + 1,
      HasDerivAt θ ((u₁ t * u₂' t - u₂ t * u₁' t) / (u₁ t ^ 2 + u₂ t ^ 2)) t := fun t ht ↦ by
    have htT : T < t := by linarith
    have ht₁ : T₁ ≤ t := by linarith
    have hu₂_ne : u₂ t ≠ 0 := (hu₂_pos t htT).ne'
    have hsum_ne : u₁ t ^ 2 + u₂ t ^ 2 ≠ 0 := (hne t ht₁).ne'
    have hquot : HasDerivAt (fun s ↦ -u₁ s / u₂ s)
        ((-u₁' t * u₂ t - -u₁ t * u₂' t) / u₂ t ^ 2) t :=
      (hu₁ t ht₁).fun_neg.div (hu₂ t ht₁) hu₂_ne
    refine hquot.arctan.congr_deriv ?_
    field_simp [hu₂_ne, hsum_ne]
    ring
  have hθ_cont : ContinuousOn θ (Ici (T + 1)) :=
    fun t ht ↦ (hθ_deriv t ht).continuousAt.continuousWithinAt
  have hθ_diff : DifferentiableOn ℝ θ (interior (Ici (T + 1))) :=
    fun t ht ↦ (hθ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hθ_ge : ∀ t ∈ interior (Ici (T + 1)), ω / 2 ≤ deriv θ t := fun t ht ↦ by
    have ht_ge : T + 1 ≤ t := interior_subset ht
    have ht₁ : T₁ ≤ t := by linarith
    rw [(hθ_deriv t ht_ge).deriv, le_div_iff₀ (hne t ht₁)]
    exact hwron t ht₁
  let tb : ℝ := T + 1 + 4 * Real.pi / ω
  have hstep : 0 < 4 * Real.pi / ω := div_pos (mul_pos (by norm_num) Real.pi_pos) hω
  have hmvt := (convex_Ici (T + 1)).mul_sub_le_image_sub_of_le_deriv hθ_cont hθ_diff hθ_ge
    (T + 1) self_mem_Ici tb (mem_Ici.mpr (by dsimp [tb]; linarith)) (by dsimp [tb]; linarith)
  have hlhs : (ω / 2) * (tb - (T + 1)) = 2 * Real.pi := by
    dsimp [tb]; field_simp [hω.ne']; ring
  rw [hlhs] at hmvt
  dsimp [θ] at hmvt
  linarith [Real.arctan_lt_pi_div_two (-u₁ tb / u₂ tb),
    Real.neg_pi_div_two_lt_arctan (-u₁ (T + 1) / u₂ (T + 1)), Real.pi_pos]

/-- **Lower half-plane exit under positive Wronskian**: under the hypotheses of
`ODE.not_forall_nonneg_of_wronskian`, `u₂` cannot remain nonpositive on `[T, ∞)` for any
`T ≥ T₁`. -/
theorem not_forall_nonpos_of_wronskian {u₁ u₂ u₁' u₂' : ℝ → ℝ} {ω T₁ : ℝ}
    (hω : 0 < ω)
    (hu₁ : ∀ t ≥ T₁, HasDerivAt u₁ (u₁' t) t)
    (hu₂ : ∀ t ≥ T₁, HasDerivAt u₂ (u₂' t) t)
    (hne : ∀ t ≥ T₁, 0 < u₁ t ^ 2 + u₂ t ^ 2)
    (hwron : ∀ t ≥ T₁, (ω / 2) * (u₁ t ^ 2 + u₂ t ^ 2) ≤ u₁ t * u₂' t - u₂ t * u₁' t)
    {T : ℝ} (hT : T₁ ≤ T) :
    ¬ ∀ t ≥ T, u₂ t ≤ 0 := by
  intro hnonpos
  refine not_forall_nonneg_of_wronskian hω
    (u₁ := fun t ↦ -u₁ t) (u₂ := fun t ↦ -u₂ t)
    (u₁' := fun t ↦ -u₁' t) (u₂' := fun t ↦ -u₂' t)
    (fun t ht ↦ (hu₁ t ht).neg) (fun t ht ↦ (hu₂ t ht).neg)
    (fun t ht ↦ by simpa using hne t ht)
    (fun t ht ↦ by simpa [mul_neg, neg_mul] using hwron t ht)
    hT ?_
  exact fun t ht ↦ neg_nonneg.mpr (hnonpos t ht)

private lemma exists_upward_crossing_of_wronskian {u₁ u₂ u₁' u₂' : ℝ → ℝ} {ω T₁ : ℝ}
    (hω : 0 < ω)
    (hu₁ : ∀ t ≥ T₁, HasDerivAt u₁ (u₁' t) t)
    (hu₂ : ∀ t ≥ T₁, HasDerivAt u₂ (u₂' t) t)
    (hne : ∀ t ≥ T₁, 0 < u₁ t ^ 2 + u₂ t ^ 2)
    (hwron : ∀ t ≥ T₁, (ω / 2) * (u₁ t ^ 2 + u₂ t ^ 2) ≤ u₁ t * u₂' t - u₂ t * u₁' t)
    {T : ℝ} (hT : T₁ ≤ T) :
    ∃ t > T, u₂ t = 0 ∧ 0 < u₁ t ∧ 0 < u₂' t := by
  have hex₁ : ∃ s₁ ≥ T + 1, u₂ s₁ < 0 := by
    by_contra h; push Not at h
    exact not_forall_nonneg_of_wronskian hω hu₁ hu₂ hne hwron (by linarith : T₁ ≤ T + 1) h
  obtain ⟨s₁, hs₁T, hu₂_s₁⟩ := hex₁
  have hex₂ : ∃ s₂ ≥ s₁ + 1, 0 < u₂ s₂ := by
    by_contra h; push Not at h
    exact not_forall_nonpos_of_wronskian hω hu₁ hu₂ hne hwron (by linarith : T₁ ≤ s₁ + 1) h
  obtain ⟨s₂, hs₂s₁, hu₂_s₂⟩ := hex₂
  let S : Set ℝ := {t ∈ Icc s₁ s₂ | 0 ≤ u₂ t}
  have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith
  have hu₂_cont : ContinuousOn u₂ (Icc s₁ s₂) :=
    fun t ht ↦ (hu₂ t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S :=
    hu₂_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨s₂, ⟨hs₁_le_s₂, le_rfl⟩, hu₂_s₂.le⟩
  have hS_bdd : BddBelow S := ⟨s₁, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₁_lt_t₀ : s₁ < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ by
    linarith [h ▸ ht₀_mem.2]
  have ht₀_T : T < t₀ := by linarith
  have ht₀_T₁ : T₁ ≤ t₀ := by linarith
  have hu₂_t₀ : u₂ t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    by_contra hpos
    push Not at hpos
    have hcont : ContinuousAt u₂ t₀ := (hu₂ t₀ ht₀_T₁).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (Ioi_mem_nhds hpos))
    let r : ℝ := max s₁ (t₀ - δ / 2)
    have hr_lt : r < t₀ := max_lt hs₁_lt_t₀ (by linarith)
    have hr_mem_S : r ∈ S := by
      refine ⟨⟨le_max_left _ _, hr_lt.le.trans ht₀_mem.1.2⟩, ?_⟩
      have hdist : dist r t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
        have : t₀ - δ / 2 ≤ r := le_max_right _ _
        linarith
      exact (hball hdist).le
    exact not_le_of_gt hr_lt (csInf_le hS_bdd hr_mem_S)
  have hderiv_nonneg : 0 ≤ u₂' t₀ := by
    have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp (hu₂ t₀ ht₀_T₁)).1
    refine ge_of_tendsto hleft ?_
    filter_upwards [Ioo_mem_nhdsLT hs₁_lt_t₀] with s hs
    have hs_neg : u₂ s < 0 := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt hs.2
        (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hge⟩)
    rw [slope_def_field, hu₂_t₀, sub_zero]
    exact div_nonneg_of_nonpos hs_neg.le (sub_nonpos.mpr hs.2.le)
  have hw := hwron t₀ ht₀_T₁
  have hn := hne t₀ ht₀_T₁
  rw [hu₂_t₀] at hw hn
  have hprod_pos : 0 < u₁ t₀ * u₂' t₀ := by nlinarith
  have hu₂'_pos : 0 < u₂' t₀ := lt_of_le_of_ne hderiv_nonneg fun h ↦ by
    rw [← h, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  have hu₁_pos : 0 < u₁ t₀ := by nlinarith
  exact ⟨t₀, ht₀_T, hu₂_t₀, hu₁_pos, hu₂'_pos⟩

/-- **Axis-crossing sign alternation theorem**: if `u₁, u₂` are differentiable on `[T₁, ∞)` with
`u₁(t) ^ 2 + u₂(t) ^ 2 > 0` and
`u₁(t) u₂'(t) - u₂(t) u₁'(t) ≥ (ω / 2) (u₁(t) ^ 2 + u₂(t) ^ 2)` (`0 < ω`), then for every `T ≥ T₁`
there exist `t₁ > T` and `t₂ > t₁` such that `u₂ t₁ = 0` with `u₁ t₁ > 0` (and `u₂' t₁ > 0`), and
`u₂ t₂ = 0` with `u₁ t₂ < 0` (and `u₂' t₂ < 0`). -/
theorem exists_axis_crossings_pos_neg_of_wronskian {u₁ u₂ u₁' u₂' : ℝ → ℝ} {ω T₁ : ℝ}
    (hω : 0 < ω)
    (hu₁ : ∀ t ≥ T₁, HasDerivAt u₁ (u₁' t) t)
    (hu₂ : ∀ t ≥ T₁, HasDerivAt u₂ (u₂' t) t)
    (hne : ∀ t ≥ T₁, 0 < u₁ t ^ 2 + u₂ t ^ 2)
    (hwron : ∀ t ≥ T₁, (ω / 2) * (u₁ t ^ 2 + u₂ t ^ 2) ≤ u₁ t * u₂' t - u₂ t * u₁' t)
    {T : ℝ} (hT : T₁ ≤ T) :
    ∃ t₁ > T, ∃ t₂ > t₁,
      u₂ t₁ = 0 ∧ 0 < u₁ t₁ ∧ 0 < u₂' t₁ ∧
      u₂ t₂ = 0 ∧ u₁ t₂ < 0 ∧ u₂' t₂ < 0 := by
  obtain ⟨t₁, ht₁T, hu₂_1, hu₁_1, hu₂'_1⟩ :=
    exists_upward_crossing_of_wronskian hω hu₁ hu₂ hne hwron hT
  obtain ⟨t₂, ht₂t₁, hnu₂_2, hnu₁_2, hnu₂'_2⟩ :=
    exists_upward_crossing_of_wronskian hω
      (u₁ := fun t ↦ -u₁ t) (u₂ := fun t ↦ -u₂ t)
      (u₁' := fun t ↦ -u₁' t) (u₂' := fun t ↦ -u₂' t)
      (fun t ht ↦ (hu₁ t ht).fun_neg) (fun t ht ↦ (hu₂ t ht).fun_neg)
      (fun t ht ↦ by simpa using hne t ht)
      (fun t ht ↦ by simpa [mul_neg, neg_mul] using hwron t ht)
      (hT.trans ht₁T.le)
  exact ⟨t₁, ht₁T, t₂, ht₂t₁, hu₂_1, hu₁_1, hu₂'_1,
    neg_eq_zero.mp hnu₂_2, neg_pos.mp hnu₁_2, neg_pos.mp hnu₂'_2⟩

end AxisCrossings

/-! ### 3. Universal `C¹`-Observable and Coordinate-Chart Oscillation -/

section UniversalOscillation

private lemma clm_prod_apply_eq (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    ℓ p = ℓ (1, 0) * p.1 + ℓ (0, 1) * p.2 := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- **Universal nonlinear planar focus observable oscillation on `ℝ × ℝ`**: if `f : ℝ × ℝ → ℝ × ℝ`
satisfies `f x₀ = 0`, `HasFDerivAt f (prodMatrixCLM M) x₀`, and `M.trace ^ 2 < 4 * M.det`, and
`γ : ℝ → ℝ × ℝ` satisfies `∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t`, `∀ t ≥ T₀, γ t ≠ x₀`, and
`Tendsto γ atTop (𝓝 x₀)`, then every scalar observable `obs : ℝ × ℝ → ℝ` with nonzero Fréchet
derivative `L ≠ 0` at `x₀` alternates strictly above and strictly below `obs x₀` after every time
`T : ℝ`. -/
theorem exists_gt_and_lt_of_planar_focus {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) (T : ℝ) :
    ∃ t₁ > T, ∃ t₂ > t₁, obs x₀ < obs (γ t₁) ∧ obs (γ t₂) < obs x₀ := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := focusNormalCLE M hdisc
  let α : ℝ := focusRealPart M
  let ω : ℝ := focusFreq M
  have hω : 0 < ω := focusFreq_pos hdisc
  let y : ℝ → ℝ × ℝ := fun t ↦ e.symm (γ t - x₀)
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ e.symm (f (e p + x₀))
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg' : HasFDerivAt g (focusSpiralCLM α ω) 0 := by
    rw [← focusNormalCLE_conj_eq_focusSpiralCLM M hdisc]
    exact e.symm.hasFDerivAt.comp (0 : ℝ × ℝ)
      ((show HasFDerivAt f (prodMatrixCLM M) (e 0 + x₀) by simpa using hf').comp (0 : ℝ × ℝ)
        ((e.hasFDerivAt (x := 0)).add_const x₀))
  have hy_deriv : ∀ t ≥ T₀, HasDerivAt y (g (y t)) t := fun t ht ↦ by
    have hd := e.symm.hasFDerivAt.comp_hasDerivAt t ((hγ_deriv t ht).sub_const x₀)
    refine hd.congr_deriv ?_
    simp [g, y, ContinuousLinearEquiv.apply_symm_apply]
  have hy_ne : ∀ t ≥ T₀, y t ≠ 0 := fun t ht hy0 ↦
    hγ_ne t ht (sub_eq_zero.mp ((map_eq_zero_iff e.symm e.symm.injective).mp hy0))
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ γ t - x₀) atTop (𝓝 0) := by
      simpa using hγ_lim.sub_const x₀
    exact (by simpa using e.symm.continuous.tendsto 0 :
      Tendsto e.symm (𝓝 0) (𝓝 0)).comp hsub
  obtain ⟨T₁, _, hT₁⟩ :=
    exists_wronskian_lower_bound_of_focus hω hg0 hg' hy_deriv hy_ne hy_lim
  let ψ : ℝ × ℝ → ℝ := fun p ↦ obs (e p + x₀) - obs x₀
  let ℓ : (ℝ × ℝ) →L[ℝ] ℝ := L.comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ' : HasFDerivAt ψ ℓ 0 :=
    ((show HasFDerivAt obs L (e 0 + x₀) by simpa using hobs').comp (0 : ℝ × ℝ)
      ((e.hasFDerivAt (x := 0)).add_const x₀)).sub_const (obs x₀)
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hL <| ContinuousLinearMap.ext fun q ↦ by
    have hq := ContinuousLinearMap.ext_iff.mp h0 (e.symm q)
    simpa [ℓ, ContinuousLinearEquiv.apply_symm_apply] using hq
  let a : ℝ := ℓ (1, 0)
  let b : ℝ := ℓ (0, 1)
  have hab_ne : (a, b) ≠ (0, 0) := fun hab ↦ hℓ_ne <| ContinuousLinearMap.ext fun p ↦ by
    rw [clm_prod_apply_eq]
    change a * p.1 + b * p.2 = 0
    rw [(Prod.mk.inj hab).1, (Prod.mk.inj hab).2]
    ring
  have hab_pos : 0 < a ^ 2 + b ^ 2 := sum_sq_pos_of_ne_zero hab_ne
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hab_pos
  let c : ℝ := a / r
  let s : ℝ := b / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hab_pos.le, div_self hab_pos.ne']
  let u₁ : ℝ → ℝ := fun t ↦ c * (y t).1 + s * (y t).2
  let u₂ : ℝ → ℝ := fun t ↦ -s * (y t).1 + c * (y t).2
  let u₁' : ℝ → ℝ := fun t ↦ c * (g (y t)).1 + s * (g (y t)).2
  let u₂' : ℝ → ℝ := fun t ↦ -s * (g (y t)).1 + c * (g (y t)).2
  have hu₁ : ∀ t ≥ T₁, HasDerivAt u₁ (u₁' t) t := fun t ht ↦
    (((hT₁ t ht).1).const_mul c).fun_add (((hT₁ t ht).2.1).const_mul s)
  have hu₂ : ∀ t ≥ T₁, HasDerivAt u₂ (u₂' t) t := fun t ht ↦
    (((hT₁ t ht).1).const_mul (-s)).fun_add (((hT₁ t ht).2.1).const_mul c)
  have hu_ne : ∀ t ≥ T₁, 0 < u₁ t ^ 2 + u₂ t ^ 2 := fun t ht ↦ by
    dsimp [u₁, u₂]; rw [orthRot_sum_sq hcs]
    have h := (hT₁ t ht).2.2.1
    nlinarith
  have hu_wron : ∀ t ≥ T₁,
      (ω / 2) * (u₁ t ^ 2 + u₂ t ^ 2) ≤ u₁ t * u₂' t - u₂ t * u₁' t := fun t ht ↦ by
    dsimp [u₁, u₂, u₁', u₂']
    rw [orthRot_sum_sq hcs, orthRot_wronskian hcs]
    exact (hT₁ t ht).2.2.2
  have hψ_rem := hy_lim.eventually
    ((Asymptotics.isLittleO_iff.mp hψ'.isLittleO) (half_pos hr_pos))
  rw [Filter.eventually_atTop] at hψ_rem
  obtain ⟨S, hS⟩ := hψ_rem
  let T₂ : ℝ := max T₁ S
  obtain ⟨t₁, ht₁_gt, t₂, ht₂_gt, hu₂_1, hu₁_1, _, hu₂_2, hu₁_2, _⟩ :=
    exists_axis_crossings_pos_neg_of_wronskian hω hu₁ hu₂ hu_ne hu_wron
      (T := max T T₂) ((le_max_left T₁ S).trans (le_max_right T T₂))
  have ht₁_S : S ≤ t₁ :=
    ((le_max_right T₁ S).trans (le_max_right T T₂)).trans ht₁_gt.le
  have ht₂_S : S ≤ t₂ := ht₁_S.trans ht₂_gt.le
  have hℓ_eq : ∀ t : ℝ, ℓ (y t) = r * u₁ t := fun t ↦ by
    rw [clm_prod_apply_eq]
    dsimp [a, b, c, s, u₁]
    field_simp [hr_pos.ne']
  have hψ_val : ∀ t : ℝ, ψ (y t) = obs (γ t) - obs x₀ := fun t ↦ by
    simp [ψ, y, e, ContinuousLinearEquiv.apply_symm_apply]
  have hnorm_le_abs : ∀ t : ℝ, u₂ t = 0 → ‖y t‖ ≤ |u₁ t| := fun t h0 ↦ by
    have hsq : ‖y t‖ ^ 2 ≤ |u₁ t| ^ 2 := by
      rw [sq_abs]
      refine (prod_norm_sq_le_sum_sq' (y t)).trans ?_
      rw [← orthRot_sum_sq hcs]
      change u₁ t ^ 2 + u₂ t ^ 2 ≤ u₁ t ^ 2
      rw [h0]; simp
    exact nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _) (by simpa only [sq] using hsq)
  refine ⟨t₁, (le_max_left T T₂).trans_lt ht₁_gt, t₂, ht₂_gt, ?_, ?_⟩
  · have hrem₁ : |obs (γ t₁) - obs x₀ - r * u₁ t₁| ≤ (r / 2) * ‖y t₁‖ := by
      simpa only [Real.norm_eq_abs, hψ0, sub_zero, hψ_val, hℓ_eq] using hS t₁ ht₁_S
    have hny₁ : ‖y t₁‖ ≤ u₁ t₁ :=
      (hnorm_le_abs t₁ hu₂_1).trans_eq (abs_of_pos hu₁_1)
    nlinarith [(abs_le.mp hrem₁).1]
  · have hrem₂ : |obs (γ t₂) - obs x₀ - r * u₁ t₂| ≤ (r / 2) * ‖y t₂‖ := by
      simpa only [Real.norm_eq_abs, hψ0, sub_zero, hψ_val, hℓ_eq] using hS t₂ ht₂_S
    have hny₂ : ‖y t₂‖ ≤ -u₁ t₂ :=
      (hnorm_le_abs t₂ hu₂_2).trans_eq (abs_of_neg hu₁_2)
    nlinarith [(abs_le.mp hrem₂).2]

private lemma not_monotoneOn_and_not_antitoneOn_of_exists_gt_and_lt {h : ℝ → ℝ} {v₀ : ℝ}
    (halt : ∀ T : ℝ, ∃ t₁ > T, ∃ t₂ > t₁, v₀ < h t₁ ∧ h t₂ < v₀) (T : ℝ) :
    ¬ MonotoneOn h (Ici T) ∧ ¬ AntitoneOn h (Ici T) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hgt₁, hlt₂⟩ := halt T
  obtain ⟨t₃, ht₃, _, _, hgt₃, _⟩ := halt t₂
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle := hmono (mem_Ici.mpr ht₁.le) (mem_Ici.mpr (ht₁.trans ht₂).le) ht₂.le
    linarith
  · have hle := hanti (mem_Ici.mpr (ht₁.trans ht₂).le)
      (mem_Ici.mpr ((ht₁.trans ht₂).trans ht₃).le) ht₃.le
    linarith

/-- Under the hypotheses of `ODE.exists_gt_and_lt_of_planar_focus`, `obs ∘ γ` is neither
`MonotoneOn` nor `AntitoneOn` on `[T, ∞)` for any `T : ℝ`. -/
theorem not_monotoneOn_and_not_antitoneOn_of_planar_focus {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) (T : ℝ) :
    ¬ MonotoneOn (obs ∘ γ) (Ici T) ∧ ¬ AntitoneOn (obs ∘ γ) (Ici T) :=
  not_monotoneOn_and_not_antitoneOn_of_exists_gt_and_lt
    (exists_gt_and_lt_of_planar_focus hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hobs' hL) T

/-- Under the hypotheses of `ODE.exists_gt_and_lt_of_planar_focus`, `obs ∘ γ` is neither
`Monotone` nor `Antitone` on `ℝ`. -/
theorem not_monotone_and_not_antitone_of_planar_focus {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) :
    ¬ Monotone (obs ∘ γ) ∧ ¬ Antitone (obs ∘ γ) := by
  have h := not_monotoneOn_and_not_antitoneOn_of_planar_focus
    hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hobs' hL 0
  exact ⟨fun hm ↦ h.1 (hm.monotoneOn _), fun ha ↦ h.2 (ha.antitoneOn _)⟩

/-- **Planar coordinate-chart oscillation on `ℝ × ℝ`**: for any map `Φ : ℝ × ℝ → ℝ × ℝ`
differentiable at `x₀` with `Function.Bijective (fderiv ℝ Φ x₀)`, both coordinate projections of
`t ↦ Φ (γ t)` fail `MonotoneOn` and `AntitoneOn` on `Ici T` for every `T : ℝ`. -/
theorem not_coord_monotoneOn_of_planar_focus {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_diff : DifferentiableAt ℝ Φ x₀)
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ x₀)) (T : ℝ) :
    (¬ MonotoneOn (fun t ↦ (Φ (γ t)).1) (Ici T) ∧
      ¬ AntitoneOn (fun t ↦ (Φ (γ t)).1) (Ici T)) ∧
    (¬ MonotoneOn (fun t ↦ (Φ (γ t)).2) (Ici T) ∧
      ¬ AntitoneOn (fun t ↦ (Φ (γ t)).2) (Ici T)) := by
  have h1_ne : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Φ x₀) ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hΦ_bij.2 (1, 0)
    have hv0 := ContinuousLinearMap.ext_iff.mp h0 v
    simp [hv] at hv0
  have h2_ne : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Φ x₀) ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hΦ_bij.2 (0, 1)
    have hv0 := ContinuousLinearMap.ext_iff.mp h0 v
    simp [hv] at hv0
  exact ⟨not_monotoneOn_and_not_antitoneOn_of_planar_focus hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x₀ hΦ_diff.hasFDerivAt) h1_ne T,
    not_monotoneOn_and_not_antitoneOn_of_planar_focus hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x₀ hΦ_diff.hasFDerivAt) h2_ne T⟩

/-- **Universal nonlinear planar focus observable oscillation on `Fin 2 → ℝ`**: if
`f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` satisfies `f x₀ = 0`,
`HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀`, and `M.trace ^ 2 < 4 * M.det`, and
`γ : ℝ → (Fin 2 → ℝ)` satisfies `∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t`, `∀ t ≥ T₀, γ t ≠ x₀`, and
`Tendsto γ atTop (𝓝 x₀)`, then for every scalar observable `obs : (Fin 2 → ℝ) → ℝ` with nonzero
Fréchet derivative `L ≠ 0` at `x₀` and every `T : ℝ`, there exist `t₁ > T` and `t₂ > t₁` with
`obs x₀ < obs (γ t₁)` and `obs (γ t₂) < obs x₀`. -/
theorem exists_gt_and_lt_of_planar_focus_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) (T : ℝ) :
    ∃ t₁ > T, ∃ t₂ > t₁, obs x₀ < obs (γ t₁) ∧ obs (γ t₂) < obs x₀ := by
  let J : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let fP : ℝ × ℝ → ℝ × ℝ := fun p ↦ J (f (J.symm p))
  let γP : ℝ → ℝ × ℝ := fun t ↦ J (γ t)
  let obsP : ℝ × ℝ → ℝ := fun p ↦ obs (J.symm p)
  let LP : (ℝ × ℝ) →L[ℝ] ℝ := L.comp (J.symm : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))
  have hfP0 : fP (J x₀) = 0 := by simp [fP, hf0]
  have hfP' : HasFDerivAt fP (prodMatrixCLM M) (J x₀) := by
    have hclm : prodMatrixCLM M = (J : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
        (M.mulVecLin.toContinuousLinearMap.comp (J.symm : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> simp [J, ContinuousLinearEquiv.finTwoArrow_apply,
        ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hclm]
    exact J.hasFDerivAt.comp (J x₀)
      ((show HasFDerivAt f M.mulVecLin.toContinuousLinearMap (J.symm (J x₀)) by
        simpa using hf').comp (J x₀) J.symm.hasFDerivAt)
  have hγP_deriv : ∀ t ≥ T₀, HasDerivAt γP (fP (γP t)) t := fun t ht ↦ by
    refine (J.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)).congr_deriv ?_
    simp [γP, fP, ContinuousLinearEquiv.symm_apply_apply]
  have hγP_ne : ∀ t ≥ T₀, γP t ≠ J x₀ := fun t ht h ↦ hγ_ne t ht (J.injective h)
  have hγP_lim : Tendsto γP atTop (𝓝 (J x₀)) := (J.continuous.tendsto x₀).comp hγ_lim
  have hobsP' : HasFDerivAt obsP LP (J x₀) :=
    (show HasFDerivAt obs L (J.symm (J x₀)) by simpa using hobs').comp (J x₀) J.symm.hasFDerivAt
  have hLP : LP ≠ 0 := fun h0 ↦ hL <| ContinuousLinearMap.ext fun v ↦ by
    have hv := ContinuousLinearMap.ext_iff.mp h0 (J v)
    simpa [LP, ContinuousLinearEquiv.symm_apply_apply] using hv
  simpa only [obsP, γP, ContinuousLinearEquiv.symm_apply_apply] using
    exists_gt_and_lt_of_planar_focus hfP0 hfP' hdisc hγP_deriv hγP_ne hγP_lim hobsP' hLP T

/-- Under the hypotheses of `ODE.exists_gt_and_lt_of_planar_focus_finTwo`, `obs ∘ γ` is neither
`MonotoneOn` nor `AntitoneOn` on `Ici T` for any `T : ℝ`. -/
theorem not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) (T : ℝ) :
    ¬ MonotoneOn (obs ∘ γ) (Ici T) ∧ ¬ AntitoneOn (obs ∘ γ) (Ici T) :=
  not_monotoneOn_and_not_antitoneOn_of_exists_gt_and_lt
    (exists_gt_and_lt_of_planar_focus_finTwo hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hobs' hL) T

/-- Under the hypotheses of `ODE.exists_gt_and_lt_of_planar_focus_finTwo`, `obs ∘ γ` is neither
`Monotone` nor `Antitone` on `ℝ`. -/
theorem not_monotone_and_not_antitone_of_planar_focus_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {obs : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hobs' : HasFDerivAt obs L x₀) (hL : L ≠ 0) :
    ¬ Monotone (obs ∘ γ) ∧ ¬ Antitone (obs ∘ γ) := by
  have h := not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo
    hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hobs' hL 0
  exact ⟨fun hm ↦ h.1 (hm.monotoneOn _), fun ha ↦ h.2 (ha.antitoneOn _)⟩

/-- **Planar coordinate-chart oscillation on `Fin 2 → ℝ` (`Ici T` form)**: for every map
`Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)` differentiable at `x₀` with `Function.Bijective (fderiv ℝ Φ x₀)`,
every coordinate `i : Fin 2`, and every `T : ℝ`, `t ↦ Φ (γ t) i` is neither `MonotoneOn` nor
`AntitoneOn` on `Ici T`. -/
theorem not_coord_monotoneOn_of_planar_focus_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ_diff : DifferentiableAt ℝ Φ x₀)
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ x₀)) (i : Fin 2) (T : ℝ) :
    ¬ MonotoneOn (fun t ↦ Φ (γ t) i) (Ici T) ∧
      ¬ AntitoneOn (fun t ↦ Φ (γ t) i) (Ici T) := by
  have hLi_ne : (ContinuousLinearMap.proj i).comp (fderiv ℝ Φ x₀) ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hΦ_bij.2 (Pi.single i 1)
    have hv0 := ContinuousLinearMap.ext_iff.mp h0 v
    simp [hv] at hv0
  exact not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo
    hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp x₀ hΦ_diff.hasFDerivAt) hLi_ne T

/-- **Planar coordinate-chart oscillation on `Fin 2 → ℝ` (global form)**: for every map
`Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)` differentiable at `x₀` with `Function.Bijective (fderiv ℝ Φ x₀)`
and every `i : Fin 2`, `t ↦ Φ (γ t) i` is neither `Monotone` nor `Antitone` on `ℝ`. -/
theorem not_coord_monotone_of_planar_focus_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ_diff : DifferentiableAt ℝ Φ x₀)
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ x₀)) (i : Fin 2) :
    ¬ Monotone (fun t ↦ Φ (γ t) i) ∧ ¬ Antitone (fun t ↦ Φ (γ t) i) := by
  have h := not_coord_monotoneOn_of_planar_focus_finTwo
    hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hΦ_diff hΦ_bij i 0
  exact ⟨fun hm ↦ h.1 (hm.monotoneOn _), fun ha ↦ h.2 (ha.antitoneOn _)⟩

private lemma exists_two_nonzero_proj_of_injective {n : ℕ}
    {A : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)} (hA : Function.Injective A) :
    ∃ i j : Fin n, i ≠ j ∧
      (ContinuousLinearMap.proj i).comp A ≠ 0 ∧
      (ContinuousLinearMap.proj j).comp A ≠ 0 := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [e₀] at this
  have hAe₀_ne : A e₀ ≠ 0 := fun h ↦ he₀_ne (hA (by rwa [map_zero]))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAe₀_ne
  let w : Fin 2 → ℝ := A e₁ i • e₀ - A e₀ i • e₁
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀, e₁,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_sub,
      mul_one, neg_eq_zero] at h1
    exact hi h1
  have hAw_ne : A w ≠ 0 := fun h ↦ hw_ne (hA (by rwa [map_zero]))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hAw_ne
  have hAw_i : A w i = 0 := by
    simp only [w, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hij : i ≠ j := fun h ↦ hj (h ▸ hAw_i)
  refine ⟨i, j, hij, fun h0 ↦ hi (ContinuousLinearMap.ext_iff.mp h0 e₀),
    fun h0 ↦ hj (ContinuousLinearMap.ext_iff.mp h0 w)⟩

/-- **Ambient `Fin n → ℝ` slice coordinate-chart oscillation**: for any continuous linear embedding
`ι : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)` and map `Φ : (Fin n → ℝ) → (Fin n → ℝ)` differentiable at
`ι x₀` such that `(fderiv ℝ Φ (ι x₀)).comp ι` is injective, there exist two distinct coordinate
indices `i ≠ j` in `Fin n` such that neither `t ↦ Φ (ι (γ t)) i` nor `t ↦ Φ (ι (γ t)) j` is
`MonotoneOn` or `AntitoneOn` on `Ici T` for any `T : ℝ`. -/
theorem exists_two_coords_oscillate_of_planar_focus_embed {n : ℕ}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {ι : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΦ_diff : DifferentiableAt ℝ Φ (ι x₀))
    (hΦι : Function.Injective ((fderiv ℝ Φ (ι x₀)).comp ι)) :
    ∃ i j : Fin n, i ≠ j ∧ ∀ T : ℝ,
      (¬ MonotoneOn (fun t ↦ Φ (ι (γ t)) i) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ (ι (γ t)) i) (Ici T)) ∧
      (¬ MonotoneOn (fun t ↦ Φ (ι (γ t)) j) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ (ι (γ t)) j) (Ici T)) := by
  obtain ⟨i, j, hij, hi_ne, hj_ne⟩ := exists_two_nonzero_proj_of_injective hΦι
  have hcomp_deriv : ∀ k : Fin n,
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ Φ (ι y) k)
        ((ContinuousLinearMap.proj (R := ℝ) k).comp ((fderiv ℝ Φ (ι x₀)).comp ι)) x₀ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp x₀
      (hΦ_diff.hasFDerivAt.comp x₀ ι.hasFDerivAt)
  exact ⟨i, j, hij, fun T ↦
    ⟨not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
        (hcomp_deriv i) hi_ne T,
     not_monotoneOn_and_not_antitoneOn_of_planar_focus_finTwo hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
        (hcomp_deriv j) hj_ne T⟩⟩

/-- **Ambient `Fin n → ℝ` bijective-chart slice oscillation**: if
`ι : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)` is injective and `Φ : (Fin n → ℝ) → (Fin n → ℝ)` is
differentiable at `ι x₀` with `Function.Bijective (fderiv ℝ Φ (ι x₀))`, then at least two distinct
coordinates of `t ↦ Φ (ι (γ t))` fail `MonotoneOn` and `AntitoneOn` on `Ici T` for every
`T : ℝ`. -/
theorem exists_two_coords_oscillate_of_planar_focus_embed_of_bijective {n : ℕ}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {ι : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)} (hι : Function.Injective ι)
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} (hΦ_diff : DifferentiableAt ℝ Φ (ι x₀))
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ (ι x₀))) :
    ∃ i j : Fin n, i ≠ j ∧ ∀ T : ℝ,
      (¬ MonotoneOn (fun t ↦ Φ (ι (γ t)) i) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ (ι (γ t)) i) (Ici T)) ∧
      (¬ MonotoneOn (fun t ↦ Φ (ι (γ t)) j) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ (ι (γ t)) j) (Ici T)) :=
  exists_two_coords_oscillate_of_planar_focus_embed hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim
    hΦ_diff (hΦ_bij.1.comp hι)

/-- Under the hypotheses of `ODE.exists_two_coords_oscillate_of_planar_focus_embed`, not all
coordinates of `t ↦ Φ (ι (γ t))` can be `Monotone` or `Antitone` on `ℝ`. -/
theorem not_forall_coord_monotone_or_antitone_of_planar_focus_embed {n : ℕ}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : Fin 2 → ℝ} {T₀ : ℝ} {γ : ℝ → Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (hdisc : M.trace ^ 2 < 4 * M.det)
    (hγ_deriv : ∀ t ≥ T₀, HasDerivAt γ (f (γ t)) t)
    (hγ_ne : ∀ t ≥ T₀, γ t ≠ x₀) (hγ_lim : Tendsto γ atTop (𝓝 x₀))
    {ι : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΦ_diff : DifferentiableAt ℝ Φ (ι x₀))
    (hΦι : Function.Injective ((fderiv ℝ Φ (ι x₀)).comp ι)) :
    ¬ ∀ k : Fin n,
      Monotone (fun t ↦ Φ (ι (γ t)) k) ∨ Antitone (fun t ↦ Φ (ι (γ t)) k) := by
  intro hall
  obtain ⟨i, _, _, hi⟩ := exists_two_coords_oscillate_of_planar_focus_embed
    hf0 hf' hdisc hγ_deriv hγ_ne hγ_lim hΦ_diff hΦι
  rcases hall i with hm | ha
  · exact (hi 0).1.1 (hm.monotoneOn _)
  · exact (hi 0).1.2 (ha.antitoneOn _)

end UniversalOscillation

/-! ### 4. Concrete Stable Focus and Hurwitz Node Sharpness Witnesses -/

section Witnesses

/-- Canonical spiral trajectory `t ↦ (e^{-t} cos t, e^{-t} sin t)` of `ODE.stableFocusMatrix` on
`Fin 2 → ℝ`. -/
noncomputable def stableFocusTrajectory (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp (-t) * Real.cos t else Real.exp (-t) * Real.sin t

/-- Explicit defining formula for `ODE.stableFocusTrajectory`. -/
theorem stableFocusTrajectory_def (t : ℝ) (i : Fin 2) :
    stableFocusTrajectory t i =
      if i = 0 then Real.exp (-t) * Real.cos t else Real.exp (-t) * Real.sin t := rfl

@[simp, grind =]
theorem stableFocusTrajectory_zero (t : ℝ) :
    stableFocusTrajectory t 0 = Real.exp (-t) * Real.cos t := rfl

@[simp, grind =]
theorem stableFocusTrajectory_one (t : ℝ) :
    stableFocusTrajectory t 1 = Real.exp (-t) * Real.sin t := rfl

/-- **Active positive witness (`ODE.stableFocusMatrix`)**: `ODE.stableFocusMatrix` satisfies
`trace ^ 2 < 4 * det`, and `ODE.stableFocusTrajectory` solves `γ'(t) = stableFocusMatrix *ᵥ γ(t)`
globally on `ℝ`, avoids `0`, converges to `0` as `t → +∞`, and oscillates in every coordinate of
every differentiable chart `Φ` at `0` with `Function.Bijective (fderiv ℝ Φ 0)`. -/
theorem stableFocusMatrix_trajectory_oscillates :
    stableFocusMatrix.trace ^ 2 < 4 * stableFocusMatrix.det ∧
    (∀ t : ℝ, HasDerivAt stableFocusTrajectory
      (stableFocusMatrix.mulVecLin.toContinuousLinearMap (stableFocusTrajectory t)) t) ∧
    (∀ t : ℝ, stableFocusTrajectory t ≠ 0) ∧
    Tendsto stableFocusTrajectory atTop (𝓝 0) ∧
    ∀ (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      DifferentiableAt ℝ Φ 0 → Function.Bijective (fderiv ℝ Φ 0) →
      ∀ (i : Fin 2) (T : ℝ),
        ¬ MonotoneOn (fun t ↦ Φ (stableFocusTrajectory t) i) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ (stableFocusTrajectory t) i) (Ici T) := by
  have hdisc : stableFocusMatrix.trace ^ 2 < 4 * stableFocusMatrix.det := by norm_num
  have hderiv : ∀ t : ℝ, HasDerivAt stableFocusTrajectory
      (stableFocusMatrix.mulVecLin.toContinuousLinearMap (stableFocusTrajectory t)) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    fin_cases i
    · change HasDerivAt (fun s ↦ Real.exp (-s) * Real.cos s) _ t
      refine (hexp.fun_mul (Real.hasDerivAt_cos t)).congr_deriv ?_
      simp [stableFocusMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · change HasDerivAt (fun s ↦ Real.exp (-s) * Real.sin s) _ t
      refine (hexp.fun_mul (Real.hasDerivAt_sin t)).congr_deriv ?_
      simp [stableFocusMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hne : ∀ t : ℝ, stableFocusTrajectory t ≠ 0 := fun t h0 ↦ by
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    simp only [stableFocusTrajectory_zero, stableFocusTrajectory_one, Pi.zero_apply] at h00 h01
    have hsq : Real.exp (-t) ^ 2 = 0 := by
      calc Real.exp (-t) ^ 2
        _ = Real.exp (-t) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (Real.exp (-t) * Real.cos t) ^ 2 + (Real.exp (-t) * Real.sin t) ^ 2 := by ring
        _ = 0 := by rw [h00, h01]; ring
    exact (pow_ne_zero 2 (Real.exp_pos (-t)).ne') hsq
  have hlim : Tendsto stableFocusTrajectory atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hnorm : ∀ t : ℝ, ‖stableFocusTrajectory t i‖ ≤ Real.exp (-t) := fun t ↦ by
      fin_cases i
      · change ‖stableFocusTrajectory t 0‖ ≤ Real.exp (-t)
        rw [stableFocusTrajectory_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
        exact mul_le_of_le_one_right (Real.exp_pos (-t)).le (Real.abs_cos_le_one t)
      · change ‖stableFocusTrajectory t 1‖ ≤ Real.exp (-t)
        rw [stableFocusTrajectory_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
        exact mul_le_of_le_one_right (Real.exp_pos (-t)).le (Real.abs_sin_le_one t)
    exact squeeze_zero_norm hnorm Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨hdisc, hderiv, hne, hlim, fun Φ hΦ_diff hΦ_bij i T ↦ ?_⟩
  exact not_coord_monotoneOn_of_planar_focus_finTwo (T₀ := 0)
    (map_zero _) stableFocusMatrix.mulVecLin.toContinuousLinearMap.hasFDerivAt hdisc
    (fun t _ ↦ hderiv t) (fun t _ ↦ hne t) hlim hΦ_diff hΦ_bij i T

/-- Concrete Hurwitz stable node matrix `[[-1, 0], [0, -2]]` with real eigenvalues `-1` and `-2`. -/
def stableNodeMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 0 else -2)

/-- Explicit defining formula for `ODE.stableNodeMatrix`. -/
theorem stableNodeMatrix_def :
    stableNodeMatrix = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 0 else -2) := rfl

@[simp, grind =]
theorem stableNodeMatrix_trace : stableNodeMatrix.trace = -3 := by
  norm_num [stableNodeMatrix_def, Matrix.trace_fin_two]

@[simp, grind =]
theorem stableNodeMatrix_det : stableNodeMatrix.det = 2 := by
  norm_num [stableNodeMatrix_def, Matrix.det_fin_two]

/-- **Sharpness of `M.trace ^ 2 < 4 * M.det` among Hurwitz matrices**: `ODE.stableNodeMatrix` is
Hurwitz (`trace = -3 < 0`, `det = 2 > 0`) with `4 * det < trace ^ 2`, and its non-equilibrium
trajectory `t ↦ ![e^{-t}, e^{-2t}]` converges to `0` as `t → +∞`, avoids `0`, and is strictly
antitone in both coordinates. -/
theorem stableNodeMatrix_trajectory_strictAnti :
    stableNodeMatrix.trace < 0 ∧
    0 < stableNodeMatrix.det ∧
    4 * stableNodeMatrix.det < stableNodeMatrix.trace ^ 2 ∧
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), Real.exp (-2 * t)]
    (∀ t : ℝ, HasDerivAt γ (stableNodeMatrix.mulVecLin.toContinuousLinearMap (γ t)) t) ∧
    (∀ t : ℝ, γ t ≠ 0) ∧
    Tendsto γ atTop (𝓝 0) ∧
    ∀ i : Fin 2, StrictAnti (fun t ↦ γ t i) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro γ
  refine ⟨fun t ↦ ?_, fun t h0 ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ Real.exp (-s)) _ t
      refine ((hasDerivAt_id' t).fun_neg.exp).congr_deriv ?_
      simp [γ, stableNodeMatrix_def, Matrix.mulVec, dotProduct]
    · change HasDerivAt (fun s ↦ Real.exp (-2 * s)) _ t
      have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      refine (h2.exp).congr_deriv ?_
      simp [γ, stableNodeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · have h00 := congrFun h0 0
    simp only [γ, Matrix.cons_val_zero, Pi.zero_apply] at h00
    exact (Real.exp_pos (-t)).ne' h00
  · rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · change Tendsto (fun t ↦ Real.exp (-t)) atTop (𝓝 0)
      exact Real.tendsto_exp_neg_atTop_nhds_zero
    · change Tendsto (fun t ↦ Real.exp (-2 * t)) atTop (𝓝 0)
      have h2 : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
        tendsto_id.const_mul_atTop zero_lt_two
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  · intro t₁ t₂ hlt
    fin_cases i
    · change Real.exp (-t₂) < Real.exp (-t₁)
      exact Real.exp_lt_exp.mpr (by linarith)
    · change Real.exp (-2 * t₂) < Real.exp (-2 * t₁)
      exact Real.exp_lt_exp.mpr (by linarith)

end Witnesses

end ODE

end
