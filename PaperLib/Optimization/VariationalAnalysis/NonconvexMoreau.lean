/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regular Subdifferentials and Time Regularity of Nonconvex Moreau Envelopes

This module develops variational properties of the real Moreau–Yosida envelope
`TauCeti.moreauEnvelope` and proximal operator `TauCeti.proximalMap` for possibly nonconvex
real-valued functions `G : H → ℝ` on a real inner product space `H`, together with the regular
(Fréchet) subdifferential of Rockafellar–Wets (`Optimization.regularSubdifferential`).

## Main declarations

* `Optimization.regularSubdifferential`: the regular (Fréchet) subdifferential $\hat{\partial} G(x)$
  of a real-valued function $G : H \to \mathbb{R}$ on a real inner product space $H$.
* `Optimization.smul_sub_mem_regularSubdifferential_of_mem_resolvent`: for $G : H \to \mathbb{R}$,
  $\tau > 0$, and $p \in \mathrm{prox}_{\tau G}(x)$, $\tau^{-1}(x - p) \in \hat{\partial} G(p)$.
* `Optimization.moreauYosida_coe_eq_iInf`, `Optimization.moreauEnvelope_coe_eq_sInf`,
  `Optimization.nonempty_moreauYosidaResolvent_of_coercive`,
  `Optimization.moreauEnvelope_coe_eq_add_div`, and `Optimization.moreauEnvelope_coe_le_add_div`:
  infimal formulation, proximal attainment, and quadratic upper bounds for bounded-below,
  continuous, coercive functions on proper real inner product spaces.
* `Optimization.continuousOn_proximalMap_time`, `Optimization.hasDerivAt_moreauEnvelope_time`, and
  `Optimization.hamiltonJacobi_moreauEnvelope_of_hasGradientAt`: continuity of
  $t \mapsto \mathrm{prox}_{t G}(x)$, differentiability of $t \mapsto M_G^t(x)$ with derivative
  $-\frac{1}{2 t^2} \|x - \mathrm{prox}_{t G}(x)\|^2$, and the Hamilton–Jacobi identity on
  $(0, t_{\max})$ under single-valuedness of the resolvent.
* `Optimization.regularSubdifferential_eq_singleton_of_hasGradientAt` and
  `Optimization.moreauEnvelope_abs_smul`: Fréchet-differentiable singleton characterization of
  $\hat{\partial} G(x)$ and closed-form Huber formula for $G(x) = c |x|$ on $\mathbb{R}$.

## References

* Andreas Habring, Alexander Falk, Thomas Pock, *Diffusion at Absolute Zero: Langevin Sampling
  Using Successive Moreau Envelopes [conference paper]*, arXiv:2502.01358 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Optimization

/-! ### Regular (Fréchet) Subdifferential -/

section RegularSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **regular (Fréchet) subdifferential** $\hat{\partial} G(x)$ of a real-valued function
$G : H \to \mathbb{R}$ at $x \in H$: the set of vectors $v \in H$ satisfying
$G(y) \ge G(x) + \langle v, y - x \rangle - \varepsilon \|y - x\|$ near $x$ for every
$\varepsilon > 0$. -/
def regularSubdifferential (G : H → ℝ) (x : H) : Set H :=
  {v : H | ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, G y ≥ G x + ⟪v, y - x⟫ - ε * ‖y - x‖}

/-- Defining formula for `Optimization.regularSubdifferential`. -/
theorem regularSubdifferential_def (G : H → ℝ) (x : H) :
    regularSubdifferential G x =
      {v : H | ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, G y ≥ G x + ⟪v, y - x⟫ - ε * ‖y - x‖} := by
  unfold regularSubdifferential
  rfl

/-- Membership characterization for `Optimization.regularSubdifferential`. -/
theorem mem_regularSubdifferential_iff {G : H → ℝ} {x v : H} :
    v ∈ regularSubdifferential G x ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, G y ≥ G x + ⟪v, y - x⟫ - ε * ‖y - x‖ := by
  unfold regularSubdifferential
  rfl

/-- At a point where $G : H \to \mathbb{R}$ is Fréchet differentiable with Riesz gradient $g$,
the regular subdifferential consists solely of $g$. -/
theorem regularSubdifferential_eq_singleton_of_hasGradientAt [CompleteSpace H] {G : H → ℝ}
    {x g : H} (hG : HasGradientAt G g x) :
    regularSubdifferential G x = {g} := by
  ext v
  simp only [mem_regularSubdifferential_iff, mem_singleton_iff]
  constructor
  · intro hv
    have hf := hG.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf
    have hdiff : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : H), ⟪v - g, h⟫ ≤ ε * ‖h‖ := by
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have h1 := hf.bound hε2
      have h2 : ∀ᶠ h in 𝓝 (0 : H), G (x + h) ≥ G x + ⟪v, h⟫ - (ε / 2) * ‖h‖ := by
        have hcont_add : Continuous (fun h : H ↦ x + h) := continuous_const.add continuous_id
        have hmap : Tendsto (fun h : H ↦ x + h) (𝓝 (0 : H)) (𝓝 x) := by
          simpa using hcont_add.tendsto (0 : H)
        filter_upwards [hmap.eventually (hv (ε / 2) hε2)] with h hh
        simpa [add_sub_cancel_left] using hh
      filter_upwards [h1, h2] with h hh1 hh2
      have hnorm : ‖G (x + h) - G x - ⟪g, h⟫‖ ≤ (ε / 2) * ‖h‖ := by
        simpa [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] using hh1
      have hle1 : G (x + h) - G x - ⟪g, h⟫ ≤ (ε / 2) * ‖h‖ := (abs_le.1 hnorm).2
      have hle2 : G x + ⟪v, h⟫ - (ε / 2) * ‖h‖ ≤ G (x + h) := hh2
      have hhalf : (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ = ε * ‖h‖ := by ring
      rw [inner_sub_left]
      linarith
    have hzero : v - g = 0 := by
      by_contra hne
      have hnorm_pos : 0 < ‖v - g‖ := norm_pos_iff.2 hne
      have hev := hdiff (‖v - g‖ / 2) (half_pos hnorm_pos)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let t : ℝ := δ / (2 * ‖v - g‖)
      have ht_pos : 0 < t := by positivity
      have hmem : dist (t • (v - g)) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖v - g‖ = δ / 2 := by dsimp [t]; field_simp
          _ < δ := half_lt_self hδ
      have htest := hball hmem
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at htest
      have hsq : t * ‖v - g‖ ^ 2 ≤ (‖v - g‖ / 2) * (t * ‖v - g‖) := by linarith
      nlinarith [sq_pos_of_pos hnorm_pos]
    exact sub_eq_zero.1 hzero
  · rintro rfl ε hε
    have hf := hG.hasFDerivAt.isLittleO.bound hε
    filter_upwards [hf] with y hy
    simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hy
    linarith [hy.1]

/-- For any real-valued function $G : H \to \mathbb{R}$, step size $\tau > 0$, and proximal point
$p \in \mathrm{prox}_{\tau G}(x)$, the scaled residual $\tau^{-1}(x - p)$ belongs to the regular
subdifferential $\hat{\partial} G(p)$. -/
theorem smul_sub_mem_regularSubdifferential_of_mem_resolvent {G : H → ℝ} {τ : ℝ≥0} (hτ : 0 < τ)
    {x p : H} (hp : p ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) τ x) :
    ((τ : ℝ)⁻¹ • (x - p)) ∈ regularSubdifferential G p := by
  intro ε hε
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hδ : 0 < 2 * (τ : ℝ) * ε := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * (τ : ℝ) * ε, hδ, fun y hy ↦ ?_⟩
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hp y
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm] at hmin
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    have hsplit : x - y = (x - p) - (y - p) := by abel
    rw [hsplit, norm_sub_sq_real]
  have hquad : G y ≥ G p + ⟪(τ : ℝ)⁻¹ • (x - p), y - p⟫ - ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) := by
    rw [real_inner_smul_left]
    have h1 : G p + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
        G y + (‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2) / (2 * (τ : ℝ)) := by
      simpa [hsq] using hmin
    have h2 : (‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2) / (2 * (τ : ℝ)) =
        ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) - (τ : ℝ)⁻¹ * ⟪x - p, y - p⟫ +
          ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) := by
      field_simp
    linarith
  have hdist : ‖y - p‖ ≤ 2 * (τ : ℝ) * ε := (dist_eq_norm y p ▸ hy).le
  have herr : ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) ≤ ε * ‖y - p‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖y - p‖ ^ 2 = ‖y - p‖ * ‖y - p‖ := sq _
      _ ≤ (2 * (τ : ℝ) * ε) * ‖y - p‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
      _ = ε * ‖y - p‖ * (2 * (τ : ℝ)) := by ring
  linarith

end RegularSubdifferential

/-! ### Nonconvex Moreau Envelope Attainment and Variational Bounds -/

section NonconvexAttainment

variable {H : Type*} [NormedAddCommGroup H]

/-- For a real-valued function $G : H \to \mathbb{R}$ and step $\tau > 0$, `TauCeti.moreauYosida`
equals the `EReal` infimum of $y \mapsto G(y) + \|x - y\|^2 / (2 \tau)$. -/
theorem moreauYosida_coe_eq_iInf (G : H → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosida (fun y ↦ (G y : EReal)) τ x =
      ⨅ y : H, ((G y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
  rw [TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_add]

private lemma toReal_iInf_coe_eq_sInf {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hb : BddBelow (Set.range f)) :
    (⨅ i : ι, ((f i : ℝ) : EReal)).toReal = sInf (Set.range f) := by
  obtain ⟨m, hm⟩ := hb
  have hge_m : ((m : ℝ) : EReal) ≤ ⨅ i : ι, ((f i : ℝ) : EReal) :=
    le_iInf fun i ↦ EReal.coe_le_coe_iff.2 (hm ⟨i, rfl⟩)
  have hne_bot : (⨅ i : ι, ((f i : ℝ) : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hge_m
  let i₀ : ι := Classical.arbitrary ι
  have hle_i₀ : (⨅ i : ι, ((f i : ℝ) : EReal)) ≤ ((f i₀ : ℝ) : EReal) :=
    iInf_le (fun i ↦ ((f i : ℝ) : EReal)) i₀
  have hne_top : (⨅ i : ι, ((f i : ℝ) : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (f i₀)) hle_i₀
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    have hi : (⨅ j : ι, ((f j : ℝ) : EReal)) ≤ ((f i : ℝ) : EReal) :=
      iInf_le (fun j ↦ ((f j : ℝ) : EReal)) i
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hi
    exact hi
  · have hcoe : ((sInf (Set.range f) : ℝ) : EReal) ≤ ⨅ i : ι, ((f i : ℝ) : EReal) := by
      refine le_iInf fun i ↦ EReal.coe_le_coe_iff.2 ?_
      exact csInf_le ⟨m, hm⟩ ⟨i, rfl⟩
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hcoe
    exact hcoe

/-- When $G : H \to \mathbb{R}$ is bounded below and $\tau > 0$, `TauCeti.moreauEnvelope` equals
the real infimum `sInf (Set.range fun y ↦ G y + ‖x - y‖ ^ 2 / (2 * τ))`. -/
theorem moreauEnvelope_coe_eq_sInf {G : H → ℝ} (hbdd : BddBelow (Set.range G)) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : H) :
    TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) τ x =
      sInf (Set.range fun y : H ↦ G y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ))) := by
  obtain ⟨m, hm⟩ := hbdd
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hb : BddBelow (Set.range fun y : H ↦ G y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ))) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hmy : m ≤ G y := hm ⟨y, rfl⟩
    have hpen : 0 ≤ ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    linarith
  rw [TauCeti.moreauEnvelope_def, moreauYosida_coe_eq_iInf G hτ x]
  exact toReal_iInf_coe_eq_sInf hb

/-- Upper bound for the Moreau envelope of a bounded-below real function $G : H \to \mathbb{R}$
at any point $y \in H$. -/
theorem moreauEnvelope_coe_le_add_div {G : H → ℝ} (hbdd : BddBelow (Set.range G)) {τ : ℝ≥0}
    (hτ : 0 < τ) (x y : H) :
    TauCeti.moreauEnvelope (fun z ↦ (G z : EReal)) τ x ≤ G y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hb : BddBelow (Set.range fun z : H ↦ G z + ‖x - z‖ ^ 2 / (2 * (τ : ℝ))) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hmz : m ≤ G z := hm ⟨z, rfl⟩
    have hpen : 0 ≤ ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    linarith
  rw [moreauEnvelope_coe_eq_sInf ⟨m, hm⟩ hτ x]
  exact csInf_le hb ⟨y, rfl⟩

/-- Lower bound for the Moreau envelope of a function bounded below by $m$. -/
theorem le_moreauEnvelope_coe_of_forall_le {G : H → ℝ} {m : ℝ} (hm : ∀ y : H, m ≤ G y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    m ≤ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) τ x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [moreauEnvelope_coe_eq_sInf ⟨m, by rintro _ ⟨y, rfl⟩; exact hm y⟩ hτ x]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have hmy : m ≤ G y := hm y
  have hpen : 0 ≤ ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  linarith

/-- On a proper normed space, if $G : H \to \mathbb{R}$ is continuous and coercive
(`Tendsto G (cocompact H) atTop`), then the resolvent $\mathrm{prox}_{\tau G}(x)$ is nonempty for
every $\tau > 0$ and $x \in H$. -/
theorem nonempty_moreauYosidaResolvent_of_coercive [ProperSpace H] {G : H → ℝ}
    (hcont : Continuous G) (hcoer : Tendsto G (cocompact H) atTop) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    (TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) τ x).Nonempty := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let f : H → ℝ := fun y ↦ G y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ))
  have hf_cont : Continuous f :=
    hcont.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  have hev := hcoer.eventually (eventually_ge_atTop (f x + 1))
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.1 hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall x
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hball_ne : (Metric.closedBall x R).Nonempty := ⟨x, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨p, _, hp_min⟩ :=
    (isCompact_closedBall x R).exists_isMinOn hball_ne hf_cont.continuousOn
  refine ⟨p, ?_⟩
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  by_cases hz : z ∈ Metric.closedBall x R
  · exact hp_min hz
  · have hz_not_K : z ∉ K := fun hzK ↦ hz (Metric.closedBall_subset_closedBall (le_max_left _ _)
      (hR₀ hzK))
    have hGz : f x + 1 ≤ G z := hK_out hz_not_K
    have hpen : 0 ≤ ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    have hpx : f p ≤ f x := hp_min (Metric.mem_closedBall_self hR_nonneg)
    dsimp [f] at hpx hGz ⊢
    linarith

/-- Attainment identity for `TauCeti.moreauEnvelope` on a proper normed space when
$G : H \to \mathbb{R}$ is continuous and coercive. -/
theorem moreauEnvelope_coe_eq_add_div [ProperSpace H] {G : H → ℝ} (hcont : Continuous G)
    (hcoer : Tendsto G (cocompact H) atTop) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) τ x =
      G (TauCeti.proximalMap (fun y ↦ (G y : EReal)) τ x) +
        ‖x - TauCeti.proximalMap (fun y ↦ (G y : EReal)) τ x‖ ^ 2 / (2 * (τ : ℝ)) := by
  have hp := TauCeti.proximalMap_mem_of_nonempty
    (nonempty_moreauYosidaResolvent_of_coercive hcont hcoer hτ x)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_add] at hp
  rw [TauCeti.moreauEnvelope_def, ← hp.2, EReal.toReal_coe]

end NonconvexAttainment

/-! ### Time Regularity of Proximal Operator and Moreau Envelope -/

section TimeRegularity

variable {H : Type*} [NormedAddCommGroup H]

private lemma norm_sub_proximalMap_sq_le_of_bounded {G : H → ℝ} {m : ℝ} (hm : ∀ y : H, m ≤ G y)
    {τ : ℝ≥0} (hτ : 0 < τ) {x p : H}
    (hp : p ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) τ x) :
    ‖x - p‖ ^ 2 ≤ 2 * (τ : ℝ) * (G x - m) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hp x
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_self] at hmin
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hmin
  have hmp : m ≤ G p := hm p
  have hdiv : ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤ G x - m := by linarith
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (τ : ℝ))).1 hdiv
  linarith

/-- Continuity of the proximal trajectory $t \mapsto \mathrm{prox}_{t G}(x)$ on $(0, t_{\max})$
for any fixed $x \in H$ when $G : H \to \mathbb{R}$ is continuous, bounded below, coercive, and
its resolvent is single-valued on $(0, t_{\max})$. -/
theorem continuousOn_proximalMap_time [ProperSpace H] {G : H → ℝ} (hcont : Continuous G)
    (hbdd : BddBelow (Set.range G)) (hcoer : Tendsto G (cocompact H) atTop) {t_max : ℝ}
    (hsingle : ∀ t : ℝ, t ∈ Set.Ioo 0 t_max →
      ∀ x : H,
        (TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x).Subsingleton)
    (x : H) :
    ContinuousOn (fun t : ℝ ↦ TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x)
      (Set.Ioo 0 t_max) := by
  obtain ⟨m, hm⟩ := hbdd
  have hm' : ∀ y : H, m ≤ G y := fun y ↦ hm ⟨y, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.2 fun u lim hu ↦ ?_
  let t : ℝ := lim.val
  have ht_pos : 0 < t := lim.property.1
  have ht_lt : t < t_max := lim.property.2
  have hu_val : Tendsto (fun n ↦ (u n).val) atTop (𝓝 t) :=
    (continuous_subtypeVal.tendsto lim).comp hu
  let p : ℝ → H := fun s ↦ TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal s) x
  have hp_mem : ∀ s ∈ Set.Ioo 0 t_max,
      p s ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal s) x := by
    intro s hs
    exact TauCeti.proximalMap_mem_of_nonempty
      (nonempty_moreauYosidaResolvent_of_coercive hcont hcoer (Real.toNNReal_pos.2 hs.1) x)
  have hGx_ge : m ≤ G x := hm' x
  let R : ℝ := Real.sqrt (2 * t_max * (G x - m))
  have hball : ∀ n : ℕ, p (u n).val ∈ Metric.closedBall x R := by
    intro n
    have hun_pos : 0 < (u n).val := (u n).property.1
    have hun_lt : (u n).val < t_max := (u n).property.2
    have hτn : 0 < Real.toNNReal (u n).val := Real.toNNReal_pos.2 hun_pos
    have hsq := norm_sub_proximalMap_sq_le_of_bounded hm' hτn (hp_mem (u n).val (u n).property)
    rw [Real.coe_toNNReal _ hun_pos.le] at hsq
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hle_max : ‖x - p (u n).val‖ ^ 2 ≤ 2 * t_max * (G x - m) := by
      have h0 : 0 ≤ 2 * (G x - m) := by linarith
      nlinarith
    calc ‖x - p (u n).val‖ = Real.sqrt (‖x - p (u n).val‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * t_max * (G x - m)) := Real.sqrt_le_sqrt hle_max
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ, hfar⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨q, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall x R).tendsto_subseq (fun n ↦ hball (φ n))
  have hq_mem : q ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    have hτt : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht_pos
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτt,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτt, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.coe_toNNReal _ ht_pos.le]
    let idx : ℕ → ℕ := φ ∘ ψ
    have hidx_mono : StrictMono idx := hφ.comp hψ
    have hu_sub : Tendsto (fun n ↦ (u (idx n)).val) atTop (𝓝 t) :=
      hu_val.comp hidx_mono.tendsto_atTop
    have hp_sub : Tendsto (fun n ↦ p (u (idx n)).val) atTop (𝓝 q) := hlim
    have hstep : ∀ n : ℕ,
        G (p (u (idx n)).val) + ‖x - p (u (idx n)).val‖ ^ 2 / (2 * (u (idx n)).val) ≤
          G z + ‖x - z‖ ^ 2 / (2 * (u (idx n)).val) := by
      intro n
      have hpos_n : 0 < (u (idx n)).val := (u (idx n)).property.1
      have hτn : 0 < Real.toNNReal (u (idx n)).val := Real.toNNReal_pos.2 hpos_n
      have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτn
        (hp_mem (u (idx n)).val (u (idx n)).property) z
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ hpos_n.le] at hmin
      exact hmin
    have hlhs : Tendsto
        (fun n ↦ G (p (u (idx n)).val) + ‖x - p (u (idx n)).val‖ ^ 2 / (2 * (u (idx n)).val))
        atTop (𝓝 (G q + ‖x - q‖ ^ 2 / (2 * t))) := by
      refine (hcont.continuousAt.tendsto.comp hp_sub).add ?_
      refine (((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto.comp
        hp_sub).div ?_ (by positivity)
      exact tendsto_const_nhds.mul hu_sub
    have hrhs : Tendsto
        (fun n ↦ G z + ‖x - z‖ ^ 2 / (2 * (u (idx n)).val))
        atTop (𝓝 (G z + ‖x - z‖ ^ 2 / (2 * t))) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div ?_ (by positivity))
      exact tendsto_const_nhds.mul hu_sub
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
  have hq_eq : q = p t := hsingle t ⟨ht_pos, ht_lt⟩ x hq_mem (hp_mem t ⟨ht_pos, ht_lt⟩)
  have hlim' : Tendsto (fun n ↦ p (u (φ (ψ n))).val) atTop (𝓝 (p t)) := hq_eq ▸ hlim
  have hclose := (Metric.tendsto_nhds.1 hlim' ε hε).exists
  obtain ⟨k, hk⟩ := hclose
  exact hfar (ψ k) hk

/-- Differentiability of $t \mapsto M_G^t(x)$ on $(0, t_{\max})$ with derivative
$-\frac{1}{2 t^2} \|x - \mathrm{prox}_{t G}(x)\|^2$ for any fixed $x \in H$. -/
theorem hasDerivAt_moreauEnvelope_time [ProperSpace H] {G : H → ℝ} (hcont : Continuous G)
    (hbdd : BddBelow (Set.range G)) (hcoer : Tendsto G (cocompact H) atTop) {t_max : ℝ}
    (hsingle : ∀ t : ℝ, t ∈ Set.Ioo 0 t_max →
      ∀ x : H,
        (TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x).Subsingleton)
    (x : H) {t : ℝ} (ht : t ∈ Set.Ioo 0 t_max) :
    HasDerivAt
      (fun τ : ℝ ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal τ) x)
      (-(1 / (2 * t ^ 2)) *
        ‖x - TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x‖ ^ 2) t := by
  let M : ℝ → ℝ := fun τ ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal τ) x
  let p : ℝ → H := fun τ ↦ TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal τ) x
  have hp_cont : ContinuousWithinAt p (Set.Ioo 0 t_max) t :=
    continuousOn_proximalMap_time hcont hbdd hcoer hsingle x t ht
  have hp_tendsto : Tendsto p (𝓝 t) (𝓝 (p t)) := by
    rw [← nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds ht)]
    exact hp_cont
  have hsqueeze : ∀ᶠ s in 𝓝[≠] t,
      min (-(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (-(1 / (2 * s * t)) * ‖x - p s‖ ^ 2) ≤
        (M s - M t) / (s - t) ∧
      (M s - M t) / (s - t) ≤
        max (-(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (-(1 / (2 * s * t)) * ‖x - p s‖ ^ 2) := by
    have hmem : ∀ᶠ s in 𝓝[≠] t, s ∈ Set.Ioo 0 t_max ∧ s ≠ t :=
      Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)) self_mem_nhdsWithin
    filter_upwards [hmem] with s ⟨hs, hne⟩
    have hs_pos : 0 < s := hs.1
    have ht_pos : 0 < t := ht.1
    have hτs : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs_pos
    have hτt : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht_pos
    have hMs_att : M s = G (p s) + ‖x - p s‖ ^ 2 / (2 * s) := by
      simpa [M, p, Real.coe_toNNReal _ hs_pos.le] using
        moreauEnvelope_coe_eq_add_div hcont hcoer hτs x
    have hMt_att : M t = G (p t) + ‖x - p t‖ ^ 2 / (2 * t) := by
      simpa [M, p, Real.coe_toNNReal _ ht_pos.le] using
        moreauEnvelope_coe_eq_add_div hcont hcoer hτt x
    have hMs_le : M s ≤ G (p t) + ‖x - p t‖ ^ 2 / (2 * s) := by
      simpa [M, p, Real.coe_toNNReal _ hs_pos.le] using
        moreauEnvelope_coe_le_add_div hbdd hτs x (p t)
    have hMt_le : M t ≤ G (p s) + ‖x - p s‖ ^ 2 / (2 * t) := by
      simpa [M, p, Real.coe_toNNReal _ ht_pos.le] using
        moreauEnvelope_coe_le_add_div hbdd hτt x (p s)
    have hdiff_le : M s - M t ≤ ((t - s) / (2 * s * t)) * ‖x - p t‖ ^ 2 := by
      have halg : ‖x - p t‖ ^ 2 / (2 * s) - ‖x - p t‖ ^ 2 / (2 * t) =
          ((t - s) / (2 * s * t)) * ‖x - p t‖ ^ 2 := by
        field_simp
      linarith
    have hdiff_ge : ((t - s) / (2 * s * t)) * ‖x - p s‖ ^ 2 ≤ M s - M t := by
      have halg : ‖x - p s‖ ^ 2 / (2 * s) - ‖x - p s‖ ^ 2 / (2 * t) =
          ((t - s) / (2 * s * t)) * ‖x - p s‖ ^ 2 := by
        field_simp
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hst_neg : s - t < 0 := sub_neg.2 hlt
      have h1 : -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2 ≤ (M s - M t) / (s - t) := by
        rw [le_div_iff_of_neg hst_neg]
        have hlhs_eq : -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2 * (s - t) =
            ((t - s) / (2 * s * t)) * ‖x - p t‖ ^ 2 := by ring
        linarith
      have h2 : (M s - M t) / (s - t) ≤ -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2 := by
        rw [div_le_iff_of_neg hst_neg]
        have hrhs_eq : -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2 * (s - t) =
            ((t - s) / (2 * s * t)) * ‖x - p s‖ ^ 2 := by ring
        linarith
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · have hst_pos : 0 < s - t := sub_pos.2 hgt
      have h1 : -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2 ≤ (M s - M t) / (s - t) := by
        rw [le_div_iff₀ hst_pos]
        have hrhs_eq : -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2 * (s - t) =
            ((t - s) / (2 * s * t)) * ‖x - p s‖ ^ 2 := by ring
        linarith
      have h2 : (M s - M t) / (s - t) ≤ -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2 := by
        rw [div_le_iff₀ hst_pos]
        have hlhs_eq : -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2 * (s - t) =
            ((t - s) / (2 * s * t)) * ‖x - p t‖ ^ 2 := by ring
        linarith
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  have ht_pos : 0 < t := ht.1
  have hlim_a : Tendsto (fun s : ℝ ↦ -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (𝓝[≠] t)
      (𝓝 (-(1 / (2 * t ^ 2)) * ‖x - p t‖ ^ 2)) := by
    have h0 : Tendsto (fun s : ℝ ↦ -(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (𝓝 t)
        (𝓝 (-(1 / (2 * t * t)) * ‖x - p t‖ ^ 2)) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      refine Tendsto.neg (tendsto_const_nhds.div ?_ (by positivity))
      exact (tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds
    rw [show 2 * t ^ 2 = 2 * t * t by ring]
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_b : Tendsto (fun s : ℝ ↦ -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2) (𝓝[≠] t)
      (𝓝 (-(1 / (2 * t ^ 2)) * ‖x - p t‖ ^ 2)) := by
    have h0 : Tendsto (fun s : ℝ ↦ -(1 / (2 * s * t)) * ‖x - p s‖ ^ 2) (𝓝 t)
        (𝓝 (-(1 / (2 * t * t)) * ‖x - p t‖ ^ 2)) := by
      refine Tendsto.mul ?_ ?_
      · refine Tendsto.neg (tendsto_const_nhds.div ?_ (by positivity))
        exact (tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds
      · exact (((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto.comp
          hp_tendsto)
    rw [show 2 * t ^ 2 = 2 * t * t by ring]
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_min : Tendsto
      (fun s : ℝ ↦ min (-(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (-(1 / (2 * s * t)) * ‖x - p s‖ ^ 2))
      (𝓝[≠] t) (𝓝 (-(1 / (2 * t ^ 2)) * ‖x - p t‖ ^ 2)) := by
    simpa only [min_self] using hlim_a.min hlim_b
  have hlim_max : Tendsto
      (fun s : ℝ ↦ max (-(1 / (2 * s * t)) * ‖x - p t‖ ^ 2) (-(1 / (2 * s * t)) * ‖x - p s‖ ^ 2))
      (𝓝[≠] t) (𝓝 (-(1 / (2 * t ^ 2)) * ‖x - p t‖ ^ 2)) := by
    simpa only [max_self] using hlim_a.max hlim_b
  have hsl : Tendsto (fun s : ℝ ↦ (M s - M t) / (s - t)) (𝓝[≠] t)
      (𝓝 (-(1 / (2 * t ^ 2)) * ‖x - p t‖ ^ 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_min hlim_max
      (hsqueeze.mono fun _ h ↦ h.1) (hsqueeze.mono fun _ h ↦ h.2)
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont_add : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
      have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 t) := by
        simpa using hcont_add.tendsto (0 : ℝ)
      exact hadd.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomp := hsl.comp hshift
  simpa only [Function.comp_def, add_sub_cancel_left, slope, vsub_eq_sub, div_eq_inv_mul,
    smul_eq_mul, M, p] using hcomp

/-- Hamilton–Jacobi equation for the Moreau envelope: under the standing time-regularity
hypotheses of `hasDerivAt_moreauEnvelope_time` in a proper real inner product space, whenever the
spatial Riesz gradient of $M_G^t$ at $x$ equals $t^{-1}(x - \mathrm{prox}_{t G}(x))$, one has
$\partial_t M_G^t(x) + \frac{1}{2} \|\nabla M_G^t(x)\|^2 = 0$. -/
theorem hamiltonJacobi_moreauEnvelope_of_hasGradientAt
    [ProperSpace H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → ℝ}
    (hcont : Continuous G) (hbdd : BddBelow (Set.range G))
    (hcoer : Tendsto G (cocompact H) atTop) {t_max : ℝ}
    (hsingle : ∀ t : ℝ, t ∈ Set.Ioo 0 t_max → ∀ x : H,
      (TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x).Subsingleton)
    (x : H) {t : ℝ} (ht : t ∈ Set.Ioo 0 t_max)
    (hgrad : HasGradientAt
      (fun z : H ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal t) z)
      ((1 / t) • (x - TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x)) x) :
    deriv (fun τ : ℝ ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal τ) x) t +
      (1 / 2) * ‖∇ (fun z : H ↦ TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal t) z)
        x‖ ^ 2 = 0 := by
  rw [(hasDerivAt_moreauEnvelope_time hcont hbdd hcoer hsingle x ht).deriv, hgrad.gradient,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht_ne : t ≠ 0 := ht.1.ne'
  field_simp
  ring

end TimeRegularity

/-! ### Closed-Form Huber Moreau Envelope on ℝ -/

section HuberExample

/-- Closed-form Moreau–Yosida envelope of the scaled absolute value $G(x) = c |x|$ ($c > 0$) on
$\mathbb{R}$ for $t > 0$ (the Huber functional): $M_G^t(x) = c |x| - \frac{t c^2}{2}$ when
$|x| > t c$, and $M_G^t(x) = \frac{x^2}{2 t}$ when $|x| \le t c$. -/
theorem moreauEnvelope_abs_smul {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : ℝ) :
    TauCeti.moreauEnvelope (fun y : ℝ ↦ ((c * |y| : ℝ) : EReal)) (Real.toNNReal t) x =
      if t * c < |x| then c * |x| - t * c ^ 2 / 2 else x ^ 2 / (2 * t) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  have hbdd : BddBelow (Set.range fun y : ℝ ↦ c * |y|) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    positivity
  rw [moreauEnvelope_coe_eq_sInf hbdd hτ x, Real.coe_toNNReal _ ht.le]
  have hlb : BddBelow (Set.range fun y : ℝ ↦ c * |y| + ‖x - y‖ ^ 2 / (2 * t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    positivity
  split_ifs with hcase
  · refine le_antisymm ?_ ?_
    · have hsign : |x| ≠ 0 := by
        have : 0 < t * c := by positivity
        linarith [abs_nonneg x]
      let y₀ : ℝ := x - (t * c / |x|) * x
      have hy₀_abs : |y₀| = |x| - t * c := by
        have hfac : y₀ = (1 - t * c / |x|) * x := by dsimp [y₀]; ring
        have hpos1 : 0 < 1 - t * c / |x| := by
          rw [sub_pos, div_lt_one (by positivity)]
          exact hcase
        rw [hfac, abs_mul, abs_of_pos hpos1, sub_mul, one_mul, div_mul_cancel₀ _ hsign]
      have hval : c * |y₀| + ‖x - y₀‖ ^ 2 / (2 * t) = c * |x| - t * c ^ 2 / 2 := by
        have hdiff : x - y₀ = (t * c / |x|) * x := by dsimp [y₀]; ring
        rw [hy₀_abs, hdiff, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (by positivity : 0 < t * c), abs_abs, div_mul_cancel₀ _ hsign]
        field_simp
        ring
      exact (csInf_le hlb ⟨y₀, rfl⟩).trans_eq hval
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      have htri : |x| ≤ |y| + |x - y| := by
        simpa [sub_add_cancel] using abs_add_le y (x - y)
      have hsq : 0 ≤ (|x - y| - t * c) ^ 2 / (2 * t) := by positivity
      have halg : c * (|x| - |x - y|) + (x - y) ^ 2 / (2 * t) =
          c * |x| - t * c ^ 2 / 2 + (|x - y| - t * c) ^ 2 / (2 * t) := by
        rw [← sq_abs (x - y)]
        field_simp
        ring
      nlinarith
  · push Not at hcase
    refine le_antisymm ?_ ?_
    · have hval : c * |(0 : ℝ)| + ‖x - 0‖ ^ 2 / (2 * t) = x ^ 2 / (2 * t) := by
        simp [Real.norm_eq_abs, sq_abs]
      exact (csInf_le hlb ⟨0, rfl⟩).trans_eq hval
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      have htri : |x| ≤ |y| + |x - y| := by
        simpa [sub_add_cancel] using abs_add_le y (x - y)
      have hsq : 0 ≤ (|x - y| - |x|) ^ 2 / (2 * t) := by positivity
      have halg : c * (|x| - |x - y|) + (x - y) ^ 2 / (2 * t) =
          x ^ 2 / (2 * t) + (|x - y| - |x|) ^ 2 / (2 * t) + (c - |x| / t) * (|x| - |x - y|) := by
        rw [← sq_abs (x - y), ← sq_abs x]
        field_simp
        ring
      by_cases hle : |x - y| ≤ |x|
      · have hc_ge : |x| / t ≤ c := (div_le_iff₀ ht).2 (by linarith)
        have hnonneg : 0 ≤ (c - |x| / t) * (|x| - |x - y|) :=
          mul_nonneg (sub_nonneg.2 hc_ge) (sub_nonneg.2 hle)
        nlinarith
      · push Not at hle
        have hpos_y : 0 ≤ c * |y| := by positivity
        have hsq2 : x ^ 2 / (2 * t) ≤ (x - y) ^ 2 / (2 * t) := by
          rw [← sq_abs x, ← sq_abs (x - y)]
          gcongr
        linarith

end HuberExample

end Optimization
