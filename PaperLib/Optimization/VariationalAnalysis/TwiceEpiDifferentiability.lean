/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.PartlySmooth
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.SecondSubderivative
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proximal Subdifferentials, Second Subderivatives, and Twice Epi-Differentiability

Second-order variational analysis of extended-real functions on real inner product spaces,
following Rockafellar–Wets (Chapter 13) and Chieu–Hien–Nghia–Tuan:

1. **Proximal subdifferentials (`proximalSubdiff`)**: quadratic lower-support definition,
   equivalent lower-limit characterization, inclusions into Fréchet and limiting subdifferentials,
   local congruence, extraction from prox-regularity, and inclusion of the convex subdifferential.
2. **Subdifferential continuity (`IsSubdifferentiallyContinuousAtFor`) and hypomonotonicity**:
   continuity along the limiting subdifferential graph, sufficient conditions from continuity or
   Lipschitz continuity on the finite domain, removal of the value bound from prox-regularity,
   and local hypomonotonicity of the limiting subdifferential (Rockafellar–Wets Theorem 13.36).
3. **Second subderivatives (`secondSubderiv`), twice epi-differentiability
   (`IsTwiceEpiDiffAtFor`), and critical cones (`criticalCone`)**: second-order difference
   quotients, local congruence, sequential lower bound, positive homogeneity of degree two, lower
   semicontinuity, quadratic lower bounds, infinity outside the critical cone, and nonnegativity
   at local minima.
4. **Second-order calculus and optimality**: Euler's identity for positively homogeneous degree-two
   functions (`inner_eq_two_mul_of_posHomTwo`), inclusion of the graphical derivative of the
   limiting subdifferential in the proximal and limiting subdifferentials of the half second
   subderivative (Rockafellar–Wets Theorem 13.40 inclusion), and the finite-dimensional
   characterization of quadratic growth (Rockafellar–Wets Theorem 13.24).
5. **Witnesses**: explicit evaluation and twice epi-differentiability of `x ↦ (1 / 2) * ‖x‖ ^ 2`,
   and emptiness of `proximalSubdiff (fun x : ℝ ↦ (-|x| : EReal)) 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Chapter 13 (Theorems 13.24, 13.36, 13.40).
- N. H. Chieu, L. V. Hien, T. T. A. Nghia, and H. A. Tuan, *Quadratic growth and strong metric
  subregularity of the subdifferential via subgradient graphical derivative*, SIAM J. Optim. 31(1)
  (2021), 545–568, Lemma 3.6.

## References

* Nguyen Huy Chieu, Nguyen Thi Quynh Trang, Ha Anh Tuan, *Quadratic Growth and Strong Metric
  Subregularity of the Subdifferential for a Class of Non-prox-regular Functions*,
  arXiv:2109.03399 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma ereal_liminf_mono {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : u ≤ᶠ[l] v) : Filter.liminf u l ≤ Filter.liminf v l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (ha.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_liminf_le_liminf_comp {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma ereal_mul_inv_cancel_left {a : ℝ} (ha : 0 < a) (x : EReal) :
    ((a⁻¹ : ℝ) : EReal) * ((a : EReal) * x) = x := by
  have hp : (0 : EReal) < (a : EReal) := EReal.coe_pos.2 ha
  have hp' : (0 : EReal) < ((a⁻¹ : ℝ) : EReal) := EReal.coe_pos.2 (inv_pos.2 ha)
  cases x with
  | bot => simp [EReal.mul_bot_of_pos hp, EReal.mul_bot_of_pos hp']
  | top => simp [EReal.mul_top_of_pos hp, EReal.mul_top_of_pos hp']
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma ereal_mul_inv_cancel_right {a : ℝ} (ha : 0 < a) (x : EReal) :
    (a : EReal) * (((a⁻¹ : ℝ) : EReal) * x) = x := by
  simpa [inv_inv] using ereal_mul_inv_cancel_left (inv_pos.2 ha) x

private noncomputable def ereal_orderIsoMulPos (a : ℝ) (ha : 0 < a) : EReal ≃o EReal where
  toFun x := (a : EReal) * x
  invFun x := ((a⁻¹ : ℝ) : EReal) * x
  left_inv x := ereal_mul_inv_cancel_left ha x
  right_inv x := ereal_mul_inv_cancel_right ha x
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change (a : EReal) * x ≤ (a : EReal) * y at h
    have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_pos.2 ha).le)
    rwa [ereal_mul_inv_cancel_left ha, ereal_mul_inv_cancel_left ha] at h',
    fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 ha.le)⟩

private lemma ereal_liminf_orderIso {α : Type*} {l : Filter α} (e : EReal ≃o EReal)
    (g : α → EReal) : Filter.liminf (fun x ↦ e (g x)) l = e (Filter.liminf g l) := by
  refine le_antisymm ?_ ?_
  · rw [liminf_eq, sSup_le_iff]
    intro c hc
    rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [liminf_eq]; exact le_sSup (hc.mono fun _ hx ↦ e.symm_apply_le.2 hx))
  · rw [← e.le_symm_apply, liminf_eq, sSup_le_iff]
    intro b hb
    rw [e.le_symm_apply, liminf_eq]
    exact le_sSup (hb.mono fun _ hx ↦ e.monotone hx)

private lemma ereal_liminf_const_mul {α : Type*} {l : Filter α} {a : ℝ} (ha : 0 < a)
    (g : α → EReal) :
    Filter.liminf (fun x ↦ (a : EReal) * g x) l = (a : EReal) * Filter.liminf g l :=
  ereal_liminf_orderIso (ereal_orderIsoMulPos a ha) g

private lemma ereal_add_neg_coe_cancel (r : ℝ) (x : EReal) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  cases x with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private noncomputable def ereal_orderIsoAddCoe (r : ℝ) : EReal ≃o EReal where
  toFun x := x + (r : EReal)
  invFun x := x + ((-r : ℝ) : EReal)
  left_inv x := ereal_add_neg_coe_cancel r x
  right_inv x := by simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change x + (r : EReal) ≤ y + (r : EReal) at h
    have h' := add_le_add_left h ((-r : ℝ) : EReal)
    rwa [ereal_add_neg_coe_cancel r, ereal_add_neg_coe_cancel r] at h',
    fun h ↦ add_le_add_left h (r : EReal)⟩

private lemma ereal_liminf_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.liminf (fun x ↦ g x + (r : EReal)) l = Filter.liminf g l + (r : EReal) :=
  ereal_liminf_orderIso (ereal_orderIsoAddCoe r) g

private lemma ereal_liminf_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf u l + (c : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l := by
  have hε : ∀ ε > (0 : ℝ), Filter.liminf u l + ((c - ε : ℝ) : EReal) ≤
      Filter.liminf (fun x ↦ u x + (v x : EReal)) l := fun ε hε ↦ by
    rw [← ereal_liminf_add_const]
    refine ereal_liminf_mono ?_
    filter_upwards [hv.eventually (Ioi_mem_nhds (show c - ε < c by linarith))] with x hx
    exact add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)
  cases hL : Filter.liminf u l with
  | bot => simp
  | top =>
    have h1 := hε 1 zero_lt_one; rw [hL, EReal.top_add_coe] at h1
    simpa [EReal.top_add_coe] using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases hR : Filter.liminf (fun x ↦ u x + (v x : EReal)) l with
    | bot =>
      have h1 := hε 1 zero_lt_one; rw [hL, hR, ← EReal.coe_add] at h1
      exact False.elim ((EReal.bot_lt_coe _).not_ge h1)
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hεpos ↦ ?_
      have h1 := hε ε hεpos; rw [hL, hR, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_liminf_coe_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℝ}
    {c : ℝ} (hg : Tendsto g l (𝓝 c)) :
    Filter.liminf (fun x ↦ (g x : EReal)) l = (c : EReal) :=
  ((continuous_coe_real_ereal.tendsto c).comp hg).liminf_eq

private lemma ereal_tendsto_div_nhdsGT_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t : ℝ ↦ ((η / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun _ ha ↦ (not_top_lt ha).elim⟩
  obtain ⟨r, har, _⟩ := EReal.exists_between_coe_real ha
  let M : ℝ := max r 0 + 1
  have hM : 0 < M := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hM)] with t ⟨ht0, ht_lt⟩
  refine har.trans (EReal.coe_lt_coe_iff.2 ?_)
  have h1 : M < η / t := (lt_div_iff₀ ht0).2 (by rw [mul_comm]; exact (lt_div_iff₀ hM).1 ht_lt)
  have hr : r < M := (le_max_left r 0).trans_lt (by simp [M])
  exact hr.trans h1

private lemma tendsto_add_smul_nhdsGT_prod {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) :
    Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 x) := by
  have hcont : Continuous (fun p : ℝ × E ↦ x + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have htend₀ : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝 ((0 : ℝ), w)) (𝓝 x) := by
    simpa using hcont.tendsto ((0 : ℝ), w)
  exact htend₀.mono_left (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

private lemma ereal_ne_bot_of_coe_le {a : ℝ} {x : EReal} (h : (a : EReal) ≤ x) : x ≠ ⊥ :=
  fun hbot ↦ (EReal.bot_lt_coe a).not_ge (hbot ▸ h)

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ### 1. Proximal Subdifferentials (`proximalSubdiff`) -/

section ProximalSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proximal subdifferential of `f : H → EReal` at `xBar : H`: the set of `v : H` such that
`f xBar` is finite and there exist `r ≥ 0` and `δ > 0` with
`(f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 ≤ f x` for all
`x ∈ Metric.closedBall xBar δ`. -/
def proximalSubdiff (f : H → EReal) (xBar : H) : Set H :=
  {v | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
    ∃ r ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        (((f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x}

/-- Definitional unfolding of `VariationalAnalysis.proximalSubdiff`. -/
theorem proximalSubdiff_def (f : H → EReal) (xBar : H) :
    proximalSubdiff f xBar =
      {v | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∃ r ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar δ,
            (((f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤
              f x} := by rfl

/-- Membership characterization of `VariationalAnalysis.proximalSubdiff`. -/
@[simp, grind =] theorem mem_proximalSubdiff_iff {f : H → EReal} {xBar v : H} :
    v ∈ proximalSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∃ r ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar δ,
            (((f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤
              f x := by rfl

/-- Lower-limit characterization of the proximal subdifferential: `v ∈ proximalSubdiff f xBar`
if and only if `f xBar` is finite and
`liminf_{x → xBar, x ≠ xBar} ‖x - xBar‖⁻² * (f x - (f xBar).toReal - ⟪v, x - xBar⟫_ℝ) > ⊥`. -/
theorem mem_proximalSubdiff_iff_bot_lt_liminf {f : H → EReal} {xBar v : H} :
    v ∈ proximalSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        (⊥ : EReal) < Filter.liminf
          (fun x : H ↦ (((‖x - xBar‖ ^ 2)⁻¹ : ℝ) : EReal) *
            (f x + (-(f xBar).toReal - ⟪v, x - xBar⟫_ℝ : ℝ)))
          (𝓝[≠] xBar) := by
  rw [mem_proximalSubdiff_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ⟨?_, ?_⟩
  · rintro ⟨r, _, δ, hδ, hquad⟩
    refine (EReal.bot_lt_coe (-(r / 2))).trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xBar hδ),
      self_mem_nhdsWithin (s := ({xBar}ᶜ : Set H))] with x hxB hxne
    have hne : ‖x - xBar‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxne)
    have hadd := add_le_add_left (hquad x hxB) ((-(f xBar).toReal - ⟪v, x - xBar⟫_ℝ : ℝ) : EReal)
    rw [← EReal.coe_add, show ((f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2) +
      (-(f xBar).toReal - ⟪v, x - xBar⟫_ℝ) = -(r / 2) * ‖x - xBar‖ ^ 2 by ring] at hadd
    have hmul := mul_le_mul_of_nonneg_left hadd
      (EReal.coe_nonneg.2 (inv_nonneg.2 (sq_nonneg ‖x - xBar‖)))
    rw [← EReal.coe_mul, show (‖x - xBar‖ ^ 2)⁻¹ * (-(r / 2) * ‖x - xBar‖ ^ 2) = -(r / 2) by
      field_simp [hne]] at hmul
    exact hmul
  · intro hlt
    obtain ⟨m, _, hm_lt⟩ := EReal.exists_between_coe_real hlt
    have hev := eventually_lt_of_lt_liminf hm_lt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ', hδ', hbound⟩ := hev
    let r : ℝ := max 0 (-2 * m)
    refine ⟨r, le_max_left _ _, δ' / 2, half_pos hδ', fun x hxB ↦ ?_⟩
    by_cases hxeq : x = xBar
    · subst hxeq
      simp only [sub_self, inner_zero_right, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero, sub_zero]
      rw [EReal.coe_toReal htop hbot]
    · have hdist : dist x xBar < δ' := (Metric.mem_closedBall.1 hxB).trans_lt (half_lt_self hδ')
      have hnorm : 0 < ‖x - xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxeq))
      have h1 : ((-(r / 2) : ℝ) : EReal) ≤ (((‖x - xBar‖ ^ 2)⁻¹ : ℝ) : EReal) *
          (f x + (-(f xBar).toReal - ⟪v, x - xBar⟫_ℝ : ℝ)) :=
        (EReal.coe_le_coe_iff.2 (by have : -2 * m ≤ r := le_max_right _ _; linarith)).trans
          (hbound hdist hxeq).le
      have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hnorm.le)
      rw [← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hnorm.ne',
        EReal.coe_one, one_mul] at h2
      have h3 := add_le_add_left h2 (((f xBar).toReal + ⟪v, x - xBar⟫_ℝ : ℝ) : EReal)
      rw [← EReal.coe_add, add_assoc, ← EReal.coe_add] at h3
      have hz : (-(f xBar).toReal - ⟪v, x - xBar⟫_ℝ) + ((f xBar).toReal + ⟪v, x - xBar⟫_ℝ) = 0 :=
        by ring
      have hl : ‖x - xBar‖ ^ 2 * -(r / 2) + ((f xBar).toReal + ⟪v, x - xBar⟫_ℝ) =
          (f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 := by ring
      rwa [hz, hl, EReal.coe_zero, add_zero] at h3

/-- Every proximal subgradient is a Fréchet subgradient. -/
theorem proximalSubdiff_subset_innerFrechetSubdiff (f : H → EReal) (xBar : H) :
    proximalSubdiff f xBar ⊆ innerFrechetSubdiff f xBar := by
  intro v hv
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, r, hr, δ, hδ, hquad⟩
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun η hη ↦ ⟨min δ (2 * η / (r + 1)),
    lt_min hδ (div_pos (by positivity) (by linarith)), fun y hy ↦ ?_⟩⟩
  refine le_trans ?_ (hquad y (Metric.mem_closedBall.2
    (by rw [dist_eq_norm]; exact hy.le.trans (min_le_left _ _))))
  rw [EReal.coe_le_coe_iff]
  have hmul : (r / 2) * ‖y - xBar‖ ≤ η :=
    calc (r / 2) * ‖y - xBar‖
        ≤ ((r + 1) / 2) * (2 * η / (r + 1)) :=
          mul_le_mul (by linarith) (hy.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
      _ = η := by field_simp [show r + 1 ≠ 0 by linarith]
  have hsq : (r / 2) * ‖y - xBar‖ ^ 2 ≤ η * ‖y - xBar‖ := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  linarith

/-- Every proximal subgradient is a limiting subgradient. -/
theorem proximalSubdiff_subset_innerLimitingSubdiff (f : H → EReal) (xBar : H) :
    proximalSubdiff f xBar ⊆ innerLimitingSubdiff f xBar :=
  (proximalSubdiff_subset_innerFrechetSubdiff f xBar).trans
    (innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar)

/-- Local congruence of `proximalSubdiff`: if `f₁ =ᶠ[𝓝 xBar] f₂`, then
`proximalSubdiff f₁ xBar = proximalSubdiff f₂ xBar`. -/
theorem proximalSubdiff_congr_nhds {f₁ f₂ : H → EReal} {xBar : H} (h : f₁ =ᶠ[𝓝 xBar] f₂) :
    proximalSubdiff f₁ xBar = proximalSubdiff f₂ xBar := by
  have heq : f₁ xBar = f₂ xBar := h.eq_of_nhds
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 h
  ext v; simp only [mem_proximalSubdiff_iff, heq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, δ, hδ, hquad⟩
    refine ⟨r, hr, min δ (δ₀ / 2), lt_min hδ (half_pos hδ₀), fun x hx ↦ ?_⟩
    rw [← hball ((Metric.mem_closedBall.1 hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))]
    exact hquad x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  · rintro ⟨r, hr, δ, hδ, hquad⟩
    refine ⟨r, hr, min δ (δ₀ / 2), lt_min hδ (half_pos hδ₀), fun x hx ↦ ?_⟩
    rw [hball ((Metric.mem_closedBall.1 hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))]
    exact hquad x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)

/-- If `f` is prox-regular at `xBar` for `vBar`, then `vBar` is a proximal subgradient of `f` at
`xBar`. -/
theorem mem_proximalSubdiff_of_isProxRegularAtFor {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAtFor f xBar vBar) : vBar ∈ proximalSubdiff f xBar := by
  rcases isProxRegularAtFor_iff.1 h with ⟨hlsc, hvBar, ε, hε, r, hr, hquad⟩
  refine mem_proximalSubdiff_iff.2 ⟨hlsc.ne_bot, hlsc.ne_top, r, hr, ε, hε, fun x hx ↦ ?_⟩
  have hxBar_le : f xBar ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  exact hquad xBar (Metric.mem_closedBall_self hε.le) x hx hxBar_le vBar
    ⟨hvBar, Metric.mem_closedBall_self hε.le⟩

/-- Every global (convex) subgradient in `TauCeti.subdifferential (innerₗ H) f xBar` is a proximal
subgradient with quadratic constant `r = 0`. -/
theorem convex_subdiff_subset_proximalSubdiff (f : H → EReal) (xBar : H) :
    TauCeti.subdifferential (innerₗ H) f xBar ⊆ proximalSubdiff f xBar := by
  intro v hv
  rcases (TauCeti.mem_subdifferential_iff (innerₗ H)).1 hv with ⟨hbot, htop, hsub⟩
  refine mem_proximalSubdiff_iff.2 ⟨hbot, htop, 0, le_rfl, 1, zero_lt_one, fun x _ ↦ ?_⟩
  have h1 := hsub x
  rw [← EReal.coe_toReal htop hbot, innerₗ_apply_apply, real_inner_comm] at h1
  simpa [← EReal.coe_add] using h1

end ProximalSubdiff

/-! ### 2. Subdifferential Continuity and Hypomonotonicity -/

section SubdiffContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function `f : H → EReal` is *subdifferentially continuous at `xBar` for
`vBar`* if `f xBar` is finite and whenever `x k → xBar` and `v k → vBar` with
`v k ∈ innerLimitingSubdiff f (x k)`, one has `f (x k) → f xBar`. -/
def IsSubdifferentiallyContinuousAtFor (f : H → EReal) (xBar vBar : H) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
  ∀ (x : ℕ → H) (v : ℕ → H),
    (∀ k, v k ∈ innerLimitingSubdiff f (x k)) →
    Filter.Tendsto x Filter.atTop (𝓝 xBar) →
    Filter.Tendsto v Filter.atTop (𝓝 vBar) →
    Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xBar))

/-- Definitional unfolding of `VariationalAnalysis.IsSubdifferentiallyContinuousAtFor`. -/
theorem isSubdifferentiallyContinuousAtFor_def (f : H → EReal) (xBar vBar : H) :
    IsSubdifferentiallyContinuousAtFor f xBar vBar =
      (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ (x : ℕ → H) (v : ℕ → H),
          (∀ k, v k ∈ innerLimitingSubdiff f (x k)) →
          Filter.Tendsto x Filter.atTop (𝓝 xBar) →
          Filter.Tendsto v Filter.atTop (𝓝 vBar) →
          Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xBar))) := by rfl

/-- Logical characterization of `VariationalAnalysis.IsSubdifferentiallyContinuousAtFor`. -/
@[simp, grind =] theorem isSubdifferentiallyContinuousAtFor_iff {f : H → EReal} {xBar vBar : H} :
    IsSubdifferentiallyContinuousAtFor f xBar vBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ (x : ℕ → H) (v : ℕ → H),
          (∀ k, v k ∈ innerLimitingSubdiff f (x k)) →
          Filter.Tendsto x Filter.atTop (𝓝 xBar) →
          Filter.Tendsto v Filter.atTop (𝓝 vBar) →
          Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xBar)) := by rfl

/-- Any function finite and continuous at `xBar` is subdifferentially continuous at `xBar` for
every `vBar`. -/
theorem isSubdifferentiallyContinuousAtFor_of_continuousAt {f : H → EReal} {xBar vBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (hcont : ContinuousAt f xBar) :
    IsSubdifferentiallyContinuousAtFor f xBar vBar :=
  ⟨hbot, htop, fun _ _ _ hx _ ↦ hcont.tendsto.comp hx⟩

/-- Any function finite at `xBar` and continuous within its finite domain `{x | f x ≠ ⊥ ∧ f x ≠ ⊤}`
at `xBar` is subdifferentially continuous at `xBar` for every `vBar`. -/
theorem isSubdifferentiallyContinuousAtFor_of_continuousWithinAt_dom {f : H → EReal}
    {xBar vBar : H} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hcont : ContinuousWithinAt f {x | f x ≠ ⊥ ∧ f x ≠ ⊤} xBar) :
    IsSubdifferentiallyContinuousAtFor f xBar vBar := by
  refine ⟨hbot, htop, fun x _ hmem hx _ ↦ hcont.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall fun k ↦
      ⟨ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 (hmem k)),
        ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 (hmem k))⟩))⟩

/-- If `f` is finite at `xBar` and `(f ·).toReal` is Lipschitz on the intersection of its finite
domain with a ball around `xBar`, then `f` is subdifferentially continuous at `xBar` for every
`vBar`. -/
theorem isSubdifferentiallyContinuousAtFor_of_lipschitzOn_dom {f : H → EReal} {xBar vBar : H}
    {K : ℝ≥0} {δ : ℝ} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (hδ : 0 < δ)
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal)
      ({x | f x ≠ ⊥ ∧ f x ≠ ⊤} ∩ Metric.ball xBar δ)) :
    IsSubdifferentiallyContinuousAtFor f xBar vBar := by
  refine ⟨hbot, htop, fun x _ hmem hx _ ↦ ?_⟩
  have hfin : ∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤ := fun k ↦
    ⟨ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 (hmem k)),
      ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 (hmem k))⟩
  have htoReal : Tendsto (fun k ↦ (f (x k)).toReal) atTop (𝓝 (f xBar).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (g := fun k ↦ (K : ℝ) * dist (x k) xBar)
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
    · filter_upwards [hx.eventually (Metric.ball_mem_nhds xBar hδ)] with k hk
      exact hlip.dist_le_mul (x k) ⟨hfin k, hk⟩ xBar ⟨⟨hbot, htop⟩, Metric.mem_ball_self hδ⟩
    · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).const_mul (K : ℝ)
  have hcoe := (continuous_coe_real_ereal.tendsto _).comp htoReal
  rw [EReal.coe_toReal htop hbot] at hcoe
  exact hcoe.congr fun k ↦ EReal.coe_toReal (hfin k).2 (hfin k).1

/-- Under subdifferential continuity, the function-value localization constraint
`f x ≤ (f xBar).toReal + ε` can be removed from prox-regularity at the cost of shrinking `ε`. -/
theorem IsProxRegularAtFor.without_value_bound {f : H → EReal} {xBar vBar : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar) :
    ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
        ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
          (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ f x' := by
  rcases isProxRegularAtFor_iff.1 hprox with ⟨hlsc, _, ε₀, hε₀, r, hr, hquad⟩
  have hshrink : ∃ ε > (0 : ℝ), ε ≤ ε₀ ∧
      ∀ x ∈ Metric.closedBall xBar ε, ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
        f x ≤ (((f xBar).toReal + ε₀ : ℝ) : EReal) := by
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ p : H × H,
        p.1 ∈ Metric.closedBall xBar (min ε₀ (1 / ((k : ℝ) + 1))) ∧
        p.2 ∈ innerLimitingSubdiff f p.1 ∩ Metric.closedBall vBar (min ε₀ (1 / ((k : ℝ) + 1))) ∧
        (((f xBar).toReal + ε₀ : ℝ) : EReal) < f p.1 := fun k ↦ by
      obtain ⟨x, hx, v, hv, hgt⟩ := hno (min ε₀ (1 / ((k : ℝ) + 1)))
        (lt_min hε₀ (inv_nat_pos k)) (min_le_left _ _)
      exact ⟨(x, v), hx, hv, hgt⟩
    choose p hp using hex
    have hx_tend : Tendsto (fun k ↦ (p k).1) atTop (𝓝 xBar) :=
      tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_closedBall.1 (hp k).1).trans (min_le_right _ _)) tendsto_inv_nat
    have hv_tend : Tendsto (fun k ↦ (p k).2) atTop (𝓝 vBar) :=
      tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_closedBall.1 (hp k).2.1.2).trans (min_le_right _ _)) tendsto_inv_nat
    have hf_tend := hcont.2.2 (fun k ↦ (p k).1) (fun k ↦ (p k).2)
      (fun k ↦ (hp k).2.1.1) hx_tend hv_tend
    have hlt_xBar : f xBar < (((f xBar).toReal + ε₀ : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨k, hk⟩ := (hf_tend.eventually (Iio_mem_nhds hlt_xBar)).exists
    exact hk.not_gt (hp k).2.2
  obtain ⟨ε, hε, hε_le, hval⟩ := hshrink
  exact ⟨ε, hε, r, hr, fun x hx x' hx' v hv ↦
    hquad x (Metric.closedBall_subset_closedBall hε_le hx)
      x' (Metric.closedBall_subset_closedBall hε_le hx')
      (hval x hx v hv) v ⟨hv.1, Metric.closedBall_subset_closedBall hε_le hv.2⟩⟩

/-- **Local hypomonotonicity of the limiting subdifferential** (Rockafellar–Wets Theorem 13.36):
if `f` is prox-regular and subdifferentially continuous at `xBar` for `vBar`, then the localized
limiting subdifferential graph near `(xBar, vBar)` is hypomonotone. -/
theorem hypomonotone_of_isProxRegularAtFor {f : H → EReal} {xBar vBar : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x₁ ∈ Metric.closedBall xBar ε, ∀ x₂ ∈ Metric.closedBall xBar ε,
        ∀ v₁ ∈ innerLimitingSubdiff f x₁ ∩ Metric.closedBall vBar ε,
        ∀ v₂ ∈ innerLimitingSubdiff f x₂ ∩ Metric.closedBall vBar ε,
          -(r * ‖x₂ - x₁‖ ^ 2) ≤ ⟪v₂ - v₁, x₂ - x₁⟫_ℝ := by
  obtain ⟨ε, hε, r₀, hr₀, hquad⟩ := hprox.without_value_bound hcont
  refine ⟨r₀ + 1, by linarith, ε, hε, fun x₁ hx₁ x₂ hx₂ v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have h1 := hquad x₁ hx₁ x₂ hx₂ v₁ hv₁
  have h2 := hquad x₂ hx₂ x₁ hx₁ v₂ hv₂
  have hf₁_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv₁.1)
  have hf₁_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv₁.1)
  have hf₂_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv₂.1)
  have hf₂_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv₂.1)
  rw [← EReal.coe_toReal hf₂_top hf₂_bot, EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal hf₁_top hf₁_bot, EReal.coe_le_coe_iff] at h2
  rw [norm_sub_rev x₁ x₂, show ⟪v₂, x₁ - x₂⟫_ℝ = -⟪v₂, x₂ - x₁⟫_ℝ by
    rw [← neg_sub x₂ x₁, inner_neg_right]] at h2
  have hdiff : ⟪v₂ - v₁, x₂ - x₁⟫_ℝ = ⟪v₂, x₂ - x₁⟫_ℝ - ⟪v₁, x₂ - x₁⟫_ℝ := inner_sub_left _ _ _
  have hsq_nonneg : 0 ≤ ‖x₂ - x₁‖ ^ 2 := sq_nonneg _
  linarith

end SubdiffContinuity

/-! ### 3. Second Subderivatives, Twice Epi-Differentiability, and Critical Cones -/

section SecondSubderiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The second-order difference quotient of `f : H → EReal` at `xBar` for `v`, with step `t`
and direction `w`. -/
noncomputable def secondDiffQuotient (f : H → EReal) (xBar v : H) (t : ℝ) (w : H) : EReal :=
  (((2 / t ^ 2 : ℝ) : EReal) * (f (xBar + t • w) + (-(f xBar).toReal - t * ⟪v, w⟫_ℝ : ℝ)))

/-- Definitional unfolding of `VariationalAnalysis.secondDiffQuotient`. -/
theorem secondDiffQuotient_def (f : H → EReal) (xBar v : H) (t : ℝ) (w : H) :
    secondDiffQuotient f xBar v t w =
      (((2 / t ^ 2 : ℝ) : EReal) *
        (f (xBar + t • w) + (-(f xBar).toReal - t * ⟪v, w⟫_ℝ : ℝ))) := by rfl

/-- Evaluation formula for `VariationalAnalysis.secondDiffQuotient`. -/
@[simp] theorem secondDiffQuotient_apply (f : H → EReal) (xBar v : H) (t : ℝ) (w : H) :
    secondDiffQuotient f xBar v t w =
      (((2 / t ^ 2 : ℝ) : EReal) *
        (f (xBar + t • w) + (-(f xBar).toReal - t * ⟪v, w⟫_ℝ : ℝ))) := by rfl

/-- When `f xBar` is finite, `secondSubderiv f xBar v w` equals the lower limit of
`secondDiffQuotient f xBar v t u` as `(t, u) → (0⁺, w)`. -/
theorem secondSubderiv_eq_liminf_secondDiffQuotient {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (v w : H) :
    secondSubderiv f xBar v w =
      Filter.liminf (fun p : ℝ × H ↦ secondDiffQuotient f xBar v p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) := by
  rw [secondSubderiv_apply hbot htop]
  refine Filter.liminf_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [secondDiffQuotient_apply]
  congr 1
  have hfx : f xBar = (((f xBar).toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  nth_rw 1 [hfx]
  cases f (xBar + p.1 • p.2) with
  | bot => simp
  | top => simp only [EReal.top_sub_coe, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring

/-- Twice epi-differentiability of `f : H → EReal` at `xBar` for `v`: `f xBar` is finite and
every direction `w` and positive step sequence `t_k → 0` admit an approximating direction sequence
`wSeq_k → w` along which the second difference quotients converge to `secondSubderiv f xBar v w`. -/
def IsTwiceEpiDiffAtFor (f : H → EReal) (xBar v : H) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
  ∀ (w : H) (t : ℕ → ℝ),
    (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (𝓝 0) →
    ∃ wSeq : ℕ → H, Filter.Tendsto wSeq Filter.atTop (𝓝 w) ∧
      Filter.Tendsto (fun k ↦ secondDiffQuotient f xBar v (t k) (wSeq k))
        Filter.atTop (𝓝 (secondSubderiv f xBar v w))

/-- Definitional unfolding of `VariationalAnalysis.IsTwiceEpiDiffAtFor`. -/
theorem isTwiceEpiDiffAtFor_def (f : H → EReal) (xBar v : H) :
    IsTwiceEpiDiffAtFor f xBar v =
      (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ (w : H) (t : ℕ → ℝ),
          (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (𝓝 0) →
          ∃ wSeq : ℕ → H, Filter.Tendsto wSeq Filter.atTop (𝓝 w) ∧
            Filter.Tendsto (fun k ↦ secondDiffQuotient f xBar v (t k) (wSeq k))
              Filter.atTop (𝓝 (secondSubderiv f xBar v w))) := by rfl

/-- Logical characterization of `VariationalAnalysis.IsTwiceEpiDiffAtFor`. -/
@[simp, grind =] theorem isTwiceEpiDiffAtFor_iff {f : H → EReal} {xBar v : H} :
    IsTwiceEpiDiffAtFor f xBar v ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ (w : H) (t : ℕ → ℝ),
          (∀ k, 0 < t k) → Filter.Tendsto t Filter.atTop (𝓝 0) →
          ∃ wSeq : ℕ → H, Filter.Tendsto wSeq Filter.atTop (𝓝 w) ∧
            Filter.Tendsto (fun k ↦ secondDiffQuotient f xBar v (t k) (wSeq k))
              Filter.atTop (𝓝 (secondSubderiv f xBar v w)) := by rfl

/-- The critical cone `K_f(xBar, vBar) = {w | df(xBar)(w) = ⟪vBar, w⟫_ℝ}` of `f` at `xBar` for
`vBar`. -/
def criticalCone (f : H → EReal) (xBar vBar : H) : Set H :=
  {w | subderiv f xBar w = (⟪vBar, w⟫_ℝ : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.criticalCone`. -/
theorem criticalCone_def (f : H → EReal) (xBar vBar : H) :
    criticalCone f xBar vBar = {w | subderiv f xBar w = (⟪vBar, w⟫_ℝ : EReal)} := by rfl

/-- Membership characterization of `VariationalAnalysis.criticalCone`. -/
@[simp, grind =] theorem mem_criticalCone_iff {f : H → EReal} {xBar vBar w : H} :
    w ∈ criticalCone f xBar vBar ↔ subderiv f xBar w = (⟪vBar, w⟫_ℝ : EReal) := by rfl

/-- Local congruence of `secondSubderiv`: if `f₁ =ᶠ[𝓝 xBar] f₂`, then
`secondSubderiv f₁ xBar v w = secondSubderiv f₂ xBar v w`. -/
theorem secondSubderiv_congr_nhds {f₁ f₂ : H → EReal} {xBar : H} (h : f₁ =ᶠ[𝓝 xBar] f₂)
    (v w : H) : secondSubderiv f₁ xBar v w = secondSubderiv f₂ xBar v w := by
  by_cases hbot : f₁ xBar = ⊥
  · rw [secondSubderiv_of_eq_bot hbot, secondSubderiv_of_eq_bot (h.eq_of_nhds ▸ hbot)]
  by_cases htop : f₁ xBar = ⊤
  · rw [secondSubderiv_of_eq_top htop, secondSubderiv_of_eq_top (h.eq_of_nhds ▸ htop)]
  have hbot₂ : f₂ xBar ≠ ⊥ := fun hb ↦ hbot (h.eq_of_nhds.trans hb)
  have htop₂ : f₂ xBar ≠ ⊤ := fun ht ↦ htop (h.eq_of_nhds.trans ht)
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop,
    secondSubderiv_eq_liminf_secondDiffQuotient hbot₂ htop₂]
  refine Filter.liminf_congr
    (((tendsto_add_smul_nhdsGT_prod xBar w).eventually h).mono fun p hp ↦ ?_)
  simp only [secondDiffQuotient_apply, hp, h.eq_of_nhds]

/-- Sequential lower bound for `secondSubderiv`: along any positive `t k → 0` and `wSeq k → w`,
`secondSubderiv f xBar v w ≤ liminf_k secondDiffQuotient f xBar v (t k) (wSeq k)` when `f xBar`
is finite. -/
theorem secondSubderiv_le_liminf_seq {f : H → EReal} {xBar v w : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    {t : ℕ → ℝ} {wSeq : ℕ → H} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0)) (hw : Tendsto wSeq atTop (𝓝 w)) :
    secondSubderiv f xBar v w ≤
      Filter.liminf (fun k ↦ secondDiffQuotient f xBar v (t k) (wSeq k)) atTop := by
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop]
  exact ereal_liminf_le_liminf_comp
    ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
      (Eventually.of_forall ht_pos)).prodMk hw)
    (fun p : ℝ × H ↦ secondDiffQuotient f xBar v p.1 p.2)

/-- At a finite point `xBar`, `secondSubderiv f xBar v 0 ≤ 0`. -/
theorem secondSubderiv_zero_le_zero {f : H → EReal} {xBar v : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    secondSubderiv f xBar v 0 ≤ 0 := by
  have hle := secondSubderiv_le_liminf_seq (f := f) (xBar := xBar) (v := v) (w := 0)
    hbot htop inv_nat_pos tendsto_inv_nat tendsto_const_nhds
  let y : ℝ := (f xBar).toReal
  have hfx : f xBar = (y : EReal) := (EReal.coe_toReal htop hbot).symm
  have hzero : (fun k : ℕ ↦ secondDiffQuotient f xBar v (1 / ((k : ℝ) + 1)) 0) = fun _ ↦ 0 := by
    ext k
    simp only [secondDiffQuotient_apply, smul_zero, add_zero, inner_zero_right, mul_zero, sub_zero]
    rw [hfx, EReal.toReal_coe, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, mul_zero]
  rwa [hzero, liminf_const] at hle

private lemma secondSubderiv_posHomTwo_le {f : H → EReal} {xBar v w : H} {c : ℝ} (hc : 0 < c) :
    ((c ^ 2 : ℝ) : EReal) * secondSubderiv f xBar v w ≤ secondSubderiv f xBar v (c • w) := by
  by_cases hbot : f xBar = ⊥
  · simp [secondSubderiv_of_eq_bot hbot]
  by_cases htop : f xBar = ⊤
  · simp [secondSubderiv_of_eq_top htop]
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop,
    secondSubderiv_eq_liminf_secondDiffQuotient hbot htop,
    ← ereal_liminf_const_mul (sq_pos_of_pos hc)]
  have hΦ₁ : Tendsto (fun p : ℝ × H ↦ c * p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (c • w)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝 (c * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at h1; exact h1.comp tendsto_fst
    · filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p hp
      exact mul_pos hc hp.1
  have hΦ₂ : Tendsto (fun p : ℝ × H ↦ c⁻¹ • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (c • w)) (𝓝 w) := by
    have h1 : Tendsto (fun u : H ↦ c⁻¹ • u) (𝓝 (c • w)) (𝓝 (c⁻¹ • (c • w))) :=
      (continuous_const.smul continuous_id).tendsto (c • w)
    rw [inv_smul_smul₀ hc.ne'] at h1; exact h1.comp tendsto_snd
  have hcomp := ereal_liminf_le_liminf_comp (hΦ₁.prodMk hΦ₂)
    (fun p : ℝ × H ↦ ((c ^ 2 : ℝ) : EReal) * secondDiffQuotient f xBar v p.1 p.2)
  refine hcomp.trans (le_of_eq (Filter.liminf_congr ?_))
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p hp
  have ht : (0 : ℝ) < p.1 := hp.1
  simp only [secondDiffQuotient_apply, smul_smul, inner_smul_right, ← mul_assoc]
  rw [← EReal.coe_mul,
    show c ^ 2 * (2 / (c * p.1) ^ 2) = 2 / p.1 ^ 2 by field_simp [hc.ne', ht.ne'],
    show c * p.1 * c⁻¹ = p.1 by field_simp [hc.ne']]

/-- Positive homogeneity of degree two: for every `c > 0`,
`secondSubderiv f xBar v (c • w) = c ^ 2 * secondSubderiv f xBar v w`. -/
theorem secondSubderiv_posHomTwo {f : H → EReal} {xBar v w : H} {c : ℝ} (hc : 0 < c) :
    secondSubderiv f xBar v (c • w) = ((c ^ 2 : ℝ) : EReal) * secondSubderiv f xBar v w := by
  refine le_antisymm ?_ (secondSubderiv_posHomTwo_le hc)
  have h1 := secondSubderiv_posHomTwo_le (f := f) (xBar := xBar) (v := v) (w := c • w)
    (inv_pos.2 hc)
  rw [inv_smul_smul₀ hc.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 (sq_nonneg c))
  rw [← mul_assoc, ← EReal.coe_mul,
    show c ^ 2 * (c⁻¹) ^ 2 = 1 by field_simp [hc.ne'], EReal.coe_one, one_mul] at h2
  exact h2

/-- The second subderivative `w ↦ secondSubderiv f xBar v w` is lower semicontinuous on `H`. -/
theorem lowerSemicontinuous_secondSubderiv (f : H → EReal) (xBar v : H) :
    LowerSemicontinuous (secondSubderiv f xBar v) := by
  by_cases hbot : f xBar = ⊥
  · have hconst : secondSubderiv f xBar v = fun _ ↦ ⊤ := funext (secondSubderiv_of_eq_bot hbot v)
    rw [hconst]; exact lowerSemicontinuous_const
  by_cases htop : f xBar = ⊤
  · have hconst : secondSubderiv f xBar v = fun _ ↦ ⊤ := funext (secondSubderiv_of_eq_top htop v)
    rw [hconst]; exact lowerSemicontinuous_const
  intro w y hy
  obtain ⟨r, hyr, hr_lt⟩ := EReal.exists_between_coe_real hy
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop] at hr_lt
  have hev := eventually_lt_of_lt_liminf hr_lt
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  filter_upwards [interior_mem_nhds.2 hQ] with w' hw'
  refine hyr.trans_le ?_
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [prod_mem_prod hP (mem_interior_iff_mem_nhds.1 hw')] with p ⟨hpP, hpQ⟩
  exact (hPQ hpP hpQ).le

/-- General quadratic lower bound for `secondSubderiv`: if
`(f xBar).toReal + ⟪v, x - xBar⟫_ℝ + (c / 2) * ‖x - xBar‖ ^ 2 ≤ f x` on `closedBall xBar γ`,
then `c * ‖w‖ ^ 2 ≤ secondSubderiv f xBar v w`. -/
theorem quadratic_lower_le_secondSubderiv {f : H → EReal} {xBar v : H} {c γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ x ∈ Metric.closedBall xBar γ,
      (((f xBar).toReal + ⟪v, x - xBar⟫_ℝ + (c / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x)
    (w : H) :
    ((c * ‖w‖ ^ 2 : ℝ) : EReal) ≤ secondSubderiv f xBar v w := by
  by_cases hbot : f xBar = ⊥
  · rw [secondSubderiv_of_eq_bot hbot]; exact le_top
  by_cases htop : f xBar = ⊤
  · rw [secondSubderiv_of_eq_top htop]; exact le_top
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hbot htop]
  have hlim : Filter.liminf (fun p : ℝ × H ↦ ((c * ‖p.2‖ ^ 2 : ℝ) : EReal))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) = ((c * ‖w‖ ^ 2 : ℝ) : EReal) :=
    ereal_liminf_coe_of_tendsto
      (((continuous_const.mul (continuous_norm.pow 2)).tendsto w).comp tendsto_snd)
  rw [← hlim]
  refine ereal_liminf_mono ?_
  have hball := (tendsto_add_smul_nhdsGT_prod xBar w).eventually
    (Metric.closedBall_mem_nhds xBar hγ)
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem, hball]
    with p ⟨ht, _⟩ hxB
  have ht_pos : 0 < p.1 := ht
  have hq := hbound (xBar + p.1 • p.2) hxB
  simp only [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    mul_pow] at hq
  have hadd := add_le_add_left hq ((-(f xBar).toReal - p.1 * ⟪v, p.2⟫_ℝ : ℝ) : EReal)
  rw [← EReal.coe_add, show ((f xBar).toReal + p.1 * ⟪v, p.2⟫_ℝ +
    (c / 2) * (p.1 ^ 2 * ‖p.2‖ ^ 2)) + (-(f xBar).toReal - p.1 * ⟪v, p.2⟫_ℝ) =
    (c / 2) * (p.1 ^ 2 * ‖p.2‖ ^ 2) by ring] at hadd
  have hmul := mul_le_mul_of_nonneg_left hadd
    (EReal.coe_nonneg.2 (div_nonneg zero_le_two (sq_nonneg p.1)))
  rw [← EReal.coe_mul, show (2 / p.1 ^ 2) * ((c / 2) * (p.1 ^ 2 * ‖p.2‖ ^ 2)) =
    c * ‖p.2‖ ^ 2 by field_simp [ht_pos.ne']] at hmul
  exact hmul

/-- If `v ∈ proximalSubdiff f xBar`, then `secondSubderiv f xBar v` admits a quadratic lower bound
`-(r * ‖w‖ ^ 2) ≤ secondSubderiv f xBar v w` for some `r ≥ 0`. -/
theorem neg_mul_norm_sq_le_secondSubderiv_of_mem_proximalSubdiff {f : H → EReal} {xBar v : H}
    (hv : v ∈ proximalSubdiff f xBar) :
    ∃ r ≥ (0 : ℝ), ∀ w : H, (-(r * ‖w‖ ^ 2 : ℝ) : EReal) ≤ secondSubderiv f xBar v w := by
  rcases mem_proximalSubdiff_iff.1 hv with ⟨_, _, r, hr, δ, hδ, hquad⟩
  refine ⟨r, hr, fun w ↦ ?_⟩
  have hle := quadratic_lower_le_secondSubderiv (f := f) (xBar := xBar) (v := v) (c := -r) hδ
    (fun x hx ↦ by
      have := hquad x hx
      rwa [show (f xBar).toReal + ⟪v, x - xBar⟫_ℝ + (-r / 2) * ‖x - xBar‖ ^ 2 =
        (f xBar).toReal + ⟪v, x - xBar⟫_ℝ - (r / 2) * ‖x - xBar‖ ^ 2 by ring]) w
  simpa [neg_mul] using hle

/-- If `v ∈ proximalSubdiff f xBar`, then `secondSubderiv f xBar v w ≠ ⊥` for every `w : H`. -/
theorem secondSubderiv_ne_bot_of_mem_proximalSubdiff {f : H → EReal} {xBar v : H}
    (hv : v ∈ proximalSubdiff f xBar) (w : H) :
    secondSubderiv f xBar v w ≠ ⊥ := by
  obtain ⟨r, _, hbound⟩ := neg_mul_norm_sq_le_secondSubderiv_of_mem_proximalSubdiff hv
  exact ereal_ne_bot_of_coe_le (hbound w)

/-- For every Fréchet subgradient `v ∈ innerFrechetSubdiff f xBar` and direction `w : H`,
`⟪v, w⟫_ℝ ≤ subderiv f xBar w`. -/
theorem inner_le_subderiv_of_mem_innerFrechetSubdiff {f : H → EReal} {xBar v : H}
    (hv : v ∈ innerFrechetSubdiff f xBar) (w : H) :
    (⟪v, w⟫_ℝ : EReal) ≤ subderiv f xBar w := by
  rcases mem_innerFrechetSubdiff_iff_exists_pos.1 hv with ⟨_, _, hfrech⟩
  have hε : ∀ ε > (0 : ℝ), ((⟪v, w⟫_ℝ - ε * ‖w‖ : ℝ) : EReal) ≤ subderiv f xBar w := fun ε hε ↦ by
    obtain ⟨δ, hδ, hbound⟩ := hfrech ε hε
    rw [subderiv_def]
    have hlim : Filter.liminf (fun p : ℝ × H ↦ ((⟪v, p.2⟫_ℝ - ε * ‖p.2‖ : ℝ) : EReal))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) = ((⟪v, w⟫_ℝ - ε * ‖w‖ : ℝ) : EReal) :=
      ereal_liminf_coe_of_tendsto
        ((((continuous_const.inner continuous_id).sub
          (continuous_const.mul continuous_norm)).tendsto w).comp tendsto_snd)
    rw [← hlim]
    refine ereal_liminf_mono ?_
    have hball := (tendsto_add_smul_nhdsGT_prod xBar w).eventually
      (Metric.ball_mem_nhds xBar hδ)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem, hball]
      with p ⟨ht, _⟩ hxB
    have ht_pos : 0 < p.1 := ht
    have hq := hbound (xBar + p.1 • p.2) (by simpa [dist_eq_norm] using Metric.mem_ball.1 hxB)
    simp only [add_sub_cancel_left, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hq
    have hadd := add_le_add_left hq ((-(f xBar).toReal : ℝ) : EReal)
    rw [← EReal.coe_add, show ((f xBar).toReal + p.1 * ⟪v, p.2⟫_ℝ - ε * (p.1 * ‖p.2‖)) +
      -(f xBar).toReal = p.1 * (⟪v, p.2⟫_ℝ - ε * ‖p.2‖) by ring] at hadd
    have hmul := mul_le_mul_of_nonneg_left hadd (EReal.coe_nonneg.2 (inv_pos.2 ht_pos).le)
    rw [← EReal.coe_mul, show p.1⁻¹ * (p.1 * (⟪v, p.2⟫_ℝ - ε * ‖p.2‖)) =
      ⟪v, p.2⟫_ℝ - ε * ‖p.2‖ by field_simp [ht_pos.ne']] at hmul
    exact hmul
  cases hS : subderiv f xBar w with
  | bot =>
    have h1 := hε 1 zero_lt_one; rw [hS] at h1
    exact False.elim ((EReal.bot_lt_coe _).not_ge h1)
  | top => exact le_top
  | coe a =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h1 := hε (δ / (‖w‖ + 1)) (div_pos hδ (by positivity))
    rw [hS, EReal.coe_le_coe_iff] at h1
    have hmul : δ / (‖w‖ + 1) * ‖w‖ ≤ δ :=
      (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le (by positivity))).trans_eq
        (div_mul_cancel₀ δ (by positivity))
    linarith

/-- If `vBar ∈ proximalSubdiff f xBar` and `w ∉ criticalCone f xBar vBar`, then
`secondSubderiv f xBar vBar w = ⊤`. -/
theorem secondSubderiv_eq_top_of_notMem_criticalCone {f : H → EReal} {xBar vBar w : H}
    (hv : vBar ∈ proximalSubdiff f xBar) (hw : w ∉ criticalCone f xBar vBar) :
    secondSubderiv f xBar vBar w = ⊤ := by
  have hle := inner_le_subderiv_of_mem_innerFrechetSubdiff
    (proximalSubdiff_subset_innerFrechetSubdiff f xBar hv) w
  have hlt : (⟪vBar, w⟫_ℝ : EReal) < subderiv f xBar w :=
    lt_of_le_of_ne hle (Ne.symm (by simpa [mem_criticalCone_iff] using hw))
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  let η : ℝ := r - ⟪vBar, w⟫_ℝ
  have hη : 0 < η := by have := EReal.coe_lt_coe_iff.1 hr_gt; simp only [η]; linarith
  rw [subderiv_def] at hr_lt
  have hev_sub := eventually_lt_of_lt_liminf hr_lt
  have hev_in : ∀ᶠ p : ℝ × H in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ⟪vBar, p.2⟫_ℝ < ⟪vBar, w⟫_ℝ + η / 2 :=
    (((continuous_const.inner continuous_id).tendsto w).comp tendsto_snd).eventually
      (Iio_mem_nhds (by simp only [id_eq]; linarith))
  have htop_lim : Filter.liminf (fun p : ℝ × H ↦ ((η / p.1 : ℝ) : EReal))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) = ⊤ :=
    ((ereal_tendsto_div_nhdsGT_zero hη).comp tendsto_fst).liminf_eq
  refine top_le_iff.1 ?_
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩
  rw [← htop_lim, secondSubderiv_eq_liminf_secondDiffQuotient hbot htop]
  refine ereal_liminf_mono ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem,
    hev_sub, hev_in] with p ⟨ht, _⟩ hsub hin
  have ht_pos : 0 < p.1 := ht
  have hmul1 := mul_le_mul_of_nonneg_left hsub.le (EReal.coe_nonneg.2 ht_pos.le)
  rw [← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht_pos.ne',
    EReal.coe_one, one_mul] at hmul1
  have hadd := add_le_add_left hmul1 ((-(p.1 * ⟪vBar, p.2⟫_ℝ) : ℝ) : EReal)
  rw [← EReal.coe_add, add_assoc, ← EReal.coe_add, show -(f xBar).toReal +
    -(p.1 * ⟪vBar, p.2⟫_ℝ) = -(f xBar).toReal - p.1 * ⟪vBar, p.2⟫_ℝ by ring] at hadd
  have hstep : ((p.1 * (η / 2) : ℝ) : EReal) ≤
      f (xBar + p.1 • p.2) + (-(f xBar).toReal - p.1 * ⟪vBar, p.2⟫_ℝ : ℝ) := by
    refine (EReal.coe_le_coe_iff.2 ?_).trans hadd
    have : η / 2 ≤ r - ⟪vBar, p.2⟫_ℝ := by simp only [η]; linarith
    nlinarith
  have hmul2 := mul_le_mul_of_nonneg_left hstep
    (EReal.coe_nonneg.2 (div_nonneg zero_le_two (sq_nonneg p.1)))
  rw [← EReal.coe_mul, show (2 / p.1 ^ 2) * (p.1 * (η / 2)) = η / p.1 by
    field_simp [ht_pos.ne']] at hmul2
  simpa [secondDiffQuotient_apply] using hmul2

/-- Zero always belongs to the critical cone for any proximal subgradient `vBar`. -/
theorem zero_mem_criticalCone_of_mem_proximalSubdiff {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ proximalSubdiff f xBar) : (0 : H) ∈ criticalCone f xBar vBar := by
  rw [mem_criticalCone_iff, inner_zero_right, EReal.coe_zero]
  have hge : (0 : EReal) ≤ subderiv f xBar 0 := by
    simpa [inner_zero_right] using inner_le_subderiv_of_mem_innerFrechetSubdiff
      (proximalSubdiff_subset_innerFrechetSubdiff f xBar hv) 0
  rcases mem_proximalSubdiff_iff.1 hv with ⟨hbot, htop, _⟩
  let y : ℝ := (f xBar).toReal
  have hfx : f xBar = (y : EReal) := (EReal.coe_toReal htop hbot).symm
  have hle : subderiv f xBar 0 ≤ 0 := by
    rw [subderiv_def]
    have ht_gt : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_nat
        (Eventually.of_forall inv_nat_pos)
    have hcomp := ereal_liminf_le_liminf_comp (ht_gt.prodMk (tendsto_const_nhds (x := (0 : H))))
      (fun p : ℝ × H ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (xBar + p.1 • p.2) + (-(f xBar).toReal : ℝ)))
    have hzero : (fun k : ℕ ↦ ((((1 : ℝ) / ((k : ℝ) + 1))⁻¹ : ℝ) : EReal) *
        (f (xBar + ((1 : ℝ) / ((k : ℝ) + 1)) • (0 : H)) + (-(f xBar).toReal : ℝ))) =
        fun _ ↦ 0 := by
      ext k; simp only [smul_zero, add_zero]
      rw [hfx, EReal.toReal_coe, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, mul_zero]
    rwa [hzero, liminf_const] at hcomp
  exact le_antisymm hle hge

/-- Quadratic growth implies a quadratic lower bound on `secondSubderiv f xBar 0`. -/
theorem secondSubderiv_ge_of_quadraticGrowth {f : H → EReal} {xBar : H} {κ γ : ℝ} (hγ : 0 < γ)
    (hgrow : ∀ x ∈ Metric.closedBall xBar γ,
      (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x)
    (w : H) :
    ((κ * ‖w‖ ^ 2 : ℝ) : EReal) ≤ secondSubderiv f xBar 0 w :=
  quadratic_lower_le_secondSubderiv (f := f) (xBar := xBar) (v := 0) (c := κ) hγ
    (fun x hx ↦ by simpa [inner_zero_left] using hgrow x hx) w

/-- At a finite local minimum `xBar` of `f`, `0 ≤ secondSubderiv f xBar 0 w` for every `w : H`. -/
theorem secondSubderiv_nonneg_of_isLocalMin {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (hmin : IsLocalMin f xBar) (w : H) :
    (0 : EReal) ≤ secondSubderiv f xBar 0 w := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  have hle := secondSubderiv_ge_of_quadraticGrowth (f := f) (xBar := xBar) (κ := 0) (γ := δ / 2)
    (half_pos hδ) (fun x hx ↦ by
      have hfx : f xBar ≤ f x := hball ((Metric.mem_closedBall.1 hx).trans_lt (half_lt_self hδ))
      simpa [EReal.coe_toReal htop hbot] using hfx) w
  simpa using hle

end SecondSubderiv

/-! ### 4. Euler's Identity, Graphical Derivative Inclusion, and Quadratic Growth -/

section SecondOrderTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma frechet_apply_eq_two_mul_of_posHomTwo {h : H → EReal}
    (hhom : ∀ {c : ℝ} {u : H}, 0 < c → h u ≠ ⊤ → h (c • u) = ((c ^ 2 : ℝ) : EReal) * h u)
    {w : H} {η : H →L[ℝ] ℝ} (hη : η ∈ frechetSubdiff h w) :
    η w = 2 * (h w).toReal := by
  rcases mem_frechetSubdiff_iff_exists_pos.1 hη with ⟨hbot, htop, hfrech⟩
  let hwR : ℝ := (h w).toReal
  have hhw : h w = (hwR : EReal) := (EReal.coe_toReal htop hbot).symm
  by_cases hw : w = 0
  · subst hw
    have h2 := hhom (show (0 : ℝ) < 2 by norm_num) htop
    rw [smul_zero, hhw, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at h2
    simp only [map_zero]; change 0 = 2 * hwR; linarith
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    let M : ℝ := |hwR| + 1
    have hM : 0 < M := by positivity
    have hle : η w ≤ 2 * hwR := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hbound⟩ := hfrech (ε / (2 * ‖w‖)) (div_pos hε (by positivity))
      let t : ℝ := min (min (1 / 2) (δ / (2 * ‖w‖))) (ε / (2 * M))
      have ht_pos : 0 < t :=
        lt_min (lt_min (by norm_num) (div_pos hδ (by positivity))) (div_pos hε (by positivity))
      have hsub : ‖(1 + t) • w - w‖ < δ := by
        rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
          hwnorm.le).trans_lt (by
            rw [show δ / (2 * ‖w‖) * ‖w‖ = δ / 2 by field_simp [hwnorm.ne']]
            exact half_lt_self hδ)
      have hq := hbound ((1 + t) • w) hsub
      rw [hhom (by linarith : 0 < 1 + t) htop, hhw, EReal.toReal_coe, ← EReal.coe_mul,
        EReal.coe_le_coe_iff, add_smul, one_smul, add_sub_cancel_left, map_smul, smul_eq_mul,
        norm_smul, Real.norm_of_nonneg ht_pos.le] at hq
      have hdiv : η w - (ε / (2 * ‖w‖)) * ‖w‖ ≤ (2 + t) * hwR :=
        le_of_mul_le_mul_left (by nlinarith) ht_pos
      have hε1 : (ε / (2 * ‖w‖)) * ‖w‖ = ε / 2 := by field_simp [hwnorm.ne']
      have hε2 : t * hwR ≤ ε / 2 :=
        calc t * hwR ≤ t * M := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp [M]))
              ht_pos.le
          _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
          _ = ε / 2 := by field_simp [hM.ne']
      linarith
    have hge : 2 * hwR ≤ η w := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hbound⟩ := hfrech (ε / (2 * ‖w‖)) (div_pos hε (by positivity))
      let s : ℝ := min (min (1 / 2) (δ / (2 * ‖w‖))) (ε / (2 * M))
      have hs_pos : 0 < s :=
        lt_min (lt_min (by norm_num) (div_pos hδ (by positivity))) (div_pos hε (by positivity))
      have hs_half : s ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hsub : ‖(1 - s) • w - w‖ < δ := by
        rw [sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hs_pos.le]
        exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
          hwnorm.le).trans_lt (by
            rw [show δ / (2 * ‖w‖) * ‖w‖ = δ / 2 by field_simp [hwnorm.ne']]
            exact half_lt_self hδ)
      have hq := hbound ((1 - s) • w) hsub
      rw [hhom (by linarith : 0 < 1 - s) htop, hhw, EReal.toReal_coe, ← EReal.coe_mul,
        EReal.coe_le_coe_iff, sub_smul, one_smul, sub_sub_cancel_left, map_neg, map_smul,
        smul_eq_mul, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le] at hq
      have hdiv : -η w - (ε / (2 * ‖w‖)) * ‖w‖ ≤ (-2 + s) * hwR :=
        le_of_mul_le_mul_left (by nlinarith) hs_pos
      have hε1 : (ε / (2 * ‖w‖)) * ‖w‖ = ε / 2 := by field_simp [hwnorm.ne']
      have hε2 : s * hwR ≤ ε / 2 :=
        calc s * hwR ≤ s * M := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp [M]))
              hs_pos.le
          _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
          _ = ε / 2 := by field_simp [hM.ne']
      linarith
    exact le_antisymm hle hge

/-- **Euler's identity for Fréchet subgradients of positively homogeneous degree-two functions**:
if `h : H → EReal` satisfies `h (c • u) = c ^ 2 * h u` for `c > 0` whenever `h u ≠ ⊤`, and
`z ∈ innerFrechetSubdiff h w`, then `⟪z, w⟫_ℝ = 2 * (h w).toReal`. -/
theorem inner_eq_two_mul_of_posHomTwo_frechet {h : H → EReal}
    (hhom : ∀ {c : ℝ} {u : H}, 0 < c → h u ≠ ⊤ → h (c • u) = ((c ^ 2 : ℝ) : EReal) * h u)
    {w z : H} (hz : z ∈ innerFrechetSubdiff h w) :
    ⟪z, w⟫_ℝ = 2 * (h w).toReal :=
  frechet_apply_eq_two_mul_of_posHomTwo hhom (mem_innerFrechetSubdiff_iff.1 hz)

/-- **Euler's identity for limiting subgradients of positively homogeneous degree-two functions**
(Chieu–Hien–Nghia–Tuan Lemma 3.6): if `h : H → EReal` satisfies `h (c • u) = c ^ 2 * h u` for
`c > 0` whenever `h u ≠ ⊤`, and `z ∈ innerLimitingSubdiff h w`, then
`⟪z, w⟫_ℝ = 2 * (h w).toReal`. -/
theorem inner_eq_two_mul_of_posHomTwo {h : H → EReal}
    (hhom : ∀ {c : ℝ} {u : H}, 0 < c → h u ≠ ⊤ → h (c • u) = ((c ^ 2 : ℝ) : EReal) * h u)
    {w z : H} (hz : z ∈ innerLimitingSubdiff h w) :
    ⟪z, w⟫_ℝ = 2 * (h w).toReal := by
  rcases mem_limitingSubdiff_iff.1 (mem_innerLimitingSubdiff_iff.1 hz) with
    ⟨_, _, u, η, hmem, hu, hval, hη⟩
  have hlhs : Tendsto (fun k ↦ η k (u k)) atTop (𝓝 ⟪z, w⟫_ℝ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [zero_mul, mul_zero, add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.1 hη).mul hu.norm).add
          ((tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul ‖innerSL ℝ z‖))
    calc ‖η k (u k) - ⟪z, w⟫_ℝ‖
        = ‖(η k - innerSL ℝ z) (u k) + innerSL ℝ z (u k - w)‖ := by
          simp [innerSL_apply_apply, map_sub]
      _ ≤ ‖(η k - innerSL ℝ z) (u k)‖ + ‖innerSL ℝ z (u k - w)‖ := norm_add_le _ _
      _ ≤ ‖η k - innerSL ℝ z‖ * ‖u k‖ + ‖innerSL ℝ z‖ * ‖u k - w‖ :=
          add_le_add ((η k - innerSL ℝ z).le_opNorm _) ((innerSL ℝ z).le_opNorm _)
  have hrhs : Tendsto (fun k ↦ 2 * (h (u k)).toReal) atTop (𝓝 (2 * (h w).toReal)) :=
    hval.const_mul 2
  exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦
    (frechet_apply_eq_two_mul_of_posHomTwo hhom (hmem k)).symm)

/-- Under prox-regularity at `xBar` for `vBar`, the half second subderivative never takes the
value `⊥`. -/
theorem half_secondSubderiv_ne_bot_of_isProxRegularAtFor {f : H → EReal} {xBar vBar : H}
    (hprox : IsProxRegularAtFor f xBar vBar) (w : H) :
    ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar w ≠ ⊥ := by
  obtain ⟨r, _, hbound⟩ := neg_mul_norm_sq_le_secondSubderiv_of_mem_proximalSubdiff
    (mem_proximalSubdiff_of_isProxRegularAtFor hprox)
  have h1 := mul_le_mul_of_nonneg_left (hbound w)
    (EReal.coe_nonneg.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [← EReal.coe_neg, ← EReal.coe_mul] at h1
  exact ereal_ne_bot_of_coe_le h1

/-- If `f` is prox-regular and subdifferentially continuous at `xBar` for `vBar`, then
`((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar w ≠ ⊤` whenever
`graphicalDeriv (innerLimitingSubdiff f) xBar vBar w` is nonempty. -/
theorem half_secondSubderiv_ne_top_of_mem_graphicalDeriv {f : H → EReal} {xBar vBar w z : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar)
    (hz : z ∈ graphicalDeriv (innerLimitingSubdiff f) xBar vBar w) :
    ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar w ≠ ⊤ := by
  obtain ⟨ε, hε, r, _, hquad⟩ := hprox.without_value_bound hcont
  obtain ⟨t, p, ht_pos, ht_zero, hp_lim, hp_mem⟩ :=
    mem_posTangentConeAt_iff_exists_seq_pos.1 (mem_graphicalDeriv_iff.1 hz)
  let wSeq : ℕ → H := fun k ↦ (p k).1
  let zSeq : ℕ → H := fun k ↦ (p k).2
  have hw_lim : Tendsto wSeq atTop (𝓝 w) := (continuous_fst.tendsto (w, z)).comp hp_lim
  have hz_lim : Tendsto zSeq atTop (𝓝 z) := (continuous_snd.tendsto (w, z)).comp hp_lim
  have hx_lim : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht_zero.smul hw_lim)
  have hv_lim : Tendsto (fun k ↦ vBar + t k • zSeq k) atTop (𝓝 vBar) := by
    simpa using tendsto_const_nhds.add (ht_zero.smul hz_lim)
  have hf_xBar_bot := hprox.isLocallyLowerSemicontinuousAt.ne_bot
  have hf_xBar_top := hprox.isLocallyLowerSemicontinuousAt.ne_top
  have hle_seq : secondSubderiv f xBar vBar w ≤ ((2 * ⟪z, w⟫_ℝ + r * ‖w‖ ^ 2 : ℝ) : EReal) := by
    refine (secondSubderiv_le_liminf_seq hf_xBar_bot hf_xBar_top ht_pos ht_zero hw_lim).trans ?_
    rw [← ereal_liminf_coe_of_tendsto
      (((hz_lim.inner hw_lim).const_mul 2).add ((hw_lim.norm.pow 2).const_mul r))]
    refine ereal_liminf_mono ?_
    filter_upwards [hx_lim.eventually (Metric.closedBall_mem_nhds xBar hε),
      hv_lim.eventually (Metric.closedBall_mem_nhds vBar hε)] with k hxk hvk
    have hmem_k : vBar + t k • zSeq k ∈ innerLimitingSubdiff f (xBar + t k • wSeq k) := hp_mem k
    have hq := hquad (xBar + t k • wSeq k) hxk xBar (Metric.mem_closedBall_self hε.le)
      (vBar + t k • zSeq k) ⟨hmem_k, hvk⟩
    have hf_xk_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hmem_k)
    have hf_xk_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hmem_k)
    let yk : ℝ := (f (xBar + t k • wSeq k)).toReal
    have hyk : f (xBar + t k • wSeq k) = (yk : EReal) := (EReal.coe_toReal hf_xk_top hf_xk_bot).symm
    rw [← EReal.coe_toReal hf_xBar_top hf_xBar_bot, EReal.coe_le_coe_iff] at hq
    rw [show xBar - (xBar + t k • wSeq k) = -(t k • wSeq k) by abel, inner_neg_right,
      inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (ht_pos k).le, mul_pow] at hq
    simp only [RCLike.conj_to_real] at hq
    rw [secondDiffQuotient_apply, hyk, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have htk : 0 < t k := ht_pos k
    have hdiff_le : yk + (-(f xBar).toReal - t k * ⟪vBar, wSeq k⟫_ℝ) ≤
        (t k) ^ 2 * ⟪zSeq k, wSeq k⟫_ℝ + (r / 2) * ((t k) ^ 2 * ‖wSeq k‖ ^ 2) := by
      change (f (xBar + t k • wSeq k)).toReal + _ ≤ _; nlinarith
    exact (mul_le_mul_of_nonneg_left hdiff_le
      (div_nonneg zero_le_two (sq_nonneg (t k)))).trans_eq (by field_simp [htk.ne'])
  have h1 := mul_le_mul_of_nonneg_left hle_seq
    (EReal.coe_nonneg.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [← EReal.coe_mul] at h1
  intro htop; rw [htop] at h1; exact (EReal.coe_lt_top _).not_ge h1

/-- **Subgradient graphical derivative inclusion into the proximal subdifferential**
(Rockafellar–Wets Theorem 13.40 inclusion): if `f` is prox-regular, subdifferentially continuous,
and twice epi-differentiable at `xBar` for `vBar`, then for every direction `w`,
`graphicalDeriv (innerLimitingSubdiff f) xBar vBar w ⊆ proximalSubdiff h w`, where
`h u = (1 / 2) * secondSubderiv f xBar vBar u`. -/
theorem graphicalDeriv_innerLimitingSubdiff_subset_proximalSubdiff_half_secondSubderiv
    {f : H → EReal} {xBar vBar : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar)
    (hepi : IsTwiceEpiDiffAtFor f xBar vBar) (w : H) :
    graphicalDeriv (innerLimitingSubdiff f) xBar vBar w ⊆
      proximalSubdiff (fun u ↦ ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u) w := by
  intro z hz
  let h : H → EReal := fun u ↦ ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u
  have hh_bot : h w ≠ ⊥ := half_secondSubderiv_ne_bot_of_isProxRegularAtFor hprox w
  have hh_top : h w ≠ ⊤ := half_secondSubderiv_ne_top_of_mem_graphicalDeriv hprox hcont hz
  obtain ⟨ε, hε, r, hr, hquad⟩ := hprox.without_value_bound hcont
  obtain ⟨t, p, ht_pos, ht_zero, hp_lim, hp_mem⟩ :=
    mem_posTangentConeAt_iff_exists_seq_pos.1 (mem_graphicalDeriv_iff.1 hz)
  let wSeq : ℕ → H := fun k ↦ (p k).1
  let zSeq : ℕ → H := fun k ↦ (p k).2
  have hw_lim : Tendsto wSeq atTop (𝓝 w) := (continuous_fst.tendsto (w, z)).comp hp_lim
  have hz_lim : Tendsto zSeq atTop (𝓝 z) := (continuous_snd.tendsto (w, z)).comp hp_lim
  have hx_lim : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht_zero.smul hw_lim)
  have hv_lim : Tendsto (fun k ↦ vBar + t k • zSeq k) atTop (𝓝 vBar) := by
    simpa using tendsto_const_nhds.add (ht_zero.smul hz_lim)
  refine mem_proximalSubdiff_iff.2 ⟨hh_bot, hh_top, r, hr, 1, zero_lt_one, fun w' _ ↦ ?_⟩
  obtain ⟨w'Seq, hw'_lim, hq'_lim⟩ := hepi.2.2 w' t ht_pos ht_zero
  have hx'_lim : Tendsto (fun k ↦ xBar + t k • w'Seq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht_zero.smul hw'_lim)
  have hrhs_lim : Tendsto
      (fun k ↦ ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (w'Seq k))
      atTop (𝓝 (h w')) := by
    let e := ereal_orderIsoMulPos (1 / 2) (by norm_num)
    exact ((e.toHomeomorph.continuous.tendsto _).comp hq'_lim).congr (fun _ ↦ rfl)
  have hlhs_v : Tendsto
      (fun k ↦ ⟪zSeq k, w'Seq k - wSeq k⟫_ℝ - (r / 2) * ‖w'Seq k - wSeq k‖ ^ 2)
      atTop (𝓝 (⟪z, w' - w⟫_ℝ - (r / 2) * ‖w' - w‖ ^ 2)) :=
    (hz_lim.inner (hw'_lim.sub hw_lim)).sub (((hw'_lim.sub hw_lim).norm.pow 2).const_mul (r / 2))
  have hhw_le : h w ≤
      Filter.liminf (fun k ↦ ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (wSeq k))
        atTop := by
    rw [ereal_liminf_const_mul (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (secondSubderiv_le_liminf_seq hepi.1 hepi.2.1 ht_pos ht_zero hw_lim)
      (EReal.coe_nonneg.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hcomb : h w + ((⟪z, w' - w⟫_ℝ - (r / 2) * ‖w' - w‖ ^ 2 : ℝ) : EReal) ≤ h w' := by
    calc h w + ((⟪z, w' - w⟫_ℝ - (r / 2) * ‖w' - w‖ ^ 2 : ℝ) : EReal)
        ≤ Filter.liminf
            (fun k ↦ ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (wSeq k))
            atTop + ((⟪z, w' - w⟫_ℝ - (r / 2) * ‖w' - w‖ ^ 2 : ℝ) : EReal) :=
          add_le_add_left hhw_le _
      _ ≤ Filter.liminf (fun k ↦
            ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (wSeq k) +
              ((⟪zSeq k, w'Seq k - wSeq k⟫_ℝ - (r / 2) * ‖w'Seq k - wSeq k‖ ^ 2 : ℝ) : EReal))
            atTop :=
          ereal_liminf_add_tendsto_coe_le hlhs_v
      _ ≤ Filter.liminf
            (fun k ↦ ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (w'Seq k))
            atTop := by
          refine ereal_liminf_mono ?_
          filter_upwards [hx_lim.eventually (Metric.closedBall_mem_nhds xBar hε),
            hx'_lim.eventually (Metric.closedBall_mem_nhds xBar hε),
            hv_lim.eventually (Metric.closedBall_mem_nhds vBar hε)] with k hxk hx'k hvk
          have hmem_k : vBar + t k • zSeq k ∈ innerLimitingSubdiff f (xBar + t k • wSeq k) :=
            hp_mem k
          have hf_xk_bot := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hmem_k)
          have hf_xk_top := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hmem_k)
          let yk : ℝ := (f (xBar + t k • wSeq k)).toReal
          have hyk : f (xBar + t k • wSeq k) = (yk : EReal) :=
            (EReal.coe_toReal hf_xk_top hf_xk_bot).symm
          have hq := hquad (xBar + t k • wSeq k) hxk (xBar + t k • w'Seq k) hx'k
            (vBar + t k • zSeq k) ⟨hmem_k, hvk⟩
          have htk : 0 < t k := ht_pos k
          rw [show (xBar + t k • w'Seq k) - (xBar + t k • wSeq k) = t k • (w'Seq k - wSeq k) by
            rw [add_sub_add_left_eq_sub, ← smul_sub], inner_add_left, inner_smul_right,
            inner_smul_right, inner_smul_left, inner_sub_right, norm_smul,
            Real.norm_of_nonneg htk.le, mul_pow] at hq
          simp only [RCLike.conj_to_real] at hq
          have hadd := add_le_add_left hq ((-(f xBar).toReal - t k * ⟪vBar, w'Seq k⟫_ℝ : ℝ) : EReal)
          rw [← EReal.coe_add] at hadd
          have hmul := mul_le_mul_of_nonneg_left hadd
            (EReal.coe_nonneg.2 (div_nonneg zero_le_one (sq_nonneg (t k))))
          have hmul_rhs : ((1 / (t k) ^ 2 : ℝ) : EReal) *
              (f (xBar + t k • w'Seq k) + (-(f xBar).toReal - t k * ⟪vBar, w'Seq k⟫_ℝ : ℝ)) =
              ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (w'Seq k) := by
            rw [secondDiffQuotient_apply, ← mul_assoc, ← EReal.coe_mul]
            congr 2; field_simp [htk.ne']
          rw [hmul_rhs, ← EReal.coe_mul] at hmul
          have hmul_lhs : ((1 / 2 : ℝ) : EReal) * secondDiffQuotient f xBar vBar (t k) (wSeq k) +
              ((⟪zSeq k, w'Seq k - wSeq k⟫_ℝ - (r / 2) * ‖w'Seq k - wSeq k‖ ^ 2 : ℝ) : EReal) =
              (((1 / (t k) ^ 2) *
                (((yk + (t k * (⟪vBar, w'Seq k⟫_ℝ - ⟪vBar, wSeq k⟫_ℝ) +
                      t k * (t k * ⟪zSeq k, w'Seq k - wSeq k⟫_ℝ)) -
                    (r / 2) * ((t k) ^ 2 * ‖w'Seq k - wSeq k‖ ^ 2)) +
                  (-(f xBar).toReal - t k * ⟪vBar, w'Seq k⟫_ℝ))) : ℝ) : EReal) := by
            rw [secondDiffQuotient_apply, hyk, ← EReal.coe_add, ← EReal.coe_mul,
              ← EReal.coe_mul, ← EReal.coe_add]
            congr 1; field_simp [htk.ne']; ring
          rwa [hmul_lhs]
      _ = h w' := hrhs_lim.liminf_eq
  rw [← EReal.coe_toReal hh_top hh_bot, ← EReal.coe_add, ← add_sub_assoc] at hcomb
  exact hcomb

/-- **Subgradient graphical derivative inclusion into the limiting subdifferential**
(Rockafellar–Wets Theorem 13.40 inclusion). -/
theorem graphicalDeriv_innerLimitingSubdiff_subset_innerLimitingSubdiff_half_secondSubderiv
    {f : H → EReal} {xBar vBar : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar)
    (hepi : IsTwiceEpiDiffAtFor f xBar vBar) (w : H) :
    graphicalDeriv (innerLimitingSubdiff f) xBar vBar w ⊆
      innerLimitingSubdiff (fun u ↦ ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u) w :=
  (graphicalDeriv_innerLimitingSubdiff_subset_proximalSubdiff_half_secondSubderiv
    hprox hcont hepi w).trans (proximalSubdiff_subset_innerLimitingSubdiff _ w)

/-- Pairing identity along the graphical derivative of `innerLimitingSubdiff`: under
prox-regularity, subdifferential continuity, and twice epi-differentiability at `xBar` for `vBar`,
every `z ∈ graphicalDeriv (innerLimitingSubdiff f) xBar vBar w` satisfies
`⟪z, w⟫_ℝ = (secondSubderiv f xBar vBar w).toReal`. -/
theorem inner_eq_secondSubderiv_toReal_of_mem_graphicalDeriv
    {f : H → EReal} {xBar vBar w z : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar)
    (hepi : IsTwiceEpiDiffAtFor f xBar vBar)
    (hz : z ∈ graphicalDeriv (innerLimitingSubdiff f) xBar vBar w) :
    ⟪z, w⟫_ℝ = (secondSubderiv f xBar vBar w).toReal := by
  have hz_lim := graphicalDeriv_innerLimitingSubdiff_subset_innerLimitingSubdiff_half_secondSubderiv
    hprox hcont hepi w hz
  have hhom : ∀ {c : ℝ} {u : H}, 0 < c →
      ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u ≠ ⊤ →
      ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar (c • u) =
        ((c ^ 2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u) :=
    fun hc _ ↦ by rw [secondSubderiv_posHomTwo hc, ← mul_assoc, mul_comm ((1 / 2 : ℝ) : EReal),
      mul_assoc]
  have heuler := inner_eq_two_mul_of_posHomTwo
    (h := fun u ↦ ((1 / 2 : ℝ) : EReal) * secondSubderiv f xBar vBar u) hhom hz_lim
  rw [EReal.toReal_mul, EReal.toReal_coe] at heuler
  rw [heuler]; ring

/-- Extended-real pairing identity along the graphical derivative of `innerLimitingSubdiff`:
`(⟪z, w⟫_ℝ : EReal) = secondSubderiv f xBar vBar w`. -/
theorem coe_inner_eq_secondSubderiv_of_mem_graphicalDeriv
    {f : H → EReal} {xBar vBar w z : H}
    (hprox : IsProxRegularAtFor f xBar vBar)
    (hcont : IsSubdifferentiallyContinuousAtFor f xBar vBar)
    (hepi : IsTwiceEpiDiffAtFor f xBar vBar)
    (hz : z ∈ graphicalDeriv (innerLimitingSubdiff f) xBar vBar w) :
    (⟪z, w⟫_ℝ : EReal) = secondSubderiv f xBar vBar w := by
  have hbot : secondSubderiv f xBar vBar w ≠ ⊥ :=
    secondSubderiv_ne_bot_of_mem_proximalSubdiff (mem_proximalSubdiff_of_isProxRegularAtFor hprox) w
  have htop : secondSubderiv f xBar vBar w ≠ ⊤ := fun h ↦
    half_secondSubderiv_ne_top_of_mem_graphicalDeriv hprox hcont hz
      (by rw [h, EReal.mul_top_of_pos (EReal.coe_pos.2 (by norm_num))])
  rw [inner_eq_secondSubderiv_toReal_of_mem_graphicalDeriv hprox hcont hepi hz,
    EReal.coe_toReal htop hbot]

/-- **Second-order characterization of quadratic growth** (Rockafellar–Wets Theorem 13.24):
in a finite-dimensional real inner product space, a function `f : H → EReal` finite at `xBar`
has quadratic growth at `xBar` if and only if `0 < secondSubderiv f xBar 0 w` for all `w ≠ 0`. -/
theorem quadraticGrowth_iff_secondSubderiv_pos [FiniteDimensional ℝ H]
    {f : H → EReal} {xBar : H} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    (∃ κ > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar γ,
      (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x) ↔
      (∀ w ≠ 0, (0 : EReal) < secondSubderiv f xBar 0 w) := by
  constructor
  · rintro ⟨κ, hκ, γ, hγ, hgrow⟩ w hw
    exact (EReal.coe_pos.2 (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.2 hw)))).trans_le
      (secondSubderiv_ge_of_quadraticGrowth hγ hgrow w)
  · intro hpos
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ x ∈ Metric.closedBall xBar (1 / ((k : ℝ) + 1)),
        f x < (((f xBar).toReal + ((1 / ((k : ℝ) + 1)) / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) :=
      fun k ↦ hno (1 / ((k : ℝ) + 1)) (inv_nat_pos k) (1 / ((k : ℝ) + 1)) (inv_nat_pos k)
    choose x hxB hxlt using hex
    have hx_ne : ∀ k, x k ≠ xBar := fun k heq ↦ by
      have hlt := hxlt k
      rw [heq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
        EReal.coe_toReal htop hbot] at hlt
      exact lt_irrefl _ hlt
    let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
    let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (x k - xBar)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hx_ne k))
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (ht_pos k).le)
        (fun k ↦ by simpa [t, dist_eq_norm] using Metric.mem_closedBall.1 (hxB k)) tendsto_inv_nat
    have hw_sphere : ∀ k, wSeq k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 (ht_pos k)).le, inv_mul_cancel₀ (ht_pos k).ne']
    obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sphere
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_self] at hw_mem; norm_num at hw_mem
    have hle_zero : secondSubderiv f xBar 0 w ≤ 0 := by
      refine (secondSubderiv_le_liminf_seq hbot htop (fun k ↦ ht_pos (φ k))
        (ht_zero.comp hφ_mono.tendsto_atTop) hφ_lim).trans ?_
      rw [← EReal.coe_zero, ← ereal_liminf_coe_of_tendsto
        (tendsto_inv_nat.comp hφ_mono.tendsto_atTop)]
      refine ereal_liminf_mono (Eventually.of_forall fun k ↦ ?_)
      have hre : xBar + t (φ k) • wSeq (φ k) = x (φ k) := by
        simp only [wSeq, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
      have hadd := add_le_add_left (hxlt (φ k)).le ((-(f xBar).toReal : ℝ) : EReal)
      rw [← EReal.coe_add, show ((f xBar).toReal + ((1 / ((φ k : ℝ) + 1)) / 2) *
        ‖x (φ k) - xBar‖ ^ 2) + -(f xBar).toReal =
        ((1 / ((φ k : ℝ) + 1)) / 2) * (t (φ k)) ^ 2 by simp only [t]; ring] at hadd
      have hmul := mul_le_mul_of_nonneg_left hadd
        (EReal.coe_nonneg.2 (div_nonneg zero_le_two (sq_nonneg (t (φ k)))))
      rw [← EReal.coe_mul, show (2 / (t (φ k)) ^ 2) *
        (((1 / ((φ k : ℝ) + 1)) / 2) * (t (φ k)) ^ 2) =
        1 / ((φ k : ℝ) + 1) by field_simp [(ht_pos (φ k)).ne']] at hmul
      simpa [secondDiffQuotient_apply, hre, inner_zero_left] using hmul
    exact (hpos w hw_ne).not_ge hle_zero

end SecondOrderTheorems

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact evaluation of the second subderivative of `x ↦ (1 / 2) * ‖x‖ ^ 2` at `0` for `0`. -/
theorem secondSubderiv_half_norm_sq_zero (w : H) :
    secondSubderiv (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 0 0 w =
      ((‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [secondSubderiv_eq_liminf_secondDiffQuotient
    (f := fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  have hcongr : (fun p : ℝ × H ↦ secondDiffQuotient
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 0 0 p.1 p.2) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 w]
      (fun p : ℝ × H ↦ ((‖p.2‖ ^ 2 : ℝ) : EReal)) := by
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
    have ht_pos : 0 < p.1 := ht
    simp only [secondDiffQuotient_apply, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, EReal.toReal_zero, neg_zero, inner_zero_left, sub_zero, EReal.coe_zero, add_zero,
      norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, ← EReal.coe_mul]
    congr 1; field_simp [ht_pos.ne']
  rw [Filter.liminf_congr hcongr]
  exact ereal_liminf_coe_of_tendsto (((continuous_norm.pow 2).tendsto w).comp tendsto_snd)

/-- The quadratic function `x ↦ (1 / 2) * ‖x‖ ^ 2` is twice epi-differentiable at `0` for `0`. -/
theorem isTwiceEpiDiffAtFor_half_norm_sq_zero :
    IsTwiceEpiDiffAtFor (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 0 0 := by
  refine isTwiceEpiDiffAtFor_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun w t ht_pos _ ↦ ⟨fun _ ↦ w, tendsto_const_nhds, ?_⟩⟩
  rw [secondSubderiv_half_norm_sq_zero]
  refine tendsto_const_nhds.congr fun k ↦ ?_
  have htk : 0 < t k := ht_pos k
  simp only [secondDiffQuotient_apply, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, EReal.toReal_zero, neg_zero, inner_zero_left, sub_zero, EReal.coe_zero, add_zero,
    norm_smul, Real.norm_of_nonneg htk.le, mul_pow, ← EReal.coe_mul]
  congr 2; field_simp [htk.ne']

/-- Negative witness (sharpness): the concave kink `x ↦ -|x|` on `ℝ` has empty proximal
subdifferential at `0`. -/
theorem proximalSubdiff_neg_abs_zero_eq_empty :
    proximalSubdiff (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) 0 = ∅ := by
  ext v; simp only [mem_empty_iff_false, iff_false]
  intro hv
  rcases mem_proximalSubdiff_iff.1 hv with ⟨_, _, r, hr, δ, hδ, hquad⟩
  let t : ℝ := min δ (1 / (r + 1))
  have ht_pos : 0 < t := lt_min hδ (by positivity)
  have ht_le_δ : t ≤ δ := min_le_left _ _
  have h1 := hquad t (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht_pos.le]; exact ht_le_δ)
  have h2 := hquad (-t) (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_of_nonneg ht_pos.le]
    exact ht_le_δ)
  simp only [abs_zero, neg_zero, EReal.toReal_coe, sub_zero, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, abs_of_pos ht_pos, abs_neg, EReal.coe_le_coe_iff] at h1 h2
  have hrt : 2 ≤ r * t := le_of_mul_le_mul_left (by nlinarith) ht_pos
  have hrt_lt : r * t < 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hr).trans_lt
      (by rw [mul_one_div]; exact (div_lt_one (by linarith)).2 (by linarith))
  linarith

end Witnesses

end VariationalAnalysis
