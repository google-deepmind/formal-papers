/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Polyhedral Convex Functions, Proximal Maps, and Generalized Strips

Hilbert-space calculus of proper lower semicontinuous convex functionals (`TauCeti.InGamma0`),
polyhedral max-affine convex functions (`TauCeti.IsPolyhedral`), irredundant representations,
nondifferentiability loci (`TauCeti.nondiffLocus`), and generalized strips
(`TauCeti.generalizedStrip`), including proximal-sum union closure, open thickening, topological
boundary contraction, and finite-dimensional Lebesgue volume bounds.

## Main declarations

- `TauCeti.InGamma0`, `TauCeti.inGamma0_coe_of_convexOn`,
  `TauCeti.inGamma0_coe_of_convexOn_finiteDimensional`,
  `TauCeti.eq_proximalMap_one_iff_sub_mem_subdifferential`, `TauCeti.proximalMap_one_add_const`,
  `TauCeti.inGamma0_shift_tilt`, `TauCeti.proximalMap_one_shift_tilt`,
  `TauCeti.subdifferential_monotone_inner`, `TauCeti.mem_subdifferential_of_tendsto`,
  `TauCeti.norm_sub_proximalMap_one_le_of_lipschitzWith`.
- `TauCeti.IsPolyhedral`, `TauCeti.isPolyhedral_maxAffineFun`,
  `TauCeti.IsPolyhedral.exists_irredundant_repr`.
- `TauCeti.nondiffLocus`, `TauCeti.generalizedStrip`,
  `TauCeti.IsPolyhedral.differentiableAt_iff_subdifferential_subsingleton`,
  `TauCeti.IsPolyhedral.eventually_eq_affine_of_differentiableAt`,
  `TauCeti.IsPolyhedral.isClosed_nondiffLocus`,
  `TauCeti.IsPolyhedral.nondiffLocus_subset_biUnion_hyperplanes`,
  `TauCeti.IsPolyhedral.isClosed_generalizedStrip`,
  `TauCeti.IsPolyhedral.exists_union_generalizedStrip_subset`,
  `TauCeti.exists_biUnion_generalizedStrip_subset`,
  `TauCeti.IsPolyhedral.exists_generalizedStrip_subset_interior`,
  `TauCeti.IsPolyhedral.frontier_image_proximalMap_subset_nondiffLocus`,
  `TauCeti.volume_image_proximalMap_one_le`, `TauCeti.IsPolyhedral.volume_nondiffLocus_eq_zero`,
  `TauCeti.IsPolyhedral.volume_diff_generalizedStrip_le_volume_image_proximalMap`,
  `TauCeti.IsPolyhedral.volume_generalizedStrip_inter_ball_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Gradient

namespace TauCeti

/-! ### The class `InGamma0` and unit-step proximal calculus -/

section Gamma0Basic

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- An extended-real functional `φ : E → EReal` belongs to `Γ₀(E)` (`InGamma0 φ`) when it is
proper, has convex real epigraph, and is lower semicontinuous. -/
def InGamma0 (φ : E → EReal) : Prop :=
  IsProper φ ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ

/-- Definitional unfolding of `InGamma0`. -/
theorem inGamma0_def (φ : E → EReal) :
    InGamma0 φ ↔ IsProper φ ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ := by rfl

@[simp, grind =]
theorem inGamma0_iff {φ : E → EReal} :
    InGamma0 φ ↔ IsProper φ ∧ Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ := by rfl

/-- Every functional in `InGamma0` is proper. -/
theorem InGamma0.isProper {φ : E → EReal} (hφ : InGamma0 φ) : IsProper φ := hφ.1

/-- Every functional in `InGamma0` has convex real epigraph. -/
theorem InGamma0.convex_epigraph {φ : E → EReal} (hφ : InGamma0 φ) :
    Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} := hφ.2.1

/-- Every functional in `InGamma0` is lower semicontinuous. -/
theorem InGamma0.lowerSemicontinuous {φ : E → EReal} (hφ : InGamma0 φ) : LowerSemicontinuous φ :=
  hφ.2.2

/-- Every globally convex, continuous real-valued function coerces into `InGamma0`. -/
theorem inGamma0_coe_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) :
    InGamma0 (fun x ↦ (f x : EReal)) := by
  classical
  exact ⟨isProper_coe f,
    by simpa only [mem_univ, ↓reduceIte] using convexOn_iff_convex_epigraph_ite.1 hf,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩

end Gamma0Basic

/-- On a finite-dimensional real normed space, every globally convex real-valued function coerces
into `InGamma0`. -/
theorem inGamma0_coe_of_convexOn_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    InGamma0 (fun x ↦ (f x : EReal)) :=
  inGamma0_coe_of_convexOn hf (continuousOn_univ.1 (hf.continuousOn isOpen_univ))

private lemma lowerSemicontinuous_add_coe {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (hlsc : LowerSemicontinuous φ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    LowerSemicontinuous (fun x ↦ φ x + (ψ x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y with
  | top =>
    rw [show (fun x ↦ φ x + (ψ x : EReal)) ⁻¹' Ioi (⊤ : EReal) = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ not_top_lt (mem_Ioi.1 (mem_preimage.1 h))]
    exact isOpen_empty
  | bot =>
    rw [show (fun x ↦ φ x + (ψ x : EReal)) ⁻¹' Ioi (⊥ : EReal) = univ from
      eq_univ_of_forall fun z ↦ mem_Ioi.2 (bot_lt_iff_ne_bot.2 fun h ↦
        (EReal.add_eq_bot_iff.1 h).elim (hbot z) (EReal.coe_ne_bot _))]
    exact isOpen_univ
  | coe r =>
    rw [isOpen_iff_eventually]; intro x hx; simp only [mem_preimage, mem_Ioi] at hx
    have hlt_φ : ((r - ψ x : ℝ) : EReal) < φ x := by
      rcases eq_or_ne (φ x) ⊤ with htop | htop
      · exact htop ▸ EReal.coe_lt_top _
      · rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx
        rw [← EReal.coe_toReal htop (hbot x), EReal.coe_lt_coe_iff]; linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := EReal.lt_iff_exists_real_btwn.1 hlt_φ
    have hrq : r - q < ψ x := by linarith [EReal.coe_lt_coe_iff.1 hq_lo]
    filter_upwards [(hlsc.isOpen_preimage (q : EReal)).mem_nhds hq_hi,
      hψ.continuousAt.eventually (lt_mem_nhds hrq)] with z hz₁ hz₂
    simp only [mem_preimage, mem_Ioi] at hz₁ ⊢
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.top_add_coe]; exact EReal.coe_lt_top r
    · rw [← EReal.coe_toReal hzt (hbot z), EReal.coe_lt_coe_iff] at hz₁
      rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

section Gamma0InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive `[Nontrivial]` witness for `InGamma0`: `y ↦ ‖y‖ ^ 2 / 2`. -/
theorem exists_nontrivial_inGamma0 [Nontrivial H] :
    ∃ (φ : H → EReal) (x : H), InGamma0 φ ∧ x ≠ 0 ∧ 0 < (φ x).toReal := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H); have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal), x,
    ⟨isProper_half_norm_sq, convex_epigraph_half_norm_sq, lowerSemicontinuous_half_norm_sq⟩,
    hx, by rw [EReal.toReal_coe]; positivity⟩

/-- Negative `[Nontrivial]` witness for `InGamma0`: `y ↦ -‖y‖ ^ 2` is proper and lower
semicontinuous yet does not belong to `InGamma0`. -/
theorem exists_nontrivial_not_inGamma0 [Nontrivial H] :
    ∃ φ : H → EReal, IsProper φ ∧ LowerSemicontinuous φ ∧ ¬ InGamma0 φ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
  refine ⟨fun y ↦ ((-‖y‖ ^ 2 : ℝ) : EReal), isProper_coe _,
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2).neg).lowerSemicontinuous, fun h ↦ ?_⟩
  have hp₁ : ((x, -‖x‖ ^ 2) : H × ℝ) ∈ {p : H × ℝ | ((-‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by simp
  have hp₂ : ((-x, -‖x‖ ^ 2) : H × ℝ) ∈ {p : H × ℝ | ((-‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by simp
  have hmid := h.convex_epigraph hp₁ hp₂ (show (0 : ℝ) ≤ 2⁻¹ by positivity)
    (show (0 : ℝ) ≤ 2⁻¹ by positivity) (by norm_num)
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_neg,
    add_neg_cancel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    EReal.coe_zero, smul_eq_mul] at hmid
  linarith [EReal.coe_le_coe_iff.1 (by simpa using hmid : (0 : EReal) ≤
    ((2⁻¹ * -‖x‖ ^ 2 + 2⁻¹ * -‖x‖ ^ 2 : ℝ) : EReal))]

/-- Monotonicity of the Hilbert subdifferential: `0 ≤ ⟪v - u, x - y⟫`. -/
theorem subdifferential_monotone_inner {φ : H → EReal} {x y v u : H}
    (hv : v ∈ subdifferential (innerₗ H) φ x) (hu : u ∈ subdifferential (innerₗ H) φ y) :
    0 ≤ ⟪v - u, x - y⟫ := by
  have h := apply_le_apply_of_mem_subdifferential (innerₗ H) hu hv
  simp only [innerₗ_apply_apply] at h; rw [real_inner_comm, inner_sub_right]; linarith

/-- Sequential closure of the Hilbert subdifferential graph for `φ` in `InGamma0`. -/
theorem mem_subdifferential_of_tendsto {φ : H → EReal} (hφ : InGamma0 φ) {xseq yseq : ℕ → H}
    {x y : H} (hx : Tendsto xseq atTop (𝓝 x)) (hy : Tendsto yseq atTop (𝓝 y))
    (hsub : ∀ n, yseq n ∈ subdifferential (innerₗ H) φ (xseq n)) :
    y ∈ subdifferential (innerₗ H) φ x := by
  have hbot : ∀ z, φ z ≠ ⊥ := hφ.isProper.ne_bot
  have hlim (z : H) (hz : φ z ≠ ⊤) (r : ℝ) (hr : (r : EReal) < φ x) :
      r + ⟪z - x, y⟫ ≤ (φ z).toReal := by
    have hev : ∀ᶠ n in atTop, (r : EReal) < φ (xseq n) :=
      hx.eventually ((hφ.lowerSemicontinuous.isOpen_preimage (r : EReal)).mem_nhds hr)
    refine le_of_tendsto (tendsto_const_nhds.add ((tendsto_const_nhds.sub hx).inner hy))
      (hev.mono fun n hn ↦ ?_)
    have hn' : r < (φ (xseq n)).toReal := EReal.coe_lt_coe_iff.1
      (hn.trans_eq (EReal.coe_toReal (ne_top_of_mem_subdifferential (innerₗ H) (hsub n))
        (hbot (xseq n))).symm)
    have hs := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hsub n) hz
    rw [innerₗ_apply_apply] at hs; linarith
  have hx_top : φ x ≠ ⊤ := fun htop ↦ by
    obtain ⟨z₀, hz₀⟩ := hφ.isProper.exists_ne_top
    linarith [hlim z₀ hz₀ ((φ z₀).toReal - ⟪z₀ - x, y⟫ + 1) (htop ▸ EReal.coe_lt_top _)]
  refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot hx_top).2 fun z hz ↦ ?_
  rw [innerₗ_apply_apply]; by_contra! hgt
  let ε := ((φ x).toReal + ⟪z - x, y⟫ - (φ z).toReal) / 2
  have hr : (((φ x).toReal - ε : ℝ) : EReal) < φ x :=
    (EReal.coe_lt_coe_iff.2 (by dsimp only [ε]; linarith)).trans_eq
      (EReal.coe_toReal hx_top (hbot x))
  have hc := hlim z hz ((φ x).toReal - ε) hr; dsimp only [ε] at hc; linarith

/-- Adding a finite constant `c : ℝ` preserves membership in `InGamma0`. -/
theorem inGamma0_add_const {φ : H → EReal} (hφ : InGamma0 φ) (c : ℝ) :
    InGamma0 (fun x ↦ φ x + (c : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hφ.isProper.exists_ne_top
  refine ⟨isProper_iff.2 ⟨fun x h ↦ (EReal.add_eq_bot_iff.1 h).elim (hφ.isProper.ne_bot x)
      (EReal.coe_ne_bot c), x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top c)⟩, ?_,
    lowerSemicontinuous_add_coe hφ.isProper.ne_bot hφ.lowerSemicontinuous continuous_const⟩
  simpa only [map_zero, zero_add] using
    (convex_epigraph_add_affine_iff (innerₗ H) (f := φ) 0 c).2 hφ.convex_epigraph

/-- Shifting by `v₀` and tilting by `v ↦ ⟪v, v₀⟫` preserves membership in `InGamma0`. -/
theorem inGamma0_shift_tilt {φ : H → EReal} (hφ : InGamma0 φ) (v₀ : H) :
    InGamma0 (fun v ↦ φ (v + v₀) + (⟪v, v₀⟫ : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hφ.isProper.exists_ne_top
  have hbot' : ∀ v, φ (v + v₀) ≠ ⊥ := fun v ↦ hφ.isProper.ne_bot (v + v₀)
  have hepi' : Convex ℝ {p : H × ℝ | φ (p.1 + v₀) ≤ p.2} := by
    convert hφ.convex_epigraph.translate_preimage_right (v₀, (0 : ℝ)) using 1
    ext ⟨v, t⟩; simp [add_comm v₀ v]
  refine ⟨isProper_iff.2 ⟨fun v h ↦ (EReal.add_eq_bot_iff.1 h).elim (hbot' v)
      (EReal.coe_ne_bot _), x₀ - v₀,
      by rw [sub_add_cancel]; exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩, ?_,
    lowerSemicontinuous_add_coe hbot' (hφ.lowerSemicontinuous.comp
      (continuous_id.add continuous_const)) (continuous_id.inner continuous_const)⟩
  simpa only [innerₗ_apply_apply, add_zero] using
    (convex_epigraph_add_affine_iff (innerₗ H) (f := fun v ↦ φ (v + v₀)) v₀ 0).2 hepi'

end Gamma0InnerProduct

section Gamma0Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unit-step proximal optimality characterization: `y = prox_φ(x) ↔ x - y ∈ ∂φ(y)`. -/
theorem eq_proximalMap_one_iff_sub_mem_subdifferential {φ : H → EReal} (hφ : InGamma0 φ)
    {x y : H} : y = proximalMap φ 1 x ↔ x - y ∈ subdifferential (innerₗ H) φ y := by
  rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hφ.isProper hφ.convex_epigraph
      hφ.lowerSemicontinuous zero_lt_one,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hφ.isProper hφ.convex_epigraph zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul]

/-- For `φ` in `InGamma0`, `x - proximalMap φ 1 x ∈ ∂φ(proximalMap φ 1 x)`. -/
theorem sub_proximalMap_one_mem_subdifferential {φ : H → EReal} (hφ : InGamma0 φ) (x : H) :
    x - proximalMap φ 1 x ∈ subdifferential (innerₗ H) φ (proximalMap φ 1 x) :=
  (eq_proximalMap_one_iff_sub_mem_subdifferential hφ).1 rfl

/-- For `φ` in `InGamma0`, `proximalMap φ 1` is `1`-Lipschitz. -/
theorem lipschitzWith_proximalMap_one {φ : H → EReal} (hφ : InGamma0 φ) :
    LipschitzWith 1 (proximalMap φ 1) :=
  lipschitzWith_proximalMap hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous zero_lt_one

/-- Adding a finite constant `c : ℝ` to `φ` in `InGamma0` leaves `proximalMap · 1` unchanged. -/
theorem proximalMap_one_add_const {φ : H → EReal} (hφ : InGamma0 φ) (c : ℝ) (x : H) :
    proximalMap (fun y ↦ φ y + (c : EReal)) 1 x = proximalMap φ 1 x := by
  symm; rw [eq_proximalMap_one_iff_sub_mem_subdifferential (inGamma0_add_const hφ c)]
  have hmem : (x - proximalMap φ 1 x) - 0 ∈ subdifferential (innerₗ H) φ (proximalMap φ 1 x) := by
    simpa only [sub_zero] using sub_proximalMap_one_mem_subdifferential hφ x
  simpa only [map_zero, zero_add] using (mem_subdifferential_add_affine_iff (innerₗ H) (f := φ)
    (x := proximalMap φ 1 x) (y := x - proximalMap φ 1 x) 0 c).2 hmem

/-- Adding a constant `c : ℝ` to a continuous convex `f : H → ℝ` leaves `proximalMap · 1`
unchanged. -/
theorem proximalMap_one_coe_add_const {f : H → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f)
    (c : ℝ) (x : H) :
    proximalMap (fun y ↦ ((f y + c : ℝ) : EReal)) 1 x =
      proximalMap (fun y ↦ (f y : EReal)) 1 x := by
  simpa only [EReal.coe_add] using proximalMap_one_add_const (inGamma0_coe_of_convexOn hf hcont) c x

/-- **Translation-and-tilt identity for the unit-step proximal operator.** For `φ` in `InGamma0`
and `v₀ : H`, `proximalMap (fun u ↦ φ (u + v₀) + ⟪u, v₀⟫) 1 v = proximalMap φ 1 v - v₀`. -/
theorem proximalMap_one_shift_tilt {φ : H → EReal} (hφ : InGamma0 φ) (v₀ v : H) :
    proximalMap (fun u ↦ φ (u + v₀) + (⟪u, v₀⟫ : EReal)) 1 v = proximalMap φ 1 v - v₀ := by
  symm; rw [eq_proximalMap_one_iff_sub_mem_subdifferential (inGamma0_shift_tilt hφ v₀)]
  set p := proximalMap φ 1 v
  have hp : v - p ∈ subdifferential (innerₗ H) φ p := sub_proximalMap_one_mem_subdifferential hφ v
  have hshift : (v - (p - v₀)) - v₀ ∈ subdifferential (innerₗ H) (fun u ↦ φ (u + v₀)) (p - v₀) := by
    rw [show v - (p - v₀) - v₀ = v - p by abel]; rw [mem_subdifferential_iff] at hp ⊢
    rw [sub_add_cancel]; refine ⟨hp.1, hp.2.1, fun u ↦ ?_⟩
    simpa only [show (u + v₀) - p = u - (p - v₀) by abel] using hp.2.2 (u + v₀)
  simpa only [innerₗ_apply_apply, add_zero] using (mem_subdifferential_add_affine_iff (innerₗ H)
    (f := fun u ↦ φ (u + v₀)) (x := p - v₀) (y := v - (p - v₀)) v₀ 0).2 hshift

/-- If `f : H → ℝ` is globally convex and `K`-Lipschitz, then
`‖x - proximalMap (fun y ↦ (f y : EReal)) 1 x‖ ≤ K`. -/
theorem norm_sub_proximalMap_one_le_of_lipschitzWith {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) (x : H) :
    ‖x - proximalMap (fun y ↦ (f y : EReal)) 1 x‖ ≤ K := by
  set p := proximalMap (fun y ↦ (f y : EReal)) 1 x
  have hsub := (mem_subdifferential_coe_iff (innerₗ H) f).1
    (sub_proximalMap_one_mem_subdifferential (inGamma0_coe_of_convexOn hf hlip.continuous) x) x
  rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hdist := hlip.dist_le_mul x p; rw [Real.dist_eq, dist_eq_norm] at hdist
  have hsq : ‖x - p‖ ^ 2 ≤ (K : ℝ) * ‖x - p‖ := by linarith [(abs_le.1 hdist).2]
  rcases eq_or_lt_of_le (norm_nonneg (x - p)) with h0 | hpos
  · rw [← h0]; exact K.coe_nonneg
  · exact le_of_mul_le_mul_right (by rwa [sq] at hsq) hpos

end Gamma0Hilbert

/-! ### Polyhedral convex functions and irredundant representations -/

section Polyhedral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `f : H → ℝ` is *polyhedral* if it is the pointwise maximum of a nonempty finite
family of affine functions `x ↦ ⟪v, x⟫ + c`. -/
def IsPolyhedral (f : H → ℝ) : Prop :=
  ∃ (s : Finset (H × ℝ)) (hs : s.Nonempty), ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2

/-- Definitional unfolding of `IsPolyhedral`. -/
theorem isPolyhedral_def (f : H → ℝ) :
    IsPolyhedral f ↔
      ∃ (s : Finset (H × ℝ)) (hs : s.Nonempty), ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2 := by
  rfl

@[simp, grind =]
theorem isPolyhedral_iff {f : H → ℝ} :
    IsPolyhedral f ↔
      ∃ (s : Finset (H × ℝ)) (hs : s.Nonempty), ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2 := by
  rfl

/-- Bridge expressing `s.sup' hs (fun p ↦ ⟪p.1, x⟫ + p.2)` as `maxAffineFun` centered at `0`. -/
theorem sup'_affine_eq_maxAffineFun {s : Finset (H × ℝ)} (hs : s.Nonempty) (x : H) :
    (s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) = maxAffineFun s hs Prod.snd Prod.fst (fun _ ↦ 0) x := by
  rw [maxAffineFun_def, finsetSupFun_def]
  exact Finset.sup'_congr hs rfl fun p _ ↦ by rw [sub_zero, add_comm]

/-- Every finite nonempty `maxAffineFun` is polyhedral. -/
theorem isPolyhedral_maxAffineFun {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (θ : ι → ℝ)
    (ξ X : ι → H) : IsPolyhedral (maxAffineFun s hne θ ξ X) := by
  classical
  refine ⟨s.image fun j ↦ (ξ j, θ j - ⟪ξ j, X j⟫), hne.image _, fun x ↦ ?_⟩
  rw [Finset.sup'_image, maxAffineFun_def, finsetSupFun_def]
  refine Finset.sup'_congr hne rfl fun j _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [inner_sub_right]; ring

/-- Every affine function `x ↦ ⟪v, x⟫ + c` is polyhedral. -/
theorem isPolyhedral_affine (v : H) (c : ℝ) : IsPolyhedral (fun x ↦ ⟪v, x⟫ + c) :=
  ⟨{(v, c)}, Finset.singleton_nonempty _, fun x ↦ by simp⟩

/-- Every constant function `x ↦ c` is polyhedral. -/
theorem isPolyhedral_const (c : ℝ) : IsPolyhedral (fun _ : H ↦ c) := by
  simpa only [inner_zero_left, zero_add] using isPolyhedral_affine (0 : H) c

/-- Every polyhedral function is globally convex on `H`. -/
theorem IsPolyhedral.convexOn {f : H → ℝ} (hf : IsPolyhedral f) : ConvexOn ℝ univ f := by
  obtain ⟨s, hs, hrepr⟩ := hf
  rw [show f = maxAffineFun s hs Prod.snd Prod.fst (fun _ ↦ 0) from
    funext fun x ↦ (hrepr x).trans (sup'_affine_eq_maxAffineFun hs x)]
  exact convexOn_maxAffineFun hs Prod.snd Prod.fst (fun _ ↦ 0)

/-- Every polyhedral function is continuous on `H`. -/
theorem IsPolyhedral.continuous {f : H → ℝ} (hf : IsPolyhedral f) : Continuous f := by
  obtain ⟨s, hs, hrepr⟩ := hf
  rw [show f = maxAffineFun s hs Prod.snd Prod.fst (fun _ ↦ 0) from
    funext fun x ↦ (hrepr x).trans (sup'_affine_eq_maxAffineFun hs x)]
  exact continuous_maxAffineFun hs Prod.snd Prod.fst (fun _ ↦ 0)

/-- Every polyhedral function coerces into `InGamma0`. -/
theorem IsPolyhedral.inGamma0 {f : H → ℝ} (hf : IsPolyhedral f) :
    InGamma0 (fun x ↦ (f x : EReal)) :=
  inGamma0_coe_of_convexOn hf.convexOn hf.continuous

/-- A polyhedral function represented by `s` with slopes bounded in norm by `K` is `K`-Lipschitz. -/
theorem IsPolyhedral.lipschitzWith_of_repr {f : H → ℝ} {s : Finset (H × ℝ)} (hs : s.Nonempty)
    (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {K : ℝ≥0}
    (hK : ∀ p ∈ s, ‖p.1‖ ≤ K) : LipschitzWith K f := by
  rw [show f = maxAffineFun s hs Prod.snd Prod.fst (fun _ ↦ 0) from
    funext fun x ↦ (hrepr x).trans (sup'_affine_eq_maxAffineFun hs x)]
  exact lipschitzWith_maxAffineFun hs Prod.snd Prod.fst (fun _ ↦ 0) hK

/-- If `f` is represented by `s` with slopes bounded in norm by `L ≥ 0`, then
`PaperLib.Metric.lipSeminorm f ≤ L`. -/
theorem IsPolyhedral.lipSeminorm_le_of_repr {f : H → ℝ} {s : Finset (H × ℝ)} (hs : s.Nonempty)
    (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ p ∈ s, ‖p.1‖ ≤ L) : PaperLib.Metric.lipSeminorm f ≤ L := by
  have hlip : LipschitzWith L.toNNReal f := IsPolyhedral.lipschitzWith_of_repr hs hrepr
    fun p hp ↦ by rw [Real.coe_toNNReal L hL]; exact hbound p hp
  simpa only [Real.coe_toNNReal L hL] using PaperLib.Metric.lipSeminorm_le_of_lipschitzWith hlip

/-- Every polyhedral function is globally Lipschitz for some constant `K : ℝ≥0`. -/
theorem IsPolyhedral.exists_lipschitzWith {f : H → ℝ} (hf : IsPolyhedral f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨s, hs, hrepr⟩ := hf; set M := s.sup' hs fun p ↦ ‖p.1‖
  have hM : 0 ≤ M :=
    let ⟨p₀, hp₀⟩ := hs; (norm_nonneg p₀.1).trans (Finset.le_sup' (fun p : H × ℝ ↦ ‖p.1‖) hp₀)
  refine ⟨M.toNNReal, IsPolyhedral.lipschitzWith_of_repr hs hrepr fun p hp ↦ ?_⟩
  rw [Real.coe_toNNReal M hM]; exact Finset.le_sup' (fun q : H × ℝ ↦ ‖q.1‖) hp

/-- Every polyhedral function is Lipschitz with its exact Lipschitz seminorm. -/
theorem IsPolyhedral.lipschitzWith_lipSeminorm {f : H → ℝ} (hf : IsPolyhedral f) :
    LipschitzWith (PaperLib.Metric.lipSeminorm f).toNNReal f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzWith
  obtain ⟨hbdd, hzero, -⟩ := PaperLib.Metric.lipschitzWith_iff_lipSeminorm_le.1 hK
  exact PaperLib.Metric.lipschitzWith_iff_lipSeminorm_le.2
    ⟨hbdd, hzero, by rw [Real.coe_toNNReal _ (PaperLib.Metric.lipSeminorm_nonneg f)]⟩

private def strictActiveCell (s : Finset (H × ℝ)) (p : H × ℝ) : Set H :=
  {z : H | ∀ q ∈ s, q ≠ p → ⟪q.1, z⟫ + q.2 < ⟪p.1, z⟫ + p.2}

private lemma isOpen_strictActiveCell (s : Finset (H × ℝ)) (p : H × ℝ) :
    IsOpen (strictActiveCell s p) := by
  rw [show strictActiveCell s p =
      ⋂ q ∈ s, ⋂ (_ : q ≠ p), {z : H | ⟪q.1, z⟫ + q.2 < ⟪p.1, z⟫ + p.2} from by
    ext z; simp [strictActiveCell]]
  exact isOpen_biInter_finset fun q _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt ((continuous_const.inner continuous_id).add continuous_const)
      ((continuous_const.inner continuous_id).add continuous_const)

private lemma apply_eq_of_mem_strictActiveCell {f : H → ℝ} {s : Finset (H × ℝ)} (hs : s.Nonempty)
    (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {p : H × ℝ} (hps : p ∈ s) {z : H}
    (hz : z ∈ strictActiveCell s p) : f z = ⟪p.1, z⟫ + p.2 := by
  rw [hrepr z]
  refine le_antisymm ((Finset.sup'_le_iff hs _).2 fun q hqs ↦ ?_)
    (Finset.le_sup' (fun q : H × ℝ ↦ ⟪q.1, z⟫ + q.2) hps)
  rcases eq_or_ne q p with rfl | hqp; · exact le_rfl
  exact (hz q hqs hqp).le

private lemma mem_subdifferential_of_mem_repr {f : H → ℝ} {s : Finset (H × ℝ)} (hs : s.Nonempty)
    (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {y : H} {p : H × ℝ} (hps : p ∈ s)
    (hact : ⟪p.1, y⟫ + p.2 = f y) :
    p.1 ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y := by
  rw [mem_subdifferential_coe_iff]; intro z
  rw [innerₗ_apply_apply, real_inner_comm, ← hact,
    show ⟪p.1, y⟫ + p.2 + ⟪p.1, z - y⟫ = ⟪p.1, z⟫ + p.2 by rw [inner_sub_right]; ring, hrepr z]
  exact Finset.le_sup' (fun q : H × ℝ ↦ ⟪q.1, z⟫ + q.2) hps

private lemma exists_mem_strictActiveCell_of_subsingleton {f : H → ℝ} {s : Finset (H × ℝ)}
    (hs : s.Nonempty) (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {y : H}
    (hsub : (subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y).Subsingleton) :
    ∃ p ∈ s, y ∈ strictActiveCell s p := by
  obtain ⟨p, hps, hp_eq⟩ := Finset.exists_mem_eq_sup' hs fun q : H × ℝ ↦ ⟪q.1, y⟫ + q.2
  have hp_act : ⟪p.1, y⟫ + p.2 = f y := by rw [hrepr y]; exact hp_eq.symm
  have hp_mem := mem_subdifferential_of_mem_repr hs hrepr hps hp_act
  refine ⟨p, hps, fun q hqs hqp ↦ lt_of_le_of_ne ?_ fun heq ↦ ?_⟩
  · rw [hp_act, hrepr y]; exact Finset.le_sup' (fun w : H × ℝ ↦ ⟪w.1, y⟫ + w.2) hqs
  · have hslope : q.1 = p.1 := hsub (mem_subdifferential_of_mem_repr hs hrepr hqs
      (heq.trans hp_act)) hp_mem
    exact hqp (Prod.ext hslope (by rw [hslope] at heq; linarith))

private lemma exists_strict_repr_aux {f : H → ℝ} :
    ∀ (n : ℕ) (s : Finset (H × ℝ)) (hs : s.Nonempty),
      s.card ≤ n → (∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) →
      ∃ (t : Finset (H × ℝ)) (ht : t.Nonempty),
        (∀ x, f x = t.sup' ht fun p ↦ ⟪p.1, x⟫ + p.2) ∧
        ∀ p ∈ t, ∃ x : H, ∀ q ∈ t, q ≠ p → ⟪q.1, x⟫ + q.2 < ⟪p.1, x⟫ + p.2
  | 0, s, hs, hcard, _ => (Nat.not_lt_zero _ (hs.card_pos.trans_le hcard)).elim
  | n + 1, s, hs, hcard, hrepr => by
    classical
    by_cases hstrict : ∀ p ∈ s, ∃ x : H, ∀ q ∈ s, q ≠ p → ⟪q.1, x⟫ + q.2 < ⟪p.1, x⟫ + p.2
    · exact ⟨s, hs, hrepr, hstrict⟩
    · push Not at hstrict; obtain ⟨p, hps, hdom⟩ := hstrict
      obtain ⟨q₀, hq₀s, hq₀_ne, -⟩ := hdom 0
      have hs' : (s.erase p).Nonempty := ⟨q₀, Finset.mem_erase.2 ⟨hq₀_ne, hq₀s⟩⟩
      refine exists_strict_repr_aux n (s.erase p) hs'
        (Nat.lt_succ_iff.1 ((Finset.card_erase_lt_of_mem hps).trans_le hcard)) fun x ↦ ?_
      rw [hrepr x]
      refine le_antisymm ((Finset.sup'_le_iff hs _).2 fun r hrs ↦ ?_)
        ((Finset.sup'_le_iff hs' _).2 fun r hr ↦
          Finset.le_sup' (fun q : H × ℝ ↦ ⟪q.1, x⟫ + q.2) (Finset.mem_of_mem_erase hr))
      rcases eq_or_ne r p with rfl | hrp
      · obtain ⟨q, hqs, hqp, hpq⟩ := hdom x
        exact hpq.trans (Finset.le_sup' (fun w : H × ℝ ↦ ⟪w.1, x⟫ + w.2)
          (Finset.mem_erase.2 ⟨hqp, hqs⟩))
      · exact Finset.le_sup' (fun w : H × ℝ ↦ ⟪w.1, x⟫ + w.2) (Finset.mem_erase.2 ⟨hrp, hrs⟩)

/-- **Irredundant max-affine representation.** Every polyhedral `f : H → ℝ` admits a nonempty
finite representation `s` in which every branch is strictly active at some point, slopes are
pairwise distinct, and `‖p.1‖ ≤ PaperLib.Metric.lipSeminorm f`. -/
theorem IsPolyhedral.exists_irredundant_repr {f : H → ℝ} (hf : IsPolyhedral f) :
    ∃ (s : Finset (H × ℝ)) (hs : s.Nonempty),
      (∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) ∧
      (∀ p ∈ s, ∃ x : H, ∀ q ∈ s, q ≠ p → ⟪q.1, x⟫ + q.2 < ⟪p.1, x⟫ + p.2) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1) ∧
      (∀ p ∈ s, ‖p.1‖ ≤ PaperLib.Metric.lipSeminorm f) := by
  obtain ⟨s₀, hs₀, hrepr₀⟩ := isPolyhedral_iff.1 hf
  obtain ⟨s, hs, hrepr, hstrict⟩ := exists_strict_repr_aux s₀.card s₀ hs₀ le_rfl hrepr₀
  refine ⟨s, hs, hrepr, hstrict, fun p hps q hqs hpq heq ↦ ?_, fun p hps ↦ ?_⟩
  · obtain ⟨x₁, hx₁⟩ := hstrict p hps; obtain ⟨x₂, hx₂⟩ := hstrict q hqs
    have h₁ := hx₁ q hqs hpq.symm; have h₂ := hx₂ p hps hpq; rw [heq] at h₁ h₂; linarith
  · rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, norm_zero]; exact PaperLib.Metric.lipSeminorm_nonneg f
    · obtain ⟨x, hx⟩ := hstrict p hps
      have hfx : f x = ⟪p.1, x⟫ + p.2 := apply_eq_of_mem_strictActiveCell hs hrepr hps hx
      have hfy : ⟪p.1, x + p.1⟫ + p.2 ≤ f (x + p.1) := by
        rw [hrepr (x + p.1)]; exact Finset.le_sup' (fun q : H × ℝ ↦ ⟪q.1, x + p.1⟫ + q.2) hps
      rw [inner_add_right, real_inner_self_eq_norm_sq] at hfy
      have hdiff : ‖p.1‖ ^ 2 ≤ |f (x + p.1) - f x| :=
        (by linarith : ‖p.1‖ ^ 2 ≤ f (x + p.1) - f x).trans (le_abs_self _)
      have hlip := (IsPolyhedral.lipschitzWith_lipSeminorm hf).dist_le_mul (x + p.1) x
      rw [Real.dist_eq, show dist (x + p.1) x = ‖p.1‖ by rw [dist_eq_norm, add_sub_cancel_left],
        Real.coe_toNNReal _ (PaperLib.Metric.lipSeminorm_nonneg f)] at hlip
      exact le_of_mul_le_mul_right
        (by nlinarith : ‖p.1‖ * ‖p.1‖ ≤ PaperLib.Metric.lipSeminorm f * ‖p.1‖)
        (norm_pos_iff.2 hp0)

/-- Positive `[Nontrivial]` witness for `IsPolyhedral`: `x ↦ |⟪v, x⟫|`. -/
theorem exists_nontrivial_isPolyhedral [Nontrivial H] :
    ∃ (f : H → ℝ) (v : H), IsPolyhedral f ∧ v ≠ 0 ∧ f 0 = 0 ∧ 0 < f v := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H); let s : Finset (H × ℝ) := {(v, 0), (-v, 0)}
  have hs : s.Nonempty := ⟨(v, 0), by simp [s]⟩
  refine ⟨fun x ↦ s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2, v, ⟨s, hs, fun _ ↦ rfl⟩, hv, by simp [s], ?_⟩
  have hle := Finset.le_sup' (s := s) (f := fun p : H × ℝ ↦ ⟪p.1, v⟫ + p.2) (b := (v, (0 : ℝ)))
    (by simp [s])
  rw [real_inner_self_eq_norm_sq, add_zero] at hle
  exact (sq_pos_of_pos (norm_pos_iff.2 hv)).trans_le hle

/-- On a nontrivial real inner product space, `x ↦ ‖x‖ ^ 2` is not polyhedral. -/
theorem not_isPolyhedral_norm_sq [Nontrivial H] : ¬ IsPolyhedral (fun x : H ↦ ‖x‖ ^ 2) := by
  intro hf; obtain ⟨K, hK⟩ := hf.exists_lipschitzWith; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv; set u : H := (((K : ℝ) + 1) / ‖v‖) • v
  have hu_norm : ‖u‖ = (K : ℝ) + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hlip := hK.dist_le_mul u 0; rw [Real.dist_eq, dist_zero_right, hu_norm, norm_zero] at hlip
  nlinarith [(abs_le.1 hlip).2, K.coe_nonneg]

/-- Negative `[Nontrivial]` witness for `IsPolyhedral`: `x ↦ ‖x‖ ^ 2`. -/
theorem exists_nontrivial_not_isPolyhedral [Nontrivial H] :
    ∃ f : H → ℝ, Continuous f ∧ ¬ IsPolyhedral f :=
  ⟨fun x ↦ ‖x‖ ^ 2, continuous_norm.pow 2, not_isPolyhedral_norm_sq⟩

end Polyhedral

/-! ### Nondifferentiability locus, generalized strips, union closure, and open thickening -/

section NondiffAndGeneralizedStripDefs

/-- The *nondifferentiability locus* `{y | ¬ DifferentiableAt ℝ f y}` of `f : E → ℝ`. -/
def nondiffLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Set E :=
  {y : E | ¬ DifferentiableAt ℝ f y}

/-- Definitional unfolding of `nondiffLocus`. -/
theorem nondiffLocus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    nondiffLocus f = {y : E | ¬ DifferentiableAt ℝ f y} := by rfl

@[simp, grind =]
theorem mem_nondiffLocus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {y : E} : y ∈ nondiffLocus f ↔ ¬ DifferentiableAt ℝ f y := by rfl

/-- The *generalized strip* `{x | ¬ DifferentiableAt ℝ f (proximalMap (fun y ↦ (f y : EReal)) 1 x)}`
associated with `f : H → ℝ`. -/
def generalizedStrip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) : Set H :=
  {x : H | ¬ DifferentiableAt ℝ f (proximalMap (fun y ↦ (f y : EReal)) 1 x)}

/-- Definitional unfolding of `generalizedStrip`. -/
theorem generalizedStrip_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) :
    generalizedStrip f =
      {x : H | ¬ DifferentiableAt ℝ f (proximalMap (fun y ↦ (f y : EReal)) 1 x)} := by rfl

@[simp, grind =]
theorem mem_generalizedStrip_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {x : H} :
    x ∈ generalizedStrip f ↔ ¬ DifferentiableAt ℝ f (proximalMap (fun y ↦ (f y : EReal)) 1 x) := by
  rfl

/-- `generalizedStrip f` is the unit-step proximal preimage of `nondiffLocus f`. -/
theorem generalizedStrip_eq_preimage_nondiffLocus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) :
    generalizedStrip f = proximalMap (fun y ↦ (f y : EReal)) 1 ⁻¹' nondiffLocus f := by rfl

end NondiffAndGeneralizedStripDefs

section PolyhedralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_affine (v : H) (c : ℝ) (y : H) :
    HasGradientAt (fun z : H ↦ ⟪v, z⟫ + c) v y := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun z : H ↦ ⟪v, z⟫ + c) = fun z : H ↦ (InnerProductSpace.toDual ℝ H v) z + c from
      funext fun z ↦ by rw [InnerProductSpace.toDual_apply_apply]]
  exact ((InnerProductSpace.toDual ℝ H v).hasFDerivAt (x := y)).add_const c

private lemma eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell {f : H → ℝ}
    {s : Finset (H × ℝ)} (hs : s.Nonempty) (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2)
    {p : H × ℝ} (hps : p ∈ s) {y : H} (hy : y ∈ strictActiveCell s p) :
    (f =ᶠ[𝓝 y] fun z ↦ ⟪p.1, z⟫ + p.2) ∧ HasGradientAt f p.1 y := by
  have hev : f =ᶠ[𝓝 y] fun z ↦ ⟪p.1, z⟫ + p.2 :=
    Filter.eventually_of_mem ((isOpen_strictActiveCell s p).mem_nhds hy) fun z hz ↦
      apply_eq_of_mem_strictActiveCell hs hrepr hps hz
  exact ⟨hev, (hasGradientAt_affine p.1 p.2 y).congr_of_eventuallyEq hev⟩

private lemma proximalMap_eq_iff_of_mem_strictActiveCell {f : H → ℝ} {s : Finset (H × ℝ)}
    (hs : s.Nonempty) (hrepr : ∀ x, f x = s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2) {p : H × ℝ}
    (hps : p ∈ s) {z : H} (hz : z ∈ strictActiveCell s p) (x : H) :
    proximalMap (fun w ↦ (f w : EReal)) 1 x = z ↔ x = z + p.1 := by
  have hf : IsPolyhedral f := ⟨s, hs, hrepr⟩
  have hsub : subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z = {p.1} := by
    have hd := (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps hz).2
    have hp_mem := mem_subdifferential_of_mem_repr hs hrepr hps
      (apply_eq_of_mem_strictActiveCell hs hrepr hps hz).symm
    have hss := subsingleton_subdifferential_of_differentiableAt
      (f := fun w ↦ (f w : EReal)) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hd.differentiableAt)
    ext g; simp only [mem_singleton_iff]; exact ⟨fun hg ↦ hss hg hp_mem, fun hg ↦ hg ▸ hp_mem⟩
  rw [eq_comm, eq_proximalMap_one_iff_sub_mem_subdifferential hf.inGamma0, hsub,
    mem_singleton_iff, sub_eq_iff_eq_add, add_comm]

/-- A polyhedral function is Fréchet differentiable at `y` iff its subdifferential at `y` is a
subsingleton. -/
theorem IsPolyhedral.differentiableAt_iff_subdifferential_subsingleton {f : H → ℝ}
    (hf : IsPolyhedral f) {y : H} :
    DifferentiableAt ℝ f y ↔
      (subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y).Subsingleton := by
  refine ⟨fun hd ↦ subsingleton_subdifferential_of_differentiableAt
      (f := fun z ↦ (f z : EReal)) (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hd), fun hsub ↦ ?_⟩
  obtain ⟨s, hs, hrepr⟩ := hf
  obtain ⟨p, hps, hy⟩ := exists_mem_strictActiveCell_of_subsingleton hs hrepr hsub
  exact (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps hy).2.differentiableAt

/-- At a point of differentiability, a polyhedral function agrees locally with an affine
function with slope `gradient f y`. -/
theorem IsPolyhedral.eventually_eq_affine_of_differentiableAt {f : H → ℝ} (hf : IsPolyhedral f)
    {y : H} (hd : DifferentiableAt ℝ f y) :
    ∃ c : ℝ, f =ᶠ[𝓝 y] fun z ↦ ⟪gradient f y, z⟫ + c := by
  obtain ⟨s, hs, hrepr⟩ := isPolyhedral_iff.1 hf
  obtain ⟨p, hps, hy⟩ := exists_mem_strictActiveCell_of_subsingleton hs hrepr
    (subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (f z : EReal))
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hd))
  obtain ⟨hev, hgrad⟩ := eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps hy
  rw [← hgrad.gradient] at hev; exact ⟨p.2, hev⟩

/-- The nondifferentiability locus `nondiffLocus f` of a polyhedral function is closed. -/
theorem IsPolyhedral.isClosed_nondiffLocus {f : H → ℝ} (hf : IsPolyhedral f) :
    IsClosed (nondiffLocus f) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]; intro y hy
  simp only [mem_compl_iff, mem_nondiffLocus_iff, Classical.not_not] at hy
  obtain ⟨c, hev⟩ := hf.eventually_eq_affine_of_differentiableAt hy
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := eventually_nhds_iff.1 hev
  refine eventually_nhds_iff.2 ⟨U, fun z hzU ↦ ?_, hU_open, hyU⟩
  simp only [mem_compl_iff, mem_nondiffLocus_iff, Classical.not_not]
  exact ((hasGradientAt_affine (gradient f y) c z).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU_open.mem_nhds hzU) fun w hw ↦ hU_sub w hw)).differentiableAt

/-- Explicit hyperplane covering of `nondiffLocus f` by `{y | ⟪h.1, y⟫ = h.2}` with `h.1 ≠ 0`. -/
theorem IsPolyhedral.nondiffLocus_subset_biUnion_hyperplane_eq {f : H → ℝ} (hf : IsPolyhedral f) :
    ∃ ℋ : Finset (H × ℝ), (∀ h ∈ ℋ, h.1 ≠ 0) ∧
      nondiffLocus f ⊆ ⋃ h ∈ ℋ, {y : H | ⟪h.1, y⟫ = h.2} := by
  classical
  obtain ⟨s, hs, hrepr, -, hdist, -⟩ := hf.exists_irredundant_repr
  let D := (s ×ˢ s).filter fun pq ↦ pq.1 ≠ pq.2
  let ℋ : Finset (H × ℝ) := D.image fun pq ↦ (pq.1.1 - pq.2.1, pq.2.2 - pq.1.2)
  refine ⟨ℋ, fun h hh ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨⟨p, q⟩, hpqD, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hpqs, hpq_ne⟩ := Finset.mem_filter.1 hpqD
    obtain ⟨hps, hqs⟩ := Finset.mem_product.1 hpqs
    exact sub_ne_zero.2 (hdist p hps q hqs hpq_ne)
  · rw [mem_nondiffLocus_iff] at hy
    obtain ⟨p, hps, hp_eq⟩ := Finset.exists_mem_eq_sup' hs fun q : H × ℝ ↦ ⟪q.1, y⟫ + q.2
    have hp_act : ⟪p.1, y⟫ + p.2 = f y := by rw [hrepr y]; exact hp_eq.symm
    have hnot_cell : y ∉ strictActiveCell s p := fun hcell ↦
      hy (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps
        hcell).2.differentiableAt
    simp only [strictActiveCell, mem_ofPred_eq] at hnot_cell; push Not at hnot_cell
    obtain ⟨q, hqs, hqp, hle⟩ := hnot_cell
    have hq_le : ⟪q.1, y⟫ + q.2 ≤ ⟪p.1, y⟫ + p.2 := by
      rw [hp_act, hrepr y]; exact Finset.le_sup' (fun w : H × ℝ ↦ ⟪w.1, y⟫ + w.2) hqs
    exact mem_iUnion₂.2 ⟨(p.1 - q.1, q.2 - p.2), Finset.mem_image.2
      ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hps, hqs⟩, hqp.symm⟩, rfl⟩,
      by rw [mem_ofPred_eq, inner_sub_left]; linarith⟩

/-- Covering of `nondiffLocus f` by finitely many proper affine subspaces `A ≠ ⊤`. -/
theorem IsPolyhedral.nondiffLocus_subset_biUnion_hyperplanes {f : H → ℝ} (hf : IsPolyhedral f) :
    ∃ 𝒜 : Finset (AffineSubspace ℝ H), (∀ A ∈ 𝒜, A ≠ ⊤) ∧
      nondiffLocus f ⊆ ⋃ A ∈ 𝒜, (A : Set H) := by
  classical
  obtain ⟨ℋ, hℋ_ne, hℋ_sub⟩ := hf.nondiffLocus_subset_biUnion_hyperplane_eq
  let hyp (h : H × ℝ) : AffineSubspace ℝ H :=
    (AffineSubspace.mk' h.2 (⊥ : Submodule ℝ ℝ)).comap ((innerₗ H).flip h.1).toAffineMap
  have hcoe (h : H × ℝ) : (hyp h : Set H) = {y : H | ⟪h.1, y⟫ = h.2} := by
    ext y; simp only [hyp, AffineSubspace.coe_comap, LinearMap.coe_toAffineMap,
      LinearMap.flip_apply, innerₗ_apply_apply, mem_preimage, SetLike.mem_coe,
      AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero, mem_ofPred_eq,
      real_inner_comm]
  refine ⟨ℋ.image hyp, fun A hA htop ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨h, hhℋ, rfl⟩ := Finset.mem_image.1 hA
    have h0 : (0 : H) ∈ (hyp h : Set H) := by rw [htop]; trivial
    have hu : h.1 ∈ (hyp h : Set H) := by rw [htop]; trivial
    rw [hcoe] at h0 hu
    simp only [mem_ofPred_eq, inner_zero_right, real_inner_self_eq_norm_sq] at h0 hu
    exact hℋ_ne h hhℋ (norm_eq_zero.1 (sq_eq_zero_iff.1 (hu.trans h0.symm)))
  · obtain ⟨h, hhℋ, hyh⟩ := mem_iUnion₂.1 (hℋ_sub hy)
    exact mem_iUnion₂.2 ⟨hyp h, Finset.mem_image_of_mem hyp hhℋ, by rwa [hcoe]⟩

/-- The generalized strip `generalizedStrip f` of a polyhedral function is closed. -/
theorem IsPolyhedral.isClosed_generalizedStrip {f : H → ℝ} (hf : IsPolyhedral f) :
    IsClosed (generalizedStrip f) := by
  rw [generalizedStrip_eq_preimage_nondiffLocus]
  exact hf.isClosed_nondiffLocus.preimage (lipschitzWith_proximalMap_one hf.inGamma0).continuous

private lemma notMem_generalizedStrip_of_factor {f₁ : H → ℝ} {s₁ : Finset (H × ℝ)}
    (hs₁ : s₁.Nonempty) (hrepr₁ : ∀ z, f₁ z = s₁.sup' hs₁ fun p ↦ ⟪p.1, z⟫ + p.2)
    (hdist₁ : ∀ p ∈ s₁, ∀ p' ∈ s₁, p ≠ p' → p.1 ≠ p'.1) {F : H → ℝ} {x y : H}
    {p₀ : H × ℝ} (hp₀ : p₀ ∈ s₁) (q₀ : H × ℝ) (hxy : x - y = p₀.1 + q₀.1)
    (hFy : ⟪p₀.1 + q₀.1, y⟫ + (p₀.2 + q₀.2 + ⟪p₀.1, q₀.1⟫) = F y)
    (hF_ub : ∀ p ∈ s₁, ⟪p.1 + q₀.1, y⟫ + (p.2 + q₀.2 + ⟪p.1, q₀.1⟫) ≤ F y)
    (hF_uniq : ∀ p ∈ s₁,
      ⟪p.1 + q₀.1, y⟫ + (p.2 + q₀.2 + ⟪p.1, q₀.1⟫) = F y → p.1 + q₀.1 = p₀.1 + q₀.1) :
    x ∉ generalizedStrip f₁ := by
  set y₁ := y + q₀.1
  have hid (p : H × ℝ) : (⟪p.1, y₁⟫ + p.2) + (⟪q₀.1, y⟫ + q₀.2) =
      ⟪p.1 + q₀.1, y⟫ + (p.2 + q₀.2 + ⟪p.1, q₀.1⟫) := by
    simp only [y₁]; rw [inner_add_right, inner_add_left]; ring
  have hy₁_cell : y₁ ∈ strictActiveCell s₁ p₀ := fun p hps₁ hp_ne ↦
    lt_of_le_of_ne (by linarith [hid p, hid p₀, hF_ub p hps₁, hFy]) fun heq ↦
      hdist₁ p hps₁ p₀ hp₀ hp_ne (add_right_cancel
        (hF_uniq p hps₁ (by linarith [hid p, hid p₀, heq, hFy])))
  have hprox : proximalMap (fun z ↦ (f₁ z : EReal)) 1 x = y₁ :=
    (proximalMap_eq_iff_of_mem_strictActiveCell hs₁ hrepr₁ hp₀ hy₁_cell x).2
      (by have h1 := sub_eq_iff_eq_add.1 hxy; simp only [y₁]; rw [h1]; abel)
  rw [mem_generalizedStrip_iff, Classical.not_not, hprox]
  exact (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs₁ hrepr₁ hp₀
    hy₁_cell).2.differentiableAt

/-- **Proximal-sum union of generalized strips.** For polyhedral `f₁, f₂ : H → ℝ`, there exists
polyhedral `F` with `generalizedStrip f₁ ∪ generalizedStrip f₂ ⊆ generalizedStrip F` and
`PaperLib.Metric.lipSeminorm F ≤ PaperLib.Metric.lipSeminorm f₁ + PaperLib.Metric.lipSeminorm f₂`.
-/
theorem IsPolyhedral.exists_union_generalizedStrip_subset {f₁ f₂ : H → ℝ} (hf₁ : IsPolyhedral f₁)
    (hf₂ : IsPolyhedral f₂) :
    ∃ F : H → ℝ, IsPolyhedral F ∧
      generalizedStrip f₁ ∪ generalizedStrip f₂ ⊆ generalizedStrip F ∧
      PaperLib.Metric.lipSeminorm F ≤
        PaperLib.Metric.lipSeminorm f₁ + PaperLib.Metric.lipSeminorm f₂ := by
  classical
  obtain ⟨s₁, hs₁, hrepr₁, -, hdist₁, hlip₁⟩ := hf₁.exists_irredundant_repr
  obtain ⟨s₂, hs₂, hrepr₂, -, hdist₂, hlip₂⟩ := hf₂.exists_irredundant_repr
  let comb (pq : (H × ℝ) × (H × ℝ)) : H × ℝ :=
    (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2 + ⟪pq.1.1, pq.2.1⟫)
  let S : Finset (H × ℝ) := (s₁ ×ˢ s₂).image comb
  have hS : S.Nonempty := (hs₁.product hs₂).image comb
  let F : H → ℝ := fun y ↦ S.sup' hS fun r ↦ ⟪r.1, y⟫ + r.2
  have hF_poly : IsPolyhedral F := ⟨S, hS, fun _ ↦ rfl⟩
  have hF_prod (y : H) : F y = (s₁ ×ˢ s₂).sup' (hs₁.product hs₂) fun pq ↦
      ⟪pq.1.1 + pq.2.1, y⟫ + (pq.1.2 + pq.2.2 + ⟪pq.1.1, pq.2.1⟫) := by
    simp only [F, S]; rw [Finset.sup'_image]; rfl
  refine ⟨F, hF_poly, fun x hx ↦ ?_, ?_⟩
  · by_contra hxF; rw [mem_generalizedStrip_iff, Classical.not_not] at hxF
    set y := proximalMap (fun z ↦ (F z : EReal)) 1 x
    have hsub := subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (F z : EReal))
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hxF)
    have hxy_mem := sub_proximalMap_one_mem_subdifferential hF_poly.inGamma0 x
    obtain ⟨⟨p₀, q₀⟩, hpq₀, hpq₀_eq⟩ := Finset.exists_mem_eq_sup' (hs₁.product hs₂)
      fun pq ↦ ⟪pq.1.1 + pq.2.1, y⟫ + (pq.1.2 + pq.2.2 + ⟪pq.1.1, pq.2.1⟫)
    obtain ⟨hp₀, hq₀⟩ := Finset.mem_product.1 hpq₀
    have hFy : ⟪p₀.1 + q₀.1, y⟫ + (p₀.2 + q₀.2 + ⟪p₀.1, q₀.1⟫) = F y := by
      rw [hF_prod y]; exact hpq₀_eq.symm
    have hpq₀_mem : p₀.1 + q₀.1 ∈ subdifferential (innerₗ H) (fun z ↦ (F z : EReal)) y :=
      mem_subdifferential_of_mem_repr hS (fun _ ↦ rfl) (p := comb (p₀, q₀))
        (Finset.mem_image_of_mem comb hpq₀) hFy
    rcases hx with hx₁ | hx₂
    · refine notMem_generalizedStrip_of_factor hs₁ hrepr₁ hdist₁ hp₀ q₀ (hsub hxy_mem hpq₀_mem)
        hFy (fun p hps₁ ↦ ?_) (fun p hps₁ hact ↦ ?_) hx₁
      · have hmem : (p, q₀) ∈ s₁ ×ˢ s₂ := Finset.mem_product.2 ⟨hps₁, hq₀⟩
        rw [hF_prod y]; exact Finset.le_sup' (fun pq : (H × ℝ) × (H × ℝ) ↦
          ⟪pq.1.1 + pq.2.1, y⟫ + (pq.1.2 + pq.2.2 + ⟪pq.1.1, pq.2.1⟫)) hmem
      · have hmem : (p, q₀) ∈ s₁ ×ˢ s₂ := Finset.mem_product.2 ⟨hps₁, hq₀⟩
        exact hsub (mem_subdifferential_of_mem_repr hS (fun _ ↦ rfl) (p := comb (p, q₀))
          (Finset.mem_image_of_mem comb hmem) (by dsimp only [comb]; exact hact)) hpq₀_mem
    · have hsym (p q : H × ℝ) : ⟪q.1 + p.1, y⟫ + (q.2 + p.2 + ⟪q.1, p.1⟫) =
          ⟪p.1 + q.1, y⟫ + (p.2 + q.2 + ⟪p.1, q.1⟫) := by
        rw [add_comm q.1 p.1, real_inner_comm q.1 p.1]; ring
      refine notMem_generalizedStrip_of_factor hs₂ hrepr₂ hdist₂ hq₀ p₀
        (by rw [add_comm q₀.1 p₀.1]; exact hsub hxy_mem hpq₀_mem) (by rw [hsym]; exact hFy)
        (fun q hqs₂ ↦ ?_) (fun q hqs₂ hact ↦ ?_) hx₂
      · have hmem : (p₀, q) ∈ s₁ ×ˢ s₂ := Finset.mem_product.2 ⟨hp₀, hqs₂⟩
        rw [hsym, hF_prod y]; exact Finset.le_sup' (fun pq : (H × ℝ) × (H × ℝ) ↦
          ⟪pq.1.1 + pq.2.1, y⟫ + (pq.1.2 + pq.2.2 + ⟪pq.1.1, pq.2.1⟫)) hmem
      · have hmem : (p₀, q) ∈ s₁ ×ˢ s₂ := Finset.mem_product.2 ⟨hp₀, hqs₂⟩
        rw [hsym] at hact
        have heq := hsub (mem_subdifferential_of_mem_repr hS (fun _ ↦ rfl) (p := comb (p₀, q))
          (Finset.mem_image_of_mem comb hmem) (by dsimp only [comb]; exact hact)) hpq₀_mem
        rw [add_comm q.1 p₀.1, add_comm q₀.1 p₀.1]; exact heq
  · refine IsPolyhedral.lipSeminorm_le_of_repr hS (fun _ ↦ rfl)
      (add_nonneg (PaperLib.Metric.lipSeminorm_nonneg f₁)
        (PaperLib.Metric.lipSeminorm_nonneg f₂)) fun r hr ↦ ?_
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
    exact (norm_add_le p.1 q.1).trans (add_le_add (hlip₁ p hp) (hlip₂ q hq))

/-- **Finite union of generalized strips.** For a finite family `(f i)_{i ∈ t}` of polyhedral
functions, there exists polyhedral `F` covering `⋃ i ∈ t, generalizedStrip (f i)` with
`PaperLib.Metric.lipSeminorm F ≤ ∑ i ∈ t, PaperLib.Metric.lipSeminorm (f i)`. -/
theorem exists_biUnion_generalizedStrip_subset {ι : Type*} (t : Finset ι) {f : ι → H → ℝ}
    (hf : ∀ i ∈ t, IsPolyhedral (f i)) :
    ∃ F : H → ℝ, IsPolyhedral F ∧
      (⋃ i ∈ t, generalizedStrip (f i)) ⊆ generalizedStrip F ∧
      PaperLib.Metric.lipSeminorm F ≤ ∑ i ∈ t, PaperLib.Metric.lipSeminorm (f i) := by
  classical
  induction t using Finset.cons_induction with
  | empty =>
    refine ⟨fun _ ↦ 0, isPolyhedral_const 0, by simp, ?_⟩; rw [Finset.sum_empty]
    exact IsPolyhedral.lipSeminorm_le_of_repr (s := {(0, 0)}) (Finset.singleton_nonempty _)
      (fun _ ↦ by simp) le_rfl fun p hp ↦ by rw [Finset.mem_singleton.1 hp, norm_zero]
  | cons a s has ih =>
    obtain ⟨F₀, hF₀_poly, hF₀_sub, hF₀_lip⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    obtain ⟨F, hF_poly, hF_sub, hF_lip⟩ :=
      (hf a (Finset.mem_cons_self a s)).exists_union_generalizedStrip_subset hF₀_poly
    refine ⟨F, hF_poly, iUnion₂_subset fun i hi ↦ ?_, by rw [Finset.sum_cons]; linarith⟩
    rcases Finset.mem_cons.1 hi with rfl | his
    · exact subset_union_left.trans hF_sub
    · exact (subset_biUnion_of_mem his).trans (hF₀_sub.trans (subset_union_right.trans hF_sub))

/-- **Open thickening of a generalized strip.** For any polyhedral `f : H → ℝ` and `0 < δ`, there
exists polyhedral `f'` with `generalizedStrip f ⊆ interior (generalizedStrip f')` and
`PaperLib.Metric.lipSeminorm f' ≤ (1 + δ) * PaperLib.Metric.lipSeminorm f`. -/
theorem IsPolyhedral.exists_generalizedStrip_subset_interior {f : H → ℝ} (hf : IsPolyhedral f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f' : H → ℝ, IsPolyhedral f' ∧
      generalizedStrip f ⊆ interior (generalizedStrip f') ∧
      PaperLib.Metric.lipSeminorm f' ≤ (1 + δ) * PaperLib.Metric.lipSeminorm f := by
  classical
  obtain ⟨s, hs, hrepr, -, hdist, hlip⟩ := hf.exists_irredundant_repr
  by_cases hcard : s.card ≤ 1
  · obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.one_le_card.2 hs))
    have hempty : generalizedStrip f = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hx <| by
      rw [show f = fun z ↦ ⟪p₀.1, z⟫ + p₀.2 from funext fun z ↦ by rw [hrepr z]; simp [hp₀_eq]]
      exact (hasGradientAt_affine p₀.1 p₀.2 _).differentiableAt
    exact ⟨f, hf, hempty.symm ▸ empty_subset _,
      by nlinarith [PaperLib.Metric.lipSeminorm_nonneg f]⟩
  · obtain ⟨p₁, hp₁s, p₂, hp₂s, hp₁₂⟩ := Finset.one_lt_card.1 (lt_of_not_ge hcard)
    let D := (s ×ˢ s).filter fun pq ↦ pq.1 ≠ pq.2
    have hD : D.Nonempty :=
      ⟨(p₁, p₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp₁s, hp₂s⟩, hp₁₂⟩⟩
    set m : ℝ := D.inf' hD fun pq ↦ ‖pq.1.1 - pq.2.1‖
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hD).2 fun pq hpq ↦ by
      obtain ⟨hpqs, hpq_ne⟩ := Finset.mem_filter.1 hpq
      obtain ⟨hps, hqs⟩ := Finset.mem_product.1 hpqs
      exact norm_pos_iff.2 (sub_ne_zero.2 (hdist pq.1 hps pq.2 hqs hpq_ne))
    set r : ℝ := δ * m / 4
    let scalePair (p : H × ℝ) : H × ℝ :=
      ((1 + δ) • p.1, (1 + δ) * p.2 + δ * (1 + δ) / 2 * ‖p.1‖ ^ 2)
    let S' : Finset (H × ℝ) := s.image scalePair; have hS' : S'.Nonempty := hs.image scalePair
    let f' : H → ℝ := fun y ↦ S'.sup' hS' fun q ↦ ⟪q.1, y⟫ + q.2
    have hf'_poly : IsPolyhedral f' := ⟨S', hS', fun _ ↦ rfl⟩
    have hf'_sup (y : H) : f' y = s.sup' hs fun p ↦
        ⟪(1 + δ) • p.1, y⟫ + ((1 + δ) * p.2 + δ * (1 + δ) / 2 * ‖p.1‖ ^ 2) := by
      simp only [f', S']; rw [Finset.sup'_image]; rfl
    refine ⟨f', hf'_poly, fun x' hx' ↦ ?_, ?_⟩
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, by positivity, fun x hxx' ↦ ?_⟩; rw [Metric.mem_ball] at hxx'
      by_contra hx_not; rw [mem_generalizedStrip_iff, Classical.not_not] at hx_not
      set y := proximalMap (fun z ↦ (f' z : EReal)) 1 x
      have hsub := subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (f' z : EReal))
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hx_not)
      have hxy_mem := sub_proximalMap_one_mem_subdifferential hf'_poly.inGamma0 x
      obtain ⟨p, hps, hp_eq⟩ := Finset.exists_mem_eq_sup' hs fun q ↦
        ⟪(1 + δ) • q.1, y⟫ + ((1 + δ) * q.2 + δ * (1 + δ) / 2 * ‖q.1‖ ^ 2)
      have hp_act :
          ⟪(1 + δ) • p.1, y⟫ + ((1 + δ) * p.2 + δ * (1 + δ) / 2 * ‖p.1‖ ^ 2) = f' y := by
        rw [hf'_sup y]; exact hp_eq.symm
      have hp_mem : (1 + δ) • p.1 ∈ subdifferential (innerₗ H) (fun z ↦ (f' z : EReal)) y :=
        mem_subdifferential_of_mem_repr hS' (fun _ ↦ rfl) (p := scalePair p)
          (Finset.mem_image_of_mem scalePair hps) hp_act
      have hxy_eq : x - y = (1 + δ) • p.1 := hsub hxy_mem hp_mem
      set z := x - p.1; set z' := x' - p.1
      have hy_eq : y = z - δ • p.1 := by
        simp only [z]
        rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 hxy_eq).symm, add_smul, one_smul]; abel
      have hz'_cell : z' ∈ strictActiveCell s p := fun q hqs hqp ↦ by
        have hq_le : ⟪(1 + δ) • q.1, y⟫ + ((1 + δ) * q.2 + δ * (1 + δ) / 2 * ‖q.1‖ ^ 2) ≤ f' y :=
          (hf'_sup y).symm ▸ Finset.le_sup' (fun w : H × ℝ ↦
            ⟪(1 + δ) • w.1, y⟫ + ((1 + δ) * w.2 + δ * (1 + δ) / 2 * ‖w.1‖ ^ 2)) hqs
        have hq_lt : ⟪(1 + δ) • q.1, y⟫ + ((1 + δ) * q.2 + δ * (1 + δ) / 2 * ‖q.1‖ ^ 2) <
            ⟪(1 + δ) • p.1, y⟫ + ((1 + δ) * p.2 + δ * (1 + δ) / 2 * ‖p.1‖ ^ 2) :=
          lt_of_le_of_ne (hq_le.trans_eq hp_act.symm) fun heq ↦
            hdist q hqs p hps hqp (smul_right_injective H (by linarith) (hsub
              (mem_subdifferential_of_mem_repr hS' (fun _ ↦ rfl) (p := scalePair q)
                (Finset.mem_image_of_mem scalePair hqs) (heq.trans hp_act)) hp_mem))
        have hdiv : ⟪q.1, z - δ • p.1⟫ + q.2 + δ / 2 * ‖q.1‖ ^ 2 <
            ⟪p.1, z - δ • p.1⟫ + p.2 + δ / 2 * ‖p.1‖ ^ 2 := by
          rw [hy_eq, real_inner_smul_left, real_inner_smul_left] at hq_lt
          exact lt_of_mul_lt_mul_left
            (by linarith : (1 + δ) * (⟪q.1, z - δ • p.1⟫ + q.2 + δ / 2 * ‖q.1‖ ^ 2) <
              (1 + δ) * (⟪p.1, z - δ • p.1⟫ + p.2 + δ / 2 * ‖p.1‖ ^ 2)) (by linarith : 0 ≤ 1 + δ)
        have hp_sub : ⟪p.1, z - δ • p.1⟫ = ⟪p.1, z⟫ - δ * ‖p.1‖ ^ 2 := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hq_sub : ⟪q.1, z - δ • p.1⟫ = ⟪q.1, z⟫ - δ * ⟪q.1, p.1⟫ := by
          rw [inner_sub_right, real_inner_smul_right]
        have halg : (⟪p.1, z - δ • p.1⟫ + p.2 + δ / 2 * ‖p.1‖ ^ 2) -
            (⟪q.1, z - δ • p.1⟫ + q.2 + δ / 2 * ‖q.1‖ ^ 2) =
            (⟪p.1, z⟫ + p.2) - (⟪q.1, z⟫ + q.2) - δ / 2 * ‖q.1 - p.1‖ ^ 2 := by
          rw [hp_sub, hq_sub, norm_sub_sq_real]; ring
        have hqm : m ≤ ‖q.1 - p.1‖ := Finset.inf'_le (s := D) (f := fun pq : (H × ℝ) × (H × ℝ) ↦
          ‖pq.1.1 - pq.2.1‖) (b := (q, p))
          (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hqs, hps⟩, hqp⟩)
        have hdist_zz' : ‖z' - z‖ < δ / 4 * ‖q.1 - p.1‖ :=
          (show ‖z' - z‖ < r by
            simpa only [z', z, sub_sub_sub_cancel_right, dist_eq_norm, norm_sub_rev] using
              hxx').trans_le (by simp only [r]; nlinarith)
        have hcs : |⟪p.1 - q.1, z' - z⟫| ≤ ‖q.1 - p.1‖ * ‖z' - z‖ := by
          rw [norm_sub_rev q.1 p.1]; exact abs_real_inner_le_norm _ _
        have hstep : ((⟪p.1, z'⟫ + p.2) - (⟪q.1, z'⟫ + q.2)) -
            ((⟪p.1, z⟫ + p.2) - (⟪q.1, z⟫ + q.2)) = ⟪p.1 - q.1, z' - z⟫ := by
          rw [inner_sub_left, inner_sub_right p.1 z' z, inner_sub_right q.1 z' z]; ring
        have hqp_pos : 0 < ‖q.1 - p.1‖ := norm_pos_iff.2 (sub_ne_zero.2 (hdist q hqs p hps hqp))
        have hprod : ‖q.1 - p.1‖ * ‖z' - z‖ < δ / 4 * ‖q.1 - p.1‖ ^ 2 := by
          have := mul_lt_mul_of_pos_left hdist_zz' hqp_pos; nlinarith
        linarith [(abs_le.1 hcs).1, show 0 < δ / 4 * ‖q.1 - p.1‖ ^ 2 by positivity]
      exact hx' ((proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hps hz'_cell x').2
        (by simp [z']) ▸ (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps
          hz'_cell).2.differentiableAt)
    · refine IsPolyhedral.lipSeminorm_le_of_repr hS' (fun _ ↦ rfl)
        (mul_nonneg (by linarith) (PaperLib.Metric.lipSeminorm_nonneg f)) fun q hq ↦ ?_
      obtain ⟨p, hps, rfl⟩ := Finset.mem_image.1 hq
      simp only [scalePair, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ)]
      exact mul_le_mul_of_nonneg_left (hlip p hps) (by linarith)

/-- **Topological boundary contraction.** If `f : H → ℝ` is polyhedral and
`frontier A ⊆ generalizedStrip f`, then
`frontier (proximalMap (fun y ↦ (f y : EReal)) 1 '' A) ⊆ nondiffLocus f`. -/
theorem IsPolyhedral.frontier_image_proximalMap_subset_nondiffLocus {f : H → ℝ}
    (hf : IsPolyhedral f) {A : Set H} (hA : frontier A ⊆ generalizedStrip f) :
    frontier (proximalMap (fun y ↦ (f y : EReal)) 1 '' A) ⊆ nondiffLocus f := by
  intro y hy; rw [mem_nondiffLocus_iff]; intro hy_diff
  obtain ⟨s, hs, hrepr⟩ := isPolyhedral_iff.1 hf
  obtain ⟨p₀, hp₀s, hy_cell⟩ := exists_mem_strictActiveCell_of_subsingleton hs hrepr
    (subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (f z : EReal))
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      (by simpa only [EReal.toReal_coe] using hy_diff))
  set U := strictActiveCell s p₀; have hU_open : IsOpen U := isOpen_strictActiveCell s p₀
  have hfiber (z : H) (hz : z ∈ U) :
      z ∈ proximalMap (fun y ↦ (f y : EReal)) 1 '' A ↔ z + p₀.1 ∈ A := by
    refine ⟨?_, fun hzA ↦ ⟨z + p₀.1, hzA,
      (proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hp₀s hz (z + p₀.1)).2 rfl⟩⟩
    rintro ⟨x, hxA, rfl⟩
    rwa [← (proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hp₀s hz x).1 rfl]
  set x₀ := y + p₀.1
  have hx₀_prox : proximalMap (fun y ↦ (f y : EReal)) 1 x₀ = y :=
    (proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hp₀s hy_cell x₀).2 rfl
  have hx₀_not_front : x₀ ∉ frontier A := fun hfA ↦ by
    have hx₀_strip := hA hfA; rw [mem_generalizedStrip_iff, hx₀_prox] at hx₀_strip
    exact hx₀_strip hy_diff
  have hx₀_clos : x₀ ∈ closure A := by
    by_contra hx₀_nclos
    obtain ⟨z, hzW, hzPA⟩ := mem_closure_iff.1 hy.1 (U ∩ (fun z : H ↦ z + p₀.1) ⁻¹' (closure A)ᶜ)
      (hU_open.inter (isClosed_closure.isOpen_compl.preimage (continuous_id.add continuous_const)))
      ⟨hy_cell, hx₀_nclos⟩
    exact hzW.2 (subset_closure ((hfiber z hzW.1).1 hzPA))
  have hx₀_int : x₀ ∈ interior A := by
    by_contra hx₀_nint; exact hx₀_not_front ⟨hx₀_clos, hx₀_nint⟩
  exact hy.2 (mem_interior.2 ⟨U ∩ (fun z : H ↦ z + p₀.1) ⁻¹' interior A,
    fun z hz ↦ (hfiber z hz.1).2 (interior_subset hz.2),
    hU_open.inter (isOpen_interior.preimage (continuous_id.add continuous_const)),
    ⟨hy_cell, hx₀_int⟩⟩)

/-- Active `[Nontrivial]` witness for `generalizedStrip` and `nondiffLocus`: `x ↦ |⟪e, x⟫|` has
nonempty `nondiffLocus` and `generalizedStrip`, while `x ↦ ⟪e, x⟫` has both empty. -/
theorem exists_nontrivial_generalizedStrip [Nontrivial H] :
    ∃ f g : H → ℝ, IsPolyhedral f ∧ IsPolyhedral g ∧
      (nondiffLocus f).Nonempty ∧ (generalizedStrip f).Nonempty ∧
      nondiffLocus g = ∅ ∧ generalizedStrip g = ∅ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set e : H := ‖v‖⁻¹ • v
  have he_ne : e ≠ 0 := smul_ne_zero (inv_ne_zero hv_pos.ne') hv
  let s : Finset (H × ℝ) := {(e, 0), (-e, 0)}
  have hs : s.Nonempty := ⟨(e, 0), by simp [s]⟩
  let f : H → ℝ := fun x ↦ s.sup' hs fun p ↦ ⟪p.1, x⟫ + p.2
  have hf_poly : IsPolyhedral f := ⟨s, hs, fun _ ↦ rfl⟩
  have hf0 : f 0 = 0 := by
    refine le_antisymm ((Finset.sup'_le_iff hs _).2 fun p hp ↦ ?_) ?_
    · rcases Finset.mem_insert.1 hp with rfl | hp'
      · simp
      · rw [Finset.mem_singleton.1 hp']; simp
    · exact (show ⟪(e, (0 : ℝ)).1, (0 : H)⟫ + (e, (0 : ℝ)).2 = 0 by simp).symm.trans_le
        (Finset.le_sup' (s := s) (f := fun p : H × ℝ ↦ ⟪p.1, (0 : H)⟫ + p.2) (b := (e, (0 : ℝ)))
          (by simp [s]))
  have he_sub : e ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) 0 :=
    mem_subdifferential_of_mem_repr (f := f) hs (fun _ ↦ rfl) (p := (e, 0)) (by simp [s])
      (by change ⟪e, (0 : H)⟫ + 0 = f 0; rw [hf0, inner_zero_right, add_zero])
  have hne_sub : -e ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) 0 :=
    mem_subdifferential_of_mem_repr (f := f) hs (fun _ ↦ rfl) (p := (-e, 0)) (by simp [s])
      (by change ⟪-e, (0 : H)⟫ + 0 = f 0; rw [hf0, inner_zero_right, add_zero])
  have h0_nondiff : (0 : H) ∈ nondiffLocus f := by
    rw [mem_nondiffLocus_iff, hf_poly.differentiableAt_iff_subdifferential_subsingleton]
    intro hsub
    have h2 : (2 : ℝ) • e = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 (hsub he_sub hne_sub)
    exact he_ne ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hprox0 : proximalMap (fun y ↦ (f y : EReal)) 1 0 = 0 := by
    have h0_mem : (0 : H) ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) 0 := by
      simpa only [smul_neg, add_neg_cancel] using convex_subdifferential (innerₗ H)
        (fun z ↦ (f z : EReal)) 0 he_sub hne_sub (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
        (by positivity) (by positivity) (by norm_num)
    exact ((eq_proximalMap_one_iff_sub_mem_subdifferential hf_poly.inGamma0).2
      (by simpa using h0_mem)).symm
  let g : H → ℝ := fun x ↦ ⟪e, x⟫ + 0
  have hg_nondiff : nondiffLocus g = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hy (hasGradientAt_affine e 0 y).differentiableAt
  refine ⟨f, g, hf_poly, isPolyhedral_affine e 0, ⟨0, h0_nondiff⟩,
    ⟨0, by rw [mem_generalizedStrip_iff, hprox0]; exact h0_nondiff⟩, hg_nondiff, ?_⟩
  rw [generalizedStrip_eq_preimage_nondiffLocus, hg_nondiff, preimage_empty]

end PolyhedralHilbert

/-! ### Finite-dimensional Lebesgue volume bounds -/

section FiniteDimensionalVolume

private lemma measure_biUnion_eq_sum_of_subset_measurable_disjoint {ι α : Type*}
    [MeasurableSpace α] (μ : Measure α) (s : Finset ι) {E M : ι → Set α}
    (hM_meas : ∀ i ∈ s, MeasurableSet (M i)) (hM_disj : (s : Set ι).PairwiseDisjoint M)
    (hEM : ∀ i ∈ s, E i ⊆ M i) :
    μ (⋃ i ∈ s, E i) = ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    let S := ⋃ i ∈ Finset.cons a t hat, E i
    have hMa : MeasurableSet (M a) := hM_meas a (Finset.mem_cons_self a t)
    have hdisj_t : ∀ i ∈ t, Disjoint (E i) (M a) := fun i hit ↦
      (hM_disj (Finset.mem_cons_of_mem hit) (Finset.mem_cons_self a t)
        (fun h ↦ hat (h ▸ hit))).mono_left (hEM i (Finset.mem_cons_of_mem hit))
    have hinter : S ∩ M a = E a := by
      ext x; simp only [S, Finset.mem_cons, mem_iUnion, mem_inter_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨a, Or.inl rfl, hx⟩, hEM a (Finset.mem_cons_self a t) hx⟩⟩
      rintro ⟨⟨i, rfl | hit, hxi⟩, hxMa⟩
      · exact hxi
      · exact (Set.disjoint_left.1 (hdisj_t i hit) hxi hxMa).elim
    have hsdiff : S \ M a = ⋃ i ∈ t, E i := by
      ext x; simp only [S, Finset.mem_cons, mem_iUnion, Set.mem_sdiff]
      refine ⟨?_, fun ⟨i, hit, hxi⟩ ↦
        ⟨⟨i, Or.inr hit, hxi⟩, Set.disjoint_left.1 (hdisj_t i hit) hxi⟩⟩
      rintro ⟨⟨i, rfl | hit, hxi⟩, hxMa⟩
      · exact (hxMa (hEM i (Finset.mem_cons_self i t) hxi)).elim
      · exact ⟨i, hit, hxi⟩
    rw [show (⋃ i ∈ Finset.cons a t hat, E i) = S from rfl, ← measure_inter_add_sdiff S hMa,
      hinter, hsdiff, Finset.sum_cons,
      ih (fun i hi ↦ hM_meas i (Finset.mem_cons_of_mem hi))
        (hM_disj.subset fun _ hi ↦ Finset.mem_cons_of_mem hi)
        (fun i hi ↦ hEM i (Finset.mem_cons_of_mem hi))]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- On a finite-dimensional real Hilbert space, `nondiffLocus f` has Lebesgue volume `0`. -/
theorem IsPolyhedral.volume_nondiffLocus_eq_zero {f : H → ℝ} (hf : IsPolyhedral f) :
    volume (nondiffLocus f) = 0 := by
  obtain ⟨𝒜, h𝒜_ne, h𝒜_sub⟩ := hf.nondiffLocus_subset_biUnion_hyperplanes
  exact measure_mono_null h𝒜_sub ((measure_biUnion_null_iff 𝒜.countable_toSet).2 fun A hA ↦
    Measure.addHaar_affineSubspace volume A (h𝒜_ne A hA))

/-- The nonexpansive unit-step proximal operator does not increase Lebesgue outer volume. -/
theorem volume_image_proximalMap_one_le {φ : H → EReal} (hφ : InGamma0 φ) (A : Set H) :
    volume (proximalMap φ 1 '' A) ≤ volume A := by
  have h := ((lipschitzWith_proximalMap_one hφ).lipschitzOnWith
    (s := A)).euclideanHausdorffMeasure_image_le (Module.finrank ℝ H)
  rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ENNReal.coe_one, one_pow, one_mul]
    at h

/-- **Volume preservation outside the generalized strip.** For any polyhedral `f : H → ℝ` and
every subset `A : Set H`,
`volume (A \ generalizedStrip f) ≤ volume (proximalMap (fun y ↦ (f y : EReal)) 1 '' A)`. -/
theorem IsPolyhedral.volume_diff_generalizedStrip_le_volume_image_proximalMap {f : H → ℝ}
    (hf : IsPolyhedral f) (A : Set H) :
    volume (A \ generalizedStrip f) ≤ volume (proximalMap (fun y ↦ (f y : EReal)) 1 '' A) := by
  obtain ⟨s, hs, hrepr, -, -, -⟩ := hf.exists_irredundant_repr
  let U (p : H × ℝ) : Set H := strictActiveCell s p
  let V (p : H × ℝ) : Set H := (fun x : H ↦ x - p.1) ⁻¹' U p
  have hU_disj : (s : Set (H × ℝ)).PairwiseDisjoint U := fun p hps q hqs hpq ↦
    Set.disjoint_left.2 fun y hyp hyq ↦ by linarith [hyp q hqs hpq.symm, hyq p hps hpq]
  have hP_on_V {p : H × ℝ} (hps : p ∈ s) {x : H} (hx : x ∈ V p) :
      proximalMap (fun y ↦ (f y : EReal)) 1 x = x - p.1 :=
    (proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hps hx x).2 (sub_add_cancel x p.1).symm
  have hV_disj : (s : Set (H × ℝ)).PairwiseDisjoint V := fun p hps q hqs hpq ↦
    Set.disjoint_left.2 fun x hxp hxq ↦ Set.disjoint_left.1 (hU_disj hps hqs hpq)
      (show proximalMap (fun y ↦ (f y : EReal)) 1 x ∈ U p by rw [hP_on_V hps hxp]; exact hxp)
      (show proximalMap (fun y ↦ (f y : EReal)) 1 x ∈ U q by rw [hP_on_V hqs hxq]; exact hxq)
  have hdecomp : A \ generalizedStrip f = ⋃ p ∈ s, A ∩ V p := by
    ext x; simp only [Set.mem_sdiff, mem_generalizedStrip_iff, Classical.not_not, mem_iUnion,
      mem_inter_iff]
    refine ⟨?_, fun ⟨p, hps, hxA, hxV⟩ ↦ ⟨hxA, by
      rw [hP_on_V hps hxV]
      exact (eventuallyEq_and_hasGradientAt_of_mem_strictActiveCell hs hrepr hps
        hxV).2.differentiableAt⟩⟩
    rintro ⟨hxA, hdiff⟩
    obtain ⟨p, hps, hy_cell⟩ := exists_mem_strictActiveCell_of_subsingleton hs hrepr
      (subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (f z : EReal))
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hdiff))
    have hsub_eq : x - p.1 = proximalMap (fun y ↦ (f y : EReal)) 1 x :=
      sub_eq_of_eq_add ((proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hps hy_cell x).1 rfl)
    exact ⟨p, hps, hxA, by simp only [V, mem_preimage]; rwa [hsub_eq]⟩
  have hvol_trans (p : H × ℝ) (hps : p ∈ s) :
      volume (A ∩ V p) = volume (proximalMap (fun y ↦ (f y : EReal)) 1 '' (A ∩ V p)) := by
    rw [image_congr (s := A ∩ V p) fun x hx ↦ hP_on_V hps hx.2]
    simp only [sub_eq_add_neg, image_add_right, neg_neg, measure_preimage_add_right]
  have hV_sum := measure_biUnion_eq_sum_of_subset_measurable_disjoint volume s
    (E := fun p ↦ A ∩ V p) (M := V)
    (fun p _ ↦ ((isOpen_strictActiveCell s p).preimage
      (continuous_id.sub continuous_const)).measurableSet)
    hV_disj (fun _ _ ↦ inter_subset_right)
  have hU_sum := measure_biUnion_eq_sum_of_subset_measurable_disjoint volume s
    (E := fun p ↦ proximalMap (fun y ↦ (f y : EReal)) 1 '' (A ∩ V p)) (M := U)
    (fun p _ ↦ (isOpen_strictActiveCell s p).measurableSet) hU_disj
    fun p hps _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ (hP_on_V hps hx.2).symm ▸ hx.2
  rw [hdecomp, hV_sum, Finset.sum_congr rfl hvol_trans, ← hU_sum]
  exact measure_mono (iUnion₂_subset fun _ _ ↦ image_mono inter_subset_left)

/-- **Annular Lebesgue volume bound for a generalized strip.** For polyhedral `f : H → ℝ`,
`L := PaperLib.Metric.lipSeminorm f`, and `R : ℝ`,
`volume (generalizedStrip f ∩ Metric.ball 0 R) ≤
  volume (Metric.ball 0 (R + 2 * L)) - volume (Metric.ball 0 (R + L))`. -/
theorem IsPolyhedral.volume_generalizedStrip_inter_ball_le {f : H → ℝ} (hf : IsPolyhedral f)
    (R : ℝ) :
    volume (generalizedStrip f ∩ Metric.ball (0 : H) R) ≤
      volume (Metric.ball (0 : H) (R + 2 * PaperLib.Metric.lipSeminorm f)) -
        volume (Metric.ball (0 : H) (R + PaperLib.Metric.lipSeminorm f)) := by
  set L := PaperLib.Metric.lipSeminorm f; have hL : 0 ≤ L := PaperLib.Metric.lipSeminorm_nonneg f
  set E := generalizedStrip f ∩ Metric.ball (0 : H) R
  set B := Metric.ball (0 : H) (R + 2 * L)
  have hE_meas : MeasurableSet E :=
    hf.isClosed_generalizedStrip.measurableSet.inter measurableSet_ball
  have hpart : volume E + volume (B \ E) = volume B := by
    have hEB : B ∩ E = E :=
      inter_eq_right.2 (inter_subset_right.trans (Metric.ball_subset_ball (by linarith)))
    have hm := measure_inter_add_sdiff (μ := volume) B hE_meas; rwa [hEB] at hm
  have hBE_ne_top : volume (B \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
  have hcover : Metric.ball (0 : H) (R + L) \ nondiffLocus f ⊆
      proximalMap (fun y ↦ (f y : EReal)) 1 '' (B \ E) := by
    rintro y ⟨hy_ball, hy_diff⟩; rw [mem_nondiffLocus_iff, Classical.not_not] at hy_diff
    obtain ⟨s, hs, hrepr, -, -, hlip_s⟩ := hf.exists_irredundant_repr
    obtain ⟨p, hps, hy_cell⟩ := exists_mem_strictActiveCell_of_subsingleton hs hrepr
      (subsingleton_subdifferential_of_differentiableAt (f := fun z ↦ (f z : EReal))
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hy_diff))
    set x := y + p.1
    have hPx : proximalMap (fun y ↦ (f y : EReal)) 1 x = y :=
      (proximalMap_eq_iff_of_mem_strictActiveCell hs hrepr hps hy_cell x).2 rfl
    have hxB : x ∈ B := by
      rw [Metric.mem_ball, dist_zero_right] at hy_ball ⊢
      exact (norm_add_le y p.1).trans_lt ((add_lt_add_of_lt_of_le hy_ball (hlip_s p hps)).trans_eq
        (by ring))
    refine ⟨x, ⟨hxB, fun hxE ↦ ?_⟩, hPx⟩
    have hx_strip : x ∈ generalizedStrip f := hxE.1
    rw [mem_generalizedStrip_iff, hPx] at hx_strip; exact hx_strip hy_diff
  have hball_le : volume (Metric.ball (0 : H) (R + L)) ≤ volume (B \ E) :=
    (measure_sdiff_null hf.volume_nondiffLocus_eq_zero).symm.trans_le
      ((measure_mono hcover).trans (volume_image_proximalMap_one_le hf.inGamma0 (B \ E)))
  calc volume E = (volume E + volume (B \ E)) - volume (B \ E) :=
        (ENNReal.add_sub_cancel_right hBE_ne_top).symm
    _ = volume B - volume (B \ E) := by rw [hpart]
    _ ≤ volume B - volume (Metric.ball (0 : H) (R + L)) := tsub_le_tsub_left hball_le (volume B)

end FiniteDimensionalVolume

end TauCeti

end

end
