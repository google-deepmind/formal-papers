/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Nesterov Smoothing via Fenchel–Moreau Duality and Moreau Envelopes

Coordinate-free Hilbert-space theory of Nesterov's quadratic smoothing `Optimization.nesterovSmooth`
for a real-valued convex function `h : H → ℝ` with smoothing parameter `μ > 0`, defined via
Legendre–Fenchel biconjugation with quadratic dual regularization:

`h_μ(y) := ((h⋆ + (μ / 2) ‖·‖²)⋆ y).toReal`.

Bridging to `TauCeti.moreauEnvelope` and `TauCeti.proximalMap` via Moreau's envelope decomposition
(`TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate`) and Fenchel–Moreau biconjugation
(`TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ`) yields all six canonical properties of
Nesterov smoothing (convexity, Fréchet differentiability with `μ⁻¹`-Lipschitz gradient, unique dual
maximizer attainment, uniform approximation bounds `0 ≤ h - h_μ ≤ (μ / 2) C_h²`, `C_h`-Lipschitz
continuity, proximal attainment, monotonicity and `((μ₁ - μ₂) / 2) C_h²` parameter stability, and
`(μ₁ / μ₂ - 1) C_h` gradient sensitivity), exact proximal step coupling for `prox_{β⁻¹ h_μ}`,
extended Moreau decompositions, and nontrivial positive and sharpness witnesses on `ℝ`.

## Main declarations

* `Optimization.nesterovSmooth`, `Optimization.nesterovSmooth_def`,
  `Optimization.nesterovSmooth_eq_iSup`: Fenchel–Moreau definition and supremum formula.
* `Optimization.norm_le_of_mem_subdifferential_of_lipschitz`,
  `Optimization.norm_le_of_fenchelConjugate_ne_top_of_lipschitz`: Lipschitz dual norm bounds.
* `Optimization.extended_moreau_decomposition`, `Optimization.moreau_decomposition_real`,
  `Optimization.nesterovSmooth_eq_moreauEnvelope`, `Optimization.fenchelConjugate_nesterovSmooth`:
  Moreau decompositions and exact bridge between `nesterovSmooth` and `TauCeti.moreauEnvelope`.
* `Optimization.convexOn_nesterovSmooth`, `Optimization.hasGradientAt_nesterovSmooth`,
  `Optimization.gradient_nesterovSmooth`, `Optimization.differentiable_nesterovSmooth`,
  `Optimization.lipschitzWith_gradient_nesterovSmooth`,
  `Optimization.isMaxOn_nesterovSmooth_conj_iff_eq_gradient`: smoothness, convexity, and dual
  maximizer characterization.
* `Optimization.nesterovSmooth_le`, `Optimization.sub_nesterovSmooth_nonneg`,
  `Optimization.sub_nesterovSmooth_le`, `Optimization.norm_gradient_nesterovSmooth_le`,
  `Optimization.abs_nesterovSmooth_sub_le`, `Optimization.lipschitzWith_nesterovSmooth`,
  `Optimization.nesterovSmooth_eq_proximalMap`, `Optimization.nesterovSmooth_le_nesterovSmooth`,
  `Optimization.nesterovSmooth_sub_nesterovSmooth_le`,
  `Optimization.norm_gradient_nesterovSmooth_sub_le`: uniform bounds, Lipschitz continuity,
  proximal representation, and smoothing-parameter sensitivity.
* `Optimization.proximalMap_nesterovSmooth_eq`,
  `Optimization.smul_sub_proximalMap_nesterovSmooth_mem_subdifferential`,
  `Optimization.norm_proximalMap_nesterovSmooth_sub_le`: proximal-step identities and error bound.
* `Optimization.nesterovSmooth_abs_one_two`, `Optimization.nesterovSmooth_abs_positive_witness`,
  `Optimization.nesterovSmooth_abs_one_zero`, `Optimization.nesterovSmooth_abs_sharpness_witness`:
  positive and sharpness witnesses for `abs` on `ℝ`.

## References

* Ganzhao Yuan, *ADMM for Structured Fractional Minimization*, arXiv:2411.07496 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Optimization

/-! ### Definition and Lipschitz dual bounds (without completeness) -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nesterov's quadratic smoothing of `h : H → ℝ` with parameter `μ : ℝ`, defined via
Legendre–Fenchel conjugation of `h⋆ + (μ / 2) ‖·‖²` and evaluated as a real representative. -/
def nesterovSmooth (h : H → ℝ) (μ : ℝ) (y : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H)
    (fun v : H ↦ TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v +
      ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) y).toReal

/-- Definitional unfolding of `Optimization.nesterovSmooth`. -/
theorem nesterovSmooth_def (h : H → ℝ) (μ : ℝ) (y : H) :
    nesterovSmooth h μ y =
      (TauCeti.fenchelConjugate (innerₗ H)
        (fun v : H ↦ TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v +
          ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) y).toReal :=
  rfl

/-- Supremum formula for `Optimization.nesterovSmooth` in `EReal`:
`nesterovSmooth h μ y = (⨆ v : H, ((⟪y, v⟫_ℝ : EReal) - h⋆ v - (μ / 2 * ‖v‖² : EReal))).toReal`.
-/
theorem nesterovSmooth_eq_iSup (h : H → ℝ) (μ : ℝ) (y : H) :
    nesterovSmooth h μ y =
      (⨆ v : H, ((⟪y, v⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v -
        ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal))).toReal := by
  rw [nesterovSmooth_def, TauCeti.fenchelConjugate_apply]
  congr 1
  refine iSup_congr fun v ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm v y, EReal.coe_sub_add_coe]

/-- Any subgradient `v ∈ ∂h(z)` of a globally `C_h`-Lipschitz function `h : H → ℝ` (`0 ≤ C_h`)
satisfies `‖v‖ ≤ C_h`. -/
theorem norm_le_of_mem_subdifferential_of_lipschitz {h : H → ℝ} {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {z v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) z) :
    ‖v‖ ≤ C_h := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · exact hv0 ▸ hC
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).1 hv (z + v)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hbd := hlip (z + v) z
  rw [add_sub_cancel_left] at hbd
  have hsq : ‖v‖ * ‖v‖ ≤ C_h * ‖v‖ := by
    linarith [sq (‖v‖), (le_abs_self (h (z + v) - h z)).trans hbd]
  exact le_of_mul_le_mul_right hsq hv_pos

/-- Every point `v : H` in the effective domain of `h⋆` for a globally `C_h`-Lipschitz function
`h : H → ℝ` (`0 ≤ C_h`) satisfies `‖v‖ ≤ C_h`. -/
theorem norm_le_of_fenchelConjugate_ne_top_of_lipschitz {h : H → ℝ} {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {v : H}
    (hv : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v ≠ ⊤) :
    ‖v‖ ≤ C_h := by
  by_contra! hgt
  have hv_pos : 0 < ‖v‖ := hC.trans_lt hgt
  have hden : 0 < ‖v‖ * (‖v‖ - C_h) := mul_pos hv_pos (sub_pos.2 hgt)
  set r : ℝ := (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v).toReal
  have hr : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v = (r : EReal) :=
    (EReal.coe_toReal hv (TauCeti.fenchelConjugate_ne_bot (innerₗ H)
      (x := 0) (EReal.coe_ne_top (h 0)) v)).symm
  set t : ℝ := (|r + h 0| + 1) / (‖v‖ * (‖v‖ - C_h))
  have ht : 0 < t := div_pos (by positivity) hden
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) (t • v) v
  rw [hr, innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
  have hlip0 := hlip (t • v) 0
  rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le] at hlip0
  have hle : h (t • v) ≤ h 0 + C_h * (t * ‖v‖) := by
    linarith [(le_abs_self (h (t • v) - h 0)).trans hlip0]
  have hmul : t * (‖v‖ * (‖v‖ - C_h)) = |r + h 0| + 1 := div_mul_cancel₀ _ hden.ne'
  nlinarith [le_abs_self (r + h 0)]

end InnerProductSpace

/-! ### Private EReal and convex-analysis helpers -/

section PrivateHelpers

private lemma le_coe_sub_iff_le_coe_sub {r : ℝ} {a b : EReal} :
    a ≤ (r : EReal) - b ↔ b ≤ (r : EReal) - a := by
  induction a <;> induction b <;>
    simp [← EReal.coe_sub, le_sub_iff_add_le, add_comm]

private lemma coe_sub_le_coe_sub_iff {r : ℝ} {a b : EReal} :
    (r : EReal) - b ≤ (r : EReal) - a ↔ a ≤ b := by
  induction a with
  | bot => simp
  | top =>
    induction b with
    | bot => simp
    | top => simp
    | coe t => simp [← EReal.coe_sub]
  | coe s =>
    induction b with
    | bot => simp [← EReal.coe_sub]
    | top => simp
    | coe t => simp only [← EReal.coe_sub, EReal.coe_le_coe_iff, sub_le_sub_iff_left]

private lemma coe_sub_iSup_ereal {ι : Sort*} (r : ℝ) (g : ι → EReal) :
    (r : EReal) - (⨆ v, g v) = ⨅ v, ((r : EReal) - g v) := by
  refine le_antisymm (le_iInf fun v ↦ EReal.sub_le_sub le_rfl (le_iSup g v)) ?_
  rw [le_coe_sub_iff_le_coe_sub]
  refine iSup_le fun v ↦ ?_
  rw [← le_coe_sub_iff_le_coe_sub]
  exact iInf_le (fun w ↦ (r : EReal) - g w) v

private lemma coe_sub_conj_term_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} (hμ : μ ≠ 0) (y v : H) (a : EReal) :
    ((‖y‖ ^ 2 / (2 * μ) : ℝ) : EReal) -
        ((⟪y, v⟫_ℝ : EReal) - a - ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) =
      a + ((‖μ⁻¹ • y - v‖ ^ 2 / (2 * μ⁻¹) : ℝ) : EReal) := by
  induction a with
  | bot => rw [EReal.coe_sub_bot, EReal.top_sub_coe, EReal.sub_top, EReal.bot_add]
  | top => simp
  | coe r =>
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left]
    field_simp
    ring

private lemma norm_convex_combo_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma convex_epigraph_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) :
    Convex ℝ {p : H × ℝ | ((h p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have hset : {p : H × ℝ | ((h p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : H × ℝ | p.1 ∈ Set.univ ∧ h p.1 ≤ p.2} := by
    ext p; simp
  rw [hset]
  exact convexOn_iff_convex_epigraph.1 hconv

private lemma lsc_coe {H : Type*} [NormedAddCommGroup H] {h : H → ℝ} (hcont : Continuous h) :
    LowerSemicontinuous (fun z : H ↦ (h z : EReal)) :=
  (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

private lemma continuous_of_lipschitz {H : Type*} [NormedAddCommGroup H] {h : H → ℝ} {C_h : ℝ}
    (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) : Continuous h := by
  refine (LipschitzWith.of_dist_le_mul (K := C_h.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal C_h hC, Real.dist_eq, dist_eq_norm]
  exact hlip x y

private lemma lsc_ereal_add_continuous {H : Type*} [TopologicalSpace H] {f : H → EReal}
    {g : H → ℝ} (hf_bot : ∀ x, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hg_cont : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  induction a with
  | bot =>
    have hset : {x : H | (⊥ : EReal) < f x + (g x : EReal)} = Set.univ := by
      ext x; simp [bot_lt_iff_ne_bot, hf_bot x]
    rw [show (fun x ↦ f x + (g x : EReal)) ⁻¹' Ioi ⊥ =
      {x : H | (⊥ : EReal) < f x + (g x : EReal)} from rfl, hset]
    exact isOpen_univ
  | top =>
    have hset : {x : H | (⊤ : EReal) < f x + (g x : EReal)} = ∅ := by ext x; simp [not_top_lt]
    rw [show (fun x ↦ f x + (g x : EReal)) ⁻¹' Ioi ⊤ =
      {x : H | (⊤ : EReal) < f x + (g x : EReal)} from rfl, hset]
    exact isOpen_empty
  | coe t =>
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    simp only [Set.mem_preimage, Set.mem_Ioi] at hx₀
    have hfx₀ : ((t - g x₀ : ℝ) : EReal) < f x₀ := by
      induction hval : f x₀ with
      | bot => exact absurd hval (hf_bot x₀)
      | top => exact EReal.coe_lt_top _
      | coe r =>
        rw [hval, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx₀
        rw [EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨s, hs_gt, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hfx₀
    have hs_real : t - g x₀ < s := EReal.coe_lt_coe_iff.1 hs_gt
    set ε : ℝ := (s - (t - g x₀)) / 2
    have hε_eq : ε = (s - (t - g x₀)) / 2 := rfl
    have hε : 0 < ε := by rw [hε_eq]; linarith
    have hf_nhds : {x : H | ((t - g x₀ + ε : ℝ) : EReal) < f x} ∈ 𝓝 x₀ :=
      (hf_lsc.isOpen_preimage ((t - g x₀ + ε : ℝ) : EReal)).mem_nhds
        ((EReal.coe_lt_coe_iff.2 (by rw [hε_eq]; linarith)).trans hs_lt)
    have hg_nhds : {x : H | g x₀ - ε < g x} ∈ 𝓝 x₀ :=
      (isOpen_Ioi.preimage hg_cont).mem_nhds (by change g x₀ - ε < g x₀; linarith)
    filter_upwards [hf_nhds, hg_nhds] with x hfx hgx
    simp only [Set.mem_preimage, Set.mem_Ioi] at hfx hgx ⊢
    induction hfx_val : f x with
    | bot => exact absurd hfx_val (hf_bot x)
    | top => simp
    | coe r =>
      rw [hfx_val, EReal.coe_lt_coe_iff] at hfx
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

private lemma fenchelConjugate_coe_regularity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) :
    TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))) ∧
      Convex ℝ {p : H × ℝ |
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) p.1 ≤ p.2} ∧
      LowerSemicontinuous (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))) :=
  ⟨TauCeti.isProper_fenchelConjugate_innerₗ (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont),
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) _,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _⟩

private lemma moreauYosida_fenchelConjugate_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (y : H) :
    TauCeti.moreauYosida (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)))
        (μ.toNNReal)⁻¹ (μ⁻¹ • y) =
      ((‖y‖ ^ 2 / (2 * μ) : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ H)
          (fun v : H ↦ TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v +
            ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) y := by
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hτ_inv : ((μ.toNNReal⁻¹ : ℝ≥0) : ℝ) = μ⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal μ hμ.le]
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.fenchelConjugate_apply, coe_sub_iSup_ereal]
  refine iInf_congr fun v ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (inv_pos.2 hτ), dist_eq_norm, hτ_inv,
    innerₗ_apply_apply, real_inner_comm y v, EReal.coe_sub_add_coe,
    coe_sub_conj_term_eq hμ.ne' y v _]

private lemma toReal_fenchelConjugate_add_quad_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    ((nesterovSmooth h μ y : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ H)
        (fun v : H ↦ TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v +
          ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) y := by
  let φStar := TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))
  have hτ_inv : 0 < (μ.toNNReal)⁻¹ := inv_pos.2 (Real.toNNReal_pos.2 hμ)
  obtain ⟨hconj_prop, hconj_conv, hconj_lsc⟩ := fenchelConjugate_coe_regularity hconv hcont
  have hmy := moreauYosida_fenchelConjugate_eq (h := h) hμ y
  have hbot : TauCeti.moreauYosida φStar (μ.toNNReal)⁻¹ (μ⁻¹ • y) ≠ ⊥ :=
    TauCeti.moreauYosida_ne_bot_of_isProper hconj_prop hconj_conv hconj_lsc hτ_inv _
  have htop : TauCeti.moreauYosida φStar (μ.toNNReal)⁻¹ (μ⁻¹ • y) ≠ ⊤ :=
    TauCeti.moreauYosida_ne_top_of_isProper hconj_prop hτ_inv _
  set S : EReal := TauCeti.fenchelConjugate (innerₗ H)
    (fun v : H ↦ φStar v + ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal)) y
  have hS_bot : S ≠ ⊥ := fun hS ↦ by rw [hS, EReal.coe_sub_bot] at hmy; exact htop hmy
  have hS_top : S ≠ ⊤ := fun hS ↦ by rw [hS, EReal.sub_top] at hmy; exact hbot hmy
  rw [nesterovSmooth_def]
  exact EReal.coe_toReal hS_top hS_bot

private lemma eq_gradient_of_mem_subdifferential_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x g w : H}
    (hg : HasGradientAt f g x)
    (hw : w ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) : w = g := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 hw
  have hinner : ∀ d : H, ⟪g - w, d⟫_ℝ = 0 := fun d ↦ by
    let ψ : ℝ → ℝ := fun t ↦ f (x + t • d) - t * ⟪w, d⟫_ℝ
    have hmin : IsLocalMin ψ 0 := Eventually.of_forall fun t ↦ by
      have hst := hsub (x + t • d)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left,
        real_inner_comm w d] at hst
      simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero]
      linarith
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • d) := by
      simpa using hg.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g, d⟫_ℝ 0 :=
      (hfd.comp_hasDerivAt 0 hline).congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
    have h2 : HasDerivAt (fun t : ℝ ↦ t * ⟪w, d⟫_ℝ) ⟪w, d⟫_ℝ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪w, d⟫_ℝ
    have h0 := hmin.hasDerivAt_eq_zero (h1.sub h2)
    rw [inner_sub_left]
    linarith
  have hnorm : ‖g - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hinner (g - w)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm))).symm

end PrivateHelpers

/-! ### Moreau decompositions and bridge to the Moreau envelope -/

section MoreauBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Extended Moreau proximal decomposition** for a proper, convex, lower semicontinuous
extended-real functional `φ : H → EReal` and arbitrary step size `μ > 0`. -/
theorem extended_moreau_decomposition {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {μ : ℝ} (hμ : 0 < μ) (b : H) :
    b = TauCeti.proximalMap φ μ.toNNReal b +
      μ • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) (μ⁻¹).toNNReal (μ⁻¹ • b) := by
  have h := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc
    (Real.toNNReal_pos.2 hμ) b
  rwa [Real.coe_toNNReal μ hμ.le, ← Real.toNNReal_inv] at h

/-- **Extended Moreau proximal decomposition** specialized to a convex continuous real-valued
function `h : H → ℝ` and `μ > 0`. -/
theorem moreau_decomposition_real {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (b : H) :
    b = TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal b +
      μ • TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))) (μ⁻¹).toNNReal (μ⁻¹ • b) :=
  extended_moreau_decomposition (TauCeti.isProper_coe h) (convex_epigraph_coe hconv)
    (lsc_coe hcont) hμ b

/-- **Bridge between Nesterov smoothing and the Moreau–Yosida envelope.** For convex continuous
`h : H → ℝ` and `μ > 0`, `nesterovSmooth h μ y` equals
`TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ.toNNReal y`. -/
theorem nesterovSmooth_eq_moreauEnvelope {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    nesterovSmooth h μ y = TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ.toNNReal y := by
  let φStar := TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  obtain ⟨hconj_prop, hconj_conv, hconj_lsc⟩ := fenchelConjugate_coe_regularity hconv hcont
  have hdecomp := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate
    (TauCeti.isProper_coe h) (convex_epigraph_coe hconv) (lsc_coe hcont) hτ y
  rw [Real.coe_toNNReal μ hμ.le] at hdecomp
  have hmy : ((TauCeti.moreauEnvelope φStar (μ.toNNReal)⁻¹ (μ⁻¹ • y) : ℝ) : EReal) =
      ((‖y‖ ^ 2 / (2 * μ) : ℝ) : EReal) - ((nesterovSmooth h μ y : ℝ) : EReal) := by
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hconj_prop hconj_conv hconj_lsc (inv_pos.2 hτ),
      toReal_fenchelConjugate_add_quad_eq hconv hcont hμ y]
    exact moreauYosida_fenchelConjugate_eq (h := h) hμ y
  rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at hmy
  linarith

/-- The Legendre–Fenchel conjugate of the Nesterov smoothing `nesterovSmooth h μ` recovers the
quadratically regularized conjugate `h⋆(v) + (μ / 2) ‖v‖²`. -/
theorem fenchelConjugate_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (v : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (nesterovSmooth h μ y : EReal)) v =
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) v +
        ((μ / 2 * ‖v‖ ^ 2 : ℝ) : EReal) := by
  let φ : H → EReal := fun z ↦ (h z : EReal)
  let φStar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) φ
  let ψ : H → EReal := fun w ↦ φStar w + ((μ / 2 * ‖w‖ ^ 2 : ℝ) : EReal)
  have h_eq : (fun y ↦ (nesterovSmooth h μ y : EReal)) = TauCeti.fenchelConjugate (innerₗ H) ψ :=
    funext fun y ↦ toReal_fenchelConjugate_add_quad_eq hconv hcont hμ y
  obtain ⟨hconj_prop, hconj_conv, hconj_lsc⟩ := fenchelConjugate_coe_regularity hconv hcont
  have hψ_bot : ∀ w : H, ψ w ≠ ⊥ := fun w hbot ↦ by
    rw [EReal.add_eq_bot_iff] at hbot
    exact hbot.elim (hconj_prop.ne_bot w) (EReal.coe_ne_bot _)
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ψ] at hp₁ hp₂ ⊢
    have hp₁_top : φStar p₁.1 ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe] at hp₁
      exact EReal.coe_ne_top p₁.2 (top_le_iff.1 hp₁)
    have hp₂_top : φStar p₂.1 ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe] at hp₂
      exact EReal.coe_ne_top p₂.2 (top_le_iff.1 hp₂)
    have hcomb1 := TauCeti.le_coe_of_convex_epigraph hconj_conv hp₁_top hp₂_top ha hb hab
    have hcomb2 : μ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤
        a * (μ / 2 * ‖p₁.1‖ ^ 2) + b * (μ / 2 * ‖p₂.1‖ ^ 2) := by
      rw [norm_convex_combo_sq p₁.1 p₂.1 ha hb hab]
      have h_nonneg : 0 ≤ (μ / 2) * (a * b * ‖p₁.1 - p₂.1‖ ^ 2) := by positivity
      linarith
    have hp₁' : (φStar p₁.1).toReal + μ / 2 * ‖p₁.1‖ ^ 2 ≤ p₁.2 := by
      rwa [← EReal.coe_toReal hp₁_top (hconj_prop.ne_bot p₁.1), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hp₁
    have hp₂' : (φStar p₂.1).toReal + μ / 2 * ‖p₂.1‖ ^ 2 ≤ p₂.2 := by
      rwa [← EReal.coe_toReal hp₂_top (hconj_prop.ne_bot p₂.1), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hp₂
    have hle_real : ((a * (φStar p₁.1).toReal + b * (φStar p₂.1).toReal : ℝ) : EReal) +
        ((μ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
        ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [mul_le_mul_of_nonneg_left hp₁' ha, mul_le_mul_of_nonneg_left hp₂' hb]
    exact (add_le_add hcomb1 le_rfl).trans hle_real
  have hψ_lsc : LowerSemicontinuous ψ :=
    lsc_ereal_add_continuous hconj_prop.ne_bot hconj_lsc
      (continuous_const.mul (continuous_norm.pow 2))
  rw [h_eq]
  exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hψ_conv hψ_lsc hψ_bot) v

end MoreauBridge

/-! ### Six canonical properties of Nesterov smoothing -/

section Properties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **(a.1) Convexity of Nesterov smoothing.** For convex continuous `h : H → ℝ` and `μ > 0`,
`nesterovSmooth h μ` is convex on `Set.univ`. -/
theorem convexOn_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (nesterovSmooth h μ) := by
  have hfun : nesterovSmooth h μ = TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ.toNNReal :=
    funext fun y ↦ nesterovSmooth_eq_moreauEnvelope hconv hcont hμ y
  rw [hfun]
  exact TauCeti.convexOn_moreauEnvelope (TauCeti.isProper_coe h) (convex_epigraph_coe hconv)
    (lsc_coe hcont) (Real.toNNReal_pos.2 hμ)

/-- **(a.2) Fréchet differentiability and gradient formula.** For convex continuous `h : H → ℝ` and
`μ > 0`, `nesterovSmooth h μ` has Fréchet gradient `μ⁻¹ • (y - prox_{μ h}(y))` at every `y : H`. -/
theorem hasGradientAt_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    HasGradientAt (nesterovSmooth h μ)
      (μ⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y)) y := by
  have hfun : nesterovSmooth h μ = TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ.toNNReal :=
    funext fun z ↦ nesterovSmooth_eq_moreauEnvelope hconv hcont hμ z
  have hg := TauCeti.hasGradientAt_moreauEnvelope (TauCeti.isProper_coe h)
    (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) y
  rw [Real.coe_toNNReal μ hμ.le] at hg
  rwa [hfun]

/-- **(a.3) Explicit gradient identity.** For convex continuous `h : H → ℝ` and `μ > 0`,
`∇ (nesterovSmooth h μ) y = μ⁻¹ • (y - prox_{μ h}(y))`. -/
theorem gradient_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    ∇ (nesterovSmooth h μ) y =
      μ⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y) :=
  (hasGradientAt_nesterovSmooth hconv hcont hμ y).gradient

/-- Global Fréchet differentiability of `nesterovSmooth h μ` for convex continuous `h` and `μ > 0`.
-/
theorem differentiable_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) :
    Differentiable ℝ (nesterovSmooth h μ) :=
  fun y ↦ (hasGradientAt_nesterovSmooth hconv hcont hμ y).differentiableAt

/-- **(a.4) Lipschitz continuity of the gradient.** For convex continuous `h : H → ℝ` and `μ > 0`,
`∇ (nesterovSmooth h μ)` is `(μ⁻¹).toNNReal`-Lipschitz continuous on `H`. -/
theorem lipschitzWith_gradient_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (μ⁻¹).toNNReal (∇ (nesterovSmooth h μ)) := by
  have hfun : nesterovSmooth h μ = TauCeti.moreauEnvelope (fun z ↦ (h z : EReal)) μ.toNNReal :=
    funext fun z ↦ nesterovSmooth_eq_moreauEnvelope hconv hcont hμ z
  have hlip := TauCeti.lipschitzWith_gradient_moreauEnvelope (TauCeti.isProper_coe h)
    (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ)
  rwa [hfun, Real.toNNReal_inv]

/-- **(a.5) Unique dual maximizer characterization.** For convex continuous `h : H → ℝ` and `μ > 0`,
`v` maximizes `u ↦ (⟪y, u⟫_ℝ : EReal) - h⋆ u - (μ / 2 * ‖u‖² : EReal)` globally on `H` if and only
if `v = ∇ (nesterovSmooth h μ) y`. -/
theorem isMaxOn_nesterovSmooth_conj_iff_eq_gradient {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y v : H) :
    IsMaxOn (fun u : H ↦ (⟪y, u⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) u -
        ((μ / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) Set.univ v ↔
      v = ∇ (nesterovSmooth h μ) y := by
  let φStar := TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hτ_inv_coe : (((μ.toNNReal)⁻¹ : ℝ≥0) : ℝ) = μ⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal μ hμ.le]
  obtain ⟨hconj_prop, hconj_conv, hconj_lsc⟩ := fenchelConjugate_coe_regularity hconv hcont
  have hres : v ∈ TauCeti.moreauYosidaResolvent φStar (μ.toNNReal)⁻¹ (μ⁻¹ • y) ↔
      v = ∇ (nesterovSmooth h μ) y := by
    rw [← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hconj_prop hconj_conv hconj_lsc
      (inv_pos.2 hτ)]
    have hprox := TauCeti.proximalMap_fenchelConjugate_inv_smul (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) hτ y
    rw [Real.coe_toNNReal μ hμ.le] at hprox
    rw [hprox, gradient_nesterovSmooth hconv hcont hμ y]
  rw [← hres, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMaxOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [← coe_sub_le_coe_sub_iff (r := ‖y‖ ^ 2 / (2 * μ)),
    coe_sub_conj_term_eq hμ.ne' y v (φStar v), coe_sub_conj_term_eq hμ.ne' y w (φStar w),
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (inv_pos.2 hτ),
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (inv_pos.2 hτ), dist_eq_norm, dist_eq_norm,
    hτ_inv_coe]

/-- **(d) Proximal attainment representation.** For convex continuous `h : H → ℝ` and `μ > 0`,
`nesterovSmooth h μ y = h (prox_{μ h}(y)) + (1 / (2 * μ)) * ‖y - prox_{μ h}(y)‖²`. -/
theorem nesterovSmooth_eq_proximalMap {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    nesterovSmooth h μ y =
      h (TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y) +
        (1 / (2 * μ)) *
          ‖y - TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y‖ ^ 2 := by
  rw [nesterovSmooth_eq_moreauEnvelope hconv hcont hμ y,
    TauCeti.moreauEnvelope_eq_toReal_add_div (TauCeti.isProper_coe h) (convex_epigraph_coe hconv)
      (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) y,
    Real.coe_toNNReal μ hμ.le, EReal.toReal_coe]
  ring

/-- **(b.1) Lower approximation bound.** For convex continuous `h : H → ℝ` and `μ > 0`,
`nesterovSmooth h μ y ≤ h y`. -/
theorem nesterovSmooth_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h)
    {μ : ℝ} (hμ : 0 < μ) (y : H) : nesterovSmooth h μ y ≤ h y := by
  rw [nesterovSmooth_eq_moreauEnvelope hconv hcont hμ y]
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe h)
    (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) y (EReal.coe_ne_top (h y))
  simpa using hle

/-- Nonnegativity of the smoothing approximation gap `0 ≤ h y - nesterovSmooth h μ y`. -/
theorem sub_nesterovSmooth_nonneg {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) : 0 ≤ h y - nesterovSmooth h μ y :=
  sub_nonneg.2 (nesterovSmooth_le hconv hcont hμ y)

/-- **(b.2) Uniform quadratic approximation error bound.** For convex `C_h`-Lipschitz `h : H → ℝ`
(`0 ≤ C_h`) and `μ > 0`, `h y - nesterovSmooth h μ y ≤ (μ / 2) * C_h²`. -/
theorem sub_nesterovSmooth_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    h y - nesterovSmooth h μ y ≤ (μ / 2) * C_h ^ 2 := by
  have hcont := continuous_of_lipschitz hC hlip
  set p := TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal y
  have heq := nesterovSmooth_eq_proximalMap hconv hcont hμ y
  have hdiff : h y - h p ≤ C_h * ‖y - p‖ := (le_abs_self _).trans (hlip y p)
  have hsq : 0 ≤ (1 / (2 * μ)) * (‖y - p‖ - μ * C_h) ^ 2 := by positivity
  have hid : C_h * ‖y - p‖ - (1 / (2 * μ)) * ‖y - p‖ ^ 2 =
      (μ / 2) * C_h ^ 2 - (1 / (2 * μ)) * (‖y - p‖ - μ * C_h) ^ 2 := by
    field_simp
    ring
  change h y - nesterovSmooth h μ y ≤ (μ / 2) * C_h ^ 2
  linarith

/-- Uniform gradient norm bound `‖∇ (nesterovSmooth h μ) y‖ ≤ C_h` for convex `C_h`-Lipschitz
`h : H → ℝ` (`0 ≤ C_h`) and `μ > 0`. -/
theorem norm_gradient_nesterovSmooth_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) {C_h : ℝ}
    (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    ‖∇ (nesterovSmooth h μ) y‖ ≤ C_h := by
  have hcont := continuous_of_lipschitz hC hlip
  rw [gradient_nesterovSmooth hconv hcont hμ y]
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
    (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) y
  rw [Real.coe_toNNReal μ hμ.le] at hsub
  exact norm_le_of_mem_subdifferential_of_lipschitz hC hlip hsub

/-- **(c.1) `C_h`-Lipschitz continuity (metric form).** For convex `C_h`-Lipschitz `h : H → ℝ`
(`0 ≤ C_h`) and `μ > 0`, `|nesterovSmooth h μ y₁ - nesterovSmooth h μ y₂| ≤ C_h * ‖y₁ - y₂‖`. -/
theorem abs_nesterovSmooth_sub_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) {C_h : ℝ}
    (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ : ℝ} (hμ : 0 < μ)
    (y₁ y₂ : H) :
    |nesterovSmooth h μ y₁ - nesterovSmooth h μ y₂| ≤ C_h * ‖y₁ - y₂‖ := by
  have hcont := continuous_of_lipschitz hC hlip
  have h_one_side (u v : H) : nesterovSmooth h μ u - nesterovSmooth h μ v ≤ C_h * ‖u - v‖ := by
    set p := TauCeti.proximalMap (fun z ↦ (h z : EReal)) μ.toNNReal v
    have hev := TauCeti.moreauEnvelope_le_toReal_add_div (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) u
      (EReal.coe_ne_top (h (p + (u - v))))
    rw [← nesterovSmooth_eq_moreauEnvelope hconv hcont hμ u, Real.coe_toNNReal μ hμ.le,
      EReal.toReal_coe] at hev
    have hnorm : u - (p + (u - v)) = v - p := by abel
    rw [hnorm] at hev
    have hv_eq := nesterovSmooth_eq_proximalMap hconv hcont hμ v
    have hlip_u := (le_abs_self _).trans (hlip (p + (u - v)) p)
    rw [add_sub_cancel_left] at hlip_u
    have hdiv : ‖v - p‖ ^ 2 / (2 * μ) = (1 / (2 * μ)) * ‖v - p‖ ^ 2 := by ring
    change nesterovSmooth h μ u - nesterovSmooth h μ v ≤ C_h * ‖u - v‖
    linarith
  have h2 := h_one_side y₂ y₁
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, h_one_side y₁ y₂⟩

/-- **(c.2) `C_h`-Lipschitz continuity (`LipschitzWith` form).** For convex `C_h`-Lipschitz
`h : H → ℝ` (`0 ≤ C_h`) and `μ > 0`, `nesterovSmooth h μ` is `C_h.toNNReal`-Lipschitz. -/
theorem lipschitzWith_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) {C_h : ℝ}
    (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith C_h.toNNReal (nesterovSmooth h μ) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal C_h hC, Real.dist_eq, dist_eq_norm]
  exact abs_nesterovSmooth_sub_le hconv hC hlip hμ y₁ y₂

/-- **(e.1) Monotonicity in smoothing parameter.** For convex continuous `h : H → ℝ` and
`0 < μ₂ ≤ μ₁`, `nesterovSmooth h μ₁ y ≤ nesterovSmooth h μ₂ y`. -/
theorem nesterovSmooth_le_nesterovSmooth {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ₁ μ₂ : ℝ} (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (y : H) :
    nesterovSmooth h μ₁ y ≤ nesterovSmooth h μ₂ y := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  rw [nesterovSmooth_eq_moreauEnvelope hconv hcont hμ₁ y,
    nesterovSmooth_eq_moreauEnvelope hconv hcont hμ₂ y]
  have hle_nn : μ₂.toNNReal ≤ μ₁.toNNReal := Real.toNNReal_le_toNNReal hμ
  have hmy := TauCeti.antitone_moreauYosida (fun z ↦ (h z : EReal)) y hle_nn
  dsimp only at hmy
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ₁),
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ₂),
    EReal.coe_le_coe_iff] at hmy
  exact hmy

private lemma nesterovSmooth_eq_conj_eval_at_gradient {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) (∇ (nesterovSmooth h μ) y) ≠ ⊤ ∧
      nesterovSmooth h μ y =
        ⟪y, ∇ (nesterovSmooth h μ) y⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))
            (∇ (nesterovSmooth h μ) y)).toReal -
          (μ / 2) * ‖∇ (nesterovSmooth h μ) y‖ ^ 2 := by
  let φ : H → EReal := fun z ↦ (h z : EReal)
  let p := TauCeti.proximalMap φ μ.toNNReal y
  let g := ∇ (nesterovSmooth h μ) y
  have hg_eq : g = μ⁻¹ • (y - p) := gradient_nesterovSmooth hconv hcont hμ y
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
    (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) y
  rw [Real.coe_toNNReal μ hμ.le, ← hg_eq] at hsub
  refine ⟨TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hsub, ?_⟩
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub
  rw [innerₗ_apply_apply, EReal.toReal_coe] at hfy
  have hfy_rw : (TauCeti.fenchelConjugate (innerₗ H) φ g).toReal = ⟪p, g⟫_ℝ - h p := by
    change h p + (TauCeti.fenchelConjugate (innerₗ H) φ g).toReal = ⟪p, g⟫_ℝ at hfy
    linarith
  have h_env := nesterovSmooth_eq_proximalMap hconv hcont hμ y
  change nesterovSmooth h μ y = h p + (1 / (2 * μ)) * ‖y - p‖ ^ 2 at h_env
  have hsub_inner : ⟪y, g⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) φ g).toReal -
      (μ / 2) * ‖g‖ ^ 2 =
      h p + ⟪y - p, μ⁻¹ • (y - p)⟫_ℝ - (μ / 2) * ‖μ⁻¹ • (y - p)‖ ^ 2 := by
    rw [hfy_rw, inner_sub_left, hg_eq]
    ring
  rw [h_env, hsub_inner, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]
  field_simp
  ring

/-- **(e.2) Continuity in the smoothing parameter.** For convex `C_h`-Lipschitz `h : H → ℝ`
(`0 ≤ C_h`) and `0 < μ₂ ≤ μ₁`,
`nesterovSmooth h μ₂ y - nesterovSmooth h μ₁ y ≤ ((μ₁ - μ₂) / 2) * C_h²`. -/
theorem nesterovSmooth_sub_nesterovSmooth_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ₁ μ₂ : ℝ}
    (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (y : H) :
    nesterovSmooth h μ₂ y - nesterovSmooth h μ₁ y ≤ ((μ₁ - μ₂) / 2) * C_h ^ 2 := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  have hcont := continuous_of_lipschitz hC hlip
  let φ : H → EReal := fun z ↦ (h z : EReal)
  let g₂ := ∇ (nesterovSmooth h μ₂) y
  obtain ⟨hg₂_top, h₂_eq⟩ := nesterovSmooth_eq_conj_eval_at_gradient hconv hcont hμ₂ y
  have h₁_ge : ((⟪y, g₂⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) φ g₂).toReal -
      (μ₁ / 2) * ‖g₂‖ ^ 2 : ℝ) : EReal) ≤ ((nesterovSmooth h μ₁ y : ℝ) : EReal) := by
    rw [toReal_fenchelConjugate_add_quad_eq hconv hcont hμ₁ y]
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun v : H ↦ TauCeti.fenchelConjugate (innerₗ H) φ v + ((μ₁ / 2 * ‖v‖ ^ 2 : ℝ) : EReal))
      g₂ y
    rw [← EReal.coe_toReal hg₂_top (TauCeti.fenchelConjugate_ne_bot (innerₗ H) (x := 0)
      (EReal.coe_ne_top (h 0)) g₂), innerₗ_apply_apply, real_inner_comm y g₂,
      ← EReal.coe_add, ← EReal.coe_sub] at hfy
    simpa [sub_sub, mul_assoc] using hfy
  rw [EReal.coe_le_coe_iff] at h₁_ge
  have hg₂_norm : ‖g₂‖ ≤ C_h := norm_gradient_nesterovSmooth_le hconv hC hlip hμ₂ y
  have hg₂_sq : ‖g₂‖ ^ 2 ≤ C_h ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg g₂) hg₂_norm 2
  have hdiff_mu : 0 ≤ (μ₁ - μ₂) / 2 := by linarith
  have hgap : nesterovSmooth h μ₂ y - nesterovSmooth h μ₁ y ≤ ((μ₁ - μ₂) / 2) * ‖g₂‖ ^ 2 := by
    linarith
  exact hgap.trans (mul_le_mul_of_nonneg_left hg₂_sq hdiff_mu)

/-- **(f) Gradient sensitivity in the smoothing parameter.** For convex `C_h`-Lipschitz `h : H → ℝ`
(`0 ≤ C_h`) and `0 < μ₂ ≤ μ₁`,
`‖∇ (nesterovSmooth h μ₂) y - ∇ (nesterovSmooth h μ₁) y‖ ≤ (μ₁ / μ₂ - 1) * C_h`. -/
theorem norm_gradient_nesterovSmooth_sub_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {μ₁ μ₂ : ℝ}
    (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (y : H) :
    ‖∇ (nesterovSmooth h μ₂) y - ∇ (nesterovSmooth h μ₁) y‖ ≤ (μ₁ / μ₂ - 1) * C_h := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  have hcont := continuous_of_lipschitz hC hlip
  let φ : H → EReal := fun z ↦ (h z : EReal)
  let p₁ := TauCeti.proximalMap φ μ₁.toNNReal y
  let p₂ := TauCeti.proximalMap φ μ₂.toNNReal y
  let g₁ := ∇ (nesterovSmooth h μ₁) y
  let g₂ := ∇ (nesterovSmooth h μ₂) y
  have hg₁_eq : g₁ = μ₁⁻¹ • (y - p₁) := gradient_nesterovSmooth hconv hcont hμ₁ y
  have hg₂_eq : g₂ = μ₂⁻¹ • (y - p₂) := gradient_nesterovSmooth hconv hcont hμ₂ y
  have hp₁_sub : g₁ ∈ TauCeti.subdifferential (innerₗ H) φ p₁ := by
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ₁) y
    rwa [Real.coe_toNNReal μ₁ hμ₁.le, ← hg₁_eq] at hs
  have hp₂_sub : g₂ ∈ TauCeti.subdifferential (innerₗ H) φ p₂ := by
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ₂) y
    rwa [Real.coe_toNNReal μ₂ hμ₂.le, ← hg₂_eq] at hs
  have hq₁ :
      p₁ ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) φ) g₁ := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hp₁_sub
  have hq₂ :
      p₂ ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) φ) g₂ := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hp₂_sub
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hq₁ hq₂
  simp only [innerₗ_apply_apply] at hmono
  have hp₁_id : p₁ = y - μ₁ • g₁ := by
    rw [hg₁_eq, smul_inv_smul₀ hμ₁.ne']
    abel
  have hp₂_id : p₂ = y - μ₂ • g₂ := by
    rw [hg₂_eq, smul_inv_smul₀ hμ₂.ne']
    abel
  have hp_diff : p₂ - p₁ = (μ₁ - μ₂) • g₁ - μ₂ • (g₂ - g₁) := by
    rw [hp₂_id, hp₁_id]
    module
  have hinner_nonneg : 0 ≤ ⟪g₂ - g₁, p₂ - p₁⟫_ℝ := by
    rw [inner_sub_right]
    linarith
  rw [hp_diff, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner_nonneg
  have hcs : ⟪g₂ - g₁, g₁⟫_ℝ ≤ ‖g₂ - g₁‖ * ‖g₁‖ := real_inner_le_norm (g₂ - g₁) g₁
  have hg₁_norm : ‖g₁‖ ≤ C_h := norm_gradient_nesterovSmooth_le hconv hC hlip hμ₁ y
  have hprod : μ₂ * ‖g₂ - g₁‖ ^ 2 ≤ (μ₁ - μ₂) * C_h * ‖g₂ - g₁‖ := by
    have h1 : (μ₁ - μ₂) * ⟪g₂ - g₁, g₁⟫_ℝ ≤ (μ₁ - μ₂) * (‖g₂ - g₁‖ * ‖g₁‖) :=
      mul_le_mul_of_nonneg_left hcs (sub_nonneg.2 hμ)
    have h2 : (μ₁ - μ₂) * (‖g₂ - g₁‖ * ‖g₁‖) ≤ (μ₁ - μ₂) * (‖g₂ - g₁‖ * C_h) := by
      gcongr
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (g₂ - g₁)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sub_nonneg.2 ((one_le_div hμ₂).2 hμ)) hC
  · have hstep : μ₂ * ‖g₂ - g₁‖ ≤ (μ₁ - μ₂) * C_h :=
      le_of_mul_le_mul_right (by nlinarith [sq (‖g₂ - g₁‖)]) hpos
    have hdiv : ‖g₂ - g₁‖ ≤ (μ₁ - μ₂) * C_h / μ₂ := (le_div_iff₀' hμ₂).2 hstep
    have halg : (μ₁ - μ₂) * C_h / μ₂ = (μ₁ / μ₂ - 1) * C_h := by
      field_simp
    rwa [halg] at hdiv

end Properties

/-! ### Proximal step for Nesterov smoothing -/

section ProximalStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proximalMap_nesterovSmooth_aux {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (b : H) :
    let yBar := TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b
    let yCheck := TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b
    TauCeti.proximalMap (fun y ↦ (h y : EReal)) μ.toNNReal yBar = yCheck ∧
      β • (b - yBar) = μ⁻¹ • (yBar - yCheck) ∧
      β • (b - yBar) ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) yCheck := by
  intro yBar yCheck
  let φ : H → EReal := fun y ↦ (h y : EReal)
  let ψ : H → EReal := fun y ↦ (nesterovSmooth h μ y : EReal)
  let pBar := TauCeti.proximalMap φ μ.toNNReal yBar
  have hβ_inv_pos : 0 < (β⁻¹).toNNReal := Real.toNNReal_pos.2 (inv_pos.2 hβ)
  have hψ_sub : β • (b - yBar) ∈ TauCeti.subdifferential (innerₗ H) ψ yBar := by
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _)
      (convex_epigraph_coe (convexOn_nesterovSmooth hconv hcont hμ))
      (lsc_coe (differentiable_nesterovSmooth hconv hcont hμ).continuous) hβ_inv_pos b
    rwa [Real.coe_toNNReal β⁻¹ (inv_pos.2 hβ).le, inv_inv] at hs
  have hgrad_eq : β • (b - yBar) = μ⁻¹ • (yBar - pBar) :=
    eq_gradient_of_mem_subdifferential_convexOn (hasGradientAt_nesterovSmooth hconv hcont hμ yBar)
      hψ_sub
  have hpBar_sub : β • (b - yBar) ∈ TauCeti.subdifferential (innerₗ H) φ pBar := by
    rw [hgrad_eq]
    have hs := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) (Real.toNNReal_pos.2 hμ) yBar
    rwa [Real.coe_toNNReal μ hμ.le] at hs
  have hyBar_pBar : yBar - pBar = (β * μ) • (b - yBar) := by
    calc yBar - pBar = μ • (μ⁻¹ • (yBar - pBar)) := (smul_inv_smul₀ hμ.ne' _).symm
      _ = μ • (β • (b - yBar)) := by rw [hgrad_eq]
      _ = (β * μ) • (b - yBar) := by rw [smul_smul, mul_comm]
  have hsum_pos : 0 < μ + β⁻¹ := by positivity
  have hsum_nn : 0 < (μ + β⁻¹).toNNReal := Real.toNNReal_pos.2 hsum_pos
  have h_coeff : ((μ + β⁻¹).toNNReal : ℝ)⁻¹ * (1 + β * μ) = β := by
    rw [Real.coe_toNNReal (μ + β⁻¹) hsum_pos.le]
    field_simp
    ring
  have hstep_eq : ((μ + β⁻¹).toNNReal : ℝ)⁻¹ • (b - pBar) = β • (b - yBar) := by
    rw [show b - pBar = (1 + β * μ) • (b - yBar) by
      rw [add_smul, one_smul, ← hyBar_pBar]; abel]
    rw [smul_smul, h_coeff]
  have hpBar_eq : pBar = yCheck := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) (lsc_coe hcont) hsum_nn,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe h)
      (convex_epigraph_coe hconv) hsum_nn, hstep_eq]
    exact hpBar_sub
  refine ⟨hpBar_eq, ?_, ?_⟩
  · rw [← hpBar_eq]; exact hgrad_eq
  · rw [← hpBar_eq]; exact hpBar_sub

/-- **Proximal step identity for Nesterov smoothing.** For convex continuous `h : H → ℝ`,
`0 < β`, `0 < μ`, and `b : H`,
`prox_{β⁻¹ h_μ}(b) = (1 + β * μ)⁻¹ • (prox_{(μ + β⁻¹) h}(b) + (β * μ) • b)`. -/
theorem proximalMap_nesterovSmooth_eq {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (b : H) :
    TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b =
      (1 + β * μ)⁻¹ •
        (TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b + (β * μ) • b) := by
  let yBar := TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b
  let yCheck := TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b
  have hrel := (proximalMap_nesterovSmooth_aux hconv hcont hβ hμ b).2.1
  have hy_sub : yBar - yCheck = (β * μ) • (b - yBar) := by
    calc yBar - yCheck = μ • (μ⁻¹ • (yBar - yCheck)) := (smul_inv_smul₀ hμ.ne' _).symm
      _ = μ • (β • (b - yBar)) := by rw [hrel]
      _ = (β * μ) • (b - yBar) := by rw [smul_smul, mul_comm]
  have hcomb : (1 + β * μ) • yBar = yCheck + (β * μ) • b := by
    have h1 : yBar - yCheck = (β * μ) • b - (β * μ) • yBar := by rwa [smul_sub] at hy_sub
    rw [add_smul, one_smul]
    calc yBar + (β * μ) • yBar = yCheck + (yBar - yCheck) + (β * μ) • yBar := by abel
      _ = yCheck + ((β * μ) • b - (β * μ) • yBar) + (β * μ) • yBar := by rw [h1]
      _ = yCheck + (β * μ) • b := by abel
  calc yBar = (1 + β * μ)⁻¹ • ((1 + β * μ) • yBar) := (inv_smul_smul₀ (by positivity) yBar).symm
    _ = (1 + β * μ)⁻¹ • (yCheck + (β * μ) • b) := by rw [hcomb]

/-- **Subgradient inclusion for the proximal step of Nesterov smoothing.** For convex continuous
`h : H → ℝ`, `0 < β`, `0 < μ`, and `b : H`,
`β • (b - prox_{β⁻¹ h_μ}(b)) ∈ ∂h(prox_{(μ + β⁻¹) h}(b))`. -/
theorem smul_sub_proximalMap_nesterovSmooth_mem_subdifferential {h : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (b : H) :
    β • (b - TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b) ∈
      TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal))
        (TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b) :=
  (proximalMap_nesterovSmooth_aux hconv hcont hβ hμ b).2.2

/-- **Proximal step proximity bound.** For convex `C_h`-Lipschitz `h : H → ℝ` (`0 ≤ C_h`), `0 < β`,
`0 < μ`, and `b : H`, `‖prox_{β⁻¹ h_μ}(b) - prox_{(μ + β⁻¹) h}(b)‖ ≤ μ * C_h`. -/
theorem norm_proximalMap_nesterovSmooth_sub_le {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {C_h : ℝ} (hC : 0 ≤ C_h) (hlip : ∀ x y, |h x - h y| ≤ C_h * ‖x - y‖) {β μ : ℝ} (hβ : 0 < β)
    (hμ : 0 < μ) (b : H) :
    ‖TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b -
        TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b‖ ≤
      μ * C_h := by
  have hcont := continuous_of_lipschitz hC hlip
  obtain ⟨_, hrel, hmem⟩ := proximalMap_nesterovSmooth_aux hconv hcont hβ hμ b
  have hnorm_sub := norm_le_of_mem_subdifferential_of_lipschitz hC hlip hmem
  have hdiff : TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b -
        TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ + β⁻¹).toNNReal b =
      μ • (β • (b -
        TauCeti.proximalMap (fun y ↦ (nesterovSmooth h μ y : EReal)) (β⁻¹).toNNReal b)) := by
    rw [hrel, smul_inv_smul₀ hμ.ne']
  rw [hdiff, norm_smul, Real.norm_of_nonneg hμ.le]
  exact mul_le_mul_of_nonneg_left hnorm_sub hμ.le

end ProximalStep

/-! ### Positive and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

private lemma proximalMap_abs_one_eq_of_sub {y p : ℝ}
    (hp : (y - p) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) p) :
    p = TauCeti.proximalMap (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) (1 : ℝ).toNNReal y := by
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe _)
    (convex_epigraph_coe convexOn_abs_univ) (lsc_coe continuous_abs)
    (Real.toNNReal_pos.2 zero_lt_one),
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe _)
    (convex_epigraph_coe convexOn_abs_univ) (Real.toNNReal_pos.2 zero_lt_one)]
  simpa [Real.toNNReal_one] using hp

/-- Exact evaluation `nesterovSmooth abs 1 2 = 3 / 2` on `ℝ`. -/
theorem nesterovSmooth_abs_one_two : nesterovSmooth (abs : ℝ → ℝ) 1 2 = 3 / 2 := by
  have hsub :
      ((2 : ℝ) - 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 1 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    linarith [le_abs_self z, abs_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  have hprox := proximalMap_abs_one_eq_of_sub hsub
  rw [nesterovSmooth_eq_proximalMap convexOn_abs_univ continuous_abs zero_lt_one 2, ← hprox]
  norm_num

/-- **Positive witness on `ℝ`**: at `y = 2` and `μ = 1`, `0 < |(2 : ℝ)| - nesterovSmooth abs 1 2`.
-/
theorem nesterovSmooth_abs_positive_witness :
    0 < |(2 : ℝ)| - nesterovSmooth (abs : ℝ → ℝ) 1 2 := by
  rw [nesterovSmooth_abs_one_two]; norm_num

/-- **Sharpness witness evaluation**: at `y = 0` and `μ = 1`, `nesterovSmooth abs 1 0 = 0`. -/
@[simp, grind =]
theorem nesterovSmooth_abs_one_zero : nesterovSmooth (abs : ℝ → ℝ) 1 0 = 0 := by
  have hsub :
      ((0 : ℝ) - 0) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z; rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; simp [abs_nonneg z]
  have hprox := proximalMap_abs_one_eq_of_sub hsub
  rw [nesterovSmooth_eq_proximalMap convexOn_abs_univ continuous_abs zero_lt_one 0, ← hprox]
  norm_num

/-- **Sharpness witness on `ℝ`**: at `y = 0` and `μ = 1`, `|0| - nesterovSmooth abs 1 0 = 0`,
refuting strict `0 < h y - nesterovSmooth h μ y` in general. -/
theorem nesterovSmooth_abs_sharpness_witness :
    |(0 : ℝ)| - nesterovSmooth (abs : ℝ → ℝ) 1 0 = 0 ∧
      ¬ (0 < |(0 : ℝ)| - nesterovSmooth (abs : ℝ → ℝ) 1 0) := by
  rw [nesterovSmooth_abs_one_zero]; norm_num

end Witnesses

end Optimization

end
