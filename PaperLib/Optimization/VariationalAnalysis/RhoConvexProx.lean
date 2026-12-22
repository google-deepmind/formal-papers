/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.EReal.Operations

/-!
# Hypoconvexity (`ρ`-Convexity), Proximal Regularity, and Envelope Smoothness

This module develops extended-real `ρ`-convexity (`Optimization.IsRhoConvex`), finite
pointwise-minimum `ρ`-convexity (`Optimization.IsMinRhoConvex`), the proximal regularity step-size
threshold (`Optimization.rhoStepThreshold`), single-valuedness and the exact
`(1 + ρ * λ)⁻¹`-Lipschitz modulus of the proximal mapping, and Fréchet gradient smoothness of the
Moreau–Yosida envelope on real Hilbert spaces:

1. **Hypoconvexity and min-`ρ`-convexity**: `Optimization.IsRhoConvex`, `0`-convexity epigraph
   equivalence, modulus monotonicity, convex indicator bridge, and `Optimization.IsMinRhoConvex`.
2. **Proximal step-size threshold**: `Optimization.rhoStepThreshold` and
   `Optimization.coe_lt_rhoStepThreshold_iff` (`λ < bar_λ(ρ) ↔ 0 < 1 + ρ * λ`).
3. **Hilbert-space proximal well-posedness and `C¹` Moreau envelope**:
   `Optimization.existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex`,
   `Optimization.lipschitzWith_proximalMap_of_isRhoConvex`,
   `Optimization.hasGradientAt_moreauEnvelope_of_isRhoConvex`, and
   `Optimization.continuous_moreauEnvelope_of_isRhoConvex`.
4. **Non-vacuity and sharpness witnesses**: `(-1)`-convex quadratic witness `x ↦ -(1/2)x²` on `ℝ`,
   modulus sharpness, explicit proximal map at `λ = 1/2`, and breakdown at `λ = 1 = bar_λ(-1)`.

## Main declarations

- `Optimization.IsRhoConvex`, `Optimization.isRhoConvex_zero_iff_convex_epigraph`,
  `Optimization.isRhoConvex_mono`, `Optimization.isRhoConvex_charIndicator`,
  `Optimization.IsMinRhoConvex`, `Optimization.isMinRhoConvex_of_isRhoConvex`,
  `Optimization.isMinRhoConvex_mono`, `Optimization.IsMinRhoConvex.isProper`,
  `Optimization.IsMinRhoConvex.lowerSemicontinuous`.
- `Optimization.rhoStepThreshold`, `Optimization.rhoStepThreshold_pos`,
  `Optimization.coe_lt_rhoStepThreshold_iff`.
- `Optimization.moreauYosida_ne_top_of_isRhoConvex`,
  `Optimization.moreauYosida_ne_bot_of_isRhoConvex`,
  `Optimization.coe_moreauEnvelope_eq_moreauYosida_of_isRhoConvex`,
  `Optimization.existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex`,
  `Optimization.proximalMap_mem_moreauYosidaResolvent_of_isRhoConvex`,
  `Optimization.eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isRhoConvex`,
  `Optimization.lipschitzWith_proximalMap_of_isRhoConvex`,
  `Optimization.hasGradientAt_moreauEnvelope_of_isRhoConvex`,
  `Optimization.continuous_moreauEnvelope_of_isRhoConvex`.
- `Optimization.isRhoConvex_neg_half_sq`, `Optimization.not_isRhoConvex_neg_half_sq_of_gt`,
  `Optimization.proximalMap_neg_half_sq_half`,
  `Optimization.moreauYosidaResolvent_neg_half_sq_one_zero`.

## Source notes

None.

## References

* Jan Harold Alcantara, Ching-pei Lee, *Global convergence and acceleration of projection
  methods for feasibility problems involving union convex sets*, arXiv:2202.10052 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

section RhoConvexDefs

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma norm_convex_combo_le_sq (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]

private lemma convexOn_mul_norm_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : H ↦ c * ‖x‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (norm_convex_combo_le_sq x y ha hb hab) hc]⟩

private lemma convex_epigraph_add_real_of_convexOn (φ : H → EReal) {h : H → ℝ}
    (hφ : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hh : ConvexOn ℝ Set.univ h) :
    Convex ℝ {p : H × ℝ | φ p.1 + (h p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have mem_epi {r : H × ℝ} (hr : φ r.1 + (h r.1 : EReal) ≤ (r.2 : EReal)) :
      (r.1, r.2 - h r.1) ∈ {s : H × ℝ | φ s.1 ≤ (s.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).2 hr
  have hcomb := hφ (mem_epi hp) (mem_epi hq) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb
  have hh_le := hh.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hh_le
  have hadd := add_le_add hcomb (EReal.coe_le_coe_iff.2 hh_le)
  rw [← EReal.coe_add] at hadd; exact hadd.trans (EReal.coe_le_coe_iff.2 (by linarith))

private lemma ereal_sub_coe_eq_sub_coe_add_coe (z : EReal) (r₁ r₂ : ℝ) :
    z - (r₁ : EReal) = (z - (r₂ : EReal)) + ((r₂ - r₁ : ℝ) : EReal) := by
  induction z with
  | bot => simp
  | top => simp [sub_eq_add_neg, EReal.top_add_of_ne_bot]
  | coe s => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- An extended-real functional `g : H → EReal` is *`ρ`-convex* (`IsRhoConvex ρ g`) when `g` is
proper and `x ↦ g x - (ρ / 2) * ‖x‖ ^ 2` has convex real epigraph. -/
def IsRhoConvex (ρ : ℝ) (g : H → EReal) : Prop :=
  TauCeti.IsProper g ∧
    Convex ℝ {p : H × ℝ | g p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)}

/-- Definitional unfolding of `Optimization.IsRhoConvex`. -/
theorem isRhoConvex_def (ρ : ℝ) (g : H → EReal) :
    IsRhoConvex ρ g = (TauCeti.IsProper g ∧
      Convex ℝ {p : H × ℝ | g p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)}) := by
  rfl

/-- Characterization of `Optimization.IsRhoConvex`. -/
@[simp, grind =] theorem isRhoConvex_iff {ρ : ℝ} {g : H → EReal} :
    IsRhoConvex ρ g ↔ TauCeti.IsProper g ∧
      Convex ℝ {p : H × ℝ | g p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rfl

/-- Properness of a `ρ`-convex functional. -/
theorem IsRhoConvex.isProper {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) :
    TauCeti.IsProper g := hg.1

/-- Convexity of the shifted real epigraph of a `ρ`-convex functional. -/
theorem IsRhoConvex.convex_epigraph_sub {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) :
    Convex ℝ {p : H × ℝ | g p.1 - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := hg.2

/-- A `ρ`-convex functional never takes the value `⊥`. -/
theorem IsRhoConvex.ne_bot {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) (x : H) :
    g x ≠ ⊥ := hg.1.ne_bot x

/-- A `ρ`-convex functional is finite (`≠ ⊤`) at some point. -/
theorem IsRhoConvex.exists_ne_top {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) :
    ∃ x₀, g x₀ ≠ ⊤ := hg.1.exists_ne_top

/-- `0`-convexity is equivalent to properness together with convexity of the real epigraph. -/
theorem isRhoConvex_zero_iff_convex_epigraph {g : H → EReal} :
    IsRhoConvex 0 g ↔ TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
  simp [isRhoConvex_iff]

/-- Monotonicity of `IsRhoConvex`: if `ρ₁ ≤ ρ₂` and `g` is `ρ₂`-convex, then `g` is `ρ₁`-convex. -/
theorem isRhoConvex_mono {ρ₁ ρ₂ : ℝ} {g : H → EReal} (hρ : ρ₁ ≤ ρ₂) (hg : IsRhoConvex ρ₂ g) :
    IsRhoConvex ρ₁ g := by
  refine ⟨hg.isProper, ?_⟩
  have hconv := convex_epigraph_add_real_of_convexOn
    (fun x ↦ g x - (((ρ₂ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) hg.convex_epigraph_sub
    (convexOn_mul_norm_sq (c := (ρ₂ - ρ₁) / 2) (by linarith))
  have heq (x : H) : g x - (((ρ₁ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) =
      (g x - (((ρ₂ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) + ((((ρ₂ - ρ₁) / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [ereal_sub_coe_eq_sub_coe_add_coe (g x) ((ρ₁ / 2) * ‖x‖ ^ 2) ((ρ₂ / 2) * ‖x‖ ^ 2)]
    congr 2; ring
  convert hconv using 1; ext ⟨x, r⟩; simp only [Set.mem_ofPred_eq, heq x]

/-- The characteristic indicator `VariationalAnalysis.charIndicator S` of a nonempty convex set
`S` is `0`-convex. -/
theorem isRhoConvex_charIndicator {S : Set H} (hne : S.Nonempty) (hS : Convex ℝ S) :
    IsRhoConvex 0 (VariationalAnalysis.charIndicator S) := by
  rw [isRhoConvex_zero_iff_convex_epigraph]
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot S, x₀, by simp [hx₀]⟩,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hS⟩

/-- An extended-real functional `g : H → EReal` is *min-`ρ`-convex* (`IsMinRhoConvex ρ g`) if it
is the pointwise minimum of finitely many (`n > 0`) lower semicontinuous `ρ`-convex functionals. -/
def IsMinRhoConvex (ρ : ℝ) (g : H → EReal) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (gᵢ : Fin n → H → EReal),
    (∀ j, IsRhoConvex ρ (gᵢ j) ∧ LowerSemicontinuous (gᵢ j)) ∧ ∀ x, g x = ⨅ j, gᵢ j x

/-- Definitional unfolding of `Optimization.IsMinRhoConvex`. -/
theorem isMinRhoConvex_def (ρ : ℝ) (g : H → EReal) :
    IsMinRhoConvex ρ g = (∃ (n : ℕ) (_ : 0 < n) (gᵢ : Fin n → H → EReal),
      (∀ j, IsRhoConvex ρ (gᵢ j) ∧ LowerSemicontinuous (gᵢ j)) ∧ ∀ x, g x = ⨅ j, gᵢ j x) := by
  rfl

/-- Characterization of `Optimization.IsMinRhoConvex`. -/
@[simp, grind =] theorem isMinRhoConvex_iff {ρ : ℝ} {g : H → EReal} :
    IsMinRhoConvex ρ g ↔ ∃ (n : ℕ) (_ : 0 < n) (gᵢ : Fin n → H → EReal),
      (∀ j, IsRhoConvex ρ (gᵢ j) ∧ LowerSemicontinuous (gᵢ j)) ∧ ∀ x, g x = ⨅ j, gᵢ j x := by
  rfl

/-- Every lower semicontinuous `ρ`-convex functional is min-`ρ`-convex (`n = 1`). -/
theorem isMinRhoConvex_of_isRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) : IsMinRhoConvex ρ g :=
  ⟨1, Nat.one_pos, fun _ ↦ g, fun _ ↦ ⟨hg, hlsc⟩, fun x ↦ by simp⟩

/-- Monotonicity of `IsMinRhoConvex` in `ρ`: if `ρ₁ ≤ ρ₂` and `IsMinRhoConvex ρ₂ g`, then
`IsMinRhoConvex ρ₁ g`. -/
theorem isMinRhoConvex_mono {ρ₁ ρ₂ : ℝ} {g : H → EReal} (hρ : ρ₁ ≤ ρ₂)
    (hg : IsMinRhoConvex ρ₂ g) : IsMinRhoConvex ρ₁ g := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩
  exact ⟨n, hn, gᵢ, fun j ↦ ⟨isRhoConvex_mono hρ (hgᵢ j).1, (hgᵢ j).2⟩, hmin⟩

/-- Every min-`ρ`-convex functional is proper. -/
theorem IsMinRhoConvex.isProper {ρ : ℝ} {g : H → EReal} (hg : IsMinRhoConvex ρ g) :
    TauCeti.IsProper g := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hmin x]
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n ↦ gᵢ j x)
    exact hj₀ ▸ (hgᵢ j₀).1.ne_bot x
  · obtain ⟨x₀, hx₀⟩ := (hgᵢ ⟨0, hn⟩).1.exists_ne_top
    exact ⟨x₀, by rw [hmin x₀]; exact ne_top_of_le_ne_top hx₀ (iInf_le (fun j ↦ gᵢ j x₀) ⟨0, hn⟩)⟩

/-- Every min-`ρ`-convex functional is lower semicontinuous. -/
theorem IsMinRhoConvex.lowerSemicontinuous {ρ : ℝ} {g : H → EReal} (hg : IsMinRhoConvex ρ g) :
    LowerSemicontinuous g := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  have hpre : g ⁻¹' Set.Iic a = ⋃ j : Fin n, (gᵢ j) ⁻¹' Set.Iic a := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, hmin x]
    exact ⟨fun hle ↦ let ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin n ↦ gᵢ k x);
      ⟨j, hj.symm ▸ hle⟩, fun ⟨j, hj⟩ ↦ (iInf_le (fun k ↦ gᵢ k x) j).trans hj⟩
  rw [hpre]
  exact isClosed_iUnion_of_finite fun j ↦ (lowerSemicontinuous_iff_isClosed_preimage.1 (hgᵢ j).2) a

end RhoConvexDefs

section StepThreshold

/-- Upper threshold on proximal step sizes `λ` for a `ρ`-convex functional: `-1 / ρ` when `ρ < 0`,
and `⊤` when `0 ≤ ρ`. -/
def rhoStepThreshold (ρ : ℝ) : EReal := by
  classical exact if ρ < 0 then ((-1 / ρ : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `Optimization.rhoStepThreshold`. -/
theorem rhoStepThreshold_def (ρ : ℝ) :
    rhoStepThreshold ρ = (by classical exact if ρ < 0 then ((-1 / ρ : ℝ) : EReal) else ⊤) := by
  rfl

/-- Evaluation of `Optimization.rhoStepThreshold` for `ρ < 0`. -/
@[simp, grind =] theorem rhoStepThreshold_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    rhoStepThreshold ρ = ((-1 / ρ : ℝ) : EReal) := by
  classical simp [rhoStepThreshold_def, hρ]

/-- Evaluation of `Optimization.rhoStepThreshold` for `0 ≤ ρ`. -/
@[simp, grind =] theorem rhoStepThreshold_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    rhoStepThreshold ρ = ⊤ := by
  classical simp [rhoStepThreshold_def, not_lt.2 hρ]

/-- `Optimization.rhoStepThreshold ρ` is strictly positive for every `ρ : ℝ`. -/
theorem rhoStepThreshold_pos (ρ : ℝ) : 0 < rhoStepThreshold ρ := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · rw [rhoStepThreshold_of_neg hρ, ← EReal.coe_zero, EReal.coe_lt_coe_iff, neg_div]
    exact neg_pos.2 (div_neg_of_pos_of_neg one_pos hρ)
  · rw [rhoStepThreshold_of_nonneg hρ]; exact EReal.coe_lt_top 0

/-- A nonnegative step size `lam : ℝ≥0` lies strictly below `rhoStepThreshold ρ` if and only if
`0 < 1 + ρ * (lam : ℝ)`. -/
theorem coe_lt_rhoStepThreshold_iff {ρ : ℝ} {lam : ℝ≥0} :
    ((lam : ℝ) : EReal) < rhoStepThreshold ρ ↔ 0 < 1 + ρ * (lam : ℝ) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · rw [rhoStepThreshold_of_neg hρ, EReal.coe_lt_coe_iff,
      show (-1 / ρ : ℝ) = 1 / (-ρ) by ring, lt_div_iff₀ (neg_pos.2 hρ)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [rhoStepThreshold_of_nonneg hρ]; simp only [EReal.coe_lt_top, true_iff]
    linarith [mul_nonneg hρ lam.coe_nonneg]

end StepThreshold

section RhoConvexProx

section ShiftedHelpers

private def shiftedRhoFun {H : Type*} [NormedAddCommGroup H] (ρ : ℝ) (g : H → EReal) (z : H) :
    EReal := g z - (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)

private lemma isProper_shiftedRhoFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) : TauCeti.IsProper (shiftedRhoFun ρ g) := by
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  refine TauCeti.isProper_iff.2 ⟨fun z ↦ ?_, ⟨x₀, ?_⟩⟩
  · rw [shiftedRhoFun, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_bot_iff.2 ⟨hg.ne_bot z, EReal.coe_ne_bot _⟩
  · rw [shiftedRhoFun, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

private lemma lowerSemicontinuous_shiftedRhoFun {H : Type*} [NormedAddCommGroup H] (ρ : ℝ)
    {g : H → EReal} (hlsc : LowerSemicontinuous g) : LowerSemicontinuous (shiftedRhoFun ρ g) := by
  have heq : shiftedRhoFun ρ g = fun z ↦ g z + ((-((ρ / 2) * ‖z‖ ^ 2) : ℝ) : EReal) := by
    ext z; simp [shiftedRhoFun, sub_eq_add_neg, EReal.coe_neg]
  rw [heq]
  have hcont : Continuous (fun z : H ↦ ((-((ρ / 2) * ‖z‖ ^ 2) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
  exact hlsc.add' hcont.lowerSemicontinuous fun z ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- For any `ρ`-convex functional `g` and positive step `0 < lam`, `TauCeti.moreauYosida g lam w`
is never `⊤`. -/
theorem moreauYosida_ne_top_of_isRhoConvex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.moreauYosida g lam w ≠ ⊤ :=
  TauCeti.moreauYosida_ne_top_of_isProper hg.isProper hlam w

end ShiftedHelpers

section InnerSquare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def rhoShiftTau (ρ : ℝ) (lam : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((lam : ℝ) / (1 + ρ * (lam : ℝ)))

private lemma rhoShiftTau_pos {ρ : ℝ} {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) : 0 < rhoShiftTau ρ lam :=
  Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hlam) hρlam)

private lemma coe_rhoShiftTau {ρ : ℝ} {lam : ℝ≥0} (hρlam : 0 < 1 + ρ * (lam : ℝ)) :
    (rhoShiftTau ρ lam : ℝ) = (lam : ℝ) / (1 + ρ * (lam : ℝ)) :=
  Real.coe_toNNReal _ (div_nonneg lam.coe_nonneg hρlam.le)

private lemma completeSquare_rho_penalty {ρ : ℝ} {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w y : H) :
    (ρ / 2) * ‖y‖ ^ 2 + ‖w - y‖ ^ 2 / (2 * (lam : ℝ)) =
      ‖(1 + ρ * (lam : ℝ))⁻¹ • w - y‖ ^ 2 / (2 * ((lam : ℝ) / (1 + ρ * (lam : ℝ)))) +
        (ρ / (2 * (1 + ρ * (lam : ℝ)))) * ‖w‖ ^ 2 := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hab : ρ / 2 + (2 * (lam : ℝ))⁻¹ = (1 + ρ * (lam : ℝ)) / (2 * (lam : ℝ)) := by
    field_simp; ring
  have hsq := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (by rw [hab]; positivity) w y
  have hb : (2 * (lam : ℝ))⁻¹ / (ρ / 2 + (2 * (lam : ℝ))⁻¹) = (1 + ρ * (lam : ℝ))⁻¹ := by
    rw [hab]; field_simp
  have hc : (ρ / 2) * (2 * (lam : ℝ))⁻¹ / (ρ / 2 + (2 * (lam : ℝ))⁻¹) =
      ρ / (2 * (1 + ρ * (lam : ℝ))) := by rw [hab]; field_simp
  rw [hb, hc, norm_sub_rev y ((1 + ρ * (lam : ℝ))⁻¹ • w)] at hsq
  rw [show (ρ / 2) * ‖y‖ ^ 2 + ‖w - y‖ ^ 2 / (2 * (lam : ℝ)) =
    (ρ / 2) * ‖y‖ ^ 2 + (2 * (lam : ℝ))⁻¹ * ‖w - y‖ ^ 2 by ring, hsq, hab]; field_simp

private lemma ereal_add_sub_shift (a : EReal) (r s t : ℝ) (h : r + s = t) :
    a + (s : EReal) = (a - (r : EReal)) + (t : EReal) := by
  induction a with
  | bot => simp
  | top => simp [sub_eq_add_neg, EReal.top_add_of_ne_bot]
  | coe x => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith

private lemma penalized_eq_shifted {ρ : ℝ} (g : H → EReal) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w y : H) :
    g y + (edist w y ^ 2 / (2 * lam) : ℝ≥0∞) =
      (shiftedRhoFun ρ g y +
          (edist ((1 + ρ * (lam : ℝ))⁻¹ • w) y ^ 2 / (2 * rhoShiftTau ρ lam) : ℝ≥0∞)) +
        (((ρ / (2 * (1 + ρ * (lam : ℝ)))) * ‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (rhoShiftTau_pos hlam hρlam), dist_eq_norm,
    dist_eq_norm, coe_rhoShiftTau hρlam, add_assoc, ← EReal.coe_add]
  exact ereal_add_sub_shift (g y) ((ρ / 2) * ‖y‖ ^ 2) _ _
    (completeSquare_rho_penalty hlam hρlam w y)

private lemma moreauYosida_eq_shifted {ρ : ℝ} (g : H → EReal) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    TauCeti.moreauYosida g lam w =
      TauCeti.moreauYosida (shiftedRhoFun ρ g) (rhoShiftTau ρ lam) ((1 + ρ * (lam : ℝ))⁻¹ • w) +
        (((ρ / (2 * (1 + ρ * (lam : ℝ)))) * ‖w‖ ^ 2 : ℝ) : EReal) := by
  set c : ℝ := (ρ / (2 * (1 + ρ * (lam : ℝ)))) * ‖w‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  have hsub (u : EReal) : u + (c : EReal) = u - ((-c : ℝ) : EReal) := by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg]
  rw [hsub, ← EReal.iInf_sub_coe]
  exact iInf_congr fun y ↦ by rw [← hsub]; exact penalized_eq_shifted g hlam hρlam w y

private lemma moreauYosidaResolvent_eq_shifted {ρ : ℝ} (g : H → EReal) {lam : ℝ≥0}
    (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    TauCeti.moreauYosidaResolvent g lam w =
      TauCeti.moreauYosidaResolvent (shiftedRhoFun ρ g)
        (rhoShiftTau ρ lam) ((1 + ρ * (lam : ℝ))⁻¹ • w) := by
  ext p
  simp only [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, edist_ne_top, ne_eq,
    not_false_eq_true, true_and]
  rw [penalized_eq_shifted g hlam hρlam w p, moreauYosida_eq_shifted g hlam hρlam w]
  set c : ℝ := (ρ / (2 * (1 + ρ * (lam : ℝ)))) * ‖w‖ ^ 2
  exact ⟨fun heq ↦ by simpa only [EReal.add_sub_cancel_right] using congrArg (· - (c : EReal)) heq,
    fun heq ↦ by rw [heq]⟩

end InnerSquare

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a lower semicontinuous `ρ`-convex functional `g`, `0 < lam`, and `0 < 1 + ρ * lam`,
`TauCeti.moreauYosida g lam w` never takes the value `⊥`. -/
theorem moreauYosida_ne_bot_of_isRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) : TauCeti.moreauYosida g lam w ≠ ⊥ := by
  rw [moreauYosida_eq_shifted g hlam hρlam w]
  exact EReal.add_ne_bot_iff.2 ⟨TauCeti.moreauYosida_ne_bot_of_isProper (isProper_shiftedRhoFun hg)
    hg.convex_epigraph_sub (lowerSemicontinuous_shiftedRhoFun ρ hlsc)
    (rhoShiftTau_pos hlam hρlam) _, EReal.coe_ne_bot _⟩

/-- Coercion identity
`((TauCeti.moreauEnvelope g lam w : ℝ) : EReal) = TauCeti.moreauYosida g lam w` for a lower
semicontinuous `ρ`-convex functional with `0 < lam` and `0 < 1 + ρ * lam`. -/
theorem coe_moreauEnvelope_eq_moreauYosida_of_isRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsRhoConvex ρ g) (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    ((TauCeti.moreauEnvelope g lam w : ℝ) : EReal) = TauCeti.moreauYosida g lam w := by
  rw [TauCeti.moreauEnvelope_def]
  exact EReal.coe_toReal (moreauYosida_ne_top_of_isRhoConvex hg hlam w)
    (moreauYosida_ne_bot_of_isRhoConvex hg hlsc hlam hρlam w)

/-- **Global proximal existence and uniqueness for `ρ`-convex functionals**: if `g` is lower
semicontinuous and `ρ`-convex on a Hilbert space `H`, `0 < lam`, and `0 < 1 + ρ * lam`, then
`TauCeti.moreauYosidaResolvent g lam w` contains a unique point for every `w : H`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsRhoConvex ρ g) (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    ∃! p : H, p ∈ TauCeti.moreauYosidaResolvent g lam w := by
  rw [moreauYosidaResolvent_eq_shifted g hlam hρlam w]
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent (isProper_shiftedRhoFun hg)
    hg.convex_epigraph_sub (lowerSemicontinuous_shiftedRhoFun ρ hlsc)
    (rhoShiftTau_pos hlam hρlam) _

/-- Under the `ρ`-convex proximal hypotheses, `TauCeti.proximalMap g lam w` belongs to
`TauCeti.moreauYosidaResolvent g lam w`. -/
theorem proximalMap_mem_moreauYosidaResolvent_of_isRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsRhoConvex ρ g) (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    TauCeti.proximalMap g lam w ∈ TauCeti.moreauYosidaResolvent g lam w :=
  TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex hg hlsc hlam hρlam w).exists

/-- Under the `ρ`-convex proximal hypotheses, `p = TauCeti.proximalMap g lam w` iff
`p ∈ TauCeti.moreauYosidaResolvent g lam w`. -/
theorem eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsRhoConvex ρ g) (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) {w p : H} :
    p = TauCeti.proximalMap g lam w ↔ p ∈ TauCeti.moreauYosidaResolvent g lam w := by
  have hu := existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex hg hlsc hlam hρlam w
  have hp := proximalMap_mem_moreauYosidaResolvent_of_isRhoConvex hg hlsc hlam hρlam w
  exact ⟨fun h ↦ h ▸ hp, fun hmem ↦ hu.unique hmem hp⟩

private lemma proximalMap_eq_shifted {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ))
    (w : H) :
    TauCeti.proximalMap g lam w =
      TauCeti.proximalMap (shiftedRhoFun ρ g) (rhoShiftTau ρ lam) ((1 + ρ * (lam : ℝ))⁻¹ • w) := by
  have hmem := proximalMap_mem_moreauYosidaResolvent_of_isRhoConvex hg hlsc hlam hρlam w
  rw [moreauYosidaResolvent_eq_shifted g hlam hρlam w] at hmem
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_shiftedRhoFun hg)
    hg.convex_epigraph_sub (lowerSemicontinuous_shiftedRhoFun ρ hlsc)
    (rhoShiftTau_pos hlam hρlam)).2 hmem

/-- **Global Lipschitz continuity of the proximal operator for `ρ`-convex functionals**:
`TauCeti.proximalMap g lam` is `Real.toNNReal (1 + ρ * lam)⁻¹`-Lipschitz on `H`. -/
theorem lipschitzWith_proximalMap_of_isRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) :
    LipschitzWith (Real.toNNReal (1 + ρ * (lam : ℝ))⁻¹) (TauCeti.proximalMap g lam) := by
  have hlip_shift := TauCeti.lipschitzWith_proximalMap (isProper_shiftedRhoFun hg)
    hg.convex_epigraph_sub (lowerSemicontinuous_shiftedRhoFun ρ hlsc) (rhoShiftTau_pos hlam hρlam)
  have hlip_smul : LipschitzWith (Real.toNNReal (1 + ρ * (lam : ℝ))⁻¹)
      (fun w : H ↦ (1 + ρ * (lam : ℝ))⁻¹ • w) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.coe_toNNReal _ (by positivity)]
  rw [show TauCeti.proximalMap g lam = fun w ↦ TauCeti.proximalMap (shiftedRhoFun ρ g)
      (rhoShiftTau ρ lam) ((1 + ρ * (lam : ℝ))⁻¹ • w) from
    funext (proximalMap_eq_shifted hg hlsc hlam hρlam)]
  simpa only [one_mul, Function.comp_def] using hlip_shift.comp hlip_smul

/-- **Fréchet differentiability of the Moreau–Yosida envelope for `ρ`-convex functionals**:
for `0 < lam` and `0 < 1 + ρ * lam`, `TauCeti.moreauEnvelope g lam` has Fréchet gradient
`(lam : ℝ)⁻¹ • (w - TauCeti.proximalMap g lam w)` at every `w : H`. -/
theorem hasGradientAt_moreauEnvelope_of_isRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    HasGradientAt (TauCeti.moreauEnvelope g lam)
      ((lam : ℝ)⁻¹ • (w - TauCeti.proximalMap g lam w)) w := by
  set c : ℝ := 1 + ρ * (lam : ℝ)
  set τ : ℝ≥0 := rhoShiftTau ρ lam
  have hτ : 0 < τ := rhoShiftTau_pos hlam hρlam
  have hshift_eq : TauCeti.moreauEnvelope g lam = fun u : H ↦
      TauCeti.moreauEnvelope (shiftedRhoFun ρ g) τ (c⁻¹ • u) + (ρ / (2 * c)) * ‖u‖ ^ 2 := by
    ext u
    have hbot := TauCeti.moreauYosida_ne_bot_of_isProper (isProper_shiftedRhoFun hg)
      hg.convex_epigraph_sub (lowerSemicontinuous_shiftedRhoFun ρ hlsc) hτ (c⁻¹ • u)
    have htop := TauCeti.moreauYosida_ne_top_of_isProper (isProper_shiftedRhoFun hg) hτ (c⁻¹ • u)
    simp only [TauCeti.moreauEnvelope_def]
    conv_lhs =>
      rw [moreauYosida_eq_shifted g hlam hρlam u, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
        EReal.toReal_coe]
  rw [hshift_eq]
  have hgrad_shift : HasFDerivAt (TauCeti.moreauEnvelope (shiftedRhoFun ρ g) τ)
      (innerSL ℝ ((τ : ℝ)⁻¹ • (c⁻¹ • w - TauCeti.proximalMap (shiftedRhoFun ρ g) τ (c⁻¹ • w))))
      (c⁻¹ • w) :=
    ((TauCeti.hasGradientAt_moreauEnvelope (isProper_shiftedRhoFun hg) hg.convex_epigraph_sub
      (lowerSemicontinuous_shiftedRhoFun ρ hlsc) hτ (c⁻¹ • w)).hasFDerivAt).congr_fderiv
      (by ext v; simp)
  have hprox : TauCeti.proximalMap (shiftedRhoFun ρ g) τ (c⁻¹ • w) = TauCeti.proximalMap g lam w :=
    (proximalMap_eq_shifted hg hlsc hlam hρlam w).symm
  have hlam_ne : (lam : ℝ) ≠ 0 := (NNReal.coe_pos.2 hlam).ne'
  have hc_ne : c ≠ 0 := hρlam.ne'
  have hcomp : HasFDerivAt (fun u : H ↦ TauCeti.moreauEnvelope (shiftedRhoFun ρ g) τ (c⁻¹ • u))
      (innerSL ℝ ((lam : ℝ)⁻¹ • (c⁻¹ • w - TauCeti.proximalMap g lam w))) w := by
    refine (hgrad_shift.comp w ((hasFDerivAt_id w).const_smul c⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_right, real_inner_smul_left, hprox,
      show (τ : ℝ) = (lam : ℝ) / c from coe_rhoShiftTau hρlam]
    field_simp
  have hquad : HasFDerivAt (fun u : H ↦ (ρ / (2 * c)) * ‖u‖ ^ 2) (innerSL ℝ ((ρ / c) • w)) w := by
    refine (((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul (ρ / (2 * c))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      real_inner_smul_left]
    field_simp
  have hcoeff : (lam : ℝ)⁻¹ * c⁻¹ + ρ / c = (lam : ℝ)⁻¹ := by
    have h1 : (lam : ℝ)⁻¹ + ρ = (1 + ρ * (lam : ℝ)) * (lam : ℝ)⁻¹ := by field_simp
    dsimp only [c]
    rw [div_eq_mul_inv, ← add_mul, h1, mul_assoc, mul_comm (lam : ℝ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hρlam.ne', one_mul]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.add hquad).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, real_inner_smul_left]
  calc (lam : ℝ)⁻¹ * (c⁻¹ * ⟪w, v⟫ - ⟪TauCeti.proximalMap g lam w, v⟫) + ρ / c * ⟪w, v⟫
      = ((lam : ℝ)⁻¹ * c⁻¹ + ρ / c) * ⟪w, v⟫ - (lam : ℝ)⁻¹ * ⟪TauCeti.proximalMap g lam w, v⟫ := by
        ring
    _ = (lam : ℝ)⁻¹ * (⟪w, v⟫ - ⟪TauCeti.proximalMap g lam w, v⟫) := by rw [hcoeff]; ring

/-- Continuity of `TauCeti.moreauEnvelope g lam` for lower semicontinuous `ρ`-convex `g` when
`0 < lam` and `0 < 1 + ρ * lam`. -/
theorem continuous_moreauEnvelope_of_isRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsRhoConvex ρ g)
    (hlsc : LowerSemicontinuous g) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) : Continuous (TauCeti.moreauEnvelope g lam) :=
  continuous_iff_continuousAt.2 fun w ↦
    (hasGradientAt_moreauEnvelope_of_isRhoConvex hg hlsc hlam hρlam w).continuousAt

end Hilbert

end RhoConvexProx

section Witnesses

/-- Positive witness on `ℝ`: `g(x) = -((1 / 2) * x ^ 2)` is `(-1)`-convex and lower
semicontinuous. -/
theorem isRhoConvex_neg_half_sq :
    IsRhoConvex (-1) (fun x : ℝ ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun x : ℝ ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)) := by
  refine ⟨⟨TauCeti.isProper_coe _, ?_⟩, (continuous_coe_real_ereal.comp
      ((continuous_const.mul (continuous_pow 2)).neg)).lowerSemicontinuous⟩
  have hset : {p : ℝ × ℝ | ((-((1 / 2 : ℝ) * p.1 ^ 2) : ℝ) : EReal) -
      ((((-1 : ℝ) / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} := by
    ext ⟨x, r⟩; simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      Real.norm_eq_abs, sq_abs]; norm_num
  rw [hset]
  exact fun p hp q hq a b ha hb _ ↦ add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

/-- Sharpness witness for `ρ`-convexity modulus on `ℝ`: `x ↦ -((1 / 2) * x ^ 2)` is not
`ρ`-convex for any `ρ > -1`. -/
theorem not_isRhoConvex_neg_half_sq_of_gt {ρ : ℝ} (hρ : -1 < ρ) :
    ¬ IsRhoConvex ρ (fun x : ℝ ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)) := by
  intro hg
  have hpt (s : ℝ) (hs : s ^ 2 = 1) : (s, -(1 / 2 : ℝ) - (ρ / 2)) ∈
      {p : ℝ × ℝ | ((-((1 / 2 : ℝ) * p.1 ^ 2) : ℝ) : EReal) -
        (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.norm_eq_abs,
      sq_abs, hs]
    norm_num
  have hmid := hg.convex_epigraph_sub (hpt (-1) (by norm_num)) (hpt 1 (by norm_num))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hmid
  norm_num at hmid; linarith

/-- Positive proximal-map witness on `ℝ`: for `g(x) = -((1 / 2) * x ^ 2)` (`ρ = -1`) and
`λ = 1 / 2` (`1 + ρ * λ = 1 / 2 > 0`), `TauCeti.proximalMap g (1 / 2) w = (2 : ℝ) • w`. -/
theorem proximalMap_neg_half_sq_half (w : ℝ) :
    TauCeti.proximalMap (fun x : ℝ ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)) (1 / 2) w =
      (2 : ℝ) • w := by
  set g : ℝ → EReal := fun x ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)
  have hpos : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hρlam : 0 < 1 + (-1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hmem : ((2 : ℝ) • w) ∈ TauCeti.moreauYosidaResolvent g (1 / 2) w := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hpos,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hpos]
    simp only [g, Real.dist_eq, sq_abs, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (z - 2 * w)]
  exact ((eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isRhoConvex
    isRhoConvex_neg_half_sq.1 isRhoConvex_neg_half_sq.2 hpos hρlam).2 hmem).symm

/-- Threshold sharpness witness on `ℝ`: for `g(x) = -((1 / 2) * x ^ 2)` (`ρ = -1`), at the
critical step size `λ = 1` where `1 + ρ * λ = 0`, `TauCeti.moreauYosidaResolvent g 1 0 = Set.univ`.
-/
theorem moreauYosidaResolvent_neg_half_sq_one_zero :
    TauCeti.moreauYosidaResolvent
      (fun x : ℝ ↦ ((-((1 / 2 : ℝ) * x ^ 2) : ℝ) : EReal)) 1 0 = Set.univ := by
  ext y; simp only [Set.mem_univ, iff_true]
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos]
  simp only [Real.dist_eq, zero_sub, abs_neg, sq_abs, NNReal.coe_one, mul_one, ← EReal.coe_add,
    EReal.coe_le_coe_iff]; linarith

end Witnesses

end Optimization

end
