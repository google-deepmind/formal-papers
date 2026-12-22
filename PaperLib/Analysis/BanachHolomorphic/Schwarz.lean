module

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.BanachHolomorphic.CoefficientBounds
import PaperLib.Analysis.Complex.BoundarySchwarz.HigherOrder
import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Banach-Space Schwarz Mappings, Schwarz--Pick Bounds, and Higher-Order Estimates

This module develops Schwarz-type inequalities on the open unit ball `Metric.ball (0 : E) 1` of
arbitrary complex normed and Banach spaces: the Banach Schwarz class `Complex.IsBanachSchwarzMap`,
the sharp Banach Schwarz--Pick inequality (`[CHPV]`), the higher-order Banach Schwarz lemma for
mappings vanishing to order `k` at the origin (`[GK2003]`), Ruscheweyh's higher-order Schwarz--Pick
inequality (`[R1985]`, `[DP2008]`) on the unit disc, and its diagonal Fréchet derivative
corollaries on complex normed spaces.

## Main declarations

- `Complex.IsBanachSchwarzMap`, `Complex.isBanachSchwarzMap_def`,
  `Complex.isBanachSchwarzMap_iff`, `Complex.IsBanachSchwarzMap.differentiableOn`,
  `Complex.IsBanachSchwarzMap.mapsTo`, `Complex.IsBanachSchwarzMap.map_zero`,
  `Complex.IsBanachSchwarzMap.congr`, `Complex.IsBanachSchwarzMap.comp`,
  `Complex.isBanachSchwarzMap_id`, `Complex.isBanachSchwarzMap_zero`,
  `Complex.isBanachSchwarzMap_iff_isSchwarzMap`:
  holomorphic unit-ball self-maps fixing the origin between complex normed spaces.
- `Complex.add_div_one_add_mul_le_of_le_left`,
  `Complex.add_div_one_add_mul_le_of_le_right`,
  `Complex.norm_le_add_norm_zero_div_one_add_mul`,
  `Complex.exists_mapsTo_ball_norm_zero_eq_and_norm_eq`:
  monotonicity of `(a + r) / (1 + a * r)` and the sharp Banach Schwarz--Pick estimate.
- `Complex.norm_le_norm_pow_of_iteratedFDeriv_eq_zero`,
  `Complex.IsBanachSchwarzMap.norm_le_pow_of_hasZeroOrderAt`,
  `Complex.isBanachSchwarzMap_and_hasZeroOrderAt_id`,
  `Complex.exists_isBanachSchwarzMap_and_hasZeroOrderAt`:
  higher-order Banach Schwarz inequality `‖μ z‖ ≤ ‖z‖ ^ k` and nontrivial-space witnesses.
- `Complex.norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball`,
  `Complex.norm_iteratedDeriv_le_of_mapsTo_ball`,
  `Complex.norm_iteratedFDeriv_diag_le_of_mapsTo_ball`,
  `Complex.norm_fderiv_diag_le_of_mapsTo_ball`,
  `Complex.norm_iteratedFDeriv_two_diag_le_of_mapsTo_ball`:
  Ruscheweyh higher-order Schwarz--Pick inequality and Banach slice Fréchet bounds.

## References

* Nabadwip Sarkar, Pradip Das, *Improved Bohr inequalities involving Fréchet derivatives
  associated with Holomorphic mappings in Banach spaces*, arXiv:2607.25269 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Complex Filter Finset Metric Set
open scoped BigOperators ContDiff Topology

/-! ### Part 1: Banach Schwarz mappings -/

section BanachSchwarzMap

/-- A map `μ : E → F` between complex normed spaces is a Banach Schwarz mapping if it is complex
differentiable on `Metric.ball (0 : E) 1`, maps `Metric.ball (0 : E) 1` into
`Metric.ball (0 : F) 1`, and fixes the origin `μ 0 = 0`. -/
def IsBanachSchwarzMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (μ : E → F) : Prop :=
  DifferentiableOn ℂ μ (Metric.ball (0 : E) 1) ∧
    Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.ball (0 : F) 1) ∧ μ 0 = 0

/-- Definitional unfolding of `Complex.IsBanachSchwarzMap`. -/
theorem isBanachSchwarzMap_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (μ : E → F) :
    IsBanachSchwarzMap μ = (DifferentiableOn ℂ μ (Metric.ball (0 : E) 1) ∧
      Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.ball (0 : F) 1) ∧ μ 0 = 0) :=
  rfl

/-- Characterization of `Complex.IsBanachSchwarzMap`. -/
@[simp, grind =]
theorem isBanachSchwarzMap_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : E → F} :
    IsBanachSchwarzMap μ ↔ DifferentiableOn ℂ μ (Metric.ball (0 : E) 1) ∧
      Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.ball (0 : F) 1) ∧ μ 0 = 0 :=
  Iff.rfl

/-- Every Banach Schwarz mapping is complex differentiable on `Metric.ball (0 : E) 1`. -/
theorem IsBanachSchwarzMap.differentiableOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : E → F}
    (hμ : IsBanachSchwarzMap μ) : DifferentiableOn ℂ μ (Metric.ball (0 : E) 1) :=
  hμ.1

/-- Every Banach Schwarz mapping sends `Metric.ball (0 : E) 1` into `Metric.ball (0 : F) 1`. -/
theorem IsBanachSchwarzMap.mapsTo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : E → F} (hμ : IsBanachSchwarzMap μ) :
    Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.ball (0 : F) 1) :=
  hμ.2.1

/-- Every Banach Schwarz mapping fixes the origin. -/
theorem IsBanachSchwarzMap.map_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : E → F} (hμ : IsBanachSchwarzMap μ) :
    μ 0 = 0 :=
  hμ.2.2

/-- Membership in `Complex.IsBanachSchwarzMap` is preserved by agreement on
`Metric.ball (0 : E) 1`. -/
theorem IsBanachSchwarzMap.congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {μ₁ μ₂ : E → F} (hμ : IsBanachSchwarzMap μ₁)
    (heq : Set.EqOn μ₁ μ₂ (Metric.ball (0 : E) 1)) : IsBanachSchwarzMap μ₂ :=
  ⟨hμ.differentiableOn.congr heq.symm,
    fun z hz ↦ by rw [← heq hz]; exact hμ.mapsTo hz,
    (heq (Metric.mem_ball_self zero_lt_one)).symm.trans hμ.map_zero⟩

/-- Composition of Banach Schwarz mappings is a Banach Schwarz mapping. -/
theorem IsBanachSchwarzMap.comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {μ₁ : F → G} {μ₂ : E → F} (h₁ : IsBanachSchwarzMap μ₁) (h₂ : IsBanachSchwarzMap μ₂) :
    IsBanachSchwarzMap (μ₁ ∘ μ₂) :=
  ⟨h₁.differentiableOn.comp h₂.differentiableOn h₂.mapsTo, h₁.mapsTo.comp h₂.mapsTo, by
    rw [Function.comp_apply, h₂.map_zero, h₁.map_zero]⟩

/-- The identity map on any complex normed space is a Banach Schwarz mapping. -/
theorem isBanachSchwarzMap_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsBanachSchwarzMap (id : E → E) :=
  ⟨differentiableOn_id, Set.mapsTo_id _, rfl⟩

/-- The constant zero map between any two complex normed spaces is a Banach Schwarz mapping. -/
theorem isBanachSchwarzMap_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBanachSchwarzMap (fun _ : E ↦ (0 : F)) :=
  ⟨differentiableOn_const 0, fun _ _ ↦ Metric.mem_ball_self zero_lt_one, rfl⟩

/-- On `ℂ → ℂ`, `Complex.IsBanachSchwarzMap` agrees with `Complex.IsSchwarzMap`. -/
theorem isBanachSchwarzMap_iff_isSchwarzMap {f : ℂ → ℂ} :
    IsBanachSchwarzMap f ↔ IsSchwarzMap f := by
  rw [isBanachSchwarzMap_iff, isSchwarzMap_iff]

end BanachSchwarzMap

/-! ### Part 2: Banach Schwarz--Pick inequality and sharpness -/

section BanachSchwarzPick

/-- Monotonicity of `(a + r) / (1 + a * r)` in the first argument `a ≥ 0` for fixed
`r ∈ [0, 1]`. -/
theorem add_div_one_add_mul_le_of_le_left {a₁ a₂ r : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (a₁ + r) / (1 + a₁ * r) ≤ (a₂ + r) / (1 + a₂ * r) := by
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha
  have h1 : 0 < 1 + a₁ * r := by positivity
  have h2 : 0 < 1 + a₂ * r := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : (a₂ + r) * (1 + a₁ * r) - (a₁ + r) * (1 + a₂ * r) =
      (a₂ - a₁) * (1 - r ^ 2) := by ring
  have hnonneg : 0 ≤ (a₂ - a₁) * (1 - r ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ha) (by nlinarith)
  linarith

/-- Monotonicity of `(a + r) / (1 + a * r)` in the second argument `r ≥ 0` for fixed
`a ∈ [0, 1]`. -/
theorem add_div_one_add_mul_le_of_le_right {a r₁ r₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    (a + r₁) / (1 + a * r₁) ≤ (a + r₂) / (1 + a * r₂) := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  have h1 : 0 < 1 + a * r₁ := by positivity
  have h2 : 0 < 1 + a * r₂ := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : (a + r₂) * (1 + a * r₁) - (a + r₁) * (1 + a * r₂) =
      (1 - a ^ 2) * (r₂ - r₁) := by ring
  have hnonneg : 0 ≤ (1 - a ^ 2) * (r₂ - r₁) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr hr)
  linarith

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} (hz0 : z ≠ 0) : ‖(‖z‖ : ℂ)⁻¹ • z‖ = 1 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
    inv_mul_cancel₀ hz_pos.ne']

private lemma norm_smul_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} (hz0 : z ≠ 0) : (‖z‖ : ℂ) • ((‖z‖ : ℂ)⁻¹ • z) = z := by
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma mapsTo_smul_ball_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z₀ : E} (hz₀ : ‖z₀‖ = 1) :
    MapsTo (fun ζ : ℂ ↦ ζ • z₀) (ball (0 : ℂ) 1) (ball (0 : E) 1) := fun ζ hζ ↦ by
  rw [mem_ball_zero_iff, norm_smul, hz₀, mul_one]
  exact mem_ball_zero_iff.mp hζ

/-- **Banach Schwarz--Pick inequality (`[CHPV]`)**: if `f : E → F` is complex differentiable on
`Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into `Metric.closedBall (0 : F) 1`
between arbitrary complex normed spaces `E` and `F`, then for every `z ∈ Metric.ball (0 : E) 1`,
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)`. -/
theorem norm_le_add_norm_zero_div_one_add_mul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : DifferentiableOn ℂ f (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : E) 1) (Metric.closedBall (0 : F) 1))
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  by_cases hfz0 : f z = 0
  · rw [hfz0, norm_zero]
    positivity
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let z₀ : E := (‖z‖ : ℂ)⁻¹ • z
  have hz₀_norm : ‖z₀‖ = 1 := norm_inv_smul_eq_one hz0
  have hzz₀ : (‖z‖ : ℂ) • z₀ = z := norm_smul_inv_smul hz0
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℂ (f z) (norm_ne_zero_iff.mpr hfz0)
  let g : ℂ → ℂ := fun ζ ↦ ℓ (f (ζ • z₀))
  have hslice_maps := mapsTo_smul_ball_of_norm_eq_one hz₀_norm
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ℓ.differentiable.comp_differentiableOn
      (hf.comp (differentiable_id.smul_const z₀).differentiableOn hslice_maps)
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff]
    exact (ℓ.le_opNorm _).trans
      (by simpa [hℓ_norm] using mem_closedBall_zero_iff.mp (hmaps (hslice_maps hζ)))
  have hζ_mem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Real.norm_of_nonneg (norm_nonneg z)] using hz_lt
  have h1d := PaperLib.Complex.norm_le_add_div_one_add_mul hg_diff hg_maps hζ_mem
  have hg_val : ‖g (‖z‖ : ℂ)‖ = ‖f z‖ := by
    have hgz : g (‖z‖ : ℂ) = (‖f z‖ : ℂ) := by
      change ℓ (f ((‖z‖ : ℂ) • z₀)) = (‖f z‖ : ℂ)
      rw [hzz₀]
      simpa using hℓ_apply
    rw [hgz, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hg0_le : ‖g 0‖ ≤ ‖f 0‖ :=
    (ℓ.le_opNorm _).trans_eq (by simp [hℓ_norm])
  have hnorm_cast : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  rw [hg_val, hnorm_cast, add_comm ‖z‖ ‖g 0‖] at h1d
  exact h1d.trans
    (add_div_one_add_mul_le_of_le_left (norm_nonneg _) hg0_le (norm_nonneg z) hz_lt.le)

/-- **Sharpness of the Banach Schwarz--Pick inequality**: for any nontrivial complex normed spaces
`E` and `F`, any `a ∈ [0, 1)`, and any `z ∈ Metric.ball (0 : E) 1`, there exists `f : E → F`
complex differentiable on `Metric.ball (0 : E) 1`, mapping `Metric.ball (0 : E) 1` into
`Metric.ball (0 : F) 1`, with `‖f 0‖ = a` and `‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖)`. -/
theorem exists_mapsTo_ball_norm_zero_eq_and_norm_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial E] [Nontrivial F]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ∃ f : E → F, DifferentiableOn ℂ f (Metric.ball (0 : E) 1) ∧
      Set.MapsTo f (Metric.ball (0 : E) 1) (Metric.ball (0 : F) 1) ∧
      ‖f 0‖ = a ∧ ‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖) := by
  classical
  have hφ_exists : ∃ φ : E →L[ℂ] ℂ, ‖φ‖ = 1 ∧ φ z = (‖z‖ : ℂ) := by
    by_cases hz0 : z = 0
    · subst hz0
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      obtain ⟨φ, hφ_norm, _⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
      exact ⟨φ, hφ_norm, by simp⟩
    · obtain ⟨φ, hφ_norm, hφz⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz0)
      exact ⟨φ, hφ_norm, hφz⟩
  obtain ⟨φ, hφ_norm, hφz⟩ := hφ_exists
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  let y : F := (‖y₀‖ : ℂ)⁻¹ • y₀
  have hy_norm : ‖y‖ = 1 := norm_inv_smul_eq_one hy₀
  let f₀ : E → F := fun w ↦ ((φ w + (a : ℂ)) / (1 + (a : ℂ) * φ w)) • y
  let f : E → F := fun w ↦ if w ∈ ball (0 : E) 1 then f₀ w else 0
  have ha_norm : ‖(-(a : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0]
    exact ha1
  have hφ_lt : ∀ w ∈ ball (0 : E) 1, ‖φ w‖ < 1 := fun w hw ↦ by
    calc ‖φ w‖ ≤ ‖φ‖ * ‖w‖ := φ.le_opNorm w
      _ = ‖w‖ := by rw [hφ_norm, one_mul]
      _ < 1 := mem_ball_zero_iff.mp hw
  have hden_ne : ∀ w ∈ ball (0 : E) 1, (1 : ℂ) + (a : ℂ) * φ w ≠ 0 := fun w hw ↦ by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (hφ_lt w hw).le ha_norm
    simpa [map_neg, Complex.conj_ofReal] using h
  have hf₀_diff : DifferentiableOn ℂ f₀ (ball (0 : E) 1) := fun w hw ↦ by
    have hnum : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ + (a : ℂ)) (φ w) :=
      differentiableAt_id.fun_add (differentiableAt_const (a : ℂ))
    have hden : DifferentiableAt ℂ (fun ζ : ℂ ↦ (1 : ℂ) + (a : ℂ) * ζ) (φ w) :=
      (differentiableAt_const (1 : ℂ)).fun_add
        ((differentiableAt_const (a : ℂ)).fun_mul differentiableAt_id)
    have hquot : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ + (a : ℂ)) / (1 + (a : ℂ) * ζ)) (φ w) :=
      hnum.fun_div hden (hden_ne w hw)
    exact ((hquot.comp w φ.differentiableAt).smul_const y).differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f (ball (0 : E) 1) :=
    hf₀_diff.congr fun w hw ↦ by simp only [f, hw, ite_true]
  have hf_maps : MapsTo f (ball (0 : E) 1) (ball (0 : F) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    simp only [f, hw, ite_true, f₀, norm_smul, hy_norm, mul_one]
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (hφ_lt w hw) ha_norm
    simpa [TauCeti.pseudoHyperbolicExpr_def, map_neg, Complex.conj_ofReal,
      sub_neg_eq_add] using hlt
  have hf0 : ‖f 0‖ = a := by
    have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
    simp only [f, h0, ite_true, f₀, map_zero, zero_add, mul_zero, add_zero, div_one,
      norm_smul, hy_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0]
  have hfz : ‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖) := by
    have hfz_eq : f z = f₀ z := by simp only [f, hz, ite_true]
    rw [hfz_eq]
    dsimp only [f₀]
    have hreal : (φ z + (a : ℂ)) / (1 + (a : ℂ) * φ z) =
        (((a + ‖z‖) / (1 + a * ‖z‖) : ℝ) : ℂ) := by
      rw [hφz]
      push_cast
      ring
    have hnn : 0 ≤ (a + ‖z‖) / (1 + a * ‖z‖) := by positivity
    rw [norm_smul, hy_norm, mul_one, hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact ⟨f, hf_diff, hf_maps, hf0, hfz⟩

end BanachSchwarzPick

/-! ### Part 3: Higher-order Banach Schwarz inequality -/

section HigherOrderBanachSchwarz

/-- **Higher-order Banach Schwarz inequality (`[GK2003, Lemma 6.1.28]`)**: if `μ : E → F` is
complex differentiable on `Metric.ball (0 : E) 1` into a complex Banach space `F`
(`[CompleteSpace F]`), maps `Metric.ball (0 : E) 1` into `Metric.closedBall (0 : F) 1`, and
satisfies `iteratedFDeriv ℂ j μ 0 = 0` for all `j < k`, then `‖μ z‖ ≤ ‖z‖ ^ k` for every
`z ∈ Metric.ball (0 : E) 1`. -/
theorem norm_le_norm_pow_of_iteratedFDeriv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {μ : E → F} (hf : DifferentiableOn ℂ μ (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo μ (Metric.ball (0 : E) 1) (Metric.closedBall (0 : F) 1))
    (k : ℕ) (hvan : ∀ j < k, iteratedFDeriv ℂ j μ 0 = 0)
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖μ z‖ ≤ ‖z‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using mem_closedBall_zero_iff.mp (hmaps hz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hμ0 : μ 0 = 0 := by
    have h0 := DFunLike.congr_fun (hvan 0 hk_pos) (fun _ : Fin 0 ↦ (0 : E))
    simpa [iteratedFDeriv_zero_apply] using h0
  by_cases hz0 : z = 0
  · subst hz0
    simp [hμ0]
  by_cases hμz0 : μ z = 0
  · rw [hμz0, norm_zero]
    positivity
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let z₀ : E := (‖z‖ : ℂ)⁻¹ • z
  have hz₀_norm : ‖z₀‖ = 1 := norm_inv_smul_eq_one hz0
  have hzz₀ : (‖z‖ : ℂ) • z₀ = z := norm_smul_inv_smul hz0
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℂ (μ z) (norm_ne_zero_iff.mpr hμz0)
  let φ : ℂ → F := fun ζ ↦ μ (ζ • z₀)
  let g : ℂ → ℂ := ℓ ∘ φ
  have hslice_maps := mapsTo_smul_ball_of_norm_eq_one hz₀_norm
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    hf.comp (differentiable_id.smul_const z₀).differentiableOn hslice_maps
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ℓ.differentiable.comp_differentiableOn hφ_diff
  have hg0 : g 0 = 0 := by simp [g, φ, hμ0]
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := fun ζ hζ ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    exact (ℓ.le_opNorm _).trans
      (by simpa [hℓ_norm] using mem_closedBall_zero_iff.mp (hmaps (hslice_maps hζ)))
  have hφ_cd : ContDiffAt ℂ ω φ 0 :=
    (hφ_diff.contDiffOn_of_completeSpace isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)
  have hvan_g : ∀ j < n + 1, taylorCoeffZero g j = 0 := by
    intro j hj
    have hφj : iteratedDeriv j φ 0 = 0 := by
      rw [show φ = fun t : ℂ ↦ μ (t • z₀) from rfl,
        hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ (by simp) j, zero_smul, hvan j hj,
        zero_apply]
    have hcomp := ℓ.iteratedFDeriv_comp_left hφ_cd (le_top : (j : WithTop ℕ∞) ≤ ω)
    have hgj : iteratedDeriv j g 0 = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, show g = ℓ ∘ φ from rfl, hcomp,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ← iteratedDeriv_eq_iteratedFDeriv, hφj, map_zero]
    rw [taylorCoeffZero_def, hgj, zero_div]
  obtain ⟨hg_fac, _⟩ :=
    PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero (n + 1) hg_diff hvan_g
  let q : ℂ → ℂ := PaperLib.Complex.originQuotient (n + 1) g
  have hq_cont : ContinuousAt q 0 :=
    (PaperLib.Complex.differentiableOn_originQuotient (n + 1) hg_diff).continuousOn.continuousAt
      (ball_mem_nhds 0 one_pos)
  have hwq_tendsto : Tendsto (fun w : ℂ ↦ w * q w) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ w * q w) 0 := continuousAt_id.mul hq_cont
    simpa [zero_mul] using hcont.tendsto
  have hwq_o : (fun w : ℂ ↦ w * q w) =o[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr hwq_tendsto
  have hpow_O : (fun w : ℂ ↦ w ^ n) =O[𝓝 0] (fun w : ℂ ↦ ‖w - 0‖ ^ n) :=
    (Asymptotics.isBigO_refl (fun w : ℂ ↦ w ^ n) (𝓝 0)).norm_right.congr_right fun w ↦ by
      simp [norm_pow]
  have h_o : (fun w : ℂ ↦ g w - g 0) =o[𝓝 0] (fun w : ℂ ↦ ‖w - 0‖ ^ n) := by
    have hfun : (fun w : ℂ ↦ g w - g 0) = fun w : ℂ ↦ w ^ n * (w * q w) := funext fun w ↦ by
      rw [hg0, sub_zero, hg_fac w, pow_succ]
      ring
    rw [hfun]
    simpa only [mul_one] using hpow_O.mul_isLittleO hwq_o
  have hζ_mem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Real.norm_of_nonneg (norm_nonneg z)] using hz_lt
  have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg_diff hg_maps h_o hζ_mem
  have hg_val : ‖g (‖z‖ : ℂ)‖ = ‖μ z‖ := by
    have hgz : g (‖z‖ : ℂ) = (‖μ z‖ : ℂ) := by
      change ℓ (μ ((‖z‖ : ℂ) • z₀)) = (‖μ z‖ : ℂ)
      rw [hzz₀]
      simpa using hℓ_apply
    rw [hgz, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hnorm_cast : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  simpa [dist_eq_norm, hg0, hg_val, hnorm_cast] using hsch

/-- If `μ : E → F` is a Banach Schwarz mapping into a complex Banach space `F` (`[CompleteSpace F]`)
with a zero of order `k` at `0`, then `‖μ z‖ ≤ ‖z‖ ^ k` for all `z ∈ Metric.ball (0 : E) 1`. -/
theorem IsBanachSchwarzMap.norm_le_pow_of_hasZeroOrderAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {μ : E → F} (hμ : IsBanachSchwarzMap μ) {k : ℕ} (hord : HasZeroOrderAt μ k)
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖μ z‖ ≤ ‖z‖ ^ k :=
  norm_le_norm_pow_of_iteratedFDeriv_eq_zero hμ.differentiableOn
    (hμ.mapsTo.mono_right Metric.ball_subset_closedBall) k
    ((hasZeroOrderAt_iff μ k).mp hord).1 hz

/-- On any nontrivial complex normed space `E`, `id : E → E` is a Banach Schwarz mapping with a
zero of order `1` at the origin. -/
theorem isBanachSchwarzMap_and_hasZeroOrderAt_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] :
    IsBanachSchwarzMap (id : E → E) ∧ HasZeroOrderAt (id : E → E) 1 :=
  ⟨isBanachSchwarzMap_id, hasZeroOrderAt_id_one⟩

/-- For any nontrivial complex normed spaces `E` and `F` and any `1 ≤ k`, there exists a Banach
Schwarz mapping `μ : E → F` having a zero of order `k` at the origin. -/
theorem exists_isBanachSchwarzMap_and_hasZeroOrderAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial E] [Nontrivial F]
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ : E → F, IsBanachSchwarzMap μ ∧ HasZeroOrderAt μ k := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  obtain ⟨φ, hφ_norm, hφx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  let x' : E := (‖x‖ : ℂ)⁻¹ • x
  have hφx' : φ x' = 1 := by
    have hnx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    dsimp only [x']
    rw [map_smul, hφx, smul_eq_mul]
    exact inv_mul_cancel₀ hnx
  let y' : F := (‖y‖ : ℂ)⁻¹ • y
  have hy'_norm : ‖y'‖ = 1 := norm_inv_smul_eq_one hy
  have hy'_ne : y' ≠ 0 := norm_ne_zero_iff.mp (by rw [hy'_norm]; exact one_ne_zero)
  let g : ℂ → F := fun ζ ↦ (ζ ^ k) • y'
  have hg_cd : ContDiff ℂ ω g := (contDiff_id.pow k).smul contDiff_const
  let μ : E → F := g ∘ φ
  refine ⟨μ, ⟨?_, ?_, ?_⟩, (hasZeroOrderAt_iff μ k).mpr ⟨fun j hj ↦ ?_, fun hk0 ↦ ?_⟩⟩
  · exact (((differentiable_id.pow k).comp φ.differentiable).smul_const y').differentiableOn
  · intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have hφz_lt : ‖φ z‖ < 1 := by
      calc ‖φ z‖ ≤ ‖φ‖ * ‖z‖ := φ.le_opNorm z
        _ = ‖z‖ := by rw [hφ_norm, one_mul]
        _ < 1 := hz
    have hpow_lt : ‖φ z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) hφz_lt (by omega)
    simpa [μ, g, norm_smul, hy'_norm] using hpow_lt
  · simp [μ, g, zero_pow (by omega : k ≠ 0)]
  · have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (φ : E →L[ℂ] ℂ) hg_cd (0 : E)
      (le_top : (j : WithTop ℕ∞) ≤ ω)
    have hgj : iteratedFDeriv ℂ j g 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro m
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        show iteratedDeriv j g 0 = iteratedDeriv j (fun ζ : ℂ ↦ ζ ^ k) 0 • y' from
          iteratedDeriv_smul_const (by fun_prop) y',
        iteratedDeriv_fun_pow_zero, ite_eq_right hj.ne, Nat.cast_zero, zero_smul, smul_zero,
        _root_.zero_apply]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hgj,
      _root_.zero_apply, _root_.zero_apply]
  · have happ := DFunLike.congr_fun hk0 (fun _ : Fin k ↦ x')
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (φ : E →L[ℂ] ℂ) hg_cd (0 : E)
      (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
    simp only [map_zero, hφx'] at happ
    rw [← iteratedDeriv_eq_iteratedFDeriv,
      show iteratedDeriv k g 0 = iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ k) 0 • y' from
        iteratedDeriv_smul_const (by fun_prop) y',
      iteratedDeriv_fun_pow_zero] at happ
    simp only [↓reduceIte] at happ
    exact hy'_ne
      ((smul_eq_zero.mp happ).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

end HigherOrderBanachSchwarz

/-! ### Part 4: Ruscheweyh higher-order Schwarz--Pick inequality and Banach slice bounds -/

section RuscheweyhSchwarzPick

private lemma iteratedDeriv_sum_range_zero (c : ℕ → ℂ) {N j : ℕ} (hj : j < N) :
    iteratedDeriv j (fun w : ℂ ↦ ∑ n ∈ Finset.range N, c n * w ^ n) 0 =
      (j.factorial : ℂ) * c j := by
  have hcd : ∀ n ∈ Finset.range N, ContDiffAt ℂ j (fun w : ℂ ↦ c n * w ^ n) 0 :=
    fun n _ ↦ by fun_prop
  rw [iteratedDeriv_fun_sum hcd, Finset.sum_eq_single j]
  · rw [iteratedDeriv_const_mul_field (c j) (fun w : ℂ ↦ w ^ j),
      iteratedDeriv_fun_pow_zero]
    simp [mul_comm]
  · intro n _ hne
    rw [iteratedDeriv_const_mul_field (c n) (fun w : ℂ ↦ w ^ n),
      iteratedDeriv_fun_pow_zero]
    simp [hne.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hj) hnot

private lemma ascFactorial_eq_choose_mul_factorial (r m : ℕ) :
    (r + 1).ascFactorial m = (r + m).choose r * m.factorial := by
  apply Nat.mul_left_cancel r.factorial_pos
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
  rw [Nat.add_sub_cancel_left] at h
  calc r.factorial * (r + 1).ascFactorial m
      = (r + m).factorial := Nat.factorial_mul_ascFactorial r m
    _ = (r + m).choose r * r.factorial * m.factorial := h.symm
    _ = r.factorial * ((r + m).choose r * m.factorial) := by ring

private lemma iteratedDeriv_one_sub_mul_inv_pow (c : ℂ) (m r : ℕ) {ζ : ℂ}
    (hζ : 1 - c * ζ ≠ 0) :
    iteratedDeriv m (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) ζ =
      ((Nat.ascFactorial (r + 1) m : ℕ) : ℂ) * c ^ m *
        ((1 - c * ζ)⁻¹) ^ (r + 1 + m) := by
  induction m generalizing r with
  | zero => simp [Nat.ascFactorial_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    let U : Set ℂ := {t : ℂ | 1 - c * t ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_compl_singleton.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hderiv_ev : deriv (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) =ᶠ[𝓝 ζ]
        fun t : ℂ ↦ (((r + 1 : ℕ) : ℂ) * c) * ((1 - c * t)⁻¹) ^ ((r + 1) + 1) := by
      filter_upwards [hU_open.mem_nhds hζ] with t ht
      have ht_line : HasDerivAt (fun s : ℂ ↦ 1 - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
      have ht_inv : HasDerivAt (fun s : ℂ ↦ (1 - c * s)⁻¹) (-(-c) / (1 - c * t) ^ 2) t :=
        ht_line.inv ht
      have ht_pow := ht_inv.fun_pow (r + 1)
      rw [ht_pow.deriv, Nat.add_sub_cancel]
      have hid : ((1 - c * t)⁻¹) ^ r * (-(-c) / (1 - c * t) ^ 2) =
          c * ((1 - c * t)⁻¹) ^ ((r + 1) + 1) := by
        rw [neg_neg, div_eq_mul_inv, ← inv_pow]
        ring
      rw [mul_assoc, hid]
      ring
    rw [hderiv_ev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (r + 1)]
    have hasc : (r + 1) * (r + 1 + 1).ascFactorial m = (r + 1).ascFactorial (m + 1) := by
      rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]
    have hascC : ((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ) =
        (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) := by
      exact_mod_cast hasc
    calc (((r + 1 : ℕ) : ℂ) * c) *
          ((((r + 2).ascFactorial m : ℕ) : ℂ) * c ^ m *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + 1 + m))
        = (((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ)) * (c * c ^ m) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by ring_nf
      _ = (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) * c ^ (m + 1) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by
          rw [hascC, ← pow_succ']

/-- **Ruscheweyh higher-order Schwarz--Pick inequality (`[R1985, Theorem 2]`, `[DP2008]`)**:
if `f : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every `1 ≤ k` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv k f z / k!‖ ≤ (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1)`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z / (k.factorial : ℂ)‖ ≤
      (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnegz_lt : ‖-z‖ < 1 := by simpa using hz_lt
  let ψ : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - starRingEnd ℂ (-z) * w)
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - z) / (1 - starRingEnd ℂ z * ζ)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegz_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnegz_lt
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz_lt
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_lt
  have hinv : ∀ ζ ∈ ball (0 : ℂ) 1, ψ (φ ζ) = ζ := fun ζ hζ ↦
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_lt hζ
  have hψ0 : ψ 0 = z := by simp [ψ]
  let g : ℂ → ℂ := f ∘ ψ
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.comp hψ_diff hψ_maps
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := hmaps.comp hψ_maps
  have hg0 : g 0 = f z := by simp [g, hψ0]
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have hb_le : ∀ {n : ℕ}, 1 ≤ n → ‖b n‖ ≤ 1 - ‖f z‖ ^ 2 := fun {n} hn ↦ by
    simpa [b, hg0] using norm_taylorCoeff_le_one_sub_sq hg_diff hg_maps hn
  let P : ℂ → ℂ := fun w ↦ ∑ n ∈ Finset.range (k + 1), b n * w ^ n
  let r : ℂ → ℂ := fun w ↦ g w - P w
  have hP_diff : DifferentiableOn ℂ P (ball (0 : ℂ) 1) :=
    (Differentiable.fun_sum fun n _ ↦
      (differentiable_const _).mul (differentiable_pow n)).differentiableOn
  have hr_diff : DifferentiableOn ℂ r (ball (0 : ℂ) 1) := hg_diff.sub hP_diff
  have hvan_r : ∀ j < k + 1, taylorCoeffZero r j = 0 := fun j hj ↦ by
    have hg_cd : ContDiffAt ℂ j g 0 :=
      ((hg_diff.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)).of_le le_top
    have hP_cd : ContDiffAt ℂ j P 0 :=
      ((hP_diff.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)).of_le le_top
    have hsub : iteratedDeriv j r 0 = iteratedDeriv j g 0 - iteratedDeriv j P 0 := by
      change iteratedDeriv j (g - P) 0 = _
      exact iteratedDeriv_sub hg_cd hP_cd
    have hPj : iteratedDeriv j P 0 = (j.factorial : ℂ) * b j :=
      iteratedDeriv_sum_range_zero b hj
    have hfact_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hgj : iteratedDeriv j g 0 = (j.factorial : ℂ) * b j := by
      dsimp only [b]
      rw [mul_div_cancel₀ _ hfact_ne]
    rw [taylorCoeffZero_def, hsub, hPj, hgj, sub_self, zero_div]
  obtain ⟨hr_fac, _⟩ :=
    PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero (k + 1) hr_diff hvan_r
  let q : ℂ → ℂ := PaperLib.Complex.originQuotient (k + 1) r
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    PaperLib.Complex.differentiableOn_originQuotient (k + 1) hr_diff
  let hfun : ℕ → ℂ → ℂ := fun n ζ ↦ b n * ((1 - starRingEnd ℂ z * ζ)⁻¹) ^ n
  let G : ℕ → ℂ → ℂ := fun n ζ ↦ (ζ - z) ^ n • hfun n ζ
  let S₁ : ℂ → ℂ := fun _ ↦ b 0
  let S₂ : ℂ → ℂ := fun ζ ↦ ∑ n ∈ Finset.Icc 1 k, G n ζ
  let H : ℂ → ℂ := fun ζ ↦ (ζ - z) * ((1 - starRingEnd ℂ z * ζ)⁻¹) ^ (k + 1) * q (φ ζ)
  let S₃ : ℂ → ℂ := fun ζ ↦ (ζ - z) ^ k • H ζ
  have hsplit_eq : Set.EqOn f (fun ζ ↦ S₁ ζ + S₂ ζ + S₃ ζ) (ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hfζ : f ζ = g (φ ζ) := by
      dsimp only [g]
      rw [Function.comp_apply, hinv ζ hζ]
    have hg_eq : g (φ ζ) = P (φ ζ) + r (φ ζ) := by
      dsimp only [r]
      ring
    have hrange : P (φ ζ) = S₁ ζ + S₂ ζ := by
      have hset : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      dsimp only [P, S₁, S₂]
      rw [hset, Finset.sum_insert (by simp)]
      simp only [pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [G, hfun, φ]
      rw [div_pow, div_eq_mul_inv, inv_pow, smul_eq_mul]
      ring
    have hrem : r (φ ζ) = S₃ ζ := by
      rw [hr_fac (φ ζ)]
      dsimp only [S₃, H, φ]
      rw [div_pow, div_eq_mul_inv, inv_pow, smul_eq_mul, pow_succ', pow_succ']
      ring
    rw [hfζ, hg_eq, hrange, hrem]
  have hden_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 - starRingEnd ℂ z * ζ)⁻¹) (ball 0 1) := by
    intro ζ hζ
    have hne := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hz
    exact ((differentiableWithinAt_const 1).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).inv hne
  have hhfun_cd : ∀ n : ℕ, ContDiffAt ℂ k (hfun n) z := fun n ↦ by
    have hd : DifferentiableOn ℂ (hfun n) (ball (0 : ℂ) 1) :=
      (hden_diff.pow n).const_mul (b n)
    exact ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).of_le le_top
  have hG_cd : ∀ n : ℕ, ContDiffAt ℂ k (G n) z := fun n ↦ by
    have hpow : ContDiffAt ℂ k (fun ζ : ℂ ↦ (ζ - z) ^ n) z := by fun_prop
    exact hpow.smul (hhfun_cd n)
  have hS₁_cd : ContDiffAt ℂ k S₁ z := contDiffAt_const
  have hS₂_cd : ContDiffAt ℂ k S₂ z :=
    ContDiffAt.sum fun n _ ↦ hG_cd n
  have hH_cd : ContDiffAt ℂ k H z := by
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
      ((differentiableOn_id.sub (differentiableOn_const z)).mul (hden_diff.pow (k + 1))).mul
        (hq_diff.comp hφ_diff hφ_maps)
    exact ((hH_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).of_le le_top
  have hS₃_cd : ContDiffAt ℂ k S₃ z :=
    ((by fun_prop : ContDiffAt ℂ k (fun ζ : ℂ ↦ (ζ - z) ^ k) z)).smul hH_cd
  have hderiv_f : iteratedDeriv k f z = ∑ n ∈ Finset.Icc 1 k, iteratedDeriv k (G n) z := by
    have hev : f =ᶠ[𝓝 z] fun ζ ↦ S₁ ζ + S₂ ζ + S₃ ζ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hsplit_eq
    have hk_ne : k ≠ 0 := by omega
    have h1 : iteratedDeriv k S₁ z = 0 := by
      dsimp only [S₁]
      rw [iteratedDeriv_const]
      simp [hk_ne]
    have h3 : iteratedDeriv k S₃ z = 0 := by
      dsimp only [S₃]
      rw [TauCeti.iteratedDeriv_pow_sub_smul_self hH_cd]
      have hHz : H z = 0 := by simp [H]
      rw [hHz, smul_zero]
    have hS₁₂_cd : ContDiffAt ℂ k (S₁ + S₂) z := hS₁_cd.add hS₂_cd
    rw [hev.iteratedDeriv_eq k, show (fun ζ ↦ S₁ ζ + S₂ ζ + S₃ ζ) = (S₁ + S₂) + S₃ from rfl,
      iteratedDeriv_add hS₁₂_cd hS₃_cd, iteratedDeriv_add hS₁_cd hS₂_cd,
      h1, h3, zero_add, add_zero]
    exact iteratedDeriv_fun_sum fun n _ ↦ hG_cd n
  have hzz : 1 - starRingEnd ℂ z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hterm : ∀ n ∈ Finset.Icc 1 k,
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (G n) z =
        b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n) *
          ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ k := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
    let r_idx : ℕ := n - 1
    let m : ℕ := k - n
    have hr_succ : r_idx + 1 = n := Nat.sub_add_cancel hn1
    have hkm : r_idx + 1 + m = k := by dsimp [r_idx, m]; omega
    have hcd_m : ContDiffAt ℂ (n + m : ℕ) (hfun n) z := by
      rw [show n + m = k by omega]
      exact hhfun_cd n
    have hleib := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul n m
      (by simpa [Nat.cast_add] using hcd_m)
    rw [show n + m = k by omega] at hleib
    change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (G n) z = _
    rw [smul_eq_mul, smul_eq_mul] at hleib
    rw [hleib]
    have hinv_m : iteratedDeriv m (hfun n) z =
        b n * (((Nat.ascFactorial (r_idx + 1) m : ℕ) : ℂ) * (starRingEnd ℂ z) ^ m *
          ((1 - starRingEnd ℂ z * z)⁻¹) ^ k) := by
      dsimp only [hfun]
      rw [iteratedDeriv_const_mul_field (b n), ← hr_succ,
        iteratedDeriv_one_sub_mul_inv_pow (starRingEnd ℂ z) m r_idx
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hz), hkm]
    rw [hinv_m, hzz]
    have hasc : (Nat.ascFactorial (r_idx + 1) m : ℂ) =
        ((r_idx + m).choose r_idx : ℂ) * (m.factorial : ℂ) := by
      exact_mod_cast ascFactorial_eq_choose_mul_factorial r_idx m
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrm : r_idx + m = k - 1 := by dsimp [r_idx, m]; omega
    rw [hasc, hrm]
    field_simp [hm_ne]
    ring
  have hquot_eq : iteratedDeriv k f z / (k.factorial : ℂ) =
      (∑ n ∈ Finset.Icc 1 k,
        b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n)) *
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ k := by
    rw [div_eq_inv_mul, hderiv_f, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsum_bin : ∑ n ∈ Finset.Icc 1 k, ((k - 1).choose (n - 1) : ℝ) * ‖z‖ ^ (k - n) =
      (1 + ‖z‖) ^ (k - 1) := by
    have hbij : ∑ n ∈ Finset.Icc 1 k, ((k - 1).choose (n - 1) : ℝ) * ‖z‖ ^ (k - n) =
        ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * ‖z‖ ^ ((k - 1) - j) :=
      Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by simp⟩)
        (fun n hn ↦ by
          have := (Finset.mem_Icc.mp hn).1
          rw [show (k - 1) - (n - 1) = k - n by omega])
    rw [hbij, show k = (k - 1) + 1 by omega]
    calc ∑ j ∈ Finset.range ((k - 1) + 1), ((k - 1).choose j : ℝ) * ‖z‖ ^ ((k - 1) - j)
        = ∑ j ∈ Finset.range ((k - 1) + 1),
            (1 : ℝ) ^ j * ‖z‖ ^ ((k - 1) - j) * ((k - 1).choose j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul, mul_comm]
      _ = (1 + ‖z‖) ^ (k - 1) := (add_pow (1 : ℝ) ‖z‖ (k - 1)).symm
  have hsum_norm : ‖∑ n ∈ Finset.Icc 1 k,
      b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n)‖ ≤
      (1 - ‖f z‖ ^ 2) * (1 + ‖z‖) ^ (k - 1) := by
    calc ‖∑ n ∈ Finset.Icc 1 k,
          b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n)‖
        ≤ ∑ n ∈ Finset.Icc 1 k,
            ‖b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 k, ‖b n‖ * ((k - 1).choose (n - 1) : ℝ) * ‖z‖ ^ (k - n) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
      _ ≤ ∑ n ∈ Finset.Icc 1 k,
            (1 - ‖f z‖ ^ 2) * ((k - 1).choose (n - 1) : ℝ) * ‖z‖ ^ (k - n) :=
          Finset.sum_le_sum fun n hn ↦ by have hle := hb_le (Finset.mem_Icc.mp hn).1; gcongr
      _ = (1 - ‖f z‖ ^ 2) *
            ∑ n ∈ Finset.Icc 1 k, ((k - 1).choose (n - 1) : ℝ) * ‖z‖ ^ (k - n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (1 - ‖f z‖ ^ 2) * (1 + ‖z‖) ^ (k - 1) := by rw [hsum_bin]
  rw [hquot_eq, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg h1z2_pos.le]
  calc ‖∑ n ∈ Finset.Icc 1 k,
        b n * (((k - 1).choose (n - 1) : ℕ) : ℂ) * (starRingEnd ℂ z) ^ (k - n)‖ *
        ((1 - ‖z‖ ^ 2)⁻¹) ^ k
      ≤ ((1 - ‖f z‖ ^ 2) * (1 + ‖z‖) ^ (k - 1)) * ((1 - ‖z‖ ^ 2)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hsum_norm (by positivity)
    _ = (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) := by
        rw [inv_pow, div_eq_mul_inv]; ring

/-- **Ruscheweyh higher-order Schwarz--Pick inequality (`[R1985, Theorem 2]`, `[DP2008]`)**:
if `f : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every `1 ≤ k` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv k f z‖ ≤ k! * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1)`. -/
theorem norm_iteratedDeriv_le_of_mapsTo_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) := by
  have hdiv := norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball hf hmaps hk hz
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul := mul_le_mul_of_nonneg_left hdiv hfact_pos.le
  have hlhs : (k.factorial : ℝ) * ‖iteratedDeriv k f z / (k.factorial : ℂ)‖ =
      ‖iteratedDeriv k f z‖ := by
    rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hfact_pos.ne']
  rw [hlhs] at hmul
  exact hmul.trans_eq (by ring)

/-- **Banach-space slice Ruscheweyh Schwarz--Pick inequality**: if `F : E → ℂ` is complex
differentiable on `Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every `1 ≤ k` and `z ∈ Metric.ball (0 : E) 1`,
`‖D^k F(z)(z, …, z)‖ ≤ k! * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) * ‖z‖ ^ k`.
-/
theorem norm_iteratedFDeriv_diag_le_of_mapsTo_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} (hf : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖iteratedFDeriv ℂ k F z (fun _ ↦ z)‖ ≤
      (k.factorial : ℝ) * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ k * (1 + ‖z‖) ^ (k - 1) *
        ‖z‖ ^ k := by
  by_cases hz0 : z = 0
  · subst hz0
    have hzero : iteratedFDeriv ℂ k F 0 (fun _ ↦ (0 : E)) = 0 :=
      (iteratedFDeriv ℂ k F 0).map_coord_zero ⟨0, hk⟩ rfl
    rw [hzero, norm_zero, norm_zero]
    rw [zero_pow (by omega : k ≠ 0), mul_zero]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let z₀ : E := (‖z‖ : ℂ)⁻¹ • z
  have hz₀_norm : ‖z₀‖ = 1 := norm_inv_smul_eq_one hz0
  have hzz₀ : (‖z‖ : ℂ) • z₀ = z := norm_smul_inv_smul hz0
  let f : ℂ → ℂ := fun ζ ↦ F (ζ • z₀)
  have hslice_maps := mapsTo_smul_ball_of_norm_eq_one hz₀_norm
  have hf_slice : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hf.comp (differentiable_id.smul_const z₀).differentiableOn hslice_maps
  have hmaps_slice : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    hmaps.comp hslice_maps
  have hζ_mem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Real.norm_of_nonneg (norm_nonneg z)] using hz_lt
  have hiter_eq : iteratedDeriv k f (‖z‖ : ℂ) = iteratedFDeriv ℂ k F z (fun _ ↦ z₀) := by
    have hnorm_lt : ‖(‖z‖ : ℂ)‖ * ‖z₀‖ < 1 := by
      simpa [Real.norm_of_nonneg (norm_nonneg z), hz₀_norm] using hz_lt
    have h1 := hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ hnorm_lt k
    rwa [hzz₀] at h1
  have hscale : iteratedFDeriv ℂ k F z (fun _ ↦ z) =
      (‖z‖ : ℂ) ^ k • iteratedFDeriv ℂ k F z (fun _ ↦ z₀) := by
    have h := (iteratedFDeriv ℂ k F z).map_smul_univ (fun _ : Fin k ↦ (‖z‖ : ℂ)) (fun _ ↦ z₀)
    simpa only [hzz₀, Finset.prod_const, Finset.card_fin] using h
  have hnorm_eq : ‖iteratedFDeriv ℂ k F z (fun _ ↦ z)‖ =
      ‖z‖ ^ k * ‖iteratedDeriv k f (‖z‖ : ℂ)‖ := by
    rw [hscale, hiter_eq, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z)]
  have h1d := norm_iteratedDeriv_le_of_mapsTo_ball hf_slice hmaps_slice hk hζ_mem
  have hfz_eq : f (‖z‖ : ℂ) = F z := by simp [f, hzz₀]
  have hnorm_cast : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  rw [hfz_eq, hnorm_cast] at h1d
  rw [hnorm_eq]
  exact (mul_le_mul_of_nonneg_left h1d (pow_nonneg (norm_nonneg z) k)).trans_eq (mul_comm _ _)

/-- **First-order Banach-space Schwarz--Pick slice inequality**: if `F : E → ℂ` is complex
differentiable on `Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every `z ∈ Metric.ball (0 : E) 1`,
`‖fderiv ℂ F z z‖ ≤ (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) * ‖z‖`. -/
theorem norm_fderiv_diag_le_of_mapsTo_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} (hf : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖fderiv ℂ F z z‖ ≤ (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) * ‖z‖ := by
  simpa [iteratedFDeriv_one_apply] using
    norm_iteratedFDeriv_diag_le_of_mapsTo_ball hf hmaps le_rfl hz

/-- **Second-order Banach-space Schwarz--Pick slice inequality**: if `F : E → ℂ` is complex
differentiable on `Metric.ball (0 : E) 1` and maps `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : ℂ) 1`, then for every `z ∈ Metric.ball (0 : E) 1`,
`‖D^2 F(z)(z, z)‖ ≤ 2 * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) * ‖z‖ ^ 2`. -/
theorem norm_iteratedFDeriv_two_diag_le_of_mapsTo_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} (hf : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖iteratedFDeriv ℂ 2 F z (fun _ ↦ z)‖ ≤
      2 * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) * ‖z‖ ^ 2 := by
  simpa using norm_iteratedFDeriv_diag_le_of_mapsTo_ball hf hmaps (k := 2) (by decide) hz

end RuscheweyhSchwarzPick

end Complex

end
