/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Carathéodory and Classical Solutions of the 1D Schrödinger Equation

Carathéodory solution predicate `ODE.IsSchrodingerSol Q ρ y` for `-y'' + Q(x) y = ρ² y` on `ℝ`
with locally integrable potential `Q : ℝ → ℂ`, closure and symmetry operations, twice-differentiable
classical equivalence, Wronskian constancy via Fubini integration, and global Cauchy IVP uniqueness
under standard Lean axioms.

## Main declarations

- `ODE.IsSchrodingerSol`, `ODE.isSchrodingerSol_def`, `ODE.isSchrodingerSol_iff`.
- Closure & symmetries: `ODE.isSchrodingerSol_zero`, `ODE.IsSchrodingerSol.neg`,
  `ODE.IsSchrodingerSol.const_mul`, `ODE.IsSchrodingerSol.add`, `ODE.IsSchrodingerSol.sub`,
  `ODE.IsSchrodingerSol.star`, `ODE.IsSchrodingerSol.comp_neg`.
- Classical bridge & uniqueness: `ODE.IsSchrodingerSol.hasDerivAt_deriv`,
  `ODE.IsSchrodingerSol.neg_deriv_deriv_add_mul`, `ODE.isSchrodingerSol_of_classical`,
  `ODE.IsSchrodingerSol.wronskian_eq`, `ODE.eq_zero_of_isSchrodingerSol_eq_zero`.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Metric Set Topology

/-- A function `y : ℝ → ℂ` is a **Carathéodory solution** of `-y'' + Q(x) y = ρ² y` on `ℝ` if
`y` is differentiable with continuous `y'` and `y'(b) - y'(a) = ∫_{a}^{b} (Q(t) - ρ²) y(t) dt`. -/
def IsSchrodingerSol (Q : ℝ → ℂ) (ρ : ℂ) (y : ℝ → ℂ) : Prop :=
  Differentiable ℝ y ∧ Continuous (deriv y) ∧
    ∀ a b : ℝ, deriv y b - deriv y a = ∫ t in a..b, (Q t - ρ ^ 2) * y t

/-- Definitional formula for `ODE.IsSchrodingerSol`. -/
theorem isSchrodingerSol_def (Q : ℝ → ℂ) (ρ : ℂ) (y : ℝ → ℂ) :
    IsSchrodingerSol Q ρ y = (Differentiable ℝ y ∧ Continuous (deriv y) ∧
      ∀ a b : ℝ, deriv y b - deriv y a = ∫ t in a..b, (Q t - ρ ^ 2) * y t) := by rfl

@[simp, grind =] theorem isSchrodingerSol_iff {Q : ℝ → ℂ} {ρ : ℂ} {y : ℝ → ℂ} :
    IsSchrodingerSol Q ρ y ↔ Differentiable ℝ y ∧ Continuous (deriv y) ∧
      ∀ a b : ℝ, deriv y b - deriv y a = ∫ t in a..b, (Q t - ρ ^ 2) * y t := by rfl

private lemma locallyIntegrable_schrodingerRhs {Q y : ℝ → ℂ} (hQ : LocallyIntegrable Q volume)
    (ρ : ℂ) (hy : Continuous y) : LocallyIntegrable (fun t ↦ (Q t - ρ ^ 2) * y t) volume :=
  (hQ.sub continuous_const.locallyIntegrable).mul_continuous hy

private lemma intervalIntegrable_of_loc {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

/-- The zero function solves `-y'' + Q y = ρ² y` for any `Q` and `ρ`. -/
theorem isSchrodingerSol_zero (Q : ℝ → ℂ) (ρ : ℂ) : IsSchrodingerSol Q ρ 0 := by
  have hd : deriv (0 : ℝ → ℂ) = fun _ ↦ 0 := funext fun _ ↦ by simp
  exact isSchrodingerSol_iff.mpr
    ⟨differentiable_const 0, hd ▸ continuous_const, fun _ _ ↦ by simp [hd]⟩

/-- Negation closure of `ODE.IsSchrodingerSol`. -/
theorem IsSchrodingerSol.neg {Q : ℝ → ℂ} {ρ : ℂ} {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) :
    IsSchrodingerSol Q ρ (fun x ↦ -y x) := by
  obtain ⟨hd, hc, hi⟩ := isSchrodingerSol_iff.mp hy
  have hderiv : deriv (fun x ↦ -y x) = fun x ↦ -deriv y x := funext fun _ ↦ deriv.neg
  refine isSchrodingerSol_iff.mpr ⟨hd.neg, hderiv ▸ hc.neg, fun a b ↦ ?_⟩
  rw [hderiv, show (fun t ↦ (Q t - ρ ^ 2) * -y t) = fun t ↦ -((Q t - ρ ^ 2) * y t)
      from funext fun _ ↦ by ring, intervalIntegral.integral_neg, ← hi a b]; ring

/-- Complex scalar-multiplication closure of `ODE.IsSchrodingerSol`. -/
theorem IsSchrodingerSol.const_mul {Q : ℝ → ℂ} {ρ : ℂ} {y : ℝ → ℂ}
    (hy : IsSchrodingerSol Q ρ y) (c : ℂ) : IsSchrodingerSol Q ρ (fun x ↦ c * y x) := by
  obtain ⟨hd, hc, hi⟩ := isSchrodingerSol_iff.mp hy
  have hderiv : deriv (fun x ↦ c * y x) = fun x ↦ c * deriv y x :=
    funext fun x ↦ deriv_const_mul c (hd x)
  refine isSchrodingerSol_iff.mpr ⟨hd.const_mul c, hderiv ▸ hc.const_mul c, fun a b ↦ ?_⟩
  rw [hderiv, show (fun t ↦ (Q t - ρ ^ 2) * (c * y t)) = fun t ↦ c * ((Q t - ρ ^ 2) * y t)
      from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, ← hi a b]; ring

/-- Addition closure of `ODE.IsSchrodingerSol` when `Q` is locally integrable. -/
theorem IsSchrodingerSol.add {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume) {ρ : ℂ}
    {y₁ y₂ : ℝ → ℂ} (hy₁ : IsSchrodingerSol Q ρ y₁) (hy₂ : IsSchrodingerSol Q ρ y₂) :
    IsSchrodingerSol Q ρ (fun x ↦ y₁ x + y₂ x) := by
  obtain ⟨hd₁, hc₁, hi₁⟩ := isSchrodingerSol_iff.mp hy₁
  obtain ⟨hd₂, hc₂, hi₂⟩ := isSchrodingerSol_iff.mp hy₂
  have hderiv : deriv (fun x ↦ y₁ x + y₂ x) = fun x ↦ deriv y₁ x + deriv y₂ x :=
    funext fun x ↦ deriv_add (hd₁ x) (hd₂ x)
  refine isSchrodingerSol_iff.mpr ⟨hd₁.add hd₂, hderiv ▸ hc₁.add hc₂, fun a b ↦ ?_⟩
  rw [hderiv, show (fun t ↦ (Q t - ρ ^ 2) * (y₁ t + y₂ t)) =
      fun t ↦ (Q t - ρ ^ 2) * y₁ t + (Q t - ρ ^ 2) * y₂ t from funext fun _ ↦ by ring,
    intervalIntegral.integral_add
      (intervalIntegrable_of_loc (locallyIntegrable_schrodingerRhs hQ ρ hd₁.continuous) a b)
      (intervalIntegrable_of_loc (locallyIntegrable_schrodingerRhs hQ ρ hd₂.continuous) a b),
    ← hi₁ a b, ← hi₂ a b]; ring

/-- Subtraction closure of `ODE.IsSchrodingerSol` when `Q` is locally integrable. -/
theorem IsSchrodingerSol.sub {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume) {ρ : ℂ}
    {y₁ y₂ : ℝ → ℂ} (hy₁ : IsSchrodingerSol Q ρ y₁) (hy₂ : IsSchrodingerSol Q ρ y₂) :
    IsSchrodingerSol Q ρ (fun x ↦ y₁ x - y₂ x) := by simpa [sub_eq_add_neg] using hy₁.add hQ hy₂.neg

/-- Complex conjugation symmetry taking `(Q, ρ, y)` to `(star Q, -star ρ, star y)`. -/
theorem IsSchrodingerSol.star {Q : ℝ → ℂ} {ρ : ℂ} {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) :
    IsSchrodingerSol (fun x ↦ Star.star (Q x)) (-Star.star ρ) (fun x ↦ Star.star (y x)) := by
  obtain ⟨hd, hc, hi⟩ := isSchrodingerSol_iff.mp hy
  have hhd : ∀ x, HasDerivAt (fun t ↦ Star.star (y t)) (Star.star (deriv y x)) x := fun x ↦
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  have hderiv : deriv (fun x ↦ Star.star (y x)) = fun x ↦ Star.star (deriv y x) :=
    funext fun x ↦ (hhd x).deriv
  refine isSchrodingerSol_iff.mpr ⟨fun x ↦ (hhd x).differentiableAt,
    hderiv ▸ Complex.conjCLE.continuous.comp hc, fun a b ↦ ?_⟩
  rw [hderiv, show (fun t ↦ (Star.star (Q t) - (-Star.star ρ) ^ 2) * Star.star (y t)) =
      fun t ↦ (starRingEnd ℂ) ((Q t - ρ ^ 2) * y t) from funext fun _ ↦ by simp [sq]]
  change (starRingEnd ℂ) (deriv y b) - (starRingEnd ℂ) (deriv y a) = _
  rw [← map_sub, hi a b]
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
  · rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a (f := fun t ↦ (starRingEnd ℂ) ((Q t - ρ ^ 2) * y t)),
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba, map_neg,
      ← integral_conj]

/-- Spatial reflection symmetry `x ↦ y (-x)` of `ODE.IsSchrodingerSol`. -/
theorem IsSchrodingerSol.comp_neg {Q : ℝ → ℂ} {ρ : ℂ} {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) :
    IsSchrodingerSol (fun x ↦ Q (-x)) ρ (fun x ↦ y (-x)) := by
  obtain ⟨hd, hc, hi⟩ := isSchrodingerSol_iff.mp hy
  have hhd : ∀ x, HasDerivAt (fun t ↦ y (-t)) (-deriv y (-x)) x := fun x ↦ by
    simpa [Function.comp_def] using HasDerivAt.scomp x (hd (-x)).hasDerivAt (hasDerivAt_neg x)
  have hderiv : deriv (fun x ↦ y (-x)) = fun x ↦ -deriv y (-x) := funext fun x ↦ (hhd x).deriv
  refine isSchrodingerSol_iff.mpr ⟨fun x ↦ (hhd x).differentiableAt,
    hderiv ▸ (hc.comp continuous_neg).neg, fun a b ↦ ?_⟩
  rw [hderiv, intervalIntegral.integral_comp_neg (f := fun t ↦ (Q t - ρ ^ 2) * y t), ← hi (-b) (-a)]
  ring

/-- At any continuity point `x` of locally integrable `Q`, `HasDerivAt (deriv y) ... x`. -/
theorem IsSchrodingerSol.hasDerivAt_deriv {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume) {ρ : ℂ}
    {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) {x : ℝ} (hQx : ContinuousAt Q x) :
    HasDerivAt (deriv y) ((Q x - ρ ^ 2) * y x) x := by
  obtain ⟨hd, _, hi⟩ := isSchrodingerSol_iff.mp hy
  let g : ℝ → ℂ := fun t ↦ (Q t - ρ ^ 2) * y t
  have hg_loc := locallyIntegrable_schrodingerRhs hQ ρ hd.continuous
  have heq : deriv y = fun b ↦ deriv y x + ∫ t in x..b, g t :=
    funext fun b ↦ by rw [← hi x b]; ring
  exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_loc hg_loc x x)
    hg_loc.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((hQx.sub continuousAt_const).mul hd.continuous.continuousAt)).const_add (deriv y x)

/-- At any continuity point `x` of locally integrable `Q`, `-y''(x) + Q(x) y(x) = ρ² y(x)`. -/
theorem IsSchrodingerSol.neg_deriv_deriv_add_mul {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume)
    {ρ : ℂ} {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) {x : ℝ} (hQx : ContinuousAt Q x) :
    -deriv (deriv y) x + Q x * y x = ρ ^ 2 * y x := by rw [(hy.hasDerivAt_deriv hQ hQx).deriv]; ring

/-- Converse classical bridge: any twice-differentiable solution for continuous `Q` satisfies
`ODE.IsSchrodingerSol`. -/
theorem isSchrodingerSol_of_classical {Q : ℝ → ℂ} (hQ : Continuous Q) {ρ : ℂ} {y : ℝ → ℂ}
    (hy : Differentiable ℝ y) (hdy : Differentiable ℝ (deriv y))
    (heq : ∀ x : ℝ, -deriv (deriv y) x + Q x * y x = ρ ^ 2 * y x) : IsSchrodingerSol Q ρ y := by
  refine isSchrodingerSol_iff.mpr ⟨hy, hdy.continuous, fun a b ↦ ?_⟩
  have hhd : ∀ t ∈ uIcc a b, HasDerivAt (deriv y) ((Q t - ρ ^ 2) * y t) t := fun t _ ↦ by
    have hdd : deriv (deriv y) t = (Q t - ρ ^ 2) * y t := by linear_combination -(heq t)
    exact hdd ▸ (hdy t).hasDerivAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    (((hQ.sub continuous_const).mul hy.continuous).intervalIntegrable a b)).symm

/-- **Wronskian constancy**: for locally integrable `Q` and Carathéodory solutions `y₁, y₂` of
`-y'' + Q y = ρ² y`, the Wronskian `y₁ x * y₂' x - y₁' x * y₂ x` is constant on `ℝ`. -/
theorem IsSchrodingerSol.wronskian_eq {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume) {ρ : ℂ}
    {y₁ y₂ : ℝ → ℂ} (hy₁ : IsSchrodingerSol Q ρ y₁) (hy₂ : IsSchrodingerSol Q ρ y₂)
    (x₁ x₂ : ℝ) :
    y₁ x₁ * deriv y₂ x₁ - deriv y₁ x₁ * y₂ x₁ = y₁ x₂ * deriv y₂ x₂ - deriv y₁ x₂ * y₂ x₂ := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · exact (this x₂ x₁ (le_of_not_ge hle)).symm
  obtain ⟨hd₁, hc₁, hi₁⟩ := isSchrodingerSol_iff.mp hy₁
  obtain ⟨hd₂, hc₂, hi₂⟩ := isSchrodingerSol_iff.mp hy₂
  let μ : Measure ℝ := volume.restrict (Ioc x₁ x₂)
  let g₁ : ℝ → ℂ := fun t ↦ (Q t - ρ ^ 2) * y₁ t
  let g₂ : ℝ → ℂ := fun t ↦ (Q t - ρ ^ 2) * y₂ t
  have hg₁ : IntegrableOn g₁ (Ioc x₁ x₂) volume :=
    ((locallyIntegrable_schrodingerRhs hQ ρ hd₁.continuous).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg₂ : IntegrableOn g₂ (Ioc x₁ x₂) volume :=
    ((locallyIntegrable_schrodingerRhs hQ ρ hd₂.continuous).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  let F : ℝ × ℝ → ℂ := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator
    fun p ↦ deriv y₁ p.1 * g₂ p.2 - deriv y₂ p.1 * g₁ p.2
  have hF_int : Integrable F (μ.prod μ) :=
    ((((hc₁.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).mul_prod hg₂).sub <|
      ((hc₂.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).mul_prod hg₁).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfub := (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hL : ∫ t, (∫ s, F (t, s) ∂μ) ∂μ =
      deriv y₂ x₂ * (y₁ x₂ - y₁ x₁) - deriv y₁ x₂ * (y₂ x₂ - y₂ x₁) := by
    have hrow : ∀ t ∈ Ioc x₁ x₂, ∫ s, F (t, s) ∂μ =
        deriv y₁ t * (deriv y₂ x₂ - deriv y₂ t) - deriv y₂ t * (deriv y₁ x₂ - deriv y₁ t) := by
      intro t ht
      have hset : Ioc x₁ x₂ ∩ Ici t = Icc t x₂ := Set.ext fun s ↦
        ⟨fun ⟨⟨_, h2⟩, hts⟩ ↦ ⟨hts, h2⟩, fun ⟨hts, h2⟩ ↦ ⟨⟨ht.1.trans_le hts, h2⟩, hts⟩⟩
      have hi₂t : ∫ s in t..x₂, g₂ s = deriv y₂ x₂ - deriv y₂ t := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
            (hg₂.mono_set (Ioc_subset_Ioc_right ht.2)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
            (hg₂.mono_set (Ioc_subset_Ioc_left ht.1.le)))
        linear_combination ha - hi₂ x₁ x₂ + hi₂ x₁ t
      have hi₁t : ∫ s in t..x₂, g₁ s = deriv y₁ x₂ - deriv y₁ t := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
            (hg₁.mono_set (Ioc_subset_Ioc_right ht.2)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
            (hg₁.mono_set (Ioc_subset_Ioc_left ht.1.le)))
        linear_combination ha - hi₁ x₁ x₂ + hi₁ x₁ t
      have h1 : (fun s ↦ F (t, s)) = (Ici t).indicator
          (fun s ↦ deriv y₁ t * g₂ s - deriv y₂ t * g₁ s) :=
        funext fun s ↦ by by_cases hts : t ≤ s <;> simp [F, hts]
      rw [h1, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
            ((hg₂.mono_set (Ioc_subset_Ioc_left ht.1.le)).const_mul _))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
            ((hg₁.mono_set (Ioc_subset_Ioc_left ht.1.le)).const_mul _)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi₂t, hi₁t]
    rw [setIntegral_congr_fun measurableSet_Ioc hrow, ← intervalIntegral.integral_of_le hle,
      show (fun t ↦ deriv y₁ t * (deriv y₂ x₂ - deriv y₂ t) -
          deriv y₂ t * (deriv y₁ x₂ - deriv y₁ t)) =
        fun t ↦ (fun u ↦ deriv y₂ x₂ * deriv y₁ u) t - (fun u ↦ deriv y₁ x₂ * deriv y₂ u) t from
          funext fun _ ↦ by ring,
      intervalIntegral.integral_sub ((hc₁.const_mul _).intervalIntegrable x₁ x₂)
        ((hc₂.const_mul _).intervalIntegrable x₁ x₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd₁ t).hasDerivAt)
        (hc₁.intervalIntegrable x₁ x₂),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd₂ t).hasDerivAt)
        (hc₂.intervalIntegrable x₁ x₂)]
  have hR : ∫ s, (∫ t, F (t, s) ∂μ) ∂μ =
      y₂ x₁ * (deriv y₁ x₂ - deriv y₁ x₁) - y₁ x₁ * (deriv y₂ x₂ - deriv y₂ x₁) := by
    have hcol : ∀ s ∈ Ioc x₁ x₂, ∫ t, F (t, s) ∂μ =
        g₂ s * (y₁ s - y₁ x₁) - g₁ s * (y₂ s - y₂ x₁) := fun s hs ↦ by
      have hset : Ioc x₁ x₂ ∩ Iic s = Ioc x₁ s := Set.ext fun t ↦
        ⟨fun ⟨⟨h1, _⟩, hts⟩ ↦ ⟨h1, hts⟩, fun ⟨h1, hts⟩ ↦ ⟨⟨h1, hts.trans hs.2⟩, hts⟩⟩
      have h1 : (fun t ↦ F (t, s)) = (Iic s).indicator
          (fun t ↦ g₂ s * deriv y₁ t - g₁ s * deriv y₂ t) :=
        funext fun t ↦ by by_cases hts : t ≤ s <;> simp [F, hts]; ring
      rw [h1, setIntegral_indicator measurableSet_Iic, hset,
        ← intervalIntegral.integral_of_le hs.1.le,
        intervalIntegral.integral_sub ((hc₁.const_mul _).intervalIntegrable x₁ s)
          ((hc₂.const_mul _).intervalIntegrable x₁ s),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd₁ t).hasDerivAt)
          (hc₁.intervalIntegrable x₁ s),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd₂ t).hasDerivAt)
          (hc₂.intervalIntegrable x₁ s)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcol, ← intervalIntegral.integral_of_le hle]
    have hzero : ∫ s in x₁..x₂, (g₂ s * (y₁ s - y₁ x₁) - g₁ s * (y₂ s - y₂ x₁)) =
        ∫ s in x₁..x₂, (y₂ x₁ * g₁ s - y₁ x₁ * g₂ s) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [g₁, g₂]; ring
    rw [hzero, intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hg₁.const_mul _))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hg₂.const_mul _)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hi₁ x₁ x₂, ← hi₂ x₁ x₂]
  rw [hL, hR] at hfub; linear_combination -hfub

private lemma eq_zero_right_of_isSchrodingerSol {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume)
    {ρ : ℂ} {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) {x₀ : ℝ} (hy₀ : y x₀ = 0)
    (hdy₀ : deriv y x₀ = 0) {x : ℝ} (hx : x₀ ≤ x) : y x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt; · exact hy₀
  obtain ⟨hd, hc, hint⟩ := isSchrodingerSol_iff.mp hy
  let b : ℝ := x + 1
  let z : ℝ → ℝ := fun t ↦ ‖y t‖ + ‖deriv y t‖
  let w : ℝ → ℝ := fun s ↦ 1 + ‖Q s - ρ ^ 2‖
  have hz_cont : Continuous z := hd.continuous.norm.add hc.norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ b) hz_cont.continuousOn
  have hw_int : IntegrableOn w (Ioo x₀ b) volume := (continuousOn_const.integrableOn_Icc.add
    ((hQ.sub continuous_const.locallyIntegrable).integrableOn_isCompact
      isCompact_Icc).norm).mono_set Ioo_subset_Icc_self
  have hae : ∀ᵐ t ∂volume.restrict (Ioo x₀ b), z t = 0 := by
    refine ae_eq_zero_of_ae_le_setIntegral
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ⟨M, ?_⟩ hw_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (le_abs_self (z t)).trans (by simpa using hM t (Ioo_subset_Icc_self ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hyt : y t = ∫ s in Ioo x₀ t, deriv y s := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := t)
          (fun s _ ↦ (hd s).hasDerivAt) (hc.intervalIntegrable x₀ t)
        rw [hy₀, sub_zero, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo] at h1
        exact h1.symm
      have hdyt : deriv y t = ∫ s in Ioo x₀ t, (Q s - ρ ^ 2) * y s := by
        have h1 := hint x₀ t
        rw [hdy₀, sub_zero, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo] at h1; exact h1
      have hny : ‖y t‖ ≤ ∫ s in Ioo x₀ t, ‖deriv y s‖ := hyt ▸ norm_integral_le_integral_norm _
      have hndy : ‖deriv y t‖ ≤ ∫ s in Ioo x₀ t, ‖Q s - ρ ^ 2‖ * ‖y s‖ := hdyt ▸
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_mul _ _))
      have hint_dy : IntegrableOn (fun s ↦ ‖deriv y s‖) (Ioo x₀ t) volume :=
        (hc.norm.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have hint_qy : IntegrableOn (fun s ↦ ‖Q s - ρ ^ 2‖ * ‖y s‖) (Ioo x₀ t) volume := by
        have hloc : IntegrableOn (fun s ↦ ‖(Q s - ρ ^ 2) * y s‖) (Ioo x₀ t) volume :=
          (((locallyIntegrable_schrodingerRhs hQ ρ hd.continuous).integrableOn_isCompact
            (isCompact_Icc (a := x₀) (b := t))).mono_set Ioo_subset_Icc_self).norm
        exact hloc.congr_fun (fun s _ ↦ norm_mul (Q s - ρ ^ 2) (y s)) measurableSet_Ioo
      have hint_wz : IntegrableOn (fun s ↦ w s * z s) (Ioo x₀ t) volume :=
        ((hw_int.mono_set (Ioo_subset_Ioo_right ht.2.le)).bdd_mul (c := M)
          hz_cont.aestronglyMeasurable.restrict (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact hM s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩)).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hmono := (integral_add hint_dy hint_qy).symm.trans_le <| setIntegral_mono_on
        (hint_dy.add hint_qy) hint_wz measurableSet_Ioo fun s _ ↦ by
          dsimp [w, z]
          nlinarith [norm_nonneg (y s), norm_nonneg (deriv y s), norm_nonneg (Q s - ρ ^ 2)]
      linarith
  have hzx : z x = 0 := by
    by_contra hne
    have hpos := (isOpen_Ioo.inter (isOpen_ne_fun hz_cont continuous_const)).measure_ne_zero volume
      ⟨x, ⟨hlt, lt_add_one x⟩, hne⟩
    rw [ae_restrict_iff' measurableSet_Ioo, eventually_iff_exists_mem] at hae
    obtain ⟨S, hS_null, hS_sub⟩ := hae
    exact hpos (measure_mono_null (t := Sᶜ)
      (fun t ⟨ht1, ht2⟩ htS ↦ ht2 (hS_sub t htS ht1)) (mem_ae_iff.mp hS_null))
  exact norm_eq_zero.mp <|
    le_antisymm (by dsimp [z] at hzx; linarith [norm_nonneg (deriv y x)]) (norm_nonneg _)

/-- **Global Cauchy IVP uniqueness**: if `Q` is locally integrable and `y` solves
`-y'' + Q y = ρ² y` with `y x₀ = 0` and `deriv y x₀ = 0`, then `y x = 0` for all `x : ℝ`. -/
theorem eq_zero_of_isSchrodingerSol_eq_zero {Q : ℝ → ℂ} (hQ : LocallyIntegrable Q volume) {ρ : ℂ}
    {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y) {x₀ : ℝ} (hy₀ : y x₀ = 0) (hdy₀ : deriv y x₀ = 0)
    (x : ℝ) : y x = 0 := by
  rcases le_total x₀ x with h | h; · exact eq_zero_right_of_isSchrodingerSol hQ hy hy₀ hdy₀ h
  · have hQ_neg : LocallyIntegrable (fun t : ℝ ↦ Q (-t)) volume :=
      locallyIntegrable_iff.mpr fun K hK ↦
        (((integrable_indicator_iff hK.neg.isClosed.measurableSet).mpr
          (hQ.integrableOn_isCompact hK.neg)).comp_neg.integrableOn).congr_fun
          (fun t ht ↦ by simp [ht]) hK.isClosed.measurableSet
    have hhd : HasDerivAt (fun t ↦ y (-t)) (-deriv y (-(-x₀))) (-x₀) := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp (-x₀) (hy.1 (-(-x₀))).hasDerivAt (hasDerivAt_neg (-x₀))
    simpa using eq_zero_right_of_isSchrodingerSol hQ_neg hy.comp_neg (by simp [hy₀])
      (by rw [hhd.deriv, neg_neg, hdy₀, neg_zero]) (neg_le_neg h)

end ODE
