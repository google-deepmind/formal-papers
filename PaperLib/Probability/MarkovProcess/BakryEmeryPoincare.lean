/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MarkovProcess.MarkovL2Semigroup
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Generator Carré du Champ and Bakry–Émery Local/Uniform Poincaré Inequalities

Functional-analytic theory of the generator carré du champ and Bakry–Émery local and uniform
Poincaré inequalities for symmetric Markov $C_0$-semigroups on $L^2(\mu)$, building on
`PaperLib.Probability.MarkovProcess.CarreDuChamp` and
`PaperLib.Probability.MarkovProcess.MarkovL2Semigroup`:

1. Pointwise generator extension `l2GeneratorFun` (`l2GeneratorFun_eq`, `l2GeneratorFun_coeFn`)
   and generator carré du champ `l2CarreDuChamp` on $L^2(\mu)$ expressed directly via the canonical
   algebraic bilinear carré du champ `ProbabilityTheory.bilinearCarreDuChamp`
   (`l2CarreDuChamp_eq_bilinearCarreDuChamp`, `l2CarreDuChamp_self_eq_bilinearCarreDuChamp`),
   together with its $L^1(\mu)$ representative `l2CarreDuChampLp`
   (`coeFn_l2CarreDuChampLp_eq_bilinearCarreDuChamp`), symmetry (`l2CarreDuChamp_symm`,
   `l2CarreDuChampLp_symm`), zero-argument vanishing (`l2CarreDuChamp_zero_left`,
   `l2CarreDuChamp_zero_right`, `l2CarreDuChampLp_zero_left`, `l2CarreDuChampLp_zero_right`),
   integration by parts against the $L^2(\mu)$ inner product
   (`integral_l2CarreDuChamp_eq_neg_inner_generator`,
   `integral_l2CarreDuChampLp_eq_neg_inner_generator`), and diagonal nonnegativity
   (`l2CarreDuChamp_self_nonneg`).
2. Bakry–Émery local and uniform Poincaré inequalities under $CD(0, \infty)$
   (`variance_sub_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero`) and $CD(\kappa, \infty)$
   (`variance_sub_variance_le_inv_mul_integral_l2CarreDuChamp_of_cdPos`).

## Main declarations

* `ProbabilityTheory.l2GeneratorFun`, `ProbabilityTheory.l2GeneratorFun_eq`,
  `ProbabilityTheory.l2GeneratorFun_coeFn`, `ProbabilityTheory.l2CarreDuChamp`,
  `ProbabilityTheory.l2CarreDuChamp_eq_bilinearCarreDuChamp`,
  `ProbabilityTheory.l2CarreDuChamp_self_eq_bilinearCarreDuChamp`,
  `ProbabilityTheory.l2CarreDuChampLp`, `ProbabilityTheory.l2CarreDuChampLp_def`,
  `ProbabilityTheory.coeFn_l2CarreDuChampLp`,
  `ProbabilityTheory.coeFn_l2CarreDuChampLp_eq_bilinearCarreDuChamp`,
  `ProbabilityTheory.l2CarreDuChamp_eq`, `ProbabilityTheory.l2CarreDuChamp_symm`,
  `ProbabilityTheory.l2CarreDuChampLp_symm`, `ProbabilityTheory.l2CarreDuChamp_zero_left`,
  `ProbabilityTheory.l2CarreDuChamp_zero_right`, `ProbabilityTheory.l2CarreDuChampLp_zero_left`,
  `ProbabilityTheory.l2CarreDuChampLp_zero_right`, `ProbabilityTheory.integrable_l2CarreDuChamp`,
  `ProbabilityTheory.integral_generator_eq_zero`,
  `ProbabilityTheory.integral_l2CarreDuChamp_eq_neg_inner_generator`,
  `ProbabilityTheory.integral_l2CarreDuChampLp_eq_neg_inner_generator`,
  `ProbabilityTheory.l2CarreDuChamp_self_nonneg`.
* `ProbabilityTheory.variance_sub_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero`,
  `ProbabilityTheory.variance_sub_variance_le_inv_mul_integral_l2CarreDuChamp_of_cdPos`.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Generator carré du champ on $L^2(\mu)$ -/

section L2CarreDuChamp

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma integrable_of_lp2 (μ : Measure E) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Integrable (f : E → ℝ) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

private lemma integrable_mul_lp2 (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private lemma inner_lp2_eq_integral_mul (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_sq_eq_integral_sq (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_abs_lp2 (u : Lp ℝ 2 μ) :
    ‖(|u| : Lp ℝ 2 μ)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_sq,
    norm_sq_eq_integral_sq]
  exact integral_congr_ae ((Lp.coeFn_abs u).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, sq_abs])

private lemma integral_abs_mul_lp2_le (u v : Lp ℝ 2 μ) :
    ∫ x, |u x * v x| ∂μ ≤ ‖u‖ * ‖v‖ := by
  have heq : ∫ x, |u x * v x| ∂μ = ⟪(|u| : Lp ℝ 2 μ), (|v| : Lp ℝ 2 μ)⟫_ℝ := by
    rw [inner_lp2_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs u, Lp.coeFn_abs v] with x hu hv
    rw [hu, hv, abs_mul]
  rw [heq]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_abs_lp2, norm_abs_lp2])

private lemma norm_lp1_eq_integral_abs (g : Lp ℝ 1 μ) : ‖g‖ = ∫ x, |g x| ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    ← integral_toReal (Lp.aestronglyMeasurable g).eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)])

private lemma inner_lpConst_left (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ c, f⟫_ℝ = c * ∫ x, f x ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_const 2 μ c).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_comm])

/-- Pointwise generator extension `l2GeneratorFun P : (E → ℝ) → E → ℝ` mapping any function
agreeing `μ`-a.e. with some `h ∈ P.domain` to `(P.generator ⟨h, _⟩ : Lp ℝ 2 μ)`, and `0`
otherwise. -/
noncomputable def l2GeneratorFun
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    (u : E → ℝ) : E → ℝ :=
  @dite (E → ℝ)
    (∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] u)
    (Classical.propDecidable _)
    (fun h ↦ (P.generator ⟨h.choose, P.generator_domain.symm ▸ h.choose_spec.1⟩ : Lp ℝ 2 μ))
    (fun _ _ ↦ 0)

/-- Evaluation of `ProbabilityTheory.l2GeneratorFun` on any function agreeing `μ`-a.e. with
`h ∈ P.domain`. -/
theorem l2GeneratorFun_eq
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) {u : E → ℝ} (hu : (h : E → ℝ) =ᵐ[μ] u) :
    l2GeneratorFun P u =
      (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩ : Lp ℝ 2 μ) := by
  have hex : ∃ h' ∈ P.domain, (h' : E → ℝ) =ᵐ[μ] u := ⟨h, hh, hu⟩
  rw [l2GeneratorFun, dite_eq_left_of_eq_true (eq_true hex)]
  have hc_eq : hex.choose = h := Lp.ext (hex.choose_spec.2.trans hu.symm)
  subst hc_eq; rfl

/-- Evaluation of `ProbabilityTheory.l2GeneratorFun` on the coercion of `f ∈ P.domain`. -/
theorem l2GeneratorFun_coeFn
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {f : Lp ℝ 2 μ} (hf : f ∈ P.domain) :
    l2GeneratorFun P (f : E → ℝ) =
      (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) :=
  l2GeneratorFun_eq P hf EventuallyEq.rfl

/-- Generator carré du champ `l2CarreDuChamp P f g : E → ℝ` on `Lp ℝ 2 μ`, expressed via the
canonical algebraic bilinear carré du champ `ProbabilityTheory.bilinearCarreDuChamp` applied to
`ProbabilityTheory.l2GeneratorFun P`. -/
noncomputable def l2CarreDuChamp
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    (f g : Lp ℝ 2 μ) : E → ℝ :=
  @ite (E → ℝ)
    (f ∈ P.domain ∧ g ∈ P.domain ∧
      ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x)
    (Classical.propDecidable _)
    (bilinearCarreDuChamp (l2GeneratorFun P) (f : E → ℝ) (g : E → ℝ))
    0

/-- Identification of `ProbabilityTheory.l2CarreDuChamp` with
`ProbabilityTheory.bilinearCarreDuChamp` applied to `ProbabilityTheory.l2GeneratorFun`. -/
theorem l2CarreDuChamp_eq_bilinearCarreDuChamp
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    l2CarreDuChamp P f g =
      bilinearCarreDuChamp (l2GeneratorFun P) (f : E → ℝ) (g : E → ℝ) := by
  rw [l2CarreDuChamp]
  split_ifs with hcond
  · rfl
  · exact (hcond ⟨hf, hg, h, hh, hh_eq⟩).elim

/-- Diagonal formula for `ProbabilityTheory.l2CarreDuChamp` via
`ProbabilityTheory.bilinearCarreDuChamp_self_eq`. -/
theorem l2CarreDuChamp_self_eq_bilinearCarreDuChamp
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {f : Lp ℝ 2 μ} (hf : f ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x ^ 2) (x : E) :
    l2CarreDuChamp P f f x =
      (1 / 2 : ℝ) * (l2GeneratorFun P ((f : E → ℝ) ^ 2) x -
        2 * f x * l2GeneratorFun P (f : E → ℝ) x) := by
  have hh_eq' : (h : E → ℝ) =ᵐ[μ] fun y ↦ f y * f y :=
    hh_eq.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, sq]
  rw [l2CarreDuChamp_eq_bilinearCarreDuChamp P hf hf hh hh_eq', bilinearCarreDuChamp_self_eq]

/-- Definitional unfolding of `ProbabilityTheory.l2CarreDuChamp` when `f, g, fg ∈ P.domain`. -/
theorem l2CarreDuChamp_eq
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    l2CarreDuChamp P f g = fun x ↦ (1 / 2 : ℝ) *
      ((P.generator ⟨h, P.generator_domain.symm ▸ hh⟩ : Lp ℝ 2 μ) x -
        f x * (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ) x -
        g x * (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) x) := by
  have hh_mul : (h : E → ℝ) =ᵐ[μ] (f : E → ℝ) * (g : E → ℝ) := hh_eq
  rw [l2CarreDuChamp_eq_bilinearCarreDuChamp P hf hg hh hh_eq, bilinearCarreDuChamp_def,
    l2GeneratorFun_eq P hh hh_mul, l2GeneratorFun_coeFn P hg, l2GeneratorFun_coeFn P hf]

private lemma l2CarreDuChamp_eq_zero_of_not
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) {f g : Lp ℝ 2 μ}
    (hfg : ¬ (f ∈ P.domain ∧ g ∈ P.domain ∧
      ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x)) :
    l2CarreDuChamp P f g = 0 := by
  rw [l2CarreDuChamp]
  split_ifs with hc
  · exact (hfg hc).elim
  · rfl

/-- Symmetry of the generator carré du champ `l2CarreDuChamp`. -/
lemma l2CarreDuChamp_symm
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    l2CarreDuChamp P f g = l2CarreDuChamp P g f := by
  by_cases hfg : f ∈ P.domain ∧ g ∈ P.domain ∧
      ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x
  · obtain ⟨hf, hg, h, hh, hh_eq⟩ := hfg
    rw [l2CarreDuChamp_eq_bilinearCarreDuChamp P hf hg hh hh_eq,
      l2CarreDuChamp_eq_bilinearCarreDuChamp P hg hf hh
        (hh_eq.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_comm])]
    ext x
    exact bilinearCarreDuChamp_symm (l2GeneratorFun P) (f : E → ℝ) (g : E → ℝ) x
  · have hgf : ¬ (g ∈ P.domain ∧ f ∈ P.domain ∧
        ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ g x * f x) := by
      rintro ⟨hg, hf, h, hh, hh_eq⟩
      exact hfg ⟨hf, hg, h, hh, hh_eq.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_comm]⟩
    rw [l2CarreDuChamp_eq_zero_of_not P hfg, l2CarreDuChamp_eq_zero_of_not P hgf]

/-- `l2CarreDuChamp P 0 g` vanishes `μ`-almost everywhere. -/
theorem l2CarreDuChamp_zero_left
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (g : Lp ℝ 2 μ) :
    l2CarreDuChamp P 0 g =ᵐ[μ] 0 := by
  by_cases hfg : (0 : Lp ℝ 2 μ) ∈ P.domain ∧ g ∈ P.domain ∧
      ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ (0 : Lp ℝ 2 μ) x * g x
  · obtain ⟨h0, hg, _, _, _⟩ := hfg
    have h00 : ((0 : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ (0 : Lp ℝ 2 μ) x * g x :=
      (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Pi.zero_apply, zero_mul]
    rw [l2CarreDuChamp_eq P h0 hg h0 h00]
    have hL0 :
        (P.generator ⟨(0 : Lp ℝ 2 μ), P.generator_domain.symm ▸ h0⟩ : Lp ℝ 2 μ) = 0 := by
      have hz : (⟨(0 : Lp ℝ 2 μ), P.generator_domain.symm ▸ h0⟩ : P.generator.domain) = 0 := rfl
      rw [hz, P.generator.map_zero]
    have hL0_ae :
        ((P.generator ⟨(0 : Lp ℝ 2 μ), P.generator_domain.symm ▸ h0⟩ : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
          0 := by
      rw [hL0]; exact Lp.coeFn_zero ℝ 2 μ
    filter_upwards [Lp.coeFn_zero ℝ 2 μ, hL0_ae] with x hx0 hxL0
    rw [Pi.zero_apply] at hx0 hxL0
    rw [hx0, hxL0]
    norm_num
  · rw [l2CarreDuChamp_eq_zero_of_not P hfg]

/-- `l2CarreDuChamp P f 0` vanishes `μ`-almost everywhere. -/
theorem l2CarreDuChamp_zero_right
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    l2CarreDuChamp P f 0 =ᵐ[μ] 0 := by
  rw [l2CarreDuChamp_symm]
  exact l2CarreDuChamp_zero_left P f

/-- Integrability of `l2CarreDuChamp P f g` with respect to a finite measure `μ`. -/
theorem integrable_l2CarreDuChamp [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    Integrable (l2CarreDuChamp P f g) μ := by
  by_cases hfg : f ∈ P.domain ∧ g ∈ P.domain ∧
      ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x
  · obtain ⟨hf, hg, h, hh, hh_eq⟩ := hfg
    rw [l2CarreDuChamp_eq P hf hg hh hh_eq]
    exact (((integrable_of_lp2 μ _).sub
      (integrable_mul_lp2 f (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩))).sub
      (integrable_mul_lp2 g (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩))).const_mul (1 / 2 : ℝ)
  · rw [l2CarreDuChamp_eq_zero_of_not P hfg]; exact integrable_zero _ _ _

/-- The generator carré du champ `l2CarreDuChamp P f g` bundled as an element of `Lp ℝ 1 μ`. -/
noncomputable def l2CarreDuChampLp [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    Lp ℝ 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_l2CarreDuChamp P f g)).toLp (l2CarreDuChamp P f g)

/-- Definitional unfolding of `ProbabilityTheory.l2CarreDuChampLp`. -/
lemma l2CarreDuChampLp_def [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    l2CarreDuChampLp P f g =
      (memLp_one_iff_integrable.mpr (integrable_l2CarreDuChamp P f g)).toLp
        (l2CarreDuChamp P f g) := by
  rfl

/-- Almost-everywhere equality between `l2CarreDuChampLp P f g` and `l2CarreDuChamp P f g`. -/
lemma coeFn_l2CarreDuChampLp [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    (l2CarreDuChampLp P f g : E → ℝ) =ᵐ[μ] l2CarreDuChamp P f g := by
  rw [l2CarreDuChampLp_def]; exact MemLp.coeFn_toLp _

/-- Almost-everywhere identification of `ProbabilityTheory.l2CarreDuChampLp` with
`ProbabilityTheory.bilinearCarreDuChamp` applied to `ProbabilityTheory.l2GeneratorFun`. -/
theorem coeFn_l2CarreDuChampLp_eq_bilinearCarreDuChamp [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    (l2CarreDuChampLp P f g : E → ℝ) =ᵐ[μ]
      bilinearCarreDuChamp (l2GeneratorFun P) (f : E → ℝ) (g : E → ℝ) := by
  rw [← l2CarreDuChamp_eq_bilinearCarreDuChamp P hf hg hh hh_eq]
  exact coeFn_l2CarreDuChampLp P f g

/-- Symmetry of `l2CarreDuChampLp` in `Lp ℝ 1 μ`. -/
theorem l2CarreDuChampLp_symm [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f g : Lp ℝ 2 μ) :
    l2CarreDuChampLp P f g = l2CarreDuChampLp P g f := by
  ext1
  refine (coeFn_l2CarreDuChampLp P f g).trans ?_
  rw [l2CarreDuChamp_symm]
  exact (coeFn_l2CarreDuChampLp P g f).symm

/-- Left zero absorption for `l2CarreDuChampLp` in `Lp ℝ 1 μ`. -/
@[simp]
theorem l2CarreDuChampLp_zero_left [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (g : Lp ℝ 2 μ) :
    l2CarreDuChampLp P 0 g = 0 := by
  ext1
  exact (coeFn_l2CarreDuChampLp P 0 g).trans
    ((l2CarreDuChamp_zero_left P g).trans (Lp.coeFn_zero ℝ 1 μ).symm)

/-- Right zero absorption for `l2CarreDuChampLp` in `Lp ℝ 1 μ`. -/
@[simp]
theorem l2CarreDuChampLp_zero_right [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    l2CarreDuChampLp P f 0 = 0 := by
  rw [l2CarreDuChampLp_symm, l2CarreDuChampLp_zero_left]

/-- Mass conservation implies every generator image has zero integral against `μ`. -/
lemma integral_generator_eq_zero [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) :
    ∫ x, (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩ : Lp ℝ 2 μ) x ∂μ = 0 := by
  have hint_cont : Continuous (fun u : Lp ℝ 2 μ ↦ ∫ x, u x ∂μ) := by
    have heq : (fun u : Lp ℝ 2 μ ↦ ∫ x, u x ∂μ) = fun u ↦ ⟪Lp.const 2 μ (1 : ℝ), u⟫_ℝ := by
      ext u; rw [inner_lpConst_left, one_mul]
    rw [heq]; exact continuous_const.inner continuous_id
  have hlim := (hint_cont.tendsto _).comp (P.generator_tendsto ⟨h, hh⟩)
  have hconst : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∫ x, ((1 / t) • (P.realOperator t h - h)) x ∂μ = 0 :=
    Eventually.of_forall fun t ↦ by
      rw [integral_congr_ae (Lp.coeFn_smul (1 / t) (P.realOperator t h - h))]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_congr_ae (Lp.coeFn_sub (P.realOperator t h) h)]
      change (1 / t) * ∫ x, P.realOperator t h x - h x ∂μ = 0
      rw [integral_sub (integrable_of_lp2 μ (P.realOperator t h)) (integrable_of_lp2 μ h),
        integral_realOperator_eq hS hM t h, sub_self, mul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

private lemma inner_generator_comm
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P)
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain) :
    ⟪(P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ), g⟫_ℝ =
      ⟪f, (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ)⟫_ℝ := by
  have hf_t := Filter.Tendsto.inner (𝕜 := ℝ) (P.generator_tendsto ⟨f, hf⟩)
    (tendsto_const_nhds (x := g))
  have hg_t := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
    (P.generator_tendsto ⟨g, hg⟩)
  have heq : ∀ t : ℝ,
      ⟪(1 / t) • (P.realOperator t f - f), g⟫_ℝ = ⟪f, (1 / t) • (P.realOperator t g - g)⟫_ℝ :=
    fun t ↦ by
      rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        hS.inner_realOperator t f g, conj_trivial]
  simp_rw [heq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

/-- Integration-by-parts identity for the generator carré du champ. -/
theorem integral_l2CarreDuChamp_eq_neg_inner_generator [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    ∫ x, l2CarreDuChamp P f g x ∂μ =
      -⟪f, (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ)⟫_ℝ := by
  rw [l2CarreDuChamp_eq P hf hg hh hh_eq, integral_const_mul]
  have hi1 : Integrable (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩ : E → ℝ) μ :=
    integrable_of_lp2 μ _
  have hi2 := integrable_mul_lp2 f (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩)
  have hi3 := integrable_mul_lp2 g (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)
  have hs1 := integral_sub (hi1.sub hi2) hi3
  have hs2 := integral_sub hi1 hi2
  simp only [Pi.sub_apply] at hs1 hs2
  rw [hs1, hs2, integral_generator_eq_zero hS hM hh]
  have hfg2 : ∫ x, f x * (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ) x ∂μ =
      ⟪f, (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ)⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hgf2 : ∫ x, g x * (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) x ∂μ =
      ⟪f, (P.generator ⟨g, P.generator_domain.symm ▸ hg⟩ : Lp ℝ 2 μ)⟫_ℝ := by
    rw [← inner_generator_comm hS hf hg, real_inner_comm, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [hfg2, hgf2]; ring

/-- Integration-by-parts identity for `ProbabilityTheory.l2CarreDuChampLp` in terms of the
`Lp ℝ 2 μ` inner product with the generator. -/
theorem integral_l2CarreDuChampLp_eq_neg_inner_generator [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f g : Lp ℝ 2 μ} (hf : f ∈ P.domain) (hg : g ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * g x) :
    ∫ x, l2CarreDuChampLp P f g x ∂μ =
      -⟪f, P.generator ⟨g, P.generator_domain.symm ▸ hg⟩⟫_ℝ := by
  rw [integral_congr_ae (coeFn_l2CarreDuChampLp P f g)]
  exact integral_l2CarreDuChamp_eq_neg_inner_generator hS hM hf hg hh hh_eq

/-- Almost-everywhere nonnegativity of `l2CarreDuChamp P f f`. -/
theorem l2CarreDuChamp_self_nonneg [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf : f ∈ P.domain)
    {h : Lp ℝ 2 μ} (hh : h ∈ P.domain) (hh_eq : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x ^ 2) :
    0 ≤ᵐ[μ] l2CarreDuChamp P f f := by
  have hh_eq' : (h : E → ℝ) =ᵐ[μ] fun x ↦ f x * f x :=
    hh_eq.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, sq]
  let mkMul : Lp ℝ 2 μ → Lp ℝ 1 μ := fun u ↦
    (memLp_one_iff_integrable.mpr (integrable_mul_lp2 f u)).toLp (fun x ↦ f x * u x)
  let q_lp : ℝ → Lp ℝ 1 μ := fun s ↦
    lp2ToLp1 μ ((1 / s) • (P.realOperator s h - h)) - (2 / s) • mkMul (P.realOperator s f - f)
  have hq_nonneg : ∀ s > 0, (0 : Lp ℝ 1 μ) ≤ q_lp s := fun s hs ↦ by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_sub (lp2ToLp1 μ ((1 / s) • (P.realOperator s h - h)))
        ((2 / s) • mkMul (P.realOperator s f - f)),
      coeFn_lp2ToLp1 ((1 / s) • (P.realOperator s h - h)),
      Lp.coeFn_smul (1 / s) (P.realOperator s h - h), Lp.coeFn_sub (P.realOperator s h) h,
      Lp.coeFn_smul (2 / s) (mkMul (P.realOperator s f - f)),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        (integrable_mul_lp2 f (P.realOperator s f - f))),
      Lp.coeFn_sub (P.realOperator s f) f, hh_eq, sq_realOperator_le_realOperator_sq hM s hh_eq]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only [q_lp, mkMul] at h1 h5 ⊢
    rw [Pi.zero_apply, h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.sub_apply,
      h5, Pi.smul_apply, smul_eq_mul, h6, h7, Pi.sub_apply, h8,
      show (1 / s) * (P.realOperator s h x - f x ^ 2) -
        (2 / s) * (f x * (P.realOperator s f x - f x)) =
        (P.realOperator s h x - P.realOperator s f x ^ 2) / s +
          (P.realOperator s f x - f x) ^ 2 / s by field_simp; ring]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr h9) hs.le) (div_nonneg (sq_nonneg _) hs.le)
  have htend1 : Tendsto (fun s : ℝ ↦ lp2ToLp1 μ ((1 / s) • (P.realOperator s h - h)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (lp2ToLp1 μ (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩))) :=
    (continuous_lp2ToLp1.tendsto _).comp (P.generator_tendsto ⟨h, hh⟩)
  have htend2 : Tendsto (fun s : ℝ ↦ (2 / s) • mkMul (P.realOperator s f - f))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖(2 / s) • mkMul (P.realOperator s f - f) -
          (2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)‖ ≤
          2 * ‖f‖ * ‖(1 / s) • (P.realOperator s f - f) -
            P.generator ⟨f, P.generator_domain.symm ▸ hf⟩‖ := by
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [norm_lp1_eq_integral_abs]
      set u := (1 / s) • (P.realOperator s f - f) -
        P.generator ⟨f, P.generator_domain.symm ▸ hf⟩
      have hint_eq : ∫ x, |((2 / s) • mkMul (P.realOperator s f - f) -
          (2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)) x| ∂μ =
          2 * ∫ x, |f x * u x| ∂μ := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((2 / s) • mkMul (P.realOperator s f - f))
            ((2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)),
          Lp.coeFn_smul (2 / s) (mkMul (P.realOperator s f - f)),
          Lp.coeFn_smul (2 : ℝ) (mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)),
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
            (integrable_mul_lp2 f (P.realOperator s f - f))),
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
            (integrable_mul_lp2 f (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩))),
          Lp.coeFn_sub ((1 / s) • (P.realOperator s f - f))
            (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩),
          Lp.coeFn_smul (1 / s) (P.realOperator s f - f)] with x h1 h2 h3 h4 h5 h6 h7
        dsimp only [mkMul] at h1 h2 h3 ⊢
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h4, h3, Pi.smul_apply,
          smul_eq_mul, h5]
        have hu_x : u x = (1 / s) * (P.realOperator s f - f) x -
            (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) x := by
          dsimp only [u]; rw [h6, Pi.sub_apply, h7, Pi.smul_apply, smul_eq_mul]
        rw [hu_x, show (2 / s) * (f x * (P.realOperator s f - f) x) -
            2 * (f x * (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) x) =
            2 * (f x * ((1 / s) * (P.realOperator s f - f) x -
              (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩ : Lp ℝ 2 μ) x)) by ring,
          abs_mul, abs_of_nonneg zero_le_two]
      rw [hint_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_abs_mul_lp2_le f u) zero_le_two
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le ?_
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (P.generator_tendsto ⟨f, hf⟩)).const_mul (2 * ‖f‖)
  let lim_lp : Lp ℝ 1 μ :=
    (memLp_one_iff_integrable.mpr ((integrable_l2CarreDuChamp P f f).const_mul 2)).toLp
      (fun x ↦ 2 * l2CarreDuChamp P f f x)
  have hlim_eq : lp2ToLp1 μ (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩) -
      (2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩) = lim_lp := by
    ext1
    filter_upwards [Lp.coeFn_sub (lp2ToLp1 μ (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩))
        ((2 : ℝ) • mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)),
      coeFn_lp2ToLp1 (P.generator ⟨h, P.generator_domain.symm ▸ hh⟩),
      Lp.coeFn_smul (2 : ℝ) (mkMul (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩)),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        (integrable_mul_lp2 f (P.generator ⟨f, P.generator_domain.symm ▸ hf⟩))),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        ((integrable_l2CarreDuChamp P f f).const_mul 2))] with x h1 h2 h3 h4 h5
    dsimp only [mkMul, lim_lp] at h1 h3 ⊢
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5,
      l2CarreDuChamp_eq P hf hf hh hh_eq']; ring
  have hlim_nonneg : (0 : Lp ℝ 1 μ) ≤ lim_lp :=
    (isClosed_le (continuous_const : Continuous (fun _ : Lp ℝ 1 μ ↦ (0 : Lp ℝ 1 μ)))
      (continuous_id : Continuous (fun x : Lp ℝ 1 μ ↦ x))).mem_of_tendsto
      (hlim_eq ▸ htend1.sub htend2)
      (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Ioi 0) ↦ hq_nonneg s hs)
  rw [← Lp.coeFn_nonneg] at hlim_nonneg
  filter_upwards [hlim_nonneg, MemLp.coeFn_toLp
    (memLp_one_iff_integrable.mpr ((integrable_l2CarreDuChamp P f f).const_mul 2))] with x hx1 hx2
  rw [Pi.zero_apply] at hx1 ⊢; rw [hx2] at hx1; linarith

end L2CarreDuChamp

/-! ### 2. Bakry–Émery local and uniform Poincaré inequalities -/

section BakryEmeryPoincare

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a + b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma integrable_pow_four_of_memLp_sq {f : E → ℝ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) : Integrable (fun x ↦ f x ^ 4) μ :=
  hf2.integrable_sq.congr (ae_of_all _ fun _ ↦ by ring)

private lemma memLp_sq_sub_of_memLp_sq {u v : Lp ℝ 2 μ}
    (hu2 : MemLp (fun x ↦ u x ^ 2) 2 μ) (hv2 : MemLp (fun x ↦ v x ^ 2) 2 μ) :
    MemLp (fun x ↦ (u - v) x ^ 2) 2 μ := by
  rw [memLp_two_iff_integrable_sq (f := fun x ↦ (u - v) x ^ 2)
    ((Lp.aestronglyMeasurable (u - v)).pow 2)]
  have h4 : Integrable (fun x ↦ (u x - v x) ^ 4) μ := by
    refine ((integrable_pow_four_of_memLp_sq hu2).const_mul 8 |>.add
      ((integrable_pow_four_of_memLp_sq hv2).const_mul 8)).mono'
      (((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v)).pow 4) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), show u x - v x = u x + (-v x) by ring]
    have hle := add_pow_four_le (u x) (-v x)
    rw [show (-v x) ^ 4 = v x ^ 4 by ring] at hle
    change (u x + -v x) ^ 4 ≤ 8 * u x ^ 4 + 8 * v x ^ 4; linarith
  exact h4.congr ((Lp.coeFn_sub u v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]; ring)

private lemma memLp_sq_add_of_memLp_sq {u v : Lp ℝ 2 μ}
    (hu2 : MemLp (fun x ↦ u x ^ 2) 2 μ) (hv2 : MemLp (fun x ↦ v x ^ 2) 2 μ) :
    MemLp (fun x ↦ (u + v) x ^ 2) 2 μ := by
  rw [← sub_neg_eq_add u v]
  exact memLp_sq_sub_of_memLp_sq hu2
    (hv2.ae_eq ((Lp.coeFn_neg v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.neg_apply, neg_sq]))

private lemma memLp_two_mul_of_memLp_sq {u v : Lp ℝ 2 μ}
    (hu2 : MemLp (fun x ↦ u x ^ 2) 2 μ) (hv2 : MemLp (fun x ↦ v x ^ 2) 2 μ) :
    MemLp (fun x ↦ u x * v x) 2 μ := by
  refine ((hu2.add hv2).const_mul (1 / 2 : ℝ)).of_le
    ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have h1 : |u x| * |v x| ≤ (1 / 2 : ℝ) * (u x ^ 2 + v x ^ 2) := by
    nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
  exact h1.trans (le_abs_self _)

private lemma tendsto_symmTrunc_lp1 [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) :
    Tendsto (fun n : ℕ ↦
      lp2ToLp1 μ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)))
      atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n : ℕ,
      ‖lp2ToLp1 μ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)) -
        g‖ = ∫ x, |symmTrunc n g x - g x| ∂μ := fun n ↦ by
    rw [norm_lp1_eq_integral_abs]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub _ g,
      coeFn_lp2ToLp1 ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)),
      (memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  simp_rw [hnorm]
  have habs_le : ∀ (n : ℕ) (x : E), |symmTrunc n g x - g x| ≤ |g x| := fun n x ↦ by
    rw [symmTrunc_apply]; set a := g x
    rcases le_total a (-(n : ℝ)) with h1 | h1
    · rw [min_eq_left (h1.trans (by linarith)), max_eq_right h1, abs_of_nonneg (by linarith),
        abs_of_nonpos (h1.trans (by linarith))]; linarith
    · rcases le_total a (n : ℝ) with h2 | h2
      · rw [min_eq_left h2, max_eq_left h1, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h2, max_eq_left (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith)]; linarith
  have htend_pt : ∀ x : E, Tendsto (fun n : ℕ ↦ |symmTrunc n g x - g x|) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |g x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : |g x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    rw [symmTrunc_apply, min_eq_left (abs_le.mp hle).2, max_eq_left (abs_le.mp hle).1,
      sub_self, abs_zero]
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
    (F := fun n x ↦ |symmTrunc n g x - g x|)
    (fun n ↦ continuous_abs.comp_aestronglyMeasurable
      ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable g)))
    (memLp_one_iff_integrable.mp (Lp.memLp g)).abs
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact habs_le n x)
    (ae_of_all _ htend_pt)
  simpa using ht

private lemma tendsto_sq_realOperator_lp2 [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {g : Lp ℝ 2 μ} (hg2 : MemLp (fun x ↦ g x ^ 2) 2 μ)
    (u : ℝ → Lp ℝ 2 μ) (hu : ∀ r : ℝ, (u r : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2)
    (s : ℝ) : Tendsto u (𝓝 s) (𝓝 (u s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_le : ∀ r : ℝ, ‖u r - u s‖ ^ 2 ≤ Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ) *
      Real.sqrt (∫ x, (P.realOperator r g x - P.realOperator s g x) ^ 4 ∂μ) := fun r ↦ by
    have hur2 := memLp_sq_realOperator hM r hg2
    have hus2 := memLp_sq_realOperator hM s hg2
    have hdiff_sq : MemLp (fun x ↦ (P.realOperator r g x - P.realOperator s g x) ^ 2) 2 μ :=
      (memLp_sq_sub_of_memLp_sq hur2 hus2).ae_eq
        ((Lp.coeFn_sub _ _).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
    have hsum_sq : MemLp (fun x ↦ (P.realOperator r g x + P.realOperator s g x) ^ 2) 2 μ :=
      (memLp_sq_add_of_memLp_sq hur2 hus2).ae_eq
        ((Lp.coeFn_add _ _).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.add_apply])
    set d_lp := hdiff_sq.toLp (fun x ↦ (P.realOperator r g x - P.realOperator s g x) ^ 2)
    set s_lp := hsum_sq.toLp (fun x ↦ (P.realOperator r g x + P.realOperator s g x) ^ 2)
    have hnorm_sq : ‖u r - u s‖ ^ 2 = ⟪d_lp, s_lp⟫_ℝ := by
      rw [norm_sq_eq_integral_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u r) (u s), hu r, hu s, hdiff_sq.coeFn_toLp,
        hsum_sq.coeFn_toLp] with x hsub hr hs hd hsm
      rw [hsub, Pi.sub_apply, hr, hs, hd, hsm, RCLike.inner_apply, conj_trivial]; ring
    have hd_norm : ‖d_lp‖ =
        Real.sqrt (∫ x, (P.realOperator r g x - P.realOperator s g x) ^ 4 ∂μ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq]
      congr 1; exact integral_congr_ae (hdiff_sq.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only [d_lp] at hx ⊢; rw [hx]; ring)
    have hs_norm : ‖s_lp‖ ≤ Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ) := by
      have hsq : ‖s_lp‖ ^ 2 ≤ 16 * ∫ x, g x ^ 4 ∂μ := by
        rw [norm_sq_eq_integral_sq]
        have hr4 := integrable_pow_four_of_memLp_sq hur2
        have hs4 := integrable_pow_four_of_memLp_sq hus2
        have hpt : (fun x ↦ s_lp x ^ 2) ≤ᵐ[μ]
            fun x ↦ 8 * P.realOperator r g x ^ 4 + 8 * P.realOperator s g x ^ 4 := by
          filter_upwards [hsum_sq.coeFn_toLp] with x hx
          rw [hx, show ((P.realOperator r g x + P.realOperator s g x) ^ 2) ^ 2 =
            (P.realOperator r g x + P.realOperator s g x) ^ 4 by ring]
          exact add_pow_four_le (P.realOperator r g x) (P.realOperator s g x) |>.trans_eq (by ring)
        have hm := integral_mono_ae (Lp.memLp s_lp).integrable_sq
          ((hr4.const_mul 8).add (hs4.const_mul 8)) hpt
        simp only [Pi.add_apply] at hm
        rw [integral_add (hr4.const_mul 8) (hs4.const_mul 8), integral_const_mul,
          integral_const_mul] at hm
        linarith [(l4_contraction hS hM r hg2).2, (l4_contraction hS hM s hg2).2]
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    calc ‖u r - u s‖ ^ 2 = ⟪d_lp, s_lp⟫_ℝ := hnorm_sq
      _ ≤ ‖d_lp‖ * ‖s_lp‖ := real_inner_le_norm d_lp s_lp
      _ ≤ Real.sqrt (∫ x, (P.realOperator r g x - P.realOperator s g x) ^ 4 ∂μ) *
          Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ) := by rw [hd_norm]; gcongr
      _ = Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ) *
          Real.sqrt (∫ x, (P.realOperator r g x - P.realOperator s g x) ^ 4 ∂μ) := mul_comm _ _
  have hlim_rhs : Tendsto (fun r : ℝ ↦ Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ) *
      Real.sqrt (∫ x, (P.realOperator r g x - P.realOperator s g x) ^ 4 ∂μ)) (𝓝 s) (𝓝 0) := by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_realOperator_l4_of_memLp_sq hS hM hg2 s)
    rw [Real.sqrt_zero] at hrt
    simpa only [Function.comp_def, mul_zero] using
      hrt.const_mul (Real.sqrt (16 * ∫ x, g x ^ 4 ∂μ))
  have hsq_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ sq_nonneg _) hsq_le
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma variance_withDensity_eq [IsFiniteMeasure μ]
    {w h h_sq : Lp ℝ 2 μ} (hw_nn : 0 ≤ᵐ[μ] w) (hw_int : ∫ x, w x ∂μ = 1)
    (hh_sq : (h_sq : E → ℝ) =ᵐ[μ] fun x ↦ h x ^ 2) :
    Var[h; μ.withDensity (fun x ↦ ENNReal.ofReal (w x))] =
      ⟪w, h_sq⟫_ℝ - (∫ x, w x * h x ∂μ) ^ 2 := by
  let ν : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_lp2 μ w) hw_nn,
      hw_int, ENNReal.ofReal_one]⟩
  have hw_lt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hw_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) μ :=
    (Lp.aestronglyMeasurable w).aemeasurable.ennreal_ofReal
  have hwh_sq_int : Integrable (fun x ↦ w x * h x ^ 2) μ :=
    (integrable_mul_lp2 w h_sq).congr (hh_sq.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hh_mem_ν : MemLp (h : E → ℝ) 2 ν := by
    rw [memLp_two_iff_integrable_sq
      ((Lp.aestronglyMeasurable h).mono_ac (withDensity_absolutelyContinuous _ _)),
      integrable_withDensity_iff_integrable_smul₀' hw_meas hw_lt]
    exact hwh_sq_int.congr (hw_nn.mono fun _ hx ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul])
  rw [variance_eq_sub hh_mem_ν]
  have hmean : ∫ x, h x ∂ν = ∫ x, w x * h x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt]
    exact integral_congr_ae (hw_nn.mono fun _ hx ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul])
  have hsq : ∫ x, ((h : E → ℝ) ^ 2) x ∂ν = ∫ x, w x * h x ^ 2 ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt]
    exact integral_congr_ae (hw_nn.mono fun _ hx ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, Pi.pow_apply])
  have hinner : ⟪w, h_sq⟫_ℝ = ∫ x, w x * h x ^ 2 ∂μ := by
    rw [inner_lp2_eq_integral_mul]
    exact integral_congr_ae (hh_sq.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hsq, hmean, hinner]

private lemma variance_sub_variance_realOperator_eq [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    (T : ℝ) {f_δ : Lp ℝ 2 μ} (hfδ_nn : 0 ≤ᵐ[μ] f_δ) (hfδ_int : ∫ x, f_δ x ∂μ = 1)
    {g g_sq u_T : Lp ℝ 2 μ}
    (hg_sq : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (huT : (u_T : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator T g x ^ 2) :
    Var[g; μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator T f_δ x))] -
        Var[P.realOperator T g; μ.withDensity (fun x ↦ ENNReal.ofReal (f_δ x))] =
      ⟪P.realOperator T f_δ, g_sq⟫_ℝ - ⟪f_δ, u_T⟫_ℝ := by
  have h1 := variance_withDensity_eq (hM.realOperator_nonneg T hfδ_nn)
    ((integral_realOperator_eq hS hM T f_δ).trans hfδ_int) hg_sq
  have h2 := variance_withDensity_eq hfδ_nn hfδ_int huT
  have hmean_eq : ∫ x, P.realOperator T f_δ x * g x ∂μ =
      ∫ x, f_δ x * P.realOperator T g x ∂μ := by
    rw [← inner_lp2_eq_integral_mul, ← inner_lp2_eq_integral_mul]
    exact hS.inner_realOperator T f_δ g
  rw [h1, h2, hmean_eq]; ring

private lemma integral_mul_markovL1Op_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {T s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    {f_δ : Lp ℝ 2 μ} (hfδ_nn : 0 ≤ᵐ[μ] f_δ)
    {γ_lp : Lp ℝ 1 μ} (hγ_nn : 0 ≤ᵐ[μ] γ_lp)
    (hftγ_int : Integrable (fun x ↦ P.realOperator T f_δ x * γ_lp x) μ) :
    Integrable (fun x ↦ P.realOperator (T - s) f_δ x * markovL1Op P s γ_lp x) μ ∧
      ∫ x, P.realOperator (T - s) f_δ x * markovL1Op P s γ_lp x ∂μ ≤
        ∫ x, P.realOperator T f_δ x * γ_lp x ∂μ := by
  set f_r := P.realOperator (T - s) f_δ
  set f_t := P.realOperator T f_δ
  have hfr_nn : 0 ≤ᵐ[μ] f_r := hM.realOperator_nonneg (T - s) hfδ_nn
  have hft_nn : 0 ≤ᵐ[μ] f_t := hM.realOperator_nonneg T hfδ_nn
  have hmγ_nn : 0 ≤ᵐ[μ] markovL1Op P s γ_lp := markovL1Op_nonneg hS hM s hγ_nn
  let truncLp : ℕ → Lp ℝ 2 μ := fun n ↦
    (memLp_symmTrunc_two n (Lp.aestronglyMeasurable γ_lp)).toLp (symmTrunc n γ_lp)
  have htrunc_le : ∀ n : ℕ, (truncLp n : E → ℝ) ≤ᵐ[μ] γ_lp := fun n ↦ by
    filter_upwards [(memLp_symmTrunc_two n (Lp.aestronglyMeasurable γ_lp)).coeFn_toLp, hγ_nn] with
      x hx hgx
    rw [Pi.zero_apply] at hgx; dsimp only [truncLp]; rw [hx, symmTrunc_apply]
    exact max_le (min_le_left _ _) (by linarith)
  have htrunc_nn : ∀ n : ℕ, 0 ≤ᵐ[μ] truncLp n := fun n ↦ by
    filter_upwards [(memLp_symmTrunc_two n (Lp.aestronglyMeasurable γ_lp)).coeFn_toLp, hγ_nn] with
      x hx hgx
    rw [Pi.zero_apply] at hgx ⊢; dsimp only [truncLp]; rw [hx, symmTrunc_apply]
    exact le_max_of_le_left (le_min hgx (Nat.cast_nonneg n))
  have hM_bound : ∀ M : ℕ,
      ∫ x, min (max (f_r x) 0) (M : ℝ) * max (markovL1Op P s γ_lp x) 0 ∂μ ≤
        ∫ x, f_t x * γ_lp x ∂μ := fun M ↦ by
    have hfM_mem : MemLp (fun x ↦ min (max (f_r x) 0) (M : ℝ)) 2 μ :=
      (Lp.memLp f_r).of_le_mul (((continuous_id.max continuous_const).min
        continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f_r)) (c := 1)
        (hfr_nn.mono fun x hx ↦ by
          rw [Pi.zero_apply] at hx; rw [max_eq_left hx, one_mul,
            Real.norm_of_nonneg (le_min hx (Nat.cast_nonneg M)), Real.norm_of_nonneg hx]
          exact min_le_left _ _)
    have hlim_M : Tendsto (fun n : ℕ ↦
        ∫ x, min (max (f_r x) 0) (M : ℝ) * P.realOperator s (truncLp n) x ∂μ) atTop
        (𝓝 (∫ x, min (max (f_r x) 0) (M : ℝ) * max (markovL1Op P s γ_lp x) 0 ∂μ)) := by
      have h_int_eq : ∫ x, min (max (f_r x) 0) (M : ℝ) * max (markovL1Op P s γ_lp x) 0 ∂μ =
          ∫ x, min (max (f_r x) 0) (M : ℝ) * markovL1Op P s γ_lp x ∂μ :=
        integral_congr_ae (hmγ_nn.mono fun _ hx ↦ by
          rw [Pi.zero_apply] at hx; dsimp only; rw [max_eq_left hx])
      rw [h_int_eq]
      have hdiff_le : ∀ n : ℕ, |∫ x, min (max (f_r x) 0) (M : ℝ) *
            P.realOperator s (truncLp n) x ∂μ -
          ∫ x, min (max (f_r x) 0) (M : ℝ) * markovL1Op P s γ_lp x ∂μ| ≤
          (M : ℝ) * ‖markovL1Op P s (lp2ToLp1 μ (truncLp n)) - markovL1Op P s γ_lp‖ := fun n ↦ by
        have hi1 : Integrable (fun x ↦ min (max (f_r x) 0) (M : ℝ) *
            P.realOperator s (truncLp n) x) μ :=
          (integrable_mul_lp2 (hfM_mem.toLp _) (P.realOperator s (truncLp n))).congr
            (hfM_mem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
        have hi2 : Integrable (fun x ↦ min (max (f_r x) 0) (M : ℝ) * markovL1Op P s γ_lp x) μ :=
          ((memLp_one_iff_integrable.mp (Lp.memLp (markovL1Op P s γ_lp))).abs.const_mul
            (M : ℝ)).mono' (((continuous_id.max continuous_const).min
            continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f_r) |>.mul
            (Lp.aestronglyMeasurable _)) (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M))]
              exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
        rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : (fun x ↦ ‖min (max (f_r x) 0) (M : ℝ) * P.realOperator s (truncLp n) x -
            min (max (f_r x) 0) (M : ℝ) * markovL1Op P s γ_lp x‖) ≤ᵐ[μ]
            fun x ↦ (M : ℝ) * |(markovL1Op P s (lp2ToLp1 μ (truncLp n)) -
              markovL1Op P s γ_lp) x| := by
          filter_upwards [markovL1Op_lp2ToLp1 hS hM s (truncLp n) ▸
              coeFn_lp2ToLp1 (P.realOperator s (truncLp n)),
            Lp.coeFn_sub (markovL1Op P s (lp2ToLp1 μ (truncLp n))) (markovL1Op P s γ_lp)] with
            x h1 h2
          rw [Real.norm_eq_abs, h2, Pi.sub_apply, h1, ← mul_sub, abs_mul,
            abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M))]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        refine (integral_mono_ae (hi1.sub hi2).norm ((memLp_one_iff_integrable.mp
          (Lp.memLp _)).abs.const_mul _) hpt).trans_eq ?_
        rw [integral_const_mul, ← norm_lp1_eq_integral_abs]
      have ht0 : Tendsto (fun n : ℕ ↦
          (M : ℝ) * ‖markovL1Op P s (lp2ToLp1 μ (truncLp n)) - markovL1Op P s γ_lp‖)
          atTop (𝓝 0) := by
        have ht := (((markovL1Op P s).continuous.tendsto γ_lp).comp (tendsto_symmTrunc_lp1 γ_lp))
        rw [tendsto_iff_norm_sub_tendsto_zero] at ht
        simpa only [Function.comp_def, mul_zero] using ht.const_mul (M : ℝ)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (Real.norm_eq_abs _).le.trans (hdiff_le n)) ht0)
    have hstep : ∀ n : ℕ,
        ∫ x, min (max (f_r x) 0) (M : ℝ) * P.realOperator s (truncLp n) x ∂μ ≤
          ∫ x, f_t x * γ_lp x ∂μ := fun n ↦ by
      have hi1 : Integrable (fun x ↦ min (max (f_r x) 0) (M : ℝ) *
          P.realOperator s (truncLp n) x) μ :=
        (integrable_mul_lp2 (hfM_mem.toLp _) (P.realOperator s (truncLp n))).congr
          (hfM_mem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
      have hle1 : ∫ x, min (max (f_r x) 0) (M : ℝ) * P.realOperator s (truncLp n) x ∂μ ≤
          ∫ x, f_r x * P.realOperator s (truncLp n) x ∂μ :=
        integral_mono_ae hi1 (integrable_mul_lp2 f_r _) (by
          filter_upwards [hfr_nn, hM.realOperator_nonneg s (htrunc_nn n)] with x hfr hps
          rw [Pi.zero_apply] at hfr hps; rw [max_eq_left hfr]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hps)
      have heq_adj : ∫ x, f_r x * P.realOperator s (truncLp n) x ∂μ =
          ∫ x, f_t x * truncLp n x ∂μ := by
        rw [← inner_lp2_eq_integral_mul, ← inner_lp2_eq_integral_mul,
          ← hS.inner_realOperator s f_r (truncLp n)]
        congr 1; dsimp only [f_t, f_r]
        rw [← P.realOperator_add_apply s (T - s) hs (sub_nonneg.mpr hsT) f_δ, add_sub_cancel]
      have hle2 : ∫ x, f_t x * truncLp n x ∂μ ≤ ∫ x, f_t x * γ_lp x ∂μ :=
        integral_mono_ae (integrable_mul_lp2 f_t (truncLp n)) hftγ_int (by
          filter_upwards [hft_nn, htrunc_le n] with x hfx htx
          exact mul_le_mul_of_nonneg_left htx hfx)
      exact hle1.trans (heq_adj ▸ hle2)
    exact le_of_tendsto hlim_M (Eventually.of_forall hstep)
  have hmeas : AEStronglyMeasurable (fun x ↦ f_r x * markovL1Op P s γ_lp x) μ :=
    (Lp.aestronglyMeasurable f_r).mul (Lp.aestronglyMeasurable _)
  have hnn_prod : 0 ≤ᵐ[μ] fun x ↦ f_r x * markovL1Op P s γ_lp x := by
    filter_upwards [hfr_nn, hmγ_nn] with x hx1 hx2; exact mul_nonneg hx1 hx2
  have hsup : ∫⁻ x, ENNReal.ofReal (f_r x * markovL1Op P s γ_lp x) ∂μ ≤
      ENNReal.ofReal (∫ x, f_t x * γ_lp x ∂μ) := by
    have hm_eq : (fun x ↦ ENNReal.ofReal (f_r x * markovL1Op P s γ_lp x)) =ᵐ[μ]
        fun x ↦ ⨆ M : ℕ, ENNReal.ofReal
          (min (max (f_r x) 0) (M : ℝ) * max (markovL1Op P s γ_lp x) 0) := by
      filter_upwards [hfr_nn, hmγ_nn] with x hfx hgx
      rw [Pi.zero_apply] at hfx hgx; rw [max_eq_left hgx]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge (f_r x)
        exact le_iSup_of_le N (by rw [max_eq_left hfx, min_eq_left hN])
      · exact iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by rw [max_eq_left hfx]; exact min_le_left _ _) hgx)
    have h_isup := lintegral_iSup'
      (f := fun M : ℕ ↦ fun x : E ↦
        ENNReal.ofReal (min (max (f_r x) 0) (M : ℝ) * max (markovL1Op P s γ_lp x) 0))
      (fun M ↦ ((((continuous_id.max continuous_const).min
        continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f_r)).mul
        ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (markovL1Op P s γ_lp)))).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x M₁ M₂ hM ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hM)) (le_max_right _ _)))
    rw [lintegral_congr_ae hm_eq, h_isup]
    refine iSup_le fun M ↦ ?_
    have hi_M : Integrable (fun x ↦ min (max (f_r x) 0) (M : ℝ) *
        max (markovL1Op P s γ_lp x) 0) μ :=
      ((memLp_one_iff_integrable.mp (Lp.memLp (markovL1Op P s γ_lp))).abs.const_mul
        (M : ℝ)).mono' ((((continuous_id.max continuous_const).min
        continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f_r)).mul
        ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M)),
            abs_of_nonneg (le_max_right _ _)]
          exact mul_le_mul (min_le_right _ _)
            (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) (Nat.cast_nonneg M))
    rw [← ofReal_integral_eq_lintegral_ofReal hi_M (ae_of_all _ fun _ ↦
      mul_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M)) (le_max_right _ _))]
    exact ENNReal.ofReal_le_ofReal (hM_bound M)
  have hint_prod : Integrable (fun x ↦ f_r x * markovL1Op P s γ_lp x) μ :=
    ⟨hmeas, by
      have h_eq : (fun x ↦ ‖f_r x * markovL1Op P s γ_lp x‖ₑ) =ᵐ[μ]
          fun x ↦ ENNReal.ofReal (f_r x * markovL1Op P s γ_lp x) :=
        hnn_prod.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_of_nonneg hx]
      change (∫⁻ x, ‖f_r x * markovL1Op P s γ_lp x‖ₑ ∂μ) < ⊤
      rw [lintegral_congr_ae h_eq]
      exact hsup.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint_prod, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (by
      filter_upwards [hft_nn, hγ_nn] with x h1 h2; exact mul_nonneg h1 h2)),
    ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod]
  exact hsup

private lemma hasDerivAt_realOperator_sub_const
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {x : Lp ℝ 2 μ} (hx : x ∈ P.domain) {T s : ℝ} (hs : s < T) :
    HasDerivAt (fun v : ℝ ↦ P.realOperator (T - v) x)
      (-P.generator ⟨P.realOperator (T - s) x,
        P.generator_domain.symm ▸ P.realOperator_mem_domain hx⟩) s := by
  have h1 : HasDerivAt (fun w : ℝ ↦ P.realOperator w x)
      (P.generator ⟨P.realOperator (T - s) x,
        P.generator_domain.symm ▸ P.realOperator_mem_domain hx⟩) ((fun v : ℝ ↦ T - v) s) :=
    (P.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ (sub_pos.mpr hs).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hs))
  have h2 : HasDerivAt (fun v : ℝ ↦ T - v) (-1) s := by simpa using (hasDerivAt_id s).const_sub T
  exact (h1.scomp s h2).congr_deriv (by simp)

private lemma hasDerivAt_phi_local_poincare [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {T : ℝ} {f_δ : Lp ℝ 2 μ} (hfδ : f_δ ∈ P.domain)
    (hfδ_sq : MemLp (fun x ↦ f_δ x ^ 2) 2 μ)
    {g g_sq : Lp ℝ 2 μ} (hg : g ∈ P.domain) (hg_sq : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (u : ℝ → Lp ℝ 2 μ) (hu_dom : ∀ r ∈ Set.Icc 0 T, u r ∈ P.domain)
    (hu_eq : ∀ r : ℝ, (u r : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    HasDerivAt (fun v : ℝ ↦ ⟪P.realOperator (T - v) f_δ, u v⟫_ℝ)
      (-2 * ∫ x, P.realOperator (T - s) f_δ x *
        l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ) s := by
  have hg2 : MemLp (fun x ↦ g x ^ 2) 2 μ := (Lp.memLp g_sq).ae_eq hg_sq
  have hfr_mem : MemLp (fun x ↦ P.realOperator (T - s) f_δ x ^ 2) 2 μ :=
    memLp_sq_realOperator hM (T - s) hfδ_sq
  have hps_mem : MemLp (fun x ↦ P.realOperator s g x ^ 2) 2 μ := memLp_sq_realOperator hM s hg2
  have hfr_dom : P.realOperator (T - s) f_δ ∈ P.domain := P.realOperator_mem_domain hfδ
  have hus_dom : u s ∈ P.domain := hu_dom s ⟨hs.1.le, hs.2.le⟩
  have hps_dom : P.realOperator s g ∈ P.domain := P.realOperator_mem_domain hg
  set Lfr : Lp ℝ 2 μ := P.generator ⟨P.realOperator (T - s) f_δ, P.generator_domain.symm ▸ hfr_dom⟩
  set Lps : Lp ℝ 2 μ := P.generator ⟨P.realOperator s g, P.generator_domain.symm ▸ hps_dom⟩
  set Lus : Lp ℝ 2 μ := P.generator ⟨u s, P.generator_domain.symm ▸ hus_dom⟩
  have hm_mem : ∀ v : ℝ, MemLp (fun x ↦ P.realOperator (T - s) f_δ x *
      (P.realOperator v g x + P.realOperator s g x)) 2 μ := fun v ↦
    (memLp_two_mul_of_memLp_sq hfr_mem ((memLp_sq_add_of_memLp_sq
      (memLp_sq_realOperator hM v hg2) hps_mem))).ae_eq
      ((Lp.coeFn_add (P.realOperator v g) (P.realOperator s g)).mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.add_apply])
  let m : ℝ → Lp ℝ 2 μ := fun v ↦
    (hm_mem v).toLp (fun x ↦ P.realOperator (T - s) f_δ x *
      (P.realOperator v g x + P.realOperator s g x))
  have hm_tend : Tendsto m (𝓝 s) (𝓝 (m s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_le : ∀ v : ℝ, ‖m v - m s‖ ^ 2 ≤ Real.sqrt (∫ x, P.realOperator (T - s) f_δ x ^ 4 ∂μ) *
        Real.sqrt (∫ x, (P.realOperator v g x - P.realOperator s g x) ^ 4 ∂μ) := fun v ↦ by
      have h2_mem : MemLp (fun x ↦ (P.realOperator v g x - P.realOperator s g x) ^ 2) 2 μ :=
        (memLp_sq_sub_of_memLp_sq (memLp_sq_realOperator hM v hg2) hps_mem).ae_eq
          ((Lp.coeFn_sub _ _).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
      set lp1 := hfr_mem.toLp (fun x ↦ P.realOperator (T - s) f_δ x ^ 2)
      set lp2 := h2_mem.toLp (fun x ↦ (P.realOperator v g x - P.realOperator s g x) ^ 2)
      have hnorm : ‖m v - m s‖ ^ 2 = ⟪lp1, lp2⟫_ℝ := by
        rw [norm_sq_eq_integral_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (m v) (m s), (hm_mem v).coeFn_toLp, (hm_mem s).coeFn_toLp,
          hfr_mem.coeFn_toLp, h2_mem.coeFn_toLp] with x hsub hmv hms h1x h2x
        rw [hsub, Pi.sub_apply, hmv, hms, h1x, h2x, RCLike.inner_apply, conj_trivial]; ring
      have hn1 : ‖lp1‖ = Real.sqrt (∫ x, P.realOperator (T - s) f_δ x ^ 4 ∂μ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq]
        congr 1; exact integral_congr_ae (hfr_mem.coeFn_toLp.mono fun _ hx ↦ by
          dsimp only [lp1] at hx ⊢; rw [hx]; ring)
      have hn2 : ‖lp2‖ =
          Real.sqrt (∫ x, (P.realOperator v g x - P.realOperator s g x) ^ 4 ∂μ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq]
        congr 1; exact integral_congr_ae (h2_mem.coeFn_toLp.mono fun _ hx ↦ by
          dsimp only [lp2] at hx ⊢; rw [hx]; ring)
      rw [hnorm, ← hn1, ← hn2]; exact real_inner_le_norm lp1 lp2
    have hlim : Tendsto (fun v : ℝ ↦ Real.sqrt (∫ x, P.realOperator (T - s) f_δ x ^ 4 ∂μ) *
        Real.sqrt (∫ x, (P.realOperator v g x - P.realOperator s g x) ^ 4 ∂μ)) (𝓝 s) (𝓝 0) := by
      have hrt := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_realOperator_l4_of_memLp_sq hS hM hg2 s)
      rw [Real.sqrt_zero] at hrt
      simpa only [Function.comp_def, mul_zero] using
        hrt.const_mul (Real.sqrt (∫ x, P.realOperator (T - s) f_δ x ^ 4 ∂μ))
    have hsq_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ sq_nonneg _) hsq_le
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have ht1 : Tendsto (fun v : ℝ ↦ ⟪(v - s)⁻¹ • (P.realOperator (T - v) f_δ -
      P.realOperator (T - s) f_δ), u v⟫_ℝ) (nhdsWithin s {s}ᶜ) (𝓝 (-⟪Lfr, u s⟫_ℝ)) := by
    have hd' := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_realOperator_sub_const P hfδ hs.2)
    have hu_t : Tendsto u (nhdsWithin s {s}ᶜ) (𝓝 (u s)) :=
      (tendsto_sq_realOperator_lp2 hS hM hg2 u hu_eq s).mono_left nhdsWithin_le_nhds
    simpa only [inner_neg_left] using (hd'.congr fun v ↦ slope_def_module _ _ _).inner hu_t
  have ht2 : Tendsto (fun v : ℝ ↦ ⟪m v, (v - s)⁻¹ • (P.realOperator v g - P.realOperator s g)⟫_ℝ)
      (nhdsWithin s {s}ᶜ) (𝓝 ⟪m s, Lps⟫_ℝ) := by
    have hd_g := (P.realOperator_hasDerivWithinAt_Ici ⟨g, hg⟩ hs.1.le).hasDerivAt
      (Ici_mem_nhds hs.1)
    rw [hasDerivAt_iff_tendsto_slope] at hd_g
    exact (hm_tend.mono_left nhdsWithin_le_nhds).inner (hd_g.congr fun v ↦ slope_def_module _ _ _)
  have hslope_eq : ∀ᶠ v in nhdsWithin s {s}ᶜ,
      slope (fun w : ℝ ↦ ⟪P.realOperator (T - w) f_δ, u w⟫_ℝ) s v =
      ⟪(v - s)⁻¹ • (P.realOperator (T - v) f_δ - P.realOperator (T - s) f_δ), u v⟫_ℝ +
        ⟪m v, (v - s)⁻¹ • (P.realOperator v g - P.realOperator s g)⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with v _
    have hsplit : ⟪P.realOperator (T - v) f_δ, u v⟫_ℝ - ⟪P.realOperator (T - s) f_δ, u s⟫_ℝ =
        ⟪P.realOperator (T - v) f_δ - P.realOperator (T - s) f_δ, u v⟫_ℝ +
          ⟪P.realOperator (T - s) f_δ, u v - u s⟫_ℝ := by rw [inner_sub_left, inner_sub_right]; ring
    have hterm2_eq : ⟪P.realOperator (T - s) f_δ, u v - u s⟫_ℝ =
        ⟪m v, P.realOperator v g - P.realOperator s g⟫_ℝ := by
      rw [inner_lp2_eq_integral_mul, inner_lp2_eq_integral_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u v) (u s), hu_eq v, hu_eq s, (hm_mem v).coeFn_toLp,
        Lp.coeFn_sub (P.realOperator v g) (P.realOperator s g)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply]; ring
    rw [slope_def_field, div_eq_mul_inv, mul_comm, hsplit, hterm2_eq, mul_add,
      ← real_inner_smul_left, ← real_inner_smul_right]
  have hderiv_val : -⟪Lfr, u s⟫_ℝ + ⟪m s, Lps⟫_ℝ =
      -2 * ∫ x, P.realOperator (T - s) f_δ x *
        l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ := by
    rw [inner_generator_comm hS hfr_dom hus_dom, inner_lp2_eq_integral_mul,
      inner_lp2_eq_integral_mul]
    have h2 : ∫ x, m s x * Lps x ∂μ = 2 * ∫ x, P.realOperator (T - s) f_δ x *
        (P.realOperator s g x * Lps x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((hm_mem s).coeFn_toLp.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx]; ring)
    have hu_sq' : (u s : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator s g x * P.realOperator s g x :=
      (hu_eq s).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, sq]
    have hgam := l2CarreDuChamp_eq P hps_dom hps_dom hus_dom hu_sq'
    have hiA := integrable_mul_lp2 (P.realOperator (T - s) f_δ) Lus
    have hm_ps := memLp_two_mul_of_memLp_sq hfr_mem hps_mem
    have hiB : Integrable (fun x ↦ P.realOperator (T - s) f_δ x *
        (P.realOperator s g x * Lps x)) μ :=
      (integrable_mul_lp2 (hm_ps.toLp _) Lps).congr
        (hm_ps.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, mul_assoc])
    have hint_gam : ∫ x, P.realOperator (T - s) f_δ x *
        l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ =
        (1 / 2 : ℝ) * (∫ x, P.realOperator (T - s) f_δ x * Lus x ∂μ -
          2 * ∫ x, P.realOperator (T - s) f_δ x * (P.realOperator s g x * Lps x) ∂μ) := by
      rw [hgam, ← integral_const_mul (2 : ℝ), ← integral_sub hiA (hiB.const_mul 2),
        ← integral_const_mul (1 / 2 : ℝ)]
      refine integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Lps, Lus]; ring)
    rw [h2, hint_gam]; ring
  rw [hasDerivAt_iff_tendsto_slope, ← hderiv_val]
  exact (ht1.add ht2).congr' (hslope_eq.mono fun _ h ↦ h.symm)

private lemma variance_le_integral_weight_of_cd [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {δ t : ℝ} (hδt : δ < t)
    {f_δ : Lp ℝ 2 μ} (hfδ_dom : f_δ ∈ P.domain) (hfδ_nn : 0 ≤ᵐ[μ] f_δ)
    (hfδ_int : ∫ x, f_δ x ∂μ = 1) (hfδ_sq : MemLp (fun x ↦ f_δ x ^ 2) 2 μ)
    {g g_sq : Lp ℝ 2 μ} (hg_dom : g ∈ P.domain) (hg_sq_dom : g_sq ∈ P.domain)
    (hg_sq : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (hpr_sq : ∀ r ∈ Set.Icc 0 (t - δ),
      ∃ u ∈ P.domain, (u : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2)
    (c : ℝ → ℝ) (hc_cont : ContinuousOn c (Set.Icc 0 (t - δ)))
    (hc_nn : ∀ r ∈ Set.Icc 0 (t - δ), 0 ≤ c r)
    (hcd : ∀ r ∈ Set.Icc 0 (t - δ),
      l2CarreDuChamp P (P.realOperator r g) (P.realOperator r g) ≤ᵐ[μ]
        fun x ↦ c r * markovL1Op P r (l2CarreDuChampLp P g g) x) :
    Var[g; μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator (t - δ) f_δ x))] -
        Var[P.realOperator (t - δ) g; μ.withDensity (fun x ↦ ENNReal.ofReal (f_δ x))] ≤
      (2 * ∫ u in (0 : ℝ)..(t - δ), c u) *
        ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ := by
  set T := t - δ
  have hT_pos : 0 < T := sub_pos.mpr hδt
  choose u hu_dom hu_eq_in using fun r (hr : r ∈ Set.Icc 0 T) ↦ hpr_sq r hr
  have hg2 : MemLp (fun x ↦ g x ^ 2) 2 μ := (Lp.memLp g_sq).ae_eq hg_sq
  let uFull : ℝ → Lp ℝ 2 μ := fun r ↦
    if hr : r ∈ Set.Icc 0 T then u r hr
    else (memLp_sq_realOperator hM r hg2).toLp (fun x ↦ P.realOperator r g x ^ 2)
  have huFull_dom : ∀ r ∈ Set.Icc 0 T, uFull r ∈ P.domain := fun r hr ↦ by
    dsimp only [uFull]; rw [dite_eq_left_of_eq_true (eq_true hr)]; exact hu_dom r hr
  have huFull_eq : ∀ r : ℝ, (uFull r : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2 := fun r ↦ by
    dsimp only [uFull]; split_ifs with hr
    · exact hu_eq_in r hr
    · exact MemLp.coeFn_toLp _
  have hvar := variance_sub_variance_realOperator_eq hS hM T hfδ_nn hfδ_int hg_sq (huFull_eq T)
  have hu0 : uFull 0 = g_sq := by
    ext1; exact (huFull_eq 0).trans (hg_sq.mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [P.realOperator_zero, ContinuousLinearMap.id_apply, hx])
  set f_t := P.realOperator T f_δ
  have hft_mem : MemLp (fun x ↦ f_t x ^ 2) 2 μ := memLp_sq_realOperator hM T hfδ_sq
  have hft_gam_int : Integrable (fun x ↦ f_t x * l2CarreDuChamp P g g x) μ := by
    have hg_sq' : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x * g x :=
      hg_sq.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, sq]
    rw [l2CarreDuChamp_eq P hg_dom hg_dom hg_sq_dom hg_sq']
    have hi1 := integrable_mul_lp2 f_t (P.generator ⟨g_sq, P.generator_domain.symm ▸ hg_sq_dom⟩)
    have hfg_mem := memLp_two_mul_of_memLp_sq hft_mem hg2
    have hi2 := integrable_mul_lp2 (hfg_mem.toLp (fun x ↦ f_t x * g x))
      (P.generator ⟨g, P.generator_domain.symm ▸ hg_dom⟩)
    refine ((hi1.sub hi2).sub hi2).const_mul (1 / 2 : ℝ) |>.congr
      (hfg_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    change (1 / 2 : ℝ) * ((f_t x * (P.generator ⟨g_sq, P.generator_domain.symm ▸ hg_sq_dom⟩ :
        Lp ℝ 2 μ) x - hfg_mem.toLp (fun y ↦ f_t y * g y) x *
          (P.generator ⟨g, P.generator_domain.symm ▸ hg_dom⟩ : Lp ℝ 2 μ) x) -
        hfg_mem.toLp (fun y ↦ f_t y * g y) x *
          (P.generator ⟨g, P.generator_domain.symm ▸ hg_dom⟩ : Lp ℝ 2 μ) x) = _
    rw [hx]; dsimp only; ring
  have hgam_nn : 0 ≤ᵐ[μ] l2CarreDuChamp P g g :=
    l2CarreDuChamp_self_nonneg hM hg_dom hg_sq_dom hg_sq
  set K := ∫ x, f_t x * l2CarreDuChamp P g g x ∂μ
  let Φ : ℝ → ℝ := fun s ↦ ⟪P.realOperator (T - s) f_δ, uFull s⟫_ℝ
  let ψ : ℝ → ℝ := fun s ↦ Φ s + 2 * K * ∫ u in (0 : ℝ)..s, c u
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
    ((P.continuous_realOperator_apply f_δ).comp (continuous_const.sub continuous_id)).inner
      (continuous_iff_continuousAt.mpr fun s ↦
        tendsto_sq_realOperator_lp2 hS hM hg2 uFull huFull_eq s) |>.continuousOn
  have hc_int : IntervalIntegrable c MeasureTheory.volume 0 T :=
    (hc_cont.mono (by rw [Set.uIcc_of_le hT_pos.le])).intervalIntegrable
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    hΦ_cont.add (continuousOn_const.mul
      ((intervalIntegral.continuousOn_primitive_interval' hc_int left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hT_pos.le])))
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦
      -2 * ∫ x, P.realOperator (T - s) f_δ x *
        l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ +
        2 * K * c s) (convex_Icc 0 T) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hΦ_d := hasDerivAt_phi_local_poincare hS hM hfδ_dom hfδ_sq hg_dom hg_sq uFull
        huFull_dom huFull_eq hs
      have hI_d : HasDerivAt (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, c u) (c s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hc_int.mono_set (by
            rw [Set.uIcc_of_le hT_pos.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc_right hs.2.le))
          ⟨Ioo 0 T, Ioo_mem_nhds hs.1 hs.2,
            (hc_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
          (hc_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      exact (hΦ_d.add (((hasDerivAt_const s (2 * K)).mul hI_d).congr_deriv
        (by ring))).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsIcc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
      have hfr_nn := hM.realOperator_nonneg (T - s) hfδ_nn
      have hcd_s := hcd s hsIcc
      have hgam_s_nn := l2CarreDuChamp_self_nonneg hM (P.realOperator_mem_domain hg_dom)
        (huFull_dom s hsIcc) (huFull_eq s)
      have hft_lp_int : Integrable (fun x ↦ f_t x * l2CarreDuChampLp P g g x) μ :=
        hft_gam_int.congr ((coeFn_l2CarreDuChampLp P g g).mono fun _ hx ↦ by dsimp only; rw [hx])
      have hgam_lp_nn : 0 ≤ᵐ[μ] l2CarreDuChampLp P g g := by
        filter_upwards [hgam_nn, coeFn_l2CarreDuChampLp P g g] with x hx1 hx2
        rw [Pi.zero_apply] at hx1 ⊢; rw [hx2]; exact hx1
      have hm_le := integral_mul_markovL1Op_le hS hM hs.1.le hs.2.le hfδ_nn hgam_lp_nn hft_lp_int
      have h1 : Integrable (fun x ↦ P.realOperator (T - s) f_δ x *
          l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x) μ :=
        (hm_le.1.const_mul (c s)).mono' ((Lp.aestronglyMeasurable _).mul
          (integrable_l2CarreDuChamp P _ _).aestronglyMeasurable) (by
          filter_upwards [hfr_nn, hgam_s_nn, hcd_s] with x hfx hgx hle
          rw [Real.norm_of_nonneg (mul_nonneg hfx hgx)]
          calc P.realOperator (T - s) f_δ x *
                l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x
              ≤ P.realOperator (T - s) f_δ x *
                  (c s * markovL1Op P s (l2CarreDuChampLp P g g) x) :=
                mul_le_mul_of_nonneg_left hle hfx
            _ = c s * (P.realOperator (T - s) f_δ x *
                markovL1Op P s (l2CarreDuChampLp P g g) x) := by ring)
      have hle_int : ∫ x, P.realOperator (T - s) f_δ x *
          l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ ≤ c s * K := by
        calc ∫ x, P.realOperator (T - s) f_δ x *
              l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ
            ≤ ∫ x, c s * (P.realOperator (T - s) f_δ x *
                markovL1Op P s (l2CarreDuChampLp P g g) x) ∂μ :=
              integral_mono_ae h1 (hm_le.1.const_mul (c s)) (by
                filter_upwards [hfr_nn, hcd_s] with x hfx hle
                calc P.realOperator (T - s) f_δ x *
                      l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x
                    ≤ P.realOperator (T - s) f_δ x *
                        (c s * markovL1Op P s (l2CarreDuChampLp P g g) x) :=
                      mul_le_mul_of_nonneg_left hle hfx
                  _ = c s * (P.realOperator (T - s) f_δ x *
                      markovL1Op P s (l2CarreDuChampLp P g g) x) := by ring)
          _ = c s * ∫ x, P.realOperator (T - s) f_δ x *
                markovL1Op P s (l2CarreDuChampLp P g g) x ∂μ := integral_const_mul _ _
          _ ≤ c s * ∫ x, f_t x * l2CarreDuChampLp P g g x ∂μ :=
              mul_le_mul_of_nonneg_left hm_le.2 (hc_nn s hsIcc)
          _ = c s * K := by
              congr 1; exact integral_congr_ae ((coeFn_l2CarreDuChampLp P g g).mono fun _ hx ↦ by
                dsimp only; rw [hx])
      linarith
  have hψ_0T := hψ_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  dsimp only [ψ, Φ] at hψ_0T
  rw [sub_zero, sub_self, P.realOperator_zero, ContinuousLinearMap.id_apply, hu0,
    intervalIntegral.integral_same, mul_zero, add_zero] at hψ_0T
  linarith

/-- **Local and uniform Bakry–Émery Poincaré inequalities under $CD(0, \infty)$**. -/
theorem variance_sub_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {δ t : ℝ} (hδ : 0 < δ) (hδt : δ < t)
    {f_δ : Lp ℝ 2 μ} (hfδ_dom : f_δ ∈ P.domain) (hfδ_nn : 0 ≤ᵐ[μ] f_δ)
    (hfδ_int : ∫ x, f_δ x ∂μ = 1) (hfδ_sq : MemLp (fun x ↦ f_δ x ^ 2) 2 μ)
    {g g_sq : Lp ℝ 2 μ} (hg_dom : g ∈ P.domain) (hg_sq_dom : g_sq ∈ P.domain)
    (hg_sq : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (hpr_sq : ∀ r ∈ Set.Icc 0 (t - δ),
      ∃ u ∈ P.domain, (u : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2)
    (hcd : ∀ r ∈ Set.Icc 0 (t - δ),
      l2CarreDuChamp P (P.realOperator r g) (P.realOperator r g) ≤ᵐ[μ]
        markovL1Op P r (l2CarreDuChampLp P g g)) :
    Var[g; μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator (t - δ) f_δ x))] -
          Var[P.realOperator (t - δ) g; μ.withDensity (fun x ↦ ENNReal.ofReal (f_δ x))] ≤
        2 * (t - δ) * ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ∧
      2 * (t - δ) * ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ≤
        2 * t * ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ := by
  have h1 := variance_le_integral_weight_of_cd hS hM hδt hfδ_dom hfδ_nn hfδ_int hfδ_sq
    hg_dom hg_sq_dom hg_sq hpr_sq (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one)
    (fun r hr ↦ by simpa only [one_mul] using hcd r hr)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  refine ⟨by linarith, ?_⟩
  have hK_nn : 0 ≤ ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hM.realOperator_nonneg (t - δ) hfδ_nn,
        l2CarreDuChamp_self_nonneg hM hg_dom hg_sq_dom hg_sq] with x hx1 hx2
      exact mul_nonneg hx1 hx2)
  exact mul_le_mul_of_nonneg_right (by linarith) hK_nn

/-- **Local and uniform Bakry–Émery Poincaré inequalities under $CD(\kappa, \infty)$**
($\kappa > 0$). -/
theorem variance_sub_variance_le_inv_mul_integral_l2CarreDuChamp_of_cdPos [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {δ t κ : ℝ} (hδ : 0 < δ) (hδt : δ < t) (hκ : 0 < κ)
    {f_δ : Lp ℝ 2 μ} (hfδ_dom : f_δ ∈ P.domain) (hfδ_nn : 0 ≤ᵐ[μ] f_δ)
    (hfδ_int : ∫ x, f_δ x ∂μ = 1) (hfδ_sq : MemLp (fun x ↦ f_δ x ^ 2) 2 μ)
    {g g_sq : Lp ℝ 2 μ} (hg_dom : g ∈ P.domain) (hg_sq_dom : g_sq ∈ P.domain)
    (hg_sq : (g_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (hpr_sq : ∀ r ∈ Set.Icc 0 (t - δ),
      ∃ u ∈ P.domain, (u : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r g x ^ 2)
    (hcd : ∀ r ∈ Set.Icc 0 (t - δ),
      l2CarreDuChamp P (P.realOperator r g) (P.realOperator r g) ≤ᵐ[μ]
        fun x ↦ Real.exp (-2 * κ * r) * markovL1Op P r (l2CarreDuChampLp P g g) x) :
    Var[g; μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator (t - δ) f_δ x))] -
          Var[P.realOperator (t - δ) g; μ.withDensity (fun x ↦ ENNReal.ofReal (f_δ x))] ≤
        ((1 - Real.exp (-2 * κ * (t - δ))) / κ) *
          ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ∧
      ((1 - Real.exp (-2 * κ * (t - δ))) / κ) *
          ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ≤
        ((1 - Real.exp (-2 * κ * t)) / κ) *
          ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ∧
      ((1 - Real.exp (-2 * κ * t)) / κ) *
          ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ ≤
        (1 / κ) * ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ := by
  have h1 := variance_le_integral_weight_of_cd hS hM hδt hfδ_dom hfδ_nn hfδ_int hfδ_sq
    hg_dom hg_sq_dom hg_sq hpr_sq (fun r ↦ Real.exp (-2 * κ * r))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le) hcd
  have hint_exp : 2 * ∫ u in (0 : ℝ)..(t - δ), Real.exp (-2 * κ * u) =
      (1 - Real.exp (-2 * κ * (t - δ))) / κ := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (t - δ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-2 * κ * x) / (2 * κ)) (Real.exp (-2 * κ * u)) u := by
      intro u _
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * κ * x))
          (Real.exp (-2 * κ * u) * (-2 * κ)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -2 * κ * x) (-2 * κ) u :=
          ((hasDerivAt_const u (-2 * κ)).mul (hasDerivAt_id' u)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_exp (-2 * κ * u)).comp u hlin).congr_deriv (by ring)
      exact (he.neg.div_const (2 * κ)).congr_deriv (by field_simp [hκ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; field_simp [hκ.ne']; ring
  rw [hint_exp] at h1
  have hK_nn : 0 ≤ ∫ x, P.realOperator (t - δ) f_δ x * l2CarreDuChamp P g g x ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hM.realOperator_nonneg (t - δ) hfδ_nn,
        l2CarreDuChamp_self_nonneg hM hg_dom hg_sq_dom hg_sq] with x hx1 hx2
      exact mul_nonneg hx1 hx2)
  have hexp_le : Real.exp (-2 * κ * t) ≤ Real.exp (-2 * κ * (t - δ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨h1, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hκ.le) hK_nn,
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * κ * t)]) hκ.le) hK_nn⟩

end BakryEmeryPoincare

end ProbabilityTheory
