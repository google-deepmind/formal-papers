/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.MeasureTheory.OptimalTransport.LipschitzDuality

/-!
# Moment-Free Kernel-Mixture Convexity, Extended Lipschitz Duality, and Half-Line Jensen Bounds

This module develops three unconditional structural tools for Monge–Kantorovich optimal transport
and stochastic stability on Polish Borel spaces, together with concrete non-vacuity and sharpness
witnesses on `ℝ`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Moment-free Polish Borel kernel-mixture convexity**: using Polish lower-semicontinuous strong
   Kantorovich duality over bounded Lipschitz (hence bounded continuous) potential pairs, we prove
   `TauCeti.transportCost c (κ ∘ₘ μ) (η ∘ₘ ν) ≤ ∫⁻ z, TauCeti.transportCost c (κ z.1) (η z.2) ∂π`
   for arbitrary measurable source spaces `X, Y`, probability measures `μ, ν` with coupling `π`,
   Markov kernels `κ, η` into Polish Borel pseudometric spaces `X', Y'`, and lower-semicontinuous
   cost `c : X' × Y' → ℝ≥0∞`, with **no moment assumptions** on `μ`, `ν`, `κ`, or `η`. Specializing
   to `edist ^ p` and `edist` yields moment-free `W_p^p` and `W_1` kernel-mixture bounds, one-sided
   mixture corollaries, and moment-free `W_1`-Lipschitz Markov kernel contraction.
2. **Extended Lipschitz constant `lipENorm` and unconditional Kantorovich–Rubinstein weak duality**:
   defining `MeasureTheory.lipENorm f : ℝ≥0∞` as the infimum of all finite Lipschitz constants of
   `f`, we establish attainment of the infimum on pseudometric domains (`lipENorm_le_coe`,
   `lipschitzWith_toNNReal_of_lipENorm_ne_top`), sublinear seminorm laws, scaled
   Kantorovich–Rubinstein weak duality, and the unconditional Polish Borel inequality
   `ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ lipENorm f * TauCeti.wassersteinEDist 1 μ ν` for
   **every** pair of Borel probability measures `μ, ν` and **every** `(μ, ν)`-integrable observable
   `f : X → ℝ`.
3. **Unconditional concave non-decreasing Jensen inequality on `Set.Ici (0 : ℝ)`**: for any concave,
   monotone, nonnegative modulus `F : ℝ → ℝ` on `[0, ∞)`, we prove the affine growth bound
   `F x ≤ F 1 + F 1 * x`, automatic integrability of `ω ↦ F (g ω)` for nonnegative integrable `g` on
   finite measure spaces, and Jensen's inequality `∫ ω, F (g ω) ∂μ ≤ F (∫ ω, g ω ∂μ)` on probability
   spaces **without any continuity assumption at `0`**.
4. **Positive and sharpness witnesses on `ℝ`**: a Pareto-type shift Markov kernel with infinite
   first moment everywhere (`¬ TauCeti.HasFiniteMoment 1 (κ x)`) for which moment-free mixture
   convexity yields an explicit finite `W_1` bound; a discontinuous-at-`0` concave non-decreasing
   step function exhibiting a strict Jensen gap on `Ber(1/2)`; a strict mixture-convexity gap
   `0 < 1` under anti-diagonal Bernoulli coupling; and a finite-measure counterexample at `K = 0`
   showing that equal total mass is indispensable in scaled Kantorovich–Rubinstein weak duality.

## Main definitions

- `MeasureTheory.lipENorm`: extended Lipschitz constant of a map between extended pseudometric
  spaces in `ℝ≥0∞`.
- `MeasureTheory.heavyTailShiftWeight`, `MeasureTheory.heavyTailShiftKernel`: Pareto-type shift
  Markov kernel on `ℝ` with infinite first moment everywhere.
- `MeasureTheory.posIndicatorStep`: discontinuous-at-`0` concave non-decreasing step function
  on `ℝ`.

## Main results

- `MeasureTheory.transportCost_comp_le_lintegral`,
  `MeasureTheory.transportCost_comp_left_le_lintegral`,
  `MeasureTheory.transportCost_comp_right_le_lintegral`:
  moment-free two-sided and one-sided kernel-mixture convexity of `TauCeti.transportCost` for
  lower-semicontinuous costs on Polish Borel pseudometric spaces.
- `MeasureTheory.wassersteinEDist_rpow_comp_le_lintegral`,
  `MeasureTheory.wassersteinEDist_one_comp_le_lintegral`,
  `MeasureTheory.wassersteinEDist_one_comp_left_le_lintegral`,
  `MeasureTheory.wassersteinEDist_one_comp_right_le_lintegral`,
  `MeasureTheory.wassersteinEDist_one_comp_le_mul`:
  moment-free `W_p^p` and `W_1` kernel-mixture convexity and `W_1`-Lipschitz kernel contraction.
- `MeasureTheory.lipENorm_def`, `MeasureTheory.lipENorm_const`,
  `MeasureTheory.lipENorm_le_coe`, `MeasureTheory.lipschitzWith_toNNReal_of_lipENorm_ne_top`,
  `MeasureTheory.lipENorm_eq_top_iff`, `MeasureTheory.lipENorm_ne_top_iff`,
  `MeasureTheory.lipENorm_id_le_one`, `MeasureTheory.lipENorm_neg`,
  `MeasureTheory.lipENorm_fun_neg`, `MeasureTheory.lipENorm_add_le`,
  `MeasureTheory.lipENorm_const_smul`, `MeasureTheory.lipENorm_const_mul`,
  `MeasureTheory.lipENorm_const_mul_le`:
  metric, attainment, and seminorm calculus for `MeasureTheory.lipENorm`.
- `MeasureTheory.ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one`,
  `MeasureTheory.abs_integral_sub_integral_le_mul_of_wassersteinEDist_one_le`,
  `MeasureTheory.ofReal_abs_integral_sub_integral_le_lipENorm_mul_wassersteinEDist_one`:
  scaled and unconditional Kantorovich–Rubinstein weak duality.
- `MeasureTheory.le_add_mul_of_concaveOn_Ici`,
  `MeasureTheory.integrable_comp_of_concaveOn_Ici`,
  `MeasureTheory.integral_comp_le_of_concaveOn_Ici`:
  affine envelope, integrability preservation, and boundary-continuity-free Jensen inequality for
  concave non-decreasing nonnegative functions on `Set.Ici (0 : ℝ)`.
- `PaperLib.MeasureTheory.heavyTailShiftKernel_apply`,
  `MeasureTheory.instIsMarkovKernelHeavyTailShiftKernel`,
  `MeasureTheory.not_hasFiniteMoment_one_heavyTailShiftKernel`,
  `MeasureTheory.wassersteinEDist_one_heavyTailShiftKernel_le`,
  `MeasureTheory.exists_heavyTailShiftKernel_mixture_w1_witness`,
  `MeasureTheory.exists_discontinuous_concaveOn_Ici_strict_jensen_witness`,
  `MeasureTheory.exists_wassersteinEDist_one_comp_strict_lt_lintegral`,
  `MeasureTheory.exists_unequal_mass_zero_lipschitzWith_kr_counterexample`:
  concrete non-vacuity and sharpness witnesses on `ℝ`.

## References

- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9` (Theorem 4.8).
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970,
  `doi:10.1515/9781400873173`.
* Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang, *Sub-optimality bounds for certainty
  equivalent policies in partially observed systems*, arXiv:2602.02814 (2026) (source licensed
  under CC BY 4.0).

## Tags

optimal transport, Wasserstein distance, Markov kernel, Kantorovich duality, Lipschitz seminorm,
Jensen inequality
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Moment-free Polish Borel kernel-mixture convexity -/

section KernelMixtureConvexity

private lemma comp_dirac_unit_const {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) :
    Kernel.const Unit ρ ∘ₘ Measure.dirac () = ρ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac, Kernel.const_apply]

private lemma isCoupling_map_prodPUnit_symm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.IsCoupling
      (μ.map (MeasurableEquiv.prodPUnit : X × Unit ≃ᵐ X).symm) μ (Measure.dirac ()) := by
  let e : X ≃ᵐ X × Unit := (MeasurableEquiv.prodPUnit : X × Unit ≃ᵐ X).symm
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    ext s hs
    have hconst_fn : (Prod.snd ∘ ⇑e) = fun _ : X ↦ () := rfl
    rw [hconst_fn, Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
    by_cases h : () ∈ s <;> simp [h]

private lemma isCoupling_map_punitProd_symm {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    TauCeti.IsCoupling
      (ν.map (MeasurableEquiv.punitProd : Unit × Y ≃ᵐ Y).symm) (Measure.dirac ()) ν := by
  let e : Y ≃ᵐ Unit × Y := (MeasurableEquiv.punitProd : Unit × Y ≃ᵐ Y).symm
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    ext s hs
    have hconst_fn : (Prod.fst ∘ ⇑e) = fun _ : Y ↦ () := rfl
    rw [hconst_fn, Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
    by_cases h : () ∈ s <;> simp [h]
  · rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    exact Measure.map_id

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoMetricSpace X'] [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X']
  [PseudoMetricSpace Y'] [PolishSpace Y'] [MeasurableSpace Y'] [BorelSpace Y']

/-- **Moment-free kernel-mixture convexity of optimal transport cost on Polish Borel spaces.**
For Markov kernels `κ : Kernel X X'` and `η : Kernel Y Y'` into Polish Borel pseudometric spaces,
probability measures `μ` on `X` and `ν` on `Y` coupled by `π`, and any lower-semicontinuous cost
`c : X' × Y' → ℝ≥0∞`, the optimal transport cost between the mixtures `κ ∘ₘ μ` and `η ∘ₘ ν` is at
most the lower Lebesgue integral of `(x, y) ↦ transportCost c (κ x) (η y)` against `π`. No moment
assumptions on `μ`, `ν`, `κ`, or `η` and no measurability assumption on the integrand are needed. -/
theorem transportCost_comp_le_lintegral
    (κ : Kernel X X') [IsMarkovKernel κ] (η : Kernel Y Y') [IsMarkovKernel η]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν)
    {c : X' × Y' → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost c (κ ∘ₘ μ) (η ∘ₘ ν) ≤
      ∫⁻ z, TauCeti.transportCost c (κ z.1) (η z.2) ∂π := by
  -- Step 1: Reduce to bounded Lipschitz dual-feasible pairs via Polish strong duality.
  refine (isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous
    (μ := κ ∘ₘ μ) (ν := η ∘ₘ ν) hc).2 ?_
  rintro _ ⟨φ, ψ, -, -, hfeas, rfl⟩
  -- Step 2: Lift marginal integrals to `π` and apply pointwise Kantorovich weak duality.
  let Φ : X → ℝ := fun x ↦ ∫ x', φ x' ∂κ x
  let Ψ : Y → ℝ := fun y ↦ ∫ y', ψ y' ∂η y
  have hΦ_eq : ∫ x', φ x' ∂(κ ∘ₘ μ) = ∫ x, Φ x ∂μ := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (φ.integrable _), Kernel.const_apply]
  have hΨ_eq : ∫ y', ψ y' ∂(η ∘ₘ ν) = ∫ y, Ψ y ∂ν := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (ψ.integrable _), Kernel.const_apply]
  have hΦ_int : Integrable Φ μ := by
    simpa only [Φ, Kernel.const_apply] using
      (φ.integrable ((κ ∘ₖ Kernel.const Unit μ) ())).integral_comp
  have hΨ_int : Integrable Ψ ν := by
    simpa only [Ψ, Kernel.const_apply] using
      (ψ.integrable ((η ∘ₖ Kernel.const Unit ν) ())).integral_comp
  have hdual : TauCeti.kantorovichDualValue (κ ∘ₘ μ) (η ∘ₘ ν) φ ψ =
      ∫ z, TauCeti.kantorovichDualValue (κ z.1) (η z.2) φ ψ ∂π := by
    rw [TauCeti.kantorovichDualValue_def, hΦ_eq, hΨ_eq, ← TauCeti.kantorovichDualValue_def,
      TauCeti.kantorovichDualValue_eq_integral hπ hΦ_int hΨ_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [TauCeti.kantorovichDualValue_def]
  rw [hdual]
  refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    (μ := π) (f := fun z : X × Y ↦ TauCeti.kantorovichDualValue (κ z.1) (η z.2) φ ψ)).trans ?_
  exact lintegral_mono fun z ↦
    hfeas.ofReal_kantorovichDualValue_le_transportCost (φ.integrable (κ z.1)) (ψ.integrable (η z.2))

/-- One-sided left kernel-mixture convexity for lower-semicontinuous optimal transport costs on
Polish Borel pseudometric spaces, without moment hypotheses. -/
theorem transportCost_comp_left_le_lintegral
    (κ : Kernel X X') [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Measure Y') [IsProbabilityMeasure ρ] {c : X' × Y' → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost c (κ ∘ₘ μ) ρ ≤ ∫⁻ x, TauCeti.transportCost c (κ x) ρ ∂μ := by
  let e : X ≃ᵐ X × Unit := (MeasurableEquiv.prodPUnit : X × Unit ≃ᵐ X).symm
  have hle : TauCeti.transportCost c (κ ∘ₘ μ) ρ ≤
      ∫⁻ x, TauCeti.transportCost c (κ x) (Kernel.const Unit ρ ()) ∂μ := by
    have h := transportCost_comp_le_lintegral
      κ (Kernel.const Unit ρ) (isCoupling_map_prodPUnit_symm μ) hc
    rwa [comp_dirac_unit_const, lintegral_map_equiv _ e] at h
  simpa only [Kernel.const_apply] using hle

/-- One-sided right kernel-mixture convexity for lower-semicontinuous optimal transport costs on
Polish Borel pseudometric spaces, without moment hypotheses. -/
theorem transportCost_comp_right_le_lintegral
    (σ : Measure X') [IsProbabilityMeasure σ] (η : Kernel Y Y') [IsMarkovKernel η]
    (ν : Measure Y) [IsProbabilityMeasure ν] {c : X' × Y' → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    TauCeti.transportCost c σ (η ∘ₘ ν) ≤ ∫⁻ y, TauCeti.transportCost c σ (η y) ∂ν := by
  let e : Y ≃ᵐ Unit × Y := (MeasurableEquiv.punitProd : Unit × Y ≃ᵐ Y).symm
  have hle : TauCeti.transportCost c σ (η ∘ₘ ν) ≤
      ∫⁻ y, TauCeti.transportCost c (Kernel.const Unit σ ()) (η y) ∂ν := by
    have h := transportCost_comp_le_lintegral
      (Kernel.const Unit σ) η (isCoupling_map_punitProd_symm ν) hc
    rwa [comp_dirac_unit_const, lintegral_map_equiv _ e] at h
  simpa only [Kernel.const_apply] using hle

end KernelMixtureConvexity

section WassersteinKernelMixtureConvexity

variable {X Y X' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoMetricSpace X'] [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X']

omit [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X'] in
private theorem lowerSemicontinuous_edist_rpow_nonneg {r : ℝ} (hr : 0 ≤ r) :
    LowerSemicontinuous fun w : X' × X' ↦ edist w.1 w.2 ^ r := by
  have hcont : Continuous fun w : X' × X' ↦ ENNReal.ofReal (dist w.1 w.2 ^ r) :=
    ENNReal.continuous_ofReal.comp (continuous_dist.rpow_const fun _ ↦ Or.inr hr)
  have heq : (fun w : X' × X' ↦ edist w.1 w.2 ^ r) =
      fun w : X' × X' ↦ ENNReal.ofReal (dist w.1 w.2 ^ r) := by
    funext w
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr]
  rw [heq]
  exact hcont.lowerSemicontinuous

/-- **Moment-free `p`-Wasserstein kernel-mixture convexity (`0 < p < ∞`).**
On a Polish Borel pseudometric space `X'`, for any finite nonzero exponent `p` and any coupling `π`
of probability measures `μ` and `ν`, `W_p(κ ∘ₘ μ, η ∘ₘ ν)^p ≤ ∫⁻ z, W_p(κ z.1, η z.2)^p ∂π` holds
without any moment hypotheses. -/
theorem wassersteinEDist_rpow_comp_le_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (κ : Kernel X X') [IsMarkovKernel κ] (η : Kernel Y X') [IsMarkovKernel η]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.wassersteinEDist p (κ ∘ₘ μ) (η ∘ₘ ν) ^ p.toReal ≤
      ∫⁻ z, TauCeti.wassersteinEDist p (κ z.1) (η z.2) ^ p.toReal ∂π := by
  simp_rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp]
  exact transportCost_comp_le_lintegral κ η hπ
    (lowerSemicontinuous_edist_rpow_nonneg ENNReal.toReal_nonneg)

/-- **Moment-free `1`-Wasserstein kernel-mixture convexity.**
On a Polish Borel pseudometric space `X'`, for any coupling `π` of probability measures `μ` and `ν`,
`W_1(κ ∘ₘ μ, η ∘ₘ ν) ≤ ∫⁻ z, W_1(κ z.1, η z.2) ∂π` holds without any moment hypotheses. -/
theorem wassersteinEDist_one_comp_le_lintegral
    (κ : Kernel X X') [IsMarkovKernel κ] (η : Kernel Y X') [IsMarkovKernel η]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (η ∘ₘ ν) ≤
      ∫⁻ z, TauCeti.wassersteinEDist 1 (κ z.1) (η z.2) ∂π := by
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using
    wassersteinEDist_rpow_comp_le_lintegral one_ne_zero ENNReal.one_ne_top κ η hπ

/-- One-sided left `1`-Wasserstein kernel-mixture convexity on a Polish Borel pseudometric space,
without moment hypotheses. -/
theorem wassersteinEDist_one_comp_left_le_lintegral
    (κ : Kernel X X') [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Measure X') [IsProbabilityMeasure ρ] :
    TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) ρ ≤
      ∫⁻ x, TauCeti.wassersteinEDist 1 (κ x) ρ ∂μ := by
  simp_rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  exact transportCost_comp_left_le_lintegral κ μ ρ continuous_edist.lowerSemicontinuous

/-- One-sided right `1`-Wasserstein kernel-mixture convexity on a Polish Borel pseudometric space,
without moment hypotheses. -/
theorem wassersteinEDist_one_comp_right_le_lintegral
    (ρ : Measure X') [IsProbabilityMeasure ρ] (η : Kernel Y X') [IsMarkovKernel η]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ρ (η ∘ₘ ν) ≤
      ∫⁻ y, TauCeti.wassersteinEDist 1 ρ (η y) ∂ν := by
  simp_rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  exact transportCost_comp_right_le_lintegral ρ η ν continuous_edist.lowerSemicontinuous

/-- **Moment-free `W_1`-Lipschitz Markov kernel contraction.**
If a Markov kernel `κ : Kernel X X'` from an arbitrary measurable extended pseudometric space `X`
into a Polish Borel pseudometric space `X'` satisfies `W_1(κ x, κ y) ≤ L * edist x y` everywhere,
then `W_1(κ ∘ₘ μ, κ ∘ₘ ν) ≤ L * W_1(μ, ν)` for all probability measures `μ, ν` on `X`, without any
moment assumptions. -/
theorem wassersteinEDist_one_comp_le_mul [PseudoEMetricSpace X]
    (κ : Kernel X X') [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} (hκ : ∀ x y : X, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ L * edist x y) :
    TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ L * TauCeti.wassersteinEDist 1 μ ν := by
  -- Step 1: Handle the constant-kernel case `L = 0` using the product coupling.
  rcases eq_or_ne L 0 with rfl | hL
  · have h := wassersteinEDist_one_comp_le_lintegral κ κ (TauCeti.isCoupling_prod μ ν)
    have h0 : (∫⁻ z, TauCeti.wassersteinEDist 1 (κ z.1) (κ z.2) ∂μ.prod ν) = 0 := by
      refine nonpos_iff_eq_zero.1 ((lintegral_mono fun z : X × X ↦ hκ z.1 z.2).trans ?_)
      simp
    exact (h.trans_eq h0).trans bot_le
  -- Step 2: Prove `W_1(κ ∘ₘ μ, κ ∘ₘ ν) ≤ L * eLpNorm edist 1 π` for every coupling `π`.
  have hplan : ∀ π, TauCeti.IsCoupling π μ ν →
      TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ ν) ≤
        L * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
    intro π hπ
    by_cases hd : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) π
    · calc TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ ν)
          ≤ ∫⁻ z, TauCeti.wassersteinEDist 1 (κ z.1) (κ z.2) ∂π :=
            wassersteinEDist_one_comp_le_lintegral κ κ hπ
        _ ≤ ∫⁻ z, (L : ℝ≥0∞) * edist z.1 z.2 ∂π := lintegral_mono fun z ↦ hκ z.1 z.2
        _ = (L : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ (L : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
            gcongr
            simpa only [eNorm_eq_self] using
              lintegral_eNorm_le_eLpNorm_one (μ := π) (f := fun z : X × X ↦ edist z.1 z.2)
    · rw [eLpNorm_of_not_aestronglyMeasurable hd, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hL)]
      exact le_top
  -- Step 3: Take the infimum over couplings `π` of `(μ, ν)`.
  by_contra hlt
  have hsrc : TauCeti.wassersteinEDist 1 μ ν <
      TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ ν) / L := by
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hL))
      (Or.inl ENNReal.coe_ne_top)).2 ?_
    simpa only [mul_comm] using lt_of_not_ge hlt
  obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hsrc
  have hbad : (L : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π <
      TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ ν) := by
    simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
  exact (hplan π hπ).not_gt hbad

end WassersteinKernelMixtureConvexity

/-! ### 2. Extended Lipschitz constant `lipENorm` and scaled Kantorovich–Rubinstein weak duality -/

section LipENorm

/-- The extended Lipschitz constant of a map `f : X → Y` between extended pseudometric spaces,
valued in `ℝ≥0∞` (`∞` when `f` is not globally Lipschitz for any finite constant). -/
@[expose] def lipENorm {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)

/-- Definitional expansion of `MeasureTheory.lipENorm`. -/
theorem lipENorm_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    lipENorm f = ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞) :=
  rfl

/-- Constant maps have zero extended Lipschitz constant. -/
@[simp]
theorem lipENorm_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (c : Y) :
    lipENorm (fun _ : X ↦ c) = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ≥0) (LipschitzWith.const c)).trans_eq ENNReal.coe_zero) bot_le

/-- A map has `lipENorm f = ⊤` if and only if it is not `K`-Lipschitz for any `K : ℝ≥0`. -/
theorem lipENorm_eq_top_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} :
    lipENorm f = ⊤ ↔ ∀ K : ℝ≥0, ¬ LipschitzWith K f := by
  simp [lipENorm_def, iInf_eq_top]

/-- A map has finite `lipENorm` if and only if it is `K`-Lipschitz for some `K : ℝ≥0`. -/
theorem lipENorm_ne_top_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} :
    lipENorm f ≠ ⊤ ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  rw [ne_eq, lipENorm_eq_top_iff]
  push Not
  rfl

/-- On a pseudometric domain (where `edist x y ≠ ⊤`), `lipENorm f ≤ K` holds if and only if `f` is
`K`-Lipschitz. -/
@[simp]
theorem lipENorm_le_coe {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} :
    lipENorm f ≤ (K : ℝ≥0∞) ↔ LipschitzWith K f := by
  refine ⟨fun h x y ↦ ?_, fun hf ↦ iInf₂_le K hf⟩
  -- Step 1: Bound `edist (f x) (f y)` up to `ε * edist x y` for every `ε > 0`.
  have hstep : ∀ {ε : ℝ≥0}, 0 < ε →
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y + (ε : ℝ≥0∞) * edist x y := by
    intro ε hε
    have hlt : lipENorm f < ((K + ε : ℝ≥0) : ℝ≥0∞) :=
      h.trans_lt (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right K hε))
    rw [lipENorm_def, iInf_lt_iff] at hlt
    obtain ⟨L, hltL⟩ := hlt
    rw [iInf_lt_iff] at hltL
    obtain ⟨hLipL, hLKε⟩ := hltL
    calc edist (f x) (f y)
        ≤ (L : ℝ≥0∞) * edist x y := hLipL x y
      _ ≤ ((K + ε : ℝ≥0) : ℝ≥0∞) * edist x y := by gcongr
      _ = (K : ℝ≥0∞) * edist x y + (ε : ℝ≥0∞) * edist x y := by rw [ENNReal.coe_add, add_mul]
  -- Step 2: Eliminate the `ε * edist x y` slack using finiteness of `edist x y`.
  rcases eq_or_ne (edist x y) 0 with hd0 | hd0
  · simpa only [hd0, mul_zero, add_zero] using hstep (ε := 1) zero_lt_one
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hd_top : edist x y ≠ ⊤ := edist_ne_top x y
    let d : ℝ≥0 := (edist x y).toNNReal
    have hd_coe : (d : ℝ≥0∞) = edist x y := ENNReal.coe_toNNReal hd_top
    have hd_pos : 0 < d := pos_iff_ne_zero.2 <|
      ENNReal.coe_ne_zero.1 (hd_coe.trans_ne hd0)
    have hmul : ((δ / d : ℝ≥0) : ℝ≥0∞) * edist x y = (δ : ℝ≥0∞) := by
      rw [← hd_coe, ← ENNReal.coe_mul, div_mul_cancel₀ _ hd_pos.ne']
    exact (hstep (div_pos hδ hd_pos)).trans_eq (by rw [hmul])

/-- On a pseudometric domain, every function with `lipENorm f ≠ ⊤` attains its optimal Lipschitz
constant `(lipENorm f).toNNReal`. -/
theorem lipschitzWith_toNNReal_of_lipENorm_ne_top {X Y : Type*}
    [PseudoMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} (hf : lipENorm f ≠ ⊤) :
    LipschitzWith (lipENorm f).toNNReal f := by
  rw [← lipENorm_le_coe, ENNReal.coe_toNNReal hf]

/-- The identity map on any extended pseudometric space has `lipENorm` at most `1`. -/
theorem lipENorm_id_le_one {X : Type*} [PseudoEMetricSpace X] :
    lipENorm (id : X → X) ≤ 1 :=
  (iInf₂_le (1 : ℝ≥0) LipschitzWith.id).trans_eq ENNReal.coe_one

/-- Negating a map into a seminormed additive commutative group preserves `lipENorm`. -/
@[simp]
theorem lipENorm_neg {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]
    (f : X → E) :
    lipENorm (-f) = lipENorm f := by
  have hiff : ∀ K : ℝ≥0, LipschitzWith K (-f) ↔ LipschitzWith K f := fun K ↦ by
    simp only [LipschitzWith, Pi.neg_apply, edist_neg_neg]
  simp_rw [lipENorm_def, hiff]

/-- Pointwise negation preserves `lipENorm`. -/
@[simp]
theorem lipENorm_fun_neg {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]
    (f : X → E) :
    lipENorm (fun x ↦ -f x) = lipENorm f :=
  lipENorm_neg f

/-- Triangle inequality (subadditivity) for `lipENorm` into a seminormed additive commutative
group. -/
theorem lipENorm_add_le {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]
    (f g : X → E) :
    lipENorm (f + g) ≤ lipENorm f + lipENorm g := by
  rcases eq_or_ne (lipENorm f) ⊤ with hf | _
  · simp [hf]
  rcases eq_or_ne (lipENorm g) ⊤ with hg | _
  · simp [hg]
  rw [lipENorm_def f, ENNReal.iInf_add]
  refine le_iInf fun Kf ↦ ?_
  by_cases hKf : LipschitzWith Kf f
  · rw [iInf_pos hKf, lipENorm_def g, ENNReal.add_iInf]
    refine le_iInf fun Kg ↦ ?_
    by_cases hKg : LipschitzWith Kg g
    · rw [iInf_pos hKg, ← ENNReal.coe_add]
      refine iInf₂_le (Kf + Kg) fun x y ↦ ?_
      calc edist ((f + g) x) ((f + g) y)
          ≤ edist (f x) (f y) + edist (g x) (g y) := edist_add_add_le (f x) (g x) (f y) (g y)
        _ ≤ Kf * edist x y + Kg * edist x y := add_le_add (hKf x y) (hKg x y)
        _ = ((Kf + Kg : ℝ≥0) : ℝ≥0∞) * edist x y := by rw [ENNReal.coe_add, add_mul]
    · simp [hKg]
  · simp [hKf]

private theorem lipschitzWith_const_smul {X E : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f : X → E}
    (hf : LipschitzWith K f) (c : ℝ) :
    LipschitzWith (‖c‖₊ * K) (c • f) := fun x y ↦ by
  calc edist ((c • f) x) ((c • f) y)
      = ‖c • (f x - f y)‖ₑ := by rw [Pi.smul_apply, Pi.smul_apply, eDist_eq_eNorm_sub, smul_sub]
    _ = ‖c‖ₑ * edist (f x) (f y) := by rw [eNorm_smul, eDist_eq_eNorm_sub]
    _ ≤ ‖c‖ₑ * (K * edist x y) := mul_right_mono (hf x y)
    _ = ((‖c‖₊ * K : ℝ≥0) : ℝ≥0∞) * edist x y := by rw [eNorm_eq_nnNorm, ENNReal.coe_mul, mul_assoc]

/-- Positive homogeneity of `lipENorm` under real scalar multiplication. -/
@[simp]
theorem lipENorm_const_smul {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (f : X → E) :
    lipENorm (c • f) = ‖c‖ₑ * lipENorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · change lipENorm (fun _ : X ↦ (0 : ℝ) • f _) = _
    simp
  -- Step 1: Prove submultiplicativity `lipENorm (a • h) ≤ ‖a‖ₑ * lipENorm h` for `a ≠ 0`.
  have hle : ∀ (a : ℝ) (h : X → E), a ≠ 0 → lipENorm (a • h) ≤ ‖a‖ₑ * lipENorm h := by
    intro a h ha
    rcases eq_or_ne (lipENorm h) ⊤ with htop | _
    · rw [htop, ENNReal.mul_top (eNorm_ne_zero.2 ha)]
      exact le_top
    rw [lipENorm_def h, ENNReal.mul_iInf_of_ne (eNorm_ne_zero.2 ha) eNorm_ne_top]
    refine le_iInf fun K ↦ ?_
    by_cases hK : LipschitzWith K h
    · rw [iInf_pos hK, eNorm_eq_nnNorm, ← ENNReal.coe_mul]
      exact iInf₂_le (‖a‖₊ * K) (lipschitzWith_const_smul hK a)
    · rw [iInf_neg hK, ENNReal.mul_top (eNorm_ne_zero.2 ha)]
      exact le_top
  -- Step 2: Apply `hle` to `c` and its inverse `c⁻¹` to obtain equality.
  refine le_antisymm (hle c f hc) ?_
  have hinv := hle c⁻¹ (c • f) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc] at hinv
  calc ‖c‖ₑ * lipENorm f
      ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * lipENorm (c • f)) := mul_right_mono hinv
    _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * lipENorm (c • f) := (mul_assoc _ _ _).symm
    _ = lipENorm (c • f) := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- Exact homogeneity of `lipENorm` under scalar multiplication on real-valued functions. -/
theorem lipENorm_const_mul {X : Type*} [PseudoEMetricSpace X] (c : ℝ) (f : X → ℝ) :
    lipENorm (fun x ↦ c * f x) = ENNReal.ofReal |c| * lipENorm f := by
  rw [← Real.eNorm_eq_ofReal_abs]
  exact lipENorm_const_smul c f

/-- Submultiplicative constant-multiple bound for `lipENorm` on real-valued functions. -/
theorem lipENorm_const_mul_le {X : Type*} [PseudoEMetricSpace X] (c : ℝ) (f : X → ℝ) :
    lipENorm (fun x ↦ c * f x) ≤ ENNReal.ofReal |c| * lipENorm f :=
  (lipENorm_const_mul c f).le

end LipENorm

section ScaledKantorovichRubinstein

/-- **Scaled Kantorovich–Rubinstein weak duality.**
For probability measures `μ` and `ν` on any measurable extended pseudometric space `X` and any
`(μ, ν)`-integrable `K`-Lipschitz function `f : X → ℝ`, the absolute difference of expectations is
at most `K * W_1(μ, ν)` in `ℝ≥0∞`. -/
theorem ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one
    {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  -- Step 1: When `K = 0`, `f` is constant so both expectations match.
  rcases eq_or_ne K 0 with rfl | hK
  · obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ (LipschitzWith.zero_iff f).1 hf x x₀
    rw [hconst]
    simp
  -- Step 2: For `K > 0`, apply `1`-Lipschitz KR weak duality to `± K⁻¹ * f`.
  · have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := by
      have h1 : LipschitzWith (‖(K : ℝ)⁻¹‖₊ * K) ((K : ℝ)⁻¹ • f) :=
        lipschitzWith_const_smul hf (K : ℝ)⁻¹
      have hnorm : ‖(K : ℝ)⁻¹‖₊ * K = 1 := by
        ext
        simp [NNReal.coe_mul, inv_mul_cancel₀ hK_pos.ne']
      rwa [hnorm] at h1
    have hg_neg : LipschitzWith 1 (fun x ↦ -g x) := fun x y ↦ by
      simpa only [edist_neg_neg] using hg x y
    have hgμ : Integrable g μ := hμ.const_mul (K : ℝ)⁻¹
    have hgν : Integrable g ν := hν.const_mul (K : ℝ)⁻¹
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hgμ hgν
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_neg hgμ.neg hgν.neg
    simp only [integral_neg] at hneg
    have habs_g : ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤
        TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total 0 (∫ x, g x ∂μ - ∫ x, g x ∂ν) with hsign | hsign
      · rwa [abs_of_nonneg hsign]
      · rw [abs_of_nonpos hsign]
        convert hneg using 2
        ring
    have hf_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν = (K : ℝ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
      simp only [g, integral_const_mul]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    rw [hf_eq, abs_mul, abs_of_pos hK_pos, ENNReal.ofReal_mul hK_pos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_right_mono habs_g

/-- **Real-valued scaled Kantorovich–Rubinstein weak duality.**
When `W_1(μ, ν) ≤ ENNReal.ofReal δ` with `0 ≤ δ`, every `(μ, ν)`-integrable `K`-Lipschitz function
`f : X → ℝ` satisfies `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ K * δ`. -/
theorem abs_integral_sub_integral_le_mul_of_wassersteinEDist_one_le
    {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    {δ : ℝ} (hδ : 0 ≤ δ) (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal δ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (K : ℝ) * δ := by
  have h := (ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one hf hμ hν).trans
    (mul_right_mono hW)
  dsimp only at h
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg hδ)).1 h

/-- **Unconditional `lipENorm` Kantorovich–Rubinstein weak duality on Polish Borel spaces.**
On a Polish Borel pseudometric space `X`, for **any** Borel probability measures `μ, ν` and **any**
`(μ, ν)`-integrable function `f : X → ℝ` (whether or not `f` is Lipschitz or `μ, ν` have finite
first moments), `ENNReal.ofReal |∫ f ∂μ - ∫ f ∂ν| ≤ lipENorm f * W_1(μ, ν)` holds in `ℝ≥0∞`. -/
theorem ofReal_abs_integral_sub_integral_le_lipENorm_mul_wassersteinEDist_one
    {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      lipENorm f * TauCeti.wassersteinEDist 1 μ ν := by
  rcases eq_or_ne (TauCeti.wassersteinEDist 1 μ ν) 0 with hW0 | hW0
  · have hμν : μ = ν :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top μ ν).1 hW0
    subst hμν
    simp
  · rcases eq_or_ne (lipENorm f) ⊤ with htop | htop
    · rw [htop, ENNReal.top_mul hW0]
      exact le_top
    · have hf : LipschitzWith (lipENorm f).toNNReal f :=
        lipschitzWith_toNNReal_of_lipENorm_ne_top htop
      simpa only [ENNReal.coe_toNNReal htop] using
        ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one hf hμ hν

end ScaledKantorovichRubinstein

/-! ### 3. Unconditional concave non-decreasing Jensen inequality on `Set.Ici (0 : ℝ)` -/

section ConcaveIciJensen

/-- Every concave, monotone, nonnegative function `F : ℝ → ℝ` on `[0, ∞)` satisfies the global
affine growth bound `F x ≤ F 1 + F 1 * x` for all `x ≥ 0`. -/
theorem le_add_mul_of_concaveOn_Ici {F : ℝ → ℝ}
    (hF_conc : ConcaveOn ℝ (Set.Ici 0) F) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_nonneg : ∀ x ≥ 0, 0 ≤ F x) {x : ℝ} (hx : 0 ≤ x) :
    F x ≤ F 1 + F 1 * x := by
  have hF0 : 0 ≤ F 0 := hF_nonneg 0 le_rfl
  have hF1 : 0 ≤ F 1 := hF_nonneg 1 zero_le_one
  rcases le_or_gt x 1 with hx1 | hx1
  · have hle : F x ≤ F 1 := hF_mono hx (Set.mem_Ici.2 zero_le_one) hx1
    nlinarith
  · have hslope := hF_conc.slope_anti_adjacent (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx)
      zero_lt_one hx1
    have hx_sub : 0 < x - 1 := sub_pos.2 hx1
    have hmul : F x - F 1 ≤ (F 1 - F 0) * (x - 1) := by
      rw [sub_zero, div_one] at hslope
      exact (div_le_iff₀ hx_sub).1 hslope
    nlinarith

/-- Composition with a concave, monotone, nonnegative function `F` on `[0, ∞)` preserves
integrability of nonnegative integrable random variables on any finite measure space, without
assuming continuity of `F` at `0`. -/
theorem integrable_comp_of_concaveOn_Ici {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℝ → ℝ}
    (hF_conc : ConcaveOn ℝ (Set.Ici 0) F) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_nonneg : ∀ x ≥ 0, 0 ≤ F x) {g : Ω → ℝ}
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ) :
    Integrable (fun ω ↦ F (g ω)) μ := by
  let F_ext : ℝ → ℝ := fun t ↦ F (max t 0)
  have hF_ext_mono : Monotone F_ext := fun t₁ t₂ ht ↦
    hF_mono (Set.mem_Ici.2 (le_max_right t₁ 0)) (Set.mem_Ici.2 (le_max_right t₂ 0))
      (max_le_max_right 0 ht)
  have hmeas : AEStronglyMeasurable (fun ω ↦ F (g ω)) μ := by
    have heq : (fun ω ↦ F (g ω)) = fun ω ↦ F_ext (g ω) := by
      funext ω
      simp [F_ext, max_eq_left (hg_nonneg ω)]
    rw [heq]
    exact (hF_ext_mono.measurable.comp_aemeasurable hg_int.aemeasurable).aestronglyMeasurable
  have hmaj : Integrable (fun ω ↦ F 1 + F 1 * g ω) μ :=
    (integrable_const (F 1)).add (hg_int.const_mul (F 1))
  refine hmaj.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hF_nonneg (g ω) (hg_nonneg ω))]
  exact le_add_mul_of_concaveOn_Ici hF_conc hF_mono hF_nonneg (hg_nonneg ω)

/-- **Unconditional concave non-decreasing Jensen inequality on `[0, ∞)` (no continuity at `0`).**
For any probability measure `μ`, any concave, monotone, nonnegative function `F : ℝ → ℝ` on
`Set.Ici 0`, and any nonnegative `μ`-integrable function `g : Ω → ℝ`,
`∫ ω, F (g ω) ∂μ ≤ F (∫ ω, g ω ∂μ)`. -/
theorem integral_comp_le_of_concaveOn_Ici {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℝ → ℝ}
    (hF_conc : ConcaveOn ℝ (Set.Ici 0) F) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_nonneg : ∀ x ≥ 0, 0 ≤ F x) {g : Ω → ℝ}
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ) :
    ∫ ω, F (g ω) ∂μ ≤ F (∫ ω, g ω ∂μ) := by
  set m : ℝ := ∫ ω, g ω ∂μ
  have hm_nonneg : 0 ≤ m := integral_nonneg hg_nonneg
  -- Step 1: When `m = 0`, `g = 0` a.e., so both sides equal `F 0`.
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hg0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).1 hm0.symm
    have hFg0 : (fun ω ↦ F (g ω)) =ᵐ[μ] fun _ ↦ F 0 :=
      hg0.mono fun ω hω ↦ congrArg F hω
    rw [integral_congr_ae hFg0, integral_const, probReal_univ, one_smul, ← hm0]
  -- Step 2: For `m > 0`, construct a global affine supporting majorant on `[0, ∞)`.
  · let S : Set ℝ := (fun v : ℝ ↦ (F v - F m) / (v - m)) '' Set.Ioi m
    have hS_ne : S.Nonempty := ⟨(F (m + 1) - F m) / (m + 1 - m), m + 1, lt_add_one m, rfl⟩
    have hS_le : ∀ {u : ℝ}, 0 ≤ u → u < m → ∀ s ∈ S, s ≤ (F m - F u) / (m - u) := by
      rintro u hu hum _ ⟨v, hv : m < v, rfl⟩
      exact hF_conc.slope_anti_adjacent (Set.mem_Ici.2 hu)
        (Set.mem_Ici.2 (hm_pos.trans hv).le) hum hv
    have hS_bdd : BddAbove S := ⟨(F m - F 0) / (m - 0), fun s hs ↦ hS_le le_rfl hm_pos s hs⟩
    let c : ℝ := sSup S
    have hsupp : ∀ x : ℝ, 0 ≤ x → F x ≤ F m + c * (x - m) := by
      intro x hx
      rcases lt_trichotomy x m with hxm | rfl | hmx
      · have hc_le : c ≤ (F m - F x) / (m - x) := csSup_le hS_ne (hS_le hx hxm)
        have hsub_pos : 0 < m - x := sub_pos.2 hxm
        have hmul : c * (m - x) ≤ F m - F x := (le_div_iff₀ hsub_pos).1 hc_le
        linarith
      · simp
      · have hmem : (F x - F m) / (x - m) ∈ S := ⟨x, hmx, rfl⟩
        have hle_c : (F x - F m) / (x - m) ≤ c := le_csSup hS_bdd hmem
        have hsub_pos : 0 < x - m := sub_pos.2 hmx
        have hmul : F x - F m ≤ c * (x - m) := (div_le_iff₀ hsub_pos).1 hle_c
        linarith
    -- Step 3: Integrate the affine supporting majorant over `Ω`.
    have hFg_int : Integrable (fun ω ↦ F (g ω)) μ :=
      integrable_comp_of_concaveOn_Ici hF_conc hF_mono hF_nonneg hg_nonneg hg_int
    have haff_int : Integrable (fun ω ↦ F m + c * (g ω - m)) μ :=
      (integrable_const (F m)).add ((hg_int.sub (integrable_const m)).const_mul c)
    calc ∫ ω, F (g ω) ∂μ
        ≤ ∫ ω, (F m + c * (g ω - m)) ∂μ :=
          integral_mono hFg_int haff_int fun ω ↦ hsupp (g ω) (hg_nonneg ω)
      _ = (∫ _ : Ω, F m ∂μ) + ∫ ω, c * (g ω - m) ∂μ :=
          integral_add (integrable_const _) ((hg_int.sub (integrable_const m)).const_mul c)
      _ = F m := by
          rw [integral_const_mul, integral_sub hg_int (integrable_const m), integral_const,
            integral_const, probReal_univ, one_smul, one_smul]
          simp [m]

end ConcaveIciJensen

/-! ### 4. Concrete positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Telescoping Pareto-type probability weights `p_n = 1 / ((n + 1) * (n + 2))` in `ℝ≥0∞`. -/
@[expose] def heavyTailShiftWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))

private theorem hasSum_heavyTailShiftWeight_real :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  have htel : (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    funext n
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [htel, hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    have h0 : 0 ≤ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
    exact (congrFun htel n).symm.trans_ge h0

private theorem tsum_heavyTailShiftWeight : ∑' n : ℕ, heavyTailShiftWeight n = 1 := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := fun _ ↦ by positivity
  have h := ENNReal.ofReal_tsum_of_nonneg hnonneg hasSum_heavyTailShiftWeight_real.summable
  rw [hasSum_heavyTailShiftWeight_real.tsum_eq, ENNReal.ofReal_one] at h
  exact h.symm

private def heavyTailShiftBranch (n : ℕ) : Kernel ℝ ℝ where
  toFun x := heavyTailShiftWeight n • Measure.dirac (x + ((n : ℝ) + 1))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hdet : Measurable (fun x : ℝ ↦
        Kernel.deterministic (fun z : ℝ ↦ z + ((n : ℝ) + 1))
          (measurable_id.add measurable_const) x s) :=
      Kernel.measurable_coe _ hs
    have hmul : Measurable (fun x : ℝ ↦
        heavyTailShiftWeight n *
          Kernel.deterministic (fun z : ℝ ↦ z + ((n : ℝ) + 1))
            (measurable_id.add measurable_const) x s) :=
      hdet.const_mul (heavyTailShiftWeight n)
    convert hmul using 1
    ext x
    simp only [Kernel.deterministic_apply' _ _ hs, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    congr 2

private theorem heavyTailShiftBranch_apply (n : ℕ) (x : ℝ) :
    heavyTailShiftBranch n x = heavyTailShiftWeight n • Measure.dirac (x + ((n : ℝ) + 1)) :=
  rfl

/-- Heavy-tailed shift Markov kernel on `ℝ` placing weight `1 / ((n + 1) * (n + 2))` at
`x + (n + 1)` for `n : ℕ`. -/
def heavyTailShiftKernel : Kernel ℝ ℝ :=
  Kernel.sum heavyTailShiftBranch

end Witnesses

end MeasureTheory

namespace PaperLib.MeasureTheory

/-- Pointwise evaluation of `heavyTailShiftKernel` as a countable Dirac mixture. -/
theorem heavyTailShiftKernel_apply (x : ℝ) :
    heavyTailShiftKernel x =
      Measure.sum fun n : ℕ ↦ heavyTailShiftWeight n • Measure.dirac (x + ((n : ℝ) + 1)) := by
  rw [heavyTailShiftKernel, Kernel.sum_apply]
  rfl

end PaperLib.MeasureTheory

namespace MeasureTheory

section Witnesses

/-- `heavyTailShiftKernel` is a genuine Markov kernel on `ℝ`. -/
instance instIsMarkovKernelHeavyTailShiftKernel : IsMarkovKernel heavyTailShiftKernel where
  isProbabilityMeasure x := ⟨by
    rw [heavyTailShiftKernel, Kernel.sum_apply' _ x MeasurableSet.univ]
    simp_rw [heavyTailShiftBranch_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact tsum_heavyTailShiftWeight⟩

/-- Every fiber law `heavyTailShiftKernel x` has infinite first moment (`¬ HasFiniteMoment 1`),
because `∑_{n=0}^∞ (n + 1) / ((n + 1)(n + 2)) = ∑_{n=0}^∞ 1 / (n + 2) = ∞`. -/
theorem not_hasFiniteMoment_one_heavyTailShiftKernel (x : ℝ) :
    ¬ TauCeti.HasFiniteMoment 1 (heavyTailShiftKernel x) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    one_ne_zero ENNReal.one_ne_top x (heavyTailShiftKernel x)]
  push Not
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  -- Step 1: Evaluate the `n`-th branch integral as `ENNReal.ofReal (1 / (n + 2))`.
  rw [heavyTailShiftKernel, Kernel.sum_apply, lintegral_sum_measure]
  have hterm : (fun n : ℕ ↦ ∫⁻ y, edist x y ∂heavyTailShiftBranch n x) =
      fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
    funext n
    rw [heavyTailShiftBranch_apply, lintegral_smul_measure,
      lintegral_dirac' _ measurable_edist_right, smul_eq_mul, heavyTailShiftWeight,
      edist_dist, Real.dist_eq]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hsub : |x - (x + ((n : ℝ) + 1))| = (n : ℝ) + 1 := by
      rw [show x - (x + ((n : ℝ) + 1)) = -((n : ℝ) + 1) by ring, abs_neg, abs_of_pos hpos]
    rw [hsub, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hterm]
  -- Step 2: Conclude divergence from non-summability of the shifted harmonic series.
  have hnot_summable : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) := by
    intro hs
    have hs2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      simpa [Nat.cast_add] using hs
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hs2)
  by_contra hne
  have hlt : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2))) < ⊤ := lt_top_iff_ne_top.2 hne
  have hsum_nnreal : Summable (fun n : ℕ ↦ Real.toNNReal (1 / ((n : ℝ) + 2))) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hlt.ne
  have hsum_real : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) := by
    have hcoe := NNReal.summable_coe.2 hsum_nnreal
    refine hcoe.congr fun n ↦ ?_
    exact Real.coe_toNNReal _ (by positivity)
  exact hnot_summable hsum_real

/-- Despite lacking finite first moments, `heavyTailShiftKernel` is `1`-Lipschitz in `W_1`:
`W_1(heavyTailShiftKernel x, heavyTailShiftKernel y) ≤ edist x y` for all `x, y : ℝ`. -/
theorem wassersteinEDist_one_heavyTailShiftKernel_le (x y : ℝ) :
    TauCeti.wassersteinEDist 1 (heavyTailShiftKernel x) (heavyTailShiftKernel y) ≤ edist x y := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    heavyTailShiftKernel, Kernel.sum_apply, Kernel.sum_apply]
  refine (TauCeti.transportCost_sum_le _ _ _).trans ?_
  have hterm : (fun n : ℕ ↦ TauCeti.transportCost (fun w : ℝ × ℝ ↦ edist w.1 w.2)
      (heavyTailShiftBranch n x) (heavyTailShiftBranch n y)) =
      fun n : ℕ ↦ heavyTailShiftWeight n * edist x y := by
    funext n
    have hw_ne_top : heavyTailShiftWeight n ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [heavyTailShiftBranch_apply, heavyTailShiftBranch_apply,
      TauCeti.transportCost_smul hw_ne_top,
      ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
    congr 1
    simp [edist_dist, Real.dist_eq]
  rw [hterm, ENNReal.tsum_mul_right, tsum_heavyTailShiftWeight, one_mul]

private lemma isProbabilityMeasure_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma map_half_dirac_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (a b : α) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b).map f =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (f a) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (f b) := by
  classical
  ext s hs
  simp only [Measure.map_apply hf hs, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf hs), Set.indicator_apply,
    Set.mem_preimage, Pi.one_apply]

private lemma isCoupling_half_dirac_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a₁ a₂ : α) (b₁ b₂ : β) :
    TauCeti.IsCoupling
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (a₁, b₁) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (a₂, b₂))
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac a₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₂)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac b₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₂) :=
  ⟨by rw [Measure.fst, map_half_dirac_add measurable_fst],
   by rw [Measure.snd, map_half_dirac_add measurable_snd]⟩

private lemma integrable_half_dirac_add {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (a b : α) :
    Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_half_dirac_add {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (a b : α) :
    ∫ x, f x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) =
      (1 / 2 : ℝ) * (f a + f b) := by
  have hi0 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num
  ring

/-- **Positive witness 1 (heavy-tailed shift kernel without first moments).**
For `heavyTailShiftKernel` on `ℝ` and the shifted Bernoulli mixtures
`μ = (1/2) δ_0 + (1/2) δ_1` and `ν = (1/2) δ_1 + (1/2) δ_2` with shift coupling `π`, every fiber
`heavyTailShiftKernel x` and the mixture `heavyTailShiftKernel ∘ₘ μ` fail `HasFiniteMoment 1`, yet
`wassersteinEDist_one_comp_le_lintegral` applies unconditionally and yields the explicit finite
bound `W_1(heavyTailShiftKernel ∘ₘ μ, heavyTailShiftKernel ∘ₘ ν) ≤ 1`. -/
theorem exists_heavyTailShiftKernel_mixture_w1_witness :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (π : Measure (ℝ × ℝ)),
      TauCeti.IsCoupling π μ ν ∧
      (∀ x : ℝ, ¬ TauCeti.HasFiniteMoment 1 (heavyTailShiftKernel x)) ∧
      ¬ TauCeti.HasFiniteMoment 1 (heavyTailShiftKernel ∘ₘ μ) ∧
      TauCeti.wassersteinEDist 1 (heavyTailShiftKernel ∘ₘ μ) (heavyTailShiftKernel ∘ₘ ν) ≤
        ∫⁻ z, TauCeti.wassersteinEDist 1
          (heavyTailShiftKernel z.1) (heavyTailShiftKernel z.2) ∂π ∧
      (∫⁻ z, TauCeti.wassersteinEDist 1
        (heavyTailShiftKernel z.1) (heavyTailShiftKernel z.2) ∂π) ≤ 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  let π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (2 : ℝ))
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add (0 : ℝ) 1
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_half_dirac_add (1 : ℝ) 2
  have hπ : TauCeti.IsCoupling π μ ν := isCoupling_half_dirac_add (0 : ℝ) 1 1 2
  -- Step 1: Verify that the mixture `heavyTailShiftKernel ∘ₘ μ` also lacks finite first moment.
  have hmix_inf : ¬ TauCeti.HasFiniteMoment 1 (heavyTailShiftKernel ∘ₘ μ) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top 0 (heavyTailShiftKernel ∘ₘ μ)]
    push Not
    have hcomp : heavyTailShiftKernel ∘ₘ μ =
        (2⁻¹ : ℝ≥0∞) • heavyTailShiftKernel 0 + (2⁻¹ : ℝ≥0∞) • heavyTailShiftKernel 1 := by
      ext s hs
      simp [μ, Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
    have h0 : ∫⁻ y, edist (0 : ℝ) y ∂heavyTailShiftKernel 0 = ⊤ := by
      have hnot := not_hasFiniteMoment_one_heavyTailShiftKernel 0
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        one_ne_zero ENNReal.one_ne_top 0 (heavyTailShiftKernel 0)] at hnot
      push Not at hnot
      simpa using hnot
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, hcomp, lintegral_add_measure,
      lintegral_smul_measure, smul_eq_mul, h0]
    rw [ENNReal.mul_top (by simp), top_add]
  -- Step 2: Apply moment-free `W_1` kernel-mixture convexity and the shift bound `≤ 1`.
  have hconv := wassersteinEDist_one_comp_le_lintegral
    heavyTailShiftKernel heavyTailShiftKernel hπ
  have hbound : (∫⁻ z, TauCeti.wassersteinEDist 1
      (heavyTailShiftKernel z.1) (heavyTailShiftKernel z.2) ∂π) ≤ 1 := by
    have hle : (∫⁻ z, TauCeti.wassersteinEDist 1
        (heavyTailShiftKernel z.1) (heavyTailShiftKernel z.2) ∂π) ≤
        ∫⁻ z, edist z.1 z.2 ∂π :=
      lintegral_mono fun z ↦ wassersteinEDist_one_heavyTailShiftKernel_le z.1 z.2
    refine hle.trans_eq ?_
    simp only [π, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, edist_dist, Real.dist_eq]
    norm_num
    exact ENNReal.inv_two_add_inv_two
  exact ⟨μ, ν, hμ_prob, hν_prob, π, hπ, not_hasFiniteMoment_one_heavyTailShiftKernel,
    hmix_inf, hconv, hbound⟩

/-- Discontinuous-at-`0` step modulus `posIndicatorStep x = 0` for `x ≤ 0` and `1` for `x > 0`. -/
@[expose] def posIndicatorStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1

private lemma posIndicatorStep_concaveOn_Ici : ConcaveOn ℝ (Set.Ici 0) posIndicatorStep := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici, smul_eq_mul] at hx hy ⊢
  by_cases hcomb : a * x + b * y ≤ 0
  · have hax : a * x = 0 := by nlinarith
    have hby : b * y = 0 := by nlinarith
    have ha_val : a * posIndicatorStep x = 0 := by
      rcases mul_eq_zero.1 hax with rfl | hx0
      · simp
      · simp [posIndicatorStep, hx0]
    have hb_val : b * posIndicatorStep y = 0 := by
      rcases mul_eq_zero.1 hby with rfl | hy0
      · simp
      · simp [posIndicatorStep, hy0]
    have hnonneg : 0 ≤ posIndicatorStep (a * x + b * y) := by
      simp only [posIndicatorStep, hcomb, ↓reduceIte, le_refl]
    linarith
  · have hval : posIndicatorStep (a * x + b * y) = 1 := by
      simp only [posIndicatorStep, hcomb, ↓reduceIte]
    have hle1 : posIndicatorStep x ≤ 1 := by simp only [posIndicatorStep]; split_ifs <;> norm_num
    have hle2 : posIndicatorStep y ≤ 1 := by simp only [posIndicatorStep]; split_ifs <;> norm_num
    nlinarith

private lemma posIndicatorStep_monotoneOn_Ici : MonotoneOn posIndicatorStep (Set.Ici 0) := by
  intro x _ y _ hxy
  simp only [posIndicatorStep]
  split_ifs with hx0 hy0
  · exact le_rfl
  · norm_num
  · exfalso; linarith
  · exact le_rfl

private lemma not_continuousOn_posIndicatorStep_Ici :
    ¬ ContinuousOn posIndicatorStep (Set.Ici 0) := by
  intro hcont
  have hc0 : ContinuousWithinAt posIndicatorStep (Set.Ici 0) 0 := hcont 0 (Set.mem_Ici.2 le_rfl)
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (.of_forall fun n ↦ Set.mem_Ici.2 (by positivity))
  have hlim := hc0.tendsto.comp hseq
  have hval : (posIndicatorStep ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun _ ↦ (1 : ℝ) := by
    funext n
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    simp only [Function.comp_apply, one_div, posIndicatorStep, not_le.2 hpos, ↓reduceIte]
  have hf0 : posIndicatorStep 0 = 0 := by simp [posIndicatorStep]
  have hlim' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    rw [hval, hf0] at hlim
    exact hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim')

/-- **Positive & sharpness witness 2 (discontinuous-at-`0` concave non-decreasing Jensen gap).**
`posIndicatorStep` is concave, monotone, and nonnegative on `Set.Ici (0 : ℝ)`, yet is **not**
continuous on `Set.Ici (0 : ℝ)`; nevertheless `integral_comp_le_of_concaveOn_Ici` applies and
exhibits the strict Jensen gap `1 / 2 < 1` on `Ber(1/2)`. -/
theorem exists_discontinuous_concaveOn_Ici_strict_jensen_witness :
    ConcaveOn ℝ (Set.Ici 0) posIndicatorStep ∧
    MonotoneOn posIndicatorStep (Set.Ici 0) ∧
    (∀ x ≥ 0, 0 ≤ posIndicatorStep x) ∧
    ¬ ContinuousOn posIndicatorStep (Set.Ici 0) ∧
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (g : ℝ → ℝ),
      (∀ ω, 0 ≤ g ω) ∧ Integrable g μ ∧
      ∫ ω, posIndicatorStep (g ω) ∂μ = 1 / 2 ∧
      posIndicatorStep (∫ ω, g ω ∂μ) = 1 ∧
      ∫ ω, posIndicatorStep (g ω) ∂μ < posIndicatorStep (∫ ω, g ω ∂μ) := by
  have hnonneg : ∀ x ≥ 0, 0 ≤ posIndicatorStep x := fun x _ ↦ by
    simp only [posIndicatorStep]
    split_ifs <;> norm_num
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add (0 : ℝ) 1
  let g : ℝ → ℝ := fun ω ↦ max ω 0
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ le_max_right ω 0
  have hg_int : Integrable g μ := integrable_half_dirac_add g 0 1
  have hint_g : ∫ ω, g ω ∂μ = 1 / 2 := by
    rw [integral_half_dirac_add g 0 1]
    simp [g]
  have hint_Fg : ∫ ω, posIndicatorStep (g ω) ∂μ = 1 / 2 := by
    rw [integral_half_dirac_add (fun ω ↦ posIndicatorStep (g ω)) 0 1]
    simp [posIndicatorStep, g]
  have hF_int : posIndicatorStep (∫ ω, g ω ∂μ) = 1 := by
    rw [hint_g]
    simp [posIndicatorStep]
  refine ⟨posIndicatorStep_concaveOn_Ici, posIndicatorStep_monotoneOn_Ici, hnonneg,
    not_continuousOn_posIndicatorStep_Ici, μ, hμ_prob, g, hg_nonneg, hg_int,
    hint_Fg, hF_int, ?_⟩
  linarith

/-- **Sharpness witness 3 (strict inequality in `wassersteinEDist_one_comp_le_lintegral`).**
For `μ = Ber(1/2)` on `ℝ`, `κ = Kernel.id`, and the anti-diagonal coupling `π`,
`W_1(κ ∘ₘ μ, κ ∘ₘ μ) = 0 < 1 = ∫⁻ z, W_1(κ z.1, κ z.2) ∂π`. -/
theorem exists_wassersteinEDist_one_comp_strict_lt_lintegral :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (π : Measure (ℝ × ℝ)),
      TauCeti.IsCoupling π μ μ ∧
      TauCeti.wassersteinEDist 1 (Kernel.id ∘ₘ μ) (Kernel.id ∘ₘ μ) = 0 ∧
      (∫⁻ z, TauCeti.wassersteinEDist 1 ((Kernel.id : Kernel ℝ ℝ) z.1)
        ((Kernel.id : Kernel ℝ ℝ) z.2) ∂π) = 1 ∧
      TauCeti.wassersteinEDist 1 (Kernel.id ∘ₘ μ) (Kernel.id ∘ₘ μ) <
        ∫⁻ z, TauCeti.wassersteinEDist 1 ((Kernel.id : Kernel ℝ ℝ) z.1)
          ((Kernel.id : Kernel ℝ ℝ) z.2) ∂π := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ))
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add (0 : ℝ) 1
  have hπ : TauCeti.IsCoupling π μ μ := by
    have h := isCoupling_half_dirac_add (0 : ℝ) 1 (1 : ℝ) 0
    rw [show (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) = μ from
      add_comm _ _] at h
    exact h
  have hlhs : TauCeti.wassersteinEDist 1 (Kernel.id ∘ₘ μ) (Kernel.id ∘ₘ μ) = 0 :=
    TauCeti.wassersteinEDist_self 1 _
  have hrhs : (∫⁻ z, TauCeti.wassersteinEDist 1 ((Kernel.id : Kernel ℝ ℝ) z.1)
      ((Kernel.id : Kernel ℝ ℝ) z.2) ∂π) = 1 := by
    simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      Kernel.id_apply, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
    exact ENNReal.inv_two_add_inv_two
  refine ⟨μ, hμ_prob, π, hπ, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact zero_lt_one

/-- **Sharpness witness 4 (necessity of equal mass at `K = 0` in scaled KR weak duality).**
For the finite Borel measures `μ = δ_0` and `ν = 0` on `ℝ` and the `0`-Lipschitz constant function
`f ≡ 1`, `ENNReal.ofReal |∫ f ∂μ - ∫ f ∂ν| = 1`, whereas `0 * W_1(μ, ν) = 0 * ∞ = 0`. -/
theorem exists_unequal_mass_zero_lipschitzWith_kr_counterexample :
    ∃ (μ ν : Measure ℝ) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν) (f : ℝ → ℝ),
      LipschitzWith 0 f ∧ Integrable f μ ∧ Integrable f ν ∧
      ¬ (ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
        ((0 : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν) := by
  refine ⟨Measure.dirac (0 : ℝ), 0, inferInstance, inferInstance, fun _ ↦ 1,
    LipschitzWith.const 1, integrable_const 1, integrable_zero_measure, ?_⟩
  simp

end Witnesses

end MeasureTheory
