module

public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Gaussian Multiplicative Chaos and the Conformal KPZ Scaling Relation

This module formalizes Wick-renormalized Gaussian exponential weights, regularized multiplicative
chaos measures, exact two-point correlation identities, the one-dimensional radial logarithmic
singularity $L^2$ threshold, discrete-time independent-increment Wick martingales, and the
quadratic Knizhnik–Polyakov–Zamolodchikov (KPZ) scaling relation with Liouville
$\gamma \leftrightarrow 4 / \gamma$ duality:

1. **Wick-renormalized Gaussian weights and regularized chaos mass**
   (`ProbabilityTheory.wickGaussianWeight`, `ProbabilityTheory.regularizedChaosMass`): algebraic
   multiplicativity under independent/additive decompositions, positivity, nonnegativity, and the
   exact bridge `ProbabilityTheory.wickGaussianWeight_eq_exponentialMartingale` to
   `TauCeti.Probability.exponentialMartingale`.
2. **Exact Gaussian exponential moments and Fubini–Tonelli chaos identities**: unit expectation
   (`ProbabilityTheory.integral_wickGaussianWeight_of_hasLaw_gaussianReal`), exponential second
   moment (`ProbabilityTheory.integral_sq_wickGaussianWeight_of_hasLaw_gaussianReal`), correlated
   two-point weight expectation (`ProbabilityTheory.integral_mul_wickGaussianWeight_of_hasLaw_add`),
   and field-level first and second moment formulas for `ProbabilityTheory.regularizedChaosMass`
   (`ProbabilityTheory.integral_regularizedChaosMass_eq`,
   `ProbabilityTheory.integral_sq_regularizedChaosMass_eq`).
3. **One-dimensional radial logarithmic singularity $L^2$ threshold**
   (`ProbabilityTheory.radialLogChaosKernel`,
   `ProbabilityTheory.integrableOn_radialLogChaosKernel_Ioc_iff`,
   `ProbabilityTheory.setIntegral_radialLogChaosKernel_Ioc`): exact power-law equivalence
   $r^{-\gamma^2}$ for $r > 0$, sharp integrability on $(0, 1]$ iff $|\gamma| < 1$, closed-form
   integral $(1 - \gamma^2)^{-1}$, and subcritical/critical witnesses.
4. **Independent Gaussian increment Wick martingale**
   (`ProbabilityTheory.martingale_wickGaussianPartialSum`): discrete-time
   $(\mathcal{F}_n)$-martingale property and constant unit expectation for partial sums of centered
   Gaussian increments, together
   with a nontrivial infinite-product Gaussian realization
   (`ProbabilityTheory.exists_nontrivial_wickGaussianPartialSum_martingale`).
5. **Conformal KPZ scaling formula and Liouville $\gamma \leftrightarrow 4/\gamma$ duality**
   (`ProbabilityTheory.lqgBackgroundCharge`, `ProbabilityTheory.lqgCentralCharge`,
   `ProbabilityTheory.conformalKPZMap`, `ProbabilityTheory.SatisfiesConformalKPZ`,
   `ProbabilityTheory.conformalKPZInv`): boundary fixed points, strict convexity, subcritical
   monotonicity and $[0, 1]$ bijectivity, explicit nonnegative inverse and unique solvability for
   $0 < \gamma \le 2$, central charge bound $c_{\mathrm{LQG}}(\gamma) \ge 25$ with equality iff
   $\gamma = 2$, and the Klebanov–Hashimoto–Porrati KPZ duality identity.

## Main declarations

* `ProbabilityTheory.wickGaussianWeight`: Wick-renormalized exponential weight
  $\exp(\gamma G(\omega) - \frac{\gamma^2}{2} v)$.
* `ProbabilityTheory.wickGaussianWeight_eq_exponentialMartingale`: bridge identifying
  `wickGaussianWeight` along a process `W : ℝ≥0 → Ω → ℝ` with
  `TauCeti.Probability.exponentialMartingale`.
* `ProbabilityTheory.regularizedChaosMass`: regularized multiplicative chaos mass
  $\int_A \exp(\gamma X(\omega, x) - \frac{\gamma^2}{2} v(x))\,\mathrm{d}\nu(x)$.
* `ProbabilityTheory.integrable_wickGaussianWeight_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_wickGaussianWeight_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_sq_wickGaussianWeight_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.integral_mul_wickGaussianWeight_of_hasLaw_add`: exact Gaussian moment and
  two-point correlation formulas.
* `ProbabilityTheory.integral_regularizedChaosMass_eq`,
  `ProbabilityTheory.integral_sq_regularizedChaosMass_eq`: Fubini–Tonelli mean conservation and
  double-integral $L^2$ correlation formula for regularized chaos.
* `ProbabilityTheory.radialLogChaosKernel`,
  `ProbabilityTheory.integrableOn_radialLogChaosKernel_Ioc_iff`,
  `ProbabilityTheory.setIntegral_radialLogChaosKernel_Ioc`: radial logarithmic chaos kernel, sharp
  $|\gamma| < 1$ integrability threshold on $(0, 1]$, and $(1 - \gamma^2)^{-1}$ evaluation.
* `ProbabilityTheory.martingale_wickGaussianPartialSum`: martingale property of partial-sum Wick
  weights for independent centered Gaussian increments.
* `ProbabilityTheory.lqgBackgroundCharge`, `ProbabilityTheory.lqgCentralCharge`,
  `ProbabilityTheory.conformalKPZMap`, `ProbabilityTheory.SatisfiesConformalKPZ`,
  `ProbabilityTheory.conformalKPZInv`: Liouville charges, conformal KPZ quadratic map, KPZ
  predicate, and explicit inverse map.
* `ProbabilityTheory.strictConvexOn_conformalKPZMap`,
  `ProbabilityTheory.bijOn_conformalKPZMap_Icc`,
  `ProbabilityTheory.existsUnique_nonneg_satisfiesConformalKPZ`,
  `ProbabilityTheory.lqgCentralCharge_eq_twenty_five_iff`,
  `ProbabilityTheory.conformalKPZMap_four_div`: convexity, $[0, 1]$ bijectivity, unique nonnegative
  quantum scaling dimension, $c_{\mathrm{LQG}} \ge 25$ rigidity, and
  $\gamma \leftrightarrow 4 / \gamma$ duality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Function
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Wick-renormalized Gaussian weights and regularized chaos mass -/

section WickDefs

/-- The **Wick-renormalized Gaussian exponential weight**
`W_{γ, v}(G)(ω) = exp(γ * G ω - (γ^2 / 2) * v)` associated with coupling parameter `γ : ℝ`,
variance parameter `v : ℝ`, and random variable `G : Ω → ℝ`. -/
def wickGaussianWeight {Ω : Type*} (γ v : ℝ) (G : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (γ * G ω - γ ^ 2 / 2 * v)

/-- Function-level unfolding of `wickGaussianWeight`. -/
theorem wickGaussianWeight_def {Ω : Type*} (γ v : ℝ) (G : Ω → ℝ) :
    wickGaussianWeight γ v G = fun ω ↦ Real.exp (γ * G ω - γ ^ 2 / 2 * v) :=
  rfl

/-- Pointwise evaluation formula for `wickGaussianWeight`. -/
theorem wickGaussianWeight_apply {Ω : Type*} (γ v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    wickGaussianWeight γ v G ω = Real.exp (γ * G ω - γ ^ 2 / 2 * v) :=
  rfl

/-- At zero coupling `γ = 0`, the Wick-renormalized Gaussian weight is identically `1`. -/
@[simp, grind =]
theorem wickGaussianWeight_zero_coupling {Ω : Type*} (v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    wickGaussianWeight 0 v G ω = 1 := by
  simp [wickGaussianWeight_apply]

/-- At zero variance `v = 0` and zero field `G = 0`, the Wick-renormalized weight is `1`. -/
@[simp, grind =]
theorem wickGaussianWeight_zero_var_zero {Ω : Type*} (γ : ℝ) (ω : Ω) :
    wickGaussianWeight γ 0 (0 : Ω → ℝ) ω = 1 := by
  simp [wickGaussianWeight_apply]

/-- Every Wick-renormalized Gaussian weight is strictly positive pointwise. -/
theorem wickGaussianWeight_pos {Ω : Type*} (γ v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    0 < wickGaussianWeight γ v G ω :=
  Real.exp_pos _

/-- Every Wick-renormalized Gaussian weight is nonnegative pointwise. -/
theorem wickGaussianWeight_nonneg {Ω : Type*} (γ v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    0 ≤ wickGaussianWeight γ v G ω :=
  (wickGaussianWeight_pos γ v G ω).le

/-- Additive decomposition of variance and field turns `wickGaussianWeight` into a pointwise
product of Wick weights. -/
theorem wickGaussianWeight_add {Ω : Type*} (γ v₁ v₂ : ℝ) (G₁ G₂ : Ω → ℝ) (ω : Ω) :
    wickGaussianWeight γ (v₁ + v₂) (fun ω' ↦ G₁ ω' + G₂ ω') ω =
      wickGaussianWeight γ v₁ G₁ ω * wickGaussianWeight γ v₂ G₂ ω := by
  rw [wickGaussianWeight_apply, wickGaussianWeight_apply, wickGaussianWeight_apply,
    ← Real.exp_add]
  congr 1
  ring

/-- Bridge identifying `wickGaussianWeight` evaluated along a continuous-time process
`W : ℝ≥0 → Ω → ℝ` at variance `t` with `TauCeti.Probability.exponentialMartingale`. -/
theorem wickGaussianWeight_eq_exponentialMartingale {Ω : Type*} (γ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    wickGaussianWeight γ (t : ℝ) (W t) ω =
      TauCeti.Probability.exponentialMartingale γ W t ω := by
  rw [wickGaussianWeight_apply, TauCeti.Probability.exponentialMartingale_def]
  congr 1
  ring

/-- The **regularized multiplicative chaos mass**
`M_{γ, X, v}(ω, A) = ∫ x in A, wickGaussianWeight γ (v x) (X · x) ω ∂ν` of a set `A : Set D`
with respect to a reference measure `ν : Measure D`, coupling `γ : ℝ`, field `X : Ω → D → ℝ`,
and pointwise variance profile `v : D → ℝ`. -/
def regularizedChaosMass {Ω D : Type*} [MeasurableSpace D] (ν : Measure D) (γ : ℝ)
    (X : Ω → D → ℝ) (v : D → ℝ) (ω : Ω) (A : Set D) : ℝ :=
  ∫ x in A, wickGaussianWeight γ (v x) (fun ω' ↦ X ω' x) ω ∂ν

/-- Definitional expansion of `regularizedChaosMass`. -/
theorem regularizedChaosMass_def {Ω D : Type*} [MeasurableSpace D] (ν : Measure D) (γ : ℝ)
    (X : Ω → D → ℝ) (v : D → ℝ) (ω : Ω) (A : Set D) :
    regularizedChaosMass ν γ X v ω A =
      ∫ x in A, wickGaussianWeight γ (v x) (fun ω' ↦ X ω' x) ω ∂ν :=
  rfl

/-- The regularized multiplicative chaos mass of the empty set is `0`. -/
@[simp, grind =]
theorem regularizedChaosMass_empty {Ω D : Type*} [MeasurableSpace D] (ν : Measure D) (γ : ℝ)
    (X : Ω → D → ℝ) (v : D → ℝ) (ω : Ω) :
    regularizedChaosMass ν γ X v ω ∅ = 0 := by
  simp [regularizedChaosMass_def]

/-- At zero coupling `γ = 0`, the regularized multiplicative chaos mass of `A` equals `ν.real A`
(which coincides with `(ν A).toReal` for any finite measure `ν`). -/
@[simp, grind =]
theorem regularizedChaosMass_zero_coupling {Ω D : Type*} [MeasurableSpace D] (ν : Measure D)
    (X : Ω → D → ℝ) (v : D → ℝ) (ω : Ω) (A : Set D) :
    regularizedChaosMass ν 0 X v ω A = ν.real A := by
  simp [regularizedChaosMass_def]

/-- The regularized multiplicative chaos mass is nonnegative for every `ω` and `A`. -/
theorem regularizedChaosMass_nonneg {Ω D : Type*} [MeasurableSpace D] (ν : Measure D) (γ : ℝ)
    (X : Ω → D → ℝ) (v : D → ℝ) (ω : Ω) (A : Set D) :
    0 ≤ regularizedChaosMass ν γ X v ω A :=
  integral_nonneg fun x ↦ wickGaussianWeight_nonneg γ (v x) (fun ω' ↦ X ω' x) ω

end WickDefs

/-! ### Exact Gaussian exponential moments and Fubini–Tonelli chaos identities -/

section GaussianMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `G : Ω → ℝ` has centered Gaussian law `gaussianReal 0 v` under `P`, then
`wickGaussianWeight γ v G` is `P`-integrable for every coupling `γ : ℝ`. -/
theorem integrable_wickGaussianWeight_of_hasLaw_gaussianReal {G : Ω → ℝ} {v : ℝ≥0}
    (hG : HasLaw G (gaussianReal 0 v) P) (γ : ℝ) :
    Integrable (wickGaussianWeight γ v G) P := by
  have := hG.isProbabilityMeasure
  have hexp : Integrable (fun ω ↦ Real.exp (γ * G ω)) P :=
    mgf_pos_iff.mp (mgf_gaussianReal hG γ ▸ Real.exp_pos _)
  have heq : wickGaussianWeight γ v G =
      fun ω ↦ Real.exp (-(γ ^ 2 / 2 * v)) * Real.exp (γ * G ω) := by
    ext ω
    rw [wickGaussianWeight_apply, ← Real.exp_add]
    ring_nf
  rw [heq]
  exact hexp.const_mul _

/-- Exact mean conservation: if `G : Ω → ℝ` has centered Gaussian law `gaussianReal 0 v` under `P`,
then `wickGaussianWeight γ v G` has unit expectation `∫ ω, wickGaussianWeight γ v G ω ∂P = 1`. -/
theorem integral_wickGaussianWeight_of_hasLaw_gaussianReal {G : Ω → ℝ} {v : ℝ≥0}
    (hG : HasLaw G (gaussianReal 0 v) P) (γ : ℝ) :
    ∫ ω, wickGaussianWeight γ v G ω ∂P = 1 := by
  have heq : (fun ω ↦ wickGaussianWeight γ v G ω) =
      fun ω ↦ Real.exp (-(γ ^ 2 / 2 * v)) * Real.exp (γ * G ω) := by
    ext ω
    rw [wickGaussianWeight_apply, ← Real.exp_add]
    ring_nf
  rw [heq, integral_const_mul, ← mgf, mgf_gaussianReal hG γ, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-- Second moment of a Wick-renormalized Gaussian weight: if `G` has law `gaussianReal 0 v` under
`P`, then `∫ ω, (wickGaussianWeight γ v G ω) ^ 2 ∂P = exp(γ^2 * v)`. -/
theorem integral_sq_wickGaussianWeight_of_hasLaw_gaussianReal {G : Ω → ℝ} {v : ℝ≥0}
    (hG : HasLaw G (gaussianReal 0 v) P) (γ : ℝ) :
    ∫ ω, (wickGaussianWeight γ v G ω) ^ 2 ∂P = Real.exp (γ ^ 2 * v) := by
  have heq : (fun ω ↦ (wickGaussianWeight γ v G ω) ^ 2) =
      fun ω ↦ Real.exp (γ ^ 2 * v) * wickGaussianWeight (2 * γ) v G ω := by
    ext ω
    rw [wickGaussianWeight_apply, wickGaussianWeight_apply, ← exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, integral_const_mul, integral_wickGaussianWeight_of_hasLaw_gaussianReal hG (2 * γ),
    mul_one]

/-- Two-point correlated Wick Gaussian expectation: if `G₁ + G₂` has centered Gaussian law
`gaussianReal 0 u` with `(u : ℝ) = v₁ + v₂ + 2 * c`, then the product of Wick weights has
expectation `exp(γ^2 * c)`. -/
theorem integral_mul_wickGaussianWeight_of_hasLaw_add {G₁ G₂ : Ω → ℝ} {v₁ v₂ c : ℝ}
    {u : ℝ≥0} (hu : (u : ℝ) = v₁ + v₂ + 2 * c)
    (hG : HasLaw (fun ω ↦ G₁ ω + G₂ ω) (gaussianReal 0 u) P) (γ : ℝ) :
    ∫ ω, wickGaussianWeight γ v₁ G₁ ω * wickGaussianWeight γ v₂ G₂ ω ∂P =
      Real.exp (γ ^ 2 * c) := by
  have heq : (fun ω ↦ wickGaussianWeight γ v₁ G₁ ω * wickGaussianWeight γ v₂ G₂ ω) =
      fun ω ↦ Real.exp (γ ^ 2 * c) * wickGaussianWeight γ u (fun ω' ↦ G₁ ω' + G₂ ω') ω := by
    ext ω
    rw [wickGaussianWeight_apply, wickGaussianWeight_apply, wickGaussianWeight_apply,
      ← Real.exp_add, ← Real.exp_add, hu]
    congr 1
    ring
  rw [heq, integral_const_mul, integral_wickGaussianWeight_of_hasLaw_gaussianReal hG γ, mul_one]

section FieldFubini

variable {D : Type*} [MeasurableSpace D] {ν : Measure D}

private def wickPairProd (γ : ℝ) (X : Ω → D → ℝ) (v : D → ℝ≥0) (ω : Ω) (p : D × D) : ℝ :=
  wickGaussianWeight γ (v p.1) (fun ω' ↦ X ω' p.1) ω *
    wickGaussianWeight γ (v p.2) (fun ω' ↦ X ω' p.2) ω

private lemma measurable_wickPairProd {X : Ω → D → ℝ} {v : D → ℝ≥0}
    (hX : Measurable (uncurry X)) (hv : Measurable v) (γ : ℝ) :
    Measurable (uncurry (wickPairProd γ X v)) := by
  have h1 : Measurable (fun q : Ω × (D × D) ↦ X q.1 q.2.1) :=
    hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun q : Ω × (D × D) ↦ X q.1 q.2.2) :=
    hX.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hv1 : Measurable (fun q : Ω × (D × D) ↦ (v q.2.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hv.comp (measurable_fst.comp measurable_snd))
  have hv2 : Measurable (fun q : Ω × (D × D) ↦ (v q.2.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hv.comp (measurable_snd.comp measurable_snd))
  have hf1 : Measurable (fun q : Ω × (D × D) ↦
      Real.exp (γ * X q.1 q.2.1 - γ ^ 2 / 2 * (v q.2.1 : ℝ))) :=
    Real.measurable_exp.comp ((h1.const_mul γ).sub (hv1.const_mul (γ ^ 2 / 2)))
  have hf2 : Measurable (fun q : Ω × (D × D) ↦
      Real.exp (γ * X q.1 q.2.2 - γ ^ 2 / 2 * (v q.2.2 : ℝ))) :=
    Real.measurable_exp.comp ((h2.const_mul γ).sub (hv2.const_mul (γ ^ 2 / 2)))
  exact hf1.mul hf2

private lemma integrable_exp_cov {μ : Measure (D × D)} [IsFiniteMeasure μ]
    {K : D → D → ℝ} {B : ℝ} (hK : Measurable (uncurry K)) (hKbdd : ∀ x y, K x y ≤ B) (γ : ℝ) :
    Integrable (fun p : D × D ↦ Real.exp (γ ^ 2 * K p.1 p.2)) μ := by
  have hexp_meas : Measurable (fun p : D × D ↦ Real.exp (γ ^ 2 * K p.1 p.2)) :=
    Real.measurable_exp.comp (hK.const_mul (γ ^ 2))
  refine (integrable_const (Real.exp (γ ^ 2 * B))).mono' hexp_meas.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hKbdd p.1 p.2) (sq_nonneg γ))

private lemma integrable_wickPairProd_prod [IsProbabilityMeasure P] {μ : Measure (D × D)}
    [IsFiniteMeasure μ] {X : Ω → D → ℝ} {v : D → ℝ≥0} {K : D → D → ℝ} {u : D → D → ℝ≥0}
    {B : ℝ} (hX : Measurable (uncurry X)) (hv : Measurable v)
    (hK : Measurable (uncurry K)) (hKbdd : ∀ x y, K x y ≤ B)
    (hu : ∀ x y, (u x y : ℝ) = v x + v y + 2 * K x y)
    (hlaw_add : ∀ x y, HasLaw (fun ω ↦ X ω x + X ω y) (gaussianReal 0 (u x y)) P)
    (γ : ℝ) :
    Integrable (uncurry (wickPairProd γ X v)) (P.prod μ) := by
  have hg_meas := measurable_wickPairProd hX hv γ
  rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun p ↦ ?_, ?_⟩
  · have heq : (fun ω ↦ uncurry (wickPairProd γ X v) (ω, p)) =
        fun ω ↦ Real.exp (γ ^ 2 * K p.1 p.2) *
          wickGaussianWeight γ (u p.1 p.2) (fun ω' ↦ X ω' p.1 + X ω' p.2) ω := by
      ext ω
      dsimp only [uncurry, wickPairProd]
      rw [wickGaussianWeight_apply, wickGaussianWeight_apply, wickGaussianWeight_apply,
        ← Real.exp_add, ← Real.exp_add, hu p.1 p.2]
      congr 1
      ring
    rw [heq]
    exact (integrable_wickGaussianWeight_of_hasLaw_gaussianReal (hlaw_add p.1 p.2) γ).const_mul _
  · refine (integrable_exp_cov hK hKbdd γ).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [uncurry]
    have hpos : (fun ω ↦ ‖wickPairProd γ X v ω p‖) = fun ω ↦ wickPairProd γ X v ω p := by
      ext ω
      exact Real.norm_of_nonneg (mul_nonneg (wickGaussianWeight_nonneg _ _ _ _)
        (wickGaussianWeight_nonneg _ _ _ _))
    rw [hpos]
    exact (integral_mul_wickGaussianWeight_of_hasLaw_add (hu p.1 p.2) (hlaw_add p.1 p.2) γ).symm

/-- Mean conservation for regularized multiplicative chaos: for a jointly measurable Gaussian field
`X : Ω → D → ℝ` over a finite measure space `(D, ν)` with measurable variance profile `v : D → ℝ≥0`
and centered Gaussian marginals `X(·, x) ~ N(0, v x)`, the expected chaos mass of any set `A ⊆ D`
is `ν.real A`. -/
theorem integral_regularizedChaosMass_eq [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {X : Ω → D → ℝ} {v : D → ℝ≥0} (hX : Measurable (uncurry X)) (hv : Measurable v)
    (hlaw : ∀ x, HasLaw (fun ω ↦ X ω x) (gaussianReal 0 (v x)) P)
    (γ : ℝ) (A : Set D) :
    ∫ ω, regularizedChaosMass ν γ X (fun x ↦ (v x : ℝ)) ω A ∂P = ν.real A := by
  let f : Ω → D → ℝ := fun ω x ↦ wickGaussianWeight γ (v x) (fun ω' ↦ X ω' x) ω
  have hf_meas : Measurable (uncurry f) := by
    have hv' : Measurable (fun p : Ω × D ↦ (v p.2 : ℝ)) :=
      measurable_coe_nnreal_real.comp (hv.comp measurable_snd)
    exact Real.measurable_exp.comp ((hX.const_mul γ).sub (hv'.const_mul (γ ^ 2 / 2)))
  have hf_int : Integrable (uncurry f) (P.prod (ν.restrict A)) := by
    rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ integrable_wickGaussianWeight_of_hasLaw_gaussianReal (hlaw x) γ, ?_⟩
    have hnorm : (fun y ↦ ∫ ω, ‖uncurry f (ω, y)‖ ∂P) = fun _ ↦ (1 : ℝ) := by
      ext x
      have hpos : (fun ω ↦ ‖uncurry f (ω, x)‖) = fun ω ↦ f ω x := by
        ext ω
        exact Real.norm_of_nonneg (wickGaussianWeight_nonneg _ _ _ _)
      rw [hpos, integral_wickGaussianWeight_of_hasLaw_gaussianReal (hlaw x) γ]
    rw [hnorm]
    exact integrable_const 1
  calc ∫ ω, regularizedChaosMass ν γ X (fun x ↦ (v x : ℝ)) ω A ∂P
      = ∫ ω, ∫ x in A, f ω x ∂ν ∂P := rfl
    _ = ∫ x in A, ∫ ω, f ω x ∂P ∂ν := integral_integral_swap hf_int
    _ = ∫ _ in A, (1 : ℝ) ∂ν :=
        integral_congr_ae (ae_of_all _ fun x ↦
          integral_wickGaussianWeight_of_hasLaw_gaussianReal (hlaw x) γ)
    _ = ν.real A := by simp

/-- Second-moment correlation formula for regularized multiplicative chaos: if `X : Ω → D → ℝ` is
jointly measurable over a finite measure space `(D, ν)` with measurable variance `v : D → ℝ≥0` and
pairwise sums `X(·, x) + X(·, y) ~ N(0, u x y)` where `u x y = v x + v y + 2 * K x y` for a
measurable covariance kernel `K` bounded above by `B`, then for every `A ⊆ D`,
`𝔼[M_{γ, X, v}(A)^2] = ∫ x in A, ∫ y in A, exp(γ^2 * K x y) ∂ν ∂ν`. -/
theorem integral_sq_regularizedChaosMass_eq [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {X : Ω → D → ℝ} {v : D → ℝ≥0} {K : D → D → ℝ} {u : D → D → ℝ≥0} {B : ℝ}
    (hX : Measurable (uncurry X)) (hv : Measurable v)
    (hK : Measurable (uncurry K)) (hKbdd : ∀ x y, K x y ≤ B)
    (hu : ∀ x y, (u x y : ℝ) = v x + v y + 2 * K x y)
    (hlaw_add : ∀ x y, HasLaw (fun ω ↦ X ω x + X ω y) (gaussianReal 0 (u x y)) P)
    (γ : ℝ) (A : Set D) :
    ∫ ω, (regularizedChaosMass ν γ X (fun x ↦ (v x : ℝ)) ω A) ^ 2 ∂P =
      ∫ x in A, ∫ y in A, Real.exp (γ ^ 2 * K x y) ∂ν ∂ν := by
  have hg_int := integrable_wickPairProd_prod (μ := (ν.restrict A).prod (ν.restrict A))
    hX hv hK hKbdd hu hlaw_add γ
  have hexp_int : Integrable (fun p : D × D ↦ Real.exp (γ ^ 2 * K p.1 p.2))
      ((ν.restrict A).prod (ν.restrict A)) :=
    integrable_exp_cov hK hKbdd γ
  have hsq : ∀ ω, (regularizedChaosMass ν γ X (fun x ↦ (v x : ℝ)) ω A) ^ 2 =
      ∫ p, wickPairProd γ X v ω p ∂((ν.restrict A).prod (ν.restrict A)) := fun ω ↦ by
    rw [sq, regularizedChaosMass_def]
    exact (integral_prod_mul
      (fun x ↦ wickGaussianWeight γ (v x) (fun ω' ↦ X ω' x) ω)
      (fun x ↦ wickGaussianWeight γ (v x) (fun ω' ↦ X ω' x) ω)).symm
  calc ∫ ω, (regularizedChaosMass ν γ X (fun x ↦ (v x : ℝ)) ω A) ^ 2 ∂P
      = ∫ ω, ∫ p, wickPairProd γ X v ω p ∂((ν.restrict A).prod (ν.restrict A)) ∂P :=
          integral_congr_ae (ae_of_all _ hsq)
    _ = ∫ p, ∫ ω, wickPairProd γ X v ω p ∂P ∂((ν.restrict A).prod (ν.restrict A)) :=
          integral_integral_swap hg_int
    _ = ∫ p, Real.exp (γ ^ 2 * K p.1 p.2) ∂((ν.restrict A).prod (ν.restrict A)) :=
          integral_congr_ae (ae_of_all _ fun p ↦
            integral_mul_wickGaussianWeight_of_hasLaw_add (hu p.1 p.2) (hlaw_add p.1 p.2) γ)
    _ = ∫ x in A, ∫ y in A, Real.exp (γ ^ 2 * K x y) ∂ν ∂ν :=
          integral_prod (fun p : D × D ↦ Real.exp (γ ^ 2 * K p.1 p.2)) hexp_int

end FieldFubini

/-! ### Independent Gaussian increment Wick martingale -/

/-- If `(Y k)_{k ∈ ℕ}` is a sequence of centered Gaussian increments `Y k ~ N(0, u k)` adapted to
`ℱ (k + 1)` and independent of `ℱ k`, then the partial-sum Wick exponential process
`n ↦ wickGaussianWeight γ (∑_{k < n} u k) (∑_{k < n} Y k)` is a `Martingale` relative to `ℱ` and
`P`. -/
theorem martingale_wickGaussianPartialSum [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {u : ℕ → ℝ≥0}
    (hY_meas : ∀ k, Measurable[ℱ (k + 1)] (Y k))
    (hY_law : ∀ k, HasLaw (Y k) (gaussianReal 0 (u k)) P)
    (hY_indep : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P)
    (γ : ℝ) :
    Martingale
      (fun n ↦ wickGaussianWeight γ (∑ k ∈ Finset.range n, (u k : ℝ))
        (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)) ℱ P := by
  let M : ℕ → Ω → ℝ := fun n ↦
    wickGaussianWeight γ (∑ k ∈ Finset.range n, (u k : ℝ)) (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)
  have hM_meas : ∀ n, Measurable[ℱ n] (M n) := fun n ↦ by
    have hsum : Measurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) := by
      refine Finset.measurable_sum (Finset.range n) fun k hk ↦ ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      exact (hY_meas k).mono (ℱ.mono hkn) le_rfl
    exact Real.measurable_exp.comp ((hsum.const_mul γ).sub_const _)
  have hM_step : ∀ n, M (n + 1) = M n * wickGaussianWeight γ (u n) (Y n) := fun n ↦ by
    ext ω
    dsimp only [M, Pi.mul_apply]
    simp only [Finset.sum_range_succ]
    exact wickGaussianWeight_add γ _ _ _ _ ω
  have hW_int : ∀ k, Integrable (wickGaussianWeight γ (u k) (Y k)) P := fun k ↦
    integrable_wickGaussianWeight_of_hasLaw_gaussianReal (hY_law k) γ
  have hW_indep : ∀ k, IndepFun (M k) (wickGaussianWeight γ (u k) (Y k)) P := fun k ↦ by
    have h1 : Measurable[MeasurableSpace.comap (Y k) inferInstance]
        (wickGaussianWeight γ (u k) (Y k)) :=
      Real.measurable_exp.comp (((comap_measurable (Y k)).const_mul γ).sub_const _)
    exact (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hY_indep k) (hM_meas k).comap_le) h1.comap_le).symm
  have hM_int : ∀ n, Integrable (M n) P := fun n ↦ by
    induction n with
    | zero =>
      have h0 : M 0 = fun _ ↦ (1 : ℝ) := by
        ext ω
        simp [M, wickGaussianWeight_apply]
      rw [h0]
      exact integrable_const 1
    | succ n ih =>
      rw [hM_step n]
      exact (hW_indep n).integrable_mul ih (hW_int n)
  refine martingale_nat (fun n ↦ (hM_meas n).stronglyMeasurable) hM_int fun n ↦ ?_
  suffices hcond : P[M (n + 1) | ℱ n] =ᵐ[P] M n from hcond.symm
  have hYm : Measurable (Y n) := (hY_meas n).mono (ℱ.le (n + 1)) le_rfl
  have hW_sm : StronglyMeasurable[MeasurableSpace.comap (Y n) inferInstance]
      (wickGaussianWeight γ (u n) (Y n)) :=
    (Real.measurable_exp.comp
      (((comap_measurable (Y n)).const_mul γ).sub_const _)).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n)
    (hM_meas n).stronglyMeasurable (hM_step n ▸ hM_int (n + 1)) (hW_int n)
  have hindep : P[wickGaussianWeight γ (u n) (Y n) | ℱ n] =ᵐ[P]
      fun _ ↦ ∫ ω, wickGaussianWeight γ (u n) (Y n) ω ∂P :=
    condExp_indep_eq (m₂ := ℱ n) hYm.comap_le (ℱ.le n) hW_sm (hY_indep n)
  rw [hM_step n]
  filter_upwards [hpull, hindep] with ω h₁ h₂
  rw [h₁, Pi.mul_apply, h₂, integral_wickGaussianWeight_of_hasLaw_gaussianReal (hY_law n) γ,
    mul_one]

/-- Every step of the independent-increment partial-sum Wick martingale has constant expectation
`1`. -/
theorem integral_wickGaussianPartialSum_eq_one [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {u : ℕ → ℝ≥0}
    (hY_meas : ∀ k, Measurable[ℱ (k + 1)] (Y k))
    (hY_law : ∀ k, HasLaw (Y k) (gaussianReal 0 (u k)) P)
    (hY_indep : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P)
    (γ : ℝ) (n : ℕ) :
    ∫ ω, wickGaussianWeight γ (∑ k ∈ Finset.range n, (u k : ℝ))
      (fun ω' ↦ ∑ k ∈ Finset.range n, Y k ω') ω ∂P = 1 := by
  have hmart := martingale_wickGaussianPartialSum hY_meas hY_law hY_indep γ
  have hset := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simpa [wickGaussianWeight_apply] using hset.symm

end GaussianMoments

/-! ### Radial logarithmic singularity $L^2$ threshold on `(0, 1]` -/

section RadialLogChaos

/-- One-dimensional radial logarithmic chaos correlation kernel
`radialLogChaosKernel γ r = exp(γ^2 * log(r⁻¹))`. -/
def radialLogChaosKernel (γ r : ℝ) : ℝ :=
  Real.exp (γ ^ 2 * Real.log r⁻¹)

/-- Definitional expansion of `radialLogChaosKernel`. -/
theorem radialLogChaosKernel_def (γ r : ℝ) :
    radialLogChaosKernel γ r = Real.exp (γ ^ 2 * Real.log r⁻¹) :=
  rfl

/-- At zero coupling `γ = 0`, the radial logarithmic chaos kernel is identically `1`. -/
@[simp, grind =]
theorem radialLogChaosKernel_zero_coupling (r : ℝ) :
    radialLogChaosKernel 0 r = 1 := by
  simp [radialLogChaosKernel_def]

/-- At unit radius `r = 1`, the radial logarithmic chaos kernel evaluates to `1`. -/
@[simp, grind =]
theorem radialLogChaosKernel_one (γ : ℝ) :
    radialLogChaosKernel γ 1 = 1 := by
  simp [radialLogChaosKernel_def]

/-- The radial logarithmic chaos kernel is strictly positive for all `γ, r : ℝ`. -/
theorem radialLogChaosKernel_pos (γ r : ℝ) :
    0 < radialLogChaosKernel γ r :=
  Real.exp_pos _

/-- For `r > 0`, `radialLogChaosKernel γ r` coincides with the power law `r ^ (-γ ^ 2)`. -/
theorem radialLogChaosKernel_eq_rpow (γ : ℝ) {r : ℝ} (hr : 0 < r) :
    radialLogChaosKernel γ r = r ^ (-γ ^ 2) := by
  rw [radialLogChaosKernel_def, Real.log_inv, Real.rpow_def_of_pos hr]
  ring_nf

/-- Sharp $L^2$ integrability threshold for the radial logarithmic chaos kernel on `(0, 1]`:
`radialLogChaosKernel γ` is Lebesgue integrable on `Set.Ioc 0 1` if and only if `|γ| < 1`. -/
theorem integrableOn_radialLogChaosKernel_Ioc_iff (γ : ℝ) :
    IntegrableOn (radialLogChaosKernel γ) (Set.Ioc 0 1) volume ↔ |γ| < 1 := by
  have hcongr : IntegrableOn (radialLogChaosKernel γ) (Set.Ioc 0 1) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (-γ ^ 2)) (Set.Ioc 0 1) volume :=
    integrableOn_congr_fun (fun r hr ↦ radialLogChaosKernel_eq_rpow γ hr.1) measurableSet_Ioc
  rw [hcongr, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  have hlt : (-1 : ℝ) < -γ ^ 2 ↔ γ ^ 2 < 1 := by constructor <;> intro h <;> linarith
  rw [hlt, sq_lt_one_iff_abs_lt_one γ]

/-- In the subcritical $L^2$ regime `|γ| < 1`, the Lebesgue integral of `radialLogChaosKernel γ`
over `(0, 1]` equals `(1 - γ ^ 2)⁻¹`. -/
theorem setIntegral_radialLogChaosKernel_Ioc {γ : ℝ} (hγ : |γ| < 1) :
    ∫ r in Set.Ioc 0 1, radialLogChaosKernel γ r = (1 - γ ^ 2)⁻¹ := by
  have hsq : γ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one γ).mpr hγ
  have hcongr : ∫ r in Set.Ioc 0 1, radialLogChaosKernel γ r =
      ∫ r in Set.Ioc 0 1, r ^ (-γ ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ radialLogChaosKernel_eq_rpow γ hr.1
  rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < -γ ^ 2))]
  have hpos : 0 < -γ ^ 2 + 1 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hpos.ne']
  ring_nf

/-- Subcritical positive witness: at `γ = 1 / 2`, `radialLogChaosKernel (1 / 2)` is Lebesgue
integrable on `(0, 1]` with exact integral `4 / 3`. -/
theorem integrableOn_radialLogChaosKernel_one_half :
    IntegrableOn (radialLogChaosKernel (1 / 2)) (Set.Ioc 0 1) volume ∧
      ∫ r in Set.Ioc 0 1, radialLogChaosKernel (1 / 2) r = 4 / 3 := by
  have hlt : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨(integrableOn_radialLogChaosKernel_Ioc_iff (1 / 2)).mpr hlt, ?_⟩
  rw [setIntegral_radialLogChaosKernel_Ioc hlt]
  norm_num

/-- Critical negative witness: at `γ = 1`, `radialLogChaosKernel 1` fails to be Lebesgue integrable
on `(0, 1]`. -/
theorem not_integrableOn_radialLogChaosKernel_one :
    ¬ IntegrableOn (radialLogChaosKernel 1) (Set.Ioc 0 1) volume := by
  rw [integrableOn_radialLogChaosKernel_Ioc_iff]
  norm_num

end RadialLogChaos

/-! ### Conformal KPZ scaling formula and Liouville $\gamma \leftrightarrow 4 / \gamma$ duality -/

section ConformalKPZ

/-- The **Liouville quantum gravity background charge** `Q_{LQG}(γ) = 2 / γ + γ / 2`. -/
def lqgBackgroundCharge (γ : ℝ) : ℝ :=
  2 / γ + γ / 2

/-- Definitional expansion of `lqgBackgroundCharge`. -/
theorem lqgBackgroundCharge_def (γ : ℝ) :
    lqgBackgroundCharge γ = 2 / γ + γ / 2 :=
  rfl

/-- At critical coupling `γ = 2`, the Liouville background charge equals `2`. -/
@[simp, grind =]
theorem lqgBackgroundCharge_two : lqgBackgroundCharge 2 = 2 := by
  rw [lqgBackgroundCharge_def]
  norm_num

/-- The **Liouville quantum gravity central charge**
`c_{LQG}(γ) = 1 + 6 * Q_{LQG}(γ)^2`. -/
def lqgCentralCharge (γ : ℝ) : ℝ :=
  1 + 6 * lqgBackgroundCharge γ ^ 2

/-- Definitional expansion of `lqgCentralCharge`. -/
theorem lqgCentralCharge_def (γ : ℝ) :
    lqgCentralCharge γ = 1 + 6 * lqgBackgroundCharge γ ^ 2 :=
  rfl

/-- At critical coupling `γ = 2`, the Liouville central charge equals `25`. -/
@[simp, grind =]
theorem lqgCentralCharge_two : lqgCentralCharge 2 = 25 := by
  rw [lqgCentralCharge_def, lqgBackgroundCharge_two]
  norm_num

/-- The **conformal KPZ Euclidean exponent map**
`Φ_γ(Δ) = (1 - γ^2 / 4) * Δ + (γ^2 / 4) * Δ^2`. -/
def conformalKPZMap (γ Δ : ℝ) : ℝ :=
  (1 - γ ^ 2 / 4) * Δ + γ ^ 2 / 4 * Δ ^ 2

/-- Definitional expansion of `conformalKPZMap`. -/
theorem conformalKPZMap_def (γ Δ : ℝ) :
    conformalKPZMap γ Δ = (1 - γ ^ 2 / 4) * Δ + γ ^ 2 / 4 * Δ ^ 2 :=
  rfl

/-- Boundary fixed point `Φ_γ(0) = 0` of the conformal KPZ map. -/
@[simp, grind =]
theorem conformalKPZMap_zero (γ : ℝ) : conformalKPZMap γ 0 = 0 := by
  simp [conformalKPZMap_def]

/-- Boundary fixed point `Φ_γ(1) = 1` of the conformal KPZ map. -/
@[simp, grind =]
theorem conformalKPZMap_one (γ : ℝ) : conformalKPZMap γ 1 = 1 := by
  rw [conformalKPZMap_def]
  ring

/-- At zero coupling `γ = 0`, the conformal KPZ map reduces to the identity `Φ_0(Δ) = Δ`. -/
@[simp, grind =]
theorem conformalKPZMap_zero_coupling (Δ : ℝ) : conformalKPZMap 0 Δ = Δ := by
  simp [conformalKPZMap_def]

/-- Predicate asserting that Euclidean scaling exponent `Δ₀` and quantum scaling exponent `Δ`
satisfy the **conformal KPZ relation** `Δ₀ = Φ_γ(Δ)` at coupling `γ`. -/
def SatisfiesConformalKPZ (γ Δ₀ Δ : ℝ) : Prop :=
  Δ₀ = conformalKPZMap γ Δ

/-- Definitional equality for `SatisfiesConformalKPZ`. -/
theorem satisfiesConformalKPZ_def (γ Δ₀ Δ : ℝ) :
    SatisfiesConformalKPZ γ Δ₀ Δ = (Δ₀ = conformalKPZMap γ Δ) :=
  rfl

/-- Characterization of `SatisfiesConformalKPZ` as the quadratic relation
`Δ₀ = conformalKPZMap γ Δ`. -/
@[simp, grind =]
theorem satisfiesConformalKPZ_iff (γ Δ₀ Δ : ℝ) :
    SatisfiesConformalKPZ γ Δ₀ Δ ↔ Δ₀ = conformalKPZMap γ Δ :=
  Iff.rfl

/-- First derivative of `conformalKPZMap γ` at `Δ`:
`Φ_γ'(Δ) = 1 - γ^2 / 4 + (γ^2 / 2) * Δ`. -/
theorem hasDerivAt_conformalKPZMap (γ Δ : ℝ) :
    HasDerivAt (conformalKPZMap γ) (1 - γ ^ 2 / 4 + γ ^ 2 / 2 * Δ) Δ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - γ ^ 2 / 4) * x) (1 - γ ^ 2 / 4) Δ := by
    simpa using (hasDerivAt_id Δ).const_mul (1 - γ ^ 2 / 4)
  have h2 : HasDerivAt (fun x : ℝ ↦ γ ^ 2 / 4 * x ^ 2) (γ ^ 2 / 2 * Δ) Δ := by
    convert (((hasDerivAt_id Δ).pow 2).const_mul (γ ^ 2 / 4)) using 1
    · ext x; simp
    · simp; ring
  exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Closed form for `deriv (conformalKPZMap γ) Δ`. -/
theorem deriv_conformalKPZMap (γ Δ : ℝ) :
    deriv (conformalKPZMap γ) Δ = 1 - γ ^ 2 / 4 + γ ^ 2 / 2 * Δ :=
  (hasDerivAt_conformalKPZMap γ Δ).deriv

/-- Closed form for the second derivative `deriv^[2] (conformalKPZMap γ) Δ = γ^2 / 2`. -/
theorem deriv2_conformalKPZMap (γ Δ : ℝ) :
    deriv^[2] (conformalKPZMap γ) Δ = γ ^ 2 / 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [funext (deriv_conformalKPZMap γ)]
  have h : HasDerivAt (fun x : ℝ ↦ 1 - γ ^ 2 / 4 + γ ^ 2 / 2 * x) (γ ^ 2 / 2) Δ := by
    simpa using ((hasDerivAt_id Δ).const_mul (γ ^ 2 / 2)).const_add (1 - γ ^ 2 / 4)
  exact h.deriv

/-- For every `γ > 0`, the conformal KPZ map `Φ_γ` is strictly convex on `ℝ`. -/
theorem strictConvexOn_conformalKPZMap {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ Set.univ (conformalKPZMap γ) := by
  have hcont : Continuous (conformalKPZMap γ) := by
    rw [funext (conformalKPZMap_def γ)]
    fun_prop
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  intro x y hxy
  rw [deriv_conformalKPZMap, deriv_conformalKPZMap]
  have hpos : 0 < γ ^ 2 / 2 := by positivity
  nlinarith

/-- In the subcritical regime `0 < γ < 2`, `deriv (conformalKPZMap γ) Δ > 0` for all `Δ ≥ 0`. -/
theorem deriv_conformalKPZMap_pos {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hΔ : 0 ≤ Δ) :
    0 < deriv (conformalKPZMap γ) Δ := by
  rw [deriv_conformalKPZMap]
  have h1 : 0 < 1 - γ ^ 2 / 4 := by nlinarith
  have h2 : 0 ≤ γ ^ 2 / 2 * Δ := by positivity
  linarith

/-- In the subcritical regime `0 < γ < 2`, `conformalKPZMap γ` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_conformalKPZMap_Ici {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    StrictMonoOn (conformalKPZMap γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [conformalKPZMap_def, conformalKPZMap_def]
  have h1 : 0 < 1 - γ ^ 2 / 4 := by nlinarith
  have h2 : 0 ≤ γ ^ 2 / 4 * (x + y) := by positivity
  have h3 : 0 < y - x := sub_pos.mpr hxy
  nlinarith

/-- In the subcritical regime `0 < γ < 2`, `conformalKPZMap γ` restricts to a bijection from
`[0, 1]` onto `[0, 1]`. -/
theorem bijOn_conformalKPZMap_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    BijOn (conformalKPZMap γ) (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hmono : StrictMonoOn (conformalKPZMap γ) (Set.Icc 0 1) :=
    (strictMonoOn_conformalKPZMap_Ici hγ0 hγ2).mono fun _ hx ↦ hx.1
  have hcont : ContinuousOn (conformalKPZMap γ) (Set.Icc 0 1) := by
    rw [funext (conformalKPZMap_def γ)]
    fun_prop
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, hmono.injOn, ?_⟩
  · rw [← conformalKPZMap_zero γ]
    exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
  · rw [← conformalKPZMap_one γ]
    exact hmono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
  · have hsurj := hcont.surjOn_Icc (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rwa [conformalKPZMap_zero, conformalKPZMap_one] at hsurj

/-- For any coupling `γ` and `Δ ∈ [0, 1]`, `Φ_γ(Δ) ≤ Δ`. -/
theorem conformalKPZMap_le_self (γ : ℝ) {Δ : ℝ} (hΔ : Δ ∈ Set.Icc 0 1) :
    conformalKPZMap γ Δ ≤ Δ := by
  rcases hΔ with ⟨h0, h1⟩
  rw [conformalKPZMap_def]
  have hdiff : (1 - γ ^ 2 / 4) * Δ + γ ^ 2 / 4 * Δ ^ 2 - Δ = -(γ ^ 2 / 4 * Δ * (1 - Δ)) := by
    ring
  have hnonneg : 0 ≤ γ ^ 2 / 4 * Δ * (1 - Δ) :=
    mul_nonneg (mul_nonneg (by positivity) h0) (sub_nonneg.mpr h1)
  linarith

/-- For `γ > 0` and `Δ ∈ (0, 1)`, `Φ_γ(Δ) < Δ` strictly. -/
theorem conformalKPZMap_lt_self {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : Δ ∈ Set.Ioo 0 1) :
    conformalKPZMap γ Δ < Δ := by
  rcases hΔ with ⟨h0, h1⟩
  rw [conformalKPZMap_def]
  have hdiff : Δ - ((1 - γ ^ 2 / 4) * Δ + γ ^ 2 / 4 * Δ ^ 2) = γ ^ 2 / 4 * Δ * (1 - Δ) := by
    ring
  have hpos : 0 < γ ^ 2 / 4 * Δ * (1 - Δ) :=
    mul_pos (mul_pos (by positivity) h0) (sub_pos.mpr h1)
  linarith

/-- Explicit nonnegative inverse map `Δ_γ(Δ₀)` of the conformal KPZ quadratic relation:
`conformalKPZInv γ Δ₀ = (√((1 - γ^2 / 4)^2 + γ^2 * Δ₀) - (1 - γ^2 / 4)) / (γ^2 / 2)`. -/
def conformalKPZInv (γ Δ₀ : ℝ) : ℝ :=
  (√((1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀) - (1 - γ ^ 2 / 4)) / (γ ^ 2 / 2)

/-- Definitional expansion of `conformalKPZInv`. -/
theorem conformalKPZInv_def (γ Δ₀ : ℝ) :
    conformalKPZInv γ Δ₀ =
      (√((1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀) - (1 - γ ^ 2 / 4)) / (γ ^ 2 / 2) :=
  rfl

/-- At `Δ₀ = 0` for `0 < γ ≤ 2`, the quantum KPZ inverse vanishes. -/
@[simp, grind =]
theorem conformalKPZInv_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ ≤ 2) :
    conformalKPZInv γ 0 = 0 := by
  rw [conformalKPZInv_def, mul_zero, add_zero, Real.sqrt_sq (by nlinarith : 0 ≤ 1 - γ ^ 2 / 4),
    sub_self, zero_div]

/-- For `0 < γ ≤ 2` and `Δ₀ ≥ 0`, `conformalKPZInv γ Δ₀ ≥ 0`. -/
theorem conformalKPZInv_nonneg {γ Δ₀ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ ≤ 2) (hΔ₀ : 0 ≤ Δ₀) :
    0 ≤ conformalKPZInv γ Δ₀ := by
  rw [conformalKPZInv_def]
  have h1 : 0 ≤ 1 - γ ^ 2 / 4 := by nlinarith
  have h2 : 1 - γ ^ 2 / 4 ≤ √((1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀) := by
    calc 1 - γ ^ 2 / 4
        = √((1 - γ ^ 2 / 4) ^ 2) := (Real.sqrt_sq h1).symm
      _ ≤ √((1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg γ) hΔ₀))
  exact div_nonneg (sub_nonneg.mpr h2) (by positivity)

/-- Right-inverse identity: for `γ > 0` and `Δ₀ ≥ 0`,
`conformalKPZMap γ (conformalKPZInv γ Δ₀) = Δ₀`. -/
theorem conformalKPZMap_conformalKPZInv {γ Δ₀ : ℝ} (hγ0 : 0 < γ) (hΔ₀ : 0 ≤ Δ₀) :
    conformalKPZMap γ (conformalKPZInv γ Δ₀) = Δ₀ := by
  rw [conformalKPZMap_def, conformalKPZInv_def]
  have hdisc : 0 ≤ (1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀ :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg γ) hΔ₀)
  have hγne : γ ^ 2 / 2 ≠ 0 := by positivity
  set s := √((1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀)
  have hs2 : s ^ 2 = (1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * Δ₀ := Real.sq_sqrt hdisc
  field_simp [hγne]
  nlinarith [hs2]

/-- Left-inverse identity on `[0, ∞)`: for `0 < γ ≤ 2` and `Δ ≥ 0`,
`conformalKPZInv γ (conformalKPZMap γ Δ) = Δ`. -/
theorem conformalKPZInv_conformalKPZMap {γ Δ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ ≤ 2) (hΔ : 0 ≤ Δ) :
    conformalKPZInv γ (conformalKPZMap γ Δ) = Δ := by
  rw [conformalKPZInv_def, conformalKPZMap_def]
  have h1 : 0 ≤ 1 - γ ^ 2 / 4 := by nlinarith
  have hlin : 0 ≤ 1 - γ ^ 2 / 4 + γ ^ 2 / 2 * Δ :=
    add_nonneg h1 (mul_nonneg (by positivity) hΔ)
  have hsq : (1 - γ ^ 2 / 4) ^ 2 + γ ^ 2 * ((1 - γ ^ 2 / 4) * Δ + γ ^ 2 / 4 * Δ ^ 2) =
      (1 - γ ^ 2 / 4 + γ ^ 2 / 2 * Δ) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hlin]
  have hγne : γ ^ 2 / 2 ≠ 0 := by positivity
  field_simp [hγne]
  ring

/-- Unique nonnegative quantum scaling dimension: for `0 < γ ≤ 2` and `Δ₀ ≥ 0`, there exists a
unique `Δ ≥ 0` satisfying `SatisfiesConformalKPZ γ Δ₀ Δ`, namely `conformalKPZInv γ Δ₀`. -/
theorem existsUnique_nonneg_satisfiesConformalKPZ {γ Δ₀ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ ≤ 2)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃! Δ : ℝ, 0 ≤ Δ ∧ SatisfiesConformalKPZ γ Δ₀ Δ := by
  refine ⟨conformalKPZInv γ Δ₀,
    ⟨conformalKPZInv_nonneg hγ0 hγ2 hΔ₀, (conformalKPZMap_conformalKPZInv hγ0 hΔ₀).symm⟩, ?_⟩
  rintro Δ ⟨hΔ, rfl⟩
  exact (conformalKPZInv_conformalKPZMap hγ0 hγ2 hΔ).symm

/-- Liouville background charge $\gamma \leftrightarrow 4 / \gamma$ duality: for `γ > 0`,
`Q_{LQG}(4 / γ) = Q_{LQG}(γ)`. -/
theorem lqgBackgroundCharge_four_div {γ : ℝ} (hγ : 0 < γ) :
    lqgBackgroundCharge (4 / γ) = lqgBackgroundCharge γ := by
  rw [lqgBackgroundCharge_def, lqgBackgroundCharge_def]
  have hne : γ ≠ 0 := hγ.ne'
  field_simp [hne]
  ring

/-- Liouville central charge $\gamma \leftrightarrow 4 / \gamma$ duality: for `γ > 0`,
`c_{LQG}(4 / γ) = c_{LQG}(γ)`. -/
theorem lqgCentralCharge_four_div {γ : ℝ} (hγ : 0 < γ) :
    lqgCentralCharge (4 / γ) = lqgCentralCharge γ := by
  rw [lqgCentralCharge_def, lqgCentralCharge_def, lqgBackgroundCharge_four_div hγ]

/-- Universal lower bound `c_{LQG}(γ) ≥ 25` for every coupling `γ > 0`. -/
theorem twenty_five_le_lqgCentralCharge {γ : ℝ} (hγ : 0 < γ) :
    25 ≤ lqgCentralCharge γ := by
  rw [lqgCentralCharge_def, lqgBackgroundCharge_def]
  have hne : γ ≠ 0 := hγ.ne'
  have hsq : 0 ≤ (2 / γ - γ / 2) ^ 2 := sq_nonneg _
  have hid : (2 / γ + γ / 2) ^ 2 - (2 / γ - γ / 2) ^ 2 = 4 := by
    field_simp [hne]
    ring
  linarith

/-- Critical central charge characterization: for `γ > 0`, `c_{LQG}(γ) = 25` if and only if
`γ = 2`. -/
theorem lqgCentralCharge_eq_twenty_five_iff {γ : ℝ} (hγ : 0 < γ) :
    lqgCentralCharge γ = 25 ↔ γ = 2 := by
  rw [lqgCentralCharge_def, lqgBackgroundCharge_def]
  have hne : γ ≠ 0 := hγ.ne'
  have hid : (2 / γ + γ / 2) ^ 2 - (2 / γ - γ / 2) ^ 2 = 4 := by
    field_simp [hne]
    ring
  constructor
  · intro h
    have h0 : (2 / γ - γ / 2) ^ 2 = 0 := by linarith
    have h1 : 2 / γ - γ / 2 = 0 := sq_eq_zero_iff.mp h0
    have h2 : γ ^ 2 = 4 := by
      field_simp [hne] at h1
      linarith
    nlinarith
  · rintro rfl
    norm_num

/-- Centered dress-weight factorization of the conformal KPZ map: for `γ > 0` and `Δ : ℝ`,
`Φ_γ(Δ) - 1 = (γ^2 / 4) * (Δ - 1) * (Δ + 4 / γ^2)`. -/
theorem conformalKPZMap_sub_one {γ : ℝ} (hγ : 0 < γ) (Δ : ℝ) :
    conformalKPZMap γ Δ - 1 = γ ^ 2 / 4 * (Δ - 1) * (Δ + 4 / γ ^ 2) := by
  rw [conformalKPZMap_def]
  have hne : γ ≠ 0 := hγ.ne'
  field_simp [hne]
  ring

/-- Klebanov–Hashimoto–Porrati KPZ $\gamma \leftrightarrow 4 / \gamma$ duality identity: for
`γ > 0` and `Δ : ℝ`, `Φ_{4 / γ}((γ^2 / 4) * Δ + 1 - γ^2 / 4) = Φ_γ(Δ)`. -/
theorem conformalKPZMap_four_div {γ : ℝ} (hγ : 0 < γ) (Δ : ℝ) :
    conformalKPZMap (4 / γ) (γ ^ 2 / 4 * Δ + 1 - γ ^ 2 / 4) = conformalKPZMap γ Δ := by
  rw [conformalKPZMap_def, conformalKPZMap_def]
  have hne : γ ≠ 0 := hγ.ne'
  field_simp [hne]
  ring

end ConformalKPZ

/-! ### Non-vacuity and separation witnesses on nontrivial carriers -/

section Witnesses

private def prefixCoordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := TauCeti.Probability.blockSigma (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (Set.Iio n)
  mono' _ _ hmn := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hmn)
  le' _ := TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i

/-- Non-vacuity witness for `martingale_wickGaussianPartialSum`: for any variance sequence
`u : ℕ → ℝ≥0` and coupling `γ : ℝ`, the infinite-product Gaussian space `ℕ → ℝ` carries a
nontrivial probability measure, filtration, and sequence of independent Gaussian increments whose
partial-sum Wick process is a martingale of unit expectation. -/
theorem exists_nontrivial_wickGaussianPartialSum_martingale (u : ℕ → ℝ≥0) (γ : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
      (∀ k, Measurable[ℱ (k + 1)] (Y k)) ∧
      (∀ k, HasLaw (Y k) (gaussianReal 0 (u k)) P) ∧
      (∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P) ∧
      Martingale
        (fun n ↦ wickGaussianWeight γ (∑ k ∈ Finset.range n, (u k : ℝ))
          (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)) ℱ P := by
  let μs : ℕ → Measure ℝ := fun k ↦ gaussianReal 0 (u k)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μs
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmeas : ∀ k, Measurable[prefixCoordFiltration (k + 1)] (coord k) := fun k ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := coord)
      (Set.mem_Iio.mpr (Nat.lt_succ_self k))
  have hlaw : ∀ k, HasLaw (coord k) (gaussianReal 0 (u k)) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μs k⟩
  have hindep : ∀ k, Indep (MeasurableSpace.comap (coord k) inferInstance)
      (prefixCoordFiltration k) P := fun k ↦ by
    have hi := TauCeti.Probability.iIndepFun_eval_infinitePi μs
    have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
      Set.disjoint_singleton_left.mpr (lt_irrefl k)
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint
      (Z := coord) hi (fun j ↦ measurable_pi_apply j) hdisj
    have hle : MeasurableSpace.comap (coord k) inferInstance ≤
        TauCeti.Probability.blockSigma coord {k} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := coord) (Set.mem_singleton k)).comap_le
    exact indep_of_indep_of_le_left hblk hle
  exact ⟨ℕ → ℝ, inferInstance, P, prefixCoordFiltration, coord,
    inferInstance, inferInstance, hmeas, hlaw, hindep,
    martingale_wickGaussianPartialSum hmeas hlaw hindep γ⟩

/-- Positive and negative witnesses for `SatisfiesConformalKPZ` on `ℝ`: at `γ = √2`, the pair
`(Δ₀, Δ) = (3 / 8, 1 / 2)` satisfies the conformal KPZ relation, whereas `(1 / 2, 1 / 2)` does
not. -/
theorem exists_satisfiesConformalKPZ_and_not :
    SatisfiesConformalKPZ √2 (3 / 8) (1 / 2) ∧
      ¬ SatisfiesConformalKPZ √2 (1 / 2) (1 / 2) := by
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  rw [satisfiesConformalKPZ_iff, satisfiesConformalKPZ_iff, conformalKPZMap_def, hsq]
  norm_num

end Witnesses

end ProbabilityTheory
