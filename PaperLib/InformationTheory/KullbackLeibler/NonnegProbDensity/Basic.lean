/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Probability Densities and Classical Statistical Divergences

This module defines nonnegative ($\mathcal{P}_+(\mu)$) and strictly positive ($\mathcal{P}(\mu)$)
$\mu$-integrable probability densities on an arbitrary measurable space `(X, μ)`, establishes their
canonical measure-theoretic bridges via `MeasureTheory.Measure.withDensity`, and develops their
classical divergences: Kullback–Leibler (`PaperLib.InformationTheory.klDivergence` and
`InformationTheory.densityKLDiv`), Jensen–Shannon
(`PaperLib.InformationTheory.jensenShannonDivergence`), Jeffreys
(`PaperLib.InformationTheory.jeffreysDivergence`), and skew divergence
(`PaperLib.InformationTheory.skewDivergence` and `PaperLib.InformationTheory.skewIntegral`),
together with discrete realizations on `Bool` and `Fin n` under standard Lean axioms.

Every density-level divergence and norm connects directly to its canonical measure-theoretic
counterpart (`InformationTheory.klDiv`, `InformationTheory.jensenShannonDiv`,
`InformationTheory.jeffreysDiv`, and `MeasureTheory.tvDist`) via `Measure.withDensity`.

## Main definitions

- `PaperLib.InformationTheory.NonnegProbDensity`, `PaperLib.InformationTheory.PosProbDensity`:
  nonnegative and strictly positive $\mu$-integrable probability densities, with coercions to
  `X → ℝ`, inclusion `PosProbDensity.toNonneg`, canonical `toMeasure` probability measures, and
  convex mixtures `PosProbDensity.mix`.
- `PaperLib.InformationTheory.klDivergence`,
  `PaperLib.InformationTheory.jensenShannonDivergence`,
  `PaperLib.InformationTheory.jeffreysDivergence`, `PaperLib.InformationTheory.skewDivergence`,
  `PaperLib.InformationTheory.skewIntegral`: classical divergences bridged to
  `InformationTheory.klDiv`, `InformationTheory.densityKLDiv`, `InformationTheory.jensenShannonDiv`,
  and `InformationTheory.jeffreysDiv`.
- `PaperLib.InformationTheory.boolPosDensity`, `PaperLib.InformationTheory.finPosDensity`:
  concrete strictly positive probability densities on `Bool` and `Fin n` under counting measure.

## Main results

- `PaperLib.InformationTheory.PosProbDensity.absolutelyContinuous_of_pos`,
  `PaperLib.InformationTheory.NonnegProbDensity.toMeasure_absolutelyContinuous_pos`,
  `PaperLib.InformationTheory.NonnegProbDensity.toMeasure_eq_withDensity_pos`,
  `PaperLib.InformationTheory.NonnegProbDensity.rnDeriv_toMeasure_ae_eq`,
  `PaperLib.InformationTheory.NonnegProbDensity.llr_toMeasure_ae_eq`,
  `PaperLib.InformationTheory.PosProbDensity.tvDist_toMeasure_eq_integral`,
  `PaperLib.InformationTheory.PosProbDensity.mix_toMeasure`: Radon–Nikodym, log-likelihood ratio,
  Scheffé $L^1$ total-variation, and mixture measure bridges.
- `PaperLib.InformationTheory.klDivergence_ne_top_iff`,
  `PaperLib.InformationTheory.toReal_klDivergence`,
  `PaperLib.InformationTheory.NonnegProbDensity.densityKLDiv_nonneg`,
  `PaperLib.InformationTheory.jensenShannonDivergence_comm`,
  `PaperLib.InformationTheory.jensenShannonDivergence_bounds`,
  `PaperLib.InformationTheory.jensenShannonDivergence_eq_half_add_densityKLDiv`,
  `PaperLib.InformationTheory.jensenShannonDivergence_eq_integral`,
  `PaperLib.InformationTheory.jeffreysDivergence_eq_add`,
  `PaperLib.InformationTheory.jeffreysDivergence_comm`,
  `PaperLib.InformationTheory.skewDivergence_self`,
  `PaperLib.InformationTheory.skewIntegral_eq_densityKLDiv`,
  `PaperLib.InformationTheory.skewIntegral_self`: integrability criteria, integral formulas,
  symmetry, and range bounds ($0 \le D_{\mathrm{JS}}[p \Vert q] \le \log 2$).
- `PaperLib.InformationTheory.exists_boolNonnegDensity_zero`,
  `PaperLib.InformationTheory.exists_boolPosDensity_divergences_pos`: discrete non-degeneracy
  realizations on `Bool` under counting measure.

## References

- S. Kullback and R. A. Leibler, "On information and sufficiency", *The Annals of Mathematical
  Statistics* 22 (1951), 79–86, `doi:10.1214/aoms/1177729694`.
- H. Jeffreys, "An invariant form for the prior probability in estimation problems", *Proceedings of
  the Royal Society of London. Series A* 186 (1946), 453–461, `doi:10.1098/rspa.1946.0056`.
- J. Lin, "Divergence measures based on the Shannon entropy", *IEEE Transactions on Information
  Theory* 37 (1991), 145–151, `doi:10.1109/18.61115`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
- S. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs 191, American Mathematical Society (2007), `doi:10.1090/mmono/191`.
- V. I. Bogachev, *Measure Theory*, Springer (2007), `doi:10.1007/978-3-540-34514-5`.
* Masanari Kimura, Hideitsu Hino, *$\alpha$-Geodesical Skew Divergence*, arXiv:2103.17060 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section ProbDensities

variable {X : Type*} [MeasurableSpace X]

/-- A nonnegative $\mu$-integrable probability density $f \in \mathcal{P}_+(\mu)$, satisfying
$f(x) \ge 0$ for all $x$ and $\int f \, d\mu = 1$. -/
@[ext]
structure NonnegProbDensity (μ : Measure X) where
  /-- Underlying real-valued density function on the sample space. -/
  toFun : X → ℝ
  /-- Pointwise nonnegativity of the density. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Bochner integrability with respect to the base measure $\mu$. -/
  integrable' : Integrable toFun μ
  /-- Unit total mass normalization $\int f \, d\mu = 1$. -/
  integral_eq_one' : ∫ x, toFun x ∂μ = 1

/-- Coercion of a nonnegative probability density to its underlying real-valued function. -/
instance instCoeFunNonnegProbDensity (μ : Measure X) :
    CoeFun (NonnegProbDensity μ) (fun _ ↦ X → ℝ) where
  coe := NonnegProbDensity.toFun

/-- Pointwise nonnegativity of a density in $\mathcal{P}_+(\mu)$. -/
theorem NonnegProbDensity.nonneg {μ : Measure X} (p : NonnegProbDensity μ) (x : X) : 0 ≤ p x :=
  p.nonneg' x

/-- Integrability of a density in $\mathcal{P}_+(\mu)$. -/
@[fun_prop]
theorem NonnegProbDensity.integrable {μ : Measure X} (p : NonnegProbDensity μ) : Integrable p μ :=
  p.integrable'

/-- Unit integral of a density in $\mathcal{P}_+(\mu)$. -/
@[simp]
theorem NonnegProbDensity.integral_eq_one {μ : Measure X} (p : NonnegProbDensity μ) :
    ∫ x, p x ∂μ = 1 :=
  p.integral_eq_one'

/-- Canonical probability measure `μ.withDensity (ENNReal.ofReal ∘ p)` associated to a density
$p \in \mathcal{P}_+(\mu)$. -/
noncomputable def NonnegProbDensity.toMeasure {μ : Measure X} (p : NonnegProbDensity μ) :
    Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional unfolding of `NonnegProbDensity.toMeasure`. -/
theorem NonnegProbDensity.toMeasure_def {μ : Measure X} (p : NonnegProbDensity μ) :
    p.toMeasure = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  rfl

/-- Every density in $\mathcal{P}_+(\mu)$ induces a canonical `IsProbabilityMeasure`. -/
instance instIsProbabilityMeasureNonnegToMeasure {μ : Measure X} (p : NonnegProbDensity μ) :
    IsProbabilityMeasure p.toMeasure where
  measure_univ := by
    rw [NonnegProbDensity.toMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal p.integrable
        (Filter.Eventually.of_forall p.nonneg), p.integral_eq_one, ENNReal.ofReal_one]

/-- Every density measure `p.toMeasure` is absolutely continuous with respect to $\mu$. -/
theorem NonnegProbDensity.toMeasure_absolutelyContinuous {μ : Measure X}
    (p : NonnegProbDensity μ) : p.toMeasure ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- If $\mathcal{P}_+(\mu)$ is nonempty, the base measure $\mu$ is nonzero. -/
theorem NonnegProbDensity.measure_ne_zero {μ : Measure X} (p : NonnegProbDensity μ) : μ ≠ 0 := by
  intro hμ
  have h0 : ∫ x, p x ∂μ = 0 := by simp only [hμ, integral_zero_measure]
  linarith [p.integral_eq_one]

/-- A strictly positive $\mu$-integrable probability density $f \in \mathcal{P}(\mu)$, satisfying
$f(x) > 0$ for all $x$ and $\int f \, d\mu = 1$. -/
@[ext]
structure PosProbDensity (μ : Measure X) where
  /-- Underlying strictly positive real-valued density function on the sample space. -/
  toFun : X → ℝ
  /-- Strict pointwise positivity $f(x) > 0$ everywhere on the sample space. -/
  pos' : ∀ x, 0 < toFun x
  /-- Bochner integrability with respect to the base measure $\mu$. -/
  integrable' : Integrable toFun μ
  /-- Unit total mass normalization $\int f \, d\mu = 1$. -/
  integral_eq_one' : ∫ x, toFun x ∂μ = 1

/-- Coercion of a strictly positive probability density to its underlying real-valued function. -/
instance instCoeFunPosProbDensity (μ : Measure X) :
    CoeFun (PosProbDensity μ) (fun _ ↦ X → ℝ) where
  coe := PosProbDensity.toFun

/-- Pointwise strict positivity of a density in $\mathcal{P}(\mu)$. -/
theorem PosProbDensity.pos {μ : Measure X} (p : PosProbDensity μ) (x : X) : 0 < p x :=
  p.pos' x

/-- Pointwise nonnegativity of a density in $\mathcal{P}(\mu)$. -/
theorem PosProbDensity.nonneg {μ : Measure X} (p : PosProbDensity μ) (x : X) : 0 ≤ p x :=
  (p.pos x).le

/-- Pointwise nonvanishing of a density in $\mathcal{P}(\mu)$. -/
theorem PosProbDensity.ne_zero {μ : Measure X} (p : PosProbDensity μ) (x : X) : p x ≠ 0 :=
  (p.pos x).ne'

/-- Integrability of a density in $\mathcal{P}(\mu)$. -/
@[fun_prop]
theorem PosProbDensity.integrable {μ : Measure X} (p : PosProbDensity μ) : Integrable p μ :=
  p.integrable'

/-- Unit integral of a density in $\mathcal{P}(\mu)$. -/
@[simp]
theorem PosProbDensity.integral_eq_one {μ : Measure X} (p : PosProbDensity μ) :
    ∫ x, p x ∂μ = 1 :=
  p.integral_eq_one'

/-- Inclusion $\mathcal{P}(\mu) \hookrightarrow \mathcal{P}_+(\mu)$. -/
@[expose]
def PosProbDensity.toNonneg {μ : Measure X} (p : PosProbDensity μ) : NonnegProbDensity μ where
  toFun := p
  nonneg' := p.nonneg
  integrable' := p.integrable
  integral_eq_one' := p.integral_eq_one

/-- Coercing `p.toNonneg` to `X → ℝ` agrees with coercing `p`. -/
@[simp]
theorem PosProbDensity.coe_toNonneg {μ : Measure X} (p : PosProbDensity μ) :
    (p.toNonneg : X → ℝ) = p := by
  rfl

/-- Pointwise evaluation of `p.toNonneg` equals `p x`. -/
@[simp]
theorem PosProbDensity.toNonneg_apply {μ : Measure X} (p : PosProbDensity μ) (x : X) :
    p.toNonneg x = p x := by
  rfl

/-- Canonical probability measure `μ.withDensity (ENNReal.ofReal ∘ p)` associated to a density
$p \in \mathcal{P}(\mu)$. -/
noncomputable def PosProbDensity.toMeasure {μ : Measure X} (p : PosProbDensity μ) : Measure X :=
  p.toNonneg.toMeasure

/-- Definitional unfolding of `PosProbDensity.toMeasure`. -/
theorem PosProbDensity.toMeasure_def {μ : Measure X} (p : PosProbDensity μ) :
    p.toMeasure = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  rfl

/-- Compatibility between `toNonneg` and `toMeasure`. -/
@[simp]
theorem PosProbDensity.toNonneg_toMeasure {μ : Measure X} (p : PosProbDensity μ) :
    p.toNonneg.toMeasure = p.toMeasure := by
  rfl

/-- Every strictly positive probability density induces a canonical `IsProbabilityMeasure`. -/
instance instIsProbabilityMeasurePosToMeasure {μ : Measure X} (p : PosProbDensity μ) :
    IsProbabilityMeasure p.toMeasure :=
  instIsProbabilityMeasureNonnegToMeasure p.toNonneg

/-- Convex combination $(1 - \lambda) p + \lambda q \in \mathcal{P}(\mu)$ of two strictly positive
probability densities for $\lambda \in [0, 1]$. -/
noncomputable def PosProbDensity.mix {μ : Measure X} (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) : PosProbDensity μ where
  toFun x := (1 - lam) * p x + lam * q x
  pos' x := by
    rcases eq_or_lt_of_le hlam.1 with rfl | h0
    · simpa only [sub_zero, one_mul, zero_mul, add_zero] using p.pos x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlam.2) (p.nonneg x))
        (mul_pos h0 (q.pos x))
  integrable' := (p.integrable.const_mul (1 - lam)).add (q.integrable.const_mul lam)
  integral_eq_one' := by
    rw [integral_add (p.integrable.const_mul _) (q.integrable.const_mul _),
      integral_const_mul, integral_const_mul, p.integral_eq_one, q.integral_eq_one]
    ring

/-- Pointwise evaluation of a convex mixture `p.mix lam hlam q`. -/
@[simp]
theorem PosProbDensity.mix_apply {μ : Measure X} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) (x : X) :
    p.mix lam hlam q x = (1 - lam) * p x + lam * q x := by
  rfl

/-- Reverse absolute continuity $\mu \ll q.\mathrm{toMeasure}$ for any strictly positive density
$q \in \mathcal{P}(\mu)$. -/
theorem PosProbDensity.absolutelyContinuous_of_pos {μ : Measure X} (q : PosProbDensity μ) :
    μ ≪ q.toMeasure := by
  rw [PosProbDensity.toMeasure_def]
  refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
  have hmeas := q.integrable.aemeasurable.ennreal_ofReal.restrict (s := s)
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hmeas] at hqs
  have hae : ∀ᵐ _ ∂μ.restrict s, False := by
    filter_upwards [hqs] with x hx
    exact (ENNReal.ofReal_pos.mpr (q.pos x)).ne' hx
  simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hae

/-- Every $p \in \mathcal{P}_+(\mu)$ has `p.toMeasure` absolutely continuous with respect to
`q.toMeasure` for any $q \in \mathcal{P}(\mu)$. -/
theorem NonnegProbDensity.toMeasure_absolutelyContinuous_pos {μ : Measure X}
    (p : NonnegProbDensity μ) (q : PosProbDensity μ) : p.toMeasure ≪ q.toMeasure :=
  p.toMeasure_absolutelyContinuous.trans q.absolutelyContinuous_of_pos

/-- Expressing `p.toMeasure` as a `withDensity` of `q.toMeasure` with Radon–Nikodym ratio
$p / q$. -/
theorem NonnegProbDensity.toMeasure_eq_withDensity_pos {μ : Measure X}
    (p : NonnegProbDensity μ) (q : PosProbDensity μ) :
    p.toMeasure = q.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (q x)) μ :=
    q.integrable.aemeasurable.ennreal_ofReal
  have hpq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q x)) μ :=
    (p.integrable.aemeasurable.div q.integrable.aemeasurable).ennreal_ofReal
  rw [PosProbDensity.toMeasure_def, NonnegProbDensity.toMeasure_def,
    ← withDensity_mul₀ hq_aem hpq_aem]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (q.nonneg x), mul_div_cancel₀ _ (q.ne_zero x)]

/-- Almost-everywhere Radon–Nikodym derivative `(p.toMeasure.rnDeriv q.toMeasure x).toReal`
equals `p x / q x` under `q.toMeasure`. -/
theorem NonnegProbDensity.rnDeriv_toMeasure_ae_eq {μ : Measure X}
    (p : NonnegProbDensity μ) (q : PosProbDensity μ) :
    (fun x ↦ (p.toMeasure.rnDeriv q.toMeasure x).toReal) =ᵐ[q.toMeasure]
      fun x ↦ p x / q x := by
  have hpq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q x)) q.toMeasure :=
    (p.integrable.aemeasurable.div q.integrable.aemeasurable).ennreal_ofReal.mono_ac
      q.toNonneg.toMeasure_absolutelyContinuous
  have hrn : p.toMeasure.rnDeriv q.toMeasure =ᵐ[q.toMeasure]
      fun x ↦ ENNReal.ofReal (p x / q x) := by
    conv_lhs => rw [p.toMeasure_eq_withDensity_pos q]
    exact Measure.rnDeriv_withDensity₀ q.toMeasure hpq_aem
  filter_upwards [hrn] with x hx
  rw [hx, ENNReal.toReal_ofReal (div_nonneg (p.nonneg x) (q.nonneg x))]

/-- Log-likelihood ratio `llr p.toMeasure q.toMeasure` agrees `p.toMeasure`-a.e. with
`x ↦ log (p x / q x)`. -/
theorem NonnegProbDensity.llr_toMeasure_ae_eq {μ : Measure X}
    (p : NonnegProbDensity μ) (q : PosProbDensity μ) :
    llr p.toMeasure q.toMeasure =ᵐ[p.toMeasure] fun x ↦ Real.log (p x / q x) := by
  have hrn := (p.rnDeriv_toMeasure_ae_eq q).filter_mono
    (p.toMeasure_absolutelyContinuous_pos q).ae_le
  filter_upwards [hrn] with x hx
  rw [llr_def]
  dsimp only
  rw [hx]

/-- Canonical total variation distance `tvDist p.toMeasure q.toMeasure` equals the $L^1(\mu)$
density distance $\int |p(x) - q(x)| \, d\mu(x)$. -/
theorem PosProbDensity.tvDist_toMeasure_eq_integral {μ : Measure X}
    (p q : PosProbDensity μ) :
    tvDist p.toMeasure q.toMeasure = ∫ x, |p x - q x| ∂μ := by
  have hac : p.toMeasure ≪ q.toMeasure := p.toNonneg.toMeasure_absolutelyContinuous_pos q
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac hac]
  have hcongr : (fun x ↦ |1 - (p.toMeasure.rnDeriv q.toMeasure x).toReal|) =ᵐ[q.toMeasure]
      fun x ↦ |1 - p x / q x| := by
    filter_upwards [p.toNonneg.rnDeriv_toMeasure_ae_eq q] with x hx
    rw [← PosProbDensity.toNonneg_toMeasure p, hx, PosProbDensity.toNonneg_apply]
  rw [integral_congr_ae hcongr, PosProbDensity.toMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ q.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (q.nonneg x)]
  have hqx : q x * |1 - p x / q x| = |q x * (1 - p x / q x)| := by
    rw [abs_mul, abs_of_pos (q.pos x)]
  rw [hqx, mul_sub, mul_one, mul_div_cancel₀ _ (q.ne_zero x), abs_sub_comm]

/-- Measure associated to a convex mixture density equals the convex combination of measures. -/
theorem PosProbDensity.mix_toMeasure {μ : Measure X} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) :
    (p.mix lam hlam q).toMeasure =
      ENNReal.ofReal (1 - lam) • p.toMeasure + ENNReal.ofReal lam • q.toMeasure := by
  have hp_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) μ :=
    p.integrable.aemeasurable.ennreal_ofReal
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (q x)) μ :=
    q.integrable.aemeasurable.ennreal_ofReal
  ext s hs
  rw [PosProbDensity.toMeasure_def, PosProbDensity.toMeasure_def, PosProbDensity.toMeasure_def,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul'' _ hp_aem.restrict, ← lintegral_const_mul'' _ hq_aem.restrict,
    ← lintegral_add_left' (hp_aem.restrict.const_mul _)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PosProbDensity.mix_apply, ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr hlam.2) (p.nonneg x)) (mul_nonneg hlam.1 (q.nonneg x)),
    ENNReal.ofReal_mul (sub_nonneg.mpr hlam.2), ENNReal.ofReal_mul hlam.1]

end ProbDensities

section ClassicalDivergences

variable {X : Type*} [MeasurableSpace X]

/-- Canonical `[0, \infty]`-valued Kullback–Leibler divergence $D_{\mathrm{KL}}[p \Vert q]$ between
$p \in \mathcal{P}_+(\mu)$ and $q \in \mathcal{P}(\mu)$, defined via `InformationTheory.klDiv`. -/
noncomputable def klDivergence {μ : Measure X} (p : NonnegProbDensity μ) (q : PosProbDensity μ) :
    ℝ≥0∞ :=
  klDiv p.toMeasure q.toMeasure

/-- Definitional unfolding of `klDivergence`. -/
theorem klDivergence_def {μ : Measure X} (p : NonnegProbDensity μ) (q : PosProbDensity μ) :
    klDivergence p q = klDiv p.toMeasure q.toMeasure := by
  rfl

/-- Self-divergence `klDivergence p.toNonneg p` vanishes. -/
@[simp]
theorem klDivergence_self {μ : Measure X} (p : PosProbDensity μ) :
    klDivergence p.toNonneg p = 0 := by
  rw [klDivergence_def, PosProbDensity.toNonneg_toMeasure, klDiv_self]

/-- Finiteness of `klDivergence p q` is equivalent to $\mu$-integrability of
$x \mapsto p(x) \log(p(x)/q(x))$. -/
theorem klDivergence_ne_top_iff {μ : Measure X} (p : NonnegProbDensity μ)
    (q : PosProbDensity μ) :
    klDivergence p q ≠ ∞ ↔ Integrable (fun x ↦ p x * Real.log (p x / q x)) μ := by
  rw [klDivergence_def, klDiv_ne_top_iff]
  have hac : p.toMeasure ≪ q.toMeasure := p.toMeasure_absolutelyContinuous_pos q
  rw [and_iff_right hac, integrable_congr (p.llr_toMeasure_ae_eq q),
    NonnegProbDensity.toMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' p.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (p.nonneg x)]

/-- When `klDivergence p q ≠ ∞`, its real value equals `densityKLDiv μ p q`. -/
theorem toReal_klDivergence {μ : Measure X} (p : NonnegProbDensity μ) (q : PosProbDensity μ)
    (hfin : klDivergence p q ≠ ∞) :
    (klDivergence p q).toReal = densityKLDiv μ p q := by
  have hac : p.toMeasure ≪ q.toMeasure := p.toMeasure_absolutelyContinuous_pos q
  have hint : Integrable (llr p.toMeasure q.toMeasure) p.toMeasure :=
    (klDiv_ne_top_iff.mp (by rwa [← klDivergence_def])).2
  rw [klDivergence_def, toReal_klDiv hac hint, measureReal_def, measureReal_def,
    measure_univ, measure_univ, ENNReal.toReal_one, add_sub_cancel_right,
    integral_congr_ae (p.llr_toMeasure_ae_eq q), NonnegProbDensity.toMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ p.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), densityKLDiv_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (p.nonneg x)]

/-- Nonnegativity of `densityKLDiv μ p q` (Gibbs' inequality) when `klDivergence p q ≠ ∞`. -/
theorem NonnegProbDensity.densityKLDiv_nonneg {μ : Measure X} (p : NonnegProbDensity μ)
    (q : PosProbDensity μ) (hfin : klDivergence p q ≠ ∞) : 0 ≤ densityKLDiv μ p q := by
  rw [← toReal_klDivergence p q hfin]
  exact ENNReal.toReal_nonneg

private theorem midpoint_mix_toMeasure {μ : Measure X} (p q : PosProbDensity μ)
    (hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1) :
    (p.mix (2⁻¹ : ℝ) hhalf q).toMeasure =
      (2⁻¹ : ℝ≥0) • p.toMeasure + (2⁻¹ : ℝ≥0) • q.toMeasure := by
  rw [p.mix_toMeasure hhalf q]
  have h1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]
  rw [h1, h2]
  rfl

private theorem klDivergence_mix_half_ne_top_left {μ : Measure X} (p q : PosProbDensity μ)
    (hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1) :
    klDivergence p.toNonneg (p.mix (2⁻¹ : ℝ) hhalf q) ≠ ∞ := by
  have hjs_ne_top : jensenShannonDiv p.toMeasure q.toMeasure ≠ ∞ := jensenShannonDiv_ne_top
  rw [jensenShannonDiv_def] at hjs_ne_top
  rw [klDivergence_def, PosProbDensity.toNonneg_toMeasure, midpoint_mix_toMeasure p q hhalf]
  exact fun htop ↦ hjs_ne_top (by rw [htop, ENNReal.mul_top (by norm_num), top_add])

private theorem klDivergence_mix_half_ne_top_right {μ : Measure X} (p q : PosProbDensity μ)
    (hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1) :
    klDivergence q.toNonneg (p.mix (2⁻¹ : ℝ) hhalf q) ≠ ∞ := by
  have hjs_ne_top : jensenShannonDiv p.toMeasure q.toMeasure ≠ ∞ := jensenShannonDiv_ne_top
  rw [jensenShannonDiv_def] at hjs_ne_top
  rw [klDivergence_def, PosProbDensity.toNonneg_toMeasure, midpoint_mix_toMeasure p q hhalf]
  exact fun htop ↦ hjs_ne_top (by rw [htop, ENNReal.mul_top (by norm_num), add_top])

/-- Jensen–Shannon divergence $D_{\mathrm{JS}}[p \Vert q] \in [0, \log 2]$ between two strictly
positive probability densities $p, q \in \mathcal{P}(\mu)$, defined via canonical
`InformationTheory.jensenShannonDiv`. -/
noncomputable def jensenShannonDivergence {μ : Measure X} (p q : PosProbDensity μ) : ℝ :=
  (jensenShannonDiv p.toMeasure q.toMeasure).toReal

/-- Definitional unfolding of `jensenShannonDivergence`. -/
theorem jensenShannonDivergence_def {μ : Measure X} (p q : PosProbDensity μ) :
    jensenShannonDivergence p q =
      (jensenShannonDiv p.toMeasure q.toMeasure).toReal := by
  rfl

/-- Symmetry $D_{\mathrm{JS}}[p \Vert q] = D_{\mathrm{JS}}[q \Vert p]$. -/
theorem jensenShannonDivergence_comm {μ : Measure X} (p q : PosProbDensity μ) :
    jensenShannonDivergence p q = jensenShannonDivergence q p := by
  rw [jensenShannonDivergence_def, jensenShannonDivergence_def, jensenShannonDiv_comm]

/-- Self-divergence `jensenShannonDivergence p p` vanishes. -/
@[simp]
theorem jensenShannonDivergence_self {μ : Measure X} (p : PosProbDensity μ) :
    jensenShannonDivergence p p = 0 := by
  rw [jensenShannonDivergence_def, jensenShannonDiv_self, ENNReal.toReal_zero]

/-- Sharp range bound $0 \le D_{\mathrm{JS}}[p \Vert q] \le \log 2$ for all
$p, q \in \mathcal{P}(\mu)$. -/
theorem jensenShannonDivergence_bounds {μ : Measure X} (p q : PosProbDensity μ) :
    0 ≤ jensenShannonDivergence p q ∧ jensenShannonDivergence p q ≤ Real.log 2 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [jensenShannonDivergence_def, ← ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (jensenShannonDiv_le_ofReal_log_two (μ := p.toMeasure) (ν := q.toMeasure))

/-- Representation of $D_{\mathrm{JS}}[p \Vert q]$ as the average of two `densityKLDiv` values
against the midpoint mixture $(p + q) / 2$. -/
theorem jensenShannonDivergence_eq_half_add_densityKLDiv {μ : Measure X}
    (p q : PosProbDensity μ)
    (hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩) :
    jensenShannonDivergence p q =
      2⁻¹ * (densityKLDiv μ p (p.mix (2⁻¹ : ℝ) hhalf q) +
        densityKLDiv μ q (p.mix (2⁻¹ : ℝ) hhalf q)) := by
  have hmid := midpoint_mix_toMeasure p q hhalf
  have hp_fin : klDivergence p.toNonneg (p.mix (2⁻¹ : ℝ) hhalf q) ≠ ∞ :=
    klDivergence_mix_half_ne_top_left p q hhalf
  have hq_fin : klDivergence q.toNonneg (p.mix (2⁻¹ : ℝ) hhalf q) ≠ ∞ :=
    klDivergence_mix_half_ne_top_right p q hhalf
  have h1_ne_top :
      klDiv p.toMeasure ((2⁻¹ : ℝ≥0) • p.toMeasure + (2⁻¹ : ℝ≥0) • q.toMeasure) ≠ ∞ := by
    simpa only [klDivergence_def, PosProbDensity.toNonneg_toMeasure, hmid] using hp_fin
  have h2_ne_top :
      klDiv q.toMeasure ((2⁻¹ : ℝ≥0) • p.toMeasure + (2⁻¹ : ℝ≥0) • q.toMeasure) ≠ ∞ := by
    simpa only [klDivergence_def, PosProbDensity.toNonneg_toMeasure, hmid] using hq_fin
  rw [jensenShannonDivergence_def, jensenShannonDiv_def,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h1_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h2_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← hmid, ← PosProbDensity.toNonneg_toMeasure p,
    ← klDivergence_def, ← PosProbDensity.toNonneg_toMeasure q, ← klDivergence_def,
    toReal_klDivergence _ _ hp_fin, toReal_klDivergence _ _ hq_fin]
  have hc : (((2⁻¹ : ℝ≥0) : ℝ≥0∞)).toReal = (2⁻¹ : ℝ) := by norm_num
  rw [hc, PosProbDensity.coe_toNonneg, PosProbDensity.coe_toNonneg]
  ring

/-- Single-integral formula for $D_{\mathrm{JS}}[p \Vert q]$. -/
theorem jensenShannonDivergence_eq_integral {μ : Measure X} (p q : PosProbDensity μ) :
    jensenShannonDivergence p q =
      2⁻¹ * ∫ x, (p x * Real.log (2 * p x / (p x + q x)) +
        q x * Real.log (2 * q x / (p x + q x))) ∂μ := by
  have hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let m := p.mix (2⁻¹ : ℝ) hhalf q
  have hp_int : Integrable (fun x ↦ p x * Real.log (p x / m x)) μ :=
    (klDivergence_ne_top_iff p.toNonneg m).mp (klDivergence_mix_half_ne_top_left p q hhalf)
  have hq_int : Integrable (fun x ↦ q x * Real.log (q x / m x)) μ :=
    (klDivergence_ne_top_iff q.toNonneg m).mp (klDivergence_mix_half_ne_top_right p q hhalf)
  rw [jensenShannonDivergence_eq_half_add_densityKLDiv p q hhalf, densityKLDiv_def,
    densityKLDiv_def, ← integral_add hp_int hq_int]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hmx : m x = (p x + q x) / 2 := by
    rw [PosProbDensity.mix_apply]
    ring
  rw [hmx, div_div_eq_mul_div, mul_comm (p x) 2, div_div_eq_mul_div, mul_comm (q x) 2]

/-- Jeffreys divergence $D_{\mathrm{J}}[p \Vert q] = D_{\mathrm{KL}}[p \Vert q] +
D_{\mathrm{KL}}[q \Vert p] \in [0, \infty]$ between $p, q \in \mathcal{P}(\mu)$, defined via
`InformationTheory.jeffreysDiv`. -/
noncomputable def jeffreysDivergence {μ : Measure X} (p q : PosProbDensity μ) : ℝ≥0∞ :=
  jeffreysDiv p.toMeasure q.toMeasure

/-- Definitional unfolding of `jeffreysDivergence`. -/
theorem jeffreysDivergence_def {μ : Measure X} (p q : PosProbDensity μ) :
    jeffreysDivergence p q = jeffreysDiv p.toMeasure q.toMeasure := by
  rfl

/-- Additive decomposition $D_{\mathrm{J}}[p \Vert q] = D_{\mathrm{KL}}[p \Vert q] +
D_{\mathrm{KL}}[q \Vert p]$. -/
theorem jeffreysDivergence_eq_add {μ : Measure X} (p q : PosProbDensity μ) :
    jeffreysDivergence p q = klDivergence p.toNonneg q + klDivergence q.toNonneg p := by
  rw [jeffreysDivergence_def, jeffreysDiv_def, klDivergence_def, klDivergence_def,
    PosProbDensity.toNonneg_toMeasure, PosProbDensity.toNonneg_toMeasure]

/-- Symmetry $D_{\mathrm{J}}[p \Vert q] = D_{\mathrm{J}}[q \Vert p]$. -/
theorem jeffreysDivergence_comm {μ : Measure X} (p q : PosProbDensity μ) :
    jeffreysDivergence p q = jeffreysDivergence q p := by
  rw [jeffreysDivergence_def, jeffreysDivergence_def, jeffreysDiv_comm]

/-- Skew divergence $D_{\mathrm{S}}^{(\lambda)}[p \Vert q] =
D_{\mathrm{KL}}[p \Vert (1-\lambda)p + \lambda q]$ for $\lambda \in [0, 1]$. -/
noncomputable def skewDivergence {μ : Measure X} (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) : ℝ≥0∞ :=
  klDivergence p.toNonneg (p.mix lam hlam q)

/-- Definitional unfolding of `skewDivergence`. -/
theorem skewDivergence_def {μ : Measure X} (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) :
    skewDivergence lam hlam p q = klDivergence p.toNonneg (p.mix lam hlam q) := by
  rfl

/-- Self-divergence `skewDivergence lam hlam p p` vanishes. -/
@[simp]
theorem skewDivergence_self {μ : Measure X} (lam : ℝ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p : PosProbDensity μ) :
    skewDivergence lam hlam p p = 0 := by
  have hmix : p.mix lam hlam p = p := by
    ext x
    rw [PosProbDensity.mix_apply]
    ring
  rw [skewDivergence_def, hmix, klDivergence_self]

/-- Real integral form $\int p \log(p / ((1-\lambda)p + \lambda q)) \, d\mu$ of the skew
divergence, defined as `densityKLDiv μ p (fun x ↦ (1 - lam) * p x + lam * q x)`. -/
noncomputable def skewIntegral (μ : Measure X) (lam : ℝ) (p q : X → ℝ) : ℝ :=
  densityKLDiv μ p (fun x ↦ (1 - lam) * p x + lam * q x)

/-- Definitional unfolding of `skewIntegral` as a Bochner integral. -/
theorem skewIntegral_def (μ : Measure X) (lam : ℝ) (p q : X → ℝ) :
    skewIntegral μ lam p q = ∫ x, p x * Real.log (p x / ((1 - lam) * p x + lam * q x)) ∂μ := by
  rw [skewIntegral, densityKLDiv_def]

/-- Characterization of `skewIntegral` in terms of `densityKLDiv`. -/
theorem skewIntegral_eq_densityKLDiv (μ : Measure X) (lam : ℝ) (p q : X → ℝ) :
    skewIntegral μ lam p q = densityKLDiv μ p (fun x ↦ (1 - lam) * p x + lam * q x) := by
  rfl

/-- Self-divergence `skewIntegral μ lam p p` vanishes for any `lam : ℝ`. -/
@[simp]
theorem skewIntegral_self (μ : Measure X) (lam : ℝ) (p : X → ℝ) :
    skewIntegral μ lam p p = 0 := by
  rw [skewIntegral_def]
  have h : (fun x ↦ p x * Real.log (p x / ((1 - lam) * p x + lam * p x))) = fun _ ↦ 0 := by
    ext x
    rw [show (1 - lam) * p x + lam * p x = p x by ring]
    by_cases hx : p x = 0
    · simp only [hx, zero_mul]
    · simp only [div_self hx, Real.log_one, mul_zero]
  rw [h, integral_zero]

end ClassicalDivergences

section DiscreteDensities

/-- Concrete strictly positive probability density on `Bool` under counting measure with weight
$w \in (0, 1)$ on `true` and $1 - w$ on `false`. -/
noncomputable def boolPosDensity (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    PosProbDensity (Measure.count : Measure Bool) where
  toFun b := if b then w else 1 - w
  pos' b := by
    cases b
    · exact sub_pos.mpr hw1
    · exact hw0
  integrable' := Integrable.of_finite
  integral_eq_one' := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul, add_sub_cancel]

/-- Pointwise evaluation of `boolPosDensity`. -/
@[simp]
theorem boolPosDensity_apply {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (b : Bool) :
    boolPosDensity w hw0 hw1 b = if b then w else 1 - w := by
  rfl

/-- Concrete strictly positive probability density on `Fin n` under counting measure given by any
positive weight vector $w$ summing to $1$. -/
noncomputable def finPosDensity {n : ℕ} (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) : PosProbDensity (Measure.count : Measure (Fin n)) where
  toFun := w
  pos' := hw_pos
  integrable' := Integrable.of_finite
  integral_eq_one' := by
    rw [integral_fintype Integrable.of_finite]
    simpa only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      using hw_sum

/-- Pointwise evaluation of `finPosDensity`. -/
@[simp]
theorem finPosDensity_apply {n : ℕ} {w : Fin n → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (i : Fin n) :
    finPosDensity w hw_pos hw_sum i = w i := by
  rfl

private theorem integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f true + f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private theorem posProbDensity_toMeasure_ne_of_true_ne
    {p q : PosProbDensity (Measure.count : Measure Bool)} (hne : p true ≠ q true) :
    p.toMeasure ≠ q.toMeasure := by
  intro heq
  have hf := congrArg (fun m : Measure Bool ↦ m {true}) heq
  rw [PosProbDensity.toMeasure_def, PosProbDensity.toMeasure_def,
    withDensity_apply _ (measurableSet_singleton true),
    withDensity_apply _ (measurableSet_singleton true),
    lintegral_singleton, lintegral_singleton, Measure.count_singleton, mul_one, mul_one] at hf
  have hneq : ENNReal.ofReal (p true) ≠ ENNReal.ofReal (q true) := by
    rwa [ne_eq, ENNReal.ofReal_eq_ofReal_iff (p.nonneg _) (q.nonneg _)]
  exact hneq hf

/-- Non-vacuity witness of a density in $\mathcal{P}_+(\mathrm{count})$ on `Bool` that vanishes at
`false`. -/
theorem exists_boolNonnegDensity_zero :
    ∃ p : NonnegProbDensity (Measure.count : Measure Bool), p false = 0 ∧ p true = 1 := by
  refine ⟨⟨fun b ↦ if b then 1 else 0, fun b ↦ by cases b <;> norm_num,
    Integrable.of_finite, ?_⟩, rfl, rfl⟩
  rw [integral_count_bool]
  norm_num

/-- Non-vacuity and separation witness on `Bool` showing strictly positive and finite values of
`klDivergence`, `densityKLDiv`, `jensenShannonDivergence` (strictly below `log 2`),
`jeffreysDivergence`, and `skewDivergence`. -/
theorem exists_boolPosDensity_divergences_pos :
    ∃ p q : PosProbDensity (Measure.count : Measure Bool),
      0 < klDivergence p.toNonneg q ∧ klDivergence p.toNonneg q < ∞ ∧
      0 < densityKLDiv (Measure.count : Measure Bool) p q ∧
      0 < jensenShannonDivergence p q ∧ jensenShannonDivergence p q < Real.log 2 ∧
      0 < jeffreysDivergence p q ∧ jeffreysDivergence p q < ∞ ∧
      0 < skewDivergence (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩ p q := by
  let p := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  have hpq_ne : p.toMeasure ≠ q.toMeasure := by
    refine posProbDensity_toMeasure_ne_of_true_ne ?_
    simp only [p, q, boolPosDensity_apply, ↓reduceIte]
    norm_num
  have hkl_pos : 0 < klDivergence p.toNonneg q := by
    rw [pos_iff_ne_zero, klDivergence_def, PosProbDensity.toNonneg_toMeasure, ne_eq,
      klDiv_eq_zero_iff]
    exact hpq_ne
  have hkl_ne_top : klDivergence p.toNonneg q ≠ ∞ :=
    (klDivergence_ne_top_iff p.toNonneg q).mpr Integrable.of_finite
  have hkl_qp_ne_top : klDivergence q.toNonneg p ≠ ∞ :=
    (klDivergence_ne_top_iff q.toNonneg p).mpr Integrable.of_finite
  have hd_pos : 0 < densityKLDiv (Measure.count : Measure Bool) p q := by
    rw [← PosProbDensity.coe_toNonneg p, ← toReal_klDivergence p.toNonneg q hkl_ne_top]
    exact ENNReal.toReal_pos hkl_pos.ne' hkl_ne_top
  have hjs_pos : 0 < jensenShannonDivergence p q := by
    rw [jensenShannonDivergence_def]
    refine ENNReal.toReal_pos ?_ jensenShannonDiv_ne_top
    rw [ne_eq, jensenShannonDiv_eq_zero_iff]
    exact hpq_ne
  have hjs_lt_log2 : jensenShannonDivergence p q < Real.log 2 := by
    have hval : jensenShannonDivergence p q =
        2⁻¹ * (2⁻¹ * Real.log (4 / 3) + 4⁻¹ * Real.log (2 / 3) +
          2⁻¹ * Real.log (4 / 5) + 3 / 4 * Real.log (6 / 5)) := by
      rw [jensenShannonDivergence_eq_integral, integral_count_bool]
      simp only [p, q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
      norm_num
      ring
    have hlog_43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hlog_23 : Real.log (2 / 3 : ℝ) ≤ -(1 / 3) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have hlog_45 : Real.log (4 / 5 : ℝ) ≤ -(1 / 5) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have hlog_65 : Real.log (6 / 5 : ℝ) ≤ 1 / 5 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      linarith
    rw [hval]
    nlinarith
  have hj_pos : 0 < jeffreysDivergence p q := by
    rw [jeffreysDivergence_eq_add]
    exact lt_of_lt_of_le hkl_pos le_self_add
  have hj_lt_top : jeffreysDivergence p q < ∞ := by
    rw [jeffreysDivergence_eq_add, lt_top_iff_ne_top]
    exact ENNReal.add_ne_top.mpr ⟨hkl_ne_top, hkl_qp_ne_top⟩
  let hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hskew_pos : 0 < skewDivergence (2⁻¹ : ℝ) hhalf p q := by
    rw [pos_iff_ne_zero, skewDivergence_def, klDivergence_def, PosProbDensity.toNonneg_toMeasure,
      ne_eq, klDiv_eq_zero_iff]
    refine posProbDensity_toMeasure_ne_of_true_ne ?_
    simp only [p, q, PosProbDensity.mix_apply, boolPosDensity_apply, ↓reduceIte]
    norm_num
  exact ⟨p, q, hkl_pos, hkl_ne_top.lt_top, hd_pos, hjs_pos, hjs_lt_log2, hj_pos, hj_lt_top,
    hskew_pos⟩

end DiscreteDensities

end PaperLib.InformationTheory
