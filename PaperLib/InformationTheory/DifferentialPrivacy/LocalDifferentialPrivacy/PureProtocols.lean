module

public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# Pure Local Differential Privacy Protocols and Frequency Estimation

This module formalizes the Wang--Blocki--Li--Jha abstraction of pure local differential privacy
(LDP) protocols, unbiased frequency estimators and exact variances, and canonical protocols:

1. **Pure LDP protocols and support operators**: basis-indexed pure LDP protocols
   `PaperLib.InformationTheory.BasisPureLDPProtocol` with encoding $A_e : X \to U$, perturbation
   kernel $\mathbf{A}_p : U \to Y \to \mathbb{R}$, support map $S : Y \to \mathcal{P}(B)$, and
   item-to-basis embedding $\iota : X \to \mathcal{P}(B)$ calibrated to $0 \le p < q \le 1$;
   canonical singleton-basis protocols `PaperLib.InformationTheory.PureLDPProtocol` and
   `PaperLib.InformationTheory.PureLDPProtocol.toBasis`; combined randomizers, output measures, and
   support indicators.
2. **Bernoulli indicator laws and unbiased frequency estimation**: exact Bernoulli law
   `PaperLib.InformationTheory.BasisPureLDPProtocol.hasLaw_supportIndicator`, expectation, and
   variance of $\mathbb{S}_b(Y)$; unbiasedness
   `PaperLib.InformationTheory.BasisPureLDPProtocol.integral_freqEstimator` and
   `PaperLib.InformationTheory.BasisPureLDPProtocol.integral_normFreqEstimator`; and exact variance
   `PaperLib.InformationTheory.BasisPureLDPProtocol.variance_freqEstimator`.
3. **Symmetric randomized response and $d$-ary direct encoding**: Warner's binary protocol
   `PaperLib.InformationTheory.symmetricRRProtocol` and $d$-ary generalized randomized response
   `PaperLib.InformationTheory.directEncodingProtocol`, with pure $\varepsilon$-LDP and exact
   variances.
4. **Unary encoding (SUE and OUE)**: `PaperLib.InformationTheory.unaryEncodingProtocol` on
   $X \to \mathrm{Bool}$, Markov kernel validity, mutual independence of coordinate support
   indicators `PaperLib.InformationTheory.iIndepFun_unaryEncoding_supportIndicator`, pure
   $\varepsilon$-LDP `PaperLib.InformationTheory.isPureLocalDP_unaryEncoding`, and SUE/OUE
   specializations `PaperLib.InformationTheory.sueProtocol` and
   `PaperLib.InformationTheory.oueProtocol`.
5. **Multi-feature product pure LDP protocols**:
   `PaperLib.InformationTheory.productPureLDPProtocol` over a disjoint-union feature basis
   $\Sigma k, X_k$, support factorization, marginal unbiasedness and variance, cross-feature
   independence `PaperLib.InformationTheory.indepFun_freqEstimator_productPureLDPProtocol` and zero
   covariance, additive LDP composition, and product Unary Encoding indicator independence
   `PaperLib.InformationTheory.iIndepFun_productUnaryEncoding_supportIndicator`.

## Main definitions

- `PaperLib.InformationTheory.BasisPureLDPProtocol`,
  `PaperLib.InformationTheory.PureLDPProtocol`,
  `PaperLib.InformationTheory.PureLDPProtocol.toBasis`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.combinedKernel`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.toMeasure`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.supportIndicator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.supportBool`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.trueBasisCount`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.freqEstimator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.normFreqEstimator`: pure LDP protocol
  structures, combined kernels, output measures, support indicator operators, and frequency
  estimators.
- `PaperLib.InformationTheory.symmetricRRProtocol`,
  `PaperLib.InformationTheory.directEncodingProtocol`,
  `PaperLib.InformationTheory.unaryEncodingProtocol`, `PaperLib.InformationTheory.sueProtocol`,
  `PaperLib.InformationTheory.oueProtocol`, `PaperLib.InformationTheory.productPureLDPProtocol`:
  symmetric binary randomized response, $d$-ary direct encoding, Unary Encoding (SUE/OUE), and
  multi-feature product pure LDP protocols.

## Main results

- `PaperLib.InformationTheory.isDiscreteMarkovKernel_combinedKernel`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.hasLaw_supportIndicator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.integral_supportIndicator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.variance_supportIndicator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.integral_freqEstimator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.integral_normFreqEstimator`,
  `PaperLib.InformationTheory.BasisPureLDPProtocol.variance_freqEstimator`: Markov kernel validity,
  Bernoulli support-indicator laws, unbiased frequency estimation, and exact variance formula.
- `PaperLib.InformationTheory.isPureLocalDP_symmetricRR`,
  `PaperLib.InformationTheory.variance_freqEstimator_symmetricRR`,
  `PaperLib.InformationTheory.isPureLocalDP_directEncoding`,
  `PaperLib.InformationTheory.variance_freqEstimator_directEncoding`: pure $\varepsilon$-LDP
  bounds and exact variances for symmetric randomized response and $d$-ary direct encoding.
- `PaperLib.InformationTheory.isDiscreteMarkovKernel_unaryEncoding`,
  `PaperLib.InformationTheory.iIndepFun_unaryEncoding_supportIndicator`,
  `PaperLib.InformationTheory.isPureLocalDP_unaryEncoding`,
  `PaperLib.InformationTheory.isPureLocalDP_sue`,
  `PaperLib.InformationTheory.variance_freqEstimator_sue`,
  `PaperLib.InformationTheory.isPureLocalDP_oue`,
  `PaperLib.InformationTheory.variance_freqEstimator_oue`: Unary Encoding, coordinate support
  independence, pure $\varepsilon$-LDP guarantee, and SUE/OUE specializations.
- `PaperLib.InformationTheory.supportIndicator_productPureLDPProtocol`,
  `PaperLib.InformationTheory.integral_freqEstimator_productPureLDPProtocol`,
  `PaperLib.InformationTheory.variance_freqEstimator_productPureLDPProtocol`,
  `PaperLib.InformationTheory.indepFun_freqEstimator_productPureLDPProtocol`,
  `PaperLib.InformationTheory.covariance_freqEstimator_productPureLDPProtocol`,
  `PaperLib.InformationTheory.isPureLocalDP_productPureLDPProtocol`,
  `PaperLib.InformationTheory.isLocalDP_productPureLDPProtocol`,
  `PaperLib.InformationTheory.iIndepFun_productUnaryEncoding_supportIndicator`: marginal estimators,
  cross-feature independence, additive privacy composition, and product Unary Encoding indicator
  independence.

## References

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax Optimal Procedures for Locally Private
  Estimation*, J. Amer. Statist. Assoc. **113** (2018), no. 521, 182–201,
  `doi:10.1080/01621459.2017.1389735`.
- S. L. Warner, *Randomized Response: A Survey Technique for Eliminating Evasive Answer Bias*,
  J. Amer. Statist. Assoc. **60** (1965), no. 309, 63–69,
  `doi:10.1080/01621459.1965.10480775`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, 2021, ISBN `978-3-030-61871-1`,
  `doi:10.1007/978-3-030-61871-1`.
* Thomas Carette, *A normal approximation for joint frequency estimatation under Local
  Differential Privacy*, arXiv:2205.11121 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open _root_.InformationTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.InformationTheory

/-! ### Pure LDP protocols and support operators -/

section PureProtocolDefs

/-- Wang--Blocki--Li--Jha basis-indexed pure LDP protocol on record domain `X`, intermediate
encoding space `U`, finite output space `Y`, and target basis `B`, equipped with an item-to-basis
embedding $\iota : X \to \mathcal{P}(B)$ and two-level support inclusion probabilities
$0 \le p < q \le 1$. -/
structure BasisPureLDPProtocol (X U Y B : Type*) [Fintype Y] where
  /-- Deterministic encoding map $A_e : X \to U$. -/
  encode : X → U
  /-- Perturbation discrete Markov transition kernel $\mathbf{A}_p : U \to Y \to \mathbb{R}$. -/
  perturb : U → Y → ℝ
  /-- Decoding support map $S : Y \to \mathcal{P}(B)$. -/
  support : Y → Set B
  /-- Item-to-basis embedding $\iota : X \to \mathcal{P}(B)$. -/
  basisEmbed : X → Set B
  /-- False-positive support inclusion probability $p \in [0, 1]$. -/
  p : ℝ
  /-- True-positive support inclusion probability $q \in [0, 1]$. -/
  q : ℝ
  /-- Nonnegativity $0 \le p$. -/
  p_nonneg : 0 ≤ p
  /-- Strict ordering $p < q$. -/
  p_lt_q : p < q
  /-- Upper bound $q \le 1$. -/
  q_le_one : q ≤ 1
  /-- Markov kernel validity of the perturbation kernel $\mathbf{A}_p$. -/
  isKernel : IsDiscreteMarkovKernel perturb
  /-- Two-level support inclusion probability condition across matching and non-matching basis
  elements. -/
  support_prob : ∀ x : X, ∀ b : B,
    by classical exact
      (∑ y : Y, if b ∈ support y then perturb (encode x) y else 0) =
        if b ∈ basisEmbed x then q else p

/-- Canonical singleton-basis Wang--Blocki--Li--Jha pure LDP protocol on record domain `X`,
intermediate encoding space `U`, and finite output space `Y` with two-level support probabilities
$0 \le p < q \le 1$. -/
structure PureLDPProtocol (X U Y : Type*) [Fintype Y] where
  /-- Deterministic encoding map $A_e : X \to U$. -/
  encode : X → U
  /-- Perturbation discrete Markov transition kernel $\mathbf{A}_p : U \to Y \to \mathbb{R}$. -/
  perturb : U → Y → ℝ
  /-- Decoding support map $S : Y \to \mathcal{P}(X)$. -/
  support : Y → Set X
  /-- False-positive support inclusion probability $p \in [0, 1]$. -/
  p : ℝ
  /-- True-positive support inclusion probability $q \in [0, 1]$. -/
  q : ℝ
  /-- Nonnegativity $0 \le p$. -/
  p_nonneg : 0 ≤ p
  /-- Strict ordering $p < q$. -/
  p_lt_q : p < q
  /-- Upper bound $q \le 1$. -/
  q_le_one : q ≤ 1
  /-- Markov kernel validity of the perturbation kernel $\mathbf{A}_p$. -/
  isKernel : IsDiscreteMarkovKernel perturb
  /-- Canonical singleton-basis support inclusion probability condition. -/
  support_prob : ∀ x x' : X,
    by classical exact
      (∑ y : Y, if x ∈ support y then perturb (encode x') y else 0) =
        if x = x' then q else p

/-- Embed a canonical `PureLDPProtocol` on `X` into a `BasisPureLDPProtocol` with target basis
$B = X$ and singleton embedding $\iota(x) = \{x\}$. -/
@[expose]
def PureLDPProtocol.toBasis {X U Y : Type*} [Fintype Y]
    (P : PureLDPProtocol X U Y) : BasisPureLDPProtocol X U Y X where
  encode := P.encode
  perturb := P.perturb
  support := P.support
  basisEmbed := fun x ↦ {x}
  p := P.p
  q := P.q
  p_nonneg := P.p_nonneg
  p_lt_q := P.p_lt_q
  q_le_one := P.q_le_one
  isKernel := P.isKernel
  support_prob := fun x' x ↦ by classical simpa [Set.mem_singleton_iff] using P.support_prob x x'

variable {X U Y B : Type*} [Fintype Y]

/-- False-positive parameter $p$ bundled as an element of `unitInterval`. -/
@[expose]
def BasisPureLDPProtocol.pUnit (P : BasisPureLDPProtocol X U Y B) : unitInterval :=
  ⟨P.p, P.p_nonneg, P.p_lt_q.le.trans P.q_le_one⟩

/-- Real coercion of `BasisPureLDPProtocol.pUnit`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.coe_pUnit (P : BasisPureLDPProtocol X U Y B) : (P.pUnit : ℝ) = P.p := rfl

/-- True-positive parameter $q$ bundled as an element of `unitInterval`. -/
@[expose]
def BasisPureLDPProtocol.qUnit (P : BasisPureLDPProtocol X U Y B) : unitInterval :=
  ⟨P.q, P.p_nonneg.trans P.p_lt_q.le, P.q_le_one⟩

/-- Real coercion of `BasisPureLDPProtocol.qUnit`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.coe_qUnit (P : BasisPureLDPProtocol X U Y B) : (P.qUnit : ℝ) = P.q := rfl

/-- Combined local randomizer kernel $\mathbf{A}(x, y) := \mathbf{A}_p(A_e(x), y)$ of a
basis-indexed pure LDP protocol. -/
@[expose]
def BasisPureLDPProtocol.combinedKernel (P : BasisPureLDPProtocol X U Y B) (x : X) (y : Y) : ℝ :=
  P.perturb (P.encode x) y

/-- Pointwise evaluation of `BasisPureLDPProtocol.combinedKernel`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.combinedKernel_apply (P : BasisPureLDPProtocol X U Y B)
    (x : X) (y : Y) : P.combinedKernel x y = P.perturb (P.encode x) y := rfl

/-- The combined local randomizer $\mathbf{A}(x, y) = \mathbf{A}_p(A_e(x), y)$ of any basis-indexed
pure LDP protocol is a discrete Markov transition kernel. -/
theorem isDiscreteMarkovKernel_combinedKernel (P : BasisPureLDPProtocol X U Y B) :
    IsDiscreteMarkovKernel P.combinedKernel :=
  fun x ↦ P.isKernel (P.encode x)

/-- Probability measure on `Y` induced by `P.combinedKernel x` for input $x \in X$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.toMeasure [MeasurableSpace Y]
    (P : BasisPureLDPProtocol X U Y B) (x : X) : Measure Y :=
  (isDiscreteMarkovKernel_combinedKernel P).toMeasure x

/-- Unfolding formula for `BasisPureLDPProtocol.toMeasure`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.toMeasure_apply [MeasurableSpace Y]
    (P : BasisPureLDPProtocol X U Y B) (x : X) :
    P.toMeasure x = (isDiscreteMarkovKernel_combinedKernel P).toMeasure x := rfl

/-- Every output distribution `P.toMeasure x` is a probability measure. -/
instance BasisPureLDPProtocol.toMeasure_isProbabilityMeasure [MeasurableSpace Y]
    (P : BasisPureLDPProtocol X U Y B) (x : X) : IsProbabilityMeasure (P.toMeasure x) := by
  rw [P.toMeasure_apply]; infer_instance

/-- Real-valued support indicator $\mathbb{S}_b(y) = \mathbf{1}_{b \in S(y)} \in \{0, 1\}$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.supportIndicator (P : BasisPureLDPProtocol X U Y B)
    (b : B) (y : Y) : ℝ := by classical exact if b ∈ P.support y then 1 else 0

/-- Evaluation of `BasisPureLDPProtocol.supportIndicator` when $b \in S(y)$. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.supportIndicator_of_mem (P : BasisPureLDPProtocol X U Y B)
    {b : B} {y : Y} (hb : b ∈ P.support y) : P.supportIndicator b y = 1 := by
  classical simp [supportIndicator, hb]

/-- Evaluation of `BasisPureLDPProtocol.supportIndicator` when $b \notin S(y)$. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.supportIndicator_of_notMem (P : BasisPureLDPProtocol X U Y B)
    {b : B} {y : Y} (hb : b ∉ P.support y) : P.supportIndicator b y = 0 := by
  classical simp [supportIndicator, hb]

/-- Boolean-valued support indicator $\mathbb{S}_b(y) \in \mathrm{Bool}$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.supportBool (P : BasisPureLDPProtocol X U Y B)
    (b : B) (y : Y) : Bool := by classical exact decide (b ∈ P.support y)

/-- Characterization of `BasisPureLDPProtocol.supportBool b y = true`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.supportBool_eq_true_iff (P : BasisPureLDPProtocol X U Y B)
    (b : B) (y : Y) : P.supportBool b y = true ↔ b ∈ P.support y := by
  classical simp [supportBool]

/-- Characterization of `BasisPureLDPProtocol.supportBool b y = false`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.supportBool_eq_false_iff (P : BasisPureLDPProtocol X U Y B)
    (b : B) (y : Y) : P.supportBool b y = false ↔ b ∉ P.support y := by
  classical simp [supportBool]

/-- Combined local randomizer kernel $\mathbf{A}(x, y) := \mathbf{A}_p(A_e(x), y)$ of a canonical
`PureLDPProtocol`. -/
@[expose]
def PureLDPProtocol.combinedKernel (P : PureLDPProtocol X U Y) (x : X) (y : Y) : ℝ :=
  P.toBasis.combinedKernel x y

/-- Pointwise evaluation of `PureLDPProtocol.combinedKernel`. -/
@[simp, grind =]
lemma PureLDPProtocol.combinedKernel_apply (P : PureLDPProtocol X U Y) (x : X) (y : Y) :
    P.combinedKernel x y = P.perturb (P.encode x) y := rfl

/-- Probability measure on `Y` induced by `P.combinedKernel x` for a canonical `PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.toMeasure [MeasurableSpace Y]
    (P : PureLDPProtocol X U Y) (x : X) : Measure Y := P.toBasis.toMeasure x

/-- Pointwise evaluation of `PureLDPProtocol.toMeasure`. -/
@[simp, grind =]
lemma PureLDPProtocol.toMeasure_apply [MeasurableSpace Y]
    (P : PureLDPProtocol X U Y) (x : X) : P.toMeasure x = P.toBasis.toMeasure x := rfl

/-- Every output distribution `P.toMeasure x` of a canonical `PureLDPProtocol` is a probability
measure. -/
instance PureLDPProtocol.toMeasure_isProbabilityMeasure [MeasurableSpace Y]
    (P : PureLDPProtocol X U Y) (x : X) : IsProbabilityMeasure (P.toMeasure x) := by
  rw [P.toMeasure_apply]; infer_instance

/-- Real-valued support indicator $\mathbb{S}_x(y) = \mathbf{1}_{x \in S(y)} \in \{0, 1\}$ for a
canonical `PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.supportIndicator (P : PureLDPProtocol X U Y)
    (x : X) (y : Y) : ℝ := P.toBasis.supportIndicator x y

/-- Pointwise evaluation of `PureLDPProtocol.supportIndicator`. -/
@[simp, grind =]
lemma PureLDPProtocol.supportIndicator_apply (P : PureLDPProtocol X U Y) (x : X) (y : Y) :
    P.supportIndicator x y = P.toBasis.supportIndicator x y := rfl

/-- Boolean-valued support indicator $\mathbb{S}_x(y) \in \mathrm{Bool}$ for a canonical
`PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.supportBool (P : PureLDPProtocol X U Y)
    (x : X) (y : Y) : Bool := P.toBasis.supportBool x y

/-- Pointwise evaluation of `PureLDPProtocol.supportBool`. -/
@[simp, grind =]
lemma PureLDPProtocol.supportBool_apply (P : PureLDPProtocol X U Y) (x : X) (y : Y) :
    P.supportBool x y = P.toBasis.supportBool x y := rfl

end PureProtocolDefs

/-! ### Bernoulli support-indicator laws and unbiased frequency estimator -/

section UnbiasedEstimator

variable {X U Y B : Type*} [Fintype Y]

/-- Under `P.toMeasure x`, the support indicator `P.supportIndicator b` follows
$\mathrm{Bernoulli}(q)$ when $b \in \iota(x)$ and $\mathrm{Bernoulli}(p)$ when $b \notin \iota(x)$.
-/
theorem BasisPureLDPProtocol.hasLaw_supportIndicator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B) (x : X) (b : B) :
    HasLaw (P.supportIndicator b)
      (bernoulliMeasure (1 : ℝ) 0
        (by classical exact if b ∈ P.basisEmbed x then P.qUnit else P.pUnit))
      (P.toMeasure x) := by
  classical
  let r : unitInterval := if b ∈ P.basisEmbed x then P.qUnit else P.pUnit
  refine ⟨(measurable_of_finite (P.supportIndicator b)).aemeasurable, ?_⟩
  have hr_val : (r : ℝ) = if b ∈ P.basisEmbed x then P.q else P.p := by
    by_cases h : b ∈ P.basisEmbed x <;> simp [r, h]
  have hmem : (P.toMeasure x) {y : Y | b ∈ P.support y} = ENNReal.ofReal (r : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.toMeasure x) _), ← measureReal_def,
      P.toMeasure_apply, (isDiscreteMarkovKernel_combinedKernel P).measureReal_toMeasure_eq_sum]
    have hsum :
        (∑ y : Y, ({y : Y | b ∈ P.support y}).indicator (P.combinedKernel x) y) =
          ∑ y : Y, if b ∈ P.support y then P.perturb (P.encode x) y else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : b ∈ P.support y <;> simp [hy]
    rw [hsum, P.support_prob x b, hr_val]
  have hcompl :
      (P.toMeasure x) {y : Y | b ∉ P.support y} = 1 - ENNReal.ofReal (r : ℝ) := by
    have hset : {y : Y | b ∉ P.support y} = ({y : Y | b ∈ P.support y})ᶜ := rfl
    rw [hset, prob_compl_eq_one_sub MeasurableSet.of_discrete, hmem]
  have hcoe : ENNReal.ofReal (r : ℝ) = ((unitInterval.toNNReal r : ℝ≥0) : ℝ≥0∞) := by
    rw [← unitInterval.coe_toNNReal r, ENNReal.ofReal_coe_nnreal]
  have hcoe_symm :
      1 - ENNReal.ofReal (r : ℝ) = ((unitInterval.toNNReal (σ r) : ℝ≥0) : ℝ≥0∞) := by
    rw [← @ENNReal.ofReal_coe_nnreal (unitInterval.toNNReal (σ r)), unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, ENNReal.ofReal_sub 1 r.property.1, ENNReal.ofReal_one]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_finite (P.supportIndicator b)) hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : P.supportIndicator b ⁻¹' s = Set.univ := by
      ext y; by_cases hy : b ∈ P.support y <;> simp [hy, h1, h0]
    rw [hpre, measure_univ, bernoulliMeasure_apply_of_mem_of_mem r hs h1 h0]
  · have hpre : P.supportIndicator b ⁻¹' s = {y : Y | b ∈ P.support y} := by
      ext y; by_cases hy : b ∈ P.support y <;> simp [hy, h1, h0]
    rw [hpre, hmem, bernoulliMeasure_apply_of_mem_of_notMem r hs h1 h0, hcoe]
  · have hpre : P.supportIndicator b ⁻¹' s = {y : Y | b ∉ P.support y} := by
      ext y; by_cases hy : b ∈ P.support y <;> simp [hy, h1, h0]
    rw [hpre, hcompl, bernoulliMeasure_apply_of_notMem_of_mem r hs h1 h0, hcoe_symm]
  · have hpre : P.supportIndicator b ⁻¹' s = ∅ := by
      ext y; by_cases hy : b ∈ P.support y <;> simp [hy, h1, h0]
    rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem r hs h1 h0]

/-- Expectation of the support indicator $\mathbb{S}_b(Y)$ under `P.toMeasure x`:
$\mathbb{E}[\mathbb{S}_b(Y)] = q$ if $b \in \iota(x)$ and $p$ if $b \notin \iota(x)$. -/
theorem BasisPureLDPProtocol.integral_supportIndicator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B) (x : X) (b : B) :
    ∫ y, P.supportIndicator b y ∂P.toMeasure x =
      by classical exact if b ∈ P.basisEmbed x then P.q else P.p := by
  classical
  have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (P.hasLaw_supportIndicator x b)
  split_ifs at hint ⊢ <;> simpa using hint

/-- Affine expectation form $\mathbb{E}[\mathbb{S}_b(Y)] = p + (q - p)\mathbf{1}_{\iota(x)}(b)$. -/
lemma BasisPureLDPProtocol.integral_supportIndicator_eq_add [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B) (x : X) (b : B) :
    ∫ y, P.supportIndicator b y ∂P.toMeasure x =
      P.p + (P.q - P.p) * (by classical exact if b ∈ P.basisEmbed x then 1 else 0) := by
  classical rw [P.integral_supportIndicator x b]; split_ifs <;> ring

/-- Variance of $\mathbb{S}_b(Y)$ under `P.toMeasure x`: $\mathrm{Var}(\mathbb{S}_b(Y)) = q(1 - q)$
if $b \in \iota(x)$ and $p(1 - p)$ if $b \notin \iota(x)$. -/
theorem BasisPureLDPProtocol.variance_supportIndicator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B) (x : X) (b : B) :
    Var[P.supportIndicator b; P.toMeasure x] =
      by classical exact if b ∈ P.basisEmbed x then P.q * (1 - P.q) else P.p * (1 - P.p) := by
  classical
  have hvar := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
    (P.hasLaw_supportIndicator x b)
  split_ifs at hvar ⊢ <;> simpa using hvar

/-- Affine variance form for $\mathbb{S}_b(Y)$ under `P.toMeasure x`. -/
lemma BasisPureLDPProtocol.variance_supportIndicator_eq_add [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B) (x : X) (b : B) :
    Var[P.supportIndicator b; P.toMeasure x] =
      P.p * (1 - P.p) + (P.q * (1 - P.q) - P.p * (1 - P.p)) *
        (by classical exact if b ∈ P.basisEmbed x then 1 else 0) := by
  classical rw [P.variance_supportIndicator x b]; split_ifs <;> ring

/-- True basis count $t_b = \sum_{i = 0}^{n - 1} \mathbf{1}_{\iota(x_i)}(b)$ of basis element $b$
across an $n$-user dataset $x : \mathrm{Fin}\,n \to X$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.trueBasisCount (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (x : Fin n → X) (b : B) : ℕ :=
  by classical exact ∑ i : Fin n, if b ∈ P.basisEmbed (x i) then 1 else 0

/-- Real cast of `BasisPureLDPProtocol.trueBasisCount`. -/
lemma BasisPureLDPProtocol.natCast_trueBasisCount (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (x : Fin n → X) (b : B) :
    (P.trueBasisCount x b : ℝ) =
      by classical exact ∑ i : Fin n, if b ∈ P.basisEmbed (x i) then (1 : ℝ) else 0 := by
  classical
  rw [trueBasisCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Unbiased frequency estimator $\hat{t}_b(y) = \frac{\sum_{i = 0}^{n - 1} \mathbb{S}_b(y_i) - n p}
{q - p}$ for basis element $b \in B$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.freqEstimator (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (b : B) (y : Fin n → Y) : ℝ :=
  ((∑ i : Fin n, P.supportIndicator b (y i)) - (n : ℝ) * P.p) / (P.q - P.p)

/-- Pointwise evaluation of `BasisPureLDPProtocol.freqEstimator`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.freqEstimator_apply (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (b : B) (y : Fin n → Y) :
    P.freqEstimator b y =
      ((∑ i : Fin n, P.supportIndicator b (y i)) - (n : ℝ) * P.p) / (P.q - P.p) := rfl

/-- Normalized frequency estimator $\hat{f}_b(y) = \hat{t}_b(y) / n$ for basis element $b \in B$. -/
@[expose]
noncomputable def BasisPureLDPProtocol.normFreqEstimator (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (b : B) (y : Fin n → Y) : ℝ :=
  P.freqEstimator b y / n

/-- Pointwise evaluation of `BasisPureLDPProtocol.normFreqEstimator`. -/
@[simp, grind =]
lemma BasisPureLDPProtocol.normFreqEstimator_apply (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (b : B) (y : Fin n → Y) :
    P.normFreqEstimator b y = P.freqEstimator b y / n := rfl

/-- Unbiasedness of `BasisPureLDPProtocol.freqEstimator`: under the $n$-user product measure
$\bigotimes_{i = 0}^{n - 1} \mathbf{A}(x_i)$, $\mathbb{E}[\hat{t}_b] = t_b$. -/
theorem BasisPureLDPProtocol.integral_freqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (x : Fin n → X) (b : B) :
    ∫ y, P.freqEstimator b y ∂(Measure.pi fun i ↦ P.toMeasure (x i)) =
      (P.trueBasisCount x b : ℝ) := by
  classical
  let μ : Measure (Fin n → Y) := Measure.pi fun i ↦ P.toMeasure (x i)
  have hint_coord : ∀ i : Fin n, Integrable (fun y : Fin n → Y ↦ P.supportIndicator b (y i)) μ :=
    fun _ ↦ Integrable.of_finite
  have hsum_int :
      ∫ y, (∑ i : Fin n, P.supportIndicator b (y i)) ∂μ =
        (n : ℝ) * P.p + (P.q - P.p) * (P.trueBasisCount x b : ℝ) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    have hcoord : ∀ i : Fin n,
        ∫ y, P.supportIndicator b (y i) ∂μ =
          P.p + (P.q - P.p) * (if b ∈ P.basisEmbed (x i) then (1 : ℝ) else 0) := by
      intro i
      have hmp := (measurePreserving_eval (fun j ↦ P.toMeasure (x j)) i).map_eq
      change ∫ y, P.supportIndicator b (y i) ∂(Measure.pi fun j ↦ P.toMeasure (x j)) = _
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite (P.supportIndicator b)).aestronglyMeasurable, hmp]
      exact P.integral_supportIndicator_eq_add (x i) b
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← P.natCast_trueBasisCount x b]
  have hsum_int' :
      Integrable (fun y : Fin n → Y ↦ ∑ i : Fin n, P.supportIndicator b (y i)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  simp_rw [P.freqEstimator_apply]
  rw [integral_div, integral_sub hsum_int' (integrable_const _), integral_const,
    probReal_univ, one_smul, hsum_int]
  have hqp : P.q - P.p ≠ 0 := sub_ne_zero.mpr P.p_lt_q.ne'
  field_simp; ring

/-- Unbiasedness of `BasisPureLDPProtocol.normFreqEstimator` for $n \ge 1$:
$\mathbb{E}[\hat{f}_b] = t_b / n$. -/
theorem BasisPureLDPProtocol.integral_normFreqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) (b : B) :
    ∫ y, P.normFreqEstimator b y ∂(Measure.pi fun i ↦ P.toMeasure (x i)) =
      (P.trueBasisCount x b : ℝ) / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul :
      (n : ℝ) * ∫ y, P.normFreqEstimator b y ∂(Measure.pi fun i ↦ P.toMeasure (x i)) =
        (P.trueBasisCount x b : ℝ) := by
    rw [← integral_const_mul]
    have hfun :
        (fun y : Fin n → Y ↦ (n : ℝ) * P.normFreqEstimator b y) = P.freqEstimator b := by
      ext y; rw [P.normFreqEstimator_apply, mul_div_cancel₀ _ hn_ne]
    rw [hfun]; exact P.integral_freqEstimator x b
  exact (eq_div_iff hn_ne).mpr (by simpa [mul_comm] using hmul)

/-- Exact variance of `BasisPureLDPProtocol.freqEstimator`:
$\mathrm{Var}(\hat{t}_b) = \frac{n p(1 - p)}{(q - p)^2} + \frac{t_b(1 - p - q)}{q - p}$. -/
theorem BasisPureLDPProtocol.variance_freqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : BasisPureLDPProtocol X U Y B)
    {n : ℕ} (x : Fin n → X) (b : B) :
    Var[P.freqEstimator b; Measure.pi fun i ↦ P.toMeasure (x i)] =
      (n : ℝ) * P.p * (1 - P.p) / (P.q - P.p) ^ 2 +
        (P.trueBasisCount x b : ℝ) * (1 - P.p - P.q) / (P.q - P.p) := by
  classical
  let μ : Measure (Fin n → Y) := Measure.pi fun i ↦ P.toMeasure (x i)
  have hrewrite :
      P.freqEstimator (n := n) b =
        fun y ↦ (P.q - P.p)⁻¹ * ((∑ i : Fin n, P.supportIndicator b (y i)) - (n : ℝ) * P.p) := by
    ext y; rw [P.freqEstimator_apply, div_eq_inv_mul]
  rw [show Measure.pi (fun i ↦ P.toMeasure (x i)) = μ from rfl, hrewrite, variance_const_mul]
  have haesm :
      AEStronglyMeasurable (fun y : Fin n → Y ↦ ∑ i : Fin n, P.supportIndicator b (y i)) μ :=
    (measurable_of_finite _).aestronglyMeasurable
  rw [variance_sub_const haesm ((n : ℝ) * P.p)]
  have hsum_eq :
      (fun y : Fin n → Y ↦ ∑ i : Fin n, P.supportIndicator b (y i)) =
        ∑ i : Fin n, fun y : Fin n → Y ↦ P.supportIndicator b (y i) := by ext y; simp
  rw [hsum_eq, variance_sum_pi (fun i ↦ MemLp.of_discrete)]
  have hvar_sum :
      (∑ i : Fin n, Var[P.supportIndicator b; P.toMeasure (x i)]) =
        (n : ℝ) * (P.p * (1 - P.p)) +
          (P.trueBasisCount x b : ℝ) * (P.q * (1 - P.q) - P.p * (1 - P.p)) := by
    simp_rw [P.variance_supportIndicator_eq_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← P.natCast_trueBasisCount x b, mul_comm (P.trueBasisCount x b : ℝ) _]
  rw [hvar_sum]
  have hqp : P.q - P.p ≠ 0 := sub_ne_zero.mpr P.p_lt_q.ne'
  field_simp; ring

/-- True count of value $v \in X$ across an $n$-user dataset $x : \mathrm{Fin}\,n \to X$ for a
canonical `PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.trueCount (P : PureLDPProtocol X U Y)
    {n : ℕ} (x : Fin n → X) (v : X) : ℕ :=
  P.toBasis.trueBasisCount x v

/-- Unbiased frequency estimator $\hat{t}_v$ for a canonical `PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.freqEstimator (P : PureLDPProtocol X U Y)
    {n : ℕ} (v : X) (y : Fin n → Y) : ℝ :=
  P.toBasis.freqEstimator v y

/-- Normalized frequency estimator $\hat{f}_v = \hat{t}_v / n$ for a canonical `PureLDPProtocol`. -/
@[expose]
noncomputable def PureLDPProtocol.normFreqEstimator (P : PureLDPProtocol X U Y)
    {n : ℕ} (v : X) (y : Fin n → Y) : ℝ :=
  P.toBasis.normFreqEstimator v y

/-- Unbiasedness of `PureLDPProtocol.freqEstimator`. -/
theorem PureLDPProtocol.integral_freqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : PureLDPProtocol X U Y) {n : ℕ} (x : Fin n → X) (v : X) :
    ∫ y, P.freqEstimator v y ∂(Measure.pi fun i ↦ P.toMeasure (x i)) = (P.trueCount x v : ℝ) :=
  P.toBasis.integral_freqEstimator x v

/-- Unbiasedness of `PureLDPProtocol.normFreqEstimator` for $n \ge 1$. -/
theorem PureLDPProtocol.integral_normFreqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : PureLDPProtocol X U Y)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) (v : X) :
    ∫ y, P.normFreqEstimator v y ∂(Measure.pi fun i ↦ P.toMeasure (x i)) =
      (P.trueCount x v : ℝ) / n :=
  P.toBasis.integral_normFreqEstimator hn x v

/-- Exact variance of `PureLDPProtocol.freqEstimator`. -/
theorem PureLDPProtocol.variance_freqEstimator [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : PureLDPProtocol X U Y) {n : ℕ} (x : Fin n → X) (v : X) :
    Var[P.freqEstimator v; Measure.pi fun i ↦ P.toMeasure (x i)] =
      (n : ℝ) * P.p * (1 - P.p) / (P.q - P.p) ^ 2 +
        (P.trueCount x v : ℝ) * (1 - P.p - P.q) / (P.q - P.p) :=
  P.toBasis.variance_freqEstimator x v

end UnbiasedEstimator

/-! ### Symmetric binary randomized response and direct encoding -/

section SymmetricRRAndDirectEncoding

/-- Warner's symmetric binary randomized response protocol on `Bool` with privacy budget
$\varepsilon > 0$, setting $q = \frac{e^\varepsilon}{1 + e^\varepsilon}$ and
$p = \frac{1}{1 + e^\varepsilon}$. -/
@[expose]
noncomputable def symmetricRRProtocol (ε : ℝ) (hε : 0 < ε) : PureLDPProtocol Bool Bool Bool where
  encode := id
  perturb := randomizedResponseKernel (1 / (1 + Real.exp ε)) (Real.exp ε / (1 + Real.exp ε))
  support := fun y ↦ {y}
  p := 1 / (1 + Real.exp ε)
  q := Real.exp ε / (1 + Real.exp ε)
  p_nonneg := by positivity
  p_lt_q := div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr hε) (by positivity)
  q_le_one := (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ε])
  isKernel := isDiscreteMarkovKernel_randomizedResponseKernel
    (by positivity) ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ε]))
    (by positivity) ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos ε]))
  support_prob := fun x x' ↦ by
    classical
    have hden : 1 + Real.exp ε ≠ 0 := by positivity
    rw [Fintype.sum_bool]
    cases x <;> cases x' <;> simp <;> · field_simp; ring

/-- Symmetric binary randomized response `symmetricRRProtocol ε hε` satisfies $\varepsilon$-pure
local differential privacy. -/
theorem isPureLocalDP_symmetricRR (ε : ℝ) (hε : 0 < ε) :
    IsPureLocalDP (symmetricRRProtocol ε hε).combinedKernel ε := by
  have hden : 1 + Real.exp ε ≠ 0 := by positivity
  have hp0 : 0 < 1 / (1 + Real.exp ε) := by positivity
  have hp_half : 1 / (1 + Real.exp ε) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr hε])
  have hsymm := isPureLocalDP_randomizedResponseKernel_symm hp0 hp_half
  have hq_eq : 1 - 1 / (1 + Real.exp ε) = Real.exp ε / (1 + Real.exp ε) := by
    field_simp; ring
  have hlog_eq : Real.log ((Real.exp ε / (1 + Real.exp ε)) / (1 / (1 + Real.exp ε))) = ε := by
    have hdiv : (Real.exp ε / (1 + Real.exp ε)) / (1 / (1 + Real.exp ε)) = Real.exp ε := by
      field_simp
    rw [hdiv, Real.log_exp]
  rw [hq_eq, hlog_eq] at hsymm
  exact hsymm

/-- Constant variance $\mathrm{Var}(\hat{t}_v) = \frac{n e^\varepsilon}{(e^\varepsilon - 1)^2}$ of
symmetric binary randomized response `symmetricRRProtocol ε hε`. -/
theorem variance_freqEstimator_symmetricRR (ε : ℝ) (hε : 0 < ε) {n : ℕ}
    (x : Fin n → Bool) (v : Bool) :
    Var[(symmetricRRProtocol ε hε).freqEstimator v;
        Measure.pi fun i ↦ (symmetricRRProtocol ε hε).toMeasure (x i)] =
      (n : ℝ) * Real.exp ε / (Real.exp ε - 1) ^ 2 := by
  rw [(symmetricRRProtocol ε hε).variance_freqEstimator x v]
  have hden1 : 1 + Real.exp ε ≠ 0 := by positivity
  have hden2 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hε).ne'
  dsimp [symmetricRRProtocol]
  field_simp
  ring

/-- $d$-ary Direct Encoding (Generalized Randomized Response) protocol on a finite domain `X` of
cardinality $d = |X| \ge 2$ with privacy budget $\varepsilon > 0$. -/
@[expose]
noncomputable def directEncodingProtocol (X : Type*) [Fintype X] [DecidableEq X]
    (hd : 2 ≤ Fintype.card X) (ε : ℝ) (hε : 0 < ε) : PureLDPProtocol X X X where
  encode := id
  perturb := fun x y ↦
    if x = y then Real.exp ε / (Real.exp ε + Fintype.card X - 1)
    else 1 / (Real.exp ε + Fintype.card X - 1)
  support := fun y ↦ {y}
  p := 1 / (Real.exp ε + Fintype.card X - 1)
  q := Real.exp ε / (Real.exp ε + Fintype.card X - 1)
  p_nonneg := by
    have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
    have hexp : 0 < Real.exp ε := Real.exp_pos ε
    exact div_nonneg zero_le_one (by linarith)
  p_lt_q := by
    have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
    have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    exact div_lt_div_of_pos_right hexp (by linarith)
  q_le_one := by
    have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
    have hexp : 0 < Real.exp ε := Real.exp_pos ε
    exact (div_le_one (by linarith)).mpr (by linarith)
  isKernel := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
    have hexp : 0 < Real.exp ε := Real.exp_pos ε
    have hden_pos : 0 < Real.exp ε + Fintype.card X - 1 := by linarith
    have hden_ne : Real.exp ε + Fintype.card X - 1 ≠ 0 := hden_pos.ne'
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · split_ifs <;> exact div_nonneg (by positivity) hden_pos.le
    · have hsplit :
          (∑ y : X, if x = y then Real.exp ε / (Real.exp ε + Fintype.card X - 1)
            else 1 / (Real.exp ε + Fintype.card X - 1)) =
            (∑ _y : X, 1 / (Real.exp ε + Fintype.card X - 1)) +
              (∑ y : X, if x = y then
                (Real.exp ε - 1) / (Real.exp ε + Fintype.card X - 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [hsplit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp
      ring
  support_prob := fun x x' ↦ by
    classical
    simp only [Set.mem_singleton_iff, id_eq]
    by_cases h : x = x' <;> simp [h, eq_comm]

/-- $d$-ary Direct Encoding `directEncodingProtocol X hd ε hε` satisfies $\varepsilon$-pure local
differential privacy. -/
theorem isPureLocalDP_directEncoding (X : Type*) [Fintype X] [DecidableEq X]
    (hd : 2 ≤ Fintype.card X) (ε : ℝ) (hε : 0 < ε) :
    IsPureLocalDP (directEncodingProtocol X hd ε hε).combinedKernel ε := by
  rw [isPureLocalDP_iff_pointwise]
  have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  have hden_pos : 0 < Real.exp ε + Fintype.card X - 1 := by linarith
  intro x x' y
  dsimp [directEncodingProtocol]
  split_ifs with hxy hx'y hx'y
  · exact le_mul_of_one_le_left (div_nonneg (Real.exp_pos ε).le hden_pos.le) hexp1
  · rw [mul_one_div]
  · calc
      1 / (Real.exp ε + Fintype.card X - 1) ≤
          Real.exp ε / (Real.exp ε + Fintype.card X - 1) :=
        div_le_div_of_nonneg_right hexp1 hden_pos.le
      _ ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + Fintype.card X - 1)) :=
        le_mul_of_one_le_left (div_nonneg (Real.exp_pos ε).le hden_pos.le) hexp1
  · exact le_mul_of_one_le_left (div_nonneg zero_le_one hden_pos.le) hexp1

/-- Exact variance $\mathrm{Var}(\hat{t}_v) = \frac{n(e^\varepsilon + d - 2)}{(e^\varepsilon - 1)^2}
+ \frac{t_v(d - 2)}{e^\varepsilon - 1}$ of $d$-ary Direct Encoding
`directEncodingProtocol X hd ε hε`. -/
theorem variance_freqEstimator_directEncoding (X : Type*) [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (hd : 2 ≤ Fintype.card X) (ε : ℝ) (hε : 0 < ε) {n : ℕ} (x : Fin n → X) (v : X) :
    Var[(directEncodingProtocol X hd ε hε).freqEstimator v;
        Measure.pi fun i ↦ (directEncodingProtocol X hd ε hε).toMeasure (x i)] =
      (n : ℝ) * (Real.exp ε + Fintype.card X - 2) / (Real.exp ε - 1) ^ 2 +
        ((directEncodingProtocol X hd ε hε).trueCount x v : ℝ) *
          (Fintype.card X - 2) / (Real.exp ε - 1) := by
  rw [(directEncodingProtocol X hd ε hε).variance_freqEstimator x v]
  have hdR : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hd
  have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden1 : Real.exp ε + Fintype.card X - 1 ≠ 0 := by linarith
  have hden2 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr hexp.ne'
  dsimp [directEncodingProtocol]
  field_simp
  ring

end SymmetricRRAndDirectEncoding

/-! ### Unary encoding (SUE and OUE) -/

section UnaryEncoding

/-- Unary Encoding (UE) pure LDP protocol on a finite domain `X` with parameters
$0 \le p < q \le 1$, encoding each $x_0 \in X$ as its one-hot indicator vector in
$X \to \mathrm{Bool}$ and perturbing each coordinate independently via
`randomizedResponseKernel p q`. -/
@[expose]
noncomputable def unaryEncodingProtocol (X : Type*) [Fintype X] [DecidableEq X]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    PureLDPProtocol X (X → Bool) (X → Bool) where
  encode := fun x₀ x ↦ decide (x = x₀)
  perturb := fun v y ↦ ∏ x : X, randomizedResponseKernel p q (v x) (y x)
  support := fun y ↦ {x : X | y x = true}
  p := p
  q := q
  p_nonneg := hp0
  p_lt_q := hpq
  q_le_one := hq1
  isKernel := by
    have hRR : IsDiscreteMarkovKernel (randomizedResponseKernel p q) :=
      isDiscreteMarkovKernel_randomizedResponseKernel
        hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun v y ↦ Finset.prod_nonneg fun x _ ↦ hRR.nonneg (v x) (y x), fun v ↦ ?_⟩
    rw [← Fintype.prod_sum (fun x b ↦ randomizedResponseKernel p q (v x) b)]
    exact (Finset.prod_congr rfl fun x _ ↦ hRR.sum_eq_one (v x)).trans (by simp)
  support_prob := fun x x' ↦ by
    classical
    have hRR : IsDiscreteMarkovKernel (randomizedResponseKernel p q) :=
      isDiscreteMarkovKernel_randomizedResponseKernel
        hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1
    let g : X → Bool → ℝ := fun z b ↦
      if z = x then (if b = true then randomizedResponseKernel p q (decide (z = x')) b else 0)
      else randomizedResponseKernel p q (decide (z = x')) b
    have hterm : ∀ y : X → Bool,
        (if x ∈ {z : X | y z = true} then
            ∏ z : X, randomizedResponseKernel p q (decide (z = x')) (y z)
          else 0) =
          ∏ z : X, g z (y z) := by
      intro y
      simp only [Set.mem_ofPred_eq]
      by_cases hy : y x = true
      · simp only [hy]
        refine Finset.prod_congr rfl fun z _ ↦ ?_
        by_cases hz : z = x
        · subst hz; simp [g, hy]
        · simp [g, hz]
      · simp only [hy]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        simp [g, hy]
    simp_rw [hterm]
    rw [← Fintype.prod_sum g, Finset.prod_eq_single x]
    · rw [Fintype.sum_bool]
      by_cases hxx' : x = x' <;> simp [g, hxx']
    · intro z _ hzx
      simp only [g, ite_eq_right (fun h ↦ absurd h hzx)]
      exact hRR.sum_eq_one (decide (z = x'))
    · intro hx_mem
      exact absurd (Finset.mem_univ x) hx_mem

/-- The Unary Encoding perturbation kernel on $X \to \mathrm{Bool}$ is a discrete Markov transition
kernel. -/
theorem isDiscreteMarkovKernel_unaryEncoding (X : Type*) [Fintype X] [DecidableEq X]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    IsDiscreteMarkovKernel (unaryEncodingProtocol X p q hp0 hpq hq1).perturb :=
  (unaryEncodingProtocol X p q hp0 hpq hq1).isKernel

/-- The combined Unary Encoding local randomizer is a discrete Markov transition kernel. -/
theorem isDiscreteMarkovKernel_unaryEncoding_combined (X : Type*) [Fintype X] [DecidableEq X]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    IsDiscreteMarkovKernel (unaryEncodingProtocol X p q hp0 hpq hq1).combinedKernel :=
  isDiscreteMarkovKernel_combinedKernel (unaryEncodingProtocol X p q hp0 hpq hq1).toBasis

/-- Product-measure factorization of `(unaryEncodingProtocol X p q hp0 hpq hq1).toMeasure x₀`
across coordinates $x \in X$. -/
theorem toMeasure_unaryEncoding_eq_pi (X : Type*) [Fintype X] [DecidableEq X]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (x₀ : X) :
    (unaryEncodingProtocol X p q hp0 hpq hq1).toMeasure x₀ =
      Measure.pi fun x : X ↦
        (isDiscreteMarkovKernel_randomizedResponseKernel
          hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1).toMeasure (decide (x = x₀)) := by
  have hRR : IsDiscreteMarkovKernel (randomizedResponseKernel p q) :=
    isDiscreteMarkovKernel_randomizedResponseKernel
      hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    PureLDPProtocol.toMeasure_apply, BasisPureLDPProtocol.toMeasure_apply,
    (isDiscreteMarkovKernel_combinedKernel _).measureReal_toMeasure_singleton]
  change ENNReal.ofReal (∏ x : X, randomizedResponseKernel p q (decide (x = x₀)) (y x)) =
    (Measure.pi fun x : X ↦ hRR.toMeasure (decide (x = x₀))) {y}
  rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ hRR.nonneg _ _)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (hRR.toMeasure (decide (x = x₀))) {y x}),
    ← measureReal_def, hRR.measureReal_toMeasure_singleton]

private lemma iIndepFun_of_map {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {e : Ω → Ω'} (he : Measurable e)
    {g : ∀ i, Ω' → β i} (hg : ∀ i, Measurable (g i))
    (hIndep : iIndepFun (fun i ω ↦ g i (e ω)) μ) :
    iIndepFun g (μ.map e) := by
  rw [iIndepFun_iff] at hIndep ⊢
  intro s f' hf'
  have hf'_meas : ∀ i ∈ s, MeasurableSet (f' i) := fun i hi ↦ by
    obtain ⟨U, hU, hUeq⟩ := hf' i hi
    rw [← hUeq]
    exact hU.preimage (hg i)
  have hs_meas : MeasurableSet (⋂ i ∈ s, f' i) :=
    MeasurableSet.biInter s.countable_toSet hf'_meas
  rw [Measure.map_apply he hs_meas]
  have hpre : e ⁻¹' (⋂ i ∈ s, f' i) = ⋂ i ∈ s, e ⁻¹' f' i := by
    ext ω; simp
  rw [hpre]
  have hf'_pre : ∀ i ∈ s,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ g i (e ω)) inferInstance] (e ⁻¹' f' i) := by
    intro i hi
    obtain ⟨U, hU, hUeq⟩ := hf' i hi
    exact ⟨U, hU, by rw [← hUeq, Set.preimage_preimage]⟩
  rw [hIndep s hf'_pre]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply he (hf'_meas i hi)]

/-- Mutual independence of the coordinate support indicators
$\{y \mapsto \mathbb{S}_x(y)\}_{x \in X}$ under
`(unaryEncodingProtocol X p q hp0 hpq hq1).toMeasure x₀`. -/
theorem iIndepFun_unaryEncoding_supportIndicator (X : Type*) [Fintype X] [DecidableEq X]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (x₀ : X) :
    iIndepFun
      (fun (x : X) (y : X → Bool) ↦
        (unaryEncodingProtocol X p q hp0 hpq hq1).supportIndicator x y)
      ((unaryEncodingProtocol X p q hp0 hpq hq1).toMeasure x₀) := by
  rw [toMeasure_unaryEncoding_eq_pi X p q hp0 hpq hq1 x₀]
  have hpi :
      iIndepFun (fun (x : X) (y : X → Bool) ↦ y x)
        (Measure.pi fun x : X ↦
          (isDiscreteMarkovKernel_randomizedResponseKernel
            hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1).toMeasure (decide (x = x₀))) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let boolToReal : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hcomp := hpi.comp (fun _ ↦ boolToReal) (fun _ ↦ measurable_of_finite boolToReal)
  refine (iIndepFun_congr (fun x ↦ ae_of_all _ fun y ↦ ?_)).mpr hcomp
  change (unaryEncodingProtocol X p q hp0 hpq hq1).supportIndicator x y = boolToReal (y x)
  by_cases hy : y x = true
  · have hmem : x ∈ (unaryEncodingProtocol X p q hp0 hpq hq1).support y := hy
    have h1 := (unaryEncodingProtocol X p q hp0 hpq hq1).toBasis.supportIndicator_of_mem hmem
    simp [PureLDPProtocol.supportIndicator_apply, h1, boolToReal, hy]
  · have hnotMem : x ∉ (unaryEncodingProtocol X p q hp0 hpq hq1).support y := hy
    have hyf : y x = false := Bool.eq_false_iff.mpr hy
    have h0 := (unaryEncodingProtocol X p q hp0 hpq hq1).toBasis.supportIndicator_of_notMem hnotMem
    simp [PureLDPProtocol.supportIndicator_apply, h0, boolToReal, hyf]

/-- Pure $\varepsilon$-local differential privacy of Unary Encoding `unaryEncodingProtocol` for
$0 < p < q < 1$ with $\varepsilon = \ln\bigl(\frac{q(1 - p)}{p(1 - q)}\bigr)$. -/
theorem isPureLocalDP_unaryEncoding (X : Type*) [Fintype X] [DecidableEq X]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsPureLocalDP
      (unaryEncodingProtocol X p q hp0.le hpq hq1.le).combinedKernel
      (Real.log (q * (1 - p) / (p * (1 - q)))) := by
  rw [isPureLocalDP_iff_pointwise]
  have hq0 : 0 < q := hp0.trans hpq
  have h1p : 0 < 1 - p := sub_pos.mpr (hpq.trans hq1)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hratio_pos : 0 < q * (1 - p) / (p * (1 - q)) := by positivity
  have hexp_eq :
      Real.exp (Real.log (q * (1 - p) / (p * (1 - q)))) = q * (1 - p) / (p * (1 - q)) :=
    Real.exp_log hratio_pos
  have h1_le_ratio : 1 ≤ q * (1 - p) / (p * (1 - q)) := by
    rw [le_div_iff₀ (mul_pos hp0 h1q)]
    nlinarith
  have hRR : IsDiscreteMarkovKernel (randomizedResponseKernel p q) :=
    isDiscreteMarkovKernel_randomizedResponseKernel
      hp0.le (hpq.le.trans hq1.le) (hp0.le.trans hpq.le) hq1.le
  intro x₀ x'₀ y
  rw [hexp_eq]
  change (∏ x : X, randomizedResponseKernel p q (decide (x = x₀)) (y x)) ≤
    (q * (1 - p) / (p * (1 - q))) *
      (∏ x : X, randomizedResponseKernel p q (decide (x = x'₀)) (y x))
  by_cases hx : x₀ = x'₀
  · subst hx
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun x _ ↦ hRR.nonneg _ _) h1_le_ratio
  · let f : X → ℝ := fun x ↦ randomizedResponseKernel p q (decide (x = x₀)) (y x)
    let g : X → ℝ := fun x ↦ randomizedResponseKernel p q (decide (x = x'₀)) (y x)
    have hx'₀_mem : x'₀ ∈ Finset.univ.erase x₀ :=
      Finset.mem_erase.mpr ⟨Ne.symm hx, Finset.mem_univ x'₀⟩
    have hf_split :
        (∏ x : X, f x) =
          f x₀ * (f x'₀ * ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, f x) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x₀),
        ← Finset.mul_prod_erase (Finset.univ.erase x₀) f hx'₀_mem]
    have hg_split :
        (∏ x : X, g x) =
          g x₀ * (g x'₀ * ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, g x) := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ x₀),
        ← Finset.mul_prod_erase (Finset.univ.erase x₀) g hx'₀_mem]
    have hrest_eq :
        (∏ x ∈ (Finset.univ.erase x₀).erase x'₀, f x) =
          ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, g x := by
      refine Finset.prod_congr rfl fun x hmem ↦ ?_
      have hx2 : x ≠ x'₀ := (Finset.mem_erase.mp hmem).1
      have hx1 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      simp [f, g, hx1, hx2]
    have hrest_nonneg : 0 ≤ ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, g x :=
      Finset.prod_nonneg fun x _ ↦ hRR.nonneg _ _
    have hbd1 : f x₀ ≤ (q / p) * g x₀ := by
      simp only [f, g, decide_true, decide_eq_false_iff_not.mpr hx]
      cases y x₀ <;>
        simp only [randomizedResponseKernel_true_true, randomizedResponseKernel_true_false,
          randomizedResponseKernel_false_true, randomizedResponseKernel_false_false]
      · exact le_trans (sub_le_sub_left hpq.le 1)
          (le_mul_of_one_le_left h1p.le ((one_le_div hp0).mpr hpq.le))
      · have hqp_eq : q = (q / p) * p := by field_simp
        exact hqp_eq.le
    have hbd2 : f x'₀ ≤ ((1 - p) / (1 - q)) * g x'₀ := by
      simp only [f, g, decide_eq_false_iff_not.mpr (Ne.symm hx), decide_true]
      cases y x'₀ <;>
        simp only [randomizedResponseKernel_true_true, randomizedResponseKernel_true_false,
          randomizedResponseKernel_false_true, randomizedResponseKernel_false_false]
      · have h1pq_eq : 1 - p = ((1 - p) / (1 - q)) * (1 - q) := by field_simp
        exact h1pq_eq.le
      · exact le_trans hpq.le (le_mul_of_one_le_left hq0.le
          ((one_le_div h1q).mpr (sub_le_sub_left hpq.le 1)))
    have hmul12 : f x₀ * f x'₀ ≤ (q * (1 - p) / (p * (1 - q))) * (g x₀ * g x'₀) := by
      have hratio_prod : (q / p) * ((1 - p) / (1 - q)) = q * (1 - p) / (p * (1 - q)) := by
        field_simp
      rw [← hratio_prod]
      calc
        f x₀ * f x'₀ ≤ ((q / p) * g x₀) * (((1 - p) / (1 - q)) * g x'₀) :=
          mul_le_mul hbd1 hbd2 (hRR.nonneg _ _) (mul_nonneg (by positivity) (hRR.nonneg _ _))
        _ = (q / p) * ((1 - p) / (1 - q)) * (g x₀ * g x'₀) := by ring
    calc
      ∏ x : X, f x = (f x₀ * f x'₀) * ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, f x := by
        rw [hf_split, mul_assoc]
      _ ≤ ((q * (1 - p) / (p * (1 - q))) * (g x₀ * g x'₀)) *
          ∏ x ∈ (Finset.univ.erase x₀).erase x'₀, g x := by
        rw [hrest_eq]; exact mul_le_mul_of_nonneg_right hmul12 hrest_nonneg
      _ = (q * (1 - p) / (p * (1 - q))) * ∏ x : X, g x := by rw [hg_split]; ring

/-- Symmetric Unary Encoding (SUE) protocol with privacy budget $\varepsilon > 0$, calibrating
$q = \frac{e^{\varepsilon / 2}}{1 + e^{\varepsilon / 2}}$ and
$p = \frac{1}{1 + e^{\varepsilon / 2}}$. -/
@[expose]
noncomputable def sueProtocol (X : Type*) [Fintype X] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) : PureLDPProtocol X (X → Bool) (X → Bool) :=
  unaryEncodingProtocol X (1 / (1 + Real.exp (ε / 2)))
    (Real.exp (ε / 2) / (1 + Real.exp (ε / 2))) (by positivity)
    (div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr (half_pos hε)) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (ε / 2)]))

/-- Symmetric Unary Encoding `sueProtocol X ε hε` satisfies $\varepsilon$-pure local differential
privacy. -/
theorem isPureLocalDP_sue (X : Type*) [Fintype X] [DecidableEq X] (ε : ℝ) (hε : 0 < ε) :
    IsPureLocalDP (sueProtocol X ε hε).combinedKernel ε := by
  have hp0 : 0 < 1 / (1 + Real.exp (ε / 2)) := by positivity
  have hpq : 1 / (1 + Real.exp (ε / 2)) < Real.exp (ε / 2) / (1 + Real.exp (ε / 2)) :=
    div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr (half_pos hε)) (by positivity)
  have hq1 : Real.exp (ε / 2) / (1 + Real.exp (ε / 2)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (ε / 2)])
  have h := isPureLocalDP_unaryEncoding X hp0 hpq hq1
  have hden : 1 + Real.exp (ε / 2) ≠ 0 := by positivity
  have hexp_ne : Real.exp (ε / 2) ≠ 0 := (Real.exp_pos (ε / 2)).ne'
  have hratio :
      (Real.exp (ε / 2) / (1 + Real.exp (ε / 2))) * (1 - 1 / (1 + Real.exp (ε / 2))) /
        ((1 / (1 + Real.exp (ε / 2))) * (1 - Real.exp (ε / 2) / (1 + Real.exp (ε / 2)))) =
        Real.exp ε := by
    have hnum : 1 - 1 / (1 + Real.exp (ε / 2)) = Real.exp (ε / 2) / (1 + Real.exp (ε / 2)) := by
      field_simp; ring
    have hden' :
        1 - Real.exp (ε / 2) / (1 + Real.exp (ε / 2)) = 1 / (1 + Real.exp (ε / 2)) := by
      field_simp; ring
    rw [hnum, hden']
    have hsq :
        (Real.exp (ε / 2) / (1 + Real.exp (ε / 2))) *
          (Real.exp (ε / 2) / (1 + Real.exp (ε / 2))) /
          ((1 / (1 + Real.exp (ε / 2))) * (1 / (1 + Real.exp (ε / 2)))) =
          Real.exp (ε / 2) * Real.exp (ε / 2) := by field_simp
    rw [hsq, ← Real.exp_add, add_halves]
  rwa [hratio, Real.log_exp] at h

/-- Constant variance $\mathrm{Var}(\hat{t}_v) = \frac{n e^{\varepsilon / 2}}
{(e^{\varepsilon / 2} - 1)^2}$ of Symmetric Unary Encoding `sueProtocol X ε hε`. -/
theorem variance_freqEstimator_sue (X : Type*) [Fintype X] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) {n : ℕ} (x : Fin n → X) (v : X) :
    Var[(sueProtocol X ε hε).freqEstimator v;
        Measure.pi fun i ↦ (sueProtocol X ε hε).toMeasure (x i)] =
      (n : ℝ) * Real.exp (ε / 2) / (Real.exp (ε / 2) - 1) ^ 2 := by
  rw [(sueProtocol X ε hε).variance_freqEstimator x v]
  have hden1 : 1 + Real.exp (ε / 2) ≠ 0 := by positivity
  have hden2 : Real.exp (ε / 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (half_pos hε)).ne'
  dsimp [sueProtocol, unaryEncodingProtocol]
  field_simp; ring

/-- Optimized Unary Encoding (OUE) protocol with privacy budget $\varepsilon > 0$, calibrating
$q = \frac{1}{2}$ and $p = \frac{1}{1 + e^\varepsilon}$. -/
@[expose]
noncomputable def oueProtocol (X : Type*) [Fintype X] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) : PureLDPProtocol X (X → Bool) (X → Bool) :=
  unaryEncodingProtocol X (1 / (1 + Real.exp ε)) (1 / 2) (by positivity)
    (one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr hε]))
    (by norm_num)

/-- Optimized Unary Encoding `oueProtocol X ε hε` satisfies $\varepsilon$-pure local differential
privacy. -/
theorem isPureLocalDP_oue (X : Type*) [Fintype X] [DecidableEq X] (ε : ℝ) (hε : 0 < ε) :
    IsPureLocalDP (oueProtocol X ε hε).combinedKernel ε := by
  have hp0 : 0 < 1 / (1 + Real.exp ε) := by positivity
  have hpq : 1 / (1 + Real.exp ε) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr hε])
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h := isPureLocalDP_unaryEncoding X hp0 hpq hq1
  have hden : 1 + Real.exp ε ≠ 0 := by positivity
  have hratio :
      (1 / 2 : ℝ) * (1 - 1 / (1 + Real.exp ε)) /
        ((1 / (1 + Real.exp ε)) * (1 - (1 / 2 : ℝ))) = Real.exp ε := by field_simp; ring
  rwa [hratio, Real.log_exp] at h

/-- Exact variance $\mathrm{Var}(\hat{t}_v) = \frac{4 n e^\varepsilon}{(e^\varepsilon - 1)^2} + t_v$
of Optimized Unary Encoding `oueProtocol X ε hε`. -/
theorem variance_freqEstimator_oue (X : Type*) [Fintype X] [DecidableEq X]
    (ε : ℝ) (hε : 0 < ε) {n : ℕ} (x : Fin n → X) (v : X) :
    Var[(oueProtocol X ε hε).freqEstimator v;
        Measure.pi fun i ↦ (oueProtocol X ε hε).toMeasure (x i)] =
      4 * (n : ℝ) * Real.exp ε / (Real.exp ε - 1) ^ 2 +
        ((oueProtocol X ε hε).trueCount x v : ℝ) := by
  rw [(oueProtocol X ε hε).variance_freqEstimator x v]
  have hden1 : 1 + Real.exp ε ≠ 0 := by positivity
  have hden2 : Real.exp ε - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hε).ne'
  dsimp [oueProtocol, unaryEncodingProtocol]
  have hqp : (1 / 2 : ℝ) - 1 / (1 + Real.exp ε) = (Real.exp ε - 1) / (2 * (1 + Real.exp ε)) := by
    field_simp; ring
  rw [hqp]; field_simp; ring

end UnaryEncoding

/-! ### Multi-feature product pure LDP protocols -/

section ProductPureProtocols

/-- Multi-feature product pure LDP protocol over $f$ features with record space
$\prod_{k=0}^{f-1} X_k$, disjoint-union feature basis $\Sigma k : \mathrm{Fin}\,f,\, X_k$, and
common parameters $0 \le p < q \le 1$. -/
@[expose]
def productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*} [∀ k : Fin f, Fintype (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q) :
    BasisPureLDPProtocol (∀ k : Fin f, Xk k) (∀ k : Fin f, Uk k)
      (∀ k : Fin f, Yk k) (Σ k : Fin f, Xk k) where
  encode := fun x k ↦ (P k).encode (x k)
  perturb := fun u y ↦ ∏ k : Fin f, (P k).perturb (u k) (y k)
  support := fun y ↦ {kv : Σ k : Fin f, Xk k | kv.2 ∈ (P kv.1).support (y kv.1)}
  basisEmbed := fun x ↦ {kv : Σ k : Fin f, Xk k | kv.2 = x kv.1}
  p := p
  q := q
  p_nonneg := hp0
  p_lt_q := hpq
  q_le_one := hq1
  isKernel := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun u y ↦ Finset.prod_nonneg fun k _ ↦ (P k).isKernel.nonneg (u k) (y k), fun u ↦ ?_⟩
    rw [← Fintype.prod_sum (fun k yk ↦ (P k).perturb (u k) yk),
      Finset.prod_congr rfl fun k _ ↦ (P k).isKernel.sum_eq_one (u k), Finset.prod_const_one]
  support_prob := fun x ⟨k, v⟩ ↦ by
    classical
    let g : ∀ j : Fin f, Yk j → ℝ := fun j yj ↦
      if hj : j = k then
        if v ∈ (P k).support (hj ▸ yj) then (P k).perturb ((P k).encode (x k)) (hj ▸ yj) else 0
      else (P j).perturb ((P j).encode (x j)) yj
    have hterm : ∀ y : (∀ j : Fin f, Yk j),
        (if (⟨k, v⟩ : Σ j, Xk j) ∈
            {kv : Σ j, Xk j | kv.2 ∈ (P kv.1).support (y kv.1)} then
            ∏ j : Fin f, (P j).perturb ((P j).encode (x j)) (y j)
          else 0) = ∏ j : Fin f, g j (y j) := by
      intro y
      simp only [Set.mem_ofPred_eq]
      by_cases hv : v ∈ (P k).support (y k)
      · simp only [hv, ↓reduceIte]
        exact Finset.prod_congr rfl fun j _ ↦ by
          by_cases hj : j = k
          · subst hj; simp [g, hv]
          · simp [g, hj]
      · simp only [hv, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hv])
    simp_rw [hterm]
    rw [← Fintype.prod_sum g, Finset.prod_eq_single k]
    · simp only [g, ↓reduceDIte, Set.mem_ofPred_eq]
      rw [(P k).support_prob v (x k), hp k, hq k]
    · intro j _ hjk
      simp only [g, dite_eq_right (fun h ↦ absurd h hjk)]
      exact (P j).isKernel.sum_eq_one ((P j).encode (x j))
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem

/-- Coordinatewise factorization of the support indicator of `productPureLDPProtocol`:
$\mathbb{S}_{(k, v)}(y) = \mathbb{S}^{(k)}_v(y_k)$. -/
@[simp, grind =]
lemma supportIndicator_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    (k : Fin f) (v : Xk k) (y : ∀ j : Fin f, Yk j) :
    (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).supportIndicator ⟨k, v⟩ y =
      (P k).supportIndicator v (y k) := by
  by_cases hv : v ∈ (P k).support (y k)
  · have hmem : (⟨k, v⟩ : Σ j, Xk j) ∈
        (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).support y := hv
    rw [BasisPureLDPProtocol.supportIndicator_of_mem _ hmem, PureLDPProtocol.supportIndicator_apply,
      (P k).toBasis.supportIndicator_of_mem hv]
  · have hnotMem : (⟨k, v⟩ : Σ j, Xk j) ∉
        (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).support y := hv
    rw [BasisPureLDPProtocol.supportIndicator_of_notMem _ hnotMem,
      PureLDPProtocol.supportIndicator_apply, (P k).toBasis.supportIndicator_of_notMem hv]

/-- Marginal feature count identity for `productPureLDPProtocol`: `trueBasisCount x ⟨k, v⟩` equals
the $k$-th coordinate count of $v$. -/
lemma trueBasisCount_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {n : ℕ} (x : Fin n → ∀ k : Fin f, Xk k) (k : Fin f) (v : Xk k) :
    (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).trueBasisCount x ⟨k, v⟩ =
      (P k).trueCount (fun i ↦ x i k) v := by
  classical
  dsimp [BasisPureLDPProtocol.trueBasisCount, PureLDPProtocol.trueCount, PureLDPProtocol.toBasis,
    productPureLDPProtocol]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : v = x i k <;> simp [h]

/-- Unbiasedness of marginal frequency estimators in `productPureLDPProtocol`. -/
theorem integral_freqEstimator_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] [∀ k : Fin f, MeasurableSpace (Yk k)]
    [∀ k : Fin f, MeasurableSingletonClass (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {n : ℕ} (x : Fin n → ∀ k : Fin f, Xk k) (k : Fin f) (v : Xk k) :
    ∫ y, (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k, v⟩ y
        ∂(Measure.pi fun i ↦ (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure (x i)) =
      ((productPureLDPProtocol p q hp0 hpq hq1 P hp hq).trueBasisCount x ⟨k, v⟩ : ℝ) :=
  (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).integral_freqEstimator x ⟨k, v⟩

/-- Exact variance of marginal frequency estimators in `productPureLDPProtocol`. -/
theorem variance_freqEstimator_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] [∀ k : Fin f, MeasurableSpace (Yk k)]
    [∀ k : Fin f, MeasurableSingletonClass (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {n : ℕ} (x : Fin n → ∀ k : Fin f, Xk k) (k : Fin f) (v : Xk k) :
    Var[(productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k, v⟩;
        Measure.pi fun i ↦ (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure (x i)] =
      (n : ℝ) * p * (1 - p) / (q - p) ^ 2 +
        ((productPureLDPProtocol p q hp0 hpq hq1 P hp hq).trueBasisCount x ⟨k, v⟩ : ℝ) *
          (1 - p - q) / (q - p) :=
  (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).variance_freqEstimator x ⟨k, v⟩

private lemma indepFun_of_map {Ω Ω' β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} {e : Ω → Ω'} (he : Measurable e)
    {f : Ω' → β} {g : Ω' → γ} (hf : Measurable f) (hg : Measurable g)
    (hIndep : IndepFun (f ∘ e) (g ∘ e) μ) : IndepFun f g (μ.map e) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hIndep ⊢
  intro s t hs ht
  rw [Measure.map_apply he (hs.preimage hf), Measure.map_apply he (ht.preimage hg),
    Measure.map_apply he ((hs.preimage hf).inter (ht.preimage hg)), Set.preimage_inter]
  exact hIndep s t hs ht

/-- Product-measure factorization of `(productPureLDPProtocol ...).toMeasure x₀` across
feature coordinates $k \in \mathrm{Fin}\,f$. -/
lemma toMeasure_productPureLDPProtocol_eq_pi {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] [∀ k : Fin f, MeasurableSpace (Yk k)]
    [∀ k : Fin f, MeasurableSingletonClass (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q) (x₀ : ∀ k : Fin f, Xk k) :
    (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure x₀ =
      Measure.pi fun k : Fin f ↦ (P k).toMeasure (x₀ k) := by
  let Pprod := productPureLDPProtocol p q hp0 hpq hq1 P hp hq
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Pprod.toMeasure x₀) {y}), ← measureReal_def,
    Pprod.toMeasure_apply,
    (isDiscreteMarkovKernel_combinedKernel Pprod).measureReal_toMeasure_singleton,
    Measure.pi_singleton]
  change ENNReal.ofReal (∏ k : Fin f, (P k).perturb ((P k).encode (x₀ k)) (y k)) =
    ∏ k : Fin f, ((P k).toMeasure (x₀ k)) {y k}
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (P k).isKernel.nonneg _ _)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ((P k).toMeasure (x₀ k)) {y k}),
    ← measureReal_def, PureLDPProtocol.toMeasure_apply, BasisPureLDPProtocol.toMeasure_apply,
    (isDiscreteMarkovKernel_combinedKernel (P k).toBasis).measureReal_toMeasure_singleton]
  rfl

/-- Independence of marginal frequency estimators $\hat{t}_{(k_1, v_1)}$ and $\hat{t}_{(k_2, v_2)}$
for distinct features $k_1 \ne k_2$ in `productPureLDPProtocol`. -/
theorem indepFun_freqEstimator_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] [∀ k : Fin f, MeasurableSpace (Yk k)]
    [∀ k : Fin f, MeasurableSingletonClass (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {n : ℕ} (x : Fin n → ∀ k : Fin f, Xk k)
    {k₁ k₂ : Fin f} (hk : k₁ ≠ k₂) (v₁ : Xk k₁) (v₂ : Xk k₂) :
    IndepFun
      ((productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k₁, v₁⟩)
      ((productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k₂, v₂⟩)
      (Measure.pi fun i ↦ (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure (x i)) := by
  let Pprod := productPureLDPProtocol p q hp0 hpq hq1 P hp hq
  let μ : Measure (Fin n → ∀ k : Fin f, Yk k) := Measure.pi fun i ↦ Pprod.toMeasure (x i)
  let μFlat : Measure ((q : Fin n × Fin f) → Yk q.2) :=
    Measure.pi fun q : Fin n × Fin f ↦ (P q.2).toMeasure (x q.1 q.2)
  let uncurry : ((q : Fin n × Fin f) → Yk q.2) ≃ (Fin n → ∀ k : Fin f, Yk k) :=
    { toFun := fun z i k ↦ z (i, k), invFun := fun y q ↦ y q.1 q.2,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmap_eq : μ = μFlat.map uncurry := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    have huncurry_pre : uncurry ⁻¹' {y} = {uncurry.symm y} := by
      ext z; simp [uncurry.eq_symm_apply]
    rw [Measure.map_apply (measurable_of_finite uncurry) (measurableSet_singleton y), huncurry_pre,
      Measure.pi_singleton, Measure.pi_singleton, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [toMeasure_productPureLDPProtocol_eq_pi p q hp0 hpq hq1 P hp hq (x i), Measure.pi_singleton]
    rfl
  have hpi :
      iIndepFun (fun (q : Fin n × Fin f) (z : (r : Fin n × Fin f) → Yk r.2) ↦ z q) μFlat :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let S₁ : Finset (Fin n × Fin f) := Finset.univ.image fun i : Fin n ↦ (i, k₁)
  let S₂ : Finset (Fin n × Fin f) := Finset.univ.image fun i : Fin n ↦ (i, k₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q hq1_mem hq2_mem
    rcases Finset.mem_image.mp hq1_mem with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hq2_mem with ⟨i₂, _, hEq⟩
    exact hk (Prod.ext_iff.mp hEq).2.symm
  have hfin := hpi.indepFun_finset S₁ S₂ hdisj (fun q ↦ measurable_pi_apply q)
  let φ₁ : ((q : S₁) → Yk q.val.2) → ℝ := fun w ↦
    ((∑ i : Fin n, (P k₁).supportIndicator v₁
      (w ⟨(i, k₁), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) - (n : ℝ) * p) / (q - p)
  let φ₂ : ((q : S₂) → Yk q.val.2) → ℝ := fun w ↦
    ((∑ i : Fin n, (P k₂).supportIndicator v₂
      (w ⟨(i, k₂), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) - (n : ℝ) * p) / (q - p)
  have hcomp := hfin.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)
  have hφ₁_eq : (φ₁ ∘ fun z (q : S₁) ↦ z q.val) = (Pprod.freqEstimator ⟨k₁, v₁⟩) ∘ uncurry := by
    ext z; dsimp [φ₁, Pprod, uncurry, BasisPureLDPProtocol.freqEstimator]
    simp only [supportIndicator_productPureLDPProtocol]; rfl
  have hφ₂_eq : (φ₂ ∘ fun z (q : S₂) ↦ z q.val) = (Pprod.freqEstimator ⟨k₂, v₂⟩) ∘ uncurry := by
    ext z; dsimp [φ₂, Pprod, uncurry, BasisPureLDPProtocol.freqEstimator]
    simp only [supportIndicator_productPureLDPProtocol]; rfl
  rw [hφ₁_eq, hφ₂_eq] at hcomp
  rw [show (Measure.pi fun i ↦
      (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure (x i)) = μ from rfl, hmap_eq]
  exact indepFun_of_map (measurable_of_finite uncurry)
    (measurable_of_finite _) (measurable_of_finite _) hcomp

/-- Zero covariance between marginal frequency estimators $\hat{t}_{(k_1, v_1)}$ and
$\hat{t}_{(k_2, v_2)}$ for distinct features $k_1 \ne k_2$ in `productPureLDPProtocol`. -/
theorem covariance_freqEstimator_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)] [∀ k : Fin f, MeasurableSpace (Yk k)]
    [∀ k : Fin f, MeasurableSingletonClass (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {n : ℕ} (x : Fin n → ∀ k : Fin f, Xk k)
    {k₁ k₂ : Fin f} (hk : k₁ ≠ k₂) (v₁ : Xk k₁) (v₂ : Xk k₂) :
    cov[(productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k₁, v₁⟩,
        (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).freqEstimator ⟨k₂, v₂⟩;
        Measure.pi fun i ↦
          (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).toMeasure (x i)] = 0 :=
  (indepFun_freqEstimator_productPureLDPProtocol p q hp0 hpq hq1 P hp hq x hk v₁ v₂
    ).covariance_eq_zero MemLp.of_discrete MemLp.of_discrete

private lemma isLocalDP_piKernelDep {D : Type*} :
    ∀ {m : ℕ} {Zk : Fin m → Type*} [∀ k, Fintype (Zk k)]
      (M : ∀ k : Fin m, D → Zk k → ℝ) (ε δ : Fin m → ℝ),
      (∀ k, IsDiscreteMarkovKernel (M k)) → (∀ k, IsLocalDP (M k) (ε k) (δ k)) →
      IsLocalDP (fun (x : D) (z : ∀ k : Fin m, Zk k) ↦ ∏ k : Fin m, M k x (z k))
        (∑ k : Fin m, ε k) (∑ k : Fin m, δ k)
  | 0, Zk, _, M, ε, δ, _, _ => by rw [isLocalDP_iff]; intro x x' S; simp
  | m + 1, Zk, _, M, ε, δ, hK, hLDP => by
    classical
    let e : (Zk 0 × ∀ k : Fin m, Zk k.succ) ≃ (∀ k : Fin (m + 1), Zk k) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun z ↦ (z 0, Fin.tail z),
        left_inv := fun ⟨z₀, z'⟩ ↦ Prod.ext rfl (Fin.tail_cons z₀ z'),
        right_inv := fun z ↦ Fin.cons_self_tail z }
    let Mtail : D → (∀ k : Fin m, Zk k.succ) → ℝ := fun x z' ↦ ∏ k : Fin m, M k.succ x (z' k)
    have hKtail : IsDiscreteMarkovKernel Mtail := by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      refine ⟨fun x z' ↦ Finset.prod_nonneg fun k _ ↦ (hK k.succ).nonneg x (z' k), fun x ↦ ?_⟩
      simp only [Mtail]
      rw [← Fintype.prod_sum (fun (k : Fin m) (zk : Zk k.succ) ↦ M k.succ x zk),
        Finset.prod_congr rfl fun k _ ↦ (hK k.succ).sum_eq_one x, Finset.prod_const_one]
    have hLDPtail : IsLocalDP Mtail (∑ k : Fin m, ε k.succ) (∑ k : Fin m, δ k.succ) :=
      isLocalDP_piKernelDep (fun k ↦ M k.succ) (fun k ↦ ε k.succ) (fun k ↦ δ k.succ)
        (fun k ↦ hK k.succ) (fun k ↦ hLDP k.succ)
    have hprod : IsLocalDP (prodKernel (M 0) Mtail)
        (ε 0 + ∑ k : Fin m, ε k.succ) (δ 0 + ∑ k : Fin m, δ k.succ) := by
      rw [isLocalDP_iff_isApproxDP]
      exact ((isLocalDP_iff_isApproxDP (M 0) (ε 0) (δ 0)).mp (hLDP 0)).prodKernel
        ((isLocalDP_iff_isApproxDP Mtail _ _).mp hLDPtail) (hK 0) hKtail
    rw [Fin.sum_univ_succ ε, Fin.sum_univ_succ δ, isLocalDP_iff]
    intro x x' S
    let S' : Finset (Zk 0 × ∀ k : Fin m, Zk k.succ) := Finset.univ.filter fun p ↦ e p ∈ S
    have hsum_eq : ∀ w : D,
        (∑ z ∈ S, ∏ k : Fin (m + 1), M k w (z k)) = ∑ p ∈ S', prodKernel (M 0) Mtail w p := by
      intro w
      calc
        (∑ z ∈ S, ∏ k : Fin (m + 1), M k w (z k))
            = ∑ z : (∀ k : Fin (m + 1), Zk k),
                if z ∈ S then ∏ k : Fin (m + 1), M k w (z k) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ p : Zk 0 × ∀ k : Fin m, Zk k.succ,
              if e p ∈ S then ∏ k : Fin (m + 1), M k w (e p k) else 0 :=
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        _ = ∑ p ∈ S', prodKernel (M 0) Mtail w p := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨z₀, z'⟩ _ ↦ ?_
          split_ifs
          · simp [prodKernel_apply, Mtail, e, Fin.prod_univ_succ]
          · rfl
    rw [hsum_eq x, hsum_eq x']
    exact (isLocalDP_iff.mp hprod) S'

/-- Additive $(\sum_k \varepsilon_k, \sum_k \delta_k)$-local differential privacy composition for
`productPureLDPProtocol`. -/
theorem isLocalDP_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {ε δ : Fin f → ℝ} (hLDP : ∀ k : Fin f, IsLocalDP (P k).combinedKernel (ε k) (δ k)) :
    IsLocalDP (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).combinedKernel
      (∑ k : Fin f, ε k) (∑ k : Fin f, δ k) := by
  let M : ∀ k : Fin f, (∀ j : Fin f, Xk j) → Yk k → ℝ := fun k x yk ↦ (P k).combinedKernel (x k) yk
  have hK : ∀ k : Fin f, IsDiscreteMarkovKernel (M k) :=
    fun k x ↦ (P k).isKernel ((P k).encode (x k))
  have hM_LDP : ∀ k : Fin f, IsLocalDP (M k) (ε k) (δ k) := by
    intro k; rw [isLocalDP_iff]; intro x x' S; exact (isLocalDP_iff.mp (hLDP k)) S
  exact isLocalDP_piKernelDep M ε δ hK hM_LDP

/-- Additive $(\sum_k \varepsilon_k)$-pure local differential privacy composition for
`productPureLDPProtocol`. -/
theorem isPureLocalDP_productPureLDPProtocol {f : ℕ} {Xk Uk Yk : Fin f → Type*}
    [∀ k : Fin f, Fintype (Yk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (P : ∀ k : Fin f, PureLDPProtocol (Xk k) (Uk k) (Yk k))
    (hp : ∀ k : Fin f, (P k).p = p) (hq : ∀ k : Fin f, (P k).q = q)
    {ε : Fin f → ℝ} (hε : ∀ k : Fin f, IsPureLocalDP (P k).combinedKernel (ε k)) :
    IsPureLocalDP (productPureLDPProtocol p q hp0 hpq hq1 P hp hq).combinedKernel
      (∑ k : Fin f, ε k) := by
  rw [isPureLocalDP_iff]
  have h0 : (0 : ℝ) = ∑ _k : Fin f, (0 : ℝ) := by simp
  rw [h0]
  exact isLocalDP_productPureLDPProtocol p q hp0 hpq hq1 P hp hq fun k ↦ (hε k).isLocalDP le_rfl

/-- Mutual independence of all feature-value support indicators
$\{y \mapsto \mathbb{S}_{(k, v)}(y)\}_{(k, v) \in \Sigma k, X_k}$ when each coordinate of
`productPureLDPProtocol` uses Unary Encoding `unaryEncodingProtocol`. -/
theorem iIndepFun_productUnaryEncoding_supportIndicator {f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (x₀ : ∀ k : Fin f, Xk k) :
    iIndepFun
      (fun (kv : Σ k : Fin f, Xk k) (y : ∀ k : Fin f, Xk k → Bool) ↦
        (productPureLDPProtocol p q hp0 hpq hq1
          (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).supportIndicator kv y)
      ((productPureLDPProtocol p q hp0 hpq hq1
        (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).toMeasure x₀) := by
  let U := fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1
  let Pprod := productPureLDPProtocol p q hp0 hpq hq1 U (fun _ ↦ rfl) (fun _ ↦ rfl)
  let hRR := isDiscreteMarkovKernel_randomizedResponseKernel
    hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1
  let μFlat : Measure ((Σ k : Fin f, Xk k) → Bool) :=
    Measure.pi fun kv : Σ k : Fin f, Xk k ↦ hRR.toMeasure (decide (kv.2 = x₀ kv.1))
  let uncurry : ((Σ k : Fin f, Xk k) → Bool) ≃ (∀ k : Fin f, Xk k → Bool) :=
    { toFun := fun z k v ↦ z ⟨k, v⟩, invFun := fun y kv ↦ y kv.1 kv.2,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmap_eq : Pprod.toMeasure x₀ = μFlat.map uncurry := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    have huncurry_pre : uncurry ⁻¹' {y} = {uncurry.symm y} := by
      ext z; simp [uncurry.eq_symm_apply]
    rw [Measure.map_apply (measurable_of_finite uncurry) (measurableSet_singleton y), huncurry_pre,
      Measure.pi_singleton]
    have hprod_sig :
        (∏ kv : Σ k : Fin f, Xk k, (hRR.toMeasure (decide (kv.2 = x₀ kv.1))) {uncurry.symm y kv}) =
          ∏ k : Fin f, ∏ v : Xk k, (hRR.toMeasure (decide (v = x₀ k))) {y k v} :=
      Fintype.prod_sigma' (fun k v ↦ (hRR.toMeasure (decide (v = x₀ k))) {y k v})
    rw [hprod_sig, toMeasure_productPureLDPProtocol_eq_pi p q hp0 hpq hq1 U
        (fun _ ↦ rfl) (fun _ ↦ rfl) x₀, Measure.pi_singleton]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [toMeasure_unaryEncoding_eq_pi (Xk k) p q hp0 hpq hq1 (x₀ k), Measure.pi_singleton]
  have hpi :
      iIndepFun (fun (kv : Σ k : Fin f, Xk k) (z : (Σ k : Fin f, Xk k) → Bool) ↦ z kv) μFlat :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let boolToReal : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hcomp := hpi.comp (fun _ ↦ boolToReal) (fun _ ↦ measurable_of_finite boolToReal)
  have hcomp' :
      iIndepFun (fun (kv : Σ k : Fin f, Xk k) z ↦ Pprod.supportIndicator kv (uncurry z)) μFlat := by
    refine (iIndepFun_congr (fun ⟨k, v⟩ ↦ ae_of_all _ fun z ↦ ?_)).mpr hcomp
    dsimp only [Function.comp_apply]
    have hsupp := supportIndicator_productPureLDPProtocol p q hp0 hpq hq1
      U (fun _ ↦ rfl) (fun _ ↦ rfl) k v (uncurry z)
    change Pprod.supportIndicator ⟨k, v⟩ (uncurry z) = boolToReal (z ⟨k, v⟩)
    rw [hsupp, PureLDPProtocol.supportIndicator_apply]
    by_cases hz : z ⟨k, v⟩ = true
    · have hmem : v ∈ (U k).support (uncurry z k) := hz
      simp [(U k).toBasis.supportIndicator_of_mem hmem, boolToReal, hz]
    · have hnotMem : v ∉ (U k).support (uncurry z k) := hz
      have hzf : z ⟨k, v⟩ = false := Bool.eq_false_iff.mpr hz
      simp [(U k).toBasis.supportIndicator_of_notMem hnotMem, boolToReal, hzf]
  change iIndepFun Pprod.supportIndicator (Pprod.toMeasure x₀)
  rw [hmap_eq]
  exact iIndepFun_of_map (measurable_of_finite uncurry)
    (fun kv ↦ measurable_of_finite (Pprod.supportIndicator kv)) hcomp'

end ProductPureProtocols

end PaperLib.InformationTheory
