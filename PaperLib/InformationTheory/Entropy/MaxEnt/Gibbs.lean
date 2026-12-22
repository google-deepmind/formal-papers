module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete Gibbs Exponential Families, Entropy, and Softmax

Uniform and convexity API for finite-alphabet probability distributions
(`ProbabilityTheory.IsProbDist`), discrete Shannon entropy, discrete Jensen–Shannon divergence,
softmax probability normalization (reusing `Finset.softmax`), categorical cross-entropy and
Kullback–Leibler equality rigidity, and prior-tilted Gibbs exponential families with exact
coordinate partial derivatives and log-partition convexity.

## Main definitions

- `PaperLib.InformationTheory.discreteEntropy`: real-valued discrete Shannon entropy
  $H_{\mathbb{R}}(p) = \sum_{x \in X} -p(x) \log p(x)$.
- `PaperLib.InformationTheory.discreteJSD`: discrete Jensen–Shannon divergence $D_{\mathrm{JS}}$.
- `PaperLib.InformationTheory.crossEntropy`: categorical cross-entropy $H_\times(t, p)$.
- `PaperLib.InformationTheory.gibbsWeight`, `PaperLib.InformationTheory.gibbsPartitionFn`,
  `PaperLib.InformationTheory.gibbsLogPartition`, `PaperLib.InformationTheory.gibbsDist`:
  prior-tilted Gibbs exponential-family weights, partition function, log-partition function,
  and normalized probability distribution.

## Main results

- **Finite probability simplex extensions**: `PaperLib.ProbabilityTheory.isProbDist_uniform`,
  `PaperLib.ProbabilityTheory.convex_isProbDist`.
- **Discrete Shannon entropy**: `PaperLib.InformationTheory.discreteEntropy_def`,
  `PaperLib.InformationTheory.discreteEntropy_toProbDist`,
  `PaperLib.InformationTheory.discreteEntropy_nonneg`,
  `PaperLib.InformationTheory.discreteEntropy_le_log_card`,
  `PaperLib.InformationTheory.discreteEntropy_eq_log_card_iff`,
  `PaperLib.InformationTheory.add_mul_discreteEntropy_le`,
  `PaperLib.InformationTheory.add_mul_discreteEntropy_eq_iff`,
  `PaperLib.InformationTheory.concaveOn_discreteEntropy`.
- **Discrete Jensen–Shannon divergence**: `PaperLib.InformationTheory.discreteJSD_def`,
  `PaperLib.InformationTheory.discreteJSD_comm`, `PaperLib.InformationTheory.discreteJSD_self`,
  `PaperLib.InformationTheory.discreteJSD_eq_entropy_sub`,
  `PaperLib.InformationTheory.discreteJSD_nonneg`,
  `PaperLib.InformationTheory.discreteJSD_eq_zero_iff`,
  `PaperLib.InformationTheory.toReal_jensenShannonDiv_eq_discreteJSD`.
- **Softmax simplex membership and categorical cross-entropy**:
  `PaperLib.InformationTheory.isProbDist_univ_softmax`,
  `PaperLib.InformationTheory.crossEntropy_def`,
  `PaperLib.InformationTheory.discreteKLDiv_eq_zero_of_isProbDist_iff`,
  `PaperLib.InformationTheory.crossEntropy_eq_discreteEntropy_add_klDiv`,
  `PaperLib.InformationTheory.discreteEntropy_le_crossEntropy`,
  `PaperLib.InformationTheory.crossEntropy_eq_discreteEntropy_iff`.
- **Prior-tilted Gibbs exponential families**: `PaperLib.InformationTheory.gibbsWeight_def`,
  `PaperLib.InformationTheory.gibbsWeight_apply`,
  `PaperLib.InformationTheory.gibbsPartitionFn_def`,
  `PaperLib.InformationTheory.gibbsLogPartition_def`,
  `PaperLib.InformationTheory.gibbsLogPartition_one_eq_logSumExp`,
  `PaperLib.InformationTheory.gibbsDist_def`, `PaperLib.InformationTheory.gibbsDist_apply`,
  `PaperLib.InformationTheory.gibbsWeight_nonneg`, `PaperLib.InformationTheory.gibbsWeight_pos`,
  `PaperLib.InformationTheory.gibbsPartitionFn_pos`,
  `PaperLib.InformationTheory.gibbsDist_nonneg`, `PaperLib.InformationTheory.gibbsDist_pos`,
  `PaperLib.InformationTheory.gibbsDist_pos_iff`,
  `PaperLib.InformationTheory.isProbDist_gibbsDist`,
  `PaperLib.InformationTheory.gibbsDist_one_eq_softmax`,
  `PaperLib.InformationTheory.log_gibbsDist_eq`,
  `PaperLib.InformationTheory.hasDerivAt_gibbsPartitionFn_coord`,
  `PaperLib.InformationTheory.hasDerivAt_gibbsLogPartition_coord`,
  `PaperLib.InformationTheory.hasDerivAt_gibbsDist_coord`,
  `PaperLib.InformationTheory.convexOn_gibbsLogPartition`.

## References

- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Physical Review 106 (1957),
  620–630. DOI `10.1103/physrev.106.620`.
- J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Transactions on Information
  Theory 37 (1991), 145–151. DOI `10.1109/18.61115`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`.
- M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Now Publishers, 2008. ISBN `978-1-60198-184-4`, DOI `10.1561/9781601981851`.
* Kenneth Bogert, Matthew Kothe, *The Principle of Uncertain Maximum Entropy*, arXiv:2305.09868
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory

/-! ### Uniform distribution and simplex convexity extensions -/

namespace PaperLib.ProbabilityTheory

section SimplexExtensions

variable {X : Type*}

/-- On a nonempty finite type $X$, the uniform distribution $u_X(x) = |X|^{-1}$ is a discrete
probability distribution. -/
theorem isProbDist_uniform [Fintype X] [Nonempty X] :
    IsProbDist (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The set of discrete probability distributions on a finite type $X$ is convex. -/
theorem convex_isProbDist [Fintype X] :
    Convex ℝ {p : X → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, isProbDist_iff]
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one, hab]

end SimplexExtensions

end PaperLib.ProbabilityTheory

namespace PaperLib.InformationTheory

open PaperLib.ProbabilityTheory

/-! ### Discrete Shannon entropy and Jensen–Shannon divergence -/

section EntropyAndJSD

variable {X : Type*}

private lemma toProbDist_injective :
    Function.Injective (PMF.toProbDist : PMF X → X → ℝ) := by
  intro p q hpq
  ext x
  have hx := congrFun hpq x
  simp only [PMF.toProbDist_apply] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).1 hx

private lemma toProbDist_uniformFintype [Fintype X] [Nonempty X] :
    (PMF.uniformFintype X).toProbDist = fun _ : X ↦ (Fintype.card X : ℝ)⁻¹ := by
  ext x
  rw [PMF.toProbDist_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma toProbDist_mix {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) :
    (p.mix hab q).toProbDist = fun x ↦ (a : ℝ) * p.toProbDist x + (b : ℝ) * q.toProbDist x := by
  ext x
  rw [PMF.toProbDist_apply, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    PMF.toProbDist_apply, PMF.toProbDist_apply]

/-- Real-valued discrete Shannon entropy $H_{\mathbb{R}}(p) = \sum_{x \in X} -p(x) \log p(x)$ of
a function $p : X \to \mathbb{R}$ on a finite type $X$, with $0 \log 0 = 0$. -/
@[expose]
def discreteEntropy [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

/-- Definitional unfolding of `discreteEntropy`. -/
lemma discreteEntropy_def [Fintype X] (p : X → ℝ) :
    discreteEntropy p = ∑ x, Real.negMulLog (p x) :=
  rfl

/-- For `p : PMF X`, `discreteEntropy p.toProbDist` equals `pmfShannonEntropyReal p`. -/
@[simp]
theorem discreteEntropy_toProbDist [Fintype X] (p : PMF X) :
    discreteEntropy p.toProbDist = pmfShannonEntropyReal p := by
  rw [discreteEntropy_def, pmfShannonEntropyReal_def]
  rfl

private lemma discreteEntropy_toPMF [Fintype X] (p : X → ℝ) (hp : IsProbDist p) :
    pmfShannonEntropyReal hp.toPMF = discreteEntropy p := by
  rw [← discreteEntropy_toProbDist hp.toPMF, hp.toProbDist_toPMF]

/-- Discrete Shannon entropy of a discrete probability distribution is nonnegative. -/
theorem discreteEntropy_nonneg [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    0 ≤ discreteEntropy p := by
  rw [← discreteEntropy_toPMF p hp]
  exact pmfShannonEntropyReal_nonneg _

/-- Discrete Shannon entropy on a finite type $X$ satisfies $H_{\mathbb{R}}(p) \le \log |X|$. -/
theorem discreteEntropy_le_log_card [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    discreteEntropy p ≤ Real.log (Fintype.card X) := by
  rw [← discreteEntropy_toPMF p hp]
  exact pmfShannonEntropyReal_le_log_card _

/-- Discrete Shannon entropy attains $\log |X|$ if and only if $p$ is the uniform distribution on
$X$. -/
theorem discreteEntropy_eq_log_card_iff [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    discreteEntropy p = Real.log (Fintype.card X) ↔
      p = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by
  obtain ⟨x₀, _⟩ := hp.exists_pos
  have hne : Nonempty X := ⟨x₀⟩
  rw [← discreteEntropy_toPMF p hp, pmfShannonEntropyReal_eq_log_card_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ toProbDist_injective ?_⟩
  · rw [← hp.toProbDist_toPMF, h, toProbDist_uniformFintype]
  · rw [hp.toProbDist_toPMF, toProbDist_uniformFintype, h]

/-- **Concavity of discrete Shannon entropy**: for nonnegative weights $a, b \ge 0$ with
$a + b = 1$ and discrete probability distributions $p, q$ on $X$,
$a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q) \le H_{\mathbb{R}}(a p + b q)$. -/
theorem add_mul_discreteEntropy_le [Fintype X] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    a * discreteEntropy p + b * discreteEntropy q ≤
      discreteEntropy (fun x ↦ a * p x + b * q x) := by
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.coe_injective hab
  have hmix : (fun x ↦ a * p x + b * q x) = (hp.toPMF.mix hab' hq.toPMF).toProbDist := by
    rw [toProbDist_mix, hp.toProbDist_toPMF, hq.toProbDist_toPMF]
    rfl
  rw [hmix, discreteEntropy_toProbDist, ← discreteEntropy_toPMF p hp,
    ← discreteEntropy_toPMF q hq]
  exact add_mul_pmfShannonEntropyReal_le_mix hab' hp.toPMF hq.toPMF

/-- **Strict concavity equality characterization for discrete Shannon entropy**: for strictly
positive weights $a, b > 0$ with $a + b = 1$ and discrete probability distributions $p, q$ on $X$,
$a H_{\mathbb{R}}(p) + b H_{\mathbb{R}}(q) = H_{\mathbb{R}}(a p + b q)$ if and only if
$p = q$. -/
theorem add_mul_discreteEntropy_eq_iff [Fintype X] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    a * discreteEntropy p + b * discreteEntropy q =
      discreteEntropy (fun x ↦ a * p x + b * q x) ↔ p = q := by
  let a' : ℝ≥0 := ⟨a, ha.le⟩
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have ha' : 0 < a' := ha
  have hb' : 0 < b' := hb
  have hab' : a' + b' = 1 := NNReal.coe_injective hab
  have hmix : (fun x ↦ a * p x + b * q x) = (hp.toPMF.mix hab' hq.toPMF).toProbDist := by
    rw [toProbDist_mix, hp.toProbDist_toPMF, hq.toProbDist_toPMF]
    rfl
  rw [hmix, discreteEntropy_toProbDist, ← discreteEntropy_toPMF p hp,
    ← discreteEntropy_toPMF q hq, show a = (a' : ℝ) from rfl, show b = (b' : ℝ) from rfl,
    add_mul_pmfShannonEntropyReal_eq_mix_iff ha' hb' hab' hp.toPMF hq.toPMF]
  refine ⟨fun h ↦ ?_, fun h ↦ toProbDist_injective ?_⟩
  · rw [← hp.toProbDist_toPMF, ← hq.toProbDist_toPMF, h]
  · rw [hp.toProbDist_toPMF, hq.toProbDist_toPMF, h]

/-- Discrete Shannon entropy is concave on the simplex of discrete probability distributions on
$X$. -/
theorem concaveOn_discreteEntropy [Fintype X] :
    ConcaveOn ℝ {p : X → ℝ | IsProbDist p} discreteEntropy :=
  ⟨convex_isProbDist, fun _ hp _ hq _ _ ha hb hab ↦
    add_mul_discreteEntropy_le ha hb hab hp hq⟩

/-- Discrete Jensen–Shannon divergence between $p, q : X \to \mathbb{R}$ on a finite type $X$:
$D_{\mathrm{JS}}(p, q) = \tfrac{1}{2} D_{\mathrm{KL}}(p \Vert \tfrac{p+q}{2}) +
\tfrac{1}{2} D_{\mathrm{KL}}(q \Vert \tfrac{p+q}{2})$. -/
@[expose]
def discreteJSD [Fintype X] (p q : X → ℝ) : ℝ :=
  2⁻¹ * discreteKLDiv p (fun x ↦ 2⁻¹ * p x + 2⁻¹ * q x) +
    2⁻¹ * discreteKLDiv q (fun x ↦ 2⁻¹ * p x + 2⁻¹ * q x)

/-- Definitional unfolding of `discreteJSD`. -/
lemma discreteJSD_def [Fintype X] (p q : X → ℝ) :
    discreteJSD p q =
      2⁻¹ * discreteKLDiv p (fun x ↦ 2⁻¹ * p x + 2⁻¹ * q x) +
        2⁻¹ * discreteKLDiv q (fun x ↦ 2⁻¹ * p x + 2⁻¹ * q x) :=
  rfl

/-- Symmetry of discrete Jensen–Shannon divergence:
$D_{\mathrm{JS}}(p, q) = D_{\mathrm{JS}}(q, p)$. -/
theorem discreteJSD_comm [Fintype X] (p q : X → ℝ) :
    discreteJSD p q = discreteJSD q p := by
  simp only [discreteJSD_def, add_comm (2⁻¹ * p _)]
  rw [add_comm]

/-- Discrete Jensen–Shannon divergence from any function $p : X \to \mathbb{R}$ to itself is
zero. -/
@[simp, grind =]
theorem discreteJSD_self [Fintype X] (p : X → ℝ) :
    discreteJSD p p = 0 := by
  have hmid : (fun x ↦ (2⁻¹ : ℝ) * p x + 2⁻¹ * p x) = p := by
    ext x
    ring
  rw [discreteJSD_def, hmid, discreteKLDiv_self, mul_zero, add_zero]

private lemma half_mul_log_div_eq {z w : ℝ} (hw : w ≠ 0) :
    (2⁻¹ : ℝ) * (z * Real.log (z / w)) =
      -2⁻¹ * Real.negMulLog z - 2⁻¹ * z * Real.log w := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Real.negMulLog, Real.log_div hz hw]
    ring

/-- **Jensen–Shannon entropy-difference identity**: for discrete probability distributions $p, q$
on a finite type $X$,
$D_{\mathrm{JS}}(p, q) = H_{\mathbb{R}}\!\left(\tfrac{p+q}{2}\right) -
\tfrac{1}{2}\bigl(H_{\mathbb{R}}(p) + H_{\mathbb{R}}(q)\bigr)$. -/
theorem discreteJSD_eq_entropy_sub [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    discreteJSD p q =
      discreteEntropy (fun x ↦ 2⁻¹ * p x + 2⁻¹ * q x) -
        (2⁻¹ * discreteEntropy p + 2⁻¹ * discreteEntropy q) := by
  rw [discreteJSD_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  simp only [discreteEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set u := p x
  set v := q x
  set w := (2⁻¹ : ℝ) * u + 2⁻¹ * v
  have hu : 0 ≤ u := hp.nonneg x
  have hv : 0 ≤ v := hq.nonneg x
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · have hw0' : (2⁻¹ : ℝ) * u + 2⁻¹ * v = 0 := hw0
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hw0, hu0, hv0]
  · rw [half_mul_log_div_eq hw_ne, half_mul_log_div_eq hw_ne]
    simp only [Real.negMulLog]
    dsimp only [w]
    ring

/-- Discrete Jensen–Shannon divergence between discrete probability distributions is nonnegative. -/
theorem discreteJSD_nonneg [Fintype X] {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    0 ≤ discreteJSD p q := by
  rw [discreteJSD_eq_entropy_sub hp hq]
  linarith [add_mul_discreteEntropy_le (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hp hq]

/-- For discrete probability distributions $p, q$ on $X$, $D_{\mathrm{JS}}(p, q) = 0$ if and only
if $p = q$. -/
theorem discreteJSD_eq_zero_iff [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    discreteJSD p q = 0 ↔ p = q := by
  rw [discreteJSD_eq_entropy_sub hp hq, sub_eq_zero, eq_comm,
    add_mul_discreteEntropy_eq_iff (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hp hq]

/-- For `p, q : PMF X` on a finite measurable singleton space $X$, the real value of
`jensenShannonDiv p.toMeasure q.toMeasure` coincides with
`discreteJSD p.toProbDist q.toProbDist`. -/
theorem toReal_jensenShannonDiv_eq_discreteJSD [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    (jensenShannonDiv p.toMeasure q.toMeasure).toReal =
      discreteJSD p.toProbDist q.toProbDist := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  rw [← pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv p q,
    discreteJSD_eq_entropy_sub p.isProbDist_toProbDist q.isProbDist_toProbDist,
    ← discreteEntropy_toProbDist (p.mix hhalf q), ← discreteEntropy_toProbDist p,
    ← discreteEntropy_toProbDist q, toProbDist_mix hhalf p q, NNReal.coe_inv, NNReal.coe_ofNat]

end EntropyAndJSD

/-! ### Softmax simplex membership, categorical cross-entropy, and Gibbs' inequality -/

section SoftmaxAndCrossEntropy

variable {X : Type*}

/-- On a nonempty finite type $X$, `Finset.univ.softmax z` is a discrete probability
distribution. -/
theorem isProbDist_univ_softmax [Fintype X] [Nonempty X] (z : X → ℝ) :
    IsProbDist (Finset.univ.softmax z) :=
  isProbDist_iff.2
    ⟨Finset.softmax_nonneg Finset.univ z, Finset.sum_softmax Finset.univ_nonempty z⟩

/-- Categorical cross-entropy $H_\times(t, p) = -\sum_{x \in X} t(x) \log p(x)$ of a target
$t : X \to \mathbb{R}$ relative to $p : X \to \mathbb{R}$ on a finite type $X$. -/
@[expose]
def crossEntropy [Fintype X] (t p : X → ℝ) : ℝ :=
  -∑ x, t x * Real.log (p x)

/-- Definitional unfolding of `crossEntropy`. -/
lemma crossEntropy_def [Fintype X] (t p : X → ℝ) :
    crossEntropy t p = -∑ x, t x * Real.log (p x) :=
  rfl

private lemma discreteKL_summand_nonneg' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma discreteKL_summand_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : u * Real.log (u / v) - (u - v) = 0 ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; by_cases hu0 : u = 0 <;> simp [hu0]⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · simp only [zero_mul, zero_sub, neg_eq_zero] at heq
    exact heq.symm
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    by_contra hne
    have hdiv_ne : v / u ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hu_pos.ne').1 h).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos) hdiv_ne
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hu_pos
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

/-- **Equality in Gibbs' inequality**: for discrete probability distributions $p, q$ on $X$
such that $q(x) = 0 \implies p(x) = 0$, $D_{\mathrm{KL}}(p \Vert q) = 0$ if and only if
$p = q$. -/
theorem discreteKLDiv_eq_zero_of_isProbDist_iff [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  have hsum_eq : discreteKLDiv p q = ∑ x, (p x * Real.log (p x / q x) - (p x - q x)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self,
      sub_zero, discreteKLDiv_eq_sum]
  rw [hsum_eq, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    discreteKL_summand_nonneg' (hp.nonneg x) (hq.nonneg x) (hsupp x)]
  simp_rw [discreteKL_summand_eq_zero_iff (hp.nonneg _) (hq.nonneg _) (hsupp _)]
  exact ⟨fun h ↦ funext fun x ↦ h x (Finset.mem_univ x), fun h x _ ↦ congrFun h x⟩

/-- **Cross-entropy decomposition**: whenever $p(x) = 0 \implies t(x) = 0$ for all $x \in X$,
$H_\times(t, p) = H_{\mathbb{R}}(t) + D_{\mathrm{KL}}(t \Vert p)$. -/
theorem crossEntropy_eq_discreteEntropy_add_klDiv [Fintype X] {t p : X → ℝ}
    (hsupp : ∀ x, p x = 0 → t x = 0) :
    crossEntropy t p = discreteEntropy t + discreteKLDiv t p := by
  rw [crossEntropy_def, discreteEntropy_def, discreteKLDiv_eq_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne (t x) 0 with htx | htx
  · simp [htx]
  · have hpx : p x ≠ 0 := mt (hsupp x) htx
    rw [Real.negMulLog, Real.log_div htx hpx]
    ring

/-- **Gibbs' cross-entropy inequality**: for discrete probability distributions $t, p$ on $X$
such that $p(x) = 0 \implies t(x) = 0$, $H_{\mathbb{R}}(t) \le H_\times(t, p)$. -/
theorem discreteEntropy_le_crossEntropy [Fintype X] {t p : X → ℝ}
    (ht : IsProbDist t) (hp : IsProbDist p) (hsupp : ∀ x, p x = 0 → t x = 0) :
    discreteEntropy t ≤ crossEntropy t p := by
  rw [crossEntropy_eq_discreteEntropy_add_klDiv hsupp]
  exact le_add_of_nonneg_right
    (discreteKLDiv_nonneg ht.nonneg hp.nonneg ht.sum_eq_one hp.sum_eq_one hsupp)

/-- **Equality in Gibbs' cross-entropy inequality**: for discrete probability distributions $t, p$
on $X$ such that $p(x) = 0 \implies t(x) = 0$, $H_\times(t, p) = H_{\mathbb{R}}(t)$ if and only
if $p = t$. -/
theorem crossEntropy_eq_discreteEntropy_iff [Fintype X] {t p : X → ℝ}
    (ht : IsProbDist t) (hp : IsProbDist p) (hsupp : ∀ x, p x = 0 → t x = 0) :
    crossEntropy t p = discreteEntropy t ↔ p = t := by
  rw [crossEntropy_eq_discreteEntropy_add_klDiv hsupp, add_eq_left,
    discreteKLDiv_eq_zero_of_isProbDist_iff ht hp hsupp, eq_comm]

end SoftmaxAndCrossEntropy

/-! ### Prior-tilted Gibbs exponential families and log-partition calculus -/

section GibbsFamily

variable {X ι : Type*}

/-- Unnormalized prior-tilted Gibbs weight
$w_{q,\lambda}(x) = q(x) \exp\bigl(\sum_{k \in I} \lambda_k \phi_k(x)\bigr)$. -/
@[expose]
def gibbsWeight [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) : ℝ :=
  q x * Real.exp (∑ k, lam k * φ k x)

/-- Definitional unfolding of `gibbsWeight`. -/
lemma gibbsWeight_def [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    gibbsWeight q φ lam = fun x ↦ q x * Real.exp (∑ k, lam k * φ k x) :=
  rfl

/-- Pointwise evaluation of `gibbsWeight`. -/
@[simp, grind =]
lemma gibbsWeight_apply [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    gibbsWeight q φ lam x = q x * Real.exp (∑ k, lam k * φ k x) :=
  rfl

/-- Partition function $Z_q(\lambda) = \sum_{x \in X} w_{q,\lambda}(x)$ of a prior-tilted Gibbs
exponential family. -/
@[expose]
def gibbsPartitionFn [Fintype X] [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) : ℝ :=
  ∑ x, gibbsWeight q φ lam x

/-- Definitional unfolding of `gibbsPartitionFn`. -/
lemma gibbsPartitionFn_def [Fintype X] [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    gibbsPartitionFn q φ lam = ∑ x, gibbsWeight q φ lam x :=
  rfl

/-- Log-partition function $\psi_q(\lambda) = \log Z_q(\lambda)$ of a prior-tilted Gibbs
exponential family. -/
@[expose]
def gibbsLogPartition [Fintype X] [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) : ℝ :=
  Real.log (gibbsPartitionFn q φ lam)

/-- Definitional unfolding of `gibbsLogPartition`. -/
lemma gibbsLogPartition_def [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    gibbsLogPartition q φ lam = Real.log (gibbsPartitionFn q φ lam) :=
  rfl

/-- For the unit prior $q \equiv 1$, the Gibbs log-partition function $\psi_1(\lambda)$ coincides
with `Finset.univ.logSumExp` of the linear potentials
$x \mapsto \sum_{k \in I} \lambda_k \phi_k(x)$. -/
theorem gibbsLogPartition_one_eq_logSumExp [Fintype X] [Fintype ι]
    (φ : ι → X → ℝ) (lam : ι → ℝ) :
    gibbsLogPartition (fun _ ↦ 1) φ lam =
      Finset.univ.logSumExp (fun x ↦ ∑ k, lam k * φ k x) := by
  simp [gibbsLogPartition_def, gibbsPartitionFn_def, Finset.logSumExp_def]

/-- Normalized Gibbs probability distribution $p_{q,\lambda}(x) = w_{q,\lambda}(x) / Z_q(\lambda)$.
-/
@[expose]
def gibbsDist [Fintype X] [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) : ℝ :=
  gibbsWeight q φ lam x / gibbsPartitionFn q φ lam

/-- Definitional unfolding of `gibbsDist`. -/
lemma gibbsDist_def [Fintype X] [Fintype ι] (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    gibbsDist q φ lam = fun x ↦ gibbsWeight q φ lam x / gibbsPartitionFn q φ lam :=
  rfl

/-- Pointwise evaluation of `gibbsDist`. -/
@[simp, grind =]
lemma gibbsDist_apply [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    gibbsDist q φ lam x = gibbsWeight q φ lam x / gibbsPartitionFn q φ lam :=
  rfl

/-- When $q(x) \ge 0$, every Gibbs weight $w_{q,\lambda}(x)$ is nonnegative. -/
theorem gibbsWeight_nonneg [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    0 ≤ gibbsWeight q φ lam x :=
  mul_nonneg (hq x) (Real.exp_pos _).le

/-- Whenever $q(x) > 0$, the Gibbs weight $w_{q,\lambda}(x)$ is strictly positive. -/
theorem gibbsWeight_pos [Fintype ι] {q : X → ℝ} {x : X} (hx : 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) :
    0 < gibbsWeight q φ lam x :=
  mul_pos hx (Real.exp_pos _)

/-- Whenever $q \ge 0$ on $X$ and $q(x_0) > 0$ for some $x_0 \in X$, the partition function
$Z_q(\lambda)$ is strictly positive for all $\lambda$. -/
theorem gibbsPartitionFn_pos [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    0 < gibbsPartitionFn q φ lam := by
  obtain ⟨x₀, hx₀⟩ := hq_pos
  rw [gibbsPartitionFn_def]
  exact lt_of_lt_of_le (gibbsWeight_pos hx₀ φ lam)
    (Finset.single_le_sum (fun x _ ↦ gibbsWeight_nonneg hq φ lam x) (Finset.mem_univ x₀))

/-- When $q \ge 0$ on $X$, every coordinate $p_{q,\lambda}(x)$ of the Gibbs distribution is
nonnegative. -/
theorem gibbsDist_nonneg [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    0 ≤ gibbsDist q φ lam x :=
  div_nonneg (gibbsWeight_nonneg hq φ lam x)
    (Finset.sum_nonneg fun y _ ↦ gibbsWeight_nonneg hq φ lam y)

/-- Whenever $q \ge 0$ on $X$, some $q(x_0) > 0$, and $q(x) > 0$, the Gibbs probability
$p_{q,\lambda}(x)$ is strictly positive. -/
theorem gibbsDist_pos [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) {x : X} (hx : 0 < q x) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    0 < gibbsDist q φ lam x :=
  div_pos (gibbsWeight_pos hx φ lam) (gibbsPartitionFn_pos hq hq_pos φ lam)

/-- Whenever $q \ge 0$ on $X$ and some $q(x_0) > 0$, $p_{q,\lambda}(x) > 0$ if and only if
$q(x) > 0$. -/
theorem gibbsDist_pos_iff [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    0 < gibbsDist q φ lam x ↔ 0 < q x := by
  have hZ : 0 < gibbsPartitionFn q φ lam := gibbsPartitionFn_pos hq hq_pos φ lam
  rw [gibbsDist_apply, div_pos_iff_of_pos_right hZ, gibbsWeight_apply,
    mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- Whenever $q \ge 0$ on $X$ and some $q(x_0) > 0$, $p_{q,\lambda}$ is a discrete probability
distribution on $X$. -/
theorem isProbDist_gibbsDist [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    IsProbDist (gibbsDist q φ lam) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ gibbsDist_nonneg hq φ lam x, ?_⟩
  have hZ : gibbsPartitionFn q φ lam ≠ 0 := (gibbsPartitionFn_pos hq hq_pos φ lam).ne'
  simp_rw [gibbsDist_apply, ← Finset.sum_div, ← gibbsPartitionFn_def, div_self hZ]

/-- For the unit prior $q \equiv 1$, the Gibbs distribution $p_{1,\lambda}$ coincides with
`Finset.univ.softmax` of the linear log-potentials $y \mapsto \sum_{k \in I} \lambda_k \phi_k(y)$.
-/
theorem gibbsDist_one_eq_softmax [Fintype X] [Fintype ι]
    (φ : ι → X → ℝ) (lam : ι → ℝ) (x : X) :
    gibbsDist (fun _ ↦ 1) φ lam x =
      Finset.univ.softmax (fun y ↦ ∑ k, lam k * φ k y) x := by
  simp [gibbsDist_apply, gibbsPartitionFn_def, gibbsWeight_apply, Finset.softmax_apply]

/-- On the positive prior locus $q(x) > 0$,
$\log p_{q,\lambda}(x) = \log q(x) + \sum_{k \in I} \lambda_k \phi_k(x) - \psi_q(\lambda)$. -/
theorem log_gibbsDist_eq [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) {x : X} (hx : 0 < q x) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    Real.log (gibbsDist q φ lam x) =
      Real.log (q x) + (∑ k, lam k * φ k x) - gibbsLogPartition q φ lam := by
  have hZ : 0 < gibbsPartitionFn q φ lam := gibbsPartitionFn_pos hq hq_pos φ lam
  have hw : 0 < gibbsWeight q φ lam x := gibbsWeight_pos hx φ lam
  rw [gibbsDist_apply, Real.log_div hw.ne' hZ.ne', gibbsWeight_apply,
    Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, gibbsLogPartition_def]

private lemma sum_update_mul_eq [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (k : ι) (t : ℝ) (f : ι → ℝ) :
    (∑ j, Function.update lam k t j * f j) =
      t * f k + ∑ j ∈ Finset.univ.erase k, lam j * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]

private lemma hasDerivAt_gibbsWeight_coord [Fintype ι] [DecidableEq ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (k : ι) (x : X) :
    HasDerivAt (fun t ↦ gibbsWeight q φ (Function.update lam k t) x)
      (gibbsWeight q φ lam x * φ k x) (lam k) := by
  set c : ℝ := ∑ j ∈ Finset.univ.erase k, lam j * φ j x
  have hlin : HasDerivAt (fun t : ℝ ↦ t * φ k x + c) (φ k x) (lam k) := by
    simpa using ((hasDerivAt_id (lam k)).mul_const (φ k x)).add_const c
  have hlin_val : lam k * φ k x + c = ∑ j, lam j * φ j x := by
    simp [c]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * φ k x + c))
      (Real.exp (∑ j, lam j * φ j x) * φ k x) (lam k) := by
    simpa [hlin_val] using hlin.exp
  have hmul : HasDerivAt (fun t : ℝ ↦ q x * Real.exp (t * φ k x + c))
      (q x * (Real.exp (∑ j, lam j * φ j x) * φ k x)) (lam k) :=
    hexp.const_mul (q x)
  have heq : (fun t : ℝ ↦ gibbsWeight q φ (Function.update lam k t) x) =
      fun t : ℝ ↦ q x * Real.exp (t * φ k x + c) := by
    ext t
    simp only [gibbsWeight_apply, sum_update_mul_eq lam k t (fun j ↦ φ j x), c]
  rw [heq, gibbsWeight_apply, mul_assoc]
  exact hmul

/-- Coordinate partial derivative of the partition function:
$\frac{\partial Z_q}{\partial \lambda_k}(\lambda) = \sum_{x \in X} w_{q,\lambda}(x)\, \phi_k(x)$.
-/
theorem hasDerivAt_gibbsPartitionFn_coord [Fintype X] [Fintype ι] [DecidableEq ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) (k : ι) :
    HasDerivAt (fun t ↦ gibbsPartitionFn q φ (Function.update lam k t))
      (∑ x, gibbsWeight q φ lam x * φ k x) (lam k) := by
  have hsum := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦
    hasDerivAt_gibbsWeight_coord q φ lam k x
  have hfun : (∑ x : X, fun t ↦ gibbsWeight q φ (Function.update lam k t) x) =
      fun t ↦ gibbsPartitionFn q φ (Function.update lam k t) := by
    ext t
    simp [gibbsPartitionFn_def]
  rwa [hfun] at hsum

/-- Coordinate partial derivative of the log-partition function:
$\frac{\partial \psi_q}{\partial \lambda_k}(\lambda) = \sum_{x \in X} p_{q,\lambda}(x)\, \phi_k(x)$.
-/
theorem hasDerivAt_gibbsLogPartition_coord [Fintype X] [Fintype ι] [DecidableEq ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) (k : ι) :
    HasDerivAt (fun t ↦ gibbsLogPartition q φ (Function.update lam k t))
      (∑ x, gibbsDist q φ lam x * φ k x) (lam k) := by
  have hZ : 0 < gibbsPartitionFn q φ (Function.update lam k (lam k)) := by
    rw [Function.update_eq_self]
    exact gibbsPartitionFn_pos hq hq_pos φ lam
  have hlog := (hasDerivAt_gibbsPartitionFn_coord q φ lam k).log hZ.ne'
  rw [Function.update_eq_self] at hlog
  have hderiv : (∑ x, gibbsWeight q φ lam x * φ k x) / gibbsPartitionFn q φ lam =
      ∑ x, gibbsDist q φ lam x * φ k x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [gibbsDist_apply, div_mul_eq_mul_div]
  simpa only [gibbsLogPartition_def, hderiv] using hlog

/-- Coordinate partial derivative of the Gibbs distribution:
$\frac{\partial p_{q,\lambda}(x)}{\partial \lambda_k} =
p_{q,\lambda}(x)\bigl(\phi_k(x) - \sum_{x' \in X} p_{q,\lambda}(x')\,\phi_k(x')\bigr)$. -/
theorem hasDerivAt_gibbsDist_coord [Fintype X] [Fintype ι] [DecidableEq ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) (k : ι) (x : X) :
    HasDerivAt (fun t ↦ gibbsDist q φ (Function.update lam k t) x)
      (gibbsDist q φ lam x * (φ k x - ∑ x', gibbsDist q φ lam x' * φ k x')) (lam k) := by
  have hZ : 0 < gibbsPartitionFn q φ (Function.update lam k (lam k)) := by
    rw [Function.update_eq_self]
    exact gibbsPartitionFn_pos hq hq_pos φ lam
  have hdiv := (hasDerivAt_gibbsWeight_coord q φ lam k x).div
    (hasDerivAt_gibbsPartitionFn_coord q φ lam k) hZ.ne'
  rw [Function.update_eq_self, Pi.div_def] at hdiv
  have hZ_ne : gibbsPartitionFn q φ lam ≠ 0 := (gibbsPartitionFn_pos hq hq_pos φ lam).ne'
  have hderiv : (gibbsWeight q φ lam x * φ k x * gibbsPartitionFn q φ lam -
      gibbsWeight q φ lam x * ∑ x', gibbsWeight q φ lam x' * φ k x') /
        gibbsPartitionFn q φ lam ^ 2 =
      gibbsDist q φ lam x * (φ k x - ∑ x', gibbsDist q φ lam x' * φ k x') := by
    simp only [gibbsDist_apply, ← Finset.sum_div, div_mul_eq_mul_div]
    field_simp
  simpa only [gibbsDist_apply, hderiv] using hdiv

/-- **Convexity of the log-partition function**: whenever $q \ge 0$ on $X$ and $q(x_0) > 0$ for
some $x_0 \in X$, $\psi_q$ is convex on all of $\mathbb{R}^I$. -/
theorem convexOn_gibbsLogPartition [Fintype X] [Fintype ι] {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq_pos : ∃ x, 0 < q x) (φ : ι → X → ℝ) :
    ConvexOn ℝ Set.univ (gibbsLogPartition q φ) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set p₁ := gibbsDist q φ lam₁
  set p₂ := gibbsDist q φ lam₂
  set ψ₁ := gibbsLogPartition q φ lam₁
  set ψ₂ := gibbsLogPartition q φ lam₂
  have hp₁ : IsProbDist p₁ := isProbDist_gibbsDist hq hq_pos φ lam₁
  have hp₂ : IsProbDist p₂ := isProbDist_gibbsDist hq hq_pos φ lam₂
  have hpt : ∀ x : X, gibbsWeight q φ (a • lam₁ + b • lam₂) x / Real.exp (a * ψ₁ + b * ψ₂) ≤
      a * p₁ x + b * p₂ x := fun x ↦ by
    rcases eq_or_lt_of_le (hq x) with hqx0 | hqx_pos
    · have hw0 : gibbsWeight q φ (a • lam₁ + b • lam₂) x = 0 := by
        simp [gibbsWeight_apply, ← hqx0]
      rw [hw0, zero_div]
      exact add_nonneg (mul_nonneg ha (hp₁.nonneg x)) (mul_nonneg hb (hp₂.nonneg x))
    · have hp₁x : 0 < p₁ x := gibbsDist_pos hq hq_pos hqx_pos φ lam₁
      have hp₂x : 0 < p₂ x := gibbsDist_pos hq hq_pos hqx_pos φ lam₂
      have hlog_eq : a * Real.log (p₁ x) + b * Real.log (p₂ x) =
          Real.log (q x) + (∑ k, (a • lam₁ + b • lam₂) k * φ k x) - (a * ψ₁ + b * ψ₂) := by
        rw [log_gibbsDist_eq hq hq_pos hqx_pos φ lam₁, log_gibbsDist_eq hq hq_pos hqx_pos φ lam₂]
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        change a * (Real.log (q x) + ∑ k, lam₁ k * φ k x - ψ₁) +
            b * (Real.log (q x) + ∑ k, lam₂ k * φ k x - ψ₂) =
          Real.log (q x) + (a * ∑ k, lam₁ k * φ k x + b * ∑ k, lam₂ k * φ k x) -
            (a * ψ₁ + b * ψ₂)
        linear_combination Real.log (q x) * hab
      have hrpow_eq : p₁ x ^ a * p₂ x ^ b =
          gibbsWeight q φ (a • lam₁ + b • lam₂) x / Real.exp (a * ψ₁ + b * ψ₂) := by
        rw [Real.rpow_def_of_pos hp₁x, Real.rpow_def_of_pos hp₂x, ← Real.exp_add,
          mul_comm (Real.log (p₁ x)) a, mul_comm (Real.log (p₂ x)) b, hlog_eq,
          Real.exp_sub, Real.exp_add, Real.exp_log hqx_pos, gibbsWeight_apply]
      rw [← hrpow_eq]
      exact Real.geom_mean_le_arith_mean2_weighted ha hb hp₁x.le hp₂x.le hab
  have hZ_le : gibbsPartitionFn q φ (a • lam₁ + b • lam₂) ≤ Real.exp (a * ψ₁ + b * ψ₂) := by
    have hsum : gibbsPartitionFn q φ (a • lam₁ + b • lam₂) / Real.exp (a * ψ₁ + b * ψ₂) ≤ 1 := by
      rw [gibbsPartitionFn_def, Finset.sum_div]
      calc ∑ x, gibbsWeight q φ (a • lam₁ + b • lam₂) x / Real.exp (a * ψ₁ + b * ψ₂)
          ≤ ∑ x, (a * p₁ x + b * p₂ x) := Finset.sum_le_sum fun x _ ↦ hpt x
        _ = a * ∑ x, p₁ x + b * ∑ x, p₂ x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [hp₁.sum_eq_one, hp₂.sum_eq_one, mul_one, mul_one, hab]
    exact (div_le_one (Real.exp_pos _)).1 hsum
  have hZ_pos : 0 < gibbsPartitionFn q φ (a • lam₁ + b • lam₂) :=
    gibbsPartitionFn_pos hq hq_pos φ (a • lam₁ + b • lam₂)
  rw [gibbsLogPartition_def]
  exact (Real.log_le_log hZ_pos hZ_le).trans_eq (Real.log_exp _)

end GibbsFamily

end PaperLib.InformationTheory

end
