module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Fournier–Guillin Rate Function, Binomial $L^1$ Bounds, and Dyadic Haar Kantorovich–Rubinstein

Foundational geometric and probabilistic ingredients for the quantitative non-asymptotic empirical
$1$-Wasserstein convergence theorem on $\mathbb{R}^d$ under finite $q$-th moments ($q > 1$;
Fournier and Guillin, 2015, Theorem 1 for $p = 1$):

1. **Rate function and non-critical exponent condition** (`MeasureTheory.fournierGuillinRate`,
   `MeasureTheory.FournierGuillinExponentCond`): dimensional convergence rate ($n^{-1/2}$ for
   $d < 2$, $n^{-1/2}\log(1+n)$ for $d = 2$, $n^{-1/d}$ for $d > 2$, plus $n^{-(q-1)/q}$) together
   with nonnegativity, strict positivity, successor doubling, and the non-critical exponent
   condition.
2. **Sharp binomial $L^1$ deviation bounds**
   (`MeasureTheory.integral_abs_empiricalMeasureOfFintype_sub_measureReal_le_min`,
   `MeasureTheory.lintegral_ofReal_abs_empiricalMeasureOfFintype_sub_le`,
   `MeasureTheory.sum_min_two_mul_sqrt_div_le`): expected empirical frequency error on a measurable
   set $S$ bounded by $\min(2\mu(S), \sqrt{\mu(S)/\lvert \iota \rvert})$ and discrete
   Cauchy–Schwarz summation across finite families.
3. **Dyadic annuli, dyadic cells, and Haar-telescoping Kantorovich–Rubinstein bound**
   (`MeasureTheory.fournierGuillinCube`, `MeasureTheory.fournierGuillinAnnulus`,
   `MeasureTheory.fournierGuillinCell`,
   `MeasureTheory.wassersteinEDist_one_le_fournierGuillin_haar_tsum`): decomposition of
   $\mathbb{R}^d$ into disjoint dyadic annuli $B_k$ and resolution-$\ell$ cells $C_{k, \ell, F}$,
   controlling $W_1(\mu, \nu)$ by a weighted multiscale cell-discrepancy series.

## Main declarations

- `MeasureTheory.fournierGuillinRate`, `MeasureTheory.fournierGuillinRate_def`,
  `MeasureTheory.fournierGuillinRate_of_lt_two`, `MeasureTheory.fournierGuillinRate_two`,
  `MeasureTheory.fournierGuillinRate_of_two_lt`, `MeasureTheory.fournierGuillinRate_nonneg`,
  `MeasureTheory.fournierGuillinRate_pos`, `MeasureTheory.fournierGuillinRate_succ_le`
- `MeasureTheory.FournierGuillinExponentCond`, `MeasureTheory.fournierGuillinExponentCond_def`,
  `MeasureTheory.fournierGuillinExponentCond_iff`
- `MeasureTheory.empiricalMeasureOfFintype_real_eq`,
  `MeasureTheory.integral_abs_empiricalMeasureOfFintype_sub_measureReal_le_min`,
  `MeasureTheory.lintegral_ofReal_abs_empiricalMeasureOfFintype_sub_le`,
  `MeasureTheory.sum_min_two_mul_sqrt_div_le`
- `MeasureTheory.fournierGuillinCube`, `MeasureTheory.fournierGuillinCube_def`,
  `MeasureTheory.fournierGuillinAnnulus`, `MeasureTheory.fournierGuillinAnnulus_zero`,
  `MeasureTheory.fournierGuillinAnnulus_succ`, `MeasureTheory.fournierGuillinWidth`,
  `MeasureTheory.fournierGuillinWidth_def`, `MeasureTheory.fournierGuillinIoc`,
  `MeasureTheory.fournierGuillinIoc_def`, `MeasureTheory.fournierGuillinCell`,
  `MeasureTheory.fournierGuillinCell_def`, `MeasureTheory.measurableSet_fournierGuillinCube`,
  `MeasureTheory.measurableSet_fournierGuillinAnnulus`,
  `MeasureTheory.fournierGuillinAnnulus_subset_cube`,
  `MeasureTheory.pairwise_disjoint_fournierGuillinAnnulus`,
  `MeasureTheory.iUnion_fournierGuillinAnnulus`,
  `MeasureTheory.two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ`,
  `MeasureTheory.measurableSet_fournierGuillinCell`,
  `MeasureTheory.pairwise_disjoint_fournierGuillinCell`,
  `MeasureTheory.iUnion_fournierGuillinCell`,
  `MeasureTheory.wassersteinEDist_one_le_fournierGuillin_haar_tsum`

## References

* Yichen Zhou, Yanglei Song, Serdar Yüksel, *Robustness to Model Approximation, Model Learning
  From Data, and Sample Complexity in Wasserstein Regular MDPs*, arXiv:2410.14116 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Fournier–Guillin rate function and exponent condition -/

section RateAndCond

/-- The Fournier–Guillin non-asymptotic empirical $W_1$ convergence rate on $\mathbb{R}^d$ under a
finite $q$-th moment: $n^{-1/2} + n^{-(q-1)/q}$ for $d < 2$,
$n^{-1/2}\log(1+n) + n^{-(q-1)/q}$ for $d = 2$, and $n^{-1/d} + n^{-(q-1)/q}$ for $d > 2$. -/
def fournierGuillinRate (d : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  if d < 2 then (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-((q - 1) / q))
  else if d = 2 then
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)) + (n : ℝ) ^ (-((q - 1) / q))
  else (n : ℝ) ^ (-(1 / (d : ℝ))) + (n : ℝ) ^ (-((q - 1) / q))

/-- Definitional equation for `MeasureTheory.fournierGuillinRate`. -/
theorem fournierGuillinRate_def (d : ℕ) (q : ℝ) (n : ℕ) :
    fournierGuillinRate d q n =
      if d < 2 then (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-((q - 1) / q))
      else if d = 2 then
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)) + (n : ℝ) ^ (-((q - 1) / q))
      else (n : ℝ) ^ (-(1 / (d : ℝ))) + (n : ℝ) ^ (-((q - 1) / q)) := by
  rw [fournierGuillinRate]

/-- Evaluation of `MeasureTheory.fournierGuillinRate` in dimensions `d < 2`. -/
@[simp, grind =]
theorem fournierGuillinRate_of_lt_two {d : ℕ} (hd : d < 2) (q : ℝ) (n : ℕ) :
    fournierGuillinRate d q n = (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-((q - 1) / q)) := by
  rw [fournierGuillinRate_def]; split_ifs; rfl

/-- Evaluation of `MeasureTheory.fournierGuillinRate` in dimension `d = 2`. -/
@[simp, grind =]
theorem fournierGuillinRate_two (q : ℝ) (n : ℕ) :
    fournierGuillinRate 2 q n =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)) + (n : ℝ) ^ (-((q - 1) / q)) := by
  rw [fournierGuillinRate_def]; simp

/-- Evaluation of `MeasureTheory.fournierGuillinRate` in dimensions `2 < d`. -/
@[simp, grind =]
theorem fournierGuillinRate_of_two_lt {d : ℕ} (hd : 2 < d) (q : ℝ) (n : ℕ) :
    fournierGuillinRate d q n = (n : ℝ) ^ (-(1 / (d : ℝ))) + (n : ℝ) ^ (-((q - 1) / q)) := by
  rw [fournierGuillinRate_def]; split_ifs with h1 h2 <;> [omega; omega; rfl]

/-- `MeasureTheory.fournierGuillinRate d q n` is always nonnegative. -/
theorem fournierGuillinRate_nonneg (d : ℕ) (q : ℝ) (n : ℕ) :
    0 ≤ fournierGuillinRate d q n := by
  rw [fournierGuillinRate_def]
  have hlog : 0 ≤ Real.log (1 + (n : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  split_ifs <;> positivity

/-- `MeasureTheory.fournierGuillinRate d q n` is strictly positive for every `1 ≤ n`. -/
theorem fournierGuillinRate_pos (d : ℕ) (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < fournierGuillinRate d q n := by
  rw [fournierGuillinRate_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog : 0 ≤ Real.log (1 + (n : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  split_ifs <;> positivity

/-- Shifting the sample size from `n` to `n + 1` increases `MeasureTheory.fournierGuillinRate` by at
most a factor of `2` for `1 < q` and `1 ≤ n`. -/
theorem fournierGuillinRate_succ_le (d : ℕ) {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) :
    fournierGuillinRate d q (n + 1) ≤ 2 * fournierGuillinRate d q n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hrpow_anti : ∀ r : ℝ, r ≤ 0 → (((n + 1 : ℕ) : ℝ)) ^ r ≤ (n : ℝ) ^ r := fun r hr ↦
    Real.rpow_le_rpow_of_nonpos hn_pos hle hr
  have htail := hrpow_anti (-((q - 1) / q)) (by
    have : 0 < (q - 1) / q := div_pos (by linarith) (by linarith); linarith)
  have hhalf := hrpow_anti (-(1 / 2 : ℝ)) (by norm_num)
  rw [fournierGuillinRate_def, fournierGuillinRate_def]
  split_ifs with h1 h2
  · linarith [Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)),
      Real.rpow_nonneg hn_pos.le (-((q - 1) / q))]
  · have hlog_le : Real.log (1 + ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (1 + (n : ℝ)) := by
      have hsq : 1 + ((n + 1 : ℕ) : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith
      calc Real.log (1 + ((n + 1 : ℕ) : ℝ))
          ≤ Real.log ((1 + (n : ℝ)) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (1 + (n : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog1 : 0 ≤ Real.log (1 + ((n + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
    have hprod : (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.log (1 + ((n + 1 : ℕ) : ℝ)) ≤
        2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ))) := by
      calc (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.log (1 + ((n + 1 : ℕ) : ℝ))
          ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.log (1 + (n : ℝ))) :=
            mul_le_mul hhalf hlog_le hlog1 (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ))) := by ring
    linarith [Real.rpow_nonneg hn_pos.le (-((q - 1) / q))]
  · have hdim := hrpow_anti (-(1 / (d : ℝ))) (by
      have h0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      linarith)
    linarith [Real.rpow_nonneg hn_pos.le (-(1 / (d : ℝ))),
      Real.rpow_nonneg hn_pos.le (-((q - 1) / q))]

/-- The non-critical moment exponent condition for Fournier–Guillin's empirical $W_1$ rate:
$q > 1$, with $q \neq 2$ when $d \le 2$ and $q \neq d / (d - 1)$ when $d > 2$. -/
def FournierGuillinExponentCond (d : ℕ) (q : ℝ) : Prop :=
  1 < q ∧ (if d ≤ 2 then q ≠ 2 else q ≠ (d : ℝ) / ((d : ℝ) - 1))

/-- Definitional equation for `MeasureTheory.FournierGuillinExponentCond`. -/
theorem fournierGuillinExponentCond_def (d : ℕ) (q : ℝ) :
    FournierGuillinExponentCond d q =
      (1 < q ∧ (if d ≤ 2 then q ≠ 2 else q ≠ (d : ℝ) / ((d : ℝ) - 1))) := by
  rw [FournierGuillinExponentCond]

/-- Characterization of `MeasureTheory.FournierGuillinExponentCond`. -/
@[simp, grind =]
theorem fournierGuillinExponentCond_iff (d : ℕ) (q : ℝ) :
    FournierGuillinExponentCond d q ↔
      1 < q ∧ (if d ≤ 2 then q ≠ 2 else q ≠ (d : ℝ) / ((d : ℝ) - 1)) := by
  rw [fournierGuillinExponentCond_def]

end RateAndCond

/-! ### 2. Sharp binomial $L^1$ deviation bound and discrete Cauchy–Schwarz -/

section BinomialMinBound

/-- Evaluation of `(empiricalMeasureOfFintype x).real S` as a normalized sum of indicator values on
a measurable set `S`. -/
theorem empiricalMeasureOfFintype_real_eq {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hS : MeasurableSet S) (x : ι → X) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator (1 : X → ℝ) (x j) := by
  rw [Measure.real_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hS, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ by by_cases hx : x j ∈ S <;> simp [hx])]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hx : x j ∈ S <;> simp [hx]

private lemma abs_integral_le_sqrt_integral_sq' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hg1 : Integrable g P) : ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let m : ℝ := ∫ ω, |g ω| ∂P
  have hnonneg : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ ω, (|g ω| - m) ^ 2 = (g ω ^ 2 - 2 * m * |g ω|) + m ^ 2 := fun ω ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hpt] at hnonneg
  have hsub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * |g ω|) P := hg.sub (hg1.abs.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg (hg1.abs.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hnonneg
  exact Real.le_sqrt_of_sq_le (by dsimp only [m] at hnonneg ⊢; linarith)

/-- **Sharp binomial $L^1$ bound under product measure.** For any measurable set `S`, the expected
absolute deviation of the empirical frequency `(empiricalMeasureOfFintype x).real S` from
`μ.real S` under `Measure.pi (fun _ : ι ↦ μ)` is bounded by
`min (2 * μ.real S) (Real.sqrt (μ.real S / Fintype.card ι))`. -/
theorem integral_abs_empiricalMeasureOfFintype_sub_measureReal_le_min
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hS : MeasurableSet S) :
    ∫ x : ι → X,
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      min (2 * μ.real S) (Real.sqrt (μ.real S / Fintype.card ι)) := by
  classical
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let p : ℝ := μ.real S
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa only [p, Measure.real_def, measure_univ, ENNReal.toReal_one] using
      measureReal_mono (μ := μ) (subset_univ S)
  let ind : X → ℝ := S.indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator hS
  have hind_int : Integrable ind μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const (hs := measure_ne_top μ S))
  have hind_mean : ∫ y, ind y ∂μ = p := by rw [integral_indicator_one hS]
  let f : X → ℝ := fun y ↦ ind y - p
  have hf_meas : Measurable f := hind_meas.sub measurable_const
  have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [f, ind, indicator_of_mem hy, Pi.one_apply, abs_le]; constructor <;> linarith
    · simpa only [f, ind, indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hp0] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bound y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bound y) 2)
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), hind_mean, integral_const]
    simp [Measure.real_def]
  have hf_var_le : ∫ y, f y ^ 2 ∂μ ≤ p := by
    have hpt : ∀ y, f y ^ 2 = (1 - 2 * p) * ind y + p ^ 2 := fun y ↦ by
      by_cases hy : y ∈ S
      · simp [f, ind, hy]; ring
      · simp [f, ind, hy]
    simp_rw [hpt]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul, hind_mean,
      integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    nlinarith
  let g : (ι → X) → ℝ := fun x ↦ n⁻¹ * ∑ j : ι, f (x j)
  have hg_eq : ∀ x : ι → X,
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S = g x :=
    fun x ↦ by
      rw [empiricalMeasureOfFintype_real_eq hS x]
      simp only [g, f, ind, p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_sub, n, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  simp_rw [hg_eq]
  have hg_int : Integrable g P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hf_int).const_mul _
  refine le_min ?_ ?_
  · have htri : ∀ x : ι → X, |g x| ≤ (n⁻¹ * ∑ j : ι, ind (x j)) + p := fun x ↦ by
      rw [← hg_eq x]
      calc |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - p|
          ≤ |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S| + |p| :=
            abs_sub _ _
        _ = (n⁻¹ * ∑ j : ι, ind (x j)) + p := by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg hp0,
              empiricalMeasureOfFintype_real_eq hS x]
    have hrhs_int : Integrable (fun x : ι → X ↦ (n⁻¹ * ∑ j : ι, ind (x j)) + p) P :=
      ((integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hind_int).const_mul _).add
        (integrable_const p)
    calc ∫ x : ι → X, |g x| ∂P
        ≤ ∫ x : ι → X, (n⁻¹ * ∑ j : ι, ind (x j)) + p ∂P := integral_mono hg_int.abs hrhs_int htri
      _ = n⁻¹ * ∑ j : ι, ∫ x : ι → X, ind (x j) ∂P + p := by
          rw [integral_add ((integrable_finsetSum _ fun j _ ↦
            integrable_comp_eval hind_int).const_mul _) (integrable_const p),
            integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_comp_eval hind_int,
            integral_const]
          simp [P, Measure.real_def]
      _ = 2 * p := by
          have heval : ∀ j : ι, ∫ x : ι → X, ind (x j) ∂P = p := fun j ↦ by
            simpa only [P, hind_mean] using
              integral_comp_eval (μ := fun _ : ι ↦ μ) hind_int.aestronglyMeasurable (i := j)
          simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hn_pos.ne']; ring
  · have hprod_int : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k)) P := fun j k ↦
      (integrable_const (1 : ℝ)).mono' (((hf_meas.comp (measurable_pi_apply j)).mul
        (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          simpa only [mul_one] using mul_le_mul (hf_bound (x j)) (hf_bound (x k))
            (abs_nonneg _) zero_le_one)
    have hg_sq_eq : ∀ x : ι → X, g x ^ 2 = n⁻¹ ^ 2 * ∑ j : ι, ∑ k : ι, f (x j) * f (x k) :=
      fun x ↦ by
        dsimp only [g]; rw [mul_pow, sq, sq]; congr 1
        rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    have hg_sq_int : Integrable (fun x : ι → X ↦ g x ^ 2) P := by
      simp_rw [hg_sq_eq]
      exact (integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul _
    have hcross : ∀ j k : ι, j ≠ k → ∫ x : ι → X, f (x j) * f (x k) ∂P = 0 := fun j k hjk ↦ by
      let h : ι → X → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
      have hpt : ∀ x : ι → X, f (x j) * f (x k) = ∏ i : ι, h i (x i) := fun x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _
            (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
        have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (x i) = 1 := Finset.prod_eq_one
          fun i hi ↦ by
            simp [h, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
        simp [h, hjk.symm, hrest]
      simp_rw [hpt, P, integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf_mean])
    have hg_var : ∫ x : ι → X, g x ^ 2 ∂P ≤ p / n := by
      simp_rw [hg_sq_eq]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hprod_int j k]
      have hsum : ∑ j : ι, ∫ x : ι → X, ∑ k : ι, f (x j) * f (x k) ∂P =
          ∑ _j : ι, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
          Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
        simp_rw [← sq]
        exact integral_comp_eval (μ := fun _ : ι ↦ μ) hf_sq_int.aestronglyMeasurable
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        show n⁻¹ ^ 2 * n = n⁻¹ by rw [sq, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one],
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hf_var_le (inv_nonneg.2 hn_pos.le)
    exact (abs_integral_le_sqrt_integral_sq' P hg_sq_int hg_int).trans (Real.sqrt_le_sqrt hg_var)

/-- Extended-integral (`ℝ≥0∞`) version of
`MeasureTheory.integral_abs_empiricalMeasureOfFintype_sub_measureReal_le_min`. -/
theorem lintegral_ofReal_abs_empiricalMeasureOfFintype_sub_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hS : MeasurableSet S) :
    ∫⁻ x : ι → X,
      ENNReal.ofReal
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      ENNReal.ofReal (min (2 * μ.real S) (Real.sqrt (μ.real S / Fintype.card ι))) := by
  let f : (ι → X) → ℝ := fun x ↦
    |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S|
  have hf_meas : Measurable f := by
    have heq : f = fun x ↦
        |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator (1 : X → ℝ) (x j)) - μ.real S| :=
      funext fun x ↦ by simp only [f, empiricalMeasureOfFintype_real_eq hS x]
    rw [heq]
    exact continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const)
  have hf_int : Integrable f (Measure.pi fun _ : ι ↦ μ) :=
    (integrable_const (2 : ℝ)).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      have h1 : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S ≤ 1 := by
        simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
          measureReal_mono (μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X))
            (subset_univ S)
      have h2 : μ.real S ≤ 1 := by
        simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
          measureReal_mono (μ := μ) (subset_univ S)
      rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := μ) (s := S),
        measureReal_nonneg (μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X))
          (s := S)])
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (integral_abs_empiricalMeasureOfFintype_sub_measureReal_le_min μ hS)

/-- Discrete Cauchy–Schwarz inequality summing `min (2 * p i) (Real.sqrt (p i / n))` across a
finite index type `κ`. -/
theorem sum_min_two_mul_sqrt_div_le {κ : Type*} [Fintype κ] {p : κ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (n : ℝ) :
    ∑ i : κ, min (2 * p i) (Real.sqrt (p i / n)) ≤
      min (2 * ∑ i : κ, p i) (Real.sqrt (Fintype.card κ) * Real.sqrt ((∑ i : κ, p i) / n)) := by
  refine le_min ?_ ?_
  · calc ∑ i : κ, min (2 * p i) (Real.sqrt (p i / n))
        ≤ ∑ i : κ, (2 * p i) := Finset.sum_le_sum fun i _ ↦ min_le_left _ _
      _ = 2 * ∑ i : κ, p i := (Finset.mul_sum ..).symm
  · have hcs : (∑ i : κ, Real.sqrt (p i)) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ i : κ, p i := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
        (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (p i))
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Real.sq_sqrt (hp _)] using h
    have hsqrt_le : ∑ i : κ, Real.sqrt (p i) ≤
        Real.sqrt (Fintype.card κ) * Real.sqrt (∑ i : κ, p i) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    calc ∑ i : κ, min (2 * p i) (Real.sqrt (p i / n))
        ≤ ∑ i : κ, Real.sqrt (p i / n) := Finset.sum_le_sum fun i _ ↦ min_le_right _ _
      _ = (∑ i : κ, Real.sqrt (p i)) / Real.sqrt n := by
          simp_rw [Real.sqrt_div (hp _), ← Finset.sum_div]
      _ ≤ (Real.sqrt (Fintype.card κ) * Real.sqrt (∑ i : κ, p i)) / Real.sqrt n :=
          div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (Fintype.card κ) * Real.sqrt ((∑ i : κ, p i) / n) := by
          rw [mul_div_assoc, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ hp i)]

end BinomialMinBound

/-! ### 3. Dyadic annuli and Haar-telescoping Kantorovich–Rubinstein bound -/

section DyadicHaarKR

/-- Half-open dyadic cube `(-2^k, 2^k]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def fournierGuillinCube (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k)}

/-- Definitional equation for `MeasureTheory.fournierGuillinCube`. -/
theorem fournierGuillinCube_def (d k : ℕ) :
    fournierGuillinCube d k = {x | ∀ i, x i ∈ Set.Ioc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k)} := by
  rfl

/-- Disjoint dyadic annuli `B_0 = (-1, 1]^d` and `B_{k+1} = (-2^{k+1}, 2^{k+1}]^d \ (-2^k, 2^k]^d`
partitioning `EuclideanSpace ℝ (Fin d)`. -/
def fournierGuillinAnnulus (d : ℕ) : ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => fournierGuillinCube d 0
  | k + 1 => fournierGuillinCube d (k + 1) \ fournierGuillinCube d k

/-- Base-case evaluation of `MeasureTheory.fournierGuillinAnnulus` at `k = 0`. -/
@[simp, grind =]
theorem fournierGuillinAnnulus_zero (d : ℕ) :
    fournierGuillinAnnulus d 0 = fournierGuillinCube d 0 := by
  rfl

/-- Successor evaluation of `MeasureTheory.fournierGuillinAnnulus` at `k + 1`. -/
@[simp, grind =]
theorem fournierGuillinAnnulus_succ (d k : ℕ) :
    fournierGuillinAnnulus d (k + 1) =
      fournierGuillinCube d (k + 1) \ fournierGuillinCube d k := by
  rfl

/-- Coordinate width `2^{k+1} * 2^{-ℓ}` of a resolution-`ℓ` dyadic subcell inside
`fournierGuillinCube d k`. -/
def fournierGuillinWidth (k ℓ : ℕ) : ℝ := (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ ℓ)

/-- Definitional equation for `MeasureTheory.fournierGuillinWidth`. -/
theorem fournierGuillinWidth_def (k ℓ : ℕ) :
    fournierGuillinWidth k ℓ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ ℓ) := by
  rfl

/-- Half-open 1D dyadic subinterval of `(-2^k, 2^k]` at resolution `ℓ` and index `m`. -/
def fournierGuillinIoc (k ℓ : ℕ) (m : Fin (2 ^ ℓ)) : Set ℝ :=
  Set.Ioc (-(2 : ℝ) ^ k + (m : ℝ) * fournierGuillinWidth k ℓ)
    (-(2 : ℝ) ^ k + ((m : ℝ) + 1) * fournierGuillinWidth k ℓ)

/-- Definitional equation for `MeasureTheory.fournierGuillinIoc`. -/
theorem fournierGuillinIoc_def (k ℓ : ℕ) (m : Fin (2 ^ ℓ)) :
    fournierGuillinIoc k ℓ m =
      Set.Ioc (-(2 : ℝ) ^ k + (m : ℝ) * fournierGuillinWidth k ℓ)
        (-(2 : ℝ) ^ k + ((m : ℝ) + 1) * fournierGuillinWidth k ℓ) := by
  rfl

/-- Resolution-`ℓ` dyadic subcell of `fournierGuillinCube d k` indexed by `F : Fin d → Fin (2 ^ ℓ)`.
-/
def fournierGuillinCell (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ ℓ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ fournierGuillinIoc k ℓ (F i)}

/-- Definitional equation for `MeasureTheory.fournierGuillinCell`. -/
theorem fournierGuillinCell_def (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ ℓ)) :
    fournierGuillinCell d k ℓ F = {x | ∀ i, x i ∈ fournierGuillinIoc k ℓ (F i)} := by
  rfl

private def dyadicCenter (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ ℓ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ -(2 : ℝ) ^ k + ((F i : ℝ) + 1 / 2) * fournierGuillinWidth k ℓ

private def dyadicParent {d ℓ : ℕ} (F : Fin d → Fin (2 ^ (ℓ + 1))) : Fin d → Fin (2 ^ ℓ) :=
  fun i ↦ ⟨(F i).val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (F i).isLt)⟩

private lemma fournierGuillinWidth_pos (k ℓ : ℕ) : 0 < fournierGuillinWidth k ℓ := by
  rw [fournierGuillinWidth_def]; positivity

private lemma fournierGuillinWidth_succ (k ℓ : ℕ) :
    fournierGuillinWidth k ℓ = 2 * fournierGuillinWidth k (ℓ + 1) := by
  rw [fournierGuillinWidth_def, fournierGuillinWidth_def, pow_succ]; ring

private lemma fournierGuillinCube_mono (d : ℕ) : Monotone (fournierGuillinCube d) :=
  fun _ _ hkm _ hx i ↦ by
    have h2 : (2 : ℝ) ^ _ ≤ (2 : ℝ) ^ _ := pow_le_pow_right₀ (by norm_num) hkm
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Every dyadic cube `fournierGuillinCube d k` is Borel measurable. -/
theorem measurableSet_fournierGuillinCube (d k : ℕ) :
    MeasurableSet (fournierGuillinCube d k) := by
  have heq : fournierGuillinCube d k =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Ioc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k) := by ext x; simp [fournierGuillinCube_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Every dyadic annulus `fournierGuillinAnnulus d k` is Borel measurable. -/
theorem measurableSet_fournierGuillinAnnulus (d k : ℕ) :
    MeasurableSet (fournierGuillinAnnulus d k) := by
  cases k with
  | zero => exact measurableSet_fournierGuillinCube d 0
  | succ k =>
    exact (measurableSet_fournierGuillinCube d (k + 1)).diff (measurableSet_fournierGuillinCube d k)

/-- Each dyadic annulus `fournierGuillinAnnulus d k` is contained in `fournierGuillinCube d k`. -/
theorem fournierGuillinAnnulus_subset_cube (d k : ℕ) :
    fournierGuillinAnnulus d k ⊆ fournierGuillinCube d k := by
  cases k with | zero => exact Subset.rfl | succ k => exact sdiff_subset

/-- The dyadic annuli `fournierGuillinAnnulus d k` (`k : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_fournierGuillinAnnulus (d : ℕ) :
    Pairwise (Disjoint on fournierGuillinAnnulus d) := by
  intro j k hjk
  rw [onFun, Set.disjoint_left]; intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hxk.2 (fournierGuillinCube_mono d (Nat.lt_succ_iff.1 hlt)
      (fournierGuillinAnnulus_subset_cube d j hxj))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact hxj.2 (fournierGuillinCube_mono d (Nat.lt_succ_iff.1 hgt)
      (fournierGuillinAnnulus_subset_cube d k hxk))

/-- The dyadic annuli `fournierGuillinAnnulus d k` (`k : ℕ`) cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_fournierGuillinAnnulus (d : ℕ) :
    (⋃ k, fournierGuillinAnnulus d k) = Set.univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  have hex : ∃ k : ℕ, x ∈ fournierGuillinCube d k := by
    refine ⟨Nat.ceil ‖x‖ + 1, fun i ↦ ?_⟩
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    have hpow : ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.ceil ‖x‖ + 1) := by
      exact_mod_cast Nat.lt_two_pow_self
    have hlt : |x i| < (2 : ℝ) ^ (Nat.ceil ‖x‖ + 1) := by push_cast at hpow; linarith
    exact ⟨by linarith [(abs_lt.1 hlt).1], (abs_lt.1 hlt).2.le⟩
  let k₀ := Nat.find hex
  have hk₀ : x ∈ fournierGuillinCube d k₀ := Nat.find_spec hex
  cases hk : k₀ with
  | zero => exact ⟨0, by simpa only [fournierGuillinAnnulus_zero, hk] using hk₀⟩
  | succ m => exact ⟨m + 1, hk ▸ hk₀, Nat.find_min hex (by omega : m < k₀)⟩

/-- Every point in `fournierGuillinAnnulus d (k + 1)` has Euclidean norm at least `2 ^ k`. -/
theorem two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ {d k : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ fournierGuillinAnnulus d (k + 1)) :
    (2 : ℝ) ^ k ≤ ‖x‖ := by
  have hnot : ¬ ∀ i, x i ∈ Set.Ioc (-((2 : ℝ) ^ k)) ((2 : ℝ) ^ k) := hx.2
  push Not at hnot; obtain ⟨i, hi⟩ := hnot
  have hge : (2 : ℝ) ^ k ≤ |x i| := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi
    rcases hi with hle | hgt
    · rw [abs_of_nonpos (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])]; linarith
    · rw [abs_of_pos (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])]; linarith
  exact hge.trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)

/-- Every dyadic cell `fournierGuillinCell d k ℓ F` is Borel measurable. -/
theorem measurableSet_fournierGuillinCell (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ ℓ)) :
    MeasurableSet (fournierGuillinCell d k ℓ F) := by
  have heq : fournierGuillinCell d k ℓ F =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' fournierGuillinIoc k ℓ (F i) := by
    ext x; simp [fournierGuillinCell_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- At fixed `(d, k, ℓ)`, the dyadic cells `fournierGuillinCell d k ℓ F` are pairwise disjoint. -/
theorem pairwise_disjoint_fournierGuillinCell (d k ℓ : ℕ) :
    Pairwise (Disjoint on fournierGuillinCell d k ℓ) := by
  intro F G hFG
  rw [onFun, Set.disjoint_left]; intro x hxF hxG
  have hne : ∃ i, F i ≠ G i := by by_contra h; push Not at h; exact hFG (funext h)
  obtain ⟨i, hi⟩ := hne
  have hw := fournierGuillinWidth_pos k ℓ
  rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h) : (F i).val ≠ (G i).val) with hlt | hgt
  · have hle : ((F i : ℕ) : ℝ) + 1 ≤ ((G i : ℕ) : ℝ) := by exact_mod_cast hlt
    have h1 := (hxF i).2; have h2 := (hxG i).1; nlinarith
  · have hle : ((G i : ℕ) : ℝ) + 1 ≤ ((F i : ℕ) : ℝ) := by exact_mod_cast hgt
    have h1 := (hxG i).2; have h2 := (hxF i).1; nlinarith

/-- At fixed `(d, k, ℓ)`, the dyadic cells `fournierGuillinCell d k ℓ F` partition
`fournierGuillinCube d k`. -/
theorem iUnion_fournierGuillinCell (d k ℓ : ℕ) :
    (⋃ F : Fin d → Fin (2 ^ ℓ), fournierGuillinCell d k ℓ F) = fournierGuillinCube d k := by
  have hhw : ((2 ^ ℓ : ℕ) : ℝ) * fournierGuillinWidth k ℓ = 2 * (2 : ℝ) ^ k := by
    rw [fournierGuillinWidth_def, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have h2 : (2 : ℝ) ^ ℓ * ((2 : ℝ)⁻¹ ^ ℓ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ k * 2 * (2 : ℝ)⁻¹ ^ ℓ)
        = (2 : ℝ) ^ k * 2 * ((2 : ℝ) ^ ℓ * (2 : ℝ)⁻¹ ^ ℓ) := by ring
      _ = 2 * (2 : ℝ) ^ k := by rw [h2]; ring
  have hw := fournierGuillinWidth_pos k ℓ
  ext x; simp only [mem_iUnion, fournierGuillinCell_def, fournierGuillinCube_def,
    fournierGuillinIoc_def, mem_ofPred_eq]
  refine ⟨fun ⟨F, hF⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · have hF0 : (0 : ℝ) ≤ ((F i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hF1 : ((F i : ℕ) : ℝ) + 1 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (F i).isLt
    exact ⟨by have := (hF i).1; nlinarith, by have := (hF i).2; nlinarith⟩
  · refine ⟨fun i ↦ ⟨Nat.ceil ((x i + (2 : ℝ) ^ k) / fournierGuillinWidth k ℓ) - 1, ?_⟩,
      fun i ↦ ?_⟩
    · have ht_pos : 0 < (x i + (2 : ℝ) ^ k) / fournierGuillinWidth k ℓ :=
        div_pos (by linarith [(hx i).1]) hw
      have ht_le : (x i + (2 : ℝ) ^ k) / fournierGuillinWidth k ℓ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
        rw [div_le_iff₀ hw]; linarith [(hx i).2, hhw]
      have := Nat.ceil_pos.2 ht_pos; have := Nat.ceil_le.2 ht_le; omega
    · set t : ℝ := (x i + (2 : ℝ) ^ k) / fournierGuillinWidth k ℓ
      have hc_pos : 1 ≤ Nat.ceil t := Nat.ceil_pos.2 (div_pos (by linarith [(hx i).1]) hw)
      have hm_lt : ((Nat.ceil t - 1 : ℕ) : ℝ) < t := Nat.lt_ceil.1 (by omega)
      have hm_le : t ≤ ((Nat.ceil t - 1 : ℕ) : ℝ) + 1 := by
        have hcast : ((Nat.ceil t - 1 : ℕ) : ℝ) + 1 = (Nat.ceil t : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hc_pos
        rw [hcast]; exact Nat.le_ceil t
      have ht_mul : t * fournierGuillinWidth k ℓ = x i + (2 : ℝ) ^ k := div_mul_cancel₀ _ hw.ne'
      exact ⟨by nlinarith, by nlinarith⟩

private lemma dyadicCell_subset_parent (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ (ℓ + 1))) :
    fournierGuillinCell d k (ℓ + 1) F ⊆ fournierGuillinCell d k ℓ (dyadicParent F) := by
  intro x hx i
  have hw := fournierGuillinWidth_pos k (ℓ + 1)
  have hw2 := fournierGuillinWidth_succ k ℓ
  have h1 : (2 : ℝ) * (((F i).val / 2 : ℕ) : ℝ) ≤ ((F i).val : ℝ) := by
    exact_mod_cast Nat.mul_div_le (F i).val 2
  have h2 : ((F i).val : ℝ) + 1 ≤ (2 : ℝ) * ((((F i).val / 2 : ℕ) : ℝ) + 1) := by
    have : (F i).val + 1 ≤ 2 * ((F i).val / 2 + 1) := by omega
    exact_mod_cast this
  have hxi := hx i
  dsimp only [fournierGuillinCell, fournierGuillinIoc, dyadicParent, Set.mem_Ioc] at hxi ⊢
  rw [hw2]; exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩

private lemma dyadicCenter_zero (d k : ℕ) (F : Fin d → Fin (2 ^ 0)) : dyadicCenter d k 0 F = 0 := by
  ext i
  simp [dyadicCenter, fournierGuillinWidth_def]; ring

private lemma euclidean_norm_le_sqrt_mul {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) : ‖v‖ ≤ Real.sqrt d * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (d : ℝ) * B ^ 2 := by simp
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hB)] at hle

private lemma norm_sub_dyadicCenter_le {d k ℓ : ℕ} {F : Fin d → Fin (2 ^ ℓ)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ fournierGuillinCell d k ℓ F) :
    ‖x - dyadicCenter d k ℓ F‖ ≤ Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ ℓ)) := by
  refine euclidean_norm_le_sqrt_mul (by positivity) fun i ↦ ?_
  have hxi := hx i
  have hhalf : (1 / 2 : ℝ) * fournierGuillinWidth k ℓ = (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ ℓ) := by
    rw [fournierGuillinWidth_def, pow_succ]; ring
  rw [PiLp.sub_apply, abs_le]; dsimp [dyadicCenter, fournierGuillinIoc] at hxi ⊢
  constructor <;> linarith [hxi.1, hxi.2, hhalf]

private lemma norm_dyadicCenter_sub_parent_le (d k ℓ : ℕ) (F : Fin d → Fin (2 ^ (ℓ + 1))) :
    ‖dyadicCenter d k (ℓ + 1) F - dyadicCenter d k ℓ (dyadicParent F)‖ ≤
      Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) := by
  refine euclidean_norm_le_sqrt_mul (by positivity) fun i ↦ ?_
  have hw2 := fournierGuillinWidth_succ k ℓ
  have hhalf :
      (1 / 2 : ℝ) * fournierGuillinWidth k (ℓ + 1) = (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) := by
    rw [fournierGuillinWidth_def, pow_succ]; ring
  have hdiv : ((F i).val : ℝ) = 2 * (((F i).val / 2 : ℕ) : ℝ) + (((F i).val % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (F i).val 2).symm
  rw [PiLp.sub_apply]; dsimp [dyadicCenter, dyadicParent]
  rcases Nat.mod_two_eq_zero_or_one (F i).val with h0 | h1
  · have hdiff : (-(2 : ℝ) ^ k + (((F i).val : ℝ) + 1 / 2) * fournierGuillinWidth k (ℓ + 1)) -
        (-(2 : ℝ) ^ k + ((((F i).val / 2 : ℕ) : ℝ) + 1 / 2) * fournierGuillinWidth k ℓ) =
        -((1 / 2 : ℝ) * fournierGuillinWidth k (ℓ + 1)) := by rw [hdiv, h0, hw2]; norm_num; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith [fournierGuillinWidth_pos k (ℓ + 1)]), hhalf]
  · have hdiff : (-(2 : ℝ) ^ k + (((F i).val : ℝ) + 1 / 2) * fournierGuillinWidth k (ℓ + 1)) -
        (-(2 : ℝ) ^ k + ((((F i).val / 2 : ℕ) : ℝ) + 1 / 2) * fournierGuillinWidth k ℓ) =
        (1 / 2 : ℝ) * fournierGuillinWidth k (ℓ + 1) := by rw [hdiv, h1, hw2]; norm_num; ring
    rw [hdiff, abs_of_nonneg (by linarith [fournierGuillinWidth_pos k (ℓ + 1)]), hhalf]

private lemma dyadicApprox_eval {d k m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : Fin d → Fin (2 ^ m)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ fournierGuillinCell d k m F) :
    (∑ G : Fin d → Fin (2 ^ m),
      (fournierGuillinCell d k m G).indicator (fun _ ↦ f (dyadicCenter d k m G)) x) =
      f (dyadicCenter d k m F) := by
  rw [Finset.sum_eq_single F]
  · simp [hx]
  · intro G _ hGF
    simp [(pairwise_disjoint_fournierGuillinCell d k m hGF.symm).notMem_of_mem_left hx]
  · simp

private lemma haarStep_integral_eq (d k ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] :
    ∫ x in fournierGuillinAnnulus d k,
        ((∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            (fournierGuillinCell d k (ℓ + 1) F).indicator
              (fun _ ↦ f (dyadicCenter d k (ℓ + 1) F)) x) -
          (∑ F : Fin d → Fin (2 ^ ℓ),
            (fournierGuillinCell d k ℓ F).indicator (fun _ ↦ f (dyadicCenter d k ℓ F)) x)) ∂ρ =
      ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        (f (dyadicCenter d k (ℓ + 1) F) - f (dyadicCenter d k ℓ (dyadicParent F))) *
          ρ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := by
  classical
  let B := fournierGuillinAnnulus d k
  have hB_meas : MeasurableSet B := measurableSet_fournierGuillinAnnulus d k
  let approx (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ F : Fin d → Fin (2 ^ m),
      (fournierGuillinCell d k m F).indicator (fun _ ↦ f (dyadicCenter d k m F)) x
  have happrox_int : ∀ m, IntegrableOn (approx m) B ρ := fun m ↦
    integrable_finsetSum Finset.univ fun F _ ↦
      (integrable_indicator_iff (measurableSet_fournierGuillinCell d k m F)).2
        (integrableOn_const (hs := measure_ne_top _ _))
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ F : Fin d → Fin (2 ^ (ℓ + 1)), fournierGuillinCell d k (ℓ + 1) F ∩ B
  have hB_eq : B = U := by
    dsimp only [U]; rw [← Set.iUnion_inter, iUnion_fournierGuillinCell]
    exact (Set.inter_eq_right.2 (fournierGuillinAnnulus_subset_cube d k)).symm
  have hdisj : Pairwise (Disjoint on fun F : Fin d → Fin (2 ^ (ℓ + 1)) ↦
      fournierGuillinCell d k (ℓ + 1) F ∩ B) := fun F G hFG ↦
    (pairwise_disjoint_fournierGuillinCell d k (ℓ + 1) hFG).mono
      inter_subset_left inter_subset_left
  have hmeas : ∀ F : Fin d → Fin (2 ^ (ℓ + 1)),
      MeasurableSet (fournierGuillinCell d k (ℓ + 1) F ∩ B) :=
    fun F ↦ (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter hB_meas
  have hsub_int : IntegrableOn (fun x ↦ approx (ℓ + 1) x - approx ℓ x) U ρ :=
    hB_eq ▸ ((happrox_int (ℓ + 1)).sub (happrox_int ℓ))
  change ∫ x in B, (approx (ℓ + 1) x - approx ℓ x) ∂ρ = _
  rw [hB_eq, integral_iUnion_fintype hmeas hdisj (fun F ↦ hsub_int.mono_set (by
    exact subset_iUnion (fun G ↦ fournierGuillinCell d k (ℓ + 1) G ∩ B) F))]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hcongr : Set.EqOn (fun x ↦ approx (ℓ + 1) x - approx ℓ x)
      (fun _ ↦ f (dyadicCenter d k (ℓ + 1) F) - f (dyadicCenter d k ℓ (dyadicParent F)))
      (fournierGuillinCell d k (ℓ + 1) F ∩ B) := fun x hx ↦ by
    dsimp only [approx]
    rw [dyadicApprox_eval f F hx.1, dyadicApprox_eval f (dyadicParent F)
      (dyadicCell_subset_parent d k ℓ F hx.1)]
  rw [setIntegral_congr_fun (hmeas F) hcongr, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Haar-telescoping Kantorovich–Rubinstein bound on `EuclideanSpace ℝ (Fin d)`.** For any Borel
probability measures `μ, ν` with finite first moments, `wassersteinEDist 1 μ ν` is bounded by the
multiscale dyadic cell-discrepancy series across annuli `fournierGuillinAnnulus d k` and
resolutions `ℓ`. -/
theorem wassersteinEDist_one_le_fournierGuillin_haar_tsum (d : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν ≤
      ∑' k : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal
              |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| := by
  classical
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν (0 : EuclideanSpace ℝ (Fin d))]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ?_
  have hf_int_μ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hf_int_ν : Integrable f ν := hν.integrable_of_lipschitzWith hf
  let A : ℕ → ℕ → ℝ≥0∞ := fun k ℓ ↦
    ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
      ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        ENNReal.ofReal
          |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
            ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|
  have hannulus : ∀ k : ℕ,
      ENNReal.ofReal
        |(∫ x in fournierGuillinAnnulus d k, f x ∂μ) -
          (∫ x in fournierGuillinAnnulus d k, f x ∂ν)| ≤
        ∑' ℓ : ℕ, A k ℓ := fun k ↦ by
    let B : Set (EuclideanSpace ℝ (Fin d)) := fournierGuillinAnnulus d k
    have hB_meas : MeasurableSet B := measurableSet_fournierGuillinAnnulus d k
    let approx : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun ℓ x ↦
      ∑ F : Fin d → Fin (2 ^ ℓ),
        (fournierGuillinCell d k ℓ F).indicator (fun _ ↦ f (dyadicCenter d k ℓ F)) x
    have happrox_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] (ℓ : ℕ),
        IntegrableOn (approx ℓ) B ρ := fun ρ _ ℓ ↦
      integrable_finsetSum Finset.univ fun F _ ↦
        (integrable_indicator_iff (measurableSet_fournierGuillinCell d k ℓ F)).2
          (integrableOn_const (hs := measure_ne_top _ _))
    have happrox0 : ∀ x, approx 0 x = 0 := fun x ↦
      Finset.sum_eq_zero fun F _ ↦ by rw [dyadicCenter_zero, hf0]; simp
    have hstep_le : ∀ ℓ : ℕ,
        ENNReal.ofReal
          |(∫ x in B, (approx (ℓ + 1) x - approx ℓ x) ∂μ) -
            (∫ x in B, (approx (ℓ + 1) x - approx ℓ x) ∂ν)| ≤ A k ℓ := fun ℓ ↦ by
      rw [haarStep_integral_eq d k ℓ f μ, haarStep_integral_eq d k ℓ f ν,
        ← Finset.sum_sub_distrib]
      have hle_real :
          |∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ((f (dyadicCenter d k (ℓ + 1) F) - f (dyadicCenter d k ℓ (dyadicParent F))) *
              μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ B) -
            (f (dyadicCenter d k (ℓ + 1) F) - f (dyadicCenter d k ℓ (dyadicParent F))) *
              ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ B))| ≤
          Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
            ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
              |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ B) -
                ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ B)| := by
        calc |∑ F, _|
            ≤ ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
                |(f (dyadicCenter d k (ℓ + 1) F) - f (dyadicCenter d k ℓ (dyadicParent F))) *
                  (μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ B) -
                    ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ B))| := by
              simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
                (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
                  |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ B) -
                    ν.real (fournierGuillinCell d k (ℓ + 1) F ∩ B)| := by
              refine Finset.sum_le_sum fun F _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hlip : |f (dyadicCenter d k (ℓ + 1) F) -
                  f (dyadicCenter d k ℓ (dyadicParent F))| ≤
                  ‖dyadicCenter d k (ℓ + 1) F - dyadicCenter d k ℓ (dyadicParent F)‖ := by
                simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, dist_eq_norm] using
                  hf.dist_le_mul (dyadicCenter d k (ℓ + 1) F) (dyadicCenter d k ℓ (dyadicParent F))
              exact hlip.trans (by
                simpa only [mul_assoc] using norm_dyadicCenter_sub_parent_le d k ℓ F)
          _ = _ := (Finset.mul_sum ..).symm
      refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    have htele : ∀ L : ℕ,
        ENNReal.ofReal |(∫ x in B, approx L x ∂μ) - (∫ x in B, approx L x ∂ν)| ≤
          ∑' ℓ : ℕ, A k ℓ := fun L ↦ by
      let D : ℕ → ℝ := fun ℓ ↦ (∫ x in B, approx ℓ x ∂μ) - (∫ x in B, approx ℓ x ∂ν)
      have hD_step : ∀ ℓ, D (ℓ + 1) - D ℓ =
          (∫ x in B, (approx (ℓ + 1) x - approx ℓ x) ∂μ) -
            (∫ x in B, (approx (ℓ + 1) x - approx ℓ x) ∂ν) := fun ℓ ↦ by
        dsimp only [D]
        rw [integral_sub (happrox_int μ (ℓ + 1)) (happrox_int μ ℓ),
          integral_sub (happrox_int ν (ℓ + 1)) (happrox_int ν ℓ)]; ring
      have hsum_eq : D L = ∑ ℓ ∈ Finset.range L, (D (ℓ + 1) - D ℓ) := by
        rw [Finset.sum_range_sub D L, show D 0 = 0 by simp [D, happrox0], sub_zero]
      calc ENNReal.ofReal |D L|
          ≤ ENNReal.ofReal (∑ ℓ ∈ Finset.range L, |D (ℓ + 1) - D ℓ|) := by
            rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ ℓ ∈ Finset.range L, ENNReal.ofReal |D (ℓ + 1) - D ℓ| :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ ∑ ℓ ∈ Finset.range L, A k ℓ :=
            Finset.sum_le_sum fun ℓ _ ↦ hD_step ℓ ▸ hstep_le ℓ
        _ ≤ ∑' ℓ : ℕ, A k ℓ := sum_le_tsum _
    have htend : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        Integrable f ρ →
        Tendsto (fun L ↦ ∫ x in B, approx L x ∂ρ) atTop (𝓝 (∫ x in B, f x ∂ρ)) :=
      fun ρ _ hf_ρ ↦ by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hlim : Tendsto (fun L : ℕ ↦ Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ L)))
            atTop (𝓝 0) := by
          have hpow : Tendsto (fun L : ℕ ↦ ((2 : ℝ)⁻¹ ^ L)) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa only [mul_zero] using (hpow.const_mul ((2 : ℝ) ^ k)).const_mul (Real.sqrt d)
        obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
        refine ⟨L₀, fun L hL ↦ ?_⟩
        have hdist : dist (∫ x in B, approx L x ∂ρ) (∫ x in B, f x ∂ρ) ≤
            Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ L)) := by
          rw [Real.dist_eq, ← integral_sub (happrox_int ρ L) hf_ρ.integrableOn]
          calc |∫ x in B, (approx L x - f x) ∂ρ|
              ≤ ∫ x in B, |approx L x - f x| ∂ρ := abs_integral_le_integral_abs
            _ ≤ ∫ _ in B, (Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ L))) ∂ρ := by
                refine setIntegral_mono_on ((happrox_int ρ L).sub hf_ρ.integrableOn).abs
                  (integrableOn_const (hs := measure_ne_top _ _)) hB_meas fun x hx ↦ ?_
                have hxQ : x ∈ fournierGuillinCube d k :=
                  fournierGuillinAnnulus_subset_cube d k hx
                rw [← iUnion_fournierGuillinCell d k L] at hxQ
                obtain ⟨F, hFx⟩ := mem_iUnion.1 hxQ
                dsimp only [approx]
                rw [dyadicApprox_eval f F hFx, abs_sub_comm]
                have hlip : |f x - f (dyadicCenter d k L F)| ≤ ‖x - dyadicCenter d k L F‖ := by
                  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, dist_eq_norm] using
                    hf.dist_le_mul x (dyadicCenter d k L F)
                exact hlip.trans (norm_sub_dyadicCenter_le hFx)
            _ ≤ Real.sqrt d * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ L)) := by
                rw [setIntegral_const, smul_eq_mul]
                have hρB : ρ.real B ≤ 1 := by
                  simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
                    measureReal_mono (μ := ρ) (subset_univ B)
                exact (mul_le_mul_of_nonneg_right hρB (by positivity)).trans_eq (one_mul _)
        have hL0' := hL₀ L hL
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL0'
        exact hdist.trans_lt hL0'
    have htend_diff : Tendsto (fun L ↦ ENNReal.ofReal
        |(∫ x in B, approx L x ∂μ) - (∫ x in B, approx L x ∂ν)|) atTop
        (𝓝 (ENNReal.ofReal |(∫ x in B, f x ∂μ) - (∫ x in B, f x ∂ν)|)) :=
      (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
        ((htend μ hf_int_μ).sub (htend ν hf_int_ν))
    exact le_of_tendsto htend_diff (Eventually.of_forall htele)
  have hhasSum : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))), Integrable f ρ →
      HasSum (fun k ↦ ∫ x in fournierGuillinAnnulus d k, f x ∂ρ) (∫ x, f x ∂ρ) := fun ρ hf_ρ ↦ by
    simpa only [iUnion_fournierGuillinAnnulus, setIntegral_univ] using
      hasSum_integral_iUnion (measurableSet_fournierGuillinAnnulus d)
        (pairwise_disjoint_fournierGuillinAnnulus d)
        (by simpa only [iUnion_fournierGuillinAnnulus, integrableOn_univ] using hf_ρ)
  have htend_K : Tendsto
      (fun K ↦ ENNReal.ofReal
        (∑ k ∈ Finset.range K,
          ((∫ x in fournierGuillinAnnulus d k, f x ∂μ) -
            (∫ x in fournierGuillinAnnulus d k, f x ∂ν))))
      atTop (𝓝 (ENNReal.ofReal ((∫ x, f x ∂μ) - (∫ x, f x ∂ν)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hhasSum μ hf_int_μ).sub (hhasSum ν hf_int_ν)).tendsto_sum_nat)
  refine le_of_tendsto htend_K (Eventually.of_forall fun K ↦ ?_)
  calc ENNReal.ofReal
        (∑ k ∈ Finset.range K,
          ((∫ x in fournierGuillinAnnulus d k, f x ∂μ) -
            (∫ x in fournierGuillinAnnulus d k, f x ∂ν)))
      ≤ ENNReal.ofReal
          (∑ k ∈ Finset.range K,
            |(∫ x in fournierGuillinAnnulus d k, f x ∂μ) -
              (∫ x in fournierGuillinAnnulus d k, f x ∂ν)|) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
    _ = ∑ k ∈ Finset.range K,
          ENNReal.ofReal
            |(∫ x in fournierGuillinAnnulus d k, f x ∂μ) -
              (∫ x in fournierGuillinAnnulus d k, f x ∂ν)| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ ∑ k ∈ Finset.range K, ∑' ℓ : ℕ, A k ℓ := Finset.sum_le_sum fun k _ ↦ hannulus k
    _ ≤ ∑' k : ℕ, ∑' ℓ : ℕ, A k ℓ := sum_le_tsum _

end DyadicHaarKR

end MeasureTheory
