module

public import PaperLib.Analysis.SpecialFunctions.KilbasSaigoBounds

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Rational Lower Bounds for Kilbas–Saigo Functions

Proves rational lower bounds for $E_{\alpha, m, l}(-t)$ on the entire open parameter regime
$l > m - 1/\alpha$ (Boudabsa–Simon 2021, Proposition 2):

1. `Real.exists_rational_lower_bound_kilbasSaigo_neg`: for all $0 < \alpha < 1$, $m > 0$, and
   $l > m - 1/\alpha$, there exists a positive constant $C > 0$ depending only on
   $(\alpha, m, l)$ such that $(1 + C t)^{-1} \le E_{\alpha, m, l}(-t)$ for all $t \ge 0$,
   established by factoring out the $j = 1$ uniform-Beta stage of the finite-stage moment
   measures and applying Jensen's inequality to the remaining product stages.
2. `Real.le_kilbasSaigo_neg_of_two_mul_sub_inv_le`: on the shifted regime $l \ge 2m - 1/\alpha$,
   the explicit sharp rational lower bound
   $(1 + \frac{\Gamma(1 + \alpha(l - m))}{\Gamma(1 + \alpha(l - m + 1))} t)^{-1} \le
   E_{\alpha, m, l}(-t)$ holds for all $t \ge 0$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Real.exists_rational_lower_bound_kilbasSaigo_neg`: existence of a positive rational lower bound
  constant $C > 0$ with $(1 + C t)^{-1} \le E_{\alpha, m, l}(-t)$ for all $t \ge 0$ whenever
  $0 < \alpha < 1$, $m > 0$, and $l > m - 1/\alpha$.
- `Real.le_kilbasSaigo_neg_of_two_mul_sub_inv_le`: explicit rational lower bound with constant
  $\Gamma(1 + \alpha(l - m)) / \Gamma(1 + \alpha(l - m + 1))$ when $l \ge 2m - 1/\alpha$.

## References

* Ravshan Ashurov, Yusuf Fayziev, Muattar Khudoykulova, *Forward and Inverse Problems for
  Subdiffusion Equation with Time-Dependent Coefficients*, arXiv:2304.00998 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

open PaperLib.Real

/-! ### Self-Contained Moment-Approximation and Uniform-Beta Helpers -/

private noncomputable def expNegRemLower (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.exp (-x) - ∑ k ∈ Finset.range n, (-x) ^ k / (k.factorial : ℝ))

private lemma expNegRemLower_zero (x : ℝ) : expNegRemLower 0 x = Real.exp (-x) := by
  simp [expNegRemLower]

private lemma expNegRemLower_succ_zero (n : ℕ) : expNegRemLower (n + 1) 0 = 0 := by
  simp [expNegRemLower, Finset.sum_range_succ']

private lemma hasDerivAt_expNegRemLower_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (expNegRemLower (n + 1)) (expNegRemLower n x) x := by
  have hsum : HasDerivAt (fun z : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-z) ^ k / (k.factorial : ℝ))
      (-∑ k ∈ Finset.range n, (-x) ^ k / (k.factorial : ℝ)) x := by
    induction n with
    | zero => simpa using hasDerivAt_const x (1 : ℝ)
    | succ m ih =>
      rw [show (fun z : ℝ ↦ ∑ k ∈ Finset.range (m + 1 + 1), (-z) ^ k / (k.factorial : ℝ)) =
        fun z : ℝ ↦ (∑ k ∈ Finset.range (m + 1), (-z) ^ k / (k.factorial : ℝ)) +
          (-z) ^ (m + 1) / ((m + 1).factorial : ℝ) by
        ext z; exact Finset.sum_range_succ _ (m + 1)]
      have hterm : HasDerivAt (fun z : ℝ ↦ (-z) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (-((-x) ^ m / (m.factorial : ℝ))) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (-z) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (-x) ^ m * (-1)) x := by
          convert (hasDerivAt_neg x).pow (m + 1) using 2
          simp
        refine (h1.div_const _).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1]
      refine (HasDerivAt.fun_add ih hterm).congr_deriv ?_
      rw [Finset.sum_range_succ]
      ring
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  refine ((hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_
  dsimp only [expNegRemLower]
  rw [pow_succ']
  ring

private lemma expNegRemLower_nonneg_and_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ expNegRemLower n y ∧ expNegRemLower n y ≤ y ^ n / (n.factorial : ℝ) := by
  induction n generalizing y with
  | zero =>
    dsimp only [expNegRemLower]
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ n ih =>
    have hcont : Continuous (expNegRemLower (n + 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_expNegRemLower_succ n x).continuousAt
    have hderiv_eq : deriv (expNegRemLower (n + 1)) = expNegRemLower n := by
      ext x; exact (hasDerivAt_expNegRemLower_succ n x).deriv
    have hmono1 : MonotoneOn (expNegRemLower (n + 1)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
        (fun x _ ↦ (hasDerivAt_expNegRemLower_succ n x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [hderiv_eq]
      exact (ih (interior_Ici (a := (0 : ℝ)) ▸ hx).le).1
    have h1 : 0 ≤ expNegRemLower (n + 1) y := by
      simpa [expNegRemLower_succ_zero n] using hmono1 (Set.mem_Ici.mpr le_rfl) hy hy
    let g : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ) - expNegRemLower (n + 1) x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ n / (n.factorial : ℝ) - expNegRemLower n x) x := by
      intro x
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n + 1).factorial : ℝ))
          (x ^ n / (n.factorial : ℝ)) x := by
        refine (((hasDerivAt_id' x).pow (n + 1)).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hn1]
      exact hp.sub (hasDerivAt_expNegRemLower_succ n x)
    have hmono2 : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hg_deriv x).deriv]
      have hle := (ih (interior_Ici (a := (0 : ℝ)) ▸ hx).le).2
      linarith
    have hg0 : g 0 = 0 := by simp [g, expNegRemLower_succ_zero]
    have h2 : 0 ≤ g y := by simpa [hg0] using hmono2 (Set.mem_Ici.mpr le_rfl) hy hy
    exact ⟨h1, sub_nonneg.mp h2⟩

private lemma abs_exp_neg_sub_sum_le_lower (M : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp (-y) - ∑ k ∈ Finset.range (2 * M + 1), (-y) ^ k / (k.factorial : ℝ)| ≤
      y ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ) := by
  have h := expNegRemLower_nonneg_and_le (2 * M + 1) hy
  have habs : |expNegRemLower (2 * M + 1) y| =
      |Real.exp (-y) - ∑ k ∈ Finset.range (2 * M + 1), (-y) ^ k / (k.factorial : ℝ)| := by
    dsimp only [expNegRemLower]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h.1]
  exact h.2

private lemma laplaceTransform_tendsto_of_moments_lower
    {μ : ℕ → Measure ℝ≥0} [∀ N, IsProbabilityMeasure (μ N)]
    {m : ℕ → ℝ} (hm_nn : ∀ k : ℕ, 0 ≤ m k)
    (hint : ∀ N k : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (μ N))
    (hmom : ∀ k : ℕ, Tendsto (fun N ↦ ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)) atTop (𝓝 (m k)))
    (hsumm : ∀ t : ℝ, 0 ≤ t → Summable (fun k : ℕ ↦ (m k / (k.factorial : ℝ)) * t ^ k))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N ↦ TauCeti.laplaceTransform (μ N) t) atTop
      (𝓝 (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_neg : Summable (fun k : ℕ ↦ (m k / (k.factorial : ℝ)) * (-t) ^ k) := by
    refine Summable.of_norm ?_
    refine (hsumm t ht).congr fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Real.norm_of_nonneg (hm_nn k),
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
  have hidx : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩
  have htail1 : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.range (2 * M + 1), (m k / (k.factorial : ℝ)) * (-t) ^ k) atTop
      (𝓝 (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)) :=
    hsum_neg.hasSum.tendsto_sum_nat.comp hidx
  have htail2 : Tendsto (fun M : ℕ ↦
      (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1)) atTop (𝓝 0) :=
    (hsumm t ht).tendsto_atTop_zero.comp hidx
  rw [Metric.tendsto_atTop] at htail1 htail2
  obtain ⟨M₁, hM₁⟩ := htail1 (ε / 4) (by linarith)
  obtain ⟨M₂, hM₂⟩ := htail2 (ε / 4) (by linarith)
  let M : ℕ := max M₁ M₂
  have hM1_lt : dist (∑ k ∈ Finset.range (2 * M + 1), (m k / (k.factorial : ℝ)) * (-t) ^ k)
      (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k) < ε / 4 := hM₁ M (le_max_left _ _)
  have hM2_lt : (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1) < ε / 4 := by
    have h0 := hM₂ M (le_max_right _ _)
    have hnn : 0 ≤ (m (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * t ^ (2 * M + 1) :=
      mul_nonneg (div_nonneg (hm_nn _) (Nat.cast_nonneg _)) (pow_nonneg ht _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    exact h0
  let R : ℕ := 2 * M + 1
  have hpoly_n : ∀ n : ℕ, Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
      atTop (𝓝 (∑ k ∈ Finset.range n, (m k / (k.factorial : ℝ)) * (-t) ^ k)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      have hk := (hmom n).const_mul ((-t) ^ n / (n.factorial : ℝ))
      have hk' : Tendsto (fun N : ℕ ↦
          ((-t) ^ n / (n.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ n ∂(μ N))
          atTop (𝓝 ((m n / (n.factorial : ℝ)) * (-t) ^ n)) := by
        rw [show (m n / (n.factorial : ℝ)) * (-t) ^ n =
          ((-t) ^ n / (n.factorial : ℝ)) * m n by ring]
        exact hk
      exact ih.add hk'
  have hpoly := hpoly_n R
  have hrem_lim : Tendsto (fun N : ℕ ↦
      (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N))
      atTop (𝓝 ((m R / (R.factorial : ℝ)) * t ^ R)) := by
    rw [show (m R / (R.factorial : ℝ)) * t ^ R = (t ^ R / (R.factorial : ℝ)) * m R by ring]
    exact (hmom R).const_mul (t ^ R / (R.factorial : ℝ))
  rw [Metric.tendsto_atTop] at hpoly hrem_lim
  obtain ⟨N₁, hN₁⟩ := hpoly (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hrem_lim (ε / 4) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1_lt := hN₁ N ((le_max_left _ _).trans hN)
  have hN2_lt := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq] at hN1_lt hN2_lt hM1_lt ⊢
  have hrem_bound : (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) < ε / 2 := by
    have hdiff : |(t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) -
        (m R / (R.factorial : ℝ)) * t ^ R| < ε / 4 := hN2_lt
    linarith [abs_sub_lt_iff.mp hdiff]
  have hint_exp : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) (μ N) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx_nn : 0 ≤ t * (x : ℝ) := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hint_sum_n : ∀ n : ℕ, Integrable
      (fun x : ℝ≥0 ↦ ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k) (μ N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((hint N n).const_mul _)
  have hint_sum := hint_sum_n R
  have hsum_eq_n : ∀ n : ℕ, (∫ x : ℝ≥0,
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k ∂(μ N)) =
      ∑ k ∈ Finset.range n, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [integral_add (hint_sum_n n) ((hint N n).const_mul _), ih, integral_const_mul]
  have hsum_eq := hsum_eq_n R
  have hdom_int : Integrable (fun x : ℝ≥0 ↦ (t ^ R / (R.factorial : ℝ)) * (x : ℝ) ^ R) (μ N) :=
    (hint N R).const_mul _
  have hlap_approx : |TauCeti.laplaceTransform (μ N) t -
      ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)| ≤
      (t ^ R / (R.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ R ∂(μ N) := by
    rw [TauCeti.laplaceTransform_apply, ← hsum_eq, ← integral_sub hint_exp hint_sum,
      ← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hint_exp.sub hint_sum).norm hdom_int ?_)
    intro x
    dsimp only
    rw [Real.norm_eq_abs]
    have hpt := abs_exp_neg_sub_sum_le_lower M (mul_nonneg ht x.coe_nonneg)
    have hpoly_eq : (∑ k ∈ Finset.range R, (-(t * (x : ℝ))) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -(t * (x : ℝ)) = (-t) * (x : ℝ) by ring, mul_pow]
      ring
    rw [hpoly_eq, mul_pow] at hpt
    dsimp only [R]
    calc |Real.exp (-(t * (x : ℝ))) -
            ∑ k ∈ Finset.range (2 * M + 1), ((-t) ^ k / (k.factorial : ℝ)) * (x : ℝ) ^ k|
        ≤ (t ^ (2 * M + 1) * (x : ℝ) ^ (2 * M + 1)) / ((2 * M + 1).factorial : ℝ) := hpt
      _ = (t ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ)) * (x : ℝ) ^ (2 * M + 1) := by ring
  calc |TauCeti.laplaceTransform (μ N) t - ∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k|
      ≤ |TauCeti.laplaceTransform (μ N) t -
          ∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N)| +
        (|∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N) -
          ∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k| +
        |∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k -
          ∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k|) := by
        linarith [abs_sub_le (TauCeti.laplaceTransform (μ N) t)
          (∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
          (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k),
          abs_sub_le
          (∑ k ∈ Finset.range R, ((-t) ^ k / (k.factorial : ℝ)) * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂(μ N))
          (∑ k ∈ Finset.range R, (m k / (k.factorial : ℝ)) * (-t) ^ k)
          (∑' k : ℕ, (m k / (k.factorial : ℝ)) * (-t) ^ k)]
    _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

private noncomputable def betaDensityLower (a b : ℝ) (u : ℝ) : ℝ≥0 :=
  Real.toNNReal ((ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1))

private noncomputable def nnrealBetaLower (a b : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u : ℝ ↦
    (betaDensityLower a b u : ℝ≥0∞)).map Real.toNNReal

private lemma integrableOn_betaDensityLower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := a) (b := b)).mpr ⟨ha, hb⟩
  exact (h1.const_mul (ProbabilityTheory.beta a b)⁻¹).congr
    (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_betaDensityLower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ioo (0 : ℝ) 1,
      (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) = 1 := by
  have h1 : (∫ u in Set.Ioo (0 : ℝ) 1,
      (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) =
      (ProbabilityTheory.beta a b)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [h1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    inv_mul_cancel₀ (ProbabilityTheory.beta_pos ha hb).ne']

private lemma isProbabilityMeasure_nnrealBetaLower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (nnrealBetaLower a b) := by
  let ρ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u : ℝ ↦
    (betaDensityLower a b u : ℝ≥0∞)
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u : ℝ ↦ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
        (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    have heq : (∫⁻ u in Set.Ioo (0 : ℝ) 1, (betaDensityLower a b u : ℝ≥0∞)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hw_nn : 0 ≤ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
          (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
      dsimp only [betaDensityLower]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hw_nn]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_betaDensityLower ha hb) hnonneg,
      integral_betaDensityLower ha hb, ENNReal.ofReal_one]
  exact ⟨by
    dsimp only [nnrealBetaLower]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_rpow_nnrealBetaLower {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ r) (nnrealBetaLower a b) := by
  have := isProbabilityMeasure_nnrealBetaLower ha hb
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  dsimp only [nnrealBetaLower]
  rw [ae_map_iff measurable_real_toNNReal.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const),
    ae_withDensity_iff (by unfold betaDensityLower; measurability)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    Real.coe_toNNReal u hu.1.le]
  exact Real.rpow_le_one hu.1.le hu.2.le hr

private lemma integral_rpow_nnrealBetaLower {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    (∫ x : ℝ≥0, (x : ℝ) ^ r ∂(nnrealBetaLower a b)) =
      ProbabilityTheory.beta (a + r) b / ProbabilityTheory.beta a b := by
  dsimp only [nnrealBetaLower]
  rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_smul (by unfold betaDensityLower; measurability)]
  have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1,
      betaDensityLower a b u • ((Real.toNNReal u : ℝ) ^ r)) =
      (ProbabilityTheory.beta a b)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((a + r) - 1) * (1 - u) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw_nn : 0 ≤ (ProbabilityTheory.beta a b)⁻¹ * u ^ (a - 1) * (1 - u) ^ (b - 1) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.beta_pos ha hb).le)
        (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    rw [NNReal.smul_def, smul_eq_mul, betaDensityLower, Real.coe_toNNReal _ hw_nn,
      Real.coe_toNNReal u hu.1.le, mul_right_comm _ ((1 - u) ^ (b - 1)),
      mul_assoc ((ProbabilityTheory.beta a b)⁻¹), ← Real.rpow_add hu.1]
    have hexp : (a - 1) + r = (a + r) - 1 := by ring
    rw [hexp]; ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hb, div_eq_inv_mul]

private lemma beta_eq_gamma_div_lower {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
  rfl

private noncomputable def nnrealMulLower (μ ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  (μ.prod ν).map fun p : ℝ≥0 × ℝ≥0 ↦ p.1 * p.2

private lemma isProbabilityMeasure_nnrealMulLower (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (nnrealMulLower μ ν) :=
  ⟨by
    dsimp only [nnrealMulLower]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_pow_nnrealMulLower {μ ν : Measure ℝ≥0} {k : ℕ}
    (hμ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) μ)
    (hν : Integrable (fun y : ℝ≥0 ↦ (y : ℝ) ^ k) ν) :
    Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) (nnrealMulLower μ ν) := by
  dsimp only [nnrealMulLower]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (hμ.mul_prod hν).congr (Eventually.of_forall fun p ↦ by simp [mul_pow])

private lemma integral_pow_nnrealMulLower {μ ν : Measure ℝ≥0}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : ℕ} :
    (∫ z : ℝ≥0, (z : ℝ) ^ k ∂(nnrealMulLower μ ν)) =
      (∫ x : ℝ≥0, (x : ℝ) ^ k ∂μ) * (∫ y : ℝ≥0, (y : ℝ) ^ k ∂ν) := by
  dsimp only [nnrealMulLower]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun p : ℝ≥0 × ℝ≥0 ↦ ((p.1 * p.2 : ℝ≥0) : ℝ) ^ k) =
      fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ k := by ext p; simp [mul_pow]
  rw [heq]
  exact integral_prod_mul (f := fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (g := fun y : ℝ≥0 ↦ (y : ℝ) ^ k)

private noncomputable def nnrealScaleLower (c : ℝ≥0) (μ : Measure ℝ≥0) : Measure ℝ≥0 :=
  μ.map fun x : ℝ≥0 ↦ c * x

private lemma isProbabilityMeasure_nnrealScaleLower (c : ℝ≥0) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (nnrealScaleLower c μ) :=
  ⟨by
    dsimp only [nnrealScaleLower]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_pow_nnrealScaleLower (c : ℝ≥0) {μ : Measure ℝ≥0} {k : ℕ}
    (hμ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) μ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (nnrealScaleLower c μ) := by
  dsimp only [nnrealScaleLower]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (hμ.const_mul ((c : ℝ) ^ k)).congr (Eventually.of_forall fun x ↦ by simp [mul_pow])

private lemma integral_pow_nnrealScaleLower (c : ℝ≥0) (μ : Measure ℝ≥0) (k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(nnrealScaleLower c μ)) =
      (c : ℝ) ^ k * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂μ := by
  dsimp only [nnrealScaleLower]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ≥0 ↦ ((c * x : ℝ≥0) : ℝ) ^ k) =
      fun x : ℝ≥0 ↦ (c : ℝ) ^ k * (x : ℝ) ^ k := by ext x; simp [mul_pow]
  rw [heq, integral_const_mul]

private noncomputable def ksSeqLower (α m δ : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * Real.Gamma (α * (j : ℝ) * m + α * δ) /
    Real.Gamma (α * (j : ℝ) * m + α * δ + α)

private lemma ksSeqLower_pos {α m δ : ℝ} (hα : 0 < α) (hm : 0 < m) (hδ : 0 ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) : 0 < ksSeqLower α m δ j := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < α * (j : ℝ) * m + α * δ := by positivity
  have h2 : 0 < α * (j : ℝ) * m + α * δ + α := by linarith
  exact div_pos (mul_pos hj_pos (Real.Gamma_pos_of_pos h1)) (Real.Gamma_pos_of_pos h2)

private lemma prod_ksSeqLower_eq_factorial_mul_coeff {α m δ : ℝ} (hα : 0 < α) (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j) =
      (k.factorial : ℝ) * kilbasSaigoCoeff α m (m - 1 / α + δ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih,
      Nat.factorial_succ, Nat.cast_mul, kilbasSaigoCoeff_succ]
    dsimp only [ksSeqLower]
    have h1 : α * ((k : ℝ) * m + (m - 1 / α + δ)) + 1 =
        α * ((k + 1 : ℕ) : ℝ) * m + α * δ := by
      push_cast; field_simp [hα.ne']; ring
    have h2 : α * ((k : ℝ) * m + (m - 1 / α + δ) + 1) + 1 =
        α * ((k + 1 : ℕ) : ℝ) * m + α * δ + α := by
      push_cast; field_simp [hα.ne']; ring
    rw [h1, h2]; ring

private noncomputable def ksFactorLower (α m δ : ℝ) (j : ℕ) : Measure ℝ≥0 :=
  let θ : ℝ := δ / m
  let p : ℝ := (j : ℝ) / ((j : ℝ) + θ)
  let c : ℝ≥0 := Real.toNNReal (ksSeqLower α m δ (j + 1) / ksSeqLower α m δ j)
  let vMeas : Measure ℝ≥0 :=
    ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • nnrealBetaLower (j : ℝ) 1
  let bPowMeas : Measure ℝ≥0 :=
    (nnrealBetaLower (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
      fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))
  nnrealScaleLower c (nnrealMulLower vMeas bPowMeas)

private lemma isProbabilityMeasure_ksVLower {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ}
    (hj : 1 ≤ j) :
    IsProbabilityMeasure
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaLower (j : ℝ) 1) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : 0 ≤ δ / m := div_nonneg hδ hm.le
  have hp0 : 0 ≤ (j : ℝ) / ((j : ℝ) + δ / m) := by positivity
  have hp1 : (j : ℝ) / ((j : ℝ) + δ / m) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have := isProbabilityMeasure_nnrealBetaLower hj_pos zero_lt_one
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_ksBPowLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (j : ℕ) :
    IsProbabilityMeasure
      ((nnrealBetaLower (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))) := by
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have := isProbabilityMeasure_nnrealBetaLower ha (sub_pos.mpr hα1)
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_ksFactorLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    IsProbabilityMeasure (ksFactorLower α m δ j) := by
  have := isProbabilityMeasure_ksVLower hm hδ hj
  have := isProbabilityMeasure_ksBPowLower hα0 hα1 hm hδ j
  have := isProbabilityMeasure_nnrealMulLower
    (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
      ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaLower (j : ℝ) 1)
    ((nnrealBetaLower (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
      fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m)))
  exact isProbabilityMeasure_nnrealScaleLower _ _

private lemma integrable_pow_ksFactorLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (ksFactorLower α m δ j) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_ksVLower hm hδ hj
  have := isProbabilityMeasure_ksBPowLower hα0 hα1 hm hδ j
  have hv_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k)
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaLower (j : ℝ) 1) := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    · exact ((integrable_rpow_nnrealBetaLower hj_pos zero_lt_one (Nat.cast_nonneg k)).congr
        (Eventually.of_forall fun _ ↦ Real.rpow_natCast _ k)).smul_measure ENNReal.ofReal_ne_top
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have hb_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k)
      ((nnrealBetaLower (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have h0 := integrable_rpow_nnrealBetaLower ha (sub_pos.mpr hα1)
      (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k))
    refine h0.congr (Eventually.of_forall fun b ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
  exact integrable_pow_nnrealScaleLower _ (integrable_pow_nnrealMulLower hv_int hb_int)

private lemma integral_pow_ksFactorLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksFactorLower α m δ j)) =
      (ksSeqLower α m δ j / ksSeqLower α m δ (j + k)) *
        (ksSeqLower α m δ (j + 1) / ksSeqLower α m δ j) ^ k := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : 0 ≤ δ / m := div_nonneg hδ hm.le
  have hp0 : 0 ≤ (j : ℝ) / ((j : ℝ) + δ / m) := by positivity
  have hp1 : (j : ℝ) / ((j : ℝ) + δ / m) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have := isProbabilityMeasure_ksVLower hm hδ hj
  have ha : 0 < α * (j : ℝ) * m + α * δ + α := by positivity
  have := isProbabilityMeasure_ksBPowLower hα0 hα1 hm hδ j
  have hv_val : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂
      (ENNReal.ofReal ((j : ℝ) / ((j : ℝ) + δ / m)) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 - (j : ℝ) / ((j : ℝ) + δ / m)) • nnrealBetaLower (j : ℝ) 1)) =
      ((j : ℝ) / ((j : ℝ) + (k : ℝ))) *
        (((j : ℝ) + δ / m + (k : ℝ)) / ((j : ℝ) + δ / m)) := by
    rw [integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
      (((integrable_rpow_nnrealBetaLower hj_pos zero_lt_one (Nat.cast_nonneg k)).congr
        (Eventually.of_forall fun _ ↦ Real.rpow_natCast _ k)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    have hbeta_u : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(nnrealBetaLower (j : ℝ) 1)) =
        (j : ℝ) / ((j : ℝ) + (k : ℝ)) := by
      have h0 := integral_rpow_nnrealBetaLower hj_pos zero_lt_one (Nat.cast_nonneg k)
      simp only [Real.rpow_natCast] at h0
      rw [h0, ProbabilityTheory.beta_one_right (by linarith),
        ProbabilityTheory.beta_one_right hj_pos.le]
      field_simp [hj_pos.ne', (show (j : ℝ) + (k : ℝ) ≠ 0 by linarith)]
    rw [hbeta_u]
    simp only [integral_dirac, NNReal.coe_one, one_pow, smul_eq_mul, mul_one]
    have hne1 : (j : ℝ) + δ / m ≠ 0 := by linarith
    have hne2 : (j : ℝ) + (k : ℝ) ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hb_val : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂
      ((nnrealBetaLower (α * (j : ℝ) * m + α * δ + α) (1 - α)).map
        fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m)))) =
      (Real.Gamma (α * (j : ℝ) * m + α * δ + 1) /
        Real.Gamma (α * (j : ℝ) * m + α * δ + α)) *
      (Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + α) /
        Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun b : ℝ≥0 ↦ ((Real.toNNReal ((b : ℝ) ^ (α * m)) : ℝ) ^ k)) =
        fun b : ℝ≥0 ↦ (b : ℝ) ^ (α * m * (k : ℝ)) := by
      ext b
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
    rw [heq, integral_rpow_nnrealBetaLower ha (sub_pos.mpr hα1)
      (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k)),
      beta_eq_gamma_div_lower (by positivity) (sub_pos.mpr hα1),
      beta_eq_gamma_div_lower ha (sub_pos.mpr hα1)]
    have hsum1 : (α * (j : ℝ) * m + α * δ + α + α * m * (k : ℝ)) + (1 - α) =
        α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1 := by ring
    have hsum2 : (α * (j : ℝ) * m + α * δ + α) + (1 - α) =
        α * (j : ℝ) * m + α * δ + 1 := by ring
    have hsum3 : α * (j : ℝ) * m + α * δ + α + α * m * (k : ℝ) =
        α * ((j : ℝ) + (k : ℝ)) * m + α * δ + α := by ring
    rw [hsum1, hsum2, hsum3]
    have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have hG2 : Real.Gamma (α * (j : ℝ) * m + α * δ + α) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG3 : Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hG1, hG2, hG3]
  dsimp only [ksFactorLower]
  rw [integral_pow_nnrealScaleLower, integral_pow_nnrealMulLower,
    hv_val, hb_val,
    Real.coe_toNNReal _ (div_nonneg (ksSeqLower_pos hα0 hm hδ (by omega)).le
      (ksSeqLower_pos hα0 hm hδ hj).le), mul_comm (ksSeqLower α m δ j / ksSeqLower α m δ (j + k))]
  congr 1
  dsimp only [ksSeqLower]
  push_cast
  have h1 : α * (j : ℝ) * m + α * δ + 1 =
      (α * m * ((j : ℝ) + δ / m)) + 1 := by field_simp [hm.ne']
  have h2 : α * ((j : ℝ) + (k : ℝ)) * m + α * δ + 1 =
      (α * m * ((j : ℝ) + δ / m + (k : ℝ))) + 1 := by
    field_simp [hm.ne']; congr 1; ring
  rw [h1, h2,
    Real.Gamma_add_one (show α * m * ((j : ℝ) + δ / m) ≠ 0 by positivity),
    Real.Gamma_add_one (show α * m * ((j : ℝ) + δ / m + (k : ℝ)) ≠ 0 by positivity)]
  have hne1 : (j : ℝ) + δ / m ≠ 0 := by linarith
  have hne2 : (j : ℝ) + (k : ℝ) ≠ 0 := by linarith
  have hG1 : Real.Gamma (α * (j : ℝ) * m + α * δ + α) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2 : Real.Gamma (α * ((j : ℝ) + (k : ℝ)) * m + α * δ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hm.ne', hα0.ne', hne1, hne2, hG1, hG2]
  congr 1; ring

private noncomputable def ksTailLower (α m δ : ℝ) : ℕ → Measure ℝ≥0
  | 0 => Measure.dirac (Real.toNNReal (ksSeqLower α m δ 2))
  | M + 1 => nnrealMulLower (ksTailLower α m δ M) (ksFactorLower α m δ (M + 2))

private lemma isProbabilityMeasure_ksTailLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (M : ℕ) :
    IsProbabilityMeasure (ksTailLower α m δ M) := by
  induction M with
  | zero => dsimp only [ksTailLower]; infer_instance
  | succ M ih =>
    have := ih
    have := isProbabilityMeasure_ksFactorLower hα0 hα1 hm hδ (by omega : 1 ≤ M + 2)
    exact isProbabilityMeasure_nnrealMulLower _ _

private lemma integrable_pow_ksTailLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (M k : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) (ksTailLower α m δ M) := by
  induction M with
  | zero => dsimp only [ksTailLower]; exact integrable_dirac (by norm_num)
  | succ M ih =>
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ M
    have := isProbabilityMeasure_ksFactorLower hα0 hα1 hm hδ (by omega : 1 ≤ M + 2)
    exact integrable_pow_nnrealMulLower ih
      (integrable_pow_ksFactorLower hα0 hα1 hm hδ (by omega : 1 ≤ M + 2) k)

private lemma integral_pow_ksTailLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (M k : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksTailLower α m δ M)) =
      (∏ j ∈ Finset.Icc 2 (k + 1), ksSeqLower α m δ j) *
        (ksSeqLower α m δ (M + 2) ^ k /
          ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) := by
  induction M with
  | zero =>
    dsimp only [ksTailLower]
    simp only [integral_dirac,
      Real.coe_toNNReal _ (ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ 2)).le, zero_add]
    rw [show 1 + k = k + 1 by omega]
    have hprod_ne : (∏ j ∈ Finset.Icc 2 (k + 1), ksSeqLower α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeqLower_pos hα0 hm hδ (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
    field_simp [hprod_ne]
  | succ M ih =>
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ M
    have := isProbabilityMeasure_ksFactorLower hα0 hα1 hm hδ (by omega : 1 ≤ M + 2)
    dsimp only [ksTailLower]
    rw [integral_pow_nnrealMulLower, ih,
      integral_pow_ksFactorLower hα0 hα1 hm hδ (by omega : 1 ≤ M + 2) k]
    have hne_M2 : ksSeqLower α m δ (M + 2) ≠ 0 :=
      (ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ M + 2)).ne'
    have hne_Mk : ksSeqLower α m δ (M + 2 + k) ≠ 0 :=
      (ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ M + 2 + k)).ne'
    have hprod_shift :
        (∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) * ksSeqLower α m δ (M + 2 + k) =
        ksSeqLower α m δ (M + 2) *
          ∏ j ∈ Finset.Icc (M + 3) (M + 2 + k), ksSeqLower α m δ j := by
      rcases eq_or_ne k 0 with rfl | _
      · simp
      · have hsplit1 : Finset.Icc (M + 2) (M + 2 + k) =
            insert (M + 2 + k) (Finset.Icc (M + 2) (M + 1 + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc (M + 2) (M + 2 + k) =
            insert (M + 2) (Finset.Icc (M + 3) (M + 2 + k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : M + 2 + k ∉ Finset.Icc (M + 2) (M + 1 + k) := by
          simp only [Finset.mem_Icc]; omega
        have hnot2 : M + 2 ∉ Finset.Icc (M + 3) (M + 2 + k) := by
          simp only [Finset.mem_Icc]; omega
        have hp1 := Finset.prod_insert (f := ksSeqLower α m δ) hnot1
        have hp2 := Finset.prod_insert (f := ksSeqLower α m δ) hnot2
        rw [← hsplit1] at hp1
        rw [← hsplit2] at hp2
        linarith [mul_comm (ksSeqLower α m δ (M + 2 + k))
          (∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j)]
    have hprod_ne1 : (∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeqLower_pos hα0 hm hδ (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
    have hprod_ne2 : (∏ j ∈ Finset.Icc (M + 3) (M + 2 + k), ksSeqLower α m δ j) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦
        ksSeqLower_pos hα0 hm hδ (by have := (Finset.mem_Icc.mp hj).1; omega)).ne'
    have hadd_eq : M + 1 + 1 = M + 2 := by omega
    have hadd_eq' : M + 2 + 1 = M + 3 := by omega
    rw [hadd_eq, hadd_eq']
    calc (∏ j ∈ Finset.Icc 2 (k + 1), ksSeqLower α m δ j) *
            (ksSeqLower α m δ (M + 2) ^ k /
              ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) *
          ((ksSeqLower α m δ (M + 2) / ksSeqLower α m δ (M + 2 + k)) *
            (ksSeqLower α m δ (M + 3) / ksSeqLower α m δ (M + 2)) ^ k)
        = (∏ j ∈ Finset.Icc 2 (k + 1), ksSeqLower α m δ j) *
            (ksSeqLower α m δ (M + 3) ^ k * ksSeqLower α m δ (M + 2) /
              ((∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) *
                ksSeqLower α m δ (M + 2 + k))) := by
            field_simp [hne_M2, hne_Mk, hprod_ne1]
            rw [mul_right_comm _ (ksSeqLower α m δ (M + 2) ^ k), mul_assoc, div_pow,
              div_mul_cancel₀ _ (pow_ne_zero k hne_M2)]
      _ = (∏ j ∈ Finset.Icc 2 (k + 1), ksSeqLower α m δ j) *
            (ksSeqLower α m δ (M + 3) ^ k /
              ∏ j ∈ Finset.Icc (M + 3) (M + 2 + k), ksSeqLower α m δ j) := by
            rw [hprod_shift]
            field_simp [hne_M2, hprod_ne2]

private lemma integral_one_ksTailLower {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (M : ℕ) :
    (∫ x : ℝ≥0, (x : ℝ) ∂(ksTailLower α m δ M)) = ksSeqLower α m δ 2 := by
  have h := integral_pow_ksTailLower hα0 hα1 hm hδ M 1
  simp only [pow_one, Finset.Icc_self, Finset.prod_singleton,
    show M + 1 + 1 = M + 2 by omega] at h
  have hne : ksSeqLower α m δ (M + 2) ≠ 0 :=
    (ksSeqLower_pos hα0 hm hδ (by omega)).ne'
  rw [div_self hne, mul_one] at h
  exact h

private lemma integral_exp_neg_Ioo_ge_one_div {s : ℝ} (hs : 0 ≤ s) :
    1 / (1 + s) ≤ ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-s * u) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Measure.real]
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -(Real.exp (-s * x) / s)) (Real.exp (-s * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
        simpa using (hasDerivAt_id u).const_mul (-s)
      refine ((h1.exp.div_const s).neg).congr_deriv ?_
      field_simp [hs_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hden1 : 0 < 1 + s := by linarith
    have hexp1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    rw [show -(Real.exp (-s) / s) - -(1 / s) = (1 - Real.exp (-s)) / s by ring,
      div_le_div_iff₀ hden1 hs_pos, Real.exp_neg]
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    rw [sub_mul, one_mul, inv_mul_eq_div, le_sub_iff_add_le]
    have h1 : (1 + s) / Real.exp s ≤ 1 := (div_le_one hexp_pos).mpr (by linarith)
    linarith

private lemma gautschi_rpow_bounds_lower {x α : ℝ} (hx : 1 < x) (hα0 : 0 < α) (hα1 : α < 1) :
    x ^ (-α) ≤ Real.Gamma x / Real.Gamma (x + α) ∧
      Real.Gamma x / Real.Gamma (x + α) ≤ (x + α - 1) ^ (-α) := by
  have hconv := Real.convexOn_log_Gamma
  have hupper : Real.Gamma x / Real.Gamma (x + α) ≤ (x + α - 1) ^ (-α) := by
    have h1 : 0 < x + α - 1 := by linarith
    have h2 : 0 < x + α := by linarith
    have hab : α + (1 - α) = 1 := by ring
    have hcomb : α * (x + α - 1) + (1 - α) * (x + α) = x := by ring
    have hineq := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) hα0.le (by linarith) hab
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
    have hG1 : Real.Gamma (x + α) = (x + α - 1) * Real.Gamma (x + α - 1) := by
      conv_lhs => rw [show x + α = (x + α - 1) + 1 by ring]
      exact Real.Gamma_add_one h1.ne'
    have hlogG : Real.log (Real.Gamma (x + α)) =
        Real.log (x + α - 1) + Real.log (Real.Gamma (x + α - 1)) := by
      rw [hG1, Real.log_mul h1.ne' (Real.Gamma_pos_of_pos h1).ne']
    have hlog : Real.log (Real.Gamma x) ≤
        Real.log (Real.Gamma (x + α)) + (-α) * Real.log (x + α - 1) := by
      rw [hlogG] at hineq ⊢
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos h2), mul_comm (-α), ← Real.rpow_def_of_pos h1] at hexp
    exact (div_le_iff₀ (Real.Gamma_pos_of_pos h2)).mpr
      (by linarith [mul_comm (Real.Gamma (x + α)) ((x + α - 1) ^ (-α))])
  have hlower : x ^ (-α) ≤ Real.Gamma x / Real.Gamma (x + α) := by
    have h1 : 0 < x := by linarith
    have h2 : 0 < x + 1 := by linarith
    have hab : (1 - α) + α = 1 := by ring
    have hcomb : (1 - α) * x + α * (x + 1) = x + α := by ring
    have hineq := hconv.2 (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) (by linarith) hα0.le hab
    simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
    have hG1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one h1.ne'
    have hlog : Real.log (Real.Gamma (x + α)) ≤
        Real.log (Real.Gamma x) + α * Real.log x := by
      rw [hG1, Real.log_mul h1.ne' (Real.Gamma_pos_of_pos h1).ne'] at hineq
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos h1), mul_comm α, ← Real.rpow_def_of_pos h1] at hexp
    rw [Real.rpow_neg h1.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos h1 α) (Real.Gamma_pos_of_pos (by linarith))]
    have hdiv2 : Real.Gamma (x + α) * x ^ (-α) ≤ Real.Gamma x := by
      calc Real.Gamma (x + α) * x ^ (-α)
          ≤ (Real.Gamma x * x ^ α) * x ^ (-α) := by gcongr
        _ = Real.Gamma x * (x ^ α * x ^ (-α)) := by ring
        _ = Real.Gamma x := by rw [← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, mul_one]
    calc 1 * Real.Gamma (x + α) = Real.Gamma (x + α) := one_mul _
      _ = Real.Gamma (x + α) * (x ^ (-α) * x ^ α) := by
          rw [← Real.rpow_add h1, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (Real.Gamma (x + α) * x ^ (-α)) * x ^ α := by ring
      _ ≤ Real.Gamma x * x ^ α := by gcongr
  exact ⟨hlower, hupper⟩

private lemma tendsto_ksSeqLower_succ_div {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ ↦ ksSeqLower α m δ (n + 1) / ksSeqLower α m δ n) atTop (𝓝 1) := by
  let x : ℕ → ℝ := fun n ↦ α * (n : ℝ) * m + α * δ
  have hx_tendsto : Tendsto x atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((h1.const_mul_atTop hα0).atTop_mul_const hm).atTop_add tendsto_const_nhds
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_tendsto.eventually_gt_atTop 2)
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  have hlow_lim : Tendsto (fun n : ℕ ↦ (x (n + 1) / (x n + α - 1)) ^ (-α)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ x (n + 1) / (x n + α - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (α * m + (α * m + α * δ) / (n : ℝ)) /
            (α * m + (α * δ + α - 1) / (n : ℝ))) atTop
          (𝓝 ((α * m + 0) / (α * m + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
          (by positivity)
      rw [add_zero, div_self (by positivity)] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x]; push_cast; field_simp [hn0]; ring
    simpa using hratio.rpow_const (p := -α) (Or.inl one_ne_zero)
  have hup_lim : Tendsto (fun n : ℕ ↦ ((x (n + 1) + α - 1) / x n) ^ (-α)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ (x (n + 1) + α - 1) / x n) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (α * m + (α * m + α * δ + α - 1) / (n : ℝ)) /
            (α * m + (α * δ) / (n : ℝ))) atTop
          (𝓝 ((α * m + 0) / (α * m + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
          (by positivity)
      rw [add_zero, div_self (by positivity)] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x]; push_cast; field_simp [hn0]; ring
    simpa using hratio.rpow_const (p := -α) (Or.inl one_ne_zero)
  have h2 : Tendsto (fun n : ℕ ↦
      (Real.Gamma (x (n + 1)) / Real.Gamma (x (n + 1) + α)) /
        (Real.Gamma (x n) / Real.Gamma (x n + α))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      have hxn : 2 < x n := hN₀ n hn
      have hxn1 : 2 < x (n + 1) := hN₀ (n + 1) (by omega)
      have hb1 := gautschi_rpow_bounds_lower (by linarith : 1 < x (n + 1)) hα0 hα1
      have hb2 := gautschi_rpow_bounds_lower (by linarith : 1 < x n) hα0 hα1
      have hG2_pos : 0 < Real.Gamma (x n) / Real.Gamma (x n + α) :=
        div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
      rw [Real.div_rpow (by linarith) (by linarith),
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hG2_pos]
      exact mul_le_mul hb1.1 hb2.2
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      have hxn : 2 < x n := hN₀ n hn
      have hxn1 : 2 < x (n + 1) := hN₀ (n + 1) (by omega)
      have hb1 := gautschi_rpow_bounds_lower (by linarith : 1 < x (n + 1)) hα0 hα1
      have hb2 := gautschi_rpow_bounds_lower (by linarith : 1 < x n) hα0 hα1
      have hG2_pos : 0 < Real.Gamma (x n) / Real.Gamma (x n + α) :=
        div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
      rw [Real.div_rpow (by linarith) (by linarith),
        div_le_div_iff₀ hG2_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact mul_le_mul hb1.2 hb2.1
        (Real.rpow_nonneg (by linarith : 0 ≤ x n) _)
        (Real.rpow_nonneg (by linarith : 0 ≤ x (n + 1) + α - 1) _)
  have h12 := h1.mul h2
  rw [mul_one] at h12
  refine h12.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : Real.Gamma (x n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hne3 : Real.Gamma (x (n + 1) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp only [ksSeqLower, x]
  field_simp [hne1, hne2, hne3]

private lemma tendsto_ksSeqLower_shift_ratio {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (r : ℕ) :
    Tendsto (fun M : ℕ ↦ ksSeqLower α m δ (M + 2) / ksSeqLower α m δ (M + 2 + r)) atTop (𝓝 1) := by
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun M ↦ ?_)
    simp [(ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ M + 2)).ne']
  | succ r ih =>
    have hstep : Tendsto (fun M : ℕ ↦
        ksSeqLower α m δ (M + 2 + r) / ksSeqLower α m δ (M + 2 + r + 1)) atTop (𝓝 1) := by
      have h0 := (tendsto_ksSeqLower_succ_div hα0 hα1 hm hδ).comp (tendsto_add_atTop_nat (2 + r))
      have hinv := h0.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' (Eventually.of_forall fun M ↦ ?_)
      simp only [Function.comp_apply, inv_div]
      congr 1 <;> congr 1 <;> omega
    simpa only [mul_one] using (ih.mul hstep).congr' (Eventually.of_forall fun M ↦ by
      have hne : ksSeqLower α m δ (M + 2 + r) ≠ 0 :=
        (ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ M + 2 + r)).ne'
      have heq : M + 2 + (r + 1) = M + 2 + r + 1 := by omega
      rw [heq, div_mul_div_cancel₀ hne])

private lemma tendsto_ksSeqLower_prod_ratio {α m δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hδ : 0 ≤ δ) (k : ℕ) :
    Tendsto (fun M : ℕ ↦
      ksSeqLower α m δ (M + 2) ^ k /
        ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) atTop (𝓝 1) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun M ↦ ?_)
    simp
  | succ k ih =>
    have hstep := tendsto_ksSeqLower_shift_ratio hα0 hα1 hm hδ k
    have hcongr : ∀ M : ℕ,
        (ksSeqLower α m δ (M + 2) ^ k /
          ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) *
          (ksSeqLower α m δ (M + 2) / ksSeqLower α m δ (M + 2 + k)) =
        ksSeqLower α m δ (M + 2) ^ (k + 1) /
          ∏ j ∈ Finset.Icc (M + 2) (M + 1 + (k + 1)), ksSeqLower α m δ j := by
      intro M
      have hk1 : M + 1 + (k + 1) = M + 2 + k := by omega
      have hsplit : Finset.Icc (M + 2) (M + 2 + k) =
          insert (M + 2 + k) (Finset.Icc (M + 2) (M + 1 + k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 2 + k ∉ Finset.Icc (M + 2) (M + 1 + k) := by
        simp only [Finset.mem_Icc]; omega
      rw [hk1, hsplit, Finset.prod_insert (a := M + 2 + k) hnot, pow_succ]
      ring
    simpa only [mul_one] using (ih.mul hstep).congr' (Eventually.of_forall hcongr)

private lemma laplaceTransform_tendsto_kilbasSaigo_neg {α m l t : ℝ} (hα0 : 0 < α) (hm : 0 < m)
    (hl : 0 < α * l + 1) (ht : 0 ≤ t) {μ : ℕ → Measure ℝ≥0} [∀ M, IsProbabilityMeasure (μ M)]
    (hint : ∀ M k, Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) (μ M))
    (hmom : ∀ k, Tendsto (fun M ↦ ∫ z : ℝ≥0, (z : ℝ) ^ k ∂(μ M)) atTop
      (𝓝 ((k.factorial : ℝ) * kilbasSaigoCoeff α m l k))) :
    Tendsto (fun M ↦ TauCeti.laplaceTransform (μ M) t) atTop (𝓝 (kilbasSaigo α m l (-t))) := by
  have h0 := laplaceTransform_tendsto_of_moments_lower
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (kilbasSaigoCoeff_pos hα0 hm.le hl k).le)
    hint hmom (fun u hu ↦ by
      refine (summable_norm_kilbasSaigo_pow (l := l) hα0 hm hu).congr fun k ↦ ?_
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Real.norm_of_nonneg (kilbasSaigoCoeff_pos hα0 hm.le hl k).le]
      field_simp [hk_ne]) ht
  rw [kilbasSaigo_eq_tsum]
  convert h0 using 2
  exact tsum_congr fun k ↦ by
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk_ne]

/-- **Rational lower bound for $E_{\alpha, m, l}(-t)$ on $(-\infty, 0]$** (Boudabsa–Simon 2021,
Proposition 2): for every $\alpha \in (0, 1)$, $m > 0$, and $l > m - 1/\alpha$, there exists a
constant $C > 0$ depending only on $(\alpha, m, l)$ such that
$$\frac{1}{1 + C t} \le E_{\alpha, m, l}(-t) \qquad \text{for all } t \ge 0.$$ -/
theorem exists_rational_lower_bound_kilbasSaigo_neg {α m l : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hl : m - 1 / α < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t → 1 / (1 + C * t) ≤ kilbasSaigo α m l (-t) := by
  let δ : ℝ := l - (m - 1 / α)
  have hδ : 0 < δ := sub_pos.mpr hl
  have hl_eq : m - 1 / α + δ = l := by dsimp only [δ]; ring
  have hl_pos : 0 < α * l + 1 := by
    have : 0 < α * m := mul_pos hα0 hm
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    nlinarith
  let θ : ℝ := δ / m
  have hθ : 0 < θ := div_pos hδ hm
  let p : ℝ := 1 / (1 + θ)
  let q : ℝ := 1 - p
  have hp0 : 0 < p := by positivity
  have hq : 0 < q := by
    dsimp only [q, p]
    have : 1 - 1 / (1 + θ) = θ / (1 + θ) := by field_simp [(by linarith : 1 + θ ≠ 0)]; ring
    rw [this]; positivity
  have hq_le : q ≤ 1 := by dsimp only [q]; linarith
  let c₂ : ℝ := ksSeqLower α m δ 2
  have hc₂ : 0 < c₂ := ksSeqLower_pos hα0 hm hδ.le (by omega)
  refine ⟨(2 * c₂) / q, div_pos (by positivity) hq, fun {t} ht ↦ ?_⟩
  let vMeas₁ : Measure ℝ≥0 :=
    ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal q • nnrealBetaLower 1 1
  have hv₁_prob : IsProbabilityMeasure vMeas₁ := by
    simpa [vMeas₁, q, p, θ, Nat.cast_one] using isProbabilityMeasure_ksVLower hm hδ.le le_rfl
  let bPowMeas₁ : Measure ℝ≥0 :=
    (nnrealBetaLower (α * m + α * δ + α) (1 - α)).map
      fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))
  have hb₁_prob : IsProbabilityMeasure bPowMeas₁ := by
    simpa [bPowMeas₁, Nat.cast_one, mul_one] using
      isProbabilityMeasure_ksBPowLower hα0 hα1 hm hδ.le 1
  let firstMeas : Measure ℝ≥0 := nnrealMulLower vMeas₁ bPowMeas₁
  have hfirst_prob : IsProbabilityMeasure firstMeas := isProbabilityMeasure_nnrealMulLower _ _
  let μ : ℕ → Measure ℝ≥0 := fun M ↦ nnrealMulLower firstMeas (ksTailLower α m δ M)
  have hμ_prob : ∀ M : ℕ, IsProbabilityMeasure (μ M) := fun M ↦ by
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ.le M
    exact isProbabilityMeasure_nnrealMulLower _ _
  have hfirst_int : ∀ k : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) firstMeas := fun k ↦ by
    have hv_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) vMeas₁ := by
      refine Integrable.add_measure ?_ ?_
      · exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
      · exact ((integrable_rpow_nnrealBetaLower zero_lt_one zero_lt_one (Nat.cast_nonneg k)).congr
          (Eventually.of_forall fun _ ↦ Real.rpow_natCast _ k)).smul_measure
          ENNReal.ofReal_ne_top
    have ha : 0 < α * m + α * δ + α := by positivity
    have hb_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ k) bPowMeas₁ := by
      rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      have h0 := integrable_rpow_nnrealBetaLower ha (sub_pos.mpr hα1)
        (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k))
      refine h0.congr (Eventually.of_forall fun b ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
    exact integrable_pow_nnrealMulLower hv_int hb_int
  have hfirst_mom : ∀ k : ℕ,
      (∫ x : ℝ≥0, (x : ℝ) ^ k ∂firstMeas) =
        ksSeqLower α m δ 1 / ksSeqLower α m δ (1 + k) := by
    intro k
    have hfac := integral_pow_ksFactorLower hα0 hα1 hm hδ.le (j := 1) le_rfl k
    have hc_nn : 0 ≤ ksSeqLower α m δ 2 / ksSeqLower α m δ 1 :=
      div_nonneg (ksSeqLower_pos hα0 hm hδ.le (by omega : 1 ≤ 2)).le
        (ksSeqLower_pos hα0 hm hδ.le le_rfl).le
    have hscale : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂(ksFactorLower α m δ 1)) =
        (ksSeqLower α m δ 2 / ksSeqLower α m δ 1) ^ k * ∫ x : ℝ≥0, (x : ℝ) ^ k ∂firstMeas := by
      dsimp only [ksFactorLower]
      rw [integral_pow_nnrealScaleLower, Real.coe_toNNReal _ hc_nn]
      simp only [firstMeas, vMeas₁, bPowMeas₁, q, p, θ, Nat.cast_one, mul_one]
    have hne : (ksSeqLower α m δ 2 / ksSeqLower α m δ 1) ^ k ≠ 0 :=
      pow_ne_zero k (div_ne_zero (ksSeqLower_pos hα0 hm hδ.le (by omega : 1 ≤ 2)).ne'
        (ksSeqLower_pos hα0 hm hδ.le le_rfl).ne')
    rw [hfac] at hscale
    exact mul_left_cancel₀ hne (by linarith [hscale])
  have hμ_int : ∀ M k : ℕ, Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) (μ M) := fun M k ↦ by
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ.le M
    exact integrable_pow_nnrealMulLower (hfirst_int k)
      (integrable_pow_ksTailLower hα0 hα1 hm hδ.le M k)
  have hμ_mom : ∀ M k : ℕ,
      (∫ z : ℝ≥0, (z : ℝ) ^ k ∂(μ M)) =
        (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j) *
          (ksSeqLower α m δ (M + 2) ^ k /
            ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) := by
    intro M k
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ.le M
    dsimp only [μ]
    rw [integral_pow_nnrealMulLower, hfirst_mom k, integral_pow_ksTailLower hα0 hα1 hm hδ.le M k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [(ksSeqLower_pos hα0 hm hδ.le le_rfl).ne']
    · have hIcc1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
      have hnot2 : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc1, hIcc2, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
      have hne : ksSeqLower α m δ (1 + k) ≠ 0 :=
        (ksSeqLower_pos hα0 hm hδ.le (by omega)).ne'
      have heq1k : 1 + k = k + 1 := by omega
      rw [heq1k] at hne ⊢
      field_simp [hne]
  have hlim : Tendsto (fun M : ℕ ↦ TauCeti.laplaceTransform (μ M) t) atTop
      (𝓝 (kilbasSaigo α m l (-t))) :=
    laplaceTransform_tendsto_kilbasSaigo_neg hα0 hm hl_pos ht hμ_int fun k ↦ by
      have htot := (tendsto_ksSeqLower_prod_ratio hα0 hα1 hm hδ.le k).const_mul
        (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j)
      rw [mul_one, prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl_eq] at htot
      refine htot.congr' (Eventually.of_forall fun M ↦ ?_)
      dsimp only
      rw [hμ_mom M k, prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl_eq]
  have hstep_lb : ∀ M : ℕ, 1 / (1 + ((2 * c₂) / q) * t) ≤ TauCeti.laplaceTransform (μ M) t := by
    intro M
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ.le M
    have hprod_int : Integrable
        (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(t * ((p.1 : ℝ) * (p.2 : ℝ)))))
        (firstMeas.prod (ksTailLower α m δ M)) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hlap_eq : TauCeti.laplaceTransform (μ M) t =
        ∫ x : ℝ≥0, ∫ y : ℝ≥0, Real.exp (-(t * ((x : ℝ) * (y : ℝ))))
          ∂(ksTailLower α m δ M) ∂firstMeas := by
      dsimp only [μ, nnrealMulLower]
      rw [TauCeti.laplaceTransform_apply, integral_map (by fun_prop) (by fun_prop)]
      have heq : (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(t * ((p.1 * p.2 : ℝ≥0) : ℝ)))) =
          fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(t * ((p.1 : ℝ) * (p.2 : ℝ)))) := by
        ext p; simp [NNReal.coe_mul]
      rw [heq, integral_prod _ hprod_int]
    have hinner_lb : ∀ x : ℝ≥0,
        Real.exp (-(t * (x : ℝ) * c₂)) ≤
          ∫ y : ℝ≥0, Real.exp (-(t * ((x : ℝ) * (y : ℝ)))) ∂(ksTailLower α m δ M) := by
      intro x
      have hint_y := integrable_pow_ksTailLower hα0 hα1 hm hδ.le M 1
      simp only [pow_one] at hint_y
      have h1 : Integrable
          (fun y : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ) * c₂)) *
            (1 - t * (x : ℝ) * ((y : ℝ) - c₂))) (ksTailLower α m δ M) :=
        ((integrable_const (1 : ℝ)).sub
          ((hint_y.sub (integrable_const c₂)).const_mul (t * (x : ℝ)))).const_mul _
      have h2 : Integrable (fun y : ℝ≥0 ↦ Real.exp (-(t * ((x : ℝ) * (y : ℝ)))))
          (ksTailLower α m δ M) := by
        refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
        filter_upwards with y
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hmono := integral_mono h1 h2 fun y ↦ by
        have hlin := Real.add_one_le_exp (-(t * (x : ℝ) * ((y : ℝ) - c₂)))
        have hpos : 0 < Real.exp (-(t * (x : ℝ) * c₂)) := Real.exp_pos _
        calc Real.exp (-(t * (x : ℝ) * c₂)) * (1 - t * (x : ℝ) * ((y : ℝ) - c₂))
            ≤ Real.exp (-(t * (x : ℝ) * c₂)) * Real.exp (-(t * (x : ℝ) * ((y : ℝ) - c₂))) := by
              refine mul_le_mul_of_nonneg_left ?_ hpos.le
              linarith
          _ = Real.exp (-(t * (x : ℝ) * c₂) + -(t * (x : ℝ) * ((y : ℝ) - c₂))) :=
              (Real.exp_add _ _).symm
          _ = Real.exp (-(t * ((x : ℝ) * (y : ℝ)))) := by ring_nf
      have hsub1 : (∫ y : ℝ≥0, (1 - t * (x : ℝ) * ((y : ℝ) - c₂)) ∂(ksTailLower α m δ M)) =
          (∫ _ : ℝ≥0, (1 : ℝ) ∂(ksTailLower α m δ M)) -
            ∫ y : ℝ≥0, t * (x : ℝ) * ((y : ℝ) - c₂) ∂(ksTailLower α m δ M) :=
        integral_sub (integrable_const (1 : ℝ))
          ((hint_y.sub (integrable_const c₂)).const_mul (t * (x : ℝ)))
      have hsub2 : (∫ y : ℝ≥0, ((y : ℝ) - c₂) ∂(ksTailLower α m δ M)) =
          (∫ y : ℝ≥0, (y : ℝ) ∂(ksTailLower α m δ M)) -
            ∫ _ : ℝ≥0, c₂ ∂(ksTailLower α m δ M) :=
        integral_sub hint_y (integrable_const c₂)
      have hint1 : (∫ y : ℝ≥0, Real.exp (-(t * (x : ℝ) * c₂)) *
            (1 - t * (x : ℝ) * ((y : ℝ) - c₂)) ∂(ksTailLower α m δ M)) =
          Real.exp (-(t * (x : ℝ) * c₂)) := by
        rw [integral_const_mul, hsub1, integral_const_mul, hsub2,
          integral_one_ksTailLower hα0 hα1 hm hδ.le M,
          integral_const, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          one_smul, one_smul]
        dsimp only [c₂]; ring
      rwa [hint1] at hmono
    have houter1 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ) * c₂))) firstMeas := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have houter2 : Integrable
        (fun x : ℝ≥0 ↦ ∫ y : ℝ≥0, Real.exp (-(t * ((x : ℝ) * (y : ℝ)))) ∂(ksTailLower α m δ M))
        firstMeas := by
      have hmeas_prod :
          Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(t * ((p.1 : ℝ) * (p.2 : ℝ))))) := by
        fun_prop
      refine Integrable.of_bound
        hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      calc ∫ y : ℝ≥0, Real.exp (-(t * ((x : ℝ) * (y : ℝ)))) ∂(ksTailLower α m δ M)
          ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂(ksTailLower α m δ M) := by
            refine integral_mono ?_ (integrable_const (1 : ℝ)) fun y ↦
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
            filter_upwards with y
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = 1 := by simp [Measure.real]
    have hfirst_lb : (∫ v : ℝ≥0, Real.exp (-(t * (v : ℝ) * c₂)) ∂vMeas₁) ≤
        ∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ) * c₂)) ∂firstMeas := by
      dsimp only [firstMeas, nnrealMulLower]
      rw [integral_map (by fun_prop) (by fun_prop)]
      have hprod_v : (∫ v : ℝ≥0, Real.exp (-(t * (v : ℝ) * c₂)) ∂vMeas₁) =
          ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(t * (p.1 : ℝ) * c₂)) ∂(vMeas₁.prod bPowMeas₁) := by
        rw [integral_prod _ (by
          refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
          filter_upwards with p
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))]
        simp [Measure.real]
      rw [hprod_v]
      refine integral_mono_ae
        (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) ?_
      have hb_le_one : ∀ᵐ x : ℝ≥0 ∂bPowMeas₁, (x : ℝ) ≤ 1 := by
        dsimp only [bPowMeas₁]
        rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
        have ha : 0 < α * m + α * δ + α := by positivity
        dsimp only [nnrealBetaLower]
        rw [ae_map_iff measurable_real_toNNReal.aemeasurable
          (measurableSet_le (by fun_prop) measurable_const),
          ae_withDensity_iff (by unfold betaDensityLower; measurability)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu _
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
          Real.coe_toNNReal u hu.1.le]
        exact Real.rpow_le_one hu.1.le hu.2.le (mul_pos hα0 hm).le
      have hae_prod : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(vMeas₁.prod bPowMeas₁), (p.2 : ℝ) ≤ 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)).mpr
          (Eventually.of_forall fun _ ↦ hb_le_one)
      filter_upwards [hae_prod] with p hp
      simp only [NNReal.coe_mul]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (p.1 : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) := mul_le_of_le_one_right p.1.val_nonneg hp
      have hmul2 : t * ((p.1 : ℝ) * (p.2 : ℝ)) * c₂ ≤ t * (p.1 : ℝ) * c₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul ht) hc₂.le
      linarith
    have hv_lb : 1 / (1 + ((2 * c₂) / q) * t) ≤
        ∫ v : ℝ≥0, Real.exp (-(t * (v : ℝ) * c₂)) ∂vMeas₁ := by
      dsimp only [vMeas₁]
      have := isProbabilityMeasure_nnrealBetaLower zero_lt_one zero_lt_one
      have hint_dirac : Integrable (fun v : ℝ≥0 ↦ Real.exp (-(t * (v : ℝ) * c₂)))
          (ENNReal.ofReal p • Measure.dirac (1 : ℝ≥0)) :=
        (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
      have hint_unif : Integrable (fun v : ℝ≥0 ↦ Real.exp (-(t * (v : ℝ) * c₂)))
          (ENNReal.ofReal q • nnrealBetaLower 1 1) := by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
        filter_upwards with v
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      rw [integral_add_measure hint_dirac hint_unif, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq.le, integral_dirac]
      have hunif_eq : (∫ v : ℝ≥0, Real.exp (-(t * (v : ℝ) * c₂)) ∂(nnrealBetaLower 1 1)) =
          ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-(c₂ * t) * u) := by
        dsimp only [nnrealBetaLower]
        rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
          integral_withDensity_eq_integral_smul (by unfold betaDensityLower; measurability)]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hbeta11 : ProbabilityTheory.beta (1 : ℝ) 1 = 1 := by
          rw [ProbabilityTheory.beta_one_right zero_le_one, div_one]
        have hd_eq : betaDensityLower 1 1 u = 1 := by
          dsimp only [betaDensityLower]
          rw [hbeta11]
          simp
        rw [hd_eq, one_smul, Real.coe_toNNReal u hu.1.le]
        congr 1; ring
      rw [hunif_eq]
      have hint_ge := integral_exp_neg_Ioo_ge_one_div (mul_nonneg hc₂.le ht)
      simp only [smul_eq_mul, NNReal.coe_one, mul_one]
      let x : ℝ := c₂ * t
      have hx : 0 ≤ x := mul_nonneg hc₂.le ht
      have hdirac_lin : 1 - x ≤ Real.exp (-(t * c₂)) := by
        have h := Real.add_one_le_exp (-x)
        have hxe : -(t * c₂) = -x := by dsimp only [x]; ring
        rw [hxe]; linarith
      have hC_eq : ((2 * c₂) / q) * t = (2 / q) * x := by dsimp only [x]; ring
      rw [hC_eq]
      rcases le_total x p with hxp | hpx
      · have h1x_le_inv : 1 - x ≤ 1 / (1 + x) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg x]
        have h1C_le_1x : 1 / (1 + (2 / q) * x) ≤ 1 - x := by
          rw [div_le_iff₀ (by positivity)]
          have hq_mul : q * ((2 / q) * x) = 2 * x := by field_simp [hq.ne']
          have hpq : p = 1 - q := by dsimp only [q]; ring
          have hq_ineq : q * ((1 - x) * (1 + (2 / q) * x)) =
              q + (2 - q) * x - 2 * x ^ 2 := by
            calc q * ((1 - x) * (1 + (2 / q) * x))
                = q * (1 - x) + (1 - x) * (q * ((2 / q) * x)) := by ring
              _ = q * (1 - x) + (1 - x) * (2 * x) := by rw [hq_mul]
              _ = q + (2 - q) * x - 2 * x ^ 2 := by ring
          have hq_ge : q ≤ q * ((1 - x) * (1 + (2 / q) * x)) := by
            nlinarith [hq_ineq, hpq]
          exact le_of_mul_le_mul_left (by linarith) hq
        have hpq1 : p + q = 1 := by dsimp only [q]; ring
        calc 1 / (1 + (2 / q) * x) ≤ 1 - x := h1C_le_1x
          _ = (p + q) * (1 - x) := by rw [hpq1, one_mul]
          _ = p * (1 - x) + q * (1 - x) := by ring
          _ ≤ p * Real.exp (-(t * c₂)) +
                q * ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-x * u) :=
              add_le_add (mul_le_mul_of_nonneg_left hdirac_lin hp0.le)
                (mul_le_mul_of_nonneg_left (h1x_le_inv.trans hint_ge) hq.le)
      · have hdirac_nn : 0 ≤ p * Real.exp (-(t * c₂)) :=
          mul_nonneg hp0.le (Real.exp_pos _).le
        have hrat2 : 1 / (1 + (2 / q) * x) ≤ q * (1 / (1 + x)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hq_mul : q * ((2 / q) * x) = 2 * x := by field_simp [hq.ne']
          have hpq : p = 1 - q := by dsimp only [q]; ring
          nlinarith [hq_mul, hpq]
        calc 1 / (1 + (2 / q) * x) ≤ q * (1 / (1 + x)) := hrat2
          _ ≤ p * Real.exp (-(t * c₂)) +
                q * ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-x * u) := by
              nlinarith [hint_ge]
    calc 1 / (1 + ((2 * c₂) / q) * t)
        ≤ ∫ v : ℝ≥0, Real.exp (-(t * (v : ℝ) * c₂)) ∂vMeas₁ := hv_lb
      _ ≤ ∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ) * c₂)) ∂firstMeas := hfirst_lb
      _ ≤ ∫ x : ℝ≥0, ∫ y : ℝ≥0, Real.exp (-(t * ((x : ℝ) * (y : ℝ))))
            ∂(ksTailLower α m δ M) ∂firstMeas := integral_mono houter1 houter2 hinner_lb
      _ = TauCeti.laplaceTransform (μ M) t := hlap_eq.symm
  exact ge_of_tendsto' hlim hstep_lb

/-- **Explicit rational lower bound in the shifted regime $l \ge 2m - 1/\alpha$**:
$$\frac{1}{1 + \frac{\Gamma(1 + \alpha(l - m))}{\Gamma(1 + \alpha(l - m + 1))} t} \le
E_{\alpha, m, l}(-t) \qquad \text{for all } t \ge 0.$$ -/
theorem le_kilbasSaigo_neg_of_two_mul_sub_inv_le {α m l t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hl : 2 * m - 1 / α ≤ l) (ht : 0 ≤ t) :
    1 / (1 + (Real.Gamma (1 + α * (l - m)) / Real.Gamma (1 + α * (l - m + 1))) * t) ≤
      kilbasSaigo α m l (-t) := by
  set l' : ℝ := l - m
  have hαlm : 0 < α * l' + 1 := by
    have : α * (m - 1 / α) + 1 = α * m := by field_simp [hα0.ne']; ring
    have : 0 < α * m := mul_pos hα0 hm
    dsimp only [l']; nlinarith
  have hαl : 0 < α * l + 1 := by
    have : 0 < α * m := mul_pos hα0 hm
    dsimp only [l'] at hαlm; linarith
  let δ : ℝ := l' - (m - 1 / α)
  have hδ : 0 ≤ δ := by dsimp only [δ, l']; linarith
  have hl'_eq : m - 1 / α + δ = l' := by dsimp only [δ]; ring
  let c12 : ℝ≥0 := Real.toNNReal (ksSeqLower α m δ 1 / ksSeqLower α m δ 2)
  let first0 : Measure ℝ≥0 := nnrealScaleLower c12 (ksFactorLower α m δ 1)
  let μ0 : ℕ → Measure ℝ≥0 := fun M ↦ nnrealMulLower first0 (ksTailLower α m δ M)
  have hfirst0_prob : IsProbabilityMeasure first0 := by
    have := isProbabilityMeasure_ksFactorLower hα0 hα1 hm hδ le_rfl
    exact isProbabilityMeasure_nnrealScaleLower _ _
  have hμ0_prob : ∀ M : ℕ, IsProbabilityMeasure (μ0 M) := fun M ↦ by
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ M
    exact isProbabilityMeasure_nnrealMulLower _ _
  have hμ0_int : ∀ M k : ℕ, Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) (μ0 M) := fun M k ↦
    integrable_pow_nnrealMulLower
      (integrable_pow_nnrealScaleLower _ (integrable_pow_ksFactorLower hα0 hα1 hm hδ le_rfl k))
      (integrable_pow_ksTailLower hα0 hα1 hm hδ M k)
  have hμ0_mom : ∀ M k : ℕ,
      (∫ z : ℝ≥0, (z : ℝ) ^ k ∂(μ0 M)) =
        (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j) *
          (ksSeqLower α m δ (M + 2) ^ k /
            ∏ j ∈ Finset.Icc (M + 2) (M + 1 + k), ksSeqLower α m δ j) := by
    intro M k
    have := isProbabilityMeasure_ksTailLower hα0 hα1 hm hδ M
    have := isProbabilityMeasure_ksFactorLower hα0 hα1 hm hδ le_rfl
    have hc1 : ksSeqLower α m δ 1 ≠ 0 := (ksSeqLower_pos hα0 hm hδ le_rfl).ne'
    have hc2 : ksSeqLower α m δ 2 ≠ 0 := (ksSeqLower_pos hα0 hm hδ (by omega)).ne'
    have hfirst0_mom : (∫ x : ℝ≥0, (x : ℝ) ^ k ∂first0) =
        ksSeqLower α m δ 1 / ksSeqLower α m δ (1 + k) := by
      dsimp only [first0, c12]
      rw [integral_pow_nnrealScaleLower, integral_pow_ksFactorLower hα0 hα1 hm hδ le_rfl k,
        Real.coe_toNNReal _ (div_nonneg (ksSeqLower_pos hα0 hm hδ le_rfl).le
          (ksSeqLower_pos hα0 hm hδ (by omega)).le),
        mul_left_comm ((ksSeqLower α m δ 1 / ksSeqLower α m δ 2) ^ k), ← mul_pow,
        div_mul_div_cancel₀ hc2, div_self hc1, one_pow, mul_one]
    dsimp only [μ0]
    rw [integral_pow_nnrealMulLower, hfirst0_mom, integral_pow_ksTailLower hα0 hα1 hm hδ M k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hc1]
    · have hIcc1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, hIcc2, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), show 1 + k = k + 1 by omega]
      field_simp [(ksSeqLower_pos hα0 hm hδ (by omega : 1 ≤ k + 1)).ne']
  let bShift : Measure ℝ≥0 :=
    (nnrealBetaLower (α * l' + 1) α).map fun b : ℝ≥0 ↦ Real.toNNReal ((b : ℝ) ^ (α * m))
  have hbShift_prob : IsProbabilityMeasure bShift := by
    have := isProbabilityMeasure_nnrealBetaLower hαlm hα0
    exact ⟨by
      dsimp only [bShift]
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ν : ℕ → Measure ℝ≥0 := fun M ↦ nnrealMulLower (μ0 M) bShift
  have hν_prob : ∀ M : ℕ, IsProbabilityMeasure (ν M) := fun M ↦
    isProbabilityMeasure_nnrealMulLower _ _
  have hbShift_int : ∀ k : ℕ, Integrable (fun z : ℝ≥0 ↦ (z : ℝ) ^ k) bShift := fun k ↦ by
    dsimp only [bShift]
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine (integrable_rpow_nnrealBetaLower hαlm hα0
      (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k))).congr
      (Eventually.of_forall fun b ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
  have hbShift_mom : ∀ k : ℕ,
      (∫ z : ℝ≥0, (z : ℝ) ^ k ∂bShift) * kilbasSaigoCoeff α m l' k =
        kilbasSaigoCoeff α m l k := by
    intro k
    dsimp only [bShift]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun b : ℝ≥0 ↦ ((Real.toNNReal ((b : ℝ) ^ (α * m)) : ℝ) ^ k)) =
        fun b : ℝ≥0 ↦ (b : ℝ) ^ (α * m * (k : ℝ)) := by
      ext b
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg b.coe_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul b.coe_nonneg]
    rw [heq, integral_rpow_nnrealBetaLower hαlm hα0
        (mul_nonneg (mul_nonneg hα0.le hm.le) (Nat.cast_nonneg k)),
      beta_eq_gamma_div_lower (by positivity) hα0, beta_eq_gamma_div_lower hαlm hα0]
    have h1 := kilbasSaigoCoeff_sub_self_succ (α := α) (m := m) (l := l) k
    change kilbasSaigoCoeff α m l' (k + 1) =
      (Real.Gamma (1 + α * l') / Real.Gamma (1 + α * (l' + 1))) * kilbasSaigoCoeff α m l k at h1
    rw [kilbasSaigoCoeff_succ] at h1
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have hGl1 : Real.Gamma (α * l' + 1) ≠ 0 := (Real.Gamma_pos_of_pos hαlm).ne'
    have hGl2 : Real.Gamma (α * l' + 1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGk2 : Real.Gamma (α * ((k : ℝ) * m + l' + 1) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_pos hα0 hm])).ne'
    have ha1 : 1 + α * l' = α * l' + 1 := by ring
    have ha2 : 1 + α * (l' + 1) = α * l' + 1 + α := by ring
    have ha3 : α * l' + 1 + α * m * (k : ℝ) = α * ((k : ℝ) * m + l') + 1 := by ring
    have ha4 : α * ((k : ℝ) * m + l') + 1 + α = α * ((k : ℝ) * m + l' + 1) + 1 := by ring
    rw [ha1, ha2] at h1
    rw [ha3, ha4]
    have hcross : (Real.Gamma (α * ((k : ℝ) * m + l') + 1) * Real.Gamma α /
          Real.Gamma (α * ((k : ℝ) * m + l' + 1) + 1)) /
        (Real.Gamma (α * l' + 1) * Real.Gamma α / Real.Gamma (α * l' + 1 + α)) *
        kilbasSaigoCoeff α m l' k =
        (Real.Gamma (α * l' + 1 + α) / Real.Gamma (α * l' + 1)) *
          (kilbasSaigoCoeff α m l' k *
            (Real.Gamma (α * ((k : ℝ) * m + l') + 1) /
              Real.Gamma (α * ((k : ℝ) * m + l' + 1) + 1))) := by
      field_simp [hGα, hGl1, hGl2, hGk2]
    rw [hcross, h1]
    field_simp [hGl1, hGl2]
  have hlim_l' : Tendsto (fun M : ℕ ↦ TauCeti.laplaceTransform (μ0 M) t) atTop
      (𝓝 (kilbasSaigo α m l' (-t))) :=
    laplaceTransform_tendsto_kilbasSaigo_neg hα0 hm hαlm ht hμ0_int fun k ↦ by
      have htot := (tendsto_ksSeqLower_prod_ratio hα0 hα1 hm hδ k).const_mul
        (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j)
      rw [mul_one, prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl'_eq] at htot
      refine htot.congr' (Eventually.of_forall fun M ↦ ?_)
      dsimp only
      rw [hμ0_mom M k, prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl'_eq]
  have hlim_l : Tendsto (fun M : ℕ ↦ TauCeti.laplaceTransform (ν M) t) atTop
      (𝓝 (kilbasSaigo α m l (-t))) :=
    laplaceTransform_tendsto_kilbasSaigo_neg hα0 hm hαl ht
      (fun M k ↦ integrable_pow_nnrealMulLower (hμ0_int M k) (hbShift_int k)) fun k ↦ by
      have htot := ((tendsto_ksSeqLower_prod_ratio hα0 hα1 hm hδ k).const_mul
        (∏ j ∈ Finset.Icc 1 k, ksSeqLower α m δ j)).mul_const (∫ z : ℝ≥0, (z : ℝ) ^ k ∂bShift)
      rw [mul_one, prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl'_eq, mul_assoc,
        mul_comm (kilbasSaigoCoeff α m l' k), hbShift_mom k] at htot
      refine htot.congr' (Eventually.of_forall fun M ↦ ?_)
      dsimp only [ν]
      rw [integral_pow_nnrealMulLower, hμ0_mom M k,
        prod_ksSeqLower_eq_factorial_mul_coeff hα0 k, hl'_eq]
  have hbShift_le_one : ∀ᵐ x : ℝ≥0 ∂bShift, (x : ℝ) ≤ 1 := by
    dsimp only [bShift, nnrealBetaLower]
    rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const),
      ae_map_iff measurable_real_toNNReal.aemeasurable
        (measurableSet_le (by fun_prop) measurable_const),
      ae_withDensity_iff (by unfold betaDensityLower; measurability)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu _
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      Real.coe_toNNReal u hu.1.le]
    exact Real.rpow_le_one hu.1.le hu.2.le (mul_pos hα0 hm).le
  have hstep : ∀ M : ℕ, TauCeti.laplaceTransform (μ0 M) t ≤ TauCeti.laplaceTransform (ν M) t := by
    intro M
    dsimp only [ν, nnrealMulLower]
    rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply,
      integral_map (by fun_prop) (by fun_prop)]
    have hint_exp : ∀ (f : ℝ≥0 × ℝ≥0 → ℝ), Measurable f → (∀ p, 0 ≤ f p) →
        Integrable (fun p ↦ Real.exp (-(t * f p))) ((μ0 M).prod bShift) := fun f hf hnn ↦
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hnn p))))
    have hprod_eq : (∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ))) ∂(μ0 M)) =
        ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(t * (p.1 : ℝ))) ∂((μ0 M).prod bShift) := by
      rw [integral_prod _ (hint_exp (fun p ↦ (p.1 : ℝ)) (by fun_prop) fun p ↦ p.1.val_nonneg)]
      simp [Measure.real]
    rw [hprod_eq]
    refine integral_mono_ae
      (hint_exp (fun p ↦ (p.1 : ℝ)) (by fun_prop) fun p ↦ p.1.val_nonneg)
      (hint_exp (fun p ↦ ((p.1 * p.2 : ℝ≥0) : ℝ)) (by fun_prop) fun p ↦ (p.1 * p.2).val_nonneg) ?_
    have hae : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂((μ0 M).prod bShift), (p.2 : ℝ) ≤ 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)).mpr
        (Eventually.of_forall fun _ ↦ hbShift_le_one)
    filter_upwards [hae] with p hp
    simp only [NNReal.coe_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : (p.1 : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) := mul_le_of_le_one_right p.1.val_nonneg hp
    have hmul2 : t * ((p.1 : ℝ) * (p.2 : ℝ)) ≤ t * (p.1 : ℝ) := mul_le_mul_of_nonneg_left hmul ht
    linarith
  have hle : kilbasSaigo α m l' (-t) ≤ kilbasSaigo α m l (-t) :=
    le_of_tendsto_of_tendsto hlim_l' hlim_l (Eventually.of_forall hstep)
  rw [show l' = l - m from rfl, kilbasSaigo_sub_self_neg hα0 hm t] at hle
  let c₀ : ℝ := Real.Gamma (1 + α * l') / Real.Gamma (1 + α * (l' + 1))
  have hc₀_nn : 0 ≤ c₀ :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hden : 0 < 1 + c₀ * t := by positivity
  rw [div_le_iff₀ hden]
  dsimp only [c₀] at hle ⊢
  nlinarith

end Real
