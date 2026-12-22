module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.BoundedLil
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Standardized Uniform Empirical Process and Jaeschke Norming Sequences

Formalizes the standardized (Anderson–Darling / Chibisov-weighted) uniform empirical process
$$Q_n(t) = \frac{\sqrt{n}\,|\hat{F}_n(t) - t|}{\sqrt{t(1 - t)}} \qquad (0 < t < 1),$$
its guarded open-interval supremum $V_n$, Jaeschke's (1979) extreme-value norming sequences
$a_n = \sqrt{2 \log \log n}$ and
$b_n = 2 \log \log n + \frac{1}{2} \log \log \log n - \frac{1}{2} \log \pi$, the unconditional
`n = 1` distribution law, a non-independent sharpness counterexample, and transfer corollaries from
Jaeschke's $\mathrm{Gumbel}(\log 2, 1)$ weak limit, all proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.jaeschkeScale`, `ProbabilityTheory.jaeschkeShift`,
  `ProbabilityTheory.tendsto_jaeschkeShift_div_jaeschkeScale_sq`: Jaeschke's norming constants
  $a_n = \sqrt{2 \log \log n}$ and $b_n = 2 \log \log n + \frac{1}{2} \log \log \log n -
  \frac{1}{2} \log \pi$, with positivity for $n \ge 16$ and $b_n / a_n^2 \to 1$.
* `ProbabilityTheory.stdUniformEmpiricalProcess`, `ProbabilityTheory.stdUniformEmpiricalSup`,
  `ProbabilityTheory.stdUniformEmpiricalSup_eq_iSup_rat`,
  `ProbabilityTheory.measurable_stdUniformEmpiricalSup`: the standardized uniform empirical process
  on $(0, 1)$, its guarded supremum over $(0, 1)$, boundedness and countable rational-supremum
  reduction on $(0, 1)^n$, and Borel measurability.
* `ProbabilityTheory.measureReal_stdUniformEmpiricalSup_fin_one`,
  `ProbabilityTheory.not_tendsto_jaeschke_of_identically_equal`: exact unconditional `n = 1`
  distribution law and non-independent sharpness counterexample under standard Lean axioms.
* `ProbabilityTheory.cdf_tendsto_of_tendstoInDistribution_gumbel_log_two`,
  `ProbabilityTheory.tendsto_measureReal_inv_jaeschkeScale_mul_sub_one_of_jaeschke_limit`,
  `ProbabilityTheory.chibisov_tendsto_measureReal_le_of_jaeschke_limit`: pointwise CDF
  convergence, weak convergence $V_{k_m} / a_{k_m} \to 1$, and Chibisov's divergence $V_{k_m} \to
  +\infty$ in probability deduced under standard Lean axioms from Jaeschke's Gumbel limit.

## References

* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-- Every unit-scale Gumbel measure `gumbelMeasure m 1` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureGumbelOne (m : ℝ) :
    IsProbabilityMeasure (gumbelMeasure m 1) :=
  isProbabilityMeasure_gumbelMeasure zero_lt_one m

/-! ### 1. Jaeschke norming sequences and standardized empirical supremum -/

section JaeschkeDefinitions

/-- Jaeschke's scaling sequence $a_n = \sqrt{2 \log \log n}$. -/
def jaeschkeScale (n : ℕ) : ℝ :=
  √(2 * Real.log (Real.log (n : ℝ)))

/-- Function-level unfolding of `ProbabilityTheory.jaeschkeScale`. -/
lemma jaeschkeScale_def (n : ℕ) :
    jaeschkeScale n = √(2 * Real.log (Real.log (n : ℝ))) :=
  rfl

/-- At `n = 0`, `jaeschkeScale 0 = 0`. -/
@[simp, grind =]
lemma jaeschkeScale_zero : jaeschkeScale 0 = 0 := by
  simp [jaeschkeScale_def]

/-- At `n = 1`, `jaeschkeScale 1 = 0`. -/
@[simp, grind =]
lemma jaeschkeScale_one : jaeschkeScale 1 = 0 := by
  simp [jaeschkeScale_def]

/-- `jaeschkeScale n` is nonnegative for every `n : ℕ`. -/
lemma jaeschkeScale_nonneg (n : ℕ) : 0 ≤ jaeschkeScale n :=
  Real.sqrt_nonneg _

/-- For `n ≥ 16`, `jaeschkeScale n` is strictly positive (`√2 < jaeschkeScale n`). -/
lemma jaeschkeScale_pos_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : 0 < jaeschkeScale n := by
  have hll : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_sixteen_le hn
  rw [jaeschkeScale_def]
  exact Real.sqrt_pos.mpr (by linarith)

/-- For `n ≥ 16`, `jaeschkeScale n ^ 2 = 2 * Real.log (Real.log (n : ℝ))`. -/
lemma jaeschkeScale_sq_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    jaeschkeScale n ^ 2 = 2 * Real.log (Real.log (n : ℝ)) := by
  have hll : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_sixteen_le hn
  rw [jaeschkeScale_def, Real.sq_sqrt (by linarith)]

/-- As `n → ∞`, `jaeschkeScale n → +∞`. -/
lemma tendsto_jaeschkeScale_atTop : Tendsto jaeschkeScale atTop atTop := by
  have hll : Tendsto (fun n : ℕ ↦ 2 * Real.log (Real.log (n : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact (Real.tendsto_sqrt_atTop.comp hll).congr fun _ ↦ rfl

/-- Jaeschke's centering sequence
$b_n = 2 \log \log n + \frac{1}{2} \log \log \log n - \frac{1}{2} \log \pi$. -/
def jaeschkeShift (n : ℕ) : ℝ :=
  2 * Real.log (Real.log (n : ℝ)) +
    (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) -
    (1 / 2 : ℝ) * Real.log Real.pi

/-- Function-level unfolding of `ProbabilityTheory.jaeschkeShift`. -/
lemma jaeschkeShift_def (n : ℕ) :
    jaeschkeShift n =
      2 * Real.log (Real.log (n : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) -
        (1 / 2 : ℝ) * Real.log Real.pi :=
  rfl

/-- Asymptotic ratio `jaeschkeShift n / jaeschkeScale n ^ 2 → 1` as `n → ∞`. -/
theorem tendsto_jaeschkeShift_div_jaeschkeScale_sq :
    Tendsto (fun n ↦ jaeschkeShift n / jaeschkeScale n ^ 2) atTop (𝓝 1) := by
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_log_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) /
      Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hll
  have h_const_div : Tendsto (fun n : ℕ ↦ Real.log Real.pi / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hll
  have h_sum : Tendsto (fun n : ℕ ↦
      1 + (1 / 4 : ℝ) * (Real.log (Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (n : ℝ))) -
        (1 / 4 : ℝ) * (Real.log Real.pi / Real.log (Real.log (n : ℝ)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (h_log_div.const_mul (1 / 4 : ℝ))).sub
      (h_const_div.const_mul (1 / 4 : ℝ))
  refine h_sum.congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn)
  dsimp only
  rw [jaeschkeShift_def, jaeschkeScale_sq_of_sixteen_le hn]
  field_simp [hll_pos.ne']
  ring

/-- The ratio `jaeschkeShift n / jaeschkeScale n` diverges to `+∞` as `n → ∞`. -/
lemma tendsto_jaeschkeShift_div_jaeschkeScale_atTop :
    Tendsto (fun n ↦ jaeschkeShift n / jaeschkeScale n) atTop atTop := by
  have hprod : Tendsto
      (fun n ↦ (jaeschkeShift n / jaeschkeScale n ^ 2) * jaeschkeScale n) atTop atTop :=
    tendsto_jaeschkeShift_div_jaeschkeScale_sq.pos_mul_atTop zero_lt_one
      tendsto_jaeschkeScale_atTop
  refine hprod.congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  have ha_ne : jaeschkeScale n ≠ 0 := (jaeschkeScale_pos_of_sixteen_le hn).ne'
  dsimp only
  field_simp [ha_ne]

/-- Standardized uniform empirical process
`n ↦ x ↦ t ↦ |√n * (F_n(t) - t)| / √(t * (1 - t))`, returning `0` when `n = 0`. -/
def stdUniformEmpiricalProcess (n : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  if hn : 0 < n then
    |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t)| / √(t * (1 - t))
  else 0

/-- Function-level unfolding of `ProbabilityTheory.stdUniformEmpiricalProcess`. -/
lemma stdUniformEmpiricalProcess_def (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    stdUniformEmpiricalProcess n x t =
      if hn : 0 < n then
        |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t)| / √(t * (1 - t))
      else 0 :=
  rfl

/-- At `n = 0`, `stdUniformEmpiricalProcess 0 x t = 0`. -/
@[simp, grind =]
lemma stdUniformEmpiricalProcess_zero (x : Fin 0 → ℝ) (t : ℝ) :
    stdUniformEmpiricalProcess 0 x t = 0 := by
  simp [stdUniformEmpiricalProcess_def]

/-- Evaluation of `stdUniformEmpiricalProcess n x t` for `0 < n`. -/
@[simp, grind =]
lemma stdUniformEmpiricalProcess_apply_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    stdUniformEmpiricalProcess n x t =
      |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t)| / √(t * (1 - t)) := by
  rw [stdUniformEmpiricalProcess_def, dite_eq_left hn]

/-- `stdUniformEmpiricalProcess n x t` is always nonnegative. -/
lemma stdUniformEmpiricalProcess_nonneg (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ stdUniformEmpiricalProcess n x t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [stdUniformEmpiricalProcess_apply_of_pos hn]
    positivity

/-- Right-continuity of `stdUniformEmpiricalProcess n x` at every interior point `t ∈ (0, 1)`. -/
theorem continuousWithinAt_stdUniformEmpiricalProcess_Ici {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (stdUniformEmpiricalProcess n x) (Set.Ici t) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext (fun u ↦ stdUniformEmpiricalProcess_zero x u)]
    exact continuousWithinAt_const
  · have hfn : stdUniformEmpiricalProcess n x = fun u ↦
        |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x u - u)| /
          √(u * (1 - u)) :=
      funext (stdUniformEmpiricalProcess_apply_of_pos hn x)
    rw [hfn]
    have hnum : ContinuousWithinAt
        (fun u ↦ |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x u - u)|)
        (Set.Ici t) t :=
      continuous_abs.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul
          ((@continuousWithinAt_empiricalCdfOfFintype_Ici (Fin n) _ ⟨⟨0, hn⟩⟩ x t).sub
            continuousWithinAt_id))
    have hden : ContinuousWithinAt (fun u ↦ √(u * (1 - u))) (Set.Ici t) t :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt).continuousWithinAt
    have hden_ne : √(t * (1 - t)) ≠ 0 := by
      have ht_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      exact (Real.sqrt_pos.mpr ht_pos).ne'
    exact hnum.div hden hden_ne

/-- Guarded supremum of `stdUniformEmpiricalProcess n x t` over `t ∈ (0, 1)`, returning `0` if
`n = 0` or if any sample point lies outside `(0, 1)`. -/
def stdUniformEmpiricalSup (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 0 < n then
    if ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then
      sSup ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) '' Set.univ)
    else 0
  else 0

/-- Function-level unfolding of `ProbabilityTheory.stdUniformEmpiricalSup`. -/
lemma stdUniformEmpiricalSup_def (n : ℕ) (x : Fin n → ℝ) :
    stdUniformEmpiricalSup n x =
      if 0 < n then
        if ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 then
          sSup ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) '' Set.univ)
        else 0
      else 0 :=
  rfl

/-- At `n = 0`, `stdUniformEmpiricalSup 0 x = 0`. -/
@[simp, grind =]
lemma stdUniformEmpiricalSup_zero (x : Fin 0 → ℝ) : stdUniformEmpiricalSup 0 x = 0 := by
  simp [stdUniformEmpiricalSup_def]

/-- Evaluation of `stdUniformEmpiricalSup n x` on the natural domain `0 < n` and
`∀ i, x i ∈ Set.Ioo 0 1`. -/
lemma stdUniformEmpiricalSup_of_pos_of_mem_Ioo {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x =
      sSup ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) '' Set.univ) := by
  simp [stdUniformEmpiricalSup_def, hn, hx]

/-- Evaluation of `stdUniformEmpiricalSup n x` off the open unit hypercube. -/
lemma stdUniformEmpiricalSup_of_not_mem_Ioo {n : ℕ} {x : Fin n → ℝ}
    (hx : ¬ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x = 0 := by
  by_cases hn : 0 < n
  · rw [stdUniformEmpiricalSup_def, ite_eq_left hn, ite_eq_right hx]
  · rw [stdUniformEmpiricalSup_def, ite_eq_right hn]

private lemma sqrt_div_sqrt_mul_one_sub_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t / √(t * (1 - t)) = √(t / (1 - t)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [Real.sqrt_mul ht.1.le, Real.sqrt_div ht.1.le]
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht.1.le
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hs1t : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  field_simp [hst, hs1t]
  exact hsq.symm

private lemma one_sub_div_sqrt_mul_one_sub_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) / √(t * (1 - t)) = √((1 - t) / t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [Real.sqrt_mul ht.1.le, Real.sqrt_div h1t.le]
  have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hs1t : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  field_simp [hst, hs1t]
  exact hsq.symm

private lemma empiricalCdfOfFintype_eq_zero_of_forall_lt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {t : ℝ} (ht : ∀ i : Fin n, t < x i) :
    @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t = 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalCdfOfFintype_apply]
  have hsum0 : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (ht i).not_ge _
  rw [hsum0, mul_zero]

private lemma empiricalCdfOfFintype_eq_one_of_forall_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {t : ℝ} (ht : ∀ i : Fin n, x i ≤ t) :
    @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t = 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalCdfOfFintype_apply]
  have hsum1 : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) = (n : ℝ) := by
    have hterm : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i ↦
      Set.indicator_of_mem (ht i) _
    simp [hterm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hsum1, Fintype.card_fin, inv_mul_cancel₀ hn_ne]

/-- When `0 < n` and `∀ i, x i ∈ Set.Ioo 0 1`, the standardized empirical process is uniformly
bounded above on `(0, 1)`. -/
theorem bddAbove_image_stdUniformEmpiricalProcess {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) '' Set.univ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hx i).1
  have hM_lt : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hx i).2
  have hm_le : ∀ i : Fin n, m ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
  have hle_M : ∀ i : Fin n, x i ≤ M := fun i ↦ Finset.le_sup' x (Finset.mem_univ i)
  let B : ℝ := max (√(n : ℝ) * √(m / (1 - m)))
    (max (√(n : ℝ) * √((1 - M) / M)) (√(n : ℝ) / √(m * (1 - M))))
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨t, ht⟩, -, rfl⟩
  dsimp only
  rw [stdUniformEmpiricalProcess_apply_of_pos hn]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1m_pos : 0 < 1 - m := sub_pos.mpr ((hm_le ⟨0, hn⟩).trans_lt (hx ⟨0, hn⟩).2)
  have h1M_pos : 0 < 1 - M := sub_pos.mpr hM_lt
  have hM_pos : 0 < M := hm_pos.trans_le ((hm_le ⟨0, hn⟩).trans (hle_M ⟨0, hn⟩))
  rcases lt_or_ge t m with htm | hmt
  · rw [empiricalCdfOfFintype_eq_zero_of_forall_lt hn fun i ↦ htm.trans_le (hm_le i),
      zero_sub, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht.1.le),
      mul_div_assoc, sqrt_div_sqrt_mul_one_sub_eq ht]
    have hdiv_le : t / (1 - t) ≤ m / (1 - m) :=
      div_le_div₀ hm_pos.le htm.le h1m_pos (sub_le_sub_left htm.le 1)
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le)
      (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  · rcases le_or_gt M t with hMt | htM
    · rw [empiricalCdfOfFintype_eq_one_of_forall_le hn fun i ↦ (hle_M i).trans hMt,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1t_pos.le), mul_div_assoc,
        one_sub_div_sqrt_mul_one_sub_eq ht]
      have hdiv_le : (1 - t) / t ≤ (1 - M) / M :=
        div_le_div₀ h1M_pos.le (sub_le_sub_left hMt 1) hM_pos hMt
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le)
        (Real.sqrt_nonneg _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hdiff_le : |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t| ≤ 1 := by
        have h0 := @empiricalCdfOfFintype_nonneg (Fin n) _ ⟨⟨0, hn⟩⟩ x t
        have h1 := @empiricalCdfOfFintype_le_one (Fin n) _ ⟨⟨0, hn⟩⟩ x t
        exact abs_sub_le_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hnum_le : |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t)| ≤
          √(n : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hdiff_le
      have hden_ge : √(m * (1 - M)) ≤ √(t * (1 - t)) :=
        Real.sqrt_le_sqrt (mul_le_mul hmt (sub_le_sub_left htM.le 1) h1M_pos.le ht.1.le)
      have hden_pos : 0 < √(m * (1 - M)) := Real.sqrt_pos.mpr (mul_pos hm_pos h1M_pos)
      exact (div_le_div₀ (Real.sqrt_nonneg _) hnum_le hden_pos hden_ge).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- On the natural domain, every interior value is bounded above by `stdUniformEmpiricalSup n x`. -/
lemma stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalProcess n x t ≤ stdUniformEmpiricalSup n x := by
  rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn hx]
  exact le_csSup (bddAbove_image_stdUniformEmpiricalProcess hn hx)
    ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩

/-- `stdUniformEmpiricalSup n x` is always nonnegative. -/
lemma stdUniformEmpiricalSup_nonneg (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ stdUniformEmpiricalSup n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_cases hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
    · exact (stdUniformEmpiricalProcess_nonneg n x (1 / 2)).trans
        (stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx (by norm_num))
    · rw [stdUniformEmpiricalSup_of_not_mem_Ioo hx]

/-- Countable rational supremum reduction for `stdUniformEmpiricalSup n x` on the natural domain
`0 < n` and `∀ i, x i ∈ Set.Ioo 0 1`. -/
theorem stdUniformEmpiricalSup_eq_iSup_rat {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x =
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1}, stdUniformEmpiricalProcess n x (q.val : ℝ) := by
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} := ⟨⟨1 / 2, by norm_num⟩⟩
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ↦
      stdUniformEmpiricalProcess n x (q.val : ℝ)) := by
    refine BddAbove.mono ?_ (bddAbove_image_stdUniformEmpiricalProcess hn hx)
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨(q.val : ℝ), q.property⟩, Set.mem_univ _, rfl⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦
    stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx q.property)
  rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn hx]
  have hne : ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) ''
      Set.univ).Nonempty :=
    ⟨stdUniformEmpiricalProcess n x (1 / 2), ⟨(1 / 2 : ℝ), by norm_num⟩, Set.mem_univ _, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨t, ht⟩, -, rfl⟩
  by_contra! hgt
  set M := ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1}, stdUniformEmpiricalProcess n x (q.val : ℝ)
  obtain ⟨u, htu, hu_sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((continuousWithinAt_stdUniformEmpiricalProcess_Ici x ht).eventually (Ioi_mem_nhds hgt))
  obtain ⟨q, htq, hqu⟩ := exists_rat_btwn (lt_min htu ht.2)
  have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans htq, hqu.trans_le (min_le_right _ _)⟩
  have hq_Ico : (q : ℝ) ∈ Set.Ico t u := ⟨htq.le, hqu.trans_le (min_le_left _ _)⟩
  exact not_lt_of_ge (le_ciSup hbdd ⟨q, hq_mem⟩) (hu_sub hq_Ico)

/-- Borel measurability of `stdUniformEmpiricalSup n : (Fin n → ℝ) → ℝ` for every `n : ℕ`. -/
theorem measurable_stdUniformEmpiricalSup (n : ℕ) : Measurable (stdUniformEmpiricalSup n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [funext stdUniformEmpiricalSup_zero]
    exact measurable_const
  · let A : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
    have hA_eq : A = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x; simp [A]
    have hA : MeasurableSet A := by
      rw [hA_eq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioo
    have h_ind : stdUniformEmpiricalSup n = A.indicator (fun x ↦
        ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1},
          stdUniformEmpiricalProcess n x (q.val : ℝ)) := by
      ext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, stdUniformEmpiricalSup_eq_iSup_rat hn hx]
      · rw [Set.indicator_of_notMem hx, stdUniformEmpiricalSup_of_not_mem_Ioo hx]
    rw [h_ind]
    refine Measurable.indicator (Measurable.iSup fun q ↦ ?_) hA
    have hfun : (fun x : Fin n → ℝ ↦ stdUniformEmpiricalProcess n x (q.val : ℝ)) = fun x ↦
        |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (q.val : ℝ) - (q.val : ℝ))| /
          √((q.val : ℝ) * (1 - (q.val : ℝ))) :=
      funext fun x ↦ stdUniformEmpiricalProcess_apply_of_pos hn x (q.val : ℝ)
    rw [hfun]
    exact (continuous_abs.measurable.comp (measurable_const.mul
      ((@measurable_empiricalCdfOfFintype_apply (Fin n) _ ⟨⟨0, hn⟩⟩ (q.val : ℝ)).sub
        measurable_const))).div measurable_const

end JaeschkeDefinitions

/-! ### 2. Unconditional `n = 1` base case and non-independent sharpness witness -/

section BaseCaseAndSharpness

private lemma stdUniformEmpiricalSup_const {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n (fun _ : Fin n ↦ u) =
      √(n : ℝ) * max √(u / (1 - u)) √((1 - u) / u) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let x : Fin n → ℝ := fun _ ↦ u
  have hx : ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h_lt : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → t < u →
      stdUniformEmpiricalProcess n x t = √(n : ℝ) * √(t / (1 - t)) := by
    intro t ht htu
    rw [stdUniformEmpiricalProcess_apply_of_pos hn,
      empiricalCdfOfFintype_eq_zero_of_forall_lt hn (fun _ ↦ htu),
      zero_sub, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht.1.le),
      mul_div_assoc, sqrt_div_sqrt_mul_one_sub_eq ht]
  have h_ge : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → u ≤ t →
      stdUniformEmpiricalProcess n x t = √(n : ℝ) * √((1 - t) / t) := by
    intro t ht hut
    rw [stdUniformEmpiricalProcess_apply_of_pos hn,
      empiricalCdfOfFintype_eq_one_of_forall_le hn (fun _ ↦ hut),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr ht.2).le),
      mul_div_assoc, one_sub_div_sqrt_mul_one_sub_eq ht]
  apply le_antisymm
  · rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn hx]
    have hne : ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.val) ''
        Set.univ).Nonempty :=
      ⟨stdUniformEmpiricalProcess n x u, ⟨u, hu⟩, Set.mem_univ _, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨⟨t, ht⟩, -, rfl⟩
    dsimp only
    rcases lt_or_ge t u with htu | hut
    · rw [h_lt ht htu]
      have hdiv : t / (1 - t) ≤ u / (1 - u) :=
        div_le_div₀ hu.1.le htu.le h1u (sub_le_sub_left htu.le 1)
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hdiv).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    · rw [h_ge ht hut]
      have hdiv : (1 - t) / t ≤ (1 - u) / u :=
        div_le_div₀ h1u.le (sub_le_sub_left hut 1) hu.1 hut
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hdiv).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  · rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
    refine max_le ?_ ?_
    · have hcont : ContinuousAt (fun t : ℝ ↦ √(n : ℝ) * √(t / (1 - t))) u :=
        continuousAt_const.mul ((continuousAt_id.div
          (continuousAt_const.sub continuousAt_id) h1u.ne').sqrt)
      have hlim : Tendsto (fun t : ℝ ↦ √(n : ℝ) * √(t / (1 - t))) (𝓝[<] u)
          (𝓝 (√(n : ℝ) * √(u / (1 - u)))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hu.1] with t ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
      rw [← h_lt ht01 ht.2]
      exact stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx ht01
    · rw [← h_ge hu le_rfl]
      exact stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx hu

private lemma one_le_max_sqrt_ratios {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ max √(u / (1 - u)) √((1 - u) / u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hprod : (u / (1 - u)) * ((1 - u) / u) = 1 := by
    field_simp [hu.1.ne', h1u.ne']
  have hmax : 1 ≤ max (u / (1 - u)) ((1 - u) / u) := by
    by_contra! hlt
    have h1 := mul_lt_mul' (lt_of_le_of_lt (le_max_left _ _) hlt).le
      (lt_of_le_of_lt (le_max_right _ _) hlt) (div_nonneg h1u.le hu.1.le) zero_lt_one
    linarith
  nth_rw 1 [← Real.sqrt_one]
  rcases le_max_iff.mp hmax with h | h
  · exact (Real.sqrt_le_sqrt h).trans (le_max_left _ _)
  · exact (Real.sqrt_le_sqrt h).trans (le_max_right _ _)

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : uniformMeasure (0 : ℝ) 1 {1} = 0 := by
    rw [uniformMeasure_apply, Set.singleton_inter_of_mem (by simp)]
    simp
  filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1),
    (ae_iff.mpr (by simpa using h1) : ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ≠ 1)] with u hu hne
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩

/-- **Exact `n = 1` base case (lower tail `y < 1`)**: for a single standard uniform observation,
`stdUniformEmpiricalSup 1 x ≥ 1` almost surely, so `{x | stdUniformEmpiricalSup 1 x ≤ y}` has
probability `0` for every `y < 1`. -/
theorem measureReal_stdUniformEmpiricalSup_fin_one_of_lt {y : ℝ} (hy : y < 1) :
    (Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1).real
      {x : Fin 1 → ℝ | stdUniformEmpiricalSup 1 x ≤ y} = 0 := by
  let P1 : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) P1 (uniformMeasure 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ uniformMeasure 0 1) 0
  have hae : ∀ᵐ x ∂P1, 1 ≤ stdUniformEmpiricalSup 1 x := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure_zero_one] with x hx
    have hfun : x = fun _ : Fin 1 ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [hfun, stdUniformEmpiricalSup_const one_pos hx]
    simpa using one_le_max_sqrt_ratios hx
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
  intro hge
  rw [Set.mem_ofPred_eq] at hx
  linarith

/-- **Exact `n = 1` base case (upper regime `1 ≤ y`)**: for a single standard uniform observation
and every `y ≥ 1`, `P(stdUniformEmpiricalSup 1 x ≤ y) = (y ^ 2 - 1) / (y ^ 2 + 1)`. -/
theorem measureReal_stdUniformEmpiricalSup_fin_one_of_le {y : ℝ} (hy : 1 ≤ y) :
    (Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1).real
      {x : Fin 1 → ℝ | stdUniformEmpiricalSup 1 x ≤ y} = (y ^ 2 - 1) / (y ^ 2 + 1) := by
  let P1 : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) P1 (uniformMeasure 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ uniformMeasure 0 1) 0
  let a : ℝ := 1 / (y ^ 2 + 1)
  let b : ℝ := y ^ 2 / (y ^ 2 + 1)
  have hy2_pos : 0 < y ^ 2 + 1 := by positivity
  have ha_pos : 0 < a := div_pos zero_lt_one hy2_pos
  have hb_lt : b < 1 := (div_lt_one hy2_pos).mpr (by linarith)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith) hy2_pos.le
  have hae_set : {x : Fin 1 → ℝ | stdUniformEmpiricalSup 1 x ≤ y} =ᵐ[P1]
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Icc a b := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure_zero_one] with x hx
    have hfun : x = fun _ : Fin 1 ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    have hsup : stdUniformEmpiricalSup 1 x = max √(x 0 / (1 - x 0)) √((1 - x 0) / x 0) := by
      conv_lhs => rw [hfun]
      rw [stdUniformEmpiricalSup_const one_pos hx]
      simp
    have h1u : 0 < 1 - x 0 := sub_pos.mpr hx.2
    have hle_iff : stdUniformEmpiricalSup 1 x ≤ y ↔ x 0 ∈ Set.Icc a b := by
      rw [hsup, max_le_iff, Real.sqrt_le_iff, Real.sqrt_le_iff]
      simp only [show 0 ≤ y by linarith, true_and, Set.mem_Icc]
      rw [div_le_iff₀ h1u, div_le_iff₀ hx.1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_le_iff₀ hy2_pos).mpr (by linarith),
          (le_div_iff₀ hy2_pos).mpr (by linarith)⟩
      · rintro ⟨h1, h2⟩
        have h1' : 1 ≤ x 0 * (y ^ 2 + 1) := (div_le_iff₀ hy2_pos).mp h1
        have h2' : x 0 * (y ^ 2 + 1) ≤ y ^ 2 := (le_div_iff₀ hy2_pos).mp h2
        exact ⟨by linarith, by linarith⟩
    exact hle_iff
  rw [measureReal_congr hae_set, measureReal_def,
    hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, uniformMeasure_apply]
  have hinter : Set.Icc a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc a b := by
    refine Set.inter_eq_left.mpr fun t ht ↦ ⟨ha_pos.trans_le ht.1, ht.2.trans hb_lt.le⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  dsimp only [a, b]
  field_simp [hy2_pos.ne']

/-- **Exact `n = 1` base case**: complete closed-form CDF of `stdUniformEmpiricalSup 1` under
`Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1` under standard Lean axioms. -/
theorem measureReal_stdUniformEmpiricalSup_fin_one (y : ℝ) :
    (Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1).real
      {x : Fin 1 → ℝ | stdUniformEmpiricalSup 1 x ≤ y} =
      if y < 1 then 0 else (y ^ 2 - 1) / (y ^ 2 + 1) := by
  split_ifs with hy
  · exact measureReal_stdUniformEmpiricalSup_fin_one_of_lt hy
  · exact measureReal_stdUniformEmpiricalSup_fin_one_of_le (le_of_not_gt hy)

private lemma continuousAt_cdf_gumbel_log_two (x : ℝ) :
    ContinuousAt (cdf (gumbelMeasure (Real.log 2) 1)) x := by
  have hc : Continuous (cdf (gumbelMeasure (Real.log 2) 1)) := by
    rw [funext (cdf_gumbelMeasure_eq zero_lt_one (Real.log 2))]
    fun_prop
  exact hc.continuousAt

private lemma measurable_jaeschke_stat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω : Ω ↦
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n) :=
  (measurable_const.mul ((measurable_stdUniformEmpiricalSup n).comp
    (measurable_pi_iff.mpr hX))).sub measurable_const

private lemma tendsto_jaeschkeScale_div_sqrt_zero :
    Tendsto (fun n : ℕ ↦ jaeschkeScale n / √(n : ℝ)) atTop (𝓝 0) := by
  have hsq_lim : Tendsto (fun n : ℕ ↦ √(2 * (Real.log (Real.log (n : ℝ)) / (n : ℝ))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).const_mul 2
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp h0
    simpa only [Function.comp_def, Real.sqrt_zero] using hc
  refine hsq_lim.congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn)
  dsimp only
  rw [jaeschkeScale_def, ← mul_div_assoc, Real.sqrt_div (by linarith [hll_pos])]

private lemma tendsto_jaeschkeScale_mul_sqrt_sub_jaeschkeShift_atTop :
    Tendsto (fun n : ℕ ↦ jaeschkeScale n * √(n : ℝ) - jaeschkeShift n) atTop atTop := by
  have hshift_div :
      Tendsto (fun n ↦ jaeschkeShift n / (jaeschkeScale n * √(n : ℝ))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n ↦
        (jaeschkeShift n / jaeschkeScale n ^ 2) * (jaeschkeScale n / √(n : ℝ)))
        atTop (𝓝 (1 * 0)) :=
      tendsto_jaeschkeShift_div_jaeschkeScale_sq.mul tendsto_jaeschkeScale_div_sqrt_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
    have ha_ne : jaeschkeScale n ≠ 0 := (jaeschkeScale_pos_of_sixteen_le hn).ne'
    have hsn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    dsimp only
    field_simp [ha_ne, hsn_ne]
  have hfac : Tendsto (fun n ↦ 1 - jaeschkeShift n / (jaeschkeScale n * √(n : ℝ)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hshift_div
  have hmul_top : Tendsto (fun n ↦ jaeschkeScale n * √(n : ℝ)) atTop atTop :=
    tendsto_jaeschkeScale_atTop.atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine (hfac.pos_mul_atTop zero_lt_one hmul_top).congr'
    ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  have ha_ne : jaeschkeScale n ≠ 0 := (jaeschkeScale_pos_of_sixteen_le hn).ne'
  have hsn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  dsimp only
  field_simp [ha_ne, hsn_ne]

/-- **Sharpness of mutual independence for Jaeschke's limit**: on the countable product space
`(ℕ → ℝ, Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1))`, the identically distributed
constant-copy array `X n i ω = ω 0` is measurable with `HasLaw (X n i) (uniformMeasure 0 1)`,
fails `iIndepFun (X n)` for every `n ≥ 2`, satisfies
`√n ≤ stdUniformEmpiricalSup n (fun i ↦ X n i ω)` almost surely for all `n ≥ 1`, diverges almost
surely as `jaeschkeScale n * V_n - jaeschkeShift n → +∞`, and therefore fails to converge in
distribution to `gumbelMeasure (Real.log 2) 1`. -/
theorem not_tendsto_jaeschke_of_identically_equal :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let X : (n : ℕ) → Fin n → (ℕ → ℝ) → ℝ := fun _ _ ω ↦ ω 0
    (∀ n i, Measurable (X n i)) ∧
      (∀ n i, HasLaw (X n i) (uniformMeasure 0 1) P) ∧
      (∀ n, 2 ≤ n → ¬ iIndepFun (X n) P) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
        √(n : ℝ) ≤ stdUniformEmpiricalSup n (fun i ↦ X n i ω)) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun n ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
          jaeschkeShift n)
        atTop atTop) ∧
      ¬ TendstoInDistribution
        (fun n ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
          jaeschkeShift n)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gumbelMeasure (Real.log 2) 1) := by
  intro P X
  have hmeas : ∀ n i, Measurable (X n i) := fun _ _ ↦ measurable_pi_apply 0
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P (uniformMeasure 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) 0
  have hlaw : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) P := fun _ _ ↦ hmp0.hasLaw
  have hnot_indep : ∀ n, 2 ≤ n → ¬ iIndepFun (X n) P := by
    intro n hn hind
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hi : IndepFun (fun ω : ℕ → ℝ ↦ ω 0) (fun ω : ℕ → ℝ ↦ ω 0) P :=
      hind.indepFun h01
    let S : Set ℝ := Set.Iic (1 / 2 : ℝ)
    have hinter := hi.measure_inter_preimage_eq_mul S S measurableSet_Iic measurableSet_Iic
    rw [Set.inter_self] at hinter
    have hval : P ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' S) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [hmp0.measure_preimage measurableSet_Iic.nullMeasurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
        cdf_uniformMeasure zero_lt_one (1 / 2)]
      norm_num
    rw [hval] at hinter
    have hhalf : (1 / 2 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
      have hr := congrArg ENNReal.toReal hinter
      simp [ENNReal.toReal_mul] at hr
    norm_num at hhalf
  have hae_sup : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      √(n : ℝ) ≤ stdUniformEmpiricalSup n (fun i ↦ X n i ω) := by
    filter_upwards [hmp0.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure_zero_one] with ω hω
      n hn
    have heq : (fun i : Fin n ↦ X n i ω) = fun _ : Fin n ↦ ω 0 := rfl
    rw [heq, stdUniformEmpiricalSup_const hn hω]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_max_sqrt_ratios hω)
  have hae_div : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n)
      atTop atTop := by
    filter_upwards [hae_sup] with ω hω
    refine tendsto_atTop_mono' atTop ?_ tendsto_jaeschkeScale_mul_sqrt_sub_jaeschkeShift_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact sub_le_sub_right
      (mul_le_mul_of_nonneg_left (hω n hn) (jaeschkeScale_nonneg n)) _
  have hnot_dist : ¬ TendstoInDistribution
      (fun n ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
        jaeschkeShift n)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gumbelMeasure (Real.log 2) 1) := by
    intro hdist
    have hcont : ContinuousAt (cdf ((gumbelMeasure (Real.log 2) 1).map id)) 0 := by
      rw [Measure.map_id]
      exact continuousAt_cdf_gumbel_log_two 0
    have hcdf_lim := hdist.tendsto_cdf_of_continuousAt hcont
    rw [Measure.map_id, cdf_gumbelMeasure_eq zero_lt_one (Real.log 2) 0] at hcdf_lim
    have hzero_lim : Tendsto (fun n : ℕ ↦
        cdf (P.map (fun ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
          jaeschkeShift n)) 0) atTop (𝓝 0) := by
      have hind_lim : Tendsto (fun n : ℕ ↦ ∫ ω, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)
          (jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
            jaeschkeShift n) ∂P) atTop (𝓝 (∫ _ : ℕ → ℝ, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
          (integrable_const 1) ?_ ?_
        · intro n
          exact ((measurable_const.indicator measurableSet_Iic).comp
            (measurable_jaeschke_stat (hmeas n))).aestronglyMeasurable
        · refine fun n ↦ ae_of_all _ fun ω ↦ ?_
          by_cases hle : jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
              jaeschkeShift n ≤ 0 <;> simp [hle]
        · filter_upwards [hae_div] with ω hω
          have hev_gt : ∀ᶠ n in atTop, 0 < jaeschkeScale n *
              stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n :=
            hω.eventually_gt_atTop 0
          exact tendsto_const_nhds.congr' (hev_gt.mono fun n hn ↦ by simp [not_le.mpr hn])
      simp only [integral_zero] at hind_lim
      refine hind_lim.congr fun n ↦ ?_
      have hm_var := measurable_jaeschke_stat (hmeas n)
      rw [Measure.cdf_map P _ hm_var.aemeasurable 0, ← integral_indicator_one
        (hm_var measurableSet_Iic)]
      rfl
    have heq := tendsto_nhds_unique hcdf_lim hzero_lim
    exact (Real.exp_pos _).ne' heq
  exact ⟨hmeas, hlaw, hnot_indep, hae_sup, hae_div, hnot_dist⟩

end BaseCaseAndSharpness

/-! ### 3. Under standard Lean axioms transfer corollaries from Jaeschke's Gumbel limit -/

section JaeschkeTransfers

universe u

/-- Pointwise CDF convergence under Jaeschke's extreme-value limit: if
`a_{k_m} V_m - b_{k_m}` converges in distribution to `gumbelMeasure (Real.log 2) 1`, then for
every `x : ℝ`, `P_m(a_{k_m} V_m - b_{k_m} ≤ x) → exp(-2 exp(-x))` as `m → ∞`. -/
theorem cdf_tendsto_of_tendstoInDistribution_gumbel_log_two
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} {V : (m : ℕ) → Ω m → ℝ}
    (hdist : TendstoInDistribution
      (fun m ω ↦ jaeschkeScale (k m) * V m ω - jaeschkeShift (k m))
      atTop (id : ℝ → ℝ) P (gumbelMeasure (Real.log 2) 1)) (x : ℝ) :
    Tendsto
      (fun m ↦ (P m).real {ω | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ x})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-x)))) := by
  have hcont : ContinuousAt (cdf ((gumbelMeasure (Real.log 2) 1).map id)) x := by
    rw [Measure.map_id]
    exact continuousAt_cdf_gumbel_log_two x
  have hcdf := hdist.tendsto_cdf_of_continuousAt hcont
  rw [Measure.map_id, cdf_gumbelMeasure_eq zero_lt_one (Real.log 2) x] at hcdf
  have hexp : -Real.exp (-((x - Real.log 2) / 1)) = -2 * Real.exp (-x) := by
    have hsplit : -((x - Real.log 2) / 1) = Real.log 2 + (-x) := by ring
    rw [hsplit, Real.exp_add, Real.exp_log two_pos]
    ring
  rw [hexp] at hcdf
  refine hcdf.congr fun m ↦ ?_
  rw [Measure.cdf_map (P m) _ (hdist.forall_aemeasurable m) x]
  rfl

/-- Weak law of large numbers at rate `√(2 log log n)` deduced from Jaeschke's Gumbel limit:
for every `ε > 0`, `P_m(|a_{k_m}⁻¹ V_m - 1| ≥ ε) → 0` as `m → ∞`. -/
theorem tendsto_measureReal_inv_jaeschkeScale_mul_sub_one_of_jaeschke_limit
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {V : (m : ℕ) → Ω m → ℝ} (hV_meas : ∀ m, Measurable (V m))
    (hdist : TendstoInDistribution
      (fun m ω ↦ jaeschkeScale (k m) * V m ω - jaeschkeShift (k m))
      atTop (id : ℝ → ℝ) P (gumbelMeasure (Real.log 2) 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m ↦ (P m).real {ω | ε ≤ |(jaeschkeScale (k m))⁻¹ * V m ω - 1|})
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hupper_lim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-2 * Real.exp (-x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * Real.exp (-x))) atTop (𝓝 1) := by
      have harg : Tendsto (fun x : ℝ ↦ -2 * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using h1.const_mul (-2 : ℝ)
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp harg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have hlower_lim : Tendsto (fun x : ℝ ↦ Real.exp (-2 * Real.exp x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num)
      Real.tendsto_exp_atTop)
  obtain ⟨x, hx_pos, hx_u, hx_l⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hupper_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3))).and
     (hlower_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3))))).exists
  have hcdf_p := cdf_tendsto_of_tendstoInDistribution_gumbel_log_two hdist x
  have hcdf_n : Tendsto (fun m ↦ (P m).real {ω | jaeschkeScale (k m) *
      V m ω - jaeschkeShift (k m) ≤ -x})
      atTop (𝓝 (Real.exp (-2 * Real.exp x))) := by
    simpa only [neg_neg] using
      cdf_tendsto_of_tendstoInDistribution_gumbel_log_two hdist (-x)
  have hshift_rat : Tendsto (fun m ↦ jaeschkeShift (k m) / jaeschkeScale (k m) ^ 2) atTop (𝓝 1) :=
    tendsto_jaeschkeShift_div_jaeschkeScale_sq.comp hk
  have hscale_sq : Tendsto (fun m ↦ jaeschkeScale (k m) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_jaeschkeScale_atTop.comp hk)
  have hev_k : ∀ᶠ m in atTop, 16 ≤ k m := hk.eventually_ge_atTop 16
  have hev_rat : ∀ᶠ m in atTop, |jaeschkeShift (k m) / jaeschkeScale (k m) ^ 2 - 1| ≤ ε / 2 :=
    hshift_rat.eventually (Metric.closedBall_mem_nhds 1 (by positivity))
  have hev_big : ∀ᶠ m in atTop, x + 1 ≤ (ε / 2) * jaeschkeScale (k m) ^ 2 :=
    (hscale_sq.const_mul_atTop (by positivity : 0 < ε / 2)).eventually_ge_atTop (x + 1)
  have hev_u : ∀ᶠ m in atTop,
      (P m).real {ω | x < jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)} < δ / 3 := by
    have hgt_lim : Tendsto (fun m ↦ 1 - (P m).real {ω | jaeschkeScale (k m) *
        V m ω - jaeschkeShift (k m) ≤ x})
        atTop (𝓝 (1 - Real.exp (-2 * Real.exp (-x)))) :=
      tendsto_const_nhds.sub hcdf_p
    refine (hgt_lim.eventually (Iio_mem_nhds hx_u)).mono fun m hm ↦ ?_
    have hm_var : Measurable fun ω ↦ jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) :=
      (measurable_const.mul (hV_meas m)).sub measurable_const
    have hset_compl : {ω : Ω m | x < jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)} =
        {ω : Ω m | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ x}ᶜ := by
      ext ω
      change x < _ ↔ ¬ (_ ≤ x)
      exact not_le.symm
    have hs : MeasurableSet {ω : Ω m | jaeschkeScale (k m) *
        V m ω - jaeschkeShift (k m) ≤ x} :=
      hm_var measurableSet_Iic
    rw [hset_compl, probReal_compl_eq_one_sub hs]
    exact hm
  have hev_l : ∀ᶠ m in atTop,
      (P m).real {ω | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ -x} < δ / 3 :=
    hcdf_n.eventually (Iio_mem_nhds hx_l)
  filter_upwards [hev_k, hev_rat, hev_big, hev_u, hev_l] with m hm16 hrat hbig hu hl
  have ha_pos : 0 < jaeschkeScale (k m) := jaeschkeScale_pos_of_sixteen_le hm16
  have hsub : {ω : Ω m | ε ≤ |(jaeschkeScale (k m))⁻¹ * V m ω - 1|} ⊆
      {ω : Ω m | x < jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)} ∪
      {ω : Ω m | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ -x} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    set Z := jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)
    have hsplit : (jaeschkeScale (k m))⁻¹ * V m ω - 1 =
        Z / jaeschkeScale (k m) ^ 2 + (jaeschkeShift (k m) / jaeschkeScale (k m) ^ 2 - 1) := by
      dsimp only [Z]
      field_simp [ha_pos.ne']
      ring
    have htri : ε ≤ |Z| / jaeschkeScale (k m) ^ 2 +
        |jaeschkeShift (k m) / jaeschkeScale (k m) ^ 2 - 1| := by
      rw [hsplit] at hω
      refine hω.trans ((abs_add_le _ _).trans_eq ?_)
      rw [abs_div, abs_of_pos (sq_pos_of_pos ha_pos)]
    have hdiv_ge : ε / 2 ≤ |Z| / jaeschkeScale (k m) ^ 2 := by linarith
    have hZ_ge : x + 1 ≤ |Z| := hbig.trans ((le_div_iff₀ (sq_pos_of_pos ha_pos)).mp hdiv_ge)
    rcases le_abs.mp hZ_ge with hZ_pos | hZ_neg
    · exact Or.inl (by change x < Z; linarith)
    · exact Or.inr (by change Z ≤ -x; linarith)
  have hmeas_le : (P m).real {ω : Ω m | ε ≤ |(jaeschkeScale (k m))⁻¹ * V m ω - 1|} ≤
      2 * (δ / 3) := by
    calc
      (P m).real {ω : Ω m | ε ≤ |(jaeschkeScale (k m))⁻¹ * V m ω - 1|}
        ≤ (P m).real ({ω : Ω m | x < jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)} ∪
            {ω : Ω m | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ -x}) :=
            measureReal_mono hsub
      _ ≤ (P m).real {ω : Ω m | x < jaeschkeScale (k m) * V m ω - jaeschkeShift (k m)} +
          (P m).real {ω : Ω m | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ -x} :=
            measureReal_union_le _ _
      _ ≤ δ / 3 + δ / 3 := add_le_add hu.le hl.le
      _ = 2 * (δ / 3) := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **Chibisov's (1966) divergence in probability** deduced from Jaeschke's Gumbel limit: for
every real threshold `M : ℝ`, `P_m(V_m ≤ M) → 0` as `m → ∞`. -/
theorem chibisov_tendsto_measureReal_le_of_jaeschke_limit
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {V : (m : ℕ) → Ω m → ℝ}
    (hdist : TendstoInDistribution
      (fun m ω ↦ jaeschkeScale (k m) * V m ω - jaeschkeShift (k m))
      atTop (id : ℝ → ℝ) P (gumbelMeasure (Real.log 2) 1)) (M : ℝ) :
    Tendsto (fun m ↦ (P m).real {ω | V m ω ≤ M}) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hlim_atBot : Tendsto (fun x : ℝ ↦ Real.exp (-2 * Real.exp (-x))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num)
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  obtain ⟨x, hx⟩ := (hlim_atBot.eventually (Iio_mem_nhds hδ)).exists
  have hcdf := cdf_tendsto_of_tendstoInDistribution_gumbel_log_two hdist x
  have ha_top : Tendsto (fun m ↦ jaeschkeScale (k m)) atTop atTop :=
    tendsto_jaeschkeScale_atTop.comp hk
  have hshift_top : Tendsto (fun m ↦ jaeschkeShift (k m) / jaeschkeScale (k m)) atTop atTop :=
    tendsto_jaeschkeShift_div_jaeschkeScale_atTop.comp hk
  have hdiff_atBot :
      Tendsto (fun m ↦ jaeschkeScale (k m) * M - jaeschkeShift (k m)) atTop atBot := by
    have hsub_top :
        Tendsto (fun m ↦ jaeschkeShift (k m) / jaeschkeScale (k m) - M) atTop atTop :=
      tendsto_atTop.mpr fun B ↦ (hshift_top.eventually_ge_atTop (B + M)).mono fun m hm ↦ by
        linarith
    have hneg : Tendsto (fun m ↦ jaeschkeScale (k m) *
        (jaeschkeShift (k m) / jaeschkeScale (k m) - M)) atTop atTop :=
      ha_top.atTop_mul_atTop₀ hsub_top
    have hbot : Tendsto (fun m ↦ -(jaeschkeScale (k m) *
        (jaeschkeShift (k m) / jaeschkeScale (k m) - M))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hneg
    refine hbot.congr' ((hk.eventually_ge_atTop 16).mono fun m hm ↦ ?_)
    have ha_ne : jaeschkeScale (k m) ≠ 0 := (jaeschkeScale_pos_of_sixteen_le hm).ne'
    dsimp only
    field_simp [ha_ne]
    ring
  filter_upwards [hk.eventually_ge_atTop 16, hdiff_atBot.eventually_le_atBot x,
    hcdf.eventually (Iio_mem_nhds hx)] with m hm16 hle hP
  have ha_pos : 0 < jaeschkeScale (k m) := jaeschkeScale_pos_of_sixteen_le hm16
  have hsub : {ω : Ω m | V m ω ≤ M} ⊆
      {ω : Ω m | jaeschkeScale (k m) * V m ω - jaeschkeShift (k m) ≤ x} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    linarith [mul_le_mul_of_nonneg_left hω ha_pos.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hP

end JaeschkeTransfers

end ProbabilityTheory
