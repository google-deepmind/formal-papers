module

public import PaperLib.Probability.Combinatorics.RandomPermutation.CycleVector
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Independent Poisson Cycle-Count Measure, Domination, and Buchstab Decay

Comparison between the truncated cycle-count law `(uniformMeasure V).map (cycleVec b)` on `Perm V`
and the independent Poisson product measure `Equiv.Perm.poissonCycleMeasure b` with coordinate rates
`(j + 1)⁻¹`:

1. **Poisson cycle measure and domination**: `Equiv.Perm.poissonCycleMeasure`, exact singleton real
   mass `e^{-H_b} ∏ ((j + 1)^{a_j} a_j!)⁻¹`, pointwise/measure/lintegral/Bochner-integral Poisson
   domination with sharp constant `e^{H_b}` (Arratia–Barbour–Tavaré, *Logarithmic Combinatorial
   Structures*, §1.3).
2. **Weighted Poisson cycle-sum tails and Panjer recursion**: Chernoff upper-tail inequality
   `poissonCycleMeasure_real_cycleSum_ge_le`, compound-Poisson (Panjer) recursion
   `mul_poissonCycleMeasure_real_cycleSum_eq`, and superexponential point-mass bound
   `exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le`.
3. **Rescaled short-cycle avoidance and Buchstab contraction**: exact Poisson–avoidance partition
   of unity `sum_poissonCycleMeasure_real_cycleSum_mul_noShortCyclesProb` and quantitative
   superexponential convergence `abs_exp_harmonic_mul_noShortCyclesProb_sub_one_le` of
   `exp (harmonic b) * noShortCyclesProb b s` to `1` for `b < s`, plus `Fin 3` witnesses.

## Main declarations

- `Equiv.Perm.poissonCycleMeasure`, `Equiv.Perm.poissonCycleMeasure_def`,
  `Equiv.Perm.instIsProbabilityMeasurePoissonCycleMeasure`,
  `Equiv.Perm.poissonCycleMeasure_real_singleton`,
  `Equiv.Perm.poissonCycleMeasure_real_singleton_zero`.
- `Equiv.Perm.uniformMeasure_real_cycleVec_le_exp_harmonic_mul_poisson`,
  `Equiv.Perm.map_cycleVec_uniformMeasure_le_smul_poisson`,
  `Equiv.Perm.lintegral_cycleVec_uniformMeasure_le`,
  `Equiv.Perm.integral_cycleVec_uniformMeasure_le`.
- `Equiv.Perm.poissonCycleMeasure_real_cycleSum_ge_le`,
  `Equiv.Perm.mul_poissonCycleMeasure_real_cycleSum_eq`,
  `Equiv.Perm.exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le`.
- `Equiv.Perm.sum_poissonCycleMeasure_real_cycleSum_mul_noShortCyclesProb`,
  `Equiv.Perm.abs_exp_harmonic_mul_noShortCyclesProb_sub_one_le`.

## References

* Yihong Wu, Jiaming Xu, Sophie H. Yu, *Testing correlation of unlabeled random graphs*,
  arXiv:2008.10097 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal Finset Topology BigOperators

namespace Equiv.Perm

/-! ### 1. Independent Poisson cycle-count measure and harmonic domination -/

section PoissonMeasureAndDomination

/-- The independent Poisson product measure on `Fin b → ℕ` whose $j$-th coordinate has rate
$(j + 1)^{-1}$. -/
noncomputable def poissonCycleMeasure (b : ℕ) : Measure (Fin b → ℕ) :=
  Measure.pi fun j : Fin b ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)

/-- Definitional unfolding of `Equiv.Perm.poissonCycleMeasure`. -/
theorem poissonCycleMeasure_def (b : ℕ) :
    poissonCycleMeasure b =
      Measure.pi fun j : Fin b ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹) := (rfl)

/-- `Equiv.Perm.poissonCycleMeasure b` is a probability measure on `Fin b → ℕ`. -/
instance instIsProbabilityMeasurePoissonCycleMeasure (b : ℕ) :
    IsProbabilityMeasure (poissonCycleMeasure b) := by
  rw [poissonCycleMeasure_def]; infer_instance

/-- Exact singleton real mass of `poissonCycleMeasure b`:
$\mathbb{P}_{\mathrm{Po}}(\{a\}) = e^{-H_b} \prod_{j : \mathrm{Fin}\,b}
\frac{1}{(j + 1)^{a_j} a_j!}$. -/
theorem poissonCycleMeasure_real_singleton (b : ℕ) (a : Fin b → ℕ) :
    (poissonCycleMeasure b).real {a} =
      exp (-(harmonic b : ℝ)) *
        ∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ)) := by
  rw [poissonCycleMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hharm : (harmonic b : ℝ) = ∑ j : Fin b, ((j.val + 1 : ℝ)⁻¹) := by
    rw [harmonic, Rat.cast_sum, Fin.sum_univ_eq_sum_range (fun i ↦ ((i + 1 : ℝ)⁻¹))]
    exact sum_congr rfl fun i _ ↦ by push_cast; rfl
  have hterm (j : Fin b) :
      ((poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)) {a j}).toReal =
        exp (-((j.val + 1 : ℝ)⁻¹)) *
          (1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) := by
    rw [← measureReal_def, poissonMeasure_real_singleton]
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
      div_eq_mul_inv, one_mul, mul_inv]; ring
  simp_rw [hterm, prod_mul_distrib, ← exp_sum, sum_neg_distrib, ← hharm]

/-- At the zero vector $0 : \mathrm{Fin}\,b \to \mathbb{N}$,
`(poissonCycleMeasure b).real {0} = exp (-(harmonic b : ℝ))`. -/
@[simp, grind =]
theorem poissonCycleMeasure_real_singleton_zero (b : ℕ) :
    (poissonCycleMeasure b).real {0} = exp (-(harmonic b : ℝ)) := by
  simp [poissonCycleMeasure_real_singleton]

/-- Pointwise Poisson domination:
$\mathbb{P}_V(\mathrm{cycleVec}_b(\sigma) = a) \le
e^{H_b}\, \mathrm{poissonCycleMeasure}(b)(\{a\})$. -/
theorem uniformMeasure_real_cycleVec_le_exp_harmonic_mul_poisson (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)]
    (b : ℕ) (a : Fin b → ℕ) :
    (uniformMeasure V).real {σ : Perm V | cycleVec b σ = a} ≤
      exp (harmonic b : ℝ) * (poissonCycleMeasure b).real {a} := by
  rw [poissonCycleMeasure_real_singleton, ← mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, one_mul]
  by_cases hr : ∑ j : Fin b, (j.val + 1) * a j ≤ Fintype.card V
  · rw [uniformMeasure_real_cycleVec_eq_of_le V hr]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ by positivity)
      (noShortCyclesProb_le_one _ _)
  · rw [uniformMeasure_real_cycleVec_eq_zero_of_lt V (not_le.mp hr)]
    exact prod_nonneg fun _ _ ↦ by positivity

/-- Measure-level Poisson domination on `Fin b → ℕ`:
$(\mathrm{cycleVec}_b)_* \mathrm{uniformMeasure}_V \le e^{H_b} \cdot
\mathrm{poissonCycleMeasure}_b$. -/
theorem map_cycleVec_uniformMeasure_le_smul_poisson (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] (b : ℕ) :
    (uniformMeasure V).map (cycleVec b) ≤
      ENNReal.ofReal (exp (harmonic b : ℝ)) • poissonCycleMeasure b := by
  have hmeas : Measurable (cycleVec b : Perm V → Fin b → ℕ) := measurable_of_countable _
  have hpt (a : Fin b → ℕ) :
      ((uniformMeasure V).map (cycleVec b)) {a} ≤
        ENNReal.ofReal (exp (harmonic b : ℝ)) * poissonCycleMeasure b {a} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton a)]
    have hpre : cycleVec b ⁻¹' {a} = {σ : Perm V | cycleVec b σ = a} := rfl
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top (uniformMeasure V) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (poissonCycleMeasure b) _),
      ← ENNReal.ofReal_mul (exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (uniformMeasure_real_cycleVec_le_exp_harmonic_mul_poisson V b a)
  refine Measure.le_iff'.mpr fun s ↦ ?_
  rw [smul_apply, smul_eq_mul]
  calc ((uniformMeasure V).map (cycleVec b)) s
      = ∑' a, s.indicator 1 a * ((uniformMeasure V).map (cycleVec b)) {a} := by
        rw [← lintegral_countable', lintegral_indicator_one MeasurableSet.of_discrete]
    _ ≤ ∑' a, s.indicator 1 a *
          (ENNReal.ofReal (exp (harmonic b : ℝ)) * poissonCycleMeasure b {a}) :=
        tsum_le_tsum (fun a ↦ mul_le_mul_right (hpt a) _)
    _ = ENNReal.ofReal (exp (harmonic b : ℝ)) * poissonCycleMeasure b s := by
        rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_countable',
          ← ENNReal.tsum_mul_left]
        exact tsum_congr fun a ↦ by ring

/-- `ℝ≥0∞`-lintegral Poisson domination (requiring no integrability hypothesis): for every
`g : (Fin k → ℕ) → ℝ≥0∞`,
$\int^- g(\mathrm{cycleVec}_k(\sigma))\, d\mathrm{uniformMeasure}_V \le
e^{H_k} \int^- g(z)\, d\mathrm{poissonCycleMeasure}_k$. -/
theorem lintegral_cycleVec_uniformMeasure_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] (k : ℕ)
    (g : (Fin k → ℕ) → ℝ≥0∞) :
    ∫⁻ σ, g (cycleVec k σ) ∂uniformMeasure V ≤
      ENNReal.ofReal (exp (harmonic k : ℝ)) * ∫⁻ z, g z ∂poissonCycleMeasure k := by
  rw [← lintegral_map (measurable_of_countable g) (measurable_of_countable _)]
  exact (lintegral_mono' (map_cycleVec_uniformMeasure_le_smul_poisson V k) le_rfl).trans_eq
    (lintegral_smul_measure _ _)

/-- Bochner-integral Poisson domination: for every nonnegative `g : (Fin k → ℕ) → ℝ` that is
integrable with respect to `poissonCycleMeasure k`,
$\int g(\mathrm{cycleVec}_k(\sigma))\, d\mathrm{uniformMeasure}_V \le
e^{H_k} \int g(z)\, d\mathrm{poissonCycleMeasure}_k$. -/
theorem integral_cycleVec_uniformMeasure_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Perm V)] [MeasurableSingletonClass (Perm V)] {k : ℕ}
    {g : (Fin k → ℕ) → ℝ} (hg_nn : ∀ a, 0 ≤ g a) (hg_int : Integrable g (poissonCycleMeasure k)) :
    ∫ σ, g (cycleVec k σ) ∂uniformMeasure V ≤
      exp (harmonic k : ℝ) * ∫ z, g z ∂poissonCycleMeasure k := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun σ ↦ hg_nn (cycleVec k σ))
      (measurable_of_countable _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
      (measurable_of_countable _).aestronglyMeasurable]
  have hfin : ∫⁻ z, ENNReal.ofReal (g z) ∂poissonCycleMeasure k ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z ↦ by
      rw [eNorm_eq_ofReal (hg_nn z)]) hg_int.2)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (lintegral_cycleVec_uniformMeasure_le V k (fun z ↦ ENNReal.ofReal (g z)))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_nonneg _)] at hle

end PoissonMeasureAndDomination

/-! ### 2. Weighted Poisson cycle-sum tails and Panjer recursion -/

section PoissonCycleSumBounds

private def cycleBox (b m : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ : Fin b ↦ range (m + 1)).filter fun a ↦ cycleSum b a ≤ m

private lemma mem_cycleBox {b m : ℕ} {a : Fin b → ℕ} : a ∈ cycleBox b m ↔ cycleSum b a ≤ m := by
  simp only [cycleBox, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hle j
  rw [cycleSum_def] at hle
  have hj : (j.val + 1) * a j ≤ ∑ i : Fin b, (i.val + 1) * a i :=
    single_le_sum (f := fun i : Fin b ↦ (i.val + 1) * a i)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  have h1 : a j ≤ (j.val + 1) * a j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j.val)
  omega

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : _root_.Set α) = ∑ a ∈ s, μ.real {a} := by
  rw [show (s : _root_.Set α) = ⋃ a ∈ s, ({a} : _root_.Set α) by ext a; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ _root_.Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]

private lemma log_one_add_le_frac {t : ℝ} (ht : 0 ≤ t) :
    log (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  let f : ℝ → ℝ := fun u ↦ u / 2 + 1 / 2 - (2 * (1 + u))⁻¹ - log (1 + u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
    have h1u : (1 : ℝ) + u ≠ 0 := by linarith
    have hA : HasDerivAt (fun z : ℝ ↦ z / 2 + 1 / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).div_const 2).add_const (1 / 2 : ℝ)
    have hB : HasDerivAt (fun z : ℝ ↦ (2 * (1 + z))⁻¹) (-(2 / (2 * (1 + u)) ^ 2)) u := by
      convert (((hasDerivAt_id' u).const_add 1).const_mul 2).inv (by linarith) using 1; ring
    have hC : HasDerivAt (fun z : ℝ ↦ log (1 + z)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1u
    convert (hA.sub hB).sub hC using 1; field_simp [h1u]; ring
  have hmono : MonotoneOn f (_root_.Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (by simpa [interior_Ici] using hu : 0 < u).le).differentiableAt
        |>.differentiableWithinAt)
      (fun u hu ↦ by rw [(hd u (by simpa [interior_Ici] using hu : 0 < u).le).deriv]; positivity)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hft : f t = t * (2 + t) / (2 * (1 + t)) - log (1 + t) := by
    dsimp only [f]; field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring
  linarith

private lemma exp_div_rpow_eq (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    (c / u) ^ u = exp (u * (log c - log u)) := by
  rw [rpow_def_of_pos (div_pos hc hu), log_div hc.ne' hu.ne', mul_comm]

private lemma exp_div_rpow_antitone {c u v : ℝ} (hc : 0 < c) (hu : c / exp 1 ≤ u) (huv : u ≤ v) :
    (c / v) ^ v ≤ (c / u) ^ u := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu; have hv0 := hu0.trans_le huv
  rw [exp_div_rpow_eq c v hc hv0, exp_div_rpow_eq c u hc hu0, exp_le_exp]
  let f : ℝ → ℝ := fun w ↦ w * (log c - log w)
  have hd (w : ℝ) (hw : 0 < w) : HasDerivAt f (log c - log w - 1) w := by
    convert (hasDerivAt_id' w).mul ((hasDerivAt_log hw.ne').const_sub (log c)) using 1
    rw [one_mul, mul_neg, mul_inv_cancel₀ hw.ne']; ring
  exact antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun w hw ↦ (hd w (lt_of_lt_of_le (by positivity) hw)).continuousAt.continuousWithinAt)
    (fun w hw ↦ (hd w (lt_of_lt_of_le (by positivity)
      (by simpa [interior_Ici] using hw : c / exp 1 < w).le)).differentiableAt
      |>.differentiableWithinAt)
    (fun w hw ↦ by
      have hw' : c / exp 1 < w := by simpa [interior_Ici] using hw
      rw [(hd w (lt_of_lt_of_le (by positivity) hw'.le)).deriv]
      have hlog : log c - 1 ≤ log w := by
        rw [← log_exp 1, ← log_div hc.ne' (exp_pos 1).ne']
        exact log_le_log (by positivity) hw'.le
      linarith) hu (hu.trans huv) huv

private lemma integral_exp_poissonMeasure (r : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℕ ↦ exp (c * (n : ℝ))) (poissonMeasure r) ∧
      ∫ n : ℕ, exp (c * (n : ℝ)) ∂poissonMeasure r = exp ((r : ℝ) * (exp c - 1)) := by
  have hsum : HasSum (fun n : ℕ ↦ exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) *
      exp (c * (n : ℝ))) (exp ((r : ℝ) * (exp c - 1))) := by
    simp_rw [show ∀ n : ℕ, exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) * exp (c * (n : ℝ)) =
      exp (-(r : ℝ)) * (((r : ℝ) * exp c) ^ n / (n.factorial : ℝ)) from fun n ↦ by
        rw [mul_pow, ← exp_natCast_mul, mul_comm (n : ℝ) c]; ring]
    convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp c)).mul_left (exp (-(r : ℝ)))
      using 1
    rw [← exp_eq_exp_ℝ, ← exp_add]; congr 1; ring
  exact ⟨by rw [integrable_poissonMeasure_iff]
            simpa [norm_eq_abs, abs_of_pos (exp_pos _)] using hsum.summable,
         by rw [integral_poissonMeasure]; simpa [smul_eq_mul] using hsum.tsum_eq⟩

/-- Chernoff upper-tail inequality for the weighted Poisson cycle sum: for $b \ge 1$ and
$t \ge 1$,
$\mathbb{P}_{\mathrm{Po}(b)}(\mathrm{cycleSum}_b(a) \ge t b) \le e^{-1} (e / t)^t$. -/
theorem poissonCycleMeasure_real_cycleSum_ge_le {b : ℕ} (hb : 1 ≤ b) {t : ℝ} (ht : 1 ≤ t) :
    (poissonCycleMeasure b).real {a : Fin b → ℕ | t * (b : ℝ) ≤ (cycleSum b a : ℝ)} ≤
      exp (-1) * (exp 1 / t) ^ t := by
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := by linarith
  set s := log t; have hs0 : 0 ≤ s := log_nonneg ht
  let f (j : Fin b) (n : ℕ) := exp (s * ((j.val + 1 : ℝ) / (b : ℝ)) * (n : ℝ))
  have hprod_eq (a : Fin b → ℕ) :
      exp (s * ((cycleSum b a : ℝ) / (b : ℝ))) = ∏ j : Fin b, f j (a j) := by
    rw [← exp_sum]; congr 1
    simp only [cycleSum_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sum_div,
      mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hint : Integrable (fun a : Fin b → ℕ ↦ exp (s * ((cycleSum b a : ℝ) / (b : ℝ))))
      (poissonCycleMeasure b) := by
    simp_rw [hprod_eq]
    exact Integrable.fintype_prod (μ := fun j : Fin b ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹))
      fun j ↦ (integral_exp_poissonMeasure _ _).1
  have hmgf : ∫ a, exp (s * ((cycleSum b a : ℝ) / (b : ℝ))) ∂poissonCycleMeasure b ≤
      exp (exp s - 1) := by
    simp_rw [hprod_eq]; rw [poissonCycleMeasure_def, integral_fintype_prod_eq_prod]
    rw [prod_congr rfl fun j _ ↦ (integral_exp_poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)
      (s * ((j.val + 1 : ℝ) / (b : ℝ)))).2, ← exp_sum, exp_le_exp]
    refine (sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hb0.ne'])
    set u := (j.val + 1 : ℝ) / (b : ℝ)
    have hu1 : u ≤ 1 := (div_le_one hb0).mpr (by exact_mod_cast j.isLt)
    have hconv := convexOn_exp.2 (_root_.Set.mem_univ (0 : ℝ)) (_root_.Set.mem_univ s)
      (sub_nonneg.mpr hu1) (by positivity) (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hconv
    have hle : exp (s * u) - 1 ≤ u * (exp s - 1) := by rw [mul_comm s u]; linarith
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (by dsimp [u]; field_simp [show (j.val + 1 : ℝ) ≠ 0 by positivity, hb0.ne'])
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ (exp_pos _).le)
    hint (exp (s * t))
  have hmeas_le : (poissonCycleMeasure b).real {a : Fin b → ℕ | t * (b : ℝ) ≤ (cycleSum b a : ℝ)} ≤
      (poissonCycleMeasure b).real
        {a : Fin b → ℕ | exp (s * t) ≤ exp (s * ((cycleSum b a : ℝ) / (b : ℝ)))} :=
    measureReal_mono fun _ ha ↦
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_div_iff₀ hb0).mpr ha) hs0)
  have hmul := (mul_le_mul_of_nonneg_left hmeas_le (exp_pos _).le).trans (hmarkov.trans hmgf)
  rw [← le_div_iff₀' (exp_pos _), ← exp_sub, exp_log ht0] at hmul
  exact hmul.trans_eq (by
    rw [exp_div_rpow_eq _ _ (exp_pos 1) ht0, log_exp, ← exp_add]
    congr 1; dsimp [s]; ring)

private lemma cycleSum_update_succ {b : ℕ} (c : Fin b → ℕ) (j : Fin b) :
    cycleSum b (Function.update c j (c j + 1)) = cycleSum b c + (j.val + 1) := by
  classical
  rw [cycleSum_def, cycleSum_def, ← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ _ (mem_univ j), Function.update_self,
    sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]]
  ring

private lemma mul_poissonCycleMeasure_real_singleton_update_succ {b : ℕ} (c : Fin b → ℕ)
    (j : Fin b) :
    (j.val + 1 : ℝ) * ((c j + 1 : ℕ) : ℝ) *
        (poissonCycleMeasure b).real {Function.update c j (c j + 1)} =
      (poissonCycleMeasure b).real {c} := by
  classical
  rw [poissonCycleMeasure_real_singleton, poissonCycleMeasure_real_singleton,
    ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    Function.update_self,
    prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]]
  set P := ∏ i ∈ univ.erase j, 1 / ((i.val + 1 : ℝ) ^ c i * ((c i).factorial : ℝ))
  have hj0 : (j.val + 1 : ℝ) ≠ 0 := by positivity
  have hfac : ((c j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1 : ((c j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hterm : (j.val + 1 : ℝ) * ((c j + 1 : ℕ) : ℝ) *
        (1 / ((j.val + 1 : ℝ) ^ (c j + 1) * ((c j + 1).factorial : ℝ))) =
      1 / ((j.val + 1 : ℝ) ^ c j * ((c j).factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; field_simp [hj0, hfac, hc1]
  linear_combination exp (-(harmonic b : ℝ)) * P * hterm

/-- Compound-Poisson (Panjer) recursion for the weighted cycle sum `cycleSum b` under
`poissonCycleMeasure b`: for all $b, m \in \mathbb{N}$,
$m\, \mathbb{P}_{\mathrm{Po}(b)}(\mathrm{cycleSum}_b = m) =
\sum_{\ell = 1}^{\min(b, m)} \mathbb{P}_{\mathrm{Po}(b)}(\mathrm{cycleSum}_b = m - \ell)$. -/
theorem mul_poissonCycleMeasure_real_cycleSum_eq (b m : ℕ) :
    (m : ℝ) * (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = m} =
      ∑ ℓ ∈ Icc 1 (min b m),
        (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = m - ℓ} := by
  classical
  let S (r : ℕ) : Finset (Fin b → ℕ) := (cycleBox b r).filter fun a ↦ cycleSum b a = r
  have hS_mem (r : ℕ) (a : Fin b → ℕ) : a ∈ S r ↔ cycleSum b a = r := by
    simp only [S, mem_filter, mem_cycleBox]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  have hS_meas (r : ℕ) :
      (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} =
        ∑ a ∈ S r, (poissonCycleMeasure b).real {a} := by
    rw [show {a : Fin b → ℕ | cycleSum b a = r} = (S r : _root_.Set (Fin b → ℕ)) by
      ext a; simp [hS_mem], measureReal_coe_finset]
  rw [hS_meas m, mul_sum]
  have hsplit : ∑ a ∈ S m, (m : ℝ) * (poissonCycleMeasure b).real {a} =
      ∑ j : Fin b, ∑ a ∈ S m,
        (j.val + 1 : ℝ) * (a j : ℝ) * (poissonCycleMeasure b).real {a} := by
    rw [← sum_comm]
    refine sum_congr rfl fun a ha ↦ ?_
    have hm : (m : ℝ) = ∑ j : Fin b, (j.val + 1 : ℝ) * (a j : ℝ) := by
      rw [← (hS_mem m a).mp ha, cycleSum_def, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hm, sum_mul]
  rw [hsplit]
  have hj_eval (j : Fin b) :
      ∑ a ∈ S m, (j.val + 1 : ℝ) * (a j : ℝ) * (poissonCycleMeasure b).real {a} =
        if j.val + 1 ≤ m then
          (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = m - (j.val + 1)}
        else 0 := by
    split_ifs with hjm
    · rw [hS_meas (m - (j.val + 1)),
        (sum_filter_of_ne (p := fun a ↦ 1 ≤ a j) fun a _ hne ↦ by
          by_contra hlt; push Not at hlt
          have ha0 : a j = 0 := by omega
          exact hne (by simp [ha0])).symm]
      refine sum_bij (fun a _ ↦ Function.update a j (a j - 1)) (fun a ha ↦ ?_)
        (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun c hc ↦ ?_) (fun a ha ↦ ?_)
      · obtain ⟨haS, haj⟩ := mem_filter.mp ha
        have hsum := (hS_mem m a).mp haS
        have hupd : Function.update (Function.update a j (a j - 1)) j
            ((Function.update a j (a j - 1)) j + 1) = a := by
          ext i; by_cases hij : i = j
          · subst hij; simp; omega
          · simp [hij]
        have hcs := cycleSum_update_succ (Function.update a j (a j - 1)) j
        rw [hupd, hsum] at hcs
        exact (hS_mem _ _).mpr (by omega)
      · obtain ⟨-, h1⟩ := mem_filter.mp ha₁; obtain ⟨-, h2⟩ := mem_filter.mp ha₂
        ext i; have hi := congrFun h i
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self] at hi; omega
        · simpa [hij] using hi
      · have hcS := (hS_mem _ c).mp hc
        refine ⟨Function.update c j (c j + 1), mem_filter.mpr ⟨(hS_mem m _).mpr ?_, ?_⟩, ?_⟩
        · rw [cycleSum_update_succ, hcS]; omega
        · simp
        · ext i; by_cases hij : i = j <;> simp [hij]
      · obtain ⟨-, haj⟩ := mem_filter.mp ha
        set c := Function.update a j (a j - 1)
        have ha_eq : a = Function.update c j (c j + 1) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [c]; omega
          · simp [c, hij]
        have haj_eq : a j = c j + 1 := by simp [c]; omega
        conv_lhs => rw [haj_eq, ha_eq]
        exact mul_poissonCycleMeasure_real_singleton_update_succ c j
    · refine sum_eq_zero fun a ha ↦ ?_
      have hsum := (hS_mem m a).mp ha
      rw [cycleSum_def] at hsum
      have hj_le : (j.val + 1) * a j ≤ m := hsum ▸
        single_le_sum (f := fun i : Fin b ↦ (i.val + 1) * a i)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      have ha0 : a j = 0 := by
        rcases eq_or_ne (a j) 0 with h0 | hne
        · exact h0
        · exfalso; have := Nat.le_mul_of_pos_right (j.val + 1) (Nat.pos_of_ne_zero hne); omega
      simp [ha0]
  simp_rw [hj_eval, ← sum_filter]
  refine sum_bij (fun j _ ↦ j.val + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun ℓ hℓ ↦ ?_) (fun _ _ ↦ rfl)
  · have hjm := (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨by omega, le_min j.isLt hjm⟩
  · ext; omega
  · obtain ⟨h1, h2⟩ := mem_Icc.mp hℓ
    exact ⟨⟨ℓ - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp; omega⟩, by simp; omega⟩

private lemma exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le_one (b r : ℕ) :
    exp (harmonic b : ℝ) * (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} ≤ 1 := by
  let instMS : MeasurableSpace (Perm (Fin r)) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin r)) := ⟨fun _ ↦ trivial⟩
  let S := (cycleBox b r).filter fun a ↦ cycleSum b a = r
  have hS (a : Fin b → ℕ) : a ∈ S ↔ cycleSum b a = r := by
    simp only [S, mem_filter, mem_cycleBox]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  rw [show {a : Fin b → ℕ | cycleSum b a = r} = (S : _root_.Set (Fin b → ℕ)) by ext a; simp [hS],
    measureReal_coe_finset, mul_sum]
  have hterm : ∀ a ∈ S, exp (harmonic b : ℝ) * (poissonCycleMeasure b).real {a} =
      (uniformMeasure (Fin r)).real {σ : Perm (Fin r) | cycleVec b σ = a} := fun a ha ↦ by
    have har : ∑ j : Fin b, (j.val + 1) * a j = r := by
      simpa [cycleSum_def] using (hS a).mp ha
    rw [uniformMeasure_real_cycleVec_eq_of_le (Fin r) (by rw [Fintype.card_fin, har]),
      Fintype.card_fin, har, Nat.sub_self, noShortCyclesProb_zero, mul_one,
      poissonCycleMeasure_real_singleton, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
      one_mul]
  rw [sum_congr rfl hterm, ← measureReal_biUnion_finset
    (f := fun a : Fin b → ℕ ↦ {σ : Perm (Fin r) | cycleVec b σ = a})
    (fun a₁ _ a₂ _ hne ↦ _root_.Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact measureReal_le_one

/-- Rescaled point-mass bound for the weighted Poisson cycle sum: for $b \ge 1$ and $m \ge 1$,
$e^{H_b}\, \mathbb{P}_{\mathrm{Po}(b)}(\mathrm{cycleSum}_b = m) \le (e / (m / b))^{m / b}$. -/
theorem exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) :
    exp (harmonic b : ℝ) * (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = m} ≤
      (exp 1 / ((m : ℝ) / (b : ℝ))) ^ ((m : ℝ) / (b : ℝ)) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    set u := (m : ℝ) / (b : ℝ); have hu0 : 0 < u := div_pos (Nat.cast_pos.mpr (by omega)) hb0
    by_cases h2b : m ≤ 2 * b
    · have hu2 : u ≤ 2 := (div_le_iff₀ hb0).mpr (by exact_mod_cast h2b)
      refine (exp_harmonic_mul_poissonCycleMeasure_real_cycleSum_le_one b m).trans ?_
      by_cases hu1 : u ≤ 1
      · rw [exp_div_rpow_eq _ _ (exp_pos 1) hu0, log_exp]
        exact one_le_exp (mul_nonneg hu0.le (by linarith [log_nonpos hu0.le hu1]))
      · push Not at hu1
        have he2 : (1 : ℝ) ≤ (exp 1 / 2) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
          exact one_le_pow₀ (by linarith [exp_one_gt_d9])
        exact he2.trans (exp_div_rpow_antitone (exp_pos 1)
          (by rw [div_self (exp_pos 1).ne']; exact hu1.le) hu2)
    · push Not at h2b
      have hu2 : 2 < u := (lt_div_iff₀ hb0).mpr (by exact_mod_cast h2b)
      have hrec := congrArg (exp (harmonic b : ℝ) * ·)
        (mul_poissonCycleMeasure_real_cycleSum_eq b m)
      rw [show min b m = b by omega, mul_sum,
        mul_left_comm (exp (harmonic b : ℝ)) (m : ℝ)] at hrec
      have hsum_le : (m : ℝ) *
          (exp (harmonic b : ℝ) *
            (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = m}) ≤
          (b : ℝ) * (exp 1 / (u - 1)) ^ (u - 1) := by
        rw [hrec]
        refine (sum_le_sum fun ℓ hℓ ↦ ?_).trans_eq
          (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
        have hℓb := (mem_Icc.mp hℓ).2
        have hge : u - 1 ≤ ((m - ℓ : ℕ) : ℝ) / (b : ℝ) := by
          rw [Nat.cast_sub (by omega : ℓ ≤ m), sub_div]
          linarith [(div_le_one hb0).mpr (by exact_mod_cast hℓb : (ℓ : ℝ) ≤ b)]
        exact (ih (m - ℓ) (by have := (mem_Icc.mp hℓ).1; omega) (by omega)).trans
          (exp_div_rpow_antitone (exp_pos 1) (by rw [div_self (exp_pos 1).ne']; linarith) hge)
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← le_div_iff₀' hm0] at hsum_le; refine hsum_le.trans ?_
      have hu1 : 0 < u - 1 := by linarith
      rw [exp_div_rpow_eq _ _ (exp_pos 1) hu1, log_exp,
        show (b : ℝ) * exp ((u - 1) * (1 - log (u - 1))) / (m : ℝ) =
          exp ((u - 1) * (1 - log (u - 1))) * u⁻¹ by dsimp [u]; field_simp [hm0.ne', hb0.ne'],
        show u⁻¹ = exp (-log u) by rw [exp_neg, exp_log hu0], ← exp_add,
        exp_div_rpow_eq _ _ (exp_pos 1) hu0, log_exp, exp_le_exp]
      have hlog := log_le_sub_one_of_pos (div_pos hu0 hu1); rw [log_div hu0.ne' hu1.ne'] at hlog
      have hmul := (mul_le_mul_of_nonneg_left hlog hu1.le).trans_eq
        (by field_simp [hu1.ne']; ring : (u - 1) * (u / (u - 1) - 1) = 1)
      linarith

/-! ### 3. Rescaled short-cycle avoidance and Buchstab window contraction -/

private lemma rpow_osc_step {u : ℝ} (hu : 1 < u) :
    log (1 + 1 / u) * ((exp 1 / (u - 1)) ^ (u - 1) / (u - 1) * exp (-(1 / (u - 1)))) ≤
      (exp 1 / u) ^ u / u * exp (-(1 / u)) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hlp : 0 < log (1 + 1 / u) := log_pos (by rw [lt_add_iff_pos_right]; positivity)
  have hA : u * log (1 + 1 / u) ≤ 1 - 1 / (2 * (u + 1)) := by
    have h := mul_le_mul_of_nonneg_left (log_one_add_le_frac (t := 1 / u) (by positivity)) hu0.le
    exact h.trans_eq (by field_simp [hu0.ne', show u + 1 ≠ 0 by linarith]; ring)
  have hB : u * (log u - log (u - 1)) ≤ 1 + 1 / (2 * (u - 1)) := by
    have hm := mul_le_mul_of_nonneg_left
      (log_one_add_le_frac (t := 1 / (u - 1)) (by positivity)) hu0.le
    rw [show 1 + 1 / (u - 1) = u / (u - 1) by field_simp [hu1.ne']; ring,
      log_div hu0.ne' hu1.ne'] at hm
    exact hm.trans_eq (by field_simp [hu0.ne', hu1.ne'])
  have hlogA : log u + log (log (1 + 1 / u)) ≤ -(1 / (2 * (u + 1))) := by
    rw [← log_mul hu0.ne' hlp.ne']
    linarith [log_le_sub_one_of_pos (mul_pos hu0 hlp)]
  have hdiff : (1 / (2 * (u - 1)) - 1 / (u * (u - 1))) - 1 / (2 * (u + 1)) =
      -(1 / (u * (u - 1) * (u + 1))) := by
    field_simp [hu0.ne', hu1.ne', show u + 1 ≠ 0 by linarith]; ring
  have hrew (w : ℝ) (hw : 0 < w) : (exp 1 / w) ^ w / w * exp (-(1 / w)) =
      exp (w * (1 - log w) - log w - 1 / w) := by
    rw [exp_div_rpow_eq _ _ (exp_pos 1) hw, log_exp, div_eq_mul_inv,
      show w⁻¹ = exp (-log w) by rw [exp_neg, exp_log hw], ← exp_add, ← exp_add]; ring_nf
  rw [hrew (u - 1) hu1, hrew u hu0, ← exp_log hlp, ← exp_add, exp_le_exp]
  have hfrac : 1 / (u - 1) - 1 / u = 1 / (u * (u - 1)) := by field_simp [hu0.ne', hu1.ne']; ring
  have hneg : -(1 / (u * (u - 1) * (u + 1))) ≤ 0 := neg_nonpos.mpr (by positivity)
  linarith

private noncomputable def rescaledAvoid (b s : ℕ) : ℝ :=
  exp (harmonic b : ℝ) * noShortCyclesProb b s

private lemma rescaledAvoid_eq_of_le {b s : ℕ} (hs1 : b + 1 ≤ s) (hs2 : s ≤ 2 * b + 1) :
    rescaledAvoid b s = exp (harmonic b : ℝ) / (s : ℝ) := by
  have hrec := mul_noShortCyclesProb_eq_sum (b := b) (m := s) (by omega)
  rw [sum_eq_single 0 (fun j hj hne ↦ noShortCyclesProb_eq_zero_of_le (by omega)
    (by have := mem_range.mp hj; omega)) (fun h0 ↦ absurd (mem_range.mpr (by omega)) h0),
    noShortCyclesProb_zero] at hrec
  unfold rescaledAvoid
  have hd : noShortCyclesProb b s = (s : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hrec)
  rw [hd, div_eq_mul_inv]

private lemma rescaledAvoid_step {b s : ℕ} (hs : b + 2 ≤ s) :
    (s : ℝ) * rescaledAvoid b s =
      ((s - 1 : ℕ) : ℝ) * rescaledAvoid b (s - 1) + rescaledAvoid b (s - b - 1) := by
  have h1 := mul_noShortCyclesProb_eq_sum (b := b) (m := s) (by omega)
  rw [show s - b = (s - 1 - b) + 1 by omega, sum_range_succ,
    ← mul_noShortCyclesProb_eq_sum (b := b) (m := s - 1) (by omega),
    show s - 1 - b = s - b - 1 by omega] at h1
  unfold rescaledAvoid; linear_combination exp (harmonic b : ℝ) * h1

private noncomputable def winMax (b r₀ : ℕ) : ℝ :=
  (Icc r₀ (r₀ + b)).sup' ⟨r₀, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r₀ b⟩⟩ (rescaledAvoid b)

private noncomputable def winMin (b r₀ : ℕ) : ℝ :=
  (Icc r₀ (r₀ + b)).inf' ⟨r₀, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r₀ b⟩⟩ (rescaledAvoid b)

private lemma winMin_le_rescaledAvoid_le_winMax (b : ℕ) {r₀ s : ℕ} (hr₀ : 1 ≤ r₀) (hs : r₀ ≤ s) :
    winMin b r₀ ≤ rescaledAvoid b s ∧ rescaledAvoid b s ≤ winMax b r₀ := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hle : s ≤ r₀ + b
    · exact ⟨inf'_le _ (mem_Icc.mpr ⟨hs, hle⟩), le_sup' _ (mem_Icc.mpr ⟨hs, hle⟩)⟩
    · push Not at hle
      have h1 := ih (s - 1) (by omega) (by omega); have h2 := ih (s - b - 1) (by omega) (by omega)
      have hstep := rescaledAvoid_step (b := b) (s := s) (by omega)
      have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hseq : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast (by omega : s - 1 + 1 = s)
      have hlo : (s : ℝ) * winMin b r₀ ≤ (s : ℝ) * rescaledAvoid b s := by
        rw [hstep, ← hseq, add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg _)) h2.1
      have hhi : (s : ℝ) * rescaledAvoid b s ≤ (s : ℝ) * winMax b r₀ := by
        rw [hstep, ← hseq, add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg _)) h2.2
      exact ⟨le_of_mul_le_mul_left hlo hs0, le_of_mul_le_mul_left hhi hs0⟩

/-- Exact Poisson–avoidance partition-of-unity identity: for all $b, N \in \mathbb{N}$,
$\sum_{r = 0}^N \mathbb{P}_{\mathrm{Po}(b)}(\mathrm{cycleSum}_b = r)\,
e^{H_b} d_b(N - r) = 1$. -/
theorem sum_poissonCycleMeasure_real_cycleSum_mul_noShortCyclesProb (b N : ℕ) :
    ∑ r ∈ range (N + 1),
      (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} *
        (exp (harmonic b : ℝ) * noShortCyclesProb b (N - r)) = 1 := by
  let instMS : MeasurableSpace (Perm (Fin N)) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  have hfib (r : ℕ) (hr : r ∈ range (N + 1)) :
      (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} *
          (exp (harmonic b : ℝ) * noShortCyclesProb b (N - r)) =
        ∑ a ∈ (cycleBox b N).filter (fun a ↦ cycleSum b a = r),
          (uniformMeasure (Fin N)).real {σ : Perm (Fin N) | cycleVec b σ = a} := by
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show {a : Fin b → ℕ | cycleSum b a = r} =
        (((cycleBox b N).filter fun a ↦ cycleSum b a = r) : _root_.Set (Fin b → ℕ)) by
        ext a; simp only [_root_.Set.mem_ofPred_eq, mem_coe, mem_filter, mem_cycleBox]
        exact ⟨fun h ↦ ⟨h ▸ hrN, h⟩, fun h ↦ h.2⟩,
      measureReal_coe_finset, sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    have har : ∑ j : Fin b, (j.val + 1) * a j = r := by
      simpa [cycleSum_def] using (mem_filter.mp ha).2
    rw [uniformMeasure_real_cycleVec_eq_of_le (Fin N) (by rw [Fintype.card_fin, har]; exact hrN),
      Fintype.card_fin, har, poissonCycleMeasure_real_singleton]
    have hc : exp (-(harmonic b : ℝ)) * exp (harmonic b : ℝ) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (∏ j : Fin b, 1 / ((j.val + 1 : ℝ) ^ a j * ((a j).factorial : ℝ))) *
      noShortCyclesProb b (N - r) * hc
  rw [sum_congr rfl hfib, sum_fiberwise_of_maps_to
    (fun _ ha ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_cycleBox.mp ha)))]
  simp_rw [uniformMeasure_real_setOf, Fintype.card_fin]; rw [← sum_div, ← Nat.cast_sum]
  rw [← card_eq_sum_card_fiberwise (fun σ _ ↦ mem_cycleBox.mpr
    (by simpa [Fintype.card_fin] using cycleSum_cycleVec_le_card (V := Fin N) b σ)),
    card_univ, Fintype.card_perm, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]

private lemma winMin_le_one_le_winMax (b : ℕ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    winMin b r₀ ≤ 1 ∧ 1 ≤ winMax b r₀ := by
  have htend : Tendsto (fun M : ℕ ↦ (poissonCycleMeasure b).real
      {a : Fin b → ℕ | cycleSum b a ≤ M}) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := poissonCycleMeasure b)
      (fun _ _ h _ ha ↦ by simp only [_root_.Set.mem_ofPred_eq] at ha ⊢; exact le_trans ha h :
        Monotone fun M : ℕ ↦ {a : Fin b → ℕ | cycleSum b a ≤ M})
    rw [show (⋃ M : ℕ, {a : Fin b → ℕ | cycleSum b a ≤ M}) = _root_.Set.univ by
      ext a; simp only [_root_.Set.mem_iUnion, _root_.Set.mem_ofPred_eq, _root_.Set.mem_univ,
        iff_true]; exact ⟨cycleSum b a, le_rfl⟩, measure_univ] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  have hdisj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
      _root_.Disjoint {a : Fin b → ℕ | cycleSum b a = r₁} {a : Fin b → ℕ | cycleSum b a = r₂} :=
    fun _ _ hne ↦ _root_.Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hbound (M : ℕ) :
      winMin b r₀ * (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a ≤ M} ≤ 1 ∧
        1 ≤ winMax b r₀ * (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a ≤ M} +
          exp (harmonic b : ℝ) * (1 - (poissonCycleMeasure b).real {a | cycleSum b a ≤ M}) := by
    set N := M + r₀
    have hsum : ∑ r ∈ range (N + 1),
        (poissonCycleMeasure b).real {a : Fin b → ℕ | cycleSum b a = r} *
          rescaledAvoid b (N - r) = 1 :=
      sum_poissonCycleMeasure_real_cycleSum_mul_noShortCyclesProb b N
    rw [show range (N + 1) = range (M + 1) ∪ Icc (M + 1) N by
          ext r; simp only [mem_range, mem_union, mem_Icc]; omega,
        sum_union (disjoint_left.mpr fun r h1 h2 ↦ by
          simp only [mem_range, mem_Icc] at h1 h2; omega)] at hsum
    have hPle : ∑ r ∈ range (M + 1), (poissonCycleMeasure b).real {a | cycleSum b a = r} =
        (poissonCycleMeasure b).real {a | cycleSum b a ≤ M} := by
      rw [← measureReal_biUnion_finset (fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne)
        (fun _ _ ↦ MeasurableSet.of_discrete)]; congr 1; ext a
      simp only [_root_.Set.mem_iUnion, mem_range, _root_.Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hr, heq⟩ ↦ by omega, fun h ↦ ⟨cycleSum b a, by omega, rfl⟩⟩
    have hPtail : ∑ r ∈ Icc (M + 1) N, (poissonCycleMeasure b).real {a | cycleSum b a = r} ≤
        1 - (poissonCycleMeasure b).real {a | cycleSum b a ≤ M} := by
      rw [← measureReal_biUnion_finset (fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne)
        (fun _ _ ↦ MeasurableSet.of_discrete),
        ← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      exact measureReal_mono fun a ha ↦ by
        simp only [_root_.Set.mem_iUnion, mem_Icc, _root_.Set.mem_ofPred_eq,
          _root_.Set.mem_compl_iff] at ha ⊢; obtain ⟨r, _, heq⟩ := ha; omega
    have hlo : winMin b r₀ * (poissonCycleMeasure b).real {a | cycleSum b a ≤ M} ≤
        ∑ r ∈ range (M + 1),
          (poissonCycleMeasure b).real {a | cycleSum b a = r} * rescaledAvoid b (N - r) := by
      rw [← hPle, mul_sum]; refine sum_le_sum fun r hr ↦ ?_; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (winMin_le_rescaledAvoid_le_winMax b hr₀ (s := N - r)
        (by have := mem_range.mp hr; omega)).1 measureReal_nonneg
    have hhi : ∑ r ∈ range (M + 1),
          (poissonCycleMeasure b).real {a | cycleSum b a = r} * rescaledAvoid b (N - r) ≤
        winMax b r₀ * (poissonCycleMeasure b).real {a | cycleSum b a ≤ M} := by
      rw [← hPle, mul_sum]; refine sum_le_sum fun r hr ↦ ?_; rw [mul_comm (winMax b r₀)]
      exact mul_le_mul_of_nonneg_left (winMin_le_rescaledAvoid_le_winMax b hr₀ (s := N - r)
        (by have := mem_range.mp hr; omega)).2 measureReal_nonneg
    have htnn : 0 ≤ ∑ r ∈ Icc (M + 1) N,
        (poissonCycleMeasure b).real {a | cycleSum b a = r} * rescaledAvoid b (N - r) :=
      sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
        (mul_nonneg (exp_pos _).le (noShortCyclesProb_nonneg _ _))
    have hthi : ∑ r ∈ Icc (M + 1) N,
          (poissonCycleMeasure b).real {a | cycleSum b a = r} * rescaledAvoid b (N - r) ≤
        exp (harmonic b : ℝ) * (1 - (poissonCycleMeasure b).real {a | cycleSum b a ≤ M}) :=
      (sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (exp_pos _).le (noShortCyclesProb_le_one _ _))
        measureReal_nonneg).trans (by
          rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hPtail (exp_pos _).le)
    exact ⟨by linarith, by linarith⟩
  have hsub1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) -
      (poissonCycleMeasure b).real {a | cycleSum b a ≤ M}) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
  have hmax : -winMax b r₀ ≤ -1 := le_of_tendsto
    (by simpa using ((htend.const_mul (winMax b r₀)).add
      (hsub1.const_mul (exp (harmonic b : ℝ)))).neg)
    (Eventually.of_forall fun M ↦ neg_le_neg (hbound M).2)
  exact ⟨le_of_tendsto (by simpa using htend.const_mul (winMin b r₀))
    (Eventually.of_forall fun M ↦ (hbound M).1), by linarith⟩

private lemma winOsc_contract {b r₀ : ℕ} (hb : 1 ≤ b) (hr₀ : b + 1 ≤ r₀) :
    winMax b r₀ - winMin b r₀ ≤
      log (1 + (b : ℝ) / (r₀ : ℝ)) * (winMax b (r₀ - b) - winMin b (r₀ - b)) := by
  have hne : (Icc r₀ (r₀ + b)).Nonempty := ⟨r₀, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r₀ b⟩⟩
  obtain ⟨s₁, hs₁, hmin_eq⟩ := exists_mem_eq_inf' hne (rescaledAvoid b)
  obtain ⟨s₂, hs₂, hmax_eq⟩ := exists_mem_eq_sup' hne (rescaledAvoid b)
  have hdiff (a c : ℕ) (ha : a ∈ Icc r₀ (r₀ + b)) (hc : c ∈ Icc r₀ (r₀ + b)) (hac : a ≤ c) :
      |rescaledAvoid b c - rescaledAvoid b a| ≤
        log (1 + (b : ℝ) / (r₀ : ℝ)) * (winMax b (r₀ - b) - winMin b (r₀ - b)) := by
    rw [← sum_Ico_sub (rescaledAvoid b) hac]
    have hterm (k : ℕ) (hk : k ∈ Ico a c) :
        |rescaledAvoid b (k + 1) - rescaledAvoid b k| ≤
          ((k + 1 : ℝ)⁻¹) * (winMax b (r₀ - b) - winMin b (r₀ - b)) := by
      have ha1 := (mem_Icc.mp ha).1; have hk1 := (mem_Ico.mp hk).1
      have hstep := rescaledAvoid_step (b := b) (s := k + 1) (by omega)
      rw [Nat.add_sub_cancel, show k + 1 - b - 1 = k - b by omega, Nat.cast_add, Nat.cast_one]
        at hstep
      have hsub_eq : rescaledAvoid b (k + 1) - rescaledAvoid b k =
          ((k + 1 : ℝ)⁻¹) * (rescaledAvoid b (k - b) - rescaledAvoid b k) := by
        have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hk0; rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]; linarith
      rw [hsub_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)]
      have hb1 := winMin_le_rescaledAvoid_le_winMax b (r₀ := r₀ - b) (s := k - b) (by omega)
        (by omega)
      have hb2 := winMin_le_rescaledAvoid_le_winMax b (r₀ := r₀ - b) (s := k) (by omega)
        (by omega)
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
        (by positivity)
    have hsum_inv : ∑ k ∈ Ico a c, ((k + 1 : ℝ)⁻¹) ≤ log (1 + (b : ℝ) / (r₀ : ℝ)) := by
      have hr0 : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : Ico a c ⊆ Ico r₀ (r₀ + b) := fun k hk ↦ by
        simp only [mem_Ico] at hk ⊢; have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hc).2; omega
      calc ∑ k ∈ Ico a c, ((k + 1 : ℝ)⁻¹)
          ≤ ∑ k ∈ Ico r₀ (r₀ + b), (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) :=
            (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
              (sum_le_sum fun k hk ↦ by
                have hk0 : (0 : ℝ) < (k : ℝ) :=
                  Nat.cast_pos.mpr (by have := (mem_Ico.mp hk).1; omega)
                have h1 := one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk0)
                rw [inv_div, log_div (by positivity) hk0.ne',
                  show 1 - (k : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℝ)⁻¹) by
                    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring] at h1
                push_cast; exact h1)
        _ = log (1 + (b : ℝ) / (r₀ : ℝ)) := by
            rw [sum_Ico_sub (fun k : ℕ ↦ log (k : ℝ)) (Nat.le_add_right r₀ b),
              ← log_div (by positivity) hr0.ne', Nat.cast_add, add_div, div_self hr0.ne']
    have hosc_nn : 0 ≤ winMax b (r₀ - b) - winMin b (r₀ - b) := by
      have := winMin_le_one_le_winMax b (r₀ := r₀ - b) (by omega); linarith
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans
      ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hsum_inv hosc_nn)))
  change winMax b r₀ = rescaledAvoid b s₂ at hmax_eq
  change winMin b r₀ = rescaledAvoid b s₁ at hmin_eq; rw [hmax_eq, hmin_eq]
  rcases le_total s₁ s₂ with hle | hle
  · exact (le_abs_self _).trans (hdiff s₁ s₂ hs₁ hs₂ hle)
  · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff s₂ s₁ hs₂ hs₁ hle)

private noncomputable def decayH (v : ℝ) : ℝ := (7 / 4 : ℝ) * ((exp 1 / v) ^ v / v)

/-- Quantitative Buchstab–Arratia–Tavaré superexponential convergence of rescaled short-cycle
avoidance: for $b \ge 1$, $s > b$, and $u = s / b > 1$,
$|e^{H_b} d_b(s) - 1| \le \frac{7}{4}\, \frac{(e / u)^u}{u}$. -/
theorem abs_exp_harmonic_mul_noShortCyclesProb_sub_one_le {b s : ℕ} (hb : 1 ≤ b) (hs : b < s) :
    |exp (harmonic b : ℝ) * noShortCyclesProb b s - 1| ≤
      (7 / 4 : ℝ) * ((exp 1 / ((s : ℝ) / (b : ℝ))) ^ ((s : ℝ) / (b : ℝ)) /
        ((s : ℝ) / (b : ℝ))) := by
  change |rescaledAvoid b s - 1| ≤ decayH ((s : ℝ) / (b : ℝ))
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : ∀ m : ℕ, b < m → winMax b m - winMin b m ≤
      decayH ((m : ℝ) / (b : ℝ)) * exp (-(1 / ((m : ℝ) / (b : ℝ)))) by
    have h1 := winMin_le_rescaledAvoid_le_winMax b (r₀ := s) (by omega) le_rfl
    have h2 := winMin_le_one_le_winMax b (r₀ := s) (by omega)
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans ((h s hs).trans
      (mul_le_of_le_one_right (by dsimp [decayH]; positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; set u := (m : ℝ) / (b : ℝ)
    have hu1 : 1 < u := (one_lt_div hb0).mpr (by exact_mod_cast hm)
    by_cases h2b : m ≤ 2 * b
    · have hu2 : u ≤ 2 := (div_le_iff₀ hb0).mpr (by exact_mod_cast h2b)
      have hosc_anti : winMax b m - winMin b m ≤ winMax b (b + 1) - winMin b (b + 1) := by
        have hhi : winMax b m ≤ winMax b (b + 1) := sup'_le _ _ fun k hk ↦
          (winMin_le_rescaledAvoid_le_winMax b (by omega) (by have := (mem_Icc.mp hk).1; omega)).2
        have hlo : winMin b (b + 1) ≤ winMin b m := le_inf' _ _ fun k hk ↦
          (winMin_le_rescaledAvoid_le_winMax b (by omega) (by have := (mem_Icc.mp hk).1; omega)).1
        linarith
      have hbase : winMax b (b + 1) - winMin b (b + 1) ≤ exp (2 / 3) / 2 := by
        have hhi : winMax b (b + 1) ≤ exp (harmonic b : ℝ) / ((b : ℝ) + 1) :=
          sup'_le _ _ fun k hk ↦ by
            rw [rescaledAvoid_eq_of_le (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega)]
            exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
              (by exact_mod_cast (mem_Icc.mp hk).1)
        have hlo : exp (harmonic b : ℝ) / (2 * (b : ℝ) + 1) ≤ winMin b (b + 1) :=
          le_inf' _ _ fun k hk ↦ by
            have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
            rw [rescaledAvoid_eq_of_le hk1 (by omega)]
            exact div_le_div_of_nonneg_left (exp_pos _).le (Nat.cast_pos.mpr (by omega))
              (by exact_mod_cast (by omega : k ≤ 2 * b + 1))
        have hexpH : exp (harmonic b : ℝ) / ((b : ℝ) + 1) ≤ exp (2 / 3) := by
          rw [← exp_log (by positivity : (0 : ℝ) < (b : ℝ) + 1), ← exp_sub, exp_le_exp]
          exact ((eulerMascheroniSeq_lt_eulerMascheroniConstant b).trans
            eulerMascheroniConstant_lt_two_thirds).le
        have hfrac : exp (harmonic b : ℝ) / ((b : ℝ) + 1) -
            exp (harmonic b : ℝ) / (2 * (b : ℝ) + 1) =
            (exp (harmonic b : ℝ) / ((b : ℝ) + 1)) * ((b : ℝ) / (2 * (b : ℝ) + 1)) := by
          field_simp [show (b : ℝ) + 1 ≠ 0 by positivity, show 2 * (b : ℝ) + 1 ≠ 0 by positivity]
          ring
        have hhalf : (b : ℝ) / (2 * (b : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [mul_le_mul hexpH hhalf (by positivity) (by positivity)]
      have hfn_anti : (exp 1 / 2) ^ (2 : ℝ) / 2 * exp (-(1 / 2)) ≤
          (exp 1 / u) ^ u / u * exp (-(1 / u)) := by
        let g : ℝ → ℝ := fun w ↦ w * (1 - log w) - log w - 1 / w
        have hrew (w : ℝ) (hw : 0 < w) : (exp 1 / w) ^ w / w * exp (-(1 / w)) = exp (g w) := by
          rw [exp_div_rpow_eq _ _ (exp_pos 1) hw, log_exp, div_eq_mul_inv,
            show w⁻¹ = exp (-log w) by rw [exp_neg, exp_log hw], ← exp_add, ← exp_add]
          dsimp [g]; ring_nf
        have hd (w : ℝ) (hw : 0 < w) : HasDerivAt g (-log w - (w - 1) / w ^ 2) w := by
          have h1 : HasDerivAt (fun z ↦ z * (1 - log z)) (-log w) w := by
            convert (hasDerivAt_id' w).mul ((hasDerivAt_log hw.ne').const_sub 1) using 1
            rw [one_mul, mul_neg, mul_inv_cancel₀ hw.ne']; ring
          have h2 : HasDerivAt (fun z ↦ log z) (1 / w) w := by
            simpa [one_div] using hasDerivAt_log hw.ne'
          have h3 : HasDerivAt (fun z ↦ 1 / z) (-1 / w ^ 2) w := by
            simpa [one_div, neg_div] using hasDerivAt_inv hw.ne'
          convert (h1.sub h2).sub h3 using 1; field_simp [hw.ne']; ring
        rw [hrew 2 (by norm_num), hrew u (by linarith), exp_le_exp]
        exact antitoneOn_of_deriv_nonpos (convex_Ici 1)
          (fun w hw ↦ (hd w (by linarith [_root_.Set.mem_Ici.mp hw])).continuousAt
            |>.continuousWithinAt)
          (fun w hw ↦ (hd w (by
            have : (1 : ℝ) < w := by simpa [interior_Ici] using hw
            linarith)).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ by
            have hw1 : (1 : ℝ) < w := by simpa [interior_Ici] using hw
            rw [(hd w (by linarith)).deriv]
            linarith [log_nonneg hw1.le, show 0 ≤ (w - 1) / w ^ 2 from
              div_nonneg (by linarith) (sq_nonneg w)]) hu1.le (by norm_num) hu2
      have hconst : exp (2 / 3) / 2 ≤
          (7 / 4 : ℝ) * ((exp 1 / 2) ^ (2 : ℝ) / 2 * exp (-(1 / 2))) := by
        have h1 : (exp 1 / 2) ^ (2 : ℝ) / 2 * exp (-(1 / 2)) = exp (3 / 2) / 8 := by
          norm_num; rw [div_pow, ← exp_natCast_mul]
          have hmul : exp (2 * 1) * exp (-(1 / 2)) = exp (3 / 2) := by
            rw [← exp_add]; congr 1; norm_num
          linarith [show exp ((2 : ℕ) * 1) / 2 ^ 2 / 2 * exp (-(1 / 2)) =
            (exp (2 * 1) * exp (-(1 / 2))) / 8 by push_cast; ring]
        have h6 : ((16 / 7 : ℝ)) ^ 6 ≤ (exp (5 / 6)) ^ 6 := by
          rw [← exp_natCast_mul, show ((6 : ℕ) : ℝ) * (5 / 6) = ((5 : ℕ) : ℝ) * 1 by norm_num,
            exp_natCast_mul]
          have h27 : (2718 / 1000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
          exact (by norm_num : ((16 / 7 : ℝ)) ^ 6 ≤ (2718 / 1000) ^ 5).trans
            (pow_le_pow_left₀ (by norm_num) h27 5)
        have hexp56 := le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le h6
        have hmul6 : exp (2 / 3) * exp (5 / 6) = exp (3 / 2) := by
          rw [← exp_add]; congr 1; norm_num
        rw [h1]; nlinarith [exp_pos (2 / 3)]
      dsimp only [decayH]; rw [mul_assoc]
      exact hosc_anti.trans (hbase.trans (hconst.trans
        (mul_le_mul_of_nonneg_left hfn_anti (by norm_num))))
    · push Not at h2b
      have hih := ih (m - b) (by omega) (by omega)
      have hcon := winOsc_contract hb (by omega : b + 1 ≤ m)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((m - b : ℕ) : ℝ) / (b : ℝ) = u - 1 by
        rw [Nat.cast_sub (by omega : b ≤ m), sub_div, div_self hb0.ne']] at hih
      rw [show (b : ℝ) / (m : ℝ) = 1 / u by dsimp [u]; field_simp [hb0.ne', hm_ne]] at hcon
      have hlnn : 0 ≤ log (1 + 1 / u) := log_nonneg (by linarith [show 0 < 1 / u by positivity])
      dsimp only [decayH] at hih ⊢
      exact hcon.trans ((by linarith [mul_le_mul_of_nonneg_left hih hlnn] : _ ≤
        (7 / 4 : ℝ) * (log (1 + 1 / u) *
          ((exp 1 / (u - 1)) ^ (u - 1) / (u - 1) * exp (-(1 / (u - 1)))))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (rpow_osc_step hu1) (by norm_num)))

end PoissonCycleSumBounds

/-! ### 4. Concrete `Fin 3` Poisson domination witness -/

section FinThreeWitness

/-- Non-degenerate concrete witness on `Perm (Fin 3)` with $b = 1$: at the zero vector
$0 : \mathrm{Fin}\,1 \to \mathbb{N}$, the uniform derangement event has mass $1 / 3 > 0$, strictly
dominated by $e^{H_1}\, \mathbb{P}_{\mathrm{Po}(1)}(\{0\}) = 1$. -/
private theorem exists_measurableSpace_perm_fin_three_poissonDomination_witness :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@uniformMeasure (Fin 3) m) ∧
      (@uniformMeasure (Fin 3) m).real {σ : Perm (Fin 3) | cycleVec 1 σ = 0} = 1 / 3 ∧
      (@uniformMeasure (Fin 3) m).real {σ : Perm (Fin 3) | cycleVec 1 σ = 0} <
        exp (harmonic 1 : ℝ) * (poissonCycleMeasure 1).real {0} := by
  let instMS : MeasurableSpace (Perm (Fin 3)) := ⊤
  have instMSC : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · have heq : {σ : Perm (Fin 3) | cycleVec 1 σ = 0} =
        {σ : Perm (Fin 3) | ∀ ℓ ∈ Icc 1 1, σ.cycleCount ℓ = 0} := by
      ext σ; exact cycleVec_eq_zero_iff 1 σ
    rw [heq, uniformMeasure_real_noShortCycles (Fin 3) 1, Fintype.card_fin,
      noShortCyclesProb_one_fin_three]
  · have hmass : (uniformMeasure (Fin 3)).real {σ : Perm (Fin 3) | cycleVec 1 σ = 0} = 1 / 3 := by
      have heq : {σ : Perm (Fin 3) | cycleVec 1 σ = 0} =
          {σ : Perm (Fin 3) | ∀ ℓ ∈ Icc 1 1, σ.cycleCount ℓ = 0} := by
        ext σ; exact cycleVec_eq_zero_iff 1 σ
      rw [heq, uniformMeasure_real_noShortCycles (Fin 3) 1, Fintype.card_fin,
        noShortCyclesProb_one_fin_three]
    rw [hmass, poissonCycleMeasure_real_singleton_zero, ← exp_add, add_neg_cancel, exp_zero]
    norm_num

end FinThreeWitness

end Equiv.Perm
