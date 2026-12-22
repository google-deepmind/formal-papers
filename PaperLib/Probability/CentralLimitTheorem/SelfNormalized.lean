module

public import PaperLib.Probability.CentralLimitTheorem.HallHeyde
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.CentralLimitTheorem.SelfNormalizedChar

import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Uniform
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Self-Normalized Martingale Central Limit Theorems

This module proves self-normalized martingale central limit theorems allowing genuinely random,
non-stabilizing asymptotic variance limits under nested row filtrations, together with a
conditional-stabilization varying-space theorem and sharp non-vacuity and counterexample
witnesses under standard Lean axioms.

1. **Nested-filtration random-variance Hall–Heyde CLT**:
   `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_sum_sq_of_nested`
   deduces `(∑_{j < k n} ξ n j) / √(∑_{j < k n} ξ n j ^ 2) ⇒ N(0, 1)` from characteristic-function
   convergence (`SelfNormalizedChar`) and Slutsky division by `√(Q_n / v)`.
2. **Lyapunov predictable-variation form**:
   `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_nested_lyapunov`
   handles `V_n^2 / a_n →^P v > 0`, `Q_n / V_n^2 →^P 1`, and a normalized `(2 + δ)`-moment
   Lyapunov condition.
3. **Conditional-stabilization varying-space CLT**:
   `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_condStab` covers
   arrays on varying probability spaces `(Ω n, P n)` whose realized quadratic variation stabilizes
   relative to an `ℱ n 0`-measurable positive random scale `σ n`.
4. **Random-variance witness and non-nested counterexample**:
   `ProbabilityTheory.exists_selfNormalized_randomVar_witness` constructs a two-regime Rademacher
   array with non-constant `v ∈ {1, 4}`, while
   `ProbabilityTheory.exists_nonNested_selfNormalized_counterexample` constructs a Wiener-increment
   array satisfying every hypothesis except filtration nesting whose self-normalized sums fail to
   converge to `N(0, 1)`.

## Main declarations

* `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_sum_sq_of_nested`
* `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_nested_lyapunov`
* `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_condStab`
* `ProbabilityTheory.exists_selfNormalized_randomVar_witness`
* `ProbabilityTheory.exists_nonNested_selfNormalized_counterexample`

## References

* Gabriel Saco, *Fixed-Horizon Self-Normalized Inference for Adaptive Experiments via Martingale
  AIPW/DML with Logged Propensities*, arXiv:2602.15559 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fold_max_zero_lt {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ j ∈ s, f j < c) : s.fold max (0 : ℝ) f < c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma stronglyMeasurable_fold_max_zero {ι Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const]
  | insert a t _ ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ f j ω)) =
        fun ω ↦ max (f a ω) (t.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).sup
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rpow_fold_max_zero_abs_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ}
    (hp : 0 < p) : (s.fold max (0 : ℝ) (fun j ↦ |f j|)) ^ p ≤ ∑ j ∈ s, |f j| ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    rcases le_total |f a| (t.fold max (0 : ℝ) (fun j ↦ |f j|)) with hle | hle
    · rw [max_eq_right hle]
      exact ih.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p))
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

private lemma fold_max_zero_sq_le_one_add_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {p : ℝ} (hp : 2 ≤ p) : s.fold max (0 : ℝ) (fun j ↦ f j ^ 2) ≤ 1 + ∑ j ∈ s, |f j| ^ p := by
  refine fold_max_zero_le s (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) fun j hj ↦ ?_
  have h1 : f j ^ 2 ≤ 1 + |f j| ^ p := by
    rcases le_or_gt |f j| 1 with hle | hgt
    · have hsq : f j ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (f j)]
      linarith [Real.rpow_nonneg (abs_nonneg (f j)) p]
    · have hsq : f j ^ 2 ≤ |f j| ^ p := by
        rw [show f j ^ 2 = |f j| ^ (2 : ℝ) by rw [← sq_abs]; norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le hgt.le hp
      linarith
  have h2 : |f j| ^ p ≤ ∑ r ∈ s, |f r| ^ p :=
    Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hj
  linarith

private lemma aestronglyMeasurable_of_tendsto_row_seq {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ}
    {X : ℕ → Ω₀ → ℝ} {v : Ω₀ → ℝ}
    (hX_sm : ∀ n, StronglyMeasurable[⨆ r ≤ n, ℱ r (k r)] (X n))
    (hX_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤ |X n ω - v ω|}) atTop (𝓝 0)) :
    AEStronglyMeasurable v P₀ := by
  let G : ℕ → MeasurableSpace Ω₀ := fun m ↦ ⨆ r ≤ m, ℱ r (k r)
  have hG_mono : Monotone G := fun i j hij ↦ iSup₂_mono' fun r hr ↦ ⟨r, hr.trans hij, le_rfl⟩
  exact (aestronglyMeasurable_iSup_of_tendsto_measure hX_sm hX_prob).mono
    (iSup_le fun m ↦ iSup₂_le fun r _ ↦ (ℱ r).le (k r))

private lemma tendsto_measureReal_lt_inv_add_one {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {v : Ω₀ → ℝ}
    (hv_sm : StronglyMeasurable v) (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω) :
    Tendsto (fun m : ℕ ↦ P₀.real {ω | v ω < ((m : ℝ) + 1)⁻¹}) atTop (𝓝 0) := by
  have hU : {ω | 0 < v ω} = ⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ (exists_nat_one_div_lt h).imp fun m hm ↦ by simpa [one_div] using hm.le,
      fun ⟨_, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩
  have hUp : P₀ (⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω}) = 1 := by
    rw [← hU]
    have hc : P₀ (v ⁻¹' Set.Ioi 0)ᶜ = 0 := by rwa [ae_iff] at hv_pos
    have hadd := measure_add_measure_compl (hv_sm.measurable (measurableSet_Ioi (a := (0 : ℝ))))
      (μ := P₀)
    rw [hc, add_zero, measure_univ] at hadd; exact hadd
  have h1 : Tendsto (fun m : ℕ ↦ P₀ {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω}) atTop (𝓝 1) := by
    rw [← hUp]
    exact tendsto_measure_iUnion_atTop fun i j hij ω (hω : ((i : ℝ) + 1)⁻¹ ≤ v ω) ↦
      le_trans (inv_anti₀ (by positivity) (by gcongr)) hω
  have h2 : Tendsto (fun m : ℕ ↦ P₀.real {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω}) atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def, ← measureReal_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  have h3 : Tendsto (fun m : ℕ ↦ 1 - P₀.real {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω}) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  refine h3.congr fun m ↦ ?_
  have hm : MeasurableSet {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω} := hv_sm.measurable measurableSet_Ici
  have hadd := measureReal_add_measureReal_compl hm (μ := P₀)
  rw [probReal_univ] at hadd
  rw [show {ω | v ω < ((m : ℝ) + 1)⁻¹} = {ω | ((m : ℝ) + 1)⁻¹ ≤ v ω}ᶜ by ext ω; simp [not_le]]
  linarith

private lemma tendsto_measureReal_gt_add_one {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {v : Ω₀ → ℝ} (hv_sm : StronglyMeasurable v) :
    Tendsto (fun m : ℕ ↦ P₀.real {ω | (m : ℝ) + 1 < v ω}) atTop (𝓝 0) := by
  have hI : (⋂ m : ℕ, {ω | (m : ℝ) + 1 < v ω}) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact exists_nat_gt (v ω) |>.imp fun m hm ↦ hm.le.trans (by linarith)
  have h1 : Tendsto (fun m : ℕ ↦ P₀ {ω | (m : ℝ) + 1 < v ω}) atTop (𝓝 0) := by
    rw [← measure_empty (μ := P₀), ← hI]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ (hv_sm.measurable (measurableSet_Ioi (a := (m : ℝ) + 1))).nullMeasurableSet)
      (fun i j hij ω (hω : (j : ℝ) + 1 < v ω) ↦ lt_of_le_of_lt (by gcongr) hω)
      ⟨0, measure_ne_top P₀ _⟩
  simpa only [ENNReal.toReal_zero, Function.comp_def, ← measureReal_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1

private lemma gaussianReal_Ioo_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Set.Ioo a b) := by
  rw [pos_iff_ne_zero]; intro h0
  have hvol : volume (Set.Ioo a b) = 0 := gaussianReal_absolutelyContinuous' 0 hv h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith

private lemma gaussianReal_Ioi_pos {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal 0 v (Set.Ioi a) :=
  (gaussianReal_Ioo_pos hv (by linarith : a < a + 1)).trans_le (measure_mono fun _ hx ↦ hx.1)

private lemma gaussianReal_Iio_pos {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal 0 v (Set.Iio a) :=
  (gaussianReal_Ioo_pos hv (by linarith : a - 1 < a)).trans_le (measure_mono fun _ hx ↦ hx.2)

private lemma IsMartingaleDiffArray.stronglyMeasurable_rowSum
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hξ : IsMartingaleDiffArray ξ ℱ k P) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
    hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)

private lemma IsMartingaleDiffArray.stronglyMeasurable_rowOptQuadVar
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} (hξ : IsMartingaleDiffArray ξ ℱ k P) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
    (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2

end Helpers

/-! ### Nested-Filtration Self-Normalized Martingale CLTs -/

section NestedCLT

/-- **Nested-filtration random-variance Hall–Heyde self-normalized CLT**:
if `(ξ, ℱ, k)` is a square-integrable martingale difference array on `(Ω₀, P₀)` with nested
filtrations `ℱ n j ≤ ℱ (n + 1) j`, `max_{j < k n} |ξ n j| →^P 0`, optional quadratic variation
`∑_{j < k n} ξ n j ^ 2 →^P v` with `v > 0` a.e., and `sup_n E[max_{j < k n} ξ n j ^ 2] < ∞`, then
`(∑_{j < k n} ξ n j) / √(∑_{j < k n} ξ n j ^ 2)` converges in distribution to `N(0, 1)`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_sum_sq_of_nested
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ} {v : Ω₀ → ℝ} {Z : Ω' → ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hℱ_nest : ∀ n j, ℱ n j ≤ ℱ (n + 1) j)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|})
        atTop (𝓝 0))
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
        √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      atTop Z (fun _ ↦ P₀) P' := by
  let Q : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let S : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  have hQ_sm_G (n : ℕ) : StronglyMeasurable[⨆ r ≤ n, ℱ r (k r)] (Q n) :=
    Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
      ((hξ.stronglyMeasurable n (Finset.mem_range.mp hj)).mono
        (((ℱ n).mono (Finset.mem_range.mp hj)).trans
          (le_iSup₂ (f := fun r (_ : r ≤ n) ↦ ℱ r (k r)) n le_rfl))).pow 2
  have hv_sm : AEStronglyMeasurable v P₀ :=
    aestronglyMeasurable_of_tendsto_row_seq hQ_sm_G hQV_prob
  let vtilde : Ω₀ → ℝ := hv_sm.mk v
  have hvtilde_sm : StronglyMeasurable vtilde := hv_sm.stronglyMeasurable_mk
  have hvtilde_ae : v =ᵐ[P₀] vtilde := hv_sm.ae_eq_mk
  have hvtilde_pos : ∀ᵐ ω ∂P₀, 0 < vtilde ω := by
    filter_upwards [hv_pos, hvtilde_ae] with ω h1 h2; rwa [← h2]
  have hS_sm (n : ℕ) : StronglyMeasurable (S n) := hξ.stronglyMeasurable_rowSum n
  have hQ_sm (n : ℕ) : StronglyMeasurable (Q n) := hξ.stronglyMeasurable_rowOptQuadVar n
  let Y : ℕ → Ω₀ → ℝ := fun n ω ↦ S n ω / √(v ω)
  have hY_aem (n : ℕ) : AEMeasurable (Y n) P₀ :=
    (hS_sm n).measurable.aemeasurable.div
      (Real.continuous_sqrt.measurable.comp_aemeasurable hv_sm.aemeasurable)
  have hY_dist : TendstoInDistribution Y atTop Z (fun _ ↦ P₀) P' := by
    refine TendstoInDistribution.of_tendsto_charFun hY_aem hZ.aemeasurable fun t ↦ ?_
    rw [hZ.map_eq, charFun_gaussianReal, show Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I -
        ((1 : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) = Complex.exp (-(t : ℂ) ^ 2 / 2) by simp [neg_div]]
    refine (hξ.tendsto_integral_exp_div_sqrt_of_optQuadVar_nested
      hℱ_nest hmax_prob hQV_prob hv_pos hmax_bdd t).congr fun n ↦ ?_
    rw [charFun_apply_real, integral_map (hY_aem n) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ congrArg Complex.exp ?_)
    dsimp only [Y, S]; rw [Complex.ofReal_div]; ring
  let s : ℕ → Ω₀ → ℝ := fun n ω ↦ if 0 < v ω then √(Q n ω / v ω) else 1
  have hs_aem (n : ℕ) : AEMeasurable (s n) P₀ := by
    let s' : Ω₀ → ℝ := fun ω ↦ if 0 < vtilde ω then √(Q n ω / vtilde ω) else 1
    have hs'_meas : Measurable s' :=
      Measurable.ite (hvtilde_sm.measurable measurableSet_Ioi)
        (Real.continuous_sqrt.measurable.comp ((hQ_sm n).measurable.div hvtilde_sm.measurable))
        measurable_const
    exact ⟨s', hs'_meas, hvtilde_ae.mono fun ω hω ↦ by dsimp only [s, s']; rw [hω]⟩
  have hnull_eq : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
  have hlt := tendsto_measureReal_lt_inv_add_one hvtilde_sm hvtilde_pos
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hlt).2 (η / 4) (by positivity))
    let c : ℝ := ((m : ℝ) + 1)⁻¹
    have hc_pos : 0 < c := by positivity
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))) ε hε
    filter_upwards [(tendsto_order.mp (hQV_prob (c * δ) (by positivity))).2 (η / 4)
      (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ |s n ω - 1|} ⊆
        {ω | vtilde ω < c} ∪ {ω | c * δ ≤ |Q n ω - v ω|} ∪ {ω | v ω ≠ vtilde ω} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_ne_iff] at hnot
      rcases hnot with ⟨⟨hvc, hQ⟩, heq⟩
      have hv_pos_ω : 0 < v ω := hc_pos.trans_le (heq.symm ▸ hvc)
      have hdiv_dist : dist (Q n ω / v ω) 1 < δ := by
        rw [Real.dist_eq, show Q n ω / v ω - 1 = (Q n ω - v ω) / v ω by
          field_simp [hv_pos_ω.ne'], abs_div, abs_of_pos hv_pos_ω]
        rw [div_lt_iff₀ hv_pos_ω, mul_comm δ (v ω)]
        exact hQ.trans_le (mul_le_mul_of_nonneg_right (heq.symm ▸ hvc) hδ_pos.le)
      have hsqrt_lt : |√(Q n ω / v ω) - 1| < ε := by
        simpa only [Real.dist_eq, Real.sqrt_one] using hδ_cont hdiv_dist
      change ε ≤ |s n ω - 1| at hω; simp only [s, hv_pos_ω, ↓reduceIte] at hω; linarith
    linarith [hm m le_rfl, hnull_eq, measureReal_mono hsub (μ := P₀),
      measureReal_union_le ({ω | vtilde ω < c} ∪ {ω | c * δ ≤ |Q n ω - v ω|})
        {ω | v ω ≠ vtilde ω} (μ := P₀),
      measureReal_union_le {ω | vtilde ω < c} {ω | c * δ ≤ |Q n ω - v ω|} (μ := P₀)]
  have hdiv : TendstoInDistribution (fun n ω ↦ Y n ω / s n ω) atTop Z (fun _ ↦ P₀) P' := by
    simpa only [div_one] using hY_dist.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
      hs_aem hs_prob
  have hQ_zero_prob : Tendsto (fun n ↦ P₀.real {ω | Q n ω ≤ 0}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hlt).2 (η / 4) (by positivity))
    let c : ℝ := ((m : ℝ) + 1)⁻¹
    filter_upwards [(tendsto_order.mp (hQV_prob c (by positivity))).2 (η / 4)
      (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | Q n ω ≤ 0} ⊆
        {ω | vtilde ω < c} ∪ {ω | c ≤ |Q n ω - v ω|} ∪ {ω | v ω ≠ vtilde ω} := by
      intro ω hω; change Q n ω ≤ 0 at hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_ne_iff] at hnot
      rcases hnot with ⟨⟨hvc, hQ⟩, heq⟩
      exact not_lt_of_ge ((by linarith [heq.symm ▸ hvc] : c ≤ v ω - Q n ω).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)) hQ
    linarith [hm m le_rfl, hnull_eq, measureReal_mono hsub (μ := P₀),
      measureReal_union_le ({ω | vtilde ω < c} ∪ {ω | c ≤ |Q n ω - v ω|})
        {ω | v ω ≠ vtilde ω} (μ := P₀),
      measureReal_union_le {ω | vtilde ω < c} {ω | c ≤ |Q n ω - v ω|} (μ := P₀)]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun n ↦ (hS_sm n).measurable.aemeasurable.div
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hQ_sm n).measurable.aemeasurable))
    fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hQ_zero_prob
  have hnull : P₀.real {ω | ¬ 0 < v ω} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hv_pos
  have hsub : {ω | ε ≤ dist (S n ω / √(Q n ω)) (Y n ω / s n ω)} ⊆
      {ω | ¬ 0 < v ω} ∪ {ω | Q n ω ≤ 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    rcases hnot with ⟨hvω, hQω⟩
    have hs_eq : s n ω = √(Q n ω) / √(v ω) := by
      simp only [s, hvω, ↓reduceIte, Real.sqrt_div hQω.le]
    have hsqrt_v : √(v ω) ≠ 0 := (Real.sqrt_pos.mpr hvω).ne'
    have heq : S n ω / √(Q n ω) = Y n ω / s n ω := by
      dsimp only [Y]; rw [hs_eq]; field_simp [hsqrt_v]
    change ε ≤ dist (S n ω / √(Q n ω)) (Y n ω / s n ω) at hω
    rw [heq, dist_self] at hω; linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hnull, zero_add]))

/-- **Lyapunov predictable-variation nested self-normalized CLT**:
if `(ξ, ℱ, k)` has nested filtrations `ℱ n j ≤ ℱ (n + 1) j`, positive eventual normalizers `a n`,
`V_n^2 / a_n →^P v` with `v > 0` a.e., `Q_n / V_n^2 →^P 1`, and the `(2 + δ)`-moment Lyapunov
condition `(a n)⁻¹ ^ (1 + δ / 2) * ∑_{j < k n} E[|ξ n j|^(2 + δ)] → 0`, then
`(∑_{j < k n} ξ n j) / √(∑_{j < k n} ξ n j ^ 2)` converges in distribution to `N(0, 1)`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_nested_lyapunov
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ}
    {a : ℕ → ℝ} {v : Ω₀ → ℝ} {Z : Ω' → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hℱ_nest : ∀ n j, ℱ n j ≤ ℱ (n + 1) j)
    (hξ_int : ∀ n, ∀ j < k n, Integrable (fun ω ↦ |ξ n j ω| ^ (2 + δ)) P₀)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤
        |rowPredictableQuadVar ξ ℱ k (fun _ ↦ P₀) n ω / a n - v ω|}) atTop (𝓝 0))
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hQV_ratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) /
          rowPredictableQuadVar ξ ℱ k (fun _ ↦ P₀) n ω - 1|}) atTop (𝓝 0))
    (hlyap : Tendsto (fun n ↦ (a n)⁻¹ ^ (1 + δ / 2) *
      ∑ j ∈ Finset.range (k n), ∫ ω, |ξ n j ω| ^ (2 + δ) ∂P₀) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
        √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      atTop Z (fun _ ↦ P₀) P' := by
  let Q : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let S : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let V : ℕ → Ω₀ → ℝ := fun n ω ↦ rowPredictableQuadVar ξ ℱ k (fun _ ↦ P₀) n ω
  have hV_sm_G (n : ℕ) : StronglyMeasurable[⨆ r ≤ n, ℱ r (k r)] (fun ω ↦ V n ω / a n) := by
    simp only [V, rowPredictableQuadVar_def, div_eq_mul_inv]
    exact (Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
      stronglyMeasurable_condExp.mono
        (((ℱ n).mono (Finset.mem_range.mp hj).le).trans
          (le_iSup₂ (f := fun r (_ : r ≤ n) ↦ ℱ r (k r)) n le_rfl))).mul_const (a n)⁻¹
  have hv_sm : AEStronglyMeasurable v P₀ :=
    aestronglyMeasurable_of_tendsto_row_seq hV_sm_G hV_prob
  let vtilde : Ω₀ → ℝ := hv_sm.mk v
  have hvtilde_sm : StronglyMeasurable vtilde := hv_sm.stronglyMeasurable_mk
  have hvtilde_ae : v =ᵐ[P₀] vtilde := hv_sm.ae_eq_mk
  let ξtilde : ℕ → ℕ → Ω₀ → ℝ := fun n j ω ↦ (√(a n))⁻¹ * ξ n j ω
  have hξtilde : IsMartingaleDiffArray ξtilde ℱ k (fun _ ↦ P₀) := by
    refine isMartingaleDiffArray_iff.mpr fun n j hj ↦ ?_
    refine ⟨(hξ.stronglyMeasurable n hj).const_mul _, (hξ.memLp n hj).const_mul _,
      (hξ.integrable n hj).const_mul _, ?_⟩
    filter_upwards [condExp_smul (μ := P₀) (√(a n))⁻¹ (ξ n j) (ℱ n j),
      hξ.condExp_ae_eq_zero n hj] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    change P₀[(√(a n))⁻¹ • ξ n j | ℱ n j] ω = 0
    rw [h1, h2, mul_zero]
  have hlyap_eq : ∀ᶠ n in atTop,
      ∑ j ∈ Finset.range (k n), ∫ ω, |ξtilde n j ω| ^ (2 + δ) ∂P₀ =
        (a n)⁻¹ ^ (1 + δ / 2) * ∑ j ∈ Finset.range (k n), ∫ ω, |ξ n j ω| ^ (2 + δ) ∂P₀ := by
    filter_upwards [ha_pos] with n han
    have hcoeff : ((√(a n))⁻¹) ^ (2 + δ) = (a n)⁻¹ ^ (1 + δ / 2) := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul han.le, show (1 / 2 : ℝ) * (2 + δ) = 1 + δ / 2 by ring,
        ← Real.inv_rpow han.le]
    have hpt (j : ℕ) (ω : Ω₀) :
        |ξtilde n j ω| ^ (2 + δ) = ((√(a n))⁻¹) ^ (2 + δ) * |ξ n j ω| ^ (2 + δ) := by
      dsimp only [ξtilde]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _)]
    simp_rw [hpt, integral_const_mul, hcoeff, ← Finset.mul_sum]
  have hlyap_tilde : Tendsto
      (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, |ξtilde n j ω| ^ (2 + δ) ∂P₀) atTop (𝓝 0) :=
    hlyap.congr' (hlyap_eq.mono fun _ h ↦ h.symm)
  have hξtilde_int (n j : ℕ) (hj : j < k n) :
      Integrable (fun ω ↦ |ξtilde n j ω| ^ (2 + δ)) P₀ := by
    have hpt : (fun ω ↦ |ξtilde n j ω| ^ (2 + δ)) =
        fun ω ↦ ((√(a n))⁻¹) ^ (2 + δ) * |ξ n j ω| ^ (2 + δ) := by
      ext ω; dsimp only [ξtilde]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _)]
    rw [hpt]; exact (hξ_int n j hj).const_mul _
  have hmax_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξtilde n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    have hεp : 0 < ε ^ (2 + δ) := Real.rpow_pos_of_pos hε (2 + δ)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((hlyap_tilde.div_const (ε ^ (2 + δ))).trans (by simp))
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ)) P₀ :=
      integrable_finsetSum _ fun j hj ↦ hξtilde_int n j (Finset.mem_range.mp hj)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_int (ε ^ (2 + δ))
    have hle : P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξtilde n j ω|)} ≤
        P₀.real {ω | ε ^ (2 + δ) ≤ ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ)} :=
      measureReal_mono fun ω hω ↦
        (Real.rpow_le_rpow hε.le hω (by linarith)).trans
          (rpow_fold_max_zero_abs_le_sum (Finset.range (k n)) (fun j ↦ ξtilde n j ω) (by linarith))
    have hint_eq : ∫ ω, ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ) ∂P₀ =
        ∑ j ∈ Finset.range (k n), ∫ ω, |ξtilde n j ω| ^ (2 + δ) ∂P₀ :=
      integral_finsetSum _ fun j hj ↦ hξtilde_int n j (Finset.mem_range.mp hj)
    rw [le_div_iff₀ hεp]
    calc P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξtilde n j ω|)} *
          ε ^ (2 + δ)
        ≤ ε ^ (2 + δ) *
            P₀.real {ω | ε ^ (2 + δ) ≤ ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ)} := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle hεp.le
      _ ≤ ∫ ω, ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ) ∂P₀ := hmarkov
      _ = ∑ j ∈ Finset.range (k n), ∫ ω, |ξtilde n j ω| ^ (2 + δ) ∂P₀ := hint_eq
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξtilde n j ω ^ 2) ∂P₀ ≤ B := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlyap_tilde).2 1 zero_lt_one)
    let M0 : ℝ := 2 + ∑ r ∈ Finset.range N,
      |∫ ω, (Finset.range (k r)).fold max (0 : ℝ) (fun j ↦ ξtilde r j ω ^ 2) ∂P₀|
    refine ⟨M0, fun n ↦ ?_⟩
    by_cases hn : n < N
    · have hle : ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξtilde n j ω ^ 2) ∂P₀ ≤
          ∑ r ∈ Finset.range N,
            |∫ ω, (Finset.range (k r)).fold max (0 : ℝ) (fun j ↦ ξtilde r j ω ^ 2) ∂P₀| :=
        (le_abs_self _).trans <|
          Finset.single_le_sum (f := fun r ↦
            |∫ ω, (Finset.range (k r)).fold max (0 : ℝ) (fun j ↦ ξtilde r j ω ^ 2) ∂P₀|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have hnN : N ≤ n := le_of_not_gt hn
      have hmax_sm : StronglyMeasurable
          (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξtilde n j ω ^ 2)) :=
        stronglyMeasurable_fold_max_zero _ fun _ hj ↦
          (hξtilde.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
      have hmax_int : Integrable
          (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξtilde n j ω ^ 2)) P₀ := by
        refine (integrable_finsetSum _ fun _ hj ↦
          hξtilde.integrable_sq n (Finset.mem_range.mp hj)).mono' hmax_sm.aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]
        exact fold_max_zero_le _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          fun j hj ↦ Finset.single_le_sum (f := fun i ↦ ξtilde n i ω ^ 2)
            (fun _ _ ↦ sq_nonneg _) hj
      have hsum_int : Integrable
          (fun ω ↦ 1 + ∑ j ∈ Finset.range (k n), |ξtilde n j ω| ^ (2 + δ)) P₀ :=
        (integrable_const (1 : ℝ)).add <|
          integrable_finsetSum _ fun j hj ↦ hξtilde_int n j (Finset.mem_range.mp hj)
      have hint_mono := integral_mono hmax_int hsum_int fun ω ↦
        fold_max_zero_sq_le_one_add_sum_rpow (Finset.range (k n)) (fun j ↦ ξtilde n j ω)
          (by linarith)
      rw [integral_add (integrable_const (1 : ℝ))
          (integrable_finsetSum _ fun j hj ↦ hξtilde_int n j (Finset.mem_range.mp hj)),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun j hj ↦ hξtilde_int n j (Finset.mem_range.mp hj)] at hint_mono
      have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range N,
          |∫ ω, (Finset.range (k r)).fold max (0 : ℝ) (fun j ↦ ξtilde r j ω ^ 2) ∂P₀| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hN n hnN]
  have hQV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P₀.real {ω | ε ≤
      |(∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2) - v ω|}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    have hhi := tendsto_measureReal_gt_add_one (P₀ := P₀) hvtilde_sm
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hhi).2 (η / 4) (by positivity))
    let M : ℝ := (m : ℝ) + 1
    have hnull_eq : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
    have hnull_pos : P₀.real {ω | ¬ 0 < v ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hv_pos
    filter_upwards [ha_pos,
      (tendsto_order.mp (hV_prob (min 1 (ε / 2)) (by positivity))).2 (η / 4) (by positivity),
      (tendsto_order.mp (hQV_ratio (min (1 / 2) (ε / (2 * (M + 1)))) (by positivity))).2 (η / 4)
        (by positivity)] with n han hnV hnQ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hQtilde (ω : Ω₀) : ∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2 = Q n ω / a n := by
      dsimp only [ξtilde, Q]
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt han.le, ← Finset.mul_sum, inv_mul_eq_div]
    simp_rw [hQtilde]
    have hsub : {ω | ε ≤ |Q n ω / a n - v ω|} ⊆
        {ω | M < vtilde ω} ∪ {ω | min 1 (ε / 2) ≤ |V n ω / a n - v ω|} ∪
          {ω | min (1 / 2) (ε / (2 * (M + 1))) ≤ |Q n ω / V n ω - 1|} ∪
          ({ω | v ω ≠ vtilde ω} ∪ {ω | ¬ 0 < v ω}) := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_not] at hnot
      rcases hnot with ⟨⟨⟨hvM, hV⟩, hQ⟩, ⟨heq, hvpos⟩⟩
      have hV_abs : |V n ω / a n| ≤ M + 1 := by
        have h2 : |v ω| ≤ M := by rw [abs_of_pos hvpos, heq]; exact hvM
        linarith [abs_sub_abs_le_abs_sub (V n ω / a n) (v ω), hV.trans_le (min_le_left 1 (ε / 2))]
      have hV_ne : V n ω ≠ 0 := fun hV0 ↦ by
        have hcontra : (1 / 2 : ℝ) ≤ |Q n ω / V n ω - 1| := by simp [hV0]; norm_num
        linarith [hQ.trans_le (min_le_left (1 / 2) (ε / (2 * (M + 1))))]
      have hdecomp : Q n ω / a n - v ω =
          (Q n ω / V n ω - 1) * (V n ω / a n) + (V n ω / a n - v ω) := by
        field_simp [hV_ne, han.ne']; ring
      have hbound : |Q n ω / a n - v ω| < ε := by
        rw [hdecomp]
        have h1 : |(Q n ω / V n ω - 1) * (V n ω / a n)| < ε / 2 := by
          rw [abs_mul]
          calc |Q n ω / V n ω - 1| * |V n ω / a n|
              ≤ |Q n ω / V n ω - 1| * (M + 1) :=
                mul_le_mul_of_nonneg_left hV_abs (abs_nonneg _)
            _ < (ε / (2 * (M + 1))) * (M + 1) :=
                mul_lt_mul_of_pos_right (hQ.trans_le (min_le_right _ _)) (by positivity)
            _ = ε / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
        exact (abs_add_le _ _).trans_lt (by linarith [hV.trans_le (min_le_right _ _)])
      exact not_lt_of_ge hω hbound
    have h1 := (measureReal_mono hsub (μ := P₀)).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le
      ({ω | M < vtilde ω} ∪ {ω | min 1 (ε / 2) ≤ |V n ω / a n - v ω|})
      {ω | min (1 / 2) (ε / (2 * (M + 1))) ≤ |Q n ω / V n ω - 1|} (μ := P₀)
    have h3 := measureReal_union_le {ω | M < vtilde ω}
      {ω | min 1 (ε / 2) ≤ |V n ω / a n - v ω|} (μ := P₀)
    have h4 : P₀.real ({ω | v ω ≠ vtilde ω} ∪ {ω | ¬ 0 < v ω}) = 0 :=
      le_antisymm ((measureReal_union_le _ _ (μ := P₀)).trans_eq
        (by rw [hnull_eq, hnull_pos, add_zero])) measureReal_nonneg
    linarith [hm m le_rfl]
  have hclt := hξtilde.tendstoInDistribution_div_sqrt_sum_sq_of_nested
    hℱ_nest hmax_prob hQV_prob hv_pos hmax_bdd hZ
  have hS_sm (n : ℕ) : StronglyMeasurable (S n) := hξ.stronglyMeasurable_rowSum n
  have hQ_sm (n : ℕ) : StronglyMeasurable (Q n) := hξ.stronglyMeasurable_rowOptQuadVar n
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt
    (fun n ↦ (hS_sm n).measurable.aemeasurable.div
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hQ_sm n).measurable.aemeasurable))
    fun ε hε ↦ tendsto_const_nhds.congr' (ha_pos.mono fun n han ↦ ?_)
  have heq : (fun ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
      √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2)) =
      fun ω ↦ (∑ j ∈ Finset.range (k n), ξtilde n j ω) /
        √(∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2) := by
    ext ω
    have hS : ∑ j ∈ Finset.range (k n), ξtilde n j ω = (√(a n))⁻¹ * S n ω := by
      dsimp only [ξtilde, S]; rw [← Finset.mul_sum]
    have hQ : ∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2 = (a n)⁻¹ * Q n ω := by
      dsimp only [ξtilde, Q]; simp_rw [mul_pow, inv_pow, Real.sq_sqrt han.le, ← Finset.mul_sum]
    dsimp only [S, Q] at hS hQ
    rw [hS, hQ, Real.sqrt_mul (inv_nonneg.mpr han.le), Real.sqrt_inv]
    field_simp [(inv_pos.mpr (Real.sqrt_pos.mpr han)).ne']
  have hzero : {ω | ε ≤ dist ((∑ j ∈ Finset.range (k n), ξ n j ω) /
      √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      ((∑ j ∈ Finset.range (k n), ξtilde n j ω) /
      √(∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2))} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω h ↦ by
      change ε ≤ dist _ _ at h
      have hpt := congr_fun heq ω; rw [hpt, dist_self] at h; exact not_le_of_gt hε h
  dsimp only; rw [hzero, measureReal_empty]

end NestedCLT

/-! ### Conditional-Stabilization Varying-Space Self-Normalized CLT -/

section CondStabCLT

/-- **Conditional-stabilization varying-space self-normalized CLT**:
on varying probability spaces `(Ω n, P n)`, if `(ξ, ℱ, k)` is a square-integrable martingale
difference array and `σ n : Ω n → ℝ` is `ℱ n 0`-measurable and a.e. positive with
`ξ n j / σ n ∈ L²(P n)`, `max_{j < k n} |ξ n j / σ n| →^P 0`, `(∑ ξ^2) / σ^2 →^P 1`, and
`sup_n E[max_{j < k n} (ξ n j / σ n)^2] < ∞`, then `(∑ ξ) / √(∑ ξ^2) ⇒ N(0, 1)`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_condStab
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hσ_sm : ∀ n, StronglyMeasurable[ℱ n 0] (σ n))
    (hσ_pos : ∀ n, ∀ᵐ ω ∂P n, 0 < σ n ω)
    (hξ_div_mem : ∀ n, ∀ j < k n, MemLp (fun ω ↦ ξ n j ω / σ n ω) 2 (P n))
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω / σ n ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) / σ n ω ^ 2 - 1|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ (ξ n j ω / σ n ω) ^ 2) ∂P n ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
        √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      atTop Z P P' := by
  let ξtilde : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ ξ n j ω / σ n ω
  have hξtilde : IsMartingaleDiffArray ξtilde ℱ k P := by
    refine isMartingaleDiffArray_iff.mpr fun n j hj ↦ ?_
    have hσ_j1 : StronglyMeasurable[ℱ n (j + 1)] (σ n) :=
      (hσ_sm n).mono ((ℱ n).mono (Nat.zero_le (j + 1)))
    have hσ_j : StronglyMeasurable[ℱ n j] (fun ω ↦ (σ n ω)⁻¹) :=
      (((hσ_sm n).mono ((ℱ n).mono (Nat.zero_le j))).measurable.inv).stronglyMeasurable
    have hmem := hξ_div_mem n j hj
    have hint := hmem.integrable one_le_two
    have hcond : (P n)[ξtilde n j | ℱ n j] =ᵐ[P n] 0 := by
      have heq : ξtilde n j = (fun ω ↦ (σ n ω)⁻¹) * ξ n j := by
        ext ω; dsimp only [ξtilde, Pi.mul_apply]; ring
      rw [heq]
      exact (condExp_mul_of_stronglyMeasurable_left hσ_j (by simpa [← heq] using hint)
        (hξ.integrable n hj)).trans ((hξ.condExp_ae_eq_zero n hj).mono fun _ hω ↦ by simp [hω])
    exact ⟨(hξ.stronglyMeasurable n hj).div hσ_j1, hmem, hint, hcond⟩
  have hQV_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |(∑ j ∈ Finset.range (k n), ξtilde n j ω ^ 2) - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hQV_prob ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, ξtilde, div_pow, ← Finset.sum_div]
  have hS_dist : TendstoInDistribution
      (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) / σ n ω) atTop Z P P' := by
    have h0 := hξtilde.tendstoInDistribution_sum_of_optQuadVar (v := 1)
      hmax_prob (by simpa using hQV_tilde) hmax_bdd hZ
    simpa only [ξtilde, ← Finset.sum_div] using h0
  let Q : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let s : (n : ℕ) → Ω n → ℝ := fun n ω ↦ √(Q n ω / σ n ω ^ 2)
  have hS_sm (n : ℕ) : StronglyMeasurable (S n) := hξ.stronglyMeasurable_rowSum n
  have hQ_sm (n : ℕ) : StronglyMeasurable (Q n) := hξ.stronglyMeasurable_rowOptQuadVar n
  have hs_aem (n : ℕ) : AEMeasurable (s n) (P n) :=
    (Real.continuous_sqrt.measurable.comp
      ((hQ_sm n).measurable.div
        (((hσ_sm n).mono ((ℱ n).le 0)).measurable.pow_const 2))).aemeasurable
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hQV_prob δ hδ_pos)
    by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hsqrt : |s n ω - 1| < ε := by
      simpa only [s, Real.dist_eq, Real.sqrt_one] using hδ (by simpa only [Real.dist_eq] using hlt)
    exact not_le_of_gt hsqrt hω
  have hdiv : TendstoInDistribution (fun n ω ↦ (S n ω / σ n ω) / s n ω) atTop Z P P' := by
    simpa only [div_one] using hS_dist.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
      hs_aem hs_prob
  have hQ_zero_prob : Tendsto (fun n ↦ (P n).real {ω | Q n ω ≤ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hQV_prob (1 / 2) (by norm_num))
    have hnull : (P n).real {ω | ¬ 0 < σ n ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp (hσ_pos n)
    have hsub : {ω | Q n ω ≤ 0} ⊆
        {ω | ¬ 0 < σ n ω} ∪ {ω | (1 / 2 : ℝ) ≤ |Q n ω / σ n ω ^ 2 - 1|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
      have hQ0 : Q n ω = 0 :=
        le_antisymm hω (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hcontra : (1 / 2 : ℝ) ≤ |Q n ω / σ n ω ^ 2 - 1| := by simp [hQ0]; norm_num
      linarith [hnot.2]
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, zero_add]))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun n ↦ (hS_sm n).measurable.aemeasurable.div
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hQ_sm n).measurable.aemeasurable))
    fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hQ_zero_prob
  have hnull : (P n).real {ω | ¬ 0 < σ n ω} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (hσ_pos n)
  have hsub : {ω | ε ≤ dist (S n ω / √(Q n ω)) ((S n ω / σ n ω) / s n ω)} ⊆
      {ω | ¬ 0 < σ n ω} ∪ {ω | Q n ω ≤ 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    rcases hnot with ⟨hσω, hQω⟩
    have hs_eq : s n ω = √(Q n ω) / σ n ω := by
      dsimp only [s]
      rw [Real.sqrt_div hQω.le, Real.sqrt_sq hσω.le]
    have heq : S n ω / √(Q n ω) = (S n ω / σ n ω) / s n ω := by
      rw [hs_eq]; field_simp [hσω.ne']
    change ε ≤ dist (S n ω / √(Q n ω)) ((S n ω / σ n ω) / s n ω) at hω
    rw [heq, dist_self] at hω
    linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hnull, zero_add]))

end CondStabCLT

/-! ### Non-Vacuity Random-Variance Witness and Non-Nested Counterexample -/

section Witnesses

/-- **Random-variance non-vacuity witness** on `(ℕ → ℝ)`: a two-regime Rademacher martingale
difference array satisfying all hypotheses of
`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_sum_sq_of_nested` with a
genuinely random limiting quadratic variation `v ∈ {1, 4}` (`P₀{v = 1} = P₀{v = 4} = 1 / 2`) whose
self-normalized sums converge in distribution to `gaussianReal 0 1`. -/
theorem exists_selfNormalized_randomVar_witness :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P₀ : ProbabilityMeasure (ℕ → ℝ)) (ℱ : ℕ → Filtration ℕ inferInstance)
        (k : ℕ → ℕ) (ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ) (v : (ℕ → ℝ) → ℝ),
        IsMartingaleDiffArray ξ ℱ k (fun _ ↦ (P₀ : Measure (ℕ → ℝ))) ∧
        (∀ n j, ℱ n j ≤ ℱ (n + 1) j) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P₀ : Measure (ℕ → ℝ)).real {ω | ε ≤
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P₀ : Measure (ℕ → ℝ)).real {ω | ε ≤
          |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|}) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂(P₀ : Measure (ℕ → ℝ)), 0 < v ω) ∧
        (∃ B : ℝ, ∀ n, ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)
          ∂(P₀ : Measure (ℕ → ℝ)) ≤ B) ∧
        (P₀ : Measure (ℕ → ℝ)).real {ω | v ω = 1} = 1 / 2 ∧
        (P₀ : Measure (ℕ → ℝ)).real {ω | v ω = 4} = 1 / 2 ∧
        TendstoInDistribution
          (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
            √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
          atTop (id : ℝ → ℝ) (fun _ ↦ (P₀ : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P₀ ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ℱ0 : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  let ℱ : ℕ → Filtration ℕ inferInstance := fun _ ↦ ℱ0
  let v : (ℕ → ℝ) → ℝ := fun ω ↦ if ω 0 = 1 then 1 else 4
  let k : ℕ → ℕ := fun n ↦ n + 2
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦
    if j = 0 then 0 else (√(v ω) / √((n : ℝ) + 1)) * X j ω
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂P₀, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_int (j : ℕ) : Integrable (X j) P₀ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P₀ = 0 := by
    have hm := integral_map (μ := P₀) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hv_sm1 : StronglyMeasurable[ℱ0 1] v := by
    have h0_sm : StronglyMeasurable[ℱ0 1] (X 0) :=
      ((comap_measurable (X 0)).mono (le_iSup₂ (f := fun i (_ : i ≤ 0) ↦
        MeasurableSpace.comap (X i) inferInstance) 0 le_rfl) le_rfl).stronglyMeasurable
    have hset : MeasurableSet[ℱ0 1] {ω : ℕ → ℝ | ω 0 = 1} :=
      h0_sm.measurable (measurableSet_singleton 1)
    have hveq : v = fun ω ↦ ({ω' : ℕ → ℝ | ω' 0 = 1}.indicator (fun _ ↦ (1 : ℝ)) ω) +
        ({ω' : ℕ → ℝ | ω' 0 = 1}ᶜ.indicator (fun _ ↦ (4 : ℝ)) ω) := by
      ext ω; dsimp only [v]; by_cases hω : ω 0 = 1 <;> simp [hω]
    rw [hveq]
    exact ((@stronglyMeasurable_const _ _ (ℱ0 1) _ (1 : ℝ)).indicator hset).add
      ((@stronglyMeasurable_const _ _ (ℱ0 1) _ (4 : ℝ)).indicator hset.compl)
  have hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω := .of_forall fun ω ↦ by
    dsimp only [v]; split_ifs <;> norm_num
  have hmda : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀) := by
    refine isMartingaleDiffArray_iff.mpr fun n j _ ↦ ?_
    rcases j with _ | j
    · refine ⟨by simpa [ξ] using stronglyMeasurable_const, by simp [ξ], by simp [ξ], ?_⟩
      change P₀[(0 : (ℕ → ℝ) → ℝ) | ℱ0 0] =ᵐ[P₀] 0
      rw [condExp_zero]
    · have hX_sm1 : StronglyMeasurable[ℱ0 (j + 2)] (X (j + 1)) :=
        ((comap_measurable (X (j + 1))).mono (le_iSup₂ (f := fun i (_ : i ≤ j + 1) ↦
          MeasurableSpace.comap (X i) inferInstance) (j + 1) le_rfl) le_rfl).stronglyMeasurable
      have hv_sm_j1 : StronglyMeasurable[ℱ0 (j + 1)] (fun ω ↦ √(v ω) / √((n : ℝ) + 1)) := by
        simpa only [div_eq_mul_inv] using
          ((Real.continuous_sqrt.comp_stronglyMeasurable hv_sm1).mul_const
            (√((n : ℝ) + 1))⁻¹).mono (ℱ0.mono (Nat.succ_le_succ (Nat.zero_le j)))
      have hv_sm_j2 : StronglyMeasurable[ℱ0 (j + 2)] (fun ω ↦ √(v ω) / √((n : ℝ) + 1)) :=
        hv_sm_j1.mono (ℱ0.mono (Nat.le_succ _))
      have hX_mem : MemLp (X (j + 1)) 2 P₀ :=
        (memLp_two_iff_integrable_sq (hX_sm (j + 1)).aestronglyMeasurable).mpr
          ((integrable_const (1 : ℝ)).congr ((hX_sq_ae (j + 1)).mono fun _ h ↦ h.symm))
      have hv_bdd : ∀ ω, ‖√(v ω) / √((n : ℝ) + 1)‖ ≤ 2 := fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : √(v ω) ≤ 2 := by
          dsimp only [v]; split_ifs
          · norm_num
          · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h2 : 1 ≤ √((n : ℝ) + 1) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by simp)
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2).trans (by linarith)
      have hξ_eq : ξ n (j + 1) = fun ω ↦ (√(v ω) / √((n : ℝ) + 1)) * X (j + 1) ω := by
        ext ω; simp [ξ]
      have hmem : MemLp (ξ n (j + 1)) 2 P₀ := by
        rw [hξ_eq]
        exact hX_mem.of_le_mul
          (((hv_sm_j1.mono (ℱ0.le _)).mul (hX_sm (j + 1))).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hv_bdd ω) (norm_nonneg _))
      have hcondX : P₀[X (j + 1) | ℱ0 (j + 1)] =ᵐ[P₀] 0 := by
        change P₀[X (j + 1) | ℱnat j] =ᵐ[P₀] 0
        refine (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans ?_
        simp only [hX_mean (j + 1)]; rfl
      have hcond : P₀[ξ n (j + 1) | ℱ0 (j + 1)] =ᵐ[P₀] 0 := by
        rw [hξ_eq]
        exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ0.le _)
          hv_sm_j1 (hX_int (j + 1)) 2 (.of_forall hv_bdd)).trans
          (hcondX.mono fun _ hω ↦ by simp [hω])
      exact ⟨by rw [hξ_eq]; exact hv_sm_j2.mul hX_sm1, hmem, hmem.integrable one_le_two, hcond⟩
  have hnest : ∀ n j, ℱ n j ≤ ℱ (n + 1) j := fun _ _ ↦ le_rfl
  have hmax_prob : ∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    have hsqrt : Tendsto (fun n : ℕ ↦ 2 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul 2
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P₀, |ξ n j.val ω| < ε := fun j ↦ by
      rcases j.val with _ | m
      · exact .of_forall fun _ ↦ by simpa [ξ] using hε
      · filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (hmp (m + 1)).map_eq] with ω hω
        have hv2 : √(v ω) ≤ 2 := by
          dsimp only [v]; split_ifs
          · norm_num
          · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have hXabs : |X (m + 1) ω| = 1 := by rcases hω with h | h <;> simp [X, h]
        simp only [ξ, Nat.succ_ne_zero, ↓reduceIte, abs_mul, hXabs, mul_one]
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_div_of_nonneg_right hv2 (by positivity)).trans_lt hn
    have hzero : P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)} = P₀.real (∅ : Set (ℕ → ℝ)) := by
      refine measureReal_congr ((eventually_all.mpr hall).mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact fold_max_zero_lt _ hε fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    dsimp only; rw [hzero, measureReal_empty]
  have hQV_prob : ∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
      |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hall : ∀ j : Fin (n + 1), ∀ᵐ ω ∂P₀,
        ξ n (j.val + 1) ω ^ 2 = v ω / ((n : ℝ) + 1) := fun j ↦ by
      filter_upwards [hX_sq_ae (j.val + 1)] with ω hω
      have hv_nn : 0 ≤ v ω := by dsimp only [v]; split_ifs <;> norm_num
      simp only [ξ, Nat.succ_ne_zero, ↓reduceIte, mul_pow, div_pow, hω, mul_one]
      rw [Real.sq_sqrt hv_nn, Real.sq_sqrt (by positivity)]
    have hzero : P₀.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|} =
        P₀.real (∅ : Set (ℕ → ℝ)) := by
      refine measureReal_congr ((eventually_all.mpr hall).mono fun ω hω ↦ ?_)
      have hsum : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 = v ω := by
        dsimp only [k]; rw [Finset.sum_range_succ' (fun j ↦ ξ n j ω ^ 2) (n + 1)]
        rw [show ξ n 0 ω ^ 2 = 0 by simp [ξ], add_zero]
        calc ∑ j ∈ Finset.range (n + 1), ξ n (j + 1) ω ^ 2
            = ∑ _ ∈ Finset.range (n + 1), (v ω / ((n : ℝ) + 1)) :=
              Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
          _ = v ω := by simp; field_simp
      simp [hsum, not_le_of_gt hε]
    rw [hzero, measureReal_empty]
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B := by
    refine ⟨4, fun n ↦ ?_⟩
    have hae : ∀ᵐ ω ∂P₀, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ≤ 4 := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P₀, ξ n j.val ω ^ 2 ≤ 4 := fun j ↦ by
        rcases j.val with _ | m
        · exact .of_forall fun _ ↦ by simp [ξ]
        · filter_upwards [hX_sq_ae (m + 1)] with ω hω
          have hv4 : v ω ≤ 4 := by dsimp only [v]; split_ifs <;> norm_num
          have hv_nn : 0 ≤ v ω := by dsimp only [v]; split_ifs <;> norm_num
          simp only [ξ, Nat.succ_ne_zero, ↓reduceIte, mul_pow, div_pow, hω, mul_one]
          rw [Real.sq_sqrt hv_nn, Real.sq_sqrt (by positivity)]
          exact (div_le_self hv_nn (by simp)).trans hv4
      filter_upwards [eventually_all.mpr hall] with ω hω
      exact fold_max_zero_le _ (by norm_num) fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hmax_sm : StronglyMeasurable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) :=
      stronglyMeasurable_fold_max_zero _ fun _ hj ↦
        (hmda.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
    have hmax_int : Integrable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) P₀ :=
      (integrable_const (4 : ℝ)).mono' hmax_sm.aestronglyMeasurable
        (hae.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)])
    exact (integral_mono_ae hmax_int (integrable_const (4 : ℝ)) hae).trans_eq (by simp)
  have hv1 : P₀.real {ω | v ω = 1} = 1 / 2 := by
    have hset : {ω : ℕ → ℝ | v ω = 1} = X 0 ⁻¹' {(1 : ℝ)} := by
      ext ω; dsimp only [v, X]; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_singleton_iff]
      by_cases h : ω 0 = 1 <;> simp [h]
    rw [hset, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 1),
      (hmp 0).map_eq, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  have hv4 : P₀.real {ω | v ω = 4} = 1 / 2 := by
    have hset : {ω : ℕ → ℝ | v ω = 4} = {ω : ℕ → ℝ | v ω = 1}ᶜ := by
      ext ω; dsimp only [v]; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h : ω 0 = 1 <;> simp [h]
    have hm : MeasurableSet {ω : ℕ → ℝ | v ω = 1} :=
      (hv_sm1.mono (ℱ0.le 1)).measurable (measurableSet_singleton 1)
    have hadd := measureReal_add_measureReal_compl hm (μ := P₀)
    rw [probReal_univ, hv1] at hadd; rw [hset]; linarith
  have hclt := hmda.tendstoInDistribution_div_sqrt_sum_sq_of_nested
    hnest hmax_prob hQV_prob hv_pos hmax_bdd HasLaw.id
  exact ⟨inferInstance, inferInstance, ⟨P₀, inferInstance⟩, ℱ, k, ξ, v,
    hmda, hnest, hmax_prob, hQV_prob, hv_pos, hmax_bdd, hv1, hv4, hclt⟩

/-- **Non-nested filtration counterexample** using standard Brownian increments:
if the filtration nesting hypothesis `∀ n j, ℱ n j ≤ ℱ (n + 1) j` is omitted from
`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_sum_sq_of_nested`, there
exist a probability space `(Ω₀, P₀)`, non-nested filtrations `ℱ n`, row lengths `k n`, a martingale
difference array `ξ` satisfying `max |ξ| →^P 0`, `∑ ξ^2 →^P v > 0`, and
`sup_n E[max ξ^2] < ∞`, yet `(∑ ξ) / √(∑ ξ^2)` does NOT converge in distribution to `N(0, 1)`. -/
theorem exists_nonNested_selfNormalized_counterexample :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (P₀ : @Measure Ω₀ mΩ₀)
      (_ : @IsProbabilityMeasure Ω₀ mΩ₀ P₀)
      (ℱ : ℕ → Filtration ℕ mΩ₀) (k : ℕ → ℕ) (ξ : ℕ → ℕ → Ω₀ → ℝ) (v : Ω₀ → ℝ),
      @IsMartingaleDiffArray (fun _ ↦ Ω₀) (fun _ ↦ mΩ₀) ℝ inferInstance inferInstance
        ξ ℱ k (fun _ ↦ P₀) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
        (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|}) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P₀, 0 < v ω) ∧
      (∃ B : ℝ, ∀ n, ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B) ∧
      ¬ (∀ n j, ℱ n j ≤ ℱ (n + 1) j) ∧
      ¬ TendstoInDistribution
          (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
            √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
          atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let W : ℝ≥0 → Ω₀ → ℝ := gluedWienerProcess
  have hW_pre : IsPreBrownianReal W P₀ := isPreBrownianReal_gluedWienerProcess
  have hW_indep : HasIndepIncrements W P₀ := hasIndepIncrements_gluedWienerProcess
  have hW_meas (t : ℝ≥0) : Measurable (W t) := measurable_gluedWienerProcess t
  have hW_eval_Ioo_pos {u : ℝ≥0} (hu : u ≠ 0) {a b : ℝ} (hab : a < b) :
      0 < P₀ {ω | W u ω ∈ Set.Ioo a b} := by
    change 0 < P₀ (W u ⁻¹' Set.Ioo a b)
    rw [← Measure.map_apply (hW_meas u) measurableSet_Ioo, (hW_pre.hasLaw_eval u).map_eq]
    exact gaussianReal_Ioo_pos hu hab
  have hW_sub_pos {s u : ℝ≥0} (hsu : s < u) {A : Set ℝ} (hA : MeasurableSet A)
      (hpos : 0 < gaussianReal 0 (u - s) A) : 0 < P₀ {ω | W u ω - W s ω ∈ A} := by
    change 0 < P₀ ((W u - W s) ⁻¹' A)
    rw [← Measure.map_apply ((hW_meas u).sub (hW_meas s)) hA,
      (hasLaw_sub_gluedWienerProcess hsu.le).map_eq]
    exact hpos
  let t : ℕ → ℕ → ℝ≥0 := fun n j ↦ (j : ℝ≥0) / ((n : ℝ≥0) + 1)
  have ht_mono (n : ℕ) : Monotone (t n) := fun a b hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  have ht_one (n : ℕ) : t n (n + 1) = 1 := by
    dsimp only [t]; push_cast; exact div_self (by positivity)
  have ht_two (n : ℕ) : t n (2 * (n + 1)) = 2 := by
    dsimp only [t]; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_right₀ _ (by positivity)]
  let ℱ : ℕ → Filtration ℕ inferInstance := fun n ↦
    { seq := fun j ↦ ⨆ r ≤ j, MeasurableSpace.comap (W (t n r)) inferInstance
      mono' := fun _ _ hij ↦ iSup₂_mono' fun r hr ↦ ⟨r, hr.trans hij, le_rfl⟩
      le' := fun _ ↦ iSup₂_le fun r _ ↦ (hW_meas (t n r)).comap_le }
  let k : ℕ → ℕ := fun n ↦ 2 * (n + 1)
  let ξ : ℕ → ℕ → Ω₀ → ℝ := fun n j ω ↦
    if j < n + 1 then W (t n (j + 1)) ω - W (t n j) ω
    else (if W 1 ω ≤ 0 then √3 else 0) * (W (t n (j + 1)) ω - W (t n j) ω)
  let v : Ω₀ → ℝ := fun ω ↦ if 0 < W 1 ω then 1 else 4
  have hℱ_indep_incr (n j : ℕ) :
      Indep (MeasurableSpace.comap (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) inferInstance)
        (ℱ n j) P₀ := by
    let t₀ : ℝ≥0 := t n j; let s : ℝ≥0 := t n (j + 1) - t₀
    have hts : t₀ + s = t n (j + 1) := add_tsub_cancel_of_le (ht_mono n (Nat.le_succ j))
    have hind_eval : IndepFun (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω)
        (fun ω (u : Set.Iic t₀) ↦ W u ω) P₀ := by
      simpa only [Function.comp_def, id_eq, hts] using
        (hW_pre.indepFun_shift t₀).comp (measurable_pi_apply s) measurable_id
    have hle : ℱ n j ≤
        MeasurableSpace.comap (fun ω (u : Set.Iic t₀) ↦ W u ω) inferInstance := by
      refine iSup₂_le fun r hr ↦ ?_
      have hfact : W (t n r) = (fun x : Set.Iic t₀ → ℝ ↦ x ⟨t n r, ht_mono n hr⟩) ∘
          (fun ω (u : Set.Iic t₀) ↦ W u ω) := rfl
      rw [hfact, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    have hind_indep :
        Indep (MeasurableSpace.comap (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) inferInstance)
          (MeasurableSpace.comap (fun ω (u : Set.Iic t₀) ↦ W u ω) inferInstance) P₀ := by
      rw [Indep_iff]; rintro _ _ ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
      exact hind_eval.measure_inter_preimage_eq_mul s1 s2 hs1 hs2
    exact indep_of_indep_of_le_right hind_indep hle
  have hmda : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀) := by
    refine isMartingaleDiffArray_iff.mpr fun n j _ ↦ ?_
    have hΔ_meas : Measurable (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) :=
      (hW_meas _).sub (hW_meas _)
    have hΔ_sm1 : StronglyMeasurable[ℱ n (j + 1)]
        (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) := by
      have hm1 : Measurable[ℱ n (j + 1)] (W (t n (j + 1))) :=
        (comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ≤ j + 1) ↦
          MeasurableSpace.comap (W (t n r)) inferInstance) (j + 1) le_rfl) le_rfl
      have hm0 : Measurable[ℱ n (j + 1)] (W (t n j)) :=
        (comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ≤ j + 1) ↦
          MeasurableSpace.comap (W (t n r)) inferInstance) j (Nat.le_succ j)) le_rfl
      exact (hm1.sub hm0).stronglyMeasurable
    have hΔ_mem : MemLp (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) 2 P₀ := by
      refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        hΔ_meas.aemeasurable).mp ?_
      change MemLp id 2 (P₀.map (W (t n (j + 1)) - W (t n j)))
      rw [(hasLaw_sub_gluedWienerProcess (ht_mono n (Nat.le_succ j))).map_eq]
      exact memLp_id_gaussianReal 2
    have hΔ_int : Integrable (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) P₀ :=
      hΔ_mem.integrable one_le_two
    have hΔ_cond : P₀[fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω | ℱ n j] =ᵐ[P₀] 0 := by
      have h1 := condExp_indep_eq hΔ_meas.comap_le ((ℱ n).le j)
        ((comap_measurable _).stronglyMeasurable) (hℱ_indep_incr n j)
      have hint0 : ∫ ω, (W (t n (j + 1)) ω - W (t n j) ω) ∂P₀ = 0 := by
        have hsub : (fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω) =
            W (t n (j + 1)) - W (t n j) := rfl
        rw [hsub, (hasLaw_sub_gluedWienerProcess (ht_mono n (Nat.le_succ j))).integral_eq,
          integral_id_gaussianReal]
      exact h1.trans (.of_forall fun _ ↦ hint0)
    by_cases hlt : j < n + 1
    · have heq : ξ n j = fun ω ↦ W (t n (j + 1)) ω - W (t n j) ω := by
        ext ω; simp only [ξ, hlt, ↓reduceIte]
      rw [heq]; exact ⟨hΔ_sm1, hΔ_mem, hΔ_int, hΔ_cond⟩
    · have hle : n + 1 ≤ j := le_of_not_gt hlt
      have hW1_meas_j : Measurable[ℱ n j] (W 1) := by
        rw [← ht_one n]
        exact (comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ≤ j) ↦
          MeasurableSpace.comap (W (t n r)) inferInstance) (n + 1) hle) le_rfl
      have hmul_sm_j : StronglyMeasurable[ℱ n j] (fun ω ↦ if W 1 ω ≤ 0 then √3 else 0) := by
        have heq_ind : (fun ω ↦ if W 1 ω ≤ 0 then √3 else 0) =
            {ω : Ω₀ | W 1 ω ≤ 0}.indicator (fun _ ↦ √3) := by
          ext ω; rw [Set.indicator_apply]; simp
        rw [heq_ind]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator
          (hW1_meas_j measurableSet_Iic)
      have hmul_bdd : ∀ ω, ‖if W 1 ω ≤ 0 then √3 else 0‖ ≤ √3 := fun ω ↦ by
        split_ifs <;> simp [Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
      have heq : ξ n j = fun ω ↦
          (if W 1 ω ≤ 0 then √3 else 0) * (W (t n (j + 1)) ω - W (t n j) ω) := by
        ext ω; simp only [ξ, hlt, ↓reduceIte]
      have hmem : MemLp (ξ n j) 2 P₀ := by
        rw [heq]
        exact hΔ_mem.of_le_mul
          ((hmul_sm_j.mono ((ℱ n).le j)).mul hΔ_meas.stronglyMeasurable).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hmul_bdd ω) (norm_nonneg _))
      have hcond : P₀[ξ n j | ℱ n j] =ᵐ[P₀] 0 := by
        rw [heq]
        exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) ((ℱ n).le j)
          hmul_sm_j hΔ_int (√3) (.of_forall hmul_bdd)).trans
          (hΔ_cond.mono fun _ hω ↦ by simp [hω])
      exact ⟨by rw [heq]; exact (hmul_sm_j.mono ((ℱ n).mono (Nat.le_succ j))).mul hΔ_sm1,
        hmem, hmem.integrable one_le_two, hcond⟩
  have hΔ4 (n j : ℕ) : Integrable (fun ω ↦ (W (t n (j + 1)) ω - W (t n j) ω) ^ 4) P₀ :=
    hW_pre.integrable_pow_sub (t n j) (t n (j + 1)) 4
  have hpt4 (n j : ℕ) (ω : Ω₀) :
      ξ n j ω ^ 4 ≤ 9 * (W (t n (j + 1)) ω - W (t n j) ω) ^ 4 := by
    by_cases hlt : j < n + 1
    · simp only [ξ, hlt, ↓reduceIte]
      linarith [show 0 ≤ (W (t n (j + 1)) ω - W (t n j) ω) ^ 4 by positivity]
    · simp only [ξ, hlt, ↓reduceIte, mul_pow]
      have h9 : (if W 1 ω ≤ 0 then √3 else 0) ^ 4 ≤ 9 := by
        split_ifs
        · have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [sq_nonneg (√3 : ℝ)]
        · norm_num
      exact mul_le_mul_of_nonneg_right h9 (by positivity)
  have hξ4_int (n j : ℕ) : Integrable (fun ω ↦ ξ n j ω ^ 4) P₀ := by
    have hsm : StronglyMeasurable (fun ω ↦ ξ n j ω ^ 4) := by
      by_cases hj : j < k n
      · exact (hmda.stronglyMeasurable_ambient n hj).pow 4
      · have hnot : ¬ j < n + 1 := by dsimp only [k] at hj; omega
        have heq : (fun ω ↦ ξ n j ω ^ 4) = fun ω ↦
            ((if W 1 ω ≤ 0 then √3 else 0) * (W (t n (j + 1)) ω - W (t n j) ω)) ^ 4 := by
          ext ω; simp only [ξ, hnot, ↓reduceIte]
        have hbm : StronglyMeasurable (fun ω ↦ if W 1 ω ≤ 0 then √3 else 0) := by
          have heq_ind : (fun ω ↦ if W 1 ω ≤ 0 then √3 else 0) =
              {ω : Ω₀ | W 1 ω ≤ 0}.indicator (fun _ ↦ √3) := by
            ext ω; rw [Set.indicator_apply]; simp
          rw [heq_ind]
          exact stronglyMeasurable_const.indicator ((hW_meas 1) measurableSet_Iic)
        rw [heq]; exact (hbm.mul (((hW_meas _).sub (hW_meas _)).stronglyMeasurable)).pow 4
    refine ((hΔ4 n j).const_mul 9).mono' hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt4 n j ω
  have hsum4_int (n : ℕ) : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4) P₀ :=
    integrable_finsetSum _ fun j _ ↦ hξ4_int n j
  have hfour_sum (n : ℕ) :
      ∫ ω, ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4 ∂P₀ ≤ 54 / ((n : ℝ) + 1) := by
    rw [integral_finsetSum _ fun j _ ↦ hξ4_int n j]
    have hterm (j : ℕ) : ∫ ω, ξ n j ω ^ 4 ∂P₀ ≤ 27 / ((n : ℝ) + 1) ^ 2 := by
      have hint := (integral_mono (hξ4_int n j) ((hΔ4 n j).const_mul 9) (hpt4 n j)).trans_eq
        (integral_const_mul 9 _)
      have h4 := hW_pre.integral_pow_four_sub (t n j) (t n (j + 1))
      have hdt : (t n (j + 1) : ℝ) - t n j = 1 / ((n : ℝ) + 1) := by
        dsimp only [t]; push_cast; field_simp; ring
      rw [h4, hdt] at hint; exact hint.trans_eq (by rw [one_div, inv_pow]; ring)
    calc ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P₀
        ≤ ∑ _ ∈ Finset.range (k n), (27 / ((n : ℝ) + 1) ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (k n : ℝ) * (27 / ((n : ℝ) + 1) ^ 2) := by simp
      _ = 54 / ((n : ℝ) + 1) := by dsimp only [k]; push_cast; field_simp; ring
  have hmax_prob : ∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ (54 / ((n : ℝ) + 1)) / ε ^ 4) atTop (𝓝 0) := by
      simpa only [zero_div] using ((tendsto_const_nhds (x := (54 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_const (ε ^ 4)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (hsum4_int n) (ε ^ 4)
    have hle : P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)} ≤
        P₀.real {ω | ε ^ 4 ≤ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4} :=
      measureReal_mono fun ω hω ↦ by
        have h1 : ε ^ (4 : ℝ) ≤ ((Finset.range (k n)).fold max (0 : ℝ)
            (fun j ↦ |ξ n j ω|)) ^ (4 : ℝ) := Real.rpow_le_rpow hε.le hω (by norm_num)
        have h2 := rpow_fold_max_zero_abs_le_sum (Finset.range (k n)) (fun j ↦ ξ n j ω)
          (p := 4) (by norm_num)
        have h3 : (∑ j ∈ Finset.range (k n), |ξ n j ω| ^ (4 : ℝ)) =
            ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4 :=
          Finset.sum_congr rfl fun j _ ↦ by
            norm_cast; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        exact (show ε ^ (4 : ℕ) = ε ^ (4 : ℝ) by norm_cast).trans_le (h1.trans (h2.trans_eq h3))
    rw [le_div_iff₀ (pow_pos hε 4)]
    calc P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)} * ε ^ 4
        ≤ ε ^ 4 * P₀.real {ω | ε ^ 4 ≤ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4} := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle (pow_nonneg hε.le 4)
      _ ≤ ∫ ω, ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4 ∂P₀ := hmarkov
      _ ≤ 54 / ((n : ℝ) + 1) := hfour_sum n
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B := by
    refine ⟨55, fun n ↦ ?_⟩
    have hmax_sm : StronglyMeasurable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) :=
      stronglyMeasurable_fold_max_zero _ fun _ hj ↦
        (hmda.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
    have hmax_int : Integrable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) P₀ :=
      (integrable_finsetSum _ fun _ hj ↦ hmda.integrable_sq n (Finset.mem_range.mp hj)).mono'
        hmax_sm.aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]
          exact fold_max_zero_le _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            fun j hj ↦ Finset.single_le_sum (f := fun i ↦ ξ n i ω ^ 2) (fun _ _ ↦ sq_nonneg _) hj)
    have hpt (ω : Ω₀) :
        (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ≤
          1 + ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4 := by
      simpa only [show ∀ j, |ξ n j ω| ^ (4 : ℝ) = ξ n j ω ^ 4 from fun j ↦ by
        norm_cast; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using
        fold_max_zero_sq_le_one_add_sum_rpow (Finset.range (k n)) (fun j ↦ ξ n j ω)
          (p := 4) (by norm_num)
    have hint_mono := integral_mono hmax_int ((integrable_const (1 : ℝ)).add (hsum4_int n)) hpt
    change _ ≤ ∫ ω, 1 + ∑ j ∈ Finset.range (k n), ξ n j ω ^ 4 ∂P₀ at hint_mono
    rw [integral_add (integrable_const (1 : ℝ)) (hsum4_int n),
      integral_const, probReal_univ, one_smul] at hint_mono
    have hle54 : 54 / ((n : ℝ) + 1) ≤ 54 := div_le_self (by norm_num) (by linarith)
    linarith [hfour_sum n]
  have hQ1_meas : TendstoInMeasure P₀
      (fun n ω ↦ TauCeti.Probability.quadraticSum W (fun i : Fin (n + 2) ↦ t n i.val) ω)
      atTop (fun _ ↦ (1 : ℝ)) := by
    simpa using hW_pre.tendstoInMeasure_quadraticSum (N := fun n ↦ n + 1)
      (grid := fun n (i : Fin (n + 2)) ↦ t n i.val) (a := 0) (b := 1)
      (fun n _ _ hab ↦ ht_mono n hab) (fun n ↦ by simp [t])
      (fun n ↦ by simpa using ht_one n) (δ := fun n ↦ 1 / ((n : ℝ) + 1))
      (fun n i ↦ by
        dsimp only [t]
        simp only [Fin.val_succ, Fin.val_castSucc, NNReal.coe_div, NNReal.coe_natCast,
          NNReal.coe_add, NNReal.coe_one]
        push_cast; exact le_of_eq (by ring))
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hQ2_meas : TendstoInMeasure P₀
      (fun n ω ↦ TauCeti.Probability.quadraticSum W (fun i : Fin (n + 2) ↦ t n (n + 1 + i.val)) ω)
      atTop (fun _ ↦ (1 : ℝ)) := by
    have hq := hW_pre.tendstoInMeasure_quadraticSum (N := fun n ↦ n + 1)
      (grid := fun n (i : Fin (n + 2)) ↦ t n (n + 1 + i.val)) (a := 1) (b := 2)
      (fun n _ _ hab ↦ ht_mono n (Nat.add_le_add_left hab _))
      (fun n ↦ by simpa using ht_one n)
      (fun n ↦ by
        change t n (n + 1 + (n + 1)) = 2
        rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega]; exact ht_two n)
      (δ := fun n ↦ 1 / ((n : ℝ) + 1))
      (fun n i ↦ by
        dsimp only [t]
        simp only [Fin.val_succ, Fin.val_castSucc, NNReal.coe_div, NNReal.coe_natCast,
          NNReal.coe_add, NNReal.coe_one]
        push_cast; exact le_of_eq (by ring))
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    convert hq; norm_num
  have hQV_prob : ∀ ε > 0, Tendsto (fun n ↦ P₀.real {ω | ε ≤
      |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|}) atTop (𝓝 0) := by
    intro ε hε
    let Q1 (n : ℕ) (ω : Ω₀) : ℝ :=
      TauCeti.Probability.quadraticSum W (fun i : Fin (n + 2) ↦ t n i.val) ω
    let Q2 (n : ℕ) (ω : Ω₀) : ℝ :=
      TauCeti.Probability.quadraticSum W (fun i : Fin (n + 2) ↦ t n (n + 1 + i.val)) ω
    have hQ1_real : Tendsto (fun n ↦ P₀.real {ω | ε / 2 ≤ |Q1 n ω - 1|}) atTop (𝓝 0) :=
      ((tendsto_measure_zero_iff_tendsto_measureReal_zero (P := fun _ ↦ P₀)).mp
        ((tendstoInMeasure_iff_norm.mp hQ1_meas) (ε / 2) (by positivity))).congr fun _ ↦ by
          simp only [Q1, Real.norm_eq_abs]
    have hQ2_real : Tendsto (fun n ↦ P₀.real {ω | ε / 6 ≤ |Q2 n ω - 1|}) atTop (𝓝 0) :=
      ((tendsto_measure_zero_iff_tendsto_measureReal_zero (P := fun _ ↦ P₀)).mp
        ((tendstoInMeasure_iff_norm.mp hQ2_meas) (ε / 6) (by positivity))).congr fun _ ↦ by
          simp only [Q2, Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using hQ1_real.add hQ2_real)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    have hsplit : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 =
        Q1 n ω + (if W 1 ω ≤ 0 then 3 else 0) * Q2 n ω := by
      rw [show k n = (n + 1) + (n + 1) by dsimp only [k]; omega, Finset.sum_range_add]
      have hleft : ∑ j ∈ Finset.range (n + 1), ξ n j ω ^ 2 = Q1 n ω := by
        dsimp only [Q1]; rw [TauCeti.Probability.quadraticSum_def]; dsimp only
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (W (t n (j + 1)) ω - W (t n j) ω) ^ 2) (n + 1)]
        exact Finset.sum_congr rfl fun j hj ↦ by simp only [ξ, Finset.mem_range.mp hj, ↓reduceIte]
      have hright : ∑ j ∈ Finset.range (n + 1), ξ n (n + 1 + j) ω ^ 2 =
          (if W 1 ω ≤ 0 then 3 else 0) * Q2 n ω := by
        dsimp only [Q2]; rw [TauCeti.Probability.quadraticSum_def]; dsimp only
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ (W (t n (n + 1 + (j + 1))) ω - W (t n (n + 1 + j)) ω) ^ 2) (n + 1),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ξ, show ¬ n + 1 + j < n + 1 by omega, ↓reduceIte, mul_pow,
          show n + 1 + j + 1 = n + 1 + (j + 1) by omega]
        congr 1; split_ifs <;> [exact Real.sq_sqrt (by norm_num); norm_num]
      rw [hleft, hright]
    have hv_eq : v ω = 1 + (if W 1 ω ≤ 0 then 3 else 0) := by
      dsimp only [v]
      by_cases h1 : 0 < W 1 ω <;> [simp [h1, not_le.mpr h1]; (simp [h1, not_lt.mp h1]; norm_num)]
    have hbound : |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω| ≤
        |Q1 n ω - 1| + 3 * |Q2 n ω - 1| := by
      rw [hsplit, hv_eq, show (Q1 n ω + (if W 1 ω ≤ 0 then 3 else 0) * Q2 n ω) -
        (1 + if W 1 ω ≤ 0 then 3 else 0) =
        (Q1 n ω - 1) + (if W 1 ω ≤ 0 then 3 else 0) * (Q2 n ω - 1) by ring]
      refine (abs_add_le _ _).trans ?_; gcongr
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (abs_nonneg _)
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot; rw [not_or, not_le, not_le] at hnot
    linarith [show ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω| from hω]
  have hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω := .of_forall fun ω ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hnot_nest : ¬ (∀ n j, ℱ n j ≤ ℱ (n + 1) j) := by
    intro hnest
    have hW1_meas1 : Measurable[ℱ 1 1] (W 1) := by
      rw [← ht_one 0]
      exact ((comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ≤ 1) ↦
        MeasurableSpace.comap (W (t 0 r)) inferInstance) 1 le_rfl) le_rfl).mono (hnest 0 1) le_rfl
    have hWhalf_meas1 : Measurable[ℱ 1 1] (W (1 / 2)) := by
      rw [show (1 / 2 : ℝ≥0) = t 1 1 by dsimp only [t]; norm_num]
      exact (comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ≤ 1) ↦
        MeasurableSpace.comap (W (t 1 r)) inferInstance) 1 le_rfl) le_rfl
    let B : Set Ω₀ := {ω | -(1 / 4 : ℝ) < W (1 / 2) ω ∧ W (1 / 2) ω < 1 / 4} ∩ {ω | 0 < W 1 ω}
    let C : Set Ω₀ := {ω | W 1 ω - W (1 / 2) ω < -(1 / 4 : ℝ)}
    have hB_meas : MeasurableSet[ℱ 1 1] B :=
      ((hWhalf_meas1 (measurableSet_Ioi (a := -(1 / 4 : ℝ)))).inter
        (hWhalf_meas1 (measurableSet_Iio (a := (1 / 4 : ℝ))))).inter
        (hW1_meas1 (measurableSet_Ioi (a := (0 : ℝ))))
    have hC_meas : MeasurableSet[MeasurableSpace.comap (fun ω ↦ W (t 1 2) ω - W (t 1 1) ω)
        inferInstance] C := by
      rw [ht_one 1, show t 1 1 = 1 / 2 by dsimp [t]; norm_num]
      exact ⟨Set.Iio (-(1 / 4 : ℝ)), measurableSet_Iio, rfl⟩
    have hCB_indep : P₀ (C ∩ B) = P₀ C * P₀ B := by
      have hcb := hℱ_indep_incr 1 1; rw [Indep_iff] at hcb; exact hcb C B hC_meas hB_meas
    have hCB_empty : C ∩ B = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        B, C]
      rintro ⟨hC, ⟨_, hlt⟩, hpos⟩; linarith
    rw [hCB_empty, measure_empty] at hCB_indep
    have hC_pos : 0 < P₀ C := hW_sub_pos (s := 1 / 2) (u := 1) (by norm_num)
      measurableSet_Iio (gaussianReal_Iio_pos (ne_of_gt (tsub_pos_of_lt (by norm_num))) _)
    have hB_zero : P₀ B = 0 := (mul_eq_zero.mp hCB_indep.symm).resolve_left hC_pos.ne'
    have hind_half : (W (1 / 2)) ⟂ᵢ[P₀] (W 1 - W (1 / 2)) :=
      hW_indep.indepFun_eval_sub zero_le (by norm_num) (.of_forall gluedWienerProcess_zero)
    let B' : Set Ω₀ := {ω | W (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} ∩
        {ω | W 1 ω - W (1 / 2) ω ∈ Set.Ioi 0}
    have hB'_sub : B' ⊆ B := fun ω ⟨⟨h1, h2⟩, h3⟩ ↦ by
      change 0 < W 1 ω - W (1 / 2) ω at h3
      exact ⟨⟨show -(1 / 4 : ℝ) < W (1 / 2) ω by linarith, h2⟩, show 0 < W 1 ω by linarith⟩
    have hB'_eq : P₀ B' = P₀ {ω | W (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} *
        P₀ {ω | W 1 ω - W (1 / 2) ω ∈ Set.Ioi 0} :=
      hind_half.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioi
    have hB_pos : 0 < P₀ B := by
      have hpos : 0 < P₀ {ω | W (1 / 2) ω ∈ Set.Ioo 0 (1 / 4)} *
          P₀ {ω | W 1 ω - W (1 / 2) ω ∈ Set.Ioi 0} :=
        ENNReal.mul_pos (hW_eval_Ioo_pos (u := 1 / 2) (by norm_num) (by norm_num)).ne'
          (hW_sub_pos (s := 1 / 2) (u := 1) (by norm_num) measurableSet_Ioi
            (gaussianReal_Ioi_pos (ne_of_gt (tsub_pos_of_lt (by norm_num))) _)).ne'
      exact (hpos.trans_eq hB'_eq.symm).trans_le (measure_mono hB'_sub)
    exact absurd hB_zero hB_pos.ne'
  have hnot_clt : ¬ TendstoInDistribution
      (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
        √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
    intro hclt
    let S_lim : Ω₀ → ℝ := fun ω ↦ W 1 ω + (if W 1 ω ≤ 0 then √3 else 0) * (W 2 ω - W 1 ω)
    let L : Ω₀ → ℝ := fun ω ↦ S_lim ω / √(v ω)
    have hS_eq (n : ℕ) (ω : Ω₀) : ∑ j ∈ Finset.range (k n), ξ n j ω = S_lim ω := by
      rw [show k n = (n + 1) + (n + 1) by dsimp only [k]; omega, Finset.sum_range_add]
      have hleft : ∑ j ∈ Finset.range (n + 1), ξ n j ω = W 1 ω := by
        have h1 : ∑ j ∈ Finset.range (n + 1), ξ n j ω =
            ∑ j ∈ Finset.range (n + 1), (W (t n (j + 1)) ω - W (t n j) ω) :=
          Finset.sum_congr rfl fun j hj ↦ by simp only [ξ, Finset.mem_range.mp hj, ↓reduceIte]
        rw [h1, Finset.sum_range_sub (fun j ↦ W (t n j) ω) (n + 1), ht_one n,
          show t n 0 = 0 by simp [t], show W 0 ω = 0 from gluedWienerProcess_zero ω, sub_zero]
      have hright : ∑ j ∈ Finset.range (n + 1), ξ n (n + 1 + j) ω =
          (if W 1 ω ≤ 0 then √3 else 0) * (W 2 ω - W 1 ω) := by
        have h1 : ∑ j ∈ Finset.range (n + 1), ξ n (n + 1 + j) ω =
            (if W 1 ω ≤ 0 then √3 else 0) * ∑ j ∈ Finset.range (n + 1),
              (W (t n (n + 1 + (j + 1))) ω - W (t n (n + 1 + j)) ω) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [ξ, show ¬ n + 1 + j < n + 1 by omega, ↓reduceIte,
              show n + 1 + j + 1 = n + 1 + (j + 1) by omega]
        rw [h1, Finset.sum_range_sub (fun j ↦ W (t n (n + 1 + j)) ω) (n + 1),
          show t n (n + 1 + (n + 1)) = 2 by
            rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega]; exact ht_two n,
          show t n (n + 1 + 0) = 1 by simp [ht_one n]]
      rw [hleft, hright]
    have hS_lim_meas : Measurable S_lim :=
      (hW_meas 1).add ((Measurable.ite ((hW_meas 1) measurableSet_Iic)
        measurable_const measurable_const).mul ((hW_meas 2).sub (hW_meas 1)))
    have hL_meas : Measurable L := hS_lim_meas.div (Real.continuous_sqrt.measurable.comp
      (Measurable.ite ((hW_meas 1) measurableSet_Ioi) measurable_const measurable_const))
    have hL_dist : TendstoInDistribution
        (fun n ω ↦ (∑ j ∈ Finset.range (k n), ξ n j ω) /
          √(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
        atTop L (fun _ ↦ P₀) P₀ := by
      have hconst : TendstoInDistribution (fun _ : ℕ ↦ L) atTop L (fun _ ↦ P₀) P₀ :=
        ⟨fun _ ↦ hL_meas.aemeasurable, hL_meas.aemeasurable, tendsto_const_nhds⟩
      refine tendstoInDistribution_of_tendsto_measure_dist_ge hconst
        (fun n ↦ (((Finset.measurable_sum _ fun j hj ↦
          (hmda.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).measurable)).div
          (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j hj ↦
            ((hmda.stronglyMeasurable_ambient n
              (Finset.mem_range.mp hj)).measurable.pow_const 2)))).aemeasurable)
        fun ε hε ↦ ?_
      rw [Metric.tendsto_nhds]; intro η hη
      have hhi := tendsto_measureReal_gt_add_one (P₀ := P₀)
        (continuous_abs.comp_stronglyMeasurable hS_lim_meas.stronglyMeasurable)
      obtain ⟨m, hm⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hhi).2 (η / 2) (by positivity))
      let R : ℝ := (m : ℝ) + 1
      let Q : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
      let δ : ℝ := min (1 / 2) (ε / (2 * R + 1))
      filter_upwards [(tendsto_order.mp (hQV_prob δ (by positivity))).2 (η / 2)
        (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hsub : {ω | ε ≤ dist ((∑ j ∈ Finset.range (k n), ξ n j ω) / √(Q n ω)) (L ω)} ⊆
          {ω | R < |S_lim ω|} ∪ {ω | δ ≤ |Q n ω - v ω|} := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
        rcases hnot with ⟨hSR, hQv⟩
        have hv1 : 1 ≤ v ω := by dsimp only [v]; split_ifs <;> norm_num
        have hQ_ge : 1 / 2 < Q n ω := by
          have := (abs_lt.mp (hQv.trans_le (min_le_left _ _))).1; linarith
        have hsqQ_ge : 1 / 2 ≤ √(Q n ω) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num; linarith)
        have hsqv_ge : 1 ≤ √(v ω) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv1
        have hsq_pos : 0 < √(Q n ω) := by linarith
        have hv_pos_ω : 0 < √(v ω) := by linarith
        have hdiff_inv : |1 / √(Q n ω) - 1 / √(v ω)| ≤ 2 * |Q n ω - v ω| := by
          have h1 : √(v ω) - √(Q n ω) = (v ω - Q n ω) / (√(Q n ω) + √(v ω)) := by
            rw [eq_div_iff (by linarith)]
            calc (√(v ω) - √(Q n ω)) * (√(Q n ω) + √(v ω))
                = √(v ω) ^ 2 - √(Q n ω) ^ 2 := by ring
              _ = v ω - Q n ω := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          have h2 : 1 / √(Q n ω) - 1 / √(v ω) =
              (v ω - Q n ω) / (√(Q n ω) * √(v ω) * (√(Q n ω) + √(v ω))) := by
            rw [div_sub_div _ _ hsq_pos.ne' hv_pos_ω.ne', one_mul, mul_one, h1, div_div]; ring
          rw [h2, abs_div, abs_sub_comm,
            abs_of_pos (mul_pos (mul_pos hsq_pos hv_pos_ω) (add_pos hsq_pos hv_pos_ω)),
            div_le_iff₀ (by positivity)]
          have hden1 : 1 / 2 ≤ √(Q n ω) * √(v ω) := by nlinarith
          have hden : 1 / 2 ≤ √(Q n ω) * √(v ω) * (√(Q n ω) + √(v ω)) := by nlinarith
          nlinarith [abs_nonneg (Q n ω - v ω)]
        have hdist : dist ((∑ j ∈ Finset.range (k n), ξ n j ω) / √(Q n ω)) (L ω) < ε := by
          rw [Real.dist_eq, hS_eq n ω]; dsimp only [L]
          rw [show S_lim ω / √(Q n ω) - S_lim ω / √(v ω) =
            S_lim ω * (1 / √(Q n ω) - 1 / √(v ω)) by ring, abs_mul]
          calc |S_lim ω| * |1 / √(Q n ω) - 1 / √(v ω)|
              ≤ R * (2 * |Q n ω - v ω|) := mul_le_mul hSR hdiff_inv (abs_nonneg _) (by positivity)
            _ = (2 * R) * |Q n ω - v ω| := by ring
            _ ≤ (2 * R + 1) * |Q n ω - v ω| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (2 * R + 1) * (ε / (2 * R + 1)) :=
                mul_lt_mul_of_pos_left (hQv.trans_le (min_le_right _ _)) (by positivity)
            _ = ε := by field_simp [show (2 * R + 1 : ℝ) ≠ 0 by positivity]
        exact not_le_of_gt hdist hω
      exact (measureReal_mono hsub (μ := P₀)).trans_lt
        ((measureReal_union_le _ _).trans_lt (by linarith [hm m le_rfl]))
    have hmap_eq : P₀.map L = gaussianReal 0 1 := by
      simpa using congrArg ProbabilityMeasure.toMeasure
        (tendsto_nhds_unique hL_dist.tendsto hclt.tendsto)
    have : (gaussianReal 0 1).IsNegInvariant :=
      ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hhalf_gauss : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
      have h1 : (gaussianReal 0 1).real (Set.Iic 0) = cdf (gaussianReal 0 1) 0 :=
        (cdf_eq_real (gaussianReal 0 1) 0).symm
      have h2 := cdf_zero_of_isNegInvariant (gaussianReal 0 1)
      have hadd := measureReal_add_measureReal_compl
        (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) (μ := gaussianReal 0 1)
      rw [probReal_univ, show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 by ext x; simp] at hadd; linarith
    have hL_Ioi : P₀.real {ω | 0 < L ω} = 1 / 2 := by
      rw [measureReal_def]; change (P₀ (L ⁻¹' Set.Ioi 0)).toReal = 1 / 2
      rw [← Measure.map_apply hL_meas measurableSet_Ioi, hmap_eq, ← measureReal_def]
      exact hhalf_gauss
    have hind01 : (W 1) ⟂ᵢ[P₀] (W 2 - W 1) :=
      hW_indep.indepFun_eval_sub zero_le (by norm_num) (.of_forall gluedWienerProcess_zero)
    have hW1_pos : P₀.real {ω | 0 < W 1 ω} = 1 / 2 := by
      rw [measureReal_def]; change (P₀ (W 1 ⁻¹' Set.Ioi 0)).toReal = 1 / 2
      rw [← Measure.map_apply (hW_meas 1) measurableSet_Ioi, (hW_pre.hasLaw_eval 1).map_eq,
        ← measureReal_def]; exact hhalf_gauss
    let E2 : Set Ω₀ := {ω | W 1 ω ∈ Set.Ioo (-1) 0} ∩ {ω | W 2 ω - W 1 ω ∈ Set.Ioi 1}
    have hE2_pos : 0 < P₀.real E2 := by
      have hprod : P₀ E2 = P₀ {ω | W 1 ω ∈ Set.Ioo (-1) 0} *
          P₀ {ω | W 2 ω - W 1 ω ∈ Set.Ioi 1} :=
        hind01.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioi
      rw [measureReal_def, hprod, ENNReal.toReal_pos_iff]
      refine ⟨ENNReal.mul_pos (hW_eval_Ioo_pos one_ne_zero (by norm_num)).ne'
          (hW_sub_pos (s := 1) (u := 2) (by norm_num) measurableSet_Ioi
            (gaussianReal_Ioi_pos (ne_of_gt (tsub_pos_of_lt (by norm_num))) _)).ne',
        ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    have hE2_disj : Disjoint {ω | 0 < W 1 ω} E2 := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have : W 1 ω < 0 := h2.1.2; change 0 < W 1 ω at h1; linarith
    have hE2_sub : {ω | 0 < W 1 ω} ∪ E2 ⊆ {ω | 0 < L ω} := by
      intro ω hω
      have hsqv : 0 < √(v ω) := Real.sqrt_pos.mpr (by dsimp only [v]; split_ifs <;> norm_num)
      change 0 < S_lim ω / √(v ω); rw [div_pos_iff_of_pos_right hsqv]
      rcases hω with hpos | ⟨⟨h1, h2⟩, h3⟩
      · change 0 < W 1 ω at hpos
        simp only [S_lim, not_le.mpr hpos, ↓reduceIte, zero_mul, add_zero]; exact hpos
      · have hsqrt3 : 1 < √3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        simp only [S_lim, h2.le, ↓reduceIte]
        change -1 < W 1 ω at h1; change 1 < W 2 ω - W 1 ω at h3; nlinarith
    have hm2 : MeasurableSet E2 :=
      ((hW_meas 1) measurableSet_Ioo).inter (((hW_meas 2).sub (hW_meas 1)) measurableSet_Ioi)
    have hgt : 1 / 2 < P₀.real {ω | 0 < L ω} := by
      have hunion := measureReal_union hE2_disj hm2 (μ := P₀)
      have hmono := measureReal_mono hE2_sub (μ := P₀); linarith
    linarith
  exact ⟨Ω₀, inferInstance, P₀, inferInstance, ℱ, k, ξ, v,
    hmda, hmax_prob, hQV_prob, hv_pos, hmax_bdd, hnot_nest, hnot_clt⟩

end Witnesses

end ProbabilityTheory

end
