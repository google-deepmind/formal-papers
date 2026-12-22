module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Wardowski Functions and Wardowski's Fixed-Point Theorem

This module develops Wardowski's auxiliary function family $\mathcal{F}$ on $(0, \infty)$,
canonical logarithmic and reciprocal-root Wardowski models alongside elementary counterexamples,
single-valued Wardowski $F$-contractions on pseudometric and metric spaces, the bridge from
Banach's `ContractingWith` to logarithmic $F$-contractions, and Wardowski's fixed-point and global
Picard convergence theorem on nonempty complete metric spaces.

## Main declarations

- `IsWardowskiFunction`, `isWardowskiFunction_iff_tendsto_nhdsWithin`: Wardowski's family
  $\mathcal{F}$ on $(0, \infty)$, equivalence with strict monotonicity plus punctured right-hand
  divergence to $-\infty$ and sublinear power-scaling decay, congruence on $(0, \infty)$, and
  comparison lemmas.
- `wardowskiF1`, `wardowskiF2`, `wardowskiF3`, `wardowskiF4`: canonical Wardowski functions
  $x \mapsto \ln x$, $x \mapsto \ln x + x$, $x \mapsto -1/\sqrt{x}$, and
  $x \mapsto \ln(x^2 + x)$, together with non-Wardowski witnesses (`id`, constants, `Real.exp`).
- `IsFContractionWith`, `IsFContraction`, `ContractingWith.isFContractionWith_log`,
  `ContractingWith.isFContraction_log`: single-valued Wardowski $F$-contractions on pseudometric
  and metric spaces, continuity, fixed-point uniqueness, and the Banach contraction bridge.
- `IsFContractionWith.cauchySeq_iterate`, `IsFContractionWith.existsUnique_fixedPt`,
  `IsFContraction.existsUnique_fixedPt`, `IsFContraction.fixedPoint`,
  `IsFContraction.tendsto_iterate`: Wardowski's fixed-point theorem, global Picard convergence, and
  nontrivial witnesses on $\mathbb{R}$.

## References

* Nabil Mlaiki, Nihal Ozgur, Nihal Tas, *New fixed-circle results related to Fc-contractive and
  Fc-expanding mappings on metric spaces*, arXiv:2101.10770 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section WardowskiFamily

open Set Filter

variable {F : ℝ → ℝ}

/-- A real function $F : \mathbb{R} \to \mathbb{R}$ belongs to *Wardowski's family $\mathcal{F}$*
on $(0, \infty)$ if:
$(F_1)$ $F$ is strictly increasing on $(0, \infty)$;
$(F_2)$ for every sequence $(\alpha_n)$ in $(0, \infty)$, $\alpha_n \to 0$ iff
$F(\alpha_n) \to -\infty$; and
$(F_3)$ there exists $k \in (0, 1)$ such that $\lim_{\alpha \to 0^+} \alpha^k F(\alpha) = 0$. -/
def IsWardowskiFunction (F : ℝ → ℝ) : Prop :=
  StrictMonoOn F (Ioi 0) ∧
    (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
      (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
    ∃ k ∈ Ioo (0 : ℝ) 1, Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0)

/-- Unfolding identity for `IsWardowskiFunction F`. -/
lemma isWardowskiFunction_def (F : ℝ → ℝ) :
    IsWardowskiFunction F = (StrictMonoOn F (Ioi 0) ∧
      (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
        (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
      ∃ k ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0)) := rfl

/-- Unfolding characterization of `IsWardowskiFunction F`. -/
@[grind =]
lemma isWardowskiFunction_iff : IsWardowskiFunction F ↔
    StrictMonoOn F (Ioi 0) ∧
      (∀ α : ℕ → ℝ, (∀ n, 0 < α n) →
        (Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot)) ∧
      ∃ k ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := Iff.rfl

/-- Condition $(F_1)$: every Wardowski function is strictly increasing on $(0, \infty)$. -/
lemma IsWardowskiFunction.strictMonoOn (hF : IsWardowskiFunction F) :
    StrictMonoOn F (Ioi 0) := hF.1

/-- Condition $(F_2)$: for any positive sequence $(\alpha_n)$, $\alpha_n \to 0$ if and only if
$F(\alpha_n) \to -\infty$. -/
lemma IsWardowskiFunction.tendsto_zero_iff_tendsto_atBot (hF : IsWardowskiFunction F)
    {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) :
    Tendsto α atTop (nhds 0) ↔ Tendsto (fun n ↦ F (α n)) atTop atBot := hF.2.1 α hα

/-- Condition $(F_3)$: every Wardowski function admits $k \in (0, 1)$ with
$\lim_{\alpha \to 0^+} \alpha^k F(\alpha) = 0$. -/
lemma IsWardowskiFunction.exists_rpow_mul_tendsto (hF : IsWardowskiFunction F) :
    ∃ k ∈ Ioo (0 : ℝ) 1, Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  hF.2.2

/-- Congruence of `IsWardowskiFunction` under pointwise agreement on $(0, \infty)$. -/
theorem IsWardowskiFunction.congr {F₁ F₂ : ℝ → ℝ} (hF : IsWardowskiFunction F₁)
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsWardowskiFunction F₂ := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · rw [← heq ha, ← heq hb]
    exact hF.1 ha hb hab
  · have hseq : (fun n ↦ F₂ (α n)) = fun n ↦ F₁ (α n) := funext fun n ↦ (heq (hα n)).symm
    rw [hseq]
    exact hF.2.1 α hα
  · obtain ⟨k, hk, htend⟩ := hF.2.2
    refine ⟨k, hk, htend.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with α hα
    rw [heq hα]

/-- Two real functions agreeing on $(0, \infty)$ belong to Wardowski's family $\mathcal{F}$
simultaneously. -/
theorem isWardowskiFunction_congr {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsWardowskiFunction F₁ ↔ IsWardowskiFunction F₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- For positive $a, b > 0$, a Wardowski function satisfies $F(a) < F(b) \iff a < b$. -/
lemma IsWardowskiFunction.lt_iff_lt (hF : IsWardowskiFunction F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : F a < F b ↔ a < b :=
  hF.1.lt_iff_lt ha hb

/-- For positive $a, b > 0$, a Wardowski function satisfies $F(a) \le F(b) \iff a \le b$. -/
lemma IsWardowskiFunction.le_iff_le (hF : IsWardowskiFunction F) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : F a ≤ F b ↔ a ≤ b :=
  hF.1.le_iff_le ha hb

/-- Order comparison lemma for Wardowski functions: if $\tau > 0$, $\tau + F(a) \le F(b)$, and
$a, b > 0$, then $a < b$. -/
lemma IsWardowskiFunction.lt_of_add_le (hF : IsWardowskiFunction F) {τ a b : ℝ}
    (hτ : 0 < τ) (hle : τ + F a ≤ F b) (ha : 0 < a) (hb : 0 < b) : a < b :=
  (hF.lt_iff_lt ha hb).mp (by linarith)

/-- Every Wardowski function diverges to $-\infty$ as $x \to 0^+$. -/
theorem IsWardowskiFunction.tendsto_atBot (hF : IsWardowskiFunction F) :
    Tendsto F (nhdsWithin 0 (Ioi 0)) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  have hα : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hFα : Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1))) atTop atBot :=
    (hF.tendsto_zero_iff_tendsto_atBot fun n ↦ by positivity).mp hα
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hFα M)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with x hx
  exact (hF.1 hx.1 (mem_Ioi.mpr (by positivity)) hx.2).le.trans (hN N le_rfl)

/-- Constructor for `IsWardowskiFunction` from strict monotonicity on $(0, \infty)$, punctured
right-hand divergence $\lim_{x \to 0^+} F(x) = -\infty$, and the power-scaling limit $(F_3)$. -/
theorem isWardowskiFunction_of_strictMonoOn (hmono : StrictMonoOn F (Ioi 0))
    (htend : Tendsto F (nhdsWithin 0 (Ioi 0)) atBot)
    (hrpow : ∃ k ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    IsWardowskiFunction F := by
  refine ⟨hmono, fun α hα ↦ ⟨fun h0 ↦ htend.comp ?_, fun hbot ↦ ?_⟩, hrpow⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 (Eventually.of_forall hα)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hbot (F (ε / 2)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : α n ≤ ε / 2 := (hmono.le_iff_le (hα n) (half_pos hε)).mp (hN n hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hα n)]
    linarith

/-- Characterization of Wardowski's family $\mathcal{F}$ replacing $(F_2)$ with the punctured
right-hand filter limit $\lim_{x \to 0^+} F(x) = -\infty$. -/
theorem isWardowskiFunction_iff_tendsto_nhdsWithin :
    IsWardowskiFunction F ↔
      StrictMonoOn F (Ioi 0) ∧ Tendsto F (nhdsWithin 0 (Ioi 0)) atBot ∧
        ∃ k ∈ Ioo (0 : ℝ) 1, Tendsto (fun α : ℝ ↦ α ^ k * F α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  ⟨fun hF ↦ ⟨hF.strictMonoOn, hF.tendsto_atBot, hF.exists_rpow_mul_tendsto⟩,
    fun ⟨hmono, htend, hrpow⟩ ↦ isWardowskiFunction_of_strictMonoOn hmono htend hrpow⟩

end WardowskiFamily

section WardowskiExamples

open Set Filter

private lemma tendsto_rpow_half_mul_log :
    Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * Real.log α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)

/-- The natural logarithm `Real.log` belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_real_log : IsWardowskiFunction Real.log :=
  isWardowskiFunction_of_strictMonoOn Real.strictMonoOn_log Real.tendsto_log_nhdsGT_zero
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, tendsto_rpow_half_mul_log⟩

/-- Wardowski's first canonical example $F_1(x) = \ln x$. -/
noncomputable def wardowskiF1 (x : ℝ) : ℝ := Real.log x

/-- Unfolding identity for `wardowskiF1`. -/
lemma wardowskiF1_def : wardowskiF1 = Real.log := rfl

/-- Evaluation formula for `wardowskiF1 x`. -/
@[simp, grind =]
lemma wardowskiF1_apply (x : ℝ) : wardowskiF1 x = Real.log x := rfl

/-- `wardowskiF1` ($x \mapsto \ln x$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF1 : IsWardowskiFunction wardowskiF1 :=
  isWardowskiFunction_real_log

/-- Wardowski's second canonical example $F_2(x) = \ln x + x$. -/
noncomputable def wardowskiF2 (x : ℝ) : ℝ := Real.log x + x

/-- Unfolding identity for `wardowskiF2`. -/
lemma wardowskiF2_def : wardowskiF2 = fun x : ℝ ↦ Real.log x + x := rfl

/-- Evaluation formula for `wardowskiF2 x`. -/
@[simp, grind =]
lemma wardowskiF2_apply (x : ℝ) : wardowskiF2 x = Real.log x + x := rfl

/-- `wardowskiF2` ($x \mapsto \ln x + x$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF2 : IsWardowskiFunction wardowskiF2 := by
  refine isWardowskiFunction_of_strictMonoOn ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact Real.strictMonoOn_log.add strictMonoOn_id
  · exact Real.tendsto_log_nhdsGT_zero.atBot_add (continuousWithinAt_id.tendsto)
  · have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuousWithinAt_id.tendsto
    have hpow : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      hid.rpow_const_nhds_zero (by norm_num)
    have hmul : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * Real.log α + α ^ (1 / 2 : ℝ) * α)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [add_zero, mul_zero] using tendsto_rpow_half_mul_log.add (hpow.mul hid)
    refine hmul.congr' (Eventually.of_forall fun α ↦ ?_)
    simp only [wardowskiF2_apply, mul_add]

/-- Wardowski's third canonical example $F_3(x) = -1 / \sqrt{x}$. -/
noncomputable def wardowskiF3 (x : ℝ) : ℝ := -1 / Real.sqrt x

/-- Unfolding identity for `wardowskiF3`. -/
lemma wardowskiF3_def : wardowskiF3 = fun x : ℝ ↦ -1 / Real.sqrt x := rfl

/-- Evaluation formula for `wardowskiF3 x`. -/
@[simp, grind =]
lemma wardowskiF3_apply (x : ℝ) : wardowskiF3 x = -1 / Real.sqrt x := rfl

/-- `wardowskiF3` ($x \mapsto -1 / \sqrt{x}$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF3 : IsWardowskiFunction wardowskiF3 := by
  refine isWardowskiFunction_of_strictMonoOn ?_ ?_ ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro a ha b hb hab
    simp only [wardowskiF3_apply, neg_div]
    rw [neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt ha.le hab)
  · have hsqrt : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.mpr hx
    have hinv : Tendsto (fun x : ℝ ↦ -(Real.sqrt x)⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hsqrt)
    refine hinv.congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [wardowskiF3_apply, neg_div, one_div]
  · have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuousWithinAt_id.tendsto
    have hneg : Tendsto (fun α : ℝ ↦ -(α ^ (1 / 4 : ℝ))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [neg_zero] using (hid.rpow_const_nhds_zero (by norm_num)).neg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hexp : (3 / 4 : ℝ) + -(1 / 2) = 1 / 4 := by norm_num
    rw [wardowskiF3_apply, Real.sqrt_eq_rpow, neg_div, mul_neg, one_div (α ^ (1 / 2 : ℝ)),
      ← Real.rpow_neg hα.le, ← Real.rpow_add hα, hexp]

/-- Wardowski's fourth canonical example $F_4(x) = \ln(x^2 + x)$. -/
noncomputable def wardowskiF4 (x : ℝ) : ℝ := Real.log (x ^ 2 + x)

/-- Unfolding identity for `wardowskiF4`. -/
lemma wardowskiF4_def : wardowskiF4 = fun x : ℝ ↦ Real.log (x ^ 2 + x) := rfl

/-- Evaluation formula for `wardowskiF4 x`. -/
@[simp, grind =]
lemma wardowskiF4_apply (x : ℝ) : wardowskiF4 x = Real.log (x ^ 2 + x) := rfl

/-- `wardowskiF4` ($x \mapsto \ln(x^2 + x)$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF4 : IsWardowskiFunction wardowskiF4 := by
  refine isWardowskiFunction_of_strictMonoOn ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro a ha b hb hab
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hb0 : 0 < b := mem_Ioi.mp hb
    exact Real.log_lt_log (by positivity) (by nlinarith)
  · have hpoly : Tendsto (fun x : ℝ ↦ x ^ 2 + x) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun x : ℝ ↦ x ^ 2 + x) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact add_pos (pow_pos hx 2) hx
    exact Real.tendsto_log_nhdsGT_zero.comp hpoly
  · have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuousWithinAt_id.tendsto
    have hpow : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      hid.rpow_const_nhds_zero (by norm_num)
    have hlog1 : Tendsto (fun α : ℝ ↦ Real.log (α + 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun α : ℝ ↦ Real.log (α + 1)) 0 :=
        ContinuousAt.log (by fun_prop) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * Real.log α +
        α ^ (1 / 2 : ℝ) * Real.log (α + 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [add_zero, mul_zero] using tendsto_rpow_half_mul_log.add (hpow.mul hlog1)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [wardowskiF4_apply, show α ^ 2 + α = α * (α + 1) by ring,
      Real.log_mul hα.ne' (by positivity), mul_add]

/-- Every constant function $x \mapsto c$ on $\mathbb{R}$ fails to be a Wardowski function. -/
theorem not_isWardowskiFunction_const (c : ℝ) : ¬ IsWardowskiFunction (fun _ ↦ c) := by
  intro hF
  exact lt_irrefl c (hF.strictMonoOn (by norm_num) (by norm_num) one_lt_two)

/-- The identity map on $\mathbb{R}$ is not a Wardowski function. -/
theorem not_isWardowskiFunction_id : ¬ IsWardowskiFunction id := by
  intro hF
  have h1 : Tendsto (id : ℝ → ℝ) (nhdsWithin 0 (Ioi 0)) atBot := hF.tendsto_atBot
  have h2 : Tendsto (id : ℝ → ℝ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := continuousWithinAt_id.tendsto
  exact not_tendsto_nhds_of_tendsto_atBot h1 0 h2

/-- The exponential function `Real.exp` is not a Wardowski function. -/
theorem not_isWardowskiFunction_exp : ¬ IsWardowskiFunction Real.exp := by
  intro hF
  have hbot : Tendsto Real.exp (nhdsWithin 0 (Ioi 0)) atBot := hF.tendsto_atBot
  obtain ⟨x, hx⟩ := ((Filter.tendsto_atBot.mp hbot 0).and self_mem_nhdsWithin).exists
  linarith [Real.exp_pos x]

/-- Non-vacuity witness: there exists a function in Wardowski's family $\mathcal{F}$. -/
theorem exists_isWardowskiFunction : ∃ F : ℝ → ℝ, IsWardowskiFunction F :=
  ⟨Real.log, isWardowskiFunction_real_log⟩

/-- Non-tautology witness: there exists a function on $\mathbb{R}$ not in Wardowski's family
$\mathcal{F}$. -/
theorem exists_not_isWardowskiFunction : ∃ F : ℝ → ℝ, ¬ IsWardowskiFunction F :=
  ⟨id, not_isWardowskiFunction_id⟩

end WardowskiExamples

section WardowskiContraction

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} {F : ℝ → ℝ} {τ : ℝ} {T : X → X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Wardowski $(F, \tau)$-contraction*
if $F$ belongs to Wardowski's family $\mathcal{F}$, $\tau > 0$, and whenever $d(Tx, Ty) > 0$ one
has $d(x, y) > 0$ and $\tau + F(d(Tx, Ty)) \le F(d(x, y))$. The guard $d(x, y) > 0$ avoids
evaluating $F$ at the totalized value $0$ in pseudometric spaces and holds automatically in metric
spaces. -/
def IsFContractionWith [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ) (T : X → X) : Prop :=
  IsWardowskiFunction F ∧ 0 < τ ∧
    ∀ x y : X, 0 < dist (T x) (T y) → 0 < dist x y ∧ τ + F (dist (T x) (T y)) ≤ F (dist x y)

/-- Unfolding identity for `IsFContractionWith F τ T`. -/
lemma isFContractionWith_def [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ) (T : X → X) :
    IsFContractionWith F τ T = (IsWardowskiFunction F ∧ 0 < τ ∧
      ∀ x y : X, 0 < dist (T x) (T y) →
        0 < dist x y ∧ τ + F (dist (T x) (T y)) ≤ F (dist x y)) := rfl

/-- Unfolding characterization of `IsFContractionWith F τ T`. -/
@[grind =]
lemma isFContractionWith_iff [PseudoMetricSpace X] : IsFContractionWith F τ T ↔
    IsWardowskiFunction F ∧ 0 < τ ∧
      ∀ x y : X, 0 < dist (T x) (T y) → 0 < dist x y ∧ τ + F (dist (T x) (T y)) ≤ F (dist x y) :=
  Iff.rfl

/-- The control function $F$ of a Wardowski $(F, \tau)$-contraction is a Wardowski function. -/
lemma IsFContractionWith.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsFContractionWith F τ T) : IsWardowskiFunction F := h.1

/-- The shift constant $\tau$ of a Wardowski $(F, \tau)$-contraction is strictly positive. -/
lemma IsFContractionWith.tau_pos [PseudoMetricSpace X] (h : IsFContractionWith F τ T) : 0 < τ :=
  h.2.1

/-- On a pseudometric space, $d(Tx, Ty) > 0$ implies $d(x, y) > 0$ for any Wardowski
$(F, \tau)$-contraction. -/
lemma IsFContractionWith.dist_pos_of_apply_pos [PseudoMetricSpace X]
    (h : IsFContractionWith F τ T) {x y : X} (hxy : 0 < dist (T x) (T y)) : 0 < dist x y :=
  (h.2.2 x y hxy).1

/-- Contractive shift inequality $\tau + F(d(Tx, Ty)) \le F(d(x, y))$ whenever $d(Tx, Ty) > 0$. -/
lemma IsFContractionWith.add_apply_le [PseudoMetricSpace X] (h : IsFContractionWith F τ T)
    {x y : X} (hxy : 0 < dist (T x) (T y)) : τ + F (dist (T x) (T y)) ≤ F (dist x y) :=
  (h.2.2 x y hxy).2

/-- On a metric space, `IsFContractionWith F τ T` follows without manually checking $0 < d(x, y)$
when $0 < d(Tx, Ty)$. -/
lemma IsFContractionWith.of_metricSpace [MetricSpace X] (hF : IsWardowskiFunction F)
    (hτ : 0 < τ) (hT : ∀ x y : X, 0 < dist (T x) (T y) → τ + F (dist (T x) (T y)) ≤ F (dist x y)) :
    IsFContractionWith F τ T :=
  ⟨hF, hτ, fun x y hxy ↦ ⟨dist_pos.mpr fun heq ↦ (dist_pos.mp hxy) (congrArg T heq), hT x y hxy⟩⟩

/-- On a metric space, `IsFContractionWith F τ T` is equivalent to the unguarded inequality on
pairs with $d(Tx, Ty) > 0$. -/
theorem isFContractionWith_iff_of_metricSpace [MetricSpace X] :
    IsFContractionWith F τ T ↔
      IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < dist (T x) (T y) → τ + F (dist (T x) (T y)) ≤ F (dist x y) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun x y hxy ↦ (h.2.2 x y hxy).2⟩,
    fun ⟨hF, hτ, hT⟩ ↦ IsFContractionWith.of_metricSpace hF hτ hT⟩

/-- Congruence of `IsFContractionWith` under pointwise agreement of $F_1, F_2$ on $(0, \infty)$. -/
theorem IsFContractionWith.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsFContractionWith F₁ τ T) (heq : EqOn F₁ F₂ (Ioi 0)) : IsFContractionWith F₂ τ T :=
  ⟨h.1.congr heq, h.2.1, fun x y hxy ↦ by
    obtain ⟨hpos, hle⟩ := h.2.2 x y hxy
    refine ⟨hpos, ?_⟩
    rwa [← heq hxy, ← heq hpos]⟩

/-- Two functions agreeing on $(0, \infty)$ define the same $(F, \tau)$-contractions. -/
theorem isFContractionWith_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsFContractionWith F₁ τ T ↔ IsFContractionWith F₂ τ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Wardowski $F$-contraction* if there
exists $\tau > 0$ witnessing `IsFContractionWith F τ T`. -/
def IsFContraction [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → X) : Prop :=
  ∃ τ, IsFContractionWith F τ T

/-- Unfolding identity for `IsFContraction F T`. -/
lemma isFContraction_def [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → X) :
    IsFContraction F T = ∃ τ, IsFContractionWith F τ T := rfl

/-- Unfolding characterization of `IsFContraction F T`. -/
@[grind =]
lemma isFContraction_iff [PseudoMetricSpace X] :
    IsFContraction F T ↔ ∃ τ, IsFContractionWith F τ T := Iff.rfl

/-- Every `IsFContractionWith F τ T` is an `IsFContraction F T`. -/
lemma IsFContractionWith.isFContraction [PseudoMetricSpace X] (h : IsFContractionWith F τ T) :
    IsFContraction F T := ⟨τ, h⟩

/-- The control function $F$ of a Wardowski $F$-contraction belongs to Wardowski's family
$\mathcal{F}$. -/
lemma IsFContraction.isWardowskiFunction [PseudoMetricSpace X] (h : IsFContraction F T) :
    IsWardowskiFunction F :=
  let ⟨_, hτ⟩ := h
  hτ.isWardowskiFunction

/-- Metric-space constructor for `IsFContraction F T` without the $0 < d(x, y)$ side condition. -/
lemma IsFContraction.of_metricSpace [MetricSpace X] (hF : IsWardowskiFunction F) {τ : ℝ}
    (hτ : 0 < τ) (hT : ∀ x y : X, 0 < dist (T x) (T y) → τ + F (dist (T x) (T y)) ≤ F (dist x y)) :
    IsFContraction F T :=
  ⟨τ, IsFContractionWith.of_metricSpace hF hτ hT⟩

/-- Metric-space characterization of `IsFContraction F T`. -/
theorem isFContraction_iff_of_metricSpace [MetricSpace X] :
    IsFContraction F T ↔
      IsWardowskiFunction F ∧ ∃ τ > 0,
        ∀ x y : X, 0 < dist (T x) (T y) → τ + F (dist (T x) (T y)) ≤ F (dist x y) := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨hτ.1, τ, hτ.2.1, fun x y hxy ↦ (hτ.2.2 x y hxy).2⟩, ?_⟩
  rintro ⟨hF, τ, hτ, hT⟩
  exact IsFContraction.of_metricSpace hF hτ hT

/-- Congruence of `IsFContraction` under pointwise agreement of $F_1, F_2$ on $(0, \infty)$. -/
theorem IsFContraction.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsFContraction F₁ T) (heq : EqOn F₁ F₂ (Ioi 0)) : IsFContraction F₂ T :=
  let ⟨τ, hτ⟩ := h
  ⟨τ, hτ.congr heq⟩

/-- Two functions agreeing on $(0, \infty)$ define the same $F$-contractions. -/
theorem isFContraction_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsFContraction F₁ T ↔ IsFContraction F₂ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Wardowski $(F, \tau)$-contraction strictly decreases positive image distances:
$0 < d(Tx, Ty) \implies d(Tx, Ty) < d(x, y)$. -/
lemma IsFContractionWith.dist_lt_of_apply_pos [PseudoMetricSpace X]
    (h : IsFContractionWith F τ T) {x y : X} (hxy : 0 < dist (T x) (T y)) :
    dist (T x) (T y) < dist x y :=
  h.1.lt_of_add_le h.2.1 (h.add_apply_le hxy) hxy (h.dist_pos_of_apply_pos hxy)

/-- Every Wardowski $(F, \tau)$-contraction on a pseudometric space is $1$-Lipschitz
(nonexpansive). -/
lemma IsFContractionWith.dist_le [PseudoMetricSpace X] (h : IsFContractionWith F τ T) (x y : X) :
    dist (T x) (T y) ≤ dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (T x) (T y)) with h0 | hpos
  · rw [← h0]
    exact dist_nonneg
  · exact (h.dist_lt_of_apply_pos hpos).le

/-- Every Wardowski $F$-contraction on a pseudometric space is $1$-Lipschitz (nonexpansive). -/
lemma IsFContraction.dist_le [PseudoMetricSpace X] (h : IsFContraction F T) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  let ⟨_, hτ⟩ := h
  hτ.dist_le x y

/-- Every Wardowski $(F, \tau)$-contraction on a pseudometric space is continuous. -/
lemma IsFContractionWith.continuous [PseudoMetricSpace X] (h : IsFContractionWith F τ T) :
    Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using h.dist_le x y).continuous

/-- Every Wardowski $F$-contraction on a pseudometric space is continuous. -/
lemma IsFContraction.continuous [PseudoMetricSpace X] (h : IsFContraction F T) : Continuous T :=
  let ⟨_, hτ⟩ := h
  hτ.continuous

/-- On a metric space, a Wardowski $(F, \tau)$-contraction strictly decreases distances between
distinct points. -/
lemma IsFContractionWith.dist_lt_of_ne [MetricSpace X] (h : IsFContractionWith F τ T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y := by
  by_cases hT : T x = T y
  · rw [hT, dist_self]
    exact dist_pos.mpr hxy
  · exact h.dist_lt_of_apply_pos (dist_pos.mpr hT)

/-- On a metric space, a Wardowski $F$-contraction strictly decreases distances between distinct
points. -/
lemma IsFContraction.dist_lt_of_ne [MetricSpace X] (h : IsFContraction F T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y :=
  let ⟨_, hτ⟩ := h
  hτ.dist_lt_of_ne hxy

/-- On a metric space, a Wardowski $(F, \tau)$-contraction has at most one fixed point. -/
theorem IsFContractionWith.eq_of_isFixedPt [MetricSpace X] (h : IsFContractionWith F τ T)
    {p q : X} (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  by_contra hne
  have hlt := h.dist_lt_of_ne hne
  rw [hp.eq, hq.eq] at hlt
  exact lt_irrefl _ hlt

/-- On a metric space, a Wardowski $F$-contraction has at most one fixed point. -/
theorem IsFContraction.eq_of_isFixedPt [MetricSpace X] (h : IsFContraction F T)
    {p q : X} (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q :=
  let ⟨_, hτ⟩ := h
  hτ.eq_of_isFixedPt hp hq

/-- On a metric space, the fixed-point set of a Wardowski $(F, \tau)$-contraction is a
subsingleton. -/
theorem IsFContractionWith.fixedPoints_subsingleton [MetricSpace X]
    (h : IsFContractionWith F τ T) : (fixedPoints T).Subsingleton :=
  fun _ hp _ hq ↦ h.eq_of_isFixedPt hp hq

/-- On a metric space, the fixed-point set of a Wardowski $F$-contraction is a subsingleton. -/
theorem IsFContraction.fixedPoints_subsingleton [MetricSpace X] (h : IsFContraction F T) :
    (fixedPoints T).Subsingleton :=
  let ⟨_, hτ⟩ := h
  hτ.fixedPoints_subsingleton

/-- Bridge from Banach contractions to Wardowski contractions: every `ContractingWith K T` on a
metric space is a Wardowski $(F, \tau)$-contraction for $F = \ln$ and
$\tau = -\ln(\max(K, 1/2)) > 0$, handling $K = 0$ cleanly. -/
theorem ContractingWith.isFContractionWith_log [MetricSpace X] {K : ℝ≥0}
    (hT : ContractingWith K T) :
    IsFContractionWith Real.log (-Real.log (max (K : ℝ) (1 / 2))) T := by
  have hc_pos : (0 : ℝ) < max (K : ℝ) (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hc_lt : max (K : ℝ) (1 / 2) < 1 :=
    max_lt (NNReal.coe_lt_one.mpr hT.1) (by norm_num)
  refine IsFContractionWith.of_metricSpace isWardowskiFunction_real_log
    (neg_pos.mpr (Real.log_neg hc_pos hc_lt)) fun x y hxy ↦ ?_
  have hle : dist (T x) (T y) ≤ max (K : ℝ) (1 / 2) * dist x y :=
    (hT.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hxyd : 0 < dist x y := by
    by_contra hle0
    have hnonpos : max (K : ℝ) (1 / 2) * dist x y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_pos.le (not_lt.mp hle0)
    linarith
  have hlog := Real.log_le_log hxy hle
  rw [Real.log_mul hc_pos.ne' hxyd.ne'] at hlog
  linarith

/-- Bridge from Banach contractions to Wardowski contractions: every `ContractingWith K T` on a
metric space is a Wardowski $\ln$-contraction. -/
theorem ContractingWith.isFContraction_log [MetricSpace X] {K : ℝ≥0}
    (hT : ContractingWith K T) : IsFContraction Real.log T :=
  ⟨-Real.log (max (K : ℝ) (1 / 2)), hT.isFContractionWith_log⟩

end WardowskiContraction

section WardowskiFixedPoint

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} {F : ℝ → ℝ} {τ : ℝ} {T : X → X}

private lemma add_le_iterate_bound {F : ℝ → ℝ} {τ : ℝ} {u : ℕ → ℝ}
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) (n : ℕ) :
    F (u n) ≤ F (u 0) - (n : ℝ) * τ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    push_cast
    linarith

private lemma IsWardowskiFunction.tendsto_zero_of_add_le (hF : IsWardowskiFunction F)
    {τ : ℝ} (hτ : 0 < τ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) : Tendsto u atTop (nhds 0) := by
  have htend_rhs : Tendsto (fun n : ℕ ↦ F (u 0) - (n : ℝ) * τ) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * τ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
    simpa only [sub_eq_add_neg] using (tendsto_const_nhds (x := F (u 0))).add_atBot hmul
  exact (hF.tendsto_zero_iff_tendsto_atBot hu).mpr
    (tendsto_atBot_mono (add_le_iterate_bound hstep) htend_rhs)

private lemma IsWardowskiFunction.summable_of_add_le (hF : IsWardowskiFunction F)
    {τ : ℝ} (hτ : 0 < τ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) : Summable u := by
  have hu_tend : Tendsto u atTop (nhds 0) := hF.tendsto_zero_of_add_le hτ hu hstep
  obtain ⟨k, hk, hrpow⟩ := hF.exists_rpow_mul_tendsto
  have hu_within : Tendsto u atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend (Eventually.of_forall hu)
  have hprod : Tendsto (fun n : ℕ ↦ u n ^ k * F (u n)) atTop (nhds 0) := hrpow.comp hu_within
  have huk : Tendsto (fun n : ℕ ↦ u n ^ k) atTop (nhds 0) :=
    hu_tend.rpow_const_nhds_zero hk.1
  have hrhs : Tendsto (fun n : ℕ ↦ u n ^ k * F (u 0) - u n ^ k * F (u n)) atTop (nhds 0) := by
    simpa only [zero_mul, sub_zero] using (huk.mul_const (F (u 0))).sub hprod
  have hmul_tau : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k * τ) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hu n).le k)) hτ.le
    · have hpow_pos : 0 < u n ^ k := Real.rpow_pos_of_pos (hu n) k
      nlinarith [add_le_iterate_bound hstep n]
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k) atTop (nhds 0) := by
    simpa only [mul_div_cancel_right₀ _ hτ.ne', zero_div] using hmul_tau.div_const τ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul.eventually (gt_mem_nhds zero_lt_one))
  let M : ℕ := max N 1
  rw [← summable_nat_add_iff M]
  have hp_gt : 1 < 1 / k := one_lt_one_div hk.1 hk.2
  have hpseries : Summable (fun n : ℕ ↦ 1 / ((n + M : ℕ) : ℝ) ^ (1 / k)) :=
    (summable_nat_add_iff M).mpr (Real.summable_one_div_nat_rpow.mpr hp_gt)
  refine Summable.of_nonneg_of_le (fun n ↦ (hu (n + M)).le) (fun n ↦ ?_) hpseries
  have hnM : N ≤ n + M := le_trans (le_max_left N 1) (Nat.le_add_left M n)
  have hposM : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
    have : 1 ≤ n + M := le_trans (le_max_right N 1) (Nat.le_add_left M n)
    exact_mod_cast this
  have hlt1 : ((n + M : ℕ) : ℝ) * u (n + M) ^ k ≤ 1 := (hN (n + M) hnM).le
  have hpow_le : u (n + M) ^ k ≤ 1 / ((n + M : ℕ) : ℝ) := (le_div_iff₀' hposM).mpr hlt1
  have hinv_le := Real.rpow_le_rpow (Real.rpow_nonneg (hu (n + M)).le k) hpow_le
    (div_nonneg zero_le_one hk.1.le)
  rw [← Real.rpow_mul (hu (n + M)).le, mul_one_div_cancel hk.1.ne', Real.rpow_one,
    Real.div_rpow zero_le_one hposM.le, Real.one_rpow] at hinv_le
  exact hinv_le

/-- Every Picard orbit of a Wardowski $(F, \tau)$-contraction on a pseudometric space is a Cauchy
sequence. -/
theorem IsFContractionWith.cauchySeq_iterate [PseudoMetricSpace X]
    (h : IsFContractionWith F τ T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) := by
  let d : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)
  by_cases hzero : ∃ n₀ : ℕ, d n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have hd_zero : ∀ k : ℕ, d (n₀ + k) = 0 := fun k ↦ by
      induction k with
      | zero => simpa using hn₀
      | succ m ih =>
        have hstep : d (n₀ + (m + 1)) ≤ d (n₀ + m) := by
          dsimp only [d]
          rw [← Nat.add_assoc]
          conv_lhs => rw [iterate_succ_apply', iterate_succ_apply']
          exact h.dist_le _ _
        exact le_antisymm (ih ▸ hstep) dist_nonneg
    have hdist0 : ∀ k : ℕ, dist (T^[n₀] x₀) (T^[n₀ + k] x₀) = 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        refine le_antisymm ?_ dist_nonneg
        calc dist (T^[n₀] x₀) (T^[n₀ + (m + 1)] x₀)
            ≤ dist (T^[n₀] x₀) (T^[n₀ + m] x₀) + d (n₀ + m) := dist_triangle _ _ _
          _ = 0 := by rw [ih, hd_zero m, add_zero]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨n₀, fun m hm n hn ↦ ?_⟩
    have hm' : dist (T^[m] x₀) (T^[n₀] x₀) = 0 := by
      rw [dist_comm, show m = n₀ + (m - n₀) from (Nat.add_sub_of_le hm).symm]
      exact hdist0 (m - n₀)
    have hn' : dist (T^[n₀] x₀) (T^[n] x₀) = 0 := by
      rw [show n = n₀ + (n - n₀) from (Nat.add_sub_of_le hn).symm]
      exact hdist0 (n - n₀)
    calc dist (T^[m] x₀) (T^[n] x₀)
        ≤ dist (T^[m] x₀) (T^[n₀] x₀) + dist (T^[n₀] x₀) (T^[n] x₀) := dist_triangle _ _ _
      _ = 0 := by rw [hm', hn', add_zero]
      _ < ε := hε
  · push Not at hzero
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ lt_of_le_of_ne dist_nonneg (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, τ + F (d (n + 1)) ≤ F (d n) := fun n ↦ by
      have hpos : 0 < dist (T (T^[n] x₀)) (T (T^[n + 1] x₀)) := by
        simpa only [d, iterate_succ_apply'] using hd_pos (n + 1)
      simpa only [d, iterate_succ_apply'] using h.add_apply_le hpos
    exact cauchySeq_of_summable_dist (h.1.summable_of_add_le h.2.1 hd_pos hstep)

/-- Every Picard orbit of a Wardowski $F$-contraction on a pseudometric space is a Cauchy
sequence. -/
theorem IsFContraction.cauchySeq_iterate [PseudoMetricSpace X] (h : IsFContraction F T)
    (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  let ⟨_, hτ⟩ := h
  hτ.cauchySeq_iterate x₀

/-- Global Picard convergence for Wardowski $(F, \tau)$-contractions: on a metric space, every
orbit converges to any fixed point $p$ of $T$. -/
theorem IsFContractionWith.tendsto_iterate_of_isFixedPt [MetricSpace X]
    (h : IsFContractionWith F τ T) {p : X} (hp : IsFixedPt T p) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let e : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) p
  by_cases hzero : ∃ n₀ : ℕ, e n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have hev : ∀ n ≥ n₀, e n = 0 := fun n hn ↦ by
      have hk : ∀ k : ℕ, e (n₀ + k) = 0 := fun k ↦ by
        induction k with
        | zero => simpa using hn₀
        | succ m ih =>
          have hle : e (n₀ + (m + 1)) ≤ e (n₀ + m) := by
            dsimp only [e]
            rw [← Nat.add_assoc, iterate_succ_apply']
            conv_lhs => rw [← hp.eq]
            exact h.dist_le _ _
          exact le_antisymm (ih ▸ hle) dist_nonneg
      rw [show n = n₀ + (n - n₀) from (Nat.add_sub_of_le hn).symm]
      exact hk (n - n₀)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hev n hn).symm⟩)
  · push Not at hzero
    have he_pos : ∀ n : ℕ, 0 < e n := fun n ↦ lt_of_le_of_ne dist_nonneg (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, τ + F (e (n + 1)) ≤ F (e n) := fun n ↦ by
      have hpos : 0 < dist (T (T^[n] x₀)) (T p) := by
        simpa only [e, iterate_succ_apply', hp.eq] using he_pos (n + 1)
      simpa only [e, iterate_succ_apply', hp.eq] using h.add_apply_le hpos
    exact h.1.tendsto_zero_of_add_le h.2.1 he_pos hstep

/-- Global Picard convergence for Wardowski $F$-contractions: on a metric space, every orbit
converges to any fixed point $p$ of $T$. -/
theorem IsFContraction.tendsto_iterate_of_isFixedPt [MetricSpace X] (h : IsFContraction F T)
    {p : X} (hp : IsFixedPt T p) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) :=
  let ⟨_, hτ⟩ := h
  hτ.tendsto_iterate_of_isFixedPt hp x₀

/-- **Wardowski's Fixed-Point Theorem** for `IsFContractionWith`: every Wardowski
$(F, \tau)$-contraction $T : X \to X$ on a nonempty complete metric space admits a unique fixed
point in $X$. -/
theorem IsFContractionWith.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate hp h.continuous.continuousAt
  exact ⟨p, hfp, fun q hq ↦ h.eq_of_isFixedPt hq hfp⟩

/-- **Wardowski's Fixed-Point Theorem**: every Wardowski $F$-contraction $T : X \to X$ on a
nonempty complete metric space admits a unique fixed point in $X$. -/
theorem IsFContraction.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) : ∃! p : X, IsFixedPt T p :=
  let ⟨_, hτ⟩ := h
  hτ.existsUnique_fixedPt

/-- Distinguished fixed point of a Wardowski $(F, \tau)$-contraction on a nonempty complete metric
space. -/
noncomputable def IsFContractionWith.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) : X :=
  h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsFContractionWith.fixedPoint`. -/
lemma IsFContractionWith.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) : h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `IsFContractionWith.fixedPoint` is fixed by $T$. -/
theorem IsFContractionWith.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) : IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsFContractionWith.fixedPoint`. -/
theorem IsFContractionWith.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (h : IsFContractionWith F τ T) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Wardowski $(F, \tau)$-contraction on a nonempty complete metric space
is a singleton. -/
theorem IsFContractionWith.fixedPoints_eq_singleton [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) : fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a Wardowski $(F, \tau)$-contraction on a
nonempty complete metric space converges to `IsFContractionWith.fixedPoint`. -/
theorem IsFContractionWith.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContractionWith F τ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) :=
  h.tendsto_iterate_of_isFixedPt h.isFixedPt_fixedPoint x₀

/-- Distinguished fixed point of a Wardowski $F$-contraction on a nonempty complete metric
space. -/
noncomputable def IsFContraction.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) : X :=
  h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsFContraction.fixedPoint`. -/
lemma IsFContraction.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) : h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `IsFContraction.fixedPoint` is fixed by $T$. -/
theorem IsFContraction.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) : IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsFContraction.fixedPoint`. -/
theorem IsFContraction.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) {q : X} (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Wardowski $F$-contraction on a nonempty complete metric space is a
singleton. -/
theorem IsFContraction.fixedPoints_eq_singleton [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) : fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a Wardowski $F$-contraction on a nonempty
complete metric space converges to `IsFContraction.fixedPoint`. -/
theorem IsFContraction.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsFContraction F T) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) :=
  h.tendsto_iterate_of_isFixedPt h.isFixedPt_fixedPoint x₀

/-- The halving map $x \mapsto x / 2$ on $\mathbb{R}$ is a Wardowski $(\ln, \ln 2)$-contraction. -/
theorem isFContractionWith_half :
    IsFContractionWith Real.log (Real.log 2) (fun x : ℝ ↦ x / 2) := by
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_cast
  have hmax : max ((1 / 2 : ℝ≥0) : ℝ) (1 / 2) = 2⁻¹ := by norm_num
  have hlog := hcw.isFContractionWith_log
  rwa [hmax, Real.log_inv, neg_neg] at hlog

/-- The halving map $x \mapsto x / 2$ on $\mathbb{R}$ is a Wardowski $\ln$-contraction. -/
theorem isFContraction_half : IsFContraction Real.log (fun x : ℝ ↦ x / 2) :=
  isFContractionWith_half.isFContraction

/-- The identity map on $\mathbb{R}$ is not a Wardowski $(F, \tau)$-contraction for any $F$ and
$\tau$. -/
theorem not_isFContractionWith_id (F : ℝ → ℝ) (τ : ℝ) :
    ¬ IsFContractionWith F τ (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- The identity map on $\mathbb{R}$ is not a Wardowski $F$-contraction for any $F$. -/
theorem not_isFContraction_id (F : ℝ → ℝ) : ¬ IsFContraction F (id : ℝ → ℝ) :=
  fun ⟨_, hτ⟩ ↦ not_isFContractionWith_id F _ hτ

/-- Non-vacuity witness: there exists a `Nontrivial` complete metric space and a Wardowski
$F$-contraction on it. -/
theorem exists_nontrivial_isFContraction :
    ∃ (X : Type) (m : MetricSpace X) (F : ℝ → ℝ) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsFContraction X m.toPseudoMetricSpace F T :=
  ⟨ℝ, inferInstance, Real.log, fun x ↦ x / 2, inferInstance, inferInstance,
    isFContraction_half⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsFContraction` for every
function $F : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_not_isFContraction : ∃ T : ℝ → ℝ, ∀ F, ¬ IsFContraction F T :=
  ⟨id, not_isFContraction_id⟩

end WardowskiFixedPoint
