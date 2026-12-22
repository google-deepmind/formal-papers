module

public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Log-Optimal Kelly Portfolios and the Bell–Cover–Kelly Kuhn–Tucker Criterion

This module develops the single-period theory of log-optimal (Kelly) portfolio selection and the
Bell–Cover–Kelly Kuhn–Tucker optimality characterization:

1. **Simplex portfolios, gross returns, and log-growth rates**:
   - `ProbabilityTheory.portfolioGrossReturn` and `ProbabilityTheory.portfolioLogGrowth`:
     single-period gross return $\sum_{i \in \iota} w_i R_i(\omega)$ and pointwise log-growth rate
     $\log(\sum_{i \in \iota} w_i R_i(\omega))$ of a portfolio weight vector
     $w: \iota \to \mathbb{R}$ against gross asset returns $R: \iota \to \Omega \to \mathbb{R}$,
     with point-mass evaluation, convex-combination linearity, and strict positivity on
     `ProbabilityTheory.IsProbDist`.
   - `ProbabilityTheory.expectedLogGrowth`, `ProbabilityTheory.IntegrableLogGrowth`,
     `ProbabilityTheory.IsAdmissibleKellyPortfolio`, and `ProbabilityTheory.IsLogOptimalPortfolio`:
     expected logarithmic growth rate, Bochner integrability, the log-admissible domain
     $\Delta_+(\iota, R, P)$, and log-optimality over $\Delta_+(\iota, R, P)$ (coinciding with
     `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex ℝ ι` when asset returns are almost
     everywhere strictly positive and log-integrable).

2. **Concavity and the Bell–Cover–Kelly Kuhn–Tucker optimality theorem
**:
   - `ProbabilityTheory.convex_setOf_isAdmissibleKellyPortfolio`,
     `ProbabilityTheory.concaveOn_admissible_expectedLogGrowth`,
     `ProbabilityTheory.concaveOn_expectedLogGrowth`, and
     `ProbabilityTheory.concaveOn_stdSimplex_expectedLogGrowth`: convexity of the log-admissible
     simplex domain and concavity of `ProbabilityTheory.expectedLogGrowth`.
   - `ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one` and
     `ProbabilityTheory.expectedLogGrowth_sub_le_integral_div_sub_one`: fundamental log-return
     inequality bounding $g(w) - g(w^*)$ by $\sum_i w_i \mathbb{E}[R_i / G(w^*)] - 1$.
   - `ProbabilityTheory.admissible_expectedLogGrowth_le_iff_integral_div_le_one` and
     `ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one`: full two-way
     Bell–Cover–Kelly Kuhn–Tucker characterization $w^*$ is log-optimal if and only if
     $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P \le 1$ for every asset $i$, proved via dominated
     convergence of directional difference quotients toward simplex vertices.
   - `ProbabilityTheory.admissible_integral_div_eq_one_of_pos` and
     `ProbabilityTheory.IsLogOptimalPortfolio.integral_div_eq_one_of_pos`: active-asset
     Kuhn–Tucker equality $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$ whenever $w^*_i > 0$.

## Main declarations

* `ProbabilityTheory.portfolioGrossReturn`, `ProbabilityTheory.portfolioLogGrowth`,
  `ProbabilityTheory.IntegrableLogGrowth`, `ProbabilityTheory.IsAdmissibleKellyPortfolio`,
  `ProbabilityTheory.expectedLogGrowth`, `ProbabilityTheory.IsLogOptimalPortfolio`
* `ProbabilityTheory.convex_setOf_isProbDist`,
  `ProbabilityTheory.convex_setOf_isAdmissibleKellyPortfolio`,
  `ProbabilityTheory.concaveOn_admissible_expectedLogGrowth`,
  `ProbabilityTheory.concaveOn_expectedLogGrowth`,
  `ProbabilityTheory.concaveOn_stdSimplex_expectedLogGrowth`
* `ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one`,
  `ProbabilityTheory.admissible_expectedLogGrowth_le_iff_integral_div_le_one`,
  `ProbabilityTheory.admissible_integral_div_eq_one_of_pos`,
  `ProbabilityTheory.expectedLogGrowth_sub_le_integral_div_sub_one`,
  `ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one`,
  `ProbabilityTheory.IsLogOptimalPortfolio.integral_div_eq_one_of_pos`
* `ProbabilityTheory.exists_nontrivial_integrableLogGrowth`,
  `ProbabilityTheory.exists_nontrivial_not_integrableLogGrowth`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleKellyPortfolio`,
  `ProbabilityTheory.exists_nontrivial_not_isAdmissibleKellyPortfolio`
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### Simplex portfolios, gross returns, and log-growth rates -/

section PortfolioGrowth
variable {ι Ω : Type*}

/-- Single-period gross return $\sum_{i \in \iota} w_i R_i(\omega)$ of a portfolio weight vector
$w : \iota \to \mathbb{R}$ against gross asset returns $R : \iota \to \Omega \to \mathbb{R}$ at
state $\omega \in \Omega$. -/
def portfolioGrossReturn [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * R i ω

/-- Functional definitional identity for `portfolioGrossReturn`. -/
lemma portfolioGrossReturn_def [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) :
    portfolioGrossReturn w R = fun ω ↦ ∑ i, w i * R i ω := rfl

/-- Pointwise evaluation formula for `portfolioGrossReturn`. -/
@[simp, grind =]
lemma portfolioGrossReturn_apply [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn w R ω = ∑ i, w i * R i ω := rfl

/-- Concentrating unit weight on asset $i$ yields gross return $R_i(\omega)$. -/
@[grind =]
lemma portfolioGrossReturn_single [Fintype ι] [DecidableEq ι] (i : ι) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn (Pi.single i 1) R ω = R i ω := by
  rw [portfolioGrossReturn_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Linear combination identity for `ProbabilityTheory.portfolioGrossReturn` in the portfolio weight
argument. -/
lemma portfolioGrossReturn_combo [Fintype ι] (a b : ℝ) (w₁ w₂ : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn (a • w₁ + b • w₂) R ω =
      a * portfolioGrossReturn w₁ R ω + b * portfolioGrossReturn w₂ R ω := by
  simp only [portfolioGrossReturn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If $w$ is a probability weight vector (`ProbabilityTheory.IsProbDist w`) and every asset has
nonnegative gross return at $\omega$, then the portfolio gross return at $\omega$ is nonnegative. -/
lemma portfolioGrossReturn_nonneg [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w)
    {R : ι → Ω → ℝ} {ω : Ω} (hR : ∀ i, 0 ≤ R i ω) :
    0 ≤ portfolioGrossReturn w R ω := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i) (hR i)

/-- If $w$ is a simplex portfolio (`ProbabilityTheory.IsProbDist w`) and every asset has strictly
positive gross return at $\omega$, then `portfolioGrossReturn w R ω > 0`. -/
theorem portfolioGrossReturn_pos [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w)
    {R : ι → Ω → ℝ} {ω : Ω} (hR : ∀ i, 0 < R i ω) :
    0 < portfolioGrossReturn w R ω := by
  obtain ⟨i₀, hi₀⟩ := hw.exists_pos
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw.nonneg i) (hR i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hR i₀)⟩

/-- Pointwise single-period logarithmic growth rate
$\log(\sum_{i \in \iota} w_i R_i(\omega))$ of portfolio $w$ at state $\omega$. -/
noncomputable def portfolioLogGrowth [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.log (portfolioGrossReturn w R ω)

/-- Functional definitional identity for `portfolioLogGrowth`. -/
lemma portfolioLogGrowth_def [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) :
    portfolioLogGrowth w R = fun ω ↦ Real.log (portfolioGrossReturn w R ω) := rfl

/-- Pointwise evaluation formula for `portfolioLogGrowth`. -/
@[grind =]
lemma portfolioLogGrowth_apply [Fintype ι] (w : ι → ℝ) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioLogGrowth w R ω = Real.log (portfolioGrossReturn w R ω) := rfl

/-- Exponentiating `portfolioLogGrowth w R ω` recovers `portfolioGrossReturn w R ω` whenever the
gross return is strictly positive. -/
@[grind =]
lemma exp_portfolioLogGrowth [Fintype ι] {w : ι → ℝ} {R : ι → Ω → ℝ} {ω : Ω}
    (hpos : 0 < portfolioGrossReturn w R ω) :
    Real.exp (portfolioLogGrowth w R ω) = portfolioGrossReturn w R ω := Real.exp_log hpos

/-- Point-mass evaluation of `ProbabilityTheory.portfolioLogGrowth` against a single-asset return
viewed on `Unit`. -/
lemma portfolioLogGrowth_single [Fintype ι] [DecidableEq ι] (i : ι) (R : ι → Ω → ℝ) (ω : Ω) :
    portfolioLogGrowth (Pi.single i 1) R ω =
      portfolioLogGrowth (Function.const Unit 1) (Function.const Unit (R i)) ω := by
  rw [portfolioLogGrowth, portfolioLogGrowth, portfolioGrossReturn_single]
  simp [portfolioGrossReturn]

/-- Bochner integrability of the pointwise logarithmic growth rate `portfolioLogGrowth w R` under
measure $P$. -/
def IntegrableLogGrowth [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : Prop := Integrable (portfolioLogGrowth w R) P

/-- Definitional characterization of `IntegrableLogGrowth`. -/
@[simp, grind =]
lemma integrableLogGrowth_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ} :
    IntegrableLogGrowth P R w ↔ Integrable (portfolioLogGrowth w R) P := Iff.rfl

/-- On any finite measurable singleton space with a finite measure, `IntegrableLogGrowth` holds
automatically for every portfolio $w$. -/
lemma integrableLogGrowth_of_finite [Fintype ι] [Finite Ω] {mΩ : MeasurableSpace Ω}
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (R : ι → Ω → ℝ) (w : ι → ℝ) :
    IntegrableLogGrowth P R w := Integrable.of_finite

/-- A weight vector $w : \iota \to \mathbb{R}$ belongs to the **log-admissible simplex domain**
$\Delta_+(\iota, R, P)$ if $w$ is a probability distribution (`ProbabilityTheory.IsProbDist w`),
its portfolio gross return is $P$-almost everywhere strictly positive, and its pointwise log-growth
is $P$-integrable (`ProbabilityTheory.IntegrableLogGrowth P R w`). -/
def IsAdmissibleKellyPortfolio [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : Prop :=
  IsProbDist w ∧ (∀ᵐ ω ∂P, 0 < portfolioGrossReturn w R ω) ∧ IntegrableLogGrowth P R w

/-- Definitional characterization of `IsAdmissibleKellyPortfolio`. -/
@[simp, grind =]
lemma isAdmissibleKellyPortfolio_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ} :
    IsAdmissibleKellyPortfolio P R w ↔
      IsProbDist w ∧ (∀ᵐ ω ∂P, 0 < portfolioGrossReturn w R ω) ∧ IntegrableLogGrowth P R w :=
  Iff.rfl

/-- When asset gross returns are $P$-almost everywhere strictly positive and `IntegrableLogGrowth`
holds across `IsProbDist`, the log-admissible domain coincides with `IsProbDist`. -/
theorem isAdmissibleKellyPortfolio_iff_isProbDist [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {w : ι → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    IsAdmissibleKellyPortfolio P R w ↔ IsProbDist w :=
  ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hw hRω, h_int w hw⟩⟩

/-- Expected logarithmic growth rate
$g(w) = \int_\Omega \log(\sum_{i \in \iota} w_i R_i(\omega))\,\mathrm{d}P(\omega)$ of a portfolio
$w : \iota \to \mathbb{R}$ under measure $P$ and gross return family $R$. -/
noncomputable def expectedLogGrowth [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) : ℝ := ∫ ω, portfolioLogGrowth w R ω ∂P

/-- Definitional integral formula for `expectedLogGrowth`. -/
lemma expectedLogGrowth_def [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (w : ι → ℝ) :
    expectedLogGrowth P R w = ∫ ω, portfolioLogGrowth w R ω ∂P := rfl

/-- Expected log-growth rate of a pure single-asset portfolio `Pi.single i 1`, coinciding with the
single-asset expected log-growth of `R i` on `Unit`. -/
lemma expectedLogGrowth_single [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (i : ι) :
    expectedLogGrowth P R (Pi.single i 1) =
      expectedLogGrowth P (Function.const Unit (R i)) (Function.const Unit 1) := by
  rw [expectedLogGrowth_def, expectedLogGrowth_def]
  simp_rw [portfolioLogGrowth_single]

/-- A portfolio $w^* : \iota \to \mathbb{R}$ is **log-optimal** (a **Kelly portfolio**) for gross
returns $R$ under measure $P$ if $w^*$ belongs to the log-admissible simplex domain
(`ProbabilityTheory.IsAdmissibleKellyPortfolio P R wStar`) and maximizes
`ProbabilityTheory.expectedLogGrowth P R` over all log-admissible portfolios $w$. -/
def IsLogOptimalPortfolio [Fintype ι] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (R : ι → Ω → ℝ) (wStar : ι → ℝ) : Prop :=
  IsAdmissibleKellyPortfolio P R wStar ∧
    ∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar

/-- Definitional characterization of `IsLogOptimalPortfolio`. -/
@[simp, grind =]
lemma isLogOptimalPortfolio_iff [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ} :
    IsLogOptimalPortfolio P R wStar ↔
      IsAdmissibleKellyPortfolio P R wStar ∧
        ∀ w, IsAdmissibleKellyPortfolio P R w →
          expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := Iff.rfl

/-- When asset gross returns are $P$-almost everywhere strictly positive and `IntegrableLogGrowth`
holds across `IsProbDist`, `ProbabilityTheory.IsLogOptimalPortfolio` coincides with maximizing
`ProbabilityTheory.expectedLogGrowth` over the full weight range of `Convexity.StdSimplex ℝ ι`. -/
lemma isLogOptimalPortfolio_iff_stdSimplex [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    IsLogOptimalPortfolio P R wStar ↔
      wStar ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights) ∧
        ∀ w ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights),
          expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := by
  have hiff : ∀ w, IsAdmissibleKellyPortfolio P R w ↔
      w ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights) := fun w ↦
    (isAdmissibleKellyPortfolio_iff_isProbDist hR_pos h_int).trans isProbDist_iff_mem_stdSimplex
  rw [isLogOptimalPortfolio_iff, hiff]
  exact and_congr_right' (forall_congr' fun w ↦ imp_congr_left (hiff w))

/-- Every log-optimal portfolio belongs to `ProbabilityTheory.IsAdmissibleKellyPortfolio P R`. -/
lemma IsLogOptimalPortfolio.isAdmissible [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) : IsAdmissibleKellyPortfolio P R wStar := h.1

/-- Every log-optimal portfolio belongs to `ProbabilityTheory.IsProbDist`. -/
lemma IsLogOptimalPortfolio.isProbDist [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) : IsProbDist wStar := h.1.1

/-- Every log-optimal portfolio belongs to the weight range of `Convexity.StdSimplex ℝ ι`. -/
lemma IsLogOptimalPortfolio.mem_stdSimplex [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) :
    wStar ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights) :=
  isProbDist_iff_mem_stdSimplex.mp h.1.1

/-- Any log-admissible portfolio $w$ has expected log-growth at most that of a log-optimal
portfolio $w^*$. -/
lemma IsLogOptimalPortfolio.expectedLogGrowth_le [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {R : ι → Ω → ℝ} {wStar w : ι → ℝ}
    (h : IsLogOptimalPortfolio P R wStar) (hw : IsAdmissibleKellyPortfolio P R w) :
    expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar := h.2 w hw

end PortfolioGrowth

/-! ### Concavity and the Bell–Cover–Kelly Kuhn–Tucker optimality theorem -/

section KuhnTucker
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Set equality identifying `{w : ι → ℝ | IsProbDist w}` with the weight-vector range of
`Convexity.StdSimplex ℝ ι`. -/
lemma setOf_isProbDist_eq_range_weights :
    {w : ι → ℝ | IsProbDist w} = Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights) :=
  Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex

/-- The set `{w : ι → ℝ | IsProbDist w}` of simplex portfolio weights is convex over `ℝ`. -/
theorem convex_setOf_isProbDist : Convex ℝ {w : ι → ℝ | IsProbDist w} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

/-- Convexity of the log-admissible simplex domain `{w : ι → ℝ | IsAdmissibleKellyPortfolio P R w}`
without assuming strict positivity of individual asset returns. -/
theorem convex_setOf_isAdmissibleKellyPortfolio {P : Measure Ω} {R : ι → Ω → ℝ} :
    Convex ℝ {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} := by
  intro w₀ hw₀ w₁ hw₁ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa [zero_smul, one_smul] using hw₁
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa [zero_smul, one_smul] using hw₀
  have hprob : IsProbDist (a • w₀ + b • w₁) := convex_setOf_isProbDist hw₀.1 hw₁.1 ha hb hab
  have hpos : ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (a • w₀ + b • w₁) R ω := by
    filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
    rw [portfolioGrossReturn_combo]; exact add_pos (mul_pos ha_pos h0) (mul_pos hb_pos h1)
  refine ⟨hprob, hpos, integrableLogGrowth_iff.mpr ?_⟩
  have h0_aem : AEMeasurable (portfolioGrossReturn w₀ R) P :=
    (Real.measurable_exp.comp_aemeasurable hw₀.2.2.aestronglyMeasurable.aemeasurable).congr
      (hw₀.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
  have h1_aem : AEMeasurable (portfolioGrossReturn w₁ R) P :=
    (Real.measurable_exp.comp_aemeasurable hw₁.2.2.aestronglyMeasurable.aemeasurable).congr
      (hw₁.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
  have hcomb_meas : AEStronglyMeasurable (portfolioLogGrowth (a • w₀ + b • w₁) R) P := by
    have hcombo_fn : portfolioGrossReturn (a • w₀ + b • w₁) R =
        fun ω ↦ a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω :=
      funext (portfolioGrossReturn_combo a b w₀ w₁ R)
    change AEStronglyMeasurable (fun ω ↦ Real.log (portfolioGrossReturn (a • w₀ + b • w₁) R ω)) P
    rw [hcombo_fn]; exact (Real.measurable_log.comp_aemeasurable
      ((h0_aem.const_mul a).add (h1_aem.const_mul b))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |portfolioLogGrowth w₀ R ω| + |portfolioLogGrowth w₁ R ω|) P :=
    hw₀.2.2.norm.add hw₁.2.2.norm
  refine hdom.mono' hcomb_meas ?_
  filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
  rw [Real.norm_eq_abs, portfolioLogGrowth, portfolioGrossReturn_combo]
  have hconc : a * Real.log (portfolioGrossReturn w₀ R ω) +
      b * Real.log (portfolioGrossReturn w₁ R ω) ≤
      Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr h1) ha hb hab
  have hupp : Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω) ≤
      max (Real.log (portfolioGrossReturn w₀ R ω)) (Real.log (portfolioGrossReturn w₁ R ω)) := by
    have hle_max : a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω ≤
        max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) := by
      calc a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω
          ≤ a * max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) +
              b * max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) := by
            rw [← add_mul, hab, one_mul]
    calc Real.log (a * portfolioGrossReturn w₀ R ω + b * portfolioGrossReturn w₁ R ω)
        ≤ Real.log (max (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω)) :=
          Real.log_le_log (add_pos (mul_pos ha_pos h0) (mul_pos hb_pos h1)) hle_max
      _ = max (Real.log (portfolioGrossReturn w₀ R ω))
            (Real.log (portfolioGrossReturn w₁ R ω)) := by
          rcases le_total (portfolioGrossReturn w₀ R ω) (portfolioGrossReturn w₁ R ω) with hle | hge
          · rw [max_eq_right hle, max_eq_right (Real.log_le_log h0 hle)]
          · rw [max_eq_left hge, max_eq_left (Real.log_le_log h1 hge)]
  dsimp only [portfolioLogGrowth]; rw [abs_le]
  refine ⟨?_, hupp.trans (max_le (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
      (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _)))⟩
  nlinarith [neg_abs_le (Real.log (portfolioGrossReturn w₀ R ω)),
    neg_abs_le (Real.log (portfolioGrossReturn w₁ R ω)),
    abs_nonneg (Real.log (portfolioGrossReturn w₀ R ω)),
    abs_nonneg (Real.log (portfolioGrossReturn w₁ R ω))]

/-- Concavity of `ProbabilityTheory.expectedLogGrowth P R` on the log-admissible simplex domain
`{w : ι → ℝ | IsAdmissibleKellyPortfolio P R w}` without assuming strict positivity of individual
asset returns. -/
theorem concaveOn_admissible_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ} :
    ConcaveOn ℝ {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} (expectedLogGrowth P R) := by
  refine ⟨convex_setOf_isAdmissibleKellyPortfolio, fun w₀ hw₀ w₁ hw₁ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [zero_smul, one_smul]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp [zero_smul, one_smul]
  have hcomb : IsAdmissibleKellyPortfolio P R (a • w₀ + b • w₁) :=
    convex_setOf_isAdmissibleKellyPortfolio hw₀ hw₁ ha hb hab
  have h_ae : (fun ω ↦ a * portfolioLogGrowth w₀ R ω + b * portfolioLogGrowth w₁ R ω) ≤ᵐ[P]
      portfolioLogGrowth (a • w₀ + b • w₁) R := by
    filter_upwards [hw₀.2.1, hw₁.2.1] with ω h0 h1
    dsimp only [portfolioLogGrowth]; rw [portfolioGrossReturn_combo]
    exact strictConcaveOn_log_Ioi.concaveOn.2 h0 h1 ha hb hab
  calc a • expectedLogGrowth P R w₀ + b • expectedLogGrowth P R w₁
      = ∫ ω, (a * portfolioLogGrowth w₀ R ω + b * portfolioLogGrowth w₁ R ω) ∂P := by
        rw [expectedLogGrowth, expectedLogGrowth, smul_eq_mul, smul_eq_mul,
          ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hw₀.2.2.const_mul a) (hw₁.2.2.const_mul b)]
    _ ≤ ∫ ω, portfolioLogGrowth (a • w₀ + b • w₁) R ω ∂P :=
        integral_mono_ae ((hw₀.2.2.const_mul a).add (hw₁.2.2.const_mul b)) hcomb.2.2 h_ae
    _ = expectedLogGrowth P R (a • w₀ + b • w₁) := rfl

/-- Concavity of the expected log-growth rate `ProbabilityTheory.expectedLogGrowth P R` on the
probability simplex `{w : ι → ℝ | IsProbDist w}` when asset gross returns are almost everywhere
strictly positive and portfolio log-returns are integrable across the simplex. -/
theorem concaveOn_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w, IsProbDist w → IntegrableLogGrowth P R w) :
    ConcaveOn ℝ {w : ι → ℝ | IsProbDist w} (expectedLogGrowth P R) := by
  have hset : {w : ι → ℝ | IsProbDist w} = {w : ι → ℝ | IsAdmissibleKellyPortfolio P R w} :=
    Set.ext fun _ ↦ (isAdmissibleKellyPortfolio_iff_isProbDist hR_pos h_int).symm
  rw [hset]; exact concaveOn_admissible_expectedLogGrowth

/-- Concavity of `ProbabilityTheory.expectedLogGrowth P R` on the standard simplex weight range
`Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights)`. -/
theorem concaveOn_stdSimplex_expectedLogGrowth {P : Measure Ω} {R : ι → Ω → ℝ}
    (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_int : ∀ w ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights),
      IntegrableLogGrowth P R w) :
    ConcaveOn ℝ (Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights))
      (expectedLogGrowth P R) := by
  rw [← setOf_isProbDist_eq_range_weights]
  exact concaveOn_expectedLogGrowth hR_pos fun w hw ↦
    h_int w (isProbDist_iff_mem_stdSimplex.mp hw)

/-- Fundamental log-growth upper bound on the log-admissible domain $\Delta_+(\iota, R, P)$: for any
two log-admissible portfolios $w, w^*$,
$g(w) - g(w^*) \le \sum_i w_i \int_\Omega (R_i / G(w^*))\,\mathrm{d}P - 1$ under a probability
measure $P$. -/
theorem admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {w wStar : ι → ℝ}
    (hw : IsAdmissibleKellyPortfolio P R w) (hwStar : IsAdmissibleKellyPortfolio P R wStar)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    expectedLogGrowth P R w - expectedLogGrowth P R wStar ≤
      (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 := by
  have h_ae : (fun ω ↦ portfolioLogGrowth w R ω - portfolioLogGrowth wStar R ω) ≤ᵐ[P]
      fun ω ↦ (∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) - 1 := by
    filter_upwards [hw.2.1, hwStar.2.1] with ω hw_pos hws_pos
    dsimp only [portfolioLogGrowth]; rw [← Real.log_div hw_pos.ne' hws_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hw_pos hws_pos)).trans_eq ?_
    rw [portfolioGrossReturn_apply w R ω, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  have h_sum_int : Integrable (fun ω ↦ ∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (h_div i).const_mul (w i)
  calc expectedLogGrowth P R w - expectedLogGrowth P R wStar
      = ∫ ω, (portfolioLogGrowth w R ω - portfolioLogGrowth wStar R ω) ∂P := by
        rw [expectedLogGrowth, expectedLogGrowth, ← integral_sub hw.2.2 hwStar.2.2]
    _ ≤ ∫ ω, ((∑ i, w i * (R i ω / portfolioGrossReturn wStar R ω)) - 1) ∂P :=
        integral_mono_ae (hw.2.2.sub hwStar.2.2) (h_sum_int.sub (integrable_const 1)) h_ae
    _ = (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 := by
        rw [integral_sub h_sum_int (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, mul_one,
          integral_finsetSum Finset.univ fun i _ ↦ (h_div i).const_mul (w i)]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _

/-- Fundamental log-growth upper bound: for any two simplex portfolios $w, w^*$,
$g(w) - g(w^*) \le \sum_i w_i \int_\Omega (R_i / G(w^*))\,\mathrm{d}P - 1$ under a probability
measure $P$. -/
theorem expectedLogGrowth_sub_le_integral_div_sub_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {w wStar : ι → ℝ}
    (hw : IsProbDist w) (hwStar : IsProbDist wStar) (hR_pos : ∀ᵐ ω ∂P, ∀ i, 0 < R i ω)
    (h_log_w : IntegrableLogGrowth P R w) (h_log_wStar : IntegrableLogGrowth P R wStar)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    expectedLogGrowth P R w - expectedLogGrowth P R wStar ≤
      (∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P) - 1 :=
  admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    ⟨hw, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hw hRω, h_log_w⟩
    ⟨hwStar, hR_pos.mono fun _ hRω ↦ portfolioGrossReturn_pos hwStar hRω, h_log_wStar⟩ h_div

private noncomputable def secantLogDiff (x y t : ℝ) : ℝ :=
  (Real.log ((1 - t) * y + t * x) - Real.log y) / t

private lemma log_secant_bounds {x y t : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (x / y - 1) / (1 + t * (x / y - 1)) ≤ secantLogDiff x y t ∧
      secantLogDiff x y t ≤ x / y - 1 := by
  let u : ℝ := x / y - 1
  have h1t_pos : 0 < 1 - t := by linarith
  have hz_pos : 0 < (1 - t) * y + t * x :=
    add_pos_of_pos_of_nonneg (mul_pos h1t_pos hy) (mul_nonneg ht0.le hx)
  have hratio : ((1 - t) * y + t * x) / y = 1 + t * u := by
    dsimp [u]
    field_simp [hy.ne']; ring
  have hlog : Real.log ((1 - t) * y + t * x) - Real.log y = Real.log (1 + t * u) := by
    rw [← Real.log_div hz_pos.ne' hy.ne', hratio]
  have hpos : 0 < 1 + t * u := hratio ▸ div_pos hz_pos hy
  refine ⟨?_, ?_⟩
  · rw [secantLogDiff, hlog, le_div_iff₀ ht0]
    have h_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h_inv
    have h_eq : 1 - (1 + t * u)⁻¹ = t * (u / (1 + t * u)) := by
      field_simp [hpos.ne']; ring
    dsimp [u] at h_inv h_eq ⊢; linarith
  · rw [secantLogDiff, hlog, div_le_iff₀ ht0]
    have h_le := Real.log_le_sub_one_of_pos hpos
    dsimp [u] at h_le ⊢; linarith

private lemma abs_log_secant_le {x y t : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |secantLogDiff x y t| ≤ 2 * (x / y) + 2 := by
  obtain ⟨hlow_s, hupp⟩ := log_secant_bounds hy hx ht0 ht1
  have h1t : 1 / 2 ≤ 1 - t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hxy : 0 ≤ x / y := div_nonneg hx hy.le
  have h_denom : 1 - t ≤ 1 + t * (x / y - 1) := by nlinarith
  have h_pos : 0 < 1 + t * (x / y - 1) := lt_of_lt_of_le h1t_pos h_denom
  have hlow : -(2 : ℝ) ≤ (x / y - 1) / (1 + t * (x / y - 1)) := by
    rw [le_div_iff₀ h_pos]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_secant {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ secantLogDiff x y (1 / ((n : ℝ) + 2)))
      atTop (𝓝 (x / y - 1)) := by
  have ht_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h_den : Tendsto (fun n : ℕ ↦ 1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (ht_zero.mul (tendsto_const_nhds (x := x / y - 1)))
  have h_lim_lower :
      Tendsto (fun n : ℕ ↦ (x / y - 1) / (1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)))
        atTop (𝓝 (x / y - 1)) := by
    have h := Tendsto.div (tendsto_const_nhds (x := x / y - 1)) h_den one_ne_zero
    rwa [div_one] at h
  have hb : ∀ n : ℕ,
      (x / y - 1) / (1 + (1 / ((n : ℝ) + 2)) * (x / y - 1)) ≤
          secantLogDiff x y (1 / ((n : ℝ) + 2)) ∧
        secantLogDiff x y (1 / ((n : ℝ) + 2)) ≤ x / y - 1 := by
    intro n
    refine log_secant_bounds hy hx (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lim_lower tendsto_const_nhds
    (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)

/-- **Bell–Cover–Kelly Kuhn–Tucker Optimality Theorem on the Log-Admissible Domain**: for any
log-admissible portfolio $w^* \in \Delta_+(\iota, R, P)$, $P$-almost everywhere nonnegative asset
returns $R_i \ge 0$, and integrable return ratios $R_i / G(w^*)$ under a probability measure $P$,
$w^*$ maximizes `expectedLogGrowth P R` over `IsAdmissibleKellyPortfolio P R` if and only if
$\int_\Omega (R_i(\omega) / G(w^*, \omega))\,\mathrm{d}P(\omega) \le 1$ for every $i \in \iota$. -/
theorem admissible_expectedLogGrowth_le_iff_integral_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    (∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar) ↔
      ∀ i, ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
  refine ⟨fun hopt i ↦ ?_, fun hkt w hw ↦ ?_⟩
  · classical
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp only [t]; positivity
    have ht_half : ∀ n, t n ≤ 1 / 2 := fun n ↦ by
      dsimp only [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    let wn : ℕ → ι → ℝ := fun n ↦ (1 - t n) • wStar + t n • Pi.single i 1
    have hwn_prob : ∀ n, IsProbDist (wn n) := fun n ↦
      convex_setOf_isProbDist hwStar.1 (isProbDist_pi_single i)
        (sub_nonneg.mpr ((ht_half n).trans (by norm_num))) (ht_pos n).le (by ring)
    have hG_aem : AEMeasurable (portfolioGrossReturn wStar R) P :=
      (Real.measurable_exp.comp_aemeasurable hwStar.2.2.aestronglyMeasurable.aemeasurable).congr
        (hwStar.2.1.mono fun ω hω ↦ exp_portfolioLogGrowth hω)
    have hRi_aem : AEMeasurable (R i) P :=
      ((h_div i).aestronglyMeasurable.aemeasurable.mul hG_aem).congr
        (hwStar.2.1.mono fun ω hω ↦ div_mul_cancel₀ _ hω.ne')
    let F : ℕ → Ω → ℝ := fun n ω ↦
      (portfolioLogGrowth (wn n) R ω - portfolioLogGrowth wStar R ω) / t n
    let f : Ω → ℝ := fun ω ↦ R i ω / portfolioGrossReturn wStar R ω - 1
    let bound : Ω → ℝ := fun ω ↦ 2 * (R i ω / portfolioGrossReturn wStar R ω) + 2
    have hbound_int : Integrable bound P := ((h_div i).const_mul 2).add (integrable_const 2)
    have hF_eq : ∀ n ω, F n ω = secantLogDiff (R i ω) (portfolioGrossReturn wStar R ω) (t n) := by
      intro n ω; dsimp only [F, wn, portfolioLogGrowth, secantLogDiff]
      rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
    have hF_le_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ bound ω := fun n ↦ by
      filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
      rw [Real.norm_eq_abs, hF_eq]; exact abs_log_secant_le hGω hRω (ht_pos n) (ht_half n)
    have hwn_adm : ∀ n, IsAdmissibleKellyPortfolio P R (wn n) := fun n ↦ by
      have hpos_n : ∀ᵐ ω ∂P, 0 < portfolioGrossReturn (wn n) R ω := by
        filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
        dsimp only [wn]; rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht_half n]) hGω)
          (mul_nonneg (ht_pos n).le hRω)
      have hmeas_n : AEMeasurable (portfolioLogGrowth (wn n) R) P := by
        have hcomb : portfolioGrossReturn (wn n) R =
            fun ω ↦ (1 - t n) * portfolioGrossReturn wStar R ω + t n * R i ω := by
          ext ω; dsimp only [wn]; rw [portfolioGrossReturn_combo, portfolioGrossReturn_single]
        change AEMeasurable (fun ω ↦ Real.log (portfolioGrossReturn (wn n) R ω)) P
        rw [hcomb]; exact Real.measurable_log.comp_aemeasurable
          ((hG_aem.const_mul (1 - t n)).add (hRi_aem.const_mul (t n)))
      have hF_meas : AEStronglyMeasurable (F n) P :=
        ((hmeas_n.sub hwStar.2.2.aestronglyMeasurable.aemeasurable).div_const
          (t n)).aestronglyMeasurable
      have hF_int_n : Integrable (F n) P := hbound_int.mono' hF_meas (hF_le_bound n)
      refine ⟨hwn_prob n, hpos_n, integrableLogGrowth_iff.mpr ?_⟩
      have heq_fn : portfolioLogGrowth (wn n) R =
          fun ω ↦ portfolioLogGrowth wStar R ω + t n * F n ω := by
        ext ω; dsimp only [F]; rw [mul_div_cancel₀ _ (ht_pos n).ne', add_sub_cancel]
      rw [heq_fn]; exact hwStar.2.2.add (hF_int_n.const_mul (t n))
    have hF_int : ∀ n, Integrable (F n) P := fun n ↦
      (((hwn_adm n).2.2).sub hwStar.2.2).div_const (t n)
    have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (f ω)) := by
      filter_upwards [hwStar.2.1, hR_nonneg i] with ω hGω hRω
      simp_rw [hF_eq]; exact tendsto_log_secant hGω hRω
    have h_lim := tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hF_int n).aestronglyMeasurable) hbound_int hF_le_bound hF_tendsto
    have h_nonpos : ∀ n, ∫ ω, F n ω ∂P ≤ 0 := fun n ↦ by
      dsimp only [F]; rw [integral_div, integral_sub (hwn_adm n).2.2 hwStar.2.2]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hopt (wn n) (hwn_adm n))) (ht_pos n).le
    have h_int_f_le : ∫ ω, f ω ∂P ≤ 0 := le_of_tendsto h_lim (Eventually.of_forall h_nonpos)
    dsimp only [f] at h_int_f_le
    rw [integral_sub (h_div i) (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h_int_f_le; linarith
  · have h_sub := admissible_expectedLogGrowth_sub_le_integral_div_sub_one hw hwStar h_div
    have h_sum_le : ∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
      calc ∑ i, w i * ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P
          ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hkt i) (hw.1.nonneg i)
        _ = 1 := by simp [hw.1.sum_eq_one]
    linarith

/-- **Active-asset Kuhn–Tucker equality on the log-admissible domain**: if
$w^* \in \Delta_+(\iota, R, P)$ is log-optimal over `IsAdmissibleKellyPortfolio P R` and assigns
positive weight $w^*_i > 0$, then $\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$. -/
theorem admissible_integral_div_eq_one_of_pos
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ j, 0 ≤ᵐ[P] R j)
    (h_div : ∀ j, Integrable (fun ω ↦ R j ω / portfolioGrossReturn wStar R ω) P)
    (hopt : ∀ w, IsAdmissibleKellyPortfolio P R w →
      expectedLogGrowth P R w ≤ expectedLogGrowth P R wStar) {i : ι} (hi : 0 < wStar i) :
    ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P = 1 := by
  have hkt := (admissible_expectedLogGrowth_le_iff_integral_div_le_one hwStar hR_nonneg h_div).mp
    hopt
  have h_weighted_sum : ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P = 1 := by
    have h_ae : (fun ω ↦ ∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hwStar.2.1] with ω hG_pos
      calc ∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)
          = (∑ j, wStar j * R j ω) / portfolioGrossReturn wStar R ω := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
        _ = 1 := div_self hG_pos.ne'
    calc ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P
        = ∫ ω, (∑ j, wStar j * (R j ω / portfolioGrossReturn wStar R ω)) ∂P := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ (h_div j).const_mul (wStar j)]
          exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul (wStar j) _).symm
      _ = ∫ _, (1 : ℝ) ∂P := integral_congr_ae h_ae
      _ = 1 := by simp
  have h_diff_zero :
      ∑ j, wStar j * (1 - ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P) = 0 := by
    calc ∑ j, wStar j * (1 - ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P)
        = ∑ j, wStar j - ∑ j, wStar j * ∫ ω, R j ω / portfolioGrossReturn wStar R ω ∂P := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hwStar.1.sum_eq_one, h_weighted_sum]
      _ = 0 := sub_self 1
  have h_each_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hwStar.1.nonneg j) (sub_nonneg.mpr (hkt j))).mp h_diff_zero i (Finset.mem_univ i)
  linarith [(mul_eq_zero.mp h_each_zero).resolve_left hi.ne']

/-- **Bell–Cover–Kelly Kuhn–Tucker Optimality Theorem**: for a log-admissible portfolio
$w^* \in \Delta_+(\iota, R, P)$, $P$-almost everywhere nonnegative asset gross returns $R_i \ge 0$,
and integrable return ratios $R_i / G(w^*)$ under a probability measure $P$, $w^*$ is log-optimal
(`ProbabilityTheory.IsLogOptimalPortfolio P R wStar`) if and only if
$\int_\Omega (R_i(\omega) / G(w^*, \omega))\,\mathrm{d}P(\omega) \le 1$ for every asset
$i \in \iota$. -/
theorem isLogOptimalPortfolio_iff_integral_div_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hwStar : IsAdmissibleKellyPortfolio P R wStar) (hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i)
    (h_div : ∀ i, Integrable (fun ω ↦ R i ω / portfolioGrossReturn wStar R ω) P) :
    IsLogOptimalPortfolio P R wStar ↔
      ∀ i, ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P ≤ 1 := by
  rw [isLogOptimalPortfolio_iff, and_iff_right hwStar]
  exact admissible_expectedLogGrowth_le_iff_integral_div_le_one hwStar hR_nonneg h_div

/-- **Active-asset Kuhn–Tucker equality**: if $w^*$ is a log-optimal portfolio under $P$-almost
everywhere nonnegative asset returns $R_j \ge 0$ with integrable return ratios $R_j / G(w^*)$ and
assigns strictly positive weight $w^*_i > 0$ to asset $i$, then
$\int_\Omega (R_i / G(w^*))\,\mathrm{d}P = 1$. -/
theorem IsLogOptimalPortfolio.integral_div_eq_one_of_pos
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → Ω → ℝ} {wStar : ι → ℝ}
    (hopt : IsLogOptimalPortfolio P R wStar) (hR_nonneg : ∀ j, 0 ≤ᵐ[P] R j)
    (h_div : ∀ j, Integrable (fun ω ↦ R j ω / portfolioGrossReturn wStar R ω) P)
    {i : ι} (hi : 0 < wStar i) :
    ∫ ω, R i ω / portfolioGrossReturn wStar R ω ∂P = 1 :=
  admissible_integral_div_eq_one_of_pos hopt.isAdmissible hR_nonneg h_div hopt.2 hi

end KuhnTucker

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure := by
  constructor
  simp only [fairCoinBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]

/-- Positive `[Nontrivial]` witness for `IntegrableLogGrowth` on `Bool` under the fair-coin
measure. -/
theorem exists_nontrivial_integrableLogGrowth :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsProbDist w ∧ IntegrableLogGrowth P R w := by
  let _ : IsProbabilityMeasure fairCoinBoolMeasure := isProbabilityMeasure_fairCoinBoolMeasure
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 1 / 2) else 1
  let w : Bool → ℝ := fun _ ↦ 1 / 2
  exact ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩,
    integrableLogGrowth_of_finite R w⟩

/-- Negative `[Nontrivial]` witness for `IntegrableLogGrowth` on `ℕ`: under the geometric
probability measure `∑' n, (1 / 2) ^ (n + 1) • δ_n` and strictly positive gross returns
`R () n = exp (2 ^ (n + 1))`, the log-growth `2 ^ (n + 1)` has infinite expectation and fails
`IntegrableLogGrowth`. -/
theorem exists_nontrivial_not_integrableLogGrowth :
    ∃ (P : Measure ℕ) (R : Unit → ℕ → ℝ) (w : Unit → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial ℕ ∧ IsProbDist w ∧
        (∀ n, 0 < portfolioGrossReturn w R n) ∧ ¬ IntegrableLogGrowth P R w := by
  let P : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let R : Unit → ℕ → ℝ := fun _ n ↦ Real.exp ((2 : ℝ) ^ (n + 1))
  let w : Unit → ℝ := fun _ ↦ 1
  have hG : ∀ n : ℕ, portfolioGrossReturn w R n = Real.exp ((2 : ℝ) ^ (n + 1)) := fun n ↦ by
    simp [portfolioGrossReturn_apply, w, R]
  refine ⟨P, R, w, hP_prob, inferInstance,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩,
    fun n ↦ by rw [hG n]; exact Real.exp_pos _, fun hint ↦ ?_⟩
  rw [integrableLogGrowth_iff] at hint
  have hlt : ∫⁻ n, ‖portfolioLogGrowth w R n‖ₑ ∂P < ⊤ := hint.2
  have htop : ∫⁻ n, ‖portfolioLogGrowth w R n‖ₑ ∂P = ⊤ := by
    rw [lintegral_sum_measure]
    have hterm : ∀ n : ℕ,
        ∫⁻ x, ‖portfolioLogGrowth w R x‖ₑ ∂(((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n) = 1 := by
      intro n
      rw [lintegral_smul_measure, lintegral_dirac, portfolioLogGrowth_apply, hG n, Real.log_exp]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
      rw [Real.eNorm_eq_ofReal hpos, smul_eq_mul, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        one_pow]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact hlt.ne htop

/-- Positive `[Nontrivial]` witness for `IsAdmissibleKellyPortfolio` on `Bool` under the fair-coin
measure. -/
theorem exists_nontrivial_isAdmissibleKellyPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsAdmissibleKellyPortfolio P R w := by
  let _ : IsProbabilityMeasure fairCoinBoolMeasure := isProbabilityMeasure_fairCoinBoolMeasure
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 1 / 2) else 1
  let w : Bool → ℝ := fun _ ↦ 1 / 2
  have hw : IsProbDist w := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w], by simp [w]⟩
  refine ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isAdmissibleKellyPortfolio_iff.mpr
      ⟨hw, ae_of_all fairCoinBoolMeasure fun ω ↦ portfolioGrossReturn_pos hw fun j ↦ ?_,
        integrableLogGrowth_of_finite R w⟩⟩
  cases j <;> cases ω <;> norm_num [R]

/-- Negative `[Nontrivial]` witness for `IsAdmissibleKellyPortfolio` on `Bool`: putting full weight
on a risky asset that goes bankrupt (`R true false = 0`) on an event of positive probability
satisfies `IsProbDist` yet fails `IsAdmissibleKellyPortfolio`. -/
theorem exists_nontrivial_not_isAdmissibleKellyPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsProbDist w ∧
        ¬ IsAdmissibleKellyPortfolio P R w := by
  let R : Bool → Bool → ℝ := fun j ω ↦ if j then (if ω then 2 else 0) else 1
  let w : Bool → ℝ := fun j ↦ if j then 1 else 0
  refine ⟨fairCoinBoolMeasure, R, w, isProbabilityMeasure_fairCoinBoolMeasure, inferInstance,
    isProbDist_iff.mpr ⟨fun j ↦ by cases j <;> norm_num [w], by simp [w]⟩, fun hadm ↦ ?_⟩
  have hae := (isAdmissibleKellyPortfolio_iff.mp hadm).2.1
  have hP_false : fairCoinBoolMeasure {false} ≠ 0 := by
    simp [fairCoinBoolMeasure]
  refine hP_false (measure_mono_null (Set.singleton_subset_iff.mpr ?_) (ae_iff.mp hae))
  change ¬ 0 < portfolioGrossReturn w R false
  simp [portfolioGrossReturn_apply, w, R]

end Witnesses

end ProbabilityTheory
