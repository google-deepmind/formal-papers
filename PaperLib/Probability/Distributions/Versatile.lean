module

public import PaperLib.Probability.Cdf.Basic

/-!
# Three-Parameter Versatile Cumulative Distribution and Quantile Functions

This module develops the three-parameter Versatile probability distribution on `ℝ` (Zhang, Sun,
Gao et al., 2013), a flexible location–scale–shape generalization of the logistic distribution
parameterized by a rate/steepness parameter `a > 0`, a shape parameter `b > 0`, and a location
parameter `c ∈ ℝ`:

1. **Cumulative distribution function (`versatileCdf`)**: defined on `ℝ` by
   `F_{a,b,c}(x) = (1 + exp(-a (x - c)))^{-b}`, together with positivity and unit-interval bounds,
   evaluation at the location center `c`, the location–scale reduction
   `F_{a,b,c}(x) = F_{1,b,0}(a (x - c))`, global continuity, strict monotonicity on `ℝ`,
   asymptotic limits `0` at `-∞` and `1` at `+∞`, and the `ProbabilityTheory.IsCdf`
   characterization `isCdf_versatileCdf`.
2. **Closed-form quantile function (`versatileQuantile`) and generalized inverse**: defined on
   `(0, 1)` by `Q_{a,b,c}(u) = c - log(u^{-1/b} - 1) / a`, with exact two-sided inverse identities
   `F_{a,b,c}(Q_{a,b,c}(u)) = u` and `Q_{a,b,c}(F_{a,b,c}(x)) = x`, identification with the
   functional generalized inverses `genInvCdf`, `upperInvCdf`, and `levelLowerInvCdf`, strict
   monotonicity on `(0, 1)`, and antitonicity of the upper-tail quantile `ε ↦ Q_{a,b,c}(1 - ε)`
   on `(0, 1)`.

## Main declarations

* `ProbabilityTheory.versatileCdf`, `ProbabilityTheory.versatileCdf_def`,
  `ProbabilityTheory.versatileCdf_apply`: three-parameter Versatile cumulative distribution
  function.
* `ProbabilityTheory.versatileCdf_pos`, `ProbabilityTheory.versatileCdf_nonneg`,
  `ProbabilityTheory.versatileCdf_lt_one`, `ProbabilityTheory.versatileCdf_le_one`,
  `ProbabilityTheory.versatileCdf_mem_Ioo`, `ProbabilityTheory.versatileCdf_mem_Icc`,
  `ProbabilityTheory.versatileCdf_self`, `ProbabilityTheory.versatileCdf_eq_standard`:
  positivity, unit-interval bounds, central value, and location–scale reduction.
* `ProbabilityTheory.continuous_versatileCdf`, `ProbabilityTheory.strictMono_versatileCdf`,
  `ProbabilityTheory.monotone_versatileCdf`, `ProbabilityTheory.tendsto_versatileCdf_atBot`,
  `ProbabilityTheory.tendsto_versatileCdf_atTop`, `ProbabilityTheory.isCdf_versatileCdf`,
  `ProbabilityTheory.exists_isCdf_versatileCdf`: regularity, strict monotonicity, boundary
  limits, `ProbabilityTheory.IsCdf` characterization, and parameter existence.
* `ProbabilityTheory.versatileQuantile`, `ProbabilityTheory.versatileQuantile_def`,
  `ProbabilityTheory.versatileQuantile_apply`, `ProbabilityTheory.versatileCdf_versatileQuantile`,
  `ProbabilityTheory.versatileQuantile_versatileCdf`, `ProbabilityTheory.genInvCdf_versatileCdf`,
  `ProbabilityTheory.upperInvCdf_versatileCdf`, `ProbabilityTheory.levelLowerInvCdf_versatileCdf`,
  `ProbabilityTheory.strictMonoOn_versatileQuantile`,
  `ProbabilityTheory.strictAntiOn_versatileQuantile_one_sub`,
  `ProbabilityTheory.antitoneOn_versatileQuantile_one_sub`: closed-form quantile function,
  exact two-sided inverse identities, generalized inverse bridges, and monotonicity on `(0, 1)`.

## References

* Ning Qi, Bolun Xu, *Locational Energy Storage Bid Bounds for Facilitating Social Welfare
  Convergence*, arXiv:2502.18598 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Three-parameter Versatile cumulative distribution function -/

section VersatileCdf

/-- Cumulative distribution function `(1 + exp (-a * (x - c))) ^ (-b)` of the three-parameter
Versatile distribution with steepness `a`, shape `b`, and location `c`. -/
noncomputable def versatileCdf (a b c x : ℝ) : ℝ :=
  (1 + Real.exp (-a * (x - c))) ^ (-b)

/-- Function-level unfolding of `ProbabilityTheory.versatileCdf`. -/
theorem versatileCdf_def (a b c : ℝ) :
    versatileCdf a b c = fun x ↦ (1 + Real.exp (-a * (x - c))) ^ (-b) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.versatileCdf`. -/
theorem versatileCdf_apply (a b c x : ℝ) :
    versatileCdf a b c x = (1 + Real.exp (-a * (x - c))) ^ (-b) :=
  (rfl)

private lemma one_lt_one_add_exp (y : ℝ) : 1 < 1 + Real.exp y :=
  lt_add_of_pos_right 1 (Real.exp_pos y)

private lemma one_add_exp_pos (y : ℝ) : 0 < 1 + Real.exp y :=
  zero_lt_one.trans (one_lt_one_add_exp y)

/-- The three-parameter Versatile cumulative distribution function is strictly positive everywhere
on `ℝ` for all parameters `a, b, c : ℝ`. -/
theorem versatileCdf_pos (a b c x : ℝ) : 0 < versatileCdf a b c x := by
  rw [versatileCdf_apply]
  exact Real.rpow_pos_of_pos (one_add_exp_pos _) _

/-- The three-parameter Versatile cumulative distribution function is nonnegative everywhere on `ℝ`
for all parameters `a, b, c : ℝ`. -/
theorem versatileCdf_nonneg (a b c x : ℝ) : 0 ≤ versatileCdf a b c x :=
  (versatileCdf_pos a b c x).le

/-- When `0 < b`, the three-parameter Versatile cumulative distribution function is strictly less
than `1` everywhere on `ℝ`. -/
theorem versatileCdf_lt_one {a b c x : ℝ} (hb : 0 < b) : versatileCdf a b c x < 1 := by
  rw [versatileCdf_apply]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_one_add_exp _) (neg_lt_zero.mpr hb)

/-- When `0 < b`, the three-parameter Versatile cumulative distribution function is bounded above
by `1` everywhere on `ℝ`. -/
theorem versatileCdf_le_one {a b c x : ℝ} (hb : 0 < b) : versatileCdf a b c x ≤ 1 :=
  (versatileCdf_lt_one hb).le

/-- When `0 < b`, `versatileCdf a b c x` lies in the open unit interval `Set.Ioo 0 1` for every
`x : ℝ`. -/
theorem versatileCdf_mem_Ioo {a b c x : ℝ} (hb : 0 < b) : versatileCdf a b c x ∈ Set.Ioo 0 1 :=
  ⟨versatileCdf_pos a b c x, versatileCdf_lt_one hb⟩

/-- When `0 < b`, `versatileCdf a b c x` lies in the closed unit interval `Set.Icc 0 1` for every
`x : ℝ`. -/
theorem versatileCdf_mem_Icc {a b c x : ℝ} (hb : 0 < b) : versatileCdf a b c x ∈ Set.Icc 0 1 :=
  ⟨versatileCdf_nonneg a b c x, versatileCdf_le_one hb⟩

/-- Evaluation of `ProbabilityTheory.versatileCdf` at the location parameter `x = c`. -/
theorem versatileCdf_self (a b c : ℝ) : versatileCdf a b c c = (2 : ℝ) ^ (-b) := by
  rw [versatileCdf_apply, sub_self, mul_zero, Real.exp_zero]
  norm_num

/-- Location–scale reduction identity expressing `versatileCdf a b c x` in terms of the standardized
shape-only cumulative distribution function `versatileCdf 1 b 0`. -/
theorem versatileCdf_eq_standard (a b c x : ℝ) :
    versatileCdf a b c x = versatileCdf 1 b 0 (a * (x - c)) := by
  simp only [versatileCdf_apply, sub_zero, neg_mul, one_mul]

/-- The three-parameter Versatile cumulative distribution function is continuous on `ℝ` for all
parameters `a, b, c : ℝ`. -/
theorem continuous_versatileCdf (a b c : ℝ) : Continuous (versatileCdf a b c) := by
  rw [versatileCdf_def]
  refine Continuous.rpow_const ?_ fun x ↦ Or.inl (one_add_exp_pos _).ne'
  fun_prop

/-- When `0 < a` and `0 < b`, `ProbabilityTheory.versatileCdf a b c` is strictly increasing on
`ℝ`. -/
theorem strictMono_versatileCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (versatileCdf a b c) := by
  intro x y hxy
  rw [versatileCdf_apply, versatileCdf_apply]
  have harg : -a * (y - c) < -a * (x - c) :=
    mul_lt_mul_of_neg_left (sub_lt_sub_right hxy c) (neg_lt_zero.mpr ha)
  have hexp : 1 + Real.exp (-a * (y - c)) < 1 + Real.exp (-a * (x - c)) :=
    add_lt_add_right (Real.exp_lt_exp.mpr harg) 1
  exact Real.rpow_lt_rpow_of_neg (one_add_exp_pos _) hexp (neg_lt_zero.mpr hb)

/-- When `0 < a` and `0 < b`, `ProbabilityTheory.versatileCdf a b c` is monotone non-decreasing on
`ℝ`. -/
theorem monotone_versatileCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (versatileCdf a b c) :=
  (strictMono_versatileCdf ha hb).monotone

/-- When `0 < a` and `0 < b`, `ProbabilityTheory.versatileCdf a b c x` converges to `0` as
`x → -∞`. -/
theorem tendsto_versatileCdf_atBot {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (versatileCdf a b c) Filter.atBot (nhds 0) := by
  rw [versatileCdf_def]
  have hsub : Tendsto (fun x : ℝ ↦ x - c) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-c) tendsto_id
  have hmul : Tendsto (fun x : ℝ ↦ -a * (x - c)) atBot atTop :=
    Filter.Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr ha) hsub
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-a * (x - c))) atBot atTop :=
    Real.tendsto_exp_atTop.comp hmul
  have hbase : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-a * (x - c))) atBot atTop :=
    tendsto_atTop_add_const_left atBot (1 : ℝ) hexp
  exact (tendsto_rpow_neg_atTop hb).comp hbase

/-- When `0 < a` and `0 < b`, `ProbabilityTheory.versatileCdf a b c x` converges to `1` as
`x → +∞`. -/
theorem tendsto_versatileCdf_atTop {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (versatileCdf a b c) Filter.atTop (nhds 1) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - c) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-c) tendsto_id
  have hmul : Tendsto (fun x : ℝ ↦ -a * (x - c)) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsub
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-a * (x - c))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hbase : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-a * (x - c))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hrpow : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-a * (x - c))) ^ b) atTop (nhds ((1 : ℝ) ^ b)) :=
    (Real.continuous_rpow_const hb.le).continuousAt.tendsto.comp hbase
  rw [Real.one_rpow] at hrpow
  have hinv := hrpow.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun x ↦ ?_
  rw [versatileCdf_apply, Real.rpow_neg (one_add_exp_pos _).le]

/-- For `0 < a` and `0 < b`, `ProbabilityTheory.versatileCdf a b c` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_versatileCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCdf (versatileCdf a b c) where
  monotone := monotone_versatileCdf ha hb
  continuousWithinAt_Ici _ := (continuous_versatileCdf a b c).continuousWithinAt
  tendsto_atBot := tendsto_versatileCdf_atBot ha hb
  tendsto_atTop := tendsto_versatileCdf_atTop ha hb

/-- Existence of parameters `(a, b, c)` with `0 < a` and `0 < b` such that
`ProbabilityTheory.versatileCdf a b c` satisfies `ProbabilityTheory.IsCdf`
(attained at `a = 1`, `b = 1`, `c = 0`). -/
theorem exists_isCdf_versatileCdf :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ IsCdf (versatileCdf a b c) :=
  ⟨1, 1, 0, zero_lt_one, zero_lt_one, isCdf_versatileCdf zero_lt_one zero_lt_one⟩

end VersatileCdf

/-! ### Closed-form Versatile quantile function and generalized inverse -/

section VersatileQuantile

/-- Closed-form quantile function `c - Real.log (u ^ (-1 / b) - 1) / a` of the three-parameter
Versatile distribution for `u ∈ (0, 1)`. -/
noncomputable def versatileQuantile (a b c u : ℝ) : ℝ :=
  c - Real.log (u ^ (-1 / b) - 1) / a

/-- Function-level unfolding of `ProbabilityTheory.versatileQuantile`. -/
theorem versatileQuantile_def (a b c : ℝ) :
    versatileQuantile a b c = fun u ↦ c - Real.log (u ^ (-1 / b) - 1) / a :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.versatileQuantile`. -/
theorem versatileQuantile_apply (a b c u : ℝ) :
    versatileQuantile a b c u = c - Real.log (u ^ (-1 / b) - 1) / a :=
  (rfl)

/-- Right-inverse identity: for `0 < a`, `0 < b`, and `u ∈ (0, 1)`,
`versatileCdf a b c (versatileQuantile a b c u) = u`. -/
theorem versatileCdf_versatileQuantile {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    versatileCdf a b c (versatileQuantile a b c u) = u := by
  rw [versatileCdf_apply, versatileQuantile_apply]
  have harg : -a * (c - Real.log (u ^ (-1 / b) - 1) / a - c) = Real.log (u ^ (-1 / b) - 1) := by
    have hsub : c - Real.log (u ^ (-1 / b) - 1) / a - c = -(Real.log (u ^ (-1 / b) - 1) / a) := by
      ring
    rw [hsub, neg_mul_neg, mul_div_cancel₀ _ ha.ne']
  have hexp_neg : -1 / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hb
  have hone_lt : 1 < u ^ (-1 / b) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu0 hu1 hexp_neg
  have hpos : 0 < u ^ (-1 / b) - 1 := sub_pos.mpr hone_lt
  rw [harg, Real.exp_log hpos, add_sub_cancel, ← Real.rpow_mul hu0.le]
  have hexp : -1 / b * -b = 1 := by
    field_simp [hb.ne']
  rw [hexp, Real.rpow_one]

/-- Left-inverse identity: for `0 < a`, `0 < b`, and any `x : ℝ`,
`versatileQuantile a b c (versatileCdf a b c x) = x`. -/
theorem versatileQuantile_versatileCdf {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    versatileQuantile a b c (versatileCdf a b c x) = x := by
  rw [versatileQuantile_apply, versatileCdf_apply, ← Real.rpow_mul (one_add_exp_pos _).le]
  have hexp : -b * (-1 / b) = 1 := by
    field_simp [hb.ne']
  rw [hexp, Real.rpow_one, add_sub_cancel_left, Real.log_exp]
  have hdiv : -a * (x - c) / a = -(x - c) := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ ha.ne']
  rw [hdiv]
  ring

/-- On `u ∈ (0, 1)`, the lower generalized inverse `ProbabilityTheory.genInvCdf` of
`versatileCdf a b c` coincides with `ProbabilityTheory.versatileQuantile a b c` whenever `0 < a`
and `0 < b`. -/
theorem genInvCdf_versatileCdf {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    genInvCdf (versatileCdf a b c) u = versatileQuantile a b c u := by
  apply (strictMono_versatileCdf ha hb).injective
  rw [(isCdf_versatileCdf ha hb).apply_genInvCdf (continuous_versatileCdf a b c) hu0 hu1,
    versatileCdf_versatileQuantile ha hb hu0 hu1]

/-- On `u ∈ (0, 1)`, the upper generalized inverse `ProbabilityTheory.upperInvCdf` of
`versatileCdf a b c` coincides with `ProbabilityTheory.versatileQuantile a b c` whenever `0 < a`
and `0 < b`. -/
theorem upperInvCdf_versatileCdf {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    upperInvCdf (versatileCdf a b c) u = versatileQuantile a b c u := by
  rw [upperInvCdf_eq_genInvCdf_of_strictMono (isCdf_versatileCdf ha hb)
    (continuous_versatileCdf a b c) (strictMono_versatileCdf ha hb) hu0 hu1,
    genInvCdf_versatileCdf ha hb hu0 hu1]

/-- On `u ∈ (0, 1)`, the level-set lower inverse `ProbabilityTheory.levelLowerInvCdf` of
`versatileCdf a b c` coincides with `ProbabilityTheory.versatileQuantile a b c` whenever `0 < a`
and `0 < b`. -/
theorem levelLowerInvCdf_versatileCdf {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    levelLowerInvCdf (versatileCdf a b c) u = versatileQuantile a b c u := by
  rw [(isCdf_versatileCdf ha hb).levelLowerInvCdf_eq_genInvCdf
    (continuous_versatileCdf a b c) hu0 hu1, genInvCdf_versatileCdf ha hb hu0 hu1]

/-- When `0 < a` and `0 < b`, `ProbabilityTheory.versatileQuantile a b c` is strictly increasing on
`Set.Ioo 0 1`. -/
theorem strictMonoOn_versatileQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (versatileQuantile a b c) (Set.Ioo 0 1) :=
  ((isCdf_versatileCdf ha hb).strictMonoOn_genInvCdf (continuous_versatileCdf a b c)).congr
    fun _ hu ↦ genInvCdf_versatileCdf ha hb hu.1 hu.2

/-- When `0 < a` and `0 < b`, the upper-tail quantile map `ε ↦ versatileQuantile a b c (1 - ε)` is
strictly decreasing on `Set.Ioo 0 1`. -/
theorem strictAntiOn_versatileQuantile_one_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (fun ε ↦ versatileQuantile a b c (1 - ε)) (Set.Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h1 : 1 - ε₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε₂.2, sub_lt_self 1 hε₂.1⟩
  have h2 : 1 - ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε₁.2, sub_lt_self 1 hε₁.1⟩
  exact strictMonoOn_versatileQuantile ha hb h1 h2 (sub_lt_sub_left hlt 1)

/-- When `0 < a` and `0 < b`, the upper-tail quantile map `ε ↦ versatileQuantile a b c (1 - ε)` is
antitone on `Set.Ioo 0 1`. -/
theorem antitoneOn_versatileQuantile_one_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AntitoneOn (fun ε ↦ versatileQuantile a b c (1 - ε)) (Set.Ioo 0 1) :=
  (strictAntiOn_versatileQuantile_one_sub ha hb).antitoneOn

end VersatileQuantile

end ProbabilityTheory
