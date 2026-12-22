module

public import PaperLib.Probability.PacBayes.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Catoni's PAC-Bayes Generalization Inequality

Catoni's nonlinear-temperature PAC-Bayes generalization bound for `[0, 1]`-valued losses on
general measurable spaces. Given inverse-temperature parameter `a = λ / N > 0`, the convex Catoni
comparison function `Φ_a(p) = -log(1 - p (1 - exp(-a))) / a` on `[0, 1]` and its concave inverse
`Φ_a⁻¹(q) = (1 - exp(-a q)) / (1 - exp(-a))` yield a tighter risk-sensitive generalization bound
without additive Hoeffding slack `λ / (8 N)` at the cost of a nonlinear inverse transform,
together with an extended `WithTop ℝ` inverse `catoniPhiInvTop` covering `klDiv Q P = ∞`, an
outer-measure formulation avoiding measurability of the uncountable intersection over posteriors,
small-temperature asymptotic convergence `Φ_a⁻¹(q) → q` as `a → 0⁺`, and concrete witnesses.

## Main declarations

* `ProbabilityTheory.catoniPhi`, `ProbabilityTheory.catoniPhiInv`,
  `ProbabilityTheory.catoniPhiInvTop`: Catoni's scalar comparison function, its real inverse, and
  its `WithTop ℝ` extension.
* `ProbabilityTheory.exp_neg_le_one_sub_mul`, `ProbabilityTheory.convexOn_catoniPhi`,
  `ProbabilityTheory.strictMonoOn_catoniPhi`, `ProbabilityTheory.strictMono_catoniPhiInv`,
  `ProbabilityTheory.catoniPhiInv_lt_top`, `ProbabilityTheory.monotone_catoniPhiInvTop`,
  `ProbabilityTheory.catoniPhiInv_comp`, `ProbabilityTheory.catoniPhi_comp_inv`,
  `ProbabilityTheory.catoniPhi_le_iff`, `ProbabilityTheory.catoniPhi_mem_Icc`,
  `ProbabilityTheory.tendsto_catoniPhiInv_right`,
  `ProbabilityTheory.catoniPhiInv_le_div_one_sub_exp`,
  `ProbabilityTheory.catoniPhiInv_lt_self_of_one_lt`,
  `ProbabilityTheory.self_lt_catoniPhiInv_of_mem_Ioo`: convexity, monotonicity, inverse
  identities, order equivalence, strict concavity comparisons, and `a → 0⁺` asymptotics.
* `ProbabilityTheory.pacBayes_catoni`, `ProbabilityTheory.pacBayes_catoni_top`,
  `ProbabilityTheory.pacBayes_catoni_outer`: Catoni's PAC-Bayes generalization inequality for
  `klDiv Q P ≠ ∞`, unconditional `WithTop ℝ` extension, and outer-measure lower bound.
* `ProbabilityTheory.exists_pacBayes_catoni_nontrivial_witness`,
  `ProbabilityTheory.exists_catoniPhiInv_lt_of_unit`: non-uniform two-point PAC-Bayes witness on
  `Bool` and strict improvement over the fixed-temperature Hoeffding bound on `(0, 1)`.

## References

* Michael Sucker, Peter Ochs, *A Generalization Result for Convergence in Learning-to-Optimize*,
  arXiv:2410.07704 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Catoni's Comparison Function and Its Inverse -/

section CatoniTransform

/-- Catoni's nonlinear comparison function `Φ_a(p) = -log(1 - p (1 - exp(-a))) / a` for
`[0, 1]`-valued risks at scale parameter `a > 0`. -/
def catoniPhi (a p : ℝ) : ℝ :=
  -(Real.log (1 - p * (1 - Real.exp (-a)))) / a

/-- Definitional expansion of `catoniPhi`. -/
theorem catoniPhi_def (a p : ℝ) :
    catoniPhi a p = -(Real.log (1 - p * (1 - Real.exp (-a)))) / a := by rfl

/-- At zero risk `p = 0`, `catoniPhi a 0 = 0`. -/
@[simp] theorem catoniPhi_zero (a : ℝ) : catoniPhi a 0 = 0 := by
  simp [catoniPhi_def]

/-- At unit risk `p = 1`, `catoniPhi a 1 = 1` whenever `a ≠ 0`. -/
theorem catoniPhi_one {a : ℝ} (ha : a ≠ 0) : catoniPhi a 1 = 1 := by
  rw [catoniPhi_def, one_mul, sub_sub_cancel, Real.log_exp, neg_neg, div_self ha]

/-- Inverse of Catoni's comparison function:
`Φ_a⁻¹(q) = (1 - exp(-a q)) / (1 - exp(-a))`. -/
def catoniPhiInv (a q : ℝ) : ℝ :=
  (1 - Real.exp (-a * q)) / (1 - Real.exp (-a))

/-- Definitional expansion of `catoniPhiInv`. -/
theorem catoniPhiInv_def (a q : ℝ) :
    catoniPhiInv a q = (1 - Real.exp (-a * q)) / (1 - Real.exp (-a)) := by rfl

/-- At `q = 0`, `catoniPhiInv a 0 = 0`. -/
@[simp] theorem catoniPhiInv_zero (a : ℝ) : catoniPhiInv a 0 = 0 := by
  simp [catoniPhiInv_def]

/-- At `q = 1`, `catoniPhiInv a 1 = 1` whenever `a ≠ 0`. -/
theorem catoniPhiInv_one {a : ℝ} (ha : a ≠ 0) : catoniPhiInv a 1 = 1 := by
  rw [catoniPhiInv_def, mul_one, div_self]
  exact sub_ne_zero.mpr (Ne.symm (by simpa [Real.exp_eq_one_iff] using neg_ne_zero.mpr ha))

/-- Extended inverse of Catoni's comparison function on `WithTop ℝ`, mapping finite reals `r` to
`catoniPhiInv a r` and `⊤` to the asymptotic ceiling `(1 - Real.exp (-a))⁻¹`. -/
def catoniPhiInvTop (a : ℝ) (q : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe (1 - Real.exp (-a))⁻¹ (catoniPhiInv a) q

/-- Definitional expansion of `catoniPhiInvTop`. -/
theorem catoniPhiInvTop_def (a : ℝ) (q : WithTop ℝ) :
    catoniPhiInvTop a q = WithTop.recTopCoe (1 - Real.exp (-a))⁻¹ (catoniPhiInv a) q := by rfl

/-- On finite real inputs, `catoniPhiInvTop` reduces to `catoniPhiInv`. -/
@[simp] theorem catoniPhiInvTop_coe (a r : ℝ) :
    catoniPhiInvTop a (r : WithTop ℝ) = catoniPhiInv a r := by rfl

/-- At `⊤`, `catoniPhiInvTop` equals `(1 - Real.exp (-a))⁻¹`. -/
@[simp] theorem catoniPhiInvTop_top (a : ℝ) :
    catoniPhiInvTop a ⊤ = (1 - Real.exp (-a))⁻¹ := by rfl

private lemma one_sub_exp_neg_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

private lemma one_sub_exp_neg_le_one (a : ℝ) : 1 - Real.exp (-a) ≤ 1 := by
  linarith [Real.exp_pos (-a)]

private lemma one_sub_mul_one_sub_exp_pos {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - p * (1 - Real.exp (-a)) := by
  have h1 : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  have h2 : p * (1 - Real.exp (-a)) ≤ 1 * (1 - Real.exp (-a)) :=
    mul_le_mul_of_nonneg_right hp.2 h1.le
  linarith [Real.exp_pos (-a)]

/-- At `⊤`, `catoniPhiInvTop a ⊤` is at least `1` whenever `0 < a`. -/
theorem one_le_catoniPhiInvTop_top {a : ℝ} (ha : 0 < a) : 1 ≤ catoniPhiInvTop a ⊤ := by
  rw [catoniPhiInvTop_top]
  exact one_le_inv₀ (one_sub_exp_neg_pos ha) |>.mpr (one_sub_exp_neg_le_one a)

end CatoniTransform

/-! ### 2. Analytic, Order, and Asymptotic Properties -/

section AnalyticProperties

/-- Convex secant inequality for `t ↦ exp(-a t)` on `[0, 1]`: for `0 ≤ a` and `z ∈ [0, 1]`,
`Real.exp (-a * z) ≤ 1 - z * (1 - Real.exp (-a))`. -/
theorem exp_neg_le_one_sub_mul {a z : ℝ} (_ha : 0 ≤ a) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-a * z) ≤ 1 - z * (1 - Real.exp (-a)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a))
    (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hmul : z * -a = -a * z := by ring
  rw [hmul] at hconv
  linarith

/-- Convexity of `catoniPhi a` on `[0, 1]` for `a > 0`. -/
theorem convexOn_catoniPhi {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (catoniPhi a) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  let u : ℝ := 1 - x * (1 - Real.exp (-a))
  let v : ℝ := 1 - y * (1 - Real.exp (-a))
  have hu : u ∈ Set.Ioi (0 : ℝ) := one_sub_mul_one_sub_exp_pos ha hx
  have hv : v ∈ Set.Ioi (0 : ℝ) := one_sub_mul_one_sub_exp_pos ha hy
  have hlin : 1 - (c₁ * x + c₂ * y) * (1 - Real.exp (-a)) = c₁ * u + c₂ * v := by
    dsimp [u, v]
    calc 1 - (c₁ * x + c₂ * y) * (1 - Real.exp (-a))
        = (c₁ + c₂) * 1 - (c₁ * x + c₂ * y) * (1 - Real.exp (-a)) := by rw [hsum, one_mul]
      _ = c₁ * (1 - x * (1 - Real.exp (-a))) + c₂ * (1 - y * (1 - Real.exp (-a))) := by ring
  have hlog := hconv.2 hu hv hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hlog ⊢
  rw [catoniPhi_def, catoniPhi_def, catoniPhi_def, hlin]
  have hdiv : -(Real.log (c₁ * u + c₂ * v)) / a ≤
      (c₁ * -Real.log u + c₂ * -Real.log v) / a :=
    div_le_div_of_nonneg_right hlog ha.le
  refine hdiv.trans_eq ?_
  dsimp [u, v]
  ring

/-- Strict monotonicity of `catoniPhi a` on `[0, 1]` for `a > 0`. -/
theorem strictMonoOn_catoniPhi {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (catoniPhi a) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [catoniPhi_def, catoniPhi_def]
  have hden : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  have hy_pos : 0 < 1 - y * (1 - Real.exp (-a)) := one_sub_mul_one_sub_exp_pos ha hy
  have hlt : 1 - y * (1 - Real.exp (-a)) < 1 - x * (1 - Real.exp (-a)) := by
    have hmul : x * (1 - Real.exp (-a)) < y * (1 - Real.exp (-a)) :=
      mul_lt_mul_of_pos_right hxy hden
    linarith
  have hlog : Real.log (1 - y * (1 - Real.exp (-a))) <
      Real.log (1 - x * (1 - Real.exp (-a))) := Real.log_lt_log hy_pos hlt
  exact div_lt_div_of_pos_right (neg_lt_neg hlog) ha

/-- Strict monotonicity of `catoniPhiInv a` on `ℝ` for `a > 0`. -/
theorem strictMono_catoniPhiInv {a : ℝ} (ha : 0 < a) : StrictMono (catoniPhiInv a) := by
  intro q₁ q₂ hq
  rw [catoniPhiInv_def, catoniPhiInv_def]
  have hden : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  have hexp : Real.exp (-a * q₂) < Real.exp (-a * q₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Every real output of `catoniPhiInv a` lies strictly below the ceiling
`catoniPhiInvTop a ⊤`. -/
theorem catoniPhiInv_lt_top {a : ℝ} (ha : 0 < a) (q : ℝ) :
    catoniPhiInv a q < catoniPhiInvTop a ⊤ := by
  rw [catoniPhiInv_def, catoniPhiInvTop_top, ← one_div]
  exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-a * q)]) (one_sub_exp_neg_pos ha)

/-- Monotonicity of `catoniPhiInvTop a` on `WithTop ℝ` for `a > 0`. -/
theorem monotone_catoniPhiInvTop {a : ℝ} (ha : 0 < a) : Monotone (catoniPhiInvTop a) := by
  intro q₁ q₂ hq
  cases q₁ with
  | top =>
    have htop : q₂ = ⊤ := top_le_iff.mp hq
    subst htop
    exact le_rfl
  | coe r₁ =>
    cases q₂ with
    | top => exact (catoniPhiInv_lt_top ha r₁).le
    | coe r₂ =>
      have hr : r₁ ≤ r₂ := WithTop.coe_le_coe.mp hq
      simp only [catoniPhiInvTop_coe]
      exact (strictMono_catoniPhiInv ha).monotone hr

/-- Left-inverse identity: `catoniPhiInv a (catoniPhi a p) = p` for `a > 0` and `p ∈ [0, 1]`. -/
theorem catoniPhiInv_comp {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniPhiInv a (catoniPhi a p) = p := by
  have harg : 0 < 1 - p * (1 - Real.exp (-a)) := one_sub_mul_one_sub_exp_pos ha hp
  have hden : 1 - Real.exp (-a) ≠ 0 := (one_sub_exp_neg_pos ha).ne'
  rw [catoniPhiInv_def, catoniPhi_def]
  have hexp_eq : -a * (-(Real.log (1 - p * (1 - Real.exp (-a)))) / a) =
      Real.log (1 - p * (1 - Real.exp (-a))) := by
    field_simp [ha.ne']
  rw [hexp_eq, Real.exp_log harg]
  field_simp [hden]
  ring

/-- Right-inverse identity: `catoniPhi a (catoniPhiInv a q) = q` for `a > 0` and all `q : ℝ`. -/
theorem catoniPhi_comp_inv {a q : ℝ} (ha : 0 < a) :
    catoniPhi a (catoniPhiInv a q) = q := by
  have hden : 1 - Real.exp (-a) ≠ 0 := (one_sub_exp_neg_pos ha).ne'
  rw [catoniPhi_def, catoniPhiInv_def]
  have harg : 1 - ((1 - Real.exp (-a * q)) / (1 - Real.exp (-a))) * (1 - Real.exp (-a)) =
      Real.exp (-a * q) := by
    rw [div_mul_cancel₀ _ hden]
    ring
  rw [harg, Real.log_exp]
  field_simp [ha.ne']

/-- Galois equivalence: for `a > 0` and `p ∈ [0, 1]`,
`catoniPhi a p ≤ q ↔ p ≤ catoniPhiInv a q`. -/
theorem catoniPhi_le_iff {a p q : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniPhi a p ≤ q ↔ p ≤ catoniPhiInv a q := by
  have harg : 0 < 1 - p * (1 - Real.exp (-a)) := one_sub_mul_one_sub_exp_pos ha hp
  have hden : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  rw [catoniPhi_def, catoniPhiInv_def, div_le_iff₀ ha, neg_le,
    Real.le_log_iff_exp_le harg]
  have hmul_comm : -(q * a) = -a * q := by ring
  rw [hmul_comm, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Range preservation: for `a > 0` and `p ∈ [0, 1]`, `catoniPhi a p ∈ [0, 1]`. -/
theorem catoniPhi_mem_Icc {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniPhi a p ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := (strictMonoOn_catoniPhi ha).monotoneOn
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = catoniPhi a 0 := (catoniPhi_zero a).symm
      _ ≤ catoniPhi a p := hmono ⟨le_rfl, zero_le_one⟩ hp hp.1
  · calc catoniPhi a p ≤ catoniPhi a 1 := hmono hp ⟨zero_le_one, le_rfl⟩ hp.2
      _ = 1 := catoniPhi_one ha.ne'

/-- Small-temperature asymptotics: `catoniPhiInv a q → q` as `a → 0⁺`. -/
theorem tendsto_catoniPhiInv_right {q : ℝ} :
    Filter.Tendsto (fun a ↦ catoniPhiInv a q) (nhdsWithin 0 (Set.Ioi 0)) (nhds q) := by
  have hderiv_fun : ∀ r : ℝ,
      HasDerivAt (fun a : ℝ ↦ Real.exp (-a * r)) (-r) 0 := fun r ↦ by
    have hlin : HasDerivAt (fun a : ℝ ↦ -a * r) (-r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const r)
    simpa using hlin.exp
  have hslope_num : Filter.Tendsto (fun a : ℝ ↦ (1 - Real.exp (-a * q)) / a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds q) := by
    have hs := ((hasDerivAt_iff_tendsto_slope_left_right.mp (hderiv_fun q)).2).neg
    rw [neg_neg] at hs
    refine hs.congr fun a ↦ ?_
    simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul, Real.exp_zero, neg_zero, zero_mul]
    rw [div_eq_inv_mul]
    ring
  have hslope_den : Filter.Tendsto (fun a : ℝ ↦ (1 - Real.exp (-a)) / a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hs := ((hasDerivAt_iff_tendsto_slope_left_right.mp (hderiv_fun 1)).2).neg
    rw [neg_neg] at hs
    refine hs.congr fun a ↦ ?_
    simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul, Real.exp_zero, neg_zero, mul_one]
    rw [div_eq_inv_mul]
    ring
  have hdiv : Filter.Tendsto
      (fun a : ℝ ↦ ((1 - Real.exp (-a * q)) / a) / ((1 - Real.exp (-a)) / a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q / 1)) :=
    hslope_num.div hslope_den one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha_ne : a ≠ 0 := ne_of_gt ha
  rw [catoniPhiInv_def, div_div_div_cancel_right₀ ha_ne]

/-- Linear majorant on `catoniPhiInv`: for `a > 0` and all `q : ℝ`,
`catoniPhiInv a q ≤ a * q / (1 - Real.exp (-a))`. -/
theorem catoniPhiInv_le_div_one_sub_exp {a q : ℝ} (ha : 0 < a) :
    catoniPhiInv a q ≤ a * q / (1 - Real.exp (-a)) := by
  rw [catoniPhiInv_def]
  have hexp : 1 - Real.exp (-a * q) ≤ a * q := by
    linarith [Real.add_one_le_exp (-a * q)]
  exact div_le_div_of_nonneg_right hexp (one_sub_exp_neg_pos ha).le

/-- Strict concavity comparison on `(1, ∞)`: for `a > 0` and `1 < q`, `catoniPhiInv a q < q`. -/
theorem catoniPhiInv_lt_self_of_one_lt {a q : ℝ} (ha : 0 < a) (hq : 1 < q) :
    catoniPhiInv a q < q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc1 : 0 < (q - 1) / q := div_pos (sub_pos.mpr hq) hq0
  have hc2 : 0 < 1 / q := one_div_pos.mpr hq0
  have hsum : (q - 1) / q + 1 / q = 1 := by field_simp [hq0.ne']; ring
  have hne : (0 : ℝ) ≠ -a * q := by nlinarith
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a * q)) hne hc1 hc2 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hsc
  have harg : (1 / q) * (-a * q) = -a := by field_simp [hq0.ne']
  rw [harg] at hsc
  have hlt : 1 - Real.exp (-a * q) < q * (1 - Real.exp (-a)) := by
    have hmul := mul_lt_mul_of_pos_left hsc hq0
    have hrhs : q * ((q - 1) / q + 1 / q * Real.exp (-a * q)) =
        (q - 1) + Real.exp (-a * q) := by field_simp [hq0.ne']
    linarith
  rw [catoniPhiInv_def, div_lt_iff₀ (one_sub_exp_neg_pos ha)]
  exact hlt

/-- Strict concavity comparison on `(0, 1)`: for `a > 0` and `q ∈ (0, 1)`,
`q < catoniPhiInv a q`. -/
theorem self_lt_catoniPhiInv_of_mem_Ioo {a q : ℝ} (ha : 0 < a) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    q < catoniPhiInv a q := by
  have hne : (0 : ℝ) ≠ -a := neg_ne_zero.mpr ha.ne' |>.symm
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a)) hne
    (sub_pos.mpr hq.2) hq.1 (sub_add_cancel 1 q)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hsc
  have harg : q * -a = -a * q := by ring
  rw [harg] at hsc
  rw [catoniPhiInv_def, lt_div_iff₀ (one_sub_exp_neg_pos ha)]
  linarith

end AnalyticProperties

/-! ### 3. Catoni's PAC-Bayes Generalization Inequalities -/

section CatoniPacBayes

private lemma measurable_catoniPhi {a : ℝ} : Measurable (catoniPhi a) := by
  have h : catoniPhi a = fun p ↦ -(Real.log (1 - p * (1 - Real.exp (-a)))) / a := by
    ext p; exact catoniPhi_def a p
  rw [h]
  exact ((measurable_const.sub (measurable_id.mul measurable_const)).log.neg).div_const a

private lemma measurable_integral_kernel_catoni {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (fun h ↦ ∫ z, L h z ∂P_X) :=
  (StronglyMeasurable.integral_prod_right hL.stronglyMeasurable).measurable

private lemma measurable_empiricalExpectation_catoni {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {N : ℕ} {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L)) (x : Fin N → α) :
    Measurable (fun h ↦ empiricalExpectation x (L h)) := by
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
    hL.comp (measurable_id.prodMk measurable_const))

private lemma integral_kernel_mem_Icc_catoni {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z, f z ∂P_X ∈ Set.Icc (0 : ℝ) 1 := by
  have hf_int : Integrable f P_X :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hf_bdd z).1]; exact (hf_bdd z).2)
  exact ⟨by simpa using integral_mono (integrable_const (0 : ℝ)) hf_int fun z ↦ (hf_bdd z).1,
    by simpa using integral_mono hf_int (integrable_const (1 : ℝ)) fun z ↦ (hf_bdd z).2⟩

private lemma empiricalExpectation_mem_Icc_catoni {α : Type*} {N : ℕ} (hN : 0 < N)
    (x : Fin N → α) {f : α → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    empiricalExpectation x f ∈ Set.Icc (0 : ℝ) 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_inv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [empiricalExpectation_def, Fintype.card_fin]
  constructor
  · exact mul_nonneg hN_inv (Finset.sum_nonneg fun i _ ↦ (hf (x i)).1)
  · have hsum : ∑ i : Fin N, f (x i) ≤ (N : ℝ) * 1 := by
      calc ∑ i : Fin N, f (x i) ≤ ∑ _ : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (hf (x i)).2
        _ = (N : ℝ) * 1 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) ≤ (N : ℝ)⁻¹ * ((N : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left hsum hN_inv
      _ = 1 := inv_mul_cancel_left₀ hN_ne 1

private lemma integral_exp_catoni_delta_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {N : ℕ} (hN : 0 < N)
    {f : α → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    let a : ℝ := lam / (N : ℝ)
    let m : ℝ := ∫ z, f z ∂P_X
    ∫ x : Fin N → α, Real.exp (lam * (catoniPhi a m - empiricalExpectation x f))
      ∂(Measure.pi fun _ : Fin N ↦ P_X) ≤ Real.exp 0 := by
  intro a m
  let Pn : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ P_X
  have ha_pos : 0 < a := div_pos hlam (Nat.cast_pos.mpr hN)
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := integral_kernel_mem_Icc_catoni P_X hf_meas hf_bdd
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let Y : Fin N → (Fin N → α) → ℝ := fun i x ↦ catoniPhi a m - f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.sub (hf_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := fun _ : Fin N ↦ P_X) (fun _ ↦ aemeasurable_id)).comp
      (fun _ z ↦ catoniPhi a m - f z) (fun _ ↦ measurable_const.sub hf_meas)
  have hfun_eq : (fun x : Fin N → α ↦
      Real.exp (lam * (catoniPhi a m - empiricalExpectation x f))) =
      fun x ↦ Real.exp (a * (∑ i : Fin N, Y i) x) := by
    ext x
    rw [Finset.sum_apply]
    congr 1
    simp only [Y, a, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  rw [hfun_eq, Real.exp_zero]
  change mgf (∑ i : Fin N, Y i) Pn a ≤ 1
  rw [iIndepFun.mgf_sum hindep hY_meas Finset.univ]
  have hid : ∀ i : Fin N, IdentDistrib (Y i) (fun z ↦ catoniPhi a m - f z) Pn P_X := fun i ↦
    ⟨(hY_meas i).aemeasurable, (measurable_const.sub hf_meas).aemeasurable, by
      refine (Measure.map_map (measurable_const.sub hf_meas)
        (measurable_pi_apply i)).symm.trans ?_
      rw [(measurePreserving_eval (fun _ : Fin N ↦ P_X) i).map_eq]
      rfl⟩
  have h1 : ∫ z, Real.exp (a * (catoniPhi a m - f z)) ∂P_X ≤ 1 := by
    have heq : (fun z ↦ Real.exp (a * (catoniPhi a m - f z))) =
        fun z ↦ Real.exp (a * catoniPhi a m) * Real.exp (-a * f z) := by
      ext z; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    have hpt : ∀ z, Real.exp (-a * f z) ≤ 1 - f z * (1 - Real.exp (-a)) := fun z ↦
      exp_neg_le_one_sub_mul ha_pos.le (hf_bdd z)
    have hexp_int : Integrable (fun z ↦ Real.exp (-a * f z)) P_X :=
      Integrable.of_bound ((hf_meas.const_mul (-a)).exp.aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [(hf_bdd z).1]))
    have hf_int : Integrable f P_X :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hf_bdd z).1]; exact (hf_bdd z).2)
    have hrhs_int : Integrable (fun z ↦ 1 - f z * (1 - Real.exp (-a))) P_X :=
      (integrable_const (1 : ℝ)).sub (hf_int.mul_const _)
    have hint_le : ∫ z, Real.exp (-a * f z) ∂P_X ≤ 1 - m * (1 - Real.exp (-a)) := by
      calc ∫ z, Real.exp (-a * f z) ∂P_X
          ≤ ∫ z, (1 - f z * (1 - Real.exp (-a))) ∂P_X := integral_mono hexp_int hrhs_int hpt
        _ = 1 - m * (1 - Real.exp (-a)) := by
            rw [integral_sub (integrable_const (1 : ℝ)) (hf_int.mul_const _),
              integral_mul_const, integral_const]
            simp [m]
    have hden_pos : 0 < 1 - m * (1 - Real.exp (-a)) :=
      one_sub_mul_one_sub_exp_pos ha_pos hm_mem
    have hexp_phi : Real.exp (a * catoniPhi a m) = (1 - m * (1 - Real.exp (-a)))⁻¹ := by
      rw [catoniPhi_def]
      have hmul_eq : a * (-(Real.log (1 - m * (1 - Real.exp (-a)))) / a) =
          -Real.log (1 - m * (1 - Real.exp (-a))) := by
        field_simp [ha_pos.ne']
      rw [hmul_eq, Real.exp_neg, Real.exp_log hden_pos]
    calc Real.exp (a * catoniPhi a m) * ∫ z, Real.exp (-a * f z) ∂P_X
        ≤ Real.exp (a * catoniPhi a m) * (1 - m * (1 - Real.exp (-a))) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = 1 := by rw [hexp_phi, inv_mul_cancel₀ hden_pos.ne']
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), mgf (Y i) Pn a ≤ 1 := fun i _ ↦ by
    rw [mgf_congr_of_identDistrib (Y i) (fun z ↦ catoniPhi a m - f z) (hid i)]
    exact h1
  calc ∏ i : Fin N, mgf (Y i) Pn a
      ≤ ∏ _ : Fin N, (1 : ℝ) := by
        gcongr with i hi
        · exact fun _ _ ↦ mgf_nonneg
        · exact hterm i hi
    _ = 1 := by simp

/-- **Catoni's PAC-Bayes generalization inequality**: for any jointly measurable loss
`L : ℋ → α → ℝ` taking values in `[0, 1]`, sample size `N > 0`, inverse temperature `lam > 0`,
and confidence parameter `δ > 0`, there exists a measurable event `E ⊆ (Fin N → α)` with
`(Measure.pi fun _ : Fin N ↦ P_X).real E ≥ 1 - δ` such that for all `x ∈ E` and every
probability measure `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ catoniPhiInv (lam / N) (∫ h, empiricalExpectation x (L h) ∂Q +
  ((klDiv Q P).toReal + Real.log (1 / δ)) / lam)`. -/
theorem pacBayes_catoni
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 0 < N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          catoniPhiInv (lam / (N : ℝ))
            (∫ h, empiricalExpectation x (L h) ∂Q +
              ((klDiv Q P).toReal + Real.log (1 / δ)) / lam) := by
  let a : ℝ := lam / (N : ℝ)
  have ha_pos : 0 < a := div_pos hlam (Nat.cast_pos.mpr hN)
  let R : ℋ → ℝ := fun h ↦ ∫ z, L h z ∂P_X
  have hR_meas : Measurable R := measurable_integral_kernel_catoni hL
  have hL_h_meas : ∀ h, Measurable (L h) := fun h ↦
    hL.comp (measurable_const.prodMk measurable_id)
  have hR_mem : ∀ h, R h ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
    integral_kernel_mem_Icc_catoni P_X (hL_h_meas h) (hL_bdd h)
  have hPhi_mem : ∀ h, catoniPhi a (R h) ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
    catoniPhi_mem_Icc ha_pos (hR_mem h)
  let Δ : ℋ → (Fin N → α) → ℝ := fun h x ↦ catoniPhi a (R h) - empiricalExpectation x (L h)
  have hΔ_meas : Measurable (Function.uncurry Δ) := by
    refine ((measurable_catoniPhi.comp hR_meas).comp measurable_fst).sub ?_
    simp_rw [empiricalExpectation_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      hL.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ 1 := fun h x ↦ by
    have hemp_mem := empiricalExpectation_mem_Icc_catoni hN x (hL_bdd h)
    exact abs_le.mpr ⟨by linarith [(hPhi_mem h).1, hemp_mem.2],
      by linarith [(hPhi_mem h).2, hemp_mem.1]⟩
  have hpsi : ∀ h,
      ∫ x, Real.exp (lam * Δ h x) ∂(Measure.pi fun _ : Fin N ↦ P_X) ≤ Real.exp 0 := fun h ↦
    integral_exp_catoni_delta_le P_X hN (hL_h_meas h) (hL_bdd h) hlam
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_master_exponential P hΔ_meas hΔ_bdd hlam hpsi hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
  have hR_int : Integrable R Q :=
    Integrable.of_bound hR_meas.aestronglyMeasurable 1 (ae_of_all _ fun h ↦ by
      rw [Real.norm_of_nonneg (hR_mem h).1]; exact (hR_mem h).2)
  have hPhi_int : Integrable (fun h ↦ catoniPhi a (R h)) Q :=
    Integrable.of_bound (measurable_catoniPhi.comp hR_meas).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (hPhi_mem h).1]; exact (hPhi_mem h).2)
  have hemp_int : Integrable (fun h ↦ empiricalExpectation x (L h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_catoni hL x).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by
        have hemp_mem := empiricalExpectation_mem_Icc_catoni hN x (hL_bdd h)
        rw [Real.norm_of_nonneg hemp_mem.1]; exact hemp_mem.2)
  have hmaster := hE_bd x hx Q hkl
  dsimp [Δ] at hmaster
  rw [integral_sub hPhi_int hemp_int, add_zero] at hmaster
  have hjensen : catoniPhi a (∫ h, R h ∂Q) ≤ ∫ h, catoniPhi a (R h) ∂Q :=
    PaperLib.ConvexOn.map_integral_le_real (convexOn_catoniPhi ha_pos) (ae_of_all _ hR_mem)
      hR_int hPhi_int
  have hmean_mem : ∫ h, R h ∂Q ∈ Set.Icc (0 : ℝ) 1 :=
    integral_kernel_mem_Icc_catoni Q hR_meas hR_mem
  have hphi_le : catoniPhi a (∫ h, R h ∂Q) ≤
      ∫ h, empiricalExpectation x (L h) ∂Q + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam :=
    by linarith
  exact (catoniPhi_le_iff ha_pos hmean_mem).mp hphi_le

/-- **Extended Catoni PAC-Bayes inequality**: unconditional `WithTop ℝ` formulation via
`catoniPhiInvTop` that requires no `klDiv Q P ≠ ∞` assumption on the posterior `Q`. -/
theorem pacBayes_catoni_top
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 0 < N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin N → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
        ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
          catoniPhiInvTop (lam / (N : ℝ))
            ((klDiv Q P).recTopCoe (⊤ : WithTop ℝ)
              (fun k : ℝ≥0 ↦
                ((∫ h, empiricalExpectation x (L h) ∂Q +
                  ((k : ℝ) + Real.log (1 / δ)) / lam : ℝ) : WithTop ℝ))) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_catoni P P_X hN hL hL_bdd hlam hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ ↦ ?_⟩
  by_cases hkl : klDiv Q P = ∞
  · rw [hkl, ENNReal.recTopCoe_top]
    have hL_h_meas : ∀ h, Measurable (L h) := fun h ↦
      hL.comp (measurable_const.prodMk measurable_id)
    have hR_mem : ∀ h, ∫ z, L h z ∂P_X ∈ Set.Icc (0 : ℝ) 1 := fun h ↦
      integral_kernel_mem_Icc_catoni P_X (hL_h_meas h) (hL_bdd h)
    have hmean_le : ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤ 1 :=
      (integral_kernel_mem_Icc_catoni Q (measurable_integral_kernel_catoni hL) hR_mem).2
    have ha_pos : 0 < lam / (N : ℝ) := div_pos hlam (Nat.cast_pos.mpr hN)
    exact hmean_le.trans (one_le_catoniPhiInvTop_top ha_pos)
  · have hbd := hE_bd x hx Q hkl
    lift klDiv Q P to ℝ≥0 using hkl with k hk
    rw [ENNReal.recTopCoe_ofNNReal, catoniPhiInvTop_coe]
    simpa [← hk, ENNReal.coe_toReal] using hbd

/-- **Outer-measure Catoni PAC-Bayes inequality**: direct outer-measure lower bound on the
possibly non-measurable event where Catoni's bound holds simultaneously for every probability
measure `Q`. -/
theorem pacBayes_catoni_outer
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {N : ℕ} (hN : 0 < N)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      (Measure.pi fun _ : Fin N ↦ P_X)
        {x : Fin N → α | ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
          ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
            catoniPhiInvTop (lam / (N : ℝ))
              ((klDiv Q P).recTopCoe (⊤ : WithTop ℝ)
                (fun k : ℝ≥0 ↦
                  ((∫ h, empiricalExpectation x (L h) ∂Q +
                    ((k : ℝ) + Real.log (1 / δ)) / lam : ℝ) : WithTop ℝ)))} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ :=
    pacBayes_catoni_top P P_X hN hL hL_bdd hlam hδ0
  have hof : ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N ↦ P_X) E :=
    ENNReal.ofReal_le_of_le_toReal hE_prob
  exact hof.trans (measure_mono hE_bd)

end CatoniPacBayes

/-! ### 4. Non-Vacuity and Strict Comparison Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_twoPoint_catoni {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

private lemma integral_bool_twoPoint_catoni {μ : Measure Bool} [IsFiniteMeasure μ]
    (f : Bool → ℝ) :
    ∫ b, f b ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  rw [integral_fintype (f := f) (μ := μ) Integrable.of_finite, Fintype.sum_bool]
  simp [smul_eq_mul]

/-- **Non-vacuity witness**: on `Bool`, there exist non-uniform probability measures `P ≠ Q`, a
data law `P_X`, and a binary loss `L : Bool → Bool → [0, 1]` with `0 < klDiv Q P < ∞`,
strictly positive population risk, and a nonempty high-probability event on `Fin 4 → Bool`
satisfying `pacBayes_catoni` at `lam = 4`, `δ = 1 / 2`. -/
theorem exists_pacBayes_catoni_nontrivial_witness :
    ∃ (P Q P_X : Measure Bool) (L : Bool → Bool → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P_X ∧
      P ≠ Q ∧ P {true} ≠ P {false} ∧
      klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
      Measurable (Function.uncurry L) ∧ (∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q) ∧
      (∃ E : Set (Fin 4 → Bool), MeasurableSet E ∧
        1 / 2 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E ∧
        E.Nonempty ∧
        ∀ x ∈ E,
          ∫ h, (∫ z, L h z ∂P_X) ∂Q ≤
            catoniPhiInv (1 : ℝ)
              (∫ h, empiricalExpectation x (L h) ∂Q +
                ((klDiv Q P).toReal + Real.log 2) / 4)) := by
  let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let Q : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  let P_X : Measure Bool :=
    (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint_catoni (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint_catoni (by norm_num)
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_twoPoint_catoni (by norm_num)
  have hP_nonunif : P {true} ≠ P {false} := by
    intro h
    have h' := congr_arg ENNReal.toReal h
    simp [P] at h'
    norm_num at h'
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [P, Q, Measure.real] at h1
    norm_num at h1
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by cases b <;> simp [P]
  have hkl_eq : klDiv Q P = ENNReal.ofReal
      ((∑ b : Bool, Q.real {b} * Real.log (Q.real {b} / P.real {b})) +
        P.real Set.univ - Q.real Set.univ) :=
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_pos
  have hkl_ne_top : klDiv Q P ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv Q P).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hPQ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let L : Bool → Bool → ℝ := fun h z ↦ if h == z then 0 else 1
  have hL_meas : Measurable (Function.uncurry L) := Measurable.of_discrete
  have hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by
    cases h <;> cases z <;> simp [L]
  have hPX_true : P_X.real {true} = 1 / 4 := by simp [P_X, Measure.real]
  have hPX_false : P_X.real {false} = 3 / 4 := by simp [P_X, Measure.real]
  have hQ_true : Q.real {true} = 2 / 3 := by simp [Q, Measure.real]
  have hQ_false : Q.real {false} = 1 / 3 := by simp [Q, Measure.real]
  have hrisk_pos : 0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q := by
    rw [integral_bool_twoPoint_catoni, integral_bool_twoPoint_catoni,
      integral_bool_twoPoint_catoni, hQ_true, hQ_false, hPX_true, hPX_false]
    simp [L]; norm_num
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_catoni P P_X (N := 4) (by norm_num) hL_meas hL_bdd
      (lam := 4) (by norm_num) (δ := 1 / 2) (by norm_num)
  have hE_prob' : 1 / 2 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E := by
    linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'
    norm_num at hE_prob'
  refine ⟨P, Q, P_X, L, hP_prob, hQ_prob, hPX_prob, hPQ_ne, hP_nonunif,
    hkl_ne_top, hkl_pos, hL_meas, hL_bdd, hrisk_pos, E, hE_meas, hE_prob', hE_ne, ?_⟩
  intro x hx
  have hbd := hE_bd x hx Q hkl_ne_top
  have hdiv1 : (4 : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
  have hdiv2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [hdiv1, hdiv2] at hbd
  exact hbd

/-- **Strict comparison witness**: there exist `a > 0` and `q ∈ (0, 1)` where Catoni's inverse
`catoniPhiInv a q` strictly improves on the fixed-temperature Hoeffding bound `q + a / 8` while
remaining strictly below `1` (specifically at `a = 1`, `q = 1 / 2`). -/
theorem exists_catoniPhiInv_lt_of_unit :
    ∃ a q : ℝ, 0 < a ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      catoniPhiInv a q < q + a / 8 ∧ catoniPhiInv a q < 1 := by
  refine ⟨1, 1 / 2, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hsq : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hphi_eq : catoniPhiInv 1 (1 / 2) = (1 + Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
      rw [catoniPhiInv_def]
      have hm : -(1 : ℝ) * (1 / 2) = -(1 / 2 : ℝ) := by ring
      have hdiff : 1 - Real.exp (-1) =
          (1 - Real.exp (-(1 / 2 : ℝ))) * (1 + Real.exp (-(1 / 2 : ℝ))) := by
        rw [hsq]; ring
      rw [hm, hdiff, div_mul_cancel_left₀ hsub_pos.ne']
    have hexp_half : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have hexp1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq_half : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_neg_half : (3 : ℝ) / 5 < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)
    rw [hphi_eq]
    have h1 : (8 : ℝ) / 5 < 1 + Real.exp (-(1 / 2 : ℝ)) := by linarith
    have h2 : (1 + Real.exp (-(1 / 2 : ℝ)))⁻¹ < (8 / 5 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1
    linarith
  · exact (strictMono_catoniPhiInv zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)).trans_eq
      (catoniPhiInv_one one_ne_zero)

end Witnesses

end ProbabilityTheory
