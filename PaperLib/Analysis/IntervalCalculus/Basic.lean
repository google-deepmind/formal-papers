module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric, Algebraic, and Order Foundations for Compact Real Intervals

This module builds the foundational metric, scalar-action, multiplicative, Markov-difference, and
componentwise-order infrastructure on Mathlib's canonical compact interval type
`NonemptyInterval ℝ`:

1. **Metric and norm structure** (`NonemptyInterval.metricSpace`, `NonemptyInterval.instNorm`):
   the supremum metric `dist a b = max |a.fst - b.fst| |a.snd - b.snd|` induced from `ℝ × ℝ`, and
   the interval norm `‖a‖ = max |a.fst| |a.snd| = dist a 0`.
2. **Unordered interval constructor and Minkowski scalar action** (`NonemptyInterval.unordered`,
   `SMul ℝ (NonemptyInterval ℝ)`): the unordered closed interval `[a ∨ b] = [min a b, max a b]`
   coercing to `Set.uIcc a b`, together with scalar multiplication
   `c • a = unordered (c * a.fst) (c * a.snd)` satisfying `MulAction`, `DistribSMul`,
   `norm_smul`, `dist_smul`, `continuous_smul`, subdistributivity, and same-sign distributivity.
3. **Interval multiplication** (`Mul (NonemptyInterval ℝ)`): four-corner product enclosing
   pointwise multiplication `(a : Set ℝ) * (b : Set ℝ)`, with commutativity, associativity, and
   continuity.
4. **Markov difference** (`NonemptyInterval.markovSub`, `⊖ₘ`):
   `a ⊖ₘ b = unordered (a.fst - b.fst) (a.snd - b.snd)`, satisfying `a ⊖ₘ a = 0`,
   `0 ⊖ₘ a = (-1 : ℝ) • a = -a`, `‖a ⊖ₘ b‖ = dist a b`, equivariance under scalar multiplication
   and Minkowski translation, and continuity.
5. **Componentwise interval orderings** (`NonemptyInterval.compLe`, `NonemptyInterval.compStrictLe`,
   `NonemptyInterval.compLt`): partial, irreflexive-strict, and strong endpoint orderings, including
   the Markov difference equivalence `compLt a b ↔ compLt (a ⊖ₘ b) 0`, openness of `compLt`, and
   non-totality / non-cancellation separation witnesses.

## Main declarations

* `NonemptyInterval.unordered`, `NonemptyInterval.coe_unordered`, `NonemptyInterval.mem_unordered`.
* `NonemptyInterval.metricSpace`, `NonemptyInterval.dist_eq`, `NonemptyInterval.instNorm`,
  `NonemptyInterval.norm_eq`, `NonemptyInterval.norm_eq_dist_zero`,
  `NonemptyInterval.toProd_isometry`.
* `NonemptyInterval.instSMulReal`, `NonemptyInterval.instDistribSMulReal`,
  `NonemptyInterval.mem_smul_iff`, `NonemptyInterval.coe_smul`,
  `NonemptyInterval.norm_smul`, `NonemptyInterval.dist_smul`, `NonemptyInterval.continuous_smul`.
* `NonemptyInterval.instMulReal`, `NonemptyInterval.coe_mul`, `NonemptyInterval.mem_mul_of_mem`,
  `NonemptyInterval.pure_mul`, `NonemptyInterval.continuous_mul`.
* `NonemptyInterval.markovSub`, `NonemptyInterval.markovSub_self`,
  `NonemptyInterval.zero_markovSub`, `NonemptyInterval.zero_markovSub_eq_neg`,
  `NonemptyInterval.norm_markovSub`, `NonemptyInterval.smul_markovSub`,
  `NonemptyInterval.add_markovSub_add`, `NonemptyInterval.continuous_markovSub`.
* `NonemptyInterval.compLe`, `NonemptyInterval.compStrictLe`, `NonemptyInterval.compLt`,
  `NonemptyInterval.compLt_iff_markovSub_compLt_zero`, `NonemptyInterval.isOpen_compLt_left`,
  `NonemptyInterval.not_compLe_total`, `NonemptyInterval.exists_add_neg_ne_zero`.

## References

* Priyanka Roy, Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*,
  arXiv:1907.09940 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace NonemptyInterval

/-! ### Private real min/max helpers -/

private lemma mul_min_nonpos {c x y : ℝ} (hc : c ≤ 0) :
    c * min x y = max (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hc)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hc)]

private lemma mul_max_nonpos {c x y : ℝ} (hc : c ≤ 0) :
    c * max x y = min (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hc)]
  · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hc)]

/-! ### Unordered closed real intervals -/

/-- The unordered closed real interval `[a ∨ b] = [min a b, max a b]`. -/
def unordered (a b : ℝ) : NonemptyInterval ℝ :=
  ⟨(min a b, max a b), min_le_max⟩

/-- Definitional expansion of `NonemptyInterval.unordered`. -/
theorem unordered_def (a b : ℝ) :
    unordered a b = ⟨(min a b, max a b), min_le_max⟩ := rfl

@[simp, grind =]
theorem fst_unordered (a b : ℝ) : (unordered a b).fst = min a b := rfl

@[simp, grind =]
theorem snd_unordered (a b : ℝ) : (unordered a b).snd = max a b := rfl

theorem unordered_comm (a b : ℝ) : unordered a b = unordered b a := by
  ext <;> simp [min_comm, max_comm]

@[simp, grind =]
theorem unordered_self (a : ℝ) : unordered a a = pure a := by
  ext <;> simp

@[simp, grind =]
theorem unordered_of_le {a b : ℝ} (h : a ≤ b) :
    unordered a b = ⟨(a, b), h⟩ := by
  ext <;> simp [h]

@[simp, grind =]
theorem unordered_of_ge {a b : ℝ} (h : b ≤ a) :
    unordered a b = ⟨(b, a), h⟩ := by
  ext <;> simp [h]

@[simp, norm_cast]
theorem coe_unordered (a b : ℝ) :
    ((unordered a b : NonemptyInterval ℝ) : Set ℝ) = Set.uIcc a b := rfl

@[simp, grind =]
theorem mem_unordered {a b x : ℝ} :
    x ∈ unordered a b ↔ min a b ≤ x ∧ x ≤ max a b := Iff.rfl

theorem left_mem_unordered (a b : ℝ) : a ∈ unordered a b :=
  ⟨min_le_left a b, le_max_left a b⟩

theorem right_mem_unordered (a b : ℝ) : b ∈ unordered a b :=
  ⟨min_le_right a b, le_max_right a b⟩

theorem unordered_subset_iff {a b : ℝ} {s : NonemptyInterval ℝ} :
    unordered a b ≤ s ↔ a ∈ s ∧ b ∈ s := by
  simp only [le_def, fst_unordered, snd_unordered, mem_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨le_trans h1 (min_le_left a b), le_trans (le_max_left a b) h2⟩,
      ⟨le_trans h1 (min_le_right a b), le_trans (le_max_right a b) h2⟩⟩
  · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨le_min ha1 hb1, max_le ha2 hb2⟩

theorem unordered_eq_iff {a b c d : ℝ} :
    unordered a b = unordered c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [NonemptyInterval.ext_iff, Prod.ext_iff]
  simp only [fst_unordered, snd_unordered]
  constructor
  · rintro ⟨hmin, hmax⟩
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [min_eq_left hab, min_eq_left hcd] at hmin
      rw [max_eq_right hab, max_eq_right hcd] at hmax
      exact .inl ⟨hmin, hmax⟩
    · rw [min_eq_left hab, min_eq_right hcd] at hmin
      rw [max_eq_right hab, max_eq_left hcd] at hmax
      exact .inr ⟨hmin, hmax⟩
    · rw [min_eq_right hab, min_eq_left hcd] at hmin
      rw [max_eq_left hab, max_eq_right hcd] at hmax
      exact .inr ⟨hmax, hmin⟩
    · rw [min_eq_right hab, min_eq_right hcd] at hmin
      rw [max_eq_left hab, max_eq_left hcd] at hmax
      exact .inl ⟨hmax, hmin⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨min_comm _ _, max_comm _ _⟩

/-! ### Metric and norm structure -/

/-- The supremum metric on `NonemptyInterval ℝ` induced by `toProd : NonemptyInterval ℝ → ℝ × ℝ`,
given by `dist a b = max |a.fst - b.fst| |a.snd - b.snd|`. -/
instance metricSpace : MetricSpace (NonemptyInterval ℝ) :=
  MetricSpace.induced toProd toProd_injective inferInstance

/-- The interval norm `‖a‖ = max |a.fst| |a.snd|`. -/
instance instNorm : Norm (NonemptyInterval ℝ) :=
  ⟨fun a ↦ max |a.fst| |a.snd|⟩

theorem toProd_isometry : Isometry (toProd : NonemptyInterval ℝ → ℝ × ℝ) :=
  fun _ _ ↦ rfl

theorem dist_eq (a b : NonemptyInterval ℝ) :
    dist a b = max |a.fst - b.fst| |a.snd - b.snd| := rfl

theorem norm_eq (a : NonemptyInterval ℝ) :
    ‖a‖ = max |a.fst| |a.snd| := rfl

theorem norm_eq_dist_zero (a : NonemptyInterval ℝ) :
    ‖a‖ = dist a 0 := by
  simp [dist_eq, norm_eq]

@[simp]
theorem norm_nonneg (a : NonemptyInterval ℝ) : 0 ≤ ‖a‖ := by
  simp [norm_eq]

@[simp]
theorem norm_zero : ‖(0 : NonemptyInterval ℝ)‖ = 0 := by
  simp [norm_eq]

@[simp]
theorem norm_eq_zero {a : NonemptyInterval ℝ} : ‖a‖ = 0 ↔ a = 0 := by
  rw [norm_eq_dist_zero, dist_eq_zero]

@[simp]
theorem norm_pure (r : ℝ) : ‖pure r‖ = |r| := by
  simp [norm_eq]

@[simp]
theorem dist_pure (r s : ℝ) : dist (pure r) (pure s) = |r - s| := by
  simp [dist_eq]

@[simp]
theorem norm_neg (a : NonemptyInterval ℝ) : ‖-a‖ = ‖a‖ := by
  simp [norm_eq, max_comm]

theorem abs_fst_le_norm (a : NonemptyInterval ℝ) : |a.fst| ≤ ‖a‖ :=
  le_max_left _ _

theorem abs_snd_le_norm (a : NonemptyInterval ℝ) : |a.snd| ≤ ‖a‖ :=
  le_max_right _ _

theorem abs_mem_le_norm {a : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ a) : |x| ≤ ‖a‖ := by
  rw [abs_le]
  have h1 : -‖a‖ ≤ a.fst := (abs_le.mp (abs_fst_le_norm a)).1
  have h2 : a.snd ≤ ‖a‖ := (abs_le.mp (abs_snd_le_norm a)).2
  exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩

theorem norm_unordered (a b : ℝ) : ‖unordered a b‖ = max |a| |b| := by
  rcases le_total a b with h | h <;> simp [h, norm_eq, max_comm]

theorem dist_unordered_le (a b c d : ℝ) :
    dist (unordered a b) (unordered c d) ≤ max |a - c| |b - d| := by
  simp only [dist_eq, fst_unordered, snd_unordered]
  set M := max |a - c| |b - d|
  have h1 : |a - c| ≤ M := le_max_left _ _
  have h2 : |b - d| ≤ M := le_max_right _ _
  rcases abs_le.mp h1 with ⟨ha1, ha2⟩
  rcases abs_le.mp h2 with ⟨hb1, hb2⟩
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
  · have hm : min c d ≤ min a b + M := by
      rw [min_add]
      exact min_le_min (by linarith) (by linarith)
    linarith
  · have hm : min a b ≤ min c d + M := by
      rw [min_add]
      exact min_le_min (by linarith) (by linarith)
    linarith
  · have hm : max c d ≤ max a b + M := by
      rw [max_add]
      exact max_le_max (by linarith) (by linarith)
    linarith
  · have hm : max a b ≤ max c d + M := by
      rw [max_add]
      exact max_le_max (by linarith) (by linarith)
    linarith

@[continuity, fun_prop]
theorem continuous_toProd : Continuous (toProd : NonemptyInterval ℝ → ℝ × ℝ) :=
  toProd_isometry.continuous

@[continuity, fun_prop]
theorem continuous_fst : Continuous (fun a : NonemptyInterval ℝ ↦ a.fst) :=
  _root_.continuous_fst.comp continuous_toProd

@[continuity, fun_prop]
theorem continuous_snd : Continuous (fun a : NonemptyInterval ℝ ↦ a.snd) :=
  _root_.continuous_snd.comp continuous_toProd

@[continuity, fun_prop]
theorem continuous_pure : Continuous (pure : ℝ → NonemptyInterval ℝ) :=
  continuous_induced_rng.2 (continuous_id.prodMk continuous_id)

theorem isometry_pure : Isometry (pure : ℝ → NonemptyInterval ℝ) :=
  isometry_iff_dist_eq.mpr fun r s ↦ (dist_pure r s).trans (Real.dist_eq r s).symm

@[continuity, fun_prop]
theorem continuous_add :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1 + p.2) :=
  continuous_induced_rng.2
    (((continuous_fst.comp _root_.continuous_fst).add
      (continuous_fst.comp _root_.continuous_snd)).prodMk
      ((continuous_snd.comp _root_.continuous_fst).add
        (continuous_snd.comp _root_.continuous_snd)))

@[continuity, fun_prop]
theorem continuous_neg : Continuous (fun a : NonemptyInterval ℝ ↦ -a) :=
  continuous_induced_rng.2 (continuous_snd.neg.prodMk continuous_fst.neg)

theorem continuous_unordered :
    Continuous (fun p : ℝ × ℝ ↦ unordered p.1 p.2) :=
  continuous_induced_rng.2
    ((_root_.continuous_fst.min _root_.continuous_snd).prodMk
      (_root_.continuous_fst.max _root_.continuous_snd))

theorem tendsto_iff_endpoints {α : Type*} {l : Filter α}
    {f : α → NonemptyInterval ℝ} {a : NonemptyInterval ℝ} :
    Tendsto f l (𝓝 a) ↔
      Tendsto (fun x ↦ (f x).fst) l (𝓝 a.fst) ∧ Tendsto (fun x ↦ (f x).snd) l (𝓝 a.snd) := by
  constructor
  · intro h
    exact ⟨(continuous_fst.tendsto a).comp h, (continuous_snd.tendsto a).comp h⟩
  · rintro ⟨h1, h2⟩
    rw [Metric.tendsto_nhds] at h1 h2 ⊢
    intro ε hε
    filter_upwards [h1 ε hε, h2 ε hε] with x hx1 hx2
    rw [dist_eq, max_lt_iff]
    exact ⟨hx1, hx2⟩

/-! ### Scalar multiplication and interval multiplication -/

/-- Scalar multiplication of a compact real interval by `c : ℝ`:
`c • a = unordered (c * a.fst) (c * a.snd)`. -/
instance instSMulReal : SMul ℝ (NonemptyInterval ℝ) :=
  ⟨fun c a ↦ unordered (c * a.fst) (c * a.snd)⟩

theorem smul_def (c : ℝ) (a : NonemptyInterval ℝ) :
    c • a = unordered (c * a.fst) (c * a.snd) := rfl

@[simp, grind =]
theorem fst_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    (c • a).fst = min (c * a.fst) (c * a.snd) := rfl

@[simp, grind =]
theorem snd_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    (c • a).snd = max (c * a.fst) (c * a.snd) := rfl

theorem smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : NonemptyInterval ℝ) :
    c • a = ⟨(c * a.fst, c * a.snd), mul_le_mul_of_nonneg_left a.fst_le_snd hc⟩ :=
  unordered_of_le (mul_le_mul_of_nonneg_left a.fst_le_snd hc)

theorem smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : NonemptyInterval ℝ) :
    c • a = ⟨(c * a.snd, c * a.fst), mul_le_mul_of_nonpos_left a.fst_le_snd hc⟩ :=
  unordered_of_ge (mul_le_mul_of_nonpos_left a.fst_le_snd hc)

@[simp, grind =]
theorem smul_pure (c r : ℝ) : c • pure r = pure (c * r) := by
  ext <;> simp

@[simp, grind =]
theorem zero_smul (a : NonemptyInterval ℝ) : (0 : ℝ) • a = 0 := by
  ext <;> simp

@[simp, grind =]
theorem smul_zero (c : ℝ) : c • (0 : NonemptyInterval ℝ) = 0 := by
  ext <;> simp

theorem neg_one_smul (a : NonemptyInterval ℝ) : (-1 : ℝ) • a = -a := by
  ext <;> simp [smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

@[simp, grind =]
theorem neg_smul (c : ℝ) (a : NonemptyInterval ℝ) : (-c) • a = -(c • a) := by
  ext
  · simp only [fst_smul, fst_neg, snd_smul, neg_mul, min_neg_neg]
  · simp only [snd_smul, snd_neg, fst_smul, neg_mul, max_neg_neg]

@[simp, grind =]
theorem smul_neg (c : ℝ) (a : NonemptyInterval ℝ) : c • (-a) = -(c • a) := by
  ext
  · simp only [fst_smul, fst_neg, snd_neg, snd_smul, mul_neg, min_neg_neg, min_comm]
  · simp only [snd_smul, snd_neg, fst_neg, fst_smul, mul_neg, max_neg_neg, max_comm]

theorem mul_smul_real (c₁ c₂ : ℝ) (a : NonemptyInterval ℝ) :
    (c₁ * c₂) • a = c₁ • (c₂ • a) := by
  rcases le_total 0 c₁ with h1 | h1 <;> rcases le_total 0 c₂ with h2 | h2
  · rw [smul_of_nonneg (mul_nonneg h1 h2), smul_of_nonneg h2, smul_of_nonneg h1]
    ext <;> simp [mul_assoc]
  · rw [smul_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 h2), smul_of_nonpos h2,
      smul_of_nonneg h1]
    ext <;> simp [mul_assoc]
  · rw [smul_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 h2), smul_of_nonneg h2,
      smul_of_nonpos h1]
    ext <;> simp [mul_assoc]
  · rw [smul_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2), smul_of_nonpos h2,
      smul_of_nonpos h1]
    ext <;> simp [mul_assoc]

instance instMulActionReal : MulAction ℝ (NonemptyInterval ℝ) where
  one_smul a := by
    ext <;> simp [smul_of_nonneg zero_le_one]
  mul_smul := mul_smul_real

theorem smul_add_real (c : ℝ) (a b : NonemptyInterval ℝ) :
    c • (a + b) = c • a + c • b := by
  rcases le_total 0 c with hc | hc
  · simp only [smul_of_nonneg hc]
    ext <;> simp [mul_add]
  · simp only [smul_of_nonpos hc]
    ext <;> simp [mul_add]

instance instDistribSMulReal : DistribSMul ℝ (NonemptyInterval ℝ) where
  smul_zero := smul_zero
  smul_add := smul_add_real

@[simp, norm_cast]
theorem coe_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    ((c • a : NonemptyInterval ℝ) : Set ℝ) = (c * ·) '' (a : Set ℝ) := by
  ext x
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [smul_of_nonpos hc.le]
    simp only [coe_def, mem_Icc, mem_image]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨x / c, ⟨?_, ?_⟩, mul_div_cancel₀ x hc.ne⟩
      · exact (le_div_iff_of_neg hc).mpr (by simpa [mul_comm] using hx2)
      · exact (div_le_iff_of_neg hc).mpr (by simpa [mul_comm] using hx1)
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨mul_le_mul_of_nonpos_left hy2 hc.le, mul_le_mul_of_nonpos_left hy1 hc.le⟩
  · simp only [zero_smul, coe_zero, Set.mem_zero, mem_image, zero_mul]
    exact ⟨fun hx ↦ ⟨a.fst, left_mem_Icc.mpr a.fst_le_snd, hx.symm⟩,
      fun ⟨_, _, hy⟩ ↦ hy.symm⟩
  · rw [smul_of_nonneg hc.le]
    simp only [coe_def, mem_Icc, mem_image]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨x / c, ⟨?_, ?_⟩, mul_div_cancel₀ x hc.ne'⟩
      · exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hx1)
      · exact (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hx2)
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨mul_le_mul_of_nonneg_left hy1 hc.le, mul_le_mul_of_nonneg_left hy2 hc.le⟩

theorem mem_smul_iff {c : ℝ} {a : NonemptyInterval ℝ} {x : ℝ} :
    x ∈ c • a ↔ ∃ y ∈ a, c * y = x := by
  rw [← SetLike.mem_coe, coe_smul, mem_image]
  rfl

theorem smul_mem_smul {c x : ℝ} {a : NonemptyInterval ℝ} (hx : x ∈ a) :
    c * x ∈ c • a :=
  mem_smul_iff.mpr ⟨x, hx, rfl⟩

theorem smul_mono {c : ℝ} {a b : NonemptyInterval ℝ} (h : a ≤ b) :
    c • a ≤ c • b := by
  rw [← coe_subset_coe, coe_smul, coe_smul]
  exact Set.image_mono (coe_subset_coe.mpr h)

theorem add_smul_le (c₁ c₂ : ℝ) (a : NonemptyInterval ℝ) :
    (c₁ + c₂) • a ≤ c₁ • a + c₂ • a := by
  rw [← coe_subset_coe]
  intro x hx
  rcases mem_smul_iff.mp hx with ⟨y, hy, rfl⟩
  rw [add_mul]
  exact ⟨add_le_add (smul_mem_smul hy).1 (smul_mem_smul hy).1,
    add_le_add (smul_mem_smul hy).2 (smul_mem_smul hy).2⟩

theorem add_smul_of_mul_nonneg {c₁ c₂ : ℝ} (h : 0 ≤ c₁ * c₂) (a : NonemptyInterval ℝ) :
    (c₁ + c₂) • a = c₁ • a + c₂ • a := by
  rcases le_total 0 c₁ with h1 | h1
  · rcases h1.eq_or_lt with rfl | h1lt
    · simp
    · have h2 : 0 ≤ c₂ := nonneg_of_mul_nonneg_right h h1lt
      simp only [smul_of_nonneg (add_nonneg h1lt.le h2), smul_of_nonneg h1lt.le,
        smul_of_nonneg h2]
      ext <;> simp [add_mul]
  · rcases h1.eq_or_lt with rfl | h1lt
    · simp
    · have h2 : c₂ ≤ 0 := nonpos_of_mul_nonneg_right h h1lt
      simp only [smul_of_nonpos (add_nonpos h1lt.le h2), smul_of_nonpos h1lt.le,
        smul_of_nonpos h2]
      ext <;> simp [add_mul]

theorem smul_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =]
theorem norm_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    ‖c • a‖ = |c| * ‖a‖ := by
  rw [smul_def, norm_unordered, norm_eq, abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

@[simp, grind =]
theorem dist_smul (c : ℝ) (a b : NonemptyInterval ℝ) :
    dist (c • a) (c • b) = |c| * dist a b := by
  rcases le_total 0 c with hc | hc
  · simp only [smul_of_nonneg hc, dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc,
      mul_max_of_nonneg _ _ hc]
  · simp only [smul_of_nonpos hc, dist_eq, ← mul_sub, abs_mul, abs_of_nonpos hc,
      mul_max_of_nonneg _ _ (neg_nonneg.mpr hc), max_comm]

@[continuity, fun_prop]
theorem continuous_smul : Continuous (fun p : ℝ × NonemptyInterval ℝ ↦ p.1 • p.2) :=
  continuous_unordered.comp
    ((_root_.continuous_fst.mul (continuous_fst.comp _root_.continuous_snd)).prodMk
      (_root_.continuous_fst.mul (continuous_snd.comp _root_.continuous_snd)))

/-- Interval multiplication on `NonemptyInterval ℝ`, enclosing all products `x * y` for `x ∈ a`
and `y ∈ b`. -/
instance instMulReal : Mul (NonemptyInterval ℝ) :=
  ⟨fun a b ↦
    ⟨(min (min (a.fst * b.fst) (a.fst * b.snd)) (min (a.snd * b.fst) (a.snd * b.snd)),
      max (max (a.fst * b.fst) (a.fst * b.snd)) (max (a.snd * b.fst) (a.snd * b.snd))),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))⟩⟩

@[simp, grind =]
theorem fst_mul_eq (a b : NonemptyInterval ℝ) :
    (a * b).fst =
      min (min (a.fst * b.fst) (a.fst * b.snd)) (min (a.snd * b.fst) (a.snd * b.snd)) := rfl

@[simp, grind =]
theorem snd_mul_eq (a b : NonemptyInterval ℝ) :
    (a * b).snd =
      max (max (a.fst * b.fst) (a.fst * b.snd)) (max (a.snd * b.fst) (a.snd * b.snd)) := rfl

theorem mem_mul_of_mem {a b : NonemptyInterval ℝ} {x y : ℝ} (hx : x ∈ a) (hy : y ∈ b) :
    x * y ∈ a * b := by
  have hrow : ∀ t : ℝ, min (t * b.fst) (t * b.snd) ≤ t * y ∧ t * y ≤ max (t * b.fst) (t * b.snd) :=
    fun t ↦ by
      rcases le_total 0 t with ht | ht
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ht),
          le_trans (mul_le_mul_of_nonneg_left hy.2 ht) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ht),
          le_trans (mul_le_mul_of_nonpos_left hy.1 ht) (le_max_left _ _)⟩
  have hcol : min (a.fst * y) (a.snd * y) ≤ x * y ∧ x * y ≤ max (a.fst * y) (a.snd * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  refine ⟨?_, ?_⟩
  · rw [fst_mul_eq]
    exact le_trans (min_le_min (hrow a.fst).1 (hrow a.snd).1) hcol.1
  · rw [snd_mul_eq]
    exact le_trans hcol.2 (max_le_max (hrow a.fst).2 (hrow a.snd).2)

@[simp, norm_cast]
theorem coe_mul (a b : NonemptyInterval ℝ) :
    ((a * b : NonemptyInterval ℝ) : Set ℝ) = (a : Set ℝ) * (b : Set ℝ) := by
  apply Subset.antisymm
  · intro z hz
    have hcomp : Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
      _root_.continuous_fst.mul _root_.continuous_snd
    have him : (a : Set ℝ) * (b : Set ℝ) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2) '' ((a : Set ℝ) ×ˢ (b : Set ℝ)) := by
      ext w
      simp [Set.mem_mul]
    have hconn : IsPreconnected ((a : Set ℝ) * (b : Set ℝ)) := by
      rw [him]
      have hcA : IsPreconnected (a : Set ℝ) := (isConnected_Icc a.fst_le_snd).isPreconnected
      have hcB : IsPreconnected (b : Set ℝ) := (isConnected_Icc b.fst_le_snd).isPreconnected
      exact (hcA.prod hcB).image _ hcomp.continuousOn
    have h1 : a.fst * b.fst ∈ (a : Set ℝ) * (b : Set ℝ) :=
      Set.mul_mem_mul (left_mem_Icc.mpr a.fst_le_snd) (left_mem_Icc.mpr b.fst_le_snd)
    have h2 : a.fst * b.snd ∈ (a : Set ℝ) * (b : Set ℝ) :=
      Set.mul_mem_mul (left_mem_Icc.mpr a.fst_le_snd) (right_mem_Icc.mpr b.fst_le_snd)
    have h3 : a.snd * b.fst ∈ (a : Set ℝ) * (b : Set ℝ) :=
      Set.mul_mem_mul (right_mem_Icc.mpr a.fst_le_snd) (left_mem_Icc.mpr b.fst_le_snd)
    have h4 : a.snd * b.snd ∈ (a : Set ℝ) * (b : Set ℝ) :=
      Set.mul_mem_mul (right_mem_Icc.mpr a.fst_le_snd) (right_mem_Icc.mpr b.fst_le_snd)
    have hu : (a * b).fst ∈ (a : Set ℝ) * (b : Set ℝ) := by
      rw [fst_mul_eq]
      rcases min_cases (min (a.fst * b.fst) (a.fst * b.snd))
          (min (a.snd * b.fst) (a.snd * b.snd)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rcases min_cases (a.fst * b.fst) (a.fst * b.snd) with ⟨hm1, _⟩ | ⟨hm1, _⟩
        · rwa [hm, hm1]
        · rwa [hm, hm1]
      · rcases min_cases (a.snd * b.fst) (a.snd * b.snd) with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · rwa [hm, hm2]
        · rwa [hm, hm2]
    have hv : (a * b).snd ∈ (a : Set ℝ) * (b : Set ℝ) := by
      rw [snd_mul_eq]
      rcases max_cases (max (a.fst * b.fst) (a.fst * b.snd))
          (max (a.snd * b.fst) (a.snd * b.snd)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rcases max_cases (a.fst * b.fst) (a.fst * b.snd) with ⟨hm1, _⟩ | ⟨hm1, _⟩
        · rwa [hm, hm1]
        · rwa [hm, hm1]
      · rcases max_cases (a.snd * b.fst) (a.snd * b.snd) with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · rwa [hm, hm2]
        · rwa [hm, hm2]
    exact hconn.Icc_subset hu hv hz
  · rintro z ⟨x, hx, y, hy, rfl⟩
    exact mem_mul_of_mem hx hy

@[simp, grind =]
theorem pure_mul (c : ℝ) (a : NonemptyInterval ℝ) : pure c * a = c • a := by
  apply SetLike.coe_injective
  rw [coe_mul, coe_pure, coe_smul, Set.singleton_mul]

@[simp, grind =]
theorem mul_pure (a : NonemptyInterval ℝ) (c : ℝ) : a * pure c = c • a := by
  apply SetLike.coe_injective
  rw [coe_mul, coe_pure, coe_smul, Set.mul_singleton]
  ext x
  simp [mul_comm]

theorem mul_comm_real (a b : NonemptyInterval ℝ) : a * b = b * a := by
  apply SetLike.coe_injective
  rw [coe_mul, coe_mul, mul_comm]

theorem mul_assoc_real (a b c : NonemptyInterval ℝ) : (a * b) * c = a * (b * c) := by
  apply SetLike.coe_injective
  rw [coe_mul, coe_mul, coe_mul, coe_mul, mul_assoc]

@[continuity, fun_prop]
theorem continuous_mul :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1 * p.2) := by
  refine continuous_induced_rng.2 ?_
  have h11 : Continuous fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.fst * p.2.fst :=
    (continuous_fst.comp _root_.continuous_fst).mul (continuous_fst.comp _root_.continuous_snd)
  have h12 : Continuous fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.fst * p.2.snd :=
    (continuous_fst.comp _root_.continuous_fst).mul (continuous_snd.comp _root_.continuous_snd)
  have h21 : Continuous fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.snd * p.2.fst :=
    (continuous_snd.comp _root_.continuous_fst).mul (continuous_fst.comp _root_.continuous_snd)
  have h22 : Continuous fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ p.1.snd * p.2.snd :=
    (continuous_snd.comp _root_.continuous_fst).mul (continuous_snd.comp _root_.continuous_snd)
  exact ((h11.min h12).min (h21.min h22)).prodMk ((h11.max h12).max (h21.max h22))

/-! ### Markov difference -/

/-- The Markov difference (also known as the generalized Hukuhara difference on compact intervals):
`a ⊖ₘ b = [min (a.fst - b.fst) (a.snd - b.snd), max (a.fst - b.fst) (a.snd - b.snd)]`. -/
def markovSub (a b : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  unordered (a.fst - b.fst) (a.snd - b.snd)

/-- Scoped infix notation `⊖ₘ` for Markov difference `NonemptyInterval.markovSub`. -/
scoped[IntervalCalculus] infixl:65 " ⊖ₘ " => NonemptyInterval.markovSub

/-- Definitional expansion of `NonemptyInterval.markovSub`. -/
theorem markovSub_def (a b : NonemptyInterval ℝ) :
    markovSub a b = unordered (a.fst - b.fst) (a.snd - b.snd) := rfl

@[simp, grind =]
theorem fst_markovSub (a b : NonemptyInterval ℝ) :
    (markovSub a b).fst = min (a.fst - b.fst) (a.snd - b.snd) := rfl

@[simp, grind =]
theorem snd_markovSub (a b : NonemptyInterval ℝ) :
    (markovSub a b).snd = max (a.fst - b.fst) (a.snd - b.snd) := rfl

@[simp, grind =]
theorem markovSub_self (a : NonemptyInterval ℝ) : markovSub a a = 0 := by
  ext <;> simp

@[simp, grind =]
theorem markovSub_zero (a : NonemptyInterval ℝ) : markovSub a 0 = a := by
  ext <;> simp [a.fst_le_snd]

@[simp, grind =]
theorem zero_markovSub_eq_neg (a : NonemptyInterval ℝ) : markovSub 0 a = -a := by
  ext <;> simp [a.fst_le_snd]

theorem zero_markovSub (a : NonemptyInterval ℝ) : markovSub 0 a = (-1 : ℝ) • a := by
  rw [zero_markovSub_eq_neg, neg_one_smul]

theorem markovSub_comm_neg (a b : NonemptyInterval ℝ) :
    markovSub a b = -markovSub b a := by
  ext
  · simp only [fst_markovSub, fst_neg, snd_markovSub, min_def, max_def]; split_ifs <;> linarith
  · simp only [snd_markovSub, snd_neg, fst_markovSub, min_def, max_def]; split_ifs <;> linarith

@[simp, grind =]
theorem markovSub_pure (r s : ℝ) : markovSub (pure r) (pure s) = pure (r - s) := by
  ext <;> simp

@[simp, grind =]
theorem add_markovSub_add (a b c : NonemptyInterval ℝ) :
    markovSub (a + c) (b + c) = markovSub a b := by
  ext <;> simp

@[simp, grind =]
theorem add_markovSub_add_left (c a b : NonemptyInterval ℝ) :
    markovSub (c + a) (c + b) = markovSub a b := by
  ext <;> simp

@[simp, grind =]
theorem smul_markovSub (c : ℝ) (a b : NonemptyInterval ℝ) :
    c • markovSub a b = markovSub (c • a) (c • b) := by
  rcases le_total 0 c with hc | hc
  · rw [smul_of_nonneg hc, smul_of_nonneg hc, smul_of_nonneg hc]
    ext
    · change c * (markovSub a b).fst = (markovSub _ _).fst
      rw [fst_markovSub, fst_markovSub, mul_min_of_nonneg _ _ hc, mul_sub, mul_sub]
    · change c * (markovSub a b).snd = (markovSub _ _).snd
      rw [snd_markovSub, snd_markovSub, mul_max_of_nonneg _ _ hc, mul_sub, mul_sub]
  · rw [smul_of_nonpos hc, smul_of_nonpos hc, smul_of_nonpos hc]
    ext
    · change c * (markovSub a b).snd = (markovSub _ _).fst
      rw [snd_markovSub, mul_max_nonpos hc, fst_markovSub, mul_sub, mul_sub, min_comm]
    · change c * (markovSub a b).fst = (markovSub _ _).snd
      rw [fst_markovSub, mul_min_nonpos hc, snd_markovSub, mul_sub, mul_sub, max_comm]

@[simp, grind =]
theorem norm_markovSub (a b : NonemptyInterval ℝ) :
    ‖markovSub a b‖ = dist a b := by
  rw [markovSub_def, norm_unordered, dist_eq]

@[simp]
theorem markovSub_eq_zero_iff {a b : NonemptyInterval ℝ} :
    markovSub a b = 0 ↔ a = b := by
  rw [← norm_eq_zero, norm_markovSub, dist_eq_zero]

theorem fst_sub_mem_markovSub (a b : NonemptyInterval ℝ) :
    a.fst - b.fst ∈ markovSub a b :=
  left_mem_unordered _ _

theorem snd_sub_mem_markovSub (a b : NonemptyInterval ℝ) :
    a.snd - b.snd ∈ markovSub a b :=
  right_mem_unordered _ _

theorem dist_markovSub_le (a b c d : NonemptyInterval ℝ) :
    dist (markovSub a b) (markovSub c d) ≤ dist a c + dist b d := by
  refine le_trans (dist_unordered_le (a.fst - b.fst) (a.snd - b.snd)
    (c.fst - d.fst) (c.snd - d.snd)) ?_
  refine max_le ?_ ?_
  · calc |(a.fst - b.fst) - (c.fst - d.fst)|
        = |(a.fst - c.fst) - (b.fst - d.fst)| := by ring_nf
      _ ≤ |a.fst - c.fst| + |b.fst - d.fst| := abs_sub _ _
      _ ≤ dist a c + dist b d := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |(a.snd - b.snd) - (c.snd - d.snd)|
        = |(a.snd - c.snd) - (b.snd - d.snd)| := by ring_nf
      _ ≤ |a.snd - c.snd| + |b.snd - d.snd| := abs_sub _ _
      _ ≤ dist a c + dist b d := add_le_add (le_max_right _ _) (le_max_right _ _)

@[continuity, fun_prop]
theorem continuous_markovSub :
    Continuous (fun p : NonemptyInterval ℝ × NonemptyInterval ℝ ↦ markovSub p.1 p.2) :=
  continuous_unordered.comp
    (((continuous_fst.comp _root_.continuous_fst).sub
      (continuous_fst.comp _root_.continuous_snd)).prodMk
      ((continuous_snd.comp _root_.continuous_fst).sub
        (continuous_snd.comp _root_.continuous_snd)))

/-! ### Componentwise interval orderings -/

/-- Componentwise weak interval ordering: `a.fst ≤ b.fst ∧ a.snd ≤ b.snd`. -/
def compLe (a b : NonemptyInterval ℝ) : Prop :=
  a.fst ≤ b.fst ∧ a.snd ≤ b.snd

/-- Componentwise irreflexive interval ordering (`⪯`):
`a.fst ≤ b.fst ∧ a.snd ≤ b.snd ∧ a ≠ b`. -/
def compStrictLe (a b : NonemptyInterval ℝ) : Prop :=
  a.fst ≤ b.fst ∧ a.snd ≤ b.snd ∧ a ≠ b

/-- Componentwise strict interval ordering (`≺`):
`a.fst < b.fst ∧ a.snd < b.snd`. -/
def compLt (a b : NonemptyInterval ℝ) : Prop :=
  a.fst < b.fst ∧ a.snd < b.snd

/-- Scoped infix notation `≤ᵢ` for componentwise weak interval ordering `compLe`. -/
scoped[IntervalCalculus] infix:50 " ≤ᵢ " => NonemptyInterval.compLe
/-- Scoped infix notation `⪯ᵢ` for componentwise irreflexive interval ordering `compStrictLe`. -/
scoped[IntervalCalculus] infix:50 " ⪯ᵢ " => NonemptyInterval.compStrictLe
/-- Scoped infix notation `≺ᵢ` for componentwise strict interval ordering `compLt`. -/
scoped[IntervalCalculus] infix:50 " ≺ᵢ " => NonemptyInterval.compLt

theorem compLe_def (a b : NonemptyInterval ℝ) :
    compLe a b ↔ a.fst ≤ b.fst ∧ a.snd ≤ b.snd := Iff.rfl

theorem compStrictLe_def (a b : NonemptyInterval ℝ) :
    compStrictLe a b ↔ a.fst ≤ b.fst ∧ a.snd ≤ b.snd ∧ a ≠ b := Iff.rfl

theorem compLt_def (a b : NonemptyInterval ℝ) :
    compLt a b ↔ a.fst < b.fst ∧ a.snd < b.snd := Iff.rfl

@[simp, grind =]
theorem compLe_pure_iff {r s : ℝ} : compLe (pure r) (pure s) ↔ r ≤ s := by
  simp [compLe]

@[simp, grind =]
theorem compStrictLe_pure_iff {r s : ℝ} : compStrictLe (pure r) (pure s) ↔ r < s := by
  simp only [compStrictLe, ne_eq, pure_injective.eq_iff]
  exact ⟨fun ⟨h1, _, hne⟩ ↦ lt_of_le_of_ne h1 hne, fun h ↦ ⟨h.le, h.le, h.ne⟩⟩

@[simp, grind =]
theorem compLt_pure_iff {r s : ℝ} : compLt (pure r) (pure s) ↔ r < s := by
  simp [compLt]

@[simp]
theorem compLe_refl (a : NonemptyInterval ℝ) : compLe a a :=
  ⟨le_rfl, le_rfl⟩

theorem compLe_trans {a b c : NonemptyInterval ℝ} (hab : compLe a b) (hbc : compLe b c) :
    compLe a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem compLe_antisymm {a b : NonemptyInterval ℝ} (hab : compLe a b) (hba : compLe b a) :
    a = b := by
  ext <;> [exact le_antisymm hab.1 hba.1; exact le_antisymm hab.2 hba.2]

theorem compStrictLe_irrefl (a : NonemptyInterval ℝ) : ¬ compStrictLe a a :=
  fun h ↦ h.2.2 rfl

theorem compStrictLe.compLe {a b : NonemptyInterval ℝ} (h : compStrictLe a b) : compLe a b :=
  ⟨h.1, h.2.1⟩

theorem compStrictLe_trans {a b c : NonemptyInterval ℝ}
    (hab : compStrictLe a b) (hbc : compStrictLe b c) : compStrictLe a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
    fun h ↦ hab.2.2 (compLe_antisymm hab.compLe (h ▸ hbc.compLe))⟩

theorem compLt.compStrictLe {a b : NonemptyInterval ℝ} (h : compLt a b) : compStrictLe a b :=
  ⟨h.1.le, h.2.le, fun heq ↦ h.1.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq)⟩

theorem compLt.compLe {a b : NonemptyInterval ℝ} (h : compLt a b) : compLe a b :=
  h.compStrictLe.compLe

theorem compLt_irrefl (a : NonemptyInterval ℝ) : ¬ compLt a a :=
  fun h ↦ lt_irrefl a.fst h.1

theorem compLt_trans {a b c : NonemptyInterval ℝ} (hab : compLt a b) (hbc : compLt b c) :
    compLt a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem compLt_of_compLt_of_compLe {a b c : NonemptyInterval ℝ}
    (hab : compLt a b) (hbc : compLe b c) : compLt a c :=
  ⟨lt_of_lt_of_le hab.1 hbc.1, lt_of_lt_of_le hab.2 hbc.2⟩

theorem compLt_of_compLe_of_compLt {a b c : NonemptyInterval ℝ}
    (hab : compLe a b) (hbc : compLt b c) : compLt a c :=
  ⟨lt_of_le_of_lt hab.1 hbc.1, lt_of_le_of_lt hab.2 hbc.2⟩

@[simp, grind =]
theorem compLt_zero_iff {a : NonemptyInterval ℝ} : compLt a 0 ↔ a.snd < 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt a.fst_le_snd h, h⟩⟩

@[simp, grind =]
theorem zero_compLt_iff {a : NonemptyInterval ℝ} : compLt 0 a ↔ 0 < a.fst :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le h a.fst_le_snd⟩⟩

theorem compLt_zero_of_mem_neg {a : NonemptyInterval ℝ} (h : ∀ x ∈ a, x < 0) :
    compLt a 0 :=
  compLt_zero_iff.mpr (h a.snd (right_mem_Icc.mpr a.fst_le_snd))

theorem forall_neg_of_compLt_zero {a : NonemptyInterval ℝ} (h : compLt a 0) :
    ∀ x ∈ a, x < 0 := fun _ hx ↦
  lt_of_le_of_lt hx.2 (compLt_zero_iff.mp h)

theorem compLt_iff_markovSub_compLt_zero (a b : NonemptyInterval ℝ) :
    compLt a b ↔ compLt (markovSub a b) 0 := by
  simp only [compLt, fst_markovSub, snd_markovSub, toProd_zero, Prod.fst_zero, Prod.snd_zero,
    min_lt_iff, max_lt_iff, sub_lt_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨.inl h1, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩

theorem compLt_add_of_compLt {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ}
    (h₁ : compLt a₁ b₁) (h₂ : compLt a₂ b₂) : compLt (a₁ + a₂) (b₁ + b₂) :=
  ⟨add_lt_add h₁.1 h₂.1, add_lt_add h₁.2 h₂.2⟩

theorem compLt_zero_of_subset {a b : NonemptyInterval ℝ} (hab : a ≤ b) (hb : compLt b 0) :
    compLt a 0 :=
  compLt_zero_iff.mpr (lt_of_le_of_lt hab.2 (compLt_zero_iff.mp hb))

theorem compLt_smul_zero_of_pos {c : ℝ} (hc : 0 < c) {a : NonemptyInterval ℝ}
    (ha : compLt a 0) : compLt (c • a) 0 := by
  rw [smul_of_nonneg hc.le, compLt_zero_iff]
  exact mul_neg_of_pos_of_neg hc (compLt_zero_iff.mp ha)

theorem compLt_smul_zero_of_neg {c : ℝ} (hc : c < 0) {a : NonemptyInterval ℝ}
    (ha : compLt 0 a) : compLt (c • a) 0 := by
  rw [smul_of_nonpos hc.le, compLt_zero_iff]
  exact mul_neg_of_neg_of_pos hc (zero_compLt_iff.mp ha)

theorem isOpen_compLt_left (b : NonemptyInterval ℝ) :
    IsOpen {a : NonemptyInterval ℝ | compLt a b} := by
  have h1 : IsOpen {a : NonemptyInterval ℝ | a.fst < b.fst} :=
    isOpen_lt continuous_fst continuous_const
  have h2 : IsOpen {a : NonemptyInterval ℝ | a.snd < b.snd} :=
    isOpen_lt continuous_snd continuous_const
  exact h1.inter h2

theorem isOpen_compLt_zero :
    IsOpen {a : NonemptyInterval ℝ | compLt a 0} :=
  isOpen_compLt_left 0

theorem compLt_of_subset_iUnion {ι : Type*} {s : Set ι}
    {a : NonemptyInterval ℝ} {f : ι → NonemptyInterval ℝ}
    (hsub : (a : Set ℝ) ⊆ ⋃ i ∈ s, (f i : Set ℝ))
    (hf : ∀ i ∈ s, compLt (f i) 0) : compLt a 0 := by
  refine compLt_zero_of_mem_neg fun x hx ↦ ?_
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsub hx)
  exact forall_neg_of_compLt_zero (hf i hi) x hxi

/-! ### Separating non-totality and non-cancellation witnesses -/

/-- The componentwise ordering `compLe` is not total: `[0, 3]` and `[1, 2]` are incomparable. -/
theorem not_compLe_total :
    ∃ a b : NonemptyInterval ℝ, ¬ compLe a b ∧ ¬ compLe b a := by
  refine ⟨⟨(0, 3), by norm_num⟩, ⟨(1, 2), by norm_num⟩, ?_, ?_⟩
  · intro h
    linarith [h.2]
  · intro h
    linarith [h.1]

/-- Standard Minkowski subtraction does not cancel nondegenerate intervals, whereas `markovSub`
always cancels to `0`. -/
theorem exists_add_neg_ne_zero :
    ∃ a : NonemptyInterval ℝ, a + (-a) ≠ 0 ∧ markovSub a a = 0 := by
  refine ⟨⟨(0, 1), by norm_num⟩, ?_, markovSub_self _⟩
  intro h
  have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) h
  change (0 : ℝ) + (-1) = 0 at hfst
  norm_num at hfst

end NonemptyInterval
