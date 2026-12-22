/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PaperLib.Analysis.Convex.LogConvex

import Mathlib.Analysis.MeanInequalities

/-!
# Logarithmically Concave Functions and Second-Derivative Characterizations

This module develops the theory of logarithmically concave real-valued functions
(`Convex.LogConcaveOn`) on convex subsets of real modules, complementing
`PaperLib.Analysis.Convex.LogConvex`:

1. **Definition, structural API, and logarithmic / reciprocal bridges**:
   `Convex.LogConcaveOn s f` requires `Convex ℝ s`, strict positivity `0 < f x` on `s`, and
   the multiplicative reverse Jensen inequality `f x ^ a * f y ^ b ≤ f (a • x + b • y)` for
   `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. We provide `Convex.logConcaveOn_def`,
   `Convex.logConcaveOn_iff`, accessors (`Convex.LogConcaveOn.convex`, `Convex.LogConcaveOn.pos`,
   `Convex.LogConcaveOn.nonneg`, `Convex.LogConcaveOn.apply_ge`), congruence
   (`Convex.LogConcaveOn.congr`), subset restriction (`Convex.LogConcaveOn.subset`), `[0, 1]`
   segment forms (`Convex.LogConcaveOn.apply_one_sub_smul_add_smul_ge`,
   `Convex.LogConcaveOn.apply_one_sub_mul_add_mul_ge`), the equivalence with
   `ConcaveOn ℝ s (fun x ↦ Real.log (f x))` (`Convex.LogConcaveOn.concaveOn_log`,
   `Convex.ConcaveOn.logConcaveOn_of_log`, `Convex.logConcaveOn_iff_concaveOn_log`), and the
   reciprocal duality with `Convex.LogConvexOn` (`Convex.LogConcaveOn.logConvexOn_inv`,
   `Convex.LogConvexOn.logConcaveOn_inv`).
2. **Multiplicative, scaling, quotient, power, affine, and harmonic-mean closure**:
   positive constants (`Convex.logConcaveOn_const`), positive scaling
   (`Convex.LogConcaveOn.const_mul`, `Convex.LogConcaveOn.smul`), pointwise products
   (`Convex.LogConcaveOn.mul`, `Convex.LogConcaveOn.prod`), quotients by positive log-convex
   functions (`Convex.LogConcaveOn.div_of_logConvexOn`), nonnegative real and natural powers
   (`Convex.LogConcaveOn.rpow`, `Convex.LogConcaveOn.pow`), linear and affine pullbacks
   (`Convex.LogConcaveOn.comp_linearMap`, `Convex.LogConcaveOn.comp_affineMap`), and
   harmonic-mean closure `x ↦ (f x * g x) / (f x + g x)` (`Convex.LogConcaveOn.harmonicMean`).
3. **Second-derivative characterizations on `ℝ`**:
   for twice-differentiable positive functions on a convex subset `s ⊆ ℝ`, we prove
   sufficient conditions and characterizations in terms of `f'' * f ≤ (f') ^ 2` for
   `Convex.LogConcaveOn` (`Convex.logConcaveOn_of_hasDerivAt`,
   `Convex.logConcaveOn_of_deriv2_nonpos`, `Convex.logConcaveOn_iff_deriv2_nonpos`) and
   `(f') ^ 2 ≤ f'' * f` for `Convex.LogConvexOn` (`Convex.logConvexOn_of_hasDerivAt`,
   `Convex.logConvexOn_of_deriv2_nonneg`, `Convex.logConvexOn_iff_deriv2_nonneg`).

## Main declarations

* Definition & basic API: `Convex.LogConcaveOn`, `Convex.logConcaveOn_def`,
  `Convex.logConcaveOn_iff`, `Convex.LogConcaveOn.convex`, `Convex.LogConcaveOn.pos`,
  `Convex.LogConcaveOn.nonneg`, `Convex.LogConcaveOn.apply_ge`, `Convex.LogConcaveOn.congr`,
  `Convex.LogConcaveOn.subset`, `Convex.LogConcaveOn.apply_one_sub_smul_add_smul_ge`,
  `Convex.LogConcaveOn.apply_one_sub_mul_add_mul_ge`.
* Logarithmic & reciprocal bridges: `Convex.LogConcaveOn.concaveOn_log`,
  `Convex.ConcaveOn.logConcaveOn_of_log`, `Convex.logConcaveOn_iff_concaveOn_log`,
  `Convex.LogConcaveOn.logConvexOn_inv`, `Convex.LogConvexOn.logConcaveOn_inv`.
* Algebraic, affine & harmonic-mean closure: `Convex.logConcaveOn_const`,
  `Convex.LogConcaveOn.const_mul`, `Convex.LogConcaveOn.smul`, `Convex.LogConcaveOn.mul`,
  `Convex.LogConcaveOn.prod`, `Convex.LogConcaveOn.div_of_logConvexOn`,
  `Convex.LogConcaveOn.rpow`, `Convex.LogConcaveOn.pow`,
  `Convex.LogConcaveOn.comp_linearMap`, `Convex.LogConcaveOn.comp_affineMap`,
  `Convex.LogConcaveOn.harmonicMean`.
* Second-derivative criteria: `Convex.logConcaveOn_of_hasDerivAt`,
  `Convex.logConcaveOn_of_deriv2_nonpos`, `Convex.logConcaveOn_iff_deriv2_nonpos`,
  `Convex.logConvexOn_of_hasDerivAt`, `Convex.logConvexOn_of_deriv2_nonneg`,
  `Convex.logConvexOn_iff_deriv2_nonneg`.

Read against Following Boyd and Vandenberghe, *Convex Optimization*
(Cambridge University Press, 2004), Section 3.5:

* `Convex.LogConcaveOn`, `Convex.logConcaveOn_def`,
  `Convex.logConcaveOn_iff`, `Convex.LogConcaveOn.convex`, `Convex.LogConcaveOn.pos`,
  `Convex.LogConcaveOn.nonneg`, `Convex.LogConcaveOn.apply_ge`.
* `Convex.LogConcaveOn.congr`,
  `Convex.LogConcaveOn.subset`, `Convex.LogConcaveOn.apply_one_sub_smul_add_smul_ge`,
  `Convex.LogConcaveOn.apply_one_sub_mul_add_mul_ge`, `Convex.LogConcaveOn.concaveOn_log`,
  `Convex.ConcaveOn.logConcaveOn_of_log`, `Convex.logConcaveOn_iff_concaveOn_log`,
  `Convex.LogConcaveOn.logConvexOn_inv`, `Convex.LogConvexOn.logConcaveOn_inv`.
* `Convex.logConcaveOn_const`,
  `Convex.LogConcaveOn.const_mul`, `Convex.LogConcaveOn.smul`, `Convex.LogConcaveOn.mul`,
  `Convex.LogConcaveOn.prod`, `Convex.LogConcaveOn.div_of_logConvexOn`,
  `Convex.LogConcaveOn.rpow`, `Convex.LogConcaveOn.pow`,
  `Convex.LogConcaveOn.comp_linearMap`, `Convex.LogConcaveOn.comp_affineMap`,
  `Convex.LogConcaveOn.harmonicMean`.
* `Convex.logConcaveOn_of_hasDerivAt`,
  `Convex.logConcaveOn_of_deriv2_nonpos`, `Convex.logConcaveOn_iff_deriv2_nonpos`,
  `Convex.logConvexOn_of_hasDerivAt`, `Convex.logConvexOn_of_deriv2_nonneg`,
  `Convex.logConvexOn_iff_deriv2_nonneg`.

## References

* Ajay Thampi, Soung Chang Liew, Simon Armour, Zhong Fan, Lizhao You, et al., *Physical-layer
  Network Coding in Two-Way Heterogeneous Cellular Networks with Power Imbalance*,
  arXiv:1412.4474 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Definition and Structural API -/

section Basic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is logarithmically concave on `s ⊆ E` if `s` is convex, `f`
is strictly positive on `s`, and `f x ^ a * f y ^ b ≤ f (a • x + b • y)` holds for all `x, y ∈ s`
and all `a, b ≥ 0` satisfying `a + b = 1`. -/
def LogConcaveOn (s : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 < f x) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)

/-- Definitional unfolding of `LogConcaveOn`. -/
theorem logConcaveOn_def (s : Set E) (f : E → ℝ) :
    LogConcaveOn s f =
      (Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 < f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f x ^ a * f y ^ b ≤ f (a • x + b • y)) :=
  rfl

/-- Logical characterization of `LogConcaveOn`. -/
@[simp, grind =]
theorem logConcaveOn_iff {s : Set E} {f : E → ℝ} :
    LogConcaveOn s f ↔
      Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 < f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  Iff.rfl

/-- The domain `s` of a logarithmically concave function is convex. -/
theorem LogConcaveOn.convex {s : Set E} {f : E → ℝ} (hf : LogConcaveOn s f) : Convex ℝ s :=
  hf.1

/-- A logarithmically concave function on `s` is strictly positive at every point of `s`. -/
theorem LogConcaveOn.pos {s : Set E} {f : E → ℝ} (hf : LogConcaveOn s f) {x : E} (hx : x ∈ s) :
    0 < f x :=
  hf.2.1 hx

/-- A logarithmically concave function on `s` is nonnegative at every point of `s`. -/
theorem LogConcaveOn.nonneg {s : Set E} {f : E → ℝ} (hf : LogConcaveOn s f) {x : E} (hx : x ∈ s) :
    0 ≤ f x :=
  (hf.pos hx).le

/-- Multiplicative reverse Jensen inequality `f x ^ a * f y ^ b ≤ f (a • x + b • y)` for a
logarithmically concave function on `s`. -/
theorem LogConcaveOn.apply_ge {s : Set E} {f : E → ℝ} (hf : LogConcaveOn s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  hf.2.2 hx hy ha hb hab

/-- Logarithmic concavity on `s` depends only on the values of `f` on `s`. -/
theorem LogConcaveOn.congr {s : Set E} {f g : E → ℝ} (hf : LogConcaveOn s f) (hfg : EqOn f g s) :
    LogConcaveOn s g :=
  ⟨hf.convex, fun _ hx ↦ hfg hx ▸ hf.pos hx, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [← hfg hx, ← hfg hy, ← hfg (hf.convex hx hy ha hb hab)]
    exact hf.apply_ge hx hy ha hb hab⟩

/-- Restriction of a logarithmically concave function on `s` to a convex subset `t ⊆ s` remains
logarithmically concave. -/
theorem LogConcaveOn.subset {s t : Set E} {f : E → ℝ} (hf : LogConcaveOn s f) (hts : t ⊆ s)
    (ht : Convex ℝ t) : LogConcaveOn t f :=
  ⟨ht, fun _ hx ↦ hf.pos (hts hx),
    fun _ hx _ hy _ _ ha hb hab ↦ hf.apply_ge (hts hx) (hts hy) ha hb hab⟩

/-- Segment form `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` on `[0, 1]`. -/
theorem LogConcaveOn.apply_one_sub_smul_add_smul_ge {s : Set E} {f : E → ℝ} (hf : LogConcaveOn s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) :=
  hf.apply_ge hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Scalar `[0, 1]`-segment inequality `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y)` on
`ℝ`. -/
theorem LogConcaveOn.apply_one_sub_mul_add_mul_ge {s : Set ℝ} {f : ℝ → ℝ} (hf : LogConcaveOn s f)
    {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y) :=
  hf.apply_one_sub_smul_add_smul_ge hx hy ht0 ht1

end Basic

/-! ### 2. Logarithmic and Reciprocal Characterizations -/

section LogCharacterization

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ}

/-- If `f` is logarithmically concave on `s`, then `x ↦ Real.log (f x)` is concave on `s`. -/
theorem LogConcaveOn.concaveOn_log (hf : LogConcaveOn s f) :
    ConcaveOn ℝ s (fun x ↦ Real.log (f x)) := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hfx : 0 < f x := hf.pos hx
  have hfy : 0 < f y := hf.pos hy
  calc
    a • Real.log (f x) + b • Real.log (f y)
      = Real.log (f x ^ a) + Real.log (f y ^ b) := by
        rw [Real.log_rpow hfx, Real.log_rpow hfy, smul_eq_mul, smul_eq_mul]
    _ = Real.log (f x ^ a * f y ^ b) :=
        (Real.log_mul (Real.rpow_pos_of_pos hfx a).ne'
          (Real.rpow_pos_of_pos hfy b).ne').symm
    _ ≤ Real.log (f (a • x + b • y)) :=
        Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hfx a) (Real.rpow_pos_of_pos hfy b))
          (hf.apply_ge hx hy ha hb hab)

/-- If `f` is strictly positive on `s` and `x ↦ Real.log (f x)` is concave on `s`, then `f` is
logarithmically concave on `s`. -/
theorem ConcaveOn.logConcaveOn_of_log (hpos : ∀ x ∈ s, 0 < f x)
    (hlog : ConcaveOn ℝ s (fun x ↦ Real.log (f x))) : LogConcaveOn s f := by
  refine ⟨hlog.1, fun x hx ↦ hpos x hx, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hlog.1 hx hy ha hb hab
  have hfx : 0 < f x := hpos x hx
  have hfy : 0 < f y := hpos y hy
  rw [← Real.exp_log (hpos _ hxy)]
  calc
    f x ^ a * f y ^ b
      = Real.exp (a * Real.log (f x)) * Real.exp (b * Real.log (f y)) := by
        rw [Real.rpow_def_of_pos hfx, Real.rpow_def_of_pos hfy, mul_comm a, mul_comm b]
    _ = Real.exp (a • Real.log (f x) + b • Real.log (f y)) := by
        rw [Real.exp_add, smul_eq_mul, smul_eq_mul]
    _ ≤ Real.exp (Real.log (f (a • x + b • y))) :=
        Real.exp_le_exp.mpr (hlog.2 hx hy ha hb hab)

/-- For a function `f` strictly positive on `s`, logarithmic concavity on `s` is equivalent to
concavity of `x ↦ Real.log (f x)` on `s`. -/
theorem logConcaveOn_iff_concaveOn_log (hpos : ∀ x ∈ s, 0 < f x) :
    LogConcaveOn s f ↔ ConcaveOn ℝ s (fun x ↦ Real.log (f x)) :=
  ⟨LogConcaveOn.concaveOn_log, ConcaveOn.logConcaveOn_of_log hpos⟩

/-- The pointwise reciprocal `x ↦ (f x)⁻¹` of a logarithmically concave function on `s` is
logarithmically convex on `s`. -/
theorem LogConcaveOn.logConvexOn_inv (hf : LogConcaveOn s f) :
    LogConvexOn s (fun x ↦ (f x)⁻¹) := by
  refine ⟨hf.convex, fun x hx ↦ (inv_pos.mpr (hf.pos hx)).le, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hpos_prod : 0 < f x ^ a * f y ^ b :=
    mul_pos (Real.rpow_pos_of_pos (hf.pos hx) a) (Real.rpow_pos_of_pos (hf.pos hy) b)
  rw [Real.inv_rpow (hf.nonneg hx), Real.inv_rpow (hf.nonneg hy), ← mul_inv]
  exact inv_anti₀ hpos_prod (hf.apply_ge hx hy ha hb hab)

/-- The pointwise reciprocal `x ↦ (f x)⁻¹` of a strictly positive logarithmically convex function
on `s` is logarithmically concave on `s`. -/
theorem LogConvexOn.logConcaveOn_inv (hf : LogConvexOn s f) (hpos : ∀ x ∈ s, 0 < f x) :
    LogConcaveOn s (fun x ↦ (f x)⁻¹) := by
  refine ⟨hf.convex, fun x hx ↦ inv_pos.mpr (hpos x hx), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  rw [Real.inv_rpow (hpos x hx).le, Real.inv_rpow (hpos y hy).le, ← mul_inv]
  exact inv_anti₀ (hpos _ hxy) (hf.apply_le hx hy ha hb hab)

end LogCharacterization

/-! ### 3. Algebraic, Affine, and Harmonic-Mean Closure -/

section Closure

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}

/-- Any strictly positive constant function `x ↦ c` (`0 < c`) is logarithmically concave on a
convex set `s`. -/
theorem logConcaveOn_const (hs : Convex ℝ s) {c : ℝ} (hc : 0 < c) :
    LogConcaveOn s (fun _ ↦ c) := by
  refine ⟨hs, fun _ _ ↦ hc, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
  rw [← Real.rpow_add hc, hab, Real.rpow_one]

/-- Pointwise product of two logarithmically concave functions on `s` is logarithmically concave on
`s`. -/
theorem LogConcaveOn.mul {f g : E → ℝ} (hf : LogConcaveOn s f) (hg : LogConcaveOn s g) :
    LogConcaveOn s (fun x ↦ f x * g x) := by
  refine ⟨hf.convex, fun x hx ↦ mul_pos (hf.pos hx) (hg.pos hx),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    (f x * g x) ^ a * (f y * g y) ^ b
      = (f x ^ a * g x ^ a) * (f y ^ b * g y ^ b) := by
        rw [Real.mul_rpow (hf.nonneg hx) (hg.nonneg hx),
          Real.mul_rpow (hf.nonneg hy) (hg.nonneg hy)]
    _ = (f x ^ a * f y ^ b) * (g x ^ a * g y ^ b) := mul_mul_mul_comm _ _ _ _
    _ ≤ f (a • x + b • y) * g (a • x + b • y) :=
        mul_le_mul (hf.apply_ge hx hy ha hb hab) (hg.apply_ge hx hy ha hb hab)
          (mul_nonneg (Real.rpow_nonneg (hg.nonneg hx) a) (Real.rpow_nonneg (hg.nonneg hy) b))
          (hf.nonneg (hf.convex hx hy ha hb hab))

/-- Pointwise multiplication by a strictly positive constant `c > 0` preserves logarithmic
concavity. -/
theorem LogConcaveOn.const_mul {f : E → ℝ} (hf : LogConcaveOn s f) {c : ℝ} (hc : 0 < c) :
    LogConcaveOn s (fun x ↦ c * f x) :=
  (logConcaveOn_const hf.convex hc).mul hf

/-- Positive scalar multiplication `c • f` (`0 < c`) preserves logarithmic concavity. -/
theorem LogConcaveOn.smul {f : E → ℝ} (hf : LogConcaveOn s f) {c : ℝ} (hc : 0 < c) :
    LogConcaveOn s (fun x ↦ c • f x) :=
  hf.const_mul hc

/-- Finite pointwise products of logarithmically concave functions on a convex set `s` are
logarithmically concave on `s`. -/
theorem LogConcaveOn.prod {ι : Type*} (t : Finset ι) {F : ι → E → ℝ} (hs : Convex ℝ s)
    (hF : ∀ i ∈ t, LogConcaveOn s (F i)) :
    LogConcaveOn s (fun x ↦ ∏ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using logConcaveOn_const hs zero_lt_one
  | @insert a t ha ih =>
    have h1 : LogConcaveOn s (F a) := hF a (Finset.mem_insert_self a t)
    have h2 : LogConcaveOn s (fun x ↦ ∏ i ∈ t, F i x) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using h1.mul h2

/-- Pointwise quotient `x ↦ f x / g x` of a logarithmically concave function `f` by a strictly
positive logarithmically convex function `g` on `s` is logarithmically concave on `s`. -/
theorem LogConcaveOn.div_of_logConvexOn {f g : E → ℝ} (hf : LogConcaveOn s f)
    (hg : LogConvexOn s g) (hg_pos : ∀ x ∈ s, 0 < g x) :
    LogConcaveOn s (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.logConcaveOn_inv hg_pos)

/-- Nonnegative real powers `x ↦ (f x) ^ p` (`0 ≤ p`) preserve logarithmic concavity. -/
theorem LogConcaveOn.rpow {f : E → ℝ} (hf : LogConcaveOn s f) {p : ℝ} (hp : 0 ≤ p) :
    LogConcaveOn s (fun x ↦ f x ^ p) := by
  refine ⟨hf.convex, fun x hx ↦ Real.rpow_pos_of_pos (hf.pos hx) p,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    (f x ^ p) ^ a * (f y ^ p) ^ b
      = (f x ^ a) ^ p * (f y ^ b) ^ p := by
        rw [← Real.rpow_mul (hf.nonneg hx), ← Real.rpow_mul (hf.nonneg hy),
          mul_comm p a, mul_comm p b, Real.rpow_mul (hf.nonneg hx), Real.rpow_mul (hf.nonneg hy)]
    _ = (f x ^ a * f y ^ b) ^ p :=
        (Real.mul_rpow (Real.rpow_nonneg (hf.nonneg hx) a)
          (Real.rpow_nonneg (hf.nonneg hy) b)).symm
    _ ≤ f (a • x + b • y) ^ p :=
        Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg (hf.nonneg hx) a) (Real.rpow_nonneg (hf.nonneg hy) b))
          (hf.apply_ge hx hy ha hb hab) hp

/-- Natural powers `x ↦ (f x) ^ n` preserve logarithmic concavity. -/
theorem LogConcaveOn.pow {f : E → ℝ} (hf : LogConcaveOn s f) (n : ℕ) :
    LogConcaveOn s (fun x ↦ f x ^ n) := by
  simpa only [Real.rpow_natCast] using hf.rpow (Nat.cast_nonneg n)

/-- Precomposition of a logarithmically concave function with a linear map preserves logarithmic
concavity. -/
theorem LogConcaveOn.comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F] {f : E → ℝ}
    (hf : LogConcaveOn s f) (g : F →ₗ[ℝ] E) : LogConcaveOn (g ⁻¹' s) (f ∘ g) := by
  refine ⟨hf.convex.linear_preimage g, fun _ hx ↦ hf.pos hx,
    fun _ hx _ hy _ _ ha hb hab ↦ ?_⟩
  simpa only [Function.comp_apply, map_add, map_smul] using hf.apply_ge hx hy ha hb hab

/-- Precomposition of a logarithmically concave function with an affine map preserves logarithmic
concavity. -/
theorem LogConcaveOn.comp_affineMap {E' F : Type*} [AddCommGroup E'] [Module ℝ E']
    [AddCommGroup F] [Module ℝ F] {s' : Set E'} {f : E' → ℝ} (g : F →ᵃ[ℝ] E')
    (hf : LogConcaveOn s' f) : LogConcaveOn (g ⁻¹' s') (f ∘ g) := by
  refine ⟨hf.convex.affine_preimage g, fun _ hx ↦ hf.pos hx,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : g (a • x + b • y) = a • g x + b • g y := by
    have ha' : a = 1 - b := by linarith
    have h1 : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module', ha', sub_smul, one_smul, smul_sub]
      abel
    have h2 : a • g x + b • g y = AffineMap.lineMap (g x) (g y) b := by
      rw [AffineMap.lineMap_apply_module', ha', sub_smul, one_smul, smul_sub]
      abel
    rw [h1, h2, g.apply_lineMap]
  simpa only [Function.comp_apply, hcomb] using hf.apply_ge hx hy ha hb hab

private lemma harmonicMean_rpow_le {u₁ v₁ u₂ v₂ a b : ℝ} (hu₁ : 0 < u₁) (hv₁ : 0 < v₁)
    (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((u₁ * v₁) / (u₁ + v₁)) ^ a * ((u₂ * v₂) / (u₂ + v₂)) ^ b ≤
      ((u₁ ^ a * u₂ ^ b) * (v₁ ^ a * v₂ ^ b)) / (u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b) := by
  have h1 : 0 < u₁ + v₁ := add_pos hu₁ hv₁
  have h2 : 0 < u₂ + v₂ := add_pos hu₂ hv₂
  have hua : 0 < u₁ ^ a := Real.rpow_pos_of_pos hu₁ a
  have hub : 0 < u₂ ^ b := Real.rpow_pos_of_pos hu₂ b
  have hva : 0 < v₁ ^ a := Real.rpow_pos_of_pos hv₁ a
  have hvb : 0 < v₂ ^ b := Real.rpow_pos_of_pos hv₂ b
  have hden : 0 < u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b :=
    add_pos (mul_pos hua hub) (mul_pos hva hvb)
  have hhold : u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b ≤ (u₁ + v₁) ^ a * (u₂ + v₂) ^ b := by
    have hle1 : u₁ ^ a * u₂ ^ b ≤
        (u₁ / (u₁ + v₁)) ^ a * (u₂ / (u₂ + v₂)) ^ b * ((u₁ + v₁) ^ a * (u₂ + v₂) ^ b) := by
      rw [Real.div_rpow hu₁.le h1.le, Real.div_rpow hu₂.le h2.le]
      have hpa : (u₁ + v₁) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1 a).ne'
      have hpb : (u₂ + v₂) ^ b ≠ 0 := (Real.rpow_pos_of_pos h2 b).ne'
      field_simp [hpa, hpb]
      exact le_rfl
    have hle2 : v₁ ^ a * v₂ ^ b ≤
        (v₁ / (u₁ + v₁)) ^ a * (v₂ / (u₂ + v₂)) ^ b * ((u₁ + v₁) ^ a * (u₂ + v₂) ^ b) := by
      rw [Real.div_rpow hv₁.le h1.le, Real.div_rpow hv₂.le h2.le]
      have hpa : (u₁ + v₁) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1 a).ne'
      have hpb : (u₂ + v₂) ^ b ≠ 0 := (Real.rpow_pos_of_pos h2 b).ne'
      field_simp [hpa, hpb]
      exact le_rfl
    have hagm1 : (u₁ / (u₁ + v₁)) ^ a * (u₂ / (u₂ + v₂)) ^ b ≤
        a * (u₁ / (u₁ + v₁)) + b * (u₂ / (u₂ + v₂)) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg hu₁.le h1.le)
        (div_nonneg hu₂.le h2.le) hab
    have hagm2 : (v₁ / (u₁ + v₁)) ^ a * (v₂ / (u₂ + v₂)) ^ b ≤
        a * (v₁ / (u₁ + v₁)) + b * (v₂ / (u₂ + v₂)) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg hv₁.le h1.le)
        (div_nonneg hv₂.le h2.le) hab
    have hsum :
        (a * (u₁ / (u₁ + v₁)) + b * (u₂ / (u₂ + v₂))) +
          (a * (v₁ / (u₁ + v₁)) + b * (v₂ / (u₂ + v₂))) = 1 := by
      have ha_term : a * (u₁ / (u₁ + v₁)) + a * (v₁ / (u₁ + v₁)) = a := by
        rw [← mul_add, ← add_div, div_self h1.ne', mul_one]
      have hb_term : b * (u₂ / (u₂ + v₂)) + b * (v₂ / (u₂ + v₂)) = b := by
        rw [← mul_add, ← add_div, div_self h2.ne', mul_one]
      linarith
    have hprod_nn : 0 ≤ (u₁ + v₁) ^ a * (u₂ + v₂) ^ b :=
      mul_nonneg (Real.rpow_nonneg h1.le a) (Real.rpow_nonneg h2.le b)
    calc
      u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b
        ≤ ((u₁ / (u₁ + v₁)) ^ a * (u₂ / (u₂ + v₂)) ^ b +
            (v₁ / (u₁ + v₁)) ^ a * (v₂ / (u₂ + v₂)) ^ b) *
            ((u₁ + v₁) ^ a * (u₂ + v₂) ^ b) := by linarith
      _ ≤ 1 * ((u₁ + v₁) ^ a * (u₂ + v₂) ^ b) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
      _ = (u₁ + v₁) ^ a * (u₂ + v₂) ^ b := one_mul _
  have hnum :
      ((u₁ * v₁) / (u₁ + v₁)) ^ a * ((u₂ * v₂) / (u₂ + v₂)) ^ b =
        ((u₁ ^ a * u₂ ^ b) * (v₁ ^ a * v₂ ^ b)) / ((u₁ + v₁) ^ a * (u₂ + v₂) ^ b) := by
    rw [Real.div_rpow (mul_pos hu₁ hv₁).le h1.le, Real.div_rpow (mul_pos hu₂ hv₂).le h2.le,
      Real.mul_rpow hu₁.le hv₁.le, Real.mul_rpow hu₂.le hv₂.le]
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg hua.le hub.le) (mul_nonneg hva.le hvb.le)) hden hhold

/-- The harmonic-mean combination `x ↦ (f x * g x) / (f x + g x)` of two logarithmically concave
functions `f, g` on `s` is logarithmically concave on `s`. -/
theorem LogConcaveOn.harmonicMean {f g : E → ℝ} (hf : LogConcaveOn s f) (hg : LogConcaveOn s g) :
    LogConcaveOn s (fun x ↦ (f x * g x) / (f x + g x)) := by
  refine ⟨hf.convex, fun x hx ↦ div_pos (mul_pos (hf.pos hx) (hg.pos hx))
    (add_pos (hf.pos hx) (hg.pos hx)), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hu : f x ^ a * f y ^ b ≤ f (a • x + b • y) := hf.apply_ge hx hy ha hb hab
  have hv : g x ^ a * g y ^ b ≤ g (a • x + b • y) := hg.apply_ge hx hy ha hb hab
  have hu0 : 0 < f x ^ a * f y ^ b :=
    mul_pos (Real.rpow_pos_of_pos (hf.pos hx) a) (Real.rpow_pos_of_pos (hf.pos hy) b)
  have hv0 : 0 < g x ^ a * g y ^ b :=
    mul_pos (Real.rpow_pos_of_pos (hg.pos hx) a) (Real.rpow_pos_of_pos (hg.pos hy) b)
  have hmono :
      ((f x ^ a * f y ^ b) * (g x ^ a * g y ^ b)) / (f x ^ a * f y ^ b + g x ^ a * g y ^ b) ≤
        (f (a • x + b • y) * g (a • x + b • y)) / (f (a • x + b • y) + g (a • x + b • y)) := by
    rw [div_le_div_iff₀ (add_pos hu0 hv0) (add_pos (hf.pos hxy) (hg.pos hxy))]
    have h1 : (f x ^ a * f y ^ b) * (g x ^ a * g y ^ b) * g (a • x + b • y) ≤
        f (a • x + b • y) * g (a • x + b • y) * (g x ^ a * g y ^ b) := by
      have := mul_le_mul_of_nonneg_right hu (mul_nonneg hv0.le (hg.nonneg hxy))
      linarith
    have h2 : (f x ^ a * f y ^ b) * (g x ^ a * g y ^ b) * f (a • x + b • y) ≤
        f (a • x + b • y) * g (a • x + b • y) * (f x ^ a * f y ^ b) := by
      have := mul_le_mul_of_nonneg_right hv (mul_nonneg hu0.le (hf.nonneg hxy))
      linarith
    linarith
  exact (harmonicMean_rpow_le (hf.pos hx) (hg.pos hx) (hf.pos hy) (hg.pos hy) ha hb hab).trans
    hmono

end Closure

/-! ### 4. Second-Derivative Characterizations on `ℝ` -/

section SecondDerivative

private lemma hasDerivAt_log_comp {f f' : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f (f' x) x)
    (hx : f x ≠ 0) : HasDerivAt (fun t ↦ Real.log (f t)) (f' x / f x) x :=
  hf.log hx

private lemma hasDerivAt_log_deriv {f f' f'' : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' (f'' x) x) (hx : f x ≠ 0) :
    HasDerivAt (fun t ↦ f' t / f t) ((f'' x * f x - f' x ^ 2) / f x ^ 2) x := by
  convert hf'.div hf hx using 1
  ring

private lemma deriv_nonpos_of_antitoneOn_of_mem_interior {g : ℝ → ℝ} {s : Set ℝ}
    (hg : AntitoneOn g s) {x : ℝ} (hx : x ∈ interior s) (hdiff : DifferentiableAt ℝ g x) :
    deriv g x ≤ 0 := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ s := mem_interior_iff_mem_nhds.mp hx
  have h1 : Tendsto (fun t : ℝ ↦ (g (x + t) - g x) / t) (𝓝[>] 0) (𝓝 (deriv g x)) := by
    have hs := hdiff.hasDerivAt.tendsto_slope_zero_right
    simpa only [smul_eq_mul, mul_one, vsub_eq_sub, ← div_eq_inv_mul] using hs
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g (x + t) - g x) / t ≤ 0 := by
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t ∈ s := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t) 0 := continuousAt_const.add continuousAt_id
      exact hcont.eventually (by simpa only [add_zero] using hmem)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with t ht0 hts
    have hle : g (x + t) ≤ g x := hg (interior_subset hx) hts (by linarith [mem_Ioi.mp ht0])
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (mem_Ioi.mp ht0).le
  exact le_of_tendsto h1 hev

/-- Sufficient condition for `LogConcaveOn` on a convex set `s ⊆ ℝ` given explicit first and
second derivatives on `s` satisfying `f'' x * f x ≤ (f' x) ^ 2`. -/
theorem logConcaveOn_of_hasDerivAt {s : Set ℝ} (hs : Convex ℝ s) {f f' f'' : ℝ → ℝ}
    (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hcurv : ∀ x ∈ s, f'' x * f x ≤ f' x ^ 2) : LogConcaveOn s f := by
  refine ConcaveOn.logConcaveOn_of_log hpos ?_
  refine concaveOn_of_hasDerivWithinAt2_nonpos hs
    (fun x hx ↦ ((hf' x hx).continuousAt.log (hpos x hx).ne').continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_log_comp (hf' x (interior_subset hx))
      (hpos x (interior_subset hx)).ne').hasDerivWithinAt)
    (fun x hx ↦ (hasDerivAt_log_deriv (hf' x (interior_subset hx))
      (hf'' x (interior_subset hx)) (hpos x (interior_subset hx)).ne').hasDerivWithinAt)
    (fun x hx ↦ ?_)
  have hx' := interior_subset hx
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcurv x hx')) (sq_nonneg (f x))

/-- Sufficient condition for `LogConvexOn` on a convex set `s ⊆ ℝ` given explicit first and
second derivatives on `s` satisfying `(f' x) ^ 2 ≤ f'' x * f x`. -/
theorem logConvexOn_of_hasDerivAt {s : Set ℝ} (hs : Convex ℝ s) {f f' f'' : ℝ → ℝ}
    (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hcurv : ∀ x ∈ s, f' x ^ 2 ≤ f'' x * f x) : LogConvexOn s f := by
  refine ConvexOn.logConvexOn_of_log hpos ?_
  refine convexOn_of_hasDerivWithinAt2_nonneg hs
    (fun x hx ↦ ((hf' x hx).continuousAt.log (hpos x hx).ne').continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_log_comp (hf' x (interior_subset hx))
      (hpos x (interior_subset hx)).ne').hasDerivWithinAt)
    (fun x hx ↦ (hasDerivAt_log_deriv (hf' x (interior_subset hx))
      (hf'' x (interior_subset hx)) (hpos x (interior_subset hx)).ne').hasDerivWithinAt)
    (fun x hx ↦ ?_)
  have hx' := interior_subset hx
  exact div_nonneg (sub_nonneg.mpr (hcurv x hx')) (sq_nonneg (f x))

/-- A strictly positive twice-differentiable function `f : ℝ → ℝ` on a convex set `s ⊆ ℝ` is
logarithmically concave if `deriv^[2] f x * f x ≤ (deriv f x) ^ 2` for all `x ∈ s`. -/
theorem logConcaveOn_of_deriv2_nonpos {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf'' : ∀ x ∈ s, DifferentiableAt ℝ (deriv f) x)
    (hcurv : ∀ x ∈ s, deriv^[2] f x * f x ≤ deriv f x ^ 2) : LogConcaveOn s f :=
  logConcaveOn_of_hasDerivAt hs hpos (fun x hx ↦ (hf' x hx).hasDerivAt)
    (fun x hx ↦ (hf'' x hx).hasDerivAt) hcurv

/-- A strictly positive twice-differentiable function `f : ℝ → ℝ` on a convex set `s ⊆ ℝ` is
logarithmically convex if `(deriv f x) ^ 2 ≤ deriv^[2] f x * f x` for all `x ∈ s`. -/
theorem logConvexOn_of_deriv2_nonneg {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf'' : ∀ x ∈ s, DifferentiableAt ℝ (deriv f) x)
    (hcurv : ∀ x ∈ s, deriv f x ^ 2 ≤ deriv^[2] f x * f x) : LogConvexOn s f :=
  logConvexOn_of_hasDerivAt hs hpos (fun x hx ↦ (hf' x hx).hasDerivAt)
    (fun x hx ↦ (hf'' x hx).hasDerivAt) hcurv

/-- Second-derivative characterization of logarithmic concavity on an open convex set `s ⊆ ℝ`:
a strictly positive twice-differentiable function `f : ℝ → ℝ` on `s` is logarithmically concave
if and only if `deriv^[2] f x * f x ≤ (deriv f x) ^ 2` for all `x ∈ s`. -/
theorem logConcaveOn_iff_deriv2_nonpos {s : Set ℝ} (hs : Convex ℝ s) (hs_open : IsOpen s)
    {f : ℝ → ℝ} (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf'' : ∀ x ∈ s, DifferentiableAt ℝ (deriv f) x) :
    LogConcaveOn s f ↔ ∀ x ∈ s, deriv^[2] f x * f x ≤ deriv f x ^ 2 := by
  refine ⟨fun hlc x hx ↦ ?_, logConcaveOn_of_deriv2_nonpos hs hpos hf' hf''⟩
  have hconc : ConcaveOn ℝ s (fun t ↦ Real.log (f t)) := hlc.concaveOn_log
  have hlog_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ Real.log (f u)) t := fun t ht ↦
    ((hf' t ht).hasDerivAt.log (hpos t ht).ne').differentiableAt
  have hanti : AntitoneOn (fun t ↦ deriv f t / f t) s := by
    have h1 := hconc.antitoneOn_deriv hlog_diff
    refine h1.congr fun t ht ↦ ?_
    exact ((hf' t ht).hasDerivAt.log (hpos t ht).ne').deriv
  have hq_diff : DifferentiableAt ℝ (fun t ↦ deriv f t / f t) x :=
    (hasDerivAt_log_deriv (hf' x hx).hasDerivAt (hf'' x hx).hasDerivAt
      (hpos x hx).ne').differentiableAt
  have hq_deriv : deriv (fun t ↦ deriv f t / f t) x =
      (deriv^[2] f x * f x - deriv f x ^ 2) / f x ^ 2 :=
    (hasDerivAt_log_deriv (hf' x hx).hasDerivAt (hf'' x hx).hasDerivAt (hpos x hx).ne').deriv
  have hx_int : x ∈ interior s := by rwa [hs_open.interior_eq]
  have hnonpos : deriv (fun t ↦ deriv f t / f t) x ≤ 0 :=
    deriv_nonpos_of_antitoneOn_of_mem_interior hanti hx_int hq_diff
  rw [hq_deriv, div_nonpos_iff] at hnonpos
  rcases hnonpos with ⟨_, hden⟩ | ⟨hnum, _⟩
  · exfalso; linarith [sq_pos_of_pos (hpos x hx)]
  · linarith

/-- Second-derivative characterization of logarithmic convexity on an open convex set `s ⊆ ℝ`:
a strictly positive twice-differentiable function `f : ℝ → ℝ` on `s` is logarithmically convex
if and only if `(deriv f x) ^ 2 ≤ deriv^[2] f x * f x` for all `x ∈ s`. -/
theorem logConvexOn_iff_deriv2_nonneg {s : Set ℝ} (hs : Convex ℝ s) (hs_open : IsOpen s)
    {f : ℝ → ℝ} (hpos : ∀ x ∈ s, 0 < f x) (hf' : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf'' : ∀ x ∈ s, DifferentiableAt ℝ (deriv f) x) :
    LogConvexOn s f ↔ ∀ x ∈ s, deriv f x ^ 2 ≤ deriv^[2] f x * f x := by
  refine ⟨fun hlc x hx ↦ ?_, logConvexOn_of_deriv2_nonneg hs hpos hf' hf''⟩
  have hconv : ConvexOn ℝ s (fun t ↦ Real.log (f t)) := hlc.convexOn_log hpos
  have hlog_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ Real.log (f u)) t := fun t ht ↦
    ((hf' t ht).hasDerivAt.log (hpos t ht).ne').differentiableAt
  have hanti : AntitoneOn (fun t ↦ -(deriv f t / f t)) s := by
    have h1 := hconv.monotoneOn_deriv hlog_diff
    refine h1.neg.congr fun t ht ↦ ?_
    simp only [((hf' t ht).hasDerivAt.log (hpos t ht).ne').deriv]
  have hq_diff : DifferentiableAt ℝ (fun t ↦ -(deriv f t / f t)) x :=
    (hasDerivAt_log_deriv (hf' x hx).hasDerivAt (hf'' x hx).hasDerivAt
      (hpos x hx).ne').neg.differentiableAt
  have hq_deriv : deriv (fun t ↦ -(deriv f t / f t)) x =
      -((deriv^[2] f x * f x - deriv f x ^ 2) / f x ^ 2) :=
    (hasDerivAt_log_deriv (hf' x hx).hasDerivAt (hf'' x hx).hasDerivAt
      (hpos x hx).ne').neg.deriv
  have hx_int : x ∈ interior s := by rwa [hs_open.interior_eq]
  have hnonpos : deriv (fun t ↦ -(deriv f t / f t)) x ≤ 0 :=
    deriv_nonpos_of_antitoneOn_of_mem_interior hanti hx_int hq_diff
  rw [hq_deriv, neg_nonpos, div_nonneg_iff] at hnonpos
  rcases hnonpos with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · exfalso; linarith [sq_pos_of_pos (hpos x hx)]

end SecondDerivative

end Convex
