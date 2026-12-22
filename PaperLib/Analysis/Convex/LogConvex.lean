/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Logarithmically Convex Functions and Artin's Additive Closure Theorem

This module develops the theory of logarithmically convex real-valued functions
(`Convex.LogConvexOn`) on convex subsets of real modules, including Artin's theorem that pointwise
sums of logarithmically convex functions remain logarithmically convex:

1. **Definition, structural API, and zero-propagation**: `Convex.LogConvexOn s f` requires
   `Convex ℝ s`, nonnegativity `0 ≤ f x` on `s`, and the multiplicative Jensen inequality
   `f (a • x + b • y) ≤ f x ^ a * f y ^ b` for `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. We
   provide `Convex.logConvexOn_def`, `Convex.logConvexOn_iff`, accessors
   (`Convex.LogConvexOn.convex`, `Convex.LogConvexOn.nonneg`, `Convex.LogConvexOn.apply_le`),
   congruence (`Convex.LogConvexOn.congr`), subset restriction (`Convex.LogConvexOn.subset`),
   strict-weight characterization (`Convex.logConvexOn_iff_forall_pos`), `[0, 1]`-segment forms
   (`Convex.LogConvexOn.apply_one_sub_smul_add_smul_le`,
   `Convex.LogConvexOn.apply_one_sub_mul_add_mul_le`), and open-segment zero propagation
   (`Convex.LogConvexOn.eq_zero_of_mem_openSegment`) together with the zero-or-strictly-positive
   dichotomy on open domains in real topological vector spaces
   (`Convex.LogConvexOn.eq_zero_or_pos_of_isOpen`).
2. **Logarithmic characterization and unconditional convexity**: for strictly positive functions on
   `s`, `Convex.LogConvexOn s f` is equivalent to `ConvexOn ℝ s (fun x ↦ Real.log (f x))`
   (`Convex.LogConvexOn.convexOn_log`, `Convex.ConvexOn.logConvexOn_of_log`,
   `Convex.logConvexOn_iff_convexOn_log`). Without any positivity hypothesis beyond
   `Convex.LogConvexOn s f`, the weighted arithmetic-geometric mean inequality yields
   `Convex.LogConvexOn.convexOn : Convex.LogConvexOn s f → ConvexOn ℝ s f`.
3. **Multiplicative, power, Artin additive, affine, and filter-limit closure**: constants
   (`Convex.logConvexOn_const`), nonnegative scaling (`Convex.LogConvexOn.const_mul`,
   `Convex.LogConvexOn.smul`), products (`Convex.LogConvexOn.mul`, `Convex.LogConvexOn.prod`), real
   and natural powers (`Convex.LogConvexOn.rpow`, `Convex.LogConvexOn.pow`,
   `Convex.LogConvexOn.sq`, `Convex.LogConvexOn.sqrt`), Artin's additive closure theorem
   (`Convex.LogConvexOn.add`, `Convex.LogConvexOn.sum`), linear and affine pullbacks
   (`Convex.LogConvexOn.comp_linearMap`, `Convex.LogConvexOn.comp_affineMap`,
   `Convex.LogConvexOn.comp_affine_Icc`), and pointwise filter-limit preservation
   (`Convex.logConvexOn_of_tendsto`).
4. **Canonical benchmarks and sharpness counterexamples**: logarithmic convexity of `Real.exp`
   (`Convex.logConvexOn_exp`) and geometric bridges `t ↦ x ^ (1 - t) * y ^ t`
   (`Convex.logConvexOn_rpow_const_mul`), failure of the converse to `Convex.LogConvexOn.convexOn`
   on strictly positive functions (`Convex.not_logConvexOn_id_Icc`), and a boundary-jump log-convex
   function on `[0, 1]` (`Convex.logConvexOn_ite_lt_one_Icc`) demonstrating sharpness of openness in
   `Convex.LogConvexOn.eq_zero_or_pos_of_isOpen`.

## Main declarations

* Definition & basic API: `Convex.LogConvexOn`, `Convex.logConvexOn_def`, `Convex.logConvexOn_iff`,
  `Convex.LogConvexOn.convex`, `Convex.LogConvexOn.nonneg`, `Convex.LogConvexOn.apply_le`,
  `Convex.LogConvexOn.congr`, `Convex.LogConvexOn.subset`, `Convex.logConvexOn_iff_forall_pos`,
  `Convex.LogConvexOn.apply_one_sub_smul_add_smul_le`,
  `Convex.LogConvexOn.apply_one_sub_mul_add_mul_le`,
  `Convex.LogConvexOn.eq_zero_of_mem_openSegment`, `Convex.LogConvexOn.eq_zero_or_pos_of_isOpen`.
* Logarithmic bridge & convexity: `Convex.LogConvexOn.convexOn_log`,
  `Convex.ConvexOn.logConvexOn_of_log`, `Convex.logConvexOn_iff_convexOn_log`,
  `Convex.LogConvexOn.convexOn`.
* Algebraic, Artin additive, affine & limit closure: `Convex.logConvexOn_const`,
  `Convex.LogConvexOn.const_mul`, `Convex.LogConvexOn.smul`, `Convex.LogConvexOn.mul`,
  `Convex.LogConvexOn.prod`, `Convex.LogConvexOn.rpow`, `Convex.LogConvexOn.pow`,
  `Convex.LogConvexOn.sq`, `Convex.LogConvexOn.sqrt`, `Convex.LogConvexOn.add`,
  `Convex.LogConvexOn.sum`, `Convex.LogConvexOn.comp_linearMap`,
  `Convex.LogConvexOn.comp_affineMap`, `Convex.LogConvexOn.comp_affine_Icc`,
  `Convex.logConvexOn_of_tendsto`.
* Benchmarks & sharpness witnesses: `Convex.logConvexOn_exp`, `Convex.logConvexOn_rpow_const_mul`,
  `Convex.not_logConvexOn_id_Icc`, `Convex.logConvexOn_ite_lt_one_Icc`.

## References

* Mohammad Sababheh, *Means refinements via convexity*, arXiv:1606.06845 (2016) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Definition, Structural API, and Zero-Propagation -/

section Basic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is logarithmically convex on `s ⊆ E` if `s` is convex, `f`
is nonnegative on `s`, and `f (a • x + b • y) ≤ f x ^ a * f y ^ b` holds for all `x, y ∈ s` and
all `a, b ≥ 0` satisfying `a + b = 1`. -/
def LogConvexOn (s : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 ≤ f x) ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ f x ^ a * f y ^ b

/-- Definitional unfolding of `LogConvexOn`. -/
theorem logConvexOn_def (s : Set E) (f : E → ℝ) :
    LogConvexOn s f =
      (Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ f x ^ a * f y ^ b) :=
  rfl

/-- Logical characterization of `LogConvexOn`. -/
@[simp, grind =]
theorem logConvexOn_iff {s : Set E} {f : E → ℝ} :
    LogConvexOn s f ↔
      Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ f x ^ a * f y ^ b :=
  Iff.rfl

/-- The domain `s` of a logarithmically convex function is convex. -/
theorem LogConvexOn.convex {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f) : Convex ℝ s :=
  hf.1

/-- A logarithmically convex function on `s` is nonnegative at every point of `s`. -/
theorem LogConvexOn.nonneg {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f) {x : E} (hx : x ∈ s) :
    0 ≤ f x :=
  hf.2.1 hx

/-- Multiplicative Jensen inequality `f (a • x + b • y) ≤ f x ^ a * f y ^ b` for a
logarithmically convex function on `s`. -/
theorem LogConvexOn.apply_le {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ f x ^ a * f y ^ b :=
  hf.2.2 hx hy ha hb hab

/-- Logarithmic convexity on `s` depends only on the values of `f` on `s`. -/
theorem LogConvexOn.congr {s : Set E} {f g : E → ℝ} (hf : LogConvexOn s f) (hfg : EqOn f g s) :
    LogConvexOn s g :=
  ⟨hf.convex, fun _ hx ↦ hfg hx ▸ hf.nonneg hx, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [← hfg hx, ← hfg hy, ← hfg (hf.convex hx hy ha hb hab)]
    exact hf.apply_le hx hy ha hb hab⟩

/-- Restriction of a logarithmically convex function on `s` to a convex subset `t ⊆ s` remains
logarithmically convex. -/
theorem LogConvexOn.subset {s t : Set E} {f : E → ℝ} (hf : LogConvexOn s f) (hts : t ⊆ s)
    (ht : Convex ℝ t) : LogConvexOn t f :=
  ⟨ht, fun _ hx ↦ hf.nonneg (hts hx),
    fun _ hx _ hy _ _ ha hb hab ↦ hf.apply_le (hts hx) (hts hy) ha hb hab⟩

/-- Characterization of `LogConvexOn` restricting the multiplicative Jensen inequality to strictly
positive weights `0 < a` and `0 < b` with `a + b = 1`. -/
theorem logConvexOn_iff_forall_pos {s : Set E} {f : E → ℝ} :
    LogConvexOn s f ↔
      Convex ℝ s ∧ (∀ ⦃x⦄, x ∈ s → 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) ≤ f x ^ a * f y ^ b := by
  rw [logConvexOn_def]
  refine and_congr_right' (and_congr_right' ⟨fun h x hx y hy a b ha hb hab ↦
    h hx hy ha.le hb.le hab, fun h x hx y hy a b ha hb hab ↦ ?_⟩)
  obtain rfl | ha' := ha.eq_or_lt
  · rw [zero_add] at hab
    subst hab
    simp only [zero_smul, zero_add, one_smul, Real.rpow_zero, Real.rpow_one, one_mul, le_rfl]
  obtain rfl | hb' := hb.eq_or_lt
  · rw [add_zero] at hab
    subst hab
    simp only [one_smul, zero_smul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one, le_rfl]
  exact h hx hy ha' hb' hab

/-- Segment inequality `f ((1 - t) • x + t • y) ≤ f x ^ (1 - t) * f y ^ t` for a logarithmically
convex function on `s` and `t ∈ [0, 1]`. -/
theorem LogConvexOn.apply_one_sub_smul_add_smul_le {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f ((1 - t) • x + t • y) ≤ f x ^ (1 - t) * f y ^ t :=
  hf.apply_le hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- If `f` is logarithmically convex on `s` and vanishes at an endpoint `x ∈ s`, then `f` vanishes
at every point of the open segment between `x` and any `y ∈ s`. -/
theorem LogConvexOn.eq_zero_of_mem_openSegment {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f)
    {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hfx : f x = 0) (hz : z ∈ openSegment ℝ x y) :
    f z = 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hge : 0 ≤ f (a • x + b • y) := hf.nonneg (hf.convex hx hy ha.le hb.le hab)
  have hle : f (a • x + b • y) ≤ 0 := by
    simpa only [hfx, Real.zero_rpow ha.ne', zero_mul] using hf.apply_le hx hy ha.le hb.le hab
  exact le_antisymm hle hge

end Basic

/-- One-dimensional segment inequality `f ((1 - t) * x + t * y) ≤ f x ^ (1 - t) * f y ^ t` for a
logarithmically convex function `f : ℝ → ℝ` on `s ⊆ ℝ` and `t ∈ [0, 1]`. -/
theorem LogConvexOn.apply_one_sub_mul_add_mul_le {s : Set ℝ} {f : ℝ → ℝ} (hf : LogConvexOn s f)
    {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f ((1 - t) * x + t * y) ≤ f x ^ (1 - t) * f y ^ t :=
  hf.apply_one_sub_smul_add_smul_le hx hy ht0 ht1

section OpenDichotomy

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Zero-or-positive dichotomy on open domains.** On an open subset `s` of a real topological
vector space, every logarithmically convex function `f` either vanishes identically on `s` or is
strictly positive at every point of `s`. -/
theorem LogConvexOn.eq_zero_or_pos_of_isOpen {s : Set E} {f : E → ℝ} (hf : LogConvexOn s f)
    (hs : IsOpen s) : (∀ x ∈ s, f x = 0) ∨ (∀ x ∈ s, 0 < f x) := by
  by_cases h0 : ∃ x₀ ∈ s, f x₀ = 0
  · refine Or.inl fun z hz ↦ ?_
    obtain ⟨x₀, hx₀, hfx₀⟩ := h0
    let φ : ℝ → E := fun t ↦ z + t • (z - x₀)
    have hφ_cont : Continuous φ := by fun_prop
    have h0_mem : (0 : ℝ) ∈ φ ⁻¹' s := by simpa only [mem_preimage, zero_smul, add_zero, φ] using hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hs.preimage hφ_cont) 0 h0_mem
    set δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hy : φ δ ∈ s := hball <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ.le]
      exact half_lt_self hr
    have h1δ : 0 < 1 + δ := by positivity
    refine hf.eq_zero_of_mem_openSegment hx₀ hy hfx₀ ⟨δ / (1 + δ), 1 / (1 + δ),
      div_pos hδ h1δ, div_pos zero_lt_one h1δ, by rw [← add_div, add_comm, div_self h1δ.ne'], ?_⟩
    dsimp only [φ]
    rw [smul_add, smul_smul, smul_sub, one_div_mul_eq_div]
    have hcancel :
        (δ / (1 + δ)) • x₀ + ((1 / (1 + δ)) • z + ((δ / (1 + δ)) • z - (δ / (1 + δ)) • x₀)) =
          (1 / (1 + δ)) • z + (δ / (1 + δ)) • z := by abel
    rw [hcancel, ← add_smul, show 1 / (1 + δ) + δ / (1 + δ) = (1 + δ) / (1 + δ) by ring,
      div_self h1δ.ne', one_smul]
  · push Not at h0
    exact Or.inr fun x hx ↦ (hf.nonneg hx).lt_of_ne' (h0 x hx)

end OpenDichotomy

/-! ### 2. Logarithmic Characterization and Implication to `ConvexOn` -/

section LogCharacterization

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ}

/-- If `f` is logarithmically convex and strictly positive on `s`, then `x ↦ Real.log (f x)` is
convex on `s`. -/
theorem LogConvexOn.convexOn_log (hf : LogConvexOn s f) (hpos : ∀ x ∈ s, 0 < f x) :
    ConvexOn ℝ s (fun x ↦ Real.log (f x)) := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hfx : 0 < f x := hpos x hx
  have hfy : 0 < f y := hpos y hy
  calc
    Real.log (f (a • x + b • y))
      ≤ Real.log (f x ^ a * f y ^ b) :=
        Real.log_le_log (hpos _ hxy) (hf.apply_le hx hy ha hb hab)
    _ = Real.log (f x ^ a) + Real.log (f y ^ b) :=
        Real.log_mul (Real.rpow_pos_of_pos hfx a).ne' (Real.rpow_pos_of_pos hfy b).ne'
    _ = a • Real.log (f x) + b • Real.log (f y) := by
        rw [Real.log_rpow hfx, Real.log_rpow hfy, smul_eq_mul, smul_eq_mul]

/-- If `f` is strictly positive on `s` and `x ↦ Real.log (f x)` is convex on `s`, then `f` is
logarithmically convex on `s`. -/
theorem ConvexOn.logConvexOn_of_log (hpos : ∀ x ∈ s, 0 < f x)
    (hlog : ConvexOn ℝ s (fun x ↦ Real.log (f x))) : LogConvexOn s f := by
  refine ⟨hlog.1, fun x hx ↦ (hpos x hx).le, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hlog.1 hx hy ha hb hab
  have hfx : 0 < f x := hpos x hx
  have hfy : 0 < f y := hpos y hy
  rw [← Real.exp_log (hpos _ hxy)]
  calc
    Real.exp (Real.log (f (a • x + b • y)))
      ≤ Real.exp (a • Real.log (f x) + b • Real.log (f y)) :=
        Real.exp_le_exp.mpr (hlog.2 hx hy ha hb hab)
    _ = Real.exp (a * Real.log (f x)) * Real.exp (b * Real.log (f y)) := by
        rw [Real.exp_add, smul_eq_mul, smul_eq_mul]
    _ = f x ^ a * f y ^ b := by
        rw [Real.rpow_def_of_pos hfx, Real.rpow_def_of_pos hfy, mul_comm a, mul_comm b]

/-- For a function `f` strictly positive on `s`, logarithmic convexity on `s` is equivalent to
convexity of `x ↦ Real.log (f x)` on `s`. -/
theorem logConvexOn_iff_convexOn_log (hpos : ∀ x ∈ s, 0 < f x) :
    LogConvexOn s f ↔ ConvexOn ℝ s (fun x ↦ Real.log (f x)) :=
  ⟨fun hf ↦ hf.convexOn_log hpos, ConvexOn.logConvexOn_of_log hpos⟩

/-- Every logarithmically convex function on `s` is convex on `s` (even if `f` vanishes at points
of `s`), via the weighted arithmetic-geometric mean inequality. -/
theorem LogConvexOn.convexOn (hf : LogConvexOn s f) : ConvexOn ℝ s f := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    f (a • x + b • y) ≤ f x ^ a * f y ^ b := hf.apply_le hx hy ha hb hab
    _ ≤ a • f x + b • f y := by
      simpa only [smul_eq_mul] using
        Real.geom_mean_le_arith_mean2_weighted ha hb (hf.nonneg hx) (hf.nonneg hy) hab

end LogCharacterization

/-! ### 3. Algebraic, Artin Additive, Affine, and Limit Closure -/

section Closure

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}

/-- Any nonnegative constant function `x ↦ c` (`0 ≤ c`, including `c = 0`) is logarithmically
convex on a convex set `s`. -/
theorem logConvexOn_const (hs : Convex ℝ s) {c : ℝ} (hc : 0 ≤ c) :
    LogConvexOn s (fun _ ↦ c) := by
  refine logConvexOn_iff_forall_pos.mpr ⟨hs, fun _ _ ↦ hc, fun _ _ _ _ a b ha _ hab ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc'
  · rw [Real.zero_rpow ha.ne', zero_mul]
  · rw [← Real.rpow_add hc', hab, Real.rpow_one]

/-- Pointwise product of two logarithmically convex functions on `s` is logarithmically convex on
`s`. -/
theorem LogConvexOn.mul {f g : E → ℝ} (hf : LogConvexOn s f) (hg : LogConvexOn s g) :
    LogConvexOn s (fun x ↦ f x * g x) := by
  refine ⟨hf.convex, fun x hx ↦ mul_nonneg (hf.nonneg hx) (hg.nonneg hx),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  calc
    f (a • x + b • y) * g (a • x + b • y)
      ≤ (f x ^ a * f y ^ b) * (g x ^ a * g y ^ b) :=
        mul_le_mul (hf.apply_le hx hy ha hb hab) (hg.apply_le hx hy ha hb hab)
          (hg.nonneg hxy) (mul_nonneg (Real.rpow_nonneg (hf.nonneg hx) a)
            (Real.rpow_nonneg (hf.nonneg hy) b))
    _ = (f x ^ a * g x ^ a) * (f y ^ b * g y ^ b) := mul_mul_mul_comm _ _ _ _
    _ = (f x * g x) ^ a * (f y * g y) ^ b := by
        rw [← Real.mul_rpow (hf.nonneg hx) (hg.nonneg hx),
          ← Real.mul_rpow (hf.nonneg hy) (hg.nonneg hy)]

/-- Pointwise multiplication by a nonnegative constant `c ≥ 0` preserves logarithmic convexity. -/
theorem LogConvexOn.const_mul {f : E → ℝ} (hf : LogConvexOn s f) {c : ℝ} (hc : 0 ≤ c) :
    LogConvexOn s (fun x ↦ c * f x) :=
  (logConvexOn_const hf.convex hc).mul hf

/-- Nonnegative scalar multiplication `c • f` (`0 ≤ c`) preserves logarithmic convexity. -/
theorem LogConvexOn.smul {f : E → ℝ} (hf : LogConvexOn s f) {c : ℝ} (hc : 0 ≤ c) :
    LogConvexOn s (fun x ↦ c • f x) :=
  hf.const_mul hc

/-- Finite pointwise products of logarithmically convex functions on a convex set `s` are
logarithmically convex on `s`. -/
theorem LogConvexOn.prod {ι : Type*} (t : Finset ι) {F : ι → E → ℝ} (hs : Convex ℝ s)
    (hF : ∀ i ∈ t, LogConvexOn s (F i)) :
    LogConvexOn s (fun x ↦ ∏ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty] using logConvexOn_const hs zero_le_one
  | insert i₀ t hi₀ ih =>
    simp_rw [Finset.prod_insert hi₀]
    exact (hF i₀ (Finset.mem_insert_self i₀ t)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Raising a logarithmically convex function on `s` to a nonnegative real exponent `p ≥ 0`
preserves logarithmic convexity. -/
theorem LogConvexOn.rpow {f : E → ℝ} (hf : LogConvexOn s f) {p : ℝ} (hp : 0 ≤ p) :
    LogConvexOn s (fun x ↦ f x ^ p) := by
  refine ⟨hf.convex, fun x hx ↦ Real.rpow_nonneg (hf.nonneg hx) p,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hfx : 0 ≤ f x := hf.nonneg hx
  have hfy : 0 ≤ f y := hf.nonneg hy
  calc
    f (a • x + b • y) ^ p
      ≤ (f x ^ a * f y ^ b) ^ p :=
        Real.rpow_le_rpow (hf.nonneg hxy) (hf.apply_le hx hy ha hb hab) hp
    _ = (f x ^ a) ^ p * (f y ^ b) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg hfx a) (Real.rpow_nonneg hfy b)
    _ = (f x ^ p) ^ a * (f y ^ p) ^ b := by
        rw [← Real.rpow_mul hfx, ← Real.rpow_mul hfy, mul_comm a p, mul_comm b p,
          Real.rpow_mul hfx, Real.rpow_mul hfy]

/-- Raising a logarithmically convex function on `s` to any natural power `n : ℕ` preserves
logarithmic convexity. -/
theorem LogConvexOn.pow {f : E → ℝ} (hf : LogConvexOn s f) (n : ℕ) :
    LogConvexOn s (fun x ↦ f x ^ n) := by
  simpa only [Real.rpow_natCast] using hf.rpow (Nat.cast_nonneg n)

/-- Squaring a logarithmically convex function on `s` preserves logarithmic convexity. -/
theorem LogConvexOn.sq {f : E → ℝ} (hf : LogConvexOn s f) :
    LogConvexOn s (fun x ↦ f x ^ 2) :=
  hf.pow 2

/-- Taking the square root of a logarithmically convex function on `s` preserves logarithmic
convexity. -/
theorem LogConvexOn.sqrt {f : E → ℝ} (hf : LogConvexOn s f) :
    LogConvexOn s (fun x ↦ Real.sqrt (f x)) := by
  simpa only [← Real.sqrt_eq_rpow] using hf.rpow (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- Two-point weighted Hölder inequality `u₁ ^ a * v₁ ^ b + u₂ ^ a * v₂ ^ b ≤
(u₁ + u₂) ^ a * (v₁ + v₂) ^ b` for `u₁, u₂, v₁, v₂ ≥ 0` and `a, b ≥ 0` with `a + b = 1`, proved
from the two-term weighted AM-GM inequality. -/
private lemma rpow_mul_add_rpow_mul_le {u₁ u₂ v₁ v₂ a b : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    u₁ ^ a * v₁ ^ b + u₂ ^ a * v₂ ^ b ≤ (u₁ + u₂) ^ a * (v₁ + v₂) ^ b := by
  obtain rfl | ha' := ha.eq_or_lt
  · rw [zero_add] at hab
    subst hab
    simp only [Real.rpow_zero, Real.rpow_one, one_mul, le_rfl]
  obtain rfl | hb' := hb.eq_or_lt
  · rw [add_zero] at hab
    subst hab
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, le_rfl]
  set U : ℝ := u₁ + u₂
  set V : ℝ := v₁ + v₂
  have hU_nonneg : 0 ≤ U := add_nonneg hu₁ hu₂
  have hV_nonneg : 0 ≤ V := add_nonneg hv₁ hv₂
  obtain hU0 | hU := hU_nonneg.eq_or_lt
  · have hu₁0 : u₁ = 0 := by linarith
    have hu₂0 : u₂ = 0 := by linarith
    simp only [hu₁0, hu₂0, Real.zero_rpow ha'.ne', zero_mul, add_zero]
    exact mul_nonneg (Real.rpow_nonneg hU_nonneg a) (Real.rpow_nonneg hV_nonneg b)
  obtain hV0 | hV := hV_nonneg.eq_or_lt
  · have hv₁0 : v₁ = 0 := by linarith
    have hv₂0 : v₂ = 0 := by linarith
    simp only [hv₁0, hv₂0, Real.zero_rpow hb'.ne', mul_zero, add_zero]
    exact mul_nonneg (Real.rpow_nonneg hU_nonneg a) (Real.rpow_nonneg hV_nonneg b)
  have hUa : 0 < U ^ a := Real.rpow_pos_of_pos hU a
  have hVb : 0 < V ^ b := Real.rpow_pos_of_pos hV b
  have hW : 0 < U ^ a * V ^ b := mul_pos hUa hVb
  rw [← div_le_one hW]
  have h1 : u₁ ^ a * v₁ ^ b / (U ^ a * V ^ b) ≤ a * (u₁ / U) + b * (v₁ / V) := by
    calc
      u₁ ^ a * v₁ ^ b / (U ^ a * V ^ b)
        = (u₁ ^ a / U ^ a) * (v₁ ^ b / V ^ b) := (div_mul_div_comm _ _ _ _).symm
      _ = (u₁ / U) ^ a * (v₁ / V) ^ b := by
          rw [← Real.div_rpow hu₁ hU.le a, ← Real.div_rpow hv₁ hV.le b]
      _ ≤ a * (u₁ / U) + b * (v₁ / V) :=
          Real.geom_mean_le_arith_mean2_weighted ha hb
            (div_nonneg hu₁ hU.le) (div_nonneg hv₁ hV.le) hab
  have h2 : u₂ ^ a * v₂ ^ b / (U ^ a * V ^ b) ≤ a * (u₂ / U) + b * (v₂ / V) := by
    calc
      u₂ ^ a * v₂ ^ b / (U ^ a * V ^ b)
        = (u₂ ^ a / U ^ a) * (v₂ ^ b / V ^ b) := (div_mul_div_comm _ _ _ _).symm
      _ = (u₂ / U) ^ a * (v₂ / V) ^ b := by
          rw [← Real.div_rpow hu₂ hU.le a, ← Real.div_rpow hv₂ hV.le b]
      _ ≤ a * (u₂ / U) + b * (v₂ / V) :=
          Real.geom_mean_le_arith_mean2_weighted ha hb
            (div_nonneg hu₂ hU.le) (div_nonneg hv₂ hV.le) hab
  calc
    (u₁ ^ a * v₁ ^ b + u₂ ^ a * v₂ ^ b) / (U ^ a * V ^ b)
      = u₁ ^ a * v₁ ^ b / (U ^ a * V ^ b) + u₂ ^ a * v₂ ^ b / (U ^ a * V ^ b) := add_div _ _ _
    _ ≤ (a * (u₁ / U) + b * (v₁ / V)) + (a * (u₂ / U) + b * (v₂ / V)) := add_le_add h1 h2
    _ = a * ((u₁ + u₂) / U) + b * ((v₁ + v₂) / V) := by ring
    _ = 1 := by rw [div_self hU.ne', div_self hV.ne', mul_one, mul_one, hab]

/-- **Artin's additive closure theorem.** The pointwise sum of two logarithmically convex functions
on `s` is logarithmically convex on `s`. -/
theorem LogConvexOn.add {f g : E → ℝ} (hf : LogConvexOn s f) (hg : LogConvexOn s g) :
    LogConvexOn s (fun x ↦ f x + g x) := by
  refine ⟨hf.convex, fun x hx ↦ add_nonneg (hf.nonneg hx) (hg.nonneg hx),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    f (a • x + b • y) + g (a • x + b • y)
      ≤ f x ^ a * f y ^ b + g x ^ a * g y ^ b :=
        add_le_add (hf.apply_le hx hy ha hb hab) (hg.apply_le hx hy ha hb hab)
    _ ≤ (f x + g x) ^ a * (f y + g y) ^ b :=
        rpow_mul_add_rpow_mul_le (hf.nonneg hx) (hg.nonneg hx) (hf.nonneg hy) (hg.nonneg hy)
          ha hb hab

/-- Finite pointwise sums of logarithmically convex functions on a convex set `s` are
logarithmically convex on `s`. -/
theorem LogConvexOn.sum {ι : Type*} (t : Finset ι) {F : ι → E → ℝ} (hs : Convex ℝ s)
    (hF : ∀ i ∈ t, LogConvexOn s (F i)) :
    LogConvexOn s (fun x ↦ ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using logConvexOn_const hs le_rfl
  | insert i₀ t hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hF i₀ (Finset.mem_insert_self i₀ t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Precomposing a logarithmically convex function on `s` with an `ℝ`-linear map `g : F →ₗ[ℝ] E`
yields a logarithmically convex function on `g ⁻¹' s`. -/
theorem LogConvexOn.comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F] {f : E → ℝ}
    (hf : LogConvexOn s f) (g : F →ₗ[ℝ] E) :
    LogConvexOn (g ⁻¹' s) (f ∘ g) :=
  ⟨hf.convex.linear_preimage g, fun _ hx ↦ hf.nonneg hx, fun x hx y hy a b ha hb hab ↦ by
    change f (g (a • x + b • y)) ≤ f (g x) ^ a * f (g y) ^ b
    rw [g.map_add, g.map_smul, g.map_smul]
    exact hf.apply_le hx hy ha hb hab⟩

/-- **Pointwise filter-limit closure.** If `s` is convex, `F i` is eventually logarithmically
convex on `s` along a nontrivial filter `l`, and `F i x` tends to `f x` along `l` for every
`x ∈ s`, then `f` is logarithmically convex on `s`. -/
theorem logConvexOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → E → ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hF : ∀ᶠ i in l, LogConvexOn s (F i))
    (htend : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    LogConvexOn s f := by
  refine logConvexOn_iff_forall_pos.mpr ⟨hs, fun x hx ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · exact ge_of_tendsto (htend x hx) (hF.mono fun i hi ↦ hi.nonneg hx)
  · have hxy : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
    have hRHS : Tendsto (fun i ↦ F i x ^ a * F i y ^ b) l (𝓝 (f x ^ a * f y ^ b)) :=
      ((htend x hx).rpow_const (.inr ha.le)).mul ((htend y hy).rpow_const (.inr hb.le))
    exact le_of_tendsto_of_tendsto (htend _ hxy) hRHS
      (hF.mono fun i hi ↦ hi.apply_le hx hy ha.le hb.le hab)

end Closure

section AffineClosure

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Precomposing a logarithmically convex function on `s` with an affine map `g : F →ᵃ[ℝ] E` yields
a logarithmically convex function on `g ⁻¹' s`. -/
theorem LogConvexOn.comp_affineMap {s : Set E} {f : E → ℝ} (g : F →ᵃ[ℝ] E)
    (hf : LogConvexOn s f) : LogConvexOn (g ⁻¹' s) (f ∘ g) :=
  ⟨hf.convex.affine_preimage g, fun _ hx ↦ hf.nonneg hx, fun x hx y hy a b ha hb hab ↦ by
    change f (g (a • x + b • y)) ≤ f (g x) ^ a * f (g y) ^ b
    rw [_root_.Convex.combo_affine_apply hab]
    exact hf.apply_le hx hy ha hb hab⟩

end AffineClosure

/-- Pulling back a logarithmically convex function `f : ℝ → ℝ` on `s ⊆ ℝ` along the segment joining
`a ∈ s` and `b ∈ s` yields a logarithmically convex function on `[0, 1]`. -/
theorem LogConvexOn.comp_affine_Icc {s : Set ℝ} {f : ℝ → ℝ} (hf : LogConvexOn s f) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) :
    LogConvexOn (Icc (0 : ℝ) 1) (fun t ↦ f ((1 - t) * a + t * b)) := by
  refine ((hf.comp_affineMap (AffineMap.lineMap a b)).subset
    (hf.convex.mapsTo_lineMap ha hb) (convex_Icc 0 1)).congr fun t _ ↦ ?_
  simp only [Function.comp_apply, AffineMap.lineMap_apply_module, smul_eq_mul]

/-! ### 4. Canonical Benchmarks and Sharpness Counterexamples -/

section Benchmarks

/-- The real exponential function `Real.exp` is logarithmically convex on every convex set
`s ⊆ ℝ`. -/
theorem logConvexOn_exp {s : Set ℝ} (hs : Convex ℝ s) : LogConvexOn s Real.exp :=
  ConvexOn.logConvexOn_of_log (fun x _ ↦ Real.exp_pos x)
    ⟨hs, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [Real.log_exp, smul_eq_mul, le_rfl]⟩

/-- For any positive reals `x > 0` and `y > 0`, the geometric interpolation profile
`t ↦ x ^ (1 - t) * y ^ t` is logarithmically convex on `ℝ`. -/
theorem logConvexOn_rpow_const_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LogConvexOn univ (fun t : ℝ ↦ x ^ (1 - t) * y ^ t) := by
  refine ConvexOn.logConvexOn_of_log
    (fun t _ ↦ mul_pos (Real.rpow_pos_of_pos hx (1 - t)) (Real.rpow_pos_of_pos hy t)) ?_
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b _ _ hab ↦ ?_⟩
  have hlog : ∀ t : ℝ, Real.log (x ^ (1 - t) * y ^ t) =
      (1 - t) * Real.log x + t * Real.log y := fun t ↦ by
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hx, Real.log_rpow hy]
  dsimp only
  rw [hlog, hlog, hlog]
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination (hab.symm) * Real.log x)

/-- **Sharpness of `LogConvexOn.convexOn`.** On `[1, 9]`, the identity map is convex and strictly
positive everywhere, yet fails to be logarithmically convex because at the midpoint `5` one has
`5 > 1 ^ (1 / 2) * 9 ^ (1 / 2) = 3`. -/
theorem not_logConvexOn_id_Icc :
    ConvexOn ℝ (Icc (1 : ℝ) 9) id ∧
      (∀ x ∈ Icc (1 : ℝ) 9, 0 < id x) ∧
      ¬ LogConvexOn (Icc (1 : ℝ) 9) id := by
  refine ⟨convexOn_id (convex_Icc 1 9), fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1, fun h ↦ ?_⟩
  have hmid := h.apply_le (x := 1) ⟨le_rfl, by norm_num⟩ (y := 9) ⟨by norm_num, le_rfl⟩
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [id_eq, smul_eq_mul, Real.one_rpow, one_mul, h9] at hmid
  norm_num at hmid

/-- **Sharpness of openness in `LogConvexOn.eq_zero_or_pos_of_isOpen`.** On the closed interval
`[0, 1]`, the boundary-jump function `t ↦ if t < 1 then 0 else 1` is logarithmically convex,
vanishes on `[0, 1)`, and equals `1` at the endpoint `1`. -/
theorem logConvexOn_ite_lt_one_Icc :
    LogConvexOn (Icc (0 : ℝ) 1) (fun t : ℝ ↦ if t < 1 then (0 : ℝ) else 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (if t < 1 then (0 : ℝ) else 1) = 0) ∧
      (if (1 : ℝ) < 1 then (0 : ℝ) else 1) = 1 := by
  refine ⟨logConvexOn_iff_forall_pos.mpr ⟨convex_Icc 0 1,
    fun t _ ↦ by split_ifs <;> norm_num, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun t ht ↦ by simp only [ht.2, ↓reduceIte], by norm_num⟩
  by_cases hxy : x = 1 ∧ y = 1
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [smul_eq_mul, mul_one, hab, lt_irrefl, ↓reduceIte, Real.one_rpow, le_rfl]
  · have hlt : a • x + b • y < 1 := by
      simp only [smul_eq_mul]
      rcases hx.2.eq_or_lt with rfl | hx'
      · have hy' : y < 1 := hy.2.lt_of_ne fun hy1 ↦ hxy ⟨rfl, hy1⟩
        nlinarith
      · nlinarith [hy.2]
    simp only [hlt, ↓reduceIte]
    exact mul_nonneg (Real.rpow_nonneg (by split_ifs <;> norm_num) a)
      (Real.rpow_nonneg (by split_ifs <;> norm_num) b)

end Benchmarks

end Convex
