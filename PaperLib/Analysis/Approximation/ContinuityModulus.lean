module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Moduli of Continuity, $\omega$-Lipschitz Seminorms, and Smooth Extension

This module develops abstract moduli of continuity on $[0, \infty)$ (`Real.IsContinuityModulus`),
the associated $\omega$-Lipschitz regularity and seminorm calculus on pseudometric and normed
spaces (`Metric.IsModulusLipschitzOn`, `Metric.modulusLipSeminormOn`), $C^1$-approximation
sufficiency criteria for $\omega$-Lipschitz regularity on normed spaces, and anchored compactly
supported McShane--Whitney extension and normalized-bump mollification in Euclidean spaces
$\mathbb{R}^d$.

## Main declarations

* `Real.IsContinuityModulus`, `Real.isContinuityModulus_def`, `Real.isContinuityModulus_iff`:
  abstract modulus of continuity predicate (`ω 0 = 0`, continuous, monotone, concave on `[0, ∞)`),
  together with secant-slope monotonicity (`Real.IsContinuityModulus.div_le_div_of_le`,
  `Real.IsContinuityModulus.le_div_mul`), subadditivity (`Real.IsContinuityModulus.subadditive`),
  scaling (`Real.IsContinuityModulus.le_max_one_mul`, `Real.IsContinuityModulus.doubling`,
  `Real.IsContinuityModulus.nsmul_le`, `Real.IsContinuityModulus.two_pow_mul_le`), dichotomy
  (`Real.IsContinuityModulus.zero_or_pos`), standard examples (`Real.isContinuityModulus_id`,
  `Real.isContinuityModulus_rpow`, `Real.isContinuityModulus_sqrt`), and negative witness
  (`Real.not_isContinuityModulus_sq`).
* `Metric.IsModulusLipschitzOn`, `Metric.IsModulusLipschitz`, `Metric.modulusLipSeminormOn`,
  `Metric.modulusLipSeminorm`: $\omega$-Lipschitz predicate and optimal seminorm with
  characterizations (`Metric.dist_le_modulusLipSeminormOn_mul`,
  `Metric.modulusLipSeminormOn_le_iff`, `Metric.modulusLipSeminormOn_eq_sSup_div`), uniform
  continuity (`Metric.IsModulusLipschitzOn.uniformContinuousOn`), seminorm algebra, and Hölder
  bridges.
* `Metric.isModulusLipschitzOn_of_approx`, `Metric.isModulusLipschitzOn_of_approx_small`,
  `Metric.isModulusLipschitzOn_of_approx_small_of_isCompact`,
  `Metric.isModulusLipschitzOn_of_approx_small_of_totallyBounded`: sufficiency of quantitative $C^1$
  approximation on thickenings `thickening δ K` for $\omega$-Lipschitz regularity, plus sharpness
  counterexamples (`Metric.not_isModulusLipschitzOn_step`,
  `Metric.exists_not_isModulusLipschitzOn_of_approx_small_zero_modulus`).
* `Metric.modulusInfEnvelope`, `Metric.exists_hasCompactSupport_extension_sub`,
  `ContDiffBump.tsupport_normed_convolution_subset_cthickening`,
  `ContDiffBump.hasCompactSupport_normed_convolution`,
  `ContDiffBump.dist_normed_convolution_le_of_isModulusLipschitz`,
  `ContDiffBump.isModulusLipschitz_normed_convolution`,
  `ContDiffBump.modulusLipSeminorm_normed_convolution_le`,
  `Metric.exists_contDiff_extension_sub_approx`: anchored compactly supported McShane--Whitney
  extension and smooth mollification with uniform `C_ext` and `ε₀` depending only on `(K, U)`.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Convolution NNReal

/-! ### 1. Abstract Moduli of Continuity on `[0, ∞)` -/

namespace Real

/-- An abstract **modulus of continuity** is a function `ω : ℝ → ℝ` satisfying `ω 0 = 0` that is
continuous, monotone nondecreasing, and concave on `[0, ∞)`. -/
def IsContinuityModulus (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ConcaveOn ℝ (Ici 0) ω

/-- Definitional expansion of `Real.IsContinuityModulus`. -/
theorem isContinuityModulus_def (ω : ℝ → ℝ) :
    IsContinuityModulus ω =
      (ω 0 = 0 ∧ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ConcaveOn ℝ (Ici 0) ω) :=
  rfl

/-- Characterization of `Real.IsContinuityModulus`. -/
@[simp, grind =]
theorem isContinuityModulus_iff {ω : ℝ → ℝ} :
    IsContinuityModulus ω ↔
      ω 0 = 0 ∧ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ConcaveOn ℝ (Ici 0) ω :=
  Iff.rfl

namespace IsContinuityModulus

variable {ω ω₁ ω₂ : ℝ → ℝ}

theorem map_zero (hω : IsContinuityModulus ω) : ω 0 = 0 :=
  hω.1

theorem continuousOn (hω : IsContinuityModulus ω) : ContinuousOn ω (Ici 0) :=
  hω.2.1

theorem monotoneOn (hω : IsContinuityModulus ω) : MonotoneOn ω (Ici 0) :=
  hω.2.2.1

theorem concaveOn (hω : IsContinuityModulus ω) : ConcaveOn ℝ (Ici 0) ω :=
  hω.2.2.2

/-- Any modulus of continuity is nonnegative on `[0, ∞)`. -/
theorem nonneg (hω : IsContinuityModulus ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t := by
  simpa only [hω.map_zero] using hω.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

/-- Right-continuity of a modulus of continuity at `0`. -/
theorem continuousWithinAt_zero (hω : IsContinuityModulus ω) :
    ContinuousWithinAt ω (Ici 0) 0 :=
  hω.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)

/-- Right-limit `ω t → 0` as `t → 0⁺`. -/
theorem tendsto_nhdsWithin_zero (hω : IsContinuityModulus ω) :
    Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
  simpa only [hω.map_zero] using hω.continuousWithinAt_zero.tendsto

/-- Secant inequality `t₁ * ω t₂ ≤ t₂ * ω t₁` for `0 < t₁ ≤ t₂`. -/
theorem le_div_mul (hω : IsContinuityModulus ω) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂) :
    t₁ * ω t₂ ≤ t₂ * ω t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le h₁₂
  set a : ℝ := t₁ / t₂
  have ha0 : 0 ≤ a := div_nonneg ht₁.le ht₂.le
  have ha1 : a ≤ 1 := (div_le_one ht₂).mpr h₁₂
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hconc := hω.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Ici 0) ht₂.le h1a ha0 (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add, hω.map_zero,
    show a * t₂ = t₁ from div_mul_cancel₀ t₁ ht₂.ne'] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc ht₂.le
  rwa [← mul_assoc, mul_div_cancel₀ _ ht₂.ne'] at hmul

/-- Decreasing secant slope `ω t₂ / t₂ ≤ ω t₁ / t₁` for `0 < t₁ ≤ t₂`. -/
theorem div_le_div_of_le (hω : IsContinuityModulus ω) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂) : ω t₂ / t₂ ≤ ω t₁ / t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le h₁₂
  rw [div_le_div_iff₀ ht₂ ht₁]
  simpa only [mul_comm] using hω.le_div_mul ht₁ h₁₂

/-- Scaling bound `ω (c * t) ≤ c * ω t` for `c ≥ 1` and `t ≥ 0`. -/
theorem le_mul_of_one_le (hω : IsContinuityModulus ω) {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    ω (c * t) ≤ c * ω t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hω.map_zero]
  · have h := hω.le_div_mul ht_pos (le_mul_of_one_le_left ht_pos.le hc)
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) ht_pos

/-- General scaling bound `ω (c * t) ≤ max 1 c * ω t` for `c ≥ 0` and `t ≥ 0`. -/
theorem le_max_one_mul (hω : IsContinuityModulus ω) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ω (c * t) ≤ max 1 c * ω t := by
  rcases le_or_gt c 1 with hc1 | hc1
  · rw [max_eq_left hc1, one_mul]
    exact hω.monotoneOn (mul_nonneg hc ht) ht (mul_le_of_le_one_left ht hc1)
  · rw [max_eq_right hc1.le]
    exact hω.le_mul_of_one_le hc1.le ht

/-- Subadditivity `ω (a + b) ≤ ω a + ω b` on `[0, ∞)`. -/
theorem subadditive (hω : IsContinuityModulus ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ω (a + b) ≤ ω a + ω b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hω.map_zero]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [hω.map_zero]
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a * ω (a + b) ≤ (a + b) * ω a := hω.le_div_mul ha_pos (by linarith)
  have hb_le : b * ω (a + b) ≤ (a + b) * ω b := hω.le_div_mul hb_pos (by linarith)
  have hsum : (a + b) * ω (a + b) ≤ (a + b) * (ω a + ω b) := by linarith
  exact le_of_mul_le_mul_left hsum hab

/-- Natural-number scaling `ω (n * t) ≤ n * ω t` for `t ≥ 0`. -/
theorem nsmul_le (hω : IsContinuityModulus ω) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ω (n * t) ≤ n * ω t := by
  induction n with
  | zero => simp [hω.map_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (hω.subadditive (mul_nonneg (Nat.cast_nonneg n) ht) ht).trans (add_le_add ih le_rfl)

/-- Doubling bound `ω (2 * t) ≤ 2 * ω t` for `t ≥ 0`. -/
theorem doubling (hω : IsContinuityModulus ω) {t : ℝ} (ht : 0 ≤ t) :
    ω (2 * t) ≤ 2 * ω t := by
  simpa using hω.nsmul_le 2 ht

/-- Dyadic scaling `ω (2 ^ k * t) ≤ 2 ^ k * ω t` for `k : ℕ` and `t ≥ 0`. -/
theorem two_pow_mul_le (hω : IsContinuityModulus ω) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ω (2 ^ k * t) ≤ 2 ^ k * ω t := by
  simpa using hω.nsmul_le (2 ^ k) ht

/-- Dichotomy: either `ω` vanishes identically on `[0, ∞)` or `ω t > 0` for all `t > 0`. -/
theorem zero_or_pos (hω : IsContinuityModulus ω) :
    (∀ t ≥ 0, ω t = 0) ∨ (∀ t > 0, 0 < ω t) := by
  by_cases hzero : ∀ t ≥ 0, ω t = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨t₀, ht₀, hne⟩ := hzero
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ fun h ↦ hne (h ▸ hω.map_zero)
    have hωt₀ : 0 < ω t₀ := lt_of_le_of_ne (hω.nonneg ht₀) (Ne.symm hne)
    intro t ht
    rcases le_or_gt t t₀ with hle | hlt
    · have hmul : 0 < t₀ * ω t := (mul_pos ht hωt₀).trans_le (hω.le_div_mul ht hle)
      exact pos_of_mul_pos_right hmul ht₀_pos.le
    · exact hωt₀.trans_le (hω.monotoneOn ht₀ (ht₀.trans hlt.le) hlt.le)

/-- Nonnegative scalar multiples preserve `Real.IsContinuityModulus`. -/
theorem const_smul (hω : IsContinuityModulus ω) {c : ℝ} (hc : 0 ≤ c) :
    IsContinuityModulus (fun t ↦ c * ω t) :=
  ⟨by simp [hω.map_zero], continuousOn_const.mul hω.continuousOn,
    fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hω.monotoneOn ha hb hab) hc,
    hω.concaveOn.smul hc⟩

/-- Pointwise sums preserve `Real.IsContinuityModulus`. -/
theorem add (hω₁ : IsContinuityModulus ω₁) (hω₂ : IsContinuityModulus ω₂) :
    IsContinuityModulus (ω₁ + ω₂) :=
  ⟨by simp [hω₁.map_zero, hω₂.map_zero], hω₁.continuousOn.add hω₂.continuousOn,
    hω₁.monotoneOn.add hω₂.monotoneOn, hω₁.concaveOn.add hω₂.concaveOn⟩

/-- Pointwise minima of two moduli of continuity are moduli of continuity. -/
theorem min (hω₁ : IsContinuityModulus ω₁) (hω₂ : IsContinuityModulus ω₂) :
    IsContinuityModulus (fun t ↦ Min.min (ω₁ t) (ω₂ t)) := by
  refine ⟨by simp [hω₁.map_zero, hω₂.map_zero],
    continuous_min.comp_continuousOn (hω₁.continuousOn.prodMk hω₂.continuousOn),
    fun a ha b hb hab ↦ min_le_min (hω₁.monotoneOn ha hb hab) (hω₂.monotoneOn ha hb hab),
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  simp only [smul_eq_mul, le_min_iff]
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans
      (hω₁.concaveOn.2 hx hy ha hb hab)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans
      (hω₂.concaveOn.2 hx hy ha hb hab)

/-- Truncating a modulus of continuity at a nonnegative cap `M ≥ 0` yields a modulus of
continuity. -/
theorem min_const (hω : IsContinuityModulus ω) {M : ℝ} (hM : 0 ≤ M) :
    IsContinuityModulus (fun t ↦ Min.min (ω t) M) := by
  refine ⟨by simp [hω.map_zero, hM],
    continuous_min.comp_continuousOn (hω.continuousOn.prodMk continuousOn_const),
    fun a ha b hb hab ↦ min_le_min (hω.monotoneOn ha hb hab) le_rfl,
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  simp only [smul_eq_mul, le_min_iff]
  constructor
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans
      (hω.concaveOn.2 hx hy ha hb hab)
  · calc
      a * Min.min (ω x) M + b * Min.min (ω y) M
          ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = M := by rw [← add_mul, hab, one_mul]

end IsContinuityModulus

/-- The zero function is a modulus of continuity. -/
theorem isContinuityModulus_zero : IsContinuityModulus (0 : ℝ → ℝ) :=
  ⟨rfl, continuousOn_const, monotoneOn_const, concaveOn_const 0 (convex_Ici 0)⟩

/-- The identity `id : ℝ → ℝ` is a modulus of continuity. -/
theorem isContinuityModulus_id : IsContinuityModulus id :=
  ⟨rfl, continuousOn_id, fun _ _ _ _ h ↦ h,
    (LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)⟩

/-- `t ↦ max 0 t` is a modulus of continuity. -/
theorem isContinuityModulus_max_zero : IsContinuityModulus (fun t ↦ max 0 t) :=
  ⟨by simp, (continuous_const.max continuous_id).continuousOn,
    fun _ _ _ _ hab ↦ max_le_max le_rfl hab,
    isContinuityModulus_id.concaveOn.congr fun _ hx ↦ (max_eq_right hx).symm⟩

/-- Power moduli `t ↦ t ^ α` are moduli of continuity for `0 < α ≤ 1`. -/
theorem isContinuityModulus_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsContinuityModulus (fun t : ℝ ↦ t ^ α) :=
  ⟨Real.zero_rpow hα₀.ne', continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα₀.le,
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hα₀.le, Real.concaveOn_rpow hα₀.le hα₁⟩

/-- Truncated power moduli `t ↦ max 0 t ^ α` are moduli of continuity for `0 < α ≤ 1`. -/
theorem isContinuityModulus_max_zero_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsContinuityModulus (fun t : ℝ ↦ max 0 t ^ α) := by
  have h := isContinuityModulus_rpow hα₀ hα₁
  refine ⟨by simp [hα₀.ne'], (continuous_const.max continuous_id |>.rpow_const fun _ ↦
      Or.inr hα₀.le).continuousOn,
    fun a _ b _ hab ↦ Real.rpow_le_rpow (le_max_left 0 a) (max_le_max le_rfl hab) hα₀.le,
    h.concaveOn.congr fun _ hx ↦ by simp [max_eq_right hx]⟩

/-- The square root `Real.sqrt` is a modulus of continuity. -/
theorem isContinuityModulus_sqrt : IsContinuityModulus Real.sqrt := by
  simpa only [← Real.sqrt_eq_rpow] using
    isContinuityModulus_rpow (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

/-- Negative witness: `t ↦ t ^ 2` is not a modulus of continuity (violates doubling). -/
theorem not_isContinuityModulus_sq : ¬ IsContinuityModulus (fun t : ℝ ↦ t ^ 2) := by
  intro h
  have hd := h.doubling (t := 1) zero_le_one
  norm_num at hd

end Real

/-! ### 2. `ω`-Lipschitz Maps and Seminorms -/

namespace Metric

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` is **`ω`-Lipschitz on `K`** if there exists `C ≥ 0` such that
`dist (f x) (f y) ≤ C * ω (dist x y)` for all `x, y ∈ K`. -/
def IsModulusLipschitzOn (ω : ℝ → ℝ) (f : X → Y) (K : Set X) : Prop :=
  ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)

/-- Definitional expansion of `Metric.IsModulusLipschitzOn`. -/
theorem isModulusLipschitzOn_def (ω : ℝ → ℝ) (f : X → Y) (K : Set X) :
    IsModulusLipschitzOn ω f K =
      (∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)) :=
  rfl

/-- Characterization of `Metric.IsModulusLipschitzOn`. -/
@[simp, grind =]
theorem isModulusLipschitzOn_iff {ω : ℝ → ℝ} {f : X → Y} {K : Set X} :
    IsModulusLipschitzOn ω f K ↔
      ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y) :=
  Iff.rfl

/-- Global **`ω`-Lipschitz** predicate on `X`. -/
def IsModulusLipschitz (ω : ℝ → ℝ) (f : X → Y) : Prop :=
  IsModulusLipschitzOn ω f univ

/-- Definitional expansion of `Metric.IsModulusLipschitz`. -/
theorem isModulusLipschitz_def (ω : ℝ → ℝ) (f : X → Y) :
    IsModulusLipschitz ω f = IsModulusLipschitzOn ω f univ :=
  rfl

/-- Characterization of `Metric.IsModulusLipschitz`. -/
@[simp, grind =]
theorem isModulusLipschitz_iff {ω : ℝ → ℝ} {f : X → Y} :
    IsModulusLipschitz ω f ↔ ∃ C ≥ 0, ∀ x y : X, dist (f x) (f y) ≤ C * ω (dist x y) := by
  simp [isModulusLipschitz_def]

/-- Optimal **`ω`-Lipschitz seminorm** of `f : X → Y` on `K`, defined as the infimum of all
nonnegative constants `C` witnessing `dist (f x) (f y) ≤ C * ω (dist x y)` on `K`. Totalizes to `0`
when `¬ IsModulusLipschitzOn ω f K`. -/
noncomputable def modulusLipSeminormOn (ω : ℝ → ℝ) (f : X → Y) (K : Set X) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)}

/-- Definitional formula for `Metric.modulusLipSeminormOn`. -/
theorem modulusLipSeminormOn_def (ω : ℝ → ℝ) (f : X → Y) (K : Set X) :
    modulusLipSeminormOn ω f K =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)} :=
  rfl

/-- Global **`ω`-Lipschitz seminorm** of `f : X → Y`. -/
noncomputable def modulusLipSeminorm (ω : ℝ → ℝ) (f : X → Y) : ℝ :=
  modulusLipSeminormOn ω f univ

/-- Definitional formula for `Metric.modulusLipSeminorm`. -/
theorem modulusLipSeminorm_def (ω : ℝ → ℝ) (f : X → Y) :
    modulusLipSeminorm ω f = modulusLipSeminormOn ω f univ :=
  rfl

/-- `Metric.modulusLipSeminormOn` is always nonnegative. -/
theorem modulusLipSeminormOn_nonneg (ω : ℝ → ℝ) (f : X → Y) (K : Set X) :
    0 ≤ modulusLipSeminormOn ω f K :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- `Metric.modulusLipSeminorm` is always nonnegative. -/
theorem modulusLipSeminorm_nonneg (ω : ℝ → ℝ) (f : X → Y) :
    0 ≤ modulusLipSeminorm ω f :=
  modulusLipSeminormOn_nonneg ω f univ

/-- Totalization: `modulusLipSeminormOn ω f K = 0` when `f` is not `ω`-Lipschitz on `K`. -/
theorem modulusLipSeminormOn_eq_zero_of_not {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : ¬ IsModulusLipschitzOn ω f K) : modulusLipSeminormOn ω f K = 0 := by
  have hemp : {C : ℝ | 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)} = ∅ := by
    ext C; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hC; exact hf ⟨C, hC.1, hC.2⟩
  rw [modulusLipSeminormOn_def, hemp, Real.sInf_empty]

/-- Upper bound on `modulusLipSeminormOn` from any explicit nonnegative witness `C`. -/
theorem modulusLipSeminormOn_le_of_forall {ω : ℝ → ℝ} {f : X → Y} {K : Set X} {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y)) :
    modulusLipSeminormOn ω f K ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC₀, hC⟩

/-- Upper bound on `modulusLipSeminorm` from any explicit nonnegative witness `C`. -/
theorem modulusLipSeminorm_le_of_forall {ω : ℝ → ℝ} {f : X → Y} {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ x y : X, dist (f x) (f y) ≤ C * ω (dist x y)) :
    modulusLipSeminorm ω f ≤ C :=
  modulusLipSeminormOn_le_of_forall hC₀ fun x _ y _ ↦ hC x y

/-- Attainment: when `IsModulusLipschitzOn ω f K`, the infimum `modulusLipSeminormOn ω f K` is
itself a valid `ω`-Lipschitz constant on `K`. -/
theorem dist_le_modulusLipSeminormOn_mul {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    dist (f x) (f y) ≤ modulusLipSeminormOn ω f K * ω (dist x y) := by
  obtain ⟨C₀, hC₀, hC₀_le⟩ := hf
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ u ∈ K, ∀ v ∈ K, dist (f u) (f v) ≤ C * ω (dist u v)}.Nonempty :=
    ⟨C₀, hC₀, hC₀_le⟩
  rcases lt_trichotomy (ω (dist x y)) 0 with hneg | hzero | hpos
  · have hS0 : ∀ C ∈ {C : ℝ | 0 ≤ C ∧ ∀ u ∈ K, ∀ v ∈ K, dist (f u) (f v) ≤ C * ω (dist u v)},
        C ≤ 0 := fun C hC ↦ by
      by_contra! hCpos
      have h1 : 0 ≤ dist (f x) (f y) := dist_nonneg
      have h2 : dist (f x) (f y) ≤ C * ω (dist x y) := hC.2 x hx y hy
      have h3 : C * ω (dist x y) < 0 := mul_neg_of_pos_of_neg hCpos hneg
      linarith
    have hinf0 : modulusLipSeminormOn ω f K = 0 :=
      le_antisymm (csInf_le_of_le ⟨0, fun _ h ↦ h.1⟩ hne.some_mem (hS0 _ hne.some_mem))
        (modulusLipSeminormOn_nonneg ω f K)
    have hdist0 : dist (f x) (f y) = 0 := by
      have h1 : dist (f x) (f y) ≤ C₀ * ω (dist x y) := hC₀_le x hx y hy
      have h2 : C₀ * ω (dist x y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC₀ hneg.le
      exact le_antisymm (h1.trans h2) dist_nonneg
    rw [hinf0, zero_mul, hdist0]
  · have hdist0 : dist (f x) (f y) = 0 := by
      have h1 := hC₀_le x hx y hy
      rw [hzero, mul_zero] at h1
      exact le_antisymm h1 dist_nonneg
    rw [hzero, mul_zero, hdist0]
  · have hdiv : dist (f x) (f y) / ω (dist x y) ≤ modulusLipSeminormOn ω f K :=
      le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (hC.2 x hx y hy)
    exact (div_le_iff₀ hpos).mp hdiv

/-- Global attainment: when `IsModulusLipschitz ω f`, `modulusLipSeminorm ω f` is a valid global
`ω`-Lipschitz constant. -/
theorem dist_le_modulusLipSeminorm_mul {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (x y : X) :
    dist (f x) (f y) ≤ modulusLipSeminorm ω f * ω (dist x y) :=
  dist_le_modulusLipSeminormOn_mul hf (mem_univ x) (mem_univ y)

/-- Characterization of `modulusLipSeminormOn ω f K ≤ C` when `IsModulusLipschitzOn ω f K`,
`ω ≥ 0` on `[0, ∞)`, and `C ≥ 0`. -/
theorem modulusLipSeminormOn_le_iff {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hω : ∀ t ≥ 0, 0 ≤ ω t) {C : ℝ} (hC : 0 ≤ C) :
    modulusLipSeminormOn ω f K ≤ C ↔
      ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * ω (dist x y) :=
  ⟨fun h _ hx _ hy ↦ (dist_le_modulusLipSeminormOn_mul hf hx hy).trans
      (mul_le_mul_of_nonneg_right h (hω _ dist_nonneg)),
    modulusLipSeminormOn_le_of_forall hC⟩

/-- Global seminorm upper-bound equivalence. -/
theorem modulusLipSeminorm_le_iff {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (hω : ∀ t ≥ 0, 0 ≤ ω t) {C : ℝ} (hC : 0 ≤ C) :
    modulusLipSeminorm ω f ≤ C ↔ ∀ x y : X, dist (f x) (f y) ≤ C * ω (dist x y) :=
  ⟨fun h x y ↦ (modulusLipSeminormOn_le_iff hf hω hC).mp h x (mem_univ x) y (mem_univ y),
    modulusLipSeminorm_le_of_forall hC⟩

/-- Supremum formula for `modulusLipSeminormOn ω f K` when `ω 0 = 0`, `ω > 0` on `(0, ∞)`, and `K`
contains two points at positive distance. -/
theorem modulusLipSeminormOn_eq_sSup_div {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hω₀ : ω 0 = 0) (hω_pos : ∀ t > 0, 0 < ω t)
    (hne : ∃ x ∈ K, ∃ y ∈ K, dist x y ≠ 0) :
    modulusLipSeminormOn ω f K =
      sSup ((fun p : X × X ↦ dist (f p.1) (f p.2) / ω (dist p.1 p.2)) ''
        {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ dist p.1 p.2 ≠ 0}) := by
  set S : Set (X × X) := {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ dist p.1 p.2 ≠ 0}
  set Q : Set ℝ := (fun p : X × X ↦ dist (f p.1) (f p.2) / ω (dist p.1 p.2)) '' S
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨(x₀, y₀), hx₀, hy₀, hxy₀⟩
  have hQ_ne : Q.Nonempty := hS_ne.image _
  have hQ_bdd : BddAbove Q := by
    refine ⟨modulusLipSeminormOn ω f K, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    have hpos : 0 < ω (dist x y) := hω_pos _ (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))
    exact (div_le_iff₀ hpos).mpr (dist_le_modulusLipSeminormOn_mul hf hx hy)
  refine le_antisymm ?_ (csSup_le hQ_ne fun _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h_eq⟩ ↦ ?_)
  · have hsup_nn : 0 ≤ sSup Q := by
      have hmem : dist (f x₀) (f y₀) / ω (dist x₀ y₀) ∈ Q :=
        ⟨(x₀, y₀), ⟨hx₀, hy₀, hxy₀⟩, rfl⟩
      have hpos : 0 < ω (dist x₀ y₀) := hω_pos _ (lt_of_le_of_ne dist_nonneg (Ne.symm hxy₀))
      exact (div_nonneg dist_nonneg hpos.le).trans (le_csSup hQ_bdd hmem)
    refine modulusLipSeminormOn_le_of_forall hsup_nn fun x hx y hy ↦ ?_
    by_cases hxy : dist x y = 0
    · have hfx := dist_le_modulusLipSeminormOn_mul hf hx hy
      rw [hxy, hω₀, mul_zero] at hfx ⊢
      exact hfx
    · have hpos : 0 < ω (dist x y) := hω_pos _ (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))
      exact (div_le_iff₀ hpos).mp (le_csSup hQ_bdd ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩)
  · have hpos : 0 < ω (dist x y) := hω_pos _ (lt_of_le_of_ne dist_nonneg (Ne.symm hxy))
    rw [← h_eq, div_le_iff₀ hpos]
    exact dist_le_modulusLipSeminormOn_mul hf hx hy

/-- Global supremum formula for `modulusLipSeminorm ω f`. -/
theorem modulusLipSeminorm_eq_sSup_div {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (hω₀ : ω 0 = 0) (hω_pos : ∀ t > 0, 0 < ω t)
    (hne : ∃ x y : X, dist x y ≠ 0) :
    modulusLipSeminorm ω f =
      sSup ((fun p : X × X ↦ dist (f p.1) (f p.2) / ω (dist p.1 p.2)) ''
        {p : X × X | dist p.1 p.2 ≠ 0}) := by
  have hne' : ∃ x ∈ (univ : Set X), ∃ y ∈ (univ : Set X), dist x y ≠ 0 := by
    obtain ⟨x, y, h⟩ := hne; exact ⟨x, mem_univ x, y, mem_univ y, h⟩
  simpa only [modulusLipSeminorm_def, mem_univ, true_and] using
    modulusLipSeminormOn_eq_sSup_div hf hω₀ hω_pos hne'

/-- An `ω`-Lipschitz map on `K` for a modulus of continuity `ω` is uniformly continuous on `K`. -/
theorem IsModulusLipschitzOn.uniformContinuousOn {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hω : Real.IsContinuityModulus ω) :
    UniformContinuousOn f K := by
  obtain ⟨C, hC, hC_le⟩ := hf
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hlim := (Metric.tendsto_nhdsWithin_nhds.mp hω.tendsto_nhdsWithin_zero)
    (ε / (C + 1)) (div_pos hε (by linarith))
  obtain ⟨δ, hδ, hδ_lt⟩ := hlim
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hω_lt : ω (dist x y) < ε / (C + 1) := by
    have hmem : dist x y ∈ Ici (0 : ℝ) := dist_nonneg
    have hdist : dist (dist x y) 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy
    have hres := hδ_lt hmem hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hω.nonneg dist_nonneg)] at hres
  calc
    dist (f x) (f y) ≤ C * ω (dist x y) := hC_le x hx y hy
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hω_lt.le hC
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- An `ω`-Lipschitz map on `K` for a modulus of continuity `ω` is continuous on `K`. -/
theorem IsModulusLipschitzOn.continuousOn {ω : ℝ → ℝ} {f : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hω : Real.IsContinuityModulus ω) :
    ContinuousOn f K :=
  (hf.uniformContinuousOn hω).continuousOn

/-- A globally `ω`-Lipschitz map for a modulus of continuity `ω` is uniformly continuous. -/
theorem IsModulusLipschitz.uniformContinuous {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (hω : Real.IsContinuityModulus ω) :
    UniformContinuous f :=
  uniformContinuousOn_univ.mp (hf.uniformContinuousOn hω)

/-- A globally `ω`-Lipschitz map for a modulus of continuity `ω` is continuous. -/
theorem IsModulusLipschitz.continuous {ω : ℝ → ℝ} {f : X → Y}
    (hf : IsModulusLipschitz ω f) (hω : Real.IsContinuityModulus ω) :
    Continuous f :=
  (hf.uniformContinuous hω).continuous

theorem isModulusLipschitzOn_empty (ω : ℝ → ℝ) (f : X → Y) :
    IsModulusLipschitzOn ω f ∅ :=
  ⟨0, le_rfl, fun _ h ↦ False.elim h⟩

@[simp]
theorem modulusLipSeminormOn_empty (ω : ℝ → ℝ) (f : X → Y) :
    modulusLipSeminormOn ω f ∅ = 0 :=
  le_antisymm (modulusLipSeminormOn_le_of_forall le_rfl fun _ h ↦ False.elim h)
    (modulusLipSeminormOn_nonneg ω f ∅)

theorem isModulusLipschitzOn_const (ω : ℝ → ℝ) (c : Y) (K : Set X) :
    IsModulusLipschitzOn ω (fun _ : X ↦ c) K :=
  ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

@[simp]
theorem modulusLipSeminormOn_const (ω : ℝ → ℝ) (c : Y) (K : Set X) :
    modulusLipSeminormOn ω (fun _ : X ↦ c) K = 0 :=
  le_antisymm (modulusLipSeminormOn_le_of_forall le_rfl fun _ _ _ _ ↦ by simp)
    (modulusLipSeminormOn_nonneg ω _ K)

theorem isModulusLipschitz_const (ω : ℝ → ℝ) (c : Y) :
    IsModulusLipschitz ω (fun _ : X ↦ c) :=
  isModulusLipschitzOn_const ω c univ

@[simp]
theorem modulusLipSeminorm_const (ω : ℝ → ℝ) (c : Y) :
    modulusLipSeminorm ω (fun _ : X ↦ c) = 0 :=
  modulusLipSeminormOn_const ω c univ

/-- Domain monotonicity of `Metric.IsModulusLipschitzOn`. -/
theorem IsModulusLipschitzOn.mono {ω : ℝ → ℝ} {f : X → Y} {K₁ K₂ : Set X}
    (hf : IsModulusLipschitzOn ω f K₂) (hK : K₁ ⊆ K₂) : IsModulusLipschitzOn ω f K₁ :=
  let ⟨C, hC₀, hC⟩ := hf
  ⟨C, hC₀, fun x hx y hy ↦ hC x (hK hx) y (hK hy)⟩

/-- Domain monotonicity of `Metric.modulusLipSeminormOn` when `f` is `ω`-Lipschitz on the larger
set `K₂`. -/
theorem modulusLipSeminormOn_mono {ω : ℝ → ℝ} {f : X → Y} {K₁ K₂ : Set X}
    (hf : IsModulusLipschitzOn ω f K₂) (hK : K₁ ⊆ K₂) :
    modulusLipSeminormOn ω f K₁ ≤ modulusLipSeminormOn ω f K₂ :=
  modulusLipSeminormOn_le_of_forall (modulusLipSeminormOn_nonneg ω f K₂) fun _ hx _ hy ↦
    dist_le_modulusLipSeminormOn_mul hf (hK hx) (hK hy)

/-- Congruence of `Metric.IsModulusLipschitzOn` along `Set.EqOn`. -/
theorem IsModulusLipschitzOn.congr {ω : ℝ → ℝ} {f g : X → Y} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hfg : EqOn f g K) : IsModulusLipschitzOn ω g K :=
  let ⟨C, hC₀, hC⟩ := hf
  ⟨C, hC₀, fun x hx y hy ↦ by simpa only [hfg hx, hfg hy] using hC x hx y hy⟩

/-- Congruence of `Metric.modulusLipSeminormOn` along `Set.EqOn`. -/
theorem modulusLipSeminormOn_congr {ω : ℝ → ℝ} {f g : X → Y} {K : Set X}
    (hfg : EqOn f g K) : modulusLipSeminormOn ω f K = modulusLipSeminormOn ω g K := by
  simp only [modulusLipSeminormOn_def]
  congr 1; ext C
  exact and_congr_right fun _ ↦
    ⟨fun h x hx y hy ↦ by simpa only [← hfg hx, ← hfg hy] using h x hx y hy,
     fun h x hx y hy ↦ by simpa only [hfg hx, hfg hy] using h x hx y hy⟩

/-- The identity map is `ω`-Lipschitz for `ω t = max 0 t`. -/
theorem isModulusLipschitzOn_id (K : Set X) :
    IsModulusLipschitzOn (fun t ↦ max 0 t) (id : X → X) K :=
  ⟨1, zero_le_one, fun x _ y _ ↦ by simp⟩

theorem isModulusLipschitz_id :
    IsModulusLipschitz (fun t ↦ max 0 t) (id : X → X) :=
  isModulusLipschitzOn_id univ

/-- A `LipschitzOnWith L f K` map is `(fun t ↦ max 0 t)`-Lipschitz with seminorm at most `L`. -/
theorem isModulusLipschitzOn_of_lipschitzOnWith {L : ℝ≥0} {f : X → Y} {K : Set X}
    (hf : LipschitzOnWith L f K) :
    IsModulusLipschitzOn (fun t ↦ max 0 t) f K ∧
      modulusLipSeminormOn (fun t ↦ max 0 t) f K ≤ L := by
  have hle : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ (L : ℝ) * max 0 (dist x y) := fun x hx y hy ↦ by
    rw [max_eq_right dist_nonneg]
    exact hf.dist_le_mul x hx y hy
  exact ⟨⟨L, L.coe_nonneg, hle⟩, modulusLipSeminormOn_le_of_forall L.coe_nonneg hle⟩

/-- A `HolderOnWith C α f K` map is `(fun t ↦ max 0 t ^ α)`-Lipschitz with seminorm at most `C`. -/
theorem isModulusLipschitzOn_of_holderOnWith {C α : ℝ≥0} {f : X → Y} {K : Set X}
    (hf : HolderOnWith C α f K) :
    IsModulusLipschitzOn (fun t ↦ max 0 t ^ (α : ℝ)) f K ∧
      modulusLipSeminormOn (fun t ↦ max 0 t ^ (α : ℝ)) f K ≤ C := by
  have hle : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ (C : ℝ) * max 0 (dist x y) ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      rw [max_eq_right dist_nonneg]
      exact hf.dist_le hx hy
  exact ⟨⟨C, C.coe_nonneg, hle⟩, modulusLipSeminormOn_le_of_forall C.coe_nonneg hle⟩

end PseudoMetric

section SeminormedAddCommGroup

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

theorem isModulusLipschitzOn_zero (ω : ℝ → ℝ) (K : Set X) :
    IsModulusLipschitzOn ω (0 : X → E) K :=
  isModulusLipschitzOn_const ω (0 : E) K

@[simp]
theorem modulusLipSeminormOn_zero (ω : ℝ → ℝ) (K : Set X) :
    modulusLipSeminormOn ω (0 : X → E) K = 0 :=
  modulusLipSeminormOn_const ω (0 : E) K

theorem isModulusLipschitz_zero (ω : ℝ → ℝ) :
    IsModulusLipschitz ω (0 : X → E) :=
  isModulusLipschitz_const ω (0 : E)

@[simp]
theorem modulusLipSeminorm_zero (ω : ℝ → ℝ) :
    modulusLipSeminorm ω (0 : X → E) = 0 :=
  modulusLipSeminorm_const ω (0 : E)

theorem IsModulusLipschitzOn.neg {ω : ℝ → ℝ} {f : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) : IsModulusLipschitzOn ω (-f) K :=
  let ⟨C, hC₀, hC⟩ := hf
  ⟨C, hC₀, fun x hx y hy ↦ by simpa only [Pi.neg_apply, dist_neg_neg] using hC x hx y hy⟩

@[simp]
theorem modulusLipSeminormOn_neg (ω : ℝ → ℝ) (f : X → E) (K : Set X) :
    modulusLipSeminormOn ω (-f) K = modulusLipSeminormOn ω f K := by
  simp only [modulusLipSeminormOn_def, Pi.neg_apply, dist_neg_neg]

theorem IsModulusLipschitz.neg {ω : ℝ → ℝ} {f : X → E}
    (hf : IsModulusLipschitz ω f) : IsModulusLipschitz ω (-f) :=
  IsModulusLipschitzOn.neg hf

@[simp]
theorem modulusLipSeminorm_neg (ω : ℝ → ℝ) (f : X → E) :
    modulusLipSeminorm ω (-f) = modulusLipSeminorm ω f :=
  modulusLipSeminormOn_neg ω f univ

theorem IsModulusLipschitzOn.add {ω : ℝ → ℝ} {f g : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hg : IsModulusLipschitzOn ω g K) :
    IsModulusLipschitzOn ω (f + g) K :=
  ⟨modulusLipSeminormOn ω f K + modulusLipSeminormOn ω g K,
    add_nonneg (modulusLipSeminormOn_nonneg ω f K) (modulusLipSeminormOn_nonneg ω g K),
    fun x hx y hy ↦ (dist_add_add_le (f x) (g x) (f y) (g y)).trans
      ((add_le_add (dist_le_modulusLipSeminormOn_mul hf hx hy)
        (dist_le_modulusLipSeminormOn_mul hg hx hy)).trans_eq (add_mul _ _ _).symm)⟩

theorem modulusLipSeminormOn_add_le {ω : ℝ → ℝ} {f g : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hg : IsModulusLipschitzOn ω g K) :
    modulusLipSeminormOn ω (f + g) K ≤
      modulusLipSeminormOn ω f K + modulusLipSeminormOn ω g K :=
  modulusLipSeminormOn_le_of_forall
    (add_nonneg (modulusLipSeminormOn_nonneg ω f K) (modulusLipSeminormOn_nonneg ω g K))
    fun x hx y hy ↦ (dist_add_add_le (f x) (g x) (f y) (g y)).trans
      ((add_le_add (dist_le_modulusLipSeminormOn_mul hf hx hy)
        (dist_le_modulusLipSeminormOn_mul hg hx hy)).trans_eq (add_mul _ _ _).symm)

theorem IsModulusLipschitz.add {ω : ℝ → ℝ} {f g : X → E}
    (hf : IsModulusLipschitz ω f) (hg : IsModulusLipschitz ω g) :
    IsModulusLipschitz ω (f + g) :=
  IsModulusLipschitzOn.add hf hg

theorem modulusLipSeminorm_add_le {ω : ℝ → ℝ} {f g : X → E}
    (hf : IsModulusLipschitz ω f) (hg : IsModulusLipschitz ω g) :
    modulusLipSeminorm ω (f + g) ≤ modulusLipSeminorm ω f + modulusLipSeminorm ω g :=
  modulusLipSeminormOn_add_le hf hg

theorem IsModulusLipschitzOn.sub {ω : ℝ → ℝ} {f g : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hg : IsModulusLipschitzOn ω g K) :
    IsModulusLipschitzOn ω (f - g) K := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem modulusLipSeminormOn_sub_le {ω : ℝ → ℝ} {f g : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) (hg : IsModulusLipschitzOn ω g K) :
    modulusLipSeminormOn ω (f - g) K ≤
      modulusLipSeminormOn ω f K + modulusLipSeminormOn ω g K := by
  simpa only [sub_eq_add_neg, modulusLipSeminormOn_neg] using
    modulusLipSeminormOn_add_le hf hg.neg

theorem IsModulusLipschitz.sub {ω : ℝ → ℝ} {f g : X → E}
    (hf : IsModulusLipschitz ω f) (hg : IsModulusLipschitz ω g) :
    IsModulusLipschitz ω (f - g) :=
  IsModulusLipschitzOn.sub hf hg

theorem modulusLipSeminorm_sub_le {ω : ℝ → ℝ} {f g : X → E}
    (hf : IsModulusLipschitz ω f) (hg : IsModulusLipschitz ω g) :
    modulusLipSeminorm ω (f - g) ≤ modulusLipSeminorm ω f + modulusLipSeminorm ω g :=
  modulusLipSeminormOn_sub_le hf hg

variable [NormedSpace ℝ E]

theorem IsModulusLipschitzOn.smul {ω : ℝ → ℝ} (c : ℝ) {f : X → E} {K : Set X}
    (hf : IsModulusLipschitzOn ω f K) : IsModulusLipschitzOn ω (c • f) K := by
  obtain ⟨C, hC₀, hC⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC₀, fun x hx y hy ↦ ?_⟩
  simp only [Pi.smul_apply, dist_smul₀, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx y hy) (abs_nonneg c)

@[simp]
theorem modulusLipSeminormOn_smul (ω : ℝ → ℝ) (c : ℝ) (f : X → E) (K : Set X) :
    modulusLipSeminormOn ω (c • f) K = |c| * modulusLipSeminormOn ω f K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  by_cases hf : IsModulusLipschitzOn ω f K
  · refine le_antisymm ?_ ?_
    · refine modulusLipSeminormOn_le_of_forall
        (mul_nonneg hc_pos.le (modulusLipSeminormOn_nonneg ω f K)) fun x hx y hy ↦ ?_
      simp only [Pi.smul_apply, dist_smul₀, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (dist_le_modulusLipSeminormOn_mul hf hx hy) hc_pos.le
    · have hinv : modulusLipSeminormOn ω f K ≤
          |c|⁻¹ * modulusLipSeminormOn ω (c • f) K := by
        refine modulusLipSeminormOn_le_of_forall
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) (modulusLipSeminormOn_nonneg ω (c • f) K))
          fun x hx y hy ↦ ?_
        have hsm := dist_le_modulusLipSeminormOn_mul (hf.smul c) hx hy
        simp only [Pi.smul_apply, dist_smul₀, Real.norm_eq_abs] at hsm
        rw [← mul_le_mul_iff_right₀ hc_pos]
        calc
          |c| * dist (f x) (f y) ≤ modulusLipSeminormOn ω (c • f) K * ω (dist x y) := hsm
          _ = |c| * (|c|⁻¹ * modulusLipSeminormOn ω (c • f) K * ω (dist x y)) := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      calc
        |c| * modulusLipSeminormOn ω f K ≤
            |c| * (|c|⁻¹ * modulusLipSeminormOn ω (c • f) K) :=
          mul_le_mul_of_nonneg_left hinv hc_pos.le
        _ = modulusLipSeminormOn ω (c • f) K := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  · have hcf : ¬ IsModulusLipschitzOn ω (c • f) K := fun h ↦ by
      have h0 : c⁻¹ • (c • f) = f := by ext x; simp [smul_smul, inv_mul_cancel₀ hc]
      exact hf (h0 ▸ h.smul c⁻¹)
    rw [modulusLipSeminormOn_eq_zero_of_not hf, modulusLipSeminormOn_eq_zero_of_not hcf, mul_zero]

theorem IsModulusLipschitz.smul {ω : ℝ → ℝ} (c : ℝ) {f : X → E}
    (hf : IsModulusLipschitz ω f) : IsModulusLipschitz ω (c • f) :=
  IsModulusLipschitzOn.smul c hf

@[simp]
theorem modulusLipSeminorm_smul (ω : ℝ → ℝ) (c : ℝ) (f : X → E) :
    modulusLipSeminorm ω (c • f) = |c| * modulusLipSeminorm ω f :=
  modulusLipSeminormOn_smul ω c f univ

end SeminormedAddCommGroup

/-! ### 3. $C^1$-Approximation Sufficiency for $\omega$-Lipschitz Regularity -/

section ApproxSufficiency

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma dist_le_of_approx_at {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {K : Set E} {f : E → F} {C₁ C₂ : ℝ}
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) {δ₀ : ℝ}
    (happrox : ∀ δ, 0 < δ → δ < δ₀ → ∃ g : E → F, DifferentiableOn ℝ g (thickening δ K) ∧
      (∀ u ∈ K, dist (f u) (g u) ≤ C₁ * ω δ) ∧
      (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ)))
    (hxy_lt : dist x y < δ₀) :
    dist (f x) (f y) ≤ (2 * C₁ + C₂) * ω (dist x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [hω.map_zero]
  set r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hbound : ∀ ε, 0 < ε → (1 + ε) * r < δ₀ →
      dist (f x) (f y) ≤ (2 * C₁ + C₂ / (1 + ε)) * ω ((1 + ε) * r) := by
    intro ε hε hδ_lt
    set δ : ℝ := (1 + ε) * r
    have hδ : 0 < δ := mul_pos (by linarith) hr
    obtain ⟨g, hg_diff, hfg, hgrad⟩ := happrox δ hδ hδ_lt
    have hball_sub : ball x δ ⊆ thickening δ K := fun z hz ↦
      mem_thickening_iff.mpr ⟨x, hx, mem_ball.mp hz⟩
    have hx_ball : x ∈ ball x δ := mem_ball_self hδ
    have hy_ball : y ∈ ball x δ := by
      rw [mem_ball, dist_comm]
      exact lt_mul_of_one_lt_left hr (by linarith)
    have hderiv_ball : ∀ z ∈ ball x δ, ‖fderivWithin ℝ g (ball x δ) z‖ ≤ C₂ * (ω δ / δ) := by
      intro z hz
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      exact hgrad z (hball_sub hz)
    have hmv : dist (g x) (g y) ≤ (C₂ * (ω δ / δ)) * r := by
      have hmv₀ := (convex_ball x δ).norm_image_sub_le_of_norm_fderivWithin_le
        (hg_diff.mono hball_sub) hderiv_ball hx_ball hy_ball
      rwa [← dist_eq_norm, ← dist_eq_norm, dist_comm (g y) (g x), dist_comm y x] at hmv₀
    have hmv' : dist (g x) (g y) ≤ (C₂ / (1 + ε)) * ω δ := by
      refine hmv.trans_eq ?_
      have h1ε : (1 + ε) ≠ 0 := by linarith
      simp only [δ]; field_simp [hr.ne', h1ε]
    calc
      dist (f x) (f y) ≤ dist (f x) (g x) + dist (g x) (g y) + dist (g y) (f y) :=
        dist_triangle4 (f x) (g x) (g y) (f y)
      _ ≤ C₁ * ω δ + (C₂ / (1 + ε)) * ω δ + C₁ * ω δ := by
        rw [dist_comm (g y) (f y)]
        exact add_le_add (add_le_add (hfg x hx) hmv') (hfg y hy)
      _ = (2 * C₁ + C₂ / (1 + ε)) * ω δ := by ring
  have hlim_arg : Tendsto (fun ε : ℝ ↦ (1 + ε) * r) (𝓝[>] 0) (𝓝[Ici 0] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ)).add
        (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0))).mul_const r
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_nonneg (by linarith) hr.le
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (2 * C₁ + C₂ / (1 + ε)) * ω ((1 + ε) * r))
      (𝓝[>] 0) (𝓝 ((2 * C₁ + C₂) * ω r)) := by
    have hcoeff : Tendsto (fun ε : ℝ ↦ 2 * C₁ + C₂ / (1 + ε)) (𝓝[>] 0) (𝓝 (2 * C₁ + C₂)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div
          (tendsto_const_nhds.add (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)))
          (by norm_num : (1 : ℝ) + 0 ≠ 0))
    exact hcoeff.mul ((hω.continuousOn r hr.le).tendsto.comp hlim_arg)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
  have hε₀ : 0 < (δ₀ / r - 1) := by
    rw [sub_pos, one_lt_div hr]; exact hxy_lt
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε0, hε1⟩
  refine hbound ε hε0 ?_
  rw [← lt_div_iff₀ hr]; linarith

/-- **Approximation sufficiency for `ω`-Lipschitz regularity (all scales)**: if for every `δ > 0`
there is a differentiable approximation `g` on `thickening δ K` satisfying
`dist (f x) (g x) ≤ C₁ * ω δ` on `K` and `‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ)` on `thickening δ K`,
then `f` is `ω`-Lipschitz on `K` with `modulusLipSeminormOn ω f K ≤ 2 * C₁ + C₂`. -/
theorem isModulusLipschitzOn_of_approx {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {K : Set E} {f : E → F} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (happrox : ∀ δ > 0, ∃ g : E → F, DifferentiableOn ℝ g (thickening δ K) ∧
      (∀ x ∈ K, dist (f x) (g x) ≤ C₁ * ω δ) ∧
      (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ))) :
    IsModulusLipschitzOn ω f K ∧ modulusLipSeminormOn ω f K ≤ 2 * C₁ + C₂ := by
  have hle : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ (2 * C₁ + C₂) * ω (dist x y) := by
    intro x hx y hy
    exact dist_le_of_approx_at hω hx hy (δ₀ := dist x y + 1)
      (fun δ hδ _ ↦ happrox δ hδ) (by linarith)
  exact ⟨⟨2 * C₁ + C₂, by positivity, hle⟩,
    modulusLipSeminormOn_le_of_forall (by positivity) hle⟩

/-- **Approximation sufficiency for `ω`-Lipschitz regularity (small scales on bounded-image sets)**:
if `0 < δ₀`, `0 < ω δ₀`, `Bornology.IsBounded (f '' K)`, and `f` admits `C¹` approximations on
`thickening δ K` for all `0 < δ < δ₀`, then `f` is `ω`-Lipschitz on `K`. -/
theorem isModulusLipschitzOn_of_approx_small {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {K : Set E} {f : E → F} {C₁ C₂ δ₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hδ₀ : 0 < δ₀) (hω_pos : 0 < ω δ₀) (hf_bdd : Bornology.IsBounded (f '' K))
    (happrox : ∀ δ, 0 < δ → δ < δ₀ → ∃ g : E → F, DifferentiableOn ℝ g (thickening δ K) ∧
      (∀ x ∈ K, dist (f x) (g x) ≤ C₁ * ω δ) ∧
      (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ))) :
    IsModulusLipschitzOn ω f K ∧
      modulusLipSeminormOn ω f K ≤ max (2 * C₁ + C₂) (diam (f '' K) / ω δ₀) := by
  set M : ℝ := max (2 * C₁ + C₂) (diam (f '' K) / ω δ₀)
  have hM : 0 ≤ M := le_max_of_le_left (by positivity)
  have hle : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ M * ω (dist x y) := fun x hx y hy ↦ by
    rcases lt_or_ge (dist x y) δ₀ with hlt | hge
    · exact (dist_le_of_approx_at hω hx hy happrox hlt).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.nonneg dist_nonneg))
    · have hdiam : dist (f x) (f y) ≤ diam (f '' K) :=
        dist_le_diam_of_mem hf_bdd (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      have hω_le : ω δ₀ ≤ ω (dist x y) := hω.monotoneOn hδ₀.le dist_nonneg hge
      calc
        dist (f x) (f y) ≤ diam (f '' K) := hdiam
        _ = (diam (f '' K) / ω δ₀) * ω δ₀ := (div_mul_cancel₀ _ hω_pos.ne').symm
        _ ≤ M * ω δ₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hω_pos.le
        _ ≤ M * ω (dist x y) := mul_le_mul_of_nonneg_left hω_le hM
  exact ⟨⟨M, hM, hle⟩, modulusLipSeminormOn_le_of_forall hM hle⟩

/-- Compact-domain continuous specialization of `Metric.isModulusLipschitzOn_of_approx_small`. -/
theorem isModulusLipschitzOn_of_approx_small_of_isCompact {ω : ℝ → ℝ}
    (hω : Real.IsContinuityModulus ω) {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ContinuousOn f K) {C₁ C₂ δ₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hδ₀ : 0 < δ₀) (hω_pos : 0 < ω δ₀)
    (happrox : ∀ δ, 0 < δ → δ < δ₀ → ∃ g : E → F, DifferentiableOn ℝ g (thickening δ K) ∧
      (∀ x ∈ K, dist (f x) (g x) ≤ C₁ * ω δ) ∧
      (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ))) :
    IsModulusLipschitzOn ω f K ∧
      modulusLipSeminormOn ω f K ≤ max (2 * C₁ + C₂) (diam (f '' K) / ω δ₀) :=
  isModulusLipschitzOn_of_approx_small hω hC₁ hC₂ hδ₀ hω_pos
    (hK.image_of_continuousOn hf).isBounded happrox

/-- Totally bounded specialization of `Metric.isModulusLipschitzOn_of_approx_small` (image
boundedness is inferred automatically from the small-scale approximations). -/
theorem isModulusLipschitzOn_of_approx_small_of_totallyBounded {ω : ℝ → ℝ}
    (hω : Real.IsContinuityModulus ω) {K : Set E} (hK : TotallyBounded K) {f : E → F}
    {C₁ C₂ δ₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₀ : 0 < δ₀) (hω_pos : 0 < ω δ₀)
    (happrox : ∀ δ, 0 < δ → δ < δ₀ → ∃ g : E → F, DifferentiableOn ℝ g (thickening δ K) ∧
      (∀ x ∈ K, dist (f x) (g x) ≤ C₁ * ω δ) ∧
      (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ C₂ * (ω δ / δ))) :
    IsModulusLipschitzOn ω f K ∧
      modulusLipSeminormOn ω f K ≤ max (2 * C₁ + C₂) (diam (f '' K) / ω δ₀) := by
  classical
  have hf_bdd : Bornology.IsBounded (f '' K) := by
    obtain ⟨t, ht_sub, ht_fin, hcover⟩ :=
      Metric.finite_approx_of_totallyBounded hK (δ₀ / 2) (half_pos hδ₀)
    rw [isBounded_iff_forall_norm_le]
    let rad : ℝ := (2 * C₁ + C₂) * ω δ₀
    let pts : Finset E := ht_fin.toFinset
    have hrad : 0 ≤ rad := mul_nonneg (by positivity) hω_pos.le
    rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
    · simp
    · have ht_ne : pts.Nonempty := by
        obtain ⟨c, hct, -⟩ := mem_iUnion₂.mp (hcover hk₀)
        exact ⟨c, ht_fin.mem_toFinset.mpr hct⟩
      let M₀ : ℝ := (pts.sup' ht_ne fun c ↦ ‖f c‖) + rad
      refine ⟨M₀, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (hcover hx)
      have hcK : c ∈ K := ht_sub hct
      have hxc_lt : dist x c < δ₀ := (mem_ball.mp hxc).trans (half_lt_self hδ₀)
      have hdist : dist (f x) (f c) ≤ rad := by
        refine (dist_le_of_approx_at hω hx hcK happrox hxc_lt).trans ?_
        exact mul_le_mul_of_nonneg_left
          (hω.monotoneOn dist_nonneg hδ₀.le hxc_lt.le) (by positivity)
      have hfc : ‖f c‖ ≤ pts.sup' ht_ne fun c ↦ ‖f c‖ :=
        Finset.le_sup' (fun c ↦ ‖f c‖) (ht_fin.mem_toFinset.mpr hct)
      calc
        ‖f x‖ ≤ ‖f c‖ + ‖f x - f c‖ := norm_le_norm_add_norm_sub' (f x) (f c)
        _ = ‖f c‖ + dist (f x) (f c) := by rw [dist_eq_norm]
        _ ≤ M₀ := add_le_add hfc hdist
  exact isModulusLipschitzOn_of_approx_small hω hC₁ hC₂ hδ₀ hω_pos hf_bdd happrox

/-- Negative witness: the unit step function on `[-1, 1]` is not `ω`-Lipschitz for any modulus
of continuity `ω`. -/
theorem not_isModulusLipschitzOn_step {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω) :
    ¬ IsModulusLipschitzOn ω (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) (Icc (-1) 1) := by
  rintro ⟨C, hC₀, hC⟩
  have hlim : Tendsto (fun n : ℕ ↦ C * ω (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      · exact Eventually.of_forall fun n : ℕ ↦
          div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg n) zero_le_one)
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul (hω.tendsto_nhdsWithin_zero.comp harg)
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ C * ω (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left hn0
    have hn : (1 / ((n : ℝ) + 1)) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hn_pos.le],
        div_le_one_of_le₀ h1_le hn_pos.le⟩
    have hstep := hC 0 h0 (1 / ((n : ℝ) + 1)) hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hf0 : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 1) = 0 := by simp
    have hfn : (if 1 / ((n : ℝ) + 1) ≤ 0 then (0 : ℝ) else 1) = 1 := by
      split_ifs with hle
      · linarith
      · rfl
    dsimp only at hstep
    rw [hf0, hfn, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg, abs_one,
      abs_of_pos hpos] at hstep
    exact hstep
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge
  linarith

private lemma stepHalf_eventuallyEq_const {δ : ℝ} (hδ1 : δ < 1 / 2) {z : ℝ}
    (hz : z ∈ thickening δ ({0, 1} : Set ℝ)) :
    (fun x : ℝ ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1) =ᶠ[𝓝 z]
      (fun _ ↦ if z ≤ 1 / 2 then (0 : ℝ) else 1) := by
  have hne : z ≠ 1 / 2 := by
    rcases mem_thickening_iff.mp hz with ⟨c, hc, hzc⟩
    rcases hc with rfl | rfl <;>
    · intro heq; rw [heq, Real.dist_eq] at hzc; norm_num at hzc; linarith
  rcases lt_or_gt_of_ne hne with hzlt | hzgt
  · filter_upwards [Iio_mem_nhds hzlt] with x hx
    split_ifs <;> first | rfl | linarith [mem_Iio.mp hx]
  · filter_upwards [Ioi_mem_nhds hzgt] with x hx
    split_ifs <;> first | rfl | linarith [mem_Ioi.mp hx]

/-- Sharpness witness: the condition `0 < ω δ₀` cannot be omitted in
`Metric.isModulusLipschitzOn_of_approx_small` (`ω = 0`, `K = {0, 1}`, `δ₀ = 1/2`). -/
theorem exists_not_isModulusLipschitzOn_of_approx_small_zero_modulus :
    ∃ (K : Set ℝ) (f : ℝ → ℝ) (δ₀ : ℝ),
      IsCompact K ∧ 0 < δ₀ ∧
      (∀ δ, 0 < δ → δ < δ₀ → ∃ g : ℝ → ℝ, DifferentiableOn ℝ g (thickening δ K) ∧
        (∀ x ∈ K, dist (f x) (g x) ≤ (0 : ℝ) * (0 : ℝ → ℝ) δ) ∧
        (∀ z ∈ thickening δ K, ‖fderiv ℝ g z‖ ≤ (0 : ℝ) * ((0 : ℝ → ℝ) δ / δ))) ∧
      ¬ IsModulusLipschitzOn (0 : ℝ → ℝ) f K := by
  refine ⟨({0, 1} : Set ℝ), (fun x ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1), 1 / 2,
    (Set.toFinite ({0, 1} : Set ℝ)).isCompact, by norm_num, ?_, ?_⟩
  · intro δ _ hδ1
    refine ⟨(fun x ↦ if x ≤ 1 / 2 then (0 : ℝ) else 1), ?_, ?_, ?_⟩
    · intro z hz
      exact ((differentiableAt_const _).congr_of_eventuallyEq
        (stepHalf_eventuallyEq_const hδ1 hz)).differentiableWithinAt
    · intro x _
      simp
    · intro z hz
      rw [(stepHalf_eventuallyEq_const hδ1 hz).fderiv_eq, fderiv_const_apply, norm_zero]
      simp
  · rintro ⟨C, -, hC⟩
    have h01 := hC 0 (by simp) 1 (by simp)
    norm_num at h01

end ApproxSufficiency

/-! ### 4. Anchored McShane--Whitney Extension and Smooth Mollification -/

section McShaneEnvelope

variable {X : Type*} [PseudoMetricSpace X]

/-- McShane--Whitney infimum envelope of `u : X → ℝ` relative to `ω` and `L ≥ 0` from `K`. -/
noncomputable def modulusInfEnvelope (ω : ℝ → ℝ) (L : ℝ) (K : Set X) (u : X → ℝ) (x : X) : ℝ :=
  sInf ((fun y ↦ u y + L * ω (dist x y)) '' K)

/-- Definitional formula for `Metric.modulusInfEnvelope`. -/
theorem modulusInfEnvelope_def (ω : ℝ → ℝ) (L : ℝ) (K : Set X) (u : X → ℝ) :
    modulusInfEnvelope ω L K u = fun x ↦ sInf ((fun y ↦ u y + L * ω (dist x y)) '' K) :=
  rfl

/-- Pointwise evaluation formula for `Metric.modulusInfEnvelope`. -/
@[simp, grind =]
theorem modulusInfEnvelope_apply (ω : ℝ → ℝ) (L : ℝ) (K : Set X) (u : X → ℝ) (x : X) :
    modulusInfEnvelope ω L K u x = sInf ((fun y ↦ u y + L * ω (dist x y)) '' K) :=
  rfl

private lemma ω_dist_triangle {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω) (a x y : X) :
    ω (dist a y) ≤ ω (dist x a) + ω (dist x y) := by
  have htri : dist a y ≤ dist x a + dist x y := by rw [dist_comm x a]; exact dist_triangle a x y
  exact (hω.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg) htri).trans
    (hω.subadditive dist_nonneg dist_nonneg)

private lemma bddBelow_modulusInfEnvelope_image {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {L : ℝ} (hL : 0 ≤ L) {K : Set X} (hK : K.Nonempty) {u : X → ℝ}
    (hu : ∀ a ∈ K, ∀ b ∈ K, |u a - u b| ≤ L * ω (dist a b)) (x : X) :
    BddBelow ((fun y ↦ u y + L * ω (dist x y)) '' K) := by
  obtain ⟨x₀, hx₀⟩ := hK
  refine ⟨u x₀ - L * ω (dist x x₀), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : u x₀ - u y ≤ L * ω (dist x₀ y) := (le_abs_self _).trans (hu x₀ hx₀ y hy)
  have h2 : ω (dist x₀ y) ≤ ω (dist x x₀) + ω (dist x y) := ω_dist_triangle hω x₀ x y
  nlinarith

/-- Exact agreement `modulusInfEnvelope ω L K u x = u x` on `K`. -/
theorem modulusInfEnvelope_eq_of_mem {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω) {L : ℝ}
    (hL : 0 ≤ L) {K : Set X} {u : X → ℝ}
    (hu : ∀ a ∈ K, ∀ b ∈ K, |u a - u b| ≤ L * ω (dist a b)) {x : X} (hx : x ∈ K) :
    modulusInfEnvelope ω L K u x = u x := by
  rw [modulusInfEnvelope_apply]
  refine le_antisymm ?_ (le_csInf ⟨_, mem_image_of_mem _ hx⟩ ?_)
  · have hmem : u x ∈ (fun y ↦ u y + L * ω (dist x y)) '' K :=
      ⟨x, hx, by simp [hω.map_zero]⟩
    exact csInf_le (bddBelow_modulusInfEnvelope_image hω hL ⟨x, hx⟩ hu x) hmem
  · rintro _ ⟨y, hy, rfl⟩
    have hxy : u x - u y ≤ L * ω (dist x y) := (le_abs_self _).trans (hu x hx y hy)
    linarith

/-- Global `ω`-Lipschitz bound for `Metric.modulusInfEnvelope`. -/
theorem abs_modulusInfEnvelope_sub_le {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω) {L : ℝ}
    (hL : 0 ≤ L) {K : Set X} (hK : K.Nonempty) {u : X → ℝ}
    (hu : ∀ a ∈ K, ∀ b ∈ K, |u a - u b| ≤ L * ω (dist a b)) (x₁ x₂ : X) :
    |modulusInfEnvelope ω L K u x₁ - modulusInfEnvelope ω L K u x₂| ≤ L * ω (dist x₁ x₂) := by
  have hone : ∀ a b : X,
      modulusInfEnvelope ω L K u a - modulusInfEnvelope ω L K u b ≤ L * ω (dist a b) := by
    intro a b
    rw [sub_le_iff_le_add, modulusInfEnvelope_apply, modulusInfEnvelope_apply]
    refine le_add_of_le_add_right ?_ le_rfl
    have hne : ((fun y ↦ u y + L * ω (dist b y)) '' K).Nonempty := hK.image _
    have hcs : ∀ y ∈ K,
        sInf ((fun z ↦ u z + L * ω (dist a z)) '' K) ≤ u y + L * ω (dist b y) + L * ω (dist a b) :=
      fun y hy ↦ by
        have hle := csInf_le (bddBelow_modulusInfEnvelope_image hω hL hK hu a)
          (mem_image_of_mem _ hy)
        have htri : ω (dist a y) ≤ ω (dist b a) + ω (dist b y) := ω_dist_triangle hω a b y
        rw [dist_comm b a] at htri
        nlinarith
    have hcs' : sInf ((fun z ↦ u z + L * ω (dist a z)) '' K) - L * ω (dist a b) ≤
        sInf ((fun y ↦ u y + L * ω (dist b y)) '' K) :=
      le_csInf hne fun _ ⟨y, hy, hy_eq⟩ ↦ by linarith [hy_eq, hcs y hy]
    linarith
  rw [abs_le]
  exact ⟨by have h := hone x₂ x₁; rw [dist_comm] at h; linarith, hone x₁ x₂⟩

end McShaneEnvelope

section EuclideanExtension

/-- **Anchored compactly supported McShane--Whitney extension**: for compact `K` inside bounded
open `U ⊆ EuclideanSpace ℝ (Fin d)`, there exist `C_ext ≥ 0` and compact `L_cpt ⊆ U` depending
only on `(K, U)` such that every `ω`-Lipschitz function `f` on `K` anchored at `x₀ ∈ K` admits a
continuous extension `g` of `f - f x₀` supported inside `L_cpt` with
`modulusLipSeminorm ω g ≤ C_ext * modulusLipSeminormOn ω f K`. -/
theorem exists_hasCompactSupport_extension_sub {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U) :
    ∃ C_ext : ℝ, ∃ L_cpt : Set (EuclideanSpace ℝ (Fin d)),
      0 ≤ C_ext ∧ IsCompact L_cpt ∧ L_cpt ⊆ U ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsModulusLipschitzOn ω f K →
      ∀ x₀ ∈ K, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ L_cpt ∧
        (∀ x ∈ K, g x = f x - f x₀) ∧
        IsModulusLipschitz ω g ∧
        modulusLipSeminorm ω g ≤ C_ext * modulusLipSeminormOn ω f K := by
  obtain ⟨ψ, M, hψ_diff, hψ_range, hψ_one, hψ_cpt, hψ_ts, hM0, hψM, hgradψM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds hU hKU
  set R : ℝ := max 1 (diam U)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ_lip : ∀ x y : EuclideanSpace ℝ (Fin d), |ψ x - ψ y| ≤ M * dist x y := fun x y ↦ by
    have hfderiv : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖fderivWithin ℝ ψ univ z‖ ≤ M := fun z _ ↦ by
      rw [fderivWithin_univ]
      have hgr := hgradψM z
      rwa [_root_.gradient, LinearIsometryEquiv.norm_map] at hgr
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
      (hψ_diff.differentiable (by simp)).differentiableOn hfderiv (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs, dist_eq_norm, dist_comm] using hmv
  have hψ_diff_one : ∀ x y : EuclideanSpace ℝ (Fin d), |ψ x - ψ y| ≤ 1 := fun x y ↦ by
    have hx := hψ_range (mem_range_self x)
    have hy := hψ_range (mem_range_self y)
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  set C_ext : ℝ := 1 + max 1 (M * R)
  have hC_ext : 0 ≤ C_ext := by positivity
  refine ⟨C_ext, tsupport ψ, hC_ext, hψ_cpt, hψ_ts, fun ω hω f hf x₀ hx₀ ↦ ?_⟩
  set L : ℝ := modulusLipSeminormOn ω f K
  have hL : 0 ≤ L := modulusLipSeminormOn_nonneg ω f K
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - f x₀
  have hu_lip : ∀ a ∈ K, ∀ b ∈ K, |u a - u b| ≤ L * ω (dist a b) := fun a ha b hb ↦ by
    simpa only [u, sub_sub_sub_cancel_right, Real.dist_eq] using
      dist_le_modulusLipSeminormOn_mul hf ha hb
  have hu_bdd : ∀ y ∈ K, |u y| ≤ L * ω R := fun y hy ↦ by
    have hdist : dist y x₀ ≤ R :=
      (dist_le_diam_of_mem hU_bdd (hKU hy) (hKU hx₀)).trans (le_max_right 1 (diam U))
    have hω_le : ω (dist y x₀) ≤ ω R := hω.monotoneOn dist_nonneg hR_pos.le hdist
    calc
      |u y| = |u y - u x₀| := by simp [u]
      _ ≤ L * ω (dist y x₀) := hu_lip y hy x₀ hx₀
      _ ≤ L * ω R := mul_le_mul_of_nonneg_left hω_le hL
  set B : ℝ := L * ω R
  have hB : 0 ≤ B := mul_nonneg hL (hω.nonneg hR_pos.le)
  let E_raw : EuclideanSpace ℝ (Fin d) → ℝ := modulusInfEnvelope ω L K u
  let E_c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-B) (min B (E_raw x))
  have hEc_bdd : ∀ x, |E_c x| ≤ B := fun x ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hEc_lip : ∀ x y, |E_c x - E_c y| ≤ L * ω (dist x y) := fun x y ↦ by
    have hclamp : LipschitzWith 1 (fun t : ℝ ↦ max (-B) (min B t)) :=
      (LipschitzWith.id.const_min B).const_max (-B)
    have h1 : |E_c x - E_c y| ≤ |E_raw x - E_raw y| := by
      simpa [Real.dist_eq] using hclamp.dist_le_mul (E_raw x) (E_raw y)
    exact h1.trans (abs_modulusInfEnvelope_sub_le hω hL ⟨x₀, hx₀⟩ hu_lip x y)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ψ x * E_c x
  have hg_lip_bound : ∀ x y, dist (g x) (g y) ≤ (C_ext * L) * ω (dist x y) := fun x y ↦ by
    have hψ_prod : |ψ x - ψ y| * ω R ≤ max 1 (M * R) * ω (dist x y) := by
      rcases le_or_gt (dist x y) R with hle | hgt
      · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · have h0' : x = y := dist_eq_zero.mp h0.symm
          simp [h0', hω.map_zero]
        · calc
            |ψ x - ψ y| * ω R ≤ (M * dist x y) * ω R :=
              mul_le_mul_of_nonneg_right (hψ_lip x y) (hω.nonneg hR_pos.le)
            _ = M * (dist x y * ω R) := by ring
            _ ≤ M * (R * ω (dist x y)) :=
              mul_le_mul_of_nonneg_left (hω.le_div_mul hpos hle) hM0
            _ = (M * R) * ω (dist x y) := by ring
            _ ≤ max 1 (M * R) * ω (dist x y) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (hω.nonneg dist_nonneg)
      · calc
          |ψ x - ψ y| * ω R ≤ 1 * ω R :=
            mul_le_mul_of_nonneg_right (hψ_diff_one x y) (hω.nonneg hR_pos.le)
          _ ≤ 1 * ω (dist x y) :=
            mul_le_mul_of_nonneg_left (hω.monotoneOn hR_pos.le dist_nonneg hgt.le) zero_le_one
          _ ≤ max 1 (M * R) * ω (dist x y) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.nonneg dist_nonneg)
    have hψx_abs : |ψ x| ≤ 1 := by
      have hx := hψ_range (mem_range_self x)
      rw [abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
    have hsplit : g x - g y = ψ x * (E_c x - E_c y) + (ψ x - ψ y) * E_c y := by
      dsimp only [g]; ring
    rw [Real.dist_eq, hsplit]
    calc
      |ψ x * (E_c x - E_c y) + (ψ x - ψ y) * E_c y|
          ≤ |ψ x| * |E_c x - E_c y| + |ψ x - ψ y| * |E_c y| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * (L * ω (dist x y)) + |ψ x - ψ y| * (L * ω R) :=
        add_le_add (mul_le_mul hψx_abs (hEc_lip x y) (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (hEc_bdd y) (abs_nonneg _))
      _ = L * ω (dist x y) + L * (|ψ x - ψ y| * ω R) := by ring
      _ ≤ L * ω (dist x y) + L * (max 1 (M * R) * ω (dist x y)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ_prod hL)
      _ = (C_ext * L) * ω (dist x y) := by simp only [C_ext]; ring
  have hg_lip : IsModulusLipschitz ω g := ⟨C_ext * L, mul_nonneg hC_ext hL, fun x _ y _ ↦
    hg_lip_bound x y⟩
  refine ⟨g, hg_lip.continuous hω,
    HasCompactSupport.of_support_subset_isCompact hψ_cpt
      ((support_mul_subset_left ψ E_c).trans subset_closure),
    closure_minimal ((support_mul_subset_left ψ E_c).trans subset_closure) (isClosed_tsupport ψ),
    fun x hx ↦ ?_, hg_lip, modulusLipSeminorm_le_of_forall (mul_nonneg hC_ext hL) hg_lip_bound⟩
  have hψ1 : ψ x = 1 := (interior_subset (hψ_one hx) : x ∈ ψ ⁻¹' {1})
  have hEraw : E_raw x = u x := modulusInfEnvelope_eq_of_mem hω hL hu_lip hx
  obtain ⟨h1, h2⟩ := abs_le.mp (hu_bdd x hx)
  have hEc_eq : E_c x = u x := by
    simp only [E_c, hEraw, min_eq_right h2, max_eq_right h1]
  simp only [g, hψ1, one_mul, hEc_eq, u]

end EuclideanExtension

end Metric

namespace ContDiffBump

section ConvolutionModulus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The topological support of a normalized-bump convolution lies inside the closed `ρ.rOut`-
thickening of `tsupport g`. -/
theorem tsupport_normed_convolution_subset_cthickening (ρ : ContDiffBump (0 : E)) (g : E → F) :
    tsupport (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      Metric.cthickening ρ.rOut (tsupport g) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := ρ.tsupport_normed_convolution_subset (μ := μ) (g := g) hx
  refine Metric.mem_cthickening_of_dist_le (a + b) b ρ.rOut (tsupport g) hb ?_
  simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp ha

/-- Compact support is preserved by normalized-bump convolution. -/
theorem hasCompactSupport_normed_convolution (ρ : ContDiffBump (0 : E)) {g : E → F}
    (hg : HasCompactSupport g) :
    HasCompactSupport (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : E) ρ.rOut).add hg.isCompact)
    (subset_tsupport _ |>.trans (ρ.tsupport_normed_convolution_subset (μ := μ) (g := g)) |> fun _ ↦
      subset_closure.trans (ρ.tsupport_normed_convolution_subset (μ := μ) (g := g)))

variable [BorelSpace E]

/-- Normalized-bump convolution preserves `Metric.IsModulusLipschitz`. -/
theorem isModulusLipschitz_normed_convolution {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {g : E → F} (hg : Metric.IsModulusLipschitz ω g) (ρ : ContDiffBump (0 : E)) :
    Metric.IsModulusLipschitz ω (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) := by
  refine ⟨Metric.modulusLipSeminorm ω g, Metric.modulusLipSeminorm_nonneg ω g, fun x _ y _ ↦ ?_⟩
  refine ρ.dist_normed_convolution_le_of_dist_sub_le (hg.continuous hω) fun t _ ↦ ?_
  simpa only [dist_sub_right] using Metric.dist_le_modulusLipSeminorm_mul hg (x - t) (y - t)

/-- Normalized-bump convolution does not increase the `ω`-Lipschitz seminorm. -/
theorem modulusLipSeminorm_normed_convolution_le {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {g : E → F} (hg : Metric.IsModulusLipschitz ω g) (ρ : ContDiffBump (0 : E)) :
    Metric.modulusLipSeminorm ω (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ≤
      Metric.modulusLipSeminorm ω g := by
  refine Metric.modulusLipSeminorm_le_of_forall (Metric.modulusLipSeminorm_nonneg ω g) fun x y ↦ ?_
  refine ρ.dist_normed_convolution_le_of_dist_sub_le (hg.continuous hω) fun t _ ↦ ?_
  simpa only [dist_sub_right] using Metric.dist_le_modulusLipSeminorm_mul hg (x - t) (y - t)

variable [μ.IsAddHaarMeasure] [CompleteSpace F]

/-- Uniform approximation error `dist ((ρ.normed μ ⋆ g) x) (g x) ≤ ‖g‖_ω * ω ρ.rOut` for
globally `ω`-Lipschitz functions. -/
theorem dist_normed_convolution_le_of_isModulusLipschitz {ω : ℝ → ℝ}
    (hω : Real.IsContinuityModulus ω) {g : E → F} (hg : Metric.IsModulusLipschitz ω g)
    (ρ : ContDiffBump (0 : E)) (x : E) :
    dist ((ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x) (g x) ≤
      Metric.modulusLipSeminorm ω g * ω ρ.rOut := by
  refine ρ.dist_normed_convolution_le (hg.continuous hω).aestronglyMeasurable fun y hy ↦ ?_
  calc
    dist (g y) (g x) ≤ Metric.modulusLipSeminorm ω g * ω (dist y x) :=
      Metric.dist_le_modulusLipSeminorm_mul hg y x
    _ ≤ Metric.modulusLipSeminorm ω g * ω ρ.rOut :=
      mul_le_mul_of_nonneg_left
        (hω.monotoneOn dist_nonneg ρ.rOut_pos.le (mem_ball.mp hy).le)
        (Metric.modulusLipSeminorm_nonneg ω g)

end ConvolutionModulus

end ContDiffBump

namespace Metric

/-- **Smooth compactly supported anchored extension and approximation**: for compact `K` inside
bounded open `U ⊆ EuclideanSpace ℝ (Fin d)`, there exist `C_ext ≥ 0` and `ε₀ > 0` depending only on
`(K, U)` such that for every modulus `ω`, every `ω`-Lipschitz `f` on `K`, every anchor `x₀ ∈ K`,
and every `0 < ε < ε₀`, there is `g_ε ∈ C^∞_c(U)` with
`|g_ε x - (f x - f x₀)| ≤ C_ext * ‖f‖_{ω,K} * ω ε` on `K` and `‖g_ε‖_ω ≤ C_ext * ‖f‖_{ω,K}`. -/
theorem exists_contDiff_extension_sub_approx {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U) :
    ∃ C_ext : ℝ, ∃ ε₀ : ℝ, 0 ≤ C_ext ∧ 0 < ε₀ ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsModulusLipschitzOn ω f K →
      ∀ x₀ ∈ K, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ g_ε : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) g_ε ∧ HasCompactSupport g_ε ∧ tsupport g_ε ⊆ U ∧
          (∀ x ∈ K, |g_ε x - (f x - f x₀)| ≤ C_ext * modulusLipSeminormOn ω f K * ω ε) ∧
          IsModulusLipschitz ω g_ε ∧
          modulusLipSeminorm ω g_ε ≤ C_ext * modulusLipSeminormOn ω f K := by
  obtain ⟨C_ext, L_cpt, hC_ext, hL_cpt, hL_sub, hext⟩ :=
    exists_hasCompactSupport_extension_sub hK hU hU_bdd hKU
  obtain ⟨ε₀, hε₀, hcthick⟩ := hL_cpt.exists_cthickening_subset_open hU hL_sub
  refine ⟨C_ext, ε₀, hC_ext, hε₀, fun ω hω f hf x₀ hx₀ ε hε hε_lt ↦ ?_⟩
  obtain ⟨g, -, hg_cpt, hg_ts, hg_eq, hg_lip, hg_norm⟩ := hext ω hω f hf x₀ hx₀
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let g_ε : EuclideanSpace ℝ (Fin d) → ℝ :=
    ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  refine ⟨g_ε, ?_, ρ.hasCompactSupport_normed_convolution hg_cpt, ?_, fun x hx ↦ ?_,
    ρ.isModulusLipschitz_normed_convolution hω hg_lip,
    (ρ.modulusLipSeminorm_normed_convolution_le hω hg_lip).trans hg_norm⟩
  · exact ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed (hg_lip.continuous hω).locallyIntegrable
  · refine (ρ.tsupport_normed_convolution_subset_cthickening g).trans ?_
    exact ((cthickening_mono hε_lt.le _).trans (cthickening_subset_of_subset _ hg_ts)).trans
      hcthick
  · rw [← hg_eq x hx, ← Real.dist_eq]
    exact (ρ.dist_normed_convolution_le_of_isModulusLipschitz hω hg_lip x).trans
      (mul_le_mul_of_nonneg_right hg_norm (hω.nonneg hε.le))

end Metric

