module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Peng Test Function Spaces `C_{l,Lip}` and `C_{b,Lip}`

This module develops Shige Peng's test function spaces $C_{l,\mathrm{Lip}}(E)$ (`IsPengLocalLip`)
of locally Lipschitz functions with polynomial growth and $C_{b,\mathrm{Lip}}(E)$
(`IsPengBoundedLip`) of bounded globally Lipschitz functions on a seminormed real space `E`.

We establish:
1. Equivalence between `IsPengBoundedLip` and bounded absolute range plus `LipschitzWith`,
   polynomial growth bounds and continuity/measurability for `IsPengLocalLip`, and norm-equivalence
   invariance across `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`.
2. Closure under composition (`comp_continuousLinearMap`, `comp_lipschitzWith`, `comp_pi`, `comp`,
   `comp_pi_localLip`, `comp_pi_boundedLip`), algebraic/lattice operations (`neg`, `add`, `sub`,
   `smul`, `mul`, `pow`, `max`, `min`, `abs`), real power moduli (`|x| ^ p` for `1 ≤ p` and
   `(max |x| 1) ^ p` for `0 ≤ p`), clamped exponentials (`exp`, `clamp`, `exp_mul_clamp`), and
   piecewise-linear radial and annulus event cutoffs (`pengRadialCutoff`, `radialAnnulusCutoff`).

## Main declarations

* `ProbabilityTheory.IsPengLocalLip`, `ProbabilityTheory.IsPengBoundedLip`,
  `ProbabilityTheory.IsPengLocalLip.of_bound`,
  `ProbabilityTheory.isPengLocalLip_iff_exists_nonneg`: Peng local Lipschitz polynomial-growth and
  bounded Lipschitz test function predicates and `C ≥ 0` characterization.
* `ProbabilityTheory.isPengLocalLip_comp_euclideanEquiv_iff`,
  `ProbabilityTheory.isPengBoundedLip_comp_euclideanEquiv_iff`: Euclidean norm-equivalence
  invariance.
* `ProbabilityTheory.IsPengLocalLip.comp_pi`, `ProbabilityTheory.IsPengLocalLip.comp`,
  `ProbabilityTheory.IsPengBoundedLip.comp_pi_boundedLip`,
  `ProbabilityTheory.IsPengBoundedLip.pow`,
  `ProbabilityTheory.isPengLocalLip_abs_rpow`,
  `ProbabilityTheory.isPengLocalLip_max_abs_one_rpow`,
  `ProbabilityTheory.isPengBoundedLip_exp_mul_clamp`: composition, algebraic/power-modulus, and
  clamped exponential closure.
* `ProbabilityTheory.pengRadialCutoff`, `ProbabilityTheory.lipschitzWith_pengRadialCutoff`,
  `ProbabilityTheory.pengRadialCutoff_indicator_bounds`, `ProbabilityTheory.radialAnnulusCutoff`,
  `ProbabilityTheory.radialAnnulusCutoff_indicator_bounds`: bounded Lipschitz piecewise-linear
  indicator sandwich cutoffs on `ℝ`.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Core definitions, growth bounds, and continuity -/

section CoreDefs

private lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {m k : ℕ} (hmk : m ≤ k) :
    r ^ m ≤ 1 + r ^ k := by
  rcases le_total r 1 with hr1 | hr1
  · exact (pow_le_one₀ hr hr1).trans (le_add_of_nonneg_right (pow_nonneg hr k))
  · exact (pow_le_pow_right₀ hr1 hmk).trans (le_add_of_nonneg_left zero_le_one)

private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
  have h1 : 1 + a ≤ 2 * max 1 a := by linarith [le_max_left 1 a, le_max_right 1 a]
  calc (1 + a) ^ m ≤ (2 * max 1 a) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = (2 : ℝ) ^ m * (max 1 a) ^ m := mul_pow 2 (max 1 a) m
    _ ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
      gcongr; rcases le_total 1 a with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
      · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (pow_nonneg ha m)

private lemma mul_poly_growth_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    (1 + x ^ a + y ^ a) * (1 + x ^ b + y ^ b) ≤ 9 * (1 + x ^ (a + b) + y ^ (a + b)) := by
  set M : ℝ := max 1 (max x y)
  have hM1 : 1 ≤ M := le_max_left 1 (max x y)
  have hMx : x ≤ M := (le_max_left x y).trans (le_max_right 1 (max x y))
  have hMy : y ≤ M := (le_max_right x y).trans (le_max_right 1 (max x y))
  have hA : 1 + x ^ a + y ^ a ≤ 3 * M ^ a := by
    linarith [one_le_pow₀ hM1 (n := a), pow_le_pow_left₀ hx hMx a, pow_le_pow_left₀ hy hMy a]
  have hB : 1 + x ^ b + y ^ b ≤ 3 * M ^ b := by
    linarith [one_le_pow₀ hM1 (n := b), pow_le_pow_left₀ hx hMx b, pow_le_pow_left₀ hy hMy b]
  have hMab : M ^ (a + b) ≤ 1 + x ^ (a + b) + y ^ (a + b) := by
    have hM_eq : M = max 1 (max x y) := rfl
    rcases le_total (max x y) 1 with hxy | hxy
    · have hM_le : M ≤ 1 := hM_eq ▸ max_le le_rfl hxy
      have hpow1 : M ^ (a + b) ≤ 1 := pow_le_one₀ (by positivity) hM_le
      linarith [pow_nonneg hx (a + b), pow_nonneg hy (a + b)]
    · rw [hM_eq, max_eq_right hxy]
      rcases le_total x y with hxy' | hxy'
      · rw [max_eq_right hxy']; linarith [pow_nonneg hx (a + b)]
      · rw [max_eq_left hxy']; linarith [pow_nonneg hy (a + b)]
  calc (1 + x ^ a + y ^ a) * (1 + x ^ b + y ^ b)
      ≤ (3 * M ^ a) * (3 * M ^ b) := mul_le_mul hA hB (by positivity) (by positivity)
    _ = 9 * M ^ (a + b) := by rw [pow_add]; ring
    _ ≤ 9 * (1 + x ^ (a + b) + y ^ (a + b)) := by gcongr

/-- **Peng locally Lipschitz space with polynomial growth** `C_{l,\mathrm{Lip}}(E)`: `φ : E → ℝ`
satisfies `|φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖` for some `C > 0` and `m : ℕ`. -/
def IsPengLocalLip {E : Type*} [SeminormedAddCommGroup E] (φ : E → ℝ) : Prop :=
  ∃ C > 0, ∃ m : ℕ, ∀ x y : E, |φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖

/-- Definitional unfolding of `IsPengLocalLip φ`. -/
theorem isPengLocalLip_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → ℝ) :
    IsPengLocalLip φ =
      (∃ C > 0, ∃ m : ℕ, ∀ x y : E, |φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖) := by rfl

/-- Characterization of `IsPengLocalLip φ`. -/
@[simp, grind =] theorem isPengLocalLip_iff {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ} :
    IsPengLocalLip φ ↔
      ∃ C > 0, ∃ m : ℕ, ∀ x y : E, |φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by rfl

/-- **Peng bounded Lipschitz space** `C_{b,\mathrm{Lip}}(E)`: `φ : E → ℝ` is uniformly bounded
and globally Lipschitz. -/
def IsPengBoundedLip {E : Type*} [SeminormedAddCommGroup E] (φ : E → ℝ) : Prop :=
  ∃ C > 0, (∀ x : E, |φ x| ≤ C) ∧ ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖

/-- Definitional unfolding of `IsPengBoundedLip φ`. -/
theorem isPengBoundedLip_def {E : Type*} [SeminormedAddCommGroup E] (φ : E → ℝ) :
    IsPengBoundedLip φ =
      (∃ C > 0, (∀ x : E, |φ x| ≤ C) ∧ ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) := by rfl

/-- Characterization of `IsPengBoundedLip φ`. -/
@[simp, grind =] theorem isPengBoundedLip_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} :
    IsPengBoundedLip φ ↔
      ∃ C > 0, (∀ x : E, |φ x| ≤ C) ∧ ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖ := by rfl

/-- Helper constructing `IsPengLocalLip φ` from a polynomial-growth local Lipschitz bound with
any real constant `C : ℝ`. -/
theorem IsPengLocalLip.of_bound {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    {C : ℝ} {m : ℕ}
    (hbound : ∀ x y : E, |φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖) :
    IsPengLocalLip φ :=
  ⟨max C 1, by positivity, m, fun x y ↦ (hbound x y).trans (by gcongr; exact le_max_left C 1)⟩

/-- Allowing `C ≥ 0` in the polynomial-growth local Lipschitz bound defines the same class
`IsPengLocalLip φ`. -/
theorem isPengLocalLip_iff_exists_nonneg {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ} :
    IsPengLocalLip φ ↔
      ∃ C ≥ 0, ∃ m : ℕ, ∀ x y : E, |φ x - φ y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ :=
  ⟨fun ⟨C, hC, m, hb⟩ ↦ ⟨C, hC.le, m, hb⟩, fun ⟨_, _, _, hb⟩ ↦ IsPengLocalLip.of_bound hb⟩

/-- Every bounded Lipschitz function belongs to `IsPengLocalLip`. -/
theorem IsPengBoundedLip.isPengLocalLip {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengBoundedLip φ) : IsPengLocalLip φ := by
  rcases hφ with ⟨C, hC, _, hlip⟩
  refine ⟨C, hC, 0, fun x y ↦ (hlip x y).trans ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ ^ 0 + ‖y‖ ^ 0 := by simp
  calc C * ‖x - y‖ = C * 1 * ‖x - y‖ := by ring
    _ ≤ C * (1 + ‖x‖ ^ 0 + ‖y‖ ^ 0) * ‖x - y‖ := by gcongr

/-- Every globally Lipschitz function `LipschitzWith K φ` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_of_lipschitzWith {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) : IsPengLocalLip φ := by
  refine IsPengLocalLip.of_bound (C := (K : ℝ)) (m := 0) fun x y ↦ ?_
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 0 + ‖y‖ ^ 0 := by simp
  have hd : |φ x - φ y| ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hφ.dist_le_mul x y
  calc |φ x - φ y| ≤ (K : ℝ) * ‖x - y‖ := hd
    _ = (K : ℝ) * 1 * ‖x - y‖ := by ring
    _ ≤ (K : ℝ) * (1 + ‖x‖ ^ 0 + ‖y‖ ^ 0) * ‖x - y‖ := by gcongr

/-- Every `IsPengBoundedLip` function is globally `LipschitzWith K`. -/
theorem IsPengBoundedLip.lipschitzWith {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengBoundedLip φ) : ∃ K : ℝ≥0, LipschitzWith K φ := by
  rcases hφ with ⟨C, hC, _, hlip⟩
  exact ⟨⟨C, hC.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x y⟩

/-- Every `IsPengBoundedLip` function has bounded absolute value range. -/
theorem IsPengBoundedLip.bddAbove_range_abs {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengBoundedLip φ) : BddAbove (Set.range fun x : E ↦ |φ x|) := by
  rcases hφ with ⟨C, _, hbdd, _⟩; exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hbdd x⟩

/-- Equivalence between `IsPengBoundedLip` and bounded range together with `LipschitzWith`. -/
theorem isPengBoundedLip_iff_bddAbove_lipschitzWith {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} :
    IsPengBoundedLip φ ↔
      BddAbove (Set.range fun x : E ↦ |φ x|) ∧ ∃ K : ℝ≥0, LipschitzWith K φ := by
  refine ⟨fun h ↦ ⟨h.bddAbove_range_abs, h.lipschitzWith⟩, fun ⟨⟨M, hM⟩, ⟨K, hK⟩⟩ ↦ ?_⟩
  refine ⟨max (max M K) 1, by positivity,
    fun x ↦ (hM ⟨x, rfl⟩).trans ((le_max_left M K).trans (le_max_left _ 1)), fun x y ↦ ?_⟩
  have hdist := hK.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist.trans <| mul_le_mul_of_nonneg_right
    ((le_max_right M K).trans (le_max_left _ 1)) (norm_nonneg (x - y))

/-- Every `IsPengLocalLip` function has polynomial growth `|φ x| ≤ A * (1 + ‖x‖ ^ k)`. -/
theorem IsPengLocalLip.polynomial_growth {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengLocalLip φ) : ∃ A > 0, ∃ k : ℕ, ∀ x : E, |φ x| ≤ A * (1 + ‖x‖ ^ k) := by
  rcases hφ with ⟨C, hC, m, hbound⟩
  refine ⟨|φ 0| + 3 * C + 1, by positivity, m + 1, fun x ↦ ?_⟩
  have h0 := hbound x 0; rw [norm_zero, sub_zero] at h0
  have h0m : (0 : ℝ) ^ m ≤ 1 := by cases m <;> simp
  have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ (m + 1) := by
    simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg x) (Nat.le_add_left 1 m)
  have htri : |φ x| ≤ |φ 0| + |φ x - φ 0| := by
    calc |φ x| = |φ 0 + (φ x - φ 0)| := by ring_nf
      _ ≤ |φ 0| + |φ x - φ 0| := abs_add_le _ _
  have h2m : 1 + ‖x‖ ^ m + (0 : ℝ) ^ m ≤ 2 + ‖x‖ ^ m := by linarith
  calc |φ x| ≤ |φ 0| + C * (1 + ‖x‖ ^ m + (0 : ℝ) ^ m) * ‖x‖ := htri.trans (by linarith)
    _ ≤ |φ 0| + C * (2 + ‖x‖ ^ m) * ‖x‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2m hC.le) (norm_nonneg x))
    _ = |φ 0| + 2 * C * ‖x‖ + C * ‖x‖ ^ (m + 1) := by rw [pow_succ]; ring
    _ ≤ |φ 0| + 2 * C * (1 + ‖x‖ ^ (m + 1)) + C * (1 + ‖x‖ ^ (m + 1)) := by
      gcongr; exact le_add_of_nonneg_left zero_le_one
    _ ≤ (|φ 0| + 3 * C + 1) * (1 + ‖x‖ ^ (m + 1)) := by
      have : 0 ≤ ‖x‖ ^ (m + 1) := pow_nonneg (norm_nonneg x) (m + 1)
      nlinarith [abs_nonneg (φ 0)]

/-- Every `IsPengLocalLip` function is continuous. -/
theorem IsPengLocalLip.continuous {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengLocalLip φ) : Continuous φ := by
  rcases hφ with ⟨C, hC, m, hbound⟩
  rw [continuous_iff_continuousAt]
  intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  set M : ℝ := C * (1 + (‖x₀‖ + 1) ^ m + ‖x₀‖ ^ m) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx
  have hx1 : ‖x - x₀‖ ≤ 1 := (hx.trans_le (min_le_left 1 (ε / M))).le
  have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by gcongr
      _ = ‖x₀‖ + 1 := add_comm 1 ‖x₀‖
  have hxm : ‖x‖ ^ m ≤ (‖x₀‖ + 1) ^ m := pow_le_pow_left₀ (norm_nonneg x) hnx m
  have hM_bound : C * (1 + ‖x‖ ^ m + ‖x₀‖ ^ m) ≤ M := by
    have h1 : C * (1 + ‖x‖ ^ m + ‖x₀‖ ^ m) ≤ C * (1 + (‖x₀‖ + 1) ^ m + ‖x₀‖ ^ m) := by gcongr
    dsimp only [M]; linarith
  rw [Real.dist_eq]
  calc |φ x - φ x₀| ≤ C * (1 + ‖x‖ ^ m + ‖x₀‖ ^ m) * ‖x - x₀‖ := hbound x x₀
    _ ≤ M * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hM_bound (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right 1 (ε / M))) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Every `IsPengLocalLip` function is measurable for any `OpensMeasurableSpace` topology. -/
theorem IsPengLocalLip.measurable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : E → ℝ} (hφ : IsPengLocalLip φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Every `IsPengBoundedLip` function is continuous. -/
theorem IsPengBoundedLip.continuous {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    (hφ : IsPengBoundedLip φ) : Continuous φ := hφ.isPengLocalLip.continuous

/-- Every `IsPengBoundedLip` function is measurable for any `OpensMeasurableSpace` topology. -/
theorem IsPengBoundedLip.measurable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : E → ℝ} (hφ : IsPengBoundedLip φ) : Measurable φ :=
  hφ.continuous.measurable

end CoreDefs

/-! ### 2. Composition and norm-equivalence invariance -/

section Composition

/-- Pulling back `IsPengLocalLip` along a continuous linear map `T : E →L[ℝ] F`. -/
theorem IsPengLocalLip.comp_continuousLinearMap {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {φ : F → ℝ}
    (hφ : IsPengLocalLip φ) : IsPengLocalLip (φ ∘ T) := by
  rcases hφ with ⟨C, hC, m, hbound⟩
  refine ⟨C * max 1 (‖T‖ ^ m) * (‖T‖ + 1), by positivity, m, fun x y ↦ ?_⟩
  have hTx : ‖T x‖ ^ m ≤ max 1 (‖T‖ ^ m) * ‖x‖ ^ m := by
    calc ‖T x‖ ^ m ≤ (‖T‖ * ‖x‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) m
      _ = ‖T‖ ^ m * ‖x‖ ^ m := mul_pow ‖T‖ ‖x‖ m
      _ ≤ max 1 (‖T‖ ^ m) * ‖x‖ ^ m := by gcongr; exact le_max_right _ _
  have hTy : ‖T y‖ ^ m ≤ max 1 (‖T‖ ^ m) * ‖y‖ ^ m := by
    calc ‖T y‖ ^ m ≤ (‖T‖ * ‖y‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm y) m
      _ = ‖T‖ ^ m * ‖y‖ ^ m := mul_pow ‖T‖ ‖y‖ m
      _ ≤ max 1 (‖T‖ ^ m) * ‖y‖ ^ m := by gcongr; exact le_max_right _ _
  have hTxy : ‖T x - T y‖ ≤ (‖T‖ + 1) * ‖x - y‖ := by
    rw [← map_sub]; exact (T.le_opNorm (x - y)).trans (by gcongr; linarith)
  have h1 : 1 + ‖T x‖ ^ m + ‖T y‖ ^ m ≤ max 1 (‖T‖ ^ m) * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
    have hmax1 : 1 ≤ max 1 (‖T‖ ^ m) := le_max_left 1 _
    nlinarith [pow_nonneg (norm_nonneg x) m, pow_nonneg (norm_nonneg y) m]
  calc |φ (T x) - φ (T y)| ≤ C * (1 + ‖T x‖ ^ m + ‖T y‖ ^ m) * ‖T x - T y‖ := hbound (T x) (T y)
    _ ≤ C * (max 1 (‖T‖ ^ m) * (1 + ‖x‖ ^ m + ‖y‖ ^ m)) * ((‖T‖ + 1) * ‖x - y‖) := by gcongr
    _ = (C * max 1 (‖T‖ ^ m) * (‖T‖ + 1)) * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by ring

/-- Composition of `IsPengBoundedLip` with a globally Lipschitz map `g : E → F` belongs to
`IsPengBoundedLip`. -/
theorem IsPengBoundedLip.comp_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {φ : F → ℝ} (hφ : IsPengBoundedLip φ) {g : E → F}
    {K : ℝ≥0} (hg : LipschitzWith K g) : IsPengBoundedLip (fun x ↦ φ (g x)) := by
  rcases hφ with ⟨C, hC, hbdd, hlip⟩
  refine ⟨C * ((K : ℝ) + 1), by positivity,
    fun x ↦ (hbdd (g x)).trans (le_mul_of_one_le_right hC.le (by linarith [K.coe_nonneg])),
    fun x y ↦ ?_⟩
  calc |φ (g x) - φ (g y)| ≤ C * ‖g x - g y‖ := hlip (g x) (g y)
    _ ≤ C * ((K : ℝ) * ‖x - y‖) := by gcongr; simpa only [dist_eq_norm] using hg.dist_le_mul x y
    _ ≤ C * ((K : ℝ) + 1) * ‖x - y‖ := by
      have : (K : ℝ) * ‖x - y‖ ≤ ((K : ℝ) + 1) * ‖x - y‖ := by gcongr; linarith
      nlinarith [hC.le]

/-- Pulling back `IsPengBoundedLip` along a continuous linear map `T : E →L[ℝ] F`. -/
theorem IsPengBoundedLip.comp_continuousLinearMap {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {φ : F → ℝ}
    (hφ : IsPengBoundedLip φ) : IsPengBoundedLip (φ ∘ T) :=
  hφ.comp_lipschitzWith T.lipschitzWith

/-- Invariance of `IsPengLocalLip` under continuous linear equivalences `e : E ≃L[ℝ] F`. -/
theorem isPengLocalLip_comp_continuousLinearEquiv_iff {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (φ : F → ℝ) :
    IsPengLocalLip (φ ∘ e) ↔ IsPengLocalLip φ :=
  ⟨fun h ↦ by simpa only [Function.comp_assoc, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.self_comp_symm, Function.comp_id] using
      h.comp_continuousLinearMap (e.symm : F →L[ℝ] E),
    fun h ↦ h.comp_continuousLinearMap (e : E →L[ℝ] F)⟩

/-- Invariance of `IsPengBoundedLip` under continuous linear equivalences `e : E ≃L[ℝ] F`. -/
theorem isPengBoundedLip_comp_continuousLinearEquiv_iff {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (φ : F → ℝ) :
    IsPengBoundedLip (φ ∘ e) ↔ IsPengBoundedLip φ :=
  ⟨fun h ↦ by simpa only [Function.comp_assoc, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.self_comp_symm, Function.comp_id] using
      h.comp_continuousLinearMap (e.symm : F →L[ℝ] E),
    fun h ↦ h.comp_continuousLinearMap (e : E →L[ℝ] F)⟩

/-- Norm-equivalence invariance: `IsPengLocalLip` on `EuclideanSpace ℝ (Fin n)` coincides with
`IsPengLocalLip` on `Fin n → ℝ`. -/
theorem isPengLocalLip_comp_euclideanEquiv_iff (n : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    IsPengLocalLip (φ ∘ (EuclideanSpace.equiv (Fin n) ℝ)) ↔ IsPengLocalLip φ :=
  isPengLocalLip_comp_continuousLinearEquiv_iff (EuclideanSpace.equiv (Fin n) ℝ) φ

/-- Norm-equivalence invariance: `IsPengBoundedLip` on `EuclideanSpace ℝ (Fin n)` coincides with
`IsPengBoundedLip` on `Fin n → ℝ`. -/
theorem isPengBoundedLip_comp_euclideanEquiv_iff (n : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    IsPengBoundedLip (φ ∘ (EuclideanSpace.equiv (Fin n) ℝ)) ↔ IsPengBoundedLip φ :=
  isPengBoundedLip_comp_continuousLinearEquiv_iff (EuclideanSpace.equiv (Fin n) ℝ) φ

/-- Composition of `IsPengLocalLip` with an `n`-tuple `g : Fin n → E → ℝ` of `IsPengLocalLip`
functions remains in `IsPengLocalLip`. -/
theorem IsPengLocalLip.comp_pi {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsPengLocalLip φ) {g : Fin n → E → ℝ}
    (hg : ∀ i, IsPengLocalLip (g i)) :
    IsPengLocalLip (fun x ↦ φ (fun i ↦ g i x)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_lt_one, 0, fun x y ↦ ?_⟩
    have heq : (fun i : Fin 0 ↦ g i x) = fun i : Fin 0 ↦ g i y := Subsingleton.elim _ _
    simp only [heq, sub_self, abs_zero]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hg_def : ∀ i : Fin n, ∃ C > 0, ∃ m : ℕ, ∀ x y : E,
        |g i x - g i y| ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := hg
    choose C_g hC_g m_g hb_g using hg_def
    have hg_poly : ∀ i : Fin n, ∃ A > 0, ∃ k : ℕ, ∀ x : E, |g i x| ≤ A * (1 + ‖x‖ ^ k) :=
      fun i ↦ (hg i).polynomial_growth
    choose A_g hA_g k_g hp_g using hg_poly
    rcases hφ with ⟨C_φ, hC_φ, m_φ, hb_φ⟩
    set C₁ : ℝ := ∑ i : Fin n, C_g i
    have hC₁ : 0 < C₁ := Finset.sum_pos (fun i _ ↦ hC_g i) Finset.univ_nonempty
    set A₁ : ℝ := ∑ i : Fin n, A_g i
    have hA₁ : 0 < A₁ := Finset.sum_pos (fun i _ ↦ hA_g i) Finset.univ_nonempty
    set m₁ : ℕ := Finset.univ.sup m_g
    set k₁ : ℕ := Finset.univ.sup k_g
    have hdiff : ∀ x y : E,
        ‖(fun i ↦ g i x) - (fun i ↦ g i y)‖ ≤
          (3 * C₁) * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁) * ‖x - y‖ := fun x y ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
      have hCi : C_g i ≤ C₁ := Finset.single_le_sum (fun j _ ↦ (hC_g j).le) (Finset.mem_univ i)
      have hm1 : ‖x‖ ^ m_g i ≤ 1 + ‖x‖ ^ m₁ :=
        pow_le_one_add_pow (norm_nonneg x) (Finset.le_sup (Finset.mem_univ i))
      have hm2 : ‖y‖ ^ m_g i ≤ 1 + ‖y‖ ^ m₁ :=
        pow_le_one_add_pow (norm_nonneg y) (Finset.le_sup (Finset.mem_univ i))
      have hxm : 1 + ‖x‖ ^ m_g i + ‖y‖ ^ m_g i ≤ 3 * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁) := by
        linarith [pow_nonneg (norm_nonneg x) m₁, pow_nonneg (norm_nonneg y) m₁]
      calc |g i x - g i y| ≤ C_g i * (1 + ‖x‖ ^ m_g i + ‖y‖ ^ m_g i) * ‖x - y‖ := hb_g i x y
        _ ≤ C₁ * (3 * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁)) * ‖x - y‖ := by gcongr
        _ = 3 * C₁ * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁) * ‖x - y‖ := by ring
    have hval : ∀ x : E, ‖fun i ↦ g i x‖ ≤ (2 * A₁) * (1 + ‖x‖ ^ k₁) := fun x ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Real.norm_eq_abs]
      have hAi : A_g i ≤ A₁ := Finset.single_le_sum (fun j _ ↦ (hA_g j).le) (Finset.mem_univ i)
      have hk1 : ‖x‖ ^ k_g i ≤ 1 + ‖x‖ ^ k₁ :=
        pow_le_one_add_pow (norm_nonneg x) (Finset.le_sup (Finset.mem_univ i))
      have hxk : 1 + ‖x‖ ^ k_g i ≤ 2 * (1 + ‖x‖ ^ k₁) := by
        linarith [pow_nonneg (norm_nonneg x) k₁]
      calc |g i x| ≤ A_g i * (1 + ‖x‖ ^ k_g i) := hp_g i x
        _ ≤ A₁ * (2 * (1 + ‖x‖ ^ k₁)) := by gcongr
        _ = 2 * A₁ * (1 + ‖x‖ ^ k₁) := by ring
    set K : ℝ := (2 * A₁) ^ m_φ * 2 ^ m_φ + 1
    have hpow_val : ∀ x : E, ‖fun i ↦ g i x‖ ^ m_φ ≤ K * (1 + ‖x‖ ^ (k₁ * m_φ)) := fun x ↦ by
      calc ‖fun i ↦ g i x‖ ^ m_φ ≤ (2 * A₁ * (1 + ‖x‖ ^ k₁)) ^ m_φ :=
            pow_le_pow_left₀ (norm_nonneg _) (hval x) m_φ
        _ = (2 * A₁) ^ m_φ * (1 + ‖x‖ ^ k₁) ^ m_φ := mul_pow _ _ m_φ
        _ ≤ (2 * A₁) ^ m_φ * ((2 : ℝ) ^ m_φ * (1 + (‖x‖ ^ k₁) ^ m_φ)) := by
          gcongr; exact one_add_pow_le (pow_nonneg (norm_nonneg x) k₁) m_φ
        _ = (2 * A₁) ^ m_φ * 2 ^ m_φ * (1 + ‖x‖ ^ (k₁ * m_φ)) := by rw [← pow_mul]; ring
        _ ≤ K * (1 + ‖x‖ ^ (k₁ * m_φ)) := by gcongr; dsimp only [K]; linarith
    refine ⟨C_φ * (3 * K) * (3 * C₁) * 9, by positivity, k₁ * m_φ + m₁, fun x y ↦ ?_⟩
    have hpre : 1 + ‖fun i ↦ g i x‖ ^ m_φ + ‖fun i ↦ g i y‖ ^ m_φ ≤
        3 * K * (1 + ‖x‖ ^ (k₁ * m_φ) + ‖y‖ ^ (k₁ * m_φ)) := by
      have hK1 : 1 ≤ K := by
        dsimp only [K]; linarith [show (0 : ℝ) ≤ (2 * A₁) ^ m_φ * 2 ^ m_φ by positivity]
      have hx0 : 0 ≤ ‖x‖ ^ (k₁ * m_φ) := pow_nonneg (norm_nonneg x) _
      have hy0 : 0 ≤ ‖y‖ ^ (k₁ * m_φ) := pow_nonneg (norm_nonneg y) _
      have hKA : 0 ≤ K * ‖x‖ ^ (k₁ * m_φ) := mul_nonneg (by linarith) hx0
      have hKB : 0 ≤ K * ‖y‖ ^ (k₁ * m_φ) := mul_nonneg (by linarith) hy0
      calc 1 + ‖fun i ↦ g i x‖ ^ m_φ + ‖fun i ↦ g i y‖ ^ m_φ
          ≤ 1 + K * (1 + ‖x‖ ^ (k₁ * m_φ)) + K * (1 + ‖y‖ ^ (k₁ * m_φ)) := by
            linarith [hpow_val x, hpow_val y]
        _ ≤ 3 * K * (1 + ‖x‖ ^ (k₁ * m_φ) + ‖y‖ ^ (k₁ * m_φ)) := by linarith
    have hmul := mul_poly_growth_le ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) (k₁ * m_φ) m₁
    calc |φ (fun i ↦ g i x) - φ (fun i ↦ g i y)|
        ≤ C_φ * (1 + ‖fun i ↦ g i x‖ ^ m_φ + ‖fun i ↦ g i y‖ ^ m_φ) *
            ‖(fun i ↦ g i x) - (fun i ↦ g i y)‖ := hb_φ _ _
      _ ≤ C_φ * (3 * K * (1 + ‖x‖ ^ (k₁ * m_φ) + ‖y‖ ^ (k₁ * m_φ))) *
            ((3 * C₁) * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁) * ‖x - y‖) := by gcongr; exact hdiff x y
      _ = C_φ * (3 * K) * (3 * C₁) *
            ((1 + ‖x‖ ^ (k₁ * m_φ) + ‖y‖ ^ (k₁ * m_φ)) * (1 + ‖x‖ ^ m₁ + ‖y‖ ^ m₁)) *
            ‖x - y‖ := by ring
      _ ≤ C_φ * (3 * K) * (3 * C₁) *
            (9 * (1 + ‖x‖ ^ (k₁ * m_φ + m₁) + ‖y‖ ^ (k₁ * m_φ + m₁))) *
            ‖x - y‖ := by gcongr
      _ = C_φ * (3 * K) * (3 * C₁) * 9 * (1 + ‖x‖ ^ (k₁ * m_φ + m₁) + ‖y‖ ^ (k₁ * m_φ + m₁)) *
            ‖x - y‖ := by ring

/-- One-dimensional composition of `IsPengLocalLip` functions. -/
theorem IsPengLocalLip.comp {E : Type*} [SeminormedAddCommGroup E] {φ : ℝ → ℝ}
    (hφ : IsPengLocalLip φ) {g : E → ℝ} (hg : IsPengLocalLip g) :
    IsPengLocalLip (fun x ↦ φ (g x)) := by
  have hφ1 := hφ.comp_continuousLinearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
  simpa only [Function.comp_apply, ContinuousLinearMap.proj_apply] using
    hφ1.comp_pi (g := fun _ : Fin 1 ↦ g) (fun _ ↦ hg)

end Composition

/-! ### 3. Algebraic, lattice, power-modulus, and cutoff closure -/

section AlgebraAndCutoffs

/-- Every constant function belongs to `IsPengBoundedLip`. -/
theorem isPengBoundedLip_const {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) :
    IsPengBoundedLip (fun _ : E ↦ c) :=
  ⟨|c| + 1, by positivity, fun _ ↦ by linarith, fun _ _ ↦ by
    simp only [sub_self, abs_zero]; positivity⟩

/-- Every constant function belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_const {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) :
    IsPengLocalLip (fun _ : E ↦ c) := (isPengBoundedLip_const c).isPengLocalLip

/-- Every continuous linear functional `f : E →L[ℝ] ℝ` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_of_continuousLinearMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E →L[ℝ] ℝ) : IsPengLocalLip f := by
  refine IsPengLocalLip.of_bound (C := ‖f‖) (m := 0) fun x y ↦ ?_
  rw [← Real.norm_eq_abs, ← map_sub]
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 0 + ‖y‖ ^ 0 := by simp
  calc ‖f (x - y)‖ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
    _ = ‖f‖ * 1 * ‖x - y‖ := by ring
    _ ≤ ‖f‖ * (1 + ‖x‖ ^ 0 + ‖y‖ ^ 0) * ‖x - y‖ := by gcongr

/-- The identity function `id : ℝ → ℝ` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_id : IsPengLocalLip (id : ℝ → ℝ) :=
  isPengLocalLip_of_continuousLinearMap (ContinuousLinearMap.id ℝ ℝ)

/-- Every coordinate projection `x ↦ x i` on `Fin n → ℝ` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_coord {n : ℕ} (i : Fin n) : IsPengLocalLip (fun x : Fin n → ℝ ↦ x i) := by
  have h : IsPengLocalLip
      (fun x : Fin n → ℝ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x) :=
    isPengLocalLip_of_continuousLinearMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
  simpa only [ContinuousLinearMap.proj_apply] using h

/-- The norm function `x ↦ ‖x‖` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_norm {E : Type*} [SeminormedAddCommGroup E] :
    IsPengLocalLip (fun x : E ↦ ‖x‖) := by
  refine ⟨1, zero_lt_one, 0, fun x y ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ ^ 0 + ‖y‖ ^ 0 := by simp
  calc |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    _ = 1 * 1 * ‖x - y‖ := by ring
    _ ≤ 1 * (1 + ‖x‖ ^ 0 + ‖y‖ ^ 0) * ‖x - y‖ := by gcongr

/-- Closure of `IsPengLocalLip` under pointwise negation. -/
theorem IsPengLocalLip.neg {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengLocalLip f) : IsPengLocalLip (fun x ↦ -f x) := by
  rcases hf with ⟨C, hC, m, hb⟩
  exact ⟨C, hC, m, fun x y ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hb x y⟩

/-- Closure of `IsPengLocalLip` under scalar multiplication. -/
theorem IsPengLocalLip.smul {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (c : ℝ) (hf : IsPengLocalLip f) : IsPengLocalLip (fun x ↦ c * f x) := by
  rcases hf with ⟨C, _, m, hb⟩
  refine IsPengLocalLip.of_bound (C := |c| * C) (m := m) fun x y ↦ ?_
  calc |c * f x - c * f y| = |c| * |f x - f y| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖) := by gcongr; exact hb x y
    _ = (|c| * C) * (1 + ‖x‖ ^ m + ‖y‖ ^ m) * ‖x - y‖ := by ring

/-- Closure of `IsPengLocalLip` under pointwise absolute value. -/
theorem IsPengLocalLip.abs {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengLocalLip f) : IsPengLocalLip (fun x ↦ |f x|) := by
  rcases hf with ⟨C, hC, m, hb⟩
  exact ⟨C, hC, m, fun x y ↦ (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans (hb x y)⟩

private lemma isPengLocalLip_add_pair : IsPengLocalLip (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  refine ⟨2, zero_lt_two, 0, fun v w ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖v‖ ^ 0 + ‖w‖ ^ 0 := by simp
  have h0 : |v 0 - w 0| ≤ ‖v - w‖ := by simpa [Pi.sub_apply] using norm_le_pi_norm (v - w) 0
  have h1' : |v 1 - w 1| ≤ ‖v - w‖ := by simpa [Pi.sub_apply] using norm_le_pi_norm (v - w) 1
  calc |v 0 + v 1 - (w 0 + w 1)| ≤ |v 0 - w 0| + |v 1 - w 1| := by
        simpa only [sub_add_sub_comm] using abs_add_le (v 0 - w 0) (v 1 - w 1)
    _ ≤ 2 * 1 * ‖v - w‖ := by linarith
    _ ≤ 2 * (1 + ‖v‖ ^ 0 + ‖w‖ ^ 0) * ‖v - w‖ := by gcongr

private lemma isPengLocalLip_mul_pair : IsPengLocalLip (fun v : Fin 2 → ℝ ↦ v 0 * v 1) := by
  refine ⟨1, zero_lt_one, 1, fun v w ↦ ?_⟩
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
  have hw1 : |w 1| ≤ ‖w‖ := by simpa using norm_le_pi_norm w 1
  have h0 : |v 0 - w 0| ≤ ‖v - w‖ := by simpa [Pi.sub_apply] using norm_le_pi_norm (v - w) 0
  have h1 : |v 1 - w 1| ≤ ‖v - w‖ := by simpa [Pi.sub_apply] using norm_le_pi_norm (v - w) 1
  calc |v 0 * v 1 - w 0 * w 1| = |v 0 * (v 1 - w 1) + (v 0 - w 0) * w 1| := by ring_nf
    _ ≤ |v 0| * |v 1 - w 1| + |v 0 - w 0| * |w 1| := by
      simpa only [abs_mul] using abs_add_le (v 0 * (v 1 - w 1)) ((v 0 - w 0) * w 1)
    _ ≤ ‖v‖ * ‖v - w‖ + ‖v - w‖ * ‖w‖ := by gcongr
    _ = (‖v‖ + ‖w‖) * ‖v - w‖ := by ring
    _ ≤ 1 * (1 + ‖v‖ ^ 1 + ‖w‖ ^ 1) * ‖v - w‖ := by gcongr; simp

/-- Closure of `IsPengLocalLip` under pointwise addition. -/
theorem IsPengLocalLip.add {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengLocalLip f) (hg : IsPengLocalLip g) : IsPengLocalLip (fun x ↦ f x + g x) :=
  isPengLocalLip_add_pair.comp_pi (g := ![f, g]) fun i ↦ by fin_cases i <;> [exact hf; exact hg]

/-- Closure of `IsPengLocalLip` under pointwise subtraction. -/
theorem IsPengLocalLip.sub {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengLocalLip f) (hg : IsPengLocalLip g) : IsPengLocalLip (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `IsPengLocalLip` under pointwise multiplication. -/
theorem IsPengLocalLip.mul {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengLocalLip f) (hg : IsPengLocalLip g) : IsPengLocalLip (fun x ↦ f x * g x) :=
  isPengLocalLip_mul_pair.comp_pi (g := ![f, g]) fun i ↦ by fin_cases i <;> [exact hf; exact hg]

/-- Closure of `IsPengLocalLip` under natural-number powers. -/
theorem IsPengLocalLip.pow {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengLocalLip f) (k : ℕ) : IsPengLocalLip (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isPengLocalLip_const 1
  | succ k ih => simpa only [pow_succ'] using hf.mul ih

/-- Closure of `IsPengLocalLip` under pointwise maximum. -/
theorem IsPengLocalLip.max {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengLocalLip f) (hg : IsPengLocalLip g) :
    IsPengLocalLip (fun x ↦ Max.max (f x) (g x)) := by
  have hfun :
      (fun x ↦ Max.max (f x) (g x)) = fun x ↦ (1 / 2 : ℝ) * (f x + g x + |f x - g x|) := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hfun]; exact ((hf.add hg).add (hf.sub hg).abs).smul (1 / 2)

/-- Closure of `IsPengLocalLip` under pointwise minimum. -/
theorem IsPengLocalLip.min {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengLocalLip f) (hg : IsPengLocalLip g) :
    IsPengLocalLip (fun x ↦ Min.min (f x) (g x)) := by
  have hfun : (fun x ↦ Min.min (f x) (g x)) = fun x ↦ -Max.max (-f x) (-g x) := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hfun]; exact (hf.neg.max hg.neg).neg

/-- For every `1 ≤ p : ℝ`, `x ↦ |x| ^ p` belongs to `IsPengLocalLip`. -/
theorem isPengLocalLip_abs_rpow {p : ℝ} (hp : 1 ≤ p) : IsPengLocalLip (fun x : ℝ ↦ |x| ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow hp_pos.ne', sub_zero, sub_zero]
      calc b ^ p = 1 * (b ^ (p - 1) * b) := by
            rw [one_mul, ← Real.rpow_add_one hab_lt.ne' (p - 1), sub_add_cancel]
        _ ≤ p * (b ^ (p - 1) * b) := by gcongr
        _ = p * b ^ (p - 1) * b := by ring
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hab_lt
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos ht.1).ne')
      rw [eq_div_iff (sub_pos.mpr hab_lt).ne'] at hslope; rw [← hslope]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ha_pos.trans hc.1).le hc.2.le (sub_nonneg.mpr hp)) hp_pos.le)
        (sub_nonneg.mpr hab_lt.le)
  set m : ℕ := Nat.ceil (p - 1)
  have hm : p - 1 ≤ (m : ℝ) := Nat.le_ceil (p - 1)
  refine ⟨p, hp_pos, m, fun x y ↦ ?_⟩
  have hrpow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ^ (p - 1) ≤ 1 + a ^ m + b ^ m := fun {a b} ha hab ↦ by
    have hb0 : 0 ≤ b := ha.trans hab
    rcases le_total b 1 with hb1 | hb1
    · calc b ^ (p - 1) ≤ 1 ^ (p - 1) := Real.rpow_le_rpow hb0 hb1 (sub_nonneg.mpr hp)
        _ = 1 := Real.one_rpow (p - 1)
        _ ≤ 1 + a ^ m + b ^ m := by linarith [pow_nonneg ha m, pow_nonneg hb0 m]
    · calc b ^ (p - 1) ≤ b ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hm
        _ = b ^ m := Real.rpow_natCast b m
        _ ≤ 1 + a ^ m + b ^ m := by linarith [pow_nonneg ha m]
  have hmain : |(|x| ^ p - |y| ^ p)| ≤ p * (1 + |x| ^ m + |y| ^ m) * |(|x| - |y|)| := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [abs_sub_comm (|x| ^ p) (|y| ^ p),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg x) hxy hp_pos.le)),
        abs_sub_comm |x| |y|, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (haux (abs_nonneg x) hxy).trans (by gcongr; exact hrpow (abs_nonneg x) hxy)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg y) hyx hp_pos.le)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (haux (abs_nonneg y) hyx).trans (by gcongr; linarith [hrpow (abs_nonneg y) hyx])
  refine hmain.trans ?_
  gcongr; exacts [le_rfl, le_rfl, by rw [Real.norm_eq_abs]; exact abs_abs_sub_abs_le_abs_sub x y]

/-- Composition of `IsPengLocalLip` with `x ↦ |f x| ^ p` (`1 ≤ p`). -/
theorem IsPengLocalLip.abs_rpow {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengLocalLip f) {p : ℝ} (hp : 1 ≤ p) : IsPengLocalLip (fun x ↦ |f x| ^ p) :=
  (isPengLocalLip_abs_rpow hp).comp hf

/-- For every `p ≥ 0`, `x ↦ (max |x| 1) ^ p` belongs to `IsPengLocalLip` (without requiring
`1 ≤ p`, avoiding the singularity of `|x| ^ p` at `0` when `0 < p < 1`). -/
theorem isPengLocalLip_max_abs_one_rpow {p : ℝ} (hp : 0 ≤ p) :
    IsPengLocalLip (fun x : ℝ ↦ (Max.max |x| 1) ^ p) := by
  rcases le_or_gt 1 p with hp1 | hp1
  · have hcomp :
        (fun x : ℝ ↦ (Max.max |x| 1) ^ p) = fun x : ℝ ↦ |Max.max |x| 1| ^ p := by
      ext x
      rw [abs_of_nonneg (zero_le_one.trans (le_max_right |x| 1))]
    rw [hcomp]
    exact (isPengLocalLip_abs_rpow hp1).comp (isPengLocalLip_id.abs.max (isPengLocalLip_const 1))
  · refine IsPengLocalLip.of_bound (C := p) (m := 0) fun x y ↦ ?_
    have haux : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ^ p - a ^ p ≤ p * (b - a) := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hab_lt
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le (zero_lt_one.trans_le ha) ht.1).ne')
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans (zero_lt_one.trans_le ha) ht.1).ne')
      rw [eq_div_iff (sub_pos.mpr hab_lt).ne'] at hslope; rw [← hslope]
      have hc1 : 1 ≤ c := ha.trans hc.1.le
      have hcp : c ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (sub_nonpos.mpr hp1.le)
      calc p * c ^ (p - 1) * (b - a) ≤ p * 1 * (b - a) := by gcongr
        _ = p * (b - a) := by ring
    have hlip_max : |max |x| 1 - max |y| 1| ≤ |x - y| := by
      have h1 : |max |x| 1 - max |y| 1| ≤ |(|x| - |y|)| := by
        rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (|x| - |y|), neg_le_abs (|x| - |y|)]
      exact h1.trans (abs_abs_sub_abs_le_abs_sub x y)
    have hdiff : |(max |x| 1) ^ p - (max |y| 1) ^ p| ≤ p * |max |x| 1 - max |y| 1| := by
      rcases le_total (max |x| 1) (max |y| 1) with hxy | hyx
      · rw [abs_sub_comm ((max |x| 1) ^ p) _,
          abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) hxy hp)),
          abs_sub_comm (max |x| 1) _, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact haux (le_max_right _ _) hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) hyx hp)),
          abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact haux (le_max_right _ _) hyx
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 0 + ‖y‖ ^ 0 := by simp
    calc |(max |x| 1) ^ p - (max |y| 1) ^ p|
        ≤ p * |max |x| 1 - max |y| 1| := hdiff
      _ ≤ p * |x - y| := by gcongr
      _ = p * 1 * ‖x - y‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ p * (1 + ‖x‖ ^ 0 + ‖y‖ ^ 0) * ‖x - y‖ := by gcongr

/-- Composition of `IsPengLocalLip` with `x ↦ (max |f x| 1) ^ p` (`0 ≤ p`). -/
theorem IsPengLocalLip.max_abs_one_rpow {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengLocalLip f) {p : ℝ} (hp : 0 ≤ p) :
    IsPengLocalLip (fun x ↦ (Max.max |f x| 1) ^ p) :=
  (isPengLocalLip_max_abs_one_rpow hp).comp hf

/-- Composition of a bounded Lipschitz function `φ : (Fin n → ℝ) → ℝ` with `IsPengLocalLip`
coordinates `g : Fin n → E → ℝ` belongs to `IsPengLocalLip` and is uniformly bounded. -/
theorem IsPengBoundedLip.comp_pi_localLip {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsPengBoundedLip φ) {g : Fin n → E → ℝ}
    (hg : ∀ i, IsPengLocalLip (g i)) :
    IsPengLocalLip (fun x ↦ φ (fun i ↦ g i x)) ∧ ∃ M > 0, ∀ x : E, |φ (fun i ↦ g i x)| ≤ M :=
  ⟨hφ.isPengLocalLip.comp_pi hg, let ⟨C, hC, hbdd, _⟩ := hφ; ⟨C, hC, fun _ ↦ hbdd _⟩⟩

/-- Composition of `IsPengBoundedLip` with `Fin n → E → ℝ` coordinates in `IsPengBoundedLip`
remains in `IsPengBoundedLip`. -/
theorem IsPengBoundedLip.comp_pi_boundedLip {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsPengBoundedLip φ) {g : Fin n → E → ℝ}
    (hg : ∀ i, IsPengBoundedLip (g i)) :
    IsPengBoundedLip (fun x ↦ φ (fun i ↦ g i x)) := by
  choose C_g hC_g _ hl_g using hg
  let K : ℝ≥0 := ⟨∑ i : Fin n, C_g i, Finset.sum_nonneg fun i _ ↦ (hC_g i).le⟩
  have hlip : LipschitzWith K (fun x (i : Fin n) ↦ g i x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
    have hi : C_g i ≤ (K : ℝ) := Finset.single_le_sum (fun j _ ↦ (hC_g j).le) (Finset.mem_univ i)
    rw [dist_eq_norm]
    exact (hl_g i x y).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg (x - y)))
  exact hφ.comp_lipschitzWith hlip

/-- Closure of `IsPengBoundedLip` under pointwise negation. -/
theorem IsPengBoundedLip.neg {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengBoundedLip f) : IsPengBoundedLip (fun x ↦ -f x) := by
  rcases hf with ⟨C, hC, hb, hl⟩
  exact ⟨C, hC, fun x ↦ by simpa only [abs_neg] using hb x,
    fun x y ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hl x y⟩

/-- Closure of `IsPengBoundedLip` under pointwise addition. -/
theorem IsPengBoundedLip.add {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengBoundedLip f) (hg : IsPengBoundedLip g) : IsPengBoundedLip (fun x ↦ f x + g x) := by
  rcases hf with ⟨C₁, _, hb₁, hl₁⟩; rcases hg with ⟨C₂, _, hb₂, hl₂⟩
  refine ⟨C₁ + C₂, by positivity, fun x ↦ (abs_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x)),
    fun x y ↦ ?_⟩
  calc |f x + g x - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
        simpa only [sub_add_sub_comm] using abs_add_le (f x - f y) (g x - g y)
    _ ≤ C₁ * ‖x - y‖ + C₂ * ‖x - y‖ := add_le_add (hl₁ x y) (hl₂ x y)
    _ = (C₁ + C₂) * ‖x - y‖ := by ring

/-- Closure of `IsPengBoundedLip` under pointwise subtraction. -/
theorem IsPengBoundedLip.sub {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengBoundedLip f) (hg : IsPengBoundedLip g) : IsPengBoundedLip (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `IsPengBoundedLip` under scalar multiplication. -/
theorem IsPengBoundedLip.smul {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (c : ℝ) (hf : IsPengBoundedLip f) : IsPengBoundedLip (fun x ↦ c * f x) := by
  rcases hf with ⟨C, hC, hb, hl⟩
  refine ⟨(|c| + 1) * C, by positivity,
    fun x ↦ by rw [abs_mul]; exact mul_le_mul (by linarith) (hb x) (abs_nonneg _) (by positivity),
    fun x y ↦ ?_⟩
  calc |c * f x - c * f y| = |c| * |f x - f y| := by rw [← mul_sub, abs_mul]
    _ ≤ (|c| + 1) * (C * ‖x - y‖) :=
        mul_le_mul (by linarith) (hl x y) (abs_nonneg _) (by positivity)
    _ = (|c| + 1) * C * ‖x - y‖ := by ring

/-- Closure of `IsPengBoundedLip` under pointwise multiplication. -/
theorem IsPengBoundedLip.mul {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengBoundedLip f) (hg : IsPengBoundedLip g) : IsPengBoundedLip (fun x ↦ f x * g x) := by
  rcases hf with ⟨C₁, hC₁, hb₁, hl₁⟩; rcases hg with ⟨C₂, hC₂, hb₂, hl₂⟩
  refine ⟨2 * C₁ * C₂, by positivity, fun x ↦ by
      rw [abs_mul]; exact (mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) hC₁.le).trans (by nlinarith),
    fun x y ↦ ?_⟩
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ C₁ * (C₂ * ‖x - y‖) + C₁ * ‖x - y‖ * C₂ := by
      gcongr; exacts [hb₁ x, hl₂ x y, hl₁ x y, hb₂ y]
    _ = 2 * C₁ * C₂ * ‖x - y‖ := by ring

/-- Closure of `IsPengBoundedLip` under natural-number powers. -/
theorem IsPengBoundedLip.pow {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengBoundedLip f) (k : ℕ) : IsPengBoundedLip (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isPengBoundedLip_const 1
  | succ k ih => simpa only [pow_succ'] using hf.mul ih

/-- Closure of `IsPengBoundedLip` under pointwise absolute value. -/
theorem IsPengBoundedLip.abs {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengBoundedLip f) : IsPengBoundedLip (fun x ↦ |f x|) := by
  rcases hf with ⟨C, hC, hb, hl⟩
  exact ⟨C, hC, fun x ↦ by simpa only [abs_abs] using hb x,
    fun x y ↦ (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans (hl x y)⟩

/-- Closure of `IsPengBoundedLip` under pointwise maximum. -/
theorem IsPengBoundedLip.max {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengBoundedLip f) (hg : IsPengBoundedLip g) :
    IsPengBoundedLip (fun x ↦ Max.max (f x) (g x)) := by
  have hfun :
      (fun x ↦ Max.max (f x) (g x)) = fun x ↦ (1 / 2 : ℝ) * (f x + g x + |f x - g x|) := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hfun]; exact ((hf.add hg).add (hf.sub hg).abs).smul (1 / 2)

/-- Closure of `IsPengBoundedLip` under pointwise minimum. -/
theorem IsPengBoundedLip.min {E : Type*} [SeminormedAddCommGroup E] {f g : E → ℝ}
    (hf : IsPengBoundedLip f) (hg : IsPengBoundedLip g) :
    IsPengBoundedLip (fun x ↦ Min.min (f x) (g x)) := by
  have hfun : (fun x ↦ Min.min (f x) (g x)) = fun x ↦ -Max.max (-f x) (-g x) := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hfun]; exact (hf.neg.max hg.neg).neg

/-- Postcomposition of `Real.exp` with any `IsPengBoundedLip` function belongs to
`IsPengBoundedLip`. -/
theorem IsPengBoundedLip.exp {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : IsPengBoundedLip f) : IsPengBoundedLip (fun x ↦ Real.exp (f x)) := by
  rcases hf with ⟨C, _, hb, hl⟩
  refine ⟨Real.exp C * (C + 1), by positivity, fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hb x))).trans
        (le_mul_of_one_le_right (Real.exp_pos C).le (by linarith)),
    fun x y ↦ ?_⟩
  have hexp : ∀ u v : ℝ, u ≤ v → |u| ≤ C → |v| ≤ C →
      Real.exp v - Real.exp u ≤ Real.exp C * (v - u) := fun u v huv _ hv ↦ by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv_lt
      Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
    rw [eq_div_iff (sub_pos.mpr huv_lt).ne'] at hslope; rw [← hslope]
    have hcC : c ≤ C := hc.2.le.trans (le_trans (le_abs_self v) hv)
    gcongr
  have hexp_abs : |Real.exp (f x) - Real.exp (f y)| ≤ Real.exp C * |f x - f y| := by
    rcases le_total (f x) (f y) with hxy | hyx
    · rw [abs_sub_comm (Real.exp (f x)) _,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
        abs_sub_comm (f x) (f y), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hexp (f x) (f y) hxy (hb x) (hb y)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hexp (f y) (f x) hyx (hb y) (hb x)
  calc |Real.exp (f x) - Real.exp (f y)| ≤ Real.exp C * |f x - f y| := hexp_abs
    _ ≤ Real.exp C * (C * ‖x - y‖) := by gcongr; exact hl x y
    _ ≤ Real.exp C * (C + 1) * ‖x - y‖ := by
      have : C * ‖x - y‖ ≤ (C + 1) * ‖x - y‖ := by gcongr; linarith
      nlinarith [(Real.exp_pos C).le]

/-- Clamping `x ↦ max (-c) (min x c)` belongs to `IsPengBoundedLip` for every `c : ℝ`. -/
theorem isPengBoundedLip_clamp (c : ℝ) : IsPengBoundedLip (fun x : ℝ ↦ max (-c) (min x c)) := by
  refine ⟨|c| + 1, by positivity, fun x ↦ abs_le.mpr
      ⟨(by linarith [le_abs_self c] : -(|c| + 1) ≤ -c).trans (le_max_left _ _),
        max_le (by linarith [neg_le_abs c])
          ((min_le_right x c).trans (by linarith [le_abs_self c]))⟩,
    fun x y ↦ ?_⟩
  have h1 : |min x c - min y c| ≤ |x - y| := by
    rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have h2 : |max (-c) (min x c) - max (-c) (min y c)| ≤ |min x c - min y c| := by
    rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (min x c - min y c), neg_le_abs (min x c - min y c)]
  rw [Real.norm_eq_abs]
  exact (h2.trans h1).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg c]))

/-- Clamped exponential cutoff `x ↦ Real.exp (t * max (-ε) (min x ε))` belongs to
`IsPengBoundedLip` for all `t ε : ℝ`. -/
theorem isPengBoundedLip_exp_mul_clamp (t ε : ℝ) :
    IsPengBoundedLip (fun x : ℝ ↦ Real.exp (t * max (-ε) (min x ε))) :=
  ((isPengBoundedLip_clamp ε).smul t).exp

/-- Continuous piecewise-linear radial cutoff `g : ℝ → [0, 1]` satisfying `g x = 1` for
`|x| ≤ μ` and `g x = 0` for `|x| ≥ 1`. -/
noncomputable def pengRadialCutoff (μ x : ℝ) : ℝ := max 0 (min 1 ((1 - |x|) / (1 - μ)))

/-- Function-level unfolding of `pengRadialCutoff μ`. -/
theorem pengRadialCutoff_def (μ : ℝ) :
    pengRadialCutoff μ = fun x ↦ max 0 (min 1 ((1 - |x|) / (1 - μ))) := by rfl

/-- Pointwise evaluation of `pengRadialCutoff μ x`. -/
@[simp, grind =] theorem pengRadialCutoff_apply (μ x : ℝ) :
    pengRadialCutoff μ x = max 0 (min 1 ((1 - |x|) / (1 - μ))) := by rfl

/-- Symmetry of `pengRadialCutoff μ` (`pengRadialCutoff μ (-x) = pengRadialCutoff μ x`). -/
theorem pengRadialCutoff_neg (μ x : ℝ) : pengRadialCutoff μ (-x) = pengRadialCutoff μ x := by
  simp only [pengRadialCutoff_apply, abs_neg]

/-- Nonnegativity `0 ≤ pengRadialCutoff μ x`. -/
theorem pengRadialCutoff_nonneg (μ x : ℝ) : 0 ≤ pengRadialCutoff μ x := le_max_left _ _

/-- Upper bound `pengRadialCutoff μ x ≤ 1`. -/
theorem pengRadialCutoff_le_one (μ x : ℝ) : pengRadialCutoff μ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `pengRadialCutoff μ x = 1` whenever `|x| ≤ μ < 1`. -/
theorem pengRadialCutoff_eq_one {μ x : ℝ} (hμ : μ < 1) (hx : |x| ≤ μ) :
    pengRadialCutoff μ x = 1 := by
  rw [pengRadialCutoff_apply, min_eq_left ((one_le_div (sub_pos.mpr hμ)).mpr (by linarith)),
    max_eq_right zero_le_one]

/-- `pengRadialCutoff μ x = 0` whenever `μ < 1 ≤ |x|`. -/
theorem pengRadialCutoff_eq_zero {μ x : ℝ} (hμ : μ < 1) (hx : 1 ≤ |x|) :
    pengRadialCutoff μ x = 0 := by
  rw [pengRadialCutoff_apply]
  have hle : (1 - |x|) / (1 - μ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hμ).le
  exact max_eq_left ((min_le_right _ _).trans hle)

/-- Antitonicity of `pengRadialCutoff μ` on absolute values: `|x| ≤ |y|` implies
`pengRadialCutoff μ y ≤ pengRadialCutoff μ x` when `μ < 1`. -/
theorem pengRadialCutoff_anti_abs {μ x y : ℝ} (hμ : μ < 1) (hxy : |x| ≤ |y|) :
    pengRadialCutoff μ y ≤ pengRadialCutoff μ x := by
  rw [pengRadialCutoff_apply, pengRadialCutoff_apply]
  exact max_le_max le_rfl
    (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hμ).le))

private lemma lipschitzWith_max_zero_min_one_linear (a b : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun x : ℝ ↦ max 0 (min 1 (a * |x| + b))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h0 : |max 0 (min 1 (a * |x| + b)) - max 0 (min 1 (a * |y| + b))| ≤
      |min 1 (a * |x| + b) - min 1 (a * |y| + b)| := by
    rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (min 1 (a * |x| + b) - min 1 (a * |y| + b)),
        neg_le_abs (min 1 (a * |x| + b) - min 1 (a * |y| + b))]
  have h1 : |min 1 (a * |x| + b) - min 1 (a * |y| + b)| ≤ |(a * |x| + b) - (a * |y| + b)| := by
    rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self ((a * |x| + b) - (a * |y| + b)),
        neg_le_abs ((a * |x| + b) - (a * |y| + b))]
  have h2 : |(a * |x| + b) - (a * |y| + b)| = |a| * |(|x| - |y|)| := by
    rw [show (a * |x| + b) - (a * |y| + b) = a * (|x| - |y|) by ring, abs_mul]
  calc |max 0 (min 1 (a * |x| + b)) - max 0 (min 1 (a * |y| + b))|
      ≤ |a| * |(|x| - |y|)| := (h0.trans h1).trans_eq h2
    _ ≤ |a| * |x - y| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg a)

/-- `pengRadialCutoff μ` belongs to `IsPengBoundedLip` for every `μ : ℝ`. -/
theorem isPengBoundedLip_pengRadialCutoff (μ : ℝ) :
    IsPengBoundedLip (pengRadialCutoff μ) := by
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |pengRadialCutoff μ x|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [abs_of_nonneg (pengRadialCutoff_nonneg μ x)]
    exact pengRadialCutoff_le_one μ x
  have hlip : ∃ K : ℝ≥0, LipschitzWith K (pengRadialCutoff μ) := by
    refine ⟨⟨|-(1 - μ)⁻¹|, abs_nonneg _⟩, ?_⟩
    have heq : pengRadialCutoff μ =
        fun x : ℝ ↦ max 0 (min 1 (-(1 - μ)⁻¹ * |x| + (1 - μ)⁻¹)) := by
      ext x; rw [pengRadialCutoff_apply]; congr 2; ring
    rw [heq]; exact lipschitzWith_max_zero_min_one_linear (-(1 - μ)⁻¹) (1 - μ)⁻¹
  exact isPengBoundedLip_iff_bddAbove_lipschitzWith.mpr ⟨hbdd, hlip⟩

/-- For `μ < 1`, `pengRadialCutoff μ` is globally `(1 - μ)⁻¹`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_pengRadialCutoff {μ : ℝ} (hμ : μ < 1) :
    LipschitzWith ⟨(1 - μ)⁻¹, (inv_pos.mpr (sub_pos.mpr hμ)).le⟩ (pengRadialCutoff μ) := by
  have hnn : 0 ≤ (1 - μ)⁻¹ := (inv_pos.mpr (sub_pos.mpr hμ)).le
  have heq : pengRadialCutoff μ =
      fun x : ℝ ↦ max 0 (min 1 (-(1 - μ)⁻¹ * |x| + (1 - μ)⁻¹)) := by
    ext x; rw [pengRadialCutoff_apply]; congr 2; ring
  have hK : (⟨|-(1 - μ)⁻¹|, abs_nonneg _⟩ : ℝ≥0) = ⟨(1 - μ)⁻¹, hnn⟩ := by
    ext; exact (abs_neg _).trans (abs_of_nonneg hnn)
  rw [heq, ← hK]
  exact lipschitzWith_max_zero_min_one_linear (-(1 - μ)⁻¹) (1 - μ)⁻¹

/-- Pointwise indicator sandwich bounds for `pengRadialCutoff μ (X ω)` and
`1 - pengRadialCutoff μ (X ω)` (`μ < 1`). -/
theorem pengRadialCutoff_indicator_bounds {Ω : Type*} {μ : ℝ} (hμ : μ < 1) (X : Ω → ℝ)
    (ω : Ω) :
    Set.indicator {ω' | |X ω'| ≤ μ} 1 ω ≤ pengRadialCutoff μ (X ω) ∧
    pengRadialCutoff μ (X ω) ≤ Set.indicator {ω' | |X ω'| < 1} 1 ω ∧
    Set.indicator {ω' | |X ω'| < 1} (1 : Ω → ℝ) ω ≤ Set.indicator {ω' | |X ω'| ≤ 1} 1 ω ∧
    Set.indicator {ω' | 1 ≤ |X ω'|} 1 ω ≤ 1 - pengRadialCutoff μ (X ω) ∧
    1 - pengRadialCutoff μ (X ω) ≤ Set.indicator {ω' | μ < |X ω'|} 1 ω := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : |X ω| ≤ μ
    · rw [Set.indicator_of_mem h, Pi.one_apply, pengRadialCutoff_eq_one hμ h]
    · rw [Set.indicator_of_notMem h]; exact pengRadialCutoff_nonneg μ (X ω)
  · by_cases h : |X ω| < 1
    · rw [Set.indicator_of_mem h, Pi.one_apply]; exact pengRadialCutoff_le_one μ (X ω)
    · rw [Set.indicator_of_notMem h, pengRadialCutoff_eq_zero hμ (not_lt.mp h)]
  · by_cases h : |X ω| < 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.le]
    · rw [Set.indicator_of_notMem h]
      by_cases hle : |X ω| ≤ 1
      · rw [Set.indicator_of_mem hle, Pi.one_apply]; exact zero_le_one
      · rw [Set.indicator_of_notMem hle]
  · by_cases h : 1 ≤ |X ω|
    · rw [Set.indicator_of_mem h, Pi.one_apply, pengRadialCutoff_eq_zero hμ h, sub_zero]
    · rw [Set.indicator_of_notMem h, sub_nonneg]; exact pengRadialCutoff_le_one μ (X ω)
  · by_cases h : μ < |X ω|
    · rw [Set.indicator_of_mem h, Pi.one_apply, sub_le_self_iff]
      exact pengRadialCutoff_nonneg μ (X ω)
    · rw [Set.indicator_of_notMem h, pengRadialCutoff_eq_one hμ (not_lt.mp h), sub_self]

/-- Continuous piecewise-linear annulus cutoff `g_ann : ℝ → [0, 1]` satisfying `g_ann y = 1` for
`r ≤ |y| ≤ 1` and `g_ann y = 0` for `|y| ≤ μ * r` or `|y| ≥ 1 + μ`. -/
noncomputable def radialAnnulusCutoff (μ r y : ℝ) : ℝ :=
  min (max 0 (min 1 ((|y| - μ * r) / (r - μ * r))))
    (max 0 (min 1 ((1 + μ - |y|) / μ)))

/-- Function-level unfolding of `radialAnnulusCutoff μ r`. -/
theorem radialAnnulusCutoff_def (μ r : ℝ) :
    radialAnnulusCutoff μ r = fun y ↦
      min (max 0 (min 1 ((|y| - μ * r) / (r - μ * r))))
        (max 0 (min 1 ((1 + μ - |y|) / μ))) := by rfl

/-- Pointwise evaluation of `radialAnnulusCutoff μ r y`. -/
@[simp, grind =] theorem radialAnnulusCutoff_apply (μ r y : ℝ) :
    radialAnnulusCutoff μ r y =
      min (max 0 (min 1 ((|y| - μ * r) / (r - μ * r))))
        (max 0 (min 1 ((1 + μ - |y|) / μ))) := by rfl

/-- Nonnegativity `0 ≤ radialAnnulusCutoff μ r y`. -/
theorem radialAnnulusCutoff_nonneg (μ r y : ℝ) : 0 ≤ radialAnnulusCutoff μ r y :=
  le_min (le_max_left _ _) (le_max_left _ _)

/-- Upper bound `radialAnnulusCutoff μ r y ≤ 1`. -/
theorem radialAnnulusCutoff_le_one (μ r y : ℝ) : radialAnnulusCutoff μ r y ≤ 1 :=
  (min_le_left _ _).trans (max_le zero_le_one (min_le_left _ _))

/-- `radialAnnulusCutoff μ r y = 1` whenever `0 < r ≤ 1`, `0 < μ < 1`, and `r ≤ |y| ≤ 1`. -/
theorem radialAnnulusCutoff_eq_one {μ r y : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hr0 : 0 < r)
    (hlo : r ≤ |y|) (hhi : |y| ≤ 1) : radialAnnulusCutoff μ r y = 1 := by
  have hden1 : 0 < r - μ * r := by nlinarith
  have h1 : max 0 (min 1 ((|y| - μ * r) / (r - μ * r))) = 1 := by
    rw [min_eq_left ((one_le_div hden1).mpr (by linarith)), max_eq_right zero_le_one]
  have h2 : max 0 (min 1 ((1 + μ - |y|) / μ)) = 1 := by
    rw [min_eq_left ((one_le_div hμ0).mpr (by linarith)), max_eq_right zero_le_one]
  rw [radialAnnulusCutoff_apply, h1, h2, min_self]

/-- `radialAnnulusCutoff μ r y = 0` whenever `|y| ≤ μ * r` or `1 + μ ≤ |y|`
(`0 < μ < 1`, `0 < r`). -/
theorem radialAnnulusCutoff_eq_zero {μ r y : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hr0 : 0 < r)
    (hy : |y| ≤ μ * r ∨ 1 + μ ≤ |y|) : radialAnnulusCutoff μ r y = 0 := by
  rw [radialAnnulusCutoff_apply]
  rcases hy with hlo | hhi
  · have hden1 : 0 < r - μ * r := by nlinarith
    have hL0 : max 0 (min 1 ((|y| - μ * r) / (r - μ * r))) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hden1.le))
    rw [hL0, min_eq_left (le_max_left _ _)]
  · have hR0 : max 0 (min 1 ((1 + μ - |y|) / μ)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ0.le))
    rw [hR0, min_eq_right (le_max_left _ _)]

/-- `radialAnnulusCutoff μ r` belongs to `IsPengBoundedLip` for all `μ r : ℝ`. -/
theorem isPengBoundedLip_radialAnnulusCutoff (μ r : ℝ) :
    IsPengBoundedLip (radialAnnulusCutoff μ r) := by
  let L : ℝ → ℝ := fun y ↦ max 0 (min 1 ((|y| - μ * r) / (r - μ * r)))
  let R : ℝ → ℝ := fun y ↦ max 0 (min 1 ((1 + μ - |y|) / μ))
  have hL : IsPengBoundedLip L := by
    have hbL : BddAbove (Set.range fun y : ℝ ↦ |L y|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
      exact max_le zero_le_one (min_le_left _ _)
    have hlL : ∃ K : ℝ≥0, LipschitzWith K L := by
      refine ⟨⟨|(r - μ * r)⁻¹|, abs_nonneg _⟩, ?_⟩
      have heq : L = fun y ↦ max 0 (min 1 ((r - μ * r)⁻¹ * |y| + (-(μ * r) * (r - μ * r)⁻¹))) := by
        ext y; dsimp only [L]; congr 2; ring
      rw [heq]; exact lipschitzWith_max_zero_min_one_linear (r - μ * r)⁻¹ (-(μ * r) * (r - μ * r)⁻¹)
    exact isPengBoundedLip_iff_bddAbove_lipschitzWith.mpr ⟨hbL, hlL⟩
  have hR : IsPengBoundedLip R := by
    have hbR : BddAbove (Set.range fun y : ℝ ↦ |R y|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
      exact max_le zero_le_one (min_le_left _ _)
    have hlR : ∃ K : ℝ≥0, LipschitzWith K R := by
      refine ⟨⟨|-μ⁻¹|, abs_nonneg _⟩, ?_⟩
      have heq : R = fun y ↦ max 0 (min 1 (-μ⁻¹ * |y| + (1 + μ) * μ⁻¹)) := by
        ext y; dsimp only [R]; congr 2; ring
      rw [heq]; exact lipschitzWith_max_zero_min_one_linear (-μ⁻¹) ((1 + μ) * μ⁻¹)
    exact isPengBoundedLip_iff_bddAbove_lipschitzWith.mpr ⟨hbR, hlR⟩
  simpa only [radialAnnulusCutoff_def] using hL.min hR

/-- Pointwise indicator sandwich bounds for `radialAnnulusCutoff μ r (X ω)`
(`0 < μ < 1`, `0 < r`). -/
theorem radialAnnulusCutoff_indicator_bounds {Ω : Type*} {μ r : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hr0 : 0 < r) (X : Ω → ℝ) (ω : Ω) :
    Set.indicator {ω' | r ≤ |X ω'| ∧ |X ω'| ≤ 1} 1 ω ≤ radialAnnulusCutoff μ r (X ω) ∧
    radialAnnulusCutoff μ r (X ω) ≤
      Set.indicator {ω' | μ * r < |X ω'| ∧ |X ω'| < 1 + μ} 1 ω := by
  refine ⟨?_, ?_⟩
  · by_cases h : r ≤ |X ω| ∧ |X ω| ≤ 1
    · rw [Set.indicator_of_mem h, Pi.one_apply,
        radialAnnulusCutoff_eq_one hμ0 hμ1 hr0 h.1 h.2]
    · rw [Set.indicator_of_notMem h]; exact radialAnnulusCutoff_nonneg μ r (X ω)
  · by_cases h : μ * r < |X ω| ∧ |X ω| < 1 + μ
    · rw [Set.indicator_of_mem h, Pi.one_apply]; exact radialAnnulusCutoff_le_one μ r (X ω)
    · rw [Set.indicator_of_notMem h]
      rcases not_and_or.mp h with hlo | hhi
      · rw [radialAnnulusCutoff_eq_zero hμ0 hμ1 hr0 (Or.inl (not_lt.mp hlo))]
      · rw [radialAnnulusCutoff_eq_zero hμ0 hμ1 hr0 (Or.inr (not_lt.mp hhi))]

end AlgebraAndCutoffs

end ProbabilityTheory
