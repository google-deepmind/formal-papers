module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous Quasiconcave Functions, Shifted Power Means, and Supergradients

Reusable convex-analytic infrastructure on cones and finite-dimensional coordinate spaces `ι → ℝ`:

1. **Positively `1`-homogeneous quasiconcave functions on convex cones**: ray normalization upgrades
   `QuasiconcaveOn ℝ C f` to `ConcaveOn ℝ C f` under either strict positivity (`0 < f x` on `C`) or
   nonnegativity with cone-monotonicity (`f y ≤ f (x + y)` on `C`), with a `Fin 2 → ℝ` sharpness
   counterexample showing that nonnegativity alone does not suffice.
2. **Weighted and shifted power means of order `1 / r` (`r ≥ 1`)**: definitions, evaluation and
   scaling laws, coordinate/shift monotonicity, Minkowski concavity on `{q : ι → ℝ | ∀ i, 0 ≤ q i}`
   (and `1 ≤ r` necessity under two positive weights), and half-line fractional-power sharpness.
3. **Coordinate supergradients on `ι → ℝ`**: algebraic, affine, minimum, and monotone-composition
   chain rules for `Convex.IsSupergradientOn`, Fréchet-derivative bridge, shifted-power-mean
   supergradient `Convex.shiftedPowerMeanGrad`, and antitone support-projection level invariance.
4. **Concrete witnesses**: active positive and negative witnesses on `Fin 2 → ℝ` and `[0, ∞)`.

## Main declarations

* Cones: `Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos`,
  `Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_le_add`,
  `Convex.exists_quasiconcaveOn_pos_homog_nonneg_not_concaveOn`.
* Power means: `Convex.weightedPowerMean`, `Convex.weightedPowerMean_def`,
  `Convex.weightedPowerMean_apply`, `Convex.shiftedPowerMean`, `Convex.shiftedPowerMean_def`,
  `Convex.shiftedPowerMean_apply`, `Convex.shiftedPowerMean_zero_zero`,
  `Convex.weightedPowerMean_zero`, `Convex.weightedPowerMean_zero_weights`,
  `Convex.weightedPowerMean_const`, `Convex.shiftedPowerMean_const`,
  `Convex.shiftedPowerMean_zero_const`, `Convex.shiftedPowerMean_const_one_sub`,
  `Convex.weightedPowerMean_smul`, `Convex.weightedPowerMean_nonneg`,
  `Convex.shiftedPowerMean_nonneg`, `Convex.monotoneOn_weightedPowerMean`,
  `Convex.monotoneOn_shiftedPowerMean`, `Convex.shiftedPowerMean_mono_shift`,
  `Convex.concaveOn_weightedPowerMean`, `Convex.concaveOn_shiftedPowerMean`,
  `Convex.concaveOn_weightedPowerMean_iff`.
* Exponent sharpness: `Convex.concaveOn_rpow_div_iff`, `Convex.convexOn_rpow_div_iff`,
  `Convex.convexOn_and_concaveOn_rpow_div_iff`,
  `Convex.concaveOn_weightedPowerMean_and_affine_rpow_three_iff`.
* Supergradients: `Convex.IsSupergradientOn`, `Convex.isSupergradientOn_def`,
  `Convex.isSupergradientOn_iff`, `Convex.IsSupergradientOn.mono_set`,
  `Convex.IsSupergradientOn.congr`, `Convex.IsSupergradientOn.concaveOn`,
  `Convex.IsSupergradientOn.const`, `Convex.IsSupergradientOn.add`, `Convex.IsSupergradientOn.smul`,
  `Convex.IsSupergradientOn.affine`, `Convex.IsSupergradientOn.min_left`,
  `Convex.IsSupergradientOn.min_right`, `Convex.IsSupergradientOn.inf'`,
  `Convex.IsSupergradientOn.finset_min'`, `Convex.IsSupergradientOn.comp_monotone`,
  `HasFDerivAt.isSupergradientOn_of_concaveOn`, `Convex.shiftedPowerMeanGrad`,
  `Convex.shiftedPowerMeanGrad_def`, `Convex.shiftedPowerMeanGrad_apply`,
  `Convex.shiftedPowerMeanGrad_nonneg`, `Convex.isSupergradientOn_shiftedPowerMeanGrad`,
  `Convex.isSupergradientOn_shiftedPowerMeanGrad_of_pos`,
  `Convex.IsSupergradientOn.le_of_eq_on_support`,
  `Convex.IsSupergradientOn.eq_of_le_of_eq_on_support`,
  `Convex.IsSupergradientOn.eq_of_antitoneOn_of_eq_on_support`.
* Witnesses: `Convex.concaveOn_weightedPowerMean_fin2_three_witness`,
  `Convex.not_concaveOn_weightedPowerMean_fin2_half`, `Convex.not_concaveOn_rpow_three_div_two`,
  `Convex.isSupergradientOn_shiftedPowerMeanGrad_fin2_witness`,
  `Convex.not_isSupergradientOn_weightedPowerMean_fin2_zero`,
  `Convex.antitoneOn_support_eq_fin2_witness`.

## References

* Lorenzo Lampariello, Simone Sagratella, Valerio Giuseppe Sasso, Vladimir Shikhman,
  *Scalarization via utility functions in multi-objective optimization*, arXiv:2401.13831 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Positively `1`-homogeneous quasiconcave functions on convex cones -/

section HomogeneousQuasiconcave

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma ray_norm_concave_step {C : Set E} {f : E → ℝ} (hf : QuasiconcaveOn ℝ C f)
    (hcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C)
    (hhom : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • x) = t * f x)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hfx : 0 < f x) (hfy : 0 < f y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • f x + b • f y ≤ f (a • x + b • y) := by
  let S : ℝ := a * f x + b * f y
  have hS : 0 < S := by positivity
  let x' : E := (f x)⁻¹ • x
  let y' : E := (f y)⁻¹ • y
  have hfx' : f x' = 1 := by rw [hhom hx (inv_pos.mpr hfx), inv_mul_cancel₀ hfx.ne']
  have hfy' : f y' = 1 := by rw [hhom hy (inv_pos.mpr hfy), inv_mul_cancel₀ hfy.ne']
  let α : ℝ := a * f x / S
  let β : ℝ := b * f y / S
  have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hS.ne']
  have h1 : α * (f x)⁻¹ = S⁻¹ * a := by
    have hfx_ne : f x ≠ 0 := hfx.ne'; have hS_ne : S ≠ 0 := hS.ne'; dsimp [α]; field_simp
  have h2 : β * (f y)⁻¹ = S⁻¹ * b := by
    have hfy_ne : f y ≠ 0 := hfy.ne'; have hS_ne : S ≠ 0 := hS.ne'; dsimp [β]; field_simp
  have hcomb : α • x' + β • y' = S⁻¹ • (a • x + b • y) := by
    rw [smul_smul, smul_smul, h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
  have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (hcone hx (inv_pos.mpr hfx))
    (hcone hy (inv_pos.mpr hfy)) (by positivity) (by positivity) hαβ
  rw [hfx', hfy', min_self, hcomb,
    hhom (hf.convex hx hy ha.le hb.le hab) (inv_pos.mpr hS)] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin hS.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at hmul
  simpa only [smul_eq_mul] using hmul

/-- On a convex cone `C` closed under positive scalar multiplication, every strictly positive,
positively `1`-homogeneous quasiconcave function `f : E → ℝ` is concave on `C`. -/
theorem concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos {C : Set E} {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ C f) (hcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C)
    (hhom : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • x) = t * f x)
    (hpos : ∀ x ∈ C, 0 < f x) : ConcaveOn ℝ C f := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp
    · exact ray_norm_concave_step hf hcone hhom hx hy (hpos x hx) (hpos y hy) ha' hb' hab

/-- On a convex cone `C` closed under positive scalar multiplication, every nonnegative,
cone-monotone (`f y ≤ f (x + y)`), positively `1`-homogeneous quasiconcave function `f : E → ℝ` is
concave on `C`. -/
theorem concaveOn_of_quasiconcaveOn_of_pos_homog_of_le_add {C : Set E} {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ C f) (hcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C)
    (hhom : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → f (t • x) = t * f x)
    (hnonneg : ∀ x ∈ C, 0 ≤ f x) (hmono : ∀ ⦃x y⦄, x ∈ C → y ∈ C → f y ≤ f (x + y)) :
    ConcaveOn ℝ C f := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp
    · rcases eq_or_lt_of_le (hnonneg x hx) with hfx0 | hfx
      · have hle := hmono (hcone hx ha') (hcone hy hb')
        rw [hhom hy hb'] at hle
        simpa only [smul_eq_mul, ← hfx0, mul_zero, zero_add] using hle
      · rcases eq_or_lt_of_le (hnonneg y hy) with hfy0 | hfy
        · have hle := hmono (hcone hy hb') (hcone hx ha')
          rw [hhom hx ha', add_comm (b • y) (a • x)] at hle
          simpa only [smul_eq_mul, ← hfy0, mul_zero, add_zero] using hle
        · exact ray_norm_concave_step hf hcone hhom hx hy hfx hfy ha' hb' hab

end HomogeneousQuasiconcave

/-- Sharpness of `Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos` and
`Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_le_add`: on the nonnegative quadrant of
`Fin 2 → ℝ`, `q ↦ if q 1 = 0 then q 0 else 0` is nonnegative, positively `1`-homogeneous, and
quasiconcave, yet fails to be concave. -/
theorem exists_quasiconcaveOn_pos_homog_nonneg_not_concaveOn :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      (∀ q ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i}, 0 ≤ f q) ∧
      (∀ ⦃q⦄, q ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} →
        ∀ ⦃t : ℝ⦄, 0 < t → f (t • q) = t * f q) ∧
      QuasiconcaveOn ℝ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} f ∧
      ¬ ConcaveOn ℝ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} f := by
  let C : Set (Fin 2 → ℝ) := {q | ∀ i, 0 ≤ q i}
  let f : (Fin 2 → ℝ) → ℝ := fun q ↦ if q 1 = 0 then q 0 else 0
  have hC : Convex ℝ C := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hnonneg : ∀ q ∈ C, 0 ≤ f q := fun q hq ↦ by
    dsimp [f]; split_ifs <;> [exact hq 0; exact le_rfl]
  refine ⟨f, hnonneg, ?_, ?_, ?_⟩
  · intro q _ t ht; dsimp [f]; simp only [mul_eq_zero, ht.ne', false_or]; split_ifs <;> ring
  · rw [quasiconcaveOn_iff_min_le]
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab; simp
      · by_cases hx1 : x 1 = 0
        · by_cases hy1 : y 1 = 0
          · simp only [f, hx1, hy1, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              mul_zero, add_zero]
            linarith [mul_le_mul_of_nonneg_left (min_le_left (x 0) (y 0)) ha,
              mul_le_mul_of_nonneg_left (min_le_right (x 0) (y 0)) hb,
              show a * min (x 0) (y 0) + b * min (x 0) (y 0) = min (x 0) (y 0) by
                linear_combination min (x 0) (y 0) * hab]
          · have hfy : f y = 0 := by simp [f, hy1]
            exact (min_le_right (f x) (f y)).trans (hfy.le.trans (hnonneg _ (hC hx hy ha hb hab)))
        · have hfx : f x = 0 := by simp [f, hx1]
          exact (min_le_left (f x) (f y)).trans (hfx.le.trans (hnonneg _ (hC hx hy ha hb hab)))
  · intro hconc
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    have hx : x ∈ C := fun i ↦ by fin_cases i <;> norm_num [x]
    have hy : y ∈ C := fun i ↦ by fin_cases i <;> norm_num [y]
    have hmid := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hfx : f x = 0 := by simp [f, x, h10]
    have hfy : f y = 2 := by simp [f, y, h10]
    have hfz : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 0 := by simp [f, x, y, h10]
    rw [hfx, hfy, hfz] at hmid
    norm_num [smul_eq_mul] at hmid

/-! ### 2. Weighted and shifted power means of order `1 / r` -/

section PowerMean

variable {ι : Type*} [Fintype ι]

/-- The weighted power mean `(∑ i, a i * (q i) ^ (1 / r)) ^ r` of order `1 / r` on `ι → ℝ`. -/
noncomputable def weightedPowerMean (r : ℝ) (a : ι → ℝ) (q : ι → ℝ) : ℝ :=
  (∑ i, a i * (q i) ^ (1 / r)) ^ r

/-- Definitional expansion of `Convex.weightedPowerMean`. -/
theorem weightedPowerMean_def (r : ℝ) (a q : ι → ℝ) :
    weightedPowerMean r a q = (∑ i, a i * (q i) ^ (1 / r)) ^ r := rfl

/-- Pointwise evaluation of `Convex.weightedPowerMean`. -/
@[simp, grind =]
theorem weightedPowerMean_apply (r : ℝ) (a q : ι → ℝ) :
    weightedPowerMean r a q = (∑ i, a i * (q i) ^ (1 / r)) ^ r := rfl

/-- The affine-shifted weighted power mean `(a₀ + ∑ i, a i * (q i + ε) ^ (1 / r)) ^ r` on
`ι → ℝ`. -/
noncomputable def shiftedPowerMean (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q : ι → ℝ) : ℝ :=
  (a₀ + ∑ i, a i * (q i + ε) ^ (1 / r)) ^ r

/-- Definitional expansion of `Convex.shiftedPowerMean`. -/
theorem shiftedPowerMean_def (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q : ι → ℝ) :
    shiftedPowerMean r a₀ a ε q = (a₀ + ∑ i, a i * (q i + ε) ^ (1 / r)) ^ r := rfl

/-- Pointwise evaluation of `Convex.shiftedPowerMean`. -/
@[simp, grind =]
theorem shiftedPowerMean_apply (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q : ι → ℝ) :
    shiftedPowerMean r a₀ a ε q = (a₀ + ∑ i, a i * (q i + ε) ^ (1 / r)) ^ r := rfl

/-- At zero intercept and zero coordinate shift, `Convex.shiftedPowerMean` reduces to
`Convex.weightedPowerMean`. -/
@[simp]
theorem shiftedPowerMean_zero_zero (r : ℝ) (a : ι → ℝ) :
    shiftedPowerMean r 0 a 0 = weightedPowerMean r a := by ext q; simp

/-- At the zero vector `0 : ι → ℝ`, `Convex.weightedPowerMean` vanishes whenever `r ≠ 0`. -/
theorem weightedPowerMean_zero (a : ι → ℝ) {r : ℝ} (hr : r ≠ 0) :
    weightedPowerMean r a 0 = 0 := by
  rw [weightedPowerMean_apply]
  have hsum : ∑ i, a i * (0 : ι → ℝ) i ^ (1 / r) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Pi.zero_apply, Real.zero_rpow (one_div_ne_zero hr), mul_zero]
  rw [hsum, Real.zero_rpow hr]

/-- With zero weights `0 : ι → ℝ`, `Convex.weightedPowerMean` vanishes whenever `r ≠ 0`. -/
theorem weightedPowerMean_zero_weights (q : ι → ℝ) {r : ℝ} (hr : r ≠ 0) :
    weightedPowerMean r 0 q = 0 := by rw [weightedPowerMean_apply]; simp [Real.zero_rpow hr]

/-- On a nonnegative constant vector `fun _ ↦ c` (`0 ≤ c`) with normalized weights `∑ i, a i = 1`
and `r ≠ 0`, `Convex.weightedPowerMean` evaluates to `c`. -/
theorem weightedPowerMean_const {r c : ℝ} {a : ι → ℝ} (ha : ∑ i, a i = 1) (hc : 0 ≤ c)
    (hr : r ≠ 0) : weightedPowerMean r a (fun _ ↦ c) = c := by
  rw [weightedPowerMean_apply, ← Finset.sum_mul, ha, one_mul, ← Real.rpow_mul hc,
    one_div_mul_cancel hr, Real.rpow_one]

/-- Closed-form evaluation of `Convex.shiftedPowerMean` on a constant vector `fun _ ↦ c`. -/
theorem shiftedPowerMean_const (r a₀ : ℝ) (a : ι → ℝ) (ε c : ℝ) :
    shiftedPowerMean r a₀ a ε (fun _ ↦ c) = (a₀ + (∑ i, a i) * (c + ε) ^ (1 / r)) ^ r := by
  rw [shiftedPowerMean_apply, ← Finset.sum_mul]

/-- With zero intercept `a₀ = 0`, normalized weights `∑ i, a i = 1`, `0 ≤ c + ε`, and `r ≠ 0`,
`Convex.shiftedPowerMean` on `fun _ ↦ c` evaluates to `c + ε`. -/
theorem shiftedPowerMean_zero_const {r ε c : ℝ} {a : ι → ℝ} (ha : ∑ i, a i = 1)
    (hc : 0 ≤ c + ε) (hr : r ≠ 0) : shiftedPowerMean r 0 a ε (fun _ ↦ c) = c + ε := by
  rw [shiftedPowerMean_const, ha, zero_add, one_mul, ← Real.rpow_mul hc,
    one_div_mul_cancel hr, Real.rpow_one]

/-- When `a₀ + ∑ i, a i = 1`, `Convex.shiftedPowerMean` at `fun _ ↦ 1 - ε` evaluates to `1`. -/
theorem shiftedPowerMean_const_one_sub (r : ℝ) {a₀ : ℝ} {a : ι → ℝ} (ε : ℝ)
    (ha : a₀ + ∑ i, a i = 1) : shiftedPowerMean r a₀ a ε (fun _ ↦ 1 - ε) = 1 := by
  rw [shiftedPowerMean_const, sub_add_cancel, Real.one_rpow, mul_one, ha, Real.one_rpow]

private lemma mul_rpow_of_nonneg_left {c s r : ℝ} (hc : 0 ≤ c) :
    (c * s) ^ r = c ^ r * s ^ r := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_cases hr : r = 0; · subst hr; simp
    · rw [zero_mul, Real.zero_rpow hr, zero_mul]
  · rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hc_pos hs_neg),
        Real.rpow_def_of_pos hc_pos, Real.rpow_def_of_neg hs_neg,
        Real.log_mul hc_pos.ne' hs_neg.ne, add_mul, Real.exp_add, mul_assoc]
    · by_cases hr : r = 0; · subst hr; simp
      · rw [mul_zero, Real.zero_rpow hr, mul_zero]
    · exact Real.mul_rpow hc_pos.le hs_pos.le

/-- Positive `1`-homogeneity of `Convex.weightedPowerMean` on the nonnegative orthant for `0 ≤ t`
and `0 < r`. -/
theorem weightedPowerMean_smul {r t : ℝ} (a : ι → ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t) (hr : 0 < r) :
    weightedPowerMean r a (t • q) = t * weightedPowerMean r a q := by
  rw [weightedPowerMean_apply, weightedPowerMean_apply]
  have hsum : ∑ i, a i * ((t • q) i) ^ (1 / r) = t ^ (1 / r) * ∑ i, a i * (q i) ^ (1 / r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht (hq i)]; ring
  rw [hsum, mul_rpow_of_nonneg_left (Real.rpow_nonneg ht _), ← Real.rpow_mul ht,
    one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Nonnegativity of `Convex.weightedPowerMean` for nonnegative weights on the nonnegative
orthant. -/
theorem weightedPowerMean_nonneg (r : ℝ) {a q : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i) : 0 ≤ weightedPowerMean r a q :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hq i) _)) r

/-- Nonnegativity of `Convex.shiftedPowerMean` for nonnegative parameters on the nonnegative
orthant. -/
theorem shiftedPowerMean_nonneg (r : ℝ) {a₀ ε : ℝ} {a q : ι → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (hε : 0 ≤ ε) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ shiftedPowerMean r a₀ a ε q :=
  Real.rpow_nonneg (add_nonneg ha₀ (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ha i) (Real.rpow_nonneg (add_nonneg (hq i) hε) _))) r

/-- Coordinatewise monotonicity of `Convex.weightedPowerMean` on `{q : ι → ℝ | ∀ i, 0 ≤ q i}` for
`0 < r` and nonnegative weights. -/
theorem monotoneOn_weightedPowerMean {r : ℝ} {a : ι → ℝ} (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) :
    MonotoneOn (weightedPowerMean r a) {q : ι → ℝ | ∀ i, 0 ≤ q i} := fun _ hq₁ _ _ hle ↦
  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hq₁ i) _))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hq₁ i) (hle i) (by positivity)) (ha i)) hr.le

/-- Coordinatewise monotonicity of `Convex.shiftedPowerMean` on `{q : ι → ℝ | ∀ i, 0 ≤ q i}` for
`0 < r` and nonnegative weights, intercept, and shift. -/
theorem monotoneOn_shiftedPowerMean {r a₀ ε : ℝ} {a : ι → ℝ} (hr : 0 < r) (ha₀ : 0 ≤ a₀)
    (ha : ∀ i, 0 ≤ a i) (hε : 0 ≤ ε) :
    MonotoneOn (shiftedPowerMean r a₀ a ε) {q : ι → ℝ | ∀ i, 0 ≤ q i} := fun _ hq₁ _ _ hle ↦
  Real.rpow_le_rpow (add_nonneg ha₀ (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (ha i) (Real.rpow_nonneg (add_nonneg (hq₁ i) hε) _)))
    (add_le_add_right (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg (hq₁ i) hε) (add_le_add_left (hle i) ε) (by positivity))
      (ha i)) a₀) hr.le

/-- Shift monotonicity of `Convex.shiftedPowerMean`: increasing `0 ≤ ε₁ ≤ ε₂` increases
`shiftedPowerMean r a₀ a ε q` on `{q : ι → ℝ | ∀ i, 0 ≤ q i}` for `0 < r`. -/
theorem shiftedPowerMean_mono_shift {r a₀ ε₁ ε₂ : ℝ} {a q : ι → ℝ}
    (hr : 0 < r) (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (hq : ∀ i, 0 ≤ q i)
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    shiftedPowerMean r a₀ a ε₁ q ≤ shiftedPowerMean r a₀ a ε₂ q :=
  Real.rpow_le_rpow (add_nonneg ha₀ (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (ha i) (Real.rpow_nonneg (add_nonneg (hq i) hε₁) _)))
    (add_le_add_right (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg (hq i) hε₁) (add_le_add_right hε (q i)) (by positivity))
      (ha i)) a₀) hr.le

/-- **Minkowski concavity of the weighted power mean**: for `1 ≤ r` and `∀ i, 0 ≤ a i`,
`Convex.weightedPowerMean r a` is concave on `{q : ι → ℝ | ∀ i, 0 ≤ q i}`. -/
theorem concaveOn_weightedPowerMean {r : ℝ} {a : ι → ℝ} (hr : 1 ≤ r) (ha : ∀ i, 0 ≤ a i) :
    ConcaveOn ℝ {q : ι → ℝ | ∀ i, 0 ≤ q i} (weightedPowerMean r a) := by
  let C : Set (ι → ℝ) := {q | ∀ i, 0 ≤ q i}
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 ≤ 1 / r := by positivity
  have hp1 : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
  have hC : Convex ℝ C := fun x hx y hy u v hu hv _ i ↦
    add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i))
  let g : (ι → ℝ) → ℝ := fun q ↦ ∑ i, a i * (q i) ^ (1 / r)
  have hg_nonneg : ∀ q ∈ C, 0 ≤ g q := fun q hq ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hq i) _)
  have hg_conc : ConcaveOn ℝ C g := ⟨hC, fun x hx y hy u v hu hv huv ↦
    calc u • g x + v • g y
        = ∑ i, a i * (u * (x i) ^ (1 / r) + v * (y i) ^ (1 / r)) := by
          simp only [g, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, a i * (u * x i + v * y i) ^ (1 / r) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((Real.concaveOn_rpow hp0 hp1).2 (hx i) (hy i) hu hv huv) (ha i)
      _ = g (u • x + v • y) := rfl⟩
  have hqc : QuasiconcaveOn ℝ C (weightedPowerMean r a) := by
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨hC, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hrpow := Real.rpow_le_rpow (le_min (hg_nonneg x hx) (hg_nonneg y hy))
      ((quasiconcaveOn_iff_min_le.mp hg_conc.quasiconcaveOn).2 hx hy hu hv huv) hr_pos.le
    rcases le_total (g x) (g y) with hxy | hyx
    · rw [min_eq_left hxy] at hrpow; exact (min_le_left _ _).trans hrpow
    · rw [min_eq_right hyx] at hrpow; exact (min_le_right _ _).trans hrpow
  exact concaveOn_of_quasiconcaveOn_of_pos_homog_of_le_add hqc
    (fun q hq t ht i ↦ mul_nonneg ht.le (hq i))
    (fun q hq t ht ↦ weightedPowerMean_smul a hq ht.le hr_pos)
    (fun q hq ↦ weightedPowerMean_nonneg r ha hq)
    (fun x y hx hy ↦ monotoneOn_weightedPowerMean hr_pos ha hy
      (fun i ↦ add_nonneg (hx i) (hy i)) (fun i ↦ le_add_of_nonneg_left (hx i)))

/-- **Concavity of the shifted weighted power mean**: for `1 ≤ r`, `0 ≤ a₀`, `∀ i, 0 ≤ a i`, and
`0 ≤ ε`, `Convex.shiftedPowerMean r a₀ a ε` is concave on `{q : ι → ℝ | ∀ i, 0 ≤ q i}`. -/
theorem concaveOn_shiftedPowerMean {r a₀ ε : ℝ} {a : ι → ℝ}
    (hr : 1 ≤ r) (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (hε : 0 ≤ ε) :
    ConcaveOn ℝ {q : ι → ℝ | ∀ i, 0 ≤ q i} (shiftedPowerMean r a₀ a ε) := by
  let C : Set (ι → ℝ) := {q | ∀ i, 0 ≤ q i}
  have hC : Convex ℝ C := fun x hx y hy u v hu hv _ i ↦
    add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i))
  let a' : Option ι → ℝ := fun o ↦ Option.elim o a₀ a
  have ha' : ∀ o : Option ι, 0 ≤ a' o := fun o ↦ Option.casesOn o ha₀ ha
  let Q : (ι → ℝ) → Option ι → ℝ := fun q o ↦ Option.elim o 1 (fun i ↦ q i + ε)
  have hQ_mem : ∀ {q}, q ∈ C → Q q ∈ {z : Option ι → ℝ | ∀ o, 0 ≤ z o} := by
    intro q hq o; cases o with | none => exact zero_le_one | some i => exact add_nonneg (hq i) hε
  have hQ_eq : ∀ q : ι → ℝ, weightedPowerMean r a' (Q q) = shiftedPowerMean r a₀ a ε q := fun q ↦ by
    simp [weightedPowerMean_apply, shiftedPowerMean_apply, a', Q, Fintype.sum_option]
  refine ⟨hC, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hQ_aff : Q (u • x + v • y) = u • Q x + v • Q y := by
    ext o; cases o with
    | none => simp only [Q, Option.elim_none, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    | some i =>
      simp only [Q, Option.elim_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ε * huv.symm
  have hstep := (concaveOn_weightedPowerMean hr ha').2 (hQ_mem hx) (hQ_mem hy) hu hv huv
  rwa [← hQ_aff, hQ_eq, hQ_eq, hQ_eq] at hstep

private lemma weightedPowerMean_scaledSingle {r : ℝ} (hr : 0 < r) (a : ι → ℝ) [DecidableEq ι]
    {i : ι} (hai : 0 < a i) :
    weightedPowerMean r a (fun k ↦ if k = i then (a i) ^ (-r) else 0) = 1 := by
  rw [weightedPowerMean_apply]
  have hsum : (∑ k, a k * (if k = i then (a i) ^ (-r) else 0) ^ (1 / r)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rw [← Real.rpow_mul hai.le, neg_mul, mul_one_div_cancel hr.ne',
        Real.rpow_neg hai.le, Real.rpow_one, mul_inv_cancel₀ hai.ne']
    · intro k _ hki; simp only [hki, ↓reduceIte, Real.zero_rpow (one_div_ne_zero hr.ne'), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.one_rpow]

/-- Exact exponent characterization of concavity of `Convex.weightedPowerMean`: when `0 < r`,
`∀ k, 0 ≤ a k`, and at least two distinct coordinates have strictly positive weights,
`weightedPowerMean r a` is concave on `{q : ι → ℝ | ∀ k, 0 ≤ q k}` if and only if `1 ≤ r`. -/
theorem concaveOn_weightedPowerMean_iff {r : ℝ} {a : ι → ℝ} (hr : 0 < r) (ha : ∀ k, 0 ≤ a k)
    (htwo : ∃ i j : ι, i ≠ j ∧ 0 < a i ∧ 0 < a j) :
    ConcaveOn ℝ {q : ι → ℝ | ∀ k, 0 ≤ q k} (weightedPowerMean r a) ↔ 1 ≤ r := by
  refine ⟨fun hconc ↦ ?_, fun hr1 ↦ concaveOn_weightedPowerMean hr1 ha⟩
  by_contra hlt; push Not at hlt; classical
  rcases htwo with ⟨i, j, hij, hai, haj⟩
  let C : Set (ι → ℝ) := {q | ∀ k, 0 ≤ q k}
  let x : ι → ℝ := fun k ↦ if k = i then (a i) ^ (-r) else 0
  let y : ι → ℝ := fun k ↦ if k = j then (a j) ^ (-r) else 0
  have hx : x ∈ C := fun k ↦ by dsimp [x]; split_ifs <;> [exact Real.rpow_nonneg hai.le _; rfl]
  have hy : y ∈ C := fun k ↦ by dsimp [y]; split_ifs <;> [exact Real.rpow_nonneg haj.le _; rfl]
  have hterm_scale : ∀ {w : ℝ}, 0 < w →
      w * ((1 / 2 : ℝ) * w ^ (-r)) ^ (1 / r) = (1 / 2 : ℝ) ^ (1 / r) := by
    intro w hw
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hw.le _), ← Real.rpow_mul hw.le, neg_mul,
      mul_one_div_cancel hr.ne', Real.rpow_neg hw.le, Real.rpow_one, ← mul_assoc, mul_comm w,
      mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
  have hmid_val : weightedPowerMean r a ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (2 : ℝ) ^ (r - 1) := by
    rw [weightedPowerMean_apply]
    have hsum : ∑ k, a k * (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) k) ^ (1 / r) =
        2 * (1 / 2 : ℝ) ^ (1 / r) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)), Finset.sum_pair hij]
      · have hxi : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i = (1 / 2 : ℝ) * (a i) ^ (-r) := by
          simp [x, y, hij]
        have hyj : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) j = (1 / 2 : ℝ) * (a j) ^ (-r) := by
          simp [x, y, hij.symm]
        rw [hxi, hyj, hterm_scale hai, hterm_scale haj, two_mul]
      · intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hxk : (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) k) = 0 := by simp [x, y, hk.1, hk.2]
        rw [hxk, Real.zero_rpow (one_div_ne_zero hr.ne'), mul_zero]
    rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne', Real.rpow_one,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hmid := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [weightedPowerMean_scaledSingle hr a hai, weightedPowerMean_scaledSingle hr a haj,
    hmid_val] at hmid
  have hpow_lt : (2 : ℝ) ^ (r - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_lt_zero.mpr hlt)
  norm_num [smul_eq_mul] at hmid; linarith

end PowerMean

/-! ### 3. Fractional-power exponent sharpness on `[0, ∞)` -/

section ExponentSharpness

/-- For `0 < r` and `0 < s`, `t ↦ t ^ (s / r)` is concave on `[0, ∞)` if and only if `s ≤ r`. -/
theorem concaveOn_rpow_div_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (s / r)) ↔ s ≤ r := by
  refine ⟨fun hconc ↦ ?_, fun hsr ↦ Real.concaveOn_rpow (by positivity) ((div_le_one hr).mpr hsr)⟩
  by_contra hlt; push Not at hlt
  have hmid := hconc.2 self_mem_Ici (show (2 : ℝ) ∈ Ici (0 : ℝ) by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (s / r) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      ((one_lt_div hr).mpr hlt)
  simp only [smul_eq_mul, Real.zero_rpow (show s / r ≠ 0 by positivity), mul_zero, zero_add] at hmid
  norm_num at hmid; linarith

/-- For `0 < r` and `0 < s`, `t ↦ t ^ (s / r)` is convex on `[0, ∞)` if and only if `r ≤ s`. -/
theorem convexOn_rpow_div_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (s / r)) ↔ r ≤ s := by
  refine ⟨fun hconv ↦ ?_, fun hrs ↦ convexOn_rpow ((one_le_div hr).mpr hrs)⟩
  by_contra hlt; push Not at hlt
  have hmid := hconv.2 self_mem_Ici (show (2 : ℝ) ∈ Ici (0 : ℝ) by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlt2 : (2 : ℝ) ^ (s / r) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      ((div_lt_one hr).mpr hlt)
  simp only [smul_eq_mul, Real.zero_rpow (show s / r ≠ 0 by positivity), mul_zero, zero_add] at hmid
  norm_num at hmid; linarith

/-- For `0 < r` and `0 < s`, `t ↦ t ^ (s / r)` is simultaneously convex and concave on `[0, ∞)` if
and only if `s = r`. -/
theorem convexOn_and_concaveOn_rpow_div_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (s / r)) ∧
      ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (s / r))) ↔ s = r := by
  rw [convexOn_rpow_div_iff hr hs, concaveOn_rpow_div_iff hr hs]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- When `0 < r` and `a : ι → ℝ` is nonnegative with at least two strictly positive weights,
`r = 3` is the unique exponent making `Convex.weightedPowerMean r a` concave on the nonnegative
orthant and `t ↦ t ^ (3 / r)` both convex and concave on `[0, ∞)`. -/
theorem concaveOn_weightedPowerMean_and_affine_rpow_three_iff {ι : Type*} [Fintype ι]
    {r : ℝ} {a : ι → ℝ} (hr : 0 < r) (ha : ∀ k, 0 ≤ a k)
    (htwo : ∃ i j : ι, i ≠ j ∧ 0 < a i ∧ 0 < a j) :
    (ConcaveOn ℝ {q : ι → ℝ | ∀ k, 0 ≤ q k} (weightedPowerMean r a) ∧
      ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ ((3 : ℝ) / r)) ∧
      ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ ((3 : ℝ) / r))) ↔ r = 3 := by
  rw [concaveOn_weightedPowerMean_iff hr ha htwo,
    convexOn_and_concaveOn_rpow_div_iff hr (by norm_num : (0 : ℝ) < 3)]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨by linarith, h.symm⟩⟩

end ExponentSharpness

/-! ### 4. Coordinate supergradients, calculus rules, and support invariance -/

section Supergradient

variable {ι : Type*} [Fintype ι]

/-- `IsSupergradientOn f s x₀ g` means that `g : ι → ℝ` is a coordinate supergradient of
`f : (ι → ℝ) → ℝ` on `s` at `x₀`: `∀ x ∈ s, f x ≤ f x₀ + ∑ i, g i * (x i - x₀ i)`. -/
def IsSupergradientOn (f : (ι → ℝ) → ℝ) (s : Set (ι → ℝ)) (x₀ g : ι → ℝ) : Prop :=
  ∀ x ∈ s, f x ≤ f x₀ + ∑ i, g i * (x i - x₀ i)

/-- Definitional expansion of `Convex.IsSupergradientOn`. -/
theorem isSupergradientOn_def (f : (ι → ℝ) → ℝ) (s : Set (ι → ℝ)) (x₀ g : ι → ℝ) :
    IsSupergradientOn f s x₀ g = ∀ x ∈ s, f x ≤ f x₀ + ∑ i, g i * (x i - x₀ i) := rfl

/-- Pointwise characterization of `Convex.IsSupergradientOn`. -/
@[simp, grind =]
theorem isSupergradientOn_iff {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ} :
    IsSupergradientOn f s x₀ g ↔ ∀ x ∈ s, f x ≤ f x₀ + ∑ i, g i * (x i - x₀ i) := Iff.rfl

/-- Restricting the domain `t ⊆ s` preserves `Convex.IsSupergradientOn`. -/
theorem IsSupergradientOn.mono_set {f : (ι → ℝ) → ℝ} {s t : Set (ι → ℝ)} {x₀ g : ι → ℝ}
    (hf : IsSupergradientOn f s x₀ g) (hts : t ⊆ s) : IsSupergradientOn f t x₀ g :=
  fun x hx ↦ hf x (hts hx)

/-- Congruence on `s` preserves `Convex.IsSupergradientOn` when `x₀ ∈ s`. -/
theorem IsSupergradientOn.congr {f h : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ}
    (hf : IsSupergradientOn f s x₀ g) (hfg : EqOn f h s) (hx₀ : x₀ ∈ s) :
    IsSupergradientOn h s x₀ g :=
  fun x hx ↦ by simpa only [← hfg hx, ← hfg hx₀] using hf x hx

/-- Existence of a coordinate supergradient at every point of a convex set `s` implies
`ConcaveOn ℝ s f`. -/
theorem IsSupergradientOn.concaveOn {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} (hs : Convex ℝ s)
    (hsup : ∀ x₀ ∈ s, ∃ g : ι → ℝ, IsSupergradientOn f s x₀ g) : ConcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  let z : ι → ℝ := u • x + v • y
  obtain ⟨g, hg⟩ := hsup z (hs hx hy hu hv huv)
  have hux := mul_le_mul_of_nonneg_left (hg x hx) hu
  have hvy := mul_le_mul_of_nonneg_left (hg y hy) hv
  have hlin : u * ∑ i, g i * (x i - z i) + v * ∑ i, g i * (y i - z i) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -g i * (x i * u + y i * v) * huv
  have hfuv : u * f z + v * f z = f z := by linear_combination f z * huv
  simp only [smul_eq_mul]
  linarith [mul_add u (f z) (∑ i, g i * (x i - z i)), mul_add v (f z) (∑ i, g i * (y i - z i))]

/-- A constant function has supergradient `0` at every point. -/
theorem IsSupergradientOn.const (c : ℝ) (s : Set (ι → ℝ)) (x₀ : ι → ℝ) :
    IsSupergradientOn (fun _ ↦ c) s x₀ 0 := fun _ _ ↦ by simp

/-- Sum rule for `Convex.IsSupergradientOn`. -/
theorem IsSupergradientOn.add {f₁ f₂ : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g₁ g₂ : ι → ℝ}
    (hf₁ : IsSupergradientOn f₁ s x₀ g₁) (hf₂ : IsSupergradientOn f₂ s x₀ g₂) :
    IsSupergradientOn (fun x ↦ f₁ x + f₂ x) s x₀ (g₁ + g₂) := fun x hx ↦ by
  have hsum : ∑ i, (g₁ + g₂) i * (x i - x₀ i) =
      (∑ i, g₁ i * (x i - x₀ i)) + ∑ i, g₂ i * (x i - x₀ i) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linarith [hf₁ x hx, hf₂ x hx]

/-- Nonnegative scalar multiplication rule for `Convex.IsSupergradientOn`. -/
theorem IsSupergradientOn.smul {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : IsSupergradientOn f s x₀ g) :
    IsSupergradientOn (fun x ↦ c * f x) s x₀ (c • g) := fun x hx ↦ by
  have h := mul_le_mul_of_nonneg_left (hf x hx) hc
  have hsum : ∑ i, (c • g) i * (x i - x₀ i) = c * ∑ i, g i * (x i - x₀ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  linarith

/-- An affine functional `x ↦ c + ∑ i, w i * x i` has exact coordinate supergradient `w`. -/
theorem IsSupergradientOn.affine (c : ℝ) (w : ι → ℝ) (s : Set (ι → ℝ)) (x₀ : ι → ℝ) :
    IsSupergradientOn (fun x ↦ c + ∑ i, w i * x i) s x₀ w := fun x _ ↦ by
  have hsum : (∑ i, w i * x₀ i) + ∑ i, w i * (x i - x₀ i) = ∑ i, w i * x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Left active-branch minimum rule: if `f x₀ ≤ h x₀`, any supergradient of `f` at `x₀` is a
supergradient of `x ↦ min (f x) (h x)` at `x₀`. -/
theorem IsSupergradientOn.min_left {f h : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ}
    (hle : f x₀ ≤ h x₀) (hf : IsSupergradientOn f s x₀ g) :
    IsSupergradientOn (fun x ↦ min (f x) (h x)) s x₀ g := fun x hx ↦ by
  dsimp only; rw [min_eq_left hle]; exact (min_le_left (f x) (h x)).trans (hf x hx)

/-- Right active-branch minimum rule: if `h x₀ ≤ f x₀`, any supergradient of `h` at `x₀` is a
supergradient of `x ↦ min (f x) (h x)` at `x₀`. -/
theorem IsSupergradientOn.min_right {f h : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ}
    (hle : h x₀ ≤ f x₀) (hh : IsSupergradientOn h s x₀ g) :
    IsSupergradientOn (fun x ↦ min (f x) (h x)) s x₀ g := fun x hx ↦ by
  dsimp only; rw [min_eq_right hle]; exact (min_le_right (f x) (h x)).trans (hh x hx)

/-- Finite pointwise-infimum rule (`Finset.inf'`): if `k₀ ∈ S` attains the minimum at `x₀`, any
supergradient of `f k₀` at `x₀` is a supergradient of `x ↦ S.inf' hS fun k ↦ f k x` at `x₀`. -/
theorem IsSupergradientOn.inf' {κ : Type*} {S : Finset κ} (hS : S.Nonempty)
    {f : κ → (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ} {k₀ : κ}
    (hk₀ : k₀ ∈ S) (hmin : ∀ k ∈ S, f k₀ x₀ ≤ f k x₀)
    (hf : IsSupergradientOn (f k₀) s x₀ g) :
    IsSupergradientOn (fun x ↦ S.inf' hS fun k ↦ f k x) s x₀ g := fun x hx ↦ by
  dsimp only
  have heq : (S.inf' hS fun k ↦ f k x₀) = f k₀ x₀ :=
    le_antisymm (Finset.inf'_le _ hk₀) (Finset.le_inf' hS _ hmin)
  rw [heq]; exact (Finset.inf'_le (fun k ↦ f k x) hk₀).trans (hf x hx)

/-- Finite image-minimum rule (`Finset.min'`): if `k₀ ∈ S` attains the minimum at `x₀`, any
supergradient of `f k₀` at `x₀` is a supergradient of `x ↦ (S.image fun k ↦ f k x).min' _`. -/
theorem IsSupergradientOn.finset_min' {κ : Type*} [DecidableEq ℝ] {S : Finset κ}
    (hS : S.Nonempty) {f : κ → (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ g : ι → ℝ} {k₀ : κ}
    (hk₀ : k₀ ∈ S) (hmin : ∀ k ∈ S, f k₀ x₀ ≤ f k x₀)
    (hf : IsSupergradientOn (f k₀) s x₀ g) :
    IsSupergradientOn (fun x ↦ (S.image fun k ↦ f k x).min' (hS.image _)) s x₀ g := fun x hx ↦ by
  dsimp only
  have heq : (S.image fun k ↦ f k x₀).min' (hS.image _) = f k₀ x₀ :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk₀))
      (Finset.le_min' _ _ _ fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩; exact hmin k hk)
  rw [heq]; exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk₀)).trans (hf x hx)

/-- Monotone-supergradient chain rule for `Convex.IsSupergradientOn`: composing `M : (κ → ℝ) → ℝ`
admitting a nonnegative supergradient `γ` on `Y` at `fun k ↦ q k x₀` with `q k` admitting
supergradients `g k` on `s` at `x₀` yields supergradient `fun i ↦ ∑ k, γ k * g k i`. -/
theorem IsSupergradientOn.comp_monotone {κ : Type*} [Fintype κ]
    {M : (κ → ℝ) → ℝ} {Y : Set (κ → ℝ)} {q : κ → (ι → ℝ) → ℝ}
    {s : Set (ι → ℝ)} {x₀ : ι → ℝ} {γ : κ → ℝ} {g : κ → ι → ℝ}
    (hM : IsSupergradientOn M Y (fun k ↦ q k x₀) γ) (hγ : ∀ k, 0 ≤ γ k)
    (hqY : ∀ x ∈ s, (fun k ↦ q k x) ∈ Y) (hq : ∀ k, IsSupergradientOn (q k) s x₀ (g k)) :
    IsSupergradientOn (fun x ↦ M (fun k ↦ q k x)) s x₀ (fun i ↦ ∑ k, γ k * g k i) := fun x hx ↦ by
  have hstep : ∑ k, γ k * (q k x - q k x₀) ≤ ∑ i, (∑ k, γ k * g k i) * (x i - x₀ i) :=
    calc ∑ k, γ k * (q k x - q k x₀)
        ≤ ∑ k, γ k * ∑ i, g k i * (x i - x₀ i) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [hq k x hx]) (hγ k)
      _ = ∑ k, ∑ i, γ k * g k i * (x i - x₀ i) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, (∑ k, γ k * g k i) * (x i - x₀ i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  linarith [hM (fun k ↦ q k x) (hqY x hx)]

/-- If `f : (ι → ℝ) → ℝ` is concave on `s`, `x₀ ∈ s`, and `f` has Fréchet derivative `L` at `x₀`,
then `fun i ↦ L (Pi.single i 1)` is a coordinate supergradient of `f` on `s` at `x₀`. -/
theorem _root_.HasFDerivAt.isSupergradientOn_of_concaveOn [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} {x₀ : ι → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ}
    (hf : ConcaveOn ℝ s f) (hx₀ : x₀ ∈ s) (hL : HasFDerivAt f L x₀) :
    IsSupergradientOn f s x₀ (fun i ↦ L (Pi.single i 1)) := by
  intro x hx
  let φ : ℝ → (ι → ℝ) := fun t ↦ x₀ + t • (x - x₀)
  have hφ : HasDerivAt φ (x - x₀) 0 := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
  have hL' : HasFDerivAt f L (φ 0) := by simpa [φ] using hL
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (φ t) - f x₀)) (𝓝[>] 0) (𝓝 (L (x - x₀))) := by
    simpa [φ, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hL'.comp_hasDerivAt 0 hφ)).mono_left
        (nhdsGT_le_nhdsNE 0)
  have hsec : ∀ᶠ t : ℝ in 𝓝[>] 0, f x - f x₀ ≤ t⁻¹ * (f (φ t) - f x₀) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : φ t = (1 - t) • x₀ + t • x := by dsimp [φ]; module
    have hconc := hf.2 hx₀ hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hpt] at hconc; simp only [smul_eq_mul] at hconc
    have hmul := mul_le_mul_of_nonneg_left (show t * (f x - f x₀) ≤ f (φ t) - f x₀ by linarith)
      (inv_nonneg.mpr ht.1.le)
    rwa [inv_mul_cancel_left₀ ht.1.ne'] at hmul
  have hL_sum : L (x - x₀) = ∑ i, L (Pi.single i 1) * (x i - x₀ i) := by
    conv_lhs => rw [pi_eq_sum_univ (x - x₀)]
    simp only [map_sum, map_smul, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
  linarith [ge_of_tendsto htend hsec]

/-- Explicit coordinate supergradient vector of `Convex.shiftedPowerMean` at `q₀ : ι → ℝ`. -/
noncomputable def shiftedPowerMeanGrad (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q₀ : ι → ℝ)
    (i : ι) : ℝ :=
  (a₀ + ∑ j, a j * (q₀ j + ε) ^ (1 / r)) ^ (r - 1) * a i * (q₀ i + ε) ^ (1 / r - 1)

/-- Definitional expansion of `Convex.shiftedPowerMeanGrad`. -/
theorem shiftedPowerMeanGrad_def (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q₀ : ι → ℝ) :
    shiftedPowerMeanGrad r a₀ a ε q₀ =
      fun i ↦ (a₀ + ∑ j, a j * (q₀ j + ε) ^ (1 / r)) ^ (r - 1) * a i *
        (q₀ i + ε) ^ (1 / r - 1) := rfl

/-- Coordinate evaluation of `Convex.shiftedPowerMeanGrad`. -/
@[simp, grind =]
theorem shiftedPowerMeanGrad_apply (r a₀ : ℝ) (a : ι → ℝ) (ε : ℝ) (q₀ : ι → ℝ) (i : ι) :
    shiftedPowerMeanGrad r a₀ a ε q₀ i =
      (a₀ + ∑ j, a j * (q₀ j + ε) ^ (1 / r)) ^ (r - 1) * a i * (q₀ i + ε) ^ (1 / r - 1) := rfl

/-- Coordinatewise nonnegativity of `Convex.shiftedPowerMeanGrad` for nonnegative parameters on the
nonnegative orthant. -/
theorem shiftedPowerMeanGrad_nonneg (r : ℝ) {a₀ ε : ℝ} {a q₀ : ι → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ j, 0 ≤ a j) (hε : 0 ≤ ε) (hq₀ : ∀ j, 0 ≤ q₀ j) (i : ι) :
    0 ≤ shiftedPowerMeanGrad r a₀ a ε q₀ i :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg ha₀ (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (ha j) (Real.rpow_nonneg (add_nonneg (hq₀ j) hε) _))) _) (ha i))
    (Real.rpow_nonneg (add_nonneg (hq₀ i) hε) _)

/-- **Explicit supergradient theorem for `Convex.shiftedPowerMean`**: for `1 ≤ r`, `0 ≤ a₀`,
`∀ i, 0 ≤ a i`, `0 ≤ ε`, `q₀ ∈ {q | ∀ i, 0 ≤ q i}`, and `∀ i, 0 < q₀ i + ε`,
`Convex.shiftedPowerMeanGrad r a₀ a ε q₀` is a supergradient of `Convex.shiftedPowerMean r a₀ a ε`
on `{q : ι → ℝ | ∀ i, 0 ≤ q i}` at `q₀`. -/
theorem isSupergradientOn_shiftedPowerMeanGrad {r a₀ ε : ℝ} {a q₀ : ι → ℝ}
    (hr : 1 ≤ r) (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (hε : 0 ≤ ε)
    (hq₀ : q₀ ∈ {q : ι → ℝ | ∀ i, 0 ≤ q i}) (hpos : ∀ i, 0 < q₀ i + ε) :
    IsSupergradientOn (shiftedPowerMean r a₀ a ε) {q : ι → ℝ | ∀ i, 0 ≤ q i} q₀
      (shiftedPowerMeanGrad r a₀ a ε q₀) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let U : ℝ := a₀ + ∑ j, a j * (q₀ j + ε) ^ (1 / r)
  have hsum_nonneg : 0 ≤ ∑ j, a j * (q₀ j + ε) ^ (1 / r) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Real.rpow_nonneg (hpos j).le _)
  rcases eq_or_lt_of_le (add_nonneg ha₀ hsum_nonneg : 0 ≤ U) with hU0 | hU_pos
  · have ha₀_zero : a₀ = 0 := by linarith
    have hsum_zero : ∑ j, a j * (q₀ j + ε) ^ (1 / r) = 0 := by linarith
    have ha_zero : ∀ j, a j = 0 := fun j ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (ha k) (Real.rpow_nonneg (hpos k).le _)).mp hsum_zero j (Finset.mem_univ j)))
        |>.resolve_right (Real.rpow_pos_of_pos (hpos j) _).ne'
    intro q _; simp [ha₀_zero, ha_zero, Real.zero_rpow hr_pos.ne']
  · let c : ι → ℝ := fun j ↦ a j * ((1 / r) * (q₀ j + ε) ^ (1 / r - 1))
    let proj : ι → (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
    let Lg : (ι → ℝ) →L[ℝ] ℝ := ∑ j, c j • proj j
    have hg_deriv : HasFDerivAt (fun q : ι → ℝ ↦ a₀ + ∑ j, a j * (q j + ε) ^ (1 / r)) Lg q₀ := by
      have hterm : ∀ j ∈ (Finset.univ : Finset ι),
          HasFDerivAt (fun q : ι → ℝ ↦ a j * (q j + ε) ^ (1 / r)) (c j • proj j) q₀ := fun j _ ↦ by
        have hproj : HasFDerivAt (fun q : ι → ℝ ↦ q j + ε) (proj j) q₀ :=
          (proj j).hasFDerivAt.add_const ε
        have hrpow := Real.hasDerivAt_rpow_const (p := 1 / r) (Or.inl (hpos j).ne')
        simpa [c, smul_smul, mul_assoc] using (hrpow.comp_hasFDerivAt q₀ hproj).const_mul (a j)
      simpa [Lg] using (HasFDerivAt.sum hterm).const_add a₀
    have houter : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * U ^ (r - 1)) U :=
      Real.hasDerivAt_rpow_const (Or.inl hU_pos.ne')
    have hcomp : HasFDerivAt (shiftedPowerMean r a₀ a ε) ((r * U ^ (r - 1)) • Lg) q₀ := by
      change HasFDerivAt ((fun u : ℝ ↦ u ^ r) ∘
        fun q : ι → ℝ ↦ a₀ + ∑ j, a j * (q j + ε) ^ (1 / r)) ((r * U ^ (r - 1)) • Lg) q₀
      exact houter.comp_hasFDerivAt q₀ hg_deriv
    have hsup := hcomp.isSupergradientOn_of_concaveOn
      (concaveOn_shiftedPowerMean hr ha₀ ha hε) hq₀
    have hgrad_eq : (fun i ↦ ((r * U ^ (r - 1)) • Lg) (Pi.single i 1)) =
        shiftedPowerMeanGrad r a₀ a ε q₀ := by
      ext i
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, shiftedPowerMeanGrad_apply, Lg, proj, c]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, mul_one]
        calc r * U ^ (r - 1) * (a i * (1 / r * (q₀ i + ε) ^ (1 / r - 1)))
            = U ^ (r - 1) * a i * (q₀ i + ε) ^ (1 / r - 1) * (r * (1 / r)) := by ring
          _ = U ^ (r - 1) * a i * (q₀ i + ε) ^ (1 / r - 1) := by
              rw [mul_one_div_cancel hr_pos.ne', mul_one]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hgrad_eq] at hsup

/-- Strict-shift specialization of `Convex.isSupergradientOn_shiftedPowerMeanGrad`: whenever
`0 < ε`, `q₀ i + ε > 0` holds automatically at every `q₀ ∈ {q | ∀ i, 0 ≤ q i}`. -/
theorem isSupergradientOn_shiftedPowerMeanGrad_of_pos {r a₀ ε : ℝ} {a q₀ : ι → ℝ}
    (hr : 1 ≤ r) (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (hε : 0 < ε)
    (hq₀ : q₀ ∈ {q : ι → ℝ | ∀ i, 0 ≤ q i}) :
    IsSupergradientOn (shiftedPowerMean r a₀ a ε) {q : ι → ℝ | ∀ i, 0 ≤ q i} q₀
      (shiftedPowerMeanGrad r a₀ a ε q₀) :=
  isSupergradientOn_shiftedPowerMeanGrad hr ha₀ ha hε.le hq₀
    fun i ↦ add_pos_of_nonneg_of_pos (hq₀ i) hε

/-- If `y ∈ s` agrees with `x₀` on every coordinate where `g` is nonzero, then `f y ≤ f x₀`. -/
theorem IsSupergradientOn.le_of_eq_on_support {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)}
    {x₀ y g : ι → ℝ} (hg : IsSupergradientOn f s x₀ g) (hy : y ∈ s)
    (hsupp : ∀ i, g i ≠ 0 → y i = x₀ i) : f y ≤ f x₀ := by
  have hsum : ∑ i, g i * (y i - x₀ i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases hgi : g i = 0 <;> [simp [hgi]; simp [hsupp i hgi]]
  linarith [hg y hy]

/-- Support-projection equality: if `g` is a supergradient of `f` on `s` at `x₀`, `y ∈ s` satisfies
`f x₀ ≤ f y`, and `y` agrees with `x₀` on the support of `g`, then `f y = f x₀`. -/
theorem IsSupergradientOn.eq_of_le_of_eq_on_support {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)}
    {x₀ y g : ι → ℝ} (hg : IsSupergradientOn f s x₀ g) (hy : y ∈ s)
    (hf_le : f x₀ ≤ f y) (hsupp : ∀ i, g i ≠ 0 → y i = x₀ i) : f y = f x₀ :=
  le_antisymm (hg.le_of_eq_on_support hy hsupp) hf_le

/-- Antitone support-projection invariance: if `f` is `AntitoneOn` on `s`, `g` is a supergradient
of `f` on `s` at `x₀ ∈ s`, and `y ∈ s` satisfies `y ≤ x₀` while agreeing with `x₀` on the support
of `g`, then `f y = f x₀`. -/
theorem IsSupergradientOn.eq_of_antitoneOn_of_eq_on_support {f : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)}
    {x₀ y g : ι → ℝ} (hg : IsSupergradientOn f s x₀ g) (hanti : AntitoneOn f s)
    (hx₀ : x₀ ∈ s) (hy : y ∈ s) (hyx₀ : y ≤ x₀) (hsupp : ∀ i, g i ≠ 0 → y i = x₀ i) :
    f y = f x₀ :=
  hg.eq_of_le_of_eq_on_support hy (hanti hy hx₀ hyx₀) hsupp

end Supergradient

/-! ### 5. Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2 → ℝ` witness at `r = 3`: `Convex.weightedPowerMean 3 (fun _ ↦ 1 / 2)` is
concave on the nonnegative quadrant and satisfies strict midpoint concavity between `(0, 2)` and
`(2, 0)` (`1 / 4 < 1`). -/
theorem concaveOn_weightedPowerMean_fin2_three_witness :
    ConcaveOn ℝ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} (weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2)) ∧
      ∃ x ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i}, ∃ y ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i},
        (1 / 2 : ℝ) * weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) x +
          (1 / 2 : ℝ) * weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) y <
          weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  refine ⟨concaveOn_weightedPowerMean (by norm_num) (fun _ ↦ by norm_num), ?_⟩
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hx : x ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : y ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} := fun i ↦ by fin_cases i <;> norm_num [y]
  refine ⟨x, hx, y, hy, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcube : ((2 : ℝ) ^ (1 / (3 : ℝ))) ^ (3 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
  have hval_x : weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) x = 1 / 4 := by
    rw [weightedPowerMean_apply, Fin.sum_univ_two]; simp only [x, ↓reduceIte, h10]
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_add,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _), hcube]; norm_num
  have hval_y : weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) y = 1 / 4 := by
    rw [weightedPowerMean_apply, Fin.sum_univ_two]; simp only [y, ↓reduceIte, h10]
    rw [Real.zero_rpow (by norm_num), mul_zero, add_zero,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _), hcube]; norm_num
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = fun _ : Fin 2 ↦ 1 := by
    ext i; fin_cases i <;> norm_num [x, y]
  have hval_mid : weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2)
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 1 := by
    rw [hmid_eq]
    exact weightedPowerMean_const (by rw [Fin.sum_univ_two]; norm_num) zero_le_one (by norm_num)
  rw [hval_x, hval_y, hval_mid]; norm_num

/-- Below the Minkowski threshold (`r = 1 / 2 < 1`), `Convex.weightedPowerMean (1 / 2)` with equal
weights `1 / 2` on `Fin 2 → ℝ` fails to be concave on the nonnegative quadrant. -/
theorem not_concaveOn_weightedPowerMean_fin2_half :
    ¬ ConcaveOn ℝ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i}
      (weightedPowerMean (1 / 2) (fun _ : Fin 2 ↦ 1 / 2)) := by
  rw [concaveOn_weightedPowerMean_iff (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ ↦ by norm_num) ⟨0, 1, by decide, by norm_num, by norm_num⟩]
  norm_num

/-- Sharpness witness for `Convex.concaveOn_rpow_div_iff`: `t ↦ t ^ (3 / 2)` is not concave on
`[0, ∞)`. -/
theorem not_concaveOn_rpow_three_div_two :
    ¬ ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) := by
  rw [concaveOn_rpow_div_iff (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]; norm_num

/-- Concrete `Fin 2 → ℝ` witness for `Convex.isSupergradientOn_shiftedPowerMeanGrad`: at `r = 2`,
`a₀ = 1`, `a = (1, 1)`, `ε = 1`, and `q₀ = (0, 3)`, the explicit gradient equals `(4, 2)` and is a
supergradient of `Convex.shiftedPowerMean 2 1 (fun _ ↦ 1) 1` on
`{q : Fin 2 → ℝ | ∀ i, 0 ≤ q i}`. -/
theorem isSupergradientOn_shiftedPowerMeanGrad_fin2_witness :
    let q₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
    let g : Fin 2 → ℝ := shiftedPowerMeanGrad 2 1 (fun _ : Fin 2 ↦ 1) 1 q₀
    g 0 = 4 ∧ g 1 = 2 ∧
      IsSupergradientOn (shiftedPowerMean 2 1 (fun _ : Fin 2 ↦ 1) 1)
        {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} q₀ g := by
  intro q₀ g
  have hq₀ : q₀ ∈ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} := fun i ↦ by fin_cases i <;> norm_num [q₀]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfour_half : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num), mul_one_div_cancel (by norm_num), Real.rpow_one]
  have hfour_neg_half : (4 : ℝ) ^ (1 / (2 : ℝ) - 1) = 1 / 2 := by
    have hsub : (1 / (2 : ℝ) - 1 : ℝ) = -(1 / (2 : ℝ)) := by norm_num
    rw [hsub, Real.rpow_neg (by norm_num), hfour_half, one_div]
  have hg0 : g 0 = 4 := by
    simp only [g, q₀, shiftedPowerMeanGrad_apply, Fin.sum_univ_two, ↓reduceIte, h10]
    norm_num [hfour_half]
  have hg1 : g 1 = 2 := by
    simp only [g, q₀, shiftedPowerMeanGrad_apply, Fin.sum_univ_two, ↓reduceIte, h10]
    norm_num [hfour_half, hfour_neg_half]
  exact ⟨hg0, hg1, isSupergradientOn_shiftedPowerMeanGrad_of_pos
    (by norm_num) zero_le_one (fun _ ↦ zero_le_one) zero_lt_one hq₀⟩

/-- Negative witness for `Convex.IsSupergradientOn`: on `Fin 2 → ℝ`, `0` is not a supergradient of
`Convex.weightedPowerMean 3 (fun _ ↦ 1 / 2)` on `{q | ∀ i, 0 ≤ q i}` at `(1, 1)`. -/
theorem not_isSupergradientOn_weightedPowerMean_fin2_zero :
    ¬ IsSupergradientOn (weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2))
      {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} (fun _ ↦ 1) 0 := by
  intro hsup
  have hineq := hsup (fun _ ↦ 8) (fun _ ↦ by norm_num)
  have hw8 : weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) (fun _ ↦ 8) = 8 :=
    weightedPowerMean_const (by rw [Fin.sum_univ_two]; norm_num) (by norm_num) (by norm_num)
  have hw1 : weightedPowerMean 3 (fun _ : Fin 2 ↦ 1 / 2) (fun _ ↦ 1) = 1 :=
    weightedPowerMean_const (by rw [Fin.sum_univ_two]; norm_num) zero_le_one (by norm_num)
  rw [hw8, hw1] at hineq; simp at hineq

/-- Concrete `Fin 2 → ℝ` witness for `Convex.IsSupergradientOn.eq_of_antitoneOn_of_eq_on_support`:
`f x = -(x 0) ^ 2` is antitone on the nonnegative quadrant with supergradient `(-2, 0)` at
`x₀ = (1, 1)`, and at `y = (1, 0) ≤ x₀` agreeing on the support `{0}` of `g` one has
`f y = -1 = f x₀`. -/
theorem antitoneOn_support_eq_fin2_witness :
    let s : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0) ^ 2
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 0
    AntitoneOn f s ∧ IsSupergradientOn f s x₀ g ∧ y ≤ x₀ ∧ y ≠ x₀ ∧
      (∀ i, g i ≠ 0 → y i = x₀ i) ∧ f y = f x₀ := by
  intro s f x₀ y g
  have hanti : AntitoneOn f s := fun u hu v _ huv ↦ by dsimp [f]; nlinarith [hu 0, huv 0]
  have hsup : IsSupergradientOn f s x₀ g := fun x _ ↦ by
    rw [Fin.sum_univ_two]; dsimp [f, x₀, g]; nlinarith [sq_nonneg (x 0 - 1)]
  have hy : y ∈ s := fun i ↦ by fin_cases i <;> norm_num [y]
  have hyx₀ : y ≤ x₀ := fun i ↦ by fin_cases i <;> norm_num [y, x₀]
  have hne : y ≠ x₀ := fun h ↦ by have h1 := congrFun h 1; norm_num [y, x₀] at h1
  have hsupp : ∀ i, g i ≠ 0 → y i = x₀ i := fun i hgi ↦ by
    fin_cases i <;> [rfl; simp [g] at hgi]
  exact ⟨hanti, hsup, hyx₀, hne, hsupp,
    hsup.eq_of_antitoneOn_of_eq_on_support hanti (fun _ ↦ zero_le_one) hy hyx₀ hsupp⟩

end Witnesses

end Convex
