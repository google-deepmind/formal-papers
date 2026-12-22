module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Analysis.Convex.HermiteConvex
import PaperLib.Analysis.Real.IntervalComponents
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Alexandrov

/-!
# One-Dimensional Convex $C^{1,1}$ Lusin Approximation and Obstruction Conjecture

This module establishes the self-contained one-dimensional convex $C^{1,1}$ Lusin approximation
theorem via Alexandrov second-order differentiability, measure-theoretic perfect kernels, and
triangle-density Hermite slope interpolation, and formulates the higher-dimensional convex
$C^2$-Lusin obstruction conjecture on Euclidean unit balls:

1. **One-dimensional convex $C^{1,1}$ Lusin approximation (`ConvexOn.exists_c11_lusin_oneDim`)**:
   for every bounded open interval `(a, b)`, every convex function `f : ℝ → ℝ` on `Set.Ioo a b`,
   and every `ε > 0`, there exist a globally convex differentiable function `f₁ : ℝ → ℝ` and
   `K : ℝ≥0` such that `deriv f₁` is `K`-Lipschitz on `ℝ` and
   `MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ f₁ x} < ENNReal.ofReal ε`.
2. **Higher-dimensional convex $C^2$-Lusin obstruction conjecture
   (`Convex.C2LusinBallObstructionConjecture`)**: for every dimension `n ≥ 2`, there exist a convex
   function `f` on the open unit ball `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` and a constant
   `m > 0` such that every convex `C^2` function `g` on the unit ball differs from `f` on a set
   of Lebesgue measure at least `ENNReal.ofReal m`.

## Main declarations

* `ConvexOn.exists_c11_lusin_oneDim`
* `Convex.C2LusinBallObstructionConjecture`
* `Convex.c2LusinBallObstructionConjecture_def`
* `Convex.c2LusinBallObstructionConjecture_iff`

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 1. Convex Right Derivatives, Secant Inequalities, and FTC on Subintervals -/

section ConvexRightDeriv

private lemma rightDeriv_eq_deriv_of_differentiableAt {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    derivWithin f (Set.Ioi x) x = deriv f x :=
  hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

private lemma monotoneOn_rightDeriv_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioo a b) f) :
    MonotoneOn (fun x ↦ derivWithin f (Set.Ioi x) x) (Set.Ioo a b) := by
  simpa [isOpen_Ioo.interior_eq] using hf.monotoneOn_rightDeriv

private lemma rightDeriv_le_div_of_convexOn {a b x y : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) :
    derivWithin f (Set.Ioi x) x ≤ (f y - f x) / (y - x) := by
  have hx_int : x ∈ interior (Set.Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  simpa [slope_def_field] using hf.rightDeriv_le_slope_of_mem_interior hx_int hy hxy

private lemma div_le_rightDeriv_of_convexOn {a b x y : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) :
    (f y - f x) / (y - x) ≤ derivWithin f (Set.Ioi y) y := by
  have hy_int : y ∈ interior (Set.Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  have h1 : slope f x y ≤ derivWithin f (Set.Iio y) y :=
    hf.slope_le_leftDeriv_of_mem_interior hx hy_int hxy
  have h2 : derivWithin f (Set.Iio y) y ≤ derivWithin f (Set.Ioi y) y :=
    hf.leftDeriv_le_rightDeriv_of_mem_interior hy_int
  simpa [slope_def_field] using h1.trans h2

private lemma intervalIntegral_rightDeriv_eq_sub {a b α β x y : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (hsub : Set.Icc α β ⊆ Set.Ioo a b)
    (hx : x ∈ Set.Icc α β) (hy : y ∈ Set.Icc α β) (hxy : x ≤ y) :
    IntervalIntegrable (fun t ↦ derivWithin f (Set.Ioi t) t) volume x y ∧
      ∫ t in x..y, derivWithin f (Set.Ioi t) t = f y - f x := by
  set φ : ℝ → ℝ := fun t ↦ derivWithin f (Set.Ioi t) t
  have hxy_sub : Set.Icc x y ⊆ Set.Ioo a b := fun z hz ↦ hsub ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hf_cont : ContinuousOn f (Set.Icc x y) := (hf.continuousOn isOpen_Ioo).mono hxy_sub
  have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivWithinAt f (φ t) (Set.Ioi t) t := fun t ht ↦
    hf.hasDerivWithinAt_rightDeriv_of_mem_interior
      (by rw [isOpen_Ioo.interior_eq]; exact hxy_sub (Set.Ioo_subset_Icc_self ht))
  set g : ℝ → ℝ := fun t ↦ f t - φ x * t
  set g' : ℝ → ℝ := fun t ↦ φ t - φ x
  have hg_cont : ContinuousOn g (Set.Icc x y) :=
    hf_cont.sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ t ∈ Set.Ioo x y, HasDerivWithinAt g (g' t) (Set.Ioi t) t := fun t ht ↦
    ((hderiv t ht).sub ((hasDerivWithinAt_id t (Set.Ioi t)).const_mul (φ x))).congr_deriv
      (by ring)
  have hg'_nonneg : ∀ t ∈ Set.Ioo x y, 0 ≤ g' t := fun t ht ↦ sub_nonneg.mpr
    (monotoneOn_rightDeriv_Ioo hf (hsub hx) (hxy_sub (Set.Ioo_subset_Icc_self ht)) ht.1.le)
  have hg'_int : IntervalIntegrable g' volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      (intervalIntegral.integrableOn_deriv_right_of_nonneg hg_cont hg_deriv hg'_nonneg)
  have hφ_int : IntervalIntegrable φ volume x y := by
    rw [show φ = fun t ↦ g' t + φ x from funext fun t ↦ (sub_add_cancel (φ t) (φ x)).symm]
    exact hg'_int.add intervalIntegrable_const
  exact ⟨hφ_int, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy hf_cont hderiv hφ_int⟩

end ConvexRightDeriv

/-! ### 2. Slope-Lipschitz Loci from Alexandrov Second-Order Expansions -/

section SlopeLipLocus

private def slopeLipSet (f : ℝ → ℝ) (α β : ℝ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Icc α β |
    DifferentiableAt ℝ f x ∧
      ∀ y ∈ Set.Icc α β, |derivWithin f (Set.Ioi y) y - deriv f x| ≤ (N : ℝ) * |y - x|}

private lemma slopeLipSet_mono {f : ℝ → ℝ} {α β : ℝ} {M N : ℕ} (hMN : M ≤ N) :
    slopeLipSet f α β M ⊆ slopeLipSet f α β N :=
  fun _ ⟨hxIcc, hxdiff, hxbd⟩ ↦ ⟨hxIcc, hxdiff, fun y hy ↦ (hxbd y hy).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) (abs_nonneg _))⟩

private lemma quadratic_error_of_isLittleO {f : ℝ → ℝ} {x : ℝ}
    (hxdiff : DifferentiableAt ℝ f x) (A : ℝ →L[ℝ] ℝ)
    (h_littleO :
      (fun x' ↦ f x' - f x - ⟪gradient f x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∀ z : ℝ, |z - x| < r₀ →
      |f z - f x - deriv f x * (z - x)| ≤ C * (z - x) ^ 2 := by
  obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ := Metric.eventually_nhds_iff.mp (h_littleO.bound one_pos)
  refine ⟨r₀, hr₀_pos, 1 + |A 1| / 2, by positivity, fun z hz ↦ ?_⟩
  have h1 := hr₀_bd (by simpa [Real.dist_eq] using hz)
  have hgrad : ⟪gradient f x, z - x⟫_ℝ = deriv f x * (z - x) := by
    rw [inner_gradient_left, hxdiff.hasDerivAt.hasFDerivAt.fderiv]
    simp [mul_comm]
  have hA : ⟪A (z - x), z - x⟫_ℝ = A 1 * (z - x) ^ 2 := by
    have hAx : A (z - x) = (z - x) * A 1 := by
      simpa [smul_eq_mul] using A.map_smul (z - x) (1 : ℝ)
    rw [hAx]
    simp
    ring
  simp only [hgrad, hA, Real.norm_eq_abs, abs_pow, sq_abs, one_mul] at h1
  have htri : |f z - f x - deriv f x * (z - x)| ≤
      |f z - f x - deriv f x * (z - x) - A 1 * (z - x) ^ 2 / 2| + |A 1 * (z - x) ^ 2 / 2| := by
    calc |f z - f x - deriv f x * (z - x)|
        = |(f z - f x - deriv f x * (z - x) - A 1 * (z - x) ^ 2 / 2) +
            A 1 * (z - x) ^ 2 / 2| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hquad : |A 1 * (z - x) ^ 2 / 2| = (|A 1| / 2) * (z - x) ^ 2 := by
    rw [abs_div, abs_mul, abs_sq, abs_two]
    ring
  linarith

private lemma mem_slopeLipSet_of_isLittleO {a b α β x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hx : x ∈ Set.Ioo α β) (hxdiff : DifferentiableAt ℝ f x) (A : ℝ →L[ℝ] ℝ)
    (h_littleO :
      (fun x' ↦ f x' - f x - ⟪gradient f x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) :
    ∃ N : ℕ, x ∈ slopeLipSet f α β N := by
  set φ : ℝ → ℝ := fun t ↦ derivWithin f (Set.Ioi t) t
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  have hmono : MonotoneOn φ (Set.Ioo a b) := monotoneOn_rightDeriv_Ioo hf
  have hφx : φ x = deriv f x := rightDeriv_eq_deriv_of_differentiableAt hxdiff
  obtain ⟨r₀, hr₀_pos, C, hC_nonneg, htaylor⟩ := quadratic_error_of_isLittleO hxdiff A h_littleO
  set δ : ℝ := min (r₀ / 2) (min (x - a) (b - x) / 2)
  have hxa : 0 < x - a := sub_pos.mpr (haα.trans hx.1)
  have hbx : 0 < b - x := sub_pos.mpr (hx.2.trans hβb)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set M₀ : ℝ := max |φ α - deriv f x| |φ β - deriv f x|
  obtain ⟨N, hN⟩ := exists_nat_ge (max (5 * C) (M₀ / δ))
  refine ⟨N, Set.Ioo_subset_Icc_self hx, hxdiff, fun y hyIcc ↦ ?_⟩
  by_cases hyδ : |y - x| < δ
  · have hδ_r : δ ≤ r₀ / 2 := min_le_left _ _
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · set h : ℝ := y - x
      have hh_pos : 0 < h := sub_pos.mpr hxy
      have hh_lt_δ : h < δ := by rwa [abs_of_pos hh_pos] at hyδ
      have hle_b : δ ≤ (b - x) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      have hconv : φ y ≤ (f (y + h) - f y) / h := by
        simpa [h, add_sub_cancel_left] using rightDeriv_le_div_of_convexOn hf (hsub hyIcc)
          ⟨by linarith [(hsub hyIcc).1], by linarith⟩ (lt_add_of_pos_right y hh_pos)
      have ht1 := (abs_le.mp (htaylor (x + h) (by
        rw [add_sub_cancel_left, abs_of_pos hh_pos]; linarith))).1
      have ht2 := (abs_le.mp (htaylor (x + 2 * h) (by
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))).2
      rw [add_sub_cancel_left] at ht1 ht2
      have hdiv_le : (f (y + h) - f y) / h ≤ deriv f x + 5 * C * h := (div_le_iff₀ hh_pos).mpr
        (by rw [show y + h = x + 2 * h by dsimp [h]; ring,
          show y = x + h by dsimp [h]; ring]; nlinarith)
      have habs_le : |φ y - deriv f x| ≤ 5 * C * |y - x| := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hφx ▸ hmono (hsub (Set.Ioo_subset_Icc_self hx))
          (hsub hyIcc) hxy.le)), abs_of_pos hh_pos]
        change φ y - deriv f x ≤ 5 * C * h
        linarith
      exact habs_le.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN) (abs_nonneg _))
    · simp only [sub_self, abs_zero, mul_zero]
      change |φ x - deriv f x| ≤ 0
      rw [hφx, sub_self, abs_zero]
    · set h : ℝ := x - y
      have hh_pos : 0 < h := sub_pos.mpr hyx
      have hh_lt_δ : h < δ := by rwa [abs_sub_comm, abs_of_pos hh_pos] at hyδ
      have hle_a : δ ≤ (x - a) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hconv : (f y - f (y - h)) / h ≤ φ y := by
        simpa [h, sub_sub_cancel] using div_le_rightDeriv_of_convexOn hf
          ⟨by linarith, by linarith [(hsub hyIcc).2]⟩ (hsub hyIcc) (sub_lt_self y hh_pos)
      have ht1 := (abs_le.mp (htaylor (x - h) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]; linarith))).1
      have ht2 := (abs_le.mp (htaylor (x - 2 * h) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith))).2
      rw [sub_sub_cancel_left] at ht1 ht2
      have hdiv_ge : deriv f x - 5 * C * h ≤ (f y - f (y - h)) / h := (le_div_iff₀ hh_pos).mpr
        (by rw [show y - h = x - 2 * h by dsimp [h]; ring,
          show y = x - h by dsimp [h]; ring]; nlinarith)
      have habs_le : |φ y - deriv f x| ≤ 5 * C * |y - x| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hφx ▸ hmono (hsub hyIcc)
          (hsub (Set.Ioo_subset_Icc_self hx)) hyx.le)), abs_sub_comm, abs_of_pos hh_pos]
        change deriv f x - φ y ≤ 5 * C * h
        linarith
      exact habs_le.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN) (abs_nonneg _))
  · have hδ_le : δ ≤ |y - x| := not_lt.mp hyδ
    have hαβ : α < β := hx.1.trans hx.2
    have hφ_bd : |φ y - deriv f x| ≤ M₀ := by
      have hlow : φ α ≤ φ y := hmono (hsub ⟨le_rfl, hαβ.le⟩) (hsub hyIcc) hyIcc.1
      have hhigh : φ y ≤ φ β := hmono (hsub hyIcc) (hsub ⟨hαβ.le, le_rfl⟩) hyIcc.2
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp (le_max_left |φ α - deriv f x| |φ β - deriv f x|)).1],
        by linarith [(abs_le.mp (le_max_right |φ α - deriv f x| |φ β - deriv f x|)).2]⟩
    have hM₀_le : M₀ ≤ (N : ℝ) * |y - x| := by
      have hdiv : M₀ / δ ≤ (N : ℝ) := (le_max_right _ _).trans hN
      calc M₀ = (M₀ / δ) * δ := by field_simp
        _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hdiv hδ_pos.le
        _ ≤ (N : ℝ) * |y - x| := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg N)
    exact hφ_bd.trans hM₀_le

private lemma mem_slopeLipSet_of_mem_closure {a b α β x : ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hxIoo : x ∈ Set.Ioo α β) (hxcl : x ∈ closure (slopeLipSet f α β N)) :
    x ∈ slopeLipSet f α β N := by
  set φ : ℝ → ℝ := fun t ↦ derivWithin f (Set.Ioi t) t
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  have hxIcc : x ∈ Set.Icc α β := Set.Ioo_subset_Icc_self hxIoo
  have hLipφ : ∀ y ∈ Set.Icc α β, |φ y - φ x| ≤ (N : ℝ) * |y - x| := by
    intro y hyIcc
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set r : ℝ := η / (2 * ((N : ℝ) + 1))
    obtain ⟨z, hz_mem, hz_ball⟩ := Metric.mem_closure_iff.mp hxcl r (by positivity)
    rw [Real.dist_eq, abs_sub_comm] at hz_ball
    have hzy : |φ y - deriv f z| ≤ (N : ℝ) * |y - z| := hz_mem.2.2 y hyIcc
    have hzx : |φ x - deriv f z| ≤ (N : ℝ) * |x - z| := hz_mem.2.2 x hxIcc
    have hyz_tri : |y - z| ≤ |y - x| + |z - x| :=
      abs_sub_comm x z ▸ abs_sub_le y x z
    have hNr : 2 * (N : ℝ) * r ≤ η := by
      dsimp [r]; have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [show 2 * (N : ℝ) * (η / (2 * ((N : ℝ) + 1))) = η * ((N : ℝ) / ((N : ℝ) + 1)) by
        field_simp]
      exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))
    calc |φ y - φ x|
        = |(φ y - deriv f z) - (φ x - deriv f z)| := by ring_nf
      _ ≤ |φ y - deriv f z| + |φ x - deriv f z| := abs_sub _ _
      _ ≤ (N : ℝ) * |y - z| + (N : ℝ) * |x - z| := add_le_add hzy hzx
      _ ≤ (N : ℝ) * (|y - x| + |z - x|) + (N : ℝ) * |z - x| := by rw [abs_sub_comm x z]; gcongr
      _ = (N : ℝ) * |y - x| + 2 * (N : ℝ) * |z - x| := by ring
      _ ≤ (N : ℝ) * |y - x| + 2 * (N : ℝ) * r := by gcongr
      _ ≤ (N : ℝ) * |y - x| + η := by linarith
  have hderiv : HasDerivAt f (φ x) x := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set r : ℝ := min (min (x - α) (β - x)) (ε / ((N : ℝ) + 1))
    refine ⟨r, lt_min (lt_min (sub_pos.mpr hxIoo.1) (sub_pos.mpr hxIoo.2)) (by positivity),
      fun y hy_ne hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢
    have hyIcc : y ∈ Set.Icc α β := by
      have h1 : |y - x| < x - α := hy_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : |y - x| < β - x := hy_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    have hsl : |slope f x y - φ x| ≤ (N : ℝ) * |y - x| := by
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hy_ne) with hyx | hxy
      · have hlow : φ y ≤ slope f x y := by
          rw [slope_comm, slope_def_field]
          exact rightDeriv_le_div_of_convexOn hf (hsub hyIcc) (hsub hxIcc) hyx
        have hhigh : slope f x y ≤ φ x := by
          have hx_int : x ∈ interior (Set.Ioo a b) := by
            rw [isOpen_Ioo.interior_eq]
            exact hsub hxIcc
          rw [slope_comm]
          exact (hf.slope_le_leftDeriv_of_mem_interior (hsub hyIcc) hx_int hyx).trans
            (hf.leftDeriv_le_rightDeriv_of_mem_interior hx_int)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhigh)]
        calc φ x - slope f x y ≤ φ x - φ y := sub_le_sub_left hlow (φ x)
          _ ≤ |φ y - φ x| := by rw [abs_sub_comm]; exact le_abs_self _
          _ ≤ (N : ℝ) * |y - x| := hLipφ y hyIcc
      · have hlow : φ x ≤ slope f x y := by
          rw [slope_def_field]
          exact rightDeriv_le_div_of_convexOn hf (hsub hxIcc) (hsub hyIcc) hxy
        have hhigh : slope f x y ≤ φ y := by
          rw [slope_def_field]
          exact div_le_rightDeriv_of_convexOn hf (hsub hxIcc) (hsub hyIcc) hxy
        rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
        calc slope f x y - φ x ≤ φ y - φ x := sub_le_sub_right hhigh (φ x)
          _ ≤ |φ y - φ x| := le_abs_self _
          _ ≤ (N : ℝ) * |y - x| := hLipφ y hyIcc
    have hN_lt : (N : ℝ) * |y - x| < ε := by
      have hy_lt : |y - x| < ε / ((N : ℝ) + 1) := hy_dist.trans_le (min_le_right _ _)
      calc (N : ℝ) * |y - x| ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hy_lt.le (Nat.cast_nonneg N)
        _ < ((N : ℝ) + 1) * (ε / ((N : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one (N : ℝ)) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact hsl.trans_lt hN_lt
  exact ⟨hxIcc, hderiv.differentiableAt, fun y hyIcc ↦ by simpa [hderiv.deriv] using hLipφ y hyIcc⟩

private lemma isCompact_slopeLipSet_inter_Icc {a b α β α₁ β₁ : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hα₁ : α < α₁) (hβ₁ : β₁ < β) :
    IsCompact (slopeLipSet f α β N ∩ Set.Icc α₁ β₁) := by
  refine isCompact_Icc.of_isClosed_subset ?_ Set.inter_subset_right
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure
  have hcl : closure (Set.Icc α₁ β₁) = Set.Icc α₁ β₁ := isClosed_Icc.closure_eq
  have hx_Icc : x ∈ Set.Icc α₁ β₁ := hcl ▸ closure_mono Set.inter_subset_right hx
  have hx_Ioo : x ∈ Set.Ioo α β := ⟨hα₁.trans_le hx_Icc.1, hx_Icc.2.trans_lt hβ₁⟩
  exact ⟨mem_slopeLipSet_of_mem_closure hf haα hβb hx_Ioo
    (closure_mono Set.inter_subset_left hx), hx_Icc⟩

private lemma measurableSet_slopeLipSet_inter_Ioo {a b α β : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b) :
    MeasurableSet (slopeLipSet f α β N ∩ Set.Ioo α β) := by
  have heq : slopeLipSet f α β N ∩ Set.Ioo α β =
      closure (slopeLipSet f α β N ∩ Set.Ioo α β) ∩ Set.Ioo α β := by
    refine Set.Subset.antisymm (fun x hx ↦ ⟨subset_closure hx, hx.2⟩) (fun x ⟨hxcl, hxIoo⟩ ↦ ?_)
    exact ⟨mem_slopeLipSet_of_mem_closure hf haα hβb hxIoo
      (closure_mono Set.inter_subset_left hxcl), hxIoo⟩
  rw [heq]
  exact isClosed_closure.measurableSet.inter measurableSet_Ioo

private lemma exists_nat_volume_sdiff_slopeLipSet_lt {a b α β : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N : ℕ, MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) < η := by
  let B : ℕ → Set ℝ := fun N ↦ Set.Ioo α β \ (slopeLipSet f α β N ∩ Set.Ioo α β)
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N ↦
    measurableSet_Ioo.diff (measurableSet_slopeLipSet_inter_Ioo N hf haα hβb)
  have hB_anti : Antitone B := fun M N hMN ↦
    Set.sdiff_subset_sdiff_right (Set.inter_subset_inter_left _ (slopeLipSet_mono hMN))
  have hB_fin : MeasureTheory.volume (B 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := β - α)) ?_
    rw [← Real.volume_Ioo]
    exact MeasureTheory.measure_mono Set.sdiff_subset
  have hB_iInter : MeasureTheory.volume (⋂ N : ℕ, B N) = 0 := by
    have hae := hf.ae_existsUnique_isPositive_isLittleO (μ := MeasureTheory.volume)
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_iInter] at hx
    have hxIoo : x ∈ Set.Ioo α β := (hx 0).1
    intro h_alex
    obtain ⟨hdiff, A, ⟨_, h_littleO⟩, _⟩ := h_alex ⟨haα.trans hxIoo.1, hxIoo.2.trans hβb⟩
    obtain ⟨N, hN⟩ := mem_slopeLipSet_of_isLittleO hf haα hβb hxIoo hdiff A h_littleO
    exact (hx N).2 ⟨hN, hxIoo⟩
  have htend : Filter.Tendsto (fun N ↦ MeasureTheory.volume (B N)) Filter.atTop (nhds 0) := by
    rw [← hB_iInter]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti ⟨0, hB_fin⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 η hη).exists
  have hEq : Set.Ioo α β \ slopeLipSet f α β N = B N := by ext x; simp [B]
  exact ⟨N, hEq ▸ hN⟩

end SlopeLipLocus

/-! ### 3. Component Secant Estimates and Triangle-Density Slope Interpolation -/

section ComponentInterpolation

private lemma component_endpoints_mem {E₀ : Set ℝ} {p₀ q₀ : ℝ}
    (hp₀ : p₀ ∈ E₀) (hq₀ : q₀ ∈ E₀) (c : Real.OpenIntervalComponent (Set.Ioo p₀ q₀ \ E₀)) :
    c.fst ∈ E₀ ∧ c.snd ∈ E₀ := by
  have hmem := c.mem_Icc_of_subset Set.sdiff_subset
  refine ⟨?_, ?_⟩
  · rcases hmem.1.eq_or_lt with h | h
    · exact h ▸ hp₀
    · exact by_contra fun hnot ↦ c.fst_notMem ⟨⟨h, c.lt.trans_le hmem.2⟩, hnot⟩
  · rcases hmem.2.eq_or_lt with h | h
    · exact h.symm ▸ hq₀
    · exact by_contra fun hnot ↦ c.snd_notMem ⟨⟨hmem.1.trans_lt c.lt, h⟩, hnot⟩

private lemma sub_le_mul_of_monotone_lipschitz {g : ℝ → ℝ} {K : ℝ≥0}
    (hmono : Monotone g) (hlip : LipschitzWith K g) {u v : ℝ} (huv : u ≤ v) :
    g v - g u ≤ (K : ℝ) * (v - u) := by
  have hdist := hlip.dist_le_mul v u
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono huv)),
    abs_of_nonneg (sub_nonneg.mpr huv)] at hdist
  simpa using hdist

private lemma lipschitzWith_of_monotone_sub_le {g : ℝ → ℝ} {K : ℝ≥0}
    (hstep : ∀ x y : ℝ, x ≤ y → g x ≤ g y ∧ g y - g x ≤ (K : ℝ) * (y - x)) :
    Monotone g ∧ LipschitzWith K g := by
  refine ⟨fun x y hxy ↦ (hstep x y hxy).1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hstep x y hxy).1),
      Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    simpa using (hstep x y hxy).2
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstep y x hyx).1),
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    simpa using (hstep y x hyx).2

private lemma component_secant_bounds {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    {u v : ℝ} (huv : u < v) (hu : u ∈ slopeLipSet f α β N) (hv : v ∈ slopeLipSet f α β N)
    (hP : 0 < deriv f v - deriv f u) :
    let L := v - u
    let P := deriv f v - deriv f u
    let τ := L - (f v - f u - deriv f u * L) / P
    τ ∈ Set.Ioo 0 L ∧ ∀ t, Real.triangleDensity L P τ t ≤ 4 * (N : ℝ) := by
  intro L P τ
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  have hL : 0 < L := sub_pos.mpr huv
  have hP_le_NL : P ≤ (N : ℝ) * L := by
    have hbd := hu.2.2 v hv.1
    rw [rightDeriv_eq_deriv_of_differentiableAt hv.2.1, abs_of_pos hP, abs_of_pos hL] at hbd
    exact hbd
  have hN_pos : 0 < (N : ℝ) := by
    by_contra! hle
    have : (N : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg N)
    rw [this, zero_mul] at hP_le_NL
    linarith
  set s : ℝ := P / (2 * (N : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_le_half : s ≤ L / 2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hs_lt_L : s < L := by linarith
  set Q : ℝ := f v - f u - deriv f u * L
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hs_alg : s * (P - (N : ℝ) * s) = P ^ 2 / (4 * (N : ℝ)) := by
    dsimp [s]; field_simp; ring
  have hQ_lb : P ^ 2 / (4 * (N : ℝ)) ≤ Q := by
    set z : ℝ := v - s
    have huz : u < z := by dsimp [z, L]; linarith
    have hzv : z < v := sub_lt_self v hs_pos
    have hzIcc : z ∈ Set.Icc α β := ⟨hu.1.1.trans huz.le, hzv.le.trans hv.1.2⟩
    have h1 := hf.deriv_le_slope (hsub hu.1) (hsub hzIcc) huz hu.2.1
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr huz),
      show z - u = L - s by dsimp [z, L]; ring] at h1
    have h2 := rightDeriv_le_div_of_convexOn hf (hsub hzIcc) (hsub hv.1) hzv
    rw [le_div_iff₀ (show 0 < v - z by dsimp [z]; linarith),
      show v - z = s by dsimp [z]; ring] at h2
    have hbd := hv.2.2 z hzIcc
    have hzv_abs : |z - v| = s := by
      rw [abs_sub_comm, show v - z = s by dsimp [z]; ring, abs_of_pos hs_pos]
    rw [hzv_abs] at hbd
    have h2' : (deriv f v - (N : ℝ) * s) * s ≤ f v - f z :=
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hbd).1]) hs_pos.le).trans h2
    dsimp [Q]; linarith
  have hPLQ_lb : P ^ 2 / (4 * (N : ℝ)) ≤ P * L - Q := by
    set w : ℝ := u + s
    have huw : u < w := lt_add_of_pos_right u hs_pos
    have hwv : w < v := by dsimp [w, L]; linarith
    have hwIcc : w ∈ Set.Icc α β := ⟨hu.1.1.trans huw.le, hwv.le.trans hv.1.2⟩
    have h1 := div_le_rightDeriv_of_convexOn hf (hsub hu.1) (hsub hwIcc) huw
    rw [div_le_iff₀ (show 0 < w - u by dsimp [w]; linarith),
      show w - u = s by dsimp [w]; ring] at h1
    have hbd := hu.2.2 w hwIcc
    have hwu_abs : |w - u| = s := by rw [show w - u = s by dsimp [w]; ring, abs_of_pos hs_pos]
    rw [hwu_abs] at hbd
    have h1' : f w - f u ≤ (deriv f u + (N : ℝ) * s) * s :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hbd).2]) hs_pos.le)
    have h2 := hf.slope_le_deriv (hsub hwIcc) (hsub hv.1) hwv hv.2.1
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hwv),
      show v - w = L - s by dsimp [w, L]; ring] at h2
    have hPLQ_eq : P * L - Q = deriv f v * L - (f v - f u) := by dsimp [P, Q]; ring
    linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_lb
  have hPLQ_pos : 0 < P * L - Q := lt_of_lt_of_le (by positivity) hPLQ_lb
  have hP_ne : P ≠ 0 := hP.ne'
  have hτ_eq : τ = (P * L - Q) / P := by dsimp [τ, Q]; field_simp
  have hLτ_eq : L - τ = Q / P := by dsimp [τ, Q]; ring
  have hτ_mem : τ ∈ Set.Ioo 0 L :=
    ⟨hτ_eq ▸ div_pos hPLQ_pos hP, sub_pos.mp (hLτ_eq ▸ div_pos hQ_pos hP)⟩
  refine ⟨hτ_mem, fun t ↦ ?_⟩
  have hmin_ge : P / (4 * (N : ℝ)) ≤ min τ (L - τ) := le_min
    (by rw [hτ_eq, le_div_iff₀ hP]; calc (P / (4 * (N : ℝ))) * P = P ^ 2 / (4 * (N : ℝ)) := by ring
      _ ≤ P * L - Q := hPLQ_lb)
    (by rw [hLτ_eq, le_div_iff₀ hP]; calc (P / (4 * (N : ℝ))) * P = P ^ 2 / (4 * (N : ℝ)) := by ring
      _ ≤ Q := hQ_lb)
  calc Real.triangleDensity L P τ t
      ≤ P / min τ (L - τ) := Real.triangleDensity_le_peak hL hP hτ_mem t
    _ ≤ P / (P / (4 * (N : ℝ))) := div_le_div_of_nonneg_left hP.le (by positivity) hmin_ge
    _ = 4 * (N : ℝ) := by field_simp

private lemma component_secant_params {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {U : Set ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (c : Real.OpenIntervalComponent U)
    (hc1 : c.fst ∈ slopeLipSet f α β N) (hc2 : c.snd ∈ slopeLipSet f α β N)
    (hP : deriv f c.snd ≠ deriv f c.fst) :
    let L := c.snd - c.fst
    let P := deriv f c.snd - deriv f c.fst
    let τ := L - (f c.snd - f c.fst - deriv f c.fst * L) / P
    0 < P ∧ τ ∈ Set.Ioo 0 L ∧ ∀ t, Real.triangleDensity L P τ t ≤ 4 * (N : ℝ) := by
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  have hmono_le : deriv f c.fst ≤ deriv f c.snd := by
    rw [← rightDeriv_eq_deriv_of_differentiableAt hc1.2.1,
      ← rightDeriv_eq_deriv_of_differentiableAt hc2.2.1]
    exact monotoneOn_rightDeriv_Ioo hf (hsub hc1.1) (hsub hc2.1) c.lt.le
  have hP_pos : 0 < deriv f c.snd - deriv f c.fst :=
    sub_pos.mpr (lt_of_le_of_ne hmono_le (Ne.symm hP))
  obtain ⟨hτ_mem, hbd⟩ := component_secant_bounds hf haα hβb c.lt hc1 hc2 hP_pos
  exact ⟨hP_pos, hτ_mem, hbd⟩

private noncomputable def componentSlope (f : ℝ → ℝ) {U : Set ℝ}
    (c : Real.OpenIntervalComponent U) : ℝ → ℝ :=
  if deriv f c.snd = deriv f c.fst then
    fun _ ↦ deriv f c.fst
  else
    let L := c.snd - c.fst
    let P := deriv f c.snd - deriv f c.fst
    let τ := L - (f c.snd - f c.fst - deriv f c.fst * L) / P
    fun x ↦ deriv f c.fst + ∫ t in (0 : ℝ)..(x - c.fst), Real.triangleDensity L P τ t

private lemma componentSlope_fst (f : ℝ → ℝ) {U : Set ℝ} (c : Real.OpenIntervalComponent U) :
    componentSlope f c c.fst = deriv f c.fst := by
  dsimp [componentSlope]
  split_ifs <;> simp

private lemma componentSlope_snd {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {U : Set ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (c : Real.OpenIntervalComponent U)
    (hc1 : c.fst ∈ slopeLipSet f α β N) (hc2 : c.snd ∈ slopeLipSet f α β N) :
    componentSlope f c c.snd = deriv f c.snd := by
  dsimp [componentSlope]
  split_ifs with hP
  · exact hP.symm
  · obtain ⟨hP_pos, hτ_mem, _⟩ := component_secant_params hf haα hβb c hc1 hc2 hP
    set L : ℝ := c.snd - c.fst
    set P : ℝ := deriv f c.snd - deriv f c.fst
    set τ : ℝ := L - (f c.snd - f c.fst - deriv f c.fst * L) / P
    change deriv f c.fst + ∫ t in (0 : ℝ)..L, Real.triangleDensity L P τ t = deriv f c.snd
    rw [Real.integral_triangleDensity c.length_pos hP_pos hτ_mem]
    ring

private lemma componentSlope_integral {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {U : Set ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (c : Real.OpenIntervalComponent U)
    (hc1 : c.fst ∈ slopeLipSet f α β N) (hc2 : c.snd ∈ slopeLipSet f α β N) :
    ∫ x in c.fst..c.snd, componentSlope f c x = f c.snd - f c.fst := by
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  dsimp [componentSlope]
  split_ifs with hP
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlow : deriv f c.fst ≤ (f c.snd - f c.fst) / (c.snd - c.fst) :=
      rightDeriv_eq_deriv_of_differentiableAt hc1.2.1 ▸
        rightDeriv_le_div_of_convexOn hf (hsub hc1.1) (hsub hc2.1) c.lt
    have hhigh : (f c.snd - f c.fst) / (c.snd - c.fst) ≤ deriv f c.fst :=
      hP ▸ rightDeriv_eq_deriv_of_differentiableAt hc2.2.1 ▸
        div_le_rightDeriv_of_convexOn hf (hsub hc1.1) (hsub hc2.1) c.lt
    linarith [(div_eq_iff c.length_pos.ne').mp (le_antisymm hhigh hlow)]
  · obtain ⟨hP_pos, hτ_mem, _⟩ := component_secant_params hf haα hβb c hc1 hc2 hP
    set L : ℝ := c.snd - c.fst
    set P : ℝ := deriv f c.snd - deriv f c.fst
    set τ : ℝ := L - (f c.snd - f c.fst - deriv f c.fst * L) / P
    set ψ : ℝ → ℝ := Real.triangleDensity L P τ
    have hψ_cont : Continuous ψ := Real.continuous_triangleDensity L P τ
    set F : ℝ → ℝ := fun x ↦ deriv f c.fst * (x - c.fst) +
      Real.trianglePrimitive L 0 0 P τ (x - c.fst)
    have hF_deriv : ∀ x ∈ Set.uIcc c.fst c.snd,
        HasDerivAt F (deriv f c.fst + ∫ t in (0 : ℝ)..(x - c.fst), ψ t) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun z ↦ deriv f c.fst * (z - c.fst)) (deriv f c.fst) x := by
        simpa using ((hasDerivAt_id' x).sub_const c.fst).const_mul (deriv f c.fst)
      have hprim : HasDerivAt (fun z ↦ Real.trianglePrimitive L 0 0 P τ (z - c.fst))
          (∫ t in (0 : ℝ)..(x - c.fst), ψ t) x := by
        have hc := (Real.hasDerivAt_trianglePrimitive L 0 0 P τ (x - c.fst)).comp x
          ((hasDerivAt_id' x).sub_const c.fst)
        rw [zero_add, mul_one] at hc; exact hc
      exact hlin.add hprim
    have hint_cont : Continuous fun x ↦ deriv f c.fst + ∫ t in (0 : ℝ)..(x - c.fst), ψ t :=
      continuous_const.add ((continuous_iff_continuousAt.mpr fun u ↦
        (intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 u)
          hψ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hψ_cont.continuousAt).continuousAt).comp (continuous_id.sub continuous_const))
    change ∫ x in c.fst..c.snd, (deriv f c.fst + ∫ t in (0 : ℝ)..(x - c.fst), ψ t) =
      f c.snd - f c.fst
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hint_cont.intervalIntegrable c.fst c.snd),
      show F c.fst = 0 by simp [F, Real.trianglePrimitive_zero],
      show F c.snd = deriv f c.fst * L + Real.trianglePrimitive L 0 0 P τ L by simp [F, L],
      Real.trianglePrimitive_right c.length_pos hP_pos hτ_mem]
    have hP_ne : P ≠ 0 := hP_pos.ne'
    dsimp [τ]; field_simp; ring

private lemma componentSlope_mono_and_lipschitz {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {U : Set ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (c : Real.OpenIntervalComponent U)
    (hc1 : c.fst ∈ slopeLipSet f α β N) (hc2 : c.snd ∈ slopeLipSet f α β N) :
    Monotone (componentSlope f c) ∧ LipschitzWith (4 * N) (componentSlope f c) := by
  refine lipschitzWith_of_monotone_sub_le fun x y hxy ↦ ?_
  dsimp [componentSlope]
  split_ifs with hP
  · exact ⟨le_rfl, by rw [sub_self]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)⟩
  · obtain ⟨_, _, hbd⟩ := component_secant_params hf haα hβb c hc1 hc2 hP
    set L : ℝ := c.snd - c.fst
    set P : ℝ := deriv f c.snd - deriv f c.fst
    set τ : ℝ := L - (f c.snd - f c.fst - deriv f c.fst * L) / P
    set ψ : ℝ → ℝ := Real.triangleDensity L P τ
    have hψ_cont : Continuous ψ := Real.continuous_triangleDensity L P τ
    have hsub_int :
        (deriv f c.fst + ∫ t in (0 : ℝ)..(y - c.fst), ψ t) -
          (deriv f c.fst + ∫ t in (0 : ℝ)..(x - c.fst), ψ t) =
        ∫ t in (x - c.fst)..(y - c.fst), ψ t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψ_cont.intervalIntegrable 0 (x - c.fst))
        (hψ_cont.intervalIntegrable (x - c.fst) (y - c.fst))
      linarith
    rw [← sub_nonneg, hsub_int]
    have hxy_c : x - c.fst ≤ y - c.fst := sub_le_sub_right hxy c.fst
    refine ⟨intervalIntegral.integral_nonneg hxy_c fun t _ ↦ Real.triangleDensity_nonneg L P τ t,
      ?_⟩
    calc ∫ t in (x - c.fst)..(y - c.fst), ψ t
        ≤ ∫ _ in (x - c.fst)..(y - c.fst), (4 * (N : ℝ)) :=
          intervalIntegral.integral_mono_on hxy_c
            (hψ_cont.intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦ hbd t
      _ = (4 * (N : ℝ)) * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end ComponentInterpolation

/-! ### 4. Global Derivative Assembly, Monotonicity, and Lipschitz Bound -/

section GlobalDerivative

private noncomputable def chooseComponent {E₀ : Set ℝ} (hE₀ : IsClosed E₀) {p₀ q₀ x : ℝ}
    (hxU : x ∈ Set.Ioo p₀ q₀ \ E₀) : Real.OpenIntervalComponent (Set.Ioo p₀ q₀ \ E₀) :=
  Classical.choose (Set.mem_iUnion.mp
    ((Real.OpenIntervalComponent.iUnion_eq (isOpen_Ioo.sdiff hE₀) Set.sdiff_subset).symm ▸ hxU))

private lemma mem_chooseComponent {E₀ : Set ℝ} (hE₀ : IsClosed E₀) {p₀ q₀ x : ℝ}
    (hxU : x ∈ Set.Ioo p₀ q₀ \ E₀) :
    x ∈ Set.Ioo (chooseComponent hE₀ hxU).fst (chooseComponent hE₀ hxU).snd :=
  Classical.choose_spec (Set.mem_iUnion.mp
    ((Real.OpenIntervalComponent.iUnion_eq (isOpen_Ioo.sdiff hE₀) Set.sdiff_subset).symm ▸ hxU))

private noncomputable def globalDeriv (f : ℝ → ℝ) (E₀ : Set ℝ) (hE₀ : IsClosed E₀)
    (p₀ q₀ : ℝ) (x : ℝ) : ℝ := by
  classical
  exact
    if h1 : x ≤ p₀ then deriv f p₀
    else if h2 : q₀ ≤ x then deriv f q₀
    else if hxE : x ∈ E₀ then deriv f x
    else componentSlope f (chooseComponent hE₀ ⟨⟨lt_of_not_ge h1, lt_of_not_ge h2⟩, hxE⟩) x

private lemma globalDeriv_of_le_left {f : ℝ → ℝ} {E₀ : Set ℝ} {hE₀ : IsClosed E₀}
    {p₀ q₀ x : ℝ} (hx : x ≤ p₀) :
    globalDeriv f E₀ hE₀ p₀ q₀ x = deriv f p₀ := by
  classical
  unfold globalDeriv; split_ifs; rfl

private lemma globalDeriv_of_le_right {f : ℝ → ℝ} {E₀ : Set ℝ} {hE₀ : IsClosed E₀}
    {p₀ q₀ x : ℝ} (hpq : p₀ < q₀) (hx : q₀ ≤ x) :
    globalDeriv f E₀ hE₀ p₀ q₀ x = deriv f q₀ := by
  classical
  have h1 : ¬ x ≤ p₀ := not_le.mpr (hpq.trans_le hx)
  unfold globalDeriv; split_ifs; rfl

private lemma globalDeriv_of_mem {f : ℝ → ℝ} {E₀ : Set ℝ} {hE₀ : IsClosed E₀}
    {p₀ q₀ x : ℝ} (hE₀_sub : E₀ ⊆ Set.Icc p₀ q₀) (hx : x ∈ E₀) :
    globalDeriv f E₀ hE₀ p₀ q₀ x = deriv f x := by
  classical
  have hxIcc := hE₀_sub hx
  by_cases h1 : x ≤ p₀
  · rw [globalDeriv_of_le_left h1, le_antisymm h1 hxIcc.1]
  · by_cases h2 : q₀ ≤ x
    · rw [globalDeriv_of_le_right ((lt_of_not_ge h1).trans_le hxIcc.2) h2,
        le_antisymm hxIcc.2 h2]
    · unfold globalDeriv; split_ifs; rfl

private lemma globalDeriv_of_mem_component {f : ℝ → ℝ} {E₀ : Set ℝ} {hE₀ : IsClosed E₀}
    {p₀ q₀ x : ℝ} (c : Real.OpenIntervalComponent (Set.Ioo p₀ q₀ \ E₀))
    (hx : x ∈ Set.Ioo c.fst c.snd) :
    globalDeriv f E₀ hE₀ p₀ q₀ x = componentSlope f c x := by
  classical
  have hxU : x ∈ Set.Ioo p₀ q₀ \ E₀ := c.subset hx
  have h1 : ¬ x ≤ p₀ := not_le.mpr hxU.1.1
  have h2 : ¬ q₀ ≤ x := not_le.mpr hxU.1.2
  have hxE : x ∉ E₀ := hxU.2
  unfold globalDeriv; split_ifs; congr 1
  exact Real.OpenIntervalComponent.eq_of_not_disjoint
    (Set.not_disjoint_iff.mpr ⟨x, mem_chooseComponent hE₀ _, hx⟩)

private lemma globalDeriv_eqOn_component {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {E₀ : Set ℝ}
    (hE₀ : IsClosed E₀) {p₀ q₀ : ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hp₀ : p₀ ∈ E₀) (hq₀ : q₀ ∈ E₀) (hE₀_sub_Icc : E₀ ⊆ Set.Icc p₀ q₀)
    (hE₀_sub_lip : E₀ ⊆ slopeLipSet f α β N)
    (c : Real.OpenIntervalComponent (Set.Ioo p₀ q₀ \ E₀)) :
    Set.EqOn (globalDeriv f E₀ hE₀ p₀ q₀) (componentSlope f c) (Set.Icc c.fst c.snd) := by
  obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem hp₀ hq₀ c
  intro x hx
  rcases hx.1.eq_or_lt with rfl | h1
  · rw [globalDeriv_of_mem hE₀_sub_Icc hc1E, componentSlope_fst]
  · rcases hx.2.eq_or_lt with rfl | h2
    · rw [globalDeriv_of_mem hE₀_sub_Icc hc2E,
        componentSlope_snd hf haα hβb c (hE₀_sub_lip hc1E) (hE₀_sub_lip hc2E)]
    · exact globalDeriv_of_mem_component c ⟨h1, h2⟩

private lemma globalDeriv_snap_spec {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {E₀ : Set ℝ}
    (hE₀ : IsClosed E₀) {p₀ q₀ : ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hp₀ : p₀ ∈ E₀) (hq₀ : q₀ ∈ E₀) (hE₀_sub_Icc : E₀ ⊆ Set.Icc p₀ q₀)
    (hE₀_sub_lip : E₀ ⊆ slopeLipSet f α β N)
    {x : ℝ} (hxIcc : x ∈ Set.Icc p₀ q₀) :
    let d₁ := globalDeriv f E₀ hE₀ p₀ q₀
    let U := Set.Ioo p₀ q₀ \ E₀
    (∃ x' ∈ E₀, x ≤ x' ∧ d₁ x ≤ d₁ x' ∧ d₁ x' - d₁ x ≤ (4 * (N : ℝ)) * (x' - x) ∧
      (x ∈ E₀ → x' = x) ∧ (∀ hxU : x ∈ U, x' = (chooseComponent hE₀ hxU).snd)) ∧
    (∃ y' ∈ E₀, y' ≤ x ∧ d₁ y' ≤ d₁ x ∧ d₁ x - d₁ y' ≤ (4 * (N : ℝ)) * (x - y') ∧
      (x ∈ E₀ → y' = x) ∧ (∀ hxU : x ∈ U, y' = (chooseComponent hE₀ hxU).fst)) := by
  intro d₁ U
  by_cases hxE : x ∈ E₀
  · exact ⟨⟨x, hxE, le_rfl, le_rfl, by simp, fun _ ↦ rfl, fun h ↦ absurd hxE h.2⟩,
      ⟨x, hxE, le_rfl, le_rfl, by simp, fun _ ↦ rfl, fun h ↦ absurd hxE h.2⟩⟩
  · have hxU : x ∈ U := ⟨⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ hxE (h ▸ hp₀)),
      lt_of_le_of_ne hxIcc.2 (fun h ↦ hxE (h.symm ▸ hq₀))⟩, hxE⟩
    set c := chooseComponent hE₀ hxU
    have hxc : x ∈ Set.Ioo c.fst c.snd := mem_chooseComponent hE₀ hxU
    obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem hp₀ hq₀ c
    have heq : Set.EqOn d₁ (componentSlope f c) (Set.Icc c.fst c.snd) :=
      globalDeriv_eqOn_component hE₀ hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip c
    obtain ⟨hmono_c, hlip_c⟩ := componentSlope_mono_and_lipschitz hf haα hβb c
      (hE₀_sub_lip hc1E) (hE₀_sub_lip hc2E)
    have hdx : d₁ x = componentSlope f c x := heq (Set.Ioo_subset_Icc_self hxc)
    have hd1 : d₁ c.fst = componentSlope f c c.fst := heq (left_mem_Icc.mpr c.lt.le)
    have hd2 : d₁ c.snd = componentSlope f c c.snd := heq (right_mem_Icc.mpr c.lt.le)
    refine ⟨⟨c.snd, hc2E, hxc.2.le, ?_, ?_, fun h ↦ absurd h hxE, fun _ ↦ rfl⟩,
      ⟨c.fst, hc1E, hxc.1.le, ?_, ?_, fun h ↦ absurd h hxE, fun _ ↦ rfl⟩⟩
    · rw [hdx, hd2]; exact hmono_c hxc.2.le
    · rw [hdx, hd2]; exact sub_le_mul_of_monotone_lipschitz hmono_c hlip_c hxc.2.le
    · rw [hdx, hd1]; exact hmono_c hxc.1.le
    · rw [hdx, hd1]; exact sub_le_mul_of_monotone_lipschitz hmono_c hlip_c hxc.1.le

private lemma globalDeriv_mono_and_lipschitz_Icc {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {E₀ : Set ℝ}
    (hE₀ : IsClosed E₀) {p₀ q₀ : ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hp₀ : p₀ ∈ E₀) (hq₀ : q₀ ∈ E₀) (hE₀_sub_Icc : E₀ ⊆ Set.Icc p₀ q₀)
    (hE₀_sub_lip : E₀ ⊆ slopeLipSet f α β N) :
    ∀ x y : ℝ, x ∈ Set.Icc p₀ q₀ → y ∈ Set.Icc p₀ q₀ → x ≤ y →
      globalDeriv f E₀ hE₀ p₀ q₀ x ≤ globalDeriv f E₀ hE₀ p₀ q₀ y ∧
        globalDeriv f E₀ hE₀ p₀ q₀ y - globalDeriv f E₀ hE₀ p₀ q₀ x ≤
          (4 * (N : ℝ)) * (y - x) := by
  have hsub : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  set d₁ : ℝ → ℝ := globalDeriv f E₀ hE₀ p₀ q₀
  have hd₁_mem : ∀ z ∈ E₀, d₁ z = deriv f z := fun z hz ↦ globalDeriv_of_mem hE₀_sub_Icc hz
  set U : Set ℝ := Set.Ioo p₀ q₀ \ E₀
  intro x y hxIcc hyIcc hxy
  by_cases hsame : ∃ c : Real.OpenIntervalComponent U,
      x ∈ Set.Icc c.fst c.snd ∧ y ∈ Set.Icc c.fst c.snd
  · obtain ⟨c, hxc, hyc⟩ := hsame
    obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem hp₀ hq₀ c
    have heq : Set.EqOn d₁ (componentSlope f c) (Set.Icc c.fst c.snd) :=
      globalDeriv_eqOn_component hE₀ hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip c
    obtain ⟨hmono_c, hlip_c⟩ := componentSlope_mono_and_lipschitz hf haα hβb c
      (hE₀_sub_lip hc1E) (hE₀_sub_lip hc2E)
    rw [heq hxc, heq hyc]
    exact ⟨hmono_c hxy, sub_le_mul_of_monotone_lipschitz hmono_c hlip_c hxy⟩
  · obtain ⟨⟨x', hx'E, _, hdx1, hdx2, hx'_eqE, hx'_eqU⟩, _⟩ :=
      globalDeriv_snap_spec hE₀ hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip hxIcc
    obtain ⟨_, ⟨y', hy'E, _, hdy1, hdy2, hy'_eqE, hy'_eqU⟩⟩ :=
      globalDeriv_snap_spec hE₀ hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip hyIcc
    have hx'y' : x' ≤ y' := by
      by_contra! hy'x'
      by_cases hxE : x ∈ E₀
      · have hyE : y ∉ E₀ := fun hyE ↦ by linarith [hx'_eqE hxE, hy'_eqE hyE]
        have hyU : y ∈ U := ⟨⟨lt_of_le_of_ne hyIcc.1 (fun h ↦ hyE (h ▸ hp₀)),
          lt_of_le_of_ne hyIcc.2 (fun h ↦ hyE (h.symm ▸ hq₀))⟩, hyE⟩
        set c₂ := chooseComponent hE₀ hyU
        exact (c₂.subset ⟨by linarith [hx'_eqE hxE, hy'_eqU hyU],
          hxy.trans_lt (mem_chooseComponent hE₀ hyU).2⟩).2 hxE
      · have hxU : x ∈ U := ⟨⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ hxE (h ▸ hp₀)),
          lt_of_le_of_ne hxIcc.2 (fun h ↦ hxE (h.symm ▸ hq₀))⟩, hxE⟩
        set c₁ := chooseComponent hE₀ hxU
        have hxc₁ : x ∈ Set.Ioo c₁.fst c₁.snd := mem_chooseComponent hE₀ hxU
        by_cases hyE : y ∈ E₀
        · exact (c₁.subset ⟨hxc₁.1.trans_le hxy, by linarith [hx'_eqU hxU, hy'_eqE hyE]⟩).2 hyE
        · have hyU : y ∈ U := ⟨⟨lt_of_le_of_ne hyIcc.1 (fun h ↦ hyE (h ▸ hp₀)),
            lt_of_le_of_ne hyIcc.2 (fun h ↦ hyE (h.symm ▸ hq₀))⟩, hyE⟩
          set c₂ := chooseComponent hE₀ hyU
          have hyc₂ : y ∈ Set.Ioo c₂.fst c₂.snd := mem_chooseComponent hE₀ hyU
          have hcne : c₁ ≠ c₂ := fun hcc ↦
            hsame ⟨c₁, Set.Ioo_subset_Icc_self hxc₁, hcc ▸ Set.Ioo_subset_Icc_self hyc₂⟩
          have hmax_lt : max c₁.fst c₂.fst < min c₁.snd c₂.snd :=
            max_lt (lt_min c₁.lt (hxc₁.1.trans_le (hxy.trans hyc₂.2.le)))
              (lt_min (by linarith [hx'_eqU hxU, hy'_eqU hyU]) c₂.lt)
          set m : ℝ := (max c₁.fst c₂.fst + min c₁.snd c₂.snd) / 2
          have hm_eq : m = (max c₁.fst c₂.fst + min c₁.snd c₂.snd) / 2 := rfl
          exact Set.disjoint_left.mp (Real.OpenIntervalComponent.pairwise_disjoint hcne)
            ⟨by linarith [hm_eq, le_max_left c₁.fst c₂.fst],
              by linarith [hm_eq, min_le_left c₁.snd c₂.snd]⟩
            ⟨by linarith [hm_eq, le_max_right c₁.fst c₂.fst],
              by linarith [hm_eq, min_le_right c₁.snd c₂.snd]⟩
    have hmid1 : d₁ x' ≤ d₁ y' := by
      rw [hd₁_mem _ hx'E, hd₁_mem _ hy'E,
        ← rightDeriv_eq_deriv_of_differentiableAt (hE₀_sub_lip hx'E).2.1,
        ← rightDeriv_eq_deriv_of_differentiableAt (hE₀_sub_lip hy'E).2.1]
      exact monotoneOn_rightDeriv_Ioo hf (hsub (hE₀_sub_lip hx'E).1)
        (hsub (hE₀_sub_lip hy'E).1) hx'y'
    have hmid2 : d₁ y' - d₁ x' ≤ (4 * (N : ℝ)) * (y' - x') := by
      have hle_deriv : deriv f x' ≤ deriv f y' := by
        rw [← hd₁_mem _ hx'E, ← hd₁_mem _ hy'E]; exact hmid1
      rw [hd₁_mem _ hx'E, hd₁_mem _ hy'E]
      have hbd := (hE₀_sub_lip hx'E).2.2 y' (hE₀_sub_lip hy'E).1
      rw [rightDeriv_eq_deriv_of_differentiableAt (hE₀_sub_lip hy'E).2.1,
        abs_of_nonneg (sub_nonneg.mpr hx'y'), abs_of_nonneg (sub_nonneg.mpr hle_deriv)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) N]) (sub_nonneg.mpr hx'y'))
    exact ⟨hdx1.trans (hmid1.trans hdy1), by linarith⟩

private lemma globalDeriv_mono_and_lipschitz {a b α β : ℝ} {f : ℝ → ℝ} {N : ℕ} {E₀ : Set ℝ}
    (hE₀ : IsClosed E₀) {p₀ q₀ : ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) (haα : a < α) (hβb : β < b)
    (hp₀ : p₀ ∈ E₀) (hq₀ : q₀ ∈ E₀) (hpq : p₀ < q₀) (hE₀_sub_Icc : E₀ ⊆ Set.Icc p₀ q₀)
    (hE₀_sub_lip : E₀ ⊆ slopeLipSet f α β N) :
    Monotone (globalDeriv f E₀ hE₀ p₀ q₀) ∧
      LipschitzWith (4 * N) (globalDeriv f E₀ hE₀ p₀ q₀) := by
  set d₁ : ℝ → ℝ := globalDeriv f E₀ hE₀ p₀ q₀
  have hd₁_left : ∀ z ≤ p₀, d₁ z = deriv f p₀ := fun z hz ↦ globalDeriv_of_le_left hz
  have hd₁_right : ∀ z, q₀ ≤ z → d₁ z = deriv f q₀ := fun z hz ↦ globalDeriv_of_le_right hpq hz
  have h_Icc := globalDeriv_mono_and_lipschitz_Icc hE₀ hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip
  let π : ℝ → ℝ := fun x ↦ max p₀ (min q₀ x)
  have hπ_mem : ∀ x, π x ∈ Set.Icc p₀ q₀ := fun x ↦
    ⟨le_max_left _ _, max_le hpq.le (min_le_left _ _)⟩
  have hd₁_π : ∀ x, d₁ x = d₁ (π x) := by
    intro x
    by_cases h1 : x ≤ p₀
    · rw [hd₁_left x h1]; dsimp [π]
      rw [min_eq_right (h1.trans hpq.le), max_eq_left h1, hd₁_left p₀ le_rfl]
    · by_cases h2 : q₀ ≤ x
      · rw [hd₁_right x h2]; dsimp [π]
        rw [min_eq_left h2, max_eq_right hpq.le, hd₁_right q₀ le_rfl]
      · dsimp [π]; rw [min_eq_right (le_of_not_ge h2), max_eq_right (le_of_not_ge h1)]
  have hπ_mono : Monotone π := fun x y hxy ↦ max_le_max_left p₀ (min_le_min_left q₀ hxy)
  have hπ_sub : ∀ x y : ℝ, x ≤ y → π y - π x ≤ y - x := by
    intro x y hxy; dsimp [π]
    rcases le_total x p₀ with hx1 | hx1 <;> rcases le_total y p₀ with hy1 | hy1 <;>
      rcases le_total x q₀ with hx2 | hx2 <;> rcases le_total y q₀ with hy2 | hy2 <;>
      simp [hx1, hy1, hx2, hy2, hpq.le] <;> linarith
  refine lipschitzWith_of_monotone_sub_le fun x y hxy ↦ ?_
  obtain ⟨hmono, hle⟩ := h_Icc (π x) (π y) (hπ_mem x) (hπ_mem y) (hπ_mono hxy)
  rw [hd₁_π x, hd₁_π y]
  exact ⟨hmono, hle.trans (mul_le_mul_of_nonneg_left (hπ_sub x y hxy) (by positivity))⟩

end GlobalDerivative

/-! ### 5. One-Dimensional Convex $C^{1,1}$ Lusin Approximation Theorem -/

private lemma c11_lusin_measure_bound (a b α β α₁ β₁ ε : ℝ) {f f₁ : ℝ → ℝ} {N : ℕ}
    {E₀ K₀ : Set ℝ} (hε : 0 < ε) (hα : α - a ≤ ε / 4) (hβ : b - β ≤ ε / 4)
    (hα₁ : α₁ - α ≤ ε / 8) (hβ₁ : β - β₁ ≤ ε / 8)
    (hK₀_eq : K₀ = slopeLipSet f α β N ∩ Set.Icc α₁ β₁) (hE₀_eq : E₀ = Real.perfectKernel K₀)
    (hN_vol : MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) < ENNReal.ofReal (ε / 8))
    (hEq_E₀ : Set.EqOn f f₁ E₀) :
    MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ f₁ x} < ENNReal.ofReal ε := by
  have hdiff_sub : {x ∈ Set.Ioo a b | f x ≠ f₁ x} ⊆
      ((Set.Ioc a α ∪ Set.Ico β b) ∪ (Set.Ioo α α₁ ∪ Set.Ioo β₁ β)) ∪
        ((Set.Ioo α β \ slopeLipSet f α β N) ∪ (K₀ \ E₀)) := by
    intro x ⟨hxab, hxne⟩
    have hx_not_E₀ : x ∉ E₀ := fun hxE ↦ hxne (hEq_E₀ hxE)
    by_cases h1 : x ≤ α
    · exact Or.inl (Or.inl (Or.inl ⟨hxab.1, h1⟩))
    · by_cases h2 : β ≤ x
      · exact Or.inl (Or.inl (Or.inr ⟨h2, hxab.2⟩))
      · have hxαβ : x ∈ Set.Ioo α β := ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
        by_cases h3 : x < α₁
        · exact Or.inl (Or.inr (Or.inl ⟨hxαβ.1, h3⟩))
        · by_cases h4 : β₁ < x
          · exact Or.inl (Or.inr (Or.inr ⟨h4, hxαβ.2⟩))
          · by_cases hxN : x ∈ slopeLipSet f α β N
            · exact Or.inr (Or.inr ⟨hK₀_eq ▸ ⟨hxN, le_of_not_gt h3, le_of_not_gt h4⟩,
                hx_not_E₀⟩)
            · exact Or.inr (Or.inl ⟨hxαβ, hxN⟩)
  have hv6 : MeasureTheory.volume (K₀ \ E₀) = 0 :=
    hE₀_eq ▸ Real.volume_sdiff_perfectKernel_eq_zero K₀
  have hsum_le : MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ f₁ x} ≤
      (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
        (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) +
        MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) := by
    calc MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ f₁ x}
        ≤ MeasureTheory.volume (((Set.Ioc a α ∪ Set.Ico β b) ∪ (Set.Ioo α α₁ ∪ Set.Ioo β₁ β)) ∪
            ((Set.Ioo α β \ slopeLipSet f α β N) ∪ (K₀ \ E₀))) :=
          MeasureTheory.measure_mono hdiff_sub
      _ ≤ (MeasureTheory.volume (Set.Ioc a α) + MeasureTheory.volume (Set.Ico β b)) +
            (MeasureTheory.volume (Set.Ioo α α₁) + MeasureTheory.volume (Set.Ioo β₁ β)) +
            (MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) +
              MeasureTheory.volume (K₀ \ E₀)) := by
          refine (MeasureTheory.measure_union_le _ _).trans ?_; gcongr
          · exact (MeasureTheory.measure_union_le _ _).trans
              (add_le_add (MeasureTheory.measure_union_le _ _) (MeasureTheory.measure_union_le _ _))
          · exact MeasureTheory.measure_union_le _ _
      _ ≤ (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
            (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) +
            (MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) + 0) := by
          rw [Real.volume_Ioc, Real.volume_Ico, Real.volume_Ioo, Real.volume_Ioo, hv6]; gcongr
      _ = (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
            (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) +
            MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) := by rw [add_zero]
  have hfin : (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
      (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) ≠ ⊤ := by simp [ENNReal.add_eq_top]
  have h78 : (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
      (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) + ENNReal.ofReal (ε / 8) =
      ENNReal.ofReal (7 * ε / 8) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (hsum_le.trans_lt (h78 ▸ ENNReal.add_lt_add_left hfin hN_vol)).trans_le
    (ENNReal.ofReal_le_ofReal (by linarith))

public section

section LusinTheorem

/-- Every convex function `f : ℝ → ℝ` on a bounded open interval `(a, b)` admits a globally convex,
everywhere differentiable approximation `f₁ : ℝ → ℝ` with globally Lipschitz derivative `deriv f₁`
such that the disagreement set `{x ∈ Set.Ioo a b | f x ≠ f₁ x}` has Lebesgue measure strictly less
than `ENNReal.ofReal ε`. -/
theorem ConvexOn.exists_c11_lusin_oneDim {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioo a b) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f₁ : ℝ → ℝ) (K : ℝ≥0),
      ConvexOn ℝ Set.univ f₁ ∧ Differentiable ℝ f₁ ∧ LipschitzWith K (deriv f₁) ∧
        MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ f₁ x} < ENNReal.ofReal ε := by
  classical
  set δ₀ : ℝ := min (ε / 4) ((b - a) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith)
  set α : ℝ := a + δ₀
  set β : ℝ := b - δ₀
  have haα : a < α := lt_add_of_pos_right a hδ₀_pos
  have hαβ : α < β := by dsimp [α, β]; linarith [min_le_right (ε / 4) ((b - a) / 4)]
  have hβb : β < b := sub_lt_self b hδ₀_pos
  have hsub_Icc : Set.Icc α β ⊆ Set.Ioo a b := fun z hz ↦ ⟨haα.trans_le hz.1, hz.2.trans_lt hβb⟩
  set δ₁ : ℝ := min (ε / 8) ((β - α) / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by linarith)
  set α₁ : ℝ := α + δ₁
  set β₁ : ℝ := β - δ₁
  have hα₁ : α < α₁ := lt_add_of_pos_right α hδ₁_pos
  have hα₁β₁ : α₁ < β₁ := by dsimp [α₁, β₁]; linarith [min_le_right (ε / 8) ((β - α) / 4)]
  have hβ₁ : β₁ < β := sub_lt_self β hδ₁_pos
  set η : ℝ≥0∞ := min (ENNReal.ofReal (ε / 8)) (ENNReal.ofReal ((β₁ - α₁) / 2))
  obtain ⟨N, hN_vol⟩ := exists_nat_volume_sdiff_slopeLipSet_lt hf haα hβb (η := η)
    (lt_min (ENNReal.ofReal_pos.mpr (by positivity)) (ENNReal.ofReal_pos.mpr (by linarith)))
  set K₀ : Set ℝ := slopeLipSet f α β N ∩ Set.Icc α₁ β₁
  have hK₀_compact : IsCompact K₀ := isCompact_slopeLipSet_inter_Icc N hf haα hβb hα₁ hβ₁
  set E₀ : Set ℝ := Real.perfectKernel K₀
  have hE₀_closed : IsClosed E₀ := Real.isClosed_perfectKernel hK₀_compact.isClosed
  have hE₀_compact : IsCompact E₀ := Real.isCompact_perfectKernel hK₀_compact
  have hE₀_sub_lip : E₀ ⊆ slopeLipSet f α β N :=
    (Real.perfectKernel_subset K₀).trans Set.inter_subset_left
  have hK₀_pos : 0 < MeasureTheory.volume K₀ := by
    by_contra! hle
    have hsub_union : Set.Ioo α₁ β₁ ⊆ K₀ ∪ (Set.Ioo α β \ slopeLipSet f α β N) := fun x hx ↦
      by_cases (fun hxN : x ∈ slopeLipSet f α β N ↦ Or.inl ⟨hxN, Set.Ioo_subset_Icc_self hx⟩)
        (fun hxN ↦ Or.inr ⟨⟨hα₁.trans hx.1, hx.2.trans hβ₁⟩, hxN⟩)
    have hvol_le : ENNReal.ofReal (β₁ - α₁) < ENNReal.ofReal ((β₁ - α₁) / 2) := calc
      ENNReal.ofReal (β₁ - α₁) = MeasureTheory.volume (Set.Ioo α₁ β₁) := Real.volume_Ioo.symm
      _ ≤ MeasureTheory.volume (K₀ ∪ (Set.Ioo α β \ slopeLipSet f α β N)) :=
          MeasureTheory.measure_mono hsub_union
      _ ≤ MeasureTheory.volume K₀ + MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (Set.Ioo α β \ slopeLipSet f α β N) := by
          rw [le_antisymm hle zero_le, zero_add]
      _ < η := hN_vol
      _ ≤ ENNReal.ofReal ((β₁ - α₁) / 2) := min_le_right _ _
    exact (not_lt.mpr (ENNReal.ofReal_le_ofReal (by linarith))) hvol_le
  have hE₀_ne : E₀.Nonempty := Real.nonempty_perfectKernel_of_volume_pos hK₀_pos
  set p₀ : ℝ := sInf E₀
  set q₀ : ℝ := sSup E₀
  have hp₀ : p₀ ∈ E₀ := hE₀_compact.sInf_mem hE₀_ne
  have hq₀ : q₀ ∈ E₀ := hE₀_compact.sSup_mem hE₀_ne
  have hE₀_sub_Icc : E₀ ⊆ Set.Icc p₀ q₀ := fun x hx ↦
    ⟨csInf_le hE₀_compact.bddBelow hx, le_csSup hE₀_compact.bddAbove hx⟩
  have hpq : p₀ < q₀ := by
    obtain ⟨y, ⟨_, hyE⟩, hyne⟩ := Real.no_isolated_points_perfectKernel K₀ p₀ hp₀ 1 one_pos
    exact lt_of_le_of_ne (hE₀_sub_Icc hyE).1 (Ne.symm hyne) |>.trans_le (hE₀_sub_Icc hyE).2
  set d₁ : ℝ → ℝ := globalDeriv f E₀ hE₀_closed p₀ q₀
  obtain ⟨hd₁_mono, hd₁_lip⟩ := globalDeriv_mono_and_lipschitz hE₀_closed hf haα hβb hp₀ hq₀ hpq
    hE₀_sub_Icc hE₀_sub_lip
  have hd₁_cont : Continuous d₁ := hd₁_lip.continuous
  set f₁ : ℝ → ℝ := fun x ↦ f p₀ + ∫ t in p₀..x, d₁ t
  have hf₁_hasDeriv : ∀ x, HasDerivAt f₁ (d₁ x) x := fun x ↦ by
    simpa [f₁] using (intervalIntegral.integral_hasDerivAt_right (hd₁_cont.intervalIntegrable p₀ x)
      hd₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hd₁_cont.continuousAt).const_add (f p₀)
  have hf₁_diff : Differentiable ℝ f₁ := fun x ↦ (hf₁_hasDeriv x).differentiableAt
  have hf₁_deriv : deriv f₁ = d₁ := funext fun x ↦ (hf₁_hasDeriv x).deriv
  have hEq_E₀ : Set.EqOn f f₁ E₀ := by
    set φ : ℝ → ℝ := fun t ↦ derivWithin f (Set.Ioi t) t
    have hφ_int : IntegrableOn φ (Set.Icc p₀ q₀) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpq.le).mp
        (intervalIntegral_rightDeriv_eq_sub hf hsub_Icc (hE₀_sub_lip hp₀).1
          (hE₀_sub_lip hq₀).1 hpq.le).1
    have hEq_deriv : Set.EqOn φ d₁ E₀ := fun x hx ↦ by
      change φ x = globalDeriv f E₀ hE₀_closed p₀ q₀ x
      rw [globalDeriv_of_mem hE₀_sub_Icc hx]
      exact rightDeriv_eq_deriv_of_differentiableAt (hE₀_sub_lip hx).2.1
    have hcomp : ∀ c : Real.OpenIntervalComponent (Set.Ioo p₀ q₀ \ E₀),
        ∫ x in c.fst..c.snd, φ x = ∫ x in c.fst..c.snd, d₁ x := fun c ↦ by
      obtain ⟨hc1E, hc2E⟩ := component_endpoints_mem hp₀ hq₀ c
      rw [(intervalIntegral_rightDeriv_eq_sub hf hsub_Icc (hE₀_sub_lip hc1E).1
        (hE₀_sub_lip hc2E).1 c.lt.le).2, intervalIntegral.integral_congr (Set.uIcc_of_le c.lt.le ▸
          globalDeriv_eqOn_component hE₀_closed hf haα hβb hp₀ hq₀ hE₀_sub_Icc hE₀_sub_lip c),
        componentSlope_integral hf haα hβb c (hE₀_sub_lip hc1E) (hE₀_sub_lip hc2E)]
    have hint_eq := MeasureTheory.intervalIntegral_eq_of_eqOn_of_component_eq hE₀_sub_Icc
      hE₀_closed hp₀ hq₀ hφ_int hd₁_cont.integrableOn_Icc hEq_deriv hcomp
    intro x hx
    have hf_sub : ∫ s in p₀..x, φ s = f x - f p₀ :=
      (intervalIntegral_rightDeriv_eq_sub hf hsub_Icc (hE₀_sub_lip hp₀).1
        (hE₀_sub_lip hx).1 (hE₀_sub_Icc hx).1).2
    have hd_sub : ∫ s in p₀..x, d₁ s = f x - f p₀ := (hint_eq x hx).symm.trans hf_sub
    dsimp [f₁]; linarith
  refine ⟨f₁, 4 * N, Monotone.convexOn_univ_of_deriv hf₁_diff (hf₁_deriv ▸ hd₁_mono),
    hf₁_diff, hf₁_deriv ▸ hd₁_lip, ?_⟩
  exact c11_lusin_measure_bound a b α β α₁ β₁ ε hε
    (by dsimp [α]; linarith [min_le_left (ε / 4) ((b - a) / 4)])
    (by dsimp [β]; linarith [min_le_left (ε / 4) ((b - a) / 4)])
    (by dsimp [α₁]; linarith [min_le_left (ε / 8) ((β - α) / 4)])
    (by dsimp [β₁]; linarith [min_le_left (ε / 8) ((β - α) / 4)])
    rfl rfl (lt_of_lt_of_le hN_vol (min_le_left _ _)) hEq_E₀

end LusinTheorem

/-! ### 6. Higher-Dimensional Convex $C^2$-Lusin Obstruction Conjecture -/

namespace Convex

/-- **Higher-dimensional convex $C^2$-Lusin obstruction conjecture**: for
every integer dimension `n ≥ 2`, there exist a convex function `f` on the open Euclidean unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` and a positive constant `m > 0` such that every
twice continuously differentiable convex function `g` on the open unit ball differs from `f` on a
subset of Lebesgue measure at least `ENNReal.ofReal m`. -/
@[expose] def C2LusinBallObstructionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ),
      0 < m ∧ ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) f ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) g →
        ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        ENNReal.ofReal m ≤
          MeasureTheory.volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x}

/-- Definitional unfolding of `Convex.C2LusinBallObstructionConjecture`. -/
theorem c2LusinBallObstructionConjecture_def :
    C2LusinBallObstructionConjecture = (∀ n : ℕ, 2 ≤ n →
      ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ),
        0 < m ∧ ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) f ∧
        ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
          ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) g →
          ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
          ENNReal.ofReal m ≤ MeasureTheory.volume
            {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x}) := rfl

/-- Logical characterization of `Convex.C2LusinBallObstructionConjecture`. -/
@[simp, grind =]
theorem c2LusinBallObstructionConjecture_iff :
    C2LusinBallObstructionConjecture ↔ ∀ n : ℕ, 2 ≤ n →
      ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ),
        0 < m ∧ ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) f ∧
        ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
          ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) g →
          ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
          ENNReal.ofReal m ≤ MeasureTheory.volume
            {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x} := Iff.rfl

end Convex

private lemma benchmark_nonvacuity :
    (∃ (f₁ : ℝ → ℝ) (K : ℝ≥0), ConvexOn ℝ Set.univ f₁ ∧ Differentiable ℝ f₁ ∧
      LipschitzWith K (deriv f₁) ∧
      MeasureTheory.volume {x ∈ Set.Ioo (-1 : ℝ) 1 | |x| ≠ f₁ x} < ENNReal.ofReal (1 / 2)) ∧
      ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) norm :=
  ⟨((convexOn_norm (convex_Ioo (-1 : ℝ) 1)).congr fun x _ ↦
      Real.norm_eq_abs x).exists_c11_lusin_oneDim (by norm_num) (by norm_num),
    convexOn_norm (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1)⟩

end
