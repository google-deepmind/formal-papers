module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! # Deterministic Biane Curve, Saddle Point, and Staircase Contour Geometry
Under standard Lean axioms, deterministic real and complex calculus for the Brézin--Hikami contour
integral
attached to a finite real point configuration `a : Fin N → ℝ`: empirical Stieltjes transform,
Biane curve `bianeY`, Louvre lower bound, universal slope bound `9`, unique saddle point,
horizontal convexity, vertical decay, perturbation and wing bounds, and explicit staircase grids.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Core definitions -/
/-- Empirical Stieltjes transform `N⁻¹ ∑ j, (a j - z)⁻¹` of `a : Fin N → ℝ`. -/
def empStieltjes {N : ℕ} (a : Fin N → ℝ) (z : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, ((a j : ℂ) - z)⁻¹

/-- Definitional expansion of `ProbabilityTheory.empStieltjes`. -/
theorem empStieltjes_def {N : ℕ} (a : Fin N → ℝ) (z : ℂ) :
    empStieltjes a z = (N : ℂ)⁻¹ * ∑ j : Fin N, ((a j : ℂ) - z)⁻¹ := (rfl)

/-- Biane-curve inverse-square average `N⁻¹ ∑ j, ((x - a j)² + y²)⁻¹`. -/
def bianeF {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 + y ^ 2)⁻¹

/-- Definitional expansion of `ProbabilityTheory.bianeF`. -/
theorem bianeF_def {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    bianeF a x y = (N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 + y ^ 2)⁻¹ := (rfl)

/-- `bianeF` is even in its second spatial coordinate `y`. -/
@[simp] theorem bianeF_neg_right {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    bianeF a x (-y) = bianeF a x y := by simp [bianeF_def]

/-- `bianeF` is nonnegative everywhere. -/
theorem bianeF_nonneg {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) : 0 ≤ bianeF a x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Fourth-power Biane sum `N⁻¹ ∑ j, (((x - a j)² + y²)²)⁻¹`. -/
def bianeS2 {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (((x - a j) ^ 2 + y ^ 2) ^ 2)⁻¹

/-- Definitional expansion of `ProbabilityTheory.bianeS2`. -/
theorem bianeS2_def {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    bianeS2 a x y = (N : ℝ)⁻¹ * ∑ j : Fin N, (((x - a j) ^ 2 + y ^ 2) ^ 2)⁻¹ := (rfl)

/-- `bianeS2` is even in its second spatial coordinate `y`. -/
@[simp] theorem bianeS2_neg_right {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    bianeS2 a x (-y) = bianeS2 a x y := by simp [bianeS2_def]

/-- `bianeS2` is nonnegative everywhere. -/
theorem bianeS2_nonneg {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) : 0 ≤ bianeS2 a x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Real part of the Brézin--Hikami phase function at energy `E` and time `t`. -/
def bianeRePhi {N : ℕ} (a : Fin N → ℝ) (E t : ℝ) (z : ℂ) : ℝ :=
  ((z.re - E) ^ 2 - z.im ^ 2) / (2 * t) +
    (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((z.re - a j) ^ 2 + z.im ^ 2)

/-- Definitional expansion of `ProbabilityTheory.bianeRePhi`. -/
theorem bianeRePhi_def {N : ℕ} (a : Fin N → ℝ) (E t : ℝ) (z : ℂ) :
    bianeRePhi a E t z = ((z.re - E) ^ 2 - z.im ^ 2) / (2 * t) +
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((z.re - a j) ^ 2 + z.im ^ 2) := (rfl)

/-- Evaluation of `bianeRePhi` at a complex number `⟨x, y⟩`. -/
theorem bianeRePhi_mk {N : ℕ} (a : Fin N → ℝ) (E t x y : ℝ) :
    bianeRePhi a E t ⟨x, y⟩ = ((x - E) ^ 2 - y ^ 2) / (2 * t) +
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x - a j) ^ 2 + y ^ 2) := (rfl)

/-- `bianeRePhi` is invariant under complex conjugation. -/
@[simp] theorem bianeRePhi_conj {N : ℕ} (a : Fin N → ℝ) (E t : ℝ) (z : ℂ) :
    bianeRePhi a E t (starRingEnd ℂ z) = bianeRePhi a E t z := by simp [bianeRePhi_def]

/-- `bianeRePhi` at `⟨x, -y⟩` equals `bianeRePhi` at `⟨x, y⟩`. -/
@[simp] theorem bianeRePhi_mk_neg {N : ℕ} (a : Fin N → ℝ) (E t x y : ℝ) :
    bianeRePhi a E t ⟨x, -y⟩ = bianeRePhi a E t ⟨x, y⟩ := by simp [bianeRePhi_mk]

/-- `bianeRePhi` depends only on `|z.im|`. -/
theorem bianeRePhi_eq_abs_im {N : ℕ} (a : Fin N → ℝ) (E t : ℝ) (z : ℂ) :
    bianeRePhi a E t z = bianeRePhi a E t ⟨z.re, |z.im|⟩ := by simp [bianeRePhi_def, sq_abs]

/-- Height `y > 0` of the Biane curve `bianeF a x y = t⁻¹`. -/
def bianeY {N : ℕ} (a : Fin N → ℝ) (t x : ℝ) : ℝ :=
  Classical.epsilon fun y : ℝ ↦ 0 < y ∧ bianeF a x y = t⁻¹

/-- Definitional expansion of `ProbabilityTheory.bianeY`. -/
theorem bianeY_def {N : ℕ} (a : Fin N → ℝ) (t x : ℝ) :
    bianeY a t x = Classical.epsilon fun y : ℝ ↦ 0 < y ∧ bianeF a x y = t⁻¹ := (rfl)

/-! ### Basic algebraic and analytic identities -/

/-- Exact imaginary part of `empStieltjes a ⟨x, y⟩`. -/
theorem empStieltjes_im_eq_mul_bianeF {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    (empStieltjes a ⟨x, y⟩).im = y * bianeF a x y := by
  rw [empStieltjes_def, bianeF_def, show ((N : ℂ)⁻¹ : ℂ) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    mul_left_comm y (N : ℝ)⁻¹, Complex.im_sum]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.inv_im, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    zero_sub, neg_neg, Complex.normSq_apply, ← sq, neg_sq, div_eq_mul_inv]
  rw [show (a j - x) ^ 2 = (x - a j) ^ 2 by ring]

/-- Exact real part of `empStieltjes a ⟨x, y⟩`. -/
theorem empStieltjes_re_eq {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    (empStieltjes a ⟨x, y⟩).re = -(N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) := by
  rw [empStieltjes_def, show ((N : ℂ)⁻¹ : ℂ) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, ← mul_neg, Complex.re_sum,
    ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.inv_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    zero_sub, Complex.normSq_apply, ← sq, neg_sq]
  rw [show (a j - x) ^ 2 = (x - a j) ^ 2 by ring, ← neg_div]; congr 1; ring

/-- Modulus of the Brézin--Hikami integrand factor equals `exp (N * bianeRePhi a E t z)`. -/
theorem norm_exp_mul_prod_eq_exp_bianeRePhi {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (E t : ℝ)
    {z : ℂ} (hz : ∀ j : Fin N, z ≠ (a j : ℂ)) :
    ‖Complex.exp ((N : ℂ) * (z - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
        ∏ j : Fin N, (z - (a j : ℂ))‖ =
      Real.exp ((N : ℝ) * bianeRePhi a E t z) := by
  rw [norm_mul, Complex.norm_exp, norm_prod, bianeRePhi_def, mul_add, Real.exp_add]
  congr 1
  · congr 1
    rw [show (N : ℂ) * (z - (E : ℂ)) ^ 2 / (2 * (t : ℂ)) =
        (((N : ℝ) / (2 * t) : ℝ) : ℂ) * (z - (E : ℂ)) ^ 2 by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero]
    ring
  · have hterm : ∀ j : Fin N, ‖z - (a j : ℂ)‖ =
        Real.exp ((2 : ℝ)⁻¹ * Real.log ((z.re - a j) ^ 2 + z.im ^ 2)) := fun j ↦ by
      have hnsq : ‖z - (a j : ℂ)‖ ^ 2 = (z.re - a j) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq]
      have hpos : 0 < (z.re - a j) ^ 2 + z.im ^ 2 :=
        hnsq ▸ sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz j)))
      rw [← Real.sqrt_sq (norm_nonneg _), hnsq, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos hpos, mul_comm, one_div]
    simp_rw [hterm, ← Real.exp_sum]; congr 1
    rw [← Finset.mul_sum]; field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- For a Hermitian matrix `A`, `empStieltjes hA.eigenvalues₀ z` coincides with the resolvent
transform of its empirical spectral measure. -/
theorem empStieltjes_eigenvalues₀_eq_resolventTransform {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (z : ℂ) :
    empStieltjes hA.eigenvalues₀ z = resolventTransform (A.spectralMeasure hA : Measure ℝ) z := by
  rw [empStieltjes_def, resolventTransform_apply,
    Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, Complex.real_smul]
  simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Cast-indexed variant of `empStieltjes_eigenvalues₀_eq_resolventTransform`. -/
theorem empStieltjes_eigenvalues₀_cast_eq_resolventTransform {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (z : ℂ) :
    empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) z =
      resolventTransform (A.spectralMeasure hA : Measure ℝ) z := by
  rw [← empStieltjes_eigenvalues₀_eq_resolventTransform hA z, empStieltjes_def, empStieltjes_def]
  congr 1
  · rw [Fintype.card_fin]
  · exact (Fintype.sum_equiv (finCongr (Fintype.card_fin N)) _ _ fun i ↦ by
      rw [show (finCongr (Fintype.card_fin N) i).cast (Fintype.card_fin N).symm = i by
        ext; simp]).symm

/-! ### Private calculus helpers -/

private lemma hasDerivAt_sq_sub (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - c) ^ 2) (2 * (x - c)) x :=
  (((hasDerivAt_id x).sub_const c).pow 2).congr_deriv (by simp)

private lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ (f u) ^ 2) (2 * f x * f') x :=
  (h.pow 2).congr_deriv (by simp)

private lemma nonneg_of_deriv_sign {a b x₀ : ℝ} {f f' : ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hf0 : f x₀ = 0) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hpos : ∀ u ∈ Ioo x₀ b, 0 ≤ f' u) (hneg : ∀ u ∈ Ioo a x₀, f' u ≤ 0)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ f x := by
  rcases le_total x₀ x with hle | hle
  · have hmono : MonotoneOn f (Icc x₀ b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hf_cont.mono fun _ hu ↦ ⟨le_trans hx₀.1 hu.1, hu.2⟩) (f' := f')
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hf_deriv u ⟨lt_of_le_of_lt hx₀.1 hu.1, hu.2⟩).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; exact hpos u hu)
    linarith [hmono ⟨le_rfl, hx₀.2⟩ ⟨hle, hx.2⟩ hle]
  · have hanti : AntitoneOn f (Icc a x₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hf_cont.mono fun _ hu ↦ ⟨hu.1, le_trans hu.2 hx₀.2⟩) (f' := f')
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hf_deriv u ⟨hu.1, lt_of_lt_of_le hu.2 hx₀.2⟩).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; exact hneg u hu)
    linarith [hanti ⟨hx.1, hle⟩ ⟨hx₀.1, le_rfl⟩ hle]

private lemma abs_sub_le_of_abs_hasDerivAt_le {a b C : ℝ} {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_bound : ∀ x ∈ Ioo a b, |f' x| ≤ C) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) :
    |f x₁ - f x₂| ≤ C * |x₁ - x₂| := by
  have hmono : ∀ s : ℝ, |s| = 1 → MonotoneOn (fun x ↦ C * x + s * f x) (Icc a b) := fun s hs ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuous_const.mul continuous_id).continuousOn.add (continuousOn_const.mul hf_cont))
      (f' := fun x ↦ C + s * f' x)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact ((((hasDerivAt_id x).const_mul C).congr_deriv (mul_one C)).add
          ((hf_deriv x hx).const_mul s)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have h1 : |s * f' x| ≤ C := by rw [abs_mul, hs, one_mul]; exact hf'_bound x hx
        linarith [(abs_le.mp h1).1])
  have hp := hmono 1 (by norm_num); have hn := hmono (-1) (by norm_num)
  rcases le_total x₁ x₂ with hle | hle
  · rw [abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
    constructor <;> linarith [hp hx₁ hx₂ hle, hn hx₁ hx₂ hle]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
    constructor <;> linarith [hp hx₂ hx₁ hle, hn hx₂ hx₁ hle]

private lemma bianeF_strictAnti_right {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (x : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (h12 : y₁ < y₂) : bianeF a x y₂ < bianeF a x y₁ := by
  rw [bianeF_def, bianeF_def]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun j _ ↦ inv_strictAnti₀ (by positivity) (by nlinarith : (x - a j) ^ 2 + y₁ ^ 2 < _))
    (inv_pos.mpr (Nat.cast_pos.mpr hN))

private lemma continuousOn_bianeF_right {N : ℕ} (a : Fin N → ℝ) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (bianeF a x) (Ici c) := by
  rw [show bianeF a x = fun y ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 + y ^ 2)⁻¹ from
    funext (bianeF_def a x)]
  refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun _ _ ↦
    ContinuousOn.inv₀ (continuousOn_const.add (continuous_pow 2).continuousOn) fun y hy ↦ ?_)
  have hy0 : 0 < y := lt_of_lt_of_le hc hy; positivity

private lemma continuous_bianeF_left {N : ℕ} (a : Fin N → ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x ↦ bianeF a x y) := by
  rw [show (fun x ↦ bianeF a x y) = fun x ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 + y ^ 2)⁻¹ from
    funext fun x ↦ bianeF_def a x y]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ Continuous.inv₀
    (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun _ ↦ by positivity)

private lemma bianeF_sub_double_le {N : ℕ} (a : Fin N → ℝ) (x y : ℝ) :
    bianeF a x y - bianeF a x (2 * y) ≤ 3 * y ^ 2 * bianeS2 a x y := by
  rw [bianeF_def, bianeF_def, bianeS2_def, ← mul_sub, ← Finset.sum_sub_distrib,
    mul_left_comm (3 * y ^ 2) (N : ℝ)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hd : (x - a j) ^ 2 + y ^ 2 = 0
  · have hy0 : y = 0 := by nlinarith [sq_nonneg (x - a j), sq_nonneg y]
    simp [hy0]
  · have hpos1 : 0 < (x - a j) ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
    have hpos2 : 0 < (x - a j) ^ 2 + (2 * y) ^ 2 := by nlinarith [sq_nonneg y]
    have hident : ((x - a j) ^ 2 + y ^ 2)⁻¹ - ((x - a j) ^ 2 + (2 * y) ^ 2)⁻¹ =
        3 * y ^ 2 / (((x - a j) ^ 2 + y ^ 2) * ((x - a j) ^ 2 + (2 * y) ^ 2)) := by
      rw [inv_sub_inv hpos1.ne' hpos2.ne']; ring
    rw [hident, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [sq_nonneg y, sq_nonneg (x - a j)])

private lemma bianeF_sub_double_ge {N : ℕ} (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x y : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀)) (hy : y ∈ Icc (ρ_lo * t) (ρ_hi * t)) :
    1 / (6 * t) ≤ bianeF a x y - bianeF a x (2 * y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have h1 := (hm_im x hx y ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩).1
  have h2 := (hm_im x hx (2 * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩).2
  rw [empStieltjes_im_eq_mul_bianeF] at h1 h2
  have hb1 : ρ_lo / y ≤ bianeF a x y := (div_le_iff₀ hy_pos).mpr (by linarith)
  have hb2 : bianeF a x (2 * y) ≤ ρ_hi / (2 * y) :=
    (le_div_iff₀ (by positivity : 0 < 2 * y)).mpr (by linarith)
  have hstep1 : ρ_lo / (4 * y) ≤ ρ_lo / y - ρ_hi / (2 * y) := by
    rw [show ρ_lo / y - ρ_hi / (2 * y) = (ρ_lo - ρ_hi / 2) / y by field_simp [hy_pos.ne'],
      show ρ_lo / (4 * y) = (ρ_lo / 4) / y by ring]
    exact div_le_div_of_nonneg_right (by linarith) hy_pos.le
  have hstep2 : 1 / (6 * t) ≤ ρ_lo / (4 * y) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hy.2, hρ_ratio])
  linarith

/-! ### Biane curve, Louvre lower bound, differentiability, and universal slope bound -/

/-- Existence, bounds, imaginary-part identity, and uniqueness of the Biane curve `bianeY a t x`
on `Icc (E - η₀) (E + η₀)`. -/
theorem bianeY_spec {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀)) :
    bianeF a x (bianeY a t x) = t⁻¹ ∧ bianeY a t x ∈ Icc (ρ_lo * t) (ρ_hi * t) ∧
    (empStieltjes a ⟨x, bianeY a t x⟩).im = bianeY a t x / t ∧
    ∀ y > 0, bianeF a x y = t⁻¹ → y = bianeY a t x := by
  have hy_lo_pos : 0 < ρ_lo * t := by positivity
  have hy_hi_pos : 0 < ρ_hi * t := mul_pos (lt_of_lt_of_le hρ_lo hρ_le) ht
  have hF_lo : t⁻¹ ≤ bianeF a x (ρ_lo * t) := by
    have h := (hm_im x hx (ρ_lo * t) ⟨by nlinarith, by nlinarith⟩).1
    rw [empStieltjes_im_eq_mul_bianeF] at h
    exact le_of_mul_le_mul_left (by rwa [mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]) hy_lo_pos
  have hF_hi : bianeF a x (ρ_hi * t) ≤ t⁻¹ := by
    have h := (hm_im x hx (ρ_hi * t) ⟨by nlinarith, by nlinarith⟩).2
    rw [empStieltjes_im_eq_mul_bianeF] at h
    exact le_of_mul_le_mul_left
      (by rwa [mul_assoc ρ_hi t t⁻¹, mul_inv_cancel₀ ht.ne', mul_one]) hy_hi_pos
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc'
    (mul_le_mul_of_nonneg_right hρ_le ht.le)
    ((continuousOn_bianeF_right a x hy_lo_pos).mono fun _ hy ↦ hy.1) ⟨hF_hi, hF_lo⟩
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hy_lo_pos hy₀_mem.1
  have huniq : ∀ y₁ > 0, ∀ y₂ > 0, bianeF a x y₁ = t⁻¹ → bianeF a x y₂ = t⁻¹ → y₁ = y₂ :=
    fun y₁ hy₁ y₂ hy₂ h1 h2 ↦ (lt_trichotomy y₁ y₂).elim
      (fun h ↦ absurd (h1.trans h2.symm) (bianeF_strictAnti_right hN a x hy₁ h).ne')
      fun h ↦ h.elim id fun h ↦ absurd (h2.trans h1.symm)
        (bianeF_strictAnti_right hN a x hy₂ h).ne'
  have hspec := Classical.epsilon_spec (p := fun y : ℝ ↦ 0 < y ∧ bianeF a x y = t⁻¹)
    ⟨y₀, hy₀_pos, hy₀_eq⟩
  rw [bianeY_def, huniq _ hspec.1 y₀ hy₀_pos hspec.2 hy₀_eq]
  exact ⟨hy₀_eq, hy₀_mem, by rw [empStieltjes_im_eq_mul_bianeF, hy₀_eq, div_eq_mul_inv],
    fun y hy hFy ↦ huniq y hy y₀ hy₀_pos hFy hy₀_eq⟩

/-- Louvre lower bound: `1 / (18 * t) ≤ y² * bianeS2 a x y` throughout the Biane band. -/
theorem bianeS2_lower_louvre {N : ℕ} (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x y : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀)) (hy : y ∈ Icc (ρ_lo * t) (ρ_hi * t)) :
    1 / (18 * t) ≤ y ^ 2 * bianeS2 a x y := by
  linarith [bianeF_sub_double_ge a ht hρ_lo hρ_ratio hm_im hx hy,
    bianeF_sub_double_le a x y, show 1 / (18 * t) = (1 / (6 * t)) / 3 by ring]

/-- Continuity of the Biane curve `bianeY a t` on `Icc (E - η₀) (E + η₀)`. -/
theorem continuousOn_bianeY {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi) :
    ContinuousOn (bianeY a t) (Icc (E - η₀) (E + η₀)) := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨hFx, hyx_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx
  set y := bianeY a t x
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hyx_mem.1
  set ε' := min ε (y / 2); have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hy_sub_pos : 0 < y - ε' := by linarith [min_le_right ε (y / 2)]
  have hF_hi : bianeF a x (y + ε') < t⁻¹ :=
    hFx ▸ bianeF_strictAnti_right hN a x hy_pos (by linarith)
  have hF_lo : t⁻¹ < bianeF a x (y - ε') :=
    hFx ▸ bianeF_strictAnti_right hN a x hy_sub_pos (by linarith)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
    ((continuous_bianeF_left a (by linarith : 0 < y + ε')).continuousAt (x := x))
    (t⁻¹ - bianeF a x (y + ε')) (sub_pos.mpr hF_hi)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
    ((continuous_bianeF_left a hy_sub_pos).continuousAt (x := x))
    (bianeF a x (y - ε') - t⁻¹) (sub_pos.mpr hF_lo)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x' hx' hdist ↦ ?_⟩
  obtain ⟨hFx', hyx'_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx'
  have hy'_pos : 0 < bianeY a t x' := lt_of_lt_of_le (by positivity) hyx'_mem.1
  have hhi' : bianeF a x' (y + ε') < t⁻¹ := by
    have hd := h1 (lt_of_lt_of_le hdist (min_le_left _ _)); rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hlo' : t⁻¹ < bianeF a x' (y - ε') := by
    have hd := h2 (lt_of_lt_of_le hdist (min_le_right _ _)); rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hlt_hi : bianeY a t x' < y + ε' := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hFx'; linarith
    · linarith [bianeF_strictAnti_right hN a x' (by linarith : 0 < y + ε') hgt]
  have hgt_lo : y - ε' < bianeY a t x' := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hFx'; linarith
    · linarith [bianeF_strictAnti_right hN a x' hy'_pos hlt]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left ε (y / 2)]

/-- Explicit derivative formula for the Biane curve `bianeY a t` on `Ioo (E - η₀) (E + η₀)`. -/
theorem hasDerivAt_bianeY {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Ioo (E - η₀) (E + η₀)) :
    HasDerivAt (bianeY a t)
      (-((N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + (bianeY a t x) ^ 2) ^ 2) /
        (bianeY a t x * bianeS2 a x (bianeY a t x))) x := by
  obtain ⟨hFx, hyx_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im ⟨hx.1.le, hx.2.le⟩
  set y := bianeY a t x
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hyx_mem.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS2_pos : 0 < bianeS2 a x y := mul_pos (inv_pos.mpr hN_pos)
    (Finset.sum_pos (fun _ _ ↦ by positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  have hcont_at : ContinuousAt (bianeY a t) x :=
    (continuousOn_bianeY hN a ht hρ_lo hρ_le hm_im).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let A : ℝ → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, (x + u + x - 2 * a j) /
    (((x + u - a j) ^ 2 + (bianeY a t (x + u)) ^ 2) * ((x - a j) ^ 2 + y ^ 2))
  let B : ℝ → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, (bianeY a t (x + u) + y) /
    (((x + u - a j) ^ 2 + (bianeY a t (x + u)) ^ 2) * ((x - a j) ^ 2 + y ^ 2))
  have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) {0}ᶜ, u⁻¹ • (bianeY a t (x + u) - y) = -A u / B u := by
    have hnhds : {u : ℝ | x + u ∈ Ioo (E - η₀) (E + η₀)} ∈ nhds (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_Ioo.mem_nhds hx)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with u hu hu0
    obtain ⟨hFxu, hyxu_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im ⟨hu.1.le, hu.2.le⟩
    have hyu_pos : 0 < bianeY a t (x + u) := lt_of_lt_of_le (by positivity) hyxu_mem.1
    have hBu_pos : 0 < B u := mul_pos (inv_pos.mpr hN_pos)
      (Finset.sum_pos (fun _ _ ↦ by positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    have halg : bianeF a (x + u) (bianeY a t (x + u)) - bianeF a x y =
        -(u * A u + (bianeY a t (x + u) - y) * B u) := by
      simp only [A, B, bianeF_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd1 : (x + u - a j) ^ 2 + (bianeY a t (x + u)) ^ 2 ≠ 0 := by positivity
      have hd2 : (x - a j) ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2, hN_pos.ne']; ring
    rw [smul_eq_mul]; field_simp [show u ≠ 0 from hu0, hBu_pos.ne']; linarith [hFxu.trans hFx.symm]
  have hcomp : ContinuousAt (fun u ↦ bianeY a t (x + u)) 0 :=
    ContinuousAt.comp (f := fun u : ℝ ↦ x + u) (g := bianeY a t)
      (by simpa only [add_zero] using hcont_at) (continuous_const.add continuous_id).continuousAt
  have hden_cont : ∀ j : Fin N, ContinuousAt
      (fun u ↦ ((x + u - a j) ^ 2 + (bianeY a t (x + u)) ^ 2) * ((x - a j) ^ 2 + y ^ 2)) 0 :=
    fun _ ↦ ((((continuous_const.add continuous_id).sub continuous_const).pow 2).continuousAt.add
      (hcomp.pow 2)).mul continuousAt_const
  have hden0 : ∀ j : Fin N,
      ((x + 0 - a j) ^ 2 + (bianeY a t (x + 0)) ^ 2) * ((x - a j) ^ 2 + y ^ 2) ≠ 0 :=
    fun _ ↦ by rw [add_zero]; positivity
  have hA_lim : Tendsto A (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhds ((N : ℝ)⁻¹ * ∑ j : Fin N, (2 * (x - a j)) / ((x - a j) ^ 2 + y ^ 2) ^ 2)) := by
    have h0 : A 0 = (N : ℝ)⁻¹ * ∑ j : Fin N, (2 * (x - a j)) / ((x - a j) ^ 2 + y ^ 2) ^ 2 := by
      dsimp only [A]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [add_zero, ← sq]; congr 1; ring
    exact h0 ▸ (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ContinuousAt.div
      (((continuous_const.add continuous_id).add continuous_const).sub
        continuous_const).continuousAt (hden_cont j) (hden0 j))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hB_lim : Tendsto B (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds (2 * y * bianeS2 a x y)) := by
    have h0 : B 0 = 2 * y * bianeS2 a x y := by
      simp only [B, bianeS2_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [add_zero, ← sq]; ring
    exact h0 ▸ (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      ContinuousAt.div (hcomp.add continuousAt_const) (hden_cont j) (hden0 j))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ((hA_lim.neg.div hB_lim (by positivity)).congr' (hev.mono fun _ h ↦ h.symm)).trans
    (le_of_eq (congrArg nhds ?_))
  have h2 : (N : ℝ)⁻¹ * ∑ j : Fin N, (2 * (x - a j)) / ((x - a j) ^ 2 + y ^ 2) ^ 2 =
      2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2]; field_simp [show y * bianeS2 a x y ≠ 0 by positivity]

/-- Universal slope bound: `|deriv (bianeY a t) x| ≤ 9` on `Ioo (E - η₀) (E + η₀)`. -/
theorem abs_deriv_bianeY_le {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Ioo (E - η₀) (E + η₀)) :
    |deriv (bianeY a t) x| ≤ 9 := by
  have hx_icc : x ∈ Icc (E - η₀) (E + η₀) := ⟨hx.1.le, hx.2.le⟩
  obtain ⟨hFx, hyx_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx_icc
  set y := bianeY a t x
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hyx_mem.1
  have hden_lo : 1 / (18 * t * y) ≤ y * bianeS2 a x y := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left
      (bianeS2_lower_louvre a ht hρ_lo hρ_ratio hm_im hx_icc hyx_mem)
      (by positivity : (0 : ℝ) ≤ 18 * t)
    rw [mul_one_div_cancel (by positivity : (18 * t : ℝ) ≠ 0)] at h1
    linarith [show y * bianeS2 a x y * (18 * t * y) = 18 * t * (y ^ 2 * bianeS2 a x y) by ring]
  have hden_pos : 0 < y * bianeS2 a x y := lt_of_lt_of_le (by positivity) hden_lo
  have hnum_le : |(N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2| ≤
      1 / (2 * t * y) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |(x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (2 * y)⁻¹ * ((x - a j) ^ 2 + y ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          have hd_pos : 0 < (x - a j) ^ 2 + y ^ 2 := by positivity
          rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos), ← mul_inv, ← one_div,
            div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity), one_mul]
          nlinarith [sq_nonneg (|x - a j| - y), sq_abs (x - a j)]
      _ = 1 / (2 * t * y) := by rw [← Finset.mul_sum, mul_left_comm, ← bianeF_def, hFx]; ring
  rw [(hasDerivAt_bianeY hN a ht hρ_lo hρ_le hm_im hx).deriv, abs_div, abs_neg,
    abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  linarith [show 1 / (2 * t * y) = 9 * (1 / (18 * t * y)) by ring]

/-- Universal Lipschitz bound `|bianeY a t x₁ - bianeY a t x₂| ≤ 9 * |x₁ - x₂|` on
`Icc (E - η₀) (E + η₀)`. -/
theorem abs_bianeY_sub_le {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (E - η₀) (E + η₀)) (hx₂ : x₂ ∈ Icc (E - η₀) (E + η₀)) :
    |bianeY a t x₁ - bianeY a t x₂| ≤ 9 * |x₁ - x₂| :=
  abs_sub_le_of_abs_hasDerivAt_le (continuousOn_bianeY hN a ht hρ_lo hρ_le hm_im)
    (fun _ hx ↦ hasDerivAt_bianeY hN a ht hρ_lo hρ_le hm_im hx)
    (fun x hx ↦ by
      rw [← (hasDerivAt_bianeY hN a ht hρ_lo hρ_le hm_im hx).deriv]
      exact abs_deriv_bianeY_le hN a ht hρ_lo hρ_le hρ_ratio hm_im hx)
    hx₁ hx₂

/-! ### Saddle point, horizontal convexity, vertical decay, and perturbation bounds -/

/-- Derivative of `bianeRePhi` along the Biane curve `x ↦ ⟨x, bianeY a t x⟩`. -/
theorem hasDerivAt_bianeRePhi_curve {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Ioo (E - η₀) (E + η₀)) :
    HasDerivAt (fun u ↦ bianeRePhi a E t ⟨u, bianeY a t u⟩)
      ((x - E) / t - (empStieltjes a ⟨x, bianeY a t x⟩).re) x := by
  obtain ⟨hFx, hyx_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im ⟨hx.1.le, hx.2.le⟩
  have hy_deriv := hasDerivAt_bianeY hN a ht hρ_lo hρ_le hm_im hx
  set y := bianeY a t x; have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hyx_mem.1
  set y' := -((N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2) /
    (y * bianeS2 a x y)
  have h1 := ((hasDerivAt_sq_sub E x).sub (hasDerivAt_sq_comp hy_deriv)).div_const (2 * t)
  have h2 := HasDerivAt.const_mul (2 * (N : ℝ))⁻¹ (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((hasDerivAt_sq_sub (a j) x).add (hasDerivAt_sq_comp hy_deriv)).log
      (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy_pos))))
  rw [show (fun u ↦ bianeRePhi a E t ⟨u, bianeY a t u⟩) = fun u ↦
      ((u - E) ^ 2 - (bianeY a t u) ^ 2) / (2 * t) +
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((u - a j) ^ 2 + (bianeY a t u) ^ 2) from
    funext fun u ↦ bianeRePhi_mk a E t u (bianeY a t u)]
  refine (h1.add h2).congr_deriv ?_; dsimp only [Pi.add_apply]
  rw [empStieltjes_re_eq, neg_mul, sub_neg_eq_add]
  have hsplit : (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
        (2 * (x - a j) + 2 * y * y') / ((x - a j) ^ 2 + y ^ 2) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) + y * y' * bianeF a x y := by
    simp only [bianeF_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hFx]; field_simp [ht.ne']; ring

private def bianeGrad {N : ℕ} (a : Fin N → ℝ) (E t u : ℝ) : ℝ :=
  (u - E) / t - (empStieltjes a ⟨u, bianeY a t u⟩).re

private def bianeGradDeriv {N : ℕ} (a : Fin N → ℝ) (t u : ℝ) : ℝ :=
  2 * (bianeY a t u) ^ 2 * bianeS2 a u (bianeY a t u) +
    2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, (u - a j) / ((u - a j) ^ 2 + (bianeY a t u) ^ 2) ^ 2) ^ 2 /
      bianeS2 a u (bianeY a t u)

private lemma hasDerivAt_bianeGrad {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Ioo (E - η₀) (E + η₀)) :
    HasDerivAt (bianeGrad a E t) (bianeGradDeriv a t x) x := by
  obtain ⟨hFx, hyx_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im ⟨hx.1.le, hx.2.le⟩
  have hy_deriv := hasDerivAt_bianeY hN a ht hρ_lo hρ_le hm_im hx
  set y := bianeY a t x
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hyx_mem.1
  have hS2_pos : 0 < bianeS2 a x y :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
      (Finset.sum_pos (fun _ _ ↦ by positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  set A₁ := (N : ℝ)⁻¹ * ∑ j : Fin N, (x - a j) / ((x - a j) ^ 2 + y ^ 2) ^ 2
  set y' := -A₁ / (y * bianeS2 a x y)
  have h1 : HasDerivAt (fun u ↦ (u - E) / t) t⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const E).div_const t
  have h2 : HasDerivAt
      (fun u ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, (u - a j) / ((u - a j) ^ 2 + (bianeY a t u) ^ 2))
      ((N : ℝ)⁻¹ * ∑ j : Fin N,
        (((x - a j) ^ 2 + y ^ 2) - (x - a j) * (2 * (x - a j) + 2 * y * y')) /
          ((x - a j) ^ 2 + y ^ 2) ^ 2) x :=
    HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ ↦ by
      simpa [one_mul] using ((hasDerivAt_id x).sub_const (a j)).fun_div
        ((hasDerivAt_sq_sub (a j) x).add (hasDerivAt_sq_comp hy_deriv))
        (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy_pos))))
  have heq : bianeGrad a E t = fun u ↦ (u - E) / t +
      (N : ℝ)⁻¹ * ∑ j : Fin N, (u - a j) / ((u - a j) ^ 2 + (bianeY a t u) ^ 2) := by
    ext u; dsimp only [bianeGrad]; rw [empStieltjes_re_eq, neg_mul, sub_neg_eq_add]
  rw [heq]; refine (h1.add h2).congr_deriv ?_
  have hsplit : (N : ℝ)⁻¹ * ∑ j : Fin N,
        (((x - a j) ^ 2 + y ^ 2) - (x - a j) * (2 * (x - a j) + 2 * y * y')) /
          ((x - a j) ^ 2 + y ^ 2) ^ 2 =
      2 * y ^ 2 * bianeS2 a x y - bianeF a x y - 2 * y * y' * A₁ := by
    simp only [bianeS2_def, bianeF_def, A₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : (x - a j) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  rw [hsplit, hFx]; dsimp only [bianeGradDeriv]
  change t⁻¹ + (2 * y ^ 2 * bianeS2 a x y - t⁻¹ - 2 * y * y' * A₁) =
    2 * y ^ 2 * bianeS2 a x y + 2 * A₁ ^ 2 / bianeS2 a x y
  dsimp only [y']; field_simp [hy_pos.ne', hS2_pos.ne']; ring

private lemma continuousOn_bianeGrad {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi) :
    ContinuousOn (bianeGrad a E t) (Icc (E - η₀) (E + η₀)) := by
  have heq : bianeGrad a E t = fun u ↦ (u - E) / t +
      (N : ℝ)⁻¹ * ∑ j : Fin N, (u - a j) / ((u - a j) ^ 2 + (bianeY a t u) ^ 2) := by
    ext u; dsimp only [bianeGrad]; rw [empStieltjes_re_eq, neg_mul, sub_neg_eq_add]
  rw [heq]; have hcy := continuousOn_bianeY hN a ht hρ_lo hρ_le hm_im
  refine (((continuous_id.sub continuous_const).div_const t).continuousOn).add
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun _ _ ↦
      ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
        (((continuous_id.sub continuous_const).pow 2).continuousOn.add (hcy.pow 2)) fun x hx ↦ ?_))
  have hy_pos : 0 < bianeY a t x :=
    lt_of_lt_of_le (by positivity) (bianeY_spec hN a ht hρ_lo hρ_le hm_im hx).2.1.1
  positivity

private lemma bianeGrad_deriv_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀)) : 1 / (9 * t) ≤ bianeGradDeriv a t x := by
  have hyx_mem := (bianeY_spec hN a ht hρ_lo hρ_le hm_im hx).2.1
  have hlo := bianeS2_lower_louvre a ht hρ_lo hρ_ratio hm_im hx hyx_mem
  have hS2_nonneg : 0 ≤ bianeS2 a x (bianeY a t x) := bianeS2_nonneg a x _
  dsimp only [bianeGradDeriv]
  linarith [show 0 ≤ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N,
      (x - a j) / ((x - a j) ^ 2 + (bianeY a t x) ^ 2) ^ 2) ^ 2 /
      bianeS2 a x (bianeY a t x) by positivity,
    show 1 / (9 * t) = 2 * (1 / (18 * t)) by ring]

/-- Existence and uniqueness of the Biane saddle point `x₀ ∈ Icc (E - η₀) (E + η₀)` with
`|x₀ - E| ≤ M_re * t`. -/
theorem existsUnique_bianeSaddle {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hη₀ : 0 < η₀) (hM_re : 0 < M_re) (ht_small : t ≤ η₀ / (4 * M_re))
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hm_re : ∀ x ∈ Icc (E - η₀) (E + η₀), |(empStieltjes a ⟨x, bianeY a t x⟩).re| ≤ M_re) :
    ∃! x₀, x₀ ∈ Icc (E - η₀) (E + η₀) ∧
      (x₀ - E) / t - (empStieltjes a ⟨x₀, bianeY a t x₀⟩).re = 0 ∧ |x₀ - E| ≤ M_re * t := by
  have hcont := continuousOn_bianeGrad hN a ht hρ_lo hρ_le hm_im (E := E)
  have hmono : StrictMonoOn (bianeGrad a E t) (Icc (E - η₀) (E + η₀)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
      (f' := bianeGradDeriv a t) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_bianeGrad hN a ht hρ_lo hρ_le hm_im hx).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact lt_of_lt_of_le (by positivity)
        (bianeGrad_deriv_ge hN a ht hρ_lo hρ_le hρ_ratio hm_im ⟨hx.1.le, hx.2.le⟩)
  have hMt_le : M_re * t ≤ η₀ / 4 := by
    have hmul := mul_le_mul_of_nonneg_left ht_small (by positivity : (0 : ℝ) ≤ 4 * M_re)
    rw [mul_div_cancel₀ _ (by positivity : (4 * M_re : ℝ) ≠ 0)] at hmul; linarith
  have hsub : Icc (E - M_re * t) (E + M_re * t) ⊆ Icc (E - η₀) (E + η₀) := fun _ hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlo : bianeGrad a E t (E - M_re * t) ≤ 0 := by
    have hre := hm_re (E - M_re * t) (hsub ⟨le_rfl, by nlinarith⟩)
    dsimp only [bianeGrad]; rw [show (E - M_re * t - E) / t = -M_re by field_simp [ht.ne']; ring]
    linarith [(abs_le.mp hre).1]
  have hhi : 0 ≤ bianeGrad a E t (E + M_re * t) := by
    have hre := hm_re (E + M_re * t) (hsub ⟨by nlinarith, le_rfl⟩)
    dsimp only [bianeGrad]; rw [show (E + M_re * t - E) / t = M_re by field_simp [ht.ne']; ring]
    linarith [(abs_le.mp hre).2]
  obtain ⟨x₀, hx₀_sub, hx₀_zero⟩ := intermediate_value_Icc (by nlinarith)
    (hcont.mono hsub) ⟨hlo, hhi⟩
  refine ⟨x₀, ⟨hsub hx₀_sub, hx₀_zero, abs_le.mpr ⟨by linarith [hx₀_sub.1],
    by linarith [hx₀_sub.2]⟩⟩, fun x₁ ⟨hx₁_mem, hx₁_zero, _⟩ ↦ ?_⟩
  rcases lt_trichotomy x₁ x₀ with hlt | heq | hgt
  · exact absurd (hx₁_zero.trans hx₀_zero.symm) (hmono hx₁_mem (hsub hx₀_sub) hlt).ne
  · exact heq
  · exact absurd (hx₀_zero.trans hx₁_zero.symm) (hmono (hsub hx₀_sub) hx₁_mem hgt).ne

/-- Strong convexity along the Biane curve: quadratic lower bound from the saddle point `x₀`. -/
theorem bianeRePhi_curve_sub_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀) (E + η₀))
    (hsaddle : (x₀ - E) / t - (empStieltjes a ⟨x₀, bianeY a t x₀⟩).re = 0)
    {x : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀)) :
    (1 / (18 * t)) * (x - x₀) ^ 2 ≤
      bianeRePhi a E t ⟨x, bianeY a t x⟩ - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ := by
  let g : ℝ → ℝ := fun u ↦ bianeRePhi a E t ⟨u, bianeY a t u⟩
  let p : ℝ → ℝ := fun u ↦ bianeGrad a E t u - (1 / (9 * t)) * (u - x₀)
  let q : ℝ → ℝ := fun u ↦ g u - g x₀ - (1 / (18 * t)) * (u - x₀) ^ 2
  have hg_cont : ContinuousOn g (Icc (E - η₀) (E + η₀)) := by
    have heq : g = fun u ↦ ((u - E) ^ 2 - (bianeY a t u) ^ 2) / (2 * t) +
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((u - a j) ^ 2 + (bianeY a t u) ^ 2) :=
      funext fun u ↦ bianeRePhi_mk a E t u (bianeY a t u)
    rw [heq]; have hcy := continuousOn_bianeY hN a ht hρ_lo hρ_le hm_im
    refine (((((continuous_id.sub continuous_const).pow 2).continuousOn.sub (hcy.pow 2)).div_const
      (2 * t))).add (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun _ _ ↦
      ContinuousOn.log (((continuous_id.sub continuous_const).pow 2).continuousOn.add
        (hcy.pow 2)) fun u hu ↦ ?_))
    have hy_pos : 0 < bianeY a t u :=
      lt_of_lt_of_le (by positivity) (bianeY_spec hN a ht hρ_lo hρ_le hm_im hu).2.1.1
    positivity
  have hp_mono : MonotoneOn p (Icc (E - η₀) (E + η₀)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuousOn_bianeGrad hN a ht hρ_lo hρ_le hm_im).sub
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      (f' := fun u ↦ bianeGradDeriv a t u - 1 / (9 * t)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hd2 : HasDerivAt (fun v ↦ (1 / (9 * t)) * (v - x₀)) (1 / (9 * t)) u := by
        simpa using ((hasDerivAt_id u).sub_const x₀).const_mul (1 / (9 * t))
      exact ((hasDerivAt_bianeGrad hN a ht hρ_lo hρ_le hm_im hu).sub hd2).hasDerivWithinAt
    · rw [interior_Icc] at hu
      linarith [bianeGrad_deriv_ge hN a ht hρ_lo hρ_le hρ_ratio hm_im ⟨hu.1.le, hu.2.le⟩]
  have hp0 : p x₀ = 0 := by simp [p, bianeGrad, hsaddle]
  have hq_nonneg : 0 ≤ q x :=
    nonneg_of_deriv_sign (f := q) (f' := p) hx₀ (by simp [q])
      ((hg_cont.sub continuousOn_const).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn)
      (fun u hu ↦ ((hasDerivAt_bianeRePhi_curve hN a ht hρ_lo hρ_le hm_im hu).sub_const (g x₀)).sub
        (((hasDerivAt_sq_sub x₀ u).const_mul (1 / (18 * t))).congr_deriv (by ring)))
      (fun u hu ↦ by linarith [hp_mono hx₀ ⟨le_trans hx₀.1 hu.1.le, hu.2.le⟩ hu.1.le])
      (fun u hu ↦ by linarith [hp_mono ⟨hu.1.le, le_trans hu.2.le hx₀.2⟩ hx₀ hu.2.le]) hx
  dsimp only [q, g] at hq_nonneg; linarith

private lemma log_sub_sub_one_le_neg_sq_div_eight {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 4) :
    Real.log r - (r - 1) ≤ -(r - 1) ^ 2 / 8 := by
  let ψ : ℝ → ℝ := fun u ↦ -(Real.log u - (u - 1) + (u - 1) ^ 2 / 8)
  let ψ' : ℝ → ℝ := fun u ↦ -((u - 1) * (u - 4) / (4 * u))
  have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt ψ (ψ' u) u := fun u hu ↦
    ((((Real.hasDerivAt_log hu.ne').sub ((hasDerivAt_id u).sub_const 1)).add
      ((hasDerivAt_sq_sub 1 u).div_const 8)).neg).congr_deriv
      (by dsimp only [ψ']; field_simp [hu.ne']; ring)
  set a := min r 1; have ha0 : 0 < a := lt_min hr0 zero_lt_one
  have hψ_nonneg : 0 ≤ ψ r := nonneg_of_deriv_sign (f := ψ) (f' := ψ')
    ⟨min_le_right r 1, by norm_num⟩ (by simp [ψ])
    (fun u hu ↦ (hderiv u (lt_of_lt_of_le ha0 hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u (lt_trans ha0 hu.1))
    (fun u hu ↦ by
      have hu0 : 0 < u := lt_trans zero_lt_one hu.1; dsimp only [ψ']; rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith [hu.1]) (by linarith [hu.2])) (by positivity))
    (fun u hu ↦ by
      have hu0 : 0 < u := lt_trans ha0 hu.1; dsimp only [ψ']; rw [neg_nonpos]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (by linarith [hu.2]) (by linarith [hu.2])) (by positivity)) ⟨min_le_left r 1, hr4⟩
  dsimp only [ψ] at hψ_nonneg; linarith

private lemma hasDerivAt_bianeRePhi_vert {N : ℕ} (a : Fin N → ℝ) (E t x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u ↦ bianeRePhi a E t ⟨x, u⟩) (-s / t + s * bianeF a x s) s := by
  rw [show (fun u ↦ bianeRePhi a E t ⟨x, u⟩) = fun u ↦ ((x - E) ^ 2 - u ^ 2) / (2 * t) +
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x - a j) ^ 2 + u ^ 2) from
    funext fun u ↦ bianeRePhi_mk a E t x u]
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
    ((hasDerivAt_id s).pow 2).congr_deriv (by simp)
  refine (((hsq.const_sub ((x - E) ^ 2)).div_const (2 * t)).add (HasDerivAt.const_mul _
    (HasDerivAt.fun_sum fun j _ ↦ (hsq.const_add ((x - a j) ^ 2)).log (by positivity)))).congr_deriv
    ?_
  have hsum : (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, (2 * s) / ((x - a j) ^ 2 + s ^ 2) =
      s * bianeF a x s := by
    simp only [bianeF_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Vertical decay of `bianeRePhi` along the vertical line `Re z = x₀` away from `±bianeY a t x₀`.
-/
theorem bianeRePhi_vertical_sub_le {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀) (E + η₀)) {y : ℝ} (hy : y ≠ 0) :
    bianeRePhi a E t ⟨x₀, y⟩ - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ ≤
      -(1 / (576 * t)) * (|y| - bianeY a t x₀) ^ 2 := by
  obtain ⟨hFx₀, hy₀_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx₀
  set y₀ := bianeY a t x₀
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀_mem.1
  have hS2_lo := bianeS2_lower_louvre a ht hρ_lo hρ_ratio hm_im hx₀ hy₀_mem
  rw [bianeRePhi_eq_abs_im]; set u := |y|; have hu_pos : 0 < u := abs_pos.mpr hy
  have hdiff : ∀ s : ℝ, 0 < s → s ≤ 2 * y₀ →
      bianeRePhi a E t ⟨x₀, s⟩ - bianeRePhi a E t ⟨x₀, y₀⟩ ≤ -(1 / (288 * t)) * (s - y₀) ^ 2 := by
    intro s hs_pos hs_le
    let D : Fin N → ℝ := fun j ↦ (x₀ - a j) ^ 2 + y₀ ^ 2
    have hD_pos : ∀ j : Fin N, 0 < D j := fun j ↦ by positivity
    let r : Fin N → ℝ := fun j ↦ ((x₀ - a j) ^ 2 + s ^ 2) / D j
    have hr1 : ∀ j : Fin N, r j - 1 = (s ^ 2 - y₀ ^ 2) * (D j)⁻¹ := fun j ↦ by
      dsimp only [r, D]; field_simp [(hD_pos j).ne']; ring
    have hdiff_eq : bianeRePhi a E t ⟨x₀, s⟩ - bianeRePhi a E t ⟨x₀, y₀⟩ =
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, (Real.log (r j) - (r j - 1)) := by
      rw [bianeRePhi_mk, bianeRePhi_mk, Finset.sum_sub_distrib, mul_sub]
      have hq : ((x₀ - E) ^ 2 - s ^ 2) / (2 * t) - ((x₀ - E) ^ 2 - y₀ ^ 2) / (2 * t) =
          -(2 * (N : ℝ))⁻¹ * ∑ j : Fin N, (r j - 1) := by
        simp_rw [hr1, ← Finset.mul_sum]
        calc ((x₀ - E) ^ 2 - s ^ 2) / (2 * t) - ((x₀ - E) ^ 2 - y₀ ^ 2) / (2 * t)
            = -(s ^ 2 - y₀ ^ 2) / 2 * t⁻¹ := by field_simp [ht.ne']; ring
          _ = -(s ^ 2 - y₀ ^ 2) / 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, (D j)⁻¹) := by
              rw [← hFx₀, bianeF_def]
          _ = -(2 * (N : ℝ))⁻¹ * ((s ^ 2 - y₀ ^ 2) * ∑ j : Fin N, (D j)⁻¹) := by ring
      have hlog : (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x₀ - a j) ^ 2 + s ^ 2) -
            (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log (D j) =
          (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log (r j) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ (Real.log_div (by positivity) (hD_pos j).ne').symm
      dsimp only [D] at hlog; linarith
    have hsum_le : (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, (Real.log (r j) - (r j - 1)) ≤
        -((s ^ 2 - y₀ ^ 2) ^ 2 / 16) * bianeS2 a x₀ y₀ := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        log_sub_sub_one_le_neg_sq_div_eight (by positivity)
          ((div_le_iff₀ (hD_pos j)).mpr (by dsimp only [D]; nlinarith [sq_nonneg (x₀ - a j)])))
        (by positivity)).trans_eq ?_
      rw [bianeS2_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hr1, mul_pow, ← inv_pow]; dsimp only [D]; ring
    have hsq_ge : (s - y₀) ^ 2 * y₀ ^ 2 ≤ (s ^ 2 - y₀ ^ 2) ^ 2 := by
      rw [show (s ^ 2 - y₀ ^ 2) ^ 2 = (s - y₀) ^ 2 * (s + y₀) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    rw [hdiff_eq]
    calc (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, (Real.log (r j) - (r j - 1))
        ≤ -((s ^ 2 - y₀ ^ 2) ^ 2 / 16) * bianeS2 a x₀ y₀ := hsum_le
      _ ≤ -(s - y₀) ^ 2 / 16 * (y₀ ^ 2 * bianeS2 a x₀ y₀) := by nlinarith [bianeS2_nonneg a x₀ y₀]
      _ ≤ -(1 / (288 * t)) * (s - y₀) ^ 2 := by
          nlinarith [sq_nonneg (s - y₀), show 1 / (288 * t) = (1 / 16) * (1 / (18 * t)) by ring]
  have hhalf_c : 1 / (576 * t) ≤ 1 / (288 * t) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  rcases le_total u (2 * y₀) with hle | hge
  · exact (hdiff u hu_pos hle).trans (by nlinarith [sq_nonneg (u - y₀)])
  · let W : ℝ → ℝ := fun s ↦
      bianeRePhi a E t ⟨x₀, s⟩ - bianeRePhi a E t ⟨x₀, y₀⟩ + (1 / (576 * t)) * (s - y₀) ^ 2
    let W' : ℝ → ℝ := fun s ↦ -s / t + s * bianeF a x₀ s + (1 / (288 * t)) * (s - y₀)
    have hW_deriv : ∀ s : ℝ, 0 < s → HasDerivAt W (W' s) s := fun s hs0 ↦
      ((hasDerivAt_bianeRePhi_vert a E t x₀ hs0).sub_const _).add
        (((hasDerivAt_sq_sub y₀ s).const_mul (1 / (576 * t))).congr_deriv (by ring))
    have hW_anti : AntitoneOn W (Ici (2 * y₀)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (2 * y₀))
        (fun s hs ↦ (hW_deriv s (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
        (f' := W') (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hW_deriv s (by linarith [mem_Ioi.mp hs])).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs; have hs_gt : 2 * y₀ < s := mem_Ioi.mp hs
          have hsub : 1 / (6 * t) ≤ t⁻¹ - bianeF a x₀ s := by
            rw [← hFx₀]; linarith [(bianeF_strictAnti_right hN a x₀ (by positivity) hs_gt).le,
              bianeF_sub_double_ge a ht hρ_lo hρ_ratio hm_im hx₀ hy₀_mem]
          have h2 : 1 / (288 * t) ≤ 1 / (6 * t) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          dsimp only [W']
          nlinarith [show -s / t + s * bianeF a x₀ s = -s * (t⁻¹ - bianeF a x₀ s) by ring,
            show 0 ≤ 1 / (288 * t) by positivity])
    have hWu : W u ≤ 0 := (hW_anti (le_rfl : 2 * y₀ ≤ 2 * y₀) hge hge).trans (by
      have h1 := hdiff (2 * y₀) (by positivity) le_rfl; dsimp only [W]; nlinarith [sq_nonneg y₀])
    dsimp only [W] at hWu; linarith

/-- Modulus bound along the entire vertical line `Re z = x₀` (including `y = 0`). -/
theorem norm_vertical_phase_le {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀) (E + η₀)) (y : ℝ) :
    ‖Complex.exp ((N : ℂ) * ((⟨x₀, y⟩ : ℂ) - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
        ∏ j : Fin N, ((⟨x₀, y⟩ : ℂ) - (a j : ℂ))‖ ≤
      Real.exp ((N : ℝ) * (bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ -
        (1 / (576 * t)) * (|y| - bianeY a t x₀) ^ 2)) := by
  have hne : ∀ s : ℝ, s ≠ 0 →
      ‖Complex.exp ((N : ℂ) * ((⟨x₀, s⟩ : ℂ) - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          ∏ j : Fin N, ((⟨x₀, s⟩ : ℂ) - (a j : ℂ))‖ ≤
        Real.exp ((N : ℝ) * (bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ -
          (1 / (576 * t)) * (|s| - bianeY a t x₀) ^ 2)) := fun s hs ↦ by
    rw [norm_exp_mul_prod_eq_exp_bianeRePhi hN a E t fun j heq ↦ hs (by
      have him := congrArg Complex.im heq; simpa using him)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    linarith [bianeRePhi_vertical_sub_le hN a ht hρ_lo hρ_le hρ_ratio hm_im hx₀ hs]
  by_cases hy : y = 0
  · subst hy
    have hcont_mk : Continuous (fun s : ℝ ↦ (⟨x₀, s⟩ : ℂ)) := by
      have heq : (fun s : ℝ ↦ (⟨x₀, s⟩ : ℂ)) = fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * Complex.I :=
        funext fun _ ↦ Complex.ext (by simp) (by simp)
      rw [heq]; fun_prop
    have hfL : Continuous (fun s : ℝ ↦
        ‖Complex.exp ((N : ℂ) * ((⟨x₀, s⟩ : ℂ) - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          ∏ j : Fin N, ((⟨x₀, s⟩ : ℂ) - (a j : ℂ))‖) :=
      Continuous.norm (Continuous.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((hcont_mk.sub continuous_const).pow 2)).div_const _))
        (continuous_finsetProd Finset.univ fun _ _ ↦ hcont_mk.sub continuous_const))
    have hfR : Continuous (fun s : ℝ ↦ Real.exp ((N : ℝ) * (bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ -
        (1 / (576 * t)) * (|s| - bianeY a t x₀) ^ 2))) := by fun_prop
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto ((hfL.tendsto 0).comp hseq) ((hfR.tendsto 0).comp hseq)
      (Eventually.of_forall fun n ↦ hne ((n : ℝ) + 1)⁻¹ (by positivity))
  · exact hne y hy

/-- Quadratic vertical perturbation bound near the Biane curve. -/
theorem abs_bianeRePhi_vert_perturb_le {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    {x y : ℝ} (hx : x ∈ Icc (E - η₀) (E + η₀))
    (hy : |y - bianeY a t x| ≤ bianeY a t x / 2) :
    |bianeRePhi a E t ⟨x, y⟩ - bianeRePhi a E t ⟨x, bianeY a t x⟩| ≤
      (5 / (2 * t)) * (y - bianeY a t x) ^ 2 := by
  obtain ⟨hFx, hy₀_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx
  set y₀ := bianeY a t x
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀_mem.1
  let φ : ℝ → ℝ := fun s ↦ bianeRePhi a E t ⟨x, s⟩
  let φ' : ℝ → ℝ := fun s ↦ -s / t + s * bianeF a x s
  let φ'' : ℝ → ℝ := fun s ↦ -1 / t +
    (N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 - s ^ 2) / ((x - a j) ^ 2 + s ^ 2) ^ 2
  have hφ'_0 : φ' y₀ = 0 := by dsimp only [φ']; rw [hFx]; ring
  have hφ'_deriv : ∀ s : ℝ, 0 < s → HasDerivAt φ' (φ'' s) s := fun s hs ↦ by
    have heq : φ' = fun u ↦ -u / t + (N : ℝ)⁻¹ * ∑ j : Fin N, u / ((x - a j) ^ 2 + u ^ 2) := by
      ext u; dsimp only [φ']; rw [bianeF_def, mul_left_comm u (N : ℝ)⁻¹]; congr 2
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ ↦ -u / t) (-1 / t) s := by
      simpa using (hasDerivAt_id s).neg.div_const t
    have h2 : HasDerivAt (fun u ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, u / ((x - a j) ^ 2 + u ^ 2))
        ((N : ℝ)⁻¹ * ∑ j : Fin N,
          (((x - a j) ^ 2 + s ^ 2) - s * (2 * s)) / ((x - a j) ^ 2 + s ^ 2) ^ 2) s :=
      HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ ↦ by
        have hden : HasDerivAt (fun u : ℝ ↦ (x - a j) ^ 2 + u ^ 2) (2 * s) s :=
          (((hasDerivAt_id s).pow 2).const_add ((x - a j) ^ 2)).congr_deriv (by simp)
        exact ((hasDerivAt_id s).fun_div hden (by positivity)).congr_deriv
          (by dsimp only [id]; ring))
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ'']; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hφ''_bound : ∀ s : ℝ, y₀ / 2 ≤ s → |φ'' s| ≤ 5 / t := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith
    have hF_le : bianeF a x s ≤ 4 * bianeF a x y₀ := by
      rw [bianeF_def, bianeF_def, mul_left_comm (4 : ℝ) (N : ℝ)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (x - a j)]
    have hsum_le : |(N : ℝ)⁻¹ * ∑ j : Fin N,
        ((x - a j) ^ 2 - s ^ 2) / ((x - a j) ^ 2 + s ^ 2) ^ 2| ≤ bianeF a x s := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)), bianeF_def]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
      have hd_pos : 0 < (x - a j) ^ 2 + s ^ 2 := by positivity
      rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos), inv_eq_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
      have habs : |(x - a j) ^ 2 - s ^ 2| ≤ (x - a j) ^ 2 + s ^ 2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (x - a j), sq_nonneg s],
          by nlinarith [sq_nonneg (x - a j), sq_nonneg s]⟩
      nlinarith
    dsimp only [φ'']
    have htri := abs_add_le (-1 / t)
      ((N : ℝ)⁻¹ * ∑ j : Fin N, ((x - a j) ^ 2 - s ^ 2) / ((x - a j) ^ 2 + s ^ 2) ^ 2)
    rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < 1 / t)] at htri
    rw [neg_div]; rw [hFx] at hF_le; linarith [show 1 / t + 4 * t⁻¹ = 5 / t by ring]
  have hy_mem : y ∈ Icc (y₀ / 2) ((3 / 2) * y₀) :=
    ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hy₀_icc : y₀ ∈ Icc (y₀ / 2) ((3 / 2) * y₀) := ⟨by linarith, by linarith⟩
  have hφ'_bound : ∀ s ∈ Icc (y₀ / 2) ((3 / 2) * y₀), |φ' s| ≤ (5 / t) * |s - y₀| := fun s hs ↦ by
    simpa [hφ'_0] using abs_sub_le_of_abs_hasDerivAt_le (f := φ') (f' := φ'') (C := 5 / t)
      (fun u hu ↦ (hφ'_deriv u (by linarith [hu.1, hy₀_pos])).continuousAt.continuousWithinAt)
      (fun u hu ↦ hφ'_deriv u (by linarith [hu.1, hy₀_pos]))
      (fun u hu ↦ hφ''_bound u hu.1.le) hs hy₀_icc
  have hU_nonneg : ∀ sign : ℝ, |sign| = 1 →
      0 ≤ (5 / (2 * t)) * (y - y₀) ^ 2 + sign * (φ y - φ y₀) := fun sign hsign ↦ by
    let U : ℝ → ℝ := fun s ↦ (5 / (2 * t)) * (s - y₀) ^ 2 + sign * (φ s - φ y₀)
    let U' : ℝ → ℝ := fun s ↦ (5 / t) * (s - y₀) + sign * φ' s
    have hU_deriv : ∀ s : ℝ, 0 < s → HasDerivAt U (U' s) s := fun s hs ↦
      (((hasDerivAt_sq_sub y₀ s).const_mul (5 / (2 * t))).congr_deriv (by ring)).add
        (((hasDerivAt_bianeRePhi_vert a E t x hs).sub_const (φ y₀)).const_mul sign)
    exact nonneg_of_deriv_sign (f := U) (f' := U') hy₀_icc (by simp [U])
      (fun u hu ↦ (hU_deriv u (by linarith [hu.1, hy₀_pos])).continuousAt.continuousWithinAt)
      (fun u hu ↦ hU_deriv u (by linarith [hu.1, hy₀_pos]))
      (fun u hu ↦ by
        have hb := hφ'_bound u ⟨by linarith [hu.1, hy₀_pos], hu.2.le⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at hb
        have h1 : |sign * φ' u| ≤ (5 / t) * (u - y₀) := by rw [abs_mul, hsign, one_mul]; exact hb
        dsimp only [U']; linarith [(abs_le.mp h1).1])
      (fun u hu ↦ by
        have hb := hφ'_bound u ⟨hu.1.le, by linarith [hu.2, hy₀_pos]⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2.le)] at hb
        have h1 : |sign * φ' u| ≤ (5 / t) * (y₀ - u) := by
          rw [abs_mul, hsign, one_mul]; simpa using hb
        dsimp only [U']; linarith [(abs_le.mp h1).2]) hy_mem
  rw [abs_le]
  constructor <;> linarith [hU_nonneg 1 (by norm_num), hU_nonneg (-1) (by norm_num)]

private lemma biane_wing_t_and_denom_bounds {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re R_a x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1) (hRa : 2 ≤ R_a) (ha : ∀ j : Fin N, |a j| ≤ R_a)
    (ht_wing : M_re ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t))
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀) (E + η₀)) :
    ρ_hi * t < 1 / 2 ∧ ρ_lo * t / (2 * (R_a + 3)) < 1 / 20 ∧ t < 1 / 8 ∧
    (∀ j : Fin N, (x₀ - a j) ^ 2 + (bianeY a t x₀) ^ 2 ≤ 4 * (R_a + 3) ^ 2) := by
  have hη₀_sq : η₀ ^ 2 ≤ 1 := by nlinarith
  have h2ρ : 2 * ρ_hi ^ 2 * t ≤ η₀ ^ 2 / (4 * t) := by
    linarith [show 0 ≤ M_re ^ 2 * t / 2 by positivity,
      abs_nonneg (Real.log (ρ_lo * t / (2 * (R_a + 3))))]
  have hρt_sq : (ρ_hi * t) ^ 2 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left h2ρ (by positivity : (0 : ℝ) ≤ 4 * t)
    rw [mul_div_cancel₀ _ (by positivity : (4 * t : ℝ) ≠ 0)] at h1; nlinarith
  have hρt_lt : ρ_hi * t < 1 / 2 := by
    by_contra hge; push Not at hge; linarith [show (1 / 2 : ℝ) ^ 2 ≤ (ρ_hi * t) ^ 2 by nlinarith]
  have hρlo_lt : ρ_lo * t < 1 / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ_le ht.le) hρt_lt
  have harg_lt : ρ_lo * t / (2 * (R_a + 3)) < 1 / 20 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hlog_gt : 2 < |Real.log (ρ_lo * t / (2 * (R_a + 3)))| := by
    have hexp2 : Real.exp 2 < 20 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hneg : Real.log (ρ_lo * t / (2 * (R_a + 3))) < -2 := by
      rw [Real.log_lt_iff_lt_exp (by positivity), Real.exp_neg, ← one_div,
        lt_div_iff₀ (Real.exp_pos 2)]
      linarith [mul_lt_mul harg_lt hexp2.le (Real.exp_pos 2) (by norm_num)]
    rw [abs_of_neg (by linarith)]; linarith
  have ht_lt : t < 1 / 8 := by
    have h1 : 2 < η₀ ^ 2 / (4 * t) := by
      linarith [show 0 ≤ M_re ^ 2 * t / 2 by positivity, show 0 ≤ 2 * ρ_hi ^ 2 * t by positivity]
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨hFx₀, hy₀_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx₀
  have hex_j : ∃ j₀ : Fin N, (x₀ - a j₀) ^ 2 + (bianeY a t x₀) ^ 2 ≤ t := by
    by_contra hall; push Not at hall
    have hlt := mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun j _ ↦ inv_strictAnti₀ ht (hall j)) (inv_pos.mpr (Nat.cast_pos.mpr hN))
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul, ← bianeF_def] at hlt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hx₀_close : |x₀ - a j₀| < 1 := by
    nlinarith [sq_nonneg (bianeY a t x₀), sq_abs (x₀ - a j₀), abs_nonneg (x₀ - a j₀)]
  have hx₀_abs : |x₀| ≤ R_a + 1 := by linarith [abs_sub_abs_le_abs_sub x₀ (a j₀), ha j₀]
  refine ⟨hρt_lt, harg_lt, ht_lt, fun j ↦ ?_⟩
  have hdiff : |x₀ - a j| ≤ 2 * R_a + 1 := (abs_sub x₀ (a j)).trans (by linarith [ha j])
  have hsq1 : (x₀ - a j) ^ 2 ≤ (2 * R_a + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  nlinarith [hy₀_mem.1, lt_of_le_of_lt hy₀_mem.2 hρt_lt]

private lemma bianeRePhi_sub_split {N : ℕ} (a : Fin N → ℝ) (E t x y x₀ y₀ : ℝ)
    (hpos : ∀ j : Fin N, 0 < (x - a j) ^ 2 + y ^ 2)
    (hpos0 : ∀ j : Fin N, 0 < (x₀ - a j) ^ 2 + y₀ ^ 2) :
    bianeRePhi a E t ⟨x, y⟩ - bianeRePhi a E t ⟨x₀, y₀⟩ =
      (x - E) ^ 2 / (2 * t) - y ^ 2 / (2 * t) - ((x₀ - E) ^ 2 - y₀ ^ 2) / (2 * t) +
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
          Real.log (((x - a j) ^ 2 + y ^ 2) / ((x₀ - a j) ^ 2 + y₀ ^ 2)) := by
  rw [bianeRePhi_mk, bianeRePhi_mk]
  have hlog : (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x - a j) ^ 2 + y ^ 2) -
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, Real.log ((x₀ - a j) ^ 2 + y₀ ^ 2) =
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
        Real.log (((x - a j) ^ 2 + y ^ 2) / ((x₀ - a j) ^ 2 + y₀ ^ 2)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ (Real.log_div (hpos j).ne' (hpos0 j).ne').symm
  linarith [sub_div ((x - E) ^ 2) (y ^ 2) (2 * t)]

private lemma biane_avg_log_ge {N : ℕ} (hN : 0 < N) {c : ℝ} {f : Fin N → ℝ}
    (hf : ∀ j : Fin N, 2 * c ≤ f j) : c ≤ (2 * (N : ℝ))⁻¹ * ∑ j : Fin N, f j := by
  have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hf j)
    (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at havg
  exact (le_of_eq (by field_simp [Nat.cast_ne_zero.mpr hN.ne'])).trans havg

private lemma biane_quad_y_x0 {E t ρ_hi M_re x₀ y₀ y : ℝ} (ht : 0 < t)
    (hy_hi : |y| ≤ 2 * ρ_hi * t) (hx₀_E : |x₀ - E| ≤ M_re * t) :
    y ^ 2 / (2 * t) ≤ 2 * ρ_hi ^ 2 * t ∧ ((x₀ - E) ^ 2 - y₀ ^ 2) / (2 * t) ≤ M_re ^ 2 * t / 2 := by
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩
  · have hsq : y ^ 2 ≤ (2 * ρ_hi * t) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    linarith [show 2 * ρ_hi ^ 2 * t * (2 * t) = (2 * ρ_hi * t) ^ 2 by ring]
  · have hsq : (x₀ - E) ^ 2 ≤ (M_re * t) ^ 2 := by
      rw [← sq_abs (x₀ - E)]; nlinarith [abs_nonneg (x₀ - E)]
    linarith [sq_nonneg y₀, show M_re ^ 2 * t / 2 * (2 * t) = (M_re * t) ^ 2 by ring]

private lemma bianeRePhi_far_sub_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re R_a x₀ x y : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1) (hRa : 2 ≤ R_a)
    (ha : ∀ j : Fin N, |a j| ≤ R_a)
    (ht_wing : M_re ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t))
    (hm_im : ∀ u ∈ Icc (E - η₀) (E + η₀), ∀ v ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨u, v⟩).im ∧ (empStieltjes a ⟨u, v⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀) (E + η₀)) (hx₀_E : |x₀ - E| ≤ M_re * t)
    (hxE : 2 ≤ |x - E|) (hy_hi : |y| ≤ 2 * ρ_hi * t)
    (hnum : ∀ j : Fin N, ((ρ_lo / 2) * t) ^ 2 ≤ (x - a j) ^ 2 + y ^ 2) :
    (x - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t ⟨x, y⟩ - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ := by
  obtain ⟨_, hy₀_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx₀
  obtain ⟨_, harg_lt, ht_lt, hD0_le⟩ :=
    biane_wing_t_and_denom_bounds hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀
  set y₀ := bianeY a t x₀; have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀_mem.1
  have hlog_neg : Real.log (ρ_lo * t / (2 * (R_a + 3))) < 0 :=
    Real.log_neg (by positivity) (by linarith)
  rw [bianeRePhi_sub_split a E t x y x₀ y₀ (fun j ↦ lt_of_lt_of_le (by positivity) (hnum j))
    (fun _ ↦ by positivity)]
  obtain ⟨hquad_y, hquad_x0⟩ := biane_quad_y_x0 (y₀ := y₀) ht hy_hi hx₀_E
  have hquad_x : η₀ ^ 2 / (4 * t) + 1 ≤ (x - E) ^ 2 / (4 * t) := by
    have hsq : 4 ≤ (x - E) ^ 2 := by rw [← sq_abs (x - E)]; nlinarith
    have h3 : (1 : ℝ) ≤ 3 / (4 * t) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : (η₀ ^ 2 + 3) / (4 * t) ≤ (x - E) ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [add_div] at h4; linarith
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlog_ge : -1 - |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤
      (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
        Real.log (((x - a j) ^ 2 + y ^ 2) / ((x₀ - a j) ^ 2 + y₀ ^ 2)) := by
    rw [abs_of_neg hlog_neg]
    refine (by linarith : -1 - -Real.log (ρ_lo * t / (2 * (R_a + 3))) ≤
      Real.log (ρ_lo * t / (2 * (R_a + 3))) - Real.log 2).trans (biane_avg_log_ge hN fun j ↦ ?_)
    rw [← Real.log_div (by positivity) (by norm_num),
      show 2 * Real.log ((ρ_lo * t / (2 * (R_a + 3))) / 2) =
        Real.log (((ρ_lo * t / (2 * (R_a + 3))) / 2) ^ 2) by rw [Real.log_pow]; ring,
      show ((ρ_lo * t / (2 * (R_a + 3))) / 2) ^ 2 = ((ρ_lo / 2) * t) ^ 2 / (4 * (R_a + 3) ^ 2) by
        field_simp [show R_a + 3 ≠ 0 by linarith]; ring]
    exact Real.log_le_log (by positivity)
      (div_le_div₀ (by positivity) (hnum j) (by positivity) (hD0_le j))
  linarith [show (x - E) ^ 2 / (2 * t) = (x - E) ^ 2 / (4 * t) + (x - E) ^ 2 / (4 * t) by ring]

/-- Quadratic wing lower bound on `bianeRePhi` for `x ∈ [-R, R]` with `η₀ ≤ |x - E|` and
`(ρ_lo / 2) * t ≤ |y| ≤ 2 * ρ_hi * t`. -/
theorem bianeRePhi_wing_sub_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re R_a R x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hRa : 2 ≤ R_a) (ha : ∀ j : Fin N, |a j| ≤ R_a)
    (ht_wing : M_re ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t))
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4)) (hx₀_E : |x₀ - E| ≤ M_re * t)
    {x y : ℝ} (_hxR : x ∈ Icc (-R) R) (hxE : η₀ ≤ |x - E|)
    (hy_lo : (ρ_lo / 2) * t ≤ |y|) (hy_hi : |y| ≤ 2 * ρ_hi * t) :
    (x - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t ⟨x, y⟩ - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ := by
  have hx₀_icc : x₀ ∈ Icc (E - η₀) (E + η₀) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hnum : ∀ j : Fin N, ((ρ_lo / 2) * t) ^ 2 ≤ (x - a j) ^ 2 + y ^ 2 := fun j ↦ by
    have h1 : ((ρ_lo / 2) * t) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]; nlinarith [show 0 ≤ (ρ_lo / 2) * t by positivity]
    linarith [sq_nonneg (x - a j)]
  by_cases hfar : |x - E| ≤ 2
  · obtain ⟨_, hy₀_mem, _, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx₀_icc
    obtain ⟨hρt_lt, harg_lt, _, _⟩ :=
      biane_wing_t_and_denom_bounds hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀_icc
    set y₀ := bianeY a t x₀; have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀_mem.1
    have hy₀_lt : y₀ < 1 / 2 := lt_of_le_of_lt hy₀_mem.2 hρt_lt
    have hlog_neg : Real.log (ρ_lo * t / (2 * (R_a + 3))) < 0 :=
      Real.log_neg (by positivity) (by linarith)
    rw [bianeRePhi_sub_split a E t x y x₀ y₀ (fun j ↦ lt_of_lt_of_le (by positivity) (hnum j))
      (fun _ ↦ by positivity)]
    obtain ⟨hquad_y, hquad_x0⟩ := biane_quad_y_x0 (y₀ := y₀) ht hy_hi hx₀_E
    have hquad_x : η₀ ^ 2 / (4 * t) ≤ (x - E) ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_right (by rw [← sq_abs (x - E)]; nlinarith) (by positivity)
    have hlog_ge : -|Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤
        (2 * (N : ℝ))⁻¹ * ∑ j : Fin N,
          Real.log (((x - a j) ^ 2 + y ^ 2) / ((x₀ - a j) ^ 2 + y₀ ^ 2)) := by
      rw [abs_of_neg hlog_neg, neg_neg]
      refine biane_avg_log_ge hN fun j ↦ ?_
      rw [show 2 * Real.log (ρ_lo * t / (2 * (R_a + 3))) =
        Real.log ((ρ_lo * t / (2 * (R_a + 3))) ^ 2) by rw [Real.log_pow]; ring]
      refine Real.log_le_log (by positivity) ?_
      by_cases hja : |x₀ - a j| ≤ R_a + 2
      · have hD_le : (x₀ - a j) ^ 2 + y₀ ^ 2 ≤ (R_a + 3) ^ 2 := by
          have h1 : (x₀ - a j) ^ 2 ≤ (R_a + 2) ^ 2 := by
            rw [← sq_abs (x₀ - a j)]; exact pow_le_pow_left₀ (abs_nonneg _) hja 2
          linarith [pow_le_one₀ (n := 2) hy₀_pos.le (by linarith : y₀ ≤ 1),
            show (R_a + 3) ^ 2 = (R_a + 2) ^ 2 + 2 * R_a + 5 by ring]
        rw [show (ρ_lo * t / (2 * (R_a + 3))) ^ 2 = ((ρ_lo / 2) * t) ^ 2 / (R_a + 3) ^ 2 by
          field_simp [show R_a + 3 ≠ 0 by linarith]]
        exact div_le_div₀ (by positivity) (hnum j) (by positivity) hD_le
      · push Not at hja
        have hxx0 : |x - x₀| ≤ 9 / 4 := by
          have h1 : |x₀ - E| ≤ η₀ / 4 := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
          have htri := abs_add_le (x - E) (E - x₀)
          rw [sub_add_sub_cancel, abs_sub_comm E x₀] at htri; linarith
        have hxa : (7 / 16) * |x₀ - a j| ≤ |x - a j| := by
          have hsub := abs_sub_abs_le_abs_sub (x₀ - a j) (x - a j)
          rw [show (x₀ - a j) - (x - a j) = -(x - x₀) by ring, abs_neg] at hsub; linarith
        have hnum2 : (49 / 256) * (x₀ - a j) ^ 2 ≤ (x - a j) ^ 2 + y ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hxa 2
          rw [sq_abs, mul_pow, sq_abs] at hsq
          linarith [sq_nonneg y, show ((7 / 16 : ℝ) ^ 2) = 49 / 256 by norm_num]
        have hden2 : (x₀ - a j) ^ 2 + y₀ ^ 2 ≤ 2 * (x₀ - a j) ^ 2 := by
          have h16 : (16 : ℝ) ≤ (x₀ - a j) ^ 2 := by
            rw [← sq_abs (x₀ - a j)]
            linarith [pow_le_pow_left₀ (by norm_num) (by linarith : (4 : ℝ) ≤ |x₀ - a j|) 2,
              show (4 : ℝ) ^ 2 = 16 by norm_num]
          linarith [pow_le_one₀ (n := 2) hy₀_pos.le (by linarith : y₀ ≤ 1)]
        have h20 := pow_le_pow_left₀ (by positivity) harg_lt.le 2
        exact (by linarith [show ((1 / 20 : ℝ) ^ 2) = 1 / 400 by norm_num] :
          (ρ_lo * t / (2 * (R_a + 3))) ^ 2 ≤ 49 / 512).trans
          ((le_div_iff₀ (by positivity)).mpr (by linarith))
    linarith [show (x - E) ^ 2 / (2 * t) = (x - E) ^ 2 / (4 * t) + (x - E) ^ 2 / (4 * t) by ring]
  · push Not at hfar
    exact bianeRePhi_far_sub_ge hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀_icc hx₀_E
      hfar.le hy_hi hnum

/-- Quadratic end-segment lower bound on `bianeRePhi` at `|x| = R` for ALL `|y| ≤ 2 * ρ_hi * t`
(including `y = 0`). -/
theorem bianeRePhi_end_sub_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re R_a R x₀ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hRa : 2 ≤ R_a) (ha : ∀ j : Fin N, |a j| ≤ R_a) (hR : max (|E| + 2) (R_a + 1) ≤ R)
    (ht_wing : M_re ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t))
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4)) (hx₀_E : |x₀ - E| ≤ M_re * t)
    {x y : ℝ} (hxR : |x| = R) (hy_hi : |y| ≤ 2 * ρ_hi * t) :
    (x - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t ⟨x, y⟩ - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩ := by
  have hx₀_icc : x₀ ∈ Icc (E - η₀) (E + η₀) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  obtain ⟨hρt_lt, _, _, _⟩ :=
    biane_wing_t_and_denom_bounds hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀_icc
  have hxE : 2 ≤ |x - E| := by
    linarith [abs_sub_abs_le_abs_sub x E, le_max_left (|E| + 2) (R_a + 1)]
  have hnum : ∀ j : Fin N, ((ρ_lo / 2) * t) ^ 2 ≤ (x - a j) ^ 2 + y ^ 2 := fun j ↦ by
    have hxa : 1 ≤ |x - a j| := by
      linarith [abs_sub_abs_le_abs_sub x (a j), ha j, le_max_right (|E| + 2) (R_a + 1)]
    have h1 : 1 ≤ (x - a j) ^ 2 := by rw [← sq_abs (x - a j)]; nlinarith
    nlinarith [sq_nonneg y, show 0 ≤ (ρ_lo / 2) * t by positivity,
      show (ρ_lo / 2) * t < 1 by linarith [mul_le_mul_of_nonneg_right hρ_le ht.le]]
  exact bianeRePhi_far_sub_ge hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀_icc hx₀_E
    hxE hy_hi hnum

/-! ### Explicit staircase contour grid construction -/

private def bianeXGrid (E η₀ R : ℝ) (K : ℕ) (i : Fin (K + 3)) : ℝ :=
  if i.val = 0 then -R else if i.val = K + 2 then R
  else (E - η₀) + ((i.val - 1 : ℕ) : ℝ) * (2 * η₀ / (K : ℝ))

private lemma bianeXGrid_strictMono {E η₀ R : ℝ} {K : ℕ} (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hR_E : |E| + 2 ≤ R) (hK : 0 < K) : StrictMono (bianeXGrid E η₀ R K) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnegR : -R < E - η₀ := by linarith [(abs_le.mp (le_refl |E|)).1]
  have hposR : E + η₀ < R := by linarith [(abs_le.mp (le_refl |E|)).2]
  intro i j hij; have hij' : i.val < j.val := hij
  unfold bianeXGrid; split_ifs with hi0 hj0 hjM hjM' hiM hjM''
  all_goals try omega
  · linarith
  · linarith [show 0 ≤ ((j.val - 1 : ℕ) : ℝ) * (2 * η₀ / (K : ℝ)) by positivity]
  · have hleK : ((i.val - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : i.val - 1 ≤ K)
    linarith [(mul_le_mul_of_nonneg_right hleK (by positivity : 0 ≤ 2 * η₀ / (K : ℝ))).trans_eq
      (mul_div_cancel₀ _ hK_pos.ne')]
  · have hlt : ((i.val - 1 : ℕ) : ℝ) < ((j.val - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.val - 1 < j.val - 1)
    nlinarith [show 0 < 2 * η₀ / (K : ℝ) by positivity]

private lemma biane_staircase_sep_and_phase {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ x₀ δ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀_icc : x₀ ∈ Icc (E - η₀) (E + η₀))
    (hsaddle : (x₀ - E) / t - (empStieltjes a ⟨x₀, bianeY a t x₀⟩).re = 0)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (ρ_lo / 4) * t) :
    (∀ z : ℂ, z.re ∈ Icc (E - η₀) (E + η₀) → ∀ y : ℝ,
      ((bianeY a t z.re + (3 / 4) * δ ≤ |z.im| ∧ |y| ≤ bianeY a t x₀) ∨
       (|z.im| ≤ bianeY a t z.re - (3 / 4) * δ ∧ bianeY a t x₀ ≤ |y|)) →
      δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
    (∀ z : ℂ, z.re ∈ Icc (E - η₀) (E + η₀) → |(|z.im|) - bianeY a t z.re| ≤ (5 / 4) * δ →
      (1 / (18 * t)) * (z.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤
        bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) := by
  refine ⟨fun z hz y hcase ↦ ?_, fun z hz hzim ↦ ?_⟩
  · by_cases hdx : δ / 36 ≤ |z.re - x₀|
    · exact hdx.trans (by simpa using Complex.abs_re_le_norm (z - ⟨x₀, y⟩))
    · push Not at hdx
      have hdy : |bianeY a t z.re - bianeY a t x₀| ≤ δ / 4 := by
        linarith [abs_bianeY_sub_le hN a ht hρ_lo hρ_le hρ_ratio hm_im hz hx₀_icc]
      have him : δ / 2 ≤ |z.im - y| := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith [abs_sub_abs_le_abs_sub z.im y, (abs_le.mp hdy).1]
        · have htri := abs_sub_abs_le_abs_sub y z.im; rw [abs_sub_comm] at htri
          linarith [(abs_le.mp hdy).2]
      exact (by linarith : δ / 36 ≤ δ / 2).trans
        (him.trans (by simpa using Complex.abs_im_le_norm (z - ⟨x₀, y⟩)))
  · have hyz_mem := (bianeY_spec hN a ht hρ_lo hρ_le hm_im hz).2.1
    have hpert := abs_bianeRePhi_vert_perturb_le hN a ht hρ_lo hρ_le hm_im hz
      (by linarith [hyz_mem.1] : |(|z.im|) - bianeY a t z.re| ≤ bianeY a t z.re / 2)
    have hcurv := bianeRePhi_curve_sub_ge hN a ht hρ_lo hρ_le hρ_ratio hm_im hx₀_icc hsaddle hz
    rw [bianeRePhi_eq_abs_im a E t z]
    have hsq : (|z.im| - bianeY a t z.re) ^ 2 ≤ ((5 / 4) * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzim 2
    have hpert2 : |bianeRePhi a E t ⟨z.re, |z.im|⟩ - bianeRePhi a E t ⟨z.re, bianeY a t z.re⟩| ≤
        (4 / t) * δ ^ 2 := hpert.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by
      linarith [show 0 ≤ δ ^ 2 / t by positivity,
        show (5 / (2 * t)) * ((5 / 4) * δ) ^ 2 = (125 / 32) * (δ ^ 2 / t) by ring,
        show (4 / t) * δ ^ 2 = 4 * (δ ^ 2 / t) by ring]))
    linarith [(abs_le.mp hpert2).1]

/-- Explicit outer and inner staircase grids enclosing the Biane curve on `[-R, R]`,
with uniform step-jump bounds, separation from the saddle vertical line, and phase lower bounds
on every interior slab, vertical step, wing slab, and vertical end segment. -/
theorem exists_biane_staircase_grids {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {E t ρ_lo ρ_hi η₀ M_re R_a R x₀ δ : ℝ} (ht : 0 < t) (hρ_lo : 0 < ρ_lo)
    (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1) (hRa : 2 ≤ R_a) (ha : ∀ j : Fin N, |a j| ≤ R_a)
    (hR : max (|E| + 2) (R_a + 1) ≤ R)
    (ht_wing : M_re ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t))
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4)) (hx₀_E : |x₀ - E| ≤ M_re * t)
    (hsaddle : (x₀ - E) / t - (empStieltjes a ⟨x₀, bianeY a t x₀⟩).re = 0)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (ρ_lo / 4) * t) :
    ∃ (M : ℕ) (xGrid : Fin (M + 1) → ℝ) (hOut hIn : Fin M → ℝ),
      3 ≤ M ∧ xGrid 0 = -R ∧ xGrid (Fin.last M) = R ∧ StrictMono xGrid ∧
      (∀ (h1 : 1 < M + 1), xGrid ⟨1, h1⟩ = E - η₀) ∧
      (∀ (hM1 : M - 1 < M + 1), xGrid ⟨M - 1, hM1⟩ = E + η₀) ∧
      (∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M →
        xGrid m.succ - xGrid m.castSucc ≤ δ / 36 ∧
        hOut m = bianeY a t (xGrid m.castSucc) + δ ∧
        hIn m = bianeY a t (xGrid m.castSucc) - δ ∧
        ∀ x ∈ Icc (xGrid m.castSucc) (xGrid m.succ),
          bianeY a t x + (3 / 4) * δ ≤ hOut m ∧ hOut m ≤ bianeY a t x + (5 / 4) * δ ∧
          bianeY a t x - (5 / 4) * δ ≤ hIn m ∧ hIn m ≤ bianeY a t x - (3 / 4) * δ) ∧
      (∀ m : Fin M, m.val = 0 →
        hOut m = bianeY a t (E - η₀) + δ ∧ hIn m = bianeY a t (E - η₀) - δ) ∧
      (∀ m : Fin M, m.val = M - 1 →
        hOut m = bianeY a t (E + η₀) + δ ∧ hIn m = bianeY a t (E + η₀) - δ) ∧
      (∀ m : Fin M, (ρ_lo / 2) * t ≤ hIn m ∧ hIn m < hOut m ∧ hOut m ≤ 2 * ρ_hi * t) ∧
      (∀ m m' : Fin M, m'.val = m.val + 1 →
        |hOut m' - hOut m| ≤ 9 * (xGrid m.succ - xGrid m.castSucc) ∧
        |hIn m' - hIn m| ≤ 9 * (xGrid m.succ - xGrid m.castSucc)) ∧
      (∀ m : Fin M, ∀ z : ℂ, z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
        |z.im| = hOut m → ∀ y : ℝ, |y| ≤ bianeY a t x₀ → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
      (∀ m m' : Fin M, m'.val = m.val + 1 → ∀ z : ℂ, z.re = xGrid m'.castSucc →
        |z.im| ∈ uIcc (hOut m) (hOut m') →
        ∀ y : ℝ, |y| ≤ bianeY a t x₀ → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
      (∀ z : ℂ, |z.re| = R → |z.im| ≤ 2 * ρ_hi * t → ∀ y : ℝ, δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
      (∀ m : Fin M, ∀ z : ℂ, z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
        |z.im| = hIn m → ∀ y : ℝ, bianeY a t x₀ ≤ |y| → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
      (∀ m m' : Fin M, m'.val = m.val + 1 → ∀ z : ℂ, z.re = xGrid m'.castSucc →
        |z.im| ∈ uIcc (hIn m) (hIn m') →
        ∀ y : ℝ, bianeY a t x₀ ≤ |y| → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖) ∧
      (∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M → ∀ z : ℂ,
        z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → (|z.im| = hOut m ∨ |z.im| = hIn m) →
        (1 / (18 * t)) * (z.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤
          bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) ∧
      (∀ m m' : Fin M, m'.val = m.val + 1 → ∀ z : ℂ, z.re = xGrid m'.castSucc →
        (|z.im| ∈ uIcc (hOut m) (hOut m') ∨ |z.im| ∈ uIcc (hIn m) (hIn m')) →
        (1 / (18 * t)) * (z.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤
          bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) ∧
      (∀ m : Fin M, (m.val = 0 ∨ m.val = M - 1) → ∀ z : ℂ,
        z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → (|z.im| = hOut m ∨ |z.im| = hIn m) →
        (z.re - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) ∧
      (∀ z : ℂ, |z.re| = R → |z.im| ≤ 2 * ρ_hi * t →
        (z.re - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) := by
  have hx₀_icc : x₀ ∈ Icc (E - η₀) (E + η₀) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hR_E : |E| + 2 ≤ R := le_trans (le_max_left _ _) hR
  have hδ_lt_η₀ : δ ≤ η₀ / 8 := by
    have h2ρ : 2 * ρ_hi ^ 2 * t ≤ η₀ ^ 2 / (4 * t) := by
      linarith [show 0 ≤ M_re ^ 2 * t / 2 by positivity,
        abs_nonneg (Real.log (ρ_lo * t / (2 * (R_a + 3))))]
    have h1 := mul_le_mul_of_nonneg_left h2ρ (by positivity : (0 : ℝ) ≤ 4 * t)
    rw [mul_div_cancel₀ _ (by positivity : (4 * t : ℝ) ≠ 0)] at h1
    have h2ρt : 2 * ρ_hi * t ≤ η₀ := by nlinarith [sq_nonneg (2 * ρ_hi * t)]
    linarith [mul_le_mul_of_nonneg_right hρ_le ht.le]
  let K : ℕ := Nat.ceil (72 * η₀ / δ) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hstep_le : 2 * η₀ / (K : ℝ) ≤ δ / 36 := by
    have h1 := mul_le_mul_of_nonneg_left
      ((Nat.le_ceil (72 * η₀ / δ)).trans (by exact_mod_cast Nat.le_succ _ : _ ≤ (K : ℝ))) hδ_pos.le
    rw [mul_div_cancel₀ _ hδ_pos.ne'] at h1; rw [div_le_iff₀ hK_pos]; linarith
  let M : ℕ := K + 2
  let xGrid : Fin (M + 1) → ℝ := bianeXGrid E η₀ R K
  let anchor : Fin M → ℝ := fun m ↦ if m.val = 0 then E - η₀ else xGrid m.castSucc
  let hOut : Fin M → ℝ := fun m ↦ bianeY a t (anchor m) + δ
  let hIn : Fin M → ℝ := fun m ↦ bianeY a t (anchor m) - δ
  have hx0_eq : xGrid 0 = -R := by simp [xGrid, bianeXGrid]
  have hxM_eq : xGrid (Fin.last M) = R := by simp [xGrid, bianeXGrid, M]
  have hx1_eq : ∀ h1 : 1 < M + 1, xGrid ⟨1, h1⟩ = E - η₀ := fun _ ↦ by simp [xGrid, bianeXGrid, M]
  have hxM1_eq : ∀ hM1 : M - 1 < M + 1, xGrid ⟨M - 1, hM1⟩ = E + η₀ := fun _ ↦ by
    simp only [xGrid, bianeXGrid, show M - 1 ≠ 0 by omega, show M - 1 ≠ K + 2 by omega,
      ↓reduceIte, show M - 1 - 1 = K by omega]
    field_simp [hK_pos.ne']; ring
  have hstrict : StrictMono xGrid := bianeXGrid_strictMono hη₀ hη₀_le hR_E (Nat.succ_pos _)
  have hx_int : ∀ i : Fin (M + 1), 1 ≤ i.val → i.val ≤ M - 1 → xGrid i ∈ Icc (E - η₀) (E + η₀) :=
    fun i hi1 hi2 ↦
      ⟨hx1_eq (by omega) ▸ hstrict.monotone (Fin.mk_le_mk.mpr hi1 : ⟨1, by omega⟩ ≤ i),
       hxM1_eq (by omega) ▸ hstrict.monotone (Fin.mk_le_mk.mpr hi2 : i ≤ ⟨M - 1, by omega⟩)⟩
  have hx_cast : ∀ m : Fin M, 1 ≤ m.val → xGrid m.castSucc ∈ Icc (E - η₀) (E + η₀) := fun m hm ↦
    hx_int m.castSucc (by simp only [Fin.val_castSucc]; omega)
      (by simp only [Fin.val_castSucc]; omega)
  have hx_succ : ∀ m : Fin M, m.val + 1 < M → xGrid m.succ ∈ Icc (E - η₀) (E + η₀) := fun m hm ↦
    hx_int m.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
  have hslab_icc : ∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M →
      ∀ x ∈ Icc (xGrid m.castSucc) (xGrid m.succ), x ∈ Icc (E - η₀) (E + η₀) :=
    fun m hm1 hm2 _ hx ↦ ⟨le_trans (hx_cast m hm1).1 hx.1, le_trans hx.2 (hx_succ m hm2).2⟩
  have hanc_pos : ∀ m : Fin M, m.val ≠ 0 → anchor m = xGrid m.castSucc := fun m h ↦ by
    simp only [anchor, h, ↓reduceIte]
  have hanchor_mem : ∀ m : Fin M, anchor m ∈ Icc (E - η₀) (E + η₀) := fun m ↦ by
    by_cases hm0 : m.val = 0
    · simp only [anchor, hm0, ↓reduceIte]; exact ⟨le_rfl, by linarith⟩
    · rw [hanc_pos m hm0]; exact hx_cast m (by omega)
  have hstep_eq : ∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M →
      xGrid m.succ - xGrid m.castSucc = 2 * η₀ / (K : ℝ) := fun m hm1 hm2 ↦ by
    simp only [xGrid, bianeXGrid, show m.succ.val ≠ 0 by simp only [Fin.val_succ]; omega,
      show m.succ.val ≠ K + 2 by simp only [Fin.val_succ]; omega,
      show m.castSucc.val ≠ 0 by simp only [Fin.val_castSucc]; omega,
      show m.castSucc.val ≠ K + 2 by simp only [Fin.val_castSucc]; omega, ↓reduceIte]
    have hnat : ((m.succ.val - 1 : ℕ) : ℝ) = ((m.castSucc.val - 1 : ℕ) : ℝ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact_mod_cast (by omega : m.val + 1 - 1 = m.val - 1 + 1)
    rw [hnat]; ring
  have hband_int : ∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M →
      ∀ x ∈ Icc (xGrid m.castSucc) (xGrid m.succ),
        bianeY a t x + (3 / 4) * δ ≤ hOut m ∧ hOut m ≤ bianeY a t x + (5 / 4) * δ ∧
        bianeY a t x - (5 / 4) * δ ≤ hIn m ∧ hIn m ≤ bianeY a t x - (3 / 4) * δ := by
    intro m hm1 hm2 x hx
    have hlip := abs_bianeY_sub_le hN a ht hρ_lo hρ_le hρ_ratio hm_im
      (hx_cast m hm1) (hslab_icc m hm1 hm2 x hx)
    have hdx : |xGrid m.castSucc - x| ≤ δ / 36 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_sub_right hx.2 _).trans ((hstep_eq m hm1 hm2).le.trans hstep_le)
    have hdy : |bianeY a t (xGrid m.castSucc) - bianeY a t x| ≤ δ / 4 := by linarith
    dsimp only [hOut, hIn]; rw [hanc_pos m (by omega)]
    exact ⟨by linarith [(abs_le.mp hdy).1], by linarith [(abs_le.mp hdy).2],
      by linarith [(abs_le.mp hdy).1], by linarith [(abs_le.mp hdy).2]⟩
  have hjump : ∀ m m' : Fin M, m'.val = m.val + 1 →
      |hOut m' - hOut m| ≤ 9 * (xGrid m.succ - xGrid m.castSucc) ∧
      |hIn m' - hIn m| ≤ 9 * (xGrid m.succ - xGrid m.castSucc) := fun m m' hmm' ↦ by
    have hdx_nonneg : 0 ≤ xGrid m.succ - xGrid m.castSucc :=
      sub_nonneg.mpr (hstrict.monotone (by simp [Fin.le_def]))
    have hanc' : anchor m' = xGrid m.succ := by
      rw [hanc_pos m' (by omega)]; congr 1; ext; simp [hmm']
    by_cases hm0 : m.val = 0
    · have hanc : anchor m = E - η₀ := by simp only [anchor, hm0, ↓reduceIte]
      have hxm1 : xGrid m.succ = E - η₀ := by
        rw [show m.succ = ⟨1, by omega⟩ by ext; simp [hm0], hx1_eq]
      dsimp only [hOut, hIn]; rw [hanc', hanc, hxm1, sub_self, sub_self, abs_zero]
      exact ⟨by linarith, by linarith⟩
    · have hlip := abs_bianeY_sub_le hN a ht hρ_lo hρ_le hρ_ratio hm_im
        (hx_succ m (by omega)) (hx_cast m (by omega))
      rw [abs_of_nonneg hdx_nonneg] at hlip
      dsimp only [hOut, hIn]; rw [hanc', hanc_pos m hm0]
      simp only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]; exact ⟨hlip, hlip⟩
  have hstep_band : ∀ m m' : Fin M, m'.val = m.val + 1 →
      (∀ u ∈ uIcc (hOut m) (hOut m'), bianeY a t (xGrid m'.castSucc) + (3 / 4) * δ ≤ u ∧
        u ≤ bianeY a t (xGrid m'.castSucc) + (5 / 4) * δ) ∧
      (∀ u ∈ uIcc (hIn m) (hIn m'), bianeY a t (xGrid m'.castSucc) - (5 / 4) * δ ≤ u ∧
        u ≤ bianeY a t (xGrid m'.castSucc) - (3 / 4) * δ) := fun m m' hmm' ↦ by
    have hanc' := hanc_pos m' (by omega)
    have hdiff_le : |bianeY a t (anchor m) - bianeY a t (xGrid m'.castSucc)| ≤ δ / 4 := by
      by_cases hm0 : m.val = 0
      · simp only [anchor, hm0, ↓reduceIte]
        rw [show m'.castSucc = ⟨1, by omega⟩ by ext; simp [hmm', hm0], hx1_eq,
          sub_self, abs_zero]; positivity
      · have h1 := (hjump m m' hmm').1; have hstep := hstep_eq m (by omega) (by omega)
        dsimp only [hOut] at h1; rw [hanc', add_sub_add_right_eq_sub, abs_sub_comm] at h1; linarith
    have hOut' : hOut m' = bianeY a t (xGrid m'.castSucc) + δ := by dsimp only [hOut]; rw [hanc']
    have hIn' : hIn m' = bianeY a t (xGrid m'.castSucc) - δ := by dsimp only [hIn]; rw [hanc']
    constructor <;> intro u hu <;> rw [mem_uIcc] at hu <;>
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [hOut, hIn] at h1 h2
    all_goals exact ⟨by linarith [(abs_le.mp hdiff_le).1, hOut', hIn'],
      by linarith [(abs_le.mp hdiff_le).2, hOut', hIn']⟩
  obtain ⟨hsep_int, hphase_int⟩ :=
    biane_staircase_sep_and_phase hN a ht hρ_lo hρ_le hρ_ratio hm_im hx₀_icc hsaddle hδ_pos hδ_le
  have hsep_wing : ∀ z : ℂ, η₀ ≤ |z.re - E| → ∀ y : ℝ, δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖ := by
    intro z hzE y
    have htri := abs_sub_abs_le_abs_sub (z.re - E) (x₀ - E)
    rw [sub_sub_sub_cancel_right] at htri
    have hx0_q : |x₀ - E| ≤ η₀ / 4 := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    exact (by linarith : δ / 36 ≤ |z.re - x₀|).trans
      (by simpa using Complex.abs_re_le_norm (z - ⟨x₀, y⟩))
  have hpos_bounds : ∀ m : Fin M,
      (ρ_lo / 2) * t ≤ hIn m ∧ hIn m < hOut m ∧ hOut m ≤ 2 * ρ_hi * t := fun m ↦ by
    have hym := (bianeY_spec hN a ht hρ_lo hρ_le hm_im (hanchor_mem m)).2.1
    dsimp only [hIn, hOut]
    exact ⟨by linarith [hym.1], by linarith,
      by linarith [hym.2, mul_le_mul_of_nonneg_right hρ_le ht.le]⟩
  have hwing_x : ∀ m : Fin M, (m.val = 0 ∨ m.val = M - 1) →
      ∀ x ∈ Icc (xGrid m.castSucc) (xGrid m.succ), x ∈ Icc (-R) R ∧ η₀ ≤ |x - E| := by
    intro m hm x hx
    refine ⟨⟨le_trans (hx0_eq ▸ hstrict.monotone (Fin.zero_le m.castSucc)) hx.1,
      le_trans hx.2 (hxM_eq ▸ hstrict.monotone (Fin.le_last m.succ))⟩, ?_⟩
    rcases hm with hm0 | hmM
    · have hx2 := hx.2; rw [show m.succ = ⟨1, by omega⟩ by ext; simp [hm0], hx1_eq] at hx2
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hx1 := hx.1; rw [show m.castSucc = ⟨M - 1, by omega⟩ by ext; simp [hmM], hxM1_eq] at hx1
      rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨M, xGrid, hOut, hIn, by omega, hx0_eq, hxM_eq, hstrict, hx1_eq, hxM1_eq, ?_, ?_, ?_,
    hpos_bounds, hjump, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m hm1 hm2 ↦ ⟨(hstep_eq m hm1 hm2).le.trans hstep_le,
      by dsimp only [hOut]; rw [hanc_pos m (by omega)],
      by dsimp only [hIn]; rw [hanc_pos m (by omega)], hband_int m hm1 hm2⟩
  · exact fun m hm0 ↦ ⟨by simp only [hOut, anchor, hm0, ↓reduceIte],
      by simp only [hIn, anchor, hm0, ↓reduceIte]⟩
  · intro m hmM
    have hanc : anchor m = E + η₀ := by
      rw [hanc_pos m (by omega), show m.castSucc = ⟨M - 1, by omega⟩ by ext; simp [hmM], hxM1_eq]
    exact ⟨by dsimp only [hOut]; rw [hanc], by dsimp only [hIn]; rw [hanc]⟩
  · exact fun m z hz hzim y hy ↦ if hw : m.val = 0 ∨ m.val = M - 1 then
      hsep_wing z (hwing_x m hw z.re hz).2 y else
      hsep_int z (hslab_icc m (by omega) (by omega) z.re hz) y
        (.inl ⟨hzim ▸ (hband_int m (by omega) (by omega) z.re hz).1, hy⟩)
  · exact fun m m' hmm' z hzre hzim y hy ↦ hsep_int z (hzre ▸ hx_cast m' (by omega)) y
      (.inl ⟨hzre ▸ ((hstep_band m m' hmm').1 |z.im| hzim).1, hy⟩)
  · exact fun z hzR _ y ↦ hsep_wing z (by linarith [abs_sub_abs_le_abs_sub z.re E]) y
  · exact fun m z hz hzim y hy ↦ if hw : m.val = 0 ∨ m.val = M - 1 then
      hsep_wing z (hwing_x m hw z.re hz).2 y else
      hsep_int z (hslab_icc m (by omega) (by omega) z.re hz) y
        (.inr ⟨hzim ▸ (hband_int m (by omega) (by omega) z.re hz).2.2.2, hy⟩)
  · exact fun m m' hmm' z hzre hzim y hy ↦ hsep_int z (hzre ▸ hx_cast m' (by omega)) y
      (.inr ⟨hzre ▸ ((hstep_band m m' hmm').2 |z.im| hzim).2, hy⟩)
  · exact fun m hm1 hm2 z hz hzim ↦ hphase_int z (hslab_icc m hm1 hm2 z.re hz) (by
      have hb := hband_int m hm1 hm2 z.re hz
      rcases hzim with h | h <;> rw [h, abs_le] <;> constructor <;> linarith)
  · exact fun m m' hmm' z hzre hzim ↦ hphase_int z (hzre ▸ hx_cast m' (by omega)) (by
      rcases hzim with h | h
      · have hb := (hstep_band m m' hmm').1 |z.im| h; rw [hzre, abs_le]; constructor <;> linarith
      · have hb := (hstep_band m m' hmm').2 |z.im| h; rw [hzre, abs_le]; constructor <;> linarith)
  · exact fun m hm z hz hzim ↦
      bianeRePhi_wing_sub_ge hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha ht_wing hm_im hx₀ hx₀_E
        (hwing_x m hm z.re hz).1 (hwing_x m hm z.re hz).2
        (by have ⟨hlo, hlt, _⟩ := hpos_bounds m; rcases hzim with h | h <;> linarith)
        (by have ⟨_, hlt, hhi⟩ := hpos_bounds m; rcases hzim with h | h <;> linarith)
  · exact fun z hzR hzim ↦ bianeRePhi_end_sub_ge hN a ht hρ_lo hρ_le hη₀ hη₀_le hRa ha hR ht_wing
      hm_im hx₀ hx₀_E hzR hzim

end ProbabilityTheory
