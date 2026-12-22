module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Blaschke Products and Sub-Maximal Exponential Approximation

This module constructs finite imaginary-axis Blaschke products in `RatFunc.unitaryRatSet n`
and proves that for every degree `n : ℕ` and frequency `ω ∈ [0, (n + 1) * π)`, there exists a
unitary `(n, n)`-rational function whose uniform approximation error to `exp (i ω x)` on
`[-1, 1]` is strictly less than `2`.

## Main declarations

* `RatFunc.IsImagUnitary.eval_mul_imag`: multiplicativity of `r ↦ r.eval (RingHom.id ℂ) (I * x)`
  for imaginary-axis unitary rational functions.
* `RatFunc.IsImagUnitary.mul_mem_unitaryRatSet` and `RatFunc.IsImagUnitary.inv_mem_unitaryRatSet`:
  degree-additive closure of `RatFunc.unitaryRatSet`.
* `RatFunc.blaschkeFactor`: elementary degree-`1` imaginary-axis Blaschke factor
  `(X + a - I * c) / (a + I * c - X)`.
* `RatFunc.exists_unitaryRatSet_imagUniformError_lt_two`: existence of a unitary `(n, n)`-rational
  approximant with `imagUniformError ω r < 2` whenever `0 ≤ ω < (n + 1) * π`.

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Multiplicativity and Closure of `RatFunc.unitaryRatSet` -/

/-- Multiplicativity of evaluation along `iℝ` for imaginary-axis unitary rational functions. -/
theorem IsImagUnitary.eval_mul_imag {r₁ r₂ : RatFunc ℂ} (h₁ : r₁.IsImagUnitary)
    (h₂ : r₂.IsImagUnitary) (x : ℝ) :
    (r₁ * r₂).eval (RingHom.id ℂ) (Complex.I * x) =
      r₁.eval (RingHom.id ℂ) (Complex.I * x) * r₂.eval (RingHom.id ℂ) (Complex.I * x) := by
  have hd1 := h₁.denom_eval_imag_ne_zero x
  have hd2 := h₂.denom_eval_imag_ne_zero x
  have hd12 : (r₁ * r₂).denom.eval (Complex.I * x) ≠ 0 := fun h0 ↦ by
    have hm := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r₁ r₂) h0
    rw [Polynomial.eval_mul] at hm
    exact mul_ne_zero hd1 hd2 hm
  have hm := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) (RatFunc.num_denom_mul r₁ r₂)
  simp only [Polynomial.eval_mul] at hm
  simp only [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id, div_mul_div_comm]
  exact (div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)).mpr hm

/-- Inversion preserves membership in `RatFunc.unitaryRatSet n`. -/
theorem IsImagUnitary.inv_mem_unitaryRatSet {n : ℕ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) : r⁻¹ ∈ unitaryRatSet n := by
  rcases mem_unitaryRatSet_iff.mp hr with ⟨hnum, hden, hu⟩
  have hinv : r⁻¹.IsImagUnitary := hu.inv
  refine mem_unitaryRatSet_iff.mpr ⟨?_, ?_, hinv⟩
  · have hmul := RatFunc.num_denom_mul r r⁻¹
    rw [mul_inv_cancel₀ hu.ne_zero, RatFunc.num_one, RatFunc.denom_one, one_mul, mul_one] at hmul
    rw [hinv.natDegree_num_eq_denom]
    exact (Polynomial.natDegree_le_of_dvd (RatFunc.denom_inv_dvd r)
      (RatFunc.num_ne_zero hu.ne_zero)).trans hnum
  · exact (Polynomial.natDegree_le_of_dvd (RatFunc.denom_inv_dvd r)
      (RatFunc.num_ne_zero hu.ne_zero)).trans hnum

/-- Product of unitary rational functions in degrees `m` and `n` lies in degree `m + n`. -/
theorem IsImagUnitary.mul_mem_unitaryRatSet {m n : ℕ} {r₁ r₂ : RatFunc ℂ}
    (h₁ : r₁ ∈ unitaryRatSet m) (h₂ : r₂ ∈ unitaryRatSet n) :
    r₁ * r₂ ∈ unitaryRatSet (m + n) := by
  rcases mem_unitaryRatSet_iff.mp h₁ with ⟨hn₁, hd₁, hu₁⟩
  rcases mem_unitaryRatSet_iff.mp h₂ with ⟨hn₂, hd₂, hu₂⟩
  have hmul : (r₁ * r₂).IsImagUnitary := hu₁.mul hu₂
  have hd_dvd : (r₁ * r₂).denom ∣ r₁.denom * r₂.denom := RatFunc.denom_mul_dvd r₁ r₂
  have hden_ne : r₁.denom * r₂.denom ≠ 0 := mul_ne_zero r₁.denom_ne_zero r₂.denom_ne_zero
  have hden_le : (r₁ * r₂).denom.natDegree ≤ m + n := by
    calc (r₁ * r₂).denom.natDegree
        ≤ (r₁.denom * r₂.denom).natDegree := Polynomial.natDegree_le_of_dvd hd_dvd hden_ne
      _ ≤ r₁.denom.natDegree + r₂.denom.natDegree := Polynomial.natDegree_mul_le
      _ ≤ m + n := Nat.add_le_add hd₁ hd₂
  refine mem_unitaryRatSet_iff.mpr ⟨?_, hden_le, hmul⟩
  rw [hmul.natDegree_num_eq_denom]
  exact hden_le

private lemma finset_prod_isImagUnitary {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, (f i).IsImagUnitary) : (∏ i ∈ s, f i).IsImagUnitary := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_eval_imag {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ s, (f i).IsImagUnitary) (x : ℝ) :
    (∏ i ∈ s, f i).eval (RingHom.id ℂ) (Complex.I * x) =
      ∏ i ∈ s, (f i).eval (RingHom.id ℂ) (Complex.I * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := finset_prod_isImagUnitary s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      rw [h1.eval_mul_imag h2 x, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Elementary Degree-`1` Imaginary-Axis Blaschke Factors -/

/-- Degree-`1` imaginary-axis Blaschke factor `(X + a - I * c) / (a + I * c - X)`. -/
noncomputable def blaschkeFactor (a c : ℝ) : RatFunc ℂ :=
  algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.X + Polynomial.C ((a : ℂ) - Complex.I * c)) /
    algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.C ((a : ℂ) + Complex.I * c) - Polynomial.X)

/-- Definitional unfolding of `RatFunc.blaschkeFactor`. -/
theorem blaschkeFactor_def (a c : ℝ) :
    blaschkeFactor a c =
      algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.X + Polynomial.C ((a : ℂ) - Complex.I * c)) /
        algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.C ((a : ℂ) + Complex.I * c) - Polynomial.X) := by rfl

private lemma blaschkeDenom_ne_zero (a c : ℝ) :
    Polynomial.C ((a : ℂ) + Complex.I * c) - Polynomial.X ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h0
  simp at h1

private lemma blaschkeDenom_eval_imag_ne_zero {a : ℝ} (ha : 0 < a) (c x : ℝ) :
    (Polynomial.C ((a : ℂ) + Complex.I * c) - Polynomial.X).eval (Complex.I * x) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
  linarith

private lemma eval_poly_div_imag {p q : ℂ[X]} {x : ℝ} (hq : q.eval (Complex.I * x) ≠ 0) :
    (algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q).eval (RingHom.id ℂ) (Complex.I * x) =
      p.eval (Complex.I * x) / q.eval (Complex.I * x) := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by rw [h0, Polynomial.eval_zero])
  set r := algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q
  have hmul : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hd0 : r.denom.eval (Complex.I * x) ≠ 0 := fun h0 ↦
    hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h0)
  have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) hmul
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at hev
  rw [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
  exact (div_eq_div_iff hd0 hq).mpr hev

/-- For `a > 0`, `RatFunc.blaschkeFactor a c` is imaginary-axis unitary. -/
theorem blaschkeFactor_isImagUnitary {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (blaschkeFactor a c).IsImagUnitary := by
  rw [isImagUnitary_def]
  intro x
  have hne := blaschkeDenom_eval_imag_ne_zero ha c x
  rw [blaschkeFactor_def, eval_poly_div_imag hne]
  have hev : (Polynomial.X + Polynomial.C ((a : ℂ) - Complex.I * c)).eval (Complex.I * x) /
      (Polynomial.C ((a : ℂ) + Complex.I * c) - Polynomial.X).eval (Complex.I * x) =
      ((a : ℂ) + Complex.I * ((x - c : ℝ) : ℂ)) /
        ((a : ℂ) - Complex.I * ((x - c : ℝ) : ℂ)) := by
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1 <;> push_cast <;> ring
  rw [hev, norm_div]
  have hconj : star ((a : ℂ) + Complex.I * ((x - c : ℝ) : ℂ)) =
      (a : ℂ) - Complex.I * ((x - c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hd_ne : ((a : ℂ) - Complex.I * ((x - c : ℝ) : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hnum_ne : ((a : ℂ) + Complex.I * ((x - c : ℝ) : ℂ)) ≠ 0 := fun h0 ↦
    hd_ne (by rw [← hconj, h0, star_zero])
  rw [← hconj, norm_star, div_self (norm_ne_zero_iff.mpr hnum_ne)]

/-- For `a > 0`, `RatFunc.blaschkeFactor a c` belongs to `RatFunc.unitaryRatSet 1`. -/
theorem blaschkeFactor_mem_unitaryRatSet {a : ℝ} (ha : 0 < a) (c : ℝ) :
    blaschkeFactor a c ∈ unitaryRatSet 1 := by
  rw [blaschkeFactor_def]
  refine mem_unitaryRatSet_of_poly_div ?_ ?_ (blaschkeDenom_ne_zero a c)
    (blaschkeFactor_isImagUnitary ha c)
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact zero_le_one))
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_C]; exact zero_le_one) Polynomial.natDegree_X_le)

/-- Exponential phase formula for `RatFunc.blaschkeFactor a c` along `iℝ` when `a > 0`. -/
theorem blaschkeFactor_eval_imag {a : ℝ} (ha : 0 < a) (c x : ℝ) :
    (blaschkeFactor a c).eval (RingHom.id ℂ) (Complex.I * x) =
      Complex.exp (Complex.I * (2 * Real.arctan ((x - c) / a))) := by
  have hne := blaschkeDenom_eval_imag_ne_zero ha c x
  rw [blaschkeFactor_def, eval_poly_div_imag hne]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  set y : ℝ := (x - c) / a
  set s : ℝ := a * Real.sqrt (1 + y ^ 2)
  have hs_pos : 0 < s := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  have hsqrt_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_pos : (s : ℂ) * Complex.exp (Complex.I * Real.arctan y) =
      ((a : ℂ) + Complex.I * ((x - c : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    dsimp [s]
    push_cast
    rw [show (x : ℂ) - (c : ℂ) = (a : ℂ) * (y : ℂ) by push_cast [y]; field_simp [ha.ne']]
    field_simp [hsqrt_ne]
  have hexp_neg : (s : ℂ) * Complex.exp (-(Complex.I * Real.arctan y)) =
      ((a : ℂ) - Complex.I * ((x - c : ℝ) : ℂ)) := by
    rw [show -(Complex.I * (Real.arctan y : ℂ)) = ((-Real.arctan y : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    dsimp [s]
    push_cast
    rw [show (x : ℂ) - (c : ℂ) = (a : ℂ) * (y : ℂ) by push_cast [y]; field_simp [ha.ne']]
    field_simp [hsqrt_ne]
    ring
  have hnum_eq : Complex.I * (x : ℂ) + ((a : ℂ) - Complex.I * (c : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * Real.arctan y) := by
    rw [hexp_pos]; push_cast; ring
  have hden_eq : ((a : ℂ) + Complex.I * (c : ℂ)) - Complex.I * (x : ℂ) =
      (s : ℂ) * Complex.exp (-(Complex.I * Real.arctan y)) := by
    rw [hexp_neg]; push_cast; ring
  rw [hnum_eq, hden_eq]
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  rw [mul_div_mul_left _ _ hs_c, ← Complex.exp_sub]
  congr 1
  ring

/-! ### Sub-Maximal Exponential Approximation for `0 ≤ ω < (n + 1) * π` -/

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (0 : ℝ))
    Real.continuous_arctan.continuousOn
    (fun y _ ↦ (Real.differentiableAt_arctan y).differentiableWithinAt)
    (fun y _ ↦ by
      rw [Real.deriv_arctan]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity))
    0 (Set.mem_Ici.mpr le_rfl) t (Set.mem_Ici.mpr ht) ht
  simpa using hmv

private lemma abs_sin_lt_one_of_abs_lt_pi_div_two {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    |Real.sin θ| < 1 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma two_mul_arctan_lower_of_pos {a y d : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : d ≤ y) :
    Real.pi - 2 * a / d ≤ 2 * Real.arctan (y / a) := by
  have hy_pos : 0 < y := hd.trans_le hy
  have hinv := Real.arctan_inv_of_pos (div_pos hy_pos ha)
  rw [inv_div] at hinv
  have h1 : Real.arctan (a / y) ≤ a / y := arctan_le_self_of_nonneg (div_nonneg ha.le hy_pos.le)
  have h2 : a / y ≤ a / d := div_le_div_of_nonneg_left ha.le hd hy
  have h2' : 2 * a / d = 2 * (a / d) := by ring
  linarith

private lemma two_mul_arctan_upper_of_neg {a y d : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : d ≤ -y) :
    2 * Real.arctan (y / a) ≤ -Real.pi + 2 * a / d := by
  have h := two_mul_arctan_lower_of_pos ha hd hy
  rw [neg_div, Real.arctan_neg] at h
  linarith

/-- For every `n : ℕ` and `ω ∈ [0, (n + 1) * π)`, there exists a unitary `(n, n)`-rational
function `r ∈ RatFunc.unitaryRatSet n` satisfying `RatFunc.imagUniformError ω r < 2`. -/
theorem exists_unitaryRatSet_imagUniformError_lt_two {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    ∃ r ∈ unitaryRatSet n, imagUniformError ω r < 2 := by
  by_cases hsmall : ω < Real.pi
  · refine ⟨1, one_mem_unitaryRatSet n, ?_⟩
    rw [isImagUnitary_one.imagUniformError_lt_iff]
    intro x hx
    have hev : (1 : RatFunc ℂ).eval (RingHom.id ℂ) (Complex.I * x) =
        Complex.exp (Complex.I * (0 : ℝ)) := by simp
    rw [hev, show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_sub_exp_I_mul]
    have hbd : |(0 - ω * x) / 2| < Real.pi / 2 := by
      have habs : |x| ≤ 1 := abs_le.mpr hx
      rw [zero_sub, abs_div, abs_neg, abs_mul, abs_of_nonneg hω0,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      nlinarith
    linarith [abs_sin_lt_one_of_abs_lt_pi_div_two hbd]
  · push Not at hsmall
    have hω_pos : 0 < ω := lt_of_lt_of_le Real.pi_pos hsmall
    set m : ℕ := Nat.floor (ω / Real.pi)
    have hm_pos : 0 < m := Nat.floor_pos.mpr ((one_le_div Real.pi_pos).mpr hsmall)
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_le_div : (m : ℝ) ≤ ω / Real.pi := Nat.floor_le (div_nonneg hω0 Real.pi_pos.le)
    have hdiv_lt_m : ω / Real.pi < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le_n : m ≤ n := by
      have hlt : (m : ℝ) < (n : ℝ) + 1 := hm_le_div.trans_lt
        ((div_lt_iff₀ Real.pi_pos).mpr hω_lt)
      have hlt_nat : m < n + 1 := by exact_mod_cast hlt
      omega
    have hm_pi_le : (m : ℝ) * Real.pi ≤ ω := (le_div_iff₀ Real.pi_pos).mp hm_le_div
    have hω_lt_mp1 : ω < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hdiv_lt_m
    set η : ℝ := min ((((m : ℝ) + 1) * Real.pi - ω) / 2) (Real.pi / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_right _ _
    have hη_le_gap : 2 * η ≤ ((m : ℝ) + 1) * Real.pi - ω := by
      have hmin := min_le_left ((((m : ℝ) + 1) * Real.pi - ω) / 2) (Real.pi / 4)
      linarith
    set d : ℝ := η / ω
    have hd_pos : 0 < d := div_pos hη_pos hω_pos
    have hd_lt_pi : d < Real.pi / ω :=
      div_lt_div_of_pos_right (hη_le_pi4.trans_lt (by linarith [Real.pi_pos])) hω_pos
    set M : ℝ := 4 * (m : ℝ) / (ω * d) + 2
    have hM_pos : 0 < M := by positivity
    have hM_mul : 4 * (m : ℝ) / d < M * ω := by
      dsimp [M]
      have hωd : 0 < ω * d := mul_pos hω_pos hd_pos
      calc 4 * (m : ℝ) / d = (4 * (m : ℝ) / (ω * d)) * ω := by field_simp [hω_pos.ne', hd_pos.ne']
        _ < (4 * (m : ℝ) / (ω * d) + 2) * ω := by linarith
    have harctan_inv_pos : 0 < Real.arctan (1 / M) := Real.arctan_pos.mpr (one_div_pos.mpr hM_pos)
    set a : ℝ := min (d / (2 * M)) (min (Real.pi / (4 * ω * M))
      (min (d * Real.arctan (1 / M) / (2 * m)) (d * η / (4 * m))))
    have ha_pos : 0 < a := lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
    have ha1 : M * a ≤ d / 2 := by
      have h : a ≤ d / (2 * M) := min_le_left _ _
      calc M * a ≤ M * (d / (2 * M)) := mul_le_mul_of_nonneg_left h hM_pos.le
        _ = d / 2 := by field_simp [hM_pos.ne']
    have ha2 : ω * M * a ≤ Real.pi / 4 := by
      have h' : a ≤ Real.pi / (4 * ω * M) := (min_le_right _ _).trans (min_le_left _ _)
      calc ω * M * a ≤ ω * M * (Real.pi / (4 * ω * M)) :=
            mul_le_mul_of_nonneg_left h' (by positivity)
        _ = Real.pi / 4 := by field_simp [hω_pos.ne', hM_pos.ne']
    have ha3 : 2 * (m : ℝ) * a / d ≤ Real.arctan (1 / M) := by
      have h' : a ≤ d * Real.arctan (1 / M) / (2 * m) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc 2 * (m : ℝ) * a / d ≤ 2 * (m : ℝ) * (d * Real.arctan (1 / M) / (2 * m)) / d := by
            gcongr
        _ = Real.arctan (1 / M) := by field_simp [hd_pos.ne', hm_real_pos.ne']
    have ha4 : 2 * (m : ℝ) * a / d ≤ η / 2 := by
      have h' : a ≤ d * η / (4 * m) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc 2 * (m : ℝ) * a / d ≤ 2 * (m : ℝ) * (d * η / (4 * m)) / d := by gcongr
        _ = η / 2 := by field_simp [hd_pos.ne', hm_real_pos.ne']; norm_num
    let c : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) - (m : ℝ) + 1) * Real.pi) / ω
    have hc_mul : ∀ k : ℕ, ω * c k = (2 * (k : ℝ) - (m : ℝ) + 1) * Real.pi := fun k ↦ by
      dsimp [c]; field_simp [hω_pos.ne']
    have hc_step : ∀ j k : ℕ, j < k → 2 * Real.pi / ω ≤ c k - c j := fun j k hjk ↦ by
      have hkj : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        rw [← Nat.cast_sub hjk.le]
        exact_mod_cast Nat.succ_le_of_lt (Nat.sub_pos_of_lt hjk)
      dsimp [c]
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hω_pos.le
      have : (2 * (k : ℝ) - (m : ℝ) + 1) - (2 * (j : ℝ) - (m : ℝ) + 1) =
          2 * ((k : ℝ) - (j : ℝ)) := by ring
      nlinarith [Real.pi_pos]
    let r : RatFunc ℂ := ∏ k ∈ Finset.range m, blaschkeFactor a (c k)
    have hr_mem : r ∈ unitaryRatSet m := by
      have hprod : ∀ s : ℕ,
          (∏ k ∈ Finset.range s, blaschkeFactor a (c k)) ∈ unitaryRatSet s := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
            rw [Finset.prod_range_succ]
            exact IsImagUnitary.mul_mem_unitaryRatSet ih (blaschkeFactor_mem_unitaryRatSet ha_pos _)
      exact hprod m
    have hr_mem_n : r ∈ unitaryRatSet n := unitaryRatSet_mono hm_le_n hr_mem
    refine ⟨r, hr_mem_n, ?_⟩
    rw [(mem_unitaryRatSet_iff.mp hr_mem).2.2.imagUniformError_lt_iff]
    intro x hx
    let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range m, 2 * Real.arctan ((t - c k) / a)
    have hev : r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g x) := by
      dsimp [r, g]
      rw [finset_prod_eval_imag _ _ (fun k _ ↦ blaschkeFactor_isImagUnitary ha_pos _)]
      simp only [blaschkeFactor_eval_imag ha_pos]
      rw [← Complex.exp_sum]
      congr 1
      rw [Complex.ofReal_sum, Finset.mul_sum]
      push_cast
      rfl
    rw [hev, show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_sub_exp_I_mul]
    suffices hphase : |g x - ω * x| < Real.pi by
      have hhalf : |(g x - ω * x) / 2| < Real.pi / 2 := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
      linarith [abs_sin_lt_one_of_abs_lt_pi_div_two hhalf]
    by_cases hnear : ∃ k₀ ∈ Finset.range m, |x - c k₀| < d
    · obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hnear
      rw [Finset.mem_range] at hk₀_mem
      have hsplit : g x = 2 * Real.arctan ((x - c k₀) / a) +
          ∑ k ∈ (Finset.range m).erase k₀, 2 * Real.arctan ((x - c k) / a) := by
        dsimp [g]
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk₀_mem)]
      have hterm_far : ∀ k ∈ (Finset.range m).erase k₀,
          |2 * Real.arctan ((x - c k) / a) - (if k < k₀ then Real.pi else -Real.pi)| ≤
            2 * a / d := by
        intro k hk
        rw [Finset.mem_erase, Finset.mem_range] at hk
        rcases lt_trichotomy k k₀ with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte]
          have hstep := hc_step k k₀ hlt
          have hdiff_ge : d ≤ x - c k := by
            have h1 : 2 * Real.pi / ω - d ≤ x - c k := by linarith [abs_lt.mp hk₀_lt]
            rw [mul_div_assoc] at h1
            linarith [hd_lt_pi, h1]
          have hlo := two_mul_arctan_lower_of_pos ha_pos hd_pos hdiff_ge
          have hhi : 2 * Real.arctan ((x - c k) / a) < Real.pi := by
            linarith [Real.arctan_lt_pi_div_two ((x - c k) / a)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · exact absurd heq hk.1
        · simp only [not_lt.mpr hgt.le, ↓reduceIte]
          have hstep := hc_step k₀ k hgt
          have hdiff_ge : d ≤ -(x - c k) := by
            have h1 : 2 * Real.pi / ω - d ≤ c k - x := by linarith [abs_lt.mp hk₀_lt]
            rw [mul_div_assoc] at h1
            linarith [hd_lt_pi, h1]
          have hhi := two_mul_arctan_upper_of_neg ha_pos hd_pos hdiff_ge
          have hlo : -Real.pi < 2 * Real.arctan ((x - c k) / a) := by
            linarith [Real.neg_pi_div_two_lt_arctan ((x - c k) / a)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_target :
          (∑ k ∈ (Finset.range m).erase k₀, if k < k₀ then Real.pi else -Real.pi) =
            ω * c k₀ := by
        have hlt_eq : Finset.filter (· < k₀) ((Finset.range m).erase k₀) = Finset.range k₀ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          omega
        have hgt_eq : Finset.filter (fun k ↦ ¬ k < k₀) ((Finset.range m).erase k₀) =
            Finset.Ico (k₀ + 1) m := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [Finset.sum_ite, hlt_eq, hgt_eq]
        simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
        rw [hc_mul k₀, Nat.cast_sub (by omega)]
        push_cast
        ring
      have hrest_bd :
          |(∑ k ∈ (Finset.range m).erase k₀, 2 * Real.arctan ((x - c k) / a)) - ω * c k₀| ≤
            2 * (m : ℝ) * a / d := by
        rw [← hsum_target, ← Finset.sum_sub_distrib]
        calc |∑ k ∈ (Finset.range m).erase k₀,
              (2 * Real.arctan ((x - c k) / a) - if k < k₀ then Real.pi else -Real.pi)|
            ≤ ∑ k ∈ (Finset.range m).erase k₀,
                |2 * Real.arctan ((x - c k) / a) - if k < k₀ then Real.pi else -Real.pi| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ (Finset.range m).erase k₀, 2 * a / d := Finset.sum_le_sum hterm_far
          _ = ((Finset.range m).erase k₀).card * (2 * a / d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (2 * a / d) := by
              gcongr
              exact_mod_cast ((Finset.card_erase_lt_of_mem
                (Finset.mem_range.mpr hk₀_mem)).trans_eq (Finset.card_range m)).le
          _ = 2 * (m : ℝ) * a / d := by ring
      set s : ℝ := x - c k₀
      have hs_abs : |s| < d := hk₀_lt
      have hcore_bd : |2 * Real.arctan (s / a) - ω * s| + 2 * (m : ℝ) * a / d < Real.pi := by
        have hcase_nonneg : ∀ t : ℝ, 0 ≤ t → t < d →
            |2 * Real.arctan (t / a) - ω * t| + 2 * (m : ℝ) * a / d < Real.pi := by
          intro t ht0 htd
          by_cases htm : t ≤ M * a
          · have h1 : 0 ≤ 2 * Real.arctan (t / a) :=
              mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (div_nonneg ht0 ha_pos.le))
            have h2 : 2 * Real.arctan (t / a) ≤ 2 * Real.arctan M := by
              gcongr; exact (div_le_iff₀ ha_pos).mpr htm
            have h3 : 0 ≤ ω * t := mul_nonneg hω0 ht0
            have h4 : ω * t ≤ Real.pi / 4 := by
              calc ω * t ≤ ω * (M * a) := mul_le_mul_of_nonneg_left htm hω0
                _ = ω * M * a := by ring
                _ ≤ Real.pi / 4 := ha2
            have hinv_m : 2 * Real.arctan M = Real.pi - 2 * Real.arctan (1 / M) := by
              have hinv := Real.arctan_inv_of_pos hM_pos
              rw [one_div] at *
              linarith
            have habs_le : |2 * Real.arctan (t / a) - ω * t| ≤
                max (2 * Real.arctan M) (Real.pi / 4) := by
              rw [abs_le]
              constructor <;> linarith [le_max_left (2 * Real.arctan M) (Real.pi / 4),
                le_max_right (2 * Real.arctan M) (Real.pi / 4)]
            rcases max_cases (2 * Real.arctan M) (Real.pi / 4) with ⟨hmax, _⟩ | ⟨hmax, _⟩
            · rw [hmax, hinv_m] at habs_le
              linarith
            · rw [hmax] at habs_le
              linarith [Real.pi_pos]
          · push Not at htm
            have h1 : 2 * Real.arctan (t / a) < Real.pi := by
              linarith [Real.arctan_lt_pi_div_two (t / a)]
            have hwt_lo : M * ω * a < ω * t := by
              calc M * ω * a = ω * (M * a) := by ring
                _ < ω * t := mul_lt_mul_of_pos_left htm hω_pos
            have hwt_hi : ω * t < Real.pi / 4 := by
              calc ω * t < ω * d := mul_lt_mul_of_pos_left htd hω_pos
                _ = η := by dsimp [d]; field_simp [hω_pos.ne']
                _ ≤ Real.pi / 4 := hη_le_pi4
            have hdiff_pos : 0 < 2 * Real.arctan (t / a) - ω * t := by
              have h0 : (0 : ℝ) ≤ 4 * (m : ℝ) / (ω * d) := by positivity
              have hta : 1 < t / a := by
                rw [one_lt_div ha_pos]
                calc a ≤ M * a := le_mul_of_one_le_left ha_pos.le (by dsimp [M]; linarith)
                  _ < t := htm
              have harctan1 : Real.pi / 4 = Real.arctan 1 := Real.arctan_one.symm
              have hmono := Real.arctan_lt_arctan_iff.mpr hta
              linarith
            rw [abs_of_pos hdiff_pos]
            have hM_bound : 4 * (m : ℝ) * a / d < M * ω * a := by
              calc 4 * (m : ℝ) * a / d = (4 * (m : ℝ) / d) * a := by ring
                _ < (M * ω) * a := mul_lt_mul_of_pos_right hM_mul ha_pos
                _ = M * ω * a := by ring
            have h24 : 2 * (m : ℝ) * a / d < 4 * (m : ℝ) * a / d := by
              have hrem : 0 < (m : ℝ) * a / d := by positivity
              have h2 : 2 * (m : ℝ) * a / d = 2 * ((m : ℝ) * a / d) := by ring
              have h4 : 4 * (m : ℝ) * a / d = 4 * ((m : ℝ) * a / d) := by ring
              linarith
            linarith
        rcases le_total 0 s with hs0 | hs0
        · exact hcase_nonneg s hs0 (by linarith [abs_lt.mp hs_abs])
        · have hneg := hcase_nonneg (-s) (by linarith) (by linarith [abs_lt.mp hs_abs])
          have heq :
              |2 * Real.arctan ((-s) / a) - ω * (-s)| = |2 * Real.arctan (s / a) - ω * s| := by
            rw [neg_div, Real.arctan_neg,
              show 2 * -Real.arctan (s / a) - ω * -s = -(2 * Real.arctan (s / a) - ω * s) by ring,
              abs_neg]
          rwa [heq] at hneg
      have hdecomp : g x - ω * x = (2 * Real.arctan (s / a) - ω * s) +
          ((∑ k ∈ (Finset.range m).erase k₀, 2 * Real.arctan ((x - c k) / a)) - ω * c k₀) := by
        rw [hsplit]; dsimp [s]; ring
      rw [hdecomp]
      exact (abs_add_le _ _).trans_lt (by linarith)
    · push Not at hnear
      let S : Finset ℕ := (Finset.range m).filter (fun k ↦ c k ≤ x)
      set j : ℕ := S.card
      have hj_le : j ≤ m := (Finset.card_filter_le _ _).trans (by simp)
      have hS_eq : S = Finset.range j := by
        have hdown : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ∈ S → k₁ ∈ S := fun k₁ k₂ h12 hk₂ ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hk₂ ⊢
          refine ⟨h12.trans hk₂.1, ?_⟩
          have hstep := hc_step k₁ k₂ h12
          linarith [show (0 : ℝ) < 2 * Real.pi / ω by positivity]
        have hmem_range : ∀ k : ℕ, k ∈ S → k < j := by
          intro k hk
          have hsub : Finset.range (k + 1) ⊆ S := fun t ht ↦ by
            rw [Finset.mem_range] at ht
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
            · exact hk
            · exact hdown t k hlt hk
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_range] at hcard
          omega
        exact Finset.eq_of_subset_of_card_le
          (fun k hk ↦ Finset.mem_range.mpr (hmem_range k hk))
          (by rw [Finset.card_range])
      have hterm_all : ∀ k ∈ Finset.range m,
          |2 * Real.arctan ((x - c k) / a) - (if k < j then Real.pi else -Real.pi)| ≤
            2 * a / d := by
        intro k hk
        have hfar := hnear k hk
        by_cases hkj : k < j
        · simp only [hkj, ↓reduceIte]
          have hkS : k ∈ S := hS_eq ▸ Finset.mem_range.mpr hkj
          have hck_le : c k ≤ x := (Finset.mem_filter.mp hkS).2
          have hdiff_ge : d ≤ x - c k := by rwa [abs_of_nonneg (sub_nonneg.mpr hck_le)] at hfar
          have hlo := two_mul_arctan_lower_of_pos ha_pos hd_pos hdiff_ge
          have hhi : 2 * Real.arctan ((x - c k) / a) < Real.pi := by
            linarith [Real.arctan_lt_pi_div_two ((x - c k) / a)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [hkj, ↓reduceIte]
          have hkS : k ∉ S := by rw [hS_eq, Finset.mem_range]; exact hkj
          have hx_lt : x < c k := by
            by_contra! hle
            exact hkS (Finset.mem_filter.mpr ⟨hk, hle⟩)
          have hdiff_ge : d ≤ -(x - c k) := by
            rw [abs_of_neg (sub_neg.mpr hx_lt)] at hfar
            linarith
          have hhi := two_mul_arctan_upper_of_neg ha_pos hd_pos hdiff_ge
          have hlo : -Real.pi < 2 * Real.arctan ((x - c k) / a) := by
            linarith [Real.neg_pi_div_two_lt_arctan ((x - c k) / a)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_target : (∑ k ∈ Finset.range m, if k < j then Real.pi else -Real.pi) =
          (2 * (j : ℝ) - (m : ℝ)) * Real.pi := by
        have hlt_eq : Finset.filter (· < j) (Finset.range m) = Finset.range j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have hge_eq : Finset.filter (fun k ↦ ¬ k < j) (Finset.range m) = Finset.Ico j m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [Finset.sum_ite, hlt_eq, hge_eq]
        simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
        rw [Nat.cast_sub hj_le]
        ring
      have hg_bd : |g x - (2 * (j : ℝ) - (m : ℝ)) * Real.pi| ≤ 2 * (m : ℝ) * a / d := by
        rw [← hsum_target]
        dsimp [g]
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.range m,
              (2 * Real.arctan ((x - c k) / a) - if k < j then Real.pi else -Real.pi)|
            ≤ ∑ k ∈ Finset.range m,
                |2 * Real.arctan ((x - c k) / a) - if k < j then Real.pi else -Real.pi| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range m, 2 * a / d := Finset.sum_le_sum hterm_all
          _ = (m : ℝ) * (2 * a / d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = 2 * (m : ℝ) * a / d := by ring
      have hmid_bd : |(2 * (j : ℝ) - (m : ℝ)) * Real.pi - ω * x| ≤ Real.pi - η := by
        have hω_eta : ω * d = η := by dsimp [d]; field_simp [hω_pos.ne']
        have hhi : (2 * (j : ℝ) - (m : ℝ)) * Real.pi - ω * x ≤ Real.pi - η := by
          by_cases hj0 : j = 0
          · rw [hj0]
            have hx_ge : -1 ≤ x := hx.1
            have h1 : -(m : ℝ) * Real.pi - ω * x ≤ ω - (m : ℝ) * Real.pi := by
              have hwx : -ω ≤ ω * x := by
                calc -ω = ω * (-1) := by ring
                  _ ≤ ω * x := mul_le_mul_of_nonneg_left hx_ge hω0
              linarith
            simp only [Nat.cast_zero, mul_zero, zero_sub]
            linarith
          · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
            have hmem : j - 1 ∈ S := hS_eq ▸ Finset.mem_range.mpr (by omega)
            have hle : c (j - 1) ≤ x := (Finset.mem_filter.mp hmem).2
            have hfar : d ≤ x - c (j - 1) := by
              have hf := hnear (j - 1) (Finset.mem_range.mpr (by omega))
              rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hf
            have hmul_le : ω * c (j - 1) + η ≤ ω * x := by
              have hmul := mul_le_mul_of_nonneg_left hfar hω_pos.le
              rw [mul_sub, hω_eta] at hmul
              linarith
            rw [hc_mul (j - 1), Nat.cast_sub hj_pos] at hmul_le
            push_cast at hmul_le
            linarith
        have hlo : -(Real.pi - η) ≤ (2 * (j : ℝ) - (m : ℝ)) * Real.pi - ω * x := by
          by_cases hjm : j = m
          · rw [hjm]
            have hx_le : x ≤ 1 := hx.2
            have h1 : ω * x ≤ ω := by
              calc ω * x ≤ ω * 1 := mul_le_mul_of_nonneg_left hx_le hω0
                _ = ω := mul_one ω
            linarith
          · have hjm_lt : j < m := lt_of_le_of_ne hj_le hjm
            have hnmem : j ∉ S := by rw [hS_eq, Finset.mem_range]; exact lt_irrefl j
            have hx_lt : x < c j := by
              by_contra! hle
              exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm_lt, hle⟩)
            have hfar : d ≤ c j - x := by
              have hf := hnear j (Finset.mem_range.mpr hjm_lt)
              rw [abs_of_neg (sub_neg.mpr hx_lt)] at hf
              linarith
            have hmul_le : ω * x ≤ ω * c j - η := by
              have hmul := mul_le_mul_of_nonneg_left hfar hω_pos.le
              rw [mul_sub, hω_eta] at hmul
              linarith
            rw [hc_mul j] at hmul_le
            linarith
        exact abs_le.mpr ⟨hlo, hhi⟩
      have htot : g x - ω * x = (g x - (2 * (j : ℝ) - (m : ℝ)) * Real.pi) +
          ((2 * (j : ℝ) - (m : ℝ)) * Real.pi - ω * x) := by ring
      rw [htot]
      exact (abs_add_le _ _).trans_lt (by linarith)

end RatFunc
