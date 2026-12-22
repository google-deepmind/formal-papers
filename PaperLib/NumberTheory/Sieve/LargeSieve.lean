module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity

/-!
# Multidimensional Large Sieve for Prime Moduli on Integer Boxes

This module proves the multidimensional arithmetic large sieve inequality on shifted integer boxes
`(a, a + L]^n` for prime moduli `p ≤ Q` under standard Lean axioms.

The proof is completely self-contained:
1. We construct the continuous `1`-periodic triangle (Fejér-type) majorant kernel on `ℝ / ℤ`,
   compute its nonnegative summable Fourier coefficients via integration by parts, and obtain its
   pointwise Fourier inversion identity.
2. Convolving the Fejér coefficients over `[-R, R]` produces a nonnegative weight on `ℤ` with
   compactly supported Fourier transform and tail error bounded via telescoping `∑_{k ≥ A+1} k⁻²`.
3. Taking product weights on `ℤ^n`, applying Bernoulli's inequality, finite matrix duality, and
   translation invariance yields the multidimensional analytic large sieve on boxes `(a, a + L]^n`
   whenever `L ≥ 16 * n ^ 2 * Q ^ 2`.
4. Specializing to the `Q⁻²`-separated prime frequency set `⋃_{p ∈ P} ({0,..., p - 1}^n \ {0})/p`
   and applying finite Plancherel plus Cauchy–Schwarz on `(ZMod p)^n` gives the arithmetic prime
   large sieve bound `PaperLib.prime_large_sieve_box`.

## Main declarations

* `PaperLib.prime_large_sieve_box`: multidimensional prime large sieve bound on shifted integer
  boxes `(a, a + L]^n`.

*
:
  * `PaperLib.prime_large_sieve_box`.

## References

* P. X. Gallagher (1967), *The large sieve*, Mathematika 14(1), 14–20,
  DOI `10.1112/s0025579300007968`.
* H. L. Montgomery (1978), *The analytic principle of the large sieve*, Bull. Amer. Math. Soc.
  84(4), 547–567, DOI `10.1090/s0002-9904-1978-14497-8`.
* E. Kowalski (2008), *The Large Sieve and its Applications*, Cambridge Tracts in Math. 175,
  Cambridge Univ. Press, Theorem 2.1 and Proposition 2.3, DOI `10.1017/cbo9780511542947`.
-/

public section

open scoped BigOperators
open Complex Finset

namespace PaperLib

private noncomputable def triangleFun (δ t : ℝ) : ℝ := max 0 (1 - |t| / δ)

private noncomputable def triangleCircle (δ : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc (1 : ℝ) (-1 / 2) (fun t ↦ (triangleFun δ t : ℂ))

private lemma triangleFun_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    triangleFun δ t = 0 := by
  unfold triangleFun
  rw [max_eq_left_iff]
  have : 1 ≤ |t| / δ := (one_le_div hδ).mpr ht
  linarith

private lemma triangleFun_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ) :
    triangleFun δ t = 1 - |t| / δ := by
  unfold triangleFun
  rw [max_eq_right_iff]
  have : |t| / δ ≤ 1 := (div_le_one hδ).mpr ht
  linarith

private lemma continuous_triangleCircle {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Continuous (triangleCircle δ) := by
  unfold triangleCircle
  refine AddCircle.liftIoc_continuous (p := (1 : ℝ)) (a := -1 / 2) ?_ ?_
  · have habs1 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have h1 : triangleFun δ (-1 / 2) = 0 := triangleFun_eq_zero_of_le hδ0 (by linarith)
    have h2 : triangleFun δ (-1 / 2 + 1) = 0 := by
      have : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
      rw [this]
      exact triangleFun_eq_zero_of_le hδ0 (by rw [abs_of_pos (by norm_num)]; linarith)
    simp [h1, h2]
  · unfold triangleFun
    fun_prop

private noncomputable def triangleCircleCont {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨triangleCircle δ, continuous_triangleCircle hδ0 hδ1⟩

private noncomputable def fejerCoeff (δ : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then δ
  else (1 - Real.cos (2 * Real.pi * δ * (m : ℝ))) / (2 * Real.pi ^ 2 * δ * (m : ℝ) ^ 2)

private lemma fejerCoeff_nonneg {δ : ℝ} (hδ : 0 < δ) (m : ℤ) : 0 ≤ fejerCoeff δ m := by
  unfold fejerCoeff
  split_ifs with hm
  · exact hδ.le
  · have hnum : 0 ≤ 1 - Real.cos (2 * Real.pi * δ * (m : ℝ)) := by
      linarith [Real.cos_le_one (2 * Real.pi * δ * (m : ℝ))]
    have hden : 0 ≤ 2 * Real.pi ^ 2 * δ * (m : ℝ) ^ 2 := by positivity
    exact div_nonneg hnum hden

private lemma fejerCoeff_le {δ : ℝ} (hδ : 0 < δ) {m : ℤ} (hm : m ≠ 0) :
    fejerCoeff δ m ≤ 1 / (δ * (m : ℝ) ^ 2) := by
  unfold fejerCoeff
  simp only [hm, ↓reduceIte]
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hnum : 1 - Real.cos (2 * Real.pi * δ * (m : ℝ)) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * δ * (m : ℝ))]
  have hden1 : 0 < 2 * Real.pi ^ 2 * δ * (m : ℝ) ^ 2 := by positivity
  have hden2 : 0 < δ * (m : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

private lemma summable_fejerCoeff {δ : ℝ} (hδ : 0 < δ) : Summable (fejerCoeff δ) := by
  have hnat : Summable (fun k : ℕ ↦ (1 : ℝ) / (δ * ((k : ℝ) ^ 2))) := by
    have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.mul_left δ⁻¹
  have hpos : Summable (fun k : ℕ ↦ fejerCoeff δ (k : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ fejerCoeff_nonneg hδ _) (fun k ↦ ?_)
      (hnat.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ ↦ if k = 0 then δ else 0)
        (by intro b hb; simp at hb; simp [hb])))
    by_cases hk : k = 0
    · subst hk; simp [fejerCoeff]
    · simp only [hk, ↓reduceIte, add_zero]
      exact_mod_cast fejerCoeff_le hδ (by exact_mod_cast hk)
  have hneg : Summable (fun k : ℕ ↦ fejerCoeff δ (-(k : ℤ))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ fejerCoeff_nonneg hδ _) (fun k ↦ ?_)
      (hnat.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ ↦ if k = 0 then δ else 0)
        (by intro b hb; simp at hb; simp [hb])))
    by_cases hk : k = 0
    · subst hk; simp [fejerCoeff]
    · simp only [hk, ↓reduceIte, add_zero]
      have hne : (-(k : ℤ)) ≠ 0 := by omega
      have := fejerCoeff_le hδ hne
      simpa using this
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma fourierCoeff_triangleCircle {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (m : ℤ) :
    AddCircle.fourierCoeff (triangleCircleCont hδ0 hδ1) m = (fejerCoeff δ m : ℂ) := by
  change AddCircle.fourierCoeff (triangleCircle δ) m = _
  rw [triangleCircle, AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1]
  have hsub : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
  rw [hsub, one_div_one, one_smul]
  have hcont : Continuous (fun x : ℝ ↦
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) • (triangleFun δ x : ℂ)) := by
    have h1' : Continuous (fun x : ℝ ↦ (triangleFun δ x : ℂ)) := by
      unfold triangleFun; fun_prop
    exact ((AddCircle.fourier (T := (1 : ℝ)) (-m)).continuous.comp
      (QuotientAddGroup.continuous_mk)).smul h1'
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) • (triangleFun δ x : ℂ))
      MeasureTheory.volume a b := fun a b ↦ hcont.intervalIntegrable a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-1 / 2) (-δ)) (hint (-δ) (1 / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint (-δ) 0) (hint 0 (1 / 2))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ (1 / 2))
  rw [← hsplit1, ← hsplit2, ← hsplit3]
  have hzero1 : ∫ x in (-1 / 2 : ℝ)..(-δ),
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) •
        (triangleFun δ x : ℂ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun x hx ↦ ?_),
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : δ ≤ |x| := by
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    simp [triangleFun_eq_zero_of_le hδ0 this]
  have hzero2 : ∫ x in δ..(1 / 2 : ℝ),
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) •
        (triangleFun δ x : ℂ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun x hx ↦ ?_),
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : δ ≤ |x| := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    simp [triangleFun_eq_zero_of_le hδ0 this]
  rw [hzero1, hzero2, zero_add, add_zero]
  have hneg_int : ∫ x in (-δ)..(0 : ℝ),
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) • (triangleFun δ x : ℂ) =
      ∫ x in (0 : ℝ)..δ,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * ((1 - x / δ : ℝ) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
      (f := fun x : ℝ ↦
        (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) • (triangleFun δ x : ℂ))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hδ0.le] at hx
    have htri : triangleFun δ (-x) = 1 - x / δ := by
      rw [triangleFun_of_le hδ0 (by rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2),
        abs_neg, abs_of_nonneg hx.1]
    dsimp only
    rw [htri, smul_eq_mul, AddCircle.fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((-x : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [harg]
  have hpos_int : ∫ x in (0 : ℝ)..δ,
      (AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ))) • (triangleFun δ x : ℂ) =
      ∫ x in (0 : ℝ)..δ,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) * ((1 - x / δ : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hδ0.le] at hx
    have htri : triangleFun δ x = 1 - x / δ := by
      rw [triangleFun_of_le hδ0 (by rw [abs_of_nonneg hx.1]; exact hx.2), abs_of_nonneg hx.1]
    dsimp only
    rw [htri, smul_eq_mul, AddCircle.fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
      push_cast; ring
    rw [harg]
  rw [hneg_int, hpos_int, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 δ)
    (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
  have hcos : ∀ x : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * ((1 - x / δ : ℝ) : ℂ) +
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) * ((1 - x / δ : ℝ) : ℂ) =
      ((2 * Real.cos (2 * Real.pi * (m : ℝ) * x) * (1 - x / δ) : ℝ) : ℂ) := by
    intro x
    rw [← add_mul]
    have hce : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) +
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        ((2 * Real.cos (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      push_cast
      have harg1 : (2 * (Real.pi : ℂ) * (m : ℂ) * (x : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) := by ring
      have harg2 : -(2 * (Real.pi : ℂ) * (m : ℂ) * (x : ℂ)) * Complex.I =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by ring
      rw [harg1, harg2]
      ring
    rw [hce]
    push_cast
    ring
  simp_rw [hcos]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, fejerCoeff, ↓reduceIte]
    let F : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2 / δ
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt F (2 * (1 - x / δ)) x := by
      intro x _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / δ) (2 * x / δ) x := by
        simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const δ)
      convert hd1.sub hd2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
    simp only [F]
    field_simp [hδ0.ne']
    ring
  · unfold fejerCoeff
    simp only [hm, ↓reduceIte]
    set a : ℝ := 2 * Real.pi * (m : ℝ)
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℝ := fun x ↦
      (2 / a) * (1 - x / δ) * Real.sin (a * x) - (2 / (a ^ 2 * δ)) * Real.cos (a * x)
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt F (2 * Real.cos (a * x) * (1 - x / δ)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 / a) * (1 - x / δ)) (-(2 / (a * δ))) x := by
        have hd : HasDerivAt (fun x : ℝ ↦ 1 - x / δ) (0 - 1 / δ) x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const δ)
        have hd' := hd.const_mul (2 / a)
        have heq : 2 / a * (0 - 1 / δ) = -(2 / (a * δ)) := by field_simp [ha, hδ0.ne']; ring
        rwa [heq] at hd'
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (a * x)) (a * Real.cos (a * x)) x := by
        have hd : HasDerivAt (fun x : ℝ ↦ a * x) (a * 1) x := (hasDerivAt_id x).const_mul a
        have hd' := (Real.hasDerivAt_sin (a * x)).comp x hd
        have heq : Real.cos (a * x) * (a * 1) = a * Real.cos (a * x) := by ring
        rwa [heq] at hd'
      have h3 : HasDerivAt (fun x : ℝ ↦ (2 / (a ^ 2 * δ)) * Real.cos (a * x))
          (-(2 / (a * δ)) * Real.sin (a * x)) x := by
        have hd : HasDerivAt (fun x : ℝ ↦ a * x) (a * 1) x := (hasDerivAt_id x).const_mul a
        have hd' := ((Real.hasDerivAt_cos (a * x)).comp x hd).const_mul (2 / (a ^ 2 * δ))
        have heq : 2 / (a ^ 2 * δ) * (-Real.sin (a * x) * (a * 1)) =
            -(2 / (a * δ)) * Real.sin (a * x) := by field_simp [ha, hδ0.ne']
        rwa [heq] at hd'
      have hsub' := (h1.mul h2).sub h3
      have heq : -(2 / (a * δ)) * Real.sin (a * x) +
          2 / a * (1 - x / δ) * (a * Real.cos (a * x)) -
          -(2 / (a * δ)) * Real.sin (a * x) = 2 * Real.cos (a * x) * (1 - x / δ) := by
        field_simp [ha, hδ0.ne']; ring
      rwa [heq] at hsub'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
    simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, div_self hδ0.ne', sub_self, mul_one,
      zero_mul, zero_sub]
    have harg : a * δ = 2 * Real.pi * δ * (m : ℝ) := by simp only [a]; ring
    rw [harg]
    simp only [a]
    field_simp [Real.pi_ne_zero, hδ0.ne', Int.cast_ne_zero.mpr hm]
    ring

private noncomputable def eUnit (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma eUnit_add (s t : ℝ) : eUnit (s + t) = eUnit s * eUnit t := by
  unfold eUnit
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma eUnit_zero : eUnit 0 = 1 := by
  unfold eUnit
  simp

private lemma eUnit_neg (t : ℝ) : eUnit (-t) = star (eUnit t) := by
  unfold eUnit
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_eUnit (t : ℝ) : ‖eUnit t‖ = 1 := by
  unfold eUnit
  have : (2 * ↑Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma eUnit_int (k : ℤ) : eUnit (k : ℝ) = 1 := by
  unfold eUnit
  have : (2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma hasSum_fejerCoeff_eUnit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (t : ℝ) :
    HasSum (fun m : ℤ ↦ (fejerCoeff δ m : ℂ) * eUnit ((m : ℝ) * t))
      (triangleCircle δ (t : AddCircle (1 : ℝ))) := by
  have hsum_fc : Summable (AddCircle.fourierCoeff (triangleCircleCont hδ0 hδ1)) := by
    have h1 : Summable (fun m : ℤ ↦ (fejerCoeff δ m : ℂ)) :=
      (Complex.ofRealCLM.summable (summable_fejerCoeff hδ0))
    refine h1.congr fun m ↦ (fourierCoeff_triangleCircle hδ0 hδ1 m).symm
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_fc (t : AddCircle (1 : ℝ))
  refine hpt.congr_fun fun m ↦ ?_
  rw [fourierCoeff_triangleCircle hδ0 hδ1 m, smul_eq_mul, AddCircle.fourier_coe_apply]
  unfold eUnit
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg]

private lemma triangleCircle_zero (δ : ℝ) :
    triangleCircle δ ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
  unfold triangleCircle
  have hmem : (0 : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by constructor <;> norm_num
  rw [AddCircle.liftIoc_coe_apply hmem]
  simp [triangleFun]

private lemma triangleCircle_eq_zero_of_dist {δ t : ℝ} (hδ0 : 0 < δ)
    (ht : ∀ k : ℤ, δ ≤ |t - (k : ℝ)|) :
    triangleCircle δ (t : AddCircle (1 : ℝ)) = 0 := by
  unfold triangleCircle
  let u : ℝ := AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t : AddCircle (1 : ℝ))
  have hu_mem : u ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t : AddCircle (1 : ℝ))).property
  have hu_coe : (u : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2)
  have hsub : (t - u : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact hu_coe.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
  have hu_eq : u = t - (k : ℝ) := by
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  have hδu : δ ≤ |u| := hu_eq ▸ ht k
  rw [← hu_coe, AddCircle.liftIoc_coe_apply hu_mem]
  simp [triangleFun_eq_zero_of_le hδ0 hδu]

private lemma hasSum_fejerCoeff_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    HasSum (fejerCoeff δ) 1 := by
  have hC := hasSum_fejerCoeff_eUnit hδ0 hδ1 0
  rw [triangleCircle_zero δ] at hC
  have hre := Complex.reCLM.hasSum hC
  simpa [mul_zero, eUnit_zero] using hre

private noncomputable def sieveWeight (δ : ℝ) (R : ℕ) (m : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), fejerCoeff δ (m - k)

private lemma sieveWeight_nonneg {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (m : ℤ) :
    0 ≤ sieveWeight δ R m :=
  Finset.sum_nonneg fun _ _ ↦ fejerCoeff_nonneg hδ _

private lemma hasSum_sieveWeight_eUnit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (R : ℕ) (t : ℝ) :
    HasSum (fun m : ℤ ↦ (sieveWeight δ R m : ℂ) * eUnit ((m : ℝ) * t))
      ((∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), eUnit ((k : ℝ) * t)) *
        triangleCircle δ (t : AddCircle (1 : ℝ))) := by
  have hterm : ∀ k : ℤ,
      HasSum (fun m : ℤ ↦ (fejerCoeff δ (m - k) : ℂ) * eUnit ((m : ℝ) * t))
        (eUnit ((k : ℝ) * t) * triangleCircle δ (t : AddCircle (1 : ℝ))) := by
    intro k
    have hshift : HasSum (fun m : ℤ ↦ (fejerCoeff δ (m - k) : ℂ) * eUnit (((m - k : ℤ) : ℝ) * t))
        (triangleCircle δ (t : AddCircle (1 : ℝ))) :=
      (Equiv.subRight k).hasSum_iff.mpr (hasSum_fejerCoeff_eUnit hδ0 hδ1 t)
    have hmul := hshift.mul_left (eUnit ((k : ℝ) * t))
    refine hmul.congr_fun fun m ↦ ?_
    have heq : eUnit ((k : ℝ) * t) * eUnit (((m - k : ℤ) : ℝ) * t) = eUnit ((m : ℝ) * t) := by
      rw [← eUnit_add]
      congr 1
      push_cast
      ring
    calc (fejerCoeff δ (m - k) : ℂ) * eUnit ((m : ℝ) * t)
        = (fejerCoeff δ (m - k) : ℂ) * (eUnit ((k : ℝ) * t) * eUnit (((m - k : ℤ) : ℝ) * t)) := by
          rw [heq]
      _ = eUnit ((k : ℝ) * t) * ((fejerCoeff δ (m - k) : ℂ) * eUnit (((m - k : ℤ) : ℝ) * t)) := by
          ring
  have hsum := hasSum_sum (s := Finset.Icc (-(R : ℤ)) (R : ℤ))
    (f := fun k m ↦ (fejerCoeff δ (m - k) : ℂ) * eUnit ((m : ℝ) * t))
    (fun k _ ↦ hterm k)
  rw [← Finset.sum_mul] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  unfold sieveWeight
  push_cast
  rw [Finset.sum_mul]

private lemma tendsto_sum_Icc_of_hasSum {f : ℤ → ℂ} {L : ℂ} (hf : HasSum f L) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m)
      Filter.atTop (nhds L) := by
  refine hf.comp ?_
  change Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let N0 : ℕ := s.sup (fun m : ℤ ↦ m.natAbs)
  refine ⟨N0, fun N hN m hm ↦ ?_⟩
  rw [Finset.mem_Icc]
  have habs : m.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hm).trans hN
  constructor <;> omega

private lemma telescoping_inv_sq_le (A : ℕ) (hA : 1 ≤ A) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  have hle : ∀ k ∈ Finset.range N,
      (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 ≤
        1 / ((A + k : ℕ) : ℝ) - 1 / ((A + 1 + k : ℕ) : ℝ) := by
    intro k _
    have h1 : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((A + 1 + k : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne']
    have hdiff : ((A + 1 + k : ℕ) : ℝ) - ((A + k : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [one_mul, mul_one, hdiff, div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
    have hlt : ((A + k : ℕ) : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : A + k ≤ A + 1 + k)
    nlinarith
  calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range N, (1 / ((A + k : ℕ) : ℝ) - 1 / ((A + 1 + k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hle
    _ = 1 / ((A + 0 : ℕ) : ℝ) - 1 / ((A + N : ℕ) : ℝ) := by
        clear hle
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have : A + 1 + n = A + (n + 1) := by omega
          rw [this]
          ring
    _ ≤ 1 / (A : ℝ) := by
        simp only [add_zero]
        have : (0 : ℝ) ≤ 1 / ((A + N : ℕ) : ℝ) := by positivity
        linarith

private lemma one_sub_le_sieveWeight {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (M A : ℕ) (hA : 1 ≤ A) {m : ℤ} (hm : -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ)) :
    1 - 2 / (δ * (A : ℝ)) ≤ sieveWeight δ (M + A) m := by
  have hsub : Finset.Icc (-(A : ℤ)) (A : ℤ) ⊆
      (Finset.Icc (-((M + A : ℕ) : ℤ)) ((M + A : ℕ) : ℤ)).image (fun k ↦ m - k) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_image]
    refine ⟨m - r, ?_, by ring⟩
    rw [Finset.mem_Icc]
    omega
  have hsum_ge : ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r ≤
      sieveWeight δ (M + A) m := by
    unfold sieveWeight
    calc ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r
        ≤ ∑ r ∈ (Finset.Icc (-((M + A : ℕ) : ℤ)) ((M + A : ℕ) : ℤ)).image (fun k ↦ m - k),
            fejerCoeff δ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ fejerCoeff_nonneg hδ0 _
      _ = ∑ k ∈ Finset.Icc (-((M + A : ℕ) : ℤ)) ((M + A : ℕ) : ℤ), fejerCoeff δ (m - k) := by
          rw [Finset.sum_image]
          intro k₁ _ k₂ _ h
          linarith
  suffices htail : 1 - 2 / (δ * (A : ℝ)) ≤ ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r from
    htail.trans hsum_ge
  have hsum1 := hasSum_fejerCoeff_one hδ0 hδ1
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.Icc (-((A + N : ℕ) : ℤ)) ((A + N : ℕ) : ℤ),
      fejerCoeff δ r) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fejerCoeff δ r)
        Filter.atTop (nhds 1) := by
      have hC := tendsto_sum_Icc_of_hasSum (Complex.ofRealCLM.hasSum hsum1)
      have hR := (Complex.reCLM.continuous.tendsto _).comp hC
      have hlim : Complex.reCLM (Complex.ofRealCLM (1 : ℝ)) = 1 := Complex.ofReal_re 1
      rw [hlim] at hR
      refine hR.congr fun N ↦ ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, map_sum, Complex.ofRealCLM_apply,
        Complex.ofReal_re]
    exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hbound : ∀ N : ℕ,
      ∑ r ∈ Finset.Icc (-((A + N : ℕ) : ℤ)) ((A + N : ℕ) : ℤ), fejerCoeff δ r -
        ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r ≤ 2 / (δ * (A : ℝ)) := by
    intro N
    have hdiff : ∑ r ∈ Finset.Icc (-((A + N : ℕ) : ℤ)) ((A + N : ℕ) : ℤ), fejerCoeff δ r -
        ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r =
        ∑ k ∈ Finset.range N, fejerCoeff δ ((A + 1 + k : ℕ) : ℤ) +
        ∑ k ∈ Finset.range N, fejerCoeff δ (-((A + 1 + k : ℕ) : ℤ)) := by
      induction N with
      | zero => simp
      | succ n ih =>
        have hstep : Finset.Icc (-((A + (n + 1) : ℕ) : ℤ)) ((A + (n + 1) : ℕ) : ℤ) =
            insert ((A + 1 + n : ℕ) : ℤ)
              (insert (-((A + 1 + n : ℕ) : ℤ))
                (Finset.Icc (-((A + n : ℕ) : ℤ)) ((A + n : ℕ) : ℤ))) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hstep, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    rw [hdiff]
    have h1 : ∑ k ∈ Finset.range N, fejerCoeff δ ((A + 1 + k : ℕ) : ℤ) ≤
        1 / (δ * (A : ℝ)) := by
      calc ∑ k ∈ Finset.range N, fejerCoeff δ ((A + 1 + k : ℕ) : ℤ)
          ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (δ * ((A + 1 + k : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact_mod_cast fejerCoeff_le hδ0 (by omega)
        _ = δ⁻¹ * ∑ k ∈ Finset.range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hδ0.ne']
        _ ≤ δ⁻¹ * (1 / (A : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (telescoping_inv_sq_le A hA N) (inv_nonneg.mpr hδ0.le)
        _ = 1 / (δ * (A : ℝ)) := by field_simp [hδ0.ne']
    have h2 : ∑ k ∈ Finset.range N, fejerCoeff δ (-((A + 1 + k : ℕ) : ℤ)) ≤
        1 / (δ * (A : ℝ)) := by
      calc ∑ k ∈ Finset.range N, fejerCoeff δ (-((A + 1 + k : ℕ) : ℤ))
          ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (δ * ((A + 1 + k : ℕ) : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hle := fejerCoeff_le hδ0 (m := -((A + 1 + k : ℕ) : ℤ)) (by omega)
            rw [Int.cast_neg, neg_sq] at hle
            exact_mod_cast hle
        _ = δ⁻¹ * ∑ k ∈ Finset.range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hδ0.ne']
        _ ≤ δ⁻¹ * (1 / (A : ℝ)) :=
            mul_le_mul_of_nonneg_left (telescoping_inv_sq_le A hA N) (inv_nonneg.mpr hδ0.le)
        _ = 1 / (δ * (A : ℝ)) := by field_simp [hδ0.ne']
    have hadd : (1 : ℝ) / (δ * (A : ℝ)) + 1 / (δ * (A : ℝ)) = 2 / (δ * (A : ℝ)) := by ring
    linarith
  have hlim_le : 1 - ∑ r ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), fejerCoeff δ r ≤ 2 / (δ * (A : ℝ)) :=
    le_of_tendsto (htend.sub_const _) (Filter.Eventually.of_forall hbound)
  linarith

private lemma tendsto_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N ↦ ∏ i ∈ s, f i N) Filter.atTop (nhds (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha] using h1.mul h2

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma dual_large_sieve_expand {n : ℕ} (δ : ℝ) (R N : ℕ)
    (X : Finset (Fin n → ℝ)) (b : (Fin n → ℝ) → ℂ) :
    ((∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (∏ j : Fin n, sieveWeight δ R (m j)) *
          ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) *
        ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)) := by
  push_cast
  have hterm : ∀ m : Fin n → ℤ,
      (∏ j : Fin n, (sieveWeight δ R (m j) : ℂ)) *
        ((‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ : ℂ) ^ 2) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) *
        ∏ j : Fin n, (sieveWeight δ R (m j) : ℂ) * eUnit ((m j : ℝ) * (y j - x j)) := by
    intro m
    have hnsq : ((‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ : ℂ) ^ 2) =
        (∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))) *
          star (∑ y ∈ X, b y * eUnit (-(∑ j : Fin n, (m j : ℝ) * y j))) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hnsq, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', ← eUnit_neg, neg_neg]
    have heprod : eUnit (-(∑ j : Fin n, (m j : ℝ) * x j)) *
        eUnit (∑ j : Fin n, (m j : ℝ) * y j) =
        ∏ j : Fin n, eUnit ((m j : ℝ) * (y j - x j)) := by
      rw [← eUnit_add]
      have hsum_eq : -(∑ j : Fin n, (m j : ℝ) * x j) + ∑ j : Fin n, (m j : ℝ) * y j =
          ∑ j : Fin n, (m j : ℝ) * (y j - x j) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      clear hsum_eq
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp [eUnit_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, eUnit_add, ih]
    rw [Finset.prod_mul_distrib, ← heprod]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.prod_univ_sum (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun j k ↦ (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))).symm

private lemma dual_large_sieve_term_tendsto {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (R : ℕ) (X : Finset (Fin n → ℝ))
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ j : Fin n, ∀ k : ℤ, δ ≤ |(y j - x j) - (k : ℝ)|)
    (b : (Fin n → ℝ) → ℂ) {x y : Fin n → ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    Filter.Tendsto (fun N : ℕ ↦ b x * star (b y) *
        ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))
      Filter.atTop (nhds (if x = y then ((2 * (R : ℝ) + 1) ^ n : ℂ) * (‖b x‖ ^ 2 : ℝ) else 0)) := by
  have hprod : Filter.Tendsto (fun N : ℕ ↦
        ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))
      Filter.atTop
      (nhds (∏ j : Fin n,
        (∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), eUnit ((k : ℝ) * (y j - x j))) *
          triangleCircle δ ((y j - x j : ℝ) : AddCircle (1 : ℝ)))) :=
    tendsto_finset_prod_complex Finset.univ
      (fun j N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))
      (fun j ↦ (∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), eUnit ((k : ℝ) * (y j - x j))) *
        triangleCircle δ ((y j - x j : ℝ) : AddCircle (1 : ℝ)))
      (fun j _ ↦ tendsto_sum_Icc_of_hasSum (hasSum_sieveWeight_eUnit hδ0 hδ1 R (y j - x j)))
  have hmul := hprod.const_mul (b x * star (b y))
  have hval : b x * star (b y) *
        ∏ j : Fin n, (∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), eUnit ((k : ℝ) * (y j - x j))) *
          triangleCircle δ ((y j - x j : ℝ) : AddCircle (1 : ℝ)) =
      if x = y then ((2 * (R : ℝ) + 1) ^ n : ℂ) * (‖b x‖ ^ 2 : ℝ) else 0 := by
    split_ifs with hxy
    · subst hxy
      simp only [sub_self, mul_zero, eUnit_zero, triangleCircle_zero δ, mul_one,
        Finset.sum_const, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcard : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℂ) = (2 * (R : ℝ) + 1 : ℂ) := by
        have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
        rw [this]
        push_cast; ring
      rw [hcard]
      have hbn : b x * star (b x) = ((‖b x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hbn]
      push_cast; ring
    · obtain ⟨j₀, hj₀⟩ := hsep x hx y hy hxy
      have hzero : ∏ j : Fin n,
          (∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), eUnit ((k : ℝ) * (y j - x j))) *
            triangleCircle δ ((y j - x j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [triangleCircle_eq_zero_of_dist hδ0 hj₀, mul_zero]
      rw [hzero, mul_zero]
  rwa [hval] at hmul

private lemma dual_large_sieve_weighted {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (M R : ℕ) (X : Finset (Fin n → ℝ))
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ j : Fin n, ∀ k : ℤ, δ ≤ |(y j - x j) - (k : ℝ)|)
    (b : (Fin n → ℝ) → ℂ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
      (∏ j : Fin n, sieveWeight δ R (m j)) *
        ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 ≤
      ((2 * (R : ℝ) + 1) ^ n) * ∑ x ∈ X, ‖b x‖ ^ 2 := by
  let S_N : ℕ → ℂ := fun N ↦
    ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) *
      ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j))
  have hle_N : ∀ N : ℕ, M ≤ N →
      (∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        (∏ j : Fin n, sieveWeight δ R (m j)) *
          ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2) ≤ (S_N N).re := by
    intro N hMN
    have hsub : Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) ⊆
        Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      intro m hm
      rw [Fintype.mem_piFinset] at hm ⊢
      intro j
      have hj := Finset.mem_Icc.mp (hm j)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmono : ∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
          (∏ j : Fin n, sieveWeight δ R (m j)) *
            ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 ≤
        ∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)),
          (∏ j : Fin n, sieveWeight δ R (m j)) *
            ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ?_
      exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ sieveWeight_nonneg hδ0 R (m j)) (sq_nonneg _)
    have hre : (S_N N).re = ∑ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (∏ j : Fin n, sieveWeight δ R (m j)) *
          ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 := by
      simp only [S_N]
      rw [← dual_large_sieve_expand δ R N X b, Complex.ofReal_re]
    exact hre ▸ hmono
  have htend : Filter.Tendsto S_N Filter.atTop
      (nhds (((2 * (R : ℝ) + 1) ^ n * ∑ x ∈ X, ‖b x‖ ^ 2 : ℝ) : ℂ)) := by
    have hsum := tendsto_finset_sum_complex X
      (fun x N ↦ ∑ y ∈ X, b x * star (b y) *
        ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))
      (fun x ↦ ∑ y ∈ X,
        if x = y then ((2 * (R : ℝ) + 1) ^ n : ℂ) * (‖b x‖ ^ 2 : ℝ) else 0)
      (fun x hx ↦ tendsto_finset_sum_complex X
        (fun y N ↦ b x * star (b y) *
          ∏ j : Fin n, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (sieveWeight δ R k : ℂ) * eUnit ((k : ℝ) * (y j - x j)))
        (fun y ↦ if x = y then ((2 * (R : ℝ) + 1) ^ n : ℂ) * (‖b x‖ ^ 2 : ℝ) else 0)
        (fun y hy ↦ dual_large_sieve_term_tendsto hδ0 hδ1 R X hsep b hx hy))
    have hlim : (∑ x ∈ X, ∑ y ∈ X,
          if x = y then ((2 * (R : ℝ) + 1) ^ n : ℂ) * (‖b x‖ ^ 2 : ℝ) else 0) =
        (((2 * (R : ℝ) + 1) ^ n * ∑ x ∈ X, ‖b x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_ite_eq X x]
      simp only [hx, ↓reduceIte]
    rwa [hlim] at hsum
  have htend_re : Filter.Tendsto (fun N ↦ (S_N N).re) Filter.atTop
      (nhds (((2 * (R : ℝ) + 1) ^ n) * ∑ x ∈ X, ‖b x‖ ^ 2)) := by
    have hcomp := (Complex.reCLM.continuous.tendsto _).comp htend
    have hlim : Complex.reCLM (((2 * (R : ℝ) + 1) ^ n * ∑ x ∈ X, ‖b x‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (R : ℝ) + 1) ^ n) * ∑ x ∈ X, ‖b x‖ ^ 2 := Complex.ofReal_re _
    rw [hlim] at hcomp
    exact hcomp
  exact ge_of_tendsto htend_re (Filter.eventually_atTop.mpr ⟨M, hle_N⟩)

private lemma finite_matrix_duality {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (K : ι → κ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdual : ∀ b : κ → ℂ, ∑ i ∈ I, ‖∑ j ∈ J, b j * star (K i j)‖ ^ 2 ≤ Δ * ∑ j ∈ J, ‖b j‖ ^ 2)
    (a : ι → ℂ) :
    ∑ j ∈ J, ‖∑ i ∈ I, a i * K i j‖ ^ 2 ≤ Δ * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let b : κ → ℂ := fun j ↦ ∑ i ∈ I, a i * K i j
  let S : ℝ := ∑ j ∈ J, ‖b j‖ ^ 2
  by_cases hS : S = 0
  · change S ≤ _
    rw [hS]
    exact mul_nonneg hΔ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
    have hS_eq : (S : ℂ) = ∑ i ∈ I, a i * star (∑ j ∈ J, b j * star (K i j)) := by
      simp only [S]
      push_cast
      have h1 : ∑ j ∈ J, ((‖b j‖ : ℂ) ^ 2) = ∑ j ∈ J, b j * star (b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [h1]
      have h2 : ∑ j ∈ J, b j * star (b j) = ∑ j ∈ J, (∑ i ∈ I, a i * K i j) * star (b j) := rfl
      rw [h2]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul', star_star]
      ring
    have hS_le : S ≤ ∑ i ∈ I, ‖a i‖ * ‖∑ j ∈ J, b j * star (K i j)‖ := by
      calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSpos.le]
        _ = ‖∑ i ∈ I, a i * star (∑ j ∈ J, b j * star (K i j))‖ := by rw [hS_eq]
        _ ≤ ∑ i ∈ I, ‖a i * star (∑ j ∈ J, b j * star (K i j))‖ := norm_sum_le _ _
        _ = ∑ i ∈ I, ‖a i‖ * ‖∑ j ∈ J, b j * star (K i j)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_star]
    have hcs : S ^ 2 ≤ (∑ i ∈ I, ‖a i‖ ^ 2) * (∑ i ∈ I, ‖∑ j ∈ J, b j * star (K i j)‖ ^ 2) := by
      calc S ^ 2 ≤ (∑ i ∈ I, ‖a i‖ * ‖∑ j ∈ J, b j * star (K i j)‖) ^ 2 :=
            pow_le_pow_left₀ hSpos.le hS_le 2
        _ ≤ (∑ i ∈ I, ‖a i‖ ^ 2) * (∑ i ∈ I, ‖∑ j ∈ J, b j * star (K i j)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq I _ _
    have hmul : S ^ 2 ≤ (Δ * ∑ i ∈ I, ‖a i‖ ^ 2) * S := by
      calc S ^ 2 ≤ (∑ i ∈ I, ‖a i‖ ^ 2) * (Δ * S) :=
            hcs.trans (mul_le_mul_of_nonneg_left (hdual b)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = (Δ * ∑ i ∈ I, ‖a i‖ ^ 2) * S := by ring
    nlinarith

private lemma large_sieve_box {n L Q : ℕ} (hn : 1 ≤ n) (hQ : 2 ≤ Q)
    (hL : 16 * n ^ 2 * Q ^ 2 ≤ L) (a : ℤ)
    (X : Finset (Fin n → ℝ))
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ j : Fin n, ∀ k : ℤ, (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(y j - x j) - (k : ℝ)|)
    (S : Finset (Fin n → ℤ))
    (hS : S ⊆ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ)))) :
    ∑ x ∈ X, ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * x j)‖ ^ 2 ≤
      6 * (L : ℝ) ^ n * (S.card : ℝ) := by
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by
    have hQ2 : (4 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      nlinarith
    unfold δ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let M : ℕ := L / 2
  let A : ℕ := 4 * n * Q ^ 2
  let R : ℕ := M + A
  have hA1 : 1 ≤ A := by
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    have h1 : 1 ≤ 4 * n := by omega
    exact Nat.mul_pos h1 hQ2
  have hW_ge : ∀ m ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
      (1 : ℝ) / 2 ≤ ∏ j : Fin n, sieveWeight δ R (m j) := by
    intro m hm
    rw [Fintype.mem_piFinset] at hm
    have hcoord : ∀ j : Fin n, 1 - 1 / (2 * (n : ℝ)) ≤ sieveWeight δ R (m j) := by
      intro j
      have hj := Finset.mem_Icc.mp (hm j)
      have h1 := one_sub_le_sieveWeight hδ0 hδ1 M A hA1 hj
      have heq : 2 / (δ * (A : ℝ)) = 1 / (2 * (n : ℝ)) := by
        unfold δ A
        push_cast
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hQpos.ne', hnR]
        ring
      rwa [heq] at h1
    have hnonneg : (0 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod_le : ∀ (s : Finset (Fin n)),
        ∏ _j ∈ s, (1 - 1 / (2 * (n : ℝ))) ≤ ∏ j ∈ s, sieveWeight δ R (m j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (hcoord j) ih (Finset.prod_nonneg fun _ _ ↦ hnonneg)
          (le_trans hnonneg (hcoord j))
    calc (1 : ℝ) / 2 = 1 + (n : ℝ) * (-(1 / (2 * (n : ℝ)))) := by
          have hnR : (n : ℝ) ≠ 0 := by positivity
          field_simp [hnR]; ring
      _ ≤ (1 + -(1 / (2 * (n : ℝ)))) ^ n := by
          have hneg : (-2 : ℝ) ≤ -(1 / (2 * (n : ℝ))) := by linarith
          exact one_add_mul_le_pow hneg n
      _ = (1 - 1 / (2 * (n : ℝ))) ^ n := by ring
      _ = ∏ _j : Fin n, (1 - 1 / (2 * (n : ℝ))) := by simp
      _ ≤ ∏ j : Fin n, sieveWeight δ R (m j) := hprod_le Finset.univ
  have h2R1 : (2 * (R : ℝ) + 1) ^ n ≤ 3 * (L : ℝ) ^ n := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hQ2 : 4 ≤ Q ^ 2 := by nlinarith
    have hL1 : 1 ≤ L := by nlinarith
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hlin : 2 * (R : ℝ) + 1 ≤ (L : ℝ) * (1 + 1 / (n : ℝ)) := by
      have h2M : 2 * M ≤ L := Nat.mul_div_le L 2
      have h8nQ2 : 8 * n * Q ^ 2 * (2 * n) ≤ L := by
        have : 8 * n * Q ^ 2 * (2 * n) = 16 * n ^ 2 * Q ^ 2 := by ring
        omega
      have h2n_le_L : 2 * n ≤ L := by
        have h1 : 1 ≤ 8 * n * Q ^ 2 := by nlinarith
        nlinarith
      have h2MR : 2 * (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2M
      have hA_le : 2 * (A : ℝ) ≤ (L : ℝ) / (2 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 2 * A * (2 * n) ≤ L := by
          have : 2 * A * (2 * n) = 16 * n ^ 2 * Q ^ 2 := by unfold A; ring
          omega
        exact_mod_cast this
      have h1_le : (1 : ℝ) ≤ (L : ℝ) / (2 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast h2n_le_L
      have hR : (R : ℝ) = (M : ℝ) + (A : ℝ) := by unfold R; push_cast; rfl
      rw [hR]
      have hnR : (n : ℝ) ≠ 0 := by positivity
      have : (L : ℝ) * (1 + 1 / (n : ℝ)) =
          (L : ℝ) + (L : ℝ) / (2 * (n : ℝ)) + (L : ℝ) / (2 * (n : ℝ)) := by
        field_simp [hnR]; ring
      linarith
    have hpow : (2 * (R : ℝ) + 1) ^ n ≤ (L : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin n
    have hexp : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
            refine pow_le_pow_left₀ (by positivity) ?_ n
            linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by
            have hnR : (n : ℝ) ≠ 0 := by positivity
            rw [mul_one_div_cancel hnR]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [pow_nonneg hLpos.le n]
  let BM : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hdual : ∀ b : (Fin n → ℝ) → ℂ,
      ∑ m ∈ BM, ‖∑ x ∈ X, b x * star (eUnit (∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 ≤
        (6 * (L : ℝ) ^ n) * ∑ x ∈ X, ‖b x‖ ^ 2 := by
    intro b
    have h1 := dual_large_sieve_weighted hδ0 hδ1 M R X hsep b
    have h2 : (1 / 2 : ℝ) * ∑ m ∈ BM, ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 ≤
        ∑ m ∈ BM, (∏ j : Fin n, sieveWeight δ R (m j)) *
          ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (hW_ge m hm) (sq_nonneg _)
    have h3 : ∑ m ∈ BM, ‖∑ x ∈ X, b x * star (eUnit (∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 =
        ∑ m ∈ BM, ‖∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinner : ∑ x ∈ X, b x * star (eUnit (∑ j : Fin n, (m j : ℝ) * x j)) =
          ∑ x ∈ X, b x * eUnit (-(∑ j : Fin n, (m j : ℝ) * x j)) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [eUnit_neg]
      rw [hinner]
    rw [h3]
    have hsum_nn : 0 ≤ ∑ x ∈ X, ‖b x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  let c0 : ℤ := a + 1 + (M : ℤ)
  let S' : Finset (Fin n → ℤ) := S.image (fun m j ↦ m j - c0)
  have hS'_sub : S' ⊆ BM := by
    intro m' hm'
    rw [Finset.mem_image] at hm'
    obtain ⟨m, hmS, rfl⟩ := hm'
    have hmB := Fintype.mem_piFinset.mp (hS hmS)
    rw [Fintype.mem_piFinset]
    intro j
    have hj := Finset.mem_Ioc.mp (hmB j)
    rw [Finset.mem_Icc]
    have h2M : L - 1 ≤ 2 * M := by unfold M; omega
    omega
  let aCoeff : (Fin n → ℤ) → ℂ := fun m ↦ if m ∈ S' then 1 else 0
  have hfwd := finite_matrix_duality BM X (fun m x ↦ eUnit (∑ j : Fin n, (m j : ℝ) * x j))
    (by positivity) hdual aCoeff
  have hlhs : ∑ x ∈ X, ‖∑ m ∈ BM, aCoeff m * eUnit (∑ j : Fin n, (m j : ℝ) * x j)‖ ^ 2 =
      ∑ x ∈ X, ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * x j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsum1 : ∑ m ∈ BM, aCoeff m * eUnit (∑ j : Fin n, (m j : ℝ) * x j) =
        ∑ m ∈ S', eUnit (∑ j : Fin n, (m j : ℝ) * x j) := by
      simp only [aCoeff, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS'_sub]
    rw [hsum1, Finset.sum_image
      (by intro m₁ _ m₂ _ h; ext j; have := congr_fun h j; dsimp at this; linarith)]
    have hphase : ∑ m ∈ S, eUnit (∑ j : Fin n, ((m j - c0 : ℤ) : ℝ) * x j) =
        eUnit (-(∑ j : Fin n, (c0 : ℝ) * x j)) * ∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← eUnit_add]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hphase, norm_mul, norm_eUnit, one_mul]
  have hrhs : ∑ m ∈ BM, ‖aCoeff m‖ ^ 2 = (S.card : ℝ) := by
    have : ∑ m ∈ BM, ‖aCoeff m‖ ^ 2 = ∑ m ∈ BM, if m ∈ S' then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold aCoeff; split_ifs <;> simp
    rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS'_sub,
      Finset.card_image_of_injective S
        (by intro m₁ m₂ h; ext j; have := congr_fun h j; dsimp at this; linarith)]
  rwa [hlhs, hrhs] at hfwd

private lemma geom_sum_eUnit_zmod {p : ℕ} (hp : p.Prime) (d : ℤ) :
    ∑ t : Fin p, eUnit ((d : ℝ) * (t : ℝ) / (p : ℝ)) =
      if (d : ZMod p) = 0 then (p : ℂ) else 0 := by
  have hp_pos : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := by positivity
  by_cases hd : (d : ZMod p) = 0
  · simp only [hd, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
    obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ t : Fin p, eUnit ((((p : ℤ) * q : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) = 1 := by
      intro t
      have : (((p : ℤ) * q : ℤ) : ℝ) * (t : ℝ) / (p : ℝ) = ((q * (t : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hpR]
      rw [this, eUnit_int]
    simp_rw [hterm]
    simp
  · simp only [hd, ↓reduceIte]
    let z : ℂ := eUnit ((d : ℝ) / (p : ℝ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      unfold z eUnit at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have h1 : (2 : ℂ) ≠ 0 := by norm_num
        have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
      have hmul : (((d : ℝ) / (p : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hk]; ring
      have heqC : (((d : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        have := mul_right_cancel₀ h2piI hmul
        simpa using this
      have heqR : (d : ℝ) / (p : ℝ) = (k : ℝ) := Complex.ofReal_injective heqC
      have hd_eq : d = (p : ℤ) * k := by
        have : (d : ℝ) = (p : ℝ) * (k : ℝ) := by
          rw [div_eq_iff hpR] at heqR; linarith
        exact_mod_cast this
      exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr ⟨k, hd_eq⟩)
    have hzp : z ^ p = 1 := by
      unfold z eUnit
      rw [← exp_natCast_mul]
      have harg : (p : ℂ) * (2 * ↑Real.pi * Complex.I * (((d : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast
        field_simp [hpC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsum : ∑ t : Fin p, eUnit ((d : ℝ) * (t : ℝ) / (p : ℝ)) = ∑ t ∈ Finset.range p, z ^ t := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ eUnit ((d : ℝ) * (t : ℝ) / (p : ℝ)))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      unfold z eUnit
      rw [← exp_natCast_mul]
      congr 1
      push_cast; ring
    rw [hsum, geom_sum_eq hz_ne, hzp, sub_self, zero_div]

private lemma plancherel_zmod_lower_bound {n p : ℕ} (hp : p.Prime)
    (S : Finset (Fin n → ℤ)) (Ω : Finset (Fin n → ZMod p))
    (havoid : ∀ m ∈ S, (fun j ↦ (m j : ZMod p)) ∉ Ω) :
    ((Ω.card : ℝ) / (p : ℝ) ^ n) * (S.card : ℝ) ^ 2 ≤
      ∑ h ∈ (Finset.univ : Finset (Fin n → Fin p)).erase (fun _ ↦ ⟨0, hp.pos⟩),
        ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let h0 : Fin n → Fin p := fun _ ↦ ⟨0, hp.pos⟩
  let Z : (Fin n → ZMod p) → ℕ := fun r ↦
    (S.filter fun m ↦ (fun j ↦ (m j : ZMod p)) = r).card
  have hplanch :
      ∑ h : Fin n → Fin p,
        ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) ^ n * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 := by
    have hC : ((∑ h : Fin n → Fin p,
        ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (((p : ℝ) ^ n * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hterm : ∀ h : Fin n → Fin p,
          ((‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ : ℂ) ^ 2) =
          ∑ m₁ ∈ S, ∑ m₂ ∈ S,
            ∏ j : Fin n, eUnit (((m₁ j - m₂ j : ℤ) : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ)) := by
        intro h
        have hnsq :
            ((‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ : ℂ) ^ 2) =
            (∑ m₁ ∈ S, eUnit (∑ j : Fin n, (m₁ j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))) *
              star (∑ m₂ ∈ S, eUnit (∑ j : Fin n, (m₂ j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        rw [hnsq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [← eUnit_neg, ← eUnit_add]
        have hsum_eq : (∑ j : Fin n, (m₁ j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ)) +
            -(∑ j : Fin n, (m₂ j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ)) =
            ∑ j : Fin n, ((m₁ j - m₂ j : ℤ) : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        rw [hsum_eq]
        clear hsum_eq
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp [eUnit_zero]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, eUnit_add, ih]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∑ m₁ ∈ S, ∑ h : Fin n → Fin p, ∑ m₂ ∈ S,
            ∏ j : Fin n, eUnit (((m₁ j - m₂ j : ℤ) : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ)) =
          ∑ m₁ ∈ S, ∑ m₂ ∈ S,
            if (fun j ↦ (m₁ j : ZMod p)) = (fun j ↦ (m₂ j : ZMod p)) then (p : ℂ) ^ n else 0 := by
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        have hprod := (Fintype.prod_sum (fun j (t : Fin p) ↦
          eUnit (((m₁ j - m₂ j : ℤ) : ℝ) * ((t : ℕ) : ℝ) / (p : ℝ)))).symm
        rw [hprod]
        simp_rw [geom_sum_eUnit_zmod hp]
        by_cases heq : (fun j ↦ (m₁ j : ZMod p)) = (fun j ↦ (m₂ j : ZMod p))
        · rw [ite_eq_left heq]
          have hj0 : ∀ j : Fin n, ((m₁ j - m₂ j : ℤ) : ZMod p) = 0 := by
            intro j
            have := congr_fun heq j
            push_cast
            exact sub_eq_zero.mpr this
          simp [hj0]
        · rw [ite_eq_right heq]
          have hex : ∃ j : Fin n, ((m₁ j - m₂ j : ℤ) : ZMod p) ≠ 0 := by
            by_contra hall
            push Not at hall
            apply heq
            ext j
            have := hall j
            push_cast at this
            exact sub_eq_zero.mp this
          obtain ⟨j₀, hj₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
      rw [hswap]
      have hcount : ∑ m₁ ∈ S, ∑ m₂ ∈ S,
            (if (fun j ↦ (m₁ j : ZMod p)) = (fun j ↦ (m₂ j : ZMod p)) then (p : ℂ) ^ n else 0) =
          (p : ℂ) ^ n * ∑ r : Fin n → ZMod p, ((Z r : ℂ) ^ 2) := by
        have h1 : ∀ m₁ ∈ S, ∑ m₂ ∈ S,
            (if (fun j ↦ (m₁ j : ZMod p)) = (fun j ↦ (m₂ j : ZMod p)) then (p : ℂ) ^ n else 0) =
            (p : ℂ) ^ n * (Z (fun j ↦ (m₁ j : ZMod p)) : ℂ) := by
          intro m₁ _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          simp only [Z]
          congr 1
          ext m₂
          simp [eq_comm]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        congr 1
        have hpart : ∑ m₁ ∈ S, (Z (fun j ↦ (m₁ j : ZMod p)) : ℂ) =
            ∑ r : Fin n → ZMod p, ∑ _m₁ ∈ S.filter (fun m ↦ (fun j ↦ (m j : ZMod p)) = r),
              (Z r : ℂ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun m j ↦ (m j : ZMod p))
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          rw [(Finset.mem_filter.mp hm).2]
        rw [hpart]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [Z, sq]
      exact hcount
    exact_mod_cast hC
  have hzero_term :
      ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h0 j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 =
      (S.card : ℝ) ^ 2 := by
    have : ∀ m ∈ S,
        eUnit (∑ j : Fin n, (m j : ℝ) * ((h0 j : ℕ) : ℝ) / (p : ℝ)) = 1 := by
      intro m _; simp [h0, eUnit_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have herase : ∑ h ∈ (Finset.univ : Finset (Fin n → Fin p)).erase h0,
        ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) ^ n * (∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2) - (S.card : ℝ) ^ 2 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Fin p))
      (fun h ↦ ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ))‖ ^ 2)
      (Finset.mem_univ h0)
    linarith
  rw [show ((Finset.univ : Finset (Fin n → Fin p)).erase (fun _ ↦ ⟨0, hp.pos⟩)) =
      (Finset.univ : Finset (Fin n → Fin p)).erase h0 from rfl, herase]
  let U : Finset (Fin n → ZMod p) := Finset.univ \ Ω
  have hZ_zero : ∀ r ∈ Ω, Z r = 0 := by
    intro r hr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm heq
    exact havoid m hm (heq.symm ▸ hr)
  have hsumZ : ∑ r ∈ U, (Z r : ℝ) = (S.card : ℝ) := by
    have h1 : ∑ r : Fin n → ZMod p, (Z r : ℕ) = S.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun m j ↦ (m j : ZMod p))
        (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      exact this.symm
    have h2 : ∑ r ∈ U, Z r = ∑ r : Fin n → ZMod p, Z r := by
      refine Finset.sum_subset (Finset.subset_univ U) fun r _ hrU ↦ ?_
      have hrΩ : r ∈ Ω := by
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hrU
        exact hrU
      exact hZ_zero r hrΩ
    exact_mod_cast h2.trans h1
  have hsumZ2 : ∑ r ∈ U, (Z r : ℝ) ^ 2 = ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ U) fun r _ hrU ↦ ?_
    have hrΩ : r ∈ Ω := by
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hrU
      exact hrU
    simp [hZ_zero r hrΩ]
  have hcsU : (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 := by
    rw [← hsumZ, ← hsumZ2]
    have := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ ↦ (1 : ℝ)) (fun r ↦ (Z r : ℝ))
    simpa using this
  have hcsAll : (S.card : ℝ) ^ 2 ≤ (p : ℝ) ^ n * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 := by
    have hUle : (U.card : ℝ) ≤ (p : ℝ) ^ n := by
      have : U.card ≤ Fintype.card (Fin n → ZMod p) := Finset.card_le_univ U
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this
      exact_mod_cast this
    exact hcsU.trans (mul_le_mul_of_nonneg_right hUle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcard_add : (U.card : ℝ) + (Ω.card : ℝ) = (p : ℝ) ^ n := by
    have h1 : U.card + Ω.card = (Finset.univ : Finset (Fin n → ZMod p)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Ω)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
    exact_mod_cast h1
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.pos) n
  have hstep1 : (Ω.card : ℝ) * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 ≤
      (p : ℝ) ^ n * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 - (S.card : ℝ) ^ 2 := by
    nlinarith
  have hstep2 : ((Ω.card : ℝ) / (p : ℝ) ^ n) * (S.card : ℝ) ^ 2 ≤
      (Ω.card : ℝ) * ∑ r : Fin n → ZMod p, (Z r : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
    have : (0 : ℝ) ≤ (Ω.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **Multidimensional prime large sieve on integer boxes.**
Let `n ≥ 1`, `Q ≥ 2`, and `L ≥ 16 * n ^ 2 * Q ^ 2`. For any finite set `P` of primes `p ≤ Q`,
any subset `S` of the shifted integer box `(a, a + L]^n`, and any family of forbidden residue
classes `Ω p ⊆ (Fin n → ZMod p)` avoided by `S mod p` for all `p ∈ P`, if
`∑ p ∈ P, (Ω p).card / p ^ n > 0`, then
`(S.card : ℝ) / (L : ℝ) ^ n ≤ 6 / ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n`.

References:
* P. X. Gallagher (1967), *The large sieve*, Mathematika 14(1), 14–20.
* H. L. Montgomery (1978), *The analytic principle of the large sieve*, Bull. Amer. Math. Soc.
  84(4), 547–567.
* E. Kowalski (2008), *The Large Sieve and its Applications*, Cambridge Tracts in Math. 175,
  Cambridge Univ. Press, Theorem 2.1 and Proposition 2.3. -/
theorem prime_large_sieve_box {n L Q : ℕ} (hn : 1 ≤ n) (hQ : 2 ≤ Q)
    (hL : 16 * n ^ 2 * Q ^ 2 ≤ L) (a : ℤ)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, p.Prime) (hP_le : ∀ p ∈ P, p ≤ Q)
    (S : Finset (Fin n → ℤ))
    (hS : S ⊆ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ))))
    (Ω : ∀ p : ℕ, Finset (Fin n → ZMod p))
    (havoid : ∀ p ∈ P, ∀ m ∈ S, (fun j ↦ (m j : ZMod p)) ∉ Ω p)
    (hsum_pos : 0 < ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n) :
    (S.card : ℝ) / (L : ℝ) ^ n ≤ 6 / ∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n := by
  let freq : ∀ p : ℕ, (Fin n → Fin p) → (Fin n → ℝ) := fun p h j ↦ ((h j : ℕ) : ℝ) / (p : ℝ)
  let Xp : ℕ → Finset (Fin n → ℝ) := fun p ↦
    if hp : 0 < p then
      ((Finset.univ : Finset (Fin n → Fin p)).erase (fun _ ↦ ⟨0, hp⟩)).image (freq p)
    else ∅
  let X : Finset (Fin n → ℝ) := P.biUnion Xp
  have hXp_eq : ∀ p (hp : p ∈ P), Xp p =
      ((Finset.univ : Finset (Fin n → Fin p)).erase (fun _ ↦ ⟨0, (hP_prime p hp).pos⟩)).image
        (freq p) := fun p hp ↦ by simp only [Xp, (hP_prime p hp).pos, ↓reduceDIte]
  have hfreq_inj : ∀ p ∈ P, Function.Injective (freq p) := by
    intro p hp h₁ h₂ heq
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (hP_prime p hp).ne_zero
    ext j
    have hj := congr_fun heq j
    simp only [freq, div_left_inj₀ hpR, Nat.cast_inj] at hj
    exact hj
  have hdisj : Set.PairwiseDisjoint (P : Set ℕ) Xp := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (Xp p₁) (Xp p₂)
    rw [hXp_eq p₁ hp₁, hXp_eq p₂ hp₂, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨h₁, hh₁, rfl⟩ := hx₁
    obtain ⟨h₂, hh₂, heq⟩ := hx₂
    have h₁_ne : h₁ ≠ fun _ ↦ ⟨0, (hP_prime p₁ hp₁).pos⟩ := (Finset.mem_erase.mp hh₁).1
    have hex : ∃ j : Fin n, (h₁ j : ℕ) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h₁_ne
      ext j
      exact hall j
    obtain ⟨j, hj⟩ := hex
    have hj_eq := congr_fun heq j
    simp only [freq] at hj_eq
    have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (hP_prime p₁ hp₁).pos
    have hp₂pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (hP_prime p₂ hp₂).pos
    have hcross : (h₁ j : ℕ) * p₂ = (h₂ j : ℕ) * p₁ := by
      have : ((h₁ j : ℕ) : ℝ) * (p₂ : ℝ) = ((h₂ j : ℕ) : ℝ) * (p₁ : ℝ) := by
        rw [div_eq_div_iff hp₂pos.ne' hp₁pos.ne'] at hj_eq
        linarith
      exact_mod_cast this
    have hdvd : p₁ ∣ (h₁ j : ℕ) * p₂ := ⟨(h₂ j : ℕ), by linarith⟩
    rcases (hP_prime p₁ hp₁).dvd_mul.mp hdvd with h1 | h2
    · have hlt : (h₁ j : ℕ) < p₁ := (h₁ j).isLt
      have hle : p₁ ≤ (h₁ j : ℕ) := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h1
      omega
    · exact hne ((Nat.prime_dvd_prime_iff_eq (hP_prime p₁ hp₁) (hP_prime p₂ hp₂)).mp h2)
  have hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ j : Fin n, ∀ k : ℤ, (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(y j - x j) - (k : ℝ)| := by
    intro x hx y hy hxy
    rw [Finset.mem_biUnion] at hx hy
    obtain ⟨p₁, hp₁, hx₁⟩ := hx
    obtain ⟨p₂, hp₂, hy₂⟩ := hy
    rw [hXp_eq p₁ hp₁, Finset.mem_image] at hx₁
    rw [hXp_eq p₂ hp₂, Finset.mem_image] at hy₂
    obtain ⟨h₁, _, rfl⟩ := hx₁
    obtain ⟨h₂, _, rfl⟩ := hy₂
    have hex : ∃ j : Fin n, freq p₁ h₁ j ≠ freq p₂ h₂ j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun k ↦ ?_⟩
    have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (hP_prime p₁ hp₁).pos
    have hp₂pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (hP_prime p₂ hp₂).pos
    let num : ℤ := ((h₂ j : ℕ) : ℤ) * (p₁ : ℤ) - ((h₁ j : ℕ) : ℤ) * (p₂ : ℤ) -
      k * ((p₁ : ℤ) * (p₂ : ℤ))
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv : ((h₂ j : ℕ) : ℤ) * (p₁ : ℤ) - ((h₁ j : ℕ) : ℤ) * (p₂ : ℤ) =
          k * ((p₁ : ℤ) * (p₂ : ℤ)) := by
        unfold num at h0; linarith
      have hlt1 : ((h₁ j : ℕ) : ℤ) < (p₁ : ℤ) := by exact_mod_cast (h₁ j).isLt
      have hlt2 : ((h₂ j : ℕ) : ℤ) < (p₂ : ℤ) := by exact_mod_cast (h₂ j).isLt
      have hnn1 : (0 : ℤ) ≤ ((h₁ j : ℕ) : ℤ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℤ) ≤ ((h₂ j : ℕ) : ℤ) := Nat.cast_nonneg _
      have hp1Z : (0 : ℤ) < (p₁ : ℤ) := by exact_mod_cast (hP_prime p₁ hp₁).pos
      have hp2Z : (0 : ℤ) < (p₂ : ℤ) := by exact_mod_cast (hP_prime p₂ hp₂).pos
      have hbound_lo : -((p₁ : ℤ) * (p₂ : ℤ)) <
          ((h₂ j : ℕ) : ℤ) * (p₁ : ℤ) - ((h₁ j : ℕ) : ℤ) * (p₂ : ℤ) := by nlinarith
      have hbound_hi : ((h₂ j : ℕ) : ℤ) * (p₁ : ℤ) - ((h₁ j : ℕ) : ℤ) * (p₂ : ℤ) <
          (p₁ : ℤ) * (p₂ : ℤ) := by nlinarith
      have hk0 : k = 0 := by
        have hp12 : (0 : ℤ) < (p₁ : ℤ) * (p₂ : ℤ) := mul_pos hp1Z hp2Z
        nlinarith
      rw [hk0, zero_mul] at hdiv
      apply hj
      simp only [freq]
      rw [div_eq_div_iff hp₁pos.ne' hp₂pos.ne']
      have : ((h₁ j : ℕ) : ℤ) * (p₂ : ℤ) = ((h₂ j : ℕ) : ℤ) * (p₁ : ℤ) := by linarith
      exact_mod_cast this
    have habs_num : (1 : ℝ) ≤ |(num : ℝ)| := by
      have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hdiff_eq : (freq p₂ h₂ j - freq p₁ h₁ j) - (k : ℝ) =
        (num : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      simp only [freq, num]
      push_cast
      field_simp [hp₁pos.ne', hp₂pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hp₁pos hp₂pos)]
    have hp12_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (p₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hP_le p₁ hp₁
      have h2 : (p₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hP_le p₂ hp₂
      nlinarith
    calc (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (mul_pos hp₁pos hp₂pos)]; linarith
      _ ≤ |(num : ℝ)| / ((p₁ : ℝ) * (p₂ : ℝ)) :=
          div_le_div_of_nonneg_right habs_num (mul_pos hp₁pos hp₂pos).le
  have hls := large_sieve_box hn hQ hL a X hsep S hS
  have hlower : (∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n) * (S.card : ℝ) ^ 2 ≤
      ∑ x ∈ X, ‖∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * x j)‖ ^ 2 := by
    rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [hXp_eq p hp, Finset.sum_image (fun h₁ _ h₂ _ heq ↦ hfreq_inj p hp heq)]
    have hpl := plancherel_zmod_lower_bound (hP_prime p hp) S (Ω p) (havoid p hp)
    refine hpl.trans_eq (Finset.sum_congr rfl fun h _ ↦ ?_)
    have hinner : ∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * ((h j : ℕ) : ℝ) / (p : ℝ)) =
        ∑ m ∈ S, eUnit (∑ j : Fin n, (m j : ℝ) * freq p h j) := by
      refine Finset.sum_congr rfl fun m _ ↦ congrArg eUnit (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [freq]
      ring
    rw [hinner]
  have hcomb : (∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n) * (S.card : ℝ) ^ 2 ≤
      6 * (L : ℝ) ^ n * (S.card : ℝ) := hlower.trans hls
  have hLpos : (0 : ℝ) < (L : ℝ) ^ n := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    have hL1 : 1 ≤ L := by nlinarith
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    positivity
  by_cases hScard : S.card = 0
  · rw [hScard, Nat.cast_zero, zero_div]
    exact div_nonneg (by norm_num) hsum_pos.le
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hScard)
    have hcancel : (∑ p ∈ P, ((Ω p).card : ℝ) / (p : ℝ) ^ n) * (S.card : ℝ) ≤ 6 * (L : ℝ) ^ n := by
      nlinarith
    rw [div_le_div_iff₀ hLpos hsum_pos]
    linarith

end PaperLib
