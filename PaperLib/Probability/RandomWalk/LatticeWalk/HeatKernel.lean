module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Probability.RandomWalk.PolyaDimension

/-!
# Continuous-Time Lattice Heat Kernel, Green Integral, and Chernoff Decay

We develop the continuous-time simple symmetric random walk heat kernel `contSrw1D` on `ℤ` and
its `d`-dimensional product `contSrw` on `Fin d → ℤ`, prove its Bessel identification and
compound-Poisson expansion in terms of `latticeWalk d`, establish the improper-integral
representation of the discrete Green function `latticeGreen d` for `3 ≤ d`, and prove
Chernoff–Cramér exponential tail bounds for both `contSrw1D` and `d`-dimensional products.

## Main declarations

- `TauCeti.Probability.contSrw1D`, `TauCeti.Probability.contSrw1D_eq_exp_mul_besselI`,
  `TauCeti.Probability.contSrw1D_eq_tsum_latticeWalk_one`: 1D continuous-time simple symmetric
  random walk heat kernel, Bessel formula `exp (-s) * besselI k.natAbs s`, and Poisson-series
  expansion in terms of `latticeWalk 1`.
- `TauCeti.Probability.contSrw1D_nonneg`, `TauCeti.Probability.contSrw1D_le_one`,
  `TauCeti.Probability.continuous_contSrw1D`: positivity, boundedness, and continuity of
  `contSrw1D`.
- `TauCeti.Probability.contSrw`, `TauCeti.Probability.contSrw_eq_tsum_latticeWalk`:
  `d`-dimensional factorized heat kernel and its compound-Poisson expansion in terms of
  `latticeWalk d`.
- `TauCeti.Probability.latticeGreen`, `TauCeti.Probability.summable_latticeWalk_pow_real`,
  `TauCeti.Probability.integrableOn_contSrw`,
  `TauCeti.Probability.latticeGreen_eq_integral_contSrw`,
  `TauCeti.Probability.latticeGreen_eq_mul_integral_prod`: discrete Green function for `3 ≤ d`,
  integrability of `contSrw` on `(0, ∞)`, and its unscaled and rescaled integral representations.
- `TauCeti.Probability.contSrw1D_le_exp_chernoff`, `TauCeti.Probability.contSrw1D_le_exp_neg_min`,
  `TauCeti.Probability.contSrw_prod_le_exp`: Chernoff–Cramér exponential upper bounds on
  `contSrw1D` and `d`-dimensional products.
- `TauCeti.Probability.contSrw1D_zero_zero`, `TauCeti.Probability.contSrw1D_zero_one`,
  `TauCeti.Probability.contSrw1D_one_zero_pos`, `TauCeti.Probability.one_le_latticeGreen_zero`:
  concrete non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set PaperLib.ProbabilityTheory
open scoped ENNReal Finset Nat Real

namespace TauCeti.Probability

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma prod_le_one_of_nonneg_of_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hih := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_of_le_one_right (h0 a (Finset.mem_insert_self a s)) hih).trans
      (h1 a (Finset.mem_insert_self a s))

private lemma prod_ite_zero_eq {d : ℕ} (x : Fin d → ℤ) :
    (∏ j : Fin d, if x j = 0 then (1 : ℝ) else 0) = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right hx]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private lemma latticeWalk_pow_zero_real_singleton (d : ℕ) (x : Fin d → ℤ) :
    ((latticeWalk d ^ 0) 0).real {x} = if x = 0 then 1 else 0 := by
  rw [pow_zero, measureReal_def, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  by_cases hx : x = 0 <;> simp [hx, eq_comm]

private lemma latticeWalk_one_pow_real_le_one (m : ℕ) (k : ℤ) :
    ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k} ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-! ### One-Dimensional Continuous-Time Simple Symmetric Random Walk Heat Kernel -/

section HeatKernel1D

/-- One-dimensional continuous-time simple symmetric random walk heat kernel at time `s` and
displacement `k : ℤ`, defined by the Fourier integral
`(2 * π)⁻¹ * ∫ θ in (-π)..π, exp (-s * (1 - cos θ)) * cos (k * θ)`. -/
def contSrw1D (s : ℝ) (k : ℤ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (-π)..π, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ)

/-- Definitional expansion of `contSrw1D`. -/
theorem contSrw1D_def (s : ℝ) (k : ℤ) :
    contSrw1D s k = (2 * π)⁻¹ *
      ∫ θ in (-π)..π, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ) := (rfl)

/-- Spatial symmetry of the 1D continuous-time heat kernel: `contSrw1D s (-k) = contSrw1D s k`. -/
@[simp, grind =]
theorem contSrw1D_neg_int (s : ℝ) (k : ℤ) : contSrw1D s (-k) = contSrw1D s k := by
  rw [contSrw1D_def, contSrw1D_def]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [Int.cast_neg, neg_mul (k : ℝ) θ, Real.cos_neg]

/-- Modified Bessel representation of `contSrw1D`:
`contSrw1D s k = exp (-s) * besselI k.natAbs s`. -/
theorem contSrw1D_eq_exp_mul_besselI (s : ℝ) (k : ℤ) :
    contSrw1D s k = Real.exp (-s) * Real.besselI k.natAbs s := by
  rw [contSrw1D_def]
  have hint : ∫ θ in (-π)..π, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ) =
      Real.exp (-s) *
        ∫ θ in (-π)..π, Real.exp (s * Real.cos θ) * Real.cos (k.natAbs * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show Real.exp (-s * (1 - Real.cos θ)) = Real.exp (-s) * Real.exp (s * Real.cos θ) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.cos ((k : ℝ) * θ) = Real.cos ((k.natAbs : ℝ) * θ) by
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> simp [neg_mul, Real.cos_neg],
      mul_assoc]
  rw [hint, Real.integral_exp_mul_cos_mul_cos s k.natAbs]
  have h2pi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp

/-- At time `s = 0`, `contSrw1D 0 k` is `1` for `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem contSrw1D_zero_time (k : ℤ) : contSrw1D 0 k = if k = 0 then 1 else 0 := by
  rw [contSrw1D_eq_exp_mul_besselI, neg_zero, Real.exp_zero, one_mul, Real.besselI_zero]
  by_cases hk : k = 0 <;> simp [hk]

/-- Spatial symmetry of `latticeWalk d ^ m` starting at the origin under negation. -/
theorem latticeWalk_pow_neg_singleton (d : ℕ) [NeZero d] (m : ℕ) (x : Fin d → ℤ) :
    (latticeWalk d ^ m) 0 {-x} = (latticeWalk d ^ m) 0 {x} := by
  calc (latticeWalk d ^ m) 0 {-x}
      = (latticeWalk d ^ m) (0 + x) {-x + x} := (latticeWalk_pow_add_right d m 0 (-x) x).symm
    _ = (latticeWalk d ^ m) x {0} := by rw [zero_add, neg_add_cancel]
    _ = (latticeWalk d ^ m) 0 {x} := latticeWalk_pow_symm d m x 0

private lemma latticeWalk_one_pow_real_singleton_eq_zero {m n : ℕ}
    (hm : m ∉ Set.range fun r : ℕ ↦ 2 * r + n) :
    ((latticeWalk 1 ^ m) 0).real {fun _ ↦ (n : ℤ)} = 0 := by
  rw [measureReal_def, latticeWalk_one_pow_apply_singleton]
  have hz : (integerWalk ⟨1 / 2, by norm_num⟩ ^ m) 0 {(n : ℤ)} = 0 :=
    integerWalk_pow_apply_singleton_eq_zero _ _ _ _ fun ⟨j, _, _⟩ ↦
      hm ⟨m - j, by dsimp; omega⟩
  change ((integerWalk ⟨1 / 2, by norm_num⟩ ^ m) 0 {(n : ℤ)}).toReal = 0
  rw [hz, ENNReal.toReal_zero]

private lemma latticeWalk_one_pow_real_two_mul_add (r n : ℕ) :
    ((latticeWalk 1 ^ (2 * r + n)) 0).real {fun _ ↦ (n : ℤ)} =
      ((2 * r + n).choose (r + n) : ℝ) / 2 ^ (2 * r + n) := by
  rw [measureReal_def, latticeWalk_one_pow_apply_singleton]
  have hval := integerWalk_pow_apply_singleton ⟨1 / 2, by norm_num⟩ (2 * r + n) (r + n) 0
  rw [show (0 : ℤ) + 2 * (r + n : ℕ) - (2 * r + n : ℕ) = n by omega] at hval
  change ((integerWalk ⟨1 / 2, by norm_num⟩ ^ (2 * r + n)) 0 {(n : ℤ)}).toReal = _
  rw [hval, ENNReal.toReal_ofReal (by norm_num), show 2 * r + n - (r + n) = r by omega]
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [mul_assoc, ← pow_add, show r + n + r = 2 * r + n by omega, one_div, inv_pow, div_eq_mul_inv]

/-- `HasSum` form of the Poisson-series expansion of `contSrw1D` in terms of `latticeWalk 1`. -/
theorem hasSum_contSrw1D_poisson (s : ℝ) (k : ℤ) :
    HasSum
      (fun m : ℕ ↦
        Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) * ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k})
      (contSrw1D s k) := by
  have hsymm (m : ℕ) : ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k} =
      ((latticeWalk 1 ^ m) 0).real {fun _ ↦ (k.natAbs : ℤ)} := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simp
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      change ((latticeWalk 1 ^ m) 0).real {-(fun _ : Fin 1 ↦ (n : ℤ))} = _
      rw [measureReal_def, measureReal_def, latticeWalk_pow_neg_singleton]
  simp_rw [hsymm]; set n := k.natAbs
  have hbessel : HasSum (fun r : ℕ ↦ Real.exp (-s) * ((s / 2) ^ (2 * r + n) / (r ! * (r + n)!)))
      (contSrw1D s k) := by
    rw [contSrw1D_eq_exp_mul_besselI]
    exact (Real.hasSum_besselI_natCast n s).mul_left (Real.exp (-s))
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r + n) := fun a b h ↦ by dsimp at h; omega
  rw [← hinj.hasSum_iff (f := fun m : ℕ ↦
      Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) *
        ((latticeWalk 1 ^ m) 0).real {fun _ ↦ (n : ℤ)})]
  · refine hbessel.congr_fun fun r ↦ ?_
    dsimp only [Function.comp_apply]; rw [latticeWalk_one_pow_real_two_mul_add r n]
    have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : r + n ≤ 2 * r + n)
    rw [show 2 * r + n - (r + n) = r by omega] at hfac
    have hfac_real : ((2 * r + n).choose (r + n) : ℝ) * ((r + n)! : ℝ) * (r ! : ℝ) =
        ((2 * r + n)! : ℝ) := by exact_mod_cast hfac
    have hden1 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hden2 : ((r + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + n))
    have hc : ((2 * r + n).choose (r + n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h2 : (2 : ℝ) ^ (2 * r + n) ≠ 0 := by positivity
    rw [div_pow, ← hfac_real]; field_simp
  · intro m hm; rw [latticeWalk_one_pow_real_singleton_eq_zero hm, mul_zero]

/-- Poisson-series representation of `contSrw1D` in terms of `latticeWalk 1`. -/
theorem contSrw1D_eq_tsum_latticeWalk_one (s : ℝ) (k : ℤ) :
    contSrw1D s k = ∑' m : ℕ,
      Real.exp (-s) * (s ^ m / (m.factorial : ℝ)) * ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k} :=
  (hasSum_contSrw1D_poisson s k).tsum_eq.symm

/-- Nonnegativity of `contSrw1D s k` for all `0 ≤ s`. -/
theorem contSrw1D_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℤ) : 0 ≤ contSrw1D s k := by
  rw [contSrw1D_eq_tsum_latticeWalk_one]
  exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg

/-- Strict positivity of `contSrw1D s k` for all `0 < s`. -/
theorem contSrw1D_pos {s : ℝ} (hs : 0 < s) (k : ℤ) : 0 < contSrw1D s k := by
  rw [contSrw1D_eq_exp_mul_besselI]
  exact mul_pos (Real.exp_pos (-s))
    (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]) hs)

/-- Upper bound `contSrw1D s k ≤ 1` for all `0 ≤ s`. -/
theorem contSrw1D_le_one {s : ℝ} (hs : 0 ≤ s) (k : ℤ) : contSrw1D s k ≤ 1 := by
  have h1 : HasSum (fun m : ℕ ↦ Real.exp (-s) * (s ^ m / (m.factorial : ℝ))) 1 := by
    have h := (hasSum_real_exp s).mul_left (Real.exp (-s))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact hasSum_le (fun m ↦ mul_le_of_le_one_right (by positivity)
    (latticeWalk_one_pow_real_le_one m k)) (hasSum_contSrw1D_poisson s k) h1

/-- Continuity of `s ↦ contSrw1D s k` on `ℝ`. -/
@[fun_prop]
theorem continuous_contSrw1D (k : ℤ) : Continuous (fun s : ℝ ↦ contSrw1D s k) := by
  rw [show (fun s : ℝ ↦ contSrw1D s k) = fun s ↦ Real.exp (-s) * Real.besselI k.natAbs s from
    funext fun s ↦ contSrw1D_eq_exp_mul_besselI s k]
  exact (Real.continuous_exp.comp continuous_neg).mul (Real.continuous_besselI_natCast k.natAbs)

end HeatKernel1D

/-! ### `d`-Dimensional Factorized Heat Kernel and Compound-Poisson Identity -/

section HeatKernelND

/-- The `d`-dimensional continuous-time simple symmetric random walk heat kernel at time `t` and
displacement `x : Fin d → ℤ`, defined as the product of `d` independent 1D heat kernels at rate
`1 / d`. -/
def contSrw (d : ℕ) (t : ℝ) (x : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, contSrw1D (t / (d : ℝ)) (x j)

/-- Definitional expansion of `contSrw`. -/
theorem contSrw_def (d : ℕ) (t : ℝ) (x : Fin d → ℤ) :
    contSrw d t x = ∏ j : Fin d, contSrw1D (t / (d : ℝ)) (x j) := (rfl)

/-- Nonnegativity of `contSrw d t x` for `0 ≤ t`. -/
theorem contSrw_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    0 ≤ contSrw d t x :=
  Finset.prod_nonneg fun j _ ↦ contSrw1D_nonneg (div_nonneg ht (Nat.cast_nonneg d)) (x j)

/-- Strict positivity of `contSrw d t x` for `0 < t` and `[NeZero d]`. -/
theorem contSrw_pos {d : ℕ} [NeZero d] {t : ℝ} (ht : 0 < t) (x : Fin d → ℤ) :
    0 < contSrw d t x := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact Finset.prod_pos fun j _ ↦ contSrw1D_pos (div_pos ht hd) (x j)

/-- Upper bound `contSrw d t x ≤ 1` for `0 ≤ t`. -/
theorem contSrw_le_one {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    contSrw d t x ≤ 1 :=
  prod_le_one_of_nonneg_of_le_one
    (fun j _ ↦ contSrw1D_nonneg (div_nonneg ht (Nat.cast_nonneg d)) (x j))
    (fun j _ ↦ contSrw1D_le_one (div_nonneg ht (Nat.cast_nonneg d)) (x j))

/-- Spatial negation symmetry `contSrw d t (-x) = contSrw d t x`. -/
@[simp, grind =]
theorem contSrw_neg (d : ℕ) (t : ℝ) (x : Fin d → ℤ) : contSrw d t (-x) = contSrw d t x :=
  Finset.prod_congr rfl fun j _ ↦ contSrw1D_neg_int (t / (d : ℝ)) (x j)

/-- At time `t = 0`, `contSrw d 0 x` equals `1` if `x = 0` and `0` otherwise. -/
@[simp, grind =]
theorem contSrw_zero_time (d : ℕ) (x : Fin d → ℤ) :
    contSrw d 0 x = if x = 0 then 1 else 0 := by
  rw [contSrw_def]; simp only [zero_div, contSrw1D_zero_time]; exact prod_ite_zero_eq x

/-- Continuity of `t ↦ contSrw d t x` on `ℝ`. -/
@[fun_prop]
theorem continuous_contSrw (d : ℕ) (x : Fin d → ℤ) :
    Continuous (fun t : ℝ ↦ contSrw d t x) := by
  change Continuous fun t : ℝ ↦ ∏ j : Fin d, contSrw1D (t / (d : ℝ)) (x j); fun_prop

private lemma latticeWalk_pow_succ_apply_singleton (d : ℕ) [NeZero d] (n : ℕ)
    (x : Fin d → ℤ) :
    ((latticeWalk d ^ (n + 1)) 0).real {x} = (2 * (d : ℝ))⁻¹ * ∑ i : Fin d,
      (((latticeWalk d ^ n) 0).real {x + Pi.single i 1} +
        ((latticeWalk d ^ n) 0).real {x - Pi.single i 1}) := by
  have henn : (latticeWalk d ^ (n + 1)) 0 {x} = (2 * (d : ℝ≥0∞))⁻¹ * ∑ i : Fin d,
      ((latticeWalk d ^ n) 0 {x + Pi.single i 1} + (latticeWalk d ^ n) 0 {x - Pi.single i 1}) := by
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ (measurableSet_singleton x),
      latticeWalk_apply_eq_sum, lintegral_smul_measure, smul_eq_mul, ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_add_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton x)),
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton x))]
    have h1 : (latticeWalk d ^ n) (0 + Pi.single i 1) {x} =
        (latticeWalk d ^ n) 0 {x - Pi.single i 1} := by
      have h := latticeWalk_pow_add_right d n 0 (x - Pi.single i 1) (Pi.single i 1)
      rwa [sub_add_cancel] at h
    have h2 : (latticeWalk d ^ n) (0 - Pi.single i 1) {x} =
        (latticeWalk d ^ n) 0 {x + Pi.single i 1} := by
      have h := latticeWalk_pow_add_right d n 0 (x + Pi.single i 1) (-Pi.single i 1)
      rw [add_neg_cancel_right] at h; rw [sub_eq_add_neg]; exact h
    rw [h1, h2, add_comm]
  rw [measureReal_def, henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_def, measureReal_def]

private lemma latticeWalk_one_pow_succ_real_singleton (m : ℕ) (z : ℤ) :
    ((latticeWalk 1 ^ (m + 1)) 0).real {fun _ ↦ z} =
      (2 : ℝ)⁻¹ * (((latticeWalk 1 ^ m) 0).real {fun _ ↦ z + 1} +
        ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z - 1}) := by
  have h := latticeWalk_pow_succ_apply_singleton 1 m (fun _ ↦ z)
  rw [Nat.cast_one, mul_one, Fin.sum_univ_one] at h
  rwa [show (fun _ : Fin 1 ↦ z) + Pi.single 0 1 = fun _ ↦ z + 1 from
      funext fun j ↦ by fin_cases j; simp,
    show (fun _ : Fin 1 ↦ z) - Pi.single 0 1 = fun _ ↦ z - 1 from
      funext fun j ↦ by fin_cases j; simp] at h

private lemma coordProfile_snoc {d n : ℕ} (f : Fin n → Fin d) (i j : Fin d) :
    coordProfile (Fin.snoc (α := fun _ ↦ Fin d) f i) j =
      if j = i then coordProfile f j + 1 else coordProfile f j := by
  classical
  simp only [coordProfile_apply, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

private lemma latticeWalk_pow_real_eq_avg_coordProfile (d : ℕ) [NeZero d] (n : ℕ)
    (x : Fin d → ℤ) :
    ((latticeWalk d ^ n) 0).real {x} =
      (d : ℝ)⁻¹ ^ n * ∑ f : Fin n → Fin d,
        ∏ j : Fin d, ((latticeWalk 1 ^ coordProfile f j) 0).real {fun _ ↦ x j} := by
  classical
  let p1 : ℕ → ℤ → ℝ := fun m z ↦ ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z}
  change ((latticeWalk d ^ n) 0).real {x} =
    (d : ℝ)⁻¹ ^ n * ∑ f : Fin n → Fin d, ∏ j : Fin d, p1 (coordProfile f j) (x j)
  induction n generalizing x with
  | zero =>
    have h1 (z : ℤ) : p1 0 z = if z = 0 then 1 else 0 := by
      dsimp only [p1]; rw [latticeWalk_pow_zero_real_singleton]
      by_cases hz : z = 0
      · subst hz; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
      · have hne : (fun _ : Fin 1 ↦ z) ≠ 0 := fun h ↦ hz (congrFun h 0)
        simp [hz, hne]
    have hcp (f : Fin 0 → Fin d) (j : Fin d) : coordProfile f j = 0 := by
      rw [coordProfile_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun t _ ↦ Fin.elim0 t
    rw [latticeWalk_pow_zero_real_singleton, pow_zero, one_mul, Fintype.sum_unique]
    simp_rw [hcp, h1]; exact (prod_ite_zero_eq x).symm
  | succ n ih =>
    rw [latticeWalk_pow_succ_apply_singleton]
    simp_rw [ih, ← mul_add, ← Finset.sum_add_distrib]
    let xp (i : Fin d) : Fin d → ℤ := x + Pi.single i 1
    let xm (i : Fin d) : Fin d → ℤ := x - Pi.single i 1
    let term (i : Fin d) (f : Fin n → Fin d) : ℝ :=
      (∏ j : Fin d, p1 (coordProfile f j) (xp i j)) +
        (∏ j : Fin d, p1 (coordProfile f j) (xm i j))
    have hcomb (i : Fin d) (f : Fin n → Fin d) :
        (2 : ℝ)⁻¹ * term i f =
          ∏ j : Fin d, p1 (coordProfile (Fin.snoc (α := fun _ ↦ Fin d) f i) j) (x j) := by
      have hsplit (y : Fin d → ℤ) (hy : ∀ j ≠ i, y j = x j) :
          (∏ j : Fin d, p1 (coordProfile f j) (y j)) =
            p1 (coordProfile f i) (y i) *
              ∏ j ∈ Finset.univ.erase i, p1 (coordProfile f j) (x j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1; exact Finset.prod_congr rfl fun j hj ↦ by rw [hy j (Finset.ne_of_mem_erase hj)]
      dsimp only [term]
      rw [hsplit (xp i) (fun j hj ↦ by simp [xp, Pi.single_eq_of_ne hj]),
        hsplit (xm i) (fun j hj ↦ by simp [xm, Pi.single_eq_of_ne hj])]
      simp only [xp, xm, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      rw [← add_mul, ← mul_assoc,
        ← latticeWalk_one_pow_succ_real_singleton (coordProfile f i) (x i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        coordProfile_snoc f i i, ite_eq_left rfl]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        rw [coordProfile_snoc f i j, ite_eq_right (Finset.ne_of_mem_erase hj)]
    have hfactor :
        (2 * (d : ℝ))⁻¹ * ∑ i : Fin d, (d : ℝ)⁻¹ ^ n * ∑ f, term i f =
          (d : ℝ)⁻¹ ^ (n + 1) * ∑ i : Fin d, ∑ f, (2 : ℝ)⁻¹ * term i f := by
      simp_rw [← Finset.mul_sum, mul_inv, pow_succ]; ring
    change (2 * (d : ℝ))⁻¹ * ∑ i : Fin d, (d : ℝ)⁻¹ ^ n * ∑ f, term i f = _
    rw [hfactor]; simp_rw [hcomb]; congr 1
    rw [← Fintype.sum_prod_type (f := fun p : Fin d × (Fin n → Fin d) ↦
      ∏ j : Fin d, p1 (coordProfile (Fin.snoc (α := fun _ ↦ Fin d) p.2 p.1) j) (x j))]
    exact Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d))
      (fun f : Fin (n + 1) → Fin d ↦ ∏ j : Fin d, p1 (coordProfile f j) (x j))

private lemma prod_tsum_eq_tsum_pi {d : ℕ} (a : Fin d → ℕ → ℝ)
    (ha : ∀ j, Summable fun m ↦ ‖a j m‖) :
    Summable (fun k : Fin d → ℕ ↦ ‖∏ j : Fin d, a j (k j)‖) ∧
      ∏ j : Fin d, (∑' m : ℕ, a j m) = ∑' k : Fin d → ℕ, ∏ j : Fin d, a j (k j) := by
  induction d with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype, Fintype.sum_unique]; simp⟩
  | succ d ih =>
    let g : (Fin d → ℕ) → ℝ := fun k ↦ ∏ j : Fin d, a j.castSucc (k j)
    obtain ⟨hsum_init, hprod_init⟩ := ih (fun j ↦ a j.castSucc) (fun j ↦ ha j.castSucc)
    have hnorm : Summable fun p : ℕ × (Fin d → ℕ) ↦ ‖a (Fin.last d) p.1 * g p.2‖ :=
      Summable.mul_norm (f := a (Fin.last d)) (g := g) (ha (Fin.last d)) hsum_init
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) := Fin.snocEquiv fun _ ↦ ℕ
    have he_val (p : ℕ × (Fin d → ℕ)) :
        ∏ j : Fin (d + 1), a j (e p j) = a (Fin.last d) p.1 * g p.2 := by
      rw [Fin.prod_univ_castSucc, mul_comm]; simp [e, g, Fin.snocEquiv_apply]
    refine ⟨by rw [← e.summable_iff]; simpa only [Function.comp_def, he_val] using hnorm, ?_⟩
    rw [Fin.prod_univ_castSucc, hprod_init, mul_comm,
      tsum_mul_tsum_of_summable_norm (f := a (Fin.last d)) (g := g) (ha (Fin.last d)) hsum_init,
      ← e.tsum_eq]
    exact tsum_congr fun p ↦ (he_val p).symm

private lemma latticeWalk_pow_real_mul_pow_div_factorial (d : ℕ) [NeZero d] (t : ℝ) (n : ℕ)
    (x : Fin d → ℤ) :
    (t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x} =
      ∑' k : {k : Fin d → ℕ // ∑ j : Fin d, k j = n},
        ∏ j : Fin d, (((t / (d : ℝ)) ^ (k.val j) / ((k.val j).factorial : ℝ)) *
          ((latticeWalk 1 ^ (k.val j)) 0).real {fun _ ↦ x j}) := by
  classical
  let p1 : ℕ → ℤ → ℝ := fun m z ↦ ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z}
  let F : (Fin d → ℕ) → ℝ := fun k ↦
    ∏ j : Fin d, ((t / (d : ℝ)) ^ (k j) / ((k j)! : ℝ)) * p1 (k j) (x j)
  change (t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x} =
    ∑' k : {k : Fin d → ℕ // ∑ j : Fin d, k j = n}, F k.val
  let S : Finset (Fin d → ℕ) := (Finset.univ : Finset (Fin n → Fin d)).image coordProfile
  have hmem_S (k : Fin d → ℕ) : k ∈ S ↔ ∑ j : Fin d, k j = n := by
    refine ⟨fun hk ↦ ?_, fun hsum ↦ ?_⟩
    · rcases Finset.mem_image.mp hk with ⟨f, -, rfl⟩; exact sum_coordProfile f
    · have hpos : 0 < #{f : Fin n → Fin d | coordProfile f = k} := by
        rw [card_coordProfile_eq_multinomial, ite_eq_left hsum]
        exact Nat.multinomial_pos Finset.univ k
      rcases Finset.card_pos.mp hpos with ⟨f, hf⟩
      exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
  let e : ↥S ≃ {k : Fin d → ℕ // ∑ j : Fin d, k j = n} := Equiv.subtypeEquivRight hmem_S
  rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach,
    show ∑ k ∈ S.attach, F (e k).val = ∑ k ∈ S, F k by simpa [e] using Finset.sum_attach S F,
    latticeWalk_pow_real_eq_avg_coordProfile]
  have hfiber : ∑ f : Fin n → Fin d, ∏ j : Fin d, p1 (coordProfile f j) (x j) =
      ∑ k ∈ S, (#{f : Fin n → Fin d | coordProfile f = k} : ℝ) *
        ∏ j : Fin d, p1 (k j) (x j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := coordProfile) (t := S)
      (fun f _ ↦ Finset.mem_image_of_mem coordProfile (Finset.mem_univ f))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, nsmul_eq_mul]
  change (t ^ n / (n ! : ℝ)) *
      ((d : ℝ)⁻¹ ^ n * ∑ f : Fin n → Fin d, ∏ j : Fin d, p1 (coordProfile f j) (x j)) = _
  rw [hfiber, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsum : ∑ j : Fin d, k j = n := (hmem_S k).mp hk
  dsimp only [F]
  rw [card_coordProfile_eq_multinomial, ite_eq_left hsum, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  have hspec := Nat.multinomial_spec Finset.univ k; rw [hsum] at hspec
  have hspec_r : (∏ j : Fin d, ((k j)! : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
      (n ! : ℝ) := by exact_mod_cast hspec
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum, div_pow, inv_pow, ← hspec_r]
  have hprodfac : (∏ j : Fin d, ((k j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k j))
  have hmult : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ k).ne'
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

/-- `HasSum` form of the compound-Poisson expansion of `contSrw d t x`. -/
theorem hasSum_contSrw_latticeWalk (d : ℕ) [NeZero d] (t : ℝ) (x : Fin d → ℤ) :
    HasSum (fun n : ℕ ↦
      Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x})
      (contSrw d t x) := by
  let a : Fin d → ℕ → ℝ := fun j m ↦
    ((t / (d : ℝ)) ^ m / (m.factorial : ℝ)) * ((latticeWalk 1 ^ m) 0).real {fun _ ↦ x j}
  have ha_norm (j : Fin d) : Summable fun m ↦ ‖a j m‖ :=
    (hasSum_real_exp |t / (d : ℝ)|).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_right (by positivity) (latticeWalk_one_pow_real_le_one m (x j))
  have ha_sum (j : Fin d) :
      ∑' m : ℕ, a j m = Real.exp (t / (d : ℝ)) * contSrw1D (t / (d : ℝ)) (x j) := by
    refine (((hasSum_contSrw1D_poisson (t / (d : ℝ)) (x j)).mul_left
      (Real.exp (t / (d : ℝ)))).congr_fun fun m ↦ ?_).tsum_eq
    dsimp only [a]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨hpi_norm, hpi_eq⟩ := prod_tsum_eq_tsum_pi a ha_norm
  let σ : (Σ n : ℕ, {k : Fin d → ℕ // ∑ j : Fin d, k j = n}) ≃ (Fin d → ℕ) :=
    Equiv.sigmaFiberEquiv (fun k : Fin d → ℕ ↦ ∑ j : Fin d, k j)
  have hsigma_sum : Summable fun p : Σ n : ℕ, {k : Fin d → ℕ // ∑ j : Fin d, k j = n} ↦
      ∏ j : Fin d, a j (p.2.val j) := σ.summable_iff.mpr hpi_norm.of_norm
  have hfiber_sum (n : ℕ) :
      HasSum (fun k : {k : Fin d → ℕ // ∑ j : Fin d, k j = n} ↦ ∏ j : Fin d, a j (k.val j))
        ((t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x}) := by
    rw [latticeWalk_pow_real_mul_pow_div_factorial d t n x]
    exact (hsigma_sum.sigma_factor n).hasSum
  have houter :
      HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x})
        (∏ j : Fin d, ∑' m : ℕ, a j m) := by
    rw [hpi_eq, ← σ.tsum_eq]; exact hsigma_sum.hasSum.sigma hfiber_sum
  have hprod_exp : Real.exp (-t) * (∏ j : Fin d, ∑' m : ℕ, a j m) = contSrw d t x := by
    simp_rw [ha_sum, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (NeZero.ne d)), ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul, contSrw_def]
  rw [← hprod_exp]; simpa only [mul_assoc] using houter.mul_left (Real.exp (-t))

/-- Compound-Poisson expansion of the `d`-dimensional continuous-time heat kernel in terms of
`latticeWalk d`. -/
theorem contSrw_eq_tsum_latticeWalk (d : ℕ) [NeZero d] (t : ℝ) (x : Fin d → ℤ) :
    contSrw d t x = ∑' n : ℕ,
      Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((latticeWalk d ^ n) 0).real {x} :=
  (hasSum_contSrw_latticeWalk d t x).tsum_eq.symm

end HeatKernelND

/-! ### Green Function Integral Representation Above Dimension Two -/

section LatticeGreen

/-- The discrete Green function of `latticeWalk d` at `x : Fin d → ℤ`, defined as the expected
total number of visits to `x` from the origin: `∑' n : ℕ, ((latticeWalk d ^ n) 0).real {x}`. -/
def latticeGreen (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑' n : ℕ, ((latticeWalk d ^ n) 0).real {x}

/-- Definitional expansion of `latticeGreen`. -/
theorem latticeGreen_def (d : ℕ) (x : Fin d → ℤ) :
    latticeGreen d x = ∑' n : ℕ, ((latticeWalk d ^ n) 0).real {x} := (rfl)

/-- Nonnegativity of `latticeGreen d x`. -/
theorem latticeGreen_nonneg (d : ℕ) (x : Fin d → ℤ) : 0 ≤ latticeGreen d x :=
  tsum_nonneg fun _ ↦ measureReal_nonneg

/-- Spatial negation symmetry `latticeGreen d (-x) = latticeGreen d x` for `[NeZero d]`. -/
@[simp, grind =]
theorem latticeGreen_neg (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    latticeGreen d (-x) = latticeGreen d x :=
  tsum_congr fun _ ↦ by rw [measureReal_def, measureReal_def, latticeWalk_pow_neg_singleton]

/-- Summability of the real transition probabilities `((latticeWalk d ^ n) 0).real {x}` for
every dimension `3 ≤ d` and lattice point `x : Fin d → ℤ`. -/
theorem summable_latticeWalk_pow_real {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    Summable (fun n : ℕ ↦ ((latticeWalk d ^ n) 0).real {x}) := by
  have : NeZero d := ⟨by omega⟩
  have hlt : ∑' n : ℕ, (latticeWalk d ^ n) 0 {x} < ⊤ := by
    have hcomp :=
      ProbabilityTheory.Kernel.tsum_pow_comp_apply_singleton (latticeWalk d) (Measure.dirac 0) x
    have hdirac (n : ℕ) :
        ((latticeWalk d ^ n) ∘ₘ Measure.dirac 0) {x} = (latticeWalk d ^ n) 0 {x} := by
      rw [Measure.dirac_bind (Kernel.measurable _)]
    simp_rw [hdirac] at hcomp; rw [hcomp]
    exact ENNReal.mul_lt_top (lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)
      ((latticeWalk_tsum_pow_apply_self_lt_top_iff d x).mpr hd)
  exact (ENNReal.summable_toReal hlt.ne).congr fun n ↦ (measureReal_def _ _).symm

private lemma lintegral_poisson_weight_Ioi (n : ℕ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (t ^ n / (n ! : ℝ))) = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_gamma : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n) (Ioi 0) :=
    (Real.GammaIntegral_convergent hpos).congr_fun
      (fun _ _ ↦ by simp only [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (t ^ n / (n ! : ℝ))) (Ioi 0) := by
    change Integrable _ _; simpa only [mul_div_assoc] using hint_gamma.div_const (n ! : ℝ)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-t) * (t ^ n / (n ! : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht; positivity
  have hboch : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ n / (n ! : ℝ)) = 1 := by
    have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n = (n ! : ℝ) := by
      have hgamma := Real.Gamma_eq_integral hpos
      rw [Real.Gamma_nat_eq_factorial n] at hgamma; rw [hgamma]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [add_sub_cancel_right, Real.rpow_natCast]
    simp_rw [← mul_div_assoc]
    rw [integral_div, h1, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hboch, ENNReal.ofReal_one]

private lemma lintegral_ofReal_contSrw_eq {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (contSrw d t x) =
      ENNReal.ofReal (latticeGreen d x) := by
  have : NeZero d := ⟨by omega⟩
  let w : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-t) * (t ^ n / (n ! : ℝ))
  let p : ℕ → ℝ := fun n ↦ ((latticeWalk d ^ n) 0).real {x}
  have hpoint : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (contSrw d t x) =
      ∑' n : ℕ, ENNReal.ofReal (w n t * p n) := fun t ht ↦ by
    have ht0 : 0 ≤ t := le_of_lt ht; rw [contSrw_eq_tsum_latticeWalk d t x]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg)
      (hasSum_contSrw_latticeWalk d t x).summable
  have hmeas : ∀ n : ℕ, AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (w n t * p n))
      (volume.restrict (Ioi 0)) := fun _ ↦ by dsimp [w, p]; fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint, lintegral_tsum hmeas]
  have hterm (n : ℕ) :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (w n t * p n) = ENNReal.ofReal (p n) := by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (w n t * p n) = ENNReal.ofReal (w n t) * ENNReal.ofReal (p n) :=
      fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt ht; exact ENNReal.ofReal_mul (by dsimp [w]; positivity)
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_mul_const _ (by dsimp [w]; fun_prop), lintegral_poisson_weight_Ioi n, one_mul]
  simp_rw [hterm]
  rw [latticeGreen_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
    (summable_latticeWalk_pow_real hd x)]

/-- Integrability of `t ↦ contSrw d t x` on `(0, ∞)` for every dimension `3 ≤ d`. -/
theorem integrableOn_contSrw {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    IntegrableOn (fun t : ℝ ↦ contSrw d t x) (Ioi 0) := by
  refine ⟨(continuous_contSrw d x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ Real.eNorm_eq_ofReal (contSrw_nonneg (le_of_lt ht) x)),
    lintegral_ofReal_contSrw_eq hd x]
  exact ENNReal.ofReal_lt_top

/-- Improper-integral representation of `latticeGreen d x` for `3 ≤ d`:
`latticeGreen d x = ∫ t in Ioi 0, contSrw d t x`. -/
theorem latticeGreen_eq_integral_contSrw {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    latticeGreen d x = ∫ t in Ioi (0 : ℝ), contSrw d t x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ contSrw d t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact contSrw_nonneg (le_of_lt ht) x
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_contSrw hd x) hnn
  rw [lintegral_ofReal_contSrw_eq hd x] at h
  have hnonneg_int : 0 ≤ ∫ t in Ioi (0 : ℝ), contSrw d t x :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ contSrw_nonneg (le_of_lt ht) x
  exact ((ENNReal.ofReal_eq_ofReal_iff hnonneg_int (latticeGreen_nonneg d x)).mp h).symm

/-- Integrability of `s ↦ ∏ j : Fin d, contSrw1D s (x j)` on `(0, ∞)` for `3 ≤ d`. -/
theorem integrableOn_prod_contSrw1D {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    IntegrableOn (fun s : ℝ ↦ ∏ j : Fin d, contSrw1D s (x j)) (Ioi 0) := by
  have hinv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hiff := integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ ↦ ∏ j : Fin d, contSrw1D s (x j)) 0 hinv_pos
  rw [mul_zero] at hiff
  exact hiff.mp ((integrableOn_contSrw hd x).congr_fun
    (fun t _ ↦ by simp [contSrw_def, div_eq_inv_mul]) measurableSet_Ioi)

/-- Rescaled improper-integral representation of `latticeGreen d x` for `3 ≤ d`:
`latticeGreen d x = d * ∫ s in Ioi 0, ∏ j : Fin d, contSrw1D s (x j)`. -/
theorem latticeGreen_eq_mul_integral_prod {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    latticeGreen d x = (d : ℝ) * ∫ s in Ioi (0 : ℝ), ∏ j : Fin d, contSrw1D s (x j) := by
  have hinv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  rw [latticeGreen_eq_integral_contSrw hd x]
  have hcomp :=
    integral_comp_mul_left_Ioi (fun s : ℝ ↦ ∏ j : Fin d, contSrw1D s (x j)) 0 hinv_pos
  simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp; rw [← hcomp]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [contSrw_def, div_eq_inv_mul]

end LatticeGreen

/-! ### Chernoff–Cramér Exponential Tail Bounds -/

section ChernoffBounds

/-- Chernoff–Cramér exponential upper bound on the 1D continuous-time heat kernel: for `0 ≤ s`,
`k : ℤ`, and `lam : ℝ`, `contSrw1D s k ≤ exp (-lam * |k| + s * (cosh lam - 1))`. -/
theorem contSrw1D_le_exp_chernoff {s : ℝ} (hs : 0 ≤ s) (k : ℤ) (lam : ℝ) :
    contSrw1D s k ≤ Real.exp (-lam * |(k : ℝ)| + s * (Real.cosh lam - 1)) := by
  set n := k.natAbs
  have habs : |(k : ℝ)| = n := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [contSrw1D_eq_exp_mul_besselI, habs]
  let a : ℝ := s * Real.exp lam / 2; let b : ℝ := s * Real.exp (-lam) / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hprod_sum :
      HasSum (fun p : ℕ × ℕ ↦ (a ^ p.1 / (p.1 ! : ℝ)) * (b ^ p.2 / (p.2 ! : ℝ)))
        (Real.exp a * Real.exp b) :=
    (hasSum_real_exp a).mul (hasSum_real_exp b) (summable_mul_of_summable_norm
      ((hasSum_real_exp a).summable.congr fun i ↦ (Real.norm_of_nonneg (by positivity)).symm)
      ((hasSum_real_exp b).summable.congr fun j ↦ (Real.norm_of_nonneg (by positivity)).symm))
  have hbes_mul :
      HasSum (fun r : ℕ ↦ (a ^ (r + n) / ((r + n)! : ℝ)) * (b ^ r / (r ! : ℝ)))
        (Real.exp (lam * (n : ℝ)) * Real.besselI n s) := by
    refine ((Real.hasSum_besselI_natCast n s).mul_left (Real.exp (lam * (n : ℝ)))).congr_fun
      fun r ↦ ?_
    dsimp only [a, b]
    rw [show Real.exp (lam * (n : ℝ)) = Real.exp lam ^ (r + n) * Real.exp (-lam) ^ r by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast;
            ring,
      show (s / 2) ^ (2 * r + n) = (s / 2) ^ (r + n) * (s / 2) ^ r by
        rw [← pow_add]; congr 1; omega,
      mul_div_right_comm, mul_div_right_comm, mul_pow, mul_pow]
    ring
  have hle_prod :
      Real.exp (lam * (n : ℝ)) * Real.besselI n s ≤ Real.exp (s * Real.cosh lam) := by
    rw [← show Real.exp a * Real.exp b = Real.exp (s * Real.cosh lam) by
        rw [← Real.exp_add, Real.cosh_eq]; congr 1; dsimp [a, b]; ring,
      ← hbes_mul.tsum_eq, ← hprod_sum.tsum_eq]
    exact hbes_mul.summable.tsum_le_tsum_of_inj (fun r ↦ (r + n, r))
      (fun _ _ h ↦ (Prod.mk.inj h).2) (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
      hprod_sum.summable
  rw [show Real.exp (-lam * (n : ℝ) + s * (Real.cosh lam - 1)) =
      Real.exp (-s) * (Real.exp (-(lam * (n : ℝ))) * Real.exp (s * Real.cosh lam)) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-s)).le
  calc Real.besselI n s
      = Real.exp (-(lam * (n : ℝ))) * (Real.exp (lam * (n : ℝ)) * Real.besselI n s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(lam * (n : ℝ))) * Real.exp (s * Real.cosh lam) :=
          mul_le_mul_of_nonneg_left hle_prod (Real.exp_pos _).le

private lemma cosh_sub_one_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  have hexp_le (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have hb := Real.exp_bound hx (n := 3) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      at hb
    simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      div_one, zero_add] at hb
    have hupper := (abs_sub_le_iff.mp hb).1
    have hcube : |x| ^ 3 ≤ x ^ 2 := by
      calc |x| ^ 3 = |x| ^ 2 * |x| := by ring
        _ ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg |x|)
        _ = x ^ 2 := by rw [mul_one, sq_abs]
    nlinarith
  have h1 := hexp_le u (by rwa [abs_of_nonneg hu0])
  have h2 := hexp_le (-u) (by rwa [abs_neg, abs_of_nonneg hu0])
  rw [Real.cosh_eq]; nlinarith

/-- Concrete Gaussian–exponential decay corollary for the 1D continuous-time heat kernel: for all
`0 < s` and `k : ℤ`, `contSrw1D s k ≤ exp (-min (k ^ 2 / (4 * s)) (|k| / 2))`. -/
theorem contSrw1D_le_exp_neg_min {s : ℝ} (hs : 0 < s) (k : ℤ) :
    contSrw1D s k ≤ Real.exp (-min ((k : ℝ) ^ 2 / (4 * s)) (|(k : ℝ)| / 2)) := by
  set u : ℝ := min 1 (|(k : ℝ)| / (2 * s))
  refine (contSrw1D_le_exp_chernoff hs.le k u).trans (Real.exp_le_exp.mpr ?_)
  have hcosh : Real.cosh u - 1 ≤ u ^ 2 :=
    cosh_sub_one_le_sq (le_min zero_le_one (by positivity)) (min_le_left _ _)
  have hstep : -u * |(k : ℝ)| + s * (Real.cosh u - 1) ≤ -u * |(k : ℝ)| + s * u ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hcosh hs.le]
  refine hstep.trans ?_
  by_cases hle : |(k : ℝ)| / (2 * s) ≤ 1
  · have hk2s : |(k : ℝ)| ≤ 2 * s := (div_le_one (by positivity)).mp hle
    have hmin : min ((k : ℝ) ^ 2 / (4 * s)) (|(k : ℝ)| / 2) = (k : ℝ) ^ 2 / (4 * s) :=
      min_eq_left (by rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs (k : ℝ)]
                      nlinarith [abs_nonneg (k : ℝ)])
    rw [show u = |(k : ℝ)| / (2 * s) from min_eq_right hle, hmin]
    have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
    have hne : (4 * s : ℝ) ≠ 0 := by positivity
    apply le_of_eq; field_simp; nlinarith [hsq]
  · push Not at hle
    have hk2s : 2 * s ≤ |(k : ℝ)| := (one_le_div (by positivity)).mp hle.le
    have hmin : min ((k : ℝ) ^ 2 / (4 * s)) (|(k : ℝ)| / 2) = |(k : ℝ)| / 2 :=
      min_eq_right (by rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs (k : ℝ)]
                       nlinarith [abs_nonneg (k : ℝ)])
    rw [show u = 1 from min_eq_left hle.le, hmin]; linarith

/-- Small-time exponential decay bound on `d`-dimensional products of `contSrw1D`: for `[NeZero d]`,
`0 < s`, and `x : Fin d → ℤ`, writing `rSq = ∑ j : Fin d, (x j : ℝ) ^ 2`,
`∏ j : Fin d, contSrw1D s (x j) ≤ exp (-min (rSq / (4 * d * s)) (sqrt (rSq / d) / 2))`. -/
theorem contSrw_prod_le_exp {d : ℕ} [NeZero d] {s : ℝ} (hs : 0 < s) (x : Fin d → ℤ) :
    ∏ j : Fin d, contSrw1D s (x j) ≤
      Real.exp (-min ((∑ j : Fin d, (x j : ℝ) ^ 2) / (4 * (d : ℝ) * s))
        (Real.sqrt ((∑ j : Fin d, (x j : ℝ) ^ 2) / (d : ℝ)) / 2)) := by
  set rSq : ℝ := ∑ j : Fin d, (x j : ℝ) ^ 2
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin d ↦ (x j : ℝ) ^ 2) ⟨0, Finset.mem_univ 0⟩
  have hprod_le : ∏ j : Fin d, contSrw1D s (x j) ≤ contSrw1D s (x j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    exact mul_le_of_le_one_right (contSrw1D_nonneg hs.le (x j₀))
      (prod_le_one_of_nonneg_of_le_one (fun j _ ↦ contSrw1D_nonneg hs.le (x j))
        (fun j _ ↦ contSrw1D_le_one hs.le (x j)))
  refine hprod_le.trans ((contSrw1D_le_exp_neg_min hs (x j₀)).trans (Real.exp_le_exp.mpr ?_))
  rw [neg_le_neg_iff]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsum_le : rSq ≤ (d : ℝ) * (x j₀ : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ hj₀_max j (Finset.mem_univ j)).trans_eq (by simp)
  have hdiv_le : rSq / (d : ℝ) ≤ (x j₀ : ℝ) ^ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
  refine min_le_min ?_ (div_le_div_of_nonneg_right
    ((Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq_eq_abs (x j₀ : ℝ))) (by norm_num))
  rw [show rSq / (4 * (d : ℝ) * s) = (rSq / (d : ℝ)) / (4 * s) by field_simp]
  exact div_le_div_of_nonneg_right hdiv_le (by positivity)

end ChernoffBounds

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete zero-time witness at the origin: `contSrw1D 0 0 = 1`. -/
theorem contSrw1D_zero_zero : contSrw1D 0 0 = 1 := by simp

/-- Concrete zero-time witness away from the origin: `contSrw1D 0 1 = 0`. -/
theorem contSrw1D_zero_one : contSrw1D 0 1 = 0 := by simp

/-- Concrete positive-time witness: `0 < contSrw1D 1 0`. -/
theorem contSrw1D_one_zero_pos : 0 < contSrw1D 1 0 := contSrw1D_pos zero_lt_one 0

/-- Concrete Green-function lower bound at the origin for `3 ≤ d`: `1 ≤ latticeGreen d 0`. -/
theorem one_le_latticeGreen_zero {d : ℕ} (hd : 3 ≤ d) : 1 ≤ latticeGreen d 0 := by
  rw [latticeGreen_def, ← show ((latticeWalk d ^ 0) 0).real {0} = 1 by
    rw [latticeWalk_pow_zero_real_singleton]; simp]
  exact (summable_latticeWalk_pow_real hd 0).le_tsum 0 fun _ _ ↦ measureReal_nonneg

end TauCeti.Probability
