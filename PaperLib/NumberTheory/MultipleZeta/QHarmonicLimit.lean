module

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicSum
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.MultipleZeta.HomogeneousQHarmonic
import PaperLib.NumberTheory.MultipleZeta.CubicQHarmonic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cyclotomic Limits of Multiple $q$-Harmonic Sums

Analytic limiting theory of cyclotomic multiple $q$-harmonic sums
$z_n(\mathbf{s}; e^{2\pi i / n})$ as $n \to \infty$ over $\mathbb{C}$:
* `MultipleZeta.cyclotomicQHarmonicLimit` $\xi(\mathbf{s})$ and basic API;
* asymptotic scalings $\binom{n + j}{k} \frac{k!}{n^k} \to 1$ and
  $n (1 - e^{2\pi i / n}) \to -2\pi i$, yielding uniform bounds on
  $|z_n(\{1\}^r; e^{2\pi i / n})|$ and exact limits for $\{1\}^r$, $\{2\}^r$, and $\{3\}^r$;
* chordal sine lower bound $\bigl|[k]_{e^{2\pi i / n}}\bigr| \ge \frac{2}{\pi} \min(k, n - k)$
  ($1 \le k \le n - 1$) and reciprocal upper bounds;
* shared convergence, reflection, and reversal-shift tools for $q$-harmonic sequences;
* concrete depth-$1$ witnesses $\xi([1]) = -\pi i$, $\xi([2]) = \pi^2 / 3$, and $\xi([3]) = 0$.

## Main declarations

- `MultipleZeta.cyclotomicQHarmonicLimit`, `MultipleZeta.cyclotomicQHarmonicLimit_def`,
  `MultipleZeta.cyclotomicQHarmonicLimit_eq_of_tendsto`,
  `MultipleZeta.cyclotomicQHarmonicLimit_nil`: cyclotomic limiting value $\xi(\mathbf{s})$ and API
- `MultipleZeta.tendsto_ringChoose_add_mul_factorial_div_pow`,
  `MultipleZeta.tendsto_choose_add_mul_factorial_div_pow`,
  `MultipleZeta.tendsto_natCast_mul_one_sub_exp_root`: asymptotic binomial and root scalings
- `MultipleZeta.norm_cyclotomicQHarmonic_replicate_one_le`,
  `MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_one`,
  `MultipleZeta.cyclotomicQHarmonicLimit_replicate_one`,
  `MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_two`,
  `MultipleZeta.cyclotomicQHarmonicLimit_replicate_two`,
  `MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_three`,
  `MultipleZeta.cyclotomicQHarmonicLimit_replicate_three`: homogeneous bounds and exact limits
- `MultipleZeta.norm_qInt_exp_ge`, `MultipleZeta.inv_norm_qInt_exp_le`,
  `MultipleZeta.inv_norm_qInt_exp_le_of_le_half`: chordal sine bounds on cyclotomic $q$-integers
- `MultipleZeta.tendsto_zetaRoot_zpow_div_qInt_pow`, `MultipleZeta.qInt_sub_refl_term`,
  `MultipleZeta.seqHarmonicSum_eq_reverse_shift`: shared convergence and reflection-shift helpers
- `MultipleZeta.cyclotomicQHarmonicLimit_one_witness`,
  `MultipleZeta.cyclotomicQHarmonicLimit_two_witness`,
  `MultipleZeta.cyclotomicQHarmonicLimit_three_witness`: concrete depth-$1$ witnesses

## References

* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section DefinitionsAndAPI

/-- Cyclotomic limiting value
$\xi(\mathbf{s}) = \lim_{n \to \infty} z_n(\mathbf{s}; e^{2\pi i / n}) \in \mathbb{C}$
defined via `Filter.limUnder` along `Filter.atTop`. -/
noncomputable def cyclotomicQHarmonicLimit (s : List ℕ) : ℂ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    cyclotomicQHarmonic n s (Complex.exp (2 * Real.pi * Complex.I / n))

/-- Explicit definition of `MultipleZeta.cyclotomicQHarmonicLimit`. -/
theorem cyclotomicQHarmonicLimit_def (s : List ℕ) :
    cyclotomicQHarmonicLimit s =
      Filter.limUnder Filter.atTop fun n : ℕ ↦
        cyclotomicQHarmonic n s (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  unfold cyclotomicQHarmonicLimit; rfl

/-- If the cyclotomic sequence $z_n(\mathbf{s}; e^{2\pi i / n})$ tends to $L \in \mathbb{C}$,
then `MultipleZeta.cyclotomicQHarmonicLimit` at $\mathbf{s}$ equals $L$. -/
theorem cyclotomicQHarmonicLimit_eq_of_tendsto {s : List ℕ} {L : ℂ}
    (h : Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n s (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds L)) :
    cyclotomicQHarmonicLimit s = L := by
  rw [cyclotomicQHarmonicLimit_def]
  exact h.limUnder_eq

/-- Empty-tuple cyclotomic limit evaluation $\xi(\varnothing) = 1$. -/
@[simp, grind =]
theorem cyclotomicQHarmonicLimit_nil : cyclotomicQHarmonicLimit [] = 1 := by
  rw [cyclotomicQHarmonicLimit_def]
  simp_rw [cyclotomicQHarmonic_nil]
  exact tendsto_const_nhds.limUnder_eq

end DefinitionsAndAPI

section HomogeneousLimits

private lemma tendsto_prod_range_one_add_sub_div (j : ℝ) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (1 + (j - (i : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (1 + (j - (i : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds (∏ _i ∈ Finset.range k, (1 : ℝ))) :=
    tendsto_finsetProd (Finset.range k) fun i _ ↦ by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := j - (i : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [Finset.prod_const_one] using hprod

/-- Asymptotic scaling of integer-shifted binomial coefficients:
$\lim_{n \to \infty} \binom{n + j}{k} \frac{k!}{n^k} = 1$ for every $j \in \mathbb{Z}$ and
$k \in \mathbb{N}$. -/
theorem tendsto_ringChoose_add_mul_factorial_div_pow (j : ℤ) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        ((Ring.choose ((n : ℤ) + j) k : ℤ) : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k)
      Filter.atTop (nhds 1) := by
  refine (tendsto_prod_range_one_add_sub_div (j : ℝ) k).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc : ((Ring.choose ((n : ℤ) + j) k : ℤ) : ℝ) * (k.factorial : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) + (j : ℝ) - (i : ℝ)) := by
    have hz : Ring.choose ((n : ℤ) + j) k * (k.factorial : ℤ) =
        ∏ i ∈ Finset.range k, ((n : ℤ) + j - (i : ℤ)) := by
      have hsm := Ring.descPochhammer_eq_factorial_smul_choose ((n : ℤ) + j) k
      rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range,
        nsmul_eq_mul, mul_comm] at hsm
      exact hsm.symm
    exact_mod_cast hz
  have hnp : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
  rw [hdesc, hnp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hn0]; ring

/-- Asymptotic scaling of natural-shifted binomial coefficients:
$\lim_{n \to \infty} \binom{n + j}{k} \frac{k!}{n^k} = 1$ for every $j, k \in \mathbb{N}$. -/
theorem tendsto_choose_add_mul_factorial_div_pow (j k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        (((n + j).choose k : ℕ) : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k)
      Filter.atTop (nhds 1) := by
  refine (tendsto_ringChoose_add_mul_factorial_div_pow (j : ℤ) k).congr fun n ↦ ?_
  rw [← Nat.cast_add, Ring.choose_natCast]
  simp only [Int.cast_natCast]

private lemma tendsto_ofReal_choose (j k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        (((n + j).choose k : ℕ) : ℂ) * (k.factorial : ℂ) / (n : ℂ) ^ k)
      Filter.atTop (nhds 1) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_choose_add_mul_factorial_div_pow j k)
  rw [Complex.ofReal_one] at h
  exact h.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; rfl

private lemma tendsto_complex_inv_natCast_nhds_zero :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) Filter.atTop (nhds 0) := by
  simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_zero]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- Asymptotic root-of-unity scaling:
$\lim_{n \to \infty} n (1 - e^{2\pi i / n}) = -2\pi i$. -/
theorem tendsto_natCast_mul_one_sub_exp_root :
    Filter.Tendsto (fun n : ℕ ↦
        (n : ℂ) * (1 - Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds (-(2 * Real.pi * Complex.I))) := by
  have hc0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hz_lim : Filter.Tendsto (fun n : ℕ ↦ (2 * Real.pi * Complex.I : ℂ) / n)
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul tendsto_complex_inv_natCast_nhds_zero
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_ne_zero hc0 (Nat.cast_ne_zero.mpr (by omega))
  have hcomp := (tendsto_const_nhds (x := -(2 * Real.pi * Complex.I))).mul
    ((Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp hz_lim)
  rw [Complex.exp_zero, mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hc0, hn0]; ring

/-- Uniform modulus bound for homogeneous weight-$1$ cyclotomic sums: for every $n > 0$ and
$r \in \mathbb{N}$, $\bigl|z_n(\{1\}^r; e^{2\pi i / n})\bigr| \le \frac{(2\pi)^r}{(r + 1)!}$. -/
theorem norm_cyclotomicQHarmonic_replicate_one_le (n r : ℕ) (hn : 0 < n) :
    ‖cyclotomicQHarmonic n (List.replicate r 1) (Complex.exp (2 * Real.pi * Complex.I / n))‖ ≤
      (2 * Real.pi) ^ r / ((r + 1).factorial : ℝ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [cyclotomicQHarmonic_replicate_one hn0 hζ r]
  have hζ_sub : ‖1 - ζ‖ ≤ 2 * Real.pi / n := by
    have harg : (2 * Real.pi * Complex.I / n : ℂ) =
        Complex.I * ((2 * Real.pi / n : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_sub_rev,
      show ζ = Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ)) from
        congrArg Complex.exp harg]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hbinom : (n.choose (r + 1) : ℝ) ≤ (n : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : n.choose (r + 1) * (r + 1).factorial ≤ n ^ (r + 1) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n (r + 1)
    exact_mod_cast hnat
  calc ‖(1 / (n : ℂ)) * ((n.choose (r + 1) : ℕ) : ℂ) * (1 - ζ) ^ r‖
    _ = (1 / (n : ℝ)) * (n.choose (r + 1) : ℝ) * ‖1 - ζ‖ ^ r := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]
    _ ≤ (1 / (n : ℝ)) * ((n : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) *
          (2 * Real.pi / n) ^ r := by
          gcongr
    _ = (2 * Real.pi) ^ r / ((r + 1).factorial : ℝ) := by
          rw [div_pow, pow_succ]; field_simp [hn_pos.ne']

/-- Convergence of homogeneous weight-$1$ cyclotomic sums:
$z_n(\{1\}^r; e^{2\pi i / n}) \to \frac{(-2\pi i)^r}{(r + 1)!}$ as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_replicate_one (r : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate r 1) (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds ((-(2 * Real.pi * Complex.I)) ^ r / ((r + 1).factorial : ℂ))) := by
  have hlim := ((tendsto_const_nhds (x := 1 / ((r + 1).factorial : ℂ))).mul
    (tendsto_ofReal_choose 0 (r + 1))).mul (tendsto_natCast_mul_one_sub_exp_root.pow r)
  rw [mul_one, one_div_mul_eq_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclotomicQHarmonic_replicate_one hn0 hζ r, add_zero, mul_pow, pow_succ]
  field_simp [hn0, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1)) :
    ((r + 1).factorial : ℂ) ≠ 0)]

/-- Exact evaluation $\xi(\{1\}^r) = \frac{(-2\pi i)^r}{(r + 1)!}$. -/
theorem cyclotomicQHarmonicLimit_replicate_one (r : ℕ) :
    cyclotomicQHarmonicLimit (List.replicate r 1) =
      (-(2 * Real.pi * Complex.I)) ^ r / ((r + 1).factorial : ℂ) :=
  cyclotomicQHarmonicLimit_eq_of_tendsto (tendsto_cyclotomicQHarmonic_replicate_one r)

/-- Convergence of homogeneous weight-$2$ cyclotomic sums:
$z_n(\{2\}^r; e^{2\pi i / n}) \to \frac{(2\pi)^{2r}}{(r + 1)(2r + 1)!}$ as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_replicate_two (r : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate r 2) (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop
      (nhds ((2 * (Real.pi : ℂ)) ^ (2 * r) /
        (((r + 1 : ℕ) : ℂ) * ((2 * r + 1).factorial : ℂ)))) := by
  have hlim := ((tendsto_const_nhds (x := (-1 : ℂ) ^ r /
    (((r + 1 : ℕ) : ℂ) * ((2 * r + 1).factorial : ℂ)))).mul
    (tendsto_ofReal_choose r (2 * r + 1))).mul (tendsto_natCast_mul_one_sub_exp_root.pow (2 * r))
  have hpow : (-1 : ℂ) ^ r * (-(2 * Real.pi * Complex.I)) ^ (2 * r) =
      (2 * (Real.pi : ℂ)) ^ (2 * r) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    congr 1; rw [neg_sq, mul_pow, mul_pow, Complex.I_sq]; ring
  rw [mul_one, div_mul_eq_mul_div, hpow] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclotomicQHarmonic_replicate_two hn hζ r]
  push_cast; rw [mul_pow, pow_succ]
  field_simp [hn0, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r + 1 : ℕ) : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r + 1)) :
      ((2 * r + 1).factorial : ℂ) ≠ 0)]

/-- Exact evaluation $\xi(\{2\}^r) = \frac{(2\pi)^{2r}}{(r + 1)(2r + 1)!}$. -/
theorem cyclotomicQHarmonicLimit_replicate_two (r : ℕ) :
    cyclotomicQHarmonicLimit (List.replicate r 2) =
      (2 * (Real.pi : ℂ)) ^ (2 * r) / (((r + 1 : ℕ) : ℂ) * ((2 * r + 1).factorial : ℂ)) :=
  cyclotomicQHarmonicLimit_eq_of_tendsto (tendsto_cyclotomicQHarmonic_replicate_two r)

/-- Convergence of homogeneous weight-$3$ cyclotomic sums:
$z_n(\{3\}^r; e^{2\pi i / n}) \to \frac{1 + (-1)^r}{(r + 1)(3r + 2)!} (-2\pi i)^{3r}$ as
$n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_replicate_three (r : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate r 3) (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop
      (nhds (((1 + (-1 : ℂ) ^ r) / (((r + 1 : ℕ) : ℂ) * ((3 * r + 2).factorial : ℂ))) *
        (-(2 * Real.pi * Complex.I)) ^ (3 * r))) := by
  have hlim := ((tendsto_const_nhds (x := 1 /
      (((r + 1 : ℕ) : ℂ) * ((3 * r + 2).factorial : ℂ)))).mul
    ((tendsto_ofReal_choose (2 * r + 1) (3 * r + 2)).add
      ((tendsto_const_nhds (x := (-1 : ℂ) ^ r)).mul
        (tendsto_ofReal_choose r (3 * r + 2))))).mul
    (tendsto_natCast_mul_one_sub_exp_root.pow (3 * r))
  rw [mul_one, one_div, inv_mul_eq_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclotomicQHarmonic_replicate_three hn hζ r, show n + 2 * r + 1 = n + (2 * r + 1) by omega]
  push_cast
  have hnp : (n : ℂ) ^ (3 * r + 2) = (n : ℂ) ^ 2 * (n : ℂ) ^ (3 * r) := by
    rw [← pow_add, add_comm 2 (3 * r)]
  rw [mul_pow, hnp]
  field_simp [hn0, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r + 1 : ℕ) : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * r + 2)) :
      ((3 * r + 2).factorial : ℂ) ≠ 0)]

/-- Exact evaluation $\xi(\{3\}^r) = \frac{1 + (-1)^r}{(r + 1)(3r + 2)!} (-2\pi i)^{3r}$. -/
theorem cyclotomicQHarmonicLimit_replicate_three (r : ℕ) :
    cyclotomicQHarmonicLimit (List.replicate r 3) =
      ((1 + (-1 : ℂ) ^ r) / (((r + 1 : ℕ) : ℂ) * ((3 * r + 2).factorial : ℂ))) *
        (-(2 * Real.pi * Complex.I)) ^ (3 * r) :=
  cyclotomicQHarmonicLimit_eq_of_tendsto (tendsto_cyclotomicQHarmonic_replicate_three r)

end HomogeneousLimits

section ChordalSineBounds

/-- Chordal sine lower bound on cyclotomic $q$-integers: for $n \ge 2$ and $1 \le k \le n - 1$,
$\frac{2}{\pi} \min(k, n - k) \le \bigl|[k]_{e^{2\pi i / n}}\bigr|$. -/
theorem norm_qInt_exp_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (2 / Real.pi) * (min k (n - k) : ℝ) ≤
      ‖QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) k‖ := by
  have hmin_eq : min (k : ℝ) ((n : ℝ) - (k : ℝ)) = ((min k (n - k) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub (by omega)]
  rw [hmin_eq]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnorm_sub : ∀ r : ℕ, 1 ≤ r → r < n →
      ‖1 - ζ ^ r‖ = 2 * Real.sin (Real.pi * r / n) := fun r hr1 hrn ↦ by
    have harg : (r : ℂ) * (2 * Real.pi * Complex.I / n) =
        Complex.I * ((2 * Real.pi * r / n : ℝ) : ℂ) := by push_cast; ring
    rw [norm_sub_rev,
      show ζ ^ r = Complex.exp (Complex.I * ((2 * Real.pi * r / n : ℝ) : ℂ)) by
        dsimp only [ζ]; rw [← Complex.exp_natCast_mul, harg],
      Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * r / n) / 2 = Real.pi * r / n by ring, Real.norm_of_nonneg]
    have hpi_lt : Real.pi * r / n < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hrn) Real.pi_pos
    exact mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_lt).le
  have h1ζ_le : ‖1 - ζ‖ ≤ 2 * (Real.pi / n) := by
    have h1 := hnorm_sub 1 (by omega) (by omega)
    rw [pow_one, Nat.cast_one, mul_one] at h1
    rw [h1]; gcongr; exact Real.sin_le (div_nonneg Real.pi_pos.le hn_pos.le)
  have hpow := hnorm_sub k hk1 (by omega)
  have hsin_eq : Real.sin (Real.pi * ((min k (n - k) : ℕ) : ℝ) / n) =
      Real.sin (Real.pi * k / n) := by
    by_cases hle : k ≤ n - k
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega : n - k ≤ k), Nat.cast_sub (by omega : k ≤ n),
        show Real.pi * ((n : ℝ) - k) / n = Real.pi - Real.pi * k / n by
          field_simp [hn_pos.ne'], Real.sin_pi_sub]
  have harg_le : Real.pi * ((min k (n - k) : ℕ) : ℝ) / n ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]
    have h2m : (2 : ℝ) * ((min k (n - k) : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : 2 * min k (n - k) ≤ n)
    calc Real.pi * ((min k (n - k) : ℕ) : ℝ) * 2
      _ = Real.pi * (2 * ((min k (n - k) : ℕ) : ℝ)) := by ring
      _ ≤ Real.pi * n := mul_le_mul_of_nonneg_left h2m Real.pi_pos.le
  have hsin_lb : 2 * ((min k (n - k) : ℕ) : ℝ) / n ≤ Real.sin (Real.pi * k / n) := by
    rw [← hsin_eq]
    calc 2 * ((min k (n - k) : ℕ) : ℝ) / n
      _ = (2 / Real.pi) * (Real.pi * ((min k (n - k) : ℕ) : ℝ) / n) := by
            field_simp [Real.pi_pos.ne']
      _ ≤ Real.sin (Real.pi * ((min k (n - k) : ℕ) : ℝ) / n) :=
            Real.mul_le_sin (by positivity) harg_le
  have hmul_eq : ‖1 - ζ‖ * ‖QAnalogue.qInt ζ k‖ = ‖1 - ζ ^ k‖ := by
    rw [← norm_mul, QAnalogue.one_sub_mul_qInt]
  have h2pi_pos : 0 < 2 * (Real.pi / n) := by positivity
  calc (2 / Real.pi) * ((min k (n - k) : ℕ) : ℝ)
    _ = (2 * (2 * ((min k (n - k) : ℕ) : ℝ) / n)) / (2 * (Real.pi / n)) := by
          field_simp [Real.pi_pos.ne', hn_pos.ne']
    _ ≤ (2 * Real.sin (Real.pi * k / n)) / (2 * (Real.pi / n)) := by gcongr
    _ = (‖1 - ζ‖ * ‖QAnalogue.qInt ζ k‖) / (2 * (Real.pi / n)) := by rw [← hpow, ← hmul_eq]
    _ ≤ (2 * (Real.pi / n) * ‖QAnalogue.qInt ζ k‖) / (2 * (Real.pi / n)) := by gcongr
    _ = ‖QAnalogue.qInt ζ k‖ := by field_simp [h2pi_pos.ne']

/-- Reciprocal upper bound on cyclotomic $q$-integers: for $n \ge 2$ and $1 \le k \le n - 1$,
$\bigl|[k]_{e^{2\pi i / n}}\bigr|^{-1} \le \frac{\pi}{2 \min(k, n - k)}$. -/
theorem inv_norm_qInt_exp_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (‖QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) k‖)⁻¹ ≤
      Real.pi / (2 * (min k (n - k) : ℝ)) := by
  have hmin_eq : min (k : ℝ) ((n : ℝ) - (k : ℝ)) = ((min k (n - k) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub (by omega)]
  have hmin_pos : (0 : ℝ) < min (k : ℝ) ((n : ℝ) - (k : ℝ)) := by
    rw [hmin_eq]; exact_mod_cast (by omega : 0 < min k (n - k))
  have hpos : 0 < (2 / Real.pi) * min (k : ℝ) ((n : ℝ) - (k : ℝ)) := by positivity
  calc (‖QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) k‖)⁻¹
    _ ≤ ((2 / Real.pi) * min (k : ℝ) ((n : ℝ) - (k : ℝ)))⁻¹ :=
          inv_anti₀ hpos (norm_qInt_exp_ge hn hk1 hkn)
    _ = Real.pi / (2 * min (k : ℝ) ((n : ℝ) - (k : ℝ))) := by field_simp [Real.pi_pos.ne']

/-- Reciprocal upper bound on cyclotomic $q$-integers in the lower half-range: for $n \ge 2$ and
$1 \le k \le \lfloor n / 2 \rfloor$,
$\bigl|[k]_{e^{2\pi i / n}}\bigr|^{-1} \le \frac{\pi}{2k}$. -/
theorem inv_norm_qInt_exp_le_of_le_half {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) :
    (‖QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) k‖)⁻¹ ≤
      Real.pi / (2 * (k : ℝ)) := by
  have hle := inv_norm_qInt_exp_le hn hk1 (by omega)
  have h2k : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
  have hmin : min (k : ℝ) ((n : ℝ) - (k : ℝ)) = (k : ℝ) := min_eq_left (by linarith)
  rwa [hmin] at hle

end ChordalSineBounds

section SharedAnalysisHelpers

private lemma tendsto_zetaRoot :
    Filter.Tendsto (fun n : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I / n))
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (2 * Real.pi * Complex.I : ℂ) / (n : ℂ))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul tendsto_complex_inv_natCast_nhds_zero
  simpa only [Function.comp_def, Complex.exp_zero] using
    Complex.continuous_exp.continuousAt.tendsto.comp h0

private lemma tendsto_qInt_zetaRoot (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) m)
      Filter.atTop (nhds (m : ℂ)) := by
  induction m with
  | zero => simp [QAnalogue.qInt_zero]
  | succ m ih =>
    simp_rw [QAnalogue.qInt_succ]
    simpa only [Nat.cast_succ, one_pow] using ih.add (tendsto_zetaRoot.pow m)

/-- Pointwise convergence of shifted cyclotomic $q$-harmonic factors: for fixed $m \ge 1$,
$z \in \mathbb{Z}$, and $c \in \mathbb{N}$,
$(e^{2\pi i / n})^z / [m]_{e^{2\pi i / n}}^c \to m^{-c}$ as $n \to \infty$. -/
theorem tendsto_zetaRoot_zpow_div_qInt_pow (m : ℕ) (hm : 1 ≤ m) (z : ℤ) (c : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ z /
          QAnalogue.qInt (Complex.exp (2 * Real.pi * Complex.I / n)) m ^ c)
      Filter.atTop (nhds (1 / (m : ℂ) ^ c)) := by
  have hzpow : Filter.Tendsto (fun n : ℕ ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ z)
      Filter.atTop (nhds 1) := by
    simpa only [one_zpow] using tendsto_zetaRoot.zpow₀ z (Or.inl one_ne_zero)
  exact hzpow.div ((tendsto_qInt_zetaRoot m).pow c)
    (pow_ne_zero c (Nat.cast_ne_zero.mpr (by omega)))

/-- Reflection identity for cyclotomic $q$-harmonic terms at $\zeta_n = e^{2\pi i / n}$
($n \ge 2$, $m \le n$):
$\zeta_n^{(n - m)(c - 1)} / [n - m]_{\zeta_n}^c = (-1)^c \zeta_n^m / [m]_{\zeta_n}^c$. -/
theorem qInt_sub_refl_term {n m c : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    ζ ^ (((n - m : ℕ) : ℤ) * ((c : ℤ) - 1)) / QAnalogue.qInt ζ (n - m) ^ c =
      (-1 : ℂ) ^ c * (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ c) := by
  intro ζ
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  rw [qInt_sub_of_pow_eq_one hζ.pow_eq_one (hζ.ne_one (by omega)) hm]
  have hnum : ζ ^ (((n - m : ℕ) : ℤ) * ((c : ℤ) - 1)) =
      ζ ^ (-(m : ℤ) * (c : ℤ)) * ζ ^ (m : ℤ) := by
    rw [Nat.cast_sub hm, sub_mul, zpow_sub₀ hζ0, zpow_mul, zpow_natCast, hζ.pow_eq_one,
      one_zpow, one_div, ← zpow_neg, neg_mul, ← zpow_add₀ hζ0]
    congr 1; ring
  have hden : (-(ζ ^ (-(m : ℤ))) * QAnalogue.qInt ζ m) ^ c =
      (-1 : ℂ) ^ c * ζ ^ (-(m : ℤ) * (c : ℤ)) * QAnalogue.qInt ζ m ^ c := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← zpow_natCast (ζ ^ (-(m : ℤ))) c, ← zpow_mul]
  rw [hnum, hden]
  by_cases hqm : QAnalogue.qInt ζ m = 0
  · rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · simp [hqm, zero_pow hc0]
  · have hneg_inv : ((-1 : ℂ) ^ c)⁻¹ = (-1 : ℂ) ^ c := by
      rw [inv_eq_iff_eq_inv, ← inv_pow]; simp
    have hzp : ζ ^ (-(m : ℤ) * (c : ℤ)) ≠ 0 := zpow_ne_zero _ hζ0
    have hqpow : QAnalogue.qInt ζ m ^ c ≠ 0 := pow_ne_zero c hqm
    have hneg_pow : (-1 : ℂ) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
    calc (ζ ^ (-(m : ℤ) * (c : ℤ)) * ζ ^ (m : ℤ)) /
          ((-1 : ℂ) ^ c * ζ ^ (-(m : ℤ) * (c : ℤ)) * QAnalogue.qInt ζ m ^ c)
      _ = ((-1 : ℂ) ^ c)⁻¹ * (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ c) := by
            field_simp [hzp, hqpow, hneg_pow]
      _ = (-1 : ℂ) ^ c * (ζ ^ (m : ℤ) / QAnalogue.qInt ζ m ^ c) := by rw [hneg_inv]

/-- Reversal and index-reflection identity for `MultipleZeta.seqHarmonicSum`: if `fs` and `gs`
have equal length and satisfy $f_i(k) = g_i(M + 1 - k)$ for all $1 \le k \le M$, then
$Z_M(f_r, \dots, f_1) = Z_M(g_1, \dots, g_r)$. -/
theorem seqHarmonicSum_eq_reverse_shift {R : Type*} [CommRing R] (M : ℕ)
    (fs gs : List (ℕ → R)) (hlen : fs.length = gs.length)
    (hfg : ∀ (i : Fin fs.length) (k : ℕ),
      1 ≤ k → k ≤ M → fs[i] k = gs[i.cast hlen] (M + 1 - k)) :
    seqHarmonicSum M fs.reverse = seqHarmonicSum M gs := by
  rw [seqHarmonicSum_eq_sum_strictAnti, seqHarmonicSum_eq_sum_strictAnti]
  have hrev_len : fs.reverse.length = fs.length := List.length_reverse
  let eIdx : Fin fs.reverse.length ≃ Fin gs.length :=
    ⟨fun j ↦ (j.cast hrev_len).rev.cast hlen, fun i ↦ (i.cast hlen.symm).rev.cast hrev_len.symm,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  let e : {u : Fin fs.reverse.length → Fin M // StrictAnti u} ≃
      {v : Fin gs.length → Fin M // StrictAnti v} :=
    { toFun := fun u ↦ ⟨fun i ↦ ⟨M - 1 - (u.val (eIdx.symm i) : ℕ), by
          have := (u.val (eIdx.symm i)).isLt; omega⟩,
        fun i₁ i₂ hi ↦ Fin.mk_lt_mk.mpr (by
          have hrev : eIdx.symm i₂ < eIdx.symm i₁ := Fin.rev_lt_rev.mpr hi
          have hu := u.property hrev
          have := (u.val (eIdx.symm i₁)).isLt; have := (u.val (eIdx.symm i₂)).isLt; omega)⟩
      invFun := fun v ↦ ⟨fun j ↦ ⟨M - 1 - (v.val (eIdx j) : ℕ), by
          have := (v.val (eIdx j)).isLt; omega⟩,
        fun j₁ j₂ hj ↦ Fin.mk_lt_mk.mpr (by
          have hrev : eIdx j₂ < eIdx j₁ := Fin.rev_lt_rev.mpr hj
          have hv := v.property hrev
          have := (v.val (eIdx j₁)).isLt; have := (v.val (eIdx j₂)).isLt; omega)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun j ↦ Fin.ext (by
        dsimp only; rw [eIdx.symm_apply_apply]; have := (u.val j).isLt; omega))
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        dsimp only; rw [eIdx.apply_symm_apply]; have := (v.val i).isLt; omega)) }
  refine Fintype.sum_equiv e _ _ fun u ↦ Fintype.prod_equiv eIdx _ _ fun j ↦ ?_
  have hj : (j : ℕ) < fs.length := hrev_len ▸ j.isLt
  have hev : ((e u).val (eIdx j) : ℕ) + 1 = M + 1 - ((u.val j : ℕ) + 1) := by
    change (M - 1 - (u.val (eIdx.symm (eIdx j)) : ℕ)) + 1 = M + 1 - ((u.val j : ℕ) + 1)
    rw [eIdx.symm_apply_apply]; have := (u.val j).isLt; omega
  have heidx_eq : eIdx j = Fin.cast hlen ⟨fs.length - 1 - (j : ℕ), by omega⟩ := by
    ext; simp [eIdx]; omega
  rw [hev, heidx_eq]
  dsimp only [Fin.getElem_fin]
  rw [List.getElem_reverse (h := j.isLt)]
  exact hfg ⟨fs.length - 1 - (j : ℕ), by omega⟩ ((u.val j : ℕ) + 1)
    (Nat.succ_pos _) (u.val j).isLt

end SharedAnalysisHelpers

section Witnesses

/-- Concrete depth-$1$ cyclotomic limit witness: $\xi([1]) = -\pi i$. -/
theorem cyclotomicQHarmonicLimit_one_witness :
    cyclotomicQHarmonicLimit [1] = -(Real.pi * Complex.I) := by
  rw [show ([1] : List ℕ) = List.replicate 1 1 from rfl, cyclotomicQHarmonicLimit_replicate_one 1]
  norm_num [Nat.factorial]; ring

/-- Concrete depth-$1$ cyclotomic limit witness: $\xi([2]) = \pi^2 / 3$. -/
theorem cyclotomicQHarmonicLimit_two_witness :
    cyclotomicQHarmonicLimit [2] = (Real.pi : ℂ) ^ 2 / 3 := by
  rw [show ([2] : List ℕ) = List.replicate 1 2 from rfl, cyclotomicQHarmonicLimit_replicate_two 1]
  norm_num [Nat.factorial]; ring

/-- Concrete depth-$1$ cyclotomic limit witness: $\xi([3]) = 0$. -/
theorem cyclotomicQHarmonicLimit_three_witness :
    cyclotomicQHarmonicLimit [3] = 0 := by
  rw [show ([3] : List ℕ) = List.replicate 1 3 from rfl,
    cyclotomicQHarmonicLimit_replicate_three 1]
  norm_num

end Witnesses

end MultipleZeta
