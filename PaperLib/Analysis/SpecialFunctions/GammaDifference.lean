module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Complex Gamma Difference Ratios, qKZ Kernels, and Lattice Summability

This module develops the finite-difference, reflection, asymptotic, and multidimensional lattice
summability theory for ratios of Euler's complex Gamma function along integer shifts:

1. **Integer-shift ratios and Euler reflection**: finite-product formulas for
   `Complex.Gamma (a + n) / Complex.Gamma (b + n)` over `n : ℕ` and `n : ℤ`, together with the
   negative-shift reflection identity
   `Γ(a - n) / Γ(b - n) = (sin (π * b) / sin (π * a)) * (Γ(1 - b + n) / Γ(1 - a + n))`.
2. **Elementary polynomial growth/decay bounds along `ℤ`**: an elementary proof via
   `Real.add_one_le_exp` and logarithmic/rational telescoping that
   `‖Γ(a + n) / Γ(b + n)‖ ≤ C * (1 + |n|) ^ (a.re - b.re)` uniformly for `n : ℤ`.
3. **Shifted Gamma ratios and qKZ difference kernels**: `Complex.gammaShiftRatio` and
   `Complex.qkzKernel`, unit-step shift equations, exact telescoping factor cancellations, and
   polynomial bounds along `ℤ`.
4. **Multidimensional `ℤ`-lattice summability**: `Real.summable_one_add_abs_int_rpow`,
   `Summable.pi_fin_prod` / `Summable.pi_fin_int_prod`, and `Complex.summable_qkzLattice_of_bound`.

## Main declarations

* `Complex.Gamma_add_natCast`, `Complex.Gamma_add_natCast_div`, `Complex.Gamma_sub_natCast_eq_prod`,
  `Complex.Gamma_sub_natCast_div`, `Complex.Gamma_add_int_div`,
  `Complex.Gamma_sub_natCast_div_eq_sin_div_mul`: integer-shift formulas and Euler reflection.
* `Complex.norm_Gamma_add_natCast_div_le`, `Complex.norm_Gamma_add_int_div_le`: elementary
  polynomial growth/decay bounds for Gamma ratios along `ℕ` and `ℤ`.
* `Complex.gammaShiftRatio`, `Complex.gammaShiftRatio_def`, `Complex.gammaShiftRatio_zero_left`,
  `Complex.gammaShiftRatio_add_one`, `Complex.gammaShiftRatio_sub_one`,
  `Complex.norm_gammaShiftRatio_add_int_le`: shifted Gamma ratio API and `ℤ`-asymptotic bound.
* `Complex.qkzKernel`, `Complex.qkzKernel_def`, `Complex.qkzKernel_zero_left`,
  `Complex.qkzKernel_ne_zero`, `Complex.qkzKernel_add_one`, `Complex.qkzKernel_sub_one`,
  `Complex.qkzKernel_sub_one_factor`, `Complex.qkzKernel_sub_one_div_mul`,
  `Complex.qkzKernel_add_one_factor`, `Complex.qkzKernel_add_one_div_mul`,
  `Complex.norm_qkzKernel_add_int_le`: qKZ difference kernel, recurrences, telescoping, and bound.
* `Real.summable_one_add_abs_int_rpow`, `Summable.pi_fin_prod`, `Summable.pi_fin_int_prod`,
  `Complex.summable_norm_qkzLattice_of_bound`, `Complex.summable_qkzLattice_of_bound`:
  one-dimensional and multidimensional `ℤ`-lattice summability theorems.
* `Complex.gammaShiftRatio_three_one`, `Complex.qkzKernel_two_one`,
  `Complex.summable_qkzLattice_witness`: concrete evaluations and non-vacuity witnesses.

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset

namespace Complex

/-! ### Integer-shift ratios and reflection identities -/

/-- Forward natural-number shift formula for `Complex.Gamma`. -/
theorem Gamma_add_natCast {a : ℂ} {n : ℕ} (ha : ∀ k < n, a + k ≠ 0) :
    Gamma (a + n) = (∏ k ∈ Finset.range n, (a + k)) * Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : ∀ k < n, a + k ≠ 0 := fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (ha n (Nat.lt_succ_self n)), ih ha',
      Finset.prod_range_succ]
    ring

/-- Ratio of forward natural-number shifts of `Complex.Gamma`. -/
theorem Gamma_add_natCast_div {a b : ℂ} {n : ℕ}
    (ha : ∀ k < n, a + k ≠ 0) (hb : ∀ k < n, b + k ≠ 0) :
    Gamma (a + n) / Gamma (b + n) =
      (∏ k ∈ Finset.range n, (a + k) / (b + k)) * (Gamma a / Gamma b) := by
  rw [Gamma_add_natCast ha, Gamma_add_natCast hb, Finset.prod_div_distrib, mul_div_mul_comm]

/-- Backward natural-number shift formula for `Complex.Gamma`. -/
theorem Gamma_sub_natCast_eq_prod {a : ℂ} {n : ℕ} (ha : ∀ k < n, a - ((k : ℂ) + 1) ≠ 0) :
    Gamma (a - n) = (∏ k ∈ Finset.range n, (a - ((k : ℂ) + 1))⁻¹) * Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : ∀ k < n, a - ((k : ℂ) + 1) ≠ 0 := fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)
    have han : a - ((n : ℂ) + 1) ≠ 0 := ha n (Nat.lt_succ_self n)
    have hstep : Gamma (a - n) = (a - ((n : ℂ) + 1)) * Gamma (a - (n + 1 : ℕ)) := by
      have heq : a - (n : ℂ) = (a - (n + 1 : ℕ)) + 1 := by push_cast; ring
      have hne : a - ((n + 1 : ℕ) : ℂ) ≠ 0 := by push_cast; exact han
      rw [heq, Gamma_add_one _ hne]; push_cast; rfl
    have hinv : Gamma (a - (n + 1 : ℕ)) = (a - ((n : ℂ) + 1))⁻¹ * Gamma (a - n) := by
      rw [hstep, inv_mul_cancel_left₀ han]
    rw [hinv, ih ha', Finset.prod_range_succ]
    ring

/-- Ratio of backward natural-number shifts of `Complex.Gamma`. -/
theorem Gamma_sub_natCast_div {a b : ℂ} {n : ℕ}
    (ha : ∀ k < n, a - ((k : ℂ) + 1) ≠ 0) (hb : ∀ k < n, b - ((k : ℂ) + 1) ≠ 0) :
    Gamma (a - n) / Gamma (b - n) =
      (∏ k ∈ Finset.range n, (b - ((k : ℂ) + 1)) / (a - ((k : ℂ) + 1))) * (Gamma a / Gamma b) := by
  rw [Gamma_sub_natCast_eq_prod ha, Gamma_sub_natCast_eq_prod hb, mul_div_mul_comm,
    ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [div_inv_eq_mul, inv_mul_eq_div]

/-- General integer-shift ratio formula for `Complex.Gamma` away from poles. -/
theorem Gamma_add_int_div {a b : ℂ} {n : ℤ}
    (ha : ∀ k : ℤ, min 0 n ≤ k → k < max 0 n → a + k ≠ 0)
    (hb : ∀ k : ℤ, min 0 n ≤ k → k < max 0 n → b + k ≠ 0) :
    Gamma (a + n) / Gamma (b + n) =
      (∏ k ∈ Finset.Ico (0 : ℤ) n, (a + k) / (b + k)) *
        (∏ k ∈ Finset.Ico n (0 : ℤ), (b + k) / (a + k)) * (Gamma a / Gamma b) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    have hha : ∀ k < n, a + k ≠ 0 := fun k hk ↦ by
      simpa only [Int.cast_natCast] using ha (k : ℤ) (by omega) (by omega)
    have hhb : ∀ k < n, b + k ≠ 0 := fun k hk ↦ by
      simpa only [Int.cast_natCast] using hb (k : ℤ) (by omega) (by omega)
    have hprod : ∏ k ∈ Finset.Ico (0 : ℤ) n, (a + k) / (b + k) =
        ∏ k ∈ Finset.range n, (a + k) / (b + k) := by
      refine Finset.prod_nbij' (fun k ↦ k.toNat) (fun k ↦ (k : ℤ))
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; simp [Finset.mem_range]; omega)
        (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp [Finset.mem_Ico]; omega)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; omega)
        (fun k _ ↦ by simp) fun k hk ↦ by
          simp only [Finset.mem_Ico] at hk
          rw [show ((k.toNat : ℕ) : ℂ) = k by exact_mod_cast (by omega : (k.toNat : ℤ) = k)]
    have heq_empty : Finset.Ico (n : ℤ) 0 = ∅ := Finset.Ico_eq_empty_of_le (Int.natCast_nonneg n)
    rw [heq_empty, Finset.prod_empty, mul_one, hprod]
    simpa only [Int.cast_natCast] using Gamma_add_natCast_div hha hhb
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    subst hm
    have hha : ∀ k < m, a - ((k : ℂ) + 1) ≠ 0 := fun k hk ↦ by
      have hk' := ha (-(k + 1 : ℕ)) (by omega) (by omega)
      push_cast at hk'
      simpa [sub_eq_add_neg, add_assoc] using hk'
    have hhb : ∀ k < m, b - ((k : ℂ) + 1) ≠ 0 := fun k hk ↦ by
      have hk' := hb (-(k + 1 : ℕ)) (by omega) (by omega)
      push_cast at hk'
      simpa [sub_eq_add_neg, add_assoc] using hk'
    have hprod : ∏ k ∈ Finset.Ico (-(m : ℤ)) 0, (b + k) / (a + k) =
        ∏ k ∈ Finset.range m, (b - ((k : ℂ) + 1)) / (a - ((k : ℂ) + 1)) := by
      refine Finset.prod_nbij' (fun k ↦ (-k - 1).toNat) (fun k ↦ -((k + 1 : ℕ) : ℤ))
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; simp [Finset.mem_range]; omega)
        (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp [Finset.mem_Ico]; omega)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; omega)
        (fun k _ ↦ by simp) fun k hk ↦ by
          simp only [Finset.mem_Ico] at hk
          have hc_eq : -(((-k - 1).toNat : ℂ) + 1) = (k : ℂ) := by
            exact_mod_cast (by omega : -((((-k - 1).toNat : ℕ) : ℤ) + 1) = k)
          rw [sub_eq_add_neg b, sub_eq_add_neg a, hc_eq]
    have heq_empty : Finset.Ico (0 : ℤ) (-(m : ℤ)) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [heq_empty, Finset.prod_empty, one_mul, hprod]
    simpa [Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] using
      Gamma_sub_natCast_div hha hhb

private lemma sin_sub_natCast_mul_pi (z : ℂ) (n : ℕ) :
    Complex.sin (z - (n : ℂ) * Real.pi) = (-1 : ℂ) ^ n * Complex.sin z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : z - ((n + 1 : ℕ) : ℂ) * Real.pi = (z - (n : ℂ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [heq, Complex.sin_sub_pi, ih, pow_succ']
    ring

private lemma Gamma_one_sub_add_natCast_ne_zero {a : ℂ}
    (ha : Complex.sin ((Real.pi : ℂ) * a) ≠ 0) (n : ℕ) :
    Gamma (1 - a + n) ≠ 0 := by
  refine Gamma_ne_zero fun m hm ↦ ha ?_
  have ha_eq : a = ((1 + n + m : ℕ) : ℂ) := by push_cast; linear_combination -hm
  rw [ha_eq, mul_comm]
  exact_mod_cast Complex.sin_nat_mul_pi (1 + n + m)

/-- **Reflection identity for negative integer shifts of Gamma ratios**: whenever
`sin (π * a) ≠ 0` and `sin (π * b) ≠ 0`, for every `n : ℕ`,
`Γ(a - n) / Γ(b - n) = (sin (π * b) / sin (π * a)) * (Γ(1 - b + n) / Γ(1 - a + n))`. -/
theorem Gamma_sub_natCast_div_eq_sin_div_mul {a b : ℂ}
    (ha : Complex.sin ((Real.pi : ℂ) * a) ≠ 0)
    (hb : Complex.sin ((Real.pi : ℂ) * b) ≠ 0) (n : ℕ) :
    Gamma (a - (n : ℕ)) / Gamma (b - (n : ℕ)) =
      (Complex.sin ((Real.pi : ℂ) * b) / Complex.sin ((Real.pi : ℂ) * a)) *
        (Gamma (1 - b + n) / Gamma (1 - a + n)) := by
  have hGa : Gamma (1 - a + n) ≠ 0 := Gamma_one_sub_add_natCast_ne_zero ha n
  have hGb : Gamma (1 - b + n) ≠ 0 := Gamma_one_sub_add_natCast_ne_zero hb n
  have hsin : ∀ z : ℂ, Complex.sin ((Real.pi : ℂ) * (z - n)) =
      (-1 : ℂ) ^ n * Complex.sin ((Real.pi : ℂ) * z) := fun z ↦ by
    rw [mul_sub, mul_comm (Real.pi : ℂ) (n : ℂ), sin_sub_natCast_mul_pi]
  have href : ∀ z : ℂ, Gamma (1 - z + n) ≠ 0 → Gamma (z - (n : ℕ)) =
      (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * (z - n)) * Gamma (1 - z + n)) := fun z hG ↦ by
    have h1 := Gamma_mul_Gamma_one_sub (z - (n : ℂ))
    rw [show 1 - (z - (n : ℂ)) = 1 - z + n by ring] at h1
    rw [eq_div_of_mul_eq hG h1, div_div]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow_ne : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [href a hGa, href b hGb, hsin a, hsin b]
  field_simp [hpi_ne, hpow_ne, ha, hb, hGa, hGb]

/-! ### Elementary polynomial growth/decay bounds along `ℤ` -/

private lemma sum_Ico_sub_pred (f : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ico K n, (f k - f (k - 1)) = f (n - 1) - f (K - 1) := by
  induction n, hKn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih, Nat.add_sub_cancel]; ring

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ico K n, (f (k + 1) - f k) = f n - f K := by
  induction n, hKn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

private lemma sum_Ico_inv_le {K n : ℕ} (hK : 2 ≤ K) (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ico K n, ((k : ℝ))⁻¹ ≤
      Real.log (1 + (n : ℝ)) - Real.log ((K - 1 : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ico K n,
      ((k : ℝ))⁻¹ ≤ Real.log k - Real.log ((k - 1 : ℕ) : ℝ) := fun k hk ↦ by
    have hk2 : 2 ≤ k := hK.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hkm1_pos hk_pos)
    rw [Real.log_div hkm1_pos.ne' hk_pos.ne', hcast] at hlog
    have hsub : ((k : ℝ) - 1) / k - 1 = -((k : ℝ)⁻¹) := by field_simp [hk_pos.ne']; ring
    rw [hcast]; linarith
  have hsum := (Finset.sum_le_sum hterm).trans_eq
    (sum_Ico_sub_pred (fun k ↦ Real.log (k : ℝ)) hKn)
  have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (1 + (n : ℝ)) := by
    refine Real.log_le_log (by exact_mod_cast (show 1 ≤ n - 1 by omega)) ?_
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith
  linarith

private lemma log_sub_log_le_sum_Ico_inv {K n : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    Real.log (1 + (n : ℝ)) - Real.log (2 * (K : ℝ)) ≤
      ∑ k ∈ Finset.Ico K n, ((k : ℝ))⁻¹ := by
  have hterm : ∀ k ∈ Finset.Ico K n,
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log k ≤ ((k : ℝ))⁻¹ := fun k hk ↦ by
    have hk1 : 1 ≤ k := hK.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hsub : ((k + 1 : ℕ) : ℝ) / k - 1 = ((k : ℝ))⁻¹ := by
      push_cast; field_simp [hk_pos.ne']; ring
    linarith
  have hsum : Real.log (n : ℝ) - Real.log (K : ℝ) ≤ ∑ k ∈ Finset.Ico K n, ((k : ℝ))⁻¹ :=
    (sum_Ico_succ_sub (fun k ↦ Real.log (k : ℝ)) hKn).symm.trans_le (Finset.sum_le_sum hterm)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hK.trans hKn
  have hK_pos : (0 : ℝ) < K := by positivity
  have h1n : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hK.trans hKn
    linarith
  have hlog1 : Real.log (1 + (n : ℝ)) ≤ Real.log 2 + Real.log n :=
    (Real.log_le_log (by positivity) h1n).trans_eq (Real.log_mul two_ne_zero hn_pos.ne')
  have hlog2 : Real.log (2 * (K : ℝ)) = Real.log 2 + Real.log K :=
    Real.log_mul two_ne_zero hK_pos.ne'
  linarith

private lemma sum_Ico_one_div_sq_le {K n : ℕ} (hK : 2 ≤ K) (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ico K n, 1 / (k : ℝ) ^ 2 ≤ 1 / ((K - 1 : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ico K n,
      1 / (k : ℝ) ^ 2 ≤ (-1 / (k : ℝ)) - (-1 / ((k - 1 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk2 : 2 ≤ k := hK.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hkm1' : (k : ℝ) - 1 ≠ 0 := by linarith
    have heq : (-1 / (k : ℝ)) - (-1 / ((k - 1 : ℕ) : ℝ)) = 1 / (((k : ℝ) - 1) * k) := by
      rw [hcast]; field_simp [hk_pos.ne', hkm1']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hk_pos) (by nlinarith)
  have hsum := (Finset.sum_le_sum hterm).trans_eq (sum_Ico_sub_pred (fun k ↦ -1 / (k : ℝ)) hKn)
  have hnonneg : 0 ≤ 1 / ((n - 1 : ℕ) : ℝ) := by positivity
  rw [neg_div, neg_div] at hsum
  linarith

private lemma norm_add_natCast_sq (z : ℂ) (k : ℕ) :
    ‖z + (k : ℂ)‖ ^ 2 = (k : ℝ) ^ 2 + 2 * z.re * k + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]; ring

private lemma norm_shift_ratio_sq_le {a b : ℂ} {k : ℕ} (hk2 : 2 ≤ k) (hbk : 2 * ‖b‖ < (k : ℝ)) :
    let d := a.re - b.re
    let A := |‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re| + 2 * |d| * ‖b‖ ^ 2
    ‖(a + k) / (b + k)‖ ^ 2 ≤ Real.exp (2 * d / (k : ℝ) + 4 * A / (k : ℝ) ^ 2) := by
  intro d A
  have hk_pos : (0 : ℝ) < k := by positivity
  have hbk_lower : (k : ℝ) / 2 ≤ ‖b + k‖ := by
    have h1 := norm_sub_norm_le (k : ℂ) (-b)
    rw [sub_neg_eq_add, Complex.norm_natCast, norm_neg, add_comm] at h1
    linarith
  have hbk_pos : 0 < ‖b + k‖ := by linarith
  have hdiff : ‖(a + k) / (b + k)‖ ^ 2 - (1 + 2 * d / k) =
      ((‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k - 2 * d * ‖b‖ ^ 2) / ((k : ℝ) * ‖b + k‖ ^ 2) := by
    have h1 : 1 + 2 * d / (k : ℝ) = ((k : ℝ) + 2 * d) / k := by rw [add_div, div_self hk_pos.ne']
    rw [norm_div, div_pow, h1, div_sub_div _ _ (sq_pos_of_pos hbk_pos).ne' hk_pos.ne',
      mul_comm (‖b + (k : ℂ)‖ ^ 2) (k : ℝ), norm_add_natCast_sq, norm_add_natCast_sq]
    congr 1; dsimp only [d]; ring
  have hnum : (‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k - 2 * d * ‖b‖ ^ 2 ≤ A * k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.le_trans (by decide) hk2
    calc (‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k - 2 * d * ‖b‖ ^ 2
        ≤ |(‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k - 2 * d * ‖b‖ ^ 2| := le_abs_self _
      _ ≤ |(‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k| + |2 * d * ‖b‖ ^ 2| := abs_sub _ _
      _ = |‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re| * k + (2 * |d| * ‖b‖ ^ 2) * 1 := by
          simp only [abs_mul, abs_of_pos hk_pos, abs_two, abs_of_nonneg (sq_nonneg ‖b‖), mul_one]
      _ ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re| * k + (2 * |d| * ‖b‖ ^ 2) * k := by gcongr
      _ = A * k := by ring
  have hden : (k : ℝ) ^ 3 / 4 ≤ (k : ℝ) * ‖b + k‖ ^ 2 := by
    calc (k : ℝ) ^ 3 / 4 = (k : ℝ) * ((k : ℝ) / 2) ^ 2 := by ring
      _ ≤ (k : ℝ) * ‖b + k‖ ^ 2 := by gcongr
  have hbound : ‖(a + k) / (b + k)‖ ^ 2 ≤ 1 + (2 * d / k + 4 * A / k ^ 2) := by
    have hA : 0 ≤ A := by positivity
    have hrem : ‖(a + k) / (b + k)‖ ^ 2 - (1 + 2 * d / k) ≤ 4 * A / (k : ℝ) ^ 2 := by
      rw [hdiff]
      calc ((‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re) * k - 2 * d * ‖b‖ ^ 2) / ((k : ℝ) * ‖b + k‖ ^ 2)
          ≤ (A * k) / ((k : ℝ) * ‖b + k‖ ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (A * k) / ((k : ℝ) ^ 3 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 4 * A / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']
    linarith
  exact hbound.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * d / k + 4 * A / k ^ 2))

/-- **Elementary polynomial growth/decay bound along `ℕ`**: if `a + n ≠ 0` and `b + n ≠ 0` for all
`n : ℕ`, then there exists `C > 0` such that `‖Γ(a + n) / Γ(b + n)‖ ≤ C * (1 + n) ^ (a.re - b.re)`
for every `n : ℕ`. -/
theorem norm_Gamma_add_natCast_div_le {a b : ℂ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ n : ℕ, b + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖Gamma (a + n) / Gamma (b + n)‖ ≤ C * (1 + (n : ℝ)) ^ (a.re - b.re) := by
  let K : ℕ := Nat.ceil (2 * ‖b‖) + 2
  have hK2 : 2 ≤ K := Nat.le_add_left 2 _
  have hKb : 2 * ‖b‖ < (K : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0 < 2))
  let d : ℝ := a.re - b.re
  let A : ℝ := |‖a‖ ^ 2 - ‖b‖ ^ 2 - 4 * d * b.re| + 2 * |d| * ‖b‖ ^ 2
  let B : ℝ := max (-2 * d * Real.log ((K - 1 : ℕ) : ℝ)) (-2 * d * Real.log (2 * (K : ℝ)))
  let M : ℝ := B + 4 * A / ((K - 1 : ℕ) : ℝ)
  let C_tail : ℝ := Real.exp (M / 2) * ‖Gamma (a + K) / Gamma (b + K)‖ + 1
  let C_head : ℝ := (∑ n ∈ Finset.range K,
    ‖Gamma (a + (n : ℂ)) / Gamma (b + (n : ℂ))‖ / (1 + (n : ℝ)) ^ d) + 1
  refine ⟨max C_tail C_head, by positivity, fun n ↦ ?_⟩
  have h1n_pos : 0 < 1 + (n : ℝ) := by positivity
  by_cases hnK : n < K
  · have hterm_le : ‖Gamma (a + (n : ℂ)) / Gamma (b + (n : ℂ))‖ / (1 + (n : ℝ)) ^ d ≤ C_head :=
      (Finset.single_le_sum (f := fun j : ℕ ↦
        ‖Gamma (a + (j : ℂ)) / Gamma (b + (j : ℂ))‖ / (1 + (j : ℝ)) ^ d)
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr hnK)).trans
        (by dsimp only [C_head]; linarith)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos h1n_pos d)).mp hterm_le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos h1n_pos d).le)
  · have hKn : K ≤ n := Nat.le_of_not_lt hnK
    have haK : ∀ j < n - K, (a + K) + j ≠ 0 := fun j _ ↦ by
      simpa only [Nat.cast_add, ← add_assoc] using ha (K + j)
    have hbK : ∀ j < n - K, (b + K) + j ≠ 0 := fun j _ ↦ by
      simpa only [Nat.cast_add, ← add_assoc] using hb (K + j)
    have hshift : Gamma (a + n) / Gamma (b + n) =
        (∏ k ∈ Finset.Ico K n, (a + k) / (b + k)) * (Gamma (a + K) / Gamma (b + K)) := by
      have hnk : (n : ℂ) = (K : ℂ) + ((n - K : ℕ) : ℂ) := by
        exact_mod_cast (Nat.add_sub_of_le hKn).symm
      rw [show a + (n : ℂ) = (a + K) + ((n - K : ℕ) : ℂ) by rw [hnk, add_assoc],
        show b + (n : ℂ) = (b + K) + ((n - K : ℕ) : ℂ) by rw [hnk, add_assoc],
        Gamma_add_natCast_div haK hbK, Finset.prod_Ico_eq_prod_range]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
    have hprod_sq : ‖∏ k ∈ Finset.Ico K n, (a + k) / (b + k)‖ ^ 2 ≤
        (Real.exp (M / 2) * (1 + (n : ℝ)) ^ d) ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      have hstep1 : ∏ k ∈ Finset.Ico K n, ‖(a + k) / (b + k)‖ ^ 2 ≤
          ∏ k ∈ Finset.Ico K n, Real.exp (2 * d / (k : ℝ) + 4 * A / (k : ℝ) ^ 2) := by
        gcongr with k hk
        have hkm := Finset.mem_Ico.mp hk
        exact norm_shift_ratio_sq_le (hK2.trans hkm.1)
          (lt_of_lt_of_le hKb (by exact_mod_cast hkm.1))
      have hstep2 : ∏ k ∈ Finset.Ico K n, Real.exp (2 * d / (k : ℝ) + 4 * A / (k : ℝ) ^ 2) =
          Real.exp (2 * d * ∑ k ∈ Finset.Ico K n, ((k : ℝ))⁻¹ +
            4 * A * ∑ k ∈ Finset.Ico K n, 1 / (k : ℝ) ^ 2) := by
        rw [← Real.exp_sum]; congr 1
        simp_rw [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum, one_mul]
      have hd_bound : 2 * d * ∑ k ∈ Finset.Ico K n, ((k : ℝ))⁻¹ ≤
          2 * d * Real.log (1 + (n : ℝ)) + B := by
        rcases le_or_gt 0 d with hd_pos | hd_neg
        · have h1 := mul_le_mul_of_nonneg_left (sum_Ico_inv_le hK2 hKn) (by linarith : 0 ≤ 2 * d)
          linarith [le_max_left (-2 * d * Real.log ((K - 1 : ℕ) : ℝ))
            (-2 * d * Real.log (2 * (K : ℝ)))]
        · have h1 := mul_le_mul_of_nonpos_left
            (log_sub_log_le_sum_Ico_inv (by omega : 1 ≤ K) hKn) (by linarith : 2 * d ≤ 0)
          linarith [le_max_right (-2 * d * Real.log ((K - 1 : ℕ) : ℝ))
            (-2 * d * Real.log (2 * (K : ℝ)))]
      have hA_bound : 4 * A * ∑ k ∈ Finset.Ico K n, 1 / (k : ℝ) ^ 2 ≤
          4 * A / ((K - 1 : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left (sum_Ico_one_div_sq_le hK2 hKn) (by positivity)).trans_eq
          (by ring)
      have hexp_eq : Real.exp (2 * d * Real.log (1 + (n : ℝ)) + M) =
          (Real.exp (M / 2) * (1 + (n : ℝ)) ^ d) ^ 2 := by
        rw [Real.rpow_def_of_pos h1n_pos, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
          ← Real.exp_add]
        congr 1; ring
      exact ((hstep1.trans_eq hstep2).trans (Real.exp_le_exp.mpr
        (by dsimp only [M]; linarith [hd_bound, hA_bound]))).trans_eq hexp_eq
    have hprod_le : ‖∏ k ∈ Finset.Ico K n, (a + k) / (b + k)‖ ≤
        Real.exp (M / 2) * (1 + (n : ℝ)) ^ d :=
      le_of_sq_le_sq hprod_sq (by positivity)
    rw [hshift, norm_mul]
    have h1n_nn : 0 ≤ (1 + (n : ℝ)) ^ d := (Real.rpow_pos_of_pos h1n_pos d).le
    have hct : (Real.exp (M / 2) * (1 + (n : ℝ)) ^ d) * ‖Gamma (a + K) / Gamma (b + K)‖ ≤
        C_tail * (1 + (n : ℝ)) ^ d := by dsimp only [C_tail]; nlinarith
    exact ((mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans hct).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h1n_nn)

private lemma sin_pi_mul_ne_zero_of_forall_int {a : ℂ} (ha : ∀ n : ℤ, a + n ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * a) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hak : a = k :=
    mul_left_cancel₀ hpi (by simpa [mul_comm] using hk : (Real.pi : ℂ) * a = Real.pi * k)
  exact ha (-k) (by rw [hak]; push_cast; ring)

/-- **Elementary polynomial growth/decay bound along `ℤ`**: if `a + n ≠ 0` and `b + n ≠ 0` for all
`n : ℤ`, then there exists `C > 0` such that `‖Γ(a + n) / Γ(b + n)‖ ≤ C * (1 + |n|) ^ (a.re - b.re)`
for every `n : ℤ`. -/
theorem norm_Gamma_add_int_div_le {a b : ℂ}
    (ha : ∀ n : ℤ, a + n ≠ 0) (hb : ∀ n : ℤ, b + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      ‖Gamma (a + n) / Gamma (b + n)‖ ≤ C * (1 + |(n : ℝ)|) ^ (a.re - b.re) := by
  have ha_nat : ∀ n : ℕ, a + n ≠ 0 := fun n ↦ by simpa using ha (n : ℤ)
  have hb_nat : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by simpa using hb (n : ℤ)
  obtain ⟨C₁, hC₁, hpos_bd⟩ := norm_Gamma_add_natCast_div_le ha_nat hb_nat
  have ha1_nat : ∀ n : ℕ, (1 - b) + n ≠ 0 := fun n hn ↦
    hb (-(n + 1 : ℕ)) (by push_cast; linear_combination -hn)
  have hb1_nat : ∀ n : ℕ, (1 - a) + n ≠ 0 := fun n hn ↦
    ha (-(n + 1 : ℕ)) (by push_cast; linear_combination -hn)
  obtain ⟨C₂, hC₂, hneg_bd⟩ := norm_Gamma_add_natCast_div_le ha1_nat hb1_nat
  have hsin_a : Complex.sin ((Real.pi : ℂ) * a) ≠ 0 := sin_pi_mul_ne_zero_of_forall_int ha
  have hsin_b : Complex.sin ((Real.pi : ℂ) * b) ≠ 0 := sin_pi_mul_ne_zero_of_forall_int hb
  let Ksin : ℝ := ‖Complex.sin ((Real.pi : ℂ) * b) / Complex.sin ((Real.pi : ℂ) * a)‖
  refine ⟨max C₁ (Ksin * C₂ + 1), by positivity, fun n ↦ ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    simp only [Int.cast_natCast, Nat.cast_nonneg, abs_of_nonneg]
    exact (hpos_bd n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    subst hm
    have hnat : |((-(m : ℤ) : ℤ) : ℝ)| = (m : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hnat, Int.cast_neg, Int.cast_natCast, show a + -(m : ℂ) = a - (m : ℕ) by ring,
      show b + -(m : ℂ) = b - (m : ℕ) by ring,
      Gamma_sub_natCast_div_eq_sin_div_mul hsin_a hsin_b m, norm_mul]
    have hbd := hneg_bd m
    rw [show (1 - b).re - (1 - a).re = a.re - b.re by simp only [sub_re, one_re]; ring] at hbd
    have hnn : 0 ≤ (1 + (m : ℝ)) ^ (a.re - b.re) := by positivity
    have hstep : Ksin * (C₂ * (1 + (m : ℝ)) ^ (a.re - b.re)) ≤
        (Ksin * C₂ + 1) * (1 + (m : ℝ)) ^ (a.re - b.re) := by nlinarith
    exact ((mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans hstep).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

/-! ### Shifted Gamma ratio and qKZ difference kernel -/

/-- The complex shifted Gamma ratio `Γ(z) / Γ(z - c)`. -/
noncomputable def gammaShiftRatio (z c : ℂ) : ℂ :=
  Gamma z / Gamma (z - c)

/-- Definitional unfolding of `Complex.gammaShiftRatio`. -/
theorem gammaShiftRatio_def (z c : ℂ) :
    gammaShiftRatio z c = Gamma z / Gamma (z - c) := by rfl

/-- At `z = 0`, `Complex.gammaShiftRatio 0 c = 0`. -/
@[simp]
theorem gammaShiftRatio_zero_left (c : ℂ) : gammaShiftRatio 0 c = 0 := by
  simp [gammaShiftRatio_def]

/-- Forward unit-shift equation for `Complex.gammaShiftRatio`. -/
theorem gammaShiftRatio_add_one {z c : ℂ} (hz : z ≠ 0) (hzc : z - c ≠ 0) :
    gammaShiftRatio (z + 1) c = (z / (z - c)) * gammaShiftRatio z c := by
  rw [gammaShiftRatio_def, gammaShiftRatio_def, show z + 1 - c = (z - c) + 1 by ring,
    Gamma_add_one _ hz, Gamma_add_one _ hzc, mul_div_mul_comm]

/-- Backward unit-shift equation for `Complex.gammaShiftRatio`. -/
theorem gammaShiftRatio_sub_one {z c : ℂ} (hz : z - 1 ≠ 0) (hzc : z - 1 - c ≠ 0) :
    gammaShiftRatio (z - 1) c = ((z - 1 - c) / (z - 1)) * gammaShiftRatio z c := by
  have h := gammaShiftRatio_add_one (z := z - 1) (c := c) hz hzc
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, div_mul_div_cancel₀ hz, div_self hzc, one_mul]

/-- Polynomial bound along `ℤ` for `Complex.gammaShiftRatio`. -/
theorem norm_gammaShiftRatio_add_int_le {z c : ℂ}
    (hz : ∀ n : ℤ, z + n ≠ 0) (hzc : ∀ n : ℤ, z - c + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      ‖gammaShiftRatio (z + n) c‖ ≤ C * (1 + |(n : ℝ)|) ^ c.re := by
  obtain ⟨C, hC, hbd⟩ := norm_Gamma_add_int_div_le hz hzc
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hre : z.re - (z - c).re = c.re := by simp [sub_re]
  rw [gammaShiftRatio_def, show z + (n : ℂ) - c = (z - c) + n by ring]
  simpa [hre] using hbd n

/-- The qKZ difference kernel `d * Γ(d - c) / Γ(d + c + 1)`. -/
noncomputable def qkzKernel (d c : ℂ) : ℂ :=
  d * Gamma (d - c) / Gamma (d + c + 1)

/-- Definitional unfolding of `Complex.qkzKernel`. -/
theorem qkzKernel_def (d c : ℂ) :
    qkzKernel d c = d * Gamma (d - c) / Gamma (d + c + 1) := by rfl

/-- At `d = 0`, `Complex.qkzKernel 0 c = 0`. -/
@[simp]
theorem qkzKernel_zero_left (c : ℂ) : qkzKernel 0 c = 0 := by
  simp [qkzKernel_def]

/-- Nonvanishing criterion for `Complex.qkzKernel`. -/
theorem qkzKernel_ne_zero {d c : ℂ} (hd : d ≠ 0)
    (hsub : ∀ m : ℕ, d - c ≠ -(m : ℂ)) (hadd : ∀ m : ℕ, d + c + 1 ≠ -(m : ℂ)) :
    qkzKernel d c ≠ 0 := by
  rw [qkzKernel_def]
  exact div_ne_zero (mul_ne_zero hd (Gamma_ne_zero hsub)) (Gamma_ne_zero hadd)

/-- Forward unit-shift equation for `Complex.qkzKernel`. -/
theorem qkzKernel_add_one {d c : ℂ} (hd : d ≠ 0) (hdc : d - c ≠ 0) (hdcp : d + 1 + c ≠ 0) :
    qkzKernel (d + 1) c = (d + 1) / d * ((d - c) / (d + 1 + c)) * qkzKernel d c := by
  rw [qkzKernel_def, qkzKernel_def, show d + 1 - c = (d - c) + 1 by ring,
    show d + 1 + c + 1 = (d + c + 1) + 1 by ring,
    Gamma_add_one _ hdc, Gamma_add_one _ (by simpa [add_assoc, add_comm 1 c] using hdcp),
    show d + c + 1 = d + 1 + c by ring]
  field_simp [hd, hdcp]

/-- Backward unit-shift equation for `Complex.qkzKernel`. -/
theorem qkzKernel_sub_one {d c : ℂ} (hd : d ≠ 0) (hdc : d - 1 - c ≠ 0) (hdcp : d + c ≠ 0) :
    qkzKernel (d - 1) c = (d - 1) / d * ((d + c) / (d - 1 - c)) * qkzKernel d c := by
  rw [qkzKernel_def, qkzKernel_def]
  have h1 : Gamma (d - c) = (d - 1 - c) * Gamma (d - 1 - c) := by
    simpa [show d - 1 - c + 1 = d - c by ring] using Gamma_add_one (d - 1 - c) hdc
  have h2 : Gamma (d + c + 1) = (d + c) * Gamma (d - 1 + c + 1) := by
    simpa [show d - 1 + c + 1 = d + c by ring] using Gamma_add_one (d + c) hdcp
  rw [h1, h2]
  field_simp [hd, hdc]

/-- Algebraic telescoping factor cancellation for backward unit shifts of `Complex.qkzKernel`. -/
theorem qkzKernel_sub_one_factor {d c : ℂ}
    (hd : d ≠ 0) (hd1 : d - 1 ≠ 0) (hdc : d - 1 - c ≠ 0) :
    (d - 1) / d * ((d + c) / (d - 1 - c)) * ((-d + 1 + c) / (-d + 1)) = (d + c) / d := by
  have hneg1 : -d + 1 ≠ 0 := fun h ↦ hd1 (by linear_combination -h)
  field_simp [hd, hd1, hdc, hneg1]
  ring

/-- Exact backward-shift telescoping identity for `Complex.qkzKernel`. -/
theorem qkzKernel_sub_one_div_mul {d c : ℂ} (hd1 : d - 1 ≠ 0) (hdc : d - 1 - c ≠ 0)
    (hdcp : d + c ≠ 0) (hqkz : qkzKernel d c ≠ 0) :
    qkzKernel (d - 1) c / qkzKernel d c * ((-d + 1 + c) / (-d + 1)) = (d + c) / d := by
  have hd : d ≠ 0 := fun h ↦ hqkz (by rw [h, qkzKernel_zero_left])
  rw [qkzKernel_sub_one hd hdc hdcp, mul_div_cancel_right₀ _ hqkz,
    qkzKernel_sub_one_factor hd hd1 hdc]

/-- Algebraic telescoping factor cancellation for forward unit shifts of `Complex.qkzKernel`. -/
theorem qkzKernel_add_one_factor {d c : ℂ}
    (hd : d ≠ 0) (hd1 : d + 1 ≠ 0) (hdcp : d + 1 + c ≠ 0) :
    (d + 1) / d * ((d - c) / (d + 1 + c)) * ((d + 1 + c) / (d + 1)) = (d - c) / d := by
  field_simp [hd, hd1, hdcp]

/-- Exact forward-shift telescoping identity for `Complex.qkzKernel`. -/
theorem qkzKernel_add_one_div_mul {d c : ℂ} (hd1 : d + 1 ≠ 0) (hdc : d - c ≠ 0)
    (hdcp : d + 1 + c ≠ 0) (hqkz : qkzKernel d c ≠ 0) :
    qkzKernel (d + 1) c / qkzKernel d c * ((d + 1 + c) / (d + 1)) = (d - c) / d := by
  have hd : d ≠ 0 := fun h ↦ hqkz (by rw [h, qkzKernel_zero_left])
  rw [qkzKernel_add_one hd hdc hdcp, mul_div_cancel_right₀ _ hqkz,
    qkzKernel_add_one_factor hd hd1 hdcp]

/-- Polynomial bound along `ℤ` for `Complex.qkzKernel`. -/
theorem norm_qkzKernel_add_int_le {d c : ℂ}
    (hsub : ∀ n : ℤ, d - c + n ≠ 0) (hadd : ∀ n : ℤ, d + c + 1 + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      ‖qkzKernel (d + n) c‖ ≤ C * (1 + |(n : ℝ)|) ^ (-2 * c.re) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_Gamma_add_int_div_le hsub hadd
  refine ⟨(‖d‖ + 1) * C₀, by positivity, fun n ↦ ?_⟩
  have h1n_pos : 0 < 1 + |(n : ℝ)| := by positivity
  have hd_le : ‖d + (n : ℂ)‖ ≤ (‖d‖ + 1) * (1 + |(n : ℝ)|) := by
    have htri := (norm_add_le d (n : ℂ)).trans_eq (by rw [Complex.norm_intCast])
    nlinarith [mul_nonneg (norm_nonneg d) (abs_nonneg (n : ℝ))]
  have hgam := hbd n
  rw [show (d - c).re - (d + c + 1).re = -2 * c.re - 1 by simp [sub_re, add_re, one_re]; ring]
    at hgam
  have hrpow : (1 + |(n : ℝ)|) * (1 + |(n : ℝ)|) ^ (-2 * c.re - 1) =
      (1 + |(n : ℝ)|) ^ (-2 * c.re) := by
    rw [Real.rpow_sub h1n_pos, Real.rpow_one, mul_comm, div_mul_cancel₀ _ h1n_pos.ne']
  rw [qkzKernel_def, show d + (n : ℂ) - c = (d - c) + n by ring,
    show d + (n : ℂ) + c + 1 = (d + c + 1) + n by ring, mul_div_assoc, norm_mul]
  exact (mul_le_mul hd_le hgam (norm_nonneg _) (by positivity)).trans_eq
    (by rw [mul_mul_mul_comm, hrpow])

end Complex

/-! ### Multidimensional `ℤ`-lattice summability -/

namespace Real

/-- For every `δ > 0`, the series `∑' n : ℤ, (1 + |n|) ^ (-1 - δ)` is summable. -/
theorem summable_one_add_abs_int_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 - δ)) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-1 - δ)) := by
    have hp_shift := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + δ))
    refine hp_shift.congr fun n ↦ ?_
    rw [show (1 + (n : ℝ)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  refine Summable.of_nat_of_neg
    (hnat.congr fun n ↦ by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
    (hnat.congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)])

end Real

namespace Summable

/-- Summability of a product of `M` nonnegative summable functions over `Fin M → α`. -/
theorem pi_fin_prod {α : Type*} {M : ℕ} (g : Fin M → α → ℝ)
    (hg_sum : ∀ i : Fin M, Summable (g i)) (hg_nn : ∀ i : Fin M, ∀ x : α, 0 ≤ g i x) :
    Summable (fun l : Fin M → α ↦ ∏ i : Fin M, g i (l i)) := by
  induction M with
  | zero => exact Summable.of_finite
  | succ M ih =>
    have htail : Summable (fun l' : Fin M → α ↦ ∏ j : Fin M, g (Fin.succ j) (l' j)) :=
      ih (fun j ↦ g (Fin.succ j)) (fun j ↦ hg_sum (Fin.succ j)) (fun j ↦ hg_nn (Fin.succ j))
    have hprod : Summable (fun p : α × (Fin M → α) ↦
        g 0 p.1 * ∏ j : Fin M, g (Fin.succ j) (p.2 j)) :=
      Summable.mul_of_nonneg (hg_sum 0) htail (hg_nn 0)
        (fun l' ↦ Finset.prod_nonneg fun j _ ↦ hg_nn (Fin.succ j) (l' j))
    let e : (Fin (M + 1) → α) ≃ α × (Fin M → α) :=
      (Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ α) 0).symm
    refine (Equiv.summable_iff e.symm).mp (hprod.congr fun p ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]
    congr 1

/-- Summability of a product of `M` nonnegative summable functions over `Fin M → ℤ`. -/
theorem pi_fin_int_prod {M : ℕ} (g : Fin M → ℤ → ℝ)
    (hg_sum : ∀ i : Fin M, Summable (g i)) (hg_nn : ∀ i : Fin M, ∀ n : ℤ, 0 ≤ g i n) :
    Summable (fun l : Fin M → ℤ ↦ ∏ i : Fin M, g i (l i)) :=
  pi_fin_prod g hg_sum hg_nn

end Summable

namespace Complex

private lemma prod_Ioi_mul_eq_prod_pow_pred {M : ℕ} (w : Fin M → ℝ) :
    (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, w i * w j) = ∏ i : Fin M, w i ^ (M - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h1 : ∀ i : Fin M, ∏ j ∈ Finset.Ioi i, w j = ∏ j : Fin M, if i < j then w j else 1 :=
    fun i ↦ by rw [← Finset.prod_filter]; congr 1; ext j; simp [Finset.mem_Ioi]
  have h2 : ∀ j : Fin M, ∏ i ∈ Finset.Iio j, w j = ∏ i : Fin M, if i < j then w j else 1 :=
    fun j ↦ by rw [← Finset.prod_filter]; congr 1; ext i; simp [Finset.mem_Iio]
  have hswap : (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, w j) =
      ∏ j : Fin M, w j ^ #(Finset.Iio j) := by
    simp_rw [h1, Finset.prod_comm (f := fun i j : Fin M ↦ if i < j then w j else 1), ← h2,
      Finset.prod_const]
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, Fin.card_Ioi, Fin.card_Iio]; congr 1; omega

/-- Norm summability over `Fin M → ℤ` under qKZ-type polynomial bounds. -/
theorem summable_norm_qkzLattice_of_bound {E : Type*} [NormedAddCommGroup E]
    {N M : ℕ} {c : ℂ} (hc : c.re < 0) (hNM : 2 * (M - 1) < N) (C₀ : ℝ)
    (f : (Fin M → ℤ) → E)
    (hf : ∀ l : Fin M → ℤ,
      ‖f l‖ ≤ C₀ * (∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re))) :
    Summable (fun l ↦ ‖f l‖) := by
  have hc_neg : 0 < -2 * c.re := by linarith
  have hNM_real : 0 < (N : ℝ) - 2 * ((M - 1 : ℕ) : ℝ) := by
    have h1 : ((2 * (M - 1) : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hNM
    push_cast at h1; linarith
  let δ : ℝ := ((N : ℝ) - 2 * ((M - 1 : ℕ) : ℝ)) * (-c.re)
  have hδ : 0 < δ := mul_pos hNM_real (by linarith)
  have hmaj_sum : Summable (fun l : Fin M → ℤ ↦
      C₀ * ∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 - δ)) :=
    (Summable.pi_fin_int_prod (fun _ n ↦ (1 + |(n : ℝ)|) ^ (-1 - δ))
      (fun _ ↦ Real.summable_one_add_abs_int_rpow hδ) (fun _ _ ↦ by positivity)).mul_left C₀
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj_sum
  have hdiff : ∀ i j : Fin M, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re) ≤
      (1 + |(l i : ℝ)|) ^ (-2 * c.re) * (1 + |(l j : ℝ)|) ^ (-2 * c.re) := fun i j ↦ by
    have h1 : 1 + |((l i - l j : ℤ) : ℝ)| ≤ (1 + |(l i : ℝ)|) * (1 + |(l j : ℝ)|) := by
      have htri : |((l i - l j : ℤ) : ℝ)| ≤ |(l i : ℝ)| + |(l j : ℝ)| := by
        rw [Int.cast_sub]; exact abs_sub _ _
      nlinarith [mul_nonneg (abs_nonneg (l i : ℝ)) (abs_nonneg (l j : ℝ))]
    exact (Real.rpow_le_rpow (by positivity) h1 hc_neg.le).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  have hprod_diff :
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) ≤
        ∏ i : Fin M, ((1 + |(l i : ℝ)|) ^ (-2 * c.re)) ^ (M - 1) := by
    rw [← prod_Ioi_mul_eq_prod_pow_pred (fun i ↦ (1 + |(l i : ℝ)|) ^ (-2 * c.re))]
    gcongr with i _ j _; exact hdiff i j
  have hmerge : (∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
      (∏ i : Fin M, ((1 + |(l i : ℝ)|) ^ (-2 * c.re)) ^ (M - 1)) =
      ∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 - δ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 < 1 + |(l i : ℝ)| := by positivity
    rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
    congr 1; dsimp only [δ]; ring
  have hC₀ : 0 ≤ C₀ := by
    by_contra! hlt
    have hpos : 0 < (∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) :=
      mul_pos (Finset.prod_pos fun _ _ ↦ by positivity)
        (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity)
    have hneg : C₀ * (∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hlt hpos
    linarith [hf l, norm_nonneg (f l)]
  exact (hf l).trans ((mul_le_mul_of_nonneg_left hprod_diff (by positivity)).trans_eq
    (by rw [mul_assoc, hmerge]))

/-- Summability over the multidimensional integer lattice `Fin M → ℤ` in any complete normed group
under qKZ-type polynomial decay in each variable and polynomial growth in pairwise differences. -/
theorem summable_qkzLattice_of_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {N M : ℕ} {c : ℂ} (hc : c.re < 0) (hNM : 2 * (M - 1) < N) (C₀ : ℝ)
    (f : (Fin M → ℤ) → E)
    (hf : ∀ l : Fin M → ℤ,
      ‖f l‖ ≤ C₀ * (∏ i : Fin M, (1 + |(l i : ℝ)|) ^ (-1 + (N : ℝ) * c.re)) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re))) :
    Summable f :=
  (summable_norm_qkzLattice_of_bound hc hNM C₀ f hf).of_norm

/-! ### Explicit evaluations and non-vacuity witnesses -/

/-- Explicit evaluation witness for `Complex.gammaShiftRatio`: `gammaShiftRatio 3 1 = 2`. -/
theorem gammaShiftRatio_three_one : gammaShiftRatio 3 1 = 2 := by
  have h3 : Gamma 3 = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  have h2 : Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  rw [gammaShiftRatio_def, show (3 : ℂ) - 1 = 2 by norm_num, h3, h2, div_one]

/-- Explicit evaluation witness for `Complex.qkzKernel`: `qkzKernel 2 1 = 1 / 3`. -/
theorem qkzKernel_two_one : qkzKernel 2 1 = 1 / 3 := by
  have h4 : Gamma 4 = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  rw [qkzKernel_def, show (2 : ℂ) - 1 = 1 by norm_num, show (2 : ℂ) + 1 + 1 = 4 by norm_num,
    Gamma_one, h4]
  norm_num

/-- Intended-domain non-vacuity witness for `Complex.summable_qkzLattice_of_bound` with
`M = 2`, `N = 3`, `c = -1`, and `E = ℂ`. -/
theorem summable_qkzLattice_witness :
    Summable (fun l : Fin 2 → ℤ ↦
      (((∏ i : Fin 2, (1 + |(l i : ℝ)|) ^ (-4 : ℝ)) *
        (1 + |((l 0 - l 1 : ℤ) : ℝ)|) ^ (2 : ℝ) : ℝ) : ℂ)) := by
  refine summable_qkzLattice_of_bound (N := 3) (M := 2) (c := (-1 : ℂ))
    (by simp) (by decide) 1 _ fun l ↦ ?_
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod1 : (∏ i : Fin 2, (1 + |(l i : ℝ)|) ^ (-1 + ((3 : ℕ) : ℝ) * (-1 : ℂ).re)) =
      ∏ i : Fin 2, (1 + |(l i : ℝ)|) ^ (-4 : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_; norm_num
  have hprod2 : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
      (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * (-1 : ℂ).re)) =
      (1 + |((l 0 - l 1 : ℤ) : ℝ)|) ^ (2 : ℝ) := by
    rw [Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
    norm_num
  rw [hprod1, hprod2]

end Complex
