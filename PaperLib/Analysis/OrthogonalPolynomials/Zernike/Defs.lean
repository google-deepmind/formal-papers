module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Generalized Zernike (Disk) Polynomials and Radial Zernike Polynomials

Defines the generalized two-variable Zernike (disk) polynomials `Complex.zernikePoly γ m n z`,
Wünsche's normalized disk polynomials `Complex.wunscheDiskPoly γ m n z`, and the classical optical
radial Zernike polynomials `Real.radialZernikePoly k ν r`, together with their algebraic and
phase symmetries, `C^∞` smoothness, Gauss hypergeometric `₂F₁` representations (Wünsche and
Dunkl forms via Pfaff's terminating transformation), and global Jacobi polynomial bridges.

## Main declarations

* `Complex.zernikePoly`, `Complex.zernikePoly_def`, `Complex.zernikePoly_zero_zero`,
  `Complex.zernikePoly_zero_right`, `Complex.zernikePoly_zero_left`,
  `Complex.zernikePoly_eq_ascPochhammer_sum`,
  `Complex.zernikePoly_eq_ascPochhammer_sum_of_gt_neg_one`.
* `Complex.wunscheDiskPoly`, `Complex.wunscheDiskPoly_def`, `Complex.wunscheDiskPoly_zero_zero`,
  `Complex.wunscheDiskPoly_one`, `Complex.conj_wunscheDiskPoly`, `Complex.wunscheDiskPoly_conj`,
  `Complex.zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly`,
  `Complex.zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly_of_gt_neg_one`.
* `Real.radialZernikePoly`, `Real.radialZernikePoly_def`, `Real.radialZernikePoly_zero_zero`,
  `Real.radialZernikePoly_eq_jacobiPoly`, `Real.radialZernikePoly_eval_one`.
* `Complex.zernikePoly_apply_zero`, `Complex.conj_zernikePoly`, `Complex.zernikePoly_conj`,
  `Complex.conj_zernikePoly_eq_zernikePoly_conj`, `Complex.zernikePoly_mul_exp_I`,
  `Complex.zernikePoly_of_norm_eq_one`, `Complex.contDiff_zernikePoly`,
  `Complex.continuous_zernikePoly`.
* `Hypergeometric.ordinaryHypergeometric_neg_natCast_pfaff_one_sub`,
  `Complex.zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq`,
  `Complex.zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq_of_gt_neg_one`,
  `Complex.zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq`,
  `Complex.zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_gt_neg_one`.
* `Complex.zernikePoly_eq_jacobiPoly_of_le`, `Complex.zernikePoly_eq_jacobiPoly_of_ge`,
  `Complex.zernikePoly_eq_jacobiPoly_arg`, `Complex.zernikePoly_eq_jacobiPoly_arg_of_le`,
  `Complex.zernikePoly_zero_eq_radialZernikePoly`,
  `Complex.zernikePoly_zero_eq_radialZernikePoly_all`, `Complex.zernikePoly_one_one`.

## References

* A. El Hamyani, A. Ghanmi, A. Intissar, *Generalized Zernike polynomials: Integral
  representation and Cauchy transform*, arXiv:1605.00281 (2016) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat ComplexConjugate ContDiff

/-! ### 1. Private Algebraic and Pochhammer Helpers -/

section Helpers

private lemma ascPochhammer_eval_ne_zero_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 :=
  (ascPochhammer_pos n (γ + 1) (by linarith)).ne'

private lemma ascPochhammer_eval_neg_shift_ne_zero_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ)
    (m n : ℕ) :
    (ascPochhammer ℝ (min m n)).eval (-γ - (m : ℝ) - (n : ℝ)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  have hkm : (k : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m n))
  have hmn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma map_eval_ascPochhammer_real_complex (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast
    rfl

private lemma factorial_mul_choose_eq_ascPochhammer_real (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma choose_nat_eq_factorial_div {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hba : b ≤ a) :
    Ring.choose (a : K) b = (a ! : K) / ((b ! : K) * ((a - b)! : K)) := by
  rw [Ring.choose_natCast]
  have hb : (b ! : K) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
  have hab : ((a - b)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (a - b).factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero hb hab), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma ascPochhammer_eval_one_sub_sub_nat_mul {R : Type*} [CommRing R]
    {j m : ℕ} (hjm : j ≤ m) (w : R) :
    (ascPochhammer R j).eval (1 - w - m) * (ascPochhammer R (m - j)).eval w =
      (-1 : R) ^ j * (ascPochhammer R m).eval w := by
  have h1 := TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub w (Nat.sub_le m j)
  rw [Nat.sub_sub_self hjm, mul_comm, show 1 - (m : R) - w = 1 - w - m by ring] at h1
  exact h1

private lemma ascPochhammer_eval_one_sub_sub_nat_ne_zero {K : Type*} [Field K]
    {j m : ℕ} {w : K} (hjm : j ≤ m) (hw : (ascPochhammer K m).eval w ≠ 0) :
    (ascPochhammer K j).eval (1 - w - m) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_one_sub_sub_nat_mul hjm w).symm ▸
      mul_ne_zero (pow_ne_zero j (by norm_num)) hw)

private lemma complex_conj_mul_self_eq_norm_sq (z : ℂ) :
    conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_sqrt_re_mul_conj_eq_norm (z : ℂ) :
    Real.sqrt (z * conj z).re = ‖z‖ := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

private lemma contDiff_norm_sq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
    ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

end Helpers

/-! ### 2. Pfaff's Terminating `₂F₁(1 - u)` Transformation -/

namespace Hypergeometric

private lemma sum_choose_pfaff_one_sub_poly {R : Type*} [CommRing R]
    (m : ℕ) (b c u : R) :
    ∑ k ∈ range (m + 1), (-1 : R) ^ k * (m.choose k : R) * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * (1 - u) ^ k =
      ∑ j ∈ range (m + 1), (m.choose j : R) * (ascPochhammer R j).eval b *
        (ascPochhammer R (m - j)).eval (c - b) * u ^ j := by
  calc _ = ∑ k ∈ range (m + 1), ∑ j ∈ range (k + 1),
        (m.choose j : R) * ((m - j).choose (k - j) : R) *
        (-1 : R) ^ j * (-1 : R) ^ k * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * u ^ j := by
        refine sum_congr rfl fun k _ ↦ ?_
        have hbin : (1 - u) ^ k =
            ∑ j ∈ range (k + 1), (k.choose j : R) * (-1 : R) ^ j * u ^ j := by
          rw [sub_eq_add_neg, add_comm, add_pow]
          refine sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow, one_pow]; ring
        rw [hbin, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hcomb : (m.choose k : R) * (k.choose j : R) =
            (m.choose j : R) * ((m - j).choose (k - j) : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := m) (k := k) (s := j) hjk)
        calc (-1 : R) ^ k * (m.choose k : R) * (ascPochhammer R k).eval b *
              (ascPochhammer R (m - k)).eval (c + k) * ((k.choose j : R) * (-1 : R) ^ j * u ^ j)
            = ((m.choose k : R) * (k.choose j : R)) *
                ((-1 : R) ^ j * (-1 : R) ^ k * (ascPochhammer R k).eval b *
                  (ascPochhammer R (m - k)).eval (c + k) * u ^ j) := by ring
          _ = _ := by rw [hcomb]; ring
    _ = ∑ j ∈ range (m + 1), ∑ k ∈ Ico j (m + 1),
        (m.choose j : R) * ((m - j).choose (k - j) : R) *
        (-1 : R) ^ j * (-1 : R) ^ k * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * u ^ j := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = _ := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [sum_Ico_eq_sum_range, show m + 1 - j = (m - j) + 1 by omega]
        have hinner := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (m - j) (b + j) (c + j)
        rw [show c + (j : R) - (b + j) = c - b by ring] at hinner
        calc _ = ((m.choose j : R) * (ascPochhammer R j).eval b * u ^ j) *
              ∑ l ∈ range (m - j + 1), (-1 : R) ^ l * ((m - j).choose l : R) *
                (ascPochhammer R l).eval (b + j) *
                (ascPochhammer R (m - j - l)).eval (c + j + l) := by
              rw [mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
              rw [Nat.add_sub_cancel_left, show m - (j + l) = m - j - l by omega, pow_add,
                TauCeti.ascPochhammer_add_eval b j l, Nat.cast_add,
                show c + ((j : R) + l) = c + j + l by ring]
              have h1 : (-1 : R) ^ j * ((-1 : R) ^ j * (-1 : R) ^ l) = (-1 : R) ^ l := by
                rw [← mul_assoc, ← sq, neg_one_pow_sq, one_mul]
              linear_combination ((m.choose j : R) * ((m - j).choose l : R) *
                (ascPochhammer R j).eval b * (ascPochhammer R l).eval (b + j) *
                (ascPochhammer R (m - j - l)).eval (c + j + l) * u ^ j) * h1
          _ = _ := by rw [hinner]; ring

/-- **Pfaff's terminating `1 - u` transformation** for Gauss's hypergeometric series: over any
topological field `K` of characteristic zero, if `(c)_m ≠ 0` and `(c - b)_m ≠ 0`, then
`₂F₁(-m, b; c; 1 - u) = ((c - b)_m / (c)_m) * ₂F₁(-m, b; b - c - m + 1; u)`. -/
theorem ordinaryHypergeometric_neg_natCast_pfaff_one_sub {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (b c u : K)
    (hc : (ascPochhammer K m).eval c ≠ 0)
    (hcb : (ascPochhammer K m).eval (c - b) ≠ 0) :
    ordinaryHypergeometric (-(m : K)) b c (1 - u) =
      ((ascPochhammer K m).eval (c - b) / (ascPochhammer K m).eval c) *
        ordinaryHypergeometric (-(m : K)) b (b - c - (m : K) + 1) u := by
  have htrunc : ∀ (β γ w : K),
      ordinaryHypergeometric (-(m : K)) β γ w =
        ∑ k ∈ range (m + 1), (-1 : K) ^ k * (m.choose k : K) *
          ((ascPochhammer K k).eval β / (ascPochhammer K k).eval γ) * w ^ k := by
    intro β γ w
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := range (m + 1))]
    · refine sum_congr rfl fun k _ ↦ ?_
      have hk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      simp only [smul_eq_mul, TauCeti.ascPochhammer_eval_neg_natCast]
      field_simp [hk]
    · intro k hk
      have hlt : m < k := by rw [mem_range, not_lt] at hk; omega
      simp [ascPochhammer_eval_neg_natCast_of_lt hlt]
  rw [htrunc, htrunc, div_mul_eq_mul_div, eq_div_iff hc, sum_mul]
  calc _ = ∑ k ∈ range (m + 1), (-1 : K) ^ k * (m.choose k : K) *
          (ascPochhammer K k).eval b * (ascPochhammer K (m - k)).eval (c + k) * (1 - u) ^ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hck : (ascPochhammer K k).eval c ≠ 0 :=
          TauCeti.ascPochhammer_eval_ne_zero_of_le hkm hc
        have hsplit : (ascPochhammer K m).eval c =
            (ascPochhammer K k).eval c * (ascPochhammer K (m - k)).eval (c + k) := by
          conv_lhs => rw [← Nat.add_sub_of_le hkm, TauCeti.ascPochhammer_add_eval]
        rw [hsplit]; field_simp [hck]
    _ = ∑ j ∈ range (m + 1), (m.choose j : K) * (ascPochhammer K j).eval b *
          (ascPochhammer K (m - j)).eval (c - b) * u ^ j :=
        sum_choose_pfaff_one_sub_poly m b c u
    _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hden : (ascPochhammer K j).eval (b - c - (m : K) + 1) ≠ 0 := by
          simpa only [show 1 - (c - b) - (m : K) = b - c - (m : K) + 1 by ring] using
            ascPochhammer_eval_one_sub_sub_nat_ne_zero hjm hcb
        have hrel := ascPochhammer_eval_one_sub_sub_nat_mul hjm (c - b)
        rw [show 1 - (c - b) - (m : K) = b - c - (m : K) + 1 by ring] at hrel
        have hcb_eq : (ascPochhammer K m).eval (c - b) =
            (-1 : K) ^ j * ((ascPochhammer K j).eval (b - c - (m : K) + 1) *
              (ascPochhammer K (m - j)).eval (c - b)) := by
          rw [hrel, ← mul_assoc, ← sq, neg_one_pow_sq, one_mul]
        rw [hcb_eq]
        field_simp [hden]; rw [neg_one_pow_sq]; ring

end Hypergeometric

/-! ### 3. Classical Optical Radial Zernike Polynomials -/

namespace Real

/-- The classical optical radial Zernike polynomial $R_k^\nu(r)$ for radial degree `k` and
azimuthal order `ν`, defined by its explicit factorial sum. -/
@[expose] noncomputable def radialZernikePoly (k ν : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ range ((k - ν) / 2 + 1),
    (-1 : ℝ) ^ j * ((k - j)! : ℝ) /
      ((j ! : ℝ) * (((k + ν) / 2 - j)! : ℝ) * (((k - ν) / 2 - j)! : ℝ)) * r ^ (k - 2 * j)

/-- Definitional expansion of `Real.radialZernikePoly`. -/
theorem radialZernikePoly_def (k ν : ℕ) (r : ℝ) :
    radialZernikePoly k ν r =
      ∑ j ∈ range ((k - ν) / 2 + 1),
        (-1 : ℝ) ^ j * ((k - j)! : ℝ) /
          ((j ! : ℝ) * (((k + ν) / 2 - j)! : ℝ) * (((k - ν) / 2 - j)! : ℝ)) *
          r ^ (k - 2 * j) :=
  rfl

@[simp, grind =]
theorem radialZernikePoly_zero_zero (r : ℝ) : radialZernikePoly 0 0 r = 1 := by
  simp [radialZernikePoly_def]

/-- Jacobi polynomial representation of the classical optical radial Zernike polynomial:
for `m ≤ n`, `R_{m+n}^{n-m}(r) = (-1)^m r^{n-m} P_m^{(n-m, 0)}(1 - 2 r^2)`. -/
theorem radialZernikePoly_eq_jacobiPoly {m n : ℕ} (hmn : m ≤ n) (r : ℝ) :
    radialZernikePoly (m + n) (n - m) r =
      (-1 : ℝ) ^ m * r ^ (n - m) *
        (Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval (1 - 2 * r ^ 2) := by
  have hsub : (m + n - (n - m)) / 2 = m := by omega
  have hadd : (m + n + (n - m)) / 2 = n := by omega
  have hjac : (Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval (1 - 2 * r ^ 2) =
      ∑ j ∈ range (m + 1),
        Ring.choose (((n - m : ℕ) : ℝ) + (m : ℝ)) j *
          Ring.choose ((m : ℝ) + ((n - m : ℕ) : ℝ) + 0 + ((m - j : ℕ) : ℝ)) (m - j) *
          (-(r ^ 2)) ^ (m - j) := by
    rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum,
      ← sum_range_reflect _ (m + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [show (2 : ℝ)⁻¹ * (1 - 2 * r ^ 2 - 1) = -(r ^ 2) by ring]
  rw [radialZernikePoly_def, hsub, hadd, hjac, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjn : j ≤ n := hjm.trans hmn
  rw [neg_pow (r ^ 2)]
  have hch1 : Ring.choose (((n - m : ℕ) : ℝ) + (m : ℝ)) j =
      (n ! : ℝ) / ((j ! : ℝ) * ((n - j)! : ℝ)) := by
    rw [show ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hmn]
    exact choose_nat_eq_factorial_div hjn
  have hch2 : Ring.choose ((m : ℝ) + ((n - m : ℕ) : ℝ) + 0 + ((m - j : ℕ) : ℝ)) (m - j) =
      (((m + n - j)! : ℝ) / (((m - j)! : ℝ) * (n ! : ℝ))) := by
    have hnat : ((m : ℝ) + ((n - m : ℕ) : ℝ) + 0 + ((m - j : ℕ) : ℝ)) =
        ((m + n - j : ℕ) : ℝ) := by
      have : m + (n - m) + (m - j) = m + n - j := by omega
      simpa [add_zero] using congrArg (Nat.cast : ℕ → ℝ) this
    rw [hnat, choose_nat_eq_factorial_div (show m - j ≤ m + n - j by omega),
      show m + n - j - (m - j) = n by omega]
  rw [hch1, hch2]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnj_ne : ((n - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hmj_ne : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ j := by
    rw [← pow_add, show m + (m - j) = j + 2 * (m - j) by omega, pow_add, pow_mul]
    norm_num
  have hrpow : r ^ (n - m) * (r ^ 2) ^ (m - j) = r ^ (m + n - 2 * j) := by
    rw [← pow_mul, ← pow_add, show n - m + 2 * (m - j) = m + n - 2 * j by omega]
  calc (-1 : ℝ) ^ j * ((m + n - j)! : ℝ) /
          ((j ! : ℝ) * ((n - j)! : ℝ) * ((m - j)! : ℝ)) * r ^ (m + n - 2 * j)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j)) *
          (((n ! : ℝ) / ((j ! : ℝ) * ((n - j)! : ℝ))) *
            (((m + n - j)! : ℝ) / (((m - j)! : ℝ) * (n ! : ℝ)))) *
          (r ^ (n - m) * (r ^ 2) ^ (m - j)) := by
        rw [hsign, hrpow]
        field_simp [hn_ne, hj_ne, hnj_ne, hmj_ne]
    _ = _ := by ring

@[simp]
theorem radialZernikePoly_eval_one {m n : ℕ} (hmn : m ≤ n) :
    radialZernikePoly (m + n) (n - m) 1 = 1 := by
  rw [radialZernikePoly_eq_jacobiPoly hmn 1, one_pow, mul_one,
    show (1 : ℝ) - 2 * 1 ^ 2 = -1 by norm_num, Polynomial.eval_neg_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, ← sq, neg_one_pow_sq]

end Real

/-! ### 4. Generalized Zernike (Disk) Polynomials and Wünsche Disk Polynomials -/

namespace Complex

/-- The generalized two-variable Zernike (disk) polynomial $\mathcal{Z}_{m,n}^\gamma(z, \bar z)$,
defined pole-freely for all real parameters `γ : ℝ`, bidegrees `m, n : ℕ`, and `z : ℂ`. -/
@[expose] noncomputable def zernikePoly (γ : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ range (min m n + 1),
    ((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) : ℝ) : ℂ) /
      ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
    (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j)

/-- Definitional expansion of `Complex.zernikePoly`. -/
theorem zernikePoly_def (γ : ℝ) (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n z =
      (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ range (min m n + 1),
        ((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) : ℝ) : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
        (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j) :=
  rfl

@[grind =]
theorem zernikePoly_zero_zero (γ : ℝ) (z : ℂ) : zernikePoly γ 0 0 z = 1 := by
  simp [zernikePoly_def]

/-- Evaluation of `Complex.zernikePoly` when the second index is zero:
`Z_{m, 0}^γ(z) = (γ + 1)_m * (conj z)^m`. -/
@[simp]
theorem zernikePoly_zero_right (γ : ℝ) (m : ℕ) (z : ℂ) :
    zernikePoly γ m 0 z = (((ascPochhammer ℝ m).eval (γ + 1) : ℝ) : ℂ) * conj z ^ m := by
  rw [zernikePoly_def, Nat.min_zero, zero_add, range_one, sum_singleton]
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, one_mul,
    Nat.sub_zero, Nat.cast_zero, add_zero, ofReal_one]
  field_simp [hm_ne]

/-- Evaluation of `Complex.zernikePoly` when the first index is zero:
`Z_{0, n}^γ(z) = (γ + 1)_n * z^n`. -/
@[simp]
theorem zernikePoly_zero_left (γ : ℝ) (n : ℕ) (z : ℂ) :
    zernikePoly γ 0 n z = (((ascPochhammer ℝ n).eval (γ + 1) : ℝ) : ℂ) * z ^ n := by
  rw [zernikePoly_def, Nat.zero_min, zero_add, range_one, sum_singleton]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, mul_one, pow_zero, Nat.zero_add,
    Nat.sub_zero, Nat.cast_zero, add_zero, ofReal_one]
  field_simp [hn_ne]

/-- Explicit quotient-sum representation of `Complex.zernikePoly` whenever
`(γ + 1)_{min m n} ≠ 0`. -/
theorem zernikePoly_eq_ascPochhammer_sum {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (min m n)).eval (γ + 1) ≠ 0) (z : ℂ) :
    zernikePoly γ m n z =
      (m ! : ℂ) * (n ! : ℂ) * (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
        ∑ j ∈ range (min m n + 1),
          ((-1 : ℂ) ^ j * (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) /
            ((((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) * (j ! : ℂ))) *
          (conj z ^ (m - j) / ((m - j)! : ℂ)) * (z ^ (n - j) / ((n - j)! : ℂ)) := by
  rw [zernikePoly_def, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hj_mn : j ≤ m + n := hj_min.trans ((Nat.min_le_left m n).trans (Nat.le_add_right m n))
  have hsplit_real : (ascPochhammer ℝ (m + n)).eval (γ + 1) =
      (ascPochhammer ℝ j).eval (γ + 1) * (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hj_mn, TauCeti.ascPochhammer_add_eval]
  have hsplit : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) =
      (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) *
        (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) : ℝ) : ℂ) := by
    exact_mod_cast hsplit_real
  have hpoch_ne : (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (TauCeti.ascPochhammer_eval_ne_zero_of_le hj_min hγ)
  have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmj_ne : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hnj_ne : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  rw [hsplit]
  field_simp [hpoch_ne, hj_ne, hmj_ne, hnj_ne]

/-- Explicit quotient-sum representation of `Complex.zernikePoly` in the integrable weight
regime `-1 < γ`. -/
theorem zernikePoly_eq_ascPochhammer_sum_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ)
    (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n z =
      (m ! : ℂ) * (n ! : ℂ) * (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
        ∑ j ∈ range (min m n + 1),
          ((-1 : ℂ) ^ j * (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) /
            ((((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) * (j ! : ℂ))) *
          (conj z ^ (m - j) / ((m - j)! : ℂ)) * (z ^ (n - j) / ((n - j)! : ℂ)) :=
  zernikePoly_eq_ascPochhammer_sum (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (min m n)) z

/-- Wünsche's disk polynomial $P_{m,n}^\gamma(z, \bar z)$, normalized so that
$P_{m,n}^\gamma(1) = 1$ whenever $(\gamma + 1)_{m+n} \ne 0$, satisfying
$\mathcal{Z}_{m,n}^\gamma(z, \bar z) = (\gamma + 1)_{m+n} \overline{P_{m,n}^\gamma(z, \bar z)}$. -/
@[expose] noncomputable def wunscheDiskPoly (γ : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  conj (zernikePoly γ m n z) / (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ)

/-- Definitional expansion of `Complex.wunscheDiskPoly`. -/
theorem wunscheDiskPoly_def (γ : ℝ) (m n : ℕ) (z : ℂ) :
    wunscheDiskPoly γ m n z =
      conj (zernikePoly γ m n z) / (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem wunscheDiskPoly_zero_zero (γ : ℝ) (z : ℂ) : wunscheDiskPoly γ 0 0 z = 1 := by
  simp [wunscheDiskPoly_def]

/-- Relation
$\mathcal{Z}_{m,n}^\gamma(z, \bar z) = (\gamma + 1)_{m+n} \overline{P_{m,n}^\gamma(z, \bar z)}$
whenever $(\gamma + 1)_{m+n} \ne 0$. -/
theorem zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) (z : ℂ) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
        conj (wunscheDiskPoly γ m n z) := by
  have hne : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hγ
  rw [wunscheDiskPoly_def, map_div₀, conj_conj, conj_ofReal, mul_div_cancel₀ _ hne]

/-- Relation
$\mathcal{Z}_{m,n}^\gamma(z, \bar z) = (\gamma + 1)_{m+n} \overline{P_{m,n}^\gamma(z, \bar z)}$
for `-1 < γ`. -/
theorem zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly_of_gt_neg_one {γ : ℝ}
    (hγ : -1 < γ) (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj (wunscheDiskPoly γ m n z) :=
  zernikePoly_eq_ascPochhammer_mul_conj_wunscheDiskPoly
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (m + n)) z

/-! ### 5. Algebraic, Phase, Boundary, and Smoothness Identities -/

/-- Value of `Complex.zernikePoly` at the origin `z = 0`:
`Z_{m,n}^γ(0) = (-1)^m (γ + m + 1)_m m! δ_{m,n}`. -/
theorem zernikePoly_apply_zero (γ : ℝ) (m n : ℕ) :
    zernikePoly γ m n 0 =
      if m = n then
        (-1 : ℂ) ^ m *
          (((ascPochhammer ℝ m).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) * (m ! : ℂ)
      else 0 := by
  rw [zernikePoly_def]
  simp only [norm_zero, zero_pow two_ne_zero, sub_zero, one_pow, ofReal_one, mul_one, map_zero]
  split_ifs with hmn
  · subst hmn
    rw [min_self, sum_eq_single m]
    · have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [Nat.sub_self, pow_zero, mul_one, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one,
        mul_one, show m + m - m = m by omega, show γ + 1 + (m : ℝ) = γ + (m : ℝ) + 1 by ring]
      field_simp [hm_ne]
    · intro j hj hjm
      have hlt : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjm
      rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
    · intro hm_not
      exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm_not
  · convert mul_zero ((m ! : ℂ) * (n ! : ℂ))
    refine sum_eq_zero fun j hj ↦ ?_
    have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : m - j ≠ 0 ∨ n - j ≠ 0 := by omega
    rcases hne with hmj | hnj
    · rw [zero_pow hmj, mul_zero, zero_mul]
    · rw [zero_pow hnj, mul_zero]

/-- Complex conjugation swaps the bidegree `(m, n)` of `Complex.zernikePoly`. -/
@[simp]
theorem conj_zernikePoly (γ : ℝ) (m n : ℕ) (z : ℂ) :
    conj (zernikePoly γ m n z) = zernikePoly γ n m z := by
  rw [zernikePoly_def, zernikePoly_def, map_mul, map_mul, map_natCast, map_natCast, map_sum,
    mul_comm (m ! : ℂ) (n ! : ℂ), Nat.min_comm m n]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, conj_ofReal, map_natCast, conj_conj]
  rw [Nat.add_comm m n]
  ring

/-- Evaluating `Complex.zernikePoly` at `conj z` swaps the bidegree `(m, n)`. -/
@[simp]
theorem zernikePoly_conj (γ : ℝ) (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n (conj z) = zernikePoly γ n m z := by
  rw [zernikePoly_def, zernikePoly_def, mul_comm (m ! : ℂ) (n ! : ℂ), Nat.min_comm m n]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [norm_conj, conj_conj, Nat.add_comm m n]
  ring

/-- Conjugation symmetry `conj (zernikePoly γ m n z) = zernikePoly γ m n (conj z)`. -/
theorem conj_zernikePoly_eq_zernikePoly_conj (γ : ℝ) (m n : ℕ) (z : ℂ) :
    conj (zernikePoly γ m n z) = zernikePoly γ m n (conj z) := by
  rw [conj_zernikePoly, zernikePoly_conj]

@[simp]
theorem conj_wunscheDiskPoly (γ : ℝ) (m n : ℕ) (z : ℂ) :
    conj (wunscheDiskPoly γ m n z) = wunscheDiskPoly γ n m z := by
  rw [wunscheDiskPoly_def, wunscheDiskPoly_def, map_div₀, conj_conj, conj_ofReal,
    conj_zernikePoly, Nat.add_comm]

@[simp]
theorem wunscheDiskPoly_conj (γ : ℝ) (m n : ℕ) (z : ℂ) :
    wunscheDiskPoly γ m n (conj z) = wunscheDiskPoly γ n m z := by
  rw [wunscheDiskPoly_def, wunscheDiskPoly_def, zernikePoly_conj, conj_zernikePoly, Nat.add_comm]

/-- Phase rotation equivariance of `Complex.zernikePoly`:
`Z_{m,n}^γ(e^{i θ} z) = e^{i (n - m) θ} Z_{m,n}^γ(z)`. -/
theorem zernikePoly_mul_exp_I (γ : ℝ) (m n : ℕ) (θ : ℝ) (z : ℂ) :
    zernikePoly γ m n (Complex.exp ((θ : ℂ) * Complex.I) * z) =
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
        zernikePoly γ m n z := by
  rw [zernikePoly_def, zernikePoly_def, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjm : j ≤ m := hj_min.trans (Nat.min_le_left m n)
  have hjn : j ≤ n := hj_min.trans (Nat.min_le_right m n)
  have hconj_exp : conj (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  rw [map_mul, hconj_exp, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  have hexp : Complex.exp (((m - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) *
      Complex.exp (((n - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hjm, Nat.cast_sub hjn, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  calc _ = Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
          ((m ! : ℂ) * (n ! : ℂ) *
            (((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) : ℝ) : ℂ) /
              ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
            (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j))) := by
          rw [← hexp]; ring
    _ = _ := rfl

/-- Boundary evaluation of `Complex.zernikePoly` on the unit circle `‖z‖ = 1`:
`Z_{m,n}^γ(z) = (γ + 1)_{m+n} * (conj z)^m * z^n`. -/
theorem zernikePoly_of_norm_eq_one (γ : ℝ) (m n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj z ^ m * z ^ n := by
  rw [zernikePoly_def, hz, one_pow, sub_self, sum_eq_single 0]
  · have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, Nat.factorial_zero,
      Nat.cast_one, ofReal_one, mul_one]
    field_simp [hm_ne, hn_ne]
  · intro j _ hj0
    rw [zero_pow hj0, ofReal_zero, mul_zero, zero_mul, zero_mul]
  · simp

/-- Wünsche's normalization `P_{m,n}^γ(1) = 1` whenever `(γ + 1)_{m+n} ≠ 0`. -/
theorem wunscheDiskPoly_one {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) :
    wunscheDiskPoly γ m n 1 = 1 := by
  have hne : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hγ
  rw [wunscheDiskPoly_def, zernikePoly_of_norm_eq_one γ m n norm_one]
  simp only [map_one, one_pow, mul_one, conj_ofReal, div_self hne]

/-- `Complex.zernikePoly γ m n` is real-smooth (`C^∞`) on `ℂ`. -/
theorem contDiff_zernikePoly (γ : ℝ) (m n : ℕ) : ContDiff ℝ ∞ (zernikePoly γ m n) := by
  have hfn : zernikePoly γ m n = fun z : ℂ ↦
      (m ! : ℂ) * (n ! : ℂ) * ∑ j ∈ range (min m n + 1),
        ((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + j) : ℝ) : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
        (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j) :=
    funext (zernikePoly_def γ m n)
  rw [hfn]
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  have hrad : ContDiff ℝ ∞ (fun z : ℂ ↦ (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_norm_sq).pow j)
  have hconj : ContDiff ℝ ∞ (fun z : ℂ ↦ conj z ^ (m - j)) :=
    Complex.conjCLE.contDiff.pow (m - j)
  have hzpow : ContDiff ℝ ∞ (fun z : ℂ ↦ z ^ (n - j)) := contDiff_id.pow (n - j)
  exact ((contDiff_const.mul hrad).mul hconj).mul hzpow

/-- `Complex.zernikePoly γ m n` is continuous on `ℂ`. -/
theorem continuous_zernikePoly (γ : ℝ) (m n : ℕ) : Continuous (zernikePoly γ m n) :=
  (contDiff_zernikePoly γ m n).continuous

/-! ### 6. Gauss Hypergeometric `₂F₁` Representations -/

/-- **Wünsche's `₂F₁` representation** of `Complex.zernikePoly` for `z ≠ 0` and
`(γ + 1)_{min m n} ≠ 0`:
`Z_{m,n}^γ(z) = (γ + 1)_{m+n} * (conj z)^m * z^n * ₂F₁(-m, -n; γ + 1; 1 - ‖z‖⁻²)`. -/
theorem zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (min m n)).eval (γ + 1) ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj z ^ m * z ^ n *
        ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) ((γ : ℂ) + 1)
          (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  rw [zernikePoly_eq_ascPochhammer_sum hγ z, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := range (min m n + 1))]
  · rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := hj_min.trans (Nat.min_le_left m n)
    have hjn : j ≤ n := hj_min.trans (Nat.min_le_right m n)
    have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmj_ne : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hnj_ne : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hpoch_eq : (ascPochhammer ℂ j).eval ((γ : ℂ) + 1) =
        (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) := by
      simpa [ofReal_add, ofReal_one] using (map_eval_ascPochhammer_real_complex j (γ + 1)).symm
    have hpoch_ne : (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (TauCeti.ascPochhammer_eval_ne_zero_of_le hj_min hγ)
    have hneg_m : (ascPochhammer ℂ j).eval (-(m : ℂ)) =
        (-1 : ℂ) ^ j * (m ! : ℂ) / ((m - j)! : ℂ) := by
      have hch := choose_nat_eq_factorial_div (K := ℂ) hjm
      rw [Ring.choose_natCast] at hch
      rw [TauCeti.ascPochhammer_eval_neg_natCast, hch]
      field_simp [hj_ne, hmj_ne]
    have hneg_n : (ascPochhammer ℂ j).eval (-(n : ℂ)) =
        (-1 : ℂ) ^ j * (n ! : ℂ) / ((n - j)! : ℂ) := by
      have hch := choose_nat_eq_factorial_div (K := ℂ) hjn
      rw [Ring.choose_natCast] at hch
      rw [TauCeti.ascPochhammer_eval_neg_natCast, hch]
      field_simp [hj_ne, hnj_ne]
    have hnorm_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have hpow_z : conj z ^ m * z ^ n * (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ j =
        (-1 : ℂ) ^ j * (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) *
          conj z ^ (m - j) * z ^ (n - j) := by
      have h1 : (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) =
          (-1 : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
        rw [ofReal_sub, ofReal_one]; field_simp [hnorm_ne]; ring
      have h2 : conj z ^ m * z ^ n =
          conj z ^ (m - j) * z ^ (n - j) * (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ j := by
        have hm_split : conj z ^ m = conj z ^ (m - j) * conj z ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjm]
        have hn_split : z ^ n = z ^ (n - j) * z ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
        rw [hm_split, hn_split, ← complex_conj_mul_self_eq_norm_sq z]
        rw [show conj z ^ (m - j) * conj z ^ j * (z ^ (n - j) * z ^ j) =
          conj z ^ (m - j) * z ^ (n - j) * (conj z * z) ^ j by rw [mul_pow]; ring]
      rw [h1, mul_pow, mul_pow, inv_pow, ← ofReal_pow, h2]
      field_simp [pow_ne_zero j hnorm_ne]
    simp only [smul_eq_mul, hpoch_eq, hneg_m, hneg_n]
    have hcore : (m ! : ℂ) * (n ! : ℂ) *
          (((-1 : ℂ) ^ j * (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) /
            ((((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) * (j ! : ℂ))) *
            (conj z ^ (m - j) / ((m - j)! : ℂ)) * (z ^ (n - j) / ((n - j)! : ℂ))) =
        ((j ! : ℂ)⁻¹ * ((-1 : ℂ) ^ j * (m ! : ℂ) / ((m - j)! : ℂ)) *
          ((-1 : ℂ) ^ j * (n ! : ℂ) / ((n - j)! : ℂ)) *
          ((((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ))⁻¹) *
          (conj z ^ m * z ^ n * (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ j) := by
      rw [hpow_z]
      field_simp [hpoch_ne, hj_ne, hmj_ne, hnj_ne]
      rw [neg_one_pow_sq]; ring
    linear_combination (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * hcore
  · intro k hk
    have hlt : min m n < k := by rw [mem_range, not_lt] at hk; exact hk
    rcases min_cases m n with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hlt
      simp [ascPochhammer_eval_neg_natCast_of_lt hlt]
    · rw [hmin] at hlt
      simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- **Wünsche's `₂F₁` representation** of `Complex.zernikePoly` for `-1 < γ` and `z ≠ 0`. -/
theorem zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq_of_gt_neg_one
    {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj z ^ m * z ^ n *
        ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) ((γ : ℂ) + 1)
          (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) :=
  zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (min m n)) hz

/-- **Dunkl's `₂F₁` representation** of `Complex.zernikePoly` for `z ≠ 0` under nonvanishing
Pochhammer denominators:
`Z_{m,n}^γ(z) = (((γ + 1)_{m+n})^2 / ((γ + 1)_m (γ + 1)_n)) * (conj z)^m * z^n *
₂F₁(-m, -n; -γ - m - n; ‖z‖⁻²)`. -/
private theorem zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_le {γ : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hγ_m : (ascPochhammer ℝ m).eval (γ + 1) ≠ 0)
    (hγ_n : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0)
    (hγ_neg : (ascPochhammer ℝ m).eval (-γ - (m : ℝ) - (n : ℝ)) ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      ((((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      conj z ^ m * z ^ n *
      ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hγ_min : (ascPochhammer ℝ (min m n)).eval (γ + 1) ≠ 0 := by rwa [min_eq_left hmn]
  rw [zernikePoly_eq_ordinaryHypergeometric_one_sub_inv_norm_sq hγ_min hz]
  have hc_ne : (ascPochhammer ℂ m).eval ((γ : ℂ) + 1) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, ← map_eval_ascPochhammer_real_complex]
    exact ofReal_ne_zero.mpr hγ_m
  have hcb_real : (ascPochhammer ℝ m).eval (γ + 1 + (n : ℝ)) ≠ 0 := by
    have hrefl := TauCeti.ascPochhammer_eval_neg_sub_add_one (-γ - (m : ℝ) - (n : ℝ)) m
    rw [show -(-γ - (m : ℝ) - (n : ℝ)) - (m : ℝ) + 1 = γ + 1 + (n : ℝ) by ring] at hrefl
    rw [hrefl]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hγ_neg
  have hcb_ne : (ascPochhammer ℂ m).eval (((γ : ℂ) + 1) - (-(n : ℂ))) ≠ 0 := by
    rw [show ((γ : ℂ) + 1) - (-(n : ℂ)) = ((γ + 1 + (n : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      ← map_eval_ascPochhammer_real_complex]
    exact ofReal_ne_zero.mpr hcb_real
  have hpfaff := Hypergeometric.ordinaryHypergeometric_neg_natCast_pfaff_one_sub (K := ℂ)
    m (-(n : ℂ)) ((γ : ℂ) + 1) (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) hc_ne hcb_ne
  rw [show -(n : ℂ) - ((γ : ℂ) + 1) - (m : ℂ) + 1 =
      -(γ : ℂ) - (m : ℂ) - (n : ℂ) by ring] at hpfaff
  rw [hpfaff]
  have hsplit : (ascPochhammer ℝ (m + n)).eval (γ + 1) =
      (ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ m).eval (γ + 1 + (n : ℝ)) := by
    rw [Nat.add_comm m n, TauCeti.ascPochhammer_add_eval]
  have hratio : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
      ((ascPochhammer ℂ m).eval (((γ : ℂ) + 1) - (-(n : ℂ))) /
        (ascPochhammer ℂ m).eval ((γ : ℂ) + 1)) =
      ((((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 /
        ((ascPochhammer ℝ m).eval (γ + 1) *
          (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) := by
    rw [show ((γ : ℂ) + 1) - (-(n : ℂ)) = ((γ + 1 + (n : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      show ((γ : ℂ) + 1) = ((γ + 1 : ℝ) : ℂ) by push_cast; ring,
      ← map_eval_ascPochhammer_real_complex, ← map_eval_ascPochhammer_real_complex]
    push_cast
    have hm_c : (((ascPochhammer ℝ m).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hγ_m
    have hn_c : (((ascPochhammer ℝ n).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hγ_n
    have hsplit_c : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) =
        (((ascPochhammer ℝ n).eval (γ + 1) : ℝ) : ℂ) *
          (((ascPochhammer ℝ m).eval (γ + 1 + (n : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast hsplit
    rw [hsplit_c]
    field_simp [hm_c, hn_c]
  linear_combination (conj z ^ m * z ^ n *
    ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
      (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹)) * hratio

/-- **Dunkl's `₂F₁` representation** of `Complex.zernikePoly` for `z ≠ 0` under nonvanishing
Pochhammer denominators:
`Z_{m,n}^γ(z) = (((γ + 1)_{m+n})^2 / ((γ + 1)_m (γ + 1)_n)) * (conj z)^m * z^n *
₂F₁(-m, -n; -γ - m - n; ‖z‖⁻²)`. -/
theorem zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq {γ : ℝ} {m n : ℕ}
    (hγ_m : (ascPochhammer ℝ m).eval (γ + 1) ≠ 0)
    (hγ_n : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0)
    (hγ_neg : (ascPochhammer ℝ (min m n)).eval (-γ - (m : ℝ) - (n : ℝ)) ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      ((((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      conj z ^ m * z ^ n *
      ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn] at hγ_neg
    exact zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_le hmn hγ_m hγ_n hγ_neg hz
  · rw [min_eq_right hnm,
      show -γ - (m : ℝ) - (n : ℝ) = -γ - (n : ℝ) - (m : ℝ) by ring] at hγ_neg
    rw [← zernikePoly_conj γ n m z,
      zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_le hnm hγ_n hγ_m hγ_neg
        (fun h ↦ hz (by rw [← conj_conj z, h, map_zero])),
      conj_conj, norm_conj, Nat.add_comm n m,
      mul_comm ((ascPochhammer ℝ n).eval (γ + 1)) ((ascPochhammer ℝ m).eval (γ + 1)),
      TauCeti.ordinaryHypergeometric_symm (-(n : ℂ)) (-(m : ℂ)),
      show -(γ : ℂ) - (n : ℂ) - (m : ℂ) = -(γ : ℂ) - (m : ℂ) - (n : ℂ) by ring]
    ring

/-- **Dunkl's `₂F₁` representation** of `Complex.zernikePoly` in the integrable weight regime
`-1 < γ` for any `m, n : ℕ` and `z ≠ 0`. -/
theorem zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_gt_neg_one
    {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      ((((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      conj z ^ m * z ^ n *
      ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) :=
  zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ m)
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ n)
    (ascPochhammer_eval_neg_shift_ne_zero_of_gt_neg_one hγ m n) hz

/-! ### 7. Global Jacobi Polynomial Bridges and Concrete Benchmarks -/

/-- **Pole-free Jacobi polynomial representation of `Complex.zernikePoly` for `m ≤ n`**:
valid globally for all `γ : ℝ` and `z : ℂ`,
`Z_{m,n}^γ(z) = (-1)^m m! (γ + m + 1)_n z^{n - m} P_m^{(n - m, γ)}(1 - 2 ‖z‖²)`. -/
theorem zernikePoly_eq_jacobiPoly_of_le (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ m * (m ! : ℂ) *
        (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) * z ^ (n - m) *
        (((Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) γ m).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hjac : (Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) γ m).eval (1 - 2 * ‖z‖ ^ 2) =
      (-1 : ℝ) ^ m * ∑ j ∈ range (m + 1),
        Ring.choose (γ + (m : ℝ)) (m - j) * Ring.choose (n : ℝ) j *
          (-1 : ℝ) ^ j * (1 - ‖z‖ ^ 2) ^ j * (‖z‖ ^ 2) ^ (m - j) := by
    rw [show (1 - 2 * ‖z‖ ^ 2 : ℝ) = -(2 * ‖z‖ ^ 2 - 1) by ring,
      Polynomial.jacobiPoly_eval_neg ℝ ((n - m : ℕ) : ℝ) γ m (2 * ‖z‖ ^ 2 - 1),
      Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum, ← sum_range_reflect _ (m + 1)]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [show ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hmn,
      show (2 : ℝ)⁻¹ * (2 * ‖z‖ ^ 2 - 1 - 1) = -(1 - ‖z‖ ^ 2) by ring,
      show (2 : ℝ)⁻¹ * (2 * ‖z‖ ^ 2 - 1 + 1) = ‖z‖ ^ 2 by ring, neg_pow]
    ring
  rw [hjac, zernikePoly_def, min_eq_left hmn]
  simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_sum]
  have hneg_cancel : ∀ a b : ℂ,
      (-1 : ℂ) ^ m * (a * ((-1 : ℂ) ^ m * b)) = a * b := fun a b ↦ by
    linear_combination (a * b) * neg_one_pow_sq (R := ℂ) m
  rw [mul_assoc ((-1 : ℂ) ^ m), mul_assoc ((-1 : ℂ) ^ m),
    mul_assoc ((-1 : ℂ) ^ m), hneg_cancel, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjn : j ≤ n := hjm.trans hmn
  have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmj_ne : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hnj_ne : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hpoch_real : (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) =
      (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (((m - j)! : ℝ) * Ring.choose (γ + (m : ℝ)) (m - j)) := by
    have hfc : (((m - j)! : ℝ) * Ring.choose (γ + (m : ℝ)) (m - j)) =
        (ascPochhammer ℝ (m - j)).eval (γ + 1 + (j : ℝ)) := by
      rw [← factorial_mul_choose_eq_ascPochhammer_real (γ + 1 + (j : ℝ)) (m - j)]
      congr 2; rw [Nat.cast_sub hjm]; ring
    have hadd := TauCeti.ascPochhammer_add_eval (γ + 1 + (j : ℝ)) (m - j) n
    rw [show m - j + n = m + n - j by omega,
      show γ + 1 + (j : ℝ) + ((m - j : ℕ) : ℝ) = γ + (m : ℝ) + 1 by
        rw [Nat.cast_sub hjm]; ring] at hadd
    rw [hfc, hadd, mul_comm]
  have hpoch_c : (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) =
      (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
        ((Ring.choose (γ + (m : ℝ)) (m - j) : ℝ) : ℂ) * ((m - j)! : ℂ) := by
    have hc : (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) =
        (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
          (((m - j)! : ℝ) * Ring.choose (γ + (m : ℝ)) (m - j)) : ℝ) : ℂ) := by
      exact_mod_cast hpoch_real
    rw [hc]; push_cast; ring
  have hch_n : ((Ring.choose (n : ℝ) j : ℝ) : ℂ) =
      (n ! : ℂ) / ((j ! : ℂ) * ((n - j)! : ℂ)) := by
    rw [choose_nat_eq_factorial_div hjn]; push_cast; rfl
  have hz_eq : ((‖z‖ : ℂ) ^ 2) = conj z * z := by
    rw [← ofReal_pow, complex_conj_mul_self_eq_norm_sq]
  have hpow_n : z ^ (n - j) = z ^ (n - m) * z ^ (m - j) := by
    rw [← pow_add, show n - m + (m - j) = n - j by omega]
  rw [hpoch_c, hch_n, hz_eq, mul_pow (conj z) z, hpow_n]
  field_simp [hj_ne, hmj_ne, hnj_ne]

/-- **Pole-free Jacobi polynomial representation of `Complex.zernikePoly` for `n ≤ m`**:
valid globally for all `γ : ℝ` and `z : ℂ`,
`Z_{m,n}^γ(z) = (-1)^n n! (γ + n + 1)_m (conj z)^{m - n} P_n^{(m - n, γ)}(1 - 2 ‖z‖²)`. -/
theorem zernikePoly_eq_jacobiPoly_of_ge (γ : ℝ) {m n : ℕ} (hnm : n ≤ m) (z : ℂ) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ n * (n ! : ℂ) *
        (((ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) * conj z ^ (m - n) *
        (((Polynomial.jacobiPoly ℝ ((m - n : ℕ) : ℝ) γ n).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [← conj_zernikePoly γ n m z, zernikePoly_eq_jacobiPoly_of_le γ hnm z]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, conj_ofReal]

/-- **Polar Jacobi polynomial representation of `Complex.zernikePoly`**:
for all `γ : ℝ`, `m, n : ℕ`, and `z ≠ 0`,
`Z_{m,n}^γ(z) = (-1)^{min m n} (min m n)! (γ + min m n + 1)_{max m n} ‖z‖^{max m n - min m n}
  e^{i (n - m) arg z} P_{min m n}^{(max m n - min m n, γ)}(1 - 2 ‖z‖²)`. -/
theorem zernikePoly_eq_jacobiPoly_arg (γ : ℝ) (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ (min m n) * ((min m n)! : ℂ) *
        (((ascPochhammer ℝ (max m n)).eval (γ + (min m n : ℝ) + 1) : ℝ) : ℂ) *
        ((‖z‖ ^ (max m n - min m n) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        (((Polynomial.jacobiPoly ℝ ((max m n - min m n : ℕ) : ℝ) γ (min m n)).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hz_polar : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) * (‖z‖ : ℂ) := by
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hz_polar]
  rw [zernikePoly_mul_exp_I]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_c : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [norm_real, Real.norm_of_nonneg hnorm_pos.le]
  rcases le_total m n with hmn | hnm
  · rw [zernikePoly_eq_jacobiPoly_of_le γ hmn (‖z‖ : ℂ), min_eq_left hmn, max_eq_right hmn,
      min_eq_left (Nat.cast_le.mpr hmn), hnorm_c, ofReal_pow]
    ring
  · rw [zernikePoly_eq_jacobiPoly_of_ge γ hnm (‖z‖ : ℂ), min_eq_right hnm, max_eq_left hnm,
      min_eq_right (Nat.cast_le.mpr hnm), hnorm_c, conj_ofReal, ofReal_pow]
    ring

/-- **Polar Jacobi polynomial representation of `Complex.zernikePoly` for `m ≤ n`**. -/
theorem zernikePoly_eq_jacobiPoly_arg_of_le (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) {z : ℂ}
    (hz : z ≠ 0) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ m * (m ! : ℂ) *
        (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
        ((‖z‖ ^ (n - m) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        (((Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) γ m).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [zernikePoly_eq_jacobiPoly_arg γ m n hz, min_eq_left hmn, max_eq_right hmn,
    min_eq_left (Nat.cast_le.mpr hmn)]

/-- **Classical optical Zernike bridge at `γ = 0` for `m ≤ n`**:
`Z_{m,n}^0(z) = (m + n)! e^{i (n - m) arg z} R_{m + n}^{n - m}(√(Re (z * conj z)))`. -/
theorem zernikePoly_zero_eq_radialZernikePoly {m n : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : z ≠ 0) :
    zernikePoly 0 m n z =
      ((m + n)! : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        ((Real.radialZernikePoly (m + n) (n - m) (Real.sqrt (z * conj z).re) : ℝ) : ℂ) := by
  rw [zernikePoly_eq_jacobiPoly_arg_of_le 0 hmn hz, complex_sqrt_re_mul_conj_eq_norm z,
    Real.radialZernikePoly_eq_jacobiPoly hmn ‖z‖]
  have hpoch : (m ! : ℝ) * (ascPochhammer ℝ n).eval (0 + (m : ℝ) + 1) = ((m + n)! : ℝ) := by
    have h1 : (ascPochhammer ℝ m).eval 1 = (m ! : ℝ) := by simp
    have hadd := TauCeti.ascPochhammer_add_eval (1 : ℝ) m n
    have hmn1 : (ascPochhammer ℝ (m + n)).eval 1 = ((m + n)! : ℝ) := by simp
    rw [h1, hmn1, show (1 : ℝ) + (m : ℝ) = 0 + (m : ℝ) + 1 by ring] at hadd
    exact hadd.symm
  have hpoch_c : (m ! : ℂ) * (((ascPochhammer ℝ n).eval (0 + (m : ℝ) + 1) : ℝ) : ℂ) =
      ((m + n)! : ℂ) := by
    exact_mod_cast hpoch
  simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  rw [← hpoch_c]
  ring

/-- **Unrestricted classical optical Zernike bridge at `γ = 0` for `m ≤ n`**:
valid for all `z : ℂ` including `z = 0` (under `Complex.arg 0 = 0`),
`Z_{m,n}^0(z) = (m + n)! e^{i (n - m) arg z} R_{m + n}^{n - m}(√(Re (z * conj z)))`. -/
theorem zernikePoly_zero_eq_radialZernikePoly_all {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    zernikePoly 0 m n z =
      ((m + n)! : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        ((Real.radialZernikePoly (m + n) (n - m) (Real.sqrt (z * conj z).re) : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    rw [zernikePoly_eq_jacobiPoly_of_le 0 hmn 0, complex_sqrt_re_mul_conj_eq_norm 0, norm_zero,
      Complex.arg_zero, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.radialZernikePoly_eq_jacobiPoly hmn 0]
    have hpoch :
        (m ! : ℝ) * (ascPochhammer ℝ n).eval (0 + (m : ℝ) + 1) = ((m + n)! : ℝ) := by
      have hadd := TauCeti.ascPochhammer_add_eval (1 : ℝ) m n
      simp only [ascPochhammer_eval_one] at hadd
      rwa [show (1 : ℝ) + (m : ℝ) = 0 + (m : ℝ) + 1 by ring, eq_comm] at hadd
    have hpoch_c : (m ! : ℂ) * (((ascPochhammer ℝ n).eval (0 + (m : ℝ) + 1) : ℝ) : ℂ) =
        ((m + n)! : ℂ) := by exact_mod_cast hpoch
    simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_zero]
    linear_combination ((-1 : ℂ) ^ m * (0 : ℂ) ^ (n - m) *
      (((Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval
        (1 - 2 * 0 ^ 2) : ℝ) : ℂ)) * hpoch_c
  · exact zernikePoly_zero_eq_radialZernikePoly hmn hz

/-- Concrete radial benchmark `Z_{1,1}^γ(z) = (γ + 2) ((γ + 2) ‖z‖² - 1)`. -/
theorem zernikePoly_one_one (γ : ℝ) (z : ℂ) :
    zernikePoly γ 1 1 z = (((γ + 2) * ((γ + 2) * ‖z‖ ^ 2 - 1) : ℝ) : ℂ) := by
  rw [zernikePoly_eq_jacobiPoly_of_le γ le_rfl z, Nat.sub_self, pow_zero, mul_one,
    Polynomial.jacobiPoly_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, ascPochhammer_one,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  push_cast
  ring

end Complex
