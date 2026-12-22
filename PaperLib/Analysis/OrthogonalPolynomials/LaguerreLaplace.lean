module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.OrthogonalPolynomials.Feldheim
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Laguerre Convolutions, Feldheim Products, and Laplace–Hypergeometric Integrals

This module develops algebraic addition formulas, monomial product expansions, generating-function
identities, and Laplace–hypergeometric integrals for `Polynomial.genLaguerre`:

1. **Step-sum, parameter addition, exponential envelope, convolution, and generating series**:
   telescoping sum `∑ m ≤ N, L_m^{(α)} = L_N^{(α + 1)}`, general and natural-number parameter
   shifts, Szegő's bound `|L_k^{(d)}(x)| ≤ ((k + d).choose k) * exp (x / 2)` on `[0, ∞)`,
   bivariate and multivariate convolutions, and the real generating series on `|u| < 1`.
2. **Feldheim monomial product formula**: explicit monomial expansion of `L_p^{(α)}(X) L_q^{(β)}(X)`
   over any characteristic-zero field with truncation-guarded and `ℤ`-indexed binomial sums.
3. **Gradshteyn–Ryzhik Laplace–Laguerre integrals**: evaluation of
   `∫_{0}^{∞} exp (-s x) x^β L_j^{(α)}(x) dx` via `ordinaryHypergeometric` (`₂F₁`) and the
   diagonal-scale product integral `∫_{0}^{∞} x^α exp (-2 x) L_j^{(α)}(x) L_k^{(α)}(x) dx`.

## Main declarations

* `Polynomial.sum_genLaguerre_eq_genLaguerre_add_one`, `Polynomial.genLaguerre_add`,
  `Polynomial.genLaguerre_add_nat`, `Polynomial.abs_eval_genLaguerre_nat_le_choose_mul_exp`,
  `Polynomial.genLaguerre_convolution`, `Polynomial.eval_genLaguerre_sum_zero_param`,
  `Polynomial.hasSum_eval_genLaguerre_mul_pow`.
* `Polynomial.genLaguerreFeldheimCoeff`, `Polynomial.genLaguerreFeldheimCoeff_def`,
  `Polynomial.genLaguerreFeldheimCoeff_zero`, `Polynomial.genLaguerreFeldheimCoeff_of_gt`,
  `Polynomial.genLaguerreFeldheimCoeff_eq_sum_int`, `Polynomial.coeff_genLaguerre_mul`,
  `Polynomial.genLaguerre_mul_eq_sum_feldheim`.
* `Polynomial.integrableOn_exp_neg_mul_rpow_mul_genLaguerre`,
  `Polynomial.integral_exp_neg_mul_rpow_mul_genLaguerre`,
  `Polynomial.integral_exp_neg_mul_rpow_mul_genLaguerre_of_gt_neg_one`,
  `Polynomial.derivative_genLaguerre_sub_self`,
  `Polynomial.integral_rpow_mul_exp_neg_two_mul_genLaguerre_mul`,
  `Polynomial.integral_exp_neg_two_mul_genLaguerre_one_sq`.

## References

* N. Askour, *Phase deformed magnetic Berezin transforms on $\mathbb{C}^{n}$: A formula
  representing phase deformed magnetic Berezin transforms as functions of the magnetic Laplacian
  on $\mathbb{C}^{n}$*, arXiv:1210.7734 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Nat Topology

namespace Polynomial

/-! ### 1. Step-Sum, Parameter Addition, Convolution, Bound, and Generating Function -/

private lemma negOnePow_smul_eq {R : Type*} [Ring R] (m : ℕ) (x : R) :
    Int.negOnePow m • x = (-1 : R) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma factorial_mul_ring_choose {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    (m ! : K) * Ring.choose (r + m - 1) m = (ascPochhammer K m).eval r := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h

private lemma choose_mul_fact_cast {K : Type*} [Semiring K] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk]

private lemma sum_ring_choose_add_mul {K : Type*} [Field K] [CharZero K] (a b : K) (n : ℕ) :
    ∑ s ∈ range (n + 1), Ring.choose (a + s) s * Ring.choose (b + (n - s : ℕ)) (n - s) =
      Ring.choose (a + b + 1 + n) n := by
  have hterm : ∀ s ∈ range (n + 1), Ring.choose (a + s) s * Ring.choose (b + (n - s : ℕ)) (n - s) =
      (-1 : K) ^ n * (Ring.choose (-(a + 1)) s * Ring.choose (-(b + 1)) (n - s)) := fun s hs ↦ by
    have hsn := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have h1 := Ring.choose_neg (a + 1) s; have h2 := Ring.choose_neg (b + 1) (n - s)
    rw [negOnePow_smul_eq, show a + 1 + (s : K) - 1 = a + s by ring] at h1
    rw [negOnePow_smul_eq, show b + 1 + ((n - s : ℕ) : K) - 1 = b + (n - s : ℕ) by ring] at h2
    have hp : (-1 : K) ^ n * ((-1 : K) ^ s * (-1 : K) ^ (n - s)) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hsn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, h2]
    linear_combination Ring.choose (a + s) s * Ring.choose (b + (n - s : ℕ)) (n - s) * hp.symm
  rw [sum_congr rfl hterm, ← mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.choose (-(a + 1)) i * Ring.choose (-(b + 1)) j),
    ← Ring.add_choose_eq n (Commute.all (-(a + 1)) (-(b + 1))),
    show -(a + 1) + -(b + 1) = -(a + b + 2) by ring, Ring.choose_neg (a + b + 2) n,
    negOnePow_smul_eq, show a + b + 2 + (n : K) - 1 = a + b + 1 + n by ring, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Telescoping degree-sum identity: `∑ m ∈ range (N + 1), L_m^{(α)}(X) = L_N^{(α + 1)}(X)`. -/
theorem sum_genLaguerre_eq_genLaguerre_add_one {K : Type*} [Field K] [CharZero K] (α : K) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), genLaguerre K α m = genLaguerre K (α + 1) N := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, genLaguerre_succ_eq_sub K α n]; ring

/-- General parameter-addition formula:
`L_m^{(α + β)}(X) = ∑ k ∈ range (m + 1), multichoose β (m - k) * L_k^{(α)}(X)`. -/
theorem genLaguerre_add {K : Type*} [Field K] [CharZero K] (α β : K) (m : ℕ) :
    genLaguerre K (α + β) m =
      ∑ k ∈ Finset.range (m + 1), C (Ring.multichoose β (m - k)) * genLaguerre K α k := by
  ext i; rw [finsetSum_coeff, coeff_genLaguerre]
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, ← sum_range_add_sum_Ico _ (Nat.le_succ_of_le hi), sum_eq_zero fun k hk ↦ by
        rw [coeff_C_mul, coeff_genLaguerre, ite_eq_right (not_le.mpr (mem_range.mp hk)), mul_zero],
      zero_add, sum_Ico_eq_sum_range, show m + 1 - i = m - i + 1 by omega]
    have hs_eq : ∀ s ∈ range (m - i + 1),
        (C (Ring.multichoose β (m - (i + s))) * genLaguerre K α (i + s)).coeff i =
          ((-1 : K) ^ i / (i ! : K)) * (Ring.choose (α + i + s) s *
            Ring.choose (β - 1 + ((m - i - s : ℕ) : K)) (m - i - s)) := fun s _ ↦ by
      rw [coeff_C_mul, coeff_genLaguerre, ite_eq_left (Nat.le_add_right i s), Ring.multichoose_eq,
        show m - (i + s) = m - i - s by omega, show i + s - i = s by omega,
        show α + ((i + s : ℕ) : K) = α + i + s by push_cast; ring,
        show β + ((m - i - s : ℕ) : K) - 1 = β - 1 + ((m - i - s : ℕ) : K) by ring]; ring
    rw [sum_congr rfl hs_eq, ← mul_sum, sum_ring_choose_add_mul (α + i) (β - 1) (m - i),
      show α + (i : K) + (β - 1) + 1 + ((m - i : ℕ) : K) = α + β + m by
        rw [Nat.cast_sub hi]; ring]; ring
  · rw [ite_eq_right hi, eq_comm]; exact sum_eq_zero fun k hk ↦ by
      rw [coeff_C_mul, coeff_genLaguerre, ite_eq_right (by have := mem_range.mp hk; omega),
        mul_zero]

/-- Natural-number parameter-addition formula:
`L_m^{(α + d)}(X) = ∑ k ∈ range (m + 1), d.multichoose (m - k) * L_k^{(α)}(X)`. -/
theorem genLaguerre_add_nat {K : Type*} [Field K] [CharZero K] (α : K) (d m : ℕ) :
    genLaguerre K (α + d) m =
      ∑ k ∈ Finset.range (m + 1), C (d.multichoose (m - k) : K) * genLaguerre K α k := by
  rw [genLaguerre_add α (d : K) m]; refine sum_congr rfl fun k _ ↦ ?_; congr 2
  cases d with
  | zero =>
    cases m - k with
    | zero => simp [Ring.multichoose_eq]
    | succ r =>
      rw [Nat.cast_zero, Ring.multichoose_eq, show (0 : K) + ((r + 1 : ℕ) : K) - 1 = (r : K) by
        push_cast; ring, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]; simp
  | succ d =>
    rw [Nat.multichoose_eq, Ring.multichoose_eq,
      show ((d + 1 : ℕ) : K) + ((m - k : ℕ) : K) - 1 = ((d + (m - k) : ℕ) : K) by push_cast; ring,
      Ring.choose_natCast, show d + 1 + (m - k) - 1 = d + (m - k) by omega]

private lemma sum_range_choose_hockey (d k : ℕ) :
    ∑ m ∈ range (k + 1), (m + d).choose m = (k + d + 1).choose k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show n + 1 + d = n + d + 1 by omega,
      show n + d + 1 + 1 = (n + d + 1) + 1 by omega, Nat.choose_succ_succ (n + d + 1) n]

/-- Szegő's exponential envelope bound for nonnegative integer-parameter generalized Laguerre
polynomials: `|(genLaguerre ℝ (d : ℝ) k).eval x| ≤ ((k + d).choose k : ℝ) * Real.exp (x / 2)`. -/
theorem abs_eval_genLaguerre_nat_le_choose_mul_exp (d k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(genLaguerre ℝ (d : ℝ) k).eval x| ≤ ((k + d).choose k : ℝ) * Real.exp (x / 2) := by
  induction d generalizing k with
  | zero =>
    rw [Nat.cast_zero, genLaguerre_zero_param ℝ k, eval_map_algebraMap, Nat.add_zero,
      Nat.choose_self, Nat.cast_one, one_mul]
    exact abs_aeval_laguerre_le_exp_div_two k hx
  | succ d ih =>
    rw [Nat.cast_succ, ← sum_genLaguerre_eq_genLaguerre_add_one (d : ℝ) k, eval_finsetSum]
    calc |∑ m ∈ range (k + 1), (genLaguerre ℝ (d : ℝ) m).eval x|
        ≤ ∑ m ∈ range (k + 1), |(genLaguerre ℝ (d : ℝ) m).eval x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range (k + 1), ((m + d).choose m : ℝ) * Real.exp (x / 2) :=
          sum_le_sum fun m _ ↦ ih m
      _ = ((k + (d + 1)).choose k : ℝ) * Real.exp (x / 2) := by
          rw [← sum_mul]; congr 1; exact_mod_cast sum_range_choose_hockey d k

/-- Bivariate convolution identity (addition theorem) for generalized Laguerre polynomials:
`∑ k ∈ range (m + 1), L_k^{(α)}(x) * L_{m - k}^{(β)}(y) = L_m^{(α + β + 1)}(x + y)`. -/
theorem genLaguerre_convolution {K : Type*} [Field K] [CharZero K] (α β : K) (m : ℕ) (x y : K) :
    ∑ k ∈ Finset.range (m + 1), (genLaguerre K α k).eval x * (genLaguerre K β (m - k)).eval y =
      (genLaguerre K (α + β + 1) m).eval (x + y) := by
  let term : ℕ → ℕ → K := fun a b ↦ if a + b ≤ m then
    ((-1 : K) ^ (a + b) * Ring.choose (α + β + 1 + m) (m - (a + b)) / ((a + b)! : K)) *
      (x ^ a * y ^ b * ((a + b).choose a : K)) else 0
  have hexpand : ∀ k ∈ range (m + 1), (genLaguerre K α k).eval x *
      (genLaguerre K β (m - k)).eval y = ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
        ((genLaguerre K α k).coeff a * x ^ a) * ((genLaguerre K β (m - k)).coeff b * y ^ b) :=
    fun k hk ↦ by
      rw [eval_eq_sum_range' (n := m + 1)
          (by rw [natDegree_genLaguerre]; have := mem_range.mp hk; omega),
        eval_eq_sum_range' (n := m + 1) (by rw [natDegree_genLaguerre]; omega), sum_mul_sum]
  rw [sum_congr rfl hexpand, sum_comm]; conv_lhs => arg 2; ext a; rw [sum_comm]
  have hinner : ∀ a ∈ range (m + 1), ∀ b ∈ range (m + 1), (∑ k ∈ range (m + 1),
      ((genLaguerre K α k).coeff a * x ^ a) * ((genLaguerre K β (m - k)).coeff b * y ^ b)) =
      term a b := fun a _ b _ ↦ by
    dsimp only [term]
    by_cases hab : a + b ≤ m
    · rw [ite_eq_left hab]
      have hk_sub : (∑ k ∈ range (m + 1),
          ((genLaguerre K α k).coeff a * x ^ a) * ((genLaguerre K β (m - k)).coeff b * y ^ b)) =
          ∑ k ∈ Ico a (m - b + 1), ((genLaguerre K α k).coeff a * x ^ a) *
            ((genLaguerre K β (m - k)).coeff b * y ^ b) := by
        symm; refine sum_subset (fun k hk ↦ mem_range.mpr (by rw [mem_Ico] at hk; omega))
          fun k hk hnot ↦ ?_
        rw [mem_Ico] at hnot; have := mem_range.mp hk
        by_cases hak : a ≤ k
        · rw [coeff_genLaguerre K β (m - k) b, ite_eq_right (by omega), zero_mul, mul_zero]
        · rw [coeff_genLaguerre K α k a, ite_eq_right hak, zero_mul, zero_mul]
      rw [hk_sub, sum_Ico_eq_sum_range, show m - b + 1 - a = m - (a + b) + 1 by omega]
      have hs_eq : ∀ s ∈ range (m - (a + b) + 1), ((genLaguerre K α (a + s)).coeff a * x ^ a) *
          ((genLaguerre K β (m - (a + s))).coeff b * y ^ b) =
          ((-1 : K) ^ (a + b) * x ^ a * y ^ b / ((a ! : K) * (b ! : K))) *
            (Ring.choose (α + a + s) s *
              Ring.choose (β + b + ((m - (a + b) - s : ℕ) : K)) (m - (a + b) - s)) := fun s hs ↦ by
        have hsl := Nat.lt_succ_iff.mp (mem_range.mp hs)
        rw [coeff_genLaguerre, coeff_genLaguerre, ite_eq_left (Nat.le_add_right a s),
          ite_eq_left (by omega : b ≤ m - (a + s)), show a + s - a = s by omega,
          show m - (a + s) - b = m - (a + b) - s by omega,
          show α + ((a + s : ℕ) : K) = α + a + s by push_cast; ring,
          show β + ((m - (a + s) : ℕ) : K) = β + b + ((m - (a + b) - s : ℕ) : K) by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hsl, Nat.cast_sub hab]; push_cast; ring,
          pow_add (-1 : K) a b]; ring
      rw [sum_congr rfl hs_eq, ← mul_sum, sum_ring_choose_add_mul (α + a) (β + b) (m - (a + b)),
        show α + (a : K) + (β + b) + 1 + ((m - (a + b) : ℕ) : K) = α + β + 1 + m by
          rw [Nat.cast_sub hab]; push_cast; ring]
      have haf : (a ! : K) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
      have hbf : (b ! : K) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
      have habf : ((a + b)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).factorial_ne_zero
      have hfac := choose_mul_fact_cast (K := K) (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at hfac; field_simp [haf, hbf, habf]; rw [← hfac]; ring
    · rw [ite_eq_right hab]; refine sum_eq_zero fun k hk ↦ ?_; have := mem_range.mp hk
      by_cases hak : a ≤ k
      · rw [coeff_genLaguerre K β (m - k) b, ite_eq_right (by omega), zero_mul, mul_zero]
      · rw [coeff_genLaguerre K α k a, ite_eq_right hak, zero_mul, zero_mul]
  rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hinner a ha b hb, ← sum_product',
    genLaguerre_def, eval_finsetSum]
  have hrhs : ∀ l ∈ range (m + 1),
      (C ((-1 : K) ^ l * Ring.choose (α + β + 1 + m) (m - l) / (l ! : K)) * X ^ l).eval (x + y) =
        ∑ ab ∈ antidiagonal l, term ab.1 ab.2 := fun l hl ↦ by
    have hlm := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [eval_mul, eval_C, eval_pow, eval_X, add_pow x y l, mul_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ term]
    refine sum_congr rfl fun a ha ↦ ?_
    have hal := Nat.lt_succ_iff.mp (mem_range.mp ha)
    dsimp only [term]; rw [Nat.add_sub_of_le hal, ite_eq_left hlm]
  rw [sum_congr rfl hrhs, ← sum_biUnion fun l₁ _ l₂ _ hne ↦ disjoint_left.mpr fun ab h₁ h₂ ↦
    hne ((mem_antidiagonal.mp h₁).symm.trans (mem_antidiagonal.mp h₂))]
  symm; refine sum_subset (fun ab hab ↦ ?_) (fun ab _ hnot ↦ ?_)
  · obtain ⟨l, hl, habl⟩ := mem_biUnion.mp hab
    have := mem_range.mp hl; have := mem_antidiagonal.mp habl
    rw [mem_product, mem_range, mem_range]; omega
  · dsimp only [term]; rw [ite_eq_right]; intro hle
    exact hnot (mem_biUnion.mpr ⟨ab.1 + ab.2, mem_range.mpr (Nat.lt_succ_of_le hle),
      mem_antidiagonal.mpr rfl⟩)

/-- Multivariate zero-parameter addition formula: for `n ≥ 1` (`[NeZero n]`) and `x : Fin n → K`,
`L_m^{(n - 1)}(∑ i, x i) = ∑_{∑ i, β i = m} ∏ i, L_{β i}^{(0)}(x i)`. -/
theorem eval_genLaguerre_sum_zero_param {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (m : ℕ) (x : Fin n → K) :
    (genLaguerre K ((n - 1 : ℕ) : K) m).eval (∑ i : Fin n, x i) =
      ∑ β ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter
          (fun β : Fin n → ℕ ↦ ∑ i : Fin n, β i = m),
        ∏ i : Fin n, (genLaguerre K 0 (β i)).eval (x i) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ d =>
    induction d generalizing m with
    | zero =>
      rw [Nat.add_sub_cancel, Nat.cast_zero, Fin.sum_univ_one,
        ← Fin.prod_univ_one fun i : Fin 1 ↦ (genLaguerre K 0 m).eval (x i)]
      symm; refine sum_eq_single (fun _ : Fin 1 ↦ m) (fun β hβ hne ↦ ?_) (fun hnot ↦ ?_)
      · rw [mem_filter, Fin.sum_univ_one] at hβ
        exact absurd (_root_.funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hβ.2) hne
      · exact absurd (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
          mem_range.mpr (Nat.lt_succ_self m), Fin.sum_univ_one _⟩) hnot
    | succ d ih =>
      rw [Nat.add_sub_cancel, Fin.sum_univ_succ,
        show ((d + 1 : ℕ) : K) = 0 + (d : K) + 1 by push_cast; ring,
        ← genLaguerre_convolution 0 (d : K) m (x 0) (∑ i : Fin (d + 1), x i.succ)]
      have hstep : ∀ k ∈ range (m + 1), (genLaguerre K 0 k).eval (x 0) *
          (genLaguerre K (d : K) (m - k)).eval (∑ i : Fin (d + 1), x i.succ) =
          ∑ γ ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ range (m - k + 1)).filter
              (fun γ : Fin (d + 1) → ℕ ↦ ∑ i : Fin (d + 1), γ i = m - k),
            (genLaguerre K 0 k).eval (x 0) *
              ∏ i : Fin (d + 1), (genLaguerre K 0 (γ i)).eval (x i.succ) := fun k _ ↦ by
        have hih := ih (m - k) (fun i ↦ x i.succ)
        rw [Nat.add_sub_cancel] at hih; rw [hih, mul_sum]
      rw [sum_congr rfl hstep, sum_sigma']
      refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · rintro ⟨k, γ⟩ hp; simp only [mem_sigma, mem_filter, Fintype.mem_piFinset, mem_range] at hp
        rw [mem_filter, Fintype.mem_piFinset]; refine ⟨fun i ↦ ?_, ?_⟩
        · cases i using Fin.cases with
          | zero => simp [hp.1]
          | succ j => simp; have := hp.2.1 j; omega
        · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
      · rintro ⟨k₁, γ₁⟩ _ ⟨k₂, γ₂⟩ _ heq
        obtain rfl : k₁ = k₂ := by simpa using congrFun heq 0
        congr; ext j; simpa using congrFun heq j.succ
      · intro β hβ; rw [mem_filter, Fintype.mem_piFinset] at hβ
        refine ⟨⟨β 0, fun j ↦ β j.succ⟩, ?_,
          _root_.funext fun i ↦ by dsimp only; cases i using Fin.cases <;> rfl⟩
        simp only [mem_sigma, mem_filter, Fintype.mem_piFinset, mem_range]
        have hsum := hβ.2; rw [Fin.sum_univ_succ] at hsum
        refine ⟨mem_range.mp (hβ.1 0), fun j ↦ ?_, by omega⟩
        have hj := single_le_sum (f := fun i : Fin (d + 1) ↦ β i.succ)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ j); omega
      · rintro ⟨k, γ⟩ _; symm; dsimp only
        rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

private lemma abs_ring_choose_le_multichoose (α : ℝ) (k m : ℕ) :
    |Ring.choose (α + k + m) m| ≤ Ring.multichoose (|α + 1| + 1 + k) m := by
  have hpoch : |(ascPochhammer ℝ m).eval (α + 1 + k)| ≤
      (ascPochhammer ℝ m).eval (|α + 1| + 1 + k) := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, eval_mul, eval_add,
        eval_X, eval_natCast, abs_mul]
      have hkr : 0 ≤ (k : ℝ) + r := by positivity
      have hstep : |α + 1 + (k : ℝ) + r| ≤ |α + 1| + 1 + k + r :=
        calc |α + 1 + (k : ℝ) + r| = |(α + 1) + ((k : ℝ) + r)| := by ring_nf
          _ ≤ |α + 1| + |(k : ℝ) + r| := abs_add_le _ _
          _ = |α + 1| + ((k : ℝ) + r) := by rw [abs_of_nonneg hkr]
          _ ≤ |α + 1| + 1 + k + r := by linarith
      exact mul_le_mul ih hstep (abs_nonneg _) ((abs_nonneg _).trans ih)
  have h1 := factorial_mul_ring_choose (α + 1 + (k : ℝ)) m
  rw [show α + 1 + (k : ℝ) + m - 1 = α + k + m by ring] at h1
  have h2 := factorial_mul_ring_choose (|α + 1| + 1 + (k : ℝ)) m
  rw [← Ring.multichoose_eq] at h2
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  refine le_of_mul_le_mul_left ?_ hmf
  rwa [← abs_of_pos hmf, ← abs_mul, h1, abs_of_pos hmf, h2]

private lemma hasSum_multichoose_shift (r y v : ℝ) (hv : |v| < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (y ^ k / (k ! : ℝ)) * Ring.multichoose (r + k) m * v ^ (k + m))
      ((1 - v) ^ (-r) * (((y * v / (1 - v)) ^ k) / (k ! : ℝ))) := by
  have h1v : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
  have hmc := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r + (k : ℝ)) hv
  rw [Real.rpow_add h1v, Real.rpow_natCast, one_div, mul_inv, ← Real.rpow_neg h1v.le,
    ← inv_pow] at hmc
  have hm := hmc.mul_left (y ^ k / (k ! : ℝ) * v ^ k)
  rw [show (y ^ k / (k ! : ℝ) * v ^ k) * ((1 - v) ^ (-r) * ((1 - v)⁻¹) ^ k) =
    (1 - v) ^ (-r) * (((y * v / (1 - v)) ^ k) / (k ! : ℝ)) by
    simp only [div_eq_mul_inv, mul_pow]; ring] at hm
  exact hm.congr_fun fun m ↦ by rw [pow_add]; ring

/-- Generating function for generalized Laguerre polynomials on `|u| < 1`:
`∑' n, L_n^{(α)}(x) * u^n = (1 - u)^{-(α + 1)} * exp (-x * u / (1 - u))`. -/
theorem hasSum_eval_genLaguerre_mul_pow (α x : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ (genLaguerre ℝ α n).eval x * u ^ n)
      ((1 - u) ^ (-(α + 1)) * Real.exp (-x * u / (1 - u))) := by
  let F : ℕ × ℕ → ℝ := fun km ↦ ((-1 : ℝ) ^ km.1 * x ^ km.1 / (km.1 ! : ℝ)) *
    Ring.choose (α + km.1 + km.2) km.2 * u ^ (km.1 + km.2)
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (k, m))
      ((1 - u) ^ (-(α + 1)) * (((-x * u / (1 - u)) ^ k) / (k ! : ℝ))) := fun k ↦ by
    refine (hasSum_multichoose_shift (α + 1) (-x) u hu k).congr_fun fun m ↦ ?_; dsimp only [F]
    rw [Ring.multichoose_eq, show α + 1 + (k : ℝ) + m - 1 = α + k + m by ring,
      show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← neg_one_mul x, mul_pow]]
  have hF_sum : Summable F := by
    let G : ℕ × ℕ → ℝ := fun km ↦ (|x| ^ km.1 / (km.1 ! : ℝ)) *
      Ring.multichoose (|α + 1| + 1 + km.1) km.2 * |u| ^ (km.1 + km.2)
    have hG_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ G (k, m))
        ((1 - |u|) ^ (-(|α + 1| + 1)) * (((|x| * |u| / (1 - |u|)) ^ k) / (k ! : ℝ))) :=
      fun k ↦ hasSum_multichoose_shift (|α + 1| + 1) |x| |u| (by rwa [abs_abs]) k
    have hG_nn : 0 ≤ G := fun km ↦ by
      dsimp only [G]; have h := factorial_mul_ring_choose (|α + 1| + 1 + (km.1 : ℝ)) km.2
      rw [← Ring.multichoose_eq] at h
      have := pos_of_mul_pos_right (h ▸ ascPochhammer_pos km.2 _ (by positivity)) (by positivity)
      positivity
    have hG_sum : Summable G := (summable_prod_of_nonneg hG_nn).mpr ⟨fun k ↦ (hG_row k).summable,
      by simp_rw [(hG_row _).tsum_eq]; exact (Real.summable_pow_div_factorial _).mul_left _⟩
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun km ↦ ?_) hG_sum).of_norm
    dsimp only [F, G]; have hfac_pos : (0 : ℝ) < (km.1 ! : ℝ) := Nat.cast_pos.mpr km.1.factorial_pos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_pow, abs_of_pos hfac_pos, abs_pow]
    gcongr; exact abs_ring_choose_le_multichoose α km.1 km.2
  have htot : HasSum F ((1 - u) ^ (-(α + 1)) * Real.exp (-x * u / (1 - u))) := by
    rw [hF_sum.hasSum_iff, hF_sum.tsum_prod' (fun k ↦ (hrow k).summable)]
    simp_rw [(hrow _).tsum_eq]
    have he : HasSum (fun k : ℕ ↦ (-x * u / (1 - u)) ^ k / (k ! : ℝ))
        (Real.exp (-x * u / (1 - u))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-x * u / (1 - u))
    exact (he.mul_left _).tsum_eq
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.val
      invFun := fun km ↦ ⟨km.1 + km.2, ⟨km, mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hkm⟩⟩ ↦ by obtain rfl := mem_antidiagonal.mp hkm; rfl
      right_inv := fun _ ↦ rfl }
  refine ((e.hasSum_iff.mpr htot).sigma fun n ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
  symm; change (∑ b : ↥(antidiagonal n), F b.val) = _
  rw [Finset.sum_coe_sort (antidiagonal n) F,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ F (k, m)),
    genLaguerre_def, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk); dsimp only [F]
  rw [Nat.add_sub_of_le hkn, show α + (k : ℝ) + ((n - k : ℕ) : ℝ) = α + n by
    rw [Nat.cast_sub hkn]; ring]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

/-! ### 2. Feldheim Monomial Product Formula -/

/-- The `l`-th scaled Feldheim monomial coefficient of `genLaguerre K α p * genLaguerre K β q`,
guarded against natural-number truncated subtraction. -/
noncomputable def genLaguerreFeldheimCoeff {K : Type*} [Field K] [CharZero K]
    (α β : K) (p q l : ℕ) : K :=
  (-1 : K) ^ l * ∑ i ∈ Finset.range (l + 1), if i ≤ p ∧ l ≤ q + i then
    (l.choose i : K) * Ring.choose (β + q) (q + i - l) * Ring.choose (α + p) (p - i) else 0

/-- Definitional expansion of `Polynomial.genLaguerreFeldheimCoeff`. -/
theorem genLaguerreFeldheimCoeff_def {K : Type*} [Field K] [CharZero K]
    (α β : K) (p q l : ℕ) :
    genLaguerreFeldheimCoeff α β p q l = (-1 : K) ^ l * ∑ i ∈ Finset.range (l + 1),
      if i ≤ p ∧ l ≤ q + i then
        (l.choose i : K) * Ring.choose (β + q) (q + i - l) * Ring.choose (α + p) (p - i)
      else 0 := by rfl

/-- Constant-degree (`l = 0`) Feldheim coefficient. -/
@[simp, grind =]
theorem genLaguerreFeldheimCoeff_zero {K : Type*} [Field K] [CharZero K] (α β : K) (p q : ℕ) :
    genLaguerreFeldheimCoeff α β p q 0 = Ring.choose (β + q) q * Ring.choose (α + p) p := by
  simp [genLaguerreFeldheimCoeff_def]

/-- Above degree `p + q`, `genLaguerreFeldheimCoeff α β p q l` vanishes. -/
@[simp, grind =]
theorem genLaguerreFeldheimCoeff_of_gt {K : Type*} [Field K] [CharZero K]
    (α β : K) {p q l : ℕ} (hl : p + q < l) : genLaguerreFeldheimCoeff α β p q l = 0 := by
  rw [genLaguerreFeldheimCoeff_def, sum_eq_zero fun i _ ↦ ?_, mul_zero]; rw [ite_eq_right]; omega

/-- Equivalence of `genLaguerreFeldheimCoeff` with the `ℤ`-indexed lower-index binomial convention
where negative lower indices evaluate to `0`. -/
theorem genLaguerreFeldheimCoeff_eq_sum_int {K : Type*} [Field K] [CharZero K]
    (α β : K) (p q l : ℕ) :
    genLaguerreFeldheimCoeff α β p q l = (-1 : K) ^ l * ∑ i ∈ Finset.range (l + 1),
      (l.choose i : K) *
        (if 0 ≤ (q : ℤ) + i - l then Ring.choose (β + q) ((q : ℤ) + i - l).toNat else 0) *
        (if 0 ≤ (p : ℤ) - i then Ring.choose (α + p) ((p : ℤ) - i).toNat else 0) := by
  rw [genLaguerreFeldheimCoeff_def]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ≤ p ∧ l ≤ q + i
  · rw [ite_eq_left h, ite_eq_left (by omega : 0 ≤ (q : ℤ) + i - l),
      ite_eq_left (by omega : 0 ≤ (p : ℤ) - i),
      show ((q : ℤ) + i - l).toNat = q + i - l by omega,
      show ((p : ℤ) - i).toNat = p - i by omega]
  · rw [ite_eq_right h]
    by_cases hp : i ≤ p
    · rw [ite_eq_right (by omega : ¬ 0 ≤ (q : ℤ) + i - l), mul_zero, zero_mul]
    · rw [ite_eq_right (by omega : ¬ 0 ≤ (p : ℤ) - i), mul_zero]

/-- Closed-form `l`-th coefficient of `genLaguerre K α p * genLaguerre K β q`. -/
theorem coeff_genLaguerre_mul {K : Type*} [Field K] [CharZero K] (α β : K) (p q l : ℕ) :
    (genLaguerre K α p * genLaguerre K β q).coeff l =
      genLaguerreFeldheimCoeff α β p q l / (l ! : K) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (genLaguerre K α p).coeff i * (genLaguerre K β q).coeff j),
    genLaguerreFeldheimCoeff_def, mul_div_assoc, sum_div, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hil := Nat.lt_succ_iff.mp (mem_range.mp hi); rw [coeff_genLaguerre, coeff_genLaguerre]
  by_cases h : i ≤ p ∧ l ≤ q + i
  · rw [ite_eq_left h.1, ite_eq_left (by omega : l - i ≤ q), ite_eq_left h,
      show q - (l - i) = q + i - l by omega]
    have hfac := choose_mul_fact_cast (K := K) hil
    have hif : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hlif : ((l - i)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (l - i).factorial_ne_zero
    have hlf : (l ! : K) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hp1 : (-1 : K) ^ i * (-1 : K) ^ (l - i) = (-1 : K) ^ l := by
      rw [← pow_add, Nat.add_sub_of_le hil]
    field_simp [hif, hlif, hlf]
    linear_combination Ring.choose (α + p) (p - i) * Ring.choose (β + q) (q + i - l) *
      ((l ! : K) * hp1 - (-1 : K) ^ l * hfac)
  · rw [ite_eq_right h, zero_div, mul_zero]
    by_cases hp : i ≤ p
    · rw [ite_eq_right (by omega : ¬ l - i ≤ q), mul_zero]
    · rw [ite_eq_right hp, zero_mul]

/-- **Feldheim's monomial product formula** for generalized Laguerre polynomials:
`L_p^{(α)}(X) * L_q^{(β)}(X) = ∑ l ∈ range (p + q + 1), C (c_l / l !) * X ^ l`. -/
theorem genLaguerre_mul_eq_sum_feldheim {K : Type*} [Field K] [CharZero K] (α β : K) (p q : ℕ) :
    genLaguerre K α p * genLaguerre K β q =
      ∑ l ∈ Finset.range (p + q + 1),
        C (genLaguerreFeldheimCoeff α β p q l / (l ! : K)) * X ^ l := by
  ext l; rw [coeff_genLaguerre_mul, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hl : l ≤ p + q
  · rw [sum_eq_single l (fun k _ hkl ↦ ite_eq_right hkl.symm)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hl)) hnot), ite_eq_left rfl]
  · rw [genLaguerreFeldheimCoeff_of_gt α β (not_le.mp hl), zero_div, eq_comm]
    exact sum_eq_zero fun k hk ↦ ite_eq_right (by have := mem_range.mp hk; omega)

/-! ### 3. Gradshteyn–Ryzhik Laplace–Laguerre Integrals -/

private lemma integrableOn_exp_neg_mul_rpow_pow {β s : ℝ} (hβ : -1 < β) (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * x ^ β * x ^ k) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := β + k + 1) (r := s) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs
  refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast, ← neg_mul]; ring

private lemma integral_exp_neg_mul_rpow_pow {β s : ℝ} (hβ : -1 < β) (hs : 0 < s) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * x ^ k =
      Real.Gamma (β + 1) * (ascPochhammer ℝ k).eval (β + 1) * s ^ (-(β + 1)) * (s⁻¹) ^ k := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := β + k + 1) (r := s) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * x ^ k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (β + k + 1 - 1) * Real.exp (-(s * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast, neg_mul]; ring
  have hG := Real.Gamma_add_nat_div_Gamma_eq (β + 1)
    (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) (n := k)
  rw [div_eq_iff (Real.Gamma_pos_of_pos (by linarith)).ne',
    show β + 1 + (k : ℝ) = β + k + 1 by ring] at hG
  rw [hcongr, h, one_div, Real.inv_rpow hs.le, hG,
    show (s ^ (β + k + 1))⁻¹ = s ^ (-(β + 1)) * (s⁻¹) ^ k by
      rw [show β + (k : ℝ) + 1 = (β + 1) + k by ring, Real.rpow_add hs, Real.rpow_natCast,
        mul_inv, ← Real.rpow_neg hs.le, inv_pow]]; ring

private lemma integrableOn_exp_neg_mul_rpow_poly {β s : ℝ} (hβ : -1 < β) (hs : 0 < s) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * x ^ β * P.eval x) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum (range (P.natDegree + 1)) fun i _ ↦
      (integrableOn_exp_neg_mul_rpow_pow hβ hs i).const_mul (P.coeff i))
    (fun x _ ↦ by rw [eval_eq_sum_range, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)
    measurableSet_Ioi

private lemma tendsto_rpow_exp_neg_two_poly_atTop (c : ℝ) (P : ℝ[X]) :
    Tendsto (fun x : ℝ ↦ x ^ c * Real.exp (-2 * x) * P.eval x) atTop (𝓝 0) := by
  have hsum : Tendsto (fun x : ℝ ↦ ∑ i ∈ range (P.natDegree + 1),
      P.coeff i * (x ^ (c + i) * Real.exp (-(2 : ℝ) * x))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ range (P.natDegree + 1), (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun i _ ↦ by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c + i) 2 two_pos).const_mul _
  refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [eval_eq_sum_range, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [Real.rpow_add hx, Real.rpow_natCast]; ring

/-- Integrability of `x ↦ exp (-s * x) * x ^ β * L_j^{(α)}(x)` on `(0, ∞)` for `-1 < β`, `0 < s`. -/
theorem integrableOn_exp_neg_mul_rpow_mul_genLaguerre (α : ℝ) {β s : ℝ} (hβ : -1 < β)
    (hs : 0 < s) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * x ^ β * (genLaguerre ℝ α j).eval x) (Set.Ioi 0) :=
  integrableOn_exp_neg_mul_rpow_poly hβ hs (genLaguerre ℝ α j)

/-- **Gradshteyn–Ryzhik Laplace–Laguerre integral**: for `j : ℕ`, `-1 < β`, `0 < s`, and
`∀ r < j, α + 1 + r ≠ 0`,
`∫_{0}^{∞} exp (-s x) x^β L_j^{(α)}(x) dx =
  Γ(β + 1) * choose (α + j) j * s^{-(β + 1)} * ₂F₁(-j, β + 1; α + 1; s⁻¹)`. -/
theorem integral_exp_neg_mul_rpow_mul_genLaguerre {α β s : ℝ} (j : ℕ)
    (hα : ∀ r < j, α + 1 + (r : ℝ) ≠ 0) (hβ : -1 < β) (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * (genLaguerre ℝ α j).eval x =
      Real.Gamma (β + 1) * Ring.choose (α + j) j * s ^ (-(β + 1)) *
        ordinaryHypergeometric (-(j : ℝ)) (β + 1) (α + 1) s⁻¹ := by
  have hexp : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * (genLaguerre ℝ α j).eval x =
      ∑ k ∈ range (j + 1), ((-1 : ℝ) ^ k * Ring.choose (α + j) (j - k) / (k ! : ℝ)) *
        (Real.Gamma (β + 1) * (ascPochhammer ℝ k).eval (β + 1) * s ^ (-(β + 1)) * (s⁻¹) ^ k) := by
    calc ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * (genLaguerre ℝ α j).eval x
        = ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ range (j + 1),
            ((-1 : ℝ) ^ k * Ring.choose (α + j) (j - k) / (k ! : ℝ)) *
              (Real.exp (-s * x) * x ^ β * x ^ k) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
            rw [genLaguerre_def, eval_finsetSum, mul_sum]
            exact sum_congr rfl fun _ _ ↦ by simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
      _ = ∑ k ∈ range (j + 1), ∫ x in Set.Ioi (0 : ℝ),
            ((-1 : ℝ) ^ k * Ring.choose (α + j) (j - k) / (k ! : ℝ)) *
              (Real.exp (-s * x) * x ^ β * x ^ k) :=
          integral_finsetSum _ fun k _ ↦ (integrableOn_exp_neg_mul_rpow_pow hβ hs k).const_mul _
      _ = _ := sum_congr rfl fun k _ ↦ by
          rw [integral_const_mul, integral_exp_neg_mul_rpow_pow hβ hs k]
  rw [hexp, ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := j) ![α + 1] s⁻¹
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_; have hkj := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient,
    ordinaryHypergeometricCoefficient]
  have hpoch_ne : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨r, hrk, hr0⟩; exact hα r (lt_of_lt_of_le hrk hkj) (by linear_combination hr0)
  have hsplit : (ascPochhammer ℝ k).eval (α + 1) *
      (((j - k)! : ℝ) * Ring.choose (α + j) (j - k)) = (j ! : ℝ) * Ring.choose (α + j) j := by
    have hf1 := factorial_mul_ring_choose (α + 1) j
    rw [show α + 1 + (j : ℝ) - 1 = α + j by ring] at hf1
    have hf2 := factorial_mul_ring_choose (α + 1 + (k : ℝ)) (j - k)
    rw [show α + 1 + (k : ℝ) + ((j - k : ℕ) : ℝ) - 1 = α + j by rw [Nat.cast_sub hkj]; ring] at hf2
    have hmul := congrArg (eval (α + 1)) (ascPochhammer_mul ℝ k (j - k))
    rw [eval_mul, show (X + (k : ℝ[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hkj] at hmul
    rw [hf1, hf2, hmul]
  have hneg_j : (ascPochhammer ℝ k).eval (-(j : ℝ)) * ((j - k)! : ℝ) =
      (-1 : ℝ) ^ k * (j ! : ℝ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (j : ℝ) k, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hfac := choose_mul_fact_cast (K := ℝ) hkj; push_cast; rw [← hfac]; ring
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hjkf : ((j - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j - k).factorial_ne_zero
  have hratio : (-1 : ℝ) ^ k * Ring.choose (α + j) (j - k) =
      Ring.choose (α + j) j * (ascPochhammer ℝ k).eval (-(j : ℝ)) /
        (ascPochhammer ℝ k).eval (α + 1) := by
    rw [eq_div_iff hpoch_ne]; refine mul_right_cancel₀ hjkf ?_
    calc (-1 : ℝ) ^ k * Ring.choose (α + j) (j - k) * (ascPochhammer ℝ k).eval (α + 1) *
            ((j - k)! : ℝ)
        = (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval (α + 1) *
            (((j - k)! : ℝ) * Ring.choose (α + j) (j - k))) := by ring
      _ = (-1 : ℝ) ^ k * ((j ! : ℝ) * Ring.choose (α + j) j) := by rw [hsplit]
      _ = Ring.choose (α + j) j * ((-1 : ℝ) ^ k * (j ! : ℝ)) := by ring
      _ = Ring.choose (α + j) j * (ascPochhammer ℝ k).eval (-(j : ℝ)) * ((j - k)! : ℝ) := by
          rw [← hneg_j]; ring
  rw [hratio]; field_simp [hkf, hpoch_ne]

/-- Gamma-ratio formulation of `integral_exp_neg_mul_rpow_mul_genLaguerre` for `-1 < α`. -/
theorem integral_exp_neg_mul_rpow_mul_genLaguerre_of_gt_neg_one {α β s : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (hs : 0 < s) (j : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * x ^ β * (genLaguerre ℝ α j).eval x =
      Real.Gamma (β + 1) * Real.Gamma (α + j + 1) / ((j ! : ℝ) * Real.Gamma (α + 1)) *
        s ^ (-(β + 1)) * ordinaryHypergeometric (-(j : ℝ)) (β + 1) (α + 1) s⁻¹ := by
  rw [integral_exp_neg_mul_rpow_mul_genLaguerre j
    (fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) r]) hβ hs]
  have hG := Gamma_add_nat_add_one_div_factorial hα j
  have hGa1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hch : Ring.choose (α + j) j = Real.Gamma (α + j + 1) / ((j ! : ℝ) * Real.Gamma (α + 1)) := by
    field_simp [hGa1, hjf] at hG ⊢; linear_combination hG.symm
  rw [hch]; ring

/-- Differential-shift identity `(L_k^{(α)})' - L_k^{(α)} = -L_k^{(α + 1)}` for all `k : ℕ`. -/
theorem derivative_genLaguerre_sub_self {K : Type*} [Field K] [CharZero K] (α : K) (k : ℕ) :
    (genLaguerre K α k).derivative - genLaguerre K α k = -genLaguerre K (α + 1) k := by
  cases k with
  | zero => simp
  | succ m => rw [derivative_genLaguerre_succ K α m, genLaguerre_succ_eq_sub K α m]; ring

private lemma integral_rpow_exp_neg_two_step {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    ((j : ℝ) + 1) * (∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-2 * x) *
      (genLaguerre ℝ α (j + 1)).eval x * (genLaguerre ℝ α k).eval x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (α + 1) * Real.exp (-2 * x) *
        (genLaguerre ℝ (α + 1) j).eval x * (genLaguerre ℝ (α + 1) k).eval x := by
  let F : ℝ → ℝ := fun x ↦ (x ^ (α + 1) * Real.exp (-x) * (genLaguerre ℝ (α + 1) j).eval x) *
    (Real.exp (-x) * (genLaguerre ℝ α k).eval x)
  let F' : ℝ → ℝ := fun x ↦ ((j : ℝ) + 1) * (x ^ α * Real.exp (-2 * x) *
      (genLaguerre ℝ α (j + 1)).eval x * (genLaguerre ℝ α k).eval x) -
    x ^ (α + 1) * Real.exp (-2 * x) * (genLaguerre ℝ (α + 1) j).eval x *
      (genLaguerre ℝ (α + 1) k).eval x
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hrpow : Continuous fun x : ℝ ↦ x ^ (α + 1) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    exact (((hrpow.mul (Real.continuous_exp.comp continuous_neg)).mul
      (genLaguerre ℝ (α + 1) j).continuous).mul
      ((Real.continuous_exp.comp continuous_neg).mul
        (genLaguerre ℝ α k).continuous)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x (hx : 0 < x) ↦ by
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t) *
        (genLaguerre ℝ (α + 1) j).eval t)
        (((j : ℝ) + 1) * x ^ α * Real.exp (-x) * (genLaguerre ℝ α (j + 1)).eval x) x := by
      have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
        simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')
      refine ((hd_pow.mul hd_exp).mul ((genLaguerre ℝ (α + 1) j).hasDerivAt x)).congr_deriv ?_
      have hlad := congrArg (eval x) (X_mul_derivative_genLaguerre_add_mul ℝ α j)
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad; dsimp only [Pi.mul_apply]
      rw [show x ^ (α + 1) = x * x ^ α by rw [Real.rpow_add hx, Real.rpow_one, mul_comm]]
      linear_combination x ^ α * Real.exp (-x) * hlad
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ α k).eval t)
        (-Real.exp (-x) * (genLaguerre ℝ (α + 1) k).eval x) x := by
      refine (hd_exp.mul ((genLaguerre ℝ α k).hasDerivAt x)).congr_deriv ?_
      have hds := congrArg (eval x) (derivative_genLaguerre_sub_self α k)
      simp only [eval_sub, eval_neg] at hds; linear_combination Real.exp (-x) * hds
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [F']
    have hexp2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (((j : ℝ) + 1) * x ^ α * (genLaguerre ℝ α (j + 1)).eval x *
      (genLaguerre ℝ α k).eval x - x ^ (α + 1) * (genLaguerre ℝ (α + 1) j).eval x *
      (genLaguerre ℝ (α + 1) k).eval x) * hexp2
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ α * Real.exp (-2 * x) *
      (genLaguerre ℝ α (j + 1)).eval x * (genLaguerre ℝ α k).eval x) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_poly hα two_pos
      (genLaguerre ℝ α (j + 1) * genLaguerre ℝ α k)).congr_fun
      (fun x _ ↦ by simp only [eval_mul]; ring) measurableSet_Ioi
  have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-2 * x) *
      (genLaguerre ℝ (α + 1) j).eval x * (genLaguerre ℝ (α + 1) k).eval x) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_poly (β := α + 1) (by linarith) two_pos
      (genLaguerre ℝ (α + 1) j * genLaguerre ℝ (α + 1) k)).congr_fun
      (fun x _ ↦ by simp only [eval_mul]; ring) measurableSet_Ioi
  have htend : Tendsto F atTop (𝓝 0) :=
    (tendsto_rpow_exp_neg_two_poly_atTop (α + 1)
      (genLaguerre ℝ (α + 1) j * genLaguerre ℝ α k)).congr fun x ↦ by
      dsimp only [F]; rw [eval_mul, show Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((hint1.const_mul ((j : ℝ) + 1)).sub hint2) htend
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  rw [hF0, sub_zero, integral_sub (hint1.const_mul ((j : ℝ) + 1)) hint2,
    integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

private lemma factorial_mul_integral_rpow_exp_neg_two (j : ℕ) : ∀ {α : ℝ}, -1 < α → ∀ k : ℕ,
    (j ! : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-2 * x) *
      (genLaguerre ℝ α j).eval x * (genLaguerre ℝ α k).eval x) =
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ (α + j) * Real.exp (-2 * x) * (genLaguerre ℝ (α + j) k).eval x := by
  induction j with
  | zero => intro α _ k; simp
  | succ j ih =>
    intro α hα k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((j : ℝ) + 1),
      mul_assoc, integral_rpow_exp_neg_two_step hα j k, ih (by linarith : -1 < α + 1) k]
    simp [add_assoc, add_comm 1 (j : ℝ)]

/-- **Gradshteyn–Ryzhik diagonal-scale product integral**: for `-1 < α` and `j, k : ℕ`,
`∫_{0}^{∞} x^α exp (-2 x) L_j^{(α)}(x) L_k^{(α)}(x) dx =
  Γ(j + k + α + 1) / (j! * k! * 2^{j + k} * 2^{α + 1})`. -/
theorem integral_rpow_mul_exp_neg_two_mul_genLaguerre_mul {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      x ^ α * Real.exp (-2 * x) * (genLaguerre ℝ α j).eval x * (genLaguerre ℝ α k).eval x =
      Real.Gamma (j + k + α + 1) /
        ((j ! : ℝ) * (k ! : ℝ) * (2 : ℝ) ^ (j + k) * (2 : ℝ) ^ (α + 1)) := by
  have hj_step := factorial_mul_integral_rpow_exp_neg_two j hα k
  have hk_step := factorial_mul_integral_rpow_exp_neg_two k
    (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < α + j) 0
  simp only [genLaguerre_zero, eval_one, mul_one] at hk_step
  have hbase : ∫ x in Set.Ioi (0 : ℝ), x ^ (α + j + k) * Real.exp (-2 * x) =
      Real.Gamma (j + k + α + 1) / ((2 : ℝ) ^ (j + k) * (2 : ℝ) ^ (α + 1)) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := j + k + α + 1) (r := 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]) two_pos
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ (α + j + k) * Real.exp (-2 * x) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ ((j : ℝ) + k + α + 1 - 1) * Real.exp (-(2 * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]; congr 2; ring
    rw [hcongr, h, one_div, Real.inv_rpow two_pos.le,
      show (2 : ℝ) ^ ((j : ℝ) + k + α + 1) = (2 : ℝ) ^ (j + k) * (2 : ℝ) ^ (α + 1) by
        rw [show (j : ℝ) + k + α + 1 = ((j + k : ℕ) : ℝ) + (α + 1) by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_natCast], inv_mul_eq_div]
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2ne : (2 : ℝ) ^ (j + k) * (2 : ℝ) ^ (α + 1) ≠ 0 := by positivity
  rw [← hj_step, hbase] at hk_step
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hjf hkf) (by positivity))
    (by positivity))]
  rw [eq_div_iff h2ne] at hk_step; linear_combination hk_step

/-- Concrete benchmark evaluation at `α = 0`, `j = k = 1`:
`∫_{0}^{∞} exp (-2 x) (L_1^{(0)}(x))^2 dx = 1 / 4`. -/
theorem integral_exp_neg_two_mul_genLaguerre_one_sq :
    ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-2 * x) * (genLaguerre ℝ 0 1).eval x * (genLaguerre ℝ 0 1).eval x = 1 / 4 := by
  have h := integral_rpow_mul_exp_neg_two_mul_genLaguerre_mul (α := 0) (by norm_num) 1 1
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-2 * x) * (genLaguerre ℝ 0 1).eval x * (genLaguerre ℝ 0 1).eval x =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (0 : ℝ) * Real.exp (-2 * x) *
        (genLaguerre ℝ 0 1).eval x * (genLaguerre ℝ 0 1).eval x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, h, show ((1 : ℕ) : ℝ) + (1 : ℕ) + 0 + 1 = (2 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  norm_num

end Polynomial
