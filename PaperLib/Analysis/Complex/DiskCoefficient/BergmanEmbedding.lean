/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Analysis.Complex.DiskCoefficient.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.NatAntidiagonal
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Polynomial Hardy-to-Bergman Embeddings $H^r(\mathbb{D}) \hookrightarrow A^{2r}(\mathbb{D})$

Defines polynomial embeddings `Complex.DiskBergmanSpace.ofPoly` and
`Complex.DiskHardySpace.ofPoly` into the disc Bergman and Hardy spaces, and establishes the
contractive polynomial embeddings $\|P\|_{A^4} \le \|P\|_{H^2}$ and
$\|P\|_{A^{2r}} \le \|P\|_{H^r}$ for all $r \ge 1$.

## Main declarations

* `Complex.DiskBergmanSpace.ofPoly`, `Complex.DiskHardySpace.ofPoly`:
  canonical polynomial embeddings into `DiskBergmanSpace p` and `DiskHardySpace p`.
* `Complex.DiskBergmanSpace.norm_ofPoly_two_sq`:
  explicit $A^2$-norm formula `‖ofPoly 2 Q‖ ^ (2 : ℝ) = ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1)`.
* `Complex.DiskBergmanSpace.norm_ofPoly_four_le_hardy_two`:
  contractive polynomial embedding `‖ofPoly 4 P‖ ≤ ‖DiskHardySpace.ofPoly 2 P‖`.
* `Complex.DiskBergmanSpace.norm_ofPoly_two_mul_le_hardy`:
  contractive polynomial embedding `‖ofPoly (2 * r) P‖ ≤ ‖DiskHardySpace.ofPoly r P‖` for
  `1 ≤ r`.
* `Complex.DiskBergmanSpace.norm_sum_monomial_four_le_hardy_two`,
  `Complex.DiskBergmanSpace.norm_sum_monomial_two_mul_le_hardy`:
  `Finset ℕ` monomial-sum corollaries for `∑ k ∈ s, a k • monomial ... k`.

## References

* Mostafa Hassanlou, Hamid Vaezi, *Weighted composition operators on weak vector-valued weighted
  Bergman spaces and Hardy spaces*, arXiv:1211.6399 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

/-! ### Section 1: Polynomial Embeddings into `DiskBergmanSpace` and `DiskHardySpace` -/

namespace Complex.DiskBergmanSpace

private lemma sum_apply_eq {ι : Type*} {p : ℝ} (s : Finset ι) (f : ι → DiskBergmanSpace p)
    (z : ℂ) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Embed a complex polynomial `P : Polynomial ℂ` into `DiskBergmanSpace p` via
`∑ k ∈ P.support, P.coeff k • monomial p k`. -/
def ofPoly (p : ℝ) (P : Polynomial ℂ) : DiskBergmanSpace p :=
  ∑ k ∈ P.support, P.coeff k • monomial p k

/-- Definitional expansion of `DiskBergmanSpace.ofPoly`. -/
theorem ofPoly_def (p : ℝ) (P : Polynomial ℂ) :
    ofPoly p P = ∑ k ∈ P.support, P.coeff k • monomial p k :=
  rfl

/-- Evaluation of `DiskBergmanSpace.ofPoly p P` on `Metric.ball (0 : ℂ) 1` equals `P.eval z`. -/
@[simp, grind =]
theorem ofPoly_apply_of_mem (p : ℝ) (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPoly p P z = P.eval z := by
  rw [ofPoly_def, sum_apply_eq, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, monomial_apply_of_mem p k hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskBergmanSpace.ofPoly p P` vanishes. -/
@[grind =]
theorem ofPoly_apply_of_notMem (p : ℝ) (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : ofPoly p P z = 0 :=
  (ofPoly p P).apply_of_notMem hz

/-- Expand `DiskBergmanSpace.ofPoly p P` as a sum over any finset containing `P.support`. -/
theorem ofPoly_eq_sum (p : ℝ) (P : Polynomial ℂ) {s : Finset ℕ}
    (hs : P.support ⊆ s) : ofPoly p P = ∑ k ∈ s, P.coeff k • monomial p k := by
  rw [ofPoly_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by
    rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

/-- `DiskBergmanSpace.ofPoly` sends `0` to `0`. -/
@[simp]
theorem ofPoly_zero (p : ℝ) : ofPoly p 0 = 0 := by
  rw [ofPoly_def, Polynomial.support_zero, Finset.sum_empty]

/-- `DiskBergmanSpace.ofPoly` preserves addition. -/
@[simp]
theorem ofPoly_add (p : ℝ) (P Q : Polynomial ℂ) :
    ofPoly p (P + Q) = ofPoly p P + ofPoly p Q := by
  rw [ofPoly_eq_sum p (P + Q) Polynomial.support_add,
    ofPoly_eq_sum p P Finset.subset_union_left,
    ofPoly_eq_sum p Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_add, add_smul]

/-- `DiskBergmanSpace.ofPoly` preserves negation. -/
@[simp]
theorem ofPoly_neg (p : ℝ) (P : Polynomial ℂ) :
    ofPoly p (-P) = -ofPoly p P := by
  rw [ofPoly_def, Polynomial.support_neg, ofPoly_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_neg, neg_smul]

/-- `DiskBergmanSpace.ofPoly` preserves subtraction. -/
@[simp]
theorem ofPoly_sub (p : ℝ) (P Q : Polynomial ℂ) :
    ofPoly p (P - Q) = ofPoly p P - ofPoly p Q := by
  rw [sub_eq_add_neg, ofPoly_add, ofPoly_neg, sub_eq_add_neg]

/-- `DiskBergmanSpace.ofPoly` preserves complex scalar multiplication. -/
@[simp]
theorem ofPoly_smul (p : ℝ) (c : ℂ) (P : Polynomial ℂ) :
    ofPoly p (c • P) = c • ofPoly p P := by
  rw [ofPoly_eq_sum p (c • P) (Polynomial.support_smul c P), ofPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_smul]

/-- `DiskBergmanSpace.ofPoly` sends `Polynomial.monomial n c` to `c • monomial p n`. -/
@[simp]
theorem ofPoly_monomial (p : ℝ) (n : ℕ) (c : ℂ) :
    ofPoly p (Polynomial.monomial n c) = c • monomial p n := by
  rw [ofPoly_eq_sum p (Polynomial.monomial n c) (Polynomial.support_monomial_subset n c),
    Finset.sum_singleton, Polynomial.coeff_monomial_same]

/-- `DiskBergmanSpace.ofPoly` sends `C c * X ^ n` to `c • monomial p n`. -/
@[simp]
theorem ofPoly_C_mul_X_pow (p : ℝ) (c : ℂ) (n : ℕ) :
    ofPoly p (Polynomial.C c * Polynomial.X ^ n) = c • monomial p n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, ofPoly_monomial]

/-- `DiskBergmanSpace.ofPoly` sends `X ^ n` to `monomial p n`. -/
@[simp]
theorem ofPoly_X_pow (p : ℝ) (n : ℕ) :
    ofPoly p (Polynomial.X ^ n) = monomial p n := by
  simpa using ofPoly_C_mul_X_pow p 1 n

/-- `DiskBergmanSpace.ofPoly` sends `C c` to `c • monomial p 0`. -/
@[simp]
theorem ofPoly_C (p : ℝ) (c : ℂ) :
    ofPoly p (Polynomial.C c) = c • monomial p 0 := by
  simpa using ofPoly_C_mul_X_pow p c 0

/-- `DiskBergmanSpace.ofPoly` sends `1` to `monomial p 0`. -/
@[simp]
theorem ofPoly_one (p : ℝ) : ofPoly p 1 = monomial p 0 := by
  simpa using ofPoly_C p 1

/-- Any finite linear combination of Bergman monomials equals `DiskBergmanSpace.ofPoly` of the
corresponding polynomial. -/
theorem sum_monomial_eq_ofPoly (p : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ s, a k • monomial p k) = ofPoly p (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ofPoly_add, ofPoly_C_mul_X_pow, ih]

end Complex.DiskBergmanSpace

namespace Complex.DiskHardySpace

private lemma sum_apply_eq {ι : Type*} {p : ℝ} [Fact (1 ≤ p)] (s : Finset ι)
    (f : ι → DiskHardySpace p) (z : ℂ) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Embed a complex polynomial `P : Polynomial ℂ` into `DiskHardySpace p` via
`∑ k ∈ P.support, P.coeff k • monomial p k`. -/
def ofPoly (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) : DiskHardySpace p :=
  ∑ k ∈ P.support, P.coeff k • monomial p k

/-- Definitional expansion of `DiskHardySpace.ofPoly`. -/
theorem ofPoly_def (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    ofPoly p P = ∑ k ∈ P.support, P.coeff k • monomial p k :=
  rfl

/-- Evaluation of `DiskHardySpace.ofPoly p P` on `Metric.ball (0 : ℂ) 1` equals `P.eval z`. -/
@[simp, grind =]
theorem ofPoly_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPoly p P z = P.eval z := by
  rw [ofPoly_def, sum_apply_eq, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, monomial_apply_of_mem k hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskHardySpace.ofPoly p P` vanishes. -/
@[simp, grind =]
theorem ofPoly_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : ofPoly p P z = 0 :=
  (ofPoly p P).eq_zero_of_notMem hz

/-- Expand `DiskHardySpace.ofPoly p P` as a sum over any finset containing `P.support`. -/
theorem ofPoly_eq_sum (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) {s : Finset ℕ}
    (hs : P.support ⊆ s) : ofPoly p P = ∑ k ∈ s, P.coeff k • monomial p k := by
  rw [ofPoly_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by
    rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

/-- `DiskHardySpace.ofPoly` sends `0` to `0`. -/
@[simp]
theorem ofPoly_zero (p : ℝ) [Fact (1 ≤ p)] : ofPoly p 0 = 0 := by
  rw [ofPoly_def, Polynomial.support_zero, Finset.sum_empty]

/-- `DiskHardySpace.ofPoly` preserves addition. -/
@[simp]
theorem ofPoly_add (p : ℝ) [Fact (1 ≤ p)] (P Q : Polynomial ℂ) :
    ofPoly p (P + Q) = ofPoly p P + ofPoly p Q := by
  rw [ofPoly_eq_sum p (P + Q) Polynomial.support_add,
    ofPoly_eq_sum p P Finset.subset_union_left,
    ofPoly_eq_sum p Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_add, add_smul]

/-- `DiskHardySpace.ofPoly` preserves negation. -/
@[simp]
theorem ofPoly_neg (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) :
    ofPoly p (-P) = -ofPoly p P := by
  rw [ofPoly_def, Polynomial.support_neg, ofPoly_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_neg, neg_smul]

/-- `DiskHardySpace.ofPoly` preserves subtraction. -/
@[simp]
theorem ofPoly_sub (p : ℝ) [Fact (1 ≤ p)] (P Q : Polynomial ℂ) :
    ofPoly p (P - Q) = ofPoly p P - ofPoly p Q := by
  rw [sub_eq_add_neg, ofPoly_add, ofPoly_neg, sub_eq_add_neg]

/-- `DiskHardySpace.ofPoly` preserves complex scalar multiplication. -/
@[simp]
theorem ofPoly_smul (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (P : Polynomial ℂ) :
    ofPoly p (c • P) = c • ofPoly p P := by
  rw [ofPoly_eq_sum p (c • P) (Polynomial.support_smul c P), ofPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_smul]

/-- `DiskHardySpace.ofPoly` sends `Polynomial.monomial n c` to `c • monomial p n`. -/
@[simp]
theorem ofPoly_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (c : ℂ) :
    ofPoly p (Polynomial.monomial n c) = c • monomial p n := by
  rw [ofPoly_eq_sum p (Polynomial.monomial n c) (Polynomial.support_monomial_subset n c),
    Finset.sum_singleton, Polynomial.coeff_monomial_same]

/-- `DiskHardySpace.ofPoly` sends `C c * X ^ n` to `c • monomial p n`. -/
@[simp]
theorem ofPoly_C_mul_X_pow (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) (n : ℕ) :
    ofPoly p (Polynomial.C c * Polynomial.X ^ n) = c • monomial p n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, ofPoly_monomial]

/-- `DiskHardySpace.ofPoly` sends `X ^ n` to `monomial p n`. -/
@[simp]
theorem ofPoly_X_pow (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    ofPoly p (Polynomial.X ^ n) = monomial p n := by
  simpa using ofPoly_C_mul_X_pow p 1 n

/-- `DiskHardySpace.ofPoly` sends `C c` to `c • monomial p 0`. -/
@[simp]
theorem ofPoly_C (p : ℝ) [Fact (1 ≤ p)] (c : ℂ) :
    ofPoly p (Polynomial.C c) = c • monomial p 0 := by
  simpa using ofPoly_C_mul_X_pow p c 0

/-- `DiskHardySpace.ofPoly` sends `1` to `monomial p 0`. -/
@[simp]
theorem ofPoly_one (p : ℝ) [Fact (1 ≤ p)] : ofPoly p 1 = monomial p 0 := by
  simpa using ofPoly_C p 1

/-- Any finite linear combination of Hardy monomials equals `DiskHardySpace.ofPoly` of the
corresponding polynomial. -/
theorem sum_monomial_eq_ofPoly (p : ℝ) [Fact (1 ≤ p)] (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ s, a k • monomial p k) = ofPoly p (∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ofPoly_add, ofPoly_C_mul_X_pow, ih]

/-- The `n`-th Taylor coefficient of `DiskHardySpace.ofPoly p P` equals `P.coeff n`. -/
@[simp]
theorem taylorCoeffCLM_ofPoly (p : ℝ) [Fact (1 ≤ p)] (P : Polynomial ℂ) (n : ℕ) :
    taylorCoeffCLM p n (ofPoly p P) = P.coeff n := by
  classical
  rw [ofPoly_def, map_sum]
  have hsum : (∑ k ∈ P.support, taylorCoeffCLM p n (P.coeff k • monomial p k)) =
      ∑ k ∈ P.support, if n = k then P.coeff k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, taylorCoeffCLM_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hn).symm

end Complex.DiskHardySpace

/-! ### Section 2: Embedding $H^2(\mathbb{D}) \hookrightarrow A^4(\mathbb{D})$ -/

namespace Complex.DiskBergmanSpace

private lemma integral_star_pow_mul_pow_diskAreaMeasure (m n : ℕ) :
    ∫ z, star (z ^ m) * z ^ n ∂diskAreaMeasure =
      if m = n then (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  have hset : ∫ z in ball (0 : ℂ) 1, star (z ^ m) * z ^ n ∂diskAreaMeasure =
      ∫ z, star (z ^ m) * z ^ n ∂diskAreaMeasure := by
    rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_self,
      integral_diskAreaMeasure_eq]
  rw [← hset, setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl m n]
  split_ifs with hmn
  · simp [one_div]
  · rfl

/-- Explicit $A^2$-norm formula for a polynomial:
`‖ofPoly 2 Q‖ ^ (2 : ℝ) = ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1)`. -/
theorem norm_ofPoly_two_sq (Q : Polynomial ℂ) :
    ‖ofPoly 2 Q‖ ^ (2 : ℝ) = ∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1 : ℝ) := by
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  classical
  have hnorm_c : ((‖ofPoly 2 Q‖ ^ (2 : ℝ) : ℝ) : ℂ) =
      ∫ z, ((‖ofPoly 2 Q z‖ ^ (2 : ℝ) : ℝ) : ℂ) ∂diskAreaMeasure := by
    rw [norm_rpow_eq_integral]
    exact (Complex.ofRealCLM.integral_comp_comm (ofPoly 2 Q).integrable_norm_rpow).symm
  have hae : (fun z : ℂ ↦ ((‖ofPoly 2 Q z‖ ^ (2 : ℝ) : ℝ) : ℂ)) =ᵐ[diskAreaMeasure]
      fun z : ℂ ↦ ∑ m ∈ Q.support, ∑ n ∈ Q.support,
        (star (Q.coeff m) * Q.coeff n) * (star (z ^ m) * z ^ n) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [ofPoly_apply_of_mem 2 Q hz, Real.rpow_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, Polynomial.eval_eq_sum]
    change star (∑ m ∈ Q.support, Q.coeff m * z ^ m) * (∑ n ∈ Q.support, Q.coeff n * z ^ n) = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul']; ring
  have hint : ∀ m n : ℕ,
      Integrable (fun z : ℂ ↦ (star (Q.coeff m) * Q.coeff n) * (star (z ^ m) * z ^ n))
        diskAreaMeasure := fun m n ↦ by
    refine Integrable.mono' (integrable_const (‖Q.coeff m‖ * ‖Q.coeff n‖))
      ((continuous_const.mul ((continuous_star.comp (continuous_pow m)).mul
        (continuous_pow n))).aestronglyMeasurable) ?_
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with z hz
    rw [norm_mul, norm_mul, norm_star, norm_mul, norm_star, norm_pow, norm_pow]
    calc (‖Q.coeff m‖ * ‖Q.coeff n‖) * (‖z‖ ^ m * ‖z‖ ^ n)
        ≤ (‖Q.coeff m‖ * ‖Q.coeff n‖) * (1 * 1) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hz.le
          · exact pow_le_one₀ (norm_nonneg _) hz.le
      _ = ‖Q.coeff m‖ * ‖Q.coeff n‖ := by rw [one_mul, mul_one]
  have hint_inner : ∀ m : ℕ,
      Integrable (fun z : ℂ ↦ ∑ n ∈ Q.support,
        (star (Q.coeff m) * Q.coeff n) * (star (z ^ m) * z ^ n)) diskAreaMeasure := fun m ↦
    integrable_finsetSum _ fun n _ ↦ hint m n
  rw [integral_congr_ae hae, integral_finsetSum _ fun m _ ↦ hint_inner m] at hnorm_c
  have hcalc : (∑ m ∈ Q.support, ∫ z, ∑ n ∈ Q.support,
        (star (Q.coeff m) * Q.coeff n) * (star (z ^ m) * z ^ n) ∂diskAreaMeasure) =
      ((∑ m ∈ Q.support, ‖Q.coeff m‖ ^ 2 / (m + 1 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hint m n]
    have hterm : ∀ n : ℕ,
        ∫ z, (star (Q.coeff m) * Q.coeff n) * (star (z ^ m) * z ^ n) ∂diskAreaMeasure =
          if m = n then ((‖Q.coeff m‖ ^ 2 / (m + 1 : ℝ) : ℝ) : ℂ) else 0 := fun n ↦ by
      rw [integral_const_mul, integral_star_pow_mul_pow_diskAreaMeasure]
      split_ifs with hmn
      · subst hmn
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rw [div_eq_mul_inv]
      · rw [mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq]
    split_ifs
    rfl
  exact Complex.ofReal_injective (hnorm_c.trans hcalc)

private lemma norm_ofPoly_four_rpow_four_eq (P : Polynomial ℂ) :
    let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
    ‖ofPoly 4 P‖ ^ (4 : ℝ) = ‖ofPoly 2 (P ^ 2)‖ ^ (2 : ℝ) := by
  intro _
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  rw [norm_rpow_eq_integral, norm_rpow_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [ofPoly_apply_of_mem 4 P hz, ofPoly_apply_of_mem 2 (P ^ 2) hz, Polynomial.eval_pow,
    norm_pow, Real.rpow_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← pow_mul]

private lemma hardy_two_norm_sq_ofPoly (P : Polynomial ℂ) :
    ‖DiskHardySpace.ofPoly 2 P‖ ^ 2 = ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2 := by
  have hparseval := DiskHardySpace.parseval_diskHardySpace_two (DiskHardySpace.ofPoly 2 P)
  simp_rw [DiskHardySpace.taylorCoeffCLM_ofPoly] at hparseval
  have hfin : HasSum (fun n : ℕ ↦ ‖P.coeff n‖ ^ 2) (∑ k ∈ P.support, ‖P.coeff k‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Polynomial.notMem_support_iff.mp hn, norm_zero, sq, mul_zero]
  exact hparseval.unique hfin

/-- **Contractive $H^2 \hookrightarrow A^4$ polynomial embedding**: for every complex polynomial
`P`, `‖ofPoly 4 P‖ ≤ ‖DiskHardySpace.ofPoly 2 P‖`. -/
theorem norm_ofPoly_four_le_hardy_two (P : Polynomial ℂ) :
    let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
    ‖ofPoly 4 P‖ ≤ ‖DiskHardySpace.ofPoly 2 P‖ := by
  intro _
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  let R : Polynomial ℝ := ∑ k ∈ P.support, Polynomial.monomial k (‖P.coeff k‖ ^ 2)
  have hR_coeff : ∀ k : ℕ, R.coeff k = ‖P.coeff k‖ ^ 2 := fun k ↦ by
    classical
    dsimp only [R]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hk, norm_zero, sq, mul_zero]
  have hR_sq_coeff : ∀ m : ℕ, (R ^ 2).coeff m =
      ∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1‖ ^ 2 * ‖P.coeff x.2‖ ^ 2 := fun m ↦ by
    rw [sq, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [hR_coeff, hR_coeff]
  have hcs : ∀ m : ℕ, ‖(P ^ 2).coeff m‖ ^ 2 / (m + 1 : ℝ) ≤ (R ^ 2).coeff m := fun m ↦ by
    have hmul : ‖(P ^ 2).coeff m‖ ^ 2 ≤ (m + 1 : ℝ) * (R ^ 2).coeff m := by
      have htri : ‖(P ^ 2).coeff m‖ ≤
          ∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1 * P.coeff x.2‖ := by
        rw [sq, Polynomial.coeff_mul]
        exact norm_sum_le _ _
      have hsq1 : ‖(P ^ 2).coeff m‖ ^ 2 ≤
          (∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1 * P.coeff x.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1 * P.coeff x.2‖) ^ 2 ≤
          (Finset.antidiagonal m).card *
            ∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1 * P.coeff x.2‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [Finset.Nat.card_antidiagonal, Nat.cast_add, Nat.cast_one] at hsq2
      have hsum_eq : (∑ x ∈ Finset.antidiagonal m, ‖P.coeff x.1 * P.coeff x.2‖ ^ 2) =
          (R ^ 2).coeff m := by
        rw [hR_sq_coeff]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, mul_pow]
      rw [hsum_eq] at hsq2
      exact hsq1.trans hsq2
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr (by linarith)
  have hR_eval : R.eval 1 = ∑ k ∈ P.support, ‖P.coeff k‖ ^ 2 := by
    classical
    dsimp only [R]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_monomial, one_pow, mul_one]
  have hpow4 : ‖ofPoly 4 P‖ ^ (4 : ℝ) ≤ ‖DiskHardySpace.ofPoly 2 P‖ ^ (4 : ℝ) := by
    calc ‖ofPoly 4 P‖ ^ (4 : ℝ)
        = ‖ofPoly 2 (P ^ 2)‖ ^ (2 : ℝ) := norm_ofPoly_four_rpow_four_eq P
      _ = ∑ m ∈ (P ^ 2).support, ‖(P ^ 2).coeff m‖ ^ 2 / (m + 1 : ℝ) :=
          norm_ofPoly_two_sq (P ^ 2)
      _ ≤ ∑ m ∈ (P ^ 2).support, (R ^ 2).coeff m := Finset.sum_le_sum fun m _ ↦ hcs m
      _ ≤ ∑ m ∈ (P ^ 2).support ∪ (R ^ 2).support, (R ^ 2).coeff m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun m _ _ ↦ ?_
          rw [hR_sq_coeff]
          exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = ∑ m ∈ (R ^ 2).support, (R ^ 2).coeff m := by
          refine (Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ ?_).symm
          exact Polynomial.notMem_support_iff.mp hm
      _ = (R ^ 2).eval 1 := by
          simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one]
      _ = (R.eval 1) ^ 2 := by rw [Polynomial.eval_pow]
      _ = (‖DiskHardySpace.ofPoly 2 P‖ ^ 2) ^ 2 := by rw [hR_eval, hardy_two_norm_sq_ofPoly]
      _ = ‖DiskHardySpace.ofPoly 2 P‖ ^ (4 : ℝ) := by
          rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hpow4

/-- Finite linear-combination corollary of `norm_ofPoly_four_le_hardy_two`:
`‖∑ k ∈ s, a k • monomial 4 k‖ ≤ ‖∑ k ∈ s, a k • DiskHardySpace.monomial 2 k‖`. -/
theorem norm_sum_monomial_four_le_hardy_two (s : Finset ℕ) (a : ℕ → ℂ) :
    let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
    ‖∑ k ∈ s, a k • monomial 4 k‖ ≤ ‖∑ k ∈ s, a k • DiskHardySpace.monomial 2 k‖ := by
  intro _
  rw [sum_monomial_eq_ofPoly, DiskHardySpace.sum_monomial_eq_ofPoly]
  exact norm_ofPoly_four_le_hardy_two _

/-! ### Section 3: Embedding $H^r(\mathbb{D}) \hookrightarrow A^{2r}(\mathbb{D})$ -/

private lemma norm_sq_one_sub_star_mul_sub (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

private lemma prod_map_mul {α : Type*} (m : Multiset α) (f g : α → ℂ) :
    (m.map f).prod * (m.map g).prod = (m.map fun x ↦ f x * g x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ← ih]
    ring

private lemma multiset_prod_le_one (m : Multiset ℝ) (h0 : ∀ x ∈ m, 0 ≤ x)
    (h1 : ∀ x ∈ m, x ≤ 1) : m.prod ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons]
    have ha1 := h1 a (Multiset.mem_cons_self a m)
    have hm0 : 0 ≤ m.prod := Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    have hm1 := ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
    exact (mul_le_of_le_one_left hm0 ha1).trans hm1

private lemma exists_blaschke_factorization {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ (B : ℂ → ℂ) (G : Polynomial ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, B z * G.eval z = P.eval z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, G.eval z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖B z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖B z‖ = 1) := by
  classical
  let m_in : Multiset ℂ := P.roots.filter fun a : ℂ ↦ ‖a‖ < 1
  let m_out : Multiset ℂ := P.roots.filter fun a : ℂ ↦ ¬ ‖a‖ < 1
  have hm_sum : m_in + m_out = P.roots := Multiset.filter_add_not _ P.roots
  let Q : Polynomial ℂ :=
    Polynomial.C P.leadingCoeff * (m_out.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  let G : Polynomial ℂ :=
    Q * (m_in.map fun a ↦ 1 - Polynomial.C (star a) * Polynomial.X).prod
  let B : ℂ → ℂ := fun z ↦ (m_in.map fun a ↦ (z - a) / (1 - star a * z)).prod
  have hm_in_lt : ∀ a ∈ m_in, ‖a‖ < 1 := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hm_out_ge : ∀ a ∈ m_out, 1 ≤ ‖a‖ := fun a ha ↦ not_lt.mp (Multiset.mem_filter.mp ha).2
  have hden_ne : ∀ a ∈ m_in, ∀ z ∈ closedBall (0 : ℂ) 1, 1 - star a * z ≠ 0 := by
    intro a ha z hz h0
    have hmul_lt : ‖star a * z‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt
        (hm_in_lt a ha)
    have h1 : star a * z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hmul_lt
    exact lt_irrefl 1 hmul_lt
  have hP_eval : ∀ z : ℂ, P.eval z = (m_in.map fun a ↦ z - a).prod * Q.eval z := by
    intro z
    have hsplit : P = Polynomial.C P.leadingCoeff *
        (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      (IsAlgClosed.splits P).eq_prod_roots
    have hroots : (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        (m_in.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
          (m_out.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [← hm_sum, Multiset.map_add, Multiset.prod_add]
    calc P.eval z
        = (Polynomial.C P.leadingCoeff *
            ((m_in.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
              (m_out.map fun a ↦ Polynomial.X - Polynomial.C a).prod)).eval z := by
          conv_lhs => rw [hsplit, hroots]
      _ = ((m_in.map fun a ↦ Polynomial.X - Polynomial.C a).prod * Q).eval z := by
          dsimp only [Q]; congr 1; ring
      _ = (m_in.map fun a ↦ z - a).prod * Q.eval z := by
          rw [Polynomial.eval_mul, Polynomial.eval_multiset_prod]
          congr 1; simp [Multiset.map_map]
  refine ⟨B, G, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hG_eval : G.eval z = Q.eval z * (m_in.map fun a ↦ 1 - star a * z).prod := by
      dsimp only [G]
      rw [Polynomial.eval_mul, Polynomial.eval_multiset_prod]
      congr 1; simp [Multiset.map_map]
    rw [hG_eval, mul_left_comm, prod_map_mul]
    have hprod : (m_in.map fun a ↦ (z - a) / (1 - star a * z) * (1 - star a * z)).prod =
        (m_in.map fun a ↦ z - a).prod := by
      congr 1
      refine Multiset.map_congr rfl fun a ha ↦ ?_
      exact div_mul_cancel₀ _ (hden_ne a ha z hz)
    rw [hprod, mul_comm, hP_eval z]
  · intro z hz
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hQ_ne : Q.eval z ≠ 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
      refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) ?_
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      simp only [Multiset.mem_map] at h0
      rcases h0 with ⟨p, ⟨a, ha, rfl⟩, hpa⟩
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpa
      have hza' : z = a := sub_eq_zero.mp hpa
      have h1 : 1 ≤ ‖z‖ := hza' ▸ hm_out_ge a ha
      linarith [mem_ball_zero_iff.mp hz]
    have h_in_ne : (m_in.map fun a ↦ 1 - star a * z).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
      exact hden_ne a ha z hz1 ha0
    have hG_eval : G.eval z = Q.eval z * (m_in.map fun a ↦ 1 - star a * z).prod := by
      dsimp only [G]
      rw [Polynomial.eval_mul, Polynomial.eval_multiset_prod]
      congr 1; simp [Multiset.map_map]
    rw [hG_eval]
    exact mul_ne_zero hQ_ne h_in_ne
  · intro z hz
    dsimp only [B]
    rw [Multiset.norm_prod]
    refine multiset_prod_le_one _ (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
      exact norm_nonneg _
    · rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
      rcases Multiset.mem_map.mp hw with ⟨a, ha, rfl⟩
      have ha1 : ‖a‖ < 1 := hm_in_lt a ha
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hdiff := norm_sq_one_sub_star_mul_sub a z
      have hnn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
      have hle : ‖z - a‖ ≤ ‖1 - star a * z‖ := by
        nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr (hden_ne a ha z hz))).mpr hle
  · intro z hz
    dsimp only [B]
    rw [Multiset.norm_prod]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
    rcases Multiset.mem_map.mp hw with ⟨a, ha, rfl⟩
    have hzcl : z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hz]
    have hdiff := norm_sq_one_sub_star_mul_sub a z
    rw [hz, one_pow, sub_self, mul_zero] at hdiff
    have heq : ‖z - a‖ = ‖1 - star a * z‖ := by
      nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]
    rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr (hden_ne a ha z hzcl))]

private lemma integral_rpow_le_radialMean_sq_of_nonzeroOn {G : Polynomial ℂ}
    (hG : ∀ z ∈ ball (0 : ℂ) 1, G.eval z ≠ 0) (r : ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ z, ‖G.eval ((ρ : ℂ) * z)‖ ^ (2 * r) ∂diskAreaMeasure ≤
      (DiskHardySpace.radialMean r (fun z ↦ G.eval ((ρ : ℂ) * z)) 1) ^ 2 := by
  let _ : Fact (1 ≤ (2 : ℝ)) := DiskHardySpace.instFactOneLeTwoReal
  let R₀ : ℝ := (1 + ρ⁻¹) / 2
  have hρ_inv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hR₀_gt1 : 1 < R₀ := by dsimp only [R₀]; linarith
  have hR₀_lt : R₀ < ρ⁻¹ := by dsimp only [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by linarith
  let g_ρ : ℂ → ℂ := fun z ↦ G.eval ((ρ : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g_ρ (ball (0 : ℂ) R₀) :=
    (G.differentiable.comp ((differentiable_const _).mul differentiable_id)).differentiableOn
  have hg_nz : (0 : ℂ) ∉ g_ρ '' ball (0 : ℂ) R₀ := by
    rintro ⟨z, hz, hz0⟩
    have hrz : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
      calc ρ * ‖z‖ < ρ * R₀ := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ0
        _ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hR₀_lt hρ0
        _ = 1 := mul_inv_cancel₀ hρ0.ne'
    exact hG ((ρ : ℂ) * z) hrz hz0
  have hsc : IsSimplyConnected (ball (0 : ℂ) R₀) := by
    have hcs : ContractibleSpace (ball (0 : ℂ) R₀) :=
      (convex_ball (0 : ℂ) R₀).contractibleSpace (nonempty_ball.mpr hR₀_pos)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L_ρ, hL_diff, hL_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hg_diff hg_nz
  let h_ρ : ℂ → ℂ := fun z ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * L_ρ z)
  have hh_diff : DifferentiableOn ℂ h_ρ (ball (0 : ℂ) R₀) :=
    ((differentiableOn_const _).mul hL_diff).cexp
  have hh_norm : ∀ z ∈ ball (0 : ℂ) R₀, ‖h_ρ z‖ = ‖g_ρ z‖ ^ (r / 2) := fun z hz ↦ by
    have hexp : Complex.exp (L_ρ z) = g_ρ z := hL_exp hz
    have hnorm_g : ‖g_ρ z‖ = Real.exp (L_ρ z).re := by
      rw [← hexp, Complex.norm_exp]
    dsimp only [h_ρ]
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hnorm_g, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  let R₁ : ℝ := (1 + R₀) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt : R₁ < R₀ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  obtain ⟨C, hC_bd⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hh_diff.continuousOn.mono (closedBall_subset_ball hR₁_lt))
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC_bd 0 (mem_closedBall_self hR₁_pos.le))
  have hcoeff : ∀ k : ℕ, ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k h_ρ 0‖ ≤ C * (R₁⁻¹) ^ k :=
    fun k ↦ by
      have hdcc : DiffContOnCl ℂ h_ρ (ball (0 : ℂ) R₁) :=
        ⟨hh_diff.mono (ball_subset_ball hR₁_lt.le),
          hh_diff.continuousOn.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball hR₁_lt))⟩
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR₁_pos hdcc
        (C := C) fun w hw ↦ hC_bd w (sphere_subset_closedBall hw)
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k h_ρ 0‖
          ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * C / R₁ ^ k) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = C * (R₁⁻¹) ^ k := by
            rw [inv_pow]; field_simp [hfac.ne', (pow_pos hR₁_pos k).ne']
  have hgeom : Summable (fun k : ℕ ↦ C * (R₁⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hR₁_pos.le)
      (inv_lt_one_of_one_lt₀ hR₁_gt1)).mul_left C
  let ε : ℕ → ℝ := fun n ↦ ∑' k : ℕ, C * (R₁⁻¹) ^ (k + n)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_sum_nat_add fun k : ℕ ↦ C * (R₁⁻¹) ^ k
  let S : ℕ → Polynomial ℂ := fun n ↦
    ∑ k ∈ Finset.range n,
      Polynomial.C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k h_ρ 0) * Polynomial.X ^ k
  have hS_unif : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖h_ρ z - (S n).eval z‖ ≤ ε n :=
    fun n z hz ↦ by
      have hzR₀ : z ∈ ball (0 : ℂ) R₀ := (closedBall_subset_ball hR₀_gt1) hz
      have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h_ρ 0 * z ^ k)
          (h_ρ z) :=
        (Complex.hasSum_taylorSeries_on_ball hh_diff hzR₀).congr_fun fun k ↦ by
          rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
      have hS_eval : (S n).eval z =
          ∑ k ∈ Finset.range n, (k.factorial : ℂ)⁻¹ * iteratedDeriv k h_ρ 0 * z ^ k := by
        dsimp only [S]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hS_eval]
      have htail : HasSum (fun k : ℕ ↦
            ((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) h_ρ 0 * z ^ (k + n))
          (h_ρ z - ∑ k ∈ Finset.range n,
            (k.factorial : ℂ)⁻¹ * iteratedDeriv k h_ρ 0 * z ^ k) :=
        (hasSum_nat_add_iff' n).mpr hsum
      have hterm_le : ∀ k : ℕ,
          ‖((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) h_ρ 0 * z ^ (k + n)‖ ≤
            C * (R₁⁻¹) ^ (k + n) := fun k ↦ by
        rw [norm_mul, norm_pow]
        calc ‖((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) h_ρ 0‖ * ‖z‖ ^ (k + n)
            ≤ C * (R₁⁻¹) ^ (k + n) * 1 :=
              mul_le_mul (hcoeff (k + n)) (pow_le_one₀ (norm_nonneg _)
                (mem_closedBall_zero_iff.mp hz)) (pow_nonneg (norm_nonneg _) _)
                (mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr hR₁_pos.le) _))
          _ = C * (R₁⁻¹) ^ (k + n) := mul_one _
      have hsumm_norm : Summable (fun k : ℕ ↦
          ‖((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) h_ρ 0 * z ^ (k + n)‖) :=
        ((summable_nat_add_iff n).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      rw [← htail.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans
        (Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff n).mpr hgeom))
  have hh_diff1 : DifferentiableOn ℂ h_ρ (ball (0 : ℂ) 1) :=
    hh_diff.mono (ball_subset_ball hR₀_gt1.le)
  have hh_cont1 : ContinuousOn h_ρ (closedBall (0 : ℂ) 1) :=
    hh_diff.continuousOn.mono (closedBall_subset_ball hR₀_gt1)
  obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hh_cont1
  have hh_mem4 : MemLp h_ρ (ENNReal.ofReal 4) diskAreaMeasure :=
    MemLp.of_bound (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hh_diff1.continuousOn) Mh
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ hMh z (ball_subset_closedBall hz))
  let _ : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
  let H_A : DiskBergmanSpace 4 := mkOfDifferentiableOn 4 h_ρ hh_diff1 hh_mem4
  let H_H : DiskHardySpace 2 := DiskHardySpace.mkOfDifferentiableOn h_ρ hh_diff1
    (DiskHardySpace.satisfiesHardyBound_of_continuousOn hh_diff1 hh_cont1)
  have hlim_A : Tendsto (fun n : ℕ ↦ ‖ofPoly 4 (S n)‖) atTop (𝓝 ‖H_A‖) := by
    refine Filter.Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hε_lim
    rw [norm_sub_rev]
    refine norm_le_of_forall_mem_ball_norm_le
      (tsum_nonneg fun k ↦ mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr hR₁_pos.le) _))
      fun z hz ↦ ?_
    rw [sub_apply, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, ofPoly_apply_of_mem _ _ hz]
    exact hS_unif n z (ball_subset_closedBall hz)
  have hlim_H : Tendsto (fun n : ℕ ↦ ‖DiskHardySpace.ofPoly 2 (S n)‖) atTop (𝓝 ‖H_H‖) := by
    refine Filter.Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hε_lim
    rw [norm_sub_rev]
    refine DiskHardySpace.norm_le_of_forall_apply_le _
      (tsum_nonneg fun k ↦ mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr hR₁_pos.le) _))
      fun z hz ↦ ?_
    rw [DiskHardySpace.sub_apply, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      DiskHardySpace.ofPoly_apply_of_mem _ _ hz]
    exact hS_unif n z (ball_subset_closedBall hz)
  have hnorm_le : ‖H_A‖ ≤ ‖H_H‖ :=
    le_of_tendsto_of_tendsto hlim_A hlim_H
      (Eventually.of_forall fun n ↦ norm_ofPoly_four_le_hardy_two (S n))
  have hpow4_le : ‖H_A‖ ^ (4 : ℝ) ≤ ‖H_H‖ ^ (4 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by norm_num)
  have hLHS : ‖H_A‖ ^ (4 : ℝ) = ∫ z, ‖g_ρ z‖ ^ (2 * r) ∂diskAreaMeasure := by
    rw [norm_rpow_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
      hh_norm z ((ball_subset_ball hR₀_gt1.le) hz),
      ← Real.rpow_mul (norm_nonneg _), show r / 2 * 4 = 2 * r by ring]
  have hRHS1 : ‖H_H‖ ^ (4 : ℝ) ≤ (DiskHardySpace.radialMean 2 h_ρ 1) ^ 2 := by
    have h1 := DiskHardySpace.norm_rpow_le_radialMean_one_of_continuousOn (p := 2) hh_diff1 hh_cont1
    have hsq : (‖H_H‖ ^ (2 : ℝ)) ^ 2 ≤ (DiskHardySpace.radialMean 2 h_ρ 1) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1 2
    have heq4 : (‖H_H‖ ^ (2 : ℝ)) ^ 2 = ‖H_H‖ ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast (‖H_H‖ ^ (2 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rwa [← heq4]
  have hRHS2 : DiskHardySpace.radialMean 2 h_ρ 1 = DiskHardySpace.radialMean r g_ρ 1 := by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hmem : ((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball_zero_iff, Complex.ofReal_one, one_mul, PolydiscHardyCore.norm_circleChar]
      exact hR₀_gt1
    dsimp only
    rw [hh_norm _ hmem, ← Real.rpow_mul (norm_nonneg _), show r / 2 * 2 = r by ring]
  calc ∫ z, ‖g_ρ z‖ ^ (2 * r) ∂diskAreaMeasure
      = ‖H_A‖ ^ (4 : ℝ) := hLHS.symm
    _ ≤ ‖H_H‖ ^ (4 : ℝ) := hpow4_le
    _ ≤ (DiskHardySpace.radialMean 2 h_ρ 1) ^ 2 := hRHS1
    _ = (DiskHardySpace.radialMean r g_ρ 1) ^ 2 := by rw [hRHS2]

private lemma radialMean_ofPoly_one_eq_norm_rpow {r : ℝ} (hr : 1 ≤ r) (P : Polynomial ℂ) :
    let _ : Fact (1 ≤ r) := ⟨hr⟩
    DiskHardySpace.radialMean r P.eval 1 = ‖DiskHardySpace.ofPoly r P‖ ^ r := by
  intro _
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hlim_P : Tendsto (fun s : ℝ ↦ DiskHardySpace.radialMean r P.eval s) (𝓝[<] (1 : ℝ))
      (𝓝 (DiskHardySpace.radialMean r P.eval 1)) := by
    simp_rw [DiskHardySpace.radialMean_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ r) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s _
      exact ((P.continuous.comp (continuous_const.mul
        PolydiscHardyCore.continuous_circleChar)).norm.rpow_const
          (fun _ ↦ Or.inr hr0.le)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hmem : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hs0.le,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hs1.le
      exact Real.rpow_le_rpow (norm_nonneg _) (hM _ hmem) hr0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hpt : Tendsto
          (fun s : ℝ ↦ (s : ℂ) * PolydiscHardyCore.circleChar θ) (𝓝[<] (1 : ℝ))
          (𝓝 (((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)) :=
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
      exact ((Real.continuous_rpow_const hr0.le).tendsto _).comp
        ((P.continuous.tendsto _).comp hpt).norm
  have hcongr : (fun s : ℝ ↦ DiskHardySpace.radialMean r (DiskHardySpace.ofPoly r P) s) =ᶠ[
      𝓝[<] (1 : ℝ)] fun s : ℝ ↦ DiskHardySpace.radialMean r P.eval s := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
    simp_rw [DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hmem : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs0.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hs1
    dsimp only
    rw [DiskHardySpace.ofPoly_apply_of_mem r P hmem]
  exact tendsto_nhds_unique hlim_P
    ((DiskHardySpace.tendsto_radialMean (DiskHardySpace.ofPoly r P)).congr' hcongr)

/-- **Contractive $H^r \hookrightarrow A^{2r}$ polynomial embedding**: for every real `r ≥ 1`
and every complex polynomial `P`, `‖ofPoly (2 * r) P‖ ≤ ‖DiskHardySpace.ofPoly r P‖`. -/
theorem norm_ofPoly_two_mul_le_hardy {r : ℝ} (hr : 1 ≤ r) (P : Polynomial ℂ) :
    let _ : Fact (1 ≤ r) := ⟨hr⟩
    let _ : Fact (1 ≤ 2 * r) := ⟨by linarith⟩
    ‖ofPoly (2 * r) P‖ ≤ ‖DiskHardySpace.ofPoly r P‖ := by
  intro _ _
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨B, G, hBG_eq, hG_nz, hB_le, hB_eq⟩ := exists_blaschke_factorization hP
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    G.continuous.continuousOn
  have hlim_LHS : Tendsto
      (fun ρ : ℝ ↦ ∫ z, ‖G.eval ((ρ : ℂ) * z)‖ ^ (2 * r) ∂diskAreaMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, ‖G.eval z‖ ^ (2 * r) ∂diskAreaMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MG ^ (2 * r)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ _
      exact ((G.continuous.comp (continuous_const.mul continuous_id)).norm.rpow_const
        (fun _ ↦ Or.inr (by positivity))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hrz : (ρ : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans (mem_ball_zero_iff.mp hz).le
      exact Real.rpow_le_rpow (norm_nonneg _) (hMG _ hrz) (by positivity)
    · refine Eventually.of_forall fun z ↦ ?_
      have hpt : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℂ) * z)) :=
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
      rw [one_mul] at hpt
      exact ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * r)).tendsto _).comp
        ((G.continuous.tendsto z).comp hpt).norm
  have hlim_RHS : Tendsto
      (fun ρ : ℝ ↦ (DiskHardySpace.radialMean r (fun z ↦ G.eval ((ρ : ℂ) * z)) 1) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 ((DiskHardySpace.radialMean r G.eval 1) ^ 2)) := by
    refine Tendsto.pow ?_ 2
    simp_rw [DiskHardySpace.radialMean_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MG ^ r) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ _
      exact ((G.continuous.comp (continuous_const.mul (continuous_const.mul
        PolydiscHardyCore.continuous_circleChar))).norm.rpow_const
          (fun _ ↦ Or.inr hr0.le)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hmem : (ρ : ℂ) * (((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ) ∈
          closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Complex.ofReal_one, one_mul, norm_mul,
          Complex.norm_of_nonneg hρ0.le, PolydiscHardyCore.norm_circleChar, mul_one]
        exact hρ1.le
      exact Real.rpow_le_rpow (norm_nonneg _) (hMG _ hmem) hr0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hpt : Tendsto
          (fun ρ : ℝ ↦ (ρ : ℂ) * (((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ))
          (𝓝[<] (1 : ℝ))
          (𝓝 ((1 : ℂ) * (((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ))) :=
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
      rw [one_mul] at hpt
      exact ((Real.continuous_rpow_const hr0.le).tendsto _).comp
        ((G.continuous.tendsto _).comp hpt).norm
  have hG_bound : ∫ z, ‖G.eval z‖ ^ (2 * r) ∂diskAreaMeasure ≤
      (DiskHardySpace.radialMean r G.eval 1) ^ 2 := by
    refine le_of_tendsto_of_tendsto hlim_LHS hlim_RHS ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
    exact integral_rpow_le_radialMean_sq_of_nonzeroOn hG_nz r hρ0 hρ1
  have hP_le_G : ‖ofPoly (2 * r) P‖ ^ (2 * r) ≤
      ∫ z, ‖G.eval z‖ ^ (2 * r) ∂diskAreaMeasure := by
    rw [norm_rpow_eq_integral]
    have hint_P : Integrable (fun z ↦ ‖ofPoly (2 * r) P z‖ ^ (2 * r)) diskAreaMeasure :=
      (ofPoly (2 * r) P).integrable_norm_rpow
    have hint_G : Integrable (fun z ↦ ‖G.eval z‖ ^ (2 * r)) diskAreaMeasure := by
      refine Integrable.mono' (integrable_const (MG ^ (2 * r)))
        ((G.continuous.norm.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable) ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hMG z (ball_subset_closedBall hz)) (by positivity)
    refine integral_mono_ae hint_P hint_G ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [ofPoly_apply_of_mem (2 * r) P hz, ← hBG_eq z (ball_subset_closedBall hz), norm_mul]
    refine Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (hB_le z (ball_subset_closedBall hz))
  have hG_circle : DiskHardySpace.radialMean r G.eval 1 = DiskHardySpace.radialMean r P.eval 1 := by
    simp_rw [DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hnorm1 : ‖((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ‖ = 1 := by
      rw [Complex.ofReal_one, one_mul, PolydiscHardyCore.norm_circleChar]
    have hcl : ((1 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hnorm1]
    dsimp only
    rw [← hBG_eq _ hcl, norm_mul, hB_eq _ hnorm1, one_mul]
  have hpow2r : ‖ofPoly (2 * r) P‖ ^ (2 * r) ≤ ‖DiskHardySpace.ofPoly r P‖ ^ (2 * r) := by
    calc ‖ofPoly (2 * r) P‖ ^ (2 * r)
        ≤ ∫ z, ‖G.eval z‖ ^ (2 * r) ∂diskAreaMeasure := hP_le_G
      _ ≤ (DiskHardySpace.radialMean r G.eval 1) ^ 2 := hG_bound
      _ = (DiskHardySpace.radialMean r P.eval 1) ^ 2 := by rw [hG_circle]
      _ = (‖DiskHardySpace.ofPoly r P‖ ^ r) ^ 2 := by
          rw [radialMean_ofPoly_one_eq_norm_rpow hr P]
      _ = ‖DiskHardySpace.ofPoly r P‖ ^ (2 * r) := by
          rw [← Real.rpow_natCast (‖DiskHardySpace.ofPoly r P‖ ^ r) 2,
            ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm r 2]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by positivity)).mp hpow2r

/-- Finite linear-combination corollary of `norm_ofPoly_two_mul_le_hardy`: for `1 ≤ r`,
`‖∑ k ∈ s, a k • monomial (2 * r) k‖ ≤ ‖∑ k ∈ s, a k • DiskHardySpace.monomial r k‖`. -/
theorem norm_sum_monomial_two_mul_le_hardy {r : ℝ} (hr : 1 ≤ r) (s : Finset ℕ) (a : ℕ → ℂ) :
    let _ : Fact (1 ≤ r) := ⟨hr⟩
    let _ : Fact (1 ≤ 2 * r) := ⟨by linarith⟩
    ‖∑ k ∈ s, a k • monomial (2 * r) k‖ ≤ ‖∑ k ∈ s, a k • DiskHardySpace.monomial r k‖ := by
  intro _ _
  rw [sum_monomial_eq_ofPoly, DiskHardySpace.sum_monomial_eq_ofPoly]
  exact norm_ofPoly_two_mul_le_hardy hr _

end Complex.DiskBergmanSpace
