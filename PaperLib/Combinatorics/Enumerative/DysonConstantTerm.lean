module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Probability.RandomMatrix.CircularMorris
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Lagrange

/-!
# Dyson's Constant Term Theorem

This module proves **Dyson's constant term theorem** (Dyson 1962; Gunson 1962; Wilson 1962;
Good 1970) over arbitrary commutative rings via Good's Lagrange-interpolation recurrence.

For any commutative ring `R`, integer `M : ℕ`, and exponent vector `a : Fin M → ℕ`, the Dyson
Laurent polynomial is
$$\prod_{i \neq j} (1 - x_i / x_j)^{a_i} \in R[\mathbb{Z}^M],$$
modeled canonically in `AddMonoidAlgebra R (Fin M → ℤ)`. Its constant term equals the
multinomial coefficient `(∑ i, a i)! / ∏ i, (a i)!`. The module also establishes the algebraic
unit-circle evaluation relating the equal-exponent Dyson polynomial to
`∏_{i < j} ‖z_j - z_i‖ ^ (2 * k)` (used to deduce Gunson's torus integral in
`PaperLib.Probability.RandomMatrix.GunsonTorusIntegral`).

## Main declarations

* `Combinatorics.dysonLaurentPoly`: the multivariate Dyson Laurent polynomial in
  `AddMonoidAlgebra R (Fin M → ℤ)` (`_def`, `_zero_vars`, `_one_var`, `_zero_exp`).
* `Combinatorics.evalLaurentPoly`: evaluation of `AddMonoidAlgebra K (Fin M → ℤ)` at a tuple
  `z : Fin M → K` over any field `K` (`_def`, `_zero`, `_one`, `_single`, `_add`, `_sub`, `_neg`,
  `_sum`, `_mul`, `_pow`, `_prod`, `_dysonLaurentPoly`).
* `Combinatorics.lagrange_eval_zero_inv_one_sub_div`: Lagrange interpolation identity
  `∑ r, ∏_{j ≠ r} (1 - z_r / z_j)⁻¹ = 1` over any field `K`.
* `Combinatorics.dysonLaurentPoly_eq_sum_update`: Good's Laurent-polynomial recurrence over any
  commutative ring `R`.
* `Combinatorics.dysonConstantTerm_succ_of_eq_zero`: zero-exponent dimension reduction for the
  constant term of `dysonLaurentPoly`.
* `Combinatorics.dysonConstantTerm_eq_multinomial`, `Combinatorics.dysonConstantTerm_const`:
  Dyson's constant term theorem over any commutative ring `R`.
* `Combinatorics.evalLaurentPoly_dysonLaurentPoly_const_eq_prod_norm`: unit-circle identity
  relating `dysonLaurentPoly` at constant exponent `k` to `∏_{i < j} ‖z_j - z_i‖ ^ (2 * k)`.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Nat

namespace Combinatorics

/-! ### Part 1: Dyson Laurent polynomial and evaluation -/

/-- The multivariate Dyson Laurent polynomial
`∏_{i ≠ j} (1 - x_i / x_j)^{a_i}` in `AddMonoidAlgebra R (Fin M → ℤ)`. -/
def dysonLaurentPoly (R : Type*) [CommRing R] {M : ℕ} (a : Fin M → ℕ) :
    AddMonoidAlgebra R (Fin M → ℤ) :=
  ∏ i : Fin M, ∏ j ∈ Finset.univ.erase i,
    (1 - AddMonoidAlgebra.single (Pi.single i (1 : ℤ) - Pi.single j 1) (1 : R)) ^ a i

/-- Definitional unfolding of `dysonLaurentPoly`. -/
theorem dysonLaurentPoly_def (R : Type*) [CommRing R] {M : ℕ} (a : Fin M → ℕ) :
    dysonLaurentPoly R a =
      ∏ i : Fin M, ∏ j ∈ Finset.univ.erase i,
        (1 - AddMonoidAlgebra.single (Pi.single i (1 : ℤ) - Pi.single j 1) (1 : R)) ^ a i := by
  rfl

@[simp]
theorem dysonLaurentPoly_zero_vars (R : Type*) [CommRing R] (a : Fin 0 → ℕ) :
    dysonLaurentPoly R a = 1 := by
  simp [dysonLaurentPoly_def]

@[simp]
theorem dysonLaurentPoly_one_var (R : Type*) [CommRing R] (a : Fin 1 → ℕ) :
    dysonLaurentPoly R a = 1 := by
  rw [dysonLaurentPoly_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
    ext j; simp [Subsingleton.elim j i]
  rw [h, Finset.prod_empty]

@[simp]
theorem dysonLaurentPoly_zero_exp (R : Type*) [CommRing R] (M : ℕ) :
    dysonLaurentPoly R (fun _ : Fin M ↦ 0) = 1 := by
  simp [dysonLaurentPoly_def]

private lemma mapRingHom_dysonLaurentPoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {M : ℕ} (a : Fin M → ℕ) :
    AddMonoidAlgebra.mapRingHom (Fin M → ℤ) f (dysonLaurentPoly R a) = dysonLaurentPoly S a := by
  rw [dysonLaurentPoly_def, dysonLaurentPoly_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [map_pow, map_sub, map_one, AddMonoidAlgebra.mapRingHom_single]

/-- Evaluation of a multivariate Laurent polynomial `f ∈ K[ℤ^M]` at a tuple `z : Fin M → K`
over a field `K`, defined by `∑ k, f.coeff k * ∏ i, z i ^ k i`. -/
def evalLaurentPoly {K : Type*} [Field K] {M : ℕ} (z : Fin M → K)
    (f : AddMonoidAlgebra K (Fin M → ℤ)) : K :=
  f.coeff.sum fun k c ↦ c * ∏ i : Fin M, z i ^ k i

/-- Definitional unfolding of `evalLaurentPoly`. -/
theorem evalLaurentPoly_def {K : Type*} [Field K] {M : ℕ} (z : Fin M → K)
    (f : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z f = f.coeff.sum fun k c ↦ c * ∏ i : Fin M, z i ^ k i := by
  rfl

section EvalLaurentPoly

variable {K : Type*} [Field K] {M : ℕ}

@[simp]
theorem evalLaurentPoly_zero (z : Fin M → K) :
    evalLaurentPoly z (0 : AddMonoidAlgebra K (Fin M → ℤ)) = 0 := by
  simp [evalLaurentPoly_def]

@[simp]
theorem evalLaurentPoly_single (z : Fin M → K) (k : Fin M → ℤ) (c : K) :
    evalLaurentPoly z (AddMonoidAlgebra.single k c) = c * ∏ i : Fin M, z i ^ k i := by
  rw [evalLaurentPoly_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

@[simp]
theorem evalLaurentPoly_one (z : Fin M → K) :
    evalLaurentPoly z (1 : AddMonoidAlgebra K (Fin M → ℤ)) = 1 := by
  rw [AddMonoidAlgebra.one_def, evalLaurentPoly_single]; simp

@[simp]
theorem evalLaurentPoly_add (z : Fin M → K) (f g : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (f + g) = evalLaurentPoly z f + evalLaurentPoly z g := by
  simp only [evalLaurentPoly_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp]
theorem evalLaurentPoly_neg (z : Fin M → K) (f : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (-f) = -evalLaurentPoly z f := by
  have h := evalLaurentPoly_add z f (-f)
  rw [add_neg_cancel, evalLaurentPoly_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
theorem evalLaurentPoly_sub (z : Fin M → K) (f g : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (f - g) = evalLaurentPoly z f - evalLaurentPoly z g := by
  rw [sub_eq_add_neg, evalLaurentPoly_add, evalLaurentPoly_neg, sub_eq_add_neg]

/-- `evalLaurentPoly z` commutes with finite sums. -/
theorem evalLaurentPoly_sum {ι : Type*} (z : Fin M → K) (s : Finset ι)
    (f : ι → AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (∑ i ∈ s, f i) = ∑ i ∈ s, evalLaurentPoly z (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, evalLaurentPoly_add, ih]

private def evalLaurentAlgHom (z : Fin M → K) (hz : ∀ i, z i ≠ 0) :
    AddMonoidAlgebra K (Fin M → ℤ) →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Fin M → ℤ)
    { toFun := fun k ↦ ∏ i : Fin M, z i ^ k.toAdd i
      map_one' := by simp
      map_mul' := fun k₁ k₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hz i) (k₁.toAdd i) (k₂.toAdd i) }

private lemma evalLaurentAlgHom_apply (z : Fin M → K) (hz : ∀ i, z i ≠ 0)
    (f : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentAlgHom z hz f = evalLaurentPoly z f := by
  simp [evalLaurentAlgHom, AddMonoidAlgebra.lift_apply, evalLaurentPoly_def, smul_eq_mul]

/-- Multiplicativity of `evalLaurentPoly` at any non-vanishing tuple `z : Fin M → K`. -/
theorem evalLaurentPoly_mul {z : Fin M → K} (hz : ∀ i, z i ≠ 0)
    (f g : AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (f * g) = evalLaurentPoly z f * evalLaurentPoly z g := by
  rw [← evalLaurentAlgHom_apply z hz, ← evalLaurentAlgHom_apply z hz,
    ← evalLaurentAlgHom_apply z hz, map_mul]

/-- Power preservation of `evalLaurentPoly` at any non-vanishing tuple `z : Fin M → K`. -/
theorem evalLaurentPoly_pow {z : Fin M → K} (hz : ∀ i, z i ≠ 0)
    (f : AddMonoidAlgebra K (Fin M → ℤ)) (n : ℕ) :
    evalLaurentPoly z (f ^ n) = evalLaurentPoly z f ^ n := by
  rw [← evalLaurentAlgHom_apply z hz, ← evalLaurentAlgHom_apply z hz, map_pow]

/-- `evalLaurentPoly` commutes with finite products at any non-vanishing tuple `z : Fin M → K`. -/
theorem evalLaurentPoly_prod {ι : Type*} {z : Fin M → K} (hz : ∀ i, z i ≠ 0) (s : Finset ι)
    (f : ι → AddMonoidAlgebra K (Fin M → ℤ)) :
    evalLaurentPoly z (∏ i ∈ s, f i) = ∏ i ∈ s, evalLaurentPoly z (f i) := by
  rw [← evalLaurentAlgHom_apply z hz, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ evalLaurentAlgHom_apply z hz (f i)

/-- Evaluation of `dysonLaurentPoly K a` at any non-vanishing tuple `z : Fin M → K`. -/
@[simp]
theorem evalLaurentPoly_dysonLaurentPoly {z : Fin M → K} (hz : ∀ i, z i ≠ 0) (a : Fin M → ℕ) :
    evalLaurentPoly z (dysonLaurentPoly K a) =
      ∏ i : Fin M, ∏ j ∈ Finset.univ.erase i, (1 - z i / z j) ^ a i := by
  rw [dysonLaurentPoly_def, evalLaurentPoly_prod hz]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [evalLaurentPoly_prod hz]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [evalLaurentPoly_pow hz, evalLaurentPoly_sub, evalLaurentPoly_one, evalLaurentPoly_single,
    one_mul]
  congr 2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
  have hrest :
      ∏ m ∈ (Finset.univ.erase i).erase j,
        z m ^ ((Pi.single i (1 : ℤ) - Pi.single j 1 : Fin M → ℤ) m) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [hmi, hmj]
  rw [hrest, mul_one]
  simp [hji, hji.symm, div_eq_mul_inv]

end EvalLaurentPoly

/-! ### Part 2: Torus Fourier coefficient extraction and uniqueness -/

section TorusFourier

open MeasureTheory

private lemma integrable_exp_I_mul_zeroTwoPi (n : ℤ) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      ProbabilityTheory.zeroTwoPiProbMeasure :=
  ProbabilityTheory.integrable_zeroTwoPiProbMeasure_iff.mpr <|
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _

private lemma integral_evalLaurentPoly_mul_exp_zeroTwoPi {M : ℕ}
    (f : AddMonoidAlgebra ℂ (Fin M → ℤ)) (m : Fin M → ℤ) :
    ∫ θ : Fin M → ℝ,
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f *
          ∏ i : Fin M, Complex.exp (-Complex.I * (m i : ℂ) * (θ i : ℂ))
        ∂(Measure.pi fun _ : Fin M ↦ ProbabilityTheory.zeroTwoPiProbMeasure) = f.coeff m := by
  have hpoint (θ : Fin M → ℝ) :
      evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f *
          ∏ i : Fin M, Complex.exp (-Complex.I * (m i : ℂ) * (θ i : ℂ)) =
        ∑ k ∈ f.coeff.support,
          f.coeff k * ∏ i : Fin M,
            Complex.exp (Complex.I * ((k i - m i : ℤ) : ℂ) * (θ i : ℂ)) := by
    rw [evalLaurentPoly_def, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]; congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hint (k : Fin M → ℤ) :
      Integrable (fun θ : Fin M → ℝ ↦ f.coeff k * ∏ i : Fin M,
          Complex.exp (Complex.I * ((k i - m i : ℤ) : ℂ) * (θ i : ℂ)))
        (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.zeroTwoPiProbMeasure) :=
    (Integrable.fintype_prod fun i ↦ integrable_exp_I_mul_zeroTwoPi (k i - m i)).const_mul _
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  have hterm (k : Fin M → ℤ) :
      ∫ θ : Fin M → ℝ,
          f.coeff k * ∏ i : Fin M, Complex.exp (Complex.I * ((k i - m i : ℤ) : ℂ) * (θ i : ℂ))
          ∂(Measure.pi fun _ : Fin M ↦ ProbabilityTheory.zeroTwoPiProbMeasure) =
        if k = m then f.coeff k else 0 := by
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin M ↦ ProbabilityTheory.zeroTwoPiProbMeasure)
      (f := fun (i : Fin M) (t : ℝ) ↦
        Complex.exp (Complex.I * ((k i - m i : ℤ) : ℂ) * (t : ℂ)))]
    simp_rw [ProbabilityTheory.integral_exp_I_mul_zeroTwoPi]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [ite_eq_right hkm]
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ m i := Function.ne_iff.mp hkm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_eq_zero, hi]), mul_zero]
  simp_rw [hterm]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) (fun h ↦ absurd hm h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ m from fun hkm ↦ hm (hkm ▸ hk)]]
    exact (Finsupp.notMem_support_iff.mp hm).symm

private lemma eq_of_evalLaurentPoly_exp_eq {M : ℕ} {f g : AddMonoidAlgebra ℂ (Fin M → ℤ)}
    (h : ∀ θ : Fin M → ℝ,
      evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f =
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) g) :
    f = g := by
  ext m
  rw [← integral_evalLaurentPoly_mul_exp_zeroTwoPi f m,
    ← integral_evalLaurentPoly_mul_exp_zeroTwoPi g m]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [h θ])

end TorusFourier

/-! ### Part 3: Good's Lagrange identity and zero-exponent reduction -/

/-- Lagrange interpolation of the constant polynomial `1` evaluated at `0`: for any nonempty
injective family `z : Fin M → K` of nonzero elements in a field `K`,
`∑ r, ∏_{j ≠ r} (1 - z r / z j)⁻¹ = 1`. -/
theorem lagrange_eval_zero_inv_one_sub_div {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M)
    {z : Fin M → K} (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective z) :
    ∑ r : Fin M, ∏ j ∈ Finset.univ.erase r, (1 - z r / z j)⁻¹ = 1 := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsum : ∑ r : Fin M, Lagrange.basis Finset.univ z r = 1 :=
    Lagrange.sum_basis hinj.injOn Finset.univ_nonempty
  have heval := congrArg (Polynomial.eval (0 : K)) hsum
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  conv_rhs => rw [← heval]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hzj : z j ≠ 0 := hz j
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub]
  rw [show (1 : K) - z r / z j = (z j - z r) / z j by field_simp [hzj], inv_div,
    div_eq_mul_inv, show (z j - z r)⁻¹ = -(z r - z j)⁻¹ by rw [← inv_neg, neg_sub]]
  ring

open MeasureTheory in
private lemma dense_injective_exp_I (M : ℕ) :
    Dense {θ : Fin M → ℝ | Function.Injective fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))} := by
  rw [Metric.dense_iff]
  intro θ ε hε
  let B : Set ℝ :=
    ⋃ (p : {p : Fin M × Fin M // p.1 ≠ p.2}) (n : ℤ),
      {(2 * Real.pi * (n : ℝ) - (θ p.val.1 - θ p.val.2)) /
        ((p.val.1.val : ℝ) - (p.val.2.val : ℝ))}
  have hB : B.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  let δ : ℝ := ε / ((M : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hnot : ¬ Set.Ioo 0 δ ⊆ B := fun hsub ↦ by
    have hle : volume (Set.Ioo 0 δ) ≤ volume B := measure_mono hsub
    rw [hB.measure_zero volume, Real.volume_Ioo, sub_zero, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hle
    linarith
  obtain ⟨t, ht_Ioo, ht_not⟩ := Set.not_subset.mp hnot
  refine ⟨fun i ↦ θ i + t * (i.val : ℝ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg ht_Ioo.1.le (Nat.cast_nonneg _))]
    have hi : (i.val : ℝ) < (M : ℝ) + 1 := by
      have : (i.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr i.isLt
      linarith
    calc
      t * (i.val : ℝ) < δ * ((M : ℝ) + 1) := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) i.val) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact mul_lt_mul ht_Ioo.2 hi.le hpos hδ.le
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · intro i j hij
    by_contra hne
    have hcexp : Complex.exp (Complex.I * ((θ i + t * (i.val : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ j + t * (j.val : ℝ) : ℝ) : ℂ)) := hij
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcexp
    have hdiv : ((θ i + t * (i.val : ℝ) : ℝ) : ℂ) =
        ((θ j + t * (j.val : ℝ) : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * ((θ i + t * (i.val : ℝ) : ℝ) : ℂ)
            = Complex.I * ((θ j + t * (j.val : ℝ) : ℝ) : ℂ) +
                (n : ℂ) * (2 * Real.pi * Complex.I) :=
          hn
        _ = Complex.I * (((θ j + t * (j.val : ℝ) : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ))) := by
          ring
    have hreal : θ i + t * (i.val : ℝ) = θ j + t * (j.val : ℝ) + 2 * Real.pi * (n : ℝ) := by
      have hre := congrArg Complex.re hdiv
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at hre
      linarith
    have hdiff : (i.val : ℝ) - (j.val : ℝ) ≠ 0 := fun h0 ↦
      hne (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
    have ht_eq : t = (2 * Real.pi * (n : ℝ) - (θ i - θ j)) / ((i.val : ℝ) - (j.val : ℝ)) :=
      eq_div_of_mul_eq hdiff (by linarith)
    exact ht_not (Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, Set.mem_iUnion.mpr ⟨n, ht_eq⟩⟩)

private lemma continuous_evalLaurentPoly_exp {M : ℕ} (f : AddMonoidAlgebra ℂ (Fin M → ℤ)) :
    Continuous fun θ : Fin M → ℝ ↦
      evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f := by
  have hrew : (fun θ : Fin M → ℝ ↦
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) f) =
      fun θ ↦ ∑ k ∈ f.coeff.support,
        f.coeff k * ∏ i : Fin M, Complex.exp (Complex.I * (k i : ℂ) * (θ i : ℂ)) := by
    funext θ
    rw [evalLaurentPoly_def, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_intCast_mul]; congr 1; ring
  rw [hrew]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun i _ ↦ Complex.continuous_exp.comp <|
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))

/-- **Good's Laurent-polynomial recurrence**: for `1 ≤ M` and any strictly positive exponent vector
`a : Fin M → ℕ` (`∀ i, 1 ≤ a i`), the Dyson Laurent polynomial over any commutative ring `R`
satisfies `dysonLaurentPoly R a = ∑ r, dysonLaurentPoly R (Function.update a r (a r - 1))`. -/
theorem dysonLaurentPoly_eq_sum_update (R : Type*) [CommRing R] {M : ℕ} (hM : 1 ≤ M)
    {a : Fin M → ℕ} (ha : ∀ i, 1 ≤ a i) :
    dysonLaurentPoly R a =
      ∑ r : Fin M, dysonLaurentPoly R (Function.update a r (a r - 1)) := by
  have hC : dysonLaurentPoly ℂ a =
      ∑ r : Fin M, dysonLaurentPoly ℂ (Function.update a r (a r - 1)) := by
    apply eq_of_evalLaurentPoly_exp_eq
    have hpt : ∀ θ : Fin M → ℝ,
        Function.Injective (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) →
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) (dysonLaurentPoly ℂ a) =
          evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
            (∑ r : Fin M, dysonLaurentPoly ℂ (Function.update a r (a r - 1))) := by
      intro θ hinj
      let z : Fin M → ℂ := fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))
      have hz : ∀ i, z i ≠ 0 := fun i ↦ Complex.exp_ne_zero _
      rw [evalLaurentPoly_sum]
      calc
        evalLaurentPoly z (dysonLaurentPoly ℂ a)
            = evalLaurentPoly z (dysonLaurentPoly ℂ a) *
                ∑ r : Fin M, ∏ j ∈ Finset.univ.erase r, (1 - z r / z j)⁻¹ := by
              rw [lagrange_eval_zero_inv_one_sub_div hM hz hinj, mul_one]
        _ = ∑ r : Fin M, evalLaurentPoly z (dysonLaurentPoly ℂ a) *
              ∏ j ∈ Finset.univ.erase r, (1 - z r / z j)⁻¹ := Finset.mul_sum ..
        _ = ∑ r : Fin M,
              evalLaurentPoly z (dysonLaurentPoly ℂ (Function.update a r (a r - 1))) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [evalLaurentPoly_dysonLaurentPoly hz, evalLaurentPoly_dysonLaurentPoly hz,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_right_comm]
              congr 1
              · rw [Function.update_self, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hne : 1 - z r / z j ≠ 0 := fun h0 ↦
                  hinj.ne (Finset.mem_erase.mp hj).1.symm
                    ((div_eq_one_iff_eq (hz j)).mp (sub_eq_zero.mp h0).symm)
                have har : a r = (a r - 1) + 1 := (Nat.sub_add_cancel (ha r)).symm
                conv_lhs => rw [har, pow_succ]
                rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
              · exact Finset.prod_congr rfl fun i hi ↦ by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hcl : IsClosed {θ : Fin M → ℝ |
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) (dysonLaurentPoly ℂ a) =
          evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
            (∑ r : Fin M, dysonLaurentPoly ℂ (Function.update a r (a r - 1)))} :=
      isClosed_eq (continuous_evalLaurentPoly_exp _) (continuous_evalLaurentPoly_exp _)
    have huniv : Set.univ ⊆ {θ : Fin M → ℝ |
        evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) (dysonLaurentPoly ℂ a) =
          evalLaurentPoly (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
            (∑ r : Fin M, dysonLaurentPoly ℂ (Function.update a r (a r - 1)))} := by
      rw [← (dense_injective_exp_I M).closure_eq]
      exact closure_minimal (fun θ hθ ↦ hpt θ hθ) hcl
    exact fun θ ↦ huniv (Set.mem_univ θ)
  have hZ : dysonLaurentPoly ℤ a =
      ∑ r : Fin M, dysonLaurentPoly ℤ (Function.update a r (a r - 1)) := by
    apply AddMonoidAlgebra.map_injective ((Int.castRingHom ℂ) : ℤ →+ ℂ) Int.cast_injective
    change AddMonoidAlgebra.mapRingHom (Fin M → ℤ) (Int.castRingHom ℂ) (dysonLaurentPoly ℤ a) =
      AddMonoidAlgebra.mapRingHom (Fin M → ℤ) (Int.castRingHom ℂ)
        (∑ r : Fin M, dysonLaurentPoly ℤ (Function.update a r (a r - 1)))
    rw [map_sum, mapRingHom_dysonLaurentPoly]
    simp_rw [mapRingHom_dysonLaurentPoly]
    exact hC
  have hR := congrArg (AddMonoidAlgebra.mapRingHom (Fin M → ℤ) (Int.castRingHom R)) hZ
  rw [map_sum, mapRingHom_dysonLaurentPoly] at hR
  simp_rw [mapRingHom_dysonLaurentPoly] at hR
  exact hR

private def IsNonposCoord {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    (f : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) : Prop :=
  ∀ k, f.coeff k ≠ 0 → k r ≤ 0

private lemma isNonposCoord_one {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1)) :
    IsNonposCoord r (1 : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) := by
  intro k hk
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hk
  have hk0 : k = 0 := by by_contra h; exact hk (by simp [Ne.symm h])
  simp [hk0]

private lemma isNonposCoord_single {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {k : Fin (M + 1) → ℤ} (hk : k r ≤ 0) (c : R) :
    IsNonposCoord r (AddMonoidAlgebra.single k c) := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_single] at hm
  have hmk : m = k := by by_contra h; exact hm (by simp [Ne.symm h])
  simpa [hmk] using hk

private lemma isNonposCoord_sub {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {f g : AddMonoidAlgebra R (Fin (M + 1) → ℤ)}
    (hf : IsNonposCoord r f) (hg : IsNonposCoord r g) :
    IsNonposCoord r (f - g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sub, sub_apply] at hk
  by_cases hfk : f.coeff k = 0
  · exact hg k (fun hgk ↦ hk (by simp [hfk, hgk]))
  · exact hf k hfk

private lemma isNonposCoord_mul {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {f g : AddMonoidAlgebra R (Fin (M + 1) → ℤ)}
    (hf : IsNonposCoord r f) (hg : IsNonposCoord r g) :
    IsNonposCoord r (f * g) := by
  classical
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hk
  by_contra hpos
  apply hk
  refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
  have h1 : k₁ r ≤ 0 := hf k₁ (Finsupp.mem_support_iff.mp hk₁)
  have h2 : k₂ r ≤ 0 := hg k₂ (Finsupp.mem_support_iff.mp hk₂)
  rw [ite_eq_right]
  intro hadd
  have : k r = k₁ r + k₂ r := by rw [← hadd]; rfl
  omega

private lemma isNonposCoord_pow {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {f : AddMonoidAlgebra R (Fin (M + 1) → ℤ)} (hf : IsNonposCoord r f) (n : ℕ) :
    IsNonposCoord r (f ^ n) := by
  induction n with
  | zero => simpa using isNonposCoord_one (R := R) r
  | succ n ih => rw [pow_succ]; exact isNonposCoord_mul r ih hf

private lemma isNonposCoord_prod {R : Type*} [CommRing R] {M : ℕ} {ι : Type*}
    (r : Fin (M + 1)) (s : Finset ι) (f : ι → AddMonoidAlgebra R (Fin (M + 1) → ℤ)) :
    (∀ i ∈ s, IsNonposCoord r (f i)) → IsNonposCoord r (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using isNonposCoord_one (R := R) r
  | @insert i s hi ih =>
    intro hf
    rw [Finset.prod_insert hi]
    exact isNonposCoord_mul r (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def insertZero {M : ℕ} (r : Fin (M + 1)) (k : Fin M → ℤ) : Fin (M + 1) → ℤ :=
  Fin.insertNth (α := fun _ ↦ ℤ) r 0 k

private lemma insertZero_injective {M : ℕ} (r : Fin (M + 1)) :
    Function.Injective (insertZero r) := fun a b h ↦ funext fun j ↦ by
  simpa [insertZero] using congrFun h (r.succAbove j)

private lemma insertZero_add {M : ℕ} (r : Fin (M + 1)) (a b : Fin M → ℤ) :
    insertZero r (a + b) = insertZero r a + insertZero r b := by
  ext i; refine Fin.succAboveCases r (by simp [insertZero]) (fun j ↦ by simp [insertZero]) i

private lemma insertZero_zero {M : ℕ} (r : Fin (M + 1)) :
    insertZero r (0 : Fin M → ℤ) = 0 := by
  ext i; refine Fin.succAboveCases r (by simp [insertZero]) (fun j ↦ by simp [insertZero]) i

private def sliceZero {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    (f : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) : AddMonoidAlgebra R (Fin M → ℤ) :=
  AddMonoidAlgebra.comapDomain (insertZero r) (insertZero_injective r) f

private lemma coeff_sliceZero {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    (f : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) (k : Fin M → ℤ) :
    (sliceZero r f).coeff k = f.coeff (insertZero r k) := by
  simp [sliceZero]

private lemma sliceZero_one {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1)) :
    sliceZero r (1 : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) = 1 := by
  ext k
  rw [coeff_sliceZero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, ← insertZero_zero r]
  by_cases hk : k = 0
  · simp [hk]
  · simp [(insertZero_injective r).eq_iff, Ne.symm hk]

private lemma sliceZero_sub {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    (f g : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) :
    sliceZero r (f - g) = sliceZero r f - sliceZero r g := by
  ext k; simp [coeff_sliceZero]

private lemma sliceZero_mul {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {f g : AddMonoidAlgebra R (Fin (M + 1) → ℤ)}
    (hf : IsNonposCoord r f) (hg : IsNonposCoord r g) :
    sliceZero r (f * g) = sliceZero r f * sliceZero r g := by
  classical
  ext k
  rw [coeff_sliceZero, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  have hsupp (p : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) :
      p.coeff.support.filter (fun m ↦ m r = 0) =
        (sliceZero r p).coeff.support.image (insertZero r) := by
    ext m
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, coeff_sliceZero]
    constructor
    · rintro ⟨hm, hmr⟩
      have heq : insertZero r (m ∘ r.succAbove) = m := by
        ext i; refine Fin.succAboveCases r (by simp [insertZero, hmr])
          (fun j ↦ by simp [insertZero]) i
      exact ⟨m ∘ r.succAbove, by rwa [heq], heq⟩
    · rintro ⟨m', hm', rfl⟩; exact ⟨hm', by simp [insertZero]⟩
  have hfilt :
      f.coeff.sum (fun k₁ c₁ ↦ g.coeff.sum fun k₂ c₂ ↦
          if k₁ + k₂ = insertZero r k then c₁ * c₂ else 0) =
        ∑ k₁ ∈ f.coeff.support.filter (fun m ↦ m r = 0),
          ∑ k₂ ∈ g.coeff.support.filter (fun m ↦ m r = 0),
            if k₁ + k₂ = insertZero r k then f.coeff k₁ * g.coeff k₂ else 0 := by
    rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not f.coeff.support (fun m ↦ m r = 0)]
    have hz1 :
        ∑ k₁ ∈ f.coeff.support.filter (fun m ↦ ¬ m r = 0),
          g.coeff.sum (fun k₂ c₂ ↦
            if k₁ + k₂ = insertZero r k then f.coeff k₁ * c₂ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      have h1 := hf k₁ (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hk₁).1)
      have h1ne : k₁ r ≠ 0 := (Finset.mem_filter.mp hk₁).2
      have h2 := hg k₂ (Finsupp.mem_support_iff.mp hk₂)
      rw [ite_eq_right]
      intro hadd
      have : k₁ r + k₂ r = 0 := by
        have := congrFun hadd r; simpa [insertZero] using this
      omega
    rw [hz1, add_zero]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not g.coeff.support (fun m ↦ m r = 0)]
    have hz2 :
        ∑ k₂ ∈ g.coeff.support.filter (fun m ↦ ¬ m r = 0),
          (if k₁ + k₂ = insertZero r k then f.coeff k₁ * g.coeff k₂ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      have h1 : k₁ r = 0 := (Finset.mem_filter.mp hk₁).2
      have h2ne : k₂ r ≠ 0 := (Finset.mem_filter.mp hk₂).2
      rw [ite_eq_right]
      intro hadd
      have : k₁ r + k₂ r = 0 := by
        have := congrFun hadd r; simpa [insertZero] using this
      omega
    rw [hz2, add_zero]
  rw [hfilt, hsupp f, hsupp g,
    Finset.sum_image (fun _ _ _ _ h ↦ insertZero_injective r h), Finsupp.sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ insertZero_injective r h), Finsupp.sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simp only [← insertZero_add r k₁ k₂, (insertZero_injective r).eq_iff, coeff_sliceZero]

private lemma sliceZero_pow {R : Type*} [CommRing R] {M : ℕ} (r : Fin (M + 1))
    {f : AddMonoidAlgebra R (Fin (M + 1) → ℤ)} (hf : IsNonposCoord r f) (n : ℕ) :
    sliceZero r (f ^ n) = sliceZero r f ^ n := by
  induction n with
  | zero => simpa using sliceZero_one (R := R) r
  | succ n ih => rw [pow_succ, pow_succ, sliceZero_mul r (isNonposCoord_pow r hf n) hf, ih]

private lemma sliceZero_prod {R : Type*} [CommRing R] {M : ℕ} {ι : Type*} (r : Fin (M + 1))
    (s : Finset ι) (f : ι → AddMonoidAlgebra R (Fin (M + 1) → ℤ)) :
    (∀ i ∈ s, IsNonposCoord r (f i)) → sliceZero r (∏ i ∈ s, f i) = ∏ i ∈ s, sliceZero r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using sliceZero_one (R := R) r
  | @insert i s hi ih =>
    intro hf
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      sliceZero_mul r (hf i (Finset.mem_insert_self i s))
        (isNonposCoord_prod r s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Zero-exponent dimension reduction**: if the `r`-th exponent `a r` vanishes, the constant term
of `dysonLaurentPoly R a` equals the constant term of `dysonLaurentPoly R (a ∘ r.succAbove)` in
one fewer variable. -/
theorem dysonConstantTerm_succ_of_eq_zero (R : Type*) [CommRing R] {M : ℕ}
    {a : Fin (M + 1) → ℕ} {r : Fin (M + 1)} (hr : a r = 0) :
    (dysonLaurentPoly R a).coeff 0 = (dysonLaurentPoly R (a ∘ r.succAbove)).coeff 0 := by
  have hslice : sliceZero r (dysonLaurentPoly R a) = dysonLaurentPoly R (a ∘ r.succAbove) := by
    have hfac_nonpos (i j : Fin (M + 1)) (hir : i ≠ r) :
        IsNonposCoord r
          (1 - AddMonoidAlgebra.single (Pi.single i (1 : ℤ) - Pi.single j 1) (1 : R)) := by
      refine isNonposCoord_sub r (isNonposCoord_one r) (isNonposCoord_single r ?_ 1)
      by_cases hjr : j = r
      · simp [hir.symm, hjr]
      · simp [hir.symm, Ne.symm hjr]
    rw [dysonLaurentPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hr1 :
        ∏ j ∈ Finset.univ.erase r,
          ((1 : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) -
            AddMonoidAlgebra.single (Pi.single r (1 : ℤ) - Pi.single j 1) (1 : R)) ^ a r = 1 :=
      by simp [hr]
    rw [hr1, one_mul, sliceZero_prod r _ _ fun i hi ↦ isNonposCoord_prod r _ _ fun j _ ↦
      isNonposCoord_pow r (hfac_nonpos i j (Finset.mem_erase.mp hi).1) (a i)]
    have hbij :
        ∏ i ∈ Finset.univ.erase r, sliceZero r (∏ j ∈ Finset.univ.erase i,
          (1 - AddMonoidAlgebra.single (Pi.single i (1 : ℤ) - Pi.single j 1) (1 : R)) ^ a i) =
        ∏ i' : Fin M, sliceZero r (∏ j ∈ Finset.univ.erase (r.succAbove i'),
          ((1 : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) - AddMonoidAlgebra.single
            (Pi.single (r.succAbove i') (1 : ℤ) - Pi.single j 1) (1 : R)) ^
            a (r.succAbove i')) :=
      (Finset.prod_bij (fun i' _ ↦ r.succAbove i')
        (fun i' _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r i', Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun i hi ↦ by
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
          exact ⟨i', Finset.mem_univ _, hi'⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, dysonLaurentPoly_def]
    refine Finset.prod_congr rfl fun i' _ ↦ ?_
    have hir : r.succAbove i' ≠ r := Fin.succAbove_ne r i'
    rw [sliceZero_prod r _ _ fun j _ ↦ isNonposCoord_pow r (hfac_nonpos _ j hir) _,
      ← Finset.mul_prod_erase (Finset.univ.erase (r.succAbove i')) _
        (Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_univ _⟩)]
    have hjr_one :
        sliceZero r (((1 : AddMonoidAlgebra R (Fin (M + 1) → ℤ)) - AddMonoidAlgebra.single
            (Pi.single (r.succAbove i') (1 : ℤ) - Pi.single r 1) (1 : R)) ^
          a (r.succAbove i')) = 1 := by
      rw [sliceZero_pow r (hfac_nonpos _ r hir), sliceZero_sub, sliceZero_one]
      have hzero : sliceZero r (AddMonoidAlgebra.single
          (Pi.single (r.succAbove i') (1 : ℤ) - Pi.single r 1) (1 : R)) = 0 := by
        ext k
        rw [coeff_sliceZero, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
          FunLike.coe_zero, Pi.zero_apply]
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        have hval := congrFun heq r
        simp [insertZero, hir.symm] at hval
      rw [hzero, sub_zero, one_pow]
    rw [hjr_one, one_mul]
    refine (Finset.prod_bij (fun j' _ ↦ r.succAbove j')
      (fun j' hj' ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r j',
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.succAbove_right_injective h),
          Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ by
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
        refine ⟨j', Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, rfl⟩
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (congrArg r.succAbove h))
      (fun j' _ ↦ ?_)).symm
    rw [sliceZero_pow r (hfac_nonpos _ (r.succAbove j') hir), sliceZero_sub, sliceZero_one]
    congr 2
    have hvec : (Pi.single (r.succAbove i') (1 : ℤ) -
          Pi.single (r.succAbove j') 1 : Fin (M + 1) → ℤ) =
        insertZero r (Pi.single i' 1 - Pi.single j' 1) := by
      ext m
      refine Fin.succAboveCases r ?_ ?_ m
      · simp [insertZero, (Fin.succAbove_ne r i').symm, (Fin.succAbove_ne r j').symm]
      · intro k
        simp only [insertZero, Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.single_apply,
          Fin.succAbove_right_injective.eq_iff]
    rw [hvec]
    exact (AddMonoidAlgebra.comapDomain_single_map (insertZero r) (insertZero_injective r) _ _).symm
  have h0 := congrArg (fun p : AddMonoidAlgebra R (Fin M → ℤ) ↦ p.coeff 0) hslice
  simpa only [coeff_sliceZero, insertZero_zero] using h0

/-! ### Part 4: Dyson's constant term theorem -/

private lemma multinomial_univ_eq_sum_update {M : ℕ} (hM : 1 ≤ M) {a : Fin M → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    Nat.multinomial Finset.univ a =
      ∑ r : Fin M, Nat.multinomial Finset.univ (Function.update a r (a r - 1)) := by
  have hpos : 0 < ∏ i : Fin M, (a i)! :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (a i)
  apply Nat.mul_left_cancel hpos
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hsum_pos : 1 ≤ ∑ i : Fin M, a i :=
    (ha (⟨0, hM⟩ : Fin M)).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
  have hterm (r : Fin M) :
      (∏ i : Fin M, (a i)!) * Nat.multinomial Finset.univ (Function.update a r (a r - 1)) =
        a r * ((∑ i : Fin M, a i) - 1)! := by
    have hprod : ∏ i : Fin M, (a i)! =
        a r * ∏ i : Fin M, (Function.update a r (a r - 1) i)! := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (Function.update a r (a r - 1) i)!)
          (Finset.mem_univ r), Function.update_self, ← mul_assoc]
      congr 1
      · conv_lhs => rw [← Nat.sub_add_cancel (ha r)]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (ha r)]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hsum : ∑ i : Fin M, Function.update a r (a r - 1) i = (∑ i : Fin M, a i) - 1 := by
      have heq : ∑ i ∈ Finset.univ.erase r, Function.update a r (a r - 1) i =
          ∑ i ∈ Finset.univ.erase r, a i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ a
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ r), Function.update_self, heq]
      have := ha r; omega
    rw [hprod, mul_assoc, Nat.multinomial_spec, hsum]
  simp_rw [hterm, ← Finset.sum_mul]
  conv_lhs => rw [← Nat.sub_add_cancel hsum_pos]
  rw [Nat.factorial_succ, Nat.sub_add_cancel hsum_pos]

private lemma multinomial_univ_succ_of_eq_zero {M : ℕ} {a : Fin (M + 1) → ℕ}
    {r : Fin (M + 1)} (hr : a r = 0) :
    Nat.multinomial Finset.univ (a ∘ r.succAbove) = Nat.multinomial Finset.univ a := by
  simp only [Nat.multinomial, Function.comp_apply]
  rw [Fin.sum_univ_succAbove a r, Fin.prod_univ_succAbove (fun i ↦ (a i)!) r, hr,
    zero_add, Nat.factorial_zero, one_mul]

/-- **Dyson's constant term theorem**: over any commutative ring `R`, the constant term of
`dysonLaurentPoly R a = ∏_{i ≠ j} (1 - x_i / x_j)^{a_i}` equals the multinomial coefficient
`Nat.multinomial Finset.univ a = (∑ i, a i)! / ∏ i, (a i)!`. -/
theorem dysonConstantTerm_eq_multinomial (R : Type*) [CommRing R] {M : ℕ} (a : Fin M → ℕ) :
    (dysonLaurentPoly R a).coeff 0 = (Nat.multinomial Finset.univ a : R) := by
  suffices h : ∀ N : ℕ, ∀ {M : ℕ} (a : Fin M → ℕ), M + ∑ i : Fin M, a i = N →
      (dysonLaurentPoly R a).coeff 0 = (Nat.multinomial Finset.univ a : R) from
    h (M + ∑ i : Fin M, a i) a rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro M a hN
    cases M with
    | zero =>
      rw [dysonLaurentPoly_zero_vars, AddMonoidAlgebra.coeff_one_zero]
      simp [Nat.multinomial]
    | succ M' =>
      by_cases hzero : ∃ r : Fin (M' + 1), a r = 0
      · obtain ⟨r, hr⟩ := hzero
        rw [dysonConstantTerm_succ_of_eq_zero R hr]
        have hlt : M' + ∑ i : Fin M', (a ∘ r.succAbove) i < N := by
          have hsum := Fin.sum_univ_succAbove a r
          rw [hr, zero_add] at hsum
          simp only [Function.comp_apply]; omega
        rw [ih _ hlt (a ∘ r.succAbove) rfl, multinomial_univ_succ_of_eq_zero hr]
      · push Not at hzero
        have ha : ∀ i : Fin (M' + 1), 1 ≤ a i := fun i ↦ Nat.one_le_iff_ne_zero.mpr (hzero i)
        have hsum0 :
            (∑ r : Fin (M' + 1), dysonLaurentPoly R (Function.update a r (a r - 1))).coeff 0 =
              ∑ r : Fin (M' + 1), (dysonLaurentPoly R (Function.update a r (a r - 1))).coeff 0 := by
          classical
          refine Finset.induction_on (Finset.univ : Finset (Fin (M' + 1))) (by simp)
            fun r s hr ih ↦ ?_
          rw [Finset.sum_insert hr, Finset.sum_insert hr, AddMonoidAlgebra.coeff_add,
            add_apply, ih]
        rw [dysonLaurentPoly_eq_sum_update R (Nat.succ_pos M') ha, hsum0,
          multinomial_univ_eq_sum_update (Nat.succ_pos M') ha, Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hlt : (M' + 1) + ∑ i : Fin (M' + 1), Function.update a r (a r - 1) i < N := by
          have hsum : ∑ i : Fin (M' + 1), Function.update a r (a r - 1) i =
              (∑ i : Fin (M' + 1), a i) - 1 := by
            have heq : ∑ i ∈ Finset.univ.erase r, Function.update a r (a r - 1) i =
                ∑ i ∈ Finset.univ.erase r, a i :=
              Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ a
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ r), Function.update_self, heq]
            have := ha r; omega
          have hpos : 1 ≤ ∑ i : Fin (M' + 1), a i :=
            (ha r).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
          omega
        exact ih _ hlt (Function.update a r (a r - 1)) rfl

/-- Equal-exponent specialization of Dyson's constant term theorem: for any commutative ring `R`
and `M, k : ℕ`, the constant term of `∏_{i ≠ j} (1 - x_i / x_j)^k` equals `(M * k)! / (k!)^M`. -/
theorem dysonConstantTerm_const (R : Type*) [CommRing R] (M k : ℕ) :
    (dysonLaurentPoly R (fun _ : Fin M ↦ k)).coeff 0 =
      (((M * k).factorial / (k.factorial ^ M) : ℕ) : R) := by
  rw [dysonConstantTerm_eq_multinomial]
  simp [Nat.multinomial, Finset.sum_const, Finset.prod_const]

/-- On the unit circle (`∀ i, ‖z i‖ = 1`), the equal-exponent Dyson Laurent polynomial evaluates to
the real nonnegative Vandermonde power `∏_{i < j} ‖z j - z i‖ ^ (2 * k)`. -/
theorem evalLaurentPoly_dysonLaurentPoly_const_eq_prod_norm {M : ℕ} (k : ℕ) {z : Fin M → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    evalLaurentPoly z (dysonLaurentPoly ℂ (fun _ : Fin M ↦ k)) =
      ((∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ (2 * k) : ℝ) : ℂ) := by
  have hzne : ∀ i, z i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hz i]; exact one_ne_zero)
  have hpair (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      (1 - u / v) * (1 - v / u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
    have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have hvne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    have hcu : starRingEnd ℂ u = u⁻¹ := mul_left_cancel₀ hune <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one,
        mul_inv_cancel₀ hune]
    have hcv : starRingEnd ℂ v = v⁻¹ := mul_left_cancel₀ hvne <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one,
        mul_inv_cancel₀ hvne]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, hcu, hcv]
    field_simp [hune, hvne]
  rw [evalLaurentPoly_dysonLaurentPoly hzne]
  have hsplit (i : Fin M) :
      ∏ j ∈ Finset.univ.erase i, (1 - z i / z j) ^ k =
        (∏ j ∈ Finset.Ioi i, (1 - z i / z j) ^ k) * (∏ j ∈ Finset.Iio i, (1 - z i / z j) ^ k) := by
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        not_lt_of_gt (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    rw [hunion, Finset.prod_union hdisj]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have hswap :
      ∏ i : Fin M, ∏ j ∈ Finset.Iio i, (1 - z i / z j) ^ k =
        ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 - z j / z i) ^ k := by
    have hIio (i : Fin M) : Finset.Iio i = Finset.univ.filter (· < i) := by ext j; simp
    have hIoi (i : Fin M) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext j; simp
    simp_rw [hIio, hIoi, Finset.prod_filter]
    exact Finset.prod_comm
  rw [hswap, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← mul_pow, hpair (z i) (z j) (hz i) (hz j), Complex.ofReal_pow, Complex.ofReal_pow,
    ← pow_mul]

end Combinatorics

end
