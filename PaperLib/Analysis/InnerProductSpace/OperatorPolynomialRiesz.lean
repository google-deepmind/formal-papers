module

public import PaperLib.Algebra.Star.FormLocalization
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import PaperLib.Analysis.Fourier.FejerRiesz.Rosenblum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Operator-Valued Polynomial Riesz Representation

This module proves the operator-valued Riesz-type representation theorem on `[0, ∞)` for
polynomials with bounded self-adjoint operator coefficients on an arbitrary real Hilbert space
(Cimprič and Zalar, *J. Math. Anal. Appl.* 401 (2013), Proposition 3(2);
 ):

For any complete real Hilbert space `H` and any operator polynomial `F: Polynomial (H →L[ℝ] H)`
satisfying `0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)` for all `t ≥ 0` (which automatically forces
all coefficients `F.coeff k` to be self-adjoint), there exist `n m: ℕ` and finite families
`U: Fin n → Polynomial (H →L[ℝ] H)` and `V: Fin m → Polynomial (H →L[ℝ] H)` (in fact with
`n = 2` and `m = 2`) such that
`F = (∑ i: Fin n, star (U i) * U i) + Polynomial.X * (∑ j: Fin m, star (V j) * V j)`.

The proof proceeds in four stages:
1. **Complex real-line operator Fejér–Riesz factorization**
   (`ContinuousLinearMap.exists_star_mul_self_of_nonneg_real`,
 ): via the Cayley transform `s = i (1 - z) / (1 + z)`, a
   complex operator polynomial `G: Polynomial (K →L[ℂ] K)` positive on `ℝ` lifts to an
   operator Laurent polynomial positive on the unit circle, which factors as `star W * W` by
   Rosenblum's operator Fejér–Riesz theorem
   (`PaperLib.LaurentPolynomial.exists_outer_operator_fejerRiesz`).
2. **Complex half-line `[0, ∞)` Riesz factorization**
   (`ContinuousLinearMap.exists_star_mul_self_add_X_mul_of_nonneg`,
 ): applying real-line factorization to `s ↦ F(s²)` and
   separating `W` into even and odd parts produces `F = star A * A + X * (star B * B)`.
3. **Real real-line sum of two Hermitian squares**
   (`ContinuousLinearMap.exists_two_star_mul_self_of_nonneg_real`,
 ): complexifying `G: Polynomial (H →L[ℝ] H)` to the `L²`
   complexification `WithLp 2 (TauCeti.Complexification H)` and splitting the complex spectral
   factor into real and imaginary operator parts yields `G = star U₀ * U₀ + star U₁ * U₁`.
4. **Half-line `[0, ∞)` Riesz representation**
   (`ContinuousLinearMap.exists_four_star_mul_self_add_X_mul_of_nonneg`,
   `ContinuousLinearMap.exists_sum_star_mul_self_add_X_mul_of_nonneg`,
   `ContinuousLinearMap.nonneg_eval_of_nonneg_iff_exists_sum_star_mul_self_add_X_mul`,
 ): applying Step 3 to `s ↦ F(s²)` and separating the two
   factors into even and odd parts produces four real operator polynomials `A₀, A₁, B₀, B₁` with
   `F(X) = star A₀ * A₀ + star A₁ * A₁ + X (star B₀ * B₀ + star B₁ * B₁)`.

## Main declarations

* `ContinuousLinearMap.eval_star_algebraMap_real`: evaluation of `star P` at a real scalar equals
  `(P.eval (algebraMap ℝ (H →L[ℝ] H) t))†`.
* `ContinuousLinearMap.eval_star_algebraMap_complex_ofReal`: evaluation of `star P` at a real
  scalar `(s: ℂ)` equals `(P.eval (algebraMap ℂ (K →L[ℂ] K) (s: ℂ)))†`.
* `ContinuousLinearMap.eval_sum_star_mul_self_add_X_mul`: pointwise evaluation formula for
  a sum of Hermitian polynomial squares plus `X` times a sum of Hermitian polynomial squares.
* `ContinuousLinearMap.exists_star_mul_self_of_nonneg_real`: real-line Fejér–Riesz
  factorization `G = star W * W` on an arbitrary complete complex Hilbert space.
* `ContinuousLinearMap.exists_star_mul_self_add_X_mul_of_nonneg`: half-line Riesz representation
  `F = star A * A + X * (star B * B)` on an arbitrary complete complex Hilbert space.
* `ContinuousLinearMap.exists_two_star_mul_self_of_nonneg_real`: real-line representation
  `G = star U₀ * U₀ + star U₁ * U₁` on an arbitrary complete real Hilbert space.
* `ContinuousLinearMap.isSelfAdjoint_coeff_of_forall_eval_nonneg`: positivity on `[0, ∞)` forces
  all coefficients to be self-adjoint.
* `ContinuousLinearMap.exists_four_star_mul_self_add_X_mul_of_nonneg`: explicit four-polynomial
  Riesz representation on `[0, ∞)` for a real-Hilbert-space operator polynomial.
* `ContinuousLinearMap.exists_sum_star_mul_self_add_X_mul_of_nonneg`: indexed finite-sum Riesz
  representation on `[0, ∞)` for a real-Hilbert-space operator polynomial.
* `ContinuousLinearMap.nonneg_eval_of_nonneg_iff_exists_sum_star_mul_self_add_X_mul`:
  equivalence between positivity on `[0, ∞)` and the Riesz sum-of-squares representation.
* `ContinuousLinearMap.exists_nonneg_halfLine_riesz_witness_fin_two` and
  `ContinuousLinearMap.exists_not_nonneg_halfLine_riesz_witness_fin_two`: positive and negative
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Samya Kumar Ray, *Unique operator space structures on a family of two dimensional Banach
  spaces*, arXiv:2610.04608 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped PaperLib.AddGroupStarAlgebra InnerProduct InnerProductSpace LaurentPolynomial

universe u

namespace ContinuousLinearMap

/-! ### 1. Evaluation and Identity Calculus for Operator Polynomials -/

section PolynomialCalculus

private lemma eval_algebraMap_eq_sum {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    (P : Polynomial A) (c : 𝕜) :
    P.eval (algebraMap 𝕜 A c) = ∑ k ∈ P.support, (c ^ k) • P.coeff k := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_one]

private lemma eval_algebraMap_eq_sum_range {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A]
    [Algebra 𝕜 A] (P : Polynomial A) (N : ℕ) (hN : P.natDegree < N) (c : 𝕜) :
    P.eval (algebraMap 𝕜 A c) = ∑ k ∈ Finset.range N, (c ^ k) • P.coeff k := by
  rw [eval_algebraMap_eq_sum]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN)) fun k _ hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, smul_zero]

private lemma eval_mul_algebraMap {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    (P Q : Polynomial A) (c : 𝕜) :
    (P * Q).eval (algebraMap 𝕜 A c) = P.eval (algebraMap 𝕜 A c) * Q.eval (algebraMap 𝕜 A c) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.eval_C_mul,
      Polynomial.eval_C_mul, mul_assoc]
    congr 1
    rw [((Polynomial.commute_X Q).pow_left n).eq, Polynomial.eval_mul_X_pow,
      Polynomial.eval_X_pow, ← map_pow, Algebra.commutes (c ^ n) (Q.eval (algebraMap 𝕜 A c)),
      map_pow]

private lemma eval_pow_algebraMap {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    (P : Polynomial A) (n : ℕ) (c : 𝕜) :
    (P ^ n).eval (algebraMap 𝕜 A c) = (P.eval (algebraMap 𝕜 A c)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, eval_mul_algebraMap, ih, pow_succ]

private lemma eval_X_mul_algebraMap {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    (P : Polynomial A) (c : 𝕜) :
    (Polynomial.X * P).eval (algebraMap 𝕜 A c) = c • P.eval (algebraMap 𝕜 A c) := by
  rw [eval_mul_algebraMap, Polynomial.eval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

private lemma eval_comp_X_sq_algebraMap {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A]
    [Algebra 𝕜 A] (P : Polynomial A) (c : 𝕜) :
    (P.comp (Polynomial.X ^ 2)).eval (algebraMap 𝕜 A c) = P.eval (algebraMap 𝕜 A (c ^ 2)) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
      Polynomial.eval_monomial, map_pow, ← pow_mul, mul_comm 2 n]

private lemma eval_finset_sum {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → Polynomial A)
    (x : A) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  Polynomial.eval_finsetSum s f x

private lemma finset_sum_coeff {ι A : Type*} [Semiring A] (s : Finset ι) (f : ι → Polynomial A)
    (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum ({ toFun := fun p : Polynomial A ↦ p.coeff n
             map_zero' := Polynomial.coeff_zero n
             map_add' := fun p q ↦ Polynomial.coeff_add p q n } : Polynomial A →+ A) f s

/-- Evaluating `star P` at a real scalar `t` gives the adjoint of
`P.eval (algebraMap ℝ (H →L[ℝ] H) t)`. -/
theorem eval_star_algebraMap_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : Polynomial (H →L[ℝ] H)) (t : ℝ) :
    (star P).eval (algebraMap ℝ (H →L[ℝ] H) t) =
      (P.eval (algebraMap ℝ (H →L[ℝ] H) t))† := by
  have hsup : (star P).support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_star, star_ne_zero] at hk
    exact Polynomial.mem_support_iff.mpr hk
  rw [eval_algebraMap_eq_sum, eval_algebraMap_eq_sum, ← ContinuousLinearMap.star_eq_adjoint,
    star_sum, Finset.sum_subset hsup]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_star, star_smul, star_trivial (t ^ k)]
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk, smul_zero]

/-- Evaluating `star P` at a real scalar `(s : ℂ)` gives the adjoint of
`P.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))`. -/
theorem eval_star_algebraMap_complex_ofReal {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (P : Polynomial (K →L[ℂ] K)) (s : ℝ) :
    (star P).eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) =
      (P.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)))† := by
  have hsup : (star P).support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_star, star_ne_zero] at hk
    exact Polynomial.mem_support_iff.mpr hk
  rw [eval_algebraMap_eq_sum, eval_algebraMap_eq_sum, ← ContinuousLinearMap.star_eq_adjoint,
    star_sum, Finset.sum_subset hsup]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_star, star_smul, Complex.star_def, ← Complex.ofReal_pow,
      Complex.conj_ofReal]
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk, smul_zero]

/-- Pointwise evaluation at `t : ℝ` of a Riesz-type operator polynomial
`(∑ i, star (U i) * U i) + Polynomial.X * (∑ j, star (V j) * V j)`. -/
theorem eval_sum_star_mul_self_add_X_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {n m : ℕ} (U : Fin n → Polynomial (H →L[ℝ] H)) (V : Fin m → Polynomial (H →L[ℝ] H))
    (t : ℝ) :
    ((∑ i : Fin n, star (U i) * U i) +
        Polynomial.X * (∑ j : Fin m, star (V j) * V j)).eval
        (algebraMap ℝ (H →L[ℝ] H) t) =
      (∑ i : Fin n, (U i).eval (algebraMap ℝ (H →L[ℝ] H) t) † ∘L
        (U i).eval (algebraMap ℝ (H →L[ℝ] H) t)) +
      t • (∑ j : Fin m, (V j).eval (algebraMap ℝ (H →L[ℝ] H) t) † ∘L
        (V j).eval (algebraMap ℝ (H →L[ℝ] H) t)) := by
  rw [Polynomial.eval_add, eval_finset_sum, eval_X_mul_algebraMap, eval_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul_algebraMap, eval_star_algebraMap_real, ContinuousLinearMap.mul_def]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul_algebraMap, eval_star_algebraMap_real, ContinuousLinearMap.mul_def]

private lemma eq_zero_of_eval_algebraMap_eq_zero_on_infinite {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {S : Set 𝕜} (hS : S.Infinite)
    (R : Polynomial (E →L[𝕜] E))
    (h : ∀ c ∈ S, R.eval (algebraMap 𝕜 (E →L[𝕜] E) c) = 0) : R = 0 := by
  ext k x
  rw [Polynomial.coeff_zero, zero_apply]
  refine ext_inner_left 𝕜 fun u ↦ ?_
  let φ : (E →L[𝕜] E) →ₗ[𝕜] 𝕜 :=
    { toFun := fun T ↦ ⟪u, T x⟫_𝕜
      map_add' := fun T₁ T₂ ↦ inner_add_right u (T₁ x) (T₂ x)
      map_smul' := fun c T ↦ inner_smul_right u (T x) c }
  let f : Polynomial 𝕜 := ∑ n ∈ R.support, Polynomial.monomial n (φ (R.coeff n))
  have hf_coeff (n : ℕ) : f.coeff n = φ (R.coeff n) := by
    rw [finset_sum_coeff]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq R.support n (fun m ↦ φ (R.coeff m))]
    by_cases hn : n ∈ R.support
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn,
        Polynomial.notMem_support_iff.mp hn, map_zero]
  have hf_eval (c : 𝕜) : f.eval c = ⟪u, (R.eval (algebraMap 𝕜 (E →L[𝕜] E) c)) x⟫_𝕜 := by
    have h1 : f.eval c = ∑ n ∈ f.support, c ^ n * f.coeff n := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    have hsup : f.support ⊆ R.support := by
      intro n hn
      rw [Polynomial.mem_support_iff, hf_coeff] at hn
      rw [Polynomial.mem_support_iff]
      intro h0
      exact hn (by rw [h0, map_zero])
    rw [h1, Finset.sum_subset hsup]
    · rw [eval_algebraMap_eq_sum, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hf_coeff, smul_apply, inner_smul_right]
      rfl
    · intro n _ hn
      rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
  have hf_roots : {c : 𝕜 | f.IsRoot c}.Infinite := by
    refine hS.mono fun c hc ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hf_eval c, h c hc, zero_apply, inner_zero_right]
  have hcoeff := congrArg (fun p : Polynomial 𝕜 ↦ p.coeff k)
    (Polynomial.eq_zero_of_infinite_isRoot f hf_roots)
  simpa [hf_coeff, φ] using hcoeff

private lemma eq_of_eval_algebraMap_real_eq_on_infinite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set ℝ} (hS : S.Infinite) {P Q : Polynomial (H →L[ℝ] H)}
    (h : ∀ t ∈ S, P.eval (algebraMap ℝ (H →L[ℝ] H) t) = Q.eval (algebraMap ℝ (H →L[ℝ] H) t)) :
    P = Q :=
  sub_eq_zero.mp <| eq_zero_of_eval_algebraMap_eq_zero_on_infinite hS (P - Q) fun t ht ↦ by
    rw [Polynomial.eval_sub, h t ht, sub_self]

private lemma eq_of_eval_algebraMap_complex_ofReal_eq_on_infinite {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {S : Set ℝ} (hS : S.Infinite)
    {P Q : Polynomial (K →L[ℂ] K)}
    (h : ∀ s ∈ S, P.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) =
      Q.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) :
    P = Q :=
  sub_eq_zero.mp <| eq_zero_of_eval_algebraMap_eq_zero_on_infinite
    (hS.image Complex.ofReal_injective.injOn) (P - Q) fun _ hc ↦ by
      rcases hc with ⟨s, hs, rfl⟩
      rw [Polynomial.eval_sub, h s hs, sub_self]

end PolynomialCalculus

/-! ### 2. Complex Real-Line Operator Fejér–Riesz Factorization -/

section ComplexRealLine

open PaperLib.LaurentPolynomial

private lemma real_poly_nonneg_leadingCoeff_even_natDegree {g : Polynomial ℝ}
    (hg : ∀ s : ℝ, 0 ≤ g.eval s) :
    0 ≤ g.leadingCoeff ∧ (g ≠ 0 → Even g.natDegree) := by
  by_cases hdeg0 : g.natDegree = 0
  · have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlead : g.leadingCoeff = g.eval 0 := by
      rw [Polynomial.leadingCoeff, hdeg0]
      conv_rhs => rw [hgC]
      simp
    refine ⟨hlead ▸ hg 0, fun _ ↦ hdeg0 ▸ Even.zero⟩
  · have hdeg_pos : 0 < g.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
      (Nat.pos_of_ne_zero hdeg0)
    have hlead_pos : 0 < g.leadingCoeff := by
      by_contra hle
      push Not at hle
      have htend : Filter.Tendsto (fun s : ℝ ↦ g.eval s) Filter.atTop Filter.atBot :=
        Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg_pos hle
      obtain ⟨s, hs⟩ := (htend.eventually (Filter.eventually_lt_atBot 0)).exists
      exact absurd (hg s) (not_le_of_gt hs)
    refine ⟨hlead_pos.le, fun _ ↦ ?_⟩
    by_contra hnot_even
    have hodd : Odd g.natDegree := Nat.not_even_iff_odd.mp hnot_even
    let g₁ : Polynomial ℝ := g.comp (-Polynomial.X)
    have hg₁_deg : g₁.natDegree = g.natDegree := by
      simp [g₁, Polynomial.natDegree_comp]
    have hg₁_deg_pos : 0 < g₁.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
      (hg₁_deg ▸ Nat.pos_of_ne_zero hdeg0)
    have hg₁_lead : g₁.leadingCoeff = -g.leadingCoeff := by
      dsimp [g₁]
      rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg,
        Polynomial.leadingCoeff_X, hodd.neg_one_pow, mul_neg_one]
    have hg₁_neg : g₁.leadingCoeff ≤ 0 := by linarith
    have htend : Filter.Tendsto (fun s : ℝ ↦ g₁.eval s) Filter.atTop Filter.atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hg₁_deg_pos hg₁_neg
    obtain ⟨s, hs⟩ := (htend.eventually (Filter.eventually_lt_atBot 0)).exists
    have heval : g₁.eval s = g.eval (-s) := by simp [g₁]
    exact absurd (hg (-s)) (not_le_of_gt (heval ▸ hs))

private lemma unitCircleEval_toLaurent_algebraMap {A : Type*} [Semiring A] [Algebra ℂ A]
    (q : Polynomial A) (z : ℂ) :
    unitCircleEval q.toLaurent z = q.eval (algebraMap ℂ A z) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, unitCircleEval_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, unitCircleEval_C_mul_T, zpow_natCast,
      Polynomial.eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]

private lemma cayley_zpow_mul_one_add_pow {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    z ^ (-(m : ℤ)) * (1 + z) ^ (2 * m) = ((‖1 + z‖ ^ (2 * m) : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hconj : star z * z = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have hinv : z⁻¹ = star z := inv_eq_of_mul_eq_one_left hconj
  have hsq : z⁻¹ * (1 + z) ^ 2 = ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := by
    calc z⁻¹ * (1 + z) ^ 2 = (z⁻¹ + 1) * (1 + z) := by field_simp
      _ = star (1 + z) * (1 + z) := by rw [star_add, star_one, hinv, add_comm (star z) 1]
      _ = ((‖1 + z‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  calc z ^ (-(m : ℤ)) * (1 + z) ^ (2 * m)
      = (z⁻¹) ^ m * ((1 + z) ^ 2) ^ m := by
        rw [zpow_neg, zpow_natCast, inv_pow, pow_mul]
    _ = (z⁻¹ * (1 + z) ^ 2) ^ m := (mul_pow _ _ m).symm
    _ = (((‖1 + z‖ ^ 2 : ℝ) : ℂ)) ^ m := by rw [hsq]
    _ = ((‖1 + z‖ ^ (2 * m) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← pow_mul, mul_comm 2 m]

private lemma cayley_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ -1) :
    (Complex.I * (1 - z) / (1 + z)).im = 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1z : 1 + z ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_right h)
  have hconj : starRingEnd ℂ z = z⁻¹ := by
    have hmul : starRingEnd ℂ z * z = 1 := by
      rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
    exact (inv_eq_of_mul_eq_one_left hmul).symm
  rw [← Complex.conj_eq_iff_im, map_div₀, map_mul, Complex.conj_I, map_sub, map_add, map_one,
    hconj]
  have hnum : -Complex.I * (1 - z⁻¹) = z⁻¹ * (Complex.I * (1 - z)) := by
    field_simp [hz0]; ring
  have hden : 1 + z⁻¹ = z⁻¹ * (1 + z) := by
    field_simp [hz0]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hz0)]

private lemma isSelfAdjoint_coeff_of_forall_eval_complex_nonneg {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Polynomial (K →L[ℂ] K))
    (hG : ∀ s : ℝ, 0 ≤ G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) (k : ℕ) :
    IsSelfAdjoint (G.coeff k) := by
  have hstar_eq : star G = G := by
    refine eq_of_eval_algebraMap_complex_ofReal_eq_on_infinite Set.infinite_univ fun s _ ↦ ?_
    rw [eval_star_algebraMap_complex_ofReal]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp (hG s)).isSelfAdjoint).adjoint_eq
  rw [IsSelfAdjoint, ← Polynomial.coeff_star, hstar_eq]

private lemma real_poly_coeff_eval_complex_nonneg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (G : Polynomial (K →L[ℂ] K))
    (hG : ∀ s : ℝ, 0 ≤ G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) (x : K) :
    let g : Polynomial ℝ := ∑ k ∈ Finset.range (G.natDegree + 1),
      Polynomial.C (⟪x, G.coeff k x⟫_ℂ).re * Polynomial.X ^ k
    (∀ k : ℕ, g.coeff k = if k ≤ G.natDegree then (⟪x, G.coeff k x⟫_ℂ).re else 0) ∧
      (∀ s : ℝ, g.eval s = (⟪x, G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) x⟫_ℂ).re) := by
  intro g
  have hcoeff (k : ℕ) :
      g.coeff k = if k ≤ G.natDegree then (⟪x, G.coeff k x⟫_ℂ).re else 0 := by
    rw [finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ G.natDegree
    · have hmem : k ∈ Finset.range (G.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      rw [Finset.sum_ite_eq (Finset.range (G.natDegree + 1)) k
          (fun i ↦ (⟪x, G.coeff i x⟫_ℂ).re),
        ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
    · have hnot : k ∉ Finset.range (G.natDegree + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq (Finset.range (G.natDegree + 1)) k
          (fun i ↦ (⟪x, G.coeff i x⟫_ℂ).re),
        ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle hk]
  refine ⟨hcoeff, fun s ↦ ?_⟩
  have hsa (k : ℕ) : IsSelfAdjoint (G.coeff k) :=
    isSelfAdjoint_coeff_of_forall_eval_complex_nonneg G hG k
  have him (k : ℕ) : (⟪x, G.coeff k x⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    calc starRingEnd ℂ ⟪x, G.coeff k x⟫_ℂ = ⟪G.coeff k x, x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪x, G.coeff k x⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp (hsa k)) x x
  have heval_G : G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) =
      ∑ k ∈ Finset.range (G.natDegree + 1), ((s : ℂ) ^ k) • G.coeff k :=
    eval_algebraMap_eq_sum_range G (G.natDegree + 1) (Nat.lt_succ_self _) (s : ℂ)
  rw [heval_G, sum_apply, inner_sum]
  have hg_eval :
      g.eval s = ∑ k ∈ Finset.range (G.natDegree + 1), (⟪x, G.coeff k x⟫_ℂ).re * s ^ k := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hg_eval, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, inner_smul_right, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

/-- **Complex real-line operator Fejér–Riesz factorization.**
Every operator polynomial `G: Polynomial (K →L[ℂ] K)` on a complete complex Hilbert space `K`
that satisfies `0 ≤ G.eval (algebraMap ℂ (K →L[ℂ] K) (s: ℂ))` for all `s: ℝ` factors as
`G = star W * W` for some `W: Polynomial (K →L[ℂ] K)` with `2 * W.natDegree ≤ G.natDegree`. -/
theorem exists_star_mul_self_of_nonneg_real {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (G : Polynomial (K →L[ℂ] K))
    (hG : ∀ s : ℝ, 0 ≤ G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) :
    ∃ W : Polynomial (K →L[ℂ] K), G = star W * W ∧ 2 * W.natDegree ≤ G.natDegree := by
  by_cases hG0 : G = 0
  · refine ⟨0, by simp [hG0], by simp⟩
  have hsa : ∀ k : ℕ, IsSelfAdjoint (G.coeff k) :=
    isSelfAdjoint_coeff_of_forall_eval_complex_nonneg G hG
  have heven : Even G.natDegree := by
    have hlead0 : G.coeff G.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG0
    have hnot : ¬ ∀ x : K, ⟪(G.coeff G.natDegree) x, x⟫_ℂ = 0 := by
      intro h
      apply hlead0
      have hlin : (G.coeff G.natDegree).toLinearMap = 0 :=
        (inner_map_self_eq_zero _).mp h
      exact ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hlin x
    push Not at hnot
    rcases hnot with ⟨x₀, hx₀⟩
    let g₀ : Polynomial ℝ := ∑ k ∈ Finset.range (G.natDegree + 1),
      Polynomial.C (⟪x₀, G.coeff k x₀⟫_ℂ).re * Polynomial.X ^ k
    obtain ⟨hg₀_coeff, hg₀_eval⟩ := real_poly_coeff_eval_complex_nonneg G hG x₀
    have hg₀_nonneg : ∀ s : ℝ, 0 ≤ g₀.eval s := fun s ↦ by
      rw [hg₀_eval s]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hG s)).re_inner_nonneg_right x₀
    have him0 : (⟪x₀, G.coeff G.natDegree x₀⟫_ℂ).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      calc starRingEnd ℂ ⟪x₀, G.coeff G.natDegree x₀⟫_ℂ = ⟪G.coeff G.natDegree x₀, x₀⟫_ℂ :=
            inner_conj_symm _ _
        _ = ⟪x₀, G.coeff G.natDegree x₀⟫_ℂ :=
            (isSelfAdjoint_iff_isSymmetric.mp (hsa G.natDegree)) x₀ x₀
    have hre0 : (⟪x₀, G.coeff G.natDegree x₀⟫_ℂ).re ≠ 0 := by
      intro hre
      apply hx₀
      have hsym : ⟪G.coeff G.natDegree x₀, x₀⟫_ℂ = ⟪x₀, G.coeff G.natDegree x₀⟫_ℂ :=
        (isSelfAdjoint_iff_isSymmetric.mp (hsa G.natDegree)) x₀ x₀
      rw [hsym]
      exact Complex.ext hre him0
    have hg₀_coeff_top : g₀.coeff G.natDegree ≠ 0 := by
      rw [hg₀_coeff G.natDegree, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact hre0
    have hg₀_ne : g₀ ≠ 0 := fun h ↦ hg₀_coeff_top (by simp [h])
    have hg₀_deg : g₀.natDegree = G.natDegree := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hg₀_coeff_top)
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun k hk ↦ ?_
      rw [hg₀_coeff k, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hk)]
    rw [← hg₀_deg]
    exact (real_poly_nonneg_leadingCoeff_even_natDegree hg₀_nonneg).2 hg₀_ne
  have hlead_nonneg : 0 ≤ G.coeff G.natDegree := by
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ?_
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsa G.natDegree, fun x ↦ ?_⟩
    change 0 ≤ (⟪G.coeff G.natDegree x, x⟫_ℂ).re
    have hsym : ⟪G.coeff G.natDegree x, x⟫_ℂ = ⟪x, G.coeff G.natDegree x⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp (hsa G.natDegree)) x x
    rw [hsym]
    let g : Polynomial ℝ := ∑ k ∈ Finset.range (G.natDegree + 1),
      Polynomial.C (⟪x, G.coeff k x⟫_ℂ).re * Polynomial.X ^ k
    obtain ⟨hg_coeff, hg_eval⟩ := real_poly_coeff_eval_complex_nonneg G hG x
    have hg_nonneg : ∀ s : ℝ, 0 ≤ g.eval s := fun s ↦ by
      rw [hg_eval s]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hG s)).re_inner_nonneg_right x
    by_cases hx0 : (⟪x, G.coeff G.natDegree x⟫_ℂ).re = 0
    · exact hx0.ge
    · have hg_coeff_top : g.coeff G.natDegree ≠ 0 := by
        rw [hg_coeff G.natDegree, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        exact hx0
      have hg_deg : g.natDegree = G.natDegree := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hg_coeff_top)
        refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun k hk ↦ ?_
        rw [hg_coeff k, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hk)]
      have hlead := (real_poly_nonneg_leadingCoeff_even_natDegree hg_nonneg).1
      rw [Polynomial.leadingCoeff, hg_deg, hg_coeff G.natDegree,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hlead
      exact hlead
  rcases heven with ⟨m, hm_add⟩
  have hm : G.natDegree = 2 * m := by omega
  let Iop : K →L[ℂ] K := algebraMap ℂ (K →L[ℂ] K) Complex.I
  let Q : Polynomial (K →L[ℂ] K) := ∑ j ∈ Finset.range (2 * m + 1),
    Polynomial.C (G.coeff j) * (Polynomial.C Iop * (1 - Polynomial.X)) ^ j *
      (1 + Polynomial.X) ^ (2 * m - j)
  have hQ_deg : Q.natDegree ≤ 2 * m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (Polynomial.C (G.coeff j) * (Polynomial.C Iop * (1 - Polynomial.X)) ^ j).natDegree ≤
        j := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hsub : (Polynomial.C Iop * (1 - Polynomial.X)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using Nat.mul_le_mul_left j hsub
    have h2 : ((1 + Polynomial.X : Polynomial (K →L[ℂ] K)) ^ (2 * m - j)).natDegree ≤
        2 * m - j := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hadd : (1 + Polynomial.X : Polynomial (K →L[ℂ] K)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using Nat.mul_le_mul_left (2 * m - j) hadd
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  let p : (K →L[ℂ] K)[T;T⁻¹] := LaurentPolynomial.T (-(m : ℤ)) * Q.toLaurent
  have hsupp : ∀ k : ℤ, (m : ℤ) < |k| → p.coeff k = 0 := by
    intro k hk
    dsimp only [p]
    rw [LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T, sub_neg_eq_add]
    rw [lt_abs] at hk
    by_cases hneg : k + (m : ℤ) < 0
    · exact LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg Q hneg
    · have hnonneg : 0 ≤ k + (m : ℤ) := not_lt.mp hneg
      lift k + (m : ℤ) to ℕ using hnonneg with r hr
      rw [LaurentPolynomial.coeff_toLaurent_natCast]
      have hr_gt : 2 * m < r := by
        rcases hk with hk | hk <;> omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hr_gt)
  have hQ_eval (z : ℂ) : Q.eval (algebraMap ℂ (K →L[ℂ] K) z) =
      ∑ j ∈ Finset.range (2 * m + 1),
        ((Complex.I * (1 - z)) ^ j * (1 + z) ^ (2 * m - j)) • G.coeff j := by
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul_algebraMap, eval_mul_algebraMap, Polynomial.eval_C, eval_pow_algebraMap,
      eval_pow_algebraMap, eval_mul_algebraMap, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, show Iop = algebraMap ℂ (K →L[ℂ] K) Complex.I from rfl,
      ← map_one (algebraMap ℂ (K →L[ℂ] K)), ← map_sub, ← map_mul, ← map_pow, ← map_add,
      ← map_pow, mul_assoc, ← map_mul, ← Algebra.commutes _ (G.coeff j), ← Algebra.smul_def]
  have hp_eval_ne {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ -1) :
      unitCircleEval p z = ((‖1 + z‖ ^ (2 * m) : ℝ) : ℂ) •
        G.eval (algebraMap ℂ (K →L[ℂ] K) ((Complex.I * (1 - z) / (1 + z)).re : ℂ)) := by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have h1z : 1 + z ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_right h)
    have hs_eq : ((Complex.I * (1 - z) / (1 + z)).re : ℂ) = Complex.I * (1 - z) / (1 + z) :=
      Complex.ext rfl (by simp [cayley_im_eq_zero hz hz1])
    have hp_mul : unitCircleEval p z = (z ^ (-(m : ℤ))) • Q.eval (algebraMap ℂ (K →L[ℂ] K) z) := by
      rw [unitCircleEval_mul hz0, unitCircleEval_T,
        unitCircleEval_toLaurent_algebraMap, smul_mul_assoc, one_mul]
    rw [hp_mul, hQ_eval, Finset.smul_sum,
      eval_algebraMap_eq_sum_range G (2 * m + 1) (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_smul, smul_smul, hs_eq]
    congr 1
    have hpow : (Complex.I * (1 - z)) ^ j * (1 + z) ^ (2 * m - j) =
        (Complex.I * (1 - z) / (1 + z)) ^ j * (1 + z) ^ (2 * m) := by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero j h1z)]
      calc (Complex.I * (1 - z)) ^ j * (1 + z) ^ (2 * m - j) * (1 + z) ^ j
          = (Complex.I * (1 - z)) ^ j * ((1 + z) ^ (2 * m - j) * (1 + z) ^ j) := by ring
        _ = (Complex.I * (1 - z)) ^ j * (1 + z) ^ ((2 * m - j) + j) := by rw [← pow_add]
        _ = (Complex.I * (1 - z)) ^ j * (1 + z) ^ (2 * m) := by rw [Nat.sub_add_cancel hj_le]
    calc z ^ (-(m : ℤ)) * ((Complex.I * (1 - z)) ^ j * (1 + z) ^ (2 * m - j))
        = (z ^ (-(m : ℤ)) * (1 + z) ^ (2 * m)) * (Complex.I * (1 - z) / (1 + z)) ^ j := by
          rw [hpow]; ring
      _ = ((‖1 + z‖ ^ (2 * m) : ℝ) : ℂ) * (Complex.I * (1 - z) / (1 + z)) ^ j := by
          rw [cayley_zpow_mul_one_add_pow hz m]
  have hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z := by
    intro z hz
    by_cases hz1 : z = -1
    · subst hz1
      have hp_mul : unitCircleEval p (-1) =
          ((-1 : ℂ) ^ (-(m : ℤ))) • Q.eval (algebraMap ℂ (K →L[ℂ] K) (-1)) := by
        rw [unitCircleEval_mul (by norm_num), unitCircleEval_T,
          unitCircleEval_toLaurent_algebraMap, smul_mul_assoc, one_mul]
      rw [hp_mul, hQ_eval]
      have hterm : ∀ j ∈ Finset.range (2 * m + 1), j ≠ 2 * m →
          ((Complex.I * (1 - (-1))) ^ j * (1 + (-1)) ^ (2 * m - j)) • G.coeff j = 0 := by
        intro j hj hne
        have hj_lt : j < 2 * m := Nat.lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
        have h10 : (1 + (-1 : ℂ)) ^ (2 * m - j) = 0 := by
          rw [add_neg_cancel, zero_pow (by omega)]
        rw [h10, mul_zero, zero_smul]
      rw [Finset.sum_eq_single (2 * m) hterm (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [Nat.sub_self, pow_zero, mul_one, show (1 - (-1 : ℂ)) = 2 by ring, smul_smul]
      have hscalar : (-1 : ℂ) ^ (-(m : ℤ)) * (Complex.I * 2) ^ (2 * m) = ((4 ^ m : ℝ) : ℂ) := by
        have hI2m : (Complex.I * 2) ^ (2 * m) = (-1 : ℂ) ^ m * ((4 ^ m : ℝ) : ℂ) := by
          rw [mul_pow, pow_mul, Complex.I_sq, pow_mul,
            show (2 : ℂ) ^ 2 = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow]
        have hm_inv : (-1 : ℂ) ^ (-(m : ℤ)) * (-1 : ℂ) ^ m = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m (by norm_num))]
        calc (-1 : ℂ) ^ (-(m : ℤ)) * (Complex.I * 2) ^ (2 * m)
            = ((-1 : ℂ) ^ (-(m : ℤ)) * (-1 : ℂ) ^ m) * ((4 ^ m : ℝ) : ℂ) := by
              rw [hI2m]; ring
          _ = ((4 ^ m : ℝ) : ℂ) := by rw [hm_inv, one_mul]
      rw [hscalar, ← hm]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hlead_nonneg).smul_of_nonneg
          (RCLike.ofReal_nonneg (K := ℂ).mpr (pow_nonneg (by norm_num) m)))
    · rw [hp_eval_ne hz hz1]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp
          (hG (Complex.I * (1 - z) / (1 + z)).re)).smul_of_nonneg
          (RCLike.ofReal_nonneg (K := ℂ).mpr (pow_nonneg (norm_nonneg _) (2 * m))))
  obtain ⟨q, _, hq_deg, _, hfac⟩ := exists_outer_operator_fejerRiesz m hsupp hpos
  let W : Polynomial (K →L[ℂ] K) :=
    Polynomial.C (algebraMap ℂ (K →L[ℂ] K) (2⁻¹ ^ m : ℂ)) * ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (q.coeff k) * (Polynomial.C Iop - Polynomial.X) ^ k *
        (Polynomial.C Iop + Polynomial.X) ^ (m - k)
  have hW_deg : W.natDegree ≤ m := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (Polynomial.C (q.coeff k) * (Polynomial.C Iop - Polynomial.X) ^ k).natDegree ≤ k := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hsub : (Polynomial.C Iop - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using Nat.mul_le_mul_left k hsub
    have h2 : ((Polynomial.C Iop + Polynomial.X) ^ (m - k)).natDegree ≤ m - k := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hadd : (Polynomial.C Iop + Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using Nat.mul_le_mul_left (m - k) hadd
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  refine ⟨W, ?_, by omega⟩
  symm
  refine eq_of_eval_algebraMap_complex_ofReal_eq_on_infinite Set.infinite_univ fun s _ ↦ ?_
  rw [eval_mul_algebraMap, eval_star_algebraMap_complex_ofReal, ContinuousLinearMap.mul_def]
  let z : ℂ := (Complex.I - (s : ℂ)) / (Complex.I + (s : ℂ))
  have hIs_ne : Complex.I + (s : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖Complex.I - (s : ℂ)‖ = ‖Complex.I + (s : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [sub_eq_add_neg]
    rw [norm_div, hsq, div_self (norm_ne_zero_iff.mpr hIs_ne)]
  have hz_add : 1 + z = (2 * Complex.I) / (Complex.I + (s : ℂ)) := by
    dsimp [z]
    field_simp
    ring
  have hz1 : z ≠ -1 := by
    intro h
    have h0 : 1 + z = 0 := by rw [h]; ring
    rw [hz_add, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · norm_num [Complex.ext_iff] at h0
    · exact hIs_ne h0
  have hz_cayley : Complex.I * (1 - z) / (1 + z) = (s : ℂ) := by
    dsimp [z]
    field_simp
    ring
  have hz_cayley_re : (Complex.I * (1 - z) / (1 + z)).re = s := by
    rw [hz_cayley, Complex.ofReal_re]
  have hW_eval : W.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) =
      ((2⁻¹ * (Complex.I + (s : ℂ))) ^ m) • unitCircleEval q.toLaurent z := by
    rw [eval_mul_algebraMap, Polynomial.eval_C, eval_finset_sum]
    have hsum : (∑ k ∈ Finset.range (m + 1),
        (Polynomial.C (q.coeff k) * (Polynomial.C Iop - Polynomial.X) ^ k *
          (Polynomial.C Iop + Polynomial.X) ^ (m - k)).eval
          (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) =
        ((Complex.I + (s : ℂ)) ^ m) • unitCircleEval q.toLaurent z := by
      rw [unitCircleEval_toLaurent_algebraMap,
        eval_algebraMap_eq_sum_range q (m + 1) (Nat.lt_succ_of_le hq_deg), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [eval_mul_algebraMap, eval_mul_algebraMap, Polynomial.eval_C, eval_pow_algebraMap,
        eval_pow_algebraMap, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, show Iop = algebraMap ℂ (K →L[ℂ] K) Complex.I from rfl,
        ← map_sub, ← map_add, ← map_pow, ← map_pow, mul_assoc, ← map_mul,
        ← Algebra.commutes _ (q.coeff k), ← Algebra.smul_def, smul_smul]
      congr 1
      calc (Complex.I - (s : ℂ)) ^ k * (Complex.I + (s : ℂ)) ^ (m - k)
          = ((Complex.I - (s : ℂ)) / (Complex.I + (s : ℂ))) ^ k * (Complex.I + (s : ℂ)) ^ m := by
            rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k hIs_ne)]
            calc (Complex.I - (s : ℂ)) ^ k * (Complex.I + (s : ℂ)) ^ (m - k) *
                  (Complex.I + (s : ℂ)) ^ k
                = (Complex.I - (s : ℂ)) ^ k *
                    ((Complex.I + (s : ℂ)) ^ (m - k) * (Complex.I + (s : ℂ)) ^ k) := by ring
              _ = (Complex.I - (s : ℂ)) ^ k * (Complex.I + (s : ℂ)) ^ ((m - k) + k) := by
                  rw [← pow_add]
              _ = (Complex.I - (s : ℂ)) ^ k * (Complex.I + (s : ℂ)) ^ m := by
                  rw [Nat.sub_add_cancel hk_le]
        _ = (Complex.I + (s : ℂ)) ^ m * z ^ k := by dsimp [z]; ring
    rw [hsum, ← Algebra.smul_def, smul_smul, ← mul_pow]
  let c : ℂ := (2⁻¹ * (Complex.I + (s : ℂ))) ^ m
  have hnorm_c : ‖c‖ * ‖1 + z‖ ^ m = 1 := by
    rw [norm_pow, norm_mul, hz_add, norm_div, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num, ← mul_pow]
    have hinner : 2⁻¹ * ‖Complex.I + (s : ℂ)‖ * (2 / ‖Complex.I + (s : ℂ)‖) = 1 := by
      have hpos_norm : ‖Complex.I + (s : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hIs_ne
      field_simp
    rw [hinner, one_pow]
  have hscalar_prod : (star c * c) * ((‖1 + z‖ ^ (2 * m) : ℝ) : ℂ) = 1 := by
    have hconj : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hconj, ← Complex.ofReal_mul, show ‖c‖ ^ 2 * ‖1 + z‖ ^ (2 * m) =
        (‖c‖ * ‖1 + z‖ ^ m) ^ 2 by ring, hnorm_c, one_pow, Complex.ofReal_one]
  rw [hW_eval]
  change (c • unitCircleEval q.toLaurent z)† ∘L (c • unitCircleEval q.toLaurent z) =
    G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    smul_comp, comp_smul, smul_smul,
    adjoint_unitCircleEval_comp_self_of_star_mul_eq hfac hz_norm,
    hp_eval_ne hz_norm hz1, hz_cayley_re, smul_smul, hscalar_prod, one_smul]

end ComplexRealLine

/-! ### 3. Complex Half-Line `[0, ∞)` Riesz Representation -/

section ComplexHalfLine

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), f n = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private def evenPart {A : Type*} [Semiring A] (W : Polynomial A) : Polynomial A :=
  ∑ k ∈ Finset.range (W.natDegree / 2 + 1), Polynomial.monomial k (W.coeff (2 * k))

private def oddPart {A : Type*} [Semiring A] (W : Polynomial A) : Polynomial A :=
  ∑ k ∈ Finset.range (W.natDegree / 2 + 1), Polynomial.monomial k (W.coeff (2 * k + 1))

private lemma evenPart_coeff {A : Type*} [Semiring A] (W : Polynomial A) (k : ℕ) :
    (evenPart W).coeff k = if k < W.natDegree / 2 + 1 then W.coeff (2 * k) else 0 := by
  rw [evenPart, finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range (W.natDegree / 2 + 1)) k (fun i ↦ W.coeff (2 * i))]
  simp [Finset.mem_range]

private lemma oddPart_coeff {A : Type*} [Semiring A] (W : Polynomial A) (k : ℕ) :
    (oddPart W).coeff k = if k < W.natDegree / 2 + 1 then W.coeff (2 * k + 1) else 0 := by
  rw [oddPart, finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range (W.natDegree / 2 + 1)) k (fun i ↦ W.coeff (2 * i + 1))]
  simp [Finset.mem_range]

private lemma evenPart_natDegree_mul_two_le {A : Type*} [Semiring A] (W : Polynomial A) :
    2 * (evenPart W).natDegree ≤ W.natDegree := by
  by_cases hA0 : evenPart W = 0
  · simp [hA0]
  · have hlead : (evenPart W).coeff (evenPart W).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hA0
    rw [evenPart_coeff] at hlead
    have hk_lt : (evenPart W).natDegree < W.natDegree / 2 + 1 := by
      by_contra hnot
      exact hlead (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk_lt hnot] at hlead
    have hle := Polynomial.le_natDegree_of_ne_zero hlead
    omega

private lemma oddPart_eq_zero_or_two_mul_natDegree_add_one_le {A : Type*} [Semiring A]
    (W : Polynomial A) :
    oddPart W = 0 ∨ 2 * (oddPart W).natDegree + 1 ≤ W.natDegree := by
  by_cases hB0 : oddPart W = 0
  · exact Or.inl hB0
  · right
    have hlead : (oddPart W).coeff (oddPart W).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hB0
    rw [oddPart_coeff] at hlead
    have hk_lt : (oddPart W).natDegree < W.natDegree / 2 + 1 := by
      by_contra hnot
      exact hlead (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk_lt hnot] at hlead
    exact Polynomial.le_natDegree_of_ne_zero hlead

private lemma eval_algebraMap_evenPart_oddPart {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A]
    [Algebra 𝕜 A] (W : Polynomial A) (s : 𝕜) :
    W.eval (algebraMap 𝕜 A s) =
      (evenPart W).eval (algebraMap 𝕜 A (s ^ 2)) +
        s • (oddPart W).eval (algebraMap 𝕜 A (s ^ 2)) := by
  let N : ℕ := W.natDegree / 2 + 1
  have hW_lt : W.natDegree < 2 * N := by omega
  have hA_lt : (evenPart W).natDegree < N := by
    by_cases hA0 : evenPart W = 0
    · simp [hA0, N]
    · have hlead : (evenPart W).coeff (evenPart W).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hA0
      rw [evenPart_coeff] at hlead
      by_contra hnot
      exact hlead (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  have hB_lt : (oddPart W).natDegree < N := by
    by_cases hB0 : oddPart W = 0
    · simp [hB0, N]
    · have hlead : (oddPart W).coeff (oddPart W).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hB0
      rw [oddPart_coeff] at hlead
      by_contra hnot
      exact hlead (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  rw [eval_algebraMap_eq_sum_range W (2 * N) hW_lt, sum_range_two_mul, Finset.sum_add_distrib,
    eval_algebraMap_eq_sum_range (evenPart W) N hA_lt,
    eval_algebraMap_eq_sum_range (oddPart W) N hB_lt, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [evenPart_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h, pow_mul, pow_two]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [oddPart_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h, smul_smul, pow_succ',
      pow_mul, pow_two]

private lemma adjoint_add_smul_comp_add_sub {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (A B : E →L[𝕜] E) {c : 𝕜} (hc : star c = c) :
    (A + c • B)† ∘L (A + c • B) + (A - c • B)† ∘L (A - c • B) =
      (2 : 𝕜) • (A† ∘L A + (c * c) • (B† ∘L B)) := by
  have hadj : (c • B)† = c • (B†) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, hc]
  rw [map_add, map_sub, hadj]
  simp only [add_comp, sub_comp, comp_add, comp_sub, smul_comp, comp_smul, smul_add, smul_sub,
    smul_smul]
  rw [two_smul 𝕜, two_mul, add_smul]
  abel

/-- **Complex half-line `[0, ∞)` operator Riesz representation
.**
Every operator polynomial `F: Polynomial (K →L[ℂ] K)` on a complete complex Hilbert space `K`
satisfying `0 ≤ F.eval (algebraMap ℂ (K →L[ℂ] K) (t: ℂ))` for all `t ≥ 0` decomposes as
`F = star A * A + Polynomial.X * (star B * B)` with `2 * A.natDegree ≤ F.natDegree` and either
`B = 0` or `2 * B.natDegree + 1 ≤ F.natDegree`. -/
theorem exists_star_mul_self_add_X_mul_of_nonneg {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (F : Polynomial (K →L[ℂ] K))
    (hF : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ))) :
    ∃ A B : Polynomial (K →L[ℂ] K),
      F = star A * A + Polynomial.X * (star B * B) ∧
      2 * A.natDegree ≤ F.natDegree ∧
      (B = 0 ∨ 2 * B.natDegree + 1 ≤ F.natDegree) := by
  let G : Polynomial (K →L[ℂ] K) := F.comp (Polynomial.X ^ 2)
  have hG_pos : ∀ s : ℝ, 0 ≤ G.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) := fun s ↦ by
    dsimp [G]
    rw [eval_comp_X_sq_algebraMap, ← Complex.ofReal_pow]
    exact hF (s ^ 2) (sq_nonneg s)
  obtain ⟨W, hW_eq, hW_deg⟩ := exists_star_mul_self_of_nonneg_real G hG_pos
  have hG_deg : G.natDegree ≤ 2 * F.natDegree := by
    have h1 : G.natDegree ≤ F.natDegree * (Polynomial.X ^ 2 : Polynomial (K →L[ℂ] K)).natDegree :=
      Polynomial.natDegree_comp_le
    have h2 : (Polynomial.X ^ 2 : Polynomial (K →L[ℂ] K)).natDegree ≤ 2 :=
      Polynomial.natDegree_X_pow_le 2
    nlinarith
  have hWF_deg : W.natDegree ≤ F.natDegree := by omega
  let A : Polynomial (K →L[ℂ] K) := evenPart W
  let B : Polynomial (K →L[ℂ] K) := oddPart W
  refine ⟨A, B, ?_, (evenPart_natDegree_mul_two_le W).trans hWF_deg, ?_⟩
  · refine eq_of_eval_algebraMap_complex_ofReal_eq_on_infinite (Set.Ici_infinite (0 : ℝ))
      fun t ht ↦ ?_
    rw [Set.mem_Ici] at ht
    let s : ℝ := Real.sqrt t
    have hs2 : s ^ 2 = t := Real.sq_sqrt ht
    let As := A.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ))
    let Bs := B.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ))
    have hplus : (W.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)))† ∘L
        W.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) = F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) := by
      have h1 := congrArg (fun p : Polynomial (K →L[ℂ] K) ↦
        p.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ))) hW_eq
      dsimp [G] at h1
      rw [eval_comp_X_sq_algebraMap, ← Complex.ofReal_pow, hs2, eval_mul_algebraMap,
        eval_star_algebraMap_complex_ofReal, ContinuousLinearMap.mul_def] at h1
      exact h1.symm
    have hminus : (W.eval (algebraMap ℂ (K →L[ℂ] K) ((-s : ℝ) : ℂ)))† ∘L
        W.eval (algebraMap ℂ (K →L[ℂ] K) ((-s : ℝ) : ℂ)) =
        F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) := by
      have h1 := congrArg (fun p : Polynomial (K →L[ℂ] K) ↦
        p.eval (algebraMap ℂ (K →L[ℂ] K) ((-s : ℝ) : ℂ))) hW_eq
      dsimp [G] at h1
      rw [eval_comp_X_sq_algebraMap, ← Complex.ofReal_pow, neg_sq, hs2, eval_mul_algebraMap,
        eval_star_algebraMap_complex_ofReal, ContinuousLinearMap.mul_def] at h1
      exact h1.symm
    have hWp : W.eval (algebraMap ℂ (K →L[ℂ] K) (s : ℂ)) = As + (s : ℂ) • Bs := by
      have h := eval_algebraMap_evenPart_oddPart W (s : ℂ)
      rw [← Complex.ofReal_pow, hs2] at h
      exact h
    have hWm : W.eval (algebraMap ℂ (K →L[ℂ] K) ((-s : ℝ) : ℂ)) = As - (s : ℂ) • Bs := by
      have h := eval_algebraMap_evenPart_oddPart W ((-s : ℝ) : ℂ)
      rw [← Complex.ofReal_pow, neg_sq, hs2] at h
      calc W.eval (algebraMap ℂ (K →L[ℂ] K) ((-s : ℝ) : ℂ))
          = As + ((-s : ℝ) : ℂ) • Bs := h
        _ = As - (s : ℂ) • Bs := by rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    have hstar_s : star (s : ℂ) = (s : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
    have hss : (s : ℂ) * (s : ℂ) = (t : ℂ) := by rw [← Complex.ofReal_mul, ← sq, hs2]
    have havg : (2 : ℂ) • F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) =
        (2 : ℂ) • (As† ∘L As + (t : ℂ) • (Bs† ∘L Bs)) := by
      calc (2 : ℂ) • F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ))
          = F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) +
              F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) := two_smul ℂ _
        _ = (As + (s : ℂ) • Bs)† ∘L (As + (s : ℂ) • Bs) +
              (As - (s : ℂ) • Bs)† ∘L (As - (s : ℂ) • Bs) := by
            conv_lhs => arg 1; rw [← hplus]
            conv_lhs => arg 2; rw [← hminus]
            rw [hWp, hWm]
        _ = (2 : ℂ) • (As† ∘L As + (t : ℂ) • (Bs† ∘L Bs)) := by
            rw [adjoint_add_smul_comp_add_sub As Bs hstar_s, hss]
    have hFt : F.eval (algebraMap ℂ (K →L[ℂ] K) (t : ℂ)) =
        As† ∘L As + (t : ℂ) • (Bs† ∘L Bs) := by
      have hscaled := congrArg ((2⁻¹ : ℂ) • ·) havg
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, one_smul] at hscaled
    rw [Polynomial.eval_add, eval_mul_algebraMap, eval_X_mul_algebraMap, eval_mul_algebraMap,
      eval_star_algebraMap_complex_ofReal, eval_star_algebraMap_complex_ofReal,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact hFt
  · rcases oddPart_eq_zero_or_two_mul_natDegree_add_one_le W with hB0 | hle
    · exact Or.inl hB0
    · exact Or.inr (hle.trans hWF_deg)

end ComplexHalfLine

/-! ### 4. Real-Line and Half-Line `[0, ∞)` Riesz Representation on Real Hilbert Spaces -/

section RealHilbert

private lemma nonneg_complexifyL2_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) :
    0 ≤ T.complexifyL2 ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hz : 0 ≤ (⟪T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)),
        WithLp.toLp 2 (TauCeti.Complexification.ofReal x)⟫_ℂ).re :=
      h (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
    rw [ContinuousLinearMap.complexifyL2_toLp_ofReal, WithLp.complexification_re_inner] at hz
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    simpa using hz
  · change 0 ≤ (⟪T.complexifyL2 z, z⟫_ℂ).re
    rw [WithLp.complexification_re_inner, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    exact add_nonneg (h z.ofLp.re) (h z.ofLp.im)

private lemma complexifyL2_algebraMap_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) :
    (algebraMap ℝ (H →L[ℝ] H) s).complexifyL2 =
      algebraMap ℂ (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
        WithLp 2 (TauCeti.Complexification H)) (s : ℂ) := by
  ext1 z; apply WithLp.ofLp_injective 2; ext <;> simp [Algebra.algebraMap_eq_smul_one]

private def complexifyPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : Polynomial (H →L[ℝ] H)) :
    Polynomial (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H)) :=
  P.map (ContinuousLinearMap.complexifyL2StarAlgHom H).toRingHom

private lemma eval_complexifyPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : Polynomial (H →L[ℝ] H)) (s : ℝ) :
    (complexifyPoly P).eval (algebraMap ℂ (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
        WithLp 2 (TauCeti.Complexification H)) (s : ℂ)) =
      (P.eval (algebraMap ℝ (H →L[ℝ] H) s)).complexifyL2 := by
  let φ := (ContinuousLinearMap.complexifyL2StarAlgHom H).toRingHom
  have hφ (T : H →L[ℝ] H) : φ T = T.complexifyL2 :=
    ContinuousLinearMap.complexifyL2StarAlgHom_apply T
  change (P.map φ).eval _ = _
  rw [Polynomial.eval_map, ← complexifyL2_algebraMap_real s]
  have hhom := (Polynomial.hom_eval₂ P (RingHom.id (H →L[ℝ] H)) φ
    (algebraMap ℝ (H →L[ℝ] H) s)).symm
  rwa [RingHom.comp_id, Polynomial.eval₂_id, hφ, hφ] at hhom

private lemma inner_eq_complexifyL2_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (y x : H) :
    ⟪y, T x⟫_ℝ = (⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal y),
      T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))⟫_ℂ).re := by
  rw [ContinuousLinearMap.complexifyL2_toLp_ofReal, WithLp.complexification_re_inner]; simp

private def imL2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    WithLp 2 (TauCeti.Complexification H) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.ofLp.im
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ by
        change (r • z).ofLp.im = r • z.ofLp.im
        rw [WithLp.ofLp_smul, TauCeti.Complexification.real_smul_im] } 1 fun z ↦ by
    change ‖z.ofLp.im‖ ≤ 1 * ‖z‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq]
    linarith [sq_nonneg ‖z.ofLp.re‖]

private def projOpHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : WithLp 2 (TauCeti.Complexification H) →L[ℝ] H) :
    (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H)) →+ (H →L[ℝ] H) where
  toFun B :=
    p.comp ((B.restrictScalars ℝ).comp (WithLp.complexificationOfRealₗᵢ H).toContinuousLinearMap)
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp

private lemma projOpHom_smul_ofReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : WithLp 2 (TauCeti.Complexification H) →L[ℝ] H) (c : ℝ)
    (B : WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H)) :
    projOpHom p ((c : ℂ) • B) = c • projOpHom p B := by
  ext x
  change p (((c : ℂ) • B) (WithLp.complexificationOfRealₗᵢ H x)) =
    c • p (B (WithLp.complexificationOfRealₗᵢ H x))
  rw [smul_apply, Complex.coe_smul, map_smul]

private def mapAddPoly {A B : Type*} [Semiring A] [Semiring B] (φ : A →+ B)
    (W : Polynomial A) : Polynomial B :=
  ∑ k ∈ W.support, Polynomial.monomial k (φ (W.coeff k))

private lemma mapAddPoly_coeff {A B : Type*} [Semiring A] [Semiring B] (φ : A →+ B)
    (W : Polynomial A) (k : ℕ) : (mapAddPoly φ W).coeff k = φ (W.coeff k) := by
  rw [mapAddPoly, finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq W.support k (fun i ↦ φ (W.coeff i))]
  by_cases hk : k ∈ W.support
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Polynomial.notMem_support_iff.mp hk, map_zero]

private lemma mapAddPoly_natDegree_le {A B : Type*} [Semiring A] [Semiring B] (φ : A →+ B)
    (W : Polynomial A) : (mapAddPoly φ W).natDegree ≤ W.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [mapAddPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

private lemma eval_mapAddPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : WithLp 2 (TauCeti.Complexification H) →L[ℝ] H)
    (W : Polynomial (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H))) (s : ℝ) :
    (mapAddPoly (projOpHom p) W).eval (algebraMap ℝ (H →L[ℝ] H) s) =
      projOpHom p (W.eval (algebraMap ℂ (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
        WithLp 2 (TauCeti.Complexification H)) (s : ℂ))) := by
  let N := W.natDegree + 1
  have hlt : (mapAddPoly (projOpHom p) W).natDegree < N :=
    Nat.lt_succ_of_le (mapAddPoly_natDegree_le _ W)
  rw [eval_algebraMap_eq_sum_range _ N hlt,
    eval_algebraMap_eq_sum_range W N (Nat.lt_succ_self _), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mapAddPoly_coeff, ← Complex.ofReal_pow, projOpHom_smul_ofReal]

private lemma re_inner_adjoint_comp_self_ofReal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H)) (y x : H) :
    (⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal y),
        (T† ∘L T) (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))⟫_ℂ).re =
      ⟪y, ((projOpHom (WithLp.complexificationReCLM H) T)† ∘L
          projOpHom (WithLp.complexificationReCLM H) T +
        (projOpHom (imL2 H) T)† ∘L projOpHom (imL2 H) T) x⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    WithLp.complexification_re_inner, add_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hre (v : H) : projOpHom (WithLp.complexificationReCLM H) T v =
      (T (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))).ofLp.re := by
    change WithLp.complexificationReCLM H (T (WithLp.complexificationOfRealₗᵢ H v)) = _
    rw [WithLp.complexificationReCLM_apply, WithLp.complexificationOfRealₗᵢ_apply]
  have him (v : H) : projOpHom (imL2 H) T v =
      (T (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))).ofLp.im := by
    change (T (WithLp.complexificationOfRealₗᵢ H v)).ofLp.im = _
    rw [WithLp.complexificationOfRealₗᵢ_apply]
  rw [hre, hre, him, him]

/-- **Real real-line operator Fejér–Riesz sum-of-two-squares representation
.** -/
theorem exists_two_star_mul_self_of_nonneg_real {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : Polynomial (H →L[ℝ] H))
    (hG : ∀ s : ℝ, 0 ≤ G.eval (algebraMap ℝ (H →L[ℝ] H) s)) :
    ∃ U₀ U₁ : Polynomial (H →L[ℝ] H),
      G = star U₀ * U₀ + star U₁ * U₁ ∧
      2 * U₀.natDegree ≤ G.natDegree ∧
      2 * U₁.natDegree ≤ G.natDegree := by
  have hGℂ_pos : ∀ s : ℝ, 0 ≤ (complexifyPoly G).eval (algebraMap ℂ
      (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
        WithLp 2 (TauCeti.Complexification H)) (s : ℂ)) := fun s ↦ by
    rw [eval_complexifyPoly, nonneg_complexifyL2_iff]; exact hG s
  obtain ⟨W, hW_eq, hW_deg⟩ := exists_star_mul_self_of_nonneg_real (complexifyPoly G) hGℂ_pos
  have hGℂ_deg : (complexifyPoly G).natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  refine ⟨mapAddPoly (projOpHom (WithLp.complexificationReCLM H)) W,
    mapAddPoly (projOpHom (imL2 H)) W, ?_,
    (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ W)).trans (hW_deg.trans hGℂ_deg),
    (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ W)).trans (hW_deg.trans hGℂ_deg)⟩
  refine eq_of_eval_algebraMap_real_eq_on_infinite Set.infinite_univ fun s _ ↦ ?_
  rw [Polynomial.eval_add, eval_mul_algebraMap, eval_mul_algebraMap, eval_star_algebraMap_real,
    eval_star_algebraMap_real, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    eval_mapAddPoly, eval_mapAddPoly]
  ext x
  refine ext_inner_left ℝ fun y ↦ ?_
  have h1 := congrArg (fun p ↦ p.eval (algebraMap ℂ (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
    WithLp 2 (TauCeti.Complexification H)) (s : ℂ))) hW_eq
  rw [eval_complexifyPoly, eval_mul_algebraMap, eval_star_algebraMap_complex_ofReal,
    ContinuousLinearMap.mul_def] at h1
  rw [inner_eq_complexifyL2_re_inner, h1, re_inner_adjoint_comp_self_ofReal]

/-- Positivity of `F.eval (algebraMap ℝ (H →L[ℝ] H) t)` for all `t ≥ 0` forces every
coefficient `F.coeff k` to be self-adjoint. -/
theorem isSelfAdjoint_coeff_of_forall_eval_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : Polynomial (H →L[ℝ] H))
    (hF : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)) (k : ℕ) :
    IsSelfAdjoint (F.coeff k) := by
  have hstar_eq : star F = F := by
    refine eq_of_eval_algebraMap_real_eq_on_infinite (Set.Ici_infinite (0 : ℝ)) fun t ht ↦ ?_
    rw [eval_star_algebraMap_real]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp (hF t ht)).isSelfAdjoint).adjoint_eq
  rw [IsSelfAdjoint, ← Polynomial.coeff_star, hstar_eq]

/-- **Real half-line `[0, ∞)` operator Riesz representation with four polynomials
.** -/
theorem exists_four_star_mul_self_add_X_mul_of_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : Polynomial (H →L[ℝ] H))
    (hF : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)) :
    ∃ A₀ A₁ B₀ B₁ : Polynomial (H →L[ℝ] H),
      F = (star A₀ * A₀ + star A₁ * A₁) + Polynomial.X * (star B₀ * B₀ + star B₁ * B₁) ∧
      2 * A₀.natDegree ≤ F.natDegree ∧
      2 * A₁.natDegree ≤ F.natDegree ∧
      (B₀ = 0 ∨ 2 * B₀.natDegree + 1 ≤ F.natDegree) ∧
      (B₁ = 0 ∨ 2 * B₁.natDegree + 1 ≤ F.natDegree) := by
  have hFℂ_pos : ∀ t : ℝ, 0 ≤ t → 0 ≤ (complexifyPoly F).eval (algebraMap ℂ
      (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
        WithLp 2 (TauCeti.Complexification H)) (t : ℂ)) := fun t ht ↦ by
    rw [eval_complexifyPoly, nonneg_complexifyL2_iff]; exact hF t ht
  obtain ⟨Aℂ, Bℂ, hFℂ_eq, hAℂ_deg, hBℂ_deg⟩ :=
    exists_star_mul_self_add_X_mul_of_nonneg (complexifyPoly F) hFℂ_pos
  have hFℂ_deg : (complexifyPoly F).natDegree ≤ F.natDegree := Polynomial.natDegree_map_le
  refine ⟨mapAddPoly (projOpHom (WithLp.complexificationReCLM H)) Aℂ,
      mapAddPoly (projOpHom (imL2 H)) Aℂ,
      mapAddPoly (projOpHom (WithLp.complexificationReCLM H)) Bℂ,
      mapAddPoly (projOpHom (imL2 H)) Bℂ,
      ?_, (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ Aℂ)).trans (hAℂ_deg.trans hFℂ_deg),
      (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ Aℂ)).trans (hAℂ_deg.trans hFℂ_deg), ?_, ?_⟩
  · refine eq_of_eval_algebraMap_real_eq_on_infinite (Set.Ici_infinite (0 : ℝ)) fun t ht ↦ ?_
    rw [Polynomial.eval_add, Polynomial.eval_add, eval_X_mul_algebraMap, Polynomial.eval_add,
      eval_mul_algebraMap, eval_mul_algebraMap, eval_mul_algebraMap, eval_mul_algebraMap,
      eval_star_algebraMap_real, eval_star_algebraMap_real,
      eval_star_algebraMap_real, eval_star_algebraMap_real,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      eval_mapAddPoly, eval_mapAddPoly, eval_mapAddPoly, eval_mapAddPoly]
    ext x
    refine ext_inner_left ℝ fun y ↦ ?_
    have h1 := congrArg (fun p ↦ p.eval (algebraMap ℂ (WithLp 2 (TauCeti.Complexification H) →L[ℂ]
      WithLp 2 (TauCeti.Complexification H)) (t : ℂ))) hFℂ_eq
    rw [eval_complexifyPoly, Polynomial.eval_add, eval_mul_algebraMap, eval_X_mul_algebraMap,
      eval_mul_algebraMap, eval_star_algebraMap_complex_ofReal,
      eval_star_algebraMap_complex_ofReal, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def] at h1
    rw [inner_eq_complexifyL2_re_inner, h1]
    simp only [add_apply, smul_apply, Complex.add_re, inner_add_right, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_adjoint_comp_self_ofReal]
  · rcases hBℂ_deg with rfl | hle
    · exact Or.inl (by simp [mapAddPoly])
    · exact Or.inr ((Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ Bℂ)) 1).trans (hle.trans hFℂ_deg))
  · rcases hBℂ_deg with rfl | hle
    · exact Or.inl (by simp [mapAddPoly])
    · exact Or.inr ((Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (mapAddPoly_natDegree_le _ Bℂ)) 1).trans (hle.trans hFℂ_deg))

/-- **Indexed real half-line `[0, ∞)` operator Riesz representation
.** -/
theorem exists_sum_star_mul_self_add_X_mul_of_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : Polynomial (H →L[ℝ] H))
    (hF : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)) :
    ∃ (n m : ℕ) (U : Fin n → Polynomial (H →L[ℝ] H))
        (V : Fin m → Polynomial (H →L[ℝ] H)),
      F = (∑ i : Fin n, star (U i) * U i) +
          Polynomial.X * (∑ j : Fin m, star (V j) * V j) ∧
      (∀ i : Fin n, 2 * (U i).natDegree ≤ F.natDegree) ∧
      (∀ j : Fin m, V j = 0 ∨ 2 * (V j).natDegree + 1 ≤ F.natDegree) := by
  obtain ⟨A₀, A₁, B₀, B₁, hF_eq, hA₀, hA₁, hB₀, hB₁⟩ :=
    exists_four_star_mul_self_add_X_mul_of_nonneg F hF
  exact ⟨2, 2, ![A₀, A₁], ![B₀, B₁], by simpa [Fin.sum_univ_two] using hF_eq,
    Fin.forall_fin_two.mpr ⟨hA₀, hA₁⟩, Fin.forall_fin_two.mpr ⟨hB₀, hB₁⟩⟩

/-- **Operator-valued half-line `[0, ∞)` Riesz characterization
.** -/
theorem nonneg_eval_of_nonneg_iff_exists_sum_star_mul_self_add_X_mul {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Polynomial (H →L[ℝ] H)) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)) ↔
      ∃ (n m : ℕ) (U : Fin n → Polynomial (H →L[ℝ] H))
          (V : Fin m → Polynomial (H →L[ℝ] H)),
        F = (∑ i : Fin n, star (U i) * U i) +
            Polynomial.X * (∑ j : Fin m, star (V j) * V j) ∧
        (∀ i : Fin n, 2 * (U i).natDegree ≤ F.natDegree) ∧
        (∀ j : Fin m, V j = 0 ∨ 2 * (V j).natDegree + 1 ≤ F.natDegree) := by
  refine ⟨exists_sum_star_mul_self_add_X_mul_of_nonneg F, ?_⟩
  rintro ⟨n, m, U, V, rfl, -, -⟩ t ht
  rw [eval_sum_star_mul_self_add_X_mul, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦
    ContinuousLinearMap.isPositive_adjoint_comp_self _).add
    ((ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
      ContinuousLinearMap.isPositive_adjoint_comp_self _).smul_of_nonneg ht)

end RealHilbert

/-! ### 5. Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section RealWitnesses

/-- **Positive half-line witness on `EuclideanSpace ℝ (Fin 2)`
.**
A degree-`1` operator polynomial with non-commuting coefficients that is positive on `[0, ∞)`,
fails positivity on `ℝ`, and admits the degree-bounded Riesz decomposition. -/
theorem exists_nonneg_halfLine_riesz_witness_fin_two :
    ∃ F : Polynomial (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      F.natDegree = 1 ∧
      F.coeff 0 ∘L F.coeff 1 ≠ F.coeff 1 ∘L F.coeff 0 ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) t)) ∧
      ¬ (∀ t : ℝ, 0 ≤ F.eval (algebraMap ℝ
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) t)) ∧
      ∃ (n m : ℕ) (U : Fin n → Polynomial
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
          (V : Fin m → Polynomial
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
        F = (∑ i : Fin n, star (U i) * U i) +
            Polynomial.X * (∑ j : Fin m, star (V j) * V j) ∧
        (∀ i : Fin n, 2 * (U i).natDegree ≤ F.natDegree) ∧
        (∀ j : Fin m, V j = 0 ∨ 2 * (V j).natDegree + 1 ≤ F.natDegree) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let u : E2 := e₀ + e₁
  let P₀ : E2 →L[ℝ] E2 := InnerProductSpace.rankOne ℝ e₀ e₀
  let Pu : E2 →L[ℝ] E2 := InnerProductSpace.rankOne ℝ u u
  let F : Polynomial (E2 →L[ℝ] E2) := Polynomial.C P₀ + Polynomial.X * Polynomial.C Pu
  have he₀_norm : ⟪e₀, e₀⟫_ℝ = 1 := by
    change ⟪EuclideanSpace.single 0 (1 : ℝ), e₀⟫_ℝ = 1
    rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he₀e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    change ⟪EuclideanSpace.single 0 (1 : ℝ), e₁⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₁e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀e₁]
  have he₁_norm : ⟪e₁, e₁⟫_ℝ = 1 := by
    change ⟪EuclideanSpace.single 1 (1 : ℝ), e₁⟫_ℝ = 1
    rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₀u : ⟪e₀, u⟫_ℝ = 1 := by
    dsimp [u]; rw [inner_add_right, he₀_norm, he₀e₁, add_zero]
  have hue₀ : ⟪u, e₀⟫_ℝ = 1 := by rw [real_inner_comm, he₀u]
  have hue₁ : ⟪u, e₁⟫_ℝ = 1 := by
    dsimp [u]; rw [inner_add_left, he₀e₁, he₁_norm, zero_add]
  have he₁u : ⟪e₁, u⟫_ℝ = 1 := by rw [real_inner_comm, hue₁]
  have hP₀_e₀ : P₀ e₀ = e₀ := by
    change (InnerProductSpace.rankOne ℝ e₀ e₀) e₀ = e₀
    rw [InnerProductSpace.rankOne_apply, he₀_norm, one_smul]
  have hP₀_e₁ : P₀ e₁ = 0 := by
    change (InnerProductSpace.rankOne ℝ e₀ e₀) e₁ = 0
    rw [InnerProductSpace.rankOne_apply, he₀e₁, zero_smul]
  have hP₀_u : P₀ u = e₀ := by
    change (InnerProductSpace.rankOne ℝ e₀ e₀) u = e₀
    rw [InnerProductSpace.rankOne_apply, he₀u, one_smul]
  have hPu_e₀ : Pu e₀ = u := by
    change (InnerProductSpace.rankOne ℝ u u) e₀ = u
    rw [InnerProductSpace.rankOne_apply, hue₀, one_smul]
  have hPu_e₁ : Pu e₁ = u := by
    change (InnerProductSpace.rankOne ℝ u u) e₁ = u
    rw [InnerProductSpace.rankOne_apply, hue₁, one_smul]
  have hF0 : F.coeff 0 = P₀ := by simp [F]
  have hF1 : F.coeff 1 = Pu := by simp [F]
  have hPu_ne : Pu ≠ 0 := by
    intro h
    have h1 := congrArg (fun T : E2 →L[ℝ] E2 ↦ ⟪e₁, T e₁⟫_ℝ) h
    have hval : ⟪e₁, Pu e₁⟫_ℝ = 1 := by rw [hPu_e₁, he₁u]
    simp [hval] at h1
  have hdeg : F.natDegree = 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (hF1 ▸ hPu_ne))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hnc : F.coeff 0 ∘L F.coeff 1 ≠ F.coeff 1 ∘L F.coeff 0 := by
    rw [hF0, hF1]; intro h
    have hcoord := congrArg (fun T : E2 →L[ℝ] E2 ↦ ⟪e₁, T e₀⟫_ℝ) h
    have hlhs : ⟪e₁, (P₀ ∘L Pu) e₀⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.comp_apply, hPu_e₀, hP₀_u, he₁e₀]
    have hrhs : ⟪e₁, (Pu ∘L P₀) e₀⟫_ℝ = 1 := by
      rw [ContinuousLinearMap.comp_apply, hP₀_e₀, hPu_e₀, he₁u]
    rw [hlhs, hrhs] at hcoord
    exact zero_ne_one hcoord
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (E2 →L[ℝ] E2) t) := fun t ht ↦ by
    dsimp [F]
    rw [Polynomial.eval_add, Polynomial.eval_C, eval_X_mul_algebraMap, Polynomial.eval_C,
      ContinuousLinearMap.nonneg_iff_isPositive]
    exact (InnerProductSpace.isPositive_rankOne_self e₀).add
      ((InnerProductSpace.isPositive_rankOne_self u).smul_of_nonneg ht)
  have hnot_all : ¬ (∀ t : ℝ, 0 ≤ F.eval (algebraMap ℝ (E2 →L[ℝ] E2) t)) := by
    intro hall
    have hneg := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hall (-1))).inner_nonneg_right e₁
    dsimp [F] at hneg
    rw [Polynomial.eval_add, Polynomial.eval_C, eval_X_mul_algebraMap, Polynomial.eval_C,
      add_apply, smul_apply, inner_add_right, inner_smul_right, hP₀_e₁, hPu_e₁,
      inner_zero_right, zero_add, he₁u] at hneg
    linarith
  exact ⟨F, hdeg, hnc, hpos, hnot_all, exists_sum_star_mul_self_add_X_mul_of_nonneg F hpos⟩

/-- **Negative half-line witness on `EuclideanSpace ℝ (Fin 2)`
.**
An operator polynomial with self-adjoint coefficients positive at `t = 0` that fails positivity
at `t = 2` and admits no Riesz sum-of-squares decomposition. -/
theorem exists_not_nonneg_halfLine_riesz_witness_fin_two :
    ∃ F : Polynomial (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ k : ℕ, IsSelfAdjoint (F.coeff k)) ∧
      0 ≤ F.eval (algebraMap ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0) ∧
      (∃ t : ℝ, 0 ≤ t ∧ ¬ (0 ≤ F.eval (algebraMap ℝ
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) t))) ∧
      ¬ ∃ (n m : ℕ) (U : Fin n → Polynomial
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
          (V : Fin m → Polynomial
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
        F = (∑ i : Fin n, star (U i) * U i) +
            Polynomial.X * (∑ j : Fin m, star (V j) * V j) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₁ : E2 := EuclideanSpace.single 1 1
  let P₁ : E2 →L[ℝ] E2 := InnerProductSpace.rankOne ℝ e₁ e₁
  let F : Polynomial (E2 →L[ℝ] E2) := Polynomial.C 1 - Polynomial.X * Polynomial.C P₁
  have he₁_norm : ⟪e₁, e₁⟫_ℝ = 1 := by
    change ⟪EuclideanSpace.single 1 (1 : ℝ), e₁⟫_ℝ = 1
    rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have hsa_P₁ : IsSelfAdjoint P₁ := (InnerProductSpace.isPositive_rankOne_self e₁).isSelfAdjoint
  have hsa : ∀ k : ℕ, IsSelfAdjoint (F.coeff k) := by
    intro k
    rcases k with _ | _ | k
    · have h0 : F.coeff 0 = 1 := by simp [F]
      rw [h0]; exact IsSelfAdjoint.one _
    · have h1 : F.coeff 1 = -P₁ := by simp [F, Polynomial.coeff_one]
      rw [h1]; exact hsa_P₁.neg
    · have hzero : F.coeff (k + 2) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hdeg : F.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
        omega
      rw [hzero]; exact IsSelfAdjoint.zero _
  have hF0 : 0 ≤ F.eval (algebraMap ℝ (E2 →L[ℝ] E2) 0) := by
    dsimp [F]
    rw [Polynomial.eval_sub, Polynomial.eval_C, eval_X_mul_algebraMap, zero_smul, sub_zero,
      ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_one
  have hnot_pos : ¬ (0 ≤ F.eval (algebraMap ℝ (E2 →L[ℝ] E2) 2)) := by
    intro h2
    have hinner := (ContinuousLinearMap.nonneg_iff_isPositive.mp h2).inner_nonneg_right e₁
    dsimp [F] at hinner
    rw [Polynomial.eval_sub, Polynomial.eval_C, eval_X_mul_algebraMap, Polynomial.eval_C,
      sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right,
      InnerProductSpace.rankOne_apply, he₁_norm, one_smul, he₁_norm] at hinner
    linarith
  have hno_sos : ¬ ∃ (n m : ℕ) (U : Fin n → Polynomial (E2 →L[ℝ] E2))
      (V : Fin m → Polynomial (E2 →L[ℝ] E2)),
      F = (∑ i : Fin n, star (U i) * U i) +
          Polynomial.X * (∑ j : Fin m, star (V j) * V j) := by
    rintro ⟨n, m, U, V, hUV⟩
    apply hnot_pos
    rw [hUV, eval_sum_star_mul_self_add_X_mul, ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦
      ContinuousLinearMap.isPositive_adjoint_comp_self _).add
      ((ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
        ContinuousLinearMap.isPositive_adjoint_comp_self _).smul_of_nonneg (by norm_num))
  exact ⟨F, hsa, hF0, ⟨2, by norm_num, hnot_pos⟩, hno_sos⟩

end RealWitnesses

end ContinuousLinearMap

end
