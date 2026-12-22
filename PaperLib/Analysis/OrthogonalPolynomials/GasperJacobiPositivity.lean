module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer

import PaperLib.Analysis.OrthogonalPolynomials.GasperEndpoint
import PaperLib.Analysis.OrthogonalPolynomials.GasperSquares
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Gasper's Positivity Theorem for Jacobi Cesàro Kernels

This module proves Gasper's sharp positivity theorem (1977) for the one-dimensional Jacobi
Cesàro $(C, \delta)$ summability kernel `Polynomial.jacobiCesaroKernel α β δ n s t` on
$[-1, 1] \times [-1, 1]$ in the parameter range $-1/2 \le \beta \le \alpha$ and
$\alpha + \beta + 2 \le \delta$, unconditionally under standard Lean axioms, together with its
standard specializations (reflection-symmetrized positivity for $\min(\alpha, \beta) \ge -1/2$,
endpoint kernels at $1$, ultraspherical Gegenbauer specialization, and positivity of weighted
Cesàro integral operators), reflection symmetry, weighted integrability, all-degree Chebyshev
$(C, 1)$ Fejér positivity at $\alpha = \beta = -1/2$, and symbolic sharpness of
$\alpha + \beta + 2 \le \delta$ across all $\alpha, \beta > -1$.

## Main declarations

* `Polynomial.normalizedJacobiNormSq_symm` and `Polynomial.jacobiCesaroKernel_neg_neg`:
  parameter-swap and simultaneous negation symmetry.
* `Polynomial.continuous_jacobiCesaroKernel`,
  `Polynomial.integrable_mul_jacobiCesaroKernel_jacobiMeasure`, and
  `Polynomial.intervalIntegrable_mul_jacobiCesaroKernel_mul_jacobiWeight`: continuity and weighted
  integrability of Jacobi Cesàro kernel integrands.
* `Polynomial.jacobiCesaroKernel_chebyshev_nonneg`: all-degree nonnegativity of the Chebyshev
  $(C, 1)$ Cesàro kernel ($\alpha = \beta = -1/2$, $\delta = 1$).
* `Polynomial.jacobiCesaroKernel_one_one_neg_one` and
  `Polynomial.jacobiCesaroKernel_one_neg_of_lt_threshold`: symbolic closed form at $(1, -1)$ and
  strict negativity whenever $-1 < \delta < \alpha + \beta + 2$.
* `Polynomial.gasper_jacobiCesaroKernel_nonneg`: Gasper's (1977) Theorem 1 establishing
  nonnegativity of `jacobiCesaroKernel α β δ n s t` on $[-1, 1]^2$ for
  $-1/2 \le \beta \le \alpha$ and $\alpha + \beta + 2 \le \delta$.
* `Polynomial.jacobiCesaroKernel_nonneg_of_neg_half_le`,
  `Polynomial.jacobiCesaroKernel_one_left_nonneg`,
  `Polynomial.jacobiCesaroKernel_one_right_nonneg`,
  `Polynomial.jacobiCesaroKernel_gegenbauer_nonneg`,
  `Polynomial.integral_jacobiCesaroKernel_mul_nonneg`, and
  `Polynomial.integral_jacobiMeasure_mul_jacobiCesaroKernel_nonneg`: standard specializations and
  integral positivity consequences.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory PaperLib.Polynomial
open scoped Nat

namespace Polynomial

section StandardAxioms

/-- Parameter symmetry `normalizedJacobiNormSq α β n = normalizedJacobiNormSq β α n` for
`-1 < α` and `-1 < β`. -/
theorem normalizedJacobiNormSq_symm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normalizedJacobiNormSq α β n = normalizedJacobiNormSq β α n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [normalizedJacobiNormSq_zero hα hβ, normalizedJacobiNormSq_zero hβ hα]
  · rw [normalizedJacobiNormSq_eq_pochhammer hα hβ n (Or.inl hn),
      normalizedJacobiNormSq_eq_pochhammer hβ hα n (Or.inl hn)]
    have hcomm : α + β = β + α := add_comm α β
    rw [hcomm, mul_comm ((ascPochhammer ℝ n).eval (α + 1))]

/-- Simultaneous reflection identity swapping `(α, β)` with `(β, α)` in `jacobiCesaroKernel` for
`-1 < α` and `-1 < β`. -/
theorem jacobiCesaroKernel_neg_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (δ : ℝ) (n : ℕ)
    (s t : ℝ) :
    jacobiCesaroKernel α β δ n (-s) (-t) = jacobiCesaroKernel β α δ n s t := by
  rw [jacobiCesaroKernel_def, jacobiCesaroKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jacobiPoly_eval_neg, jacobiPoly_eval_neg, normalizedJacobiNormSq_symm hα hβ k]
  have hsign : ((-1 : ℝ) ^ k * (jacobiPoly ℝ β α k).eval s) *
      ((-1 : ℝ) ^ k * (jacobiPoly ℝ β α k).eval t) =
      (jacobiPoly ℝ β α k).eval s * (jacobiPoly ℝ β α k).eval t := by
    calc
      ((-1 : ℝ) ^ k * (jacobiPoly ℝ β α k).eval s) *
          ((-1 : ℝ) ^ k * (jacobiPoly ℝ β α k).eval t) =
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            ((jacobiPoly ℝ β α k).eval s * (jacobiPoly ℝ β α k).eval t) := by ring
      _ = ((-1 : ℝ) * (-1 : ℝ)) ^ k *
            ((jacobiPoly ℝ β α k).eval s * (jacobiPoly ℝ β α k).eval t) := by
        rw [← mul_pow]
      _ = (jacobiPoly ℝ β α k).eval s * (jacobiPoly ℝ β α k).eval t := by norm_num
  rw [hsign]

/-- Continuity of `t ↦ jacobiCesaroKernel α β δ n s t` on `ℝ`. -/
theorem continuous_jacobiCesaroKernel (α β δ : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (fun t : ℝ ↦ jacobiCesaroKernel α β δ n s t) := by
  have heq : (fun t : ℝ ↦ jacobiCesaroKernel α β δ n s t) = fun t : ℝ ↦
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          ((jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t /
            normalizedJacobiNormSq α β k) := by
    ext t
    exact jacobiCesaroKernel_def α β δ n s t
  rw [heq]
  fun_prop

/-- Multiplication by the polynomial kernel `t ↦ jacobiCesaroKernel α β δ n s t` preserves
integrability with respect to `jacobiMeasure α β`. -/
theorem integrable_mul_jacobiCesaroKernel_jacobiMeasure {α β : ℝ} (δ : ℝ) (n : ℕ) (s : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f (jacobiMeasure α β)) :
    Integrable (fun t ↦ f t * jacobiCesaroKernel α β δ n s t) (jacobiMeasure α β) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_jacobiCesaroKernel α β δ n s).continuousOn
  have hmeas : AEStronglyMeasurable (fun t ↦ jacobiCesaroKernel α β δ n s t)
      (jacobiMeasure α β) := (continuous_jacobiCesaroKernel α β δ n s).aestronglyMeasurable
  have hbdd : ∀ᵐ t ∂(jacobiMeasure α β), ‖jacobiCesaroKernel α β δ n s t‖ ≤ C := by
    filter_upwards [ae_mem_Icc_jacobiMeasure α β] with t ht
    exact hC t ht
  simpa [mul_comm] using hf.bdd_mul hmeas hbdd

/-- For any `f` integrable with respect to `jacobiMeasure α β`, the weighted product
`t ↦ f t * jacobiCesaroKernel α β δ n s t * jacobiWeight α β t` is interval-integrable on
`[-1, 1]`. -/
theorem intervalIntegrable_mul_jacobiCesaroKernel_mul_jacobiWeight {α β : ℝ} (δ : ℝ) (n : ℕ)
    (s : ℝ) {f : ℝ → ℝ} (hf : Integrable f (jacobiMeasure α β)) :
    IntervalIntegrable
      (fun t ↦ f t * jacobiCesaroKernel α β δ n s t * jacobiWeight α β t) volume (-1) 1 := by
  set g : ℝ → ℝ := fun t ↦ f t * jacobiCesaroKernel α β δ n s t
  have hg : Integrable g (jacobiMeasure α β) :=
    integrable_mul_jacobiCesaroKernel_jacobiMeasure δ n s hf
  have hmeas_w : Measurable fun t : ℝ ↦ ENNReal.ofReal (jacobiWeight α β t) := by
    have hw : jacobiWeight α β = fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β := by
      ext t
      exact jacobiWeight_def α β t
    rw [hw]
    fun_prop
  rw [jacobiMeasure_def,
    integrable_withDensity_iff_integrable_smul' hmeas_w
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  have hg_on : IntegrableOn
      (fun x ↦ (ENNReal.ofReal (jacobiWeight α β x)).toReal • g x)
      (Set.Ioc (-1 : ℝ) 1) volume := hg
  have hcongr : IntegrableOn (fun t ↦ g t * jacobiWeight α β t) (Set.Ioc (-1 : ℝ) 1) volume := by
    refine hg_on.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (jacobiWeight_nonneg α β (Set.Ioc_subset_Icc_self ht)), mul_comm]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hcongr

private lemma ringChoose_one_add_nat (m : ℕ) :
    Ring.choose (1 + (m : ℝ)) m = (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h := Ring.choose_smul_choose (1 + ((k + 1 : ℕ) : ℝ)) (Nat.succ_pos k)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_succ,
      Nat.cast_zero, zero_add, Nat.succ_sub_one] at h
    rw [show 1 + ((k : ℝ) + 1) - 1 = 1 + (k : ℝ) by ring, ih] at h
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk1
    push_cast at h ⊢
    linarith

private lemma dirichlet_trig_mul_sin (m : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) *
        (1 + 2 * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * x)) =
      2 * Real.sin ((2 * (m : ℝ) + 1) * (x / 2)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : 2 * Real.sin (x / 2) *
          (1 + 2 * (∑ j ∈ Finset.range k, Real.cos (((j + 1 : ℕ) : ℝ) * x) +
            Real.cos (((k + 1 : ℕ) : ℝ) * x))) =
        2 * Real.sin (x / 2) *
          (1 + 2 * ∑ j ∈ Finset.range k, Real.cos (((j + 1 : ℕ) : ℝ) * x)) +
        2 * Real.sin (x / 2) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * x)) := by ring
    rw [hsplit, ih]
    have hstep : 2 * Real.sin (x / 2) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * x)) =
        2 * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (x / 2)) -
          2 * Real.sin ((2 * (k : ℝ) + 1) * (x / 2)) := by
      have ha : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (x / 2) = ((k + 1 : ℕ) : ℝ) * x + x / 2 := by
        push_cast; ring
      have hb : (2 * (k : ℝ) + 1) * (x / 2) = ((k + 1 : ℕ) : ℝ) * x - x / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma cos_nat_mul_eq_one_of_sin_half_eq_zero {x : ℝ} (hsin : Real.sin (x / 2) = 0) :
    ∀ m : ℕ, Real.cos ((m : ℝ) * x) = 1 ∧ Real.sin ((m : ℝ) * x) = 0 := by
  have hsq := Real.sin_sq_add_cos_sq (x / 2)
  have hx : x = x / 2 + x / 2 := by ring
  have hcos1 : Real.cos x = 1 := by
    conv_lhs => rw [hx, Real.cos_add]
    nlinarith [hsin, hsq]
  have hsin1 : Real.sin x = 0 := by
    conv_lhs => rw [hx, Real.sin_add]
    rw [hsin]
    ring
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
    rw [hadd, Real.cos_add, Real.sin_add, ih.1, ih.2, hcos1, hsin1]
    norm_num

private lemma fejer_trig_sum_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ ((n : ℝ) + 1) +
      2 * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
  have hrewrite : ((n : ℝ) + 1) +
        2 * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * x) =
      ∑ m ∈ Finset.range (n + 1),
        (1 + 2 * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * x)) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun m ↦ 1 + _), ← ih]
      have hdiff : ∑ j ∈ Finset.range (k + 1),
            ((k + 1 - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * x) =
          ∑ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * x) +
            ∑ j ∈ Finset.range (k + 1), Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.cast_one, one_mul,
          Finset.sum_range_succ (f := fun j ↦ Real.cos _), ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt (Finset.mem_range.mp hj)
        have hsub : ((k + 1 - j : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
          have : k + 1 - j = (k - j) + 1 := by omega
          exact_mod_cast this
        rw [hsub]; ring
      rw [hdiff]; push_cast; ring
  rw [hrewrite]
  by_cases hsin : Real.sin (x / 2) = 0
  · refine Finset.sum_nonneg fun m _ ↦ ?_
    have hcosk : ∀ j : ℕ, Real.cos (((j + 1 : ℕ) : ℝ) * x) = 1 :=
      fun j ↦ (cos_nat_mul_eq_one_of_sin_half_eq_zero hsin (j + 1)).1
    simp_rw [hcosk]
    positivity
  · have hpos : 0 < 4 * Real.sin (x / 2) ^ 2 := by positivity
    suffices hmul : 0 ≤ 4 * Real.sin (x / 2) ^ 2 * ∑ m ∈ Finset.range (n + 1),
        (1 + 2 * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * x)) from
      nonneg_of_mul_nonneg_right hmul hpos
    rw [Finset.mul_sum]
    have htel : ∀ m : ℕ, 4 * Real.sin (x / 2) ^ 2 *
          (1 + 2 * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * x)) =
        2 * Real.cos ((m : ℝ) * x) - 2 * Real.cos (((m + 1 : ℕ) : ℝ) * x) := fun m ↦ by
      have hd := dirichlet_trig_mul_sin m x
      have hprod : 4 * Real.sin (x / 2) ^ 2 *
            (1 + 2 * ∑ j ∈ Finset.range m, Real.cos (((j + 1 : ℕ) : ℝ) * x)) =
          2 * Real.sin (x / 2) * (2 * Real.sin ((2 * (m : ℝ) + 1) * (x / 2))) := by
        rw [← hd]; ring
      rw [hprod]
      have ha : (m : ℝ) * x = (2 * (m : ℝ) + 1) * (x / 2) - x / 2 := by ring
      have hb : ((m + 1 : ℕ) : ℝ) * x = (2 * (m : ℝ) + 1) * (x / 2) + x / 2 := by
        push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
    simp_rw [htel]
    rw [Finset.sum_range_sub' (fun m : ℕ ↦ 2 * Real.cos ((m : ℝ) * x)) (n + 1)]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
    linarith [Real.cos_le_one (((n + 1 : ℕ) : ℝ) * x)]

private lemma chebyshev_jacobi_term_eq (m : ℕ) (s t : ℝ) :
    (jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval s *
        (jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval t /
        normalizedJacobiNormSq (-1 / 2) (-1 / 2) (m + 1) =
      2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval s *
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t := by
  have hz := zonalGegenbauerPoly_eq_jacobi_div (by norm_num : -1 / 2 < (0 : ℝ)) (m + 1)
  have h0 : (0 : ℝ) - 1 / 2 = -1 / 2 := by norm_num
  have hcast : (((m : ℤ) + 1 : ℤ)) = ((m + 1 : ℕ) : ℤ) := by omega
  rw [zonalGegenbauerPoly_zero_param_succ m, h0] at hz
  set J1 := (jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval 1
  set h := normalizedJacobiNormSq (-1 / 2) (-1 / 2) (m + 1)
  have hh_pos : 0 < h := normalizedJacobiNormSq_pos (by norm_num) (by norm_num) (m + 1)
  have hev (u : ℝ) : 2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval u =
      (J1 / h) * (jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval u := by
    have hu := congrArg (eval u) hz
    simp only [eval_mul, eval_C] at hu
    rwa [hcast] at hu
  have hT1 : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval 1 = 1 := by
    rw [← sphericalGegenbauerPoly_two_dim_eq_chebyshevT ℝ (m + 1)]
    exact eval_one_sphericalGegenbauerPoly ℝ (D := 2) le_rfl (m + 1)
  have h1 := hev 1
  rw [hT1, mul_one] at h1
  have hJ1_sq : J1 ^ 2 = 2 * h := by
    have hmul := congrArg (· * h) h1
    dsimp only [J1] at h1 hmul ⊢
    field_simp [hh_pos.ne'] at hmul ⊢
    linarith
  have hs_eq := hev s
  have ht_eq := hev t
  have hprod : (2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval s) *
      (2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval t) =
      (J1 ^ 2 / h ^ 2) * ((jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval s *
        (jacobiPoly ℝ (-1 / 2) (-1 / 2) (m + 1)).eval t) := by
    rw [hs_eq, ht_eq]; ring
  rw [hJ1_sq] at hprod
  field_simp [hh_pos.ne'] at hprod ⊢
  linarith

/-- All-degree nonnegativity of the Chebyshev $(C, 1)$ Jacobi Cesàro kernel
`jacobiCesaroKernel (-1 / 2) (-1 / 2) 1 n s t` on `[-1, 1] × [-1, 1]`, proved unconditionally
under standard Lean axioms via Fejér's trigonometric sum identity. -/
theorem jacobiCesaroKernel_chebyshev_nonneg (n : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel (-1 / 2) (-1 / 2) 1 n s t := by
  set us := Real.arccos s
  set ut := Real.arccos t
  have hs_cos : s = Real.cos us := (Real.cos_arccos hs.1 hs.2).symm
  have ht_cos : t = Real.cos ut := (Real.cos_arccos ht.1 ht.2).symm
  rw [jacobiCesaroKernel_def, ringChoose_one_add_nat n, Finset.sum_range_succ']
  have hh0 := normalizedJacobiNormSq_zero (α := -1 / 2) (β := -1 / 2) (by norm_num) (by norm_num)
  simp only [Nat.sub_zero, ringChoose_one_add_nat, jacobiPoly_zero, eval_one, hh0, mul_one,
    div_one]
  have htail : ∑ j ∈ Finset.range n,
        (((n - (j + 1) : ℕ) : ℝ) + 1) *
          ((jacobiPoly ℝ (-1 / 2) (-1 / 2) (j + 1)).eval s *
            (jacobiPoly ℝ (-1 / 2) (-1 / 2) (j + 1)).eval t /
            normalizedJacobiNormSq (-1 / 2) (-1 / 2) (j + 1)) =
      ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) *
        (Real.cos (((j + 1 : ℕ) : ℝ) * (us - ut)) +
          Real.cos (((j + 1 : ℕ) : ℝ) * (us + ut))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
    have hsub : (((n - (j + 1) : ℕ) : ℝ) + 1) = ((n - j : ℕ) : ℝ) := by
      have : n - (j + 1) + 1 = n - j := by omega
      exact_mod_cast this
    rw [hsub, chebyshev_jacobi_term_eq j s t, hs_cos, ht_cos,
      Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    congr 1
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
    ring
  rw [htail]
  have hfejer : ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) *
        (Real.cos (((j + 1 : ℕ) : ℝ) * (us - ut)) + Real.cos (((j + 1 : ℕ) : ℝ) * (us + ut))) +
        ((n : ℝ) + 1) =
      (((n : ℝ) + 1) + 2 * ∑ j ∈ Finset.range n,
          ((n - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * (us - ut))) / 2 +
      (((n : ℝ) + 1) + 2 * ∑ j ∈ Finset.range n,
          ((n - j : ℕ) : ℝ) * Real.cos (((j + 1 : ℕ) : ℝ) * (us + ut))) / 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hfejer]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  linarith [fejer_trig_sum_nonneg n (us - ut), fejer_trig_sum_nonneg n (us + ut)]

/-- Exact closed form `jacobiCesaroKernel α β δ 1 1 (-1) = (δ - (α + β + 2)) / (δ + 1)` at
degree `1` and opposite endpoints `(1, -1)` for `-1 < α`, `-1 < β`, and `δ + 1 ≠ 0`. -/
theorem jacobiCesaroKernel_one_one_neg_one {α β δ : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hδ : δ + 1 ≠ 0) :
    jacobiCesaroKernel α β δ 1 1 (-1) = (δ - (α + β + 2)) / (δ + 1) := by
  have hab2 : 0 < α + β + 2 := by linarith
  have hab3 : 0 < α + β + 3 := by linarith
  have hh0 := normalizedJacobiNormSq_zero hα hβ
  have hh1 : normalizedJacobiNormSq α β 1 = (α + 1) * (β + 1) / (α + β + 3) := by
    rw [normalizedJacobiNormSq_eq_pochhammer hα hβ 1 (Or.inl one_ne_zero)]
    simp only [Nat.cast_one, Nat.factorial_one, ascPochhammer_one, eval_X, one_mul]
    field_simp [hab2.ne', hab3.ne']
    ring
  rw [jacobiCesaroKernel_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero,
    Ring.choose_one_right, Ring.choose_zero_right, jacobiPoly_zero, jacobiPoly_one,
    eval_one, eval_add, eval_mul, eval_C, eval_X, hh0, hh1, mul_one, one_mul, div_one]
  have hα1 : α + 1 ≠ 0 := by linarith
  have hβ1 : β + 1 ≠ 0 := by linarith
  field_simp [hδ, hα1, hβ1, hab3.ne']
  ring

/-- Symbolic threshold sharpness across the entire Jacobi parameter cone: for all `-1 < α`,
`-1 < β`, and `-1 < δ < α + β + 2`, the degree-one Cesàro kernel satisfies
`jacobiCesaroKernel α β δ 1 1 (-1) < 0`. -/
theorem jacobiCesaroKernel_one_neg_of_lt_threshold {α β δ : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hδ_gt : -1 < δ) (hδ_lt : δ < α + β + 2) :
    jacobiCesaroKernel α β δ 1 1 (-1) < 0 := by
  have hδ1 : 0 < δ + 1 := by linarith
  rw [jacobiCesaroKernel_one_one_neg_one hα hβ hδ1.ne']
  exact div_neg_of_neg_of_pos (by linarith) hδ1

end StandardAxioms

section GasperPositivity

private lemma ringChoose_add_nat_eq_ascPochhammer_div (x : ℝ) (n : ℕ) :
    Ring.choose (x + (n : ℝ)) n = (ascPochhammer ℝ n).eval (x + 1) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Ring.choose_add_smul_choose (x + (n : ℝ)) n 1
    rw [show Nat.choose (n + 1) 1 = n + 1 by simp, nsmul_eq_mul, Ring.choose_one_right] at hstep
    have hstep' : ((n : ℝ) + 1) * Ring.choose (x + ((n + 1 : ℕ) : ℝ)) (n + 1) =
        (x + (n : ℝ) + 1) * Ring.choose (x + (n : ℝ)) n := by
      have hcast : x + (n : ℝ) + 1 = x + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast]; push_cast at hstep ⊢; linarith
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmul := congrArg (fun z ↦ z / ((n : ℝ) + 1)) hstep'
    rw [mul_div_cancel_left₀ _ hn1, ih] at hmul
    rw [hmul, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast; field_simp [hn1, hnf]; ring

private lemma ringChoose_add_nat_pos {x : ℝ} (hx : -1 < x) (n : ℕ) :
    0 < Ring.choose (x + (n : ℝ)) n := by
  rw [ringChoose_add_nat_eq_ascPochhammer_div]
  exact div_pos (ascPochhammer_pos n (x + 1) (by linarith))
    (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma continuous_ringChoose (k : ℕ) : Continuous (fun x : ℝ ↦ Ring.choose x k) := by
  have heq : (fun x : ℝ ↦ Ring.choose x k) =
      fun x : ℝ ↦ (ascPochhammer ℝ k).eval (x - (k : ℝ) + 1) / (k ! : ℝ) := by
    funext x
    have h := ringChoose_add_nat_eq_ascPochhammer_div (x - (k : ℝ)) k
    simpa [sub_add_cancel] using h
  rw [heq]
  exact ((ascPochhammer ℝ k).continuous.comp (by fun_prop)).div_const _

private lemma continuous_sum_range {X : Type*} [TopologicalSpace X]
    (f : ℕ → X → ℝ) (n : ℕ) (hf : ∀ k ∈ range n, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ range n, f k x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    have h1 := ih fun k hk ↦ hf k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have h2 := hf n (mem_range.mpr (Nat.lt_succ_self n))
    simp_rw [Finset.sum_range_succ]
    exact h1.add h2

private lemma continuousAt_sum_range {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f : ℕ → X → ℝ) (n : ℕ) (hf : ∀ k ∈ range n, ContinuousAt (f k) x₀) :
    ContinuousAt (fun x ↦ ∑ k ∈ range n, f k x) x₀ := by
  induction n with
  | zero => simp [continuousAt_const]
  | succ n ih =>
    have h1 := ih fun k hk ↦ hf k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have h2 := hf n (mem_range.mpr (Nat.lt_succ_self n))
    simp_rw [Finset.sum_range_succ]
    exact h1.add h2

private lemma jacobiCesaroKernel_critical_one_right_nonneg {α β : ℝ}
    (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β (α + β + 2) n s 1 := by
  have hα : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  have hc : (1 : ℝ) ≤ α + β + 2 := by linarith
  have hy : (1 + s) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set c : ℝ := α + β + 2
  set a : ℕ → ℝ := fun r ↦
    ((ascPochhammer ℝ (2 * r)).eval c / (r ! : ℝ)) *
      ∑ j ∈ range (n - r + 1),
        (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
          (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)
  have hhalf : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∑ r ∈ range (n + 1), a r / (ascPochhammer ℝ r).eval (1 / 2 : ℝ) * x ^ r := by
    intro x hx
    have hnonneg := gasperCriticalPoly_eval_nonneg hc hx.1 n
    rw [gasperCriticalPoly_eval_eq] at hnonneg
    refine le_of_le_of_eq hnonneg (Finset.sum_congr rfl fun r _ ↦ ?_)
    dsimp only [a]; ring
  have hlift := sum_div_ascPochhammer_nonneg_of_half a n hβ hy hhalf
  have heq : Ring.choose (c + (n : ℝ)) n * jacobiCesaroKernel α β c n s 1 =
      ∑ r ∈ range (n + 1), a r / (ascPochhammer ℝ r).eval (β + 1) * ((1 + s) / 2) ^ r := by
    rw [ringChoose_mul_jacobiCesaroKernel_one_right_eq hα hβ1 n s]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [a]; ring
  rw [← heq] at hlift
  have hch_pos : 0 < Ring.choose (c + (n : ℝ)) n := ringChoose_add_nat_pos (by linarith) n
  exact nonneg_of_mul_nonneg_right hlift hch_pos

private lemma jacobiCesaroKernel_critical_strict_nonneg {α β : ℝ}
    (hβ : -(1 / 2 : ℝ) < β) (hβα : β < α) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β (α + β + 2) n s t := by
  rw [jacobiCesaroKernel_eq_integral_one_right hβ hβα (α + β + 2) n hs ht]
  refine mul_nonneg (jacobiProductNormConst_pos (by linarith) hβα).le ?_
  refine setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
  have hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2.le⟩
  have hp2 : p.2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hp.2.1.le, hp.2.2.le⟩
  exact mul_nonneg
    (jacobiCesaroKernel_critical_one_right_nonneg hβ.le hβα.le n
      (jacobiProductArg_mem_Icc hs ht hp1 p.2))
    (jacobiProductWeight_nonneg α β hp1 hp2)

private lemma continuous_jacobiPoly_eval_params (k : ℕ) (x : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (jacobiPoly ℝ p.1 p.2 k).eval x) := by
  have heq : (fun p : ℝ × ℝ ↦ (jacobiPoly ℝ p.1 p.2 k).eval x) =
      fun p : ℝ × ℝ ↦ ∑ j ∈ range (k + 1),
        Ring.choose (p.1 + (k : ℝ)) (k - j) *
          Ring.choose ((k : ℝ) + p.1 + p.2 + (j : ℝ)) j * ((2 : ℝ)⁻¹ * (x - 1)) ^ j := by
    funext p
    rw [jacobiPoly_eq_sum_sub_one, ← coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [coe_evalRingHom, eval_mul, eval_pow, eval_C, eval_sub, eval_X, eval_one]
  rw [heq]
  refine continuous_sum_range _ (k + 1) fun j _ ↦ ?_
  refine Continuous.mul (Continuous.mul ?_ ?_) continuous_const
  · exact (continuous_ringChoose (k - j)).comp (continuous_fst.add continuous_const)
  · exact (continuous_ringChoose j).comp
      (((continuous_const.add continuous_fst).add continuous_snd).add continuous_const)

private lemma continuousAt_normalizedJacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ normalizedJacobiNormSq p.1 p.2 k) (α, β) := by
  have hmem : {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2} ∈ nhds (α, β) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd) |>.mem_nhds ⟨hα, hβ⟩
  rcases eq_or_ne k 0 with rfl | hk
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    exact (normalizedJacobiNormSq_zero hp1 hp2).symm
  · let g : ℝ × ℝ → ℝ := fun p ↦
      (ascPochhammer ℝ k).eval (p.1 + 1) * (ascPochhammer ℝ k).eval (p.2 + 1) *
          (p.1 + p.2 + (k : ℝ) + 1) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval (p.1 + p.2 + 2) *
          (p.1 + p.2 + 2 * (k : ℝ) + 1))
    have hg_cont : ContinuousAt g (α, β) := by
      refine ContinuousAt.div ?_ ?_ ?_
      · have hnum : Continuous fun p : ℝ × ℝ ↦
            (ascPochhammer ℝ k).eval (p.1 + 1) * (ascPochhammer ℝ k).eval (p.2 + 1) *
              (p.1 + p.2 + (k : ℝ) + 1) :=
          (((ascPochhammer ℝ k).continuous.comp (continuous_fst.add continuous_const)).mul
            ((ascPochhammer ℝ k).continuous.comp (continuous_snd.add continuous_const))).mul
            (((continuous_fst.add continuous_snd).add continuous_const).add continuous_const)
        exact hnum.continuousAt
      · have hden : Continuous fun p : ℝ × ℝ ↦
            (k ! : ℝ) * (ascPochhammer ℝ k).eval (p.1 + p.2 + 2) *
              (p.1 + p.2 + 2 * (k : ℝ) + 1) :=
          (continuous_const.mul ((ascPochhammer ℝ k).continuous.comp
            ((continuous_fst.add continuous_snd).add continuous_const))).mul
            (((continuous_fst.add continuous_snd).add continuous_const).add continuous_const)
        exact hden.continuousAt
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          (ascPochhammer_pos k (α + β + 2) (by linarith)).ne') (by linarith)
    refine hg_cont.congr ?_
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    exact (normalizedJacobiNormSq_eq_pochhammer hp1 hp2 k (Or.inl hk)).symm

private lemma continuousAt_jacobiCesaroKernel_critical {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (s t : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ jacobiCesaroKernel p.1 p.2 (p.1 + p.2 + 2) n s t) (α, β) := by
  have heq : (fun p : ℝ × ℝ ↦ jacobiCesaroKernel p.1 p.2 (p.1 + p.2 + 2) n s t) =
      fun p : ℝ × ℝ ↦ (Ring.choose (p.1 + p.2 + 2 + (n : ℝ)) n)⁻¹ *
        ∑ k ∈ range (n + 1),
          Ring.choose (p.1 + p.2 + 2 + ((n - k : ℕ) : ℝ)) (n - k) *
            ((jacobiPoly ℝ p.1 p.2 k).eval s * (jacobiPoly ℝ p.1 p.2 k).eval t /
              normalizedJacobiNormSq p.1 p.2 k) := by
    funext p; exact jacobiCesaroKernel_def p.1 p.2 (p.1 + p.2 + 2) n s t
  rw [heq]
  have hch_cont : ∀ m : ℕ, ContinuousAt
      (fun p : ℝ × ℝ ↦ Ring.choose (p.1 + p.2 + 2 + (m : ℝ)) m) (α, β) := fun m ↦
    ((continuous_ringChoose m).comp
      (((continuous_fst.add continuous_snd).add continuous_const).add
        continuous_const)).continuousAt
  refine ContinuousAt.mul ?_ ?_
  · exact (hch_cont n).inv₀ (ringChoose_add_nat_pos (by linarith) n).ne'
  · refine continuousAt_sum_range _ (n + 1) fun k _ ↦ ContinuousAt.mul (hch_cont (n - k)) ?_
    exact ContinuousAt.div
      ((continuous_jacobiPoly_eval_params k s).continuousAt.mul
        (continuous_jacobiPoly_eval_params k t).continuousAt)
      (continuousAt_normalizedJacobiNormSq hα hβ k)
      (normalizedJacobiNormSq_ne_zero hα hβ k)

private lemma jacobiCesaroKernel_critical_nonneg {α β : ℝ}
    (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β (α + β + 2) n s t := by
  have hα : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  let seq : ℕ → ℝ × ℝ := fun m ↦ (α + 2 / ((m : ℝ) + 2), β + 1 / ((m : ℝ) + 2))
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (α, β)) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ α + 2 / ((m : ℝ) + 2)) Filter.atTop (nhds α) := by
      have h2 : Filter.Tendsto (fun m : ℕ ↦ α + (2 : ℝ) * (1 / ((m : ℝ) + 2)))
          Filter.atTop (nhds (α + 2 * 0)) := (hinv.const_mul 2).const_add α
      refine h2.congr' (Filter.Eventually.of_forall fun m ↦ by ring) |>.trans ?_
      simp
    have h2 : Filter.Tendsto (fun m : ℕ ↦ β + 1 / ((m : ℝ) + 2)) Filter.atTop (nhds β) := by
      simpa using hinv.const_add β
    exact h1.prodMk_nhds h2
  have htend := (continuousAt_jacobiCesaroKernel_critical hα hβ1 n s t).tendsto.comp hseq_tendsto
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h1_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos one_pos hm_pos
  have h12 : (1 : ℝ) / ((m : ℝ) + 2) < 2 / ((m : ℝ) + 2) :=
    div_lt_div_of_pos_right (by norm_num) hm_pos
  exact jacobiCesaroKernel_critical_strict_nonneg (by linarith) (by linarith) n hs ht

/-- **Gasper's Positivity Theorem for Jacobi Cesàro Kernels**
(G. Gasper, *SIAM J. Math. Anal.* 8 (1977), 423–447): for `-1 / 2 ≤ β`, `β ≤ α`, and
`α + β + 2 ≤ δ`, the one-dimensional Jacobi Cesàro $(C, \delta)$ kernel
`jacobiCesaroKernel α β δ n s t` is nonnegative for all `n : ℕ` and all `s, t ∈ [-1, 1]`. -/
theorem gasper_jacobiCesaroKernel_nonneg
    {α β δ : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β δ n s t :=
  jacobiCesaroKernel_nonneg_of_le (δ₁ := α + β + 2) (by linarith) hδ n s t fun m _ ↦
    jacobiCesaroKernel_critical_nonneg hβ hβα m hs ht

/-- Symmetrized Jacobi Cesàro kernel nonnegativity on `[-1, 1] × [-1, 1]` for all
`-1 / 2 ≤ α`, `-1 / 2 ≤ β`, and `α + β + 2 ≤ δ` without ordering `α` and `β`. -/
theorem jacobiCesaroKernel_nonneg_of_neg_half_le
    {α β δ : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hβ : -(1 / 2 : ℝ) ≤ β) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β δ n s t := by
  rcases le_total β α with hβα | hαβ
  · exact gasper_jacobiCesaroKernel_nonneg hβ hβα hδ n hs ht
  · have hns : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hnt : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrefl := jacobiCesaroKernel_neg_neg (α := α) (β := β)
      (by linarith) (by linarith) δ n (-s) (-t)
    rw [neg_neg, neg_neg] at hrefl
    rw [hrefl]
    exact gasper_jacobiCesaroKernel_nonneg hα hαβ (by linarith) n hns hnt

/-- Left-endpoint specialization `0 ≤ jacobiCesaroKernel α β δ n 1 t` for `-1 / 2 ≤ β`, `β ≤ α`,
`α + β + 2 ≤ δ`, and `t ∈ [-1, 1]`. -/
theorem jacobiCesaroKernel_one_left_nonneg
    {α β δ : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β δ n 1 t :=
  gasper_jacobiCesaroKernel_nonneg hβ hβα hδ n ⟨by norm_num, le_rfl⟩ ht

/-- Right-endpoint specialization `0 ≤ jacobiCesaroKernel α β δ n s 1` for `-1 / 2 ≤ β`, `β ≤ α`,
`α + β + 2 ≤ δ`, and `s ∈ [-1, 1]`. -/
theorem jacobiCesaroKernel_one_right_nonneg
    {α β δ : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β δ n s 1 :=
  gasper_jacobiCesaroKernel_nonneg hβ hβα hδ n hs ⟨by norm_num, le_rfl⟩

/-- Ultraspherical Gegenbauer specialization `α = β = lam - 1 / 2` of Jacobi Cesàro kernel
positivity on `[-1, 1] × [-1, 1]` for `0 ≤ lam` and `2 * lam + 1 ≤ δ`. -/
theorem jacobiCesaroKernel_gegenbauer_nonneg
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 2 * lam + 1 ≤ δ)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel (lam - 1 / 2) (lam - 1 / 2) δ n s t :=
  gasper_jacobiCesaroKernel_nonneg (by linarith) le_rfl (by linarith) n hs ht

/-- Positivity of the probability-normalized Jacobi Cesàro integral operator on `[-1, 1]` for
nonnegative functions `f` integrable with respect to `jacobiMeasure α β`. -/
theorem integral_jacobiCesaroKernel_mul_nonneg
    {α β δ : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable f (jacobiMeasure α β)) (hf_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f t) :
    0 ≤ jacobiWeightNormConst α β *
      ∫ t in (-1 : ℝ)..1, f t * jacobiCesaroKernel α β δ n s t * jacobiWeight α β t := by
  have hnorm_pos : 0 < jacobiWeightNormConst α β :=
    jacobiWeightNormConst_pos (by linarith) (by linarith)
  refine mul_nonneg hnorm_pos.le ?_
  have hint := intervalIntegrable_mul_jacobiCesaroKernel_mul_jacobiWeight δ n s hf
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    intervalIntegrable_const hint fun t ht ↦
      mul_nonneg (mul_nonneg (hf_nonneg t ht)
        (gasper_jacobiCesaroKernel_nonneg hβ hβα hδ n hs ht))
        (jacobiWeight_nonneg α β ht)
  simpa using hmono

/-- Measure-theoretic positivity of the Jacobi Cesàro integral against `jacobiMeasure α β` for
almost-everywhere nonnegative integrable functions `f`. -/
theorem integral_jacobiMeasure_mul_jacobiCesaroKernel_nonneg
    {α β δ : ℝ} (hβ : -(1 / 2 : ℝ) ≤ β) (hβα : β ≤ α) (hδ : α + β + 2 ≤ δ)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable f (jacobiMeasure α β))
    (hf_nonneg : 0 ≤ᵐ[jacobiMeasure α β] f) :
    0 ≤ ∫ t, f t * jacobiCesaroKernel α β δ n s t ∂(jacobiMeasure α β) := by
  have hint := integrable_mul_jacobiCesaroKernel_jacobiMeasure δ n s hf
  have hae : 0 ≤ᵐ[jacobiMeasure α β] fun t ↦ f t * jacobiCesaroKernel α β δ n s t := by
    filter_upwards [hf_nonneg, ae_mem_Icc_jacobiMeasure α β] with t hft ht
    exact mul_nonneg hft (gasper_jacobiCesaroKernel_nonneg hβ hβα hδ n hs ht)
  simpa using integral_mono_ae (integrable_zero ℝ ℝ (jacobiMeasure α β)) hint hae

end GasperPositivity

end Polynomial
