module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Parameter Differentiation for Monic Orthogonal Polynomials

This module develops general parameter-differentiation formulas for families of monic orthogonal
polynomials $\{P_n(\cdot; t)\}_{n \ge 0}$ and their squared norms $\{h_n(t)\}_{n \ge 0}$
associated with a parameter-dependent real weight $w(t, x)$ on an arbitrary subset
$s \subseteq \mathbb{R}$.

Given moment integrability, strict positivity of polynomial-squared integrals near a parameter
$t_0 \in \mathbb{R}$, and termwise differentiability of all monomial moments at $t_0$ with
derivative weight $w'$, we prove via Gram--Schmidt orthogonalization and orthogonality that:

* every polynomial coefficient $t \mapsto [x^k] P_n(x; t)$ and evaluation $t \mapsto P_n(x; t)$ is
  differentiable at $t_0$;
* the squared norms satisfy $h_n'(t_0) = \int_s P_n(x; t_0)^2 w'(x)\,dx$ and
  $(\log h_n)'(t_0) = h_n(t_0)^{-1} \int_s P_n(x; t_0)^2 w'(x)\,dx$;
* the subleading coefficients satisfy $p_1(0)'(t_0) = 0$ and
  $p_1(n)'(t_0) = -h_{n-1}(t_0)^{-1} \int_s P_n(x; t_0) P_{n-1}(x; t_0) w'(x)\,dx$ for $n \ge 1$;
* the three-term recurrence coefficients $\beta_n(t)$ and $\alpha_n(t)$ are differentiable at
  $t_0$ with explicit integral derivative formulas.

## Main declarations

* `Polynomial.HasWeightParamDeriv`: `Prop`-valued structure predicate packaging local moment
  integrability, strict positivity of weighted polynomial squares near `t₀`, derivative-moment
  integrability, and moment differentiation at `t₀`.
* `Polynomial.HasWeightParamDeriv.exists_hasDerivAt_poly`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_polyCoeff`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_polyEval`: parameter differentiability of polynomial
  coefficients and pointwise evaluations.
* `Polynomial.HasWeightParamDeriv.hasDerivAt_normSq`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_log_normSq`,
  `Polynomial.HasWeightParamDeriv.deriv_normSq`,
  `Polynomial.HasWeightParamDeriv.deriv_log_normSq`: parameter derivatives of $h_n(t)$ and
  $\log h_n(t)$.
* `Polynomial.HasWeightParamDeriv.hasDerivAt_subleadingCoeff_zero`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_subleadingCoeff`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_subleadingCoeff_all`,
  `Polynomial.HasWeightParamDeriv.deriv_subleadingCoeff`: parameter derivatives of the subleading
  coefficient $p_1(n; t)$.
* `Polynomial.HasWeightParamDeriv.hasDerivAt_log_monicRecBeta`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_monicRecBeta`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_monicRecBeta_zero`,
  `Polynomial.HasWeightParamDeriv.deriv_monicRecBeta`,
  `Polynomial.HasWeightParamDeriv.hasDerivAt_monicRecAlpha`,
  `Polynomial.HasWeightParamDeriv.deriv_monicRecAlpha`: parameter derivatives of the recurrence
  coefficients $\beta_n(t)$ and $\alpha_n(t)$.
* `Polynomial.hasWeightParamDeriv_Ioo_zero_one_exp`,
  `Polynomial.not_hasWeightParamDeriv_zero_weight`: positive and negative non-vacuity witnesses.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Parameter-differentiable weight families -/

/-- A parameter-dependent weight family `w : ℝ → ℝ → ℝ` on `s : Set ℝ` has parameter derivative
`w' : ℝ → ℝ` at `t₀ : ℝ` if, for all parameters `t` in a neighborhood of `t₀`, all monomial
moments `x ^ k * w t x` are integrable on `s` and all weighted nonzero polynomial squares have
strictly positive integral on `s`, while at `t₀` every derivative moment `x ^ k * w' x` is
integrable on `s` and equals the derivative of `t ↦ ∫ x in s, x ^ k * w t x` at `t₀`. -/
structure HasWeightParamDeriv (s : Set ℝ) (w : ℝ → ℝ → ℝ) (w' : ℝ → ℝ) (t₀ : ℝ) : Prop where
  /-- All monomial moments are integrable on `s` for `t` in a neighborhood of `t₀`. -/
  integrable_moments :
    ∀ᶠ t in nhds t₀, ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w t x) s
  /-- Every nonzero polynomial has strictly positive weighted `L²` integral near `t₀`. -/
  pos_sq :
    ∀ᶠ t in nhds t₀, ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w t x
  /-- All monomial moments against the derivative weight `w'` are integrable on `s`. -/
  integrable_deriv_moments : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w' x) s
  /-- Each monomial moment `t ↦ ∫ x in s, x ^ k * w t x` has derivative
  `∫ x in s, x ^ k * w' x` at `t₀`. -/
  hasDerivAt_moment :
    ∀ k : ℕ, HasDerivAt (fun t ↦ ∫ x in s, x ^ k * w t x) (∫ x in s, x ^ k * w' x) t₀

namespace HasWeightParamDeriv

/-! ### Basic properties and Gram--Schmidt compatibility -/

private lemma integral_eval_mul_eval_eq_double_sum {s : Set ℝ} {u : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * u x) s)
    {Q R : ℝ[X]} {d e : ℕ} (hQ : Q.natDegree ≤ d) (hR : R.natDegree ≤ e) :
    ∫ x in s, Q.eval x * R.eval x * u x =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        Q.coeff i * R.coeff j * ∫ x in s, x ^ (i + j) * u x := by
  have hQ_eval : ∀ x : ℝ, Q.eval x = ∑ i ∈ Finset.range (d + 1), Q.coeff i * x ^ i :=
    Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)
  have hR_eval : ∀ x : ℝ, R.eval x = ∑ j ∈ Finset.range (e + 1), R.coeff j * x ^ j :=
    R.eval_eq_sum_range' (Nat.lt_succ_of_le hR)
  have hfun : (fun x ↦ Q.eval x * R.eval x * u x) =
      fun x ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (Q.coeff i * R.coeff j) * (x ^ (i + j) * u x) := by
    ext x
    rw [hQ_eval x, hR_eval x, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
    · intro j _
      exact (hInt (i + j)).const_mul (Q.coeff i * R.coeff j)
  · intro i _
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (hInt (i + j)).const_mul (Q.coeff i * R.coeff j)

section Helpers

variable {s : Set ℝ} {w : ℝ → ℝ → ℝ} {w' : ℝ → ℝ} {t₀ : ℝ}
  (hW : HasWeightParamDeriv s w w' t₀)

include hW

/-- For `t` in a neighborhood of `t₀`, the Gram--Schmidt polynomials and squared norms form a
monic orthogonal polynomial sequence for `w t` on `s`. -/
theorem eventually_isMonicOrthogonalOn_gramSchmidt :
    ∀ᶠ t in nhds t₀,
      IsMonicOrthogonalOn s (w t) (gramSchmidtMonicPoly s (w t)) (gramSchmidtNormSq s (w t)) := by
  filter_upwards [hW.integrable_moments, hW.pos_sq] with t hInt hPos
  exact isMonicOrthogonalOn_gramSchmidt s (w t) hInt hPos

/-- At `t₀`, the Gram--Schmidt polynomials and squared norms form a monic orthogonal polynomial
sequence for `w t₀` on `s`. -/
theorem isMonicOrthogonalOn_gramSchmidt_at :
    IsMonicOrthogonalOn s (w t₀)
      (gramSchmidtMonicPoly s (w t₀)) (gramSchmidtNormSq s (w t₀)) :=
  hW.eventually_isMonicOrthogonalOn_gramSchmidt.self_of_nhds

private lemma hasDerivAt_integral_eval_mul_eval
    {Q R : ℝ → ℝ[X]} {dQ dR : ℝ[X]} {d e : ℕ}
    (hQ_deg : ∀ᶠ t in nhds t₀, (Q t).natDegree ≤ d)
    (hR_deg : ∀ᶠ t in nhds t₀, (R t).natDegree ≤ e)
    (hdQ_deg : dQ.natDegree ≤ d)
    (hdR_deg : dR.natDegree ≤ e)
    (hQ_deriv : ∀ i, HasDerivAt (fun t ↦ (Q t).coeff i) (dQ.coeff i) t₀)
    (hR_deriv : ∀ j, HasDerivAt (fun t ↦ (R t).coeff j) (dR.coeff j) t₀) :
    HasDerivAt (fun t ↦ ∫ x in s, (Q t).eval x * (R t).eval x * w t x)
      ((∫ x in s, dQ.eval x * (R t₀).eval x * w t₀ x) +
        (∫ x in s, (Q t₀).eval x * dR.eval x * w t₀ x) +
        (∫ x in s, (Q t₀).eval x * (R t₀).eval x * w' x)) t₀ := by
  have heq : (fun t ↦ ∫ x in s, (Q t).eval x * (R t).eval x * w t x) =ᶠ[nhds t₀]
      fun t ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (Q t).coeff i * (R t).coeff j * ∫ x in s, x ^ (i + j) * w t x := by
    filter_upwards [hW.integrable_moments, hQ_deg, hR_deg] with t hInt hQd hRe
    exact integral_eval_mul_eval_eq_double_sum hInt hQd hRe
  have hsum_deriv : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (Q t).coeff i * (R t).coeff j * ∫ x in s, x ^ (i + j) * w t x)
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        ((dQ.coeff i * (R t₀).coeff j + (Q t₀).coeff i * dR.coeff j) *
            (∫ x in s, x ^ (i + j) * w t₀ x) +
          (Q t₀).coeff i * (R t₀).coeff j * (∫ x in s, x ^ (i + j) * w' x))) t₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hmul := (hQ_deriv i).fun_mul (hR_deriv j)
    exact hmul.fun_mul (hW.hasDerivAt_moment (i + j))
  have hInt0 : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w t₀ x) s :=
    hW.integrable_moments.self_of_nhds
  have hQ0 : (Q t₀).natDegree ≤ d := hQ_deg.self_of_nhds
  have hR0 : (R t₀).natDegree ≤ e := hR_deg.self_of_nhds
  have hval :
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        ((dQ.coeff i * (R t₀).coeff j + (Q t₀).coeff i * dR.coeff j) *
            (∫ x in s, x ^ (i + j) * w t₀ x) +
          (Q t₀).coeff i * (R t₀).coeff j * (∫ x in s, x ^ (i + j) * w' x))) =
      (∫ x in s, dQ.eval x * (R t₀).eval x * w t₀ x) +
        (∫ x in s, (Q t₀).eval x * dR.eval x * w t₀ x) +
        (∫ x in s, (Q t₀).eval x * (R t₀).eval x * w' x) := by
    rw [integral_eval_mul_eval_eq_double_sum hInt0 hdQ_deg hR0,
      integral_eval_mul_eval_eq_double_sum hInt0 hQ0 hdR_deg,
      integral_eval_mul_eval_eq_double_sum hW.integrable_deriv_moments hQ0 hR0]
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hval] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq heq

private lemma exists_hasDerivAt_gramSchmidt (n : ℕ) :
    ∃ dP : ℝ[X],
      (n = 0 → dP = 0) ∧
      (1 ≤ n → dP.natDegree < n) ∧
      ∀ k, HasDerivAt (fun t ↦ (gramSchmidtMonicPoly s (w t) n).coeff k) (dP.coeff k) t₀ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨0, fun _ ↦ rfl, fun h ↦ by omega, fun k ↦ ?_⟩
      simp_rw [gramSchmidtMonicPoly_zero, coeff_zero]
      exact hasDerivAt_const t₀ ((1 : ℝ[X]).coeff k)
    | succ m =>
      have hGS0 := hW.isMonicOrthogonalOn_gramSchmidt_at
      have hcoeff_j : ∀ j < m + 1, ∃ dP : ℝ[X],
          dP.natDegree ≤ j ∧
          ∀ k, HasDerivAt (fun t ↦ (gramSchmidtMonicPoly s (w t) j).coeff k) (dP.coeff k) t₀ := by
        intro j hj
        obtain ⟨dP, hd0, hdpos, hd⟩ := ih j hj
        refine ⟨dP, ?_, hd⟩
        cases j with
        | zero => simp [hd0 rfl]
        | succ r => exact le_of_lt (hdpos (Nat.succ_pos r))
      choose dPj hdPj_deg hdPj_deriv using hcoeff_j
      have hnum_deriv : ∀ j (hj : j < m + 1), ∃ a : ℝ,
          HasDerivAt
            (fun t ↦ ∫ x in s, x ^ (m + 1) * (gramSchmidtMonicPoly s (w t) j).eval x * w t x)
            a t₀ := by
        intro j hj
        have hX_deriv : ∀ i, HasDerivAt (fun _ : ℝ ↦ (X ^ (m + 1) : ℝ[X]).coeff i)
            ((0 : ℝ[X]).coeff i) t₀ := fun i ↦ by
          rw [coeff_zero]
          exact hasDerivAt_const t₀ _
        have hraw := hW.hasDerivAt_integral_eval_mul_eval
          (Q := fun _ ↦ X ^ (m + 1)) (R := fun t ↦ gramSchmidtMonicPoly s (w t) j)
          (dQ := 0) (dR := dPj j hj) (d := m + 1) (e := j)
          (Filter.Eventually.of_forall fun _ ↦ by simp)
          (Filter.Eventually.of_forall fun t ↦ le_of_eq (gramSchmidtMonicPoly_natDegree s (w t) j))
          (by simp) (hdPj_deg j hj) hX_deriv (hdPj_deriv j hj)
        have hfun :
            (fun t ↦ ∫ x in s, x ^ (m + 1) * (gramSchmidtMonicPoly s (w t) j).eval x * w t x) =
            fun t ↦ ∫ x in s, (X ^ (m + 1) : ℝ[X]).eval x *
              (gramSchmidtMonicPoly s (w t) j).eval x * w t x := by
          ext t
          congr 1
          ext x
          simp only [eval_pow, eval_X]
        exact ⟨_, hfun.symm ▸ hraw⟩
      have hden_deriv : ∀ j (hj : j < m + 1), ∃ b : ℝ,
          HasDerivAt (fun t ↦ ∫ x in s, ((gramSchmidtMonicPoly s (w t) j).eval x) ^ 2 * w t x)
            b t₀ := by
        intro j hj
        have hraw := hW.hasDerivAt_integral_eval_mul_eval
          (Q := fun t ↦ gramSchmidtMonicPoly s (w t) j)
          (R := fun t ↦ gramSchmidtMonicPoly s (w t) j)
          (dQ := dPj j hj) (dR := dPj j hj) (d := j) (e := j)
          (Filter.Eventually.of_forall fun t ↦ le_of_eq (gramSchmidtMonicPoly_natDegree s (w t) j))
          (Filter.Eventually.of_forall fun t ↦ le_of_eq (gramSchmidtMonicPoly_natDegree s (w t) j))
          (hdPj_deg j hj) (hdPj_deg j hj) (hdPj_deriv j hj) (hdPj_deriv j hj)
        have hfun : (fun t ↦ ∫ x in s, ((gramSchmidtMonicPoly s (w t) j).eval x) ^ 2 * w t x) =
            fun t ↦ ∫ x in s, (gramSchmidtMonicPoly s (w t) j).eval x *
              (gramSchmidtMonicPoly s (w t) j).eval x * w t x := by
          ext t
          congr 1
          ext x
          ring
        exact ⟨_, hfun.symm ▸ hraw⟩
      choose a ha using hnum_deriv
      choose b hb using hden_deriv
      let c : ℕ → ℝ → ℝ := fun j t ↦
        (∫ x in s, x ^ (m + 1) * (gramSchmidtMonicPoly s (w t) j).eval x * w t x) /
          (∫ x in s, ((gramSchmidtMonicPoly s (w t) j).eval x) ^ 2 * w t x)
      have hc_deriv : ∀ j (hj : j < m + 1), ∃ dc : ℝ, HasDerivAt (c j) dc t₀ := by
        intro j hj
        have hden0 : ∫ x in s, ((gramSchmidtMonicPoly s (w t₀) j).eval x) ^ 2 * w t₀ x ≠ 0 := by
          rw [← gramSchmidtNormSq_eq]
          exact hGS0.normSq_ne_zero j
        exact ⟨_, (ha j hj).fun_div (hb j hj) hden0⟩
      choose dc hdc using hc_deriv
      let dP : ℝ[X] := -∑ j ∈ (Finset.range (m + 1)).attach,
        (C (dc j.val (Finset.mem_range.mp j.property)) * gramSchmidtMonicPoly s (w t₀) j.val +
          C (c j.val t₀) * dPj j.val (Finset.mem_range.mp j.property))
      have hdP_deg : dP.natDegree < m + 1 := by
        rw [natDegree_neg]
        refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨Nat.succ_pos m, fun j _ ↦ ?_⟩
        have hj : j.val < m + 1 := Finset.mem_range.mp j.property
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
            (by rw [gramSchmidtMonicPoly_natDegree]; exact hj)
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (hdPj_deg j.val hj) hj)
      refine ⟨dP, fun h ↦ absurd h (Nat.succ_ne_zero m), fun _ ↦ hdP_deg, fun k ↦ ?_⟩
      have heq_coeff : (fun t ↦ (gramSchmidtMonicPoly s (w t) (m + 1)).coeff k) =
          fun t ↦ (X ^ (m + 1) : ℝ[X]).coeff k -
            ∑ j ∈ (Finset.range (m + 1)).attach,
              c j.val t * (gramSchmidtMonicPoly s (w t) j.val).coeff k := by
        ext t
        rw [gramSchmidtMonicPoly_eq, coeff_sub]
        congr 1
        rw [← Finset.sum_attach (Finset.range (m + 1)), ← lcoeff_apply, map_sum]
        simp only [lcoeff_apply, coeff_C_mul, c]
      rw [heq_coeff]
      have hd_sub : HasDerivAt
          (fun t ↦ (X ^ (m + 1) : ℝ[X]).coeff k -
            ∑ j ∈ (Finset.range (m + 1)).attach,
              c j.val t * (gramSchmidtMonicPoly s (w t) j.val).coeff k)
          (0 - ∑ j ∈ (Finset.range (m + 1)).attach,
            (dc j.val (Finset.mem_range.mp j.property) * (gramSchmidtMonicPoly s
                (w t₀) j.val).coeff k +
              c j.val t₀ * (dPj j.val (Finset.mem_range.mp j.property)).coeff k)) t₀ := by
        refine (hasDerivAt_const t₀ _).fun_sub (HasDerivAt.fun_sum fun j _ ↦ ?_)
        exact (hdc j.val (Finset.mem_range.mp j.property)).fun_mul
          (hdPj_deriv j.val (Finset.mem_range.mp j.property) k)
      have hdP_coeff : dP.coeff k =
          0 - ∑ j ∈ (Finset.range (m + 1)).attach,
            (dc j.val (Finset.mem_range.mp j.property) * (gramSchmidtMonicPoly s
                (w t₀) j.val).coeff k +
              c j.val t₀ * (dPj j.val (Finset.mem_range.mp j.property)).coeff k) := by
        simp [dP]
      rwa [← hdP_coeff] at hd_sub

end Helpers

/-! ### Parameter derivatives for arbitrary monic orthogonal polynomial families -/

/-- At `n = 0`, the subleading coefficient `subleadingCoeff (P t) 0` is identically `0` and has
parameter derivative `0`. -/
theorem hasDerivAt_subleadingCoeff_zero (P : ℝ → ℕ → ℝ[X]) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ subleadingCoeff (P t) 0) 0 t₀ := by
  simp_rw [subleadingCoeff_zero]
  exact hasDerivAt_const t₀ 0

/-- Parameter derivative of `β_0(t) = 0`. -/
theorem hasDerivAt_monicRecBeta_zero (h : ℝ → ℕ → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ monicRecBeta (h t) 0) 0 t₀ := by
  simp_rw [monicRecBeta_zero]
  exact hasDerivAt_const t₀ 0

section General

variable {s : Set ℝ} {w : ℝ → ℝ → ℝ} {w' : ℝ → ℝ} {t₀ : ℝ}
  {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
  (hW : HasWeightParamDeriv s w w' t₀)
  (hO : ∀ᶠ t in nhds t₀, IsMonicOrthogonalOn s (w t) (P t) (h t))

include hW hO

/-- Near `t₀`, any monic orthogonal polynomial family `(P t, h t)` agrees identically with the
Gram--Schmidt family `(gramSchmidtMonicPoly s (w t), gramSchmidtNormSq s (w t))`. -/
theorem eventuallyEq_gramSchmidt :
    ∀ᶠ t in nhds t₀,
      P t = gramSchmidtMonicPoly s (w t) ∧ h t = gramSchmidtNormSq s (w t) := by
  filter_upwards [hO, hW.eventually_isMonicOrthogonalOn_gramSchmidt] with t hOt hGSt
  exact hOt.eq_of_isMonicOrthogonalOn hGSt

/-- Every monic orthogonal polynomial `P t n` is coefficientwise differentiable at `t₀`, with a
derivative polynomial `dP` satisfying `dP = 0` for `n = 0` and `dP.natDegree < n` for `1 ≤ n`. -/
theorem exists_hasDerivAt_poly (n : ℕ) :
    ∃ dP : ℝ[X],
      (n = 0 → dP = 0) ∧
      (1 ≤ n → dP.natDegree < n) ∧
      ∀ k, HasDerivAt (fun t ↦ (P t n).coeff k) (dP.coeff k) t₀ := by
  obtain ⟨dP, hd0, hdpos, hd⟩ := hW.exists_hasDerivAt_gramSchmidt n
  refine ⟨dP, hd0, hdpos, fun k ↦ ?_⟩
  refine (hd k).congr_of_eventuallyEq ?_
  filter_upwards [hW.eventuallyEq_gramSchmidt hO] with t ht
  rw [ht.1]

/-- Each polynomial coefficient `t ↦ (P t n).coeff k` has a derivative at `t₀`. -/
theorem hasDerivAt_polyCoeff (n k : ℕ) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ (P t n).coeff k) d t₀ := by
  obtain ⟨dP, _, _, hd⟩ := hW.exists_hasDerivAt_poly hO n
  exact ⟨dP.coeff k, hd k⟩

/-- Pointwise evaluation `t ↦ (P t n).eval x` has a derivative at `t₀` for every `n : ℕ` and
`x : ℝ`, given by evaluating the coefficientwise derivative polynomial at `x`. -/
theorem hasDerivAt_polyEval (n : ℕ) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ (P t n).eval x) d t₀ := by
  obtain ⟨dP, _, _, hd⟩ := hW.exists_hasDerivAt_poly hO n
  refine ⟨∑ k ∈ Finset.range (n + 1), dP.coeff k * x ^ k, ?_⟩
  have heq : (fun t ↦ (P t n).eval x) =ᶠ[nhds t₀]
      fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t n).coeff k * x ^ k := by
    filter_upwards [hO] with t hOt
    exact (P t n).eval_eq_sum_range' (by rw [hOt.natDegree n]; exact Nat.lt_succ_self n) x
  have hsum : HasDerivAt (fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t n).coeff k * x ^ k)
      (∑ k ∈ Finset.range (n + 1), dP.coeff k * x ^ k) t₀ :=
    HasDerivAt.fun_sum fun k _ ↦ (hd k).mul_const (x ^ k)
  exact hsum.congr_of_eventuallyEq heq

/-- Parameter derivative of the squared norm `h_n(t)`:
`d/dt h_n(t)|_{t=t₀} = ∫ x in s, (P_n(x; t₀))^2 * w'(x)`. -/
theorem hasDerivAt_normSq (n : ℕ) :
    HasDerivAt (fun t ↦ h t n) (∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) t₀ := by
  obtain ⟨dP, hd0, hdpos, hd⟩ := hW.exists_hasDerivAt_poly hO n
  have hO0 : IsMonicOrthogonalOn s (w t₀) (P t₀) (h t₀) := hO.self_of_nhds
  have hdP_deg : dP.natDegree ≤ n := by
    cases n with
    | zero => simp [hd0 rfl]
    | succ m => exact le_of_lt (hdpos (Nat.succ_pos m))
  have hdP_lt : dP = 0 ∨ dP.natDegree < n := by
    cases n with
    | zero => exact Or.inl (hd0 rfl)
    | succ m => exact Or.inr (hdpos (Nat.succ_pos m))
  have hdeg_ev : ∀ᶠ t in nhds t₀, (P t n).natDegree ≤ n := by
    filter_upwards [hO] with t hOt
    exact le_of_eq (hOt.natDegree n)
  have hraw := hW.hasDerivAt_integral_eval_mul_eval
    (Q := fun t ↦ P t n) (R := fun t ↦ P t n)
    (dQ := dP) (dR := dP) (d := n) (e := n)
    hdeg_ev hdeg_ev hdP_deg hdP_deg hd hd
  have hzero1 : ∫ x in s, dP.eval x * (P t₀ n).eval x * w t₀ x = 0 :=
    hO0.integral_eval_mul_eq_zero_of_natDegree_lt hdP_lt
  have hzero2 : ∫ x in s, (P t₀ n).eval x * dP.eval x * w t₀ x = 0 := by
    have hcomm : (fun x ↦ (P t₀ n).eval x * dP.eval x * w t₀ x) =
        fun x ↦ dP.eval x * (P t₀ n).eval x * w t₀ x := by
      ext x; ring
    rw [hcomm]
    exact hzero1
  have hsq : (fun x ↦ (P t₀ n).eval x * (P t₀ n).eval x * w' x) =
      fun x ↦ ((P t₀ n).eval x) ^ 2 * w' x := by
    ext x; ring
  rw [hzero1, hzero2, zero_add, zero_add, hsq] at hraw
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [hO] with t hOt
  have heq : (fun x ↦ (P t n).eval x * (P t n).eval x * w t x) =
      fun x ↦ ((P t n).eval x) ^ 2 * w t x := by
    ext x; ring
  rw [heq, hOt.integral_sq_eq n]

/-- Derivative formula `deriv (fun t ↦ h t n) t₀ = ∫ x in s, (P_n(x; t₀))^2 * w'(x)`. -/
theorem deriv_normSq (n : ℕ) :
    deriv (fun t ↦ h t n) t₀ = ∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x :=
  (hW.hasDerivAt_normSq hO n).deriv

/-- Logarithmic parameter derivative of the squared norm `h_n(t)`:
`d/dt log(h_n(t))|_{t=t₀} = (∫ x in s, (P_n(x; t₀))^2 * w'(x)) / h_n(t₀)`. -/
theorem hasDerivAt_log_normSq (n : ℕ) :
    HasDerivAt (fun t ↦ Real.log (h t n))
      ((∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) / h t₀ n) t₀ :=
  (hW.hasDerivAt_normSq hO n).log (hO.self_of_nhds.normSq_ne_zero n)

/-- Derivative formula
`deriv (fun t ↦ Real.log (h t n)) t₀ = (∫ x in s, (P_n(x; t₀))^2 * w'(x)) / h_n(t₀)`. -/
theorem deriv_log_normSq (n : ℕ) :
    deriv (fun t ↦ Real.log (h t n)) t₀ =
      (∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) / h t₀ n :=
  (hW.hasDerivAt_log_normSq hO n).deriv

/-- Parameter derivative of the subleading coefficient `p₁(n; t)` for `1 ≤ n`:
`d/dt p₁(n; t)|_{t=t₀} = -(∫ x in s, P_n(x; t₀) P_{n-1}(x; t₀) w'(x)) / h_{n-1}(t₀)`. -/
theorem hasDerivAt_subleadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ subleadingCoeff (P t) n)
      (-(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) t₀ := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    rw [Nat.add_sub_cancel]
    obtain ⟨dP1, _, hdP1_pos, hdP1⟩ := hW.exists_hasDerivAt_poly hO (m + 1)
    obtain ⟨dP0, hdP0_zero, hdP0_pos, hdP0⟩ := hW.exists_hasDerivAt_poly hO m
    have hO0 : IsMonicOrthogonalOn s (w t₀) (P t₀) (h t₀) := hO.self_of_nhds
    have hdP1_lt : dP1.natDegree < m + 1 := hdP1_pos (Nat.succ_pos m)
    have hdP1_le : dP1.natDegree ≤ m := Nat.lt_succ_iff.mp hdP1_lt
    have hdP0_le : dP0.natDegree ≤ m := by
      cases m with
      | zero => simp [hdP0_zero rfl]
      | succ r => exact le_of_lt (hdP0_pos (Nat.succ_pos r))
    have hdP0_lt : dP0 = 0 ∨ dP0.natDegree < m + 1 := by
      cases m with
      | zero => exact Or.inl (hdP0_zero rfl)
      | succ r => exact Or.inr (lt_trans (hdP0_pos (Nat.succ_pos r)) (Nat.lt_succ_self _))
    have hraw := hW.hasDerivAt_integral_eval_mul_eval
      (Q := fun t ↦ P t (m + 1)) (R := fun t ↦ P t m)
      (dQ := dP1) (dR := dP0) (d := m + 1) (e := m)
      (by filter_upwards [hO] with t hOt; exact le_of_eq (hOt.natDegree (m + 1)))
      (by filter_upwards [hO] with t hOt; exact le_of_eq (hOt.natDegree m))
      (le_of_lt hdP1_lt) hdP0_le hdP1 hdP0
    have hzero_const : HasDerivAt
        (fun t ↦ ∫ x in s, (P t (m + 1)).eval x * (P t m).eval x * w t x) 0 t₀ := by
      refine (hasDerivAt_const t₀ 0).congr_of_eventuallyEq ?_
      filter_upwards [hO] with t hOt
      exact hOt.integral_mul_eq_zero (Nat.succ_ne_self m)
    have hsum_zero :
        (∫ x in s, dP1.eval x * (P t₀ m).eval x * w t₀ x) +
          (∫ x in s, (P t₀ (m + 1)).eval x * dP0.eval x * w t₀ x) +
          (∫ x in s, (P t₀ (m + 1)).eval x * (P t₀ m).eval x * w' x) = 0 :=
      hraw.unique hzero_const
    have hterm2 : ∫ x in s, (P t₀ (m + 1)).eval x * dP0.eval x * w t₀ x = 0 := by
      have hcomm : (fun x ↦ (P t₀ (m + 1)).eval x * dP0.eval x * w t₀ x) =
          fun x ↦ dP0.eval x * (P t₀ (m + 1)).eval x * w t₀ x := by
        ext x; ring
      rw [hcomm]
      exact hO0.integral_eval_mul_eq_zero_of_natDegree_lt hdP0_lt
    have hterm1 : ∫ x in s, dP1.eval x * (P t₀ m).eval x * w t₀ x =
        dP1.coeff m * h t₀ m := by
      let R : ℝ[X] := dP1 - C (dP1.coeff m) * P t₀ m
      have hR : R = 0 ∨ R.natDegree < m := by
        by_cases hR0 : R = 0
        · exact Or.inl hR0
        · refine Or.inr ?_
          have hcoeff_ge : ∀ k, m ≤ k → R.coeff k = 0 := by
            intro k hk
            simp only [R, coeff_sub, coeff_C_mul]
            rcases eq_or_lt_of_le hk with rfl | hlt
            · have hPm1 : (P t₀ m).coeff m = 1 := by
                have h1 := (hO0.monic m).coeff_natDegree
                rwa [hO0.natDegree m] at h1
              simp [hPm1]
            · have hd1 : dP1.coeff k = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP1_le hlt)
              have hPm0 : (P t₀ m).coeff k = 0 :=
                coeff_eq_zero_of_natDegree_lt (by rw [hO0.natDegree m]; exact hlt)
              simp [hd1, hPm0]
          by_contra hle
          push Not at hle
          have hlc : R.leadingCoeff = 0 := by
            rw [leadingCoeff]
            exact hcoeff_ge _ hle
          exact (leadingCoeff_ne_zero.mpr hR0) hlc
      have hR_int : ∫ x in s, R.eval x * (P t₀ m).eval x * w t₀ x = 0 :=
        hO0.integral_eval_mul_eq_zero_of_natDegree_lt hR
      have hfun : (fun x ↦ R.eval x * (P t₀ m).eval x * w t₀ x) =
          fun x ↦ dP1.eval x * (P t₀ m).eval x * w t₀ x -
            dP1.coeff m * (((P t₀ m).eval x) ^ 2 * w t₀ x) := by
        ext x
        simp only [R, eval_sub, eval_mul, eval_C]
        ring
      rw [hfun, MeasureTheory.integral_sub] at hR_int
      · rw [MeasureTheory.integral_const_mul, hO0.integral_sq_eq m] at hR_int
        linarith
      · exact hO0.integrableOn_eval_mul_eval_mul_weight dP1 (P t₀ m)
      · have hsq : (fun x ↦ dP1.coeff m * (((P t₀ m).eval x) ^ 2 * w t₀ x)) =
            fun x ↦ dP1.coeff m * ((P t₀ m).eval x * (P t₀ m).eval x * w t₀ x) := by
          ext x; ring
        rw [hsq]
        exact (hO0.integrable m m).const_mul (dP1.coeff m)
    have hval : dP1.coeff m =
        -(∫ x in s, (P t₀ (m + 1)).eval x * (P t₀ m).eval x * w' x) / h t₀ m := by
      rw [hterm1, hterm2, add_zero] at hsum_zero
      have hm0 : h t₀ m ≠ 0 := hO0.normSq_ne_zero m
      rw [eq_div_iff hm0]
      linarith
    have hd_sub : HasDerivAt (fun t ↦ subleadingCoeff (P t) (m + 1)) (dP1.coeff m) t₀ := by
      simp_rw [subleadingCoeff_succ]
      exact hdP1 m
    rwa [hval] at hd_sub

/-- Unified parameter derivative of the subleading coefficient `p₁(n; t)` for all `n : ℕ`. -/
theorem hasDerivAt_subleadingCoeff_all (n : ℕ) :
    HasDerivAt (fun t ↦ subleadingCoeff (P t) n)
      (if n = 0 then 0
        else -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) t₀ := by
  cases n with
  | zero => simpa using hasDerivAt_subleadingCoeff_zero P t₀
  | succ m => simpa using hW.hasDerivAt_subleadingCoeff hO (Nat.succ_pos m)

/-- Derivative formula for `subleadingCoeff (P t) n` at `t₀` when `1 ≤ n`. -/
theorem deriv_subleadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    deriv (fun t ↦ subleadingCoeff (P t) n) t₀ =
      -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1) :=
  (hW.hasDerivAt_subleadingCoeff hO hn).deriv

/-- Logarithmic parameter derivative of the off-diagonal recurrence coefficient `β_n(t)` for
`1 ≤ n`:
`d/dt log(β_n(t))|_{t=t₀} = h_n'(t₀)/h_n(t₀) - h_{n-1}'(t₀)/h_{n-1}(t₀)`. -/
theorem hasDerivAt_log_monicRecBeta {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ Real.log (monicRecBeta (h t) n))
      ((∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) / h t₀ n -
        (∫ x in s, ((P t₀ (n - 1)).eval x) ^ 2 * w' x) / h t₀ (n - 1)) t₀ := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hsub := (hW.hasDerivAt_log_normSq hO n).fun_sub (hW.hasDerivAt_log_normSq hO (n - 1))
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [hO] with t hOt
  rw [monicRecBeta_def, ite_eq_right hn0,
    Real.log_div (hOt.normSq_ne_zero n) (hOt.normSq_ne_zero (n - 1))]

/-- Parameter derivative of the off-diagonal recurrence coefficient `β_n(t)` for `1 ≤ n`:
`d/dt β_n(t)|_{t=t₀} = β_n(t₀) * (h_n'(t₀)/h_n(t₀) - h_{n-1}'(t₀)/h_{n-1}(t₀))`. -/
theorem hasDerivAt_monicRecBeta {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ monicRecBeta (h t) n)
      (monicRecBeta (h t₀) n *
        ((∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) / h t₀ n -
          (∫ x in s, ((P t₀ (n - 1)).eval x) ^ 2 * w' x) / h t₀ (n - 1))) t₀ := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hO0 : IsMonicOrthogonalOn s (w t₀) (P t₀) (h t₀) := hO.self_of_nhds
  have hlog := hW.hasDerivAt_log_monicRecBeta hO hn
  have hexp := hlog.exp
  have hpos0 : 0 < monicRecBeta (h t₀) n := monicRecBeta_pos hO0.normSq_pos hn0
  rw [Real.exp_log hpos0] at hexp
  have heq : (fun t ↦ monicRecBeta (h t) n) =ᶠ[nhds t₀]
      fun t ↦ Real.exp (Real.log (monicRecBeta (h t) n)) := by
    filter_upwards [hO] with t hOt
    exact (Real.exp_log (monicRecBeta_pos hOt.normSq_pos hn0)).symm
  exact hexp.congr_of_eventuallyEq heq

/-- Derivative formula for `monicRecBeta (h t) n` at `t₀` when `1 ≤ n`. -/
theorem deriv_monicRecBeta {n : ℕ} (hn : 1 ≤ n) :
    deriv (fun t ↦ monicRecBeta (h t) n) t₀ =
      monicRecBeta (h t₀) n *
        ((∫ x in s, ((P t₀ n).eval x) ^ 2 * w' x) / h t₀ n -
          (∫ x in s, ((P t₀ (n - 1)).eval x) ^ 2 * w' x) / h t₀ (n - 1)) :=
  (hW.hasDerivAt_monicRecBeta hO hn).deriv

/-- Parameter derivative of the diagonal recurrence coefficient `α_n(t)` for every `n : ℕ`:
`d/dt α_n(t)|_{t=t₀} = p₁(n)'(t₀) - p₁(n + 1)'(t₀)`. -/
theorem hasDerivAt_monicRecAlpha (n : ℕ) :
    HasDerivAt (fun t ↦ monicRecAlpha s (w t) (P t) (h t) n)
      ((if n = 0 then 0
        else -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) +
        (∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n) t₀ := by
  have h1 := hW.hasDerivAt_subleadingCoeff_all hO n
  have h2 := hW.hasDerivAt_subleadingCoeff hO (n := n + 1) (Nat.le_add_left 1 n)
  rw [Nat.add_sub_cancel] at h2
  have hsub := h1.fun_sub h2
  have hsimp :
      (if n = 0 then 0
        else -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) -
        -(∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n =
      (if n = 0 then 0
        else -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) +
        (∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n := by
    ring
  rw [hsimp] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [hO] with t hOt
  exact hOt.monicRecAlpha_eq_subleadingCoeff_sub n

/-- Derivative formula for `monicRecAlpha s (w t) (P t) (h t) n` at `t₀`. -/
theorem deriv_monicRecAlpha (n : ℕ) :
    deriv (fun t ↦ monicRecAlpha s (w t) (P t) (h t) n) t₀ =
      (if n = 0 then 0
        else -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) +
        (∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n :=
  (hW.hasDerivAt_monicRecAlpha hO n).deriv

/-- Parameter derivative of `α_0(t)`:
`d/dt α_0(t)|_{t=t₀} = (∫ x in s, P_1(x; t₀) P_0(x; t₀) w'(x)) / h_0(t₀)`. -/
theorem hasDerivAt_monicRecAlpha_zero :
    HasDerivAt (fun t ↦ monicRecAlpha s (w t) (P t) (h t) 0)
      ((∫ x in s, (P t₀ 1).eval x * (P t₀ 0).eval x * w' x) / h t₀ 0) t₀ := by
  simpa using hW.hasDerivAt_monicRecAlpha hO 0

/-- Parameter derivative of `α_n(t)` for `1 ≤ n`:
`d/dt α_n(t)|_{t=t₀} = (∫ P_{n+1} P_n w') / h_n - (∫ P_n P_{n-1} w') / h_{n-1}`. -/
theorem hasDerivAt_monicRecAlpha_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ monicRecAlpha s (w t) (P t) (h t) n)
      ((∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n -
        (∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1)) t₀ := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hα := hW.hasDerivAt_monicRecAlpha hO n
  rw [ite_eq_right hn0] at hα
  have hring :
      -(∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1) +
        (∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n =
      (∫ x in s, (P t₀ (n + 1)).eval x * (P t₀ n).eval x * w' x) / h t₀ n -
        (∫ x in s, (P t₀ n).eval x * (P t₀ (n - 1)).eval x * w' x) / h t₀ (n - 1) := by
    ring
  rwa [hring] at hα

end General

/-! ### Convenience corollaries for the Gram--Schmidt family -/

section GramSchmidt

variable {s : Set ℝ} {w : ℝ → ℝ → ℝ} {w' : ℝ → ℝ} {t₀ : ℝ}
  (hW : HasWeightParamDeriv s w w' t₀)

include hW

/-- Parameter derivative of the Gram--Schmidt squared norm `gramSchmidtNormSq s (w t) n`. -/
theorem hasDerivAt_gramSchmidtNormSq (n : ℕ) :
    HasDerivAt (fun t ↦ gramSchmidtNormSq s (w t) n)
      (∫ x in s, ((gramSchmidtMonicPoly s (w t₀) n).eval x) ^ 2 * w' x) t₀ :=
  hW.hasDerivAt_normSq hW.eventually_isMonicOrthogonalOn_gramSchmidt n

/-- Parameter derivative of the Gram--Schmidt off-diagonal recurrence coefficient
`monicRecBeta (gramSchmidtNormSq s (w t)) n` for `1 ≤ n`. -/
theorem hasDerivAt_gramSchmidt_monicRecBeta {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ monicRecBeta (gramSchmidtNormSq s (w t)) n)
      (monicRecBeta (gramSchmidtNormSq s (w t₀)) n *
        ((∫ x in s, ((gramSchmidtMonicPoly s (w t₀) n).eval x) ^ 2 * w' x) /
            gramSchmidtNormSq s (w t₀) n -
          (∫ x in s, ((gramSchmidtMonicPoly s (w t₀) (n - 1)).eval x) ^ 2 * w' x) /
            gramSchmidtNormSq s (w t₀) (n - 1))) t₀ :=
  hW.hasDerivAt_monicRecBeta hW.eventually_isMonicOrthogonalOn_gramSchmidt hn

/-- Parameter derivative of the Gram--Schmidt diagonal recurrence coefficient. -/
theorem hasDerivAt_gramSchmidt_monicRecAlpha (n : ℕ) :
    HasDerivAt
      (fun t ↦ monicRecAlpha s (w t)
        (gramSchmidtMonicPoly s (w t)) (gramSchmidtNormSq s (w t)) n)
      ((if n = 0 then 0
        else -(∫ x in s, (gramSchmidtMonicPoly s (w t₀) n).eval x *
          (gramSchmidtMonicPoly s (w t₀) (n - 1)).eval x * w' x) /
          gramSchmidtNormSq s (w t₀) (n - 1)) +
        (∫ x in s, (gramSchmidtMonicPoly s (w t₀) (n + 1)).eval x *
          (gramSchmidtMonicPoly s (w t₀) n).eval x * w' x) /
          gramSchmidtNormSq s (w t₀) n) t₀ :=
  hW.hasDerivAt_monicRecAlpha hW.eventually_isMonicOrthogonalOn_gramSchmidt n

end GramSchmidt

end HasWeightParamDeriv

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness for `HasWeightParamDeriv`: on `Set.Ioo (0 : ℝ) 1`, the
exponentially scaled weight `w t x = Real.exp t` has parameter derivative `w' x = Real.exp t₀`
at every `t₀ : ℝ`. -/
theorem hasWeightParamDeriv_Ioo_zero_one_exp (t₀ : ℝ) :
    HasWeightParamDeriv (Set.Ioo (0 : ℝ) 1) (fun t _ ↦ Real.exp t) (fun _ ↦ Real.exp t₀) t₀ := by
  have hint_exp : ∀ (c : ℝ) (k : ℕ),
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp c) (Set.Ioo (0 : ℝ) 1) := by
    intro c k
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * Real.exp c) :=
      (continuous_pow k).mul continuous_const
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  refine
    { integrable_moments := Filter.Eventually.of_forall fun t k ↦ hint_exp t k
      pos_sq := Filter.Eventually.of_forall fun t Q hQ ↦ ?_
      integrable_deriv_moments := hint_exp t₀
      hasDerivAt_moment := fun k ↦ ?_ }
  · have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := by
      intro heval
      apply hx₀_not_root
      simp [Multiset.mem_toFinset, mem_roots hQ, heval]
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * Real.exp t :=
      mul_pos (sq_pos_of_ne_zero hx₀_ne) (Real.exp_pos t)
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp t) :=
      (Q.continuous.pow 2).mul continuous_const
    have hint_pos : 0 < ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 * Real.exp t :=
      intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x _ ↦ by positivity) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pos
    exact hint_pos
  · have hfun : (fun t ↦ ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * Real.exp t) =
        fun t ↦ (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k) * Real.exp t := by
      ext t
      exact MeasureTheory.integral_mul_const (Real.exp t) _
    rw [hfun, MeasureTheory.integral_mul_const (Real.exp t₀) _]
    exact (Real.hasDerivAt_exp t₀).const_mul (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k)

/-- Negative non-vacuity witness for `HasWeightParamDeriv`: the identically zero weight on
`Set.Ioo (0 : ℝ) 1` does not satisfy `HasWeightParamDeriv` at `t₀ = 0`. -/
theorem not_hasWeightParamDeriv_zero_weight :
    ¬ HasWeightParamDeriv (Set.Ioo (0 : ℝ) 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 := by
  intro hW
  have hpos := hW.pos_sq.self_of_nhds (1 : ℝ[X]) one_ne_zero
  simp at hpos

end Polynomial

end
