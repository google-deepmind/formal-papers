module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Formal Antiderivatives, Nodal Derivative Polynomials, and the Critical Increment Map

Develops the algebraic and analytic foundation for prescribing the critical values of real
polynomials (Chandler Davis's Critical Values Theorem):

1. **Strict local extrema predicates (`PaperLib.Filter`)**: `PaperLib.Filter.IsStrictLocalMin`,
   `PaperLib.Filter.IsStrictLocalMax`, and `PaperLib.Filter.IsStrictLocalExtr` on topological
   spaces, complementing Mathlib's `IsLocalMin`, `IsLocalMax`, and `IsLocalExtr`.
2. **Formal polynomial antiderivative**: `PaperLib.Polynomial.polyIntegral : ℝ[X] →ₗ[ℝ] ℝ[X]`
   anchored at `0`, with monomial/constant/power evaluation, `(polyIntegral q).derivative = q`,
   `(polyIntegral q).eval 0 = 0`, degree and leading-coefficient formulas, analytic `HasDerivAt`,
   and the Fundamental Theorem of Calculus `eval_sub_eval_polyIntegral_eq_integral`.
3. **Nodal derivative, Lagrange factors, and monic antiderivative**:
   `PaperLib.Polynomial.nodalDerivPoly`, `PaperLib.Polynomial.nodalLagrangePoly`, and
   `PaperLib.Polynomial.nodalAntideriv`, including the product-rule derivative identity
   `derivative_nodalDerivPoly`, zero-sum nodal integrals, the Lagrange basis spanning theorem
   `exists_eq_sum_C_mul_nodalLagrangePoly`, joint smoothness `contDiff_eval_nodalAntideriv`, the
   exact coordinate perturbation identity `nodalDerivPoly_add`, and the joint Fréchet derivative
   `hasFDerivAt_eval_nodalAntideriv`.
4. **Sign alternation, monotonicity, local extrema, and asymptotics**: for strictly increasing
   nodes `StrictMono y`, strict alternating signs of `nodalDerivPoly y`, strict monotonicity and
   antitonicity of `nodalAntideriv y` on `[y_i, y_{i + 1}]`, `(-∞, y_0]`, and `[y_m, ∞)`, strict
   local extrema at every node `y_k`, and limits as `t → ±∞`.
5. **Ordered positive chamber and critical increment map**:
   `PaperLib.Polynomial.OrderedPosChamber` and `PaperLib.Polynomial.criticalIncrement`, openness
   and nonemptiness of the chamber, smoothness and integral representation of `criticalIncrement`,
   strict positivity on the chamber, and explicit positive and negative benchmark witnesses.

## Main definitions

- `PaperLib.Filter.IsStrictLocalMin`, `PaperLib.Filter.IsStrictLocalMax`,
  `PaperLib.Filter.IsStrictLocalExtr`
- `PaperLib.Polynomial.polyIntegral`, `PaperLib.Polynomial.nodalDerivPoly`,
  `PaperLib.Polynomial.nodalLagrangePoly`, `PaperLib.Polynomial.nodalAntideriv`
- `PaperLib.Polynomial.OrderedPosChamber`, `PaperLib.Polynomial.consZeroCLM`,
  `PaperLib.Polynomial.criticalIncrement`

## Main results

- `PaperLib.Polynomial.derivative_polyIntegral`, `PaperLib.Polynomial.eval_zero_polyIntegral`,
  `PaperLib.Polynomial.hasDerivAt_eval_polyIntegral`,
  `PaperLib.Polynomial.eval_sub_eval_polyIntegral_eq_integral`,
  `PaperLib.Polynomial.natDegree_polyIntegral`, `PaperLib.Polynomial.leadingCoeff_polyIntegral`
- `PaperLib.Polynomial.derivative_nodalDerivPoly`,
  `PaperLib.Polynomial.sum_integral_eval_nodalLagrangePoly_eq_zero`,
  `PaperLib.Polynomial.exists_eq_sum_C_mul_nodalLagrangePoly`
- `PaperLib.Polynomial.monic_nodalAntideriv`, `PaperLib.Polynomial.natDegree_nodalAntideriv`,
  `PaperLib.Polynomial.contDiff_eval_nodalAntideriv`,
  `PaperLib.Polynomial.hasFDerivAt_eval_nodalAntideriv`
- `PaperLib.Polynomial.mul_eval_nodalDerivPoly_pos_of_mem_Ioo`,
  `PaperLib.Polynomial.strictMonoOn_mul_eval_nodalAntideriv_Icc`,
  `PaperLib.Polynomial.isStrictLocalExtr_eval_nodalAntideriv`,
  `PaperLib.Polynomial.tendsto_eval_nodalAntideriv_atTop`,
  `PaperLib.Polynomial.tendsto_mul_eval_nodalAntideriv_atBot`
- `PaperLib.Polynomial.isOpen_orderedPosChamber`, `PaperLib.Polynomial.nonempty_orderedPosChamber`,
  `PaperLib.Polynomial.contDiff_criticalIncrement`,
  `PaperLib.Polynomial.criticalIncrement_pos_of_mem_orderedPosChamber`

## References

- C. Davis, *Extrema of a polynomial*, Amer. Math. Monthly 64 (1957), 679–680.
- R. Thom, *L'équivalence d'une fonction différentiable et d'un polynome*, Topology 3 (1965),
  297–307, DOI: 10.1016/0040-9383(65)90079-0.
- A. F. Beardon, T. K. Carne, and T. W. Ng, *The Critical Values of a Polynomial*,
  Constructive Approximation 18 (2002), 343–354, DOI: 10.1007/s00365-002-0506-1.
* Álvaro Fernández Corral, Yahya Saleh, *Enhancing polynomial approximation of continuous
  functions by composition with homeomorphisms*, arXiv:2512.13740 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped ContDiff Topology

namespace PaperLib.Filter

open _root_.Filter

/-! ### Strict local extrema predicates -/

section StrictLocalExtr

variable {α β : Type*} [TopologicalSpace α]

/-- `IsStrictLocalMin f a` means that `f a < f x` for all `x ≠ a` in some neighborhood of `a`. -/
def IsStrictLocalMin [LT β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f a < f x

theorem isStrictLocalMin_def [LT β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝[≠] a, f a < f x) := by
  rfl

@[grind =]
theorem isStrictLocalMin_iff [LT β] {f : α → β} {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x :=
  eventually_nhdsWithin_iff

/-- `IsStrictLocalMax f a` means that `f x < f a` for all `x ≠ a` in some neighborhood of `a`. -/
def IsStrictLocalMax [LT β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f x < f a

theorem isStrictLocalMax_def [LT β] (f : α → β) (a : α) :
    IsStrictLocalMax f a = (∀ᶠ x in 𝓝[≠] a, f x < f a) := by
  rfl

@[grind =]
theorem isStrictLocalMax_iff [LT β] {f : α → β} {a : α} :
    IsStrictLocalMax f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f x < f a :=
  eventually_nhdsWithin_iff

/-- `IsStrictLocalExtr f a` means that `a` is either a strict local minimum or a strict local
maximum of `f`. -/
def IsStrictLocalExtr [LT β] (f : α → β) (a : α) : Prop :=
  IsStrictLocalMin f a ∨ IsStrictLocalMax f a

theorem isStrictLocalExtr_def [LT β] (f : α → β) (a : α) :
    IsStrictLocalExtr f a = (IsStrictLocalMin f a ∨ IsStrictLocalMax f a) := by
  rfl

@[simp, grind =]
theorem isStrictLocalExtr_iff [LT β] {f : α → β} {a : α} :
    IsStrictLocalExtr f a ↔ IsStrictLocalMin f a ∨ IsStrictLocalMax f a := by
  rfl

/-- Every strict local minimum is a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin [PartialOrder β] {f : α → β} {a : α}
    (h : IsStrictLocalMin f a) : IsLocalMin f a :=
  (isStrictLocalMin_iff.mp h).mono fun x hx ↦
    (eq_or_ne x a).elim (fun hxa ↦ hxa ▸ le_rfl) fun hxa ↦ (hx hxa).le

/-- Every strict local maximum is a local maximum (`IsLocalMax`). -/
theorem IsStrictLocalMax.isLocalMax [PartialOrder β] {f : α → β} {a : α}
    (h : IsStrictLocalMax f a) : IsLocalMax f a :=
  (isStrictLocalMax_iff.mp h).mono fun x hx ↦
    (eq_or_ne x a).elim (fun hxa ↦ hxa ▸ le_rfl) fun hxa ↦ (hx hxa).le

/-- Every strict local minimum is a strict local extremum. -/
theorem IsStrictLocalMin.isStrictLocalExtr [LT β] {f : α → β} {a : α}
    (h : IsStrictLocalMin f a) : IsStrictLocalExtr f a :=
  Or.inl h

/-- Every strict local maximum is a strict local extremum. -/
theorem IsStrictLocalMax.isStrictLocalExtr [LT β] {f : α → β} {a : α}
    (h : IsStrictLocalMax f a) : IsStrictLocalExtr f a :=
  Or.inr h

/-- Every strict local extremum is a local extremum (`IsLocalExtr`). -/
theorem IsStrictLocalExtr.isLocalExtr [PartialOrder β] {f : α → β} {a : α}
    (h : IsStrictLocalExtr f a) : IsLocalExtr f a :=
  h.elim (fun hmin ↦ hmin.isLocalMin.isExtrFilter) fun hmax ↦ hmax.isLocalMax.isExtrFilter

/-- Negating a function turns a strict local minimum into a strict local maximum. -/
theorem IsStrictLocalMin.neg {f : α → ℝ} {a : α} (h : IsStrictLocalMin f a) :
    IsStrictLocalMax (fun x ↦ -f x) a :=
  isStrictLocalMax_iff.mpr <| (isStrictLocalMin_iff.mp h).mono fun _ hx hne ↦ neg_lt_neg (hx hne)

/-- Negating a function turns a strict local maximum into a strict local minimum. -/
theorem IsStrictLocalMax.neg {f : α → ℝ} {a : α} (h : IsStrictLocalMax f a) :
    IsStrictLocalMin (fun x ↦ -f x) a :=
  isStrictLocalMin_iff.mpr <| (isStrictLocalMax_iff.mp h).mono fun _ hx hne ↦ neg_lt_neg (hx hne)

/-- Negating a function preserves strict local extrema. -/
theorem IsStrictLocalExtr.neg {f : α → ℝ} {a : α} (h : IsStrictLocalExtr f a) :
    IsStrictLocalExtr (fun x ↦ -f x) a :=
  h.elim (fun hmin ↦ hmin.neg.isStrictLocalExtr) fun hmax ↦ hmax.neg.isStrictLocalExtr

/-- Adding a constant preserves strict local extrema. -/
theorem IsStrictLocalExtr.add_const {f : α → ℝ} {a : α} (h : IsStrictLocalExtr f a) (c : ℝ) :
    IsStrictLocalExtr (fun x ↦ f x + c) a := by
  rcases h with hmin | hmax
  · exact Or.inl <| isStrictLocalMin_iff.mpr <|
      (isStrictLocalMin_iff.mp hmin).mono fun _ hx hne ↦ by linarith [hx hne]
  · exact Or.inr <| isStrictLocalMax_iff.mpr <|
      (isStrictLocalMax_iff.mp hmax).mono fun _ hx hne ↦ by linarith [hx hne]

end StrictLocalExtr

end PaperLib.Filter

namespace PaperLib.Polynomial

open _root_.Filter PaperLib.Filter _root_.Polynomial

/-! ### 1. Formal polynomial antiderivative `polyIntegral` -/

section PolyIntegral

/-- Formal polynomial antiderivative on `ℝ[X]` anchored at `0`, sending
`∑ a_n X^n` to `∑ (a_n / (n + 1)) X^{n + 1}`. -/
noncomputable def polyIntegral : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun q := q.sum fun n a ↦ monomial (n + 1) (a / ((n : ℝ) + 1))
  map_add' p q := by
    refine sum_add_index p q _ (fun n ↦ ?_) (fun n a b ↦ ?_)
    · rw [zero_div, monomial_zero_right]
    · rw [add_div, map_add]
  map_smul' c q := by
    rw [RingHom.id_apply, sum_smul_index q c _ (fun n ↦ by rw [zero_div, monomial_zero_right]),
      Polynomial.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only
    rw [mul_div_assoc, ← smul_eq_mul, ← smul_monomial]

theorem polyIntegral_def (q : ℝ[X]) :
    polyIntegral q = q.sum fun n a ↦ monomial (n + 1) (a / ((n : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem polyIntegral_monomial (n : ℕ) (a : ℝ) :
    polyIntegral (monomial n a) = monomial (n + 1) (a / ((n : ℝ) + 1)) := by
  rw [polyIntegral_def]
  exact sum_monomial_index a _ (by rw [zero_div, monomial_zero_right])

/-- Action of `polyIntegral` on a constant polynomial `C a`. -/
theorem polyIntegral_C (a : ℝ) : polyIntegral (C a) = C a * X := by
  rw [← monomial_zero_left, polyIntegral_monomial]
  simp [← C_mul_X_pow_eq_monomial]

/-- Action of `polyIntegral` on `X ^ n`. -/
theorem polyIntegral_X_pow (n : ℕ) :
    polyIntegral (X ^ n) = C (1 / ((n : ℝ) + 1)) * X ^ (n + 1) := by
  rw [← monomial_one_right_eq_X_pow, polyIntegral_monomial, C_mul_X_pow_eq_monomial]

/-- Action of `polyIntegral` on `X`. -/
theorem polyIntegral_X : polyIntegral X = C (1 / 2 : ℝ) * X ^ 2 := by
  simpa [one_add_one_eq_two] using polyIntegral_X_pow 1

/-- Left multiplication by a constant commutes with `polyIntegral`. -/
theorem polyIntegral_C_mul (c : ℝ) (q : ℝ[X]) :
    polyIntegral (C c * q) = C c * polyIntegral q := by
  simpa [smul_eq_C_mul] using polyIntegral.map_smul c q

@[simp, grind =]
theorem coeff_polyIntegral_zero (q : ℝ[X]) : (polyIntegral q).coeff 0 = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

@[simp, grind =]
theorem coeff_polyIntegral_succ (q : ℝ[X]) (n : ℕ) :
    (polyIntegral q).coeff (n + 1) = q.coeff n / ((n : ℝ) + 1) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_div]
  | monomial m a =>
    rw [polyIntegral_monomial, coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h₁ h₂
    · subst h₂; rfl
    · omega
    · omega
    · simp

@[simp, grind =]
theorem derivative_polyIntegral (q : ℝ[X]) : (polyIntegral q).derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [polyIntegral_monomial, derivative_monomial]
    push_cast
    rw [div_mul_cancel₀ _ hn]

@[simp, grind =]
theorem eval_zero_polyIntegral (q : ℝ[X]) : (polyIntegral q).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_polyIntegral_zero]

@[simp, grind =]
theorem polyIntegral_eq_zero_iff (q : ℝ[X]) : polyIntegral q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hd := congrArg derivative h
  simpa using hd

/-- Uniqueness of the formal polynomial antiderivative normalized by `p.eval 0 = 0`. -/
theorem eq_polyIntegral_of_derivative_eq {p q : ℝ[X]} (hd : p.derivative = q)
    (h0 : p.eval 0 = 0) : p = polyIntegral q := by
  have hsub : (p - polyIntegral q).derivative = 0 := by
    rw [derivative_sub, hd, derivative_polyIntegral, sub_self]
  have hC : p - polyIntegral q = C ((p - polyIntegral q).coeff 0) :=
    eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hsub)
  have hc0 : (p - polyIntegral q).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, h0, eval_zero_polyIntegral, sub_self]
  exact sub_eq_zero.mp (by rw [hC, hc0, map_zero])

/-- Analytic derivative of `t ↦ (polyIntegral q).eval t` at any `x : ℝ`. -/
theorem hasDerivAt_eval_polyIntegral (q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t ↦ (polyIntegral q).eval t) (q.eval x) x := by
  simpa [derivative_polyIntegral] using (polyIntegral q).hasDerivAt x

/-- Fundamental Theorem of Calculus for `polyIntegral` on any oriented interval `a..b`. -/
theorem eval_sub_eval_polyIntegral_eq_integral (q : ℝ[X]) (a b : ℝ) :
    (polyIntegral q).eval b - (polyIntegral q).eval a = ∫ t in a..b, q.eval t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_eval_polyIntegral q x)
    (q.continuous.intervalIntegrable a b)).symm

/-- Integral representation `(polyIntegral q).eval x = ∫ t in 0..x, q.eval t`. -/
theorem eval_polyIntegral_eq_integral (q : ℝ[X]) (x : ℝ) :
    (polyIntegral q).eval x = ∫ t in (0 : ℝ)..x, q.eval t := by
  simpa using eval_sub_eval_polyIntegral_eq_integral q 0 x

/-- Degree formula `(polyIntegral q).natDegree = q.natDegree + 1` for nonzero `q`. -/
theorem natDegree_polyIntegral {q : ℝ[X]} (hq : q ≠ 0) :
    (polyIntegral q).natDegree = q.natDegree + 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rcases k with _ | m
    · omega
    · rw [coeff_polyIntegral_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_polyIntegral_succ]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hq) (by positivity)

/-- Leading-coefficient formula for `polyIntegral q` when `q ≠ 0`. -/
theorem leadingCoeff_polyIntegral {q : ℝ[X]} (hq : q ≠ 0) :
    (polyIntegral q).leadingCoeff = q.leadingCoeff / ((q.natDegree : ℝ) + 1) := by
  rw [leadingCoeff, natDegree_polyIntegral hq, coeff_polyIntegral_succ, leadingCoeff]

end PolyIntegral

/-! ### 2. Nodal derivative polynomial, nodal Lagrange factors, and nodal antiderivative -/

section NodalPolynomials

/-- Normalized nodal derivative polynomial `D_y(X) = (M + 1) ∏_{k = 0}^{M - 1} (X - y_k)` in
`ℝ[X]`, scaled so that its formal antiderivative `nodalAntideriv y` is monic of degree `M + 1`. -/
noncomputable def nodalDerivPoly {M : ℕ} (y : Fin M → ℝ) : ℝ[X] :=
  C ((M : ℝ) + 1) * ∏ k : Fin M, (X - C (y k))

theorem nodalDerivPoly_def {M : ℕ} (y : Fin M → ℝ) :
    nodalDerivPoly y = C ((M : ℝ) + 1) * ∏ k : Fin M, (X - C (y k)) := by
  rfl

@[simp, grind =]
theorem eval_nodalDerivPoly {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    (nodalDerivPoly y).eval x = ((M : ℝ) + 1) * ∏ k : Fin M, (x - y k) := by
  simp [nodalDerivPoly_def, eval_prod]

/-- Evaluation of `nodalDerivPoly y` at any node `y k` vanishes. -/
theorem eval_nodalDerivPoly_node {M : ℕ} (y : Fin M → ℝ) (k : Fin M) :
    (nodalDerivPoly y).eval (y k) = 0 := by
  rw [eval_nodalDerivPoly, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (y k)), mul_zero]

/-- Evaluation of `nodalDerivPoly y` vanishes if and only if `x` lies in `Set.range y`. -/
theorem eval_nodalDerivPoly_eq_zero_iff {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    (nodalDerivPoly y).eval x = 0 ↔ x ∈ Set.range y := by
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [eval_nodalDerivPoly, mul_eq_zero_iff_left hM, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

@[simp, grind =]
theorem natDegree_nodalDerivPoly {M : ℕ} (y : Fin M → ℝ) :
    (nodalDerivPoly y).natDegree = M := by
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [nodalDerivPoly_def, natDegree_C_mul hM,
    natDegree_prod_of_monic Finset.univ (fun k ↦ X - C (y k)) fun k _ ↦ monic_X_sub_C (y k)]
  simp

@[simp, grind =]
theorem leadingCoeff_nodalDerivPoly {M : ℕ} (y : Fin M → ℝ) :
    (nodalDerivPoly y).leadingCoeff = (M : ℝ) + 1 := by
  have hmonic : (∏ k : Fin M, (X - C (y k))).Monic :=
    monic_prod_of_monic Finset.univ (fun k ↦ X - C (y k)) fun k _ ↦ monic_X_sub_C (y k)
  rw [nodalDerivPoly_def, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- The nodal derivative polynomial is nonzero for every node tuple `y`. -/
theorem nodalDerivPoly_ne_zero {M : ℕ} (y : Fin M → ℝ) : nodalDerivPoly y ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_nodalDerivPoly]
  positivity

/-- Normalized `j`-th nodal Lagrange factor
`L_{y, j}(X) = (M + 1) ∏_{k ≠ j} (X - y_k)` in `ℝ[X]`. -/
noncomputable def nodalLagrangePoly {M : ℕ} (y : Fin M → ℝ) (j : Fin M) : ℝ[X] :=
  C ((M : ℝ) + 1) * ∏ k ∈ Finset.univ.erase j, (X - C (y k))

theorem nodalLagrangePoly_def {M : ℕ} (y : Fin M → ℝ) (j : Fin M) :
    nodalLagrangePoly y j = C ((M : ℝ) + 1) * ∏ k ∈ Finset.univ.erase j, (X - C (y k)) := by
  rfl

@[simp, grind =]
theorem eval_nodalLagrangePoly {M : ℕ} (y : Fin M → ℝ) (j : Fin M) (x : ℝ) :
    (nodalLagrangePoly y j).eval x =
      ((M : ℝ) + 1) * ∏ k ∈ Finset.univ.erase j, (x - y k) := by
  simp [nodalLagrangePoly_def, eval_prod]

/-- Every nodal Lagrange factor is nonzero. -/
theorem nodalLagrangePoly_ne_zero {M : ℕ} (y : Fin M → ℝ) (j : Fin M) :
    nodalLagrangePoly y j ≠ 0 := by
  have hmonic : (∏ k ∈ Finset.univ.erase j, (X - C (y k))).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (y k)
  rw [← leadingCoeff_ne_zero, nodalLagrangePoly_def, leadingCoeff_mul, leadingCoeff_C,
    hmonic.leadingCoeff, mul_one]
  positivity

@[simp, grind =]
theorem natDegree_nodalLagrangePoly {m : ℕ} (y : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    (nodalLagrangePoly y j).natDegree = m := by
  have hm : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [nodalLagrangePoly_def, natDegree_C_mul hm,
    natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (y k)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- Multiplying `nodalLagrangePoly y j` by `X - C (y j)` recovers `nodalDerivPoly y`. -/
theorem X_sub_C_mul_nodalLagrangePoly {M : ℕ} (y : Fin M → ℝ) (j : Fin M) :
    (X - C (y j)) * nodalLagrangePoly y j = nodalDerivPoly y := by
  rw [nodalLagrangePoly_def, nodalDerivPoly_def, mul_left_comm,
    Finset.mul_prod_erase Finset.univ (fun k ↦ X - C (y k)) (Finset.mem_univ j)]

/-- Product-rule identity `(nodalDerivPoly y).derivative = ∑ j, nodalLagrangePoly y j`. -/
theorem derivative_nodalDerivPoly {M : ℕ} (y : Fin M → ℝ) :
    (nodalDerivPoly y).derivative = ∑ j : Fin M, nodalLagrangePoly y j := by
  have hnodal : nodalDerivPoly y = C ((M : ℝ) + 1) * Lagrange.nodal Finset.univ y := rfl
  rw [hnodal, derivative_C_mul, Lagrange.derivative_nodal, Finset.mul_sum]
  rfl

/-- Sum of oriented integrals of all nodal Lagrange factors equals the endpoint difference of
`nodalDerivPoly y`. -/
theorem sum_integral_eval_nodalLagrangePoly {M : ℕ} (y : Fin M → ℝ) (a b : ℝ) :
    ∑ j : Fin M, ∫ t in a..b, (nodalLagrangePoly y j).eval t =
      (nodalDerivPoly y).eval b - (nodalDerivPoly y).eval a := by
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    (nodalLagrangePoly y j).continuous.intervalIntegrable a b]
  have hsum : (fun t ↦ ∑ j : Fin M, (nodalLagrangePoly y j).eval t) =
      fun t ↦ (nodalDerivPoly y).derivative.eval t := by
    ext t
    rw [derivative_nodalDerivPoly, eval_finsetSum]
  rw [hsum]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (nodalDerivPoly y).hasDerivAt x)
    ((nodalDerivPoly y).derivative.continuous.intervalIntegrable a b)

/-- When both endpoints `a, b` belong to `Set.range y`, the sum of the integrals of all nodal
Lagrange factors over `a..b` vanishes. -/
theorem sum_integral_eval_nodalLagrangePoly_eq_zero {M : ℕ} (y : Fin M → ℝ) {a b : ℝ}
    (ha : a ∈ Set.range y) (hb : b ∈ Set.range y) :
    ∑ j : Fin M, ∫ t in a..b, (nodalLagrangePoly y j).eval t = 0 := by
  rw [sum_integral_eval_nodalLagrangePoly,
    (eval_nodalDerivPoly_eq_zero_iff y b).mpr hb,
    (eval_nodalDerivPoly_eq_zero_iff y a).mpr ha, sub_self]

/-- Lagrange basis spanning property: when `y : Fin (m + 1) → ℝ` is injective, every polynomial
`Q : ℝ[X]` of degree at most `m` is a real linear combination of `nodalLagrangePoly y j`. -/
theorem exists_eq_sum_C_mul_nodalLagrangePoly {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : Function.Injective y) (Q : ℝ[X]) (hQ : Q.natDegree ≤ m) :
    ∃ c : Fin (m + 1) → ℝ, Q = ∑ j : Fin (m + 1), C (c j) * nodalLagrangePoly y j := by
  have hm : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hdeg : Q.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    refine lt_of_le_of_lt (degree_le_of_natDegree_le hQ) ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
  refine ⟨fun j ↦ Q.eval (y j) /
      ((((m + 1 : ℕ) : ℝ) + 1) * ∏ k ∈ Finset.univ.erase j, (y j - y k)), ?_⟩
  conv_lhs => rw [Lagrange.eq_interpolate hy.injOn hdeg, Lagrange.interpolate_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [nodalLagrangePoly_def, ← mul_assoc, ← C_mul, div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ hm]

/-- Monic degree-`(M + 1)` nodal antiderivative `P_y = polyIntegral (nodalDerivPoly y)` anchored
at `P_y(0) = 0`. -/
noncomputable def nodalAntideriv {M : ℕ} (y : Fin M → ℝ) : ℝ[X] :=
  polyIntegral (nodalDerivPoly y)

theorem nodalAntideriv_def {M : ℕ} (y : Fin M → ℝ) :
    nodalAntideriv y = polyIntegral (nodalDerivPoly y) := by
  rfl

@[simp, grind =]
theorem derivative_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) :
    (nodalAntideriv y).derivative = nodalDerivPoly y :=
  derivative_polyIntegral (nodalDerivPoly y)

@[simp, grind =]
theorem eval_zero_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) :
    (nodalAntideriv y).eval 0 = 0 :=
  eval_zero_polyIntegral (nodalDerivPoly y)

@[simp, grind =]
theorem natDegree_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) :
    (nodalAntideriv y).natDegree = M + 1 := by
  rw [nodalAntideriv_def, natDegree_polyIntegral (nodalDerivPoly_ne_zero y),
    natDegree_nodalDerivPoly]

/-- `nodalAntideriv y` is a monic polynomial for every node tuple `y`. -/
theorem monic_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) : (nodalAntideriv y).Monic := by
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [Monic, nodalAntideriv_def, leadingCoeff_polyIntegral (nodalDerivPoly_ne_zero y),
    leadingCoeff_nodalDerivPoly, natDegree_nodalDerivPoly, div_self hM]

/-- `nodalAntideriv y` is nonzero for every node tuple `y`. -/
theorem nodalAntideriv_ne_zero {M : ℕ} (y : Fin M → ℝ) : nodalAntideriv y ≠ 0 :=
  (monic_nodalAntideriv y).ne_zero

/-- Analytic derivative of `t ↦ (nodalAntideriv y).eval t` at `x : ℝ`. -/
theorem hasDerivAt_eval_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ (nodalAntideriv y).eval t) ((nodalDerivPoly y).eval x) x :=
  hasDerivAt_eval_polyIntegral (nodalDerivPoly y) x

/-- Fundamental Theorem of Calculus for `nodalAntideriv y` over `a..b`. -/
theorem eval_sub_eval_nodalAntideriv_eq_integral {M : ℕ} (y : Fin M → ℝ) (a b : ℝ) :
    (nodalAntideriv y).eval b - (nodalAntideriv y).eval a =
      ∫ t in a..b, (nodalDerivPoly y).eval t :=
  eval_sub_eval_polyIntegral_eq_integral (nodalDerivPoly y) a b

/-- Integral representation `(nodalAntideriv y).eval x = ∫ t in 0..x, (nodalDerivPoly y).eval t`. -/
theorem eval_nodalAntideriv_eq_integral {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    (nodalAntideriv y).eval x = ∫ t in (0 : ℝ)..x, (nodalDerivPoly y).eval t :=
  eval_polyIntegral_eq_integral (nodalDerivPoly y) x

/-! ### 3. Subset expansion, joint smoothness, and joint Fréchet derivative -/

/-- Subset expansion of `∏ k : Fin M, (X - C (y k))` into monomials. -/
private theorem prod_X_sub_C_eq_sum_powerset {M : ℕ} (y : Fin M → ℝ) :
    (∏ k : Fin M, (X - C (y k))) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset,
        monomial (M - s.card) (∏ k ∈ s, (-y k)) := by
  have hsub : (∏ k : Fin M, (X - C (y k))) = ∏ k ∈ (Finset.univ : Finset (Fin M)),
      (C (-y k) + X) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_neg, sub_eq_add_neg, add_comm]
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : ((Finset.univ : Finset (Fin M)) \ s).card = M - s.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hs),
      Finset.card_univ, Fintype.card_fin]
  rw [← map_prod, Finset.prod_const, hcard, C_mul_X_pow_eq_monomial]

/-- Closed-form polynomial expansion of `(nodalAntideriv y).eval x` in `(y, x)`. -/
theorem eval_nodalAntideriv_eq_sum_powerset {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    (nodalAntideriv y).eval x =
      ((M : ℝ) + 1) * ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset,
        ((∏ k ∈ s, (-y k)) / (((M - s.card : ℕ) : ℝ) + 1)) * x ^ (M - s.card + 1) := by
  rw [nodalAntideriv_def, nodalDerivPoly_def, prod_X_sub_C_eq_sum_powerset,
    polyIntegral_C_mul, map_sum, eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [polyIntegral_monomial, eval_monomial]

/-- Joint smoothness (`C^∞`) of `(y, x) ↦ (nodalAntideriv y).eval x` on `(Fin M → ℝ) × ℝ`. -/
theorem contDiff_eval_nodalAntideriv {M : ℕ} :
    ContDiff ℝ ⊤ (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv p.1).eval p.2) := by
  have heq : (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv p.1).eval p.2) =
      fun p : (Fin M → ℝ) × ℝ ↦
        ((M : ℝ) + 1) * ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset,
          ((∏ k ∈ s, (-p.1 k)) / (((M - s.card : ℕ) : ℝ) + 1)) *
            p.2 ^ (M - s.card + 1) := by
    ext p
    exact eval_nodalAntideriv_eq_sum_powerset p.1 p.2
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun s _ ↦ ?_)
  have hprod : ContDiff ℝ ⊤ (fun p : (Fin M → ℝ) × ℝ ↦ ∏ k ∈ s, (-p.1 k)) :=
    contDiff_prod fun k _ ↦ ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) k).comp contDiff_fst).neg
  exact (hprod.div_const _).mul (contDiff_snd.pow _)

/-- Exact coordinate perturbation expansion of `nodalDerivPoly (y + v)` around `y`. -/
theorem nodalDerivPoly_add {M : ℕ} (y v : Fin M → ℝ) :
    nodalDerivPoly (y + v) =
      nodalDerivPoly y - ∑ j : Fin M, C (v j) * nodalLagrangePoly y j +
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ 2 ≤ s.card),
          C (((M : ℝ) + 1) * ∏ k ∈ s, (-v k)) *
            ∏ k ∈ (Finset.univ : Finset (Fin M)) \ s, (X - C (y k)) := by
  have hexp : nodalDerivPoly (y + v) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset,
        C (((M : ℝ) + 1) * ∏ k ∈ s, (-v k)) *
          ∏ k ∈ (Finset.univ : Finset (Fin M)) \ s, (X - C (y k)) := by
    have hrew : (∏ k : Fin M, (X - C ((y + v) k))) =
        ∏ k ∈ (Finset.univ : Finset (Fin M)), (C (-v k) + (X - C (y k))) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Pi.add_apply, map_add, map_neg]
      ring
    rw [nodalDerivPoly_def, hrew, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← map_prod, ← mul_assoc, ← C_mul]
  rw [hexp]
  let term : Finset (Fin M) → ℝ[X] := fun s ↦
    C (((M : ℝ) + 1) * ∏ k ∈ s, (-v k)) *
      ∏ k ∈ (Finset.univ : Finset (Fin M)) \ s, (X - C (y k))
  have hsplit₁ :
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset, term s =
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ s.card < 2), term s +
          ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ 2 ≤ s.card), term s := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Finset (Fin M) ↦ s.card < 2)]
    congr 2
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, not_lt]
  rw [hsplit₁]
  congr 1
  have hsplit₀ :
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ s.card < 2), term s =
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard 0, term s +
          ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard 1, term s := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro s hs₀ hs₁
      rw [Finset.mem_powersetCard] at hs₀ hs₁
      omega
  rw [hsplit₀, Finset.powersetCard_zero, Finset.sum_singleton]
  have h0 : term ∅ = nodalDerivPoly y := by
    simp [term, nodalDerivPoly_def]
  have h1 : ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard 1, term s =
      -∑ j : Fin M, C (v j) * nodalLagrangePoly y j := by
    rw [Finset.powersetCard_one, Finset.sum_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, term, Finset.prod_singleton,
      Finset.sdiff_singleton_eq_erase, nodalLagrangePoly_def, ← mul_assoc, ← C_mul]
    rw [← neg_mul, ← C_neg]
    congr 2
    ring
  rw [h0, h1, sub_eq_add_neg]

/-- A product of smooth functions over a finite set `s` of cardinality at least `2`, each of which
vanishes at `a`, has zero Fréchet derivative at `a`. -/
private theorem hasFDerivAt_prod_eq_zero_of_two_le_card {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} (hs : 2 ≤ s.card)
    {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {a : E}
    (hf : ∀ k ∈ s, HasFDerivAt (f k) (f' k) a) (h0 : ∀ k ∈ s, f k a = 0) :
    HasFDerivAt (fun x ↦ ∏ k ∈ s, f k x) (0 : E →L[ℝ] ℝ) a := by
  classical
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ : ∃ k₁ ∈ s, ∃ k₂ ∈ s, k₁ ≠ k₂ := by
    obtain ⟨k₁, k₂, hk₁, hk₂, hk₁₂⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < s.card)
    exact ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩
  have hrew : (fun x ↦ ∏ k ∈ s, f k x) =
      fun x ↦ f k₁ x * (f k₂ x * ∏ k ∈ (s.erase k₁).erase k₂, f k x) := by
    ext x
    rw [← Finset.mul_prod_erase s (fun k ↦ f k x) hk₁,
      ← Finset.mul_prod_erase (s.erase k₁) (fun k ↦ f k x)
        (Finset.mem_erase.mpr ⟨hk₁₂.symm, hk₂⟩)]
  have hrest : DifferentiableAt ℝ (fun x ↦ ∏ k ∈ (s.erase k₁).erase k₂, f k x) a := by
    have hdiff : ∀ t : Finset ι, (∀ k ∈ t, DifferentiableAt ℝ (f k) a) →
        DifferentiableAt ℝ (fun x ↦ ∏ k ∈ t, f k x) a := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert k t hkt ih =>
        intro ht
        have hfn : (fun x ↦ ∏ j ∈ insert k t, f j x) =
            fun x ↦ f k x * ∏ j ∈ t, f j x := by
          ext x
          exact Finset.prod_insert hkt
        rw [hfn]
        exact (ht k (Finset.mem_insert_self k t)).mul
          (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    exact hdiff _ fun k hk ↦
      (hf k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).differentiableAt
  have h₂₃ := (hf k₂ hk₂).mul hrest.hasFDerivAt
  have h₁₂₃ := (hf k₁ hk₁).mul h₂₃
  rw [hrew]
  refine h₁₂₃.congr_fderiv ?_
  ext v
  simp [h0 k₁ hk₁, h0 k₂ hk₂]

/-- Exact joint Fréchet derivative of `(y, x) ↦ (nodalAntideriv y).eval x` at `(y, x)`, sending
`(v, dx)` to
`(nodalDerivPoly y).eval x * dx - ∑ j, v j * (polyIntegral (nodalLagrangePoly y j)).eval x`. -/
theorem hasFDerivAt_eval_nodalAntideriv {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    HasFDerivAt (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv p.1).eval p.2)
      ((nodalDerivPoly y).eval x • ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ -
        ∑ j : Fin M,
          ((ContinuousLinearMap.proj j).comp
            (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)).smulRight
            ((polyIntegral (nodalLagrangePoly y j)).eval x))
      (y, x) := by
  let Q : Finset (Fin M) → ℝ[X] := fun s ↦
    polyIntegral (C ((M : ℝ) + 1) * ∏ k ∈ (Finset.univ : Finset (Fin M)) \ s, (X - C (y k)))
  have hfun : (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv p.1).eval p.2) =
      fun p : (Fin M → ℝ) × ℝ ↦
        (nodalAntideriv y).eval p.2 -
          ∑ j : Fin M, (p.1 j - y j) * (polyIntegral (nodalLagrangePoly y j)).eval p.2 +
          ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ 2 ≤ s.card),
            (∏ k ∈ s, (y k - p.1 k)) * (Q s).eval p.2 := by
    ext ⟨y', x'⟩
    have hy' : y' = y + (y' - y) := by abel
    conv_lhs => rw [hy', nodalAntideriv_def, nodalDerivPoly_add]
    rw [map_add, map_sub, map_sum, map_sum, eval_add, eval_sub, eval_finsetSum, eval_finsetSum,
      ← nodalAntideriv_def]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [polyIntegral_C_mul, eval_mul, eval_C, Pi.sub_apply]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hneg : (∏ k ∈ s, (-(y' - y) k)) = ∏ k ∈ s, (y k - y' k) :=
        Finset.prod_congr rfl fun k _ ↦ by simp [Pi.sub_apply]
      rw [hneg, mul_comm ((M : ℝ) + 1), C_mul, mul_assoc, polyIntegral_C_mul, eval_mul, eval_C]
  rw [hfun]
  have ht₁ : HasFDerivAt (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv y).eval p.2)
      ((nodalDerivPoly y).eval x • ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ) (y, x) := by
    have hd := ((hasDerivAt_eval_nodalAntideriv y x).hasFDerivAt).comp (y, x)
      (ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, dx⟩ ↦ ?_)
    simp [mul_comm]
  have ht₂ : HasFDerivAt
      (fun p : (Fin M → ℝ) × ℝ ↦
        ∑ j : Fin M, (p.1 j - y j) * (polyIntegral (nodalLagrangePoly y j)).eval p.2)
      (∑ j : Fin M,
        ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)).smulRight
          ((polyIntegral (nodalLagrangePoly y j)).eval x)) (y, x) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasFDerivAt (fun p : (Fin M → ℝ) × ℝ ↦ p.1 j - y j)
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ))
        (y, x) := by
      simpa using (((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)).hasFDerivAt (x := (y, x))).sub_const (y j)
    have hpol : DifferentiableAt ℝ
        (fun p : (Fin M → ℝ) × ℝ ↦ (polyIntegral (nodalLagrangePoly y j)).eval p.2) (y, x) :=
      ((polyIntegral (nodalLagrangePoly y j)).differentiableAt).comp (y, x)
        (ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ).differentiableAt
    refine (hlin.mul hpol.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun ⟨v, dx⟩ ↦ ?_)
    simp [mul_comm]
  have ht₃ : HasFDerivAt
      (fun p : (Fin M → ℝ) × ℝ ↦
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun s ↦ 2 ≤ s.card),
          (∏ k ∈ s, (y k - p.1 k)) * (Q s).eval p.2)
      (0 : ((Fin M → ℝ) × ℝ) →L[ℝ] ℝ) (y, x) := by
    refine (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin M)).powerset.filter
      (fun s ↦ 2 ≤ s.card)) (A := fun s p ↦ (∏ k ∈ s, (y k - p.1 k)) * (Q s).eval p.2)
      (A' := fun _ ↦ (0 : ((Fin M → ℝ) × ℝ) →L[ℝ] ℝ)) (x := (y, x))
      fun s hs ↦ ?_).congr_fderiv (by simp)
    have hs₂ : 2 ≤ s.card := (Finset.mem_filter.mp hs).2
    have hprod : HasFDerivAt (fun p : (Fin M → ℝ) × ℝ ↦ ∏ k ∈ s, (y k - p.1 k))
        (0 : ((Fin M → ℝ) × ℝ) →L[ℝ] ℝ) (y, x) :=
      hasFDerivAt_prod_eq_zero_of_two_le_card hs₂
        (fun k _ ↦ (hasFDerivAt_const (y k) (y, x)).sub
          (((ContinuousLinearMap.proj k).comp
            (ContinuousLinearMap.fst ℝ (Fin M → ℝ) ℝ)).hasFDerivAt))
        (fun k _ ↦ sub_self (y k))
    have hQ : DifferentiableAt ℝ (fun p : (Fin M → ℝ) × ℝ ↦ (Q s).eval p.2) (y, x) :=
      (Q s).differentiableAt.comp (y, x)
        (ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ).differentiableAt
    have hs_ne : s ≠ ∅ := (Finset.card_pos.mp (by omega : 0 < s.card)).ne_empty
    refine (hprod.mul hQ.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun ⟨v, dx⟩ ↦ ?_)
    simp [hs_ne]
  exact ((ht₁.sub ht₂).add ht₃).congr_fderiv (add_zero _)

/-- Pointwise evaluation formula for `fderiv ℝ (fun p ↦ (nodalAntideriv p.1).eval p.2) (y, x)`. -/
theorem fderiv_eval_nodalAntideriv_apply {M : ℕ} (y : Fin M → ℝ) (x : ℝ)
    (v : Fin M → ℝ) (dx : ℝ) :
    fderiv ℝ (fun p : (Fin M → ℝ) × ℝ ↦ (nodalAntideriv p.1).eval p.2) (y, x) (v, dx) =
      (nodalDerivPoly y).eval x * dx -
        ∑ j : Fin M, v j * (polyIntegral (nodalLagrangePoly y j)).eval x := by
  rw [(hasFDerivAt_eval_nodalAntideriv y x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

end NodalPolynomials

end PaperLib.Polynomial

namespace PaperLib.HasFDerivAt

open _root_.Polynomial PaperLib.Polynomial

/-- Chain-rule `HasFDerivAt` for `u ↦ (nodalAntideriv (g u)).eval (h u)`. -/
theorem eval_nodalAntideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {g : E → Fin M → ℝ} {g' : E →L[ℝ] Fin M → ℝ} {h : E → ℝ} {h' : E →L[ℝ] ℝ}
    {u : E} (hg : HasFDerivAt g g' u) (hh : HasFDerivAt h h' u) :
    HasFDerivAt (fun w ↦ (nodalAntideriv (g w)).eval (h w))
      ((nodalDerivPoly (g u)).eval (h u) • h' -
        ∑ j : Fin M,
          ((ContinuousLinearMap.proj j).comp g').smulRight
            ((polyIntegral (nodalLagrangePoly (g u) j)).eval (h u)))
      u := by
  have hcomp := (hasFDerivAt_eval_nodalAntideriv (g u) (h u)).comp u (hg.prodMk hh)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rfl

end PaperLib.HasFDerivAt

namespace PaperLib.Polynomial

open _root_.Filter PaperLib.Filter _root_.Polynomial

/-! ### 4. Sign alternation, strict monotonicity, strict local extrema, and asymptotics -/

section SignAndMonotonicity

/-- Critical-point characterization:
`(nodalAntideriv y).derivative.eval x = 0 ↔ x ∈ Set.range y`. -/
theorem eval_derivative_nodalAntideriv_eq_zero_iff {M : ℕ} (y : Fin M → ℝ) (x : ℝ) :
    (nodalAntideriv y).derivative.eval x = 0 ↔ x ∈ Set.range y := by
  rw [derivative_nodalAntideriv, eval_nodalDerivPoly_eq_zero_iff]

/-- The set of real roots of `(nodalAntideriv y).derivative` is `Set.range y`. -/
theorem setOf_eval_derivative_nodalAntideriv_eq_zero {M : ℕ} (y : Fin M → ℝ) :
    {x : ℝ | (nodalAntideriv y).derivative.eval x = 0} = Set.range y := by
  ext x
  exact eval_derivative_nodalAntideriv_eq_zero_iff y x

/-- For a monotone node tuple `y : Fin (m + 1) → ℝ` and `x ∈ [y i, y (i + 1)]`,
`(-1) ^ (m - i) * (nodalDerivPoly y).eval x` equals `(m + 2) * ∏ k, |x - y k|`. -/
theorem mul_eval_nodalDerivPoly_eq_abs_of_mem_Icc {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) (i : Fin m) {x : ℝ} (hx : x ∈ Set.Icc (y i.castSucc) (y i.succ)) :
    (-1 : ℝ) ^ (m - (i : ℕ)) * (nodalDerivPoly y).eval x =
      (((m + 1 : ℕ) : ℝ) + 1) * ∏ k : Fin (m + 1), |x - y k| := by
  let s₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ k ≤ i.castSucc
  let s₂ : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ k ≤ i.castSucc
  have hcard₁ : s₁.card = (i : ℕ) + 1 := by
    have heq : s₁ = Finset.Iic i.castSucc := by
      ext k
      simp [s₁]
    rw [heq, Fin.card_Iic, Fin.val_castSucc]
  have hcard₂ : s₂.card = m - (i : ℕ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
      (p := fun k : Fin (m + 1) ↦ k ≤ i.castSucc)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change s₁.card + s₂.card = m + 1 at hsum
    omega
  rw [eval_nodalDerivPoly]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (m + 1)))
    (fun k : Fin (m + 1) ↦ k ≤ i.castSucc) (fun k ↦ x - y k)]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (m + 1)))
    (fun k : Fin (m + 1) ↦ k ≤ i.castSucc) (fun k ↦ |x - y k|)]
  change (-1 : ℝ) ^ (m - (i : ℕ)) *
      ((((m + 1 : ℕ) : ℝ) + 1) * ((∏ k ∈ s₁, (x - y k)) * ∏ k ∈ s₂, (x - y k))) =
    (((m + 1 : ℕ) : ℝ) + 1) * ((∏ k ∈ s₁, |x - y k|) * ∏ k ∈ s₂, |x - y k|)
  have hp₁ : (∏ k ∈ s₁, (x - y k)) = ∏ k ∈ s₁, |x - y k| := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hle : y k ≤ x := (hy (Finset.mem_filter.mp hk).2).trans hx.1
    exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
  have hp₂ : (∏ k ∈ s₂, (x - y k)) = (-1 : ℝ) ^ (m - (i : ℕ)) * ∏ k ∈ s₂, |x - y k| := by
    have hneg : (∏ k ∈ s₂, (x - y k)) = ∏ k ∈ s₂, (-1 * |x - y k|) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hlt : i.castSucc < k := not_le.mp (Finset.mem_filter.mp hk).2
      have hgt : i.succ ≤ k := Fin.le_def.mpr (by
        have hlt' : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp hlt
        simp [Fin.val_succ]
        omega)
      have hge : x ≤ y k := hx.2.trans (hy hgt)
      rw [abs_of_nonpos (sub_nonpos.mpr hge)]
      ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard₂]
  rw [hp₁, hp₂]
  have hpow : (-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1 : ℝ) ^ (m - (i : ℕ)) * ((((m + 1 : ℕ) : ℝ) + 1) *
        ((∏ k ∈ s₁, |x - y k|) * ((-1 : ℝ) ^ (m - (i : ℕ)) * ∏ k ∈ s₂, |x - y k|)))
      = ((-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ))) *
          ((((m + 1 : ℕ) : ℝ) + 1) * ((∏ k ∈ s₁, |x - y k|) * ∏ k ∈ s₂, |x - y k|)) := by ring
    _ = (((m + 1 : ℕ) : ℝ) + 1) * ((∏ k ∈ s₁, |x - y k|) * ∏ k ∈ s₂, |x - y k|) := by
          rw [hpow, one_mul]

/-- Strict alternating sign of `nodalDerivPoly y` on `(y i, y (i + 1))` when `StrictMono y`. -/
theorem mul_eval_nodalDerivPoly_pos_of_mem_Ioo {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (i : Fin m) {x : ℝ} (hx : x ∈ Set.Ioo (y i.castSucc) (y i.succ)) :
    0 < (-1 : ℝ) ^ (m - (i : ℕ)) * (nodalDerivPoly y).eval x := by
  rw [mul_eval_nodalDerivPoly_eq_abs_of_mem_Icc hy.monotone i ⟨hx.1.le, hx.2.le⟩]
  refine mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr ?_))
  rcases le_or_gt k i.castSucc with hk | hk
  · exact (lt_of_le_of_lt (hy.monotone hk) hx.1).ne'
  · have hgt : i.succ ≤ k := Fin.le_def.mpr (by
      have hk' : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp hk
      simp [Fin.val_succ]
      omega)
    exact (lt_of_lt_of_le hx.2 (hy.monotone hgt)).ne

/-- Strict positivity of `nodalDerivPoly y` to the right of the largest node `y (Fin.last m)`. -/
theorem eval_nodalDerivPoly_pos_of_last_lt {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) {x : ℝ} (hx : y (Fin.last m) < x) :
    0 < (nodalDerivPoly y).eval x := by
  rw [eval_nodalDerivPoly]
  refine mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_)
  exact lt_of_le_of_lt (hy.monotone (Fin.le_last k)) hx

/-- Strict signed positivity of `(-1) ^ (m + 1) * (nodalDerivPoly y).eval x` to the left of
`y 0`. -/
theorem mul_eval_nodalDerivPoly_pos_of_lt_zero {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) {x : ℝ} (hx : x < y 0) :
    0 < (-1 : ℝ) ^ (m + 1) * (nodalDerivPoly y).eval x := by
  rw [eval_nodalDerivPoly]
  have hprod : (∏ k : Fin (m + 1), (x - y k)) =
      (-1 : ℝ) ^ (m + 1) * ∏ k : Fin (m + 1), (y k - x) := by
    have hneg : (∏ k : Fin (m + 1), (x - y k)) = ∏ k : Fin (m + 1), (-1 * (y k - x)) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have heq : (-1 : ℝ) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) + 1) * ∏ k : Fin (m + 1), (x - y k)) =
      (((m + 1 : ℕ) : ℝ) + 1) * ∏ k : Fin (m + 1), (y k - x) := by
    rw [hprod]
    calc
      (-1 : ℝ) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) + 1) *
          ((-1 : ℝ) ^ (m + 1) * ∏ k : Fin (m + 1), (y k - x)))
        = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
            ((((m + 1 : ℕ) : ℝ) + 1) * ∏ k : Fin (m + 1), (y k - x)) := by ring
      _ = (((m + 1 : ℕ) : ℝ) + 1) * ∏ k : Fin (m + 1), (y k - x) := by rw [hpow, one_mul]
  rw [heq]
  refine mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_)
  exact lt_of_lt_of_le hx (hy.monotone (Fin.zero_le k))

/-- Strict monotonicity of `t ↦ (-1) ^ (m - i) * (nodalAntideriv y).eval t` on
`[y i, y (i + 1)]` when `StrictMono y`. -/
theorem strictMonoOn_mul_eval_nodalAntideriv_Icc {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (i : Fin m) :
    StrictMonoOn (fun t ↦ (-1 : ℝ) ^ (m - (i : ℕ)) * (nodalAntideriv y).eval t)
      (Set.Icc (y i.castSucc) (y i.succ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx ↦ ?_
  · exact (continuous_const.mul (nodalAntideriv y).continuous).continuousOn
  · rw [interior_Icc] at hx
    rw [((hasDerivAt_eval_nodalAntideriv y x).const_mul ((-1 : ℝ) ^ (m - (i : ℕ)))).deriv]
    exact mul_eval_nodalDerivPoly_pos_of_mem_Ioo hy i hx

/-- Strict monotonicity of `(nodalAntideriv y).eval` on `[y i, y (i + 1)]` when `m - i` is even. -/
theorem strictMonoOn_eval_nodalAntideriv_Icc_of_even {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (i : Fin m) (he : Even (m - (i : ℕ))) :
    StrictMonoOn (fun t ↦ (nodalAntideriv y).eval t) (Set.Icc (y i.castSucc) (y i.succ)) := by
  simpa [he.neg_one_pow] using strictMonoOn_mul_eval_nodalAntideriv_Icc hy i

/-- Strict antitonicity of `(nodalAntideriv y).eval` on `[y i, y (i + 1)]` when `m - i` is odd. -/
theorem strictAntiOn_eval_nodalAntideriv_Icc_of_odd {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (i : Fin m) (ho : Odd (m - (i : ℕ))) :
    StrictAntiOn (fun t ↦ (nodalAntideriv y).eval t) (Set.Icc (y i.castSucc) (y i.succ)) := by
  intro a ha b hb hab
  have h := strictMonoOn_mul_eval_nodalAntideriv_Icc hy i ha hb hab
  rw [ho.neg_one_pow] at h
  linarith

/-- Strict monotonicity of `(nodalAntideriv y).eval` on `[y (Fin.last m), ∞)` when
`StrictMono y`. -/
theorem strictMonoOn_eval_nodalAntideriv_Ici {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) :
    StrictMonoOn (fun t ↦ (nodalAntideriv y).eval t) (Set.Ici (y (Fin.last m))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (nodalAntideriv y).continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_eval_nodalAntideriv y x).deriv]
  exact eval_nodalDerivPoly_pos_of_last_lt hy hx

/-- Strict monotonicity of `t ↦ (-1) ^ (m + 1) * (nodalAntideriv y).eval t` on `(-∞, y 0]` when
`StrictMono y`. -/
theorem strictMonoOn_mul_eval_nodalAntideriv_Iic {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) :
    StrictMonoOn (fun t ↦ (-1 : ℝ) ^ (m + 1) * (nodalAntideriv y).eval t) (Set.Iic (y 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_const.mul (nodalAntideriv y).continuous).continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [((hasDerivAt_eval_nodalAntideriv y x).const_mul ((-1 : ℝ) ^ (m + 1))).deriv]
  exact mul_eval_nodalDerivPoly_pos_of_lt_zero hy hx

/-- Strict monotonicity of `(nodalAntideriv y).eval` on `(-∞, y 0]` when `m + 1` is even. -/
theorem strictMonoOn_eval_nodalAntideriv_Iic_of_even {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (he : Even (m + 1)) :
    StrictMonoOn (fun t ↦ (nodalAntideriv y).eval t) (Set.Iic (y 0)) := by
  simpa [he.neg_one_pow] using strictMonoOn_mul_eval_nodalAntideriv_Iic hy

/-- Strict antitonicity of `(nodalAntideriv y).eval` on `(-∞, y 0]` when `m + 1` is odd. -/
theorem strictAntiOn_eval_nodalAntideriv_Iic_of_odd {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (ho : Odd (m + 1)) :
    StrictAntiOn (fun t ↦ (nodalAntideriv y).eval t) (Set.Iic (y 0)) := by
  intro a ha b hb hab
  have h := strictMonoOn_mul_eval_nodalAntideriv_Iic hy ha hb hab
  rw [ho.neg_one_pow] at h
  linarith

/-- For `StrictMono y`, `t ↦ (-1) ^ (m - k) * (nodalAntideriv y).eval t` has a strict local minimum
at every node `y k`. -/
theorem isStrictLocalMin_mul_eval_nodalAntideriv {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (k : Fin (m + 1)) :
    IsStrictLocalMin (fun t ↦ (-1 : ℝ) ^ (m - (k : ℕ)) * (nodalAntideriv y).eval t) (y k) := by
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m - (k : ℕ)) * (nodalAntideriv y).eval t
  have hleft : ∃ a < y k, StrictAntiOn g (Set.Icc a (y k)) := by
    by_cases hk0 : (k : ℕ) = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      refine ⟨y 0 - 1, by linarith, fun u hu v hv huv ↦ ?_⟩
      have h := strictMonoOn_mul_eval_nodalAntideriv_Iic hy hu.2 hv.2 huv
      dsimp only [g, Fin.val_zero, Nat.sub_zero] at *
      rw [pow_succ, mul_neg_one, neg_mul, neg_mul] at h
      linarith
    · let kp : Fin m := ⟨(k : ℕ) - 1, by omega⟩
      have hsucc : kp.succ = k := Fin.ext (by simp [kp]; omega)
      refine ⟨y kp.castSucc, hsucc ▸ hy (Fin.castSucc_lt_succ), fun u hu v hv huv ↦ ?_⟩
      have hu' : u ∈ Set.Icc (y kp.castSucc) (y kp.succ) := by rwa [hsucc]
      have hv' : v ∈ Set.Icc (y kp.castSucc) (y kp.succ) := by rwa [hsucc]
      have h := strictMonoOn_mul_eval_nodalAntideriv_Icc hy kp hu' hv' huv
      have hexp : m - (kp : ℕ) = (m - (k : ℕ)) + 1 := by
        have : (k : ℕ) < m + 1 := k.isLt
        dsimp [kp]
        omega
      dsimp only at h
      rw [hexp, pow_succ, mul_neg_one, neg_mul, neg_mul] at h
      dsimp only [g]
      linarith
  have hright : ∃ c > y k, StrictMonoOn g (Set.Icc (y k) c) := by
    by_cases hkm : (k : ℕ) = m
    · have hk_eq : k = Fin.last m := Fin.ext hkm
      subst hk_eq
      refine ⟨y (Fin.last m) + 1, by linarith, fun u hu v hv huv ↦ ?_⟩
      have h := strictMonoOn_eval_nodalAntideriv_Ici hy hu.1 hv.1 huv
      dsimp only [g, Fin.val_last, Nat.sub_self]
      simpa using h
    · let kc : Fin m := ⟨(k : ℕ), by omega⟩
      have hcast : kc.castSucc = k := Fin.ext rfl
      refine ⟨y kc.succ, hcast ▸ hy (Fin.castSucc_lt_succ), fun u hu v hv huv ↦ ?_⟩
      have hu' : u ∈ Set.Icc (y kc.castSucc) (y kc.succ) := by rwa [hcast]
      have hv' : v ∈ Set.Icc (y kc.castSucc) (y kc.succ) := by rwa [hcast]
      exact strictMonoOn_mul_eval_nodalAntideriv_Icc hy kc hu' hv' huv
  obtain ⟨a, ha, hanti⟩ := hleft
  obtain ⟨c, hc, hmono⟩ := hright
  rw [isStrictLocalMin_iff]
  filter_upwards [Ioo_mem_nhds ha hc] with x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hx.1.le, hlt.le⟩ ⟨ha.le, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, hc.le⟩ ⟨hgt.le, hx.2.le⟩ hgt

/-- `y k` is a strict local minimum of `(nodalAntideriv y).eval` when `m - k` is even. -/
theorem isStrictLocalMin_eval_nodalAntideriv_of_even {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (k : Fin (m + 1)) (he : Even (m - (k : ℕ))) :
    IsStrictLocalMin (fun t ↦ (nodalAntideriv y).eval t) (y k) := by
  simpa [he.neg_one_pow] using isStrictLocalMin_mul_eval_nodalAntideriv hy k

/-- `y k` is a strict local maximum of `(nodalAntideriv y).eval` when `m - k` is odd. -/
theorem isStrictLocalMax_eval_nodalAntideriv_of_odd {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (k : Fin (m + 1)) (ho : Odd (m - (k : ℕ))) :
    IsStrictLocalMax (fun t ↦ (nodalAntideriv y).eval t) (y k) := by
  have h := (isStrictLocalMin_mul_eval_nodalAntideriv hy k).neg
  simpa [ho.neg_one_pow] using h

/-- Every node `y k` is a strict local extremum of `t ↦ (nodalAntideriv y).eval t` when
`StrictMono y`. -/
theorem isStrictLocalExtr_eval_nodalAntideriv {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : StrictMono y) (k : Fin (m + 1)) :
    IsStrictLocalExtr (fun t ↦ (nodalAntideriv y).eval t) (y k) := by
  rcases Nat.even_or_odd (m - (k : ℕ)) with he | ho
  · exact (isStrictLocalMin_eval_nodalAntideriv_of_even hy k he).isStrictLocalExtr
  · exact (isStrictLocalMax_eval_nodalAntideriv_of_odd hy k ho).isStrictLocalExtr

/-- Asymptotic limit `(nodalAntideriv y).eval t → +∞` as `t → +∞`. -/
theorem tendsto_eval_nodalAntideriv_atTop {M : ℕ} (y : Fin M → ℝ) :
    Filter.Tendsto (fun t ↦ (nodalAntideriv y).eval t) Filter.atTop Filter.atTop := by
  refine (nodalAntideriv y).tendsto_atTop_of_leadingCoeff_nonneg ?_ ?_
  · rw [degree_eq_natDegree (nodalAntideriv_ne_zero y), natDegree_nodalAntideriv]
    exact WithBot.coe_pos.mpr (Nat.succ_pos M)
  · rw [(monic_nodalAntideriv y).leadingCoeff]
    exact zero_le_one

/-- Asymptotic limit `(-1) ^ (M + 1) * (nodalAntideriv y).eval t → +∞` as `t → -∞`. -/
theorem tendsto_mul_eval_nodalAntideriv_atBot {M : ℕ} (y : Fin M → ℝ) :
    Filter.Tendsto (fun t ↦ (-1 : ℝ) ^ (M + 1) * (nodalAntideriv y).eval t)
      Filter.atBot Filter.atTop := by
  let Q : ℝ[X] := C ((-1 : ℝ) ^ (M + 1)) * (nodalAntideriv y).comp (-X)
  have hQ_eval : (fun s : ℝ ↦ Q.eval s) =
      fun s : ℝ ↦ (-1 : ℝ) ^ (M + 1) * (nodalAntideriv y).eval (-s) := by
    ext s
    simp [Q, eval_comp]
  have hQ_deg : 0 < Q.degree := by
    have hpow_ne : (-1 : ℝ) ^ (M + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcomp_deg : ((nodalAntideriv y).comp (-X)).natDegree = M + 1 := by
      rw [natDegree_comp, natDegree_nodalAntideriv, natDegree_neg, natDegree_X, mul_one]
    have hQ_nd : Q.natDegree = M + 1 := by
      rw [natDegree_C_mul hpow_ne, hcomp_deg]
    exact natDegree_pos_iff_degree_pos.mp (by omega)
  have hQ_lc : 0 ≤ Q.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq,
      (monic_nodalAntideriv y).leadingCoeff, natDegree_nodalAntideriv, mul_one,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]
    exact zero_le_one
  have htop := Q.tendsto_atTop_of_leadingCoeff_nonneg hQ_deg hQ_lc
  rw [hQ_eval] at htop
  have hcomp := htop.comp Filter.tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using hcomp

end SignAndMonotonicity

/-! ### 5. Ordered positive chamber and critical increment map -/

section CriticalIncrement

/-- Open ordered positive chamber `𝒞_m = {u : Fin m → ℝ | (∀ i, 0 < u i) ∧ StrictMono u}`. -/
def OrderedPosChamber (m : ℕ) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ StrictMono u}

theorem orderedPosChamber_def (m : ℕ) :
    OrderedPosChamber m = {u | (∀ i, 0 < u i) ∧ StrictMono u} := by
  rfl

@[grind =]
theorem mem_orderedPosChamber_iff {m : ℕ} {u : Fin m → ℝ} :
    u ∈ OrderedPosChamber m ↔ (∀ i, 0 < u i) ∧ StrictMono u := by
  rfl

/-- Prepending `0` to `u : Fin m → ℝ` yields a strictly increasing tuple if and only if
`u ∈ OrderedPosChamber m`. -/
theorem strictMono_cons_zero_iff_mem_orderedPosChamber {m : ℕ} {u : Fin m → ℝ} :
    StrictMono (Fin.cons (0 : ℝ) u) ↔ u ∈ OrderedPosChamber m := by
  rw [mem_orderedPosChamber_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hpos, hmono⟩ a b hab ↦ ?_⟩
  · simpa using h (Fin.succ_pos i)
  · simpa using h (Fin.succ_lt_succ_iff.mpr hij)
  · cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (lt_irrefl 0 hab)
      | succ j => simpa using hpos j
    | succ i =>
      cases b using Fin.cases with
      | zero => exact False.elim ((Fin.not_lt_zero i.succ) hab)
      | succ j => simpa using hmono (Fin.succ_lt_succ_iff.mp hab)

/-- If `u ∈ OrderedPosChamber m`, then `Fin.cons 0 u` is strictly increasing. -/
theorem strictMono_cons_zero_of_mem_orderedPosChamber {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) : StrictMono (Fin.cons (0 : ℝ) u) :=
  strictMono_cons_zero_iff_mem_orderedPosChamber.mpr hu

/-- `OrderedPosChamber m` is an open subset of `Fin m → ℝ`. -/
theorem isOpen_orderedPosChamber (m : ℕ) : IsOpen (OrderedPosChamber m) := by
  have heq : OrderedPosChamber m =
      (⋂ i : Fin m, {u : Fin m → ℝ | 0 < u i}) ∩
        ⋂ i : Fin m, ⋂ j : Fin m, {u : Fin m → ℝ | i < j → u i < u j} := by
    ext u
    simp [mem_orderedPosChamber_iff, StrictMono]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hij : i < j
  · simpa [hij] using isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [hij]

/-- Canonical positive strictly increasing tuple `i ↦ (i : ℝ) + 1` in `OrderedPosChamber m`. -/
theorem natCast_add_one_mem_orderedPosChamber (m : ℕ) :
    (fun i : Fin m ↦ (i : ℝ) + 1) ∈ OrderedPosChamber m := by
  rw [mem_orderedPosChamber_iff]
  refine ⟨fun i ↦ by positivity, fun i j hij ↦ ?_⟩
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- `OrderedPosChamber m` is nonempty for every `m : ℕ`. -/
theorem nonempty_orderedPosChamber (m : ℕ) : (OrderedPosChamber m).Nonempty :=
  ⟨fun i ↦ (i : ℝ) + 1, natCast_add_one_mem_orderedPosChamber m⟩

/-- Continuous linear embedding `u ↦ Fin.cons 0 u` from `Fin m → ℝ` into `Fin (m + 1) → ℝ`. -/
noncomputable def consZeroCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] Fin (m + 1) → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Fin.cons (0 : ℝ) u
      map_add' := fun u v ↦ by
        ext k
        exact Fin.cases (by simp) (fun j ↦ by simp) k
      map_smul' := fun c u ↦ by
        ext k
        exact Fin.cases (by simp) (fun j ↦ by simp) k }

@[simp, grind =]
theorem consZeroCLM_apply {m : ℕ} (u : Fin m → ℝ) :
    consZeroCLM m u = Fin.cons (0 : ℝ) u := by
  rfl

/-- Exact Fréchet derivative of `u ↦ Fin.cons 0 u`. -/
theorem hasFDerivAt_cons_zero {m : ℕ} (u : Fin m → ℝ) :
    HasFDerivAt (fun w : Fin m → ℝ ↦ Fin.cons (0 : ℝ) w) (consZeroCLM m) u :=
  (consZeroCLM m).hasFDerivAt

/-- Critical increment map `Φ_m : (Fin m → ℝ) → (Fin m → ℝ)` recording the signed critical-value
increments of `nodalAntideriv (Fin.cons 0 u)` across consecutive critical points. -/
noncomputable def criticalIncrement {m : ℕ} (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (-1 : ℝ) ^ (m - (i : ℕ)) *
    ((nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
        (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ) -
      (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
        (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc))

theorem criticalIncrement_def {m : ℕ} (u : Fin m → ℝ) :
    criticalIncrement u = fun i : Fin m ↦ (-1 : ℝ) ^ (m - (i : ℕ)) *
      ((nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ) -
        (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)) := by
  rfl

@[simp, grind =]
theorem criticalIncrement_apply {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    criticalIncrement u i = (-1 : ℝ) ^ (m - (i : ℕ)) *
      ((nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ) -
        (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc)) := by
  rfl

/-- Integral representation of `criticalIncrement u i` in terms of
`nodalDerivPoly (Fin.cons 0 u)`. -/
theorem criticalIncrement_apply_eq_integral {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    criticalIncrement u i = (-1 : ℝ) ^ (m - (i : ℕ)) *
      ∫ t in Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc..Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ,
        (nodalDerivPoly (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval t := by
  rw [criticalIncrement_apply, eval_sub_eval_nodalAntideriv_eq_integral]

/-- Integral representation of `criticalIncrement u i` with the sign absorbed inside the
integral. -/
theorem criticalIncrement_apply_eq_integral_mul {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    criticalIncrement u i =
      ∫ t in Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc..Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ,
        (-1 : ℝ) ^ (m - (i : ℕ)) * (nodalDerivPoly (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval t := by
  rw [criticalIncrement_apply_eq_integral, intervalIntegral.integral_const_mul]

/-- Smoothness (`C^∞`) of the critical increment map `criticalIncrement`. -/
theorem contDiff_criticalIncrement {m : ℕ} :
    ContDiff ℝ ⊤ (criticalIncrement (m := m)) := by
  rw [contDiff_pi]
  intro i
  have hcons : ContDiff ℝ ⊤ (fun u : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 u) :=
    (consZeroCLM m).contDiff
  have heval : ∀ k : Fin (m + 1),
      ContDiff ℝ ⊤ (fun u : Fin m → ℝ ↦
        (nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 u)).eval
          (Fin.cons (α := fun _ ↦ ℝ) 0 u k)) :=
    fun k ↦ contDiff_eval_nodalAntideriv.comp
      (hcons.prodMk ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) k).comp hcons))
  exact contDiff_const.mul ((heval i.succ).sub (heval i.castSucc))

/-- Continuity of `criticalIncrement`. -/
theorem continuous_criticalIncrement {m : ℕ} :
    Continuous (criticalIncrement (m := m)) :=
  contDiff_criticalIncrement.continuous

/-- Every coordinate of `criticalIncrement u` is strictly positive on `OrderedPosChamber m`. -/
theorem criticalIncrement_pos_of_mem_orderedPosChamber {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) (i : Fin m) :
    0 < criticalIncrement u i := by
  have hy : StrictMono (Fin.cons (α := fun _ ↦ ℝ) 0 u) :=
    strictMono_cons_zero_of_mem_orderedPosChamber hu
  have hlt : Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc <
      Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ :=
    hy Fin.castSucc_lt_succ
  have hmono := strictMonoOn_mul_eval_nodalAntideriv_Icc hy i
    ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  rw [criticalIncrement_apply, mul_sub]
  linarith

/-- If two consecutive extended nodes coincide, the corresponding critical increment vanishes. -/
theorem criticalIncrement_eq_zero_of_cons_eq {m : ℕ} (u : Fin m → ℝ) (i : Fin m)
    (h : Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ = Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc) :
    criticalIncrement u i = 0 := by
  simp [h]

/-! ### 6. Concrete positive and negative benchmark witnesses -/

/-- Positive benchmark witness (`m = 1`): `![1] ∈ OrderedPosChamber 1`. -/
theorem one_mem_orderedPosChamber : (![(1 : ℝ)] : Fin 1 → ℝ) ∈ OrderedPosChamber 1 := by
  rw [mem_orderedPosChamber_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun i j hij ↦ ?_⟩
  fin_cases i
  fin_cases j
  exact False.elim (lt_irrefl _ hij)

/-- Exact evaluation `criticalIncrement ![1] 0 = 1 / 2` for `m = 1`. -/
theorem criticalIncrement_one_zero :
    criticalIncrement (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := by
  have hanti : nodalAntideriv (Fin.cons (α := fun _ ↦ ℝ) 0 ![(1 : ℝ)]) =
      X ^ 3 - C (3 / 2 : ℝ) * X ^ 2 := by
    refine (eq_polyIntegral_of_derivative_eq ?_ ?_).symm
    · refine Polynomial.funext fun x ↦ ?_
      simp only [derivative_sub, derivative_pow, derivative_mul, derivative_C, derivative_X,
        zero_mul, zero_add, mul_one, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
        eval_nodalDerivPoly]
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero]
      ring
    · simp
  rw [criticalIncrement_apply, hanti]
  norm_num

/-- Strict positivity `0 < criticalIncrement ![1] 0`. -/
theorem criticalIncrement_one_zero_pos :
    0 < criticalIncrement (![(1 : ℝ)] : Fin 1 → ℝ) 0 := by
  rw [criticalIncrement_one_zero]
  norm_num

/-- Negative benchmark witness (`m = 1`): `0 ∉ OrderedPosChamber 1`. -/
theorem zero_notMem_orderedPosChamber_one : (0 : Fin 1 → ℝ) ∉ OrderedPosChamber 1 := by
  rw [mem_orderedPosChamber_iff]
  rintro ⟨hpos, _⟩
  exact lt_irrefl (0 : ℝ) (hpos 0)

/-- Vanishing increment `criticalIncrement 0 0 = 0` at `0 ∉ OrderedPosChamber 1`. -/
theorem criticalIncrement_zero_apply (i : Fin 1) :
    criticalIncrement (0 : Fin 1 → ℝ) i = 0 := by
  fin_cases i
  exact criticalIncrement_eq_zero_of_cons_eq 0 0 (by simp)

/-- Positive benchmark witness (`m = 2`): `![1, 2] ∈ OrderedPosChamber 2`. -/
theorem one_two_mem_orderedPosChamber :
    (![(1 : ℝ), 2] : Fin 2 → ℝ) ∈ OrderedPosChamber 2 := by
  rw [mem_orderedPosChamber_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Negative benchmark witness (`m = 2`): `![1, 1]` has positive entries but fails `StrictMono`, so
`![1, 1] ∉ OrderedPosChamber 2` and its collided second increment vanishes. -/
theorem one_one_notMem_orderedPosChamber :
    (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ OrderedPosChamber 2 := by
  rw [mem_orderedPosChamber_iff]
  rintro ⟨_, hmono⟩
  have hlt := hmono (show (0 : Fin 2) < 1 by decide)
  norm_num at hlt

/-- Vanishing collided increment `criticalIncrement ![1, 1] 1 = 0`. -/
theorem criticalIncrement_one_one_one :
    criticalIncrement (![(1 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 :=
  criticalIncrement_eq_zero_of_cons_eq _ 1 rfl

end CriticalIncrement

end PaperLib.Polynomial
