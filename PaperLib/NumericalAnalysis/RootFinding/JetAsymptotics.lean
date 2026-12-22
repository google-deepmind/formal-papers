module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Asymptotic Taylor Jets and Local Convergence Order

This module develops truncated polynomial algebra `truncPoly`, univariate asymptotic Taylor jets
`HasJetAt` over nontrivially normed fields, jet extraction from analytic functions via iterated
derivatives (`taylorJetPoly`) and iterated divided differences, algebraic, reciprocal,
cancelled-power quotient, univariate, and bivariate composition closure of `HasJetAt`, and the
local convergence-order and asymptotic error-constant theory (`HasConvergenceOrderAt`,
`HasAsymptoticErrorConst`) for fixed-point root-finding iterations.

## Main declarations

- **Polynomial truncation**: `PaperLib.NumericalAnalysis.truncPoly`,
  `PaperLib.NumericalAnalysis.truncPoly_def`, `PaperLib.NumericalAnalysis.coeff_truncPoly`,
  `PaperLib.NumericalAnalysis.truncPoly_zero`, `PaperLib.NumericalAnalysis.truncPoly_C`,
  `PaperLib.NumericalAnalysis.truncPoly_one`, `PaperLib.NumericalAnalysis.truncPoly_add`,
  `PaperLib.NumericalAnalysis.truncPoly_sum`, `PaperLib.NumericalAnalysis.truncPoly_neg`,
  `PaperLib.NumericalAnalysis.truncPoly_sub`, `PaperLib.NumericalAnalysis.truncPoly_smul`,
  `PaperLib.NumericalAnalysis.truncPoly_truncPoly_of_le`,
  `PaperLib.NumericalAnalysis.truncPoly_idem`, `PaperLib.NumericalAnalysis.truncPoly_eq_self`,
  `PaperLib.NumericalAnalysis.truncPoly_mul_left`, `PaperLib.NumericalAnalysis.truncPoly_mul_right`,
  `PaperLib.NumericalAnalysis.natDegree_truncPoly_le`.
- **Asymptotic Taylor jets**: `PaperLib.NumericalAnalysis.HasJetAt`,
  `PaperLib.NumericalAnalysis.hasJetAt_def`, `PaperLib.NumericalAnalysis.hasJetAt_truncPoly_iff`,
  `PaperLib.NumericalAnalysis.HasJetAt.of_le`, `PaperLib.NumericalAnalysis.HasJetAt.congr`,
  `PaperLib.NumericalAnalysis.HasJetAt.coeff_eq`,
  `PaperLib.NumericalAnalysis.HasJetAt.truncPoly_eq`,
  `PaperLib.NumericalAnalysis.HasJetAt.self_eq_coeff_zero`,
  `PaperLib.NumericalAnalysis.HasJetAt.tendsto_coeff_zero`,
  `PaperLib.NumericalAnalysis.HasJetAt.continuousAt`,
  `PaperLib.NumericalAnalysis.HasJetAt.apply_eq_coeff_zero`,
  `PaperLib.NumericalAnalysis.HasJetAt.isBigO_pow`.
- **Analytic jet extraction**: `PaperLib.NumericalAnalysis.taylorJetPoly`,
  `PaperLib.NumericalAnalysis.taylorJetPoly_def`, `PaperLib.NumericalAnalysis.coeff_taylorJetPoly`,
  `PaperLib.NumericalAnalysis.HasJetAt.of_analyticAt`.
- **Algebraic, quotient, and composition closure**: `PaperLib.NumericalAnalysis.HasJetAt.const`,
  `PaperLib.NumericalAnalysis.HasJetAt.sub_const_self`, `PaperLib.NumericalAnalysis.HasJetAt.id`,
  `PaperLib.NumericalAnalysis.HasJetAt.poly`, `PaperLib.NumericalAnalysis.HasJetAt.add`,
  `PaperLib.NumericalAnalysis.HasJetAt.neg`, `PaperLib.NumericalAnalysis.HasJetAt.sub`,
  `PaperLib.NumericalAnalysis.HasJetAt.const_mul`, `PaperLib.NumericalAnalysis.HasJetAt.sum`,
  `PaperLib.NumericalAnalysis.HasJetAt.mul_of_vanish`, `PaperLib.NumericalAnalysis.HasJetAt.mul`,
  `PaperLib.NumericalAnalysis.HasJetAt.pow`, `PaperLib.NumericalAnalysis.invJetPoly`,
  `PaperLib.NumericalAnalysis.invJetPoly_def`,
  `PaperLib.NumericalAnalysis.truncPoly_mul_invJetPoly`, `PaperLib.NumericalAnalysis.HasJetAt.inv`,
  `PaperLib.NumericalAnalysis.HasJetAt.div`, `PaperLib.NumericalAnalysis.HasJetAt.div_of_pow_mul`,
  `PaperLib.NumericalAnalysis.HasJetAt.comp_of_vanish`,
  `PaperLib.NumericalAnalysis.bivarPartialDeriv`,
  `PaperLib.NumericalAnalysis.bivarPartialDeriv_def`,
  `PaperLib.NumericalAnalysis.bivarPartialDeriv_zero_zero`,
  `PaperLib.NumericalAnalysis.bivarPartialDeriv_one_zero`,
  `PaperLib.NumericalAnalysis.bivarPartialDeriv_zero_one`,
  `PaperLib.NumericalAnalysis.HasJetAt.bivar_comp_of_analyticAt`.
- **Convergence order and local convergence**: `PaperLib.NumericalAnalysis.HasConvergenceOrderAt`,
  `PaperLib.NumericalAnalysis.hasConvergenceOrderAt_def`,
  `PaperLib.NumericalAnalysis.hasConvergenceOrderAt_iff`,
  `PaperLib.NumericalAnalysis.HasAsymptoticErrorConst`,
  `PaperLib.NumericalAnalysis.hasAsymptoticErrorConst_def`,
  `PaperLib.NumericalAnalysis.hasAsymptoticErrorConst_iff`,
  `PaperLib.NumericalAnalysis.HasAsymptoticErrorConst.hasConvergenceOrderAt`,
  `PaperLib.NumericalAnalysis.HasJetAt.hasAsymptoticErrorConst`,
  `PaperLib.NumericalAnalysis.HasJetAt.hasConvergenceOrderAt`,
  `PaperLib.NumericalAnalysis.HasAsymptoticErrorConst.not_hasConvergenceOrderAt_succ`,
  `PaperLib.NumericalAnalysis.HasConvergenceOrderAt.exists_ball_iterate_tendsto`,
  `PaperLib.NumericalAnalysis.hasAsymptoticErrorConst_newton_sq_sub`,
  `PaperLib.NumericalAnalysis.not_hasConvergenceOrderAt_newton_sq_sub_three`.

## References

* Miodrag S. Petkovic, Ljiljana D. Petkovic, *On root-ratio multipoint methods for finding
  multiple zeros of univariate functions*, arXiv:1809.09518 (2018) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter Function Metric Polynomial Topology

namespace PaperLib.NumericalAnalysis

/-! ### Polynomial truncation -/

section TruncPolySemiring

variable {R : Type*} [Semiring R]

/-- Truncation of a univariate polynomial `P` to degree at most `N`, retaining the monomials of
degree `0, 1, ..., N`. -/
noncomputable def truncPoly (N : ℕ) (P : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff i)

/-- Explicit sum-of-monomials formula for `truncPoly`. -/
theorem truncPoly_def (N : ℕ) (P : Polynomial R) :
    truncPoly N P = ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff i) := by rfl

@[simp, grind =]
theorem coeff_truncPoly (N : ℕ) (P : Polynomial R) (k : ℕ) :
    (truncPoly N P).coeff k = if k ≤ N then P.coeff k else 0 := by
  rw [truncPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

@[simp, grind =]
theorem truncPoly_zero (N : ℕ) : truncPoly N (0 : Polynomial R) = 0 := by ext k; simp

@[simp, grind =]
theorem truncPoly_C (N : ℕ) (c : R) : truncPoly N (Polynomial.C c) = Polynomial.C c := by
  ext k; rcases k with _ | k <;> simp [coeff_C]

@[simp, grind =]
theorem truncPoly_one (N : ℕ) : truncPoly N (1 : Polynomial R) = 1 := by
  rw [← Polynomial.C_1, truncPoly_C]

/-- Degree-`N` truncation is additive. -/
theorem truncPoly_add (N : ℕ) (P Q : Polynomial R) :
    truncPoly N (P + Q) = truncPoly N P + truncPoly N Q := by
  ext k; by_cases hk : k ≤ N <;> simp [hk]

/-- Degree-`N` truncation commutes with finite sums. -/
theorem truncPoly_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Polynomial R) :
    truncPoly N (∑ i ∈ s, f i) = ∑ i ∈ s, truncPoly N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, truncPoly_add, ih, Finset.sum_insert ha]

/-- Degree-`N` truncation commutes with scalar multiplication. -/
theorem truncPoly_smul {S : Type*} [SMulZeroClass S R] (N : ℕ) (c : S) (P : Polynomial R) :
    truncPoly N (c • P) = c • truncPoly N P := by
  ext k; by_cases hk : k ≤ N <;> simp [hk]

/-- Truncating to `N` and then to `M ≤ N` agrees with truncating directly to `M`. -/
theorem truncPoly_truncPoly_of_le {M N : ℕ} (hMN : M ≤ N) (P : Polynomial R) :
    truncPoly M (truncPoly N P) = truncPoly M P := by
  ext k
  by_cases hk : k ≤ M
  · simp [hk, hk.trans hMN]
  · simp [hk]

@[simp, grind =]
theorem truncPoly_idem (N : ℕ) (P : Polynomial R) :
    truncPoly N (truncPoly N P) = truncPoly N P :=
  truncPoly_truncPoly_of_le le_rfl P

/-- Truncating a polynomial of `natDegree ≤ N` leaves it unchanged. -/
theorem truncPoly_eq_self {N : ℕ} {P : Polynomial R} (hP : P.natDegree ≤ N) :
    truncPoly N P = P := by
  ext k
  by_cases hk : k ≤ N
  · simp [hk]
  · simp [hk, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (Nat.not_le.mp hk))]

/-- Truncation to degree `N` produces a polynomial of `natDegree` at most `N`. -/
theorem natDegree_truncPoly_le (N : ℕ) (P : Polynomial R) :
    (truncPoly N P).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by simp [Nat.not_le.mpr hk]

/-- Truncating the left factor before multiplying does not affect the degree-`N` truncation of a
product. -/
theorem truncPoly_mul_left (N : ℕ) (P Q : Polynomial R) :
    truncPoly N (truncPoly N P * Q) = truncPoly N (P * Q) := by
  ext k
  by_cases hk : k ≤ N
  · simp only [coeff_truncPoly, hk, ↓reduceIte, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hi : ij.1 ≤ N := (Finset.mem_antidiagonal.mp hij ▸ Nat.le_add_right _ _).trans hk
    simp [hi]
  · simp [hk]

/-- Truncating the right factor before multiplying does not affect the degree-`N` truncation of a
product. -/
theorem truncPoly_mul_right (N : ℕ) (P Q : Polynomial R) :
    truncPoly N (P * truncPoly N Q) = truncPoly N (P * Q) := by
  ext k
  by_cases hk : k ≤ N
  · simp only [coeff_truncPoly, hk, ↓reduceIte, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hj : ij.2 ≤ N := (Finset.mem_antidiagonal.mp hij ▸ Nat.le_add_left _ _).trans hk
    simp [hj]
  · simp [hk]

end TruncPolySemiring

section TruncPolyRing

variable {R : Type*} [Ring R]

/-- Degree-`N` truncation commutes with negation. -/
theorem truncPoly_neg (N : ℕ) (P : Polynomial R) : truncPoly N (-P) = -truncPoly N P := by
  ext k; by_cases hk : k ≤ N <;> simp [hk]

/-- Degree-`N` truncation commutes with subtraction. -/
theorem truncPoly_sub (N : ℕ) (P Q : Polynomial R) :
    truncPoly N (P - Q) = truncPoly N P - truncPoly N Q := by
  ext k; by_cases hk : k ≤ N <;> simp [hk]

end TruncPolyRing

/-! ### Univariate asymptotic Taylor jets -/

section AsymptoticHelpers

private lemma eval_finset_sum_poly {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

private lemma continuousAt_finset_sum_field {ι E 𝕜 : Type*} [TopologicalSpace E] [NormedField 𝕜]
    (s : Finset ι) {f : ι → E → 𝕜} {x₀ : E} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBigO_finset_sum_field {ι E 𝕜 : Type*} [NormedField 𝕜] {l : Filter E}
    (s : Finset ι) {f : ι → E → 𝕜} {g : E → 𝕜} (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero g l
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBigO_one_of_continuousAt {𝕜 E : Type*} [TopologicalSpace E] [NormedField 𝕜]
    {g : E → 𝕜} {x₀ : E} (hg : ContinuousAt g x₀) :
    g =O[𝓝 x₀] (fun _ ↦ (1 : 𝕜)) := by
  rw [isBigO_iff]
  refine ⟨‖g x₀‖ + 1, ?_⟩
  filter_upwards [hg.norm.tendsto (Metric.ball_mem_nhds ‖g x₀‖ zero_lt_one)] with x hx
  rw [Set.mem_preimage, mem_ball_iff_norm, Real.norm_eq_abs] at hx
  simp only [norm_one, mul_one]
  linarith [(abs_lt.mp hx).2]

private lemma isBigO_pow_le {𝕜 : Type*} [NormedField 𝕜] (α : 𝕜) {m n : ℕ} (hmn : m ≤ n) :
    (fun x ↦ (x - α) ^ n) =O[𝓝 α] (fun x ↦ (x - α) ^ m) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds α zero_lt_one] with x hx
  simp only [norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_iff_norm.mp hx).le hmn

private lemma isBigO_eval_of_coeff_eq_zero {𝕜 : Type*} [NormedField 𝕜] (α : 𝕜) {v : ℕ}
    {A : Polynomial 𝕜} (hA : ∀ j < v, A.coeff j = 0) :
    (fun x ↦ A.eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ v) := by
  have heq : ∀ x : 𝕜, A.eval (x - α) =
      (∑ i ∈ Finset.range (A.natDegree + 1),
        if v ≤ i then A.coeff i * (x - α) ^ (i - v) else 0) * (x - α) ^ v := by
    intro x
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiv : v ≤ i
    · simp only [hiv, ↓reduceIte, mul_assoc, ← pow_add, Nat.sub_add_cancel hiv]
    · simp [hiv, hA i (Nat.not_le.mp hiv)]
  have hcont : ContinuousAt
      (fun x : 𝕜 ↦ ∑ i ∈ Finset.range (A.natDegree + 1),
        if v ≤ i then A.coeff i * (x - α) ^ (i - v) else 0) α := by
    refine continuousAt_finset_sum_field _ fun i _ ↦ ?_
    by_cases hiv : v ≤ i <;> simp only [hiv, ↓reduceIte]
    · exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow _)
    · exact continuousAt_const
  have hprod := (isBigO_one_of_continuousAt hcont).mul
    (isBigO_refl (fun x ↦ (x - α) ^ v) (𝓝 α))
  simp only [one_mul] at hprod
  exact hprod.congr' (Eventually.of_forall fun x ↦ (heq x).symm) EventuallyEq.rfl

private lemma eq_zero_of_const_mul_pow_isBigO_pow_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {α c : 𝕜} {k : ℕ}
    (hO : (fun x ↦ c * (x - α) ^ k) =O[𝓝 α] (fun x ↦ (x - α) ^ (k + 1))) : c = 0 := by
  by_contra hc
  have h1 : (fun x ↦ (x - α) ^ k) =O[𝓝 α] (fun x ↦ c * (x - α) ^ k) :=
    ((isBigO_refl (fun x ↦ c * (x - α) ^ k) (𝓝 α)).const_mul_left c⁻¹).congr'
      (Eventually.of_forall fun _ ↦ inv_mul_cancel_left₀ hc _) EventuallyEq.rfl
  have hlittle : (fun x ↦ (x - α) ^ (k + 1)) =o[𝓝 α] (fun x ↦ (x - α) ^ k) :=
    isLittleO_norm_norm.mp
      (by simpa only [norm_pow] using isLittleO_pow_sub_pow_sub α k.lt_succ_self)
  refine isLittleO_irrefl' ?_ ((h1.trans hO).trans_isLittleO hlittle)
  have hnhds : ∀ᶠ x : 𝕜 in 𝓝[≠] α, ‖(x - α) ^ k‖ ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hx ↦
      norm_ne_zero_iff.mpr (pow_ne_zero k (sub_ne_zero.mpr hx))
  exact hnhds.frequently.filter_mono nhdsWithin_le_nhds

end AsymptoticHelpers

section HasJetAtBasic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Univariate asymptotic Taylor jet of order `N` of `f : 𝕜 → 𝕜` at `α`, stating that
`f x - P.eval (x - α) = O((x - α) ^ (N + 1))` as `x → α`. -/
def HasJetAt (f : 𝕜 → 𝕜) (α : 𝕜) (N : ℕ) (P : Polynomial 𝕜) : Prop :=
  (fun x ↦ f x - P.eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1))

/-- Explicit big-O formula for `HasJetAt`. -/
theorem hasJetAt_def (f : 𝕜 → 𝕜) (α : 𝕜) (N : ℕ) (P : Polynomial 𝕜) :
    HasJetAt f α N P ↔ (fun x ↦ f x - P.eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) := by
  rfl

@[simp, grind =]
theorem hasJetAt_truncPoly_iff {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜} :
    HasJetAt f α N (truncPoly N P) ↔ HasJetAt f α N P := by
  rw [hasJetAt_def, hasJetAt_def]
  have hdiff : (fun x ↦ (P - truncPoly N P).eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) :=
    isBigO_eval_of_coeff_eq_zero α fun j hj ↦ by simp [Nat.lt_succ_iff.mp hj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (h.sub hdiff).congr' (Eventually.of_forall fun _ ↦ by simp [eval_sub]) EventuallyEq.rfl
  · exact (h.add hdiff).congr' (Eventually.of_forall fun _ ↦ by simp [eval_sub]) EventuallyEq.rfl

/-- Monotonicity of `HasJetAt` under lowering the jet order from `N` to `M ≤ N`. -/
theorem HasJetAt.of_le {f : 𝕜 → 𝕜} {α : 𝕜} {M N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hMN : M ≤ N) : HasJetAt f α M P :=
  hf.trans (isBigO_pow_le α (Nat.add_le_add_right hMN 1))

/-- Local congruence of `HasJetAt` under eventual equality in `𝓝 α`. -/
theorem HasJetAt.congr {f g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hfg : f =ᶠ[𝓝 α] g) (hf : HasJetAt f α N P) : HasJetAt g α N P := by
  rw [hasJetAt_def] at hf ⊢
  exact hf.congr' (hfg.mono fun _ hx ↦ by dsimp; rw [hx]) EventuallyEq.rfl

/-- Uniqueness of jet coefficients: any two order-`N` jets of `f` at `α` agree in every degree
`k ≤ N`. -/
theorem HasJetAt.coeff_eq {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P Q : Polynomial 𝕜}
    (hP : HasJetAt f α N P) (hQ : HasJetAt f α N Q) :
    ∀ {k : ℕ}, k ≤ N → P.coeff k = Q.coeff k := by
  rw [hasJetAt_def] at hP hQ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hQP : (fun x ↦ (Q - P).eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) :=
      (hP.sub hQ).congr' (Eventually.of_forall fun _ ↦ by simp [eval_sub]) EventuallyEq.rfl
    have hdiff := hQP.trans (isBigO_pow_le α (Nat.add_le_add_right hk 1))
    set R := Q - P - Polynomial.monomial k ((Q - P).coeff k)
    have hR : (fun x ↦ R.eval (x - α)) =O[𝓝 α] (fun x ↦ (x - α) ^ (k + 1)) := by
      refine isBigO_eval_of_coeff_eq_zero α fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · simp [R, coeff_monomial, hjk.ne', ih j hjk (hjk.le.trans hk)]
      · simp [R]
    have hmon : (fun x ↦ (Q - P).coeff k * (x - α) ^ k) =O[𝓝 α]
        (fun x ↦ (x - α) ^ (k + 1)) := by
      refine (hdiff.sub hR).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      simp only [R, eval_sub, eval_monomial]
      ring
    have hzero := eq_zero_of_const_mul_pow_isBigO_pow_succ hmon
    rw [coeff_sub, sub_eq_zero] at hzero
    exact hzero.symm

/-- Uniqueness of the truncated jet polynomial: any two order-`N` jets of `f` at `α` have equal
degree-`N` truncations. -/
theorem HasJetAt.truncPoly_eq {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P Q : Polynomial 𝕜}
    (hP : HasJetAt f α N P) (hQ : HasJetAt f α N Q) :
    truncPoly N P = truncPoly N Q := by
  ext k
  by_cases hk : k ≤ N
  · simp [hk, hP.coeff_eq hQ hk]
  · simp [hk]

/-- An order-`N` jet at `α` pins down the value `f α = P.coeff 0`. -/
theorem HasJetAt.self_eq_coeff_zero {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) : f α = P.coeff 0 := by
  rw [hasJetAt_def] at hf
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  have h0 := hC.self_of_nhds
  simp only [sub_self, zero_pow (Nat.succ_ne_zero N), norm_zero, mul_zero,
    ← coeff_zero_eq_eval_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

/-- If `f` has jet `P` at `α`, then `f x` tends to `P.coeff 0` as `x → α`. -/
theorem HasJetAt.tendsto_coeff_zero {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) : Filter.Tendsto f (𝓝 α) (𝓝 (P.coeff 0)) := by
  rw [hasJetAt_def] at hf
  have hrem : Tendsto (fun x ↦ f x - P.eval (x - α)) (𝓝 α) (𝓝 0) := by
    refine hf.trans_tendsto ?_
    have hcont : Continuous (fun x : 𝕜 ↦ (x - α) ^ (N + 1)) :=
      (continuous_id.sub (continuous_const (y := α))).pow (N + 1)
    simpa only [sub_self, zero_pow (Nat.succ_ne_zero N)] using hcont.tendsto α
  have hpoly : Tendsto (fun x ↦ P.eval (x - α)) (𝓝 α) (𝓝 (P.coeff 0)) := by
    have hcont : Continuous (fun x : 𝕜 ↦ P.eval (x - α)) :=
      P.continuous.comp (continuous_id.sub (continuous_const (y := α)))
    simpa only [sub_self, ← coeff_zero_eq_eval_zero] using hcont.tendsto α
  simpa only [zero_add, sub_add_cancel] using hrem.add hpoly

/-- Any function admitting an order-`N` jet at `α` is continuous at `α`. -/
theorem HasJetAt.continuousAt {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) : ContinuousAt f α := by
  rw [ContinuousAt, hf.self_eq_coeff_zero]
  exact hf.tendsto_coeff_zero

/-- If `f` is continuous at `α` and has jet `P` at `α`, then `f α = P.coeff 0`. -/
theorem HasJetAt.apply_eq_coeff_zero {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hcont : ContinuousAt f α) (hf : HasJetAt f α N P) : f α = P.coeff 0 :=
  tendsto_nhds_unique hcont.tendsto hf.tendsto_coeff_zero

/-- Valuation bound from vanishing low-degree jet coefficients: if `P.coeff j = 0` for all `j < v`
with `v ≤ N + 1`, then `f =O[𝓝 α] (fun x ↦ (x - α) ^ v)`. -/
theorem HasJetAt.isBigO_pow {f : 𝕜 → 𝕜} {α : 𝕜} {N v : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hv : v ≤ N + 1) (hP : ∀ j < v, P.coeff j = 0) :
    f =O[𝓝 α] (fun x ↦ (x - α) ^ v) := by
  rw [hasJetAt_def] at hf
  have hrem := hf.trans (isBigO_pow_le α hv)
  have hpoly := isBigO_eval_of_coeff_eq_zero α hP
  exact (hrem.add hpoly).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

end HasJetAtBasic

/-! ### Extraction of Taylor jets from analytic functions -/

section AnalyticJetExtraction

private noncomputable def dslopeJetPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) (α : 𝕜) (N : ℕ) : Polynomial 𝕜 :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k ((Function.swap dslope α)^[k] f α)

private lemma hasJetAt_of_analyticAt_dslope {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {α : 𝕜} (hf : AnalyticAt 𝕜 f α) (N : ℕ) :
    HasJetAt f α N (dslopeJetPoly f α N) := by
  have hident : ∀ x : 𝕜, f x - (dslopeJetPoly f α N).eval (x - α) =
      (Function.swap dslope α)^[N + 1] f x * (x - α) ^ (N + 1) := by
    intro x
    have hsum := TauCeti.sum_add_pow_sub_smul_iterate_dslope f α x (N + 1)
    have heval : (dslopeJetPoly f α N).eval (x - α) =
        ∑ k ∈ Finset.range (N + 1), (x - α) ^ k • (Function.swap dslope α)^[k] f α := by
      rw [dslopeJetPoly, eval_finset_sum_poly]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_monomial, smul_eq_mul, mul_comm]
    rw [heval, ← hsum, add_sub_cancel_left, smul_eq_mul, mul_comm]
  have hcont : ContinuousAt ((Function.swap dslope α)^[N + 1] f) α :=
    (hf.iterate_dslope α (N + 1)).continuousAt
  have hprod := (isBigO_one_of_continuousAt hcont).mul
    (isBigO_refl (fun x ↦ (x - α) ^ (N + 1)) (𝓝 α))
  simp only [one_mul] at hprod
  rw [hasJetAt_def]
  exact hprod.congr' (Eventually.of_forall fun x ↦ (hident x).symm) EventuallyEq.rfl

/-- Univariate Taylor polynomial of order `N` of `f` at `α`, with `k`-th coefficient
`iteratedDeriv k f α / k!`. -/
noncomputable def taylorJetPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) (α : 𝕜) (N : ℕ) : Polynomial 𝕜 :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (iteratedDeriv k f α / (k.factorial : 𝕜))

/-- Explicit sum-of-monomials formula for `taylorJetPoly`. -/
theorem taylorJetPoly_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) (α : 𝕜) (N : ℕ) :
    taylorJetPoly f α N =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.monomial k (iteratedDeriv k f α / (k.factorial : 𝕜)) := by rfl

@[simp, grind =]
theorem coeff_taylorJetPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) (α : 𝕜) (N k : ℕ) :
    (taylorJetPoly f α N).coeff k =
      if k ≤ N then iteratedDeriv k f α / (k.factorial : 𝕜) else 0 := by
  rw [taylorJetPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Over a complete characteristic-zero nontrivially normed field, any function analytic at `α`
admits `taylorJetPoly f α N` as its order-`N` asymptotic Taylor jet. -/
theorem HasJetAt.of_analyticAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} {α : 𝕜} (hf : AnalyticAt 𝕜 f α) (N : ℕ) :
    HasJetAt f α N (taylorJetPoly f α N) := by
  have hp := hf.hasFPowerSeriesAt
  have heq : dslopeJetPoly f α N = taylorJetPoly f α N := by
    rw [dslopeJetPoly, taylorJetPoly_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hp.iterate_dslope_apply_eq_coeff k, FormalMultilinearSeries.coeff_ofScalars]
  exact heq ▸ hasJetAt_of_analyticAt_dslope hf N

end AnalyticJetExtraction

/-! ### Algebraic, reciprocal, quotient, and composition closure -/

section AlgebraicClosure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Constant functions have constant polynomial jets of every order. -/
theorem HasJetAt.const (c α : 𝕜) (N : ℕ) : HasJetAt (fun _ ↦ c) α N (Polynomial.C c) := by
  rw [hasJetAt_def]
  simpa only [eval_C, sub_self] using isBigO_zero (fun x ↦ (x - α) ^ (N + 1)) (𝓝 α)

/-- The shifted coordinate `x ↦ x - α` has exact jet `X` at `α` to every order. -/
theorem HasJetAt.sub_const_self (α : 𝕜) (N : ℕ) : HasJetAt (fun x ↦ x - α) α N Polynomial.X := by
  rw [hasJetAt_def]
  simpa only [eval_X, sub_self] using isBigO_zero (fun x ↦ (x - α) ^ (N + 1)) (𝓝 α)

/-- Every polynomial evaluated at `x - α` has itself as its order-`N` jet at `α`. -/
theorem HasJetAt.poly (P : Polynomial 𝕜) (α : 𝕜) (N : ℕ) :
    HasJetAt (fun x ↦ P.eval (x - α)) α N P := by
  rw [hasJetAt_def]
  simpa only [sub_self] using isBigO_zero (fun x ↦ (x - α) ^ (N + 1)) (𝓝 α)

/-- The identity map `x ↦ x` has exact jet `C α + X` at `α` to every order. -/
theorem HasJetAt.id (α : 𝕜) (N : ℕ) :
    HasJetAt (fun x ↦ x) α N (Polynomial.C α + Polynomial.X) := by
  rw [hasJetAt_def]
  have heq : ∀ x : 𝕜, x - (Polynomial.C α + Polynomial.X).eval (x - α) = 0 := fun x ↦ by
    simp [eval_add, eval_C, eval_X]
  simpa only [heq] using isBigO_zero (fun x ↦ (x - α) ^ (N + 1)) (𝓝 α)

/-- Addition of asymptotic Taylor jets of order `N`. -/
theorem HasJetAt.add {f g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P Q : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hg : HasJetAt g α N Q) :
    HasJetAt (fun x ↦ f x + g x) α N (P + Q) := by
  rw [hasJetAt_def] at hf hg ⊢
  refine (hf.add hg).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; rw [eval_add]; ring

/-- Finite-sum closure of asymptotic Taylor jets of order `N`. -/
theorem HasJetAt.sum {ι : Type*} (s : Finset ι) {f : ι → 𝕜 → 𝕜} {α : 𝕜} {N : ℕ}
    {P : ι → Polynomial 𝕜} (h : ∀ i ∈ s, HasJetAt (f i) α N (P i)) :
    HasJetAt (fun x ↦ ∑ i ∈ s, f i x) α N (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Polynomial.C_0] using HasJetAt.const 0 α N
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Negation of an asymptotic Taylor jet of order `N`. -/
theorem HasJetAt.neg {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) : HasJetAt (fun x ↦ -f x) α N (-P) := by
  rw [hasJetAt_def] at hf ⊢
  refine hf.neg_left.congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; rw [eval_neg]; ring

/-- Subtraction of asymptotic Taylor jets of order `N`. -/
theorem HasJetAt.sub {f g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P Q : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hg : HasJetAt g α N Q) :
    HasJetAt (fun x ↦ f x - g x) α N (P - Q) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Left multiplication by a scalar constant preserves `HasJetAt`. -/
theorem HasJetAt.const_mul (c : 𝕜) {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) :
    HasJetAt (fun x ↦ c * f x) α N (Polynomial.C c * P) := by
  rw [hasJetAt_def] at hf ⊢
  refine (hf.const_mul_left c).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; rw [eval_mul, eval_C]; ring

/-- Valuation-boosted product rule for jets: when `f` has an order-`N` jet vanishing below degree
`v ≤ N + 1` and `g` has an order-`M` jet with `N ≤ M + v`, their product has order-`N` jet
`truncPoly N (P * Q)`. -/
theorem HasJetAt.mul_of_vanish {f g : 𝕜 → 𝕜} {α : 𝕜} {N M v : ℕ} {P Q : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hv : v ≤ N + 1) (hP0 : ∀ j < v, P.coeff j = 0)
    (hg : HasJetAt g α M Q) (hNMv : N ≤ M + v) :
    HasJetAt (fun x ↦ f x * g x) α N (truncPoly N (P * Q)) := by
  rw [hasJetAt_truncPoly_iff, hasJetAt_def]
  have hf_pow := hf.isBigO_pow hv hP0
  rw [hasJetAt_def] at hf hg
  have h1 : (fun x ↦ f x * (g x - Q.eval (x - α))) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) := by
    have hexp : ∀ x : 𝕜, (x - α) ^ v * (x - α) ^ (M + 1) = (x - α) ^ (v + (M + 1)) :=
      fun x ↦ (pow_add (x - α) v (M + 1)).symm
    exact ((hf_pow.mul hg).trans_eventuallyEq (Eventually.of_forall hexp)).trans
      (isBigO_pow_le α (by lia))
  have hQcont : ContinuousAt (fun x ↦ Q.eval (x - α)) α :=
    (Q.continuous.comp (continuous_id.sub (continuous_const (y := α)))).continuousAt
  have h2 : (fun x ↦ (f x - P.eval (x - α)) * Q.eval (x - α)) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (N + 1)) := by
    simpa only [mul_one] using hf.mul (isBigO_one_of_continuousAt hQcont)
  refine (h1.add h2).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; rw [eval_mul]; ring

/-- Product of order-`N` asymptotic Taylor jets, truncated to degree `N`. -/
theorem HasJetAt.mul {f g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P Q : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (hg : HasJetAt g α N Q) :
    HasJetAt (fun x ↦ f x * g x) α N (truncPoly N (P * Q)) :=
  hf.mul_of_vanish (Nat.zero_le _) (by simp) hg (Nat.le_add_right N 0)

/-- Natural-number powers of an order-`N` asymptotic Taylor jet, truncated to degree `N`. -/
theorem HasJetAt.pow {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜}
    (hf : HasJetAt f α N P) (k : ℕ) :
    HasJetAt (fun x ↦ f x ^ k) α N (truncPoly N (P ^ k)) := by
  induction k with
  | zero => simpa only [pow_zero, truncPoly_one, Polynomial.C_1] using HasJetAt.const 1 α N
  | succ k ih =>
    have hmul := ih.mul hf
    rw [truncPoly_mul_left, ← pow_succ] at hmul
    exact HasJetAt.congr (Eventually.of_forall fun x ↦ (pow_succ (f x) k).symm) hmul

end AlgebraicClosure

section ReciprocalAndQuotient

/-- Truncated reciprocal jet polynomial of degree `N` for a polynomial `Q` with nonvanishing
constant term `c = Q.coeff 0`, computed by finite Neumann series `c⁻¹ ∑_{k=0}^N (1 - c⁻¹ Q_N)^k`
modulo degree `> N`. -/
noncomputable def invJetPoly {𝕜 : Type*} [Field 𝕜] (N : ℕ) (Q : Polynomial 𝕜) : Polynomial 𝕜 :=
  let c := Q.coeff 0
  let R := Polynomial.C c⁻¹ * (Polynomial.C c - truncPoly N Q)
  Polynomial.C c⁻¹ * ∑ k ∈ Finset.range (N + 1), truncPoly N (R ^ k)

/-- Explicit Neumann-series definition of `invJetPoly`. -/
theorem invJetPoly_def {𝕜 : Type*} [Field 𝕜] (N : ℕ) (Q : Polynomial 𝕜) :
    invJetPoly N Q =
      let c := Q.coeff 0
      let R := Polynomial.C c⁻¹ * (Polynomial.C c - truncPoly N Q)
      Polynomial.C c⁻¹ * ∑ k ∈ Finset.range (N + 1), truncPoly N (R ^ k) := by rfl

private lemma coeff_pow_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {P : Polynomial R}
    (hP0 : P.coeff 0 = 0) : ∀ (k j : ℕ), j < k → (P ^ k).coeff j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rcases eq_or_ne ab.2 0 with hb0 | hb0
    · rw [hb0, hP0, mul_zero]
    · rw [coeff_pow_eq_zero_of_coeff_zero hP0 k ab.1 (by lia), zero_mul]

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range n, x ^ k = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel

/-- Multiplying `Q` by `invJetPoly N Q` and truncating to degree `N` yields `1` whenever
`Q.coeff 0 ≠ 0`. -/
theorem truncPoly_mul_invJetPoly {𝕜 : Type*} [Field 𝕜] (N : ℕ) {Q : Polynomial 𝕜}
    (hQ0 : Q.coeff 0 ≠ 0) : truncPoly N (Q * invJetPoly N Q) = 1 := by
  set c := Q.coeff 0
  set R := Polynomial.C c⁻¹ * (Polynomial.C c - truncPoly N Q)
  have hR0 : R.coeff 0 = 0 := by simp [R, c]
  have hRN : truncPoly N (R ^ (N + 1)) = 0 := by
    ext k
    by_cases hk : k ≤ N
    · simp [hk, coeff_pow_eq_zero_of_coeff_zero hR0 (N + 1) k (Nat.lt_succ_of_le hk)]
    · simp [hk]
  have hQR : truncPoly N Q * Polynomial.C c⁻¹ = 1 - R := by
    rw [mul_comm]
    simp only [R, mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hQ0, Polynomial.C_1,
      sub_sub_cancel]
  calc
    truncPoly N (Q * invJetPoly N Q)
      = truncPoly N (truncPoly N Q * invJetPoly N Q) := (truncPoly_mul_left N Q _).symm
    _ = truncPoly N ((1 - R) * ∑ k ∈ Finset.range (N + 1), truncPoly N (R ^ k)) := by
        rw [invJetPoly_def]; dsimp only; rw [← mul_assoc, hQR]
    _ = truncPoly N ((1 - R) * ∑ k ∈ Finset.range (N + 1), R ^ k) := by
        rw [← truncPoly_sum, truncPoly_mul_right]
    _ = 1 := by rw [one_sub_mul_geom_sum, truncPoly_sub, truncPoly_one, hRN, sub_zero]

/-- Pointwise reciprocal of an asymptotic Taylor jet with nonvanishing constant term. -/
theorem HasJetAt.inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ}
    {Q : Polynomial 𝕜} (hg : HasJetAt g α N Q) (hQ0 : Q.coeff 0 ≠ 0) :
    HasJetAt (fun x ↦ (g x)⁻¹) α N (invJetPoly N Q) := by
  set J := invJetPoly N Q
  have hmul : HasJetAt (fun x ↦ g x * J.eval (x - α)) α N 1 := by
    simpa only [J, truncPoly_mul_invJetPoly N hQ0] using hg.mul (HasJetAt.poly J α N)
  rw [hasJetAt_def] at hmul ⊢
  simp only [eval_one] at hmul
  have hgα : g α ≠ 0 := hg.self_eq_coeff_zero.trans_ne hQ0
  have hinv_cont : ContinuousAt (fun x ↦ -(g x)⁻¹) α := (hg.continuousAt.inv₀ hgα).neg
  have hprod := (isBigO_one_of_continuousAt hinv_cont).mul hmul
  simp only [one_mul] at hprod
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg.continuousAt.eventually_ne hgα] with x hx
  calc
    -(g x)⁻¹ * (g x * J.eval (x - α) - 1)
      = -((g x)⁻¹ * g x) * J.eval (x - α) + (g x)⁻¹ := by ring
    _ = (g x)⁻¹ - J.eval (x - α) := by rw [inv_mul_cancel₀ hx]; ring

/-- Quotient rule for order-`N` asymptotic Taylor jets when the denominator jet has
`Q.coeff 0 ≠ 0`. -/
theorem HasJetAt.div {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ}
    {P Q : Polynomial 𝕜} (hf : HasJetAt f α N P) (hg : HasJetAt g α N Q) (hQ0 : Q.coeff 0 ≠ 0) :
    HasJetAt (fun x ↦ f x / g x) α N (truncPoly N (P * invJetPoly N Q)) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hQ0)

/-- Cancelled-power division of asymptotic Taylor jets: if `f` and `g` share a common factor
`(x - α) ^ m` near `α`, `f₁` and `g₁` have order-`N` jets `P` and `Q` with `Q.coeff 0 ≠ 0`, and
either `m = 0` or `P.coeff 0 = 0` (so the totalized value `0 / 0 = 0` at `x = α` matches
`(P * invJetPoly N Q).eval 0 = 0`), then `f / g` has order-`N` jet
`truncPoly N (P * invJetPoly N Q)`. -/
theorem HasJetAt.div_of_pow_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g f₁ g₁ : 𝕜 → 𝕜}
    {α : 𝕜} {m N : ℕ} {P Q : Polynomial 𝕜}
    (hfg : ∀ᶠ x in 𝓝 α, f x = (x - α) ^ m * f₁ x ∧ g x = (x - α) ^ m * g₁ x)
    (hf₁ : HasJetAt f₁ α N P) (hg₁ : HasJetAt g₁ α N Q) (hQ0 : Q.coeff 0 ≠ 0)
    (hmP : m = 0 ∨ P.coeff 0 = 0) :
    HasJetAt (fun x ↦ f x / g x) α N (truncPoly N (P * invJetPoly N Q)) := by
  refine HasJetAt.congr ?_ (hf₁.div hg₁ hQ0)
  filter_upwards [hfg] with x ⟨hfx, hgx⟩
  rw [hfx, hgx]
  rcases hmP with rfl | hP0
  · simp
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rcases eq_or_ne x α with rfl | hx
      · simp [zero_pow hm0, hf₁.self_eq_coeff_zero, hP0]
      · exact (mul_div_mul_left (f₁ x) (g₁ x) (pow_ne_zero m (sub_ne_zero.mpr hx))).symm

end ReciprocalAndQuotient

section UnivariateComposition

private lemma pow_sub_pow_eq_sub_mul_sum {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [Finset.sum_range_succ, mul_add]
      have hsum : (∑ i ∈ Finset.range k, a ^ i * b ^ (k - i)) =
          b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hexp : k - i = k - 1 - i + 1 := by lia
        rw [hexp, pow_succ]; ring
      have hlast : a ^ k * b ^ (k - k) = a ^ k := by simp
      rw [Nat.add_sub_cancel, hsum, hlast, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
      ring

/-- Composition of an outer jet `HasJetAt G 0 M W` at `0` with an inner jet `HasJetAt u α N U`
whose coefficients vanish below degree `v` (`1 ≤ v ≤ N + 1`) satisfying `N < (M + 1) * v`. -/
theorem HasJetAt.comp_of_vanish {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {u G : 𝕜 → 𝕜} {α : 𝕜} {N M v : ℕ} {U W : Polynomial 𝕜}
    (hu : HasJetAt u α N U) (hv1 : 1 ≤ v) (hvN : v ≤ N + 1) (hU0 : ∀ j < v, U.coeff j = 0)
    (hG : HasJetAt G 0 M W) (hNMv : N < (M + 1) * v) :
    HasJetAt (fun x ↦ G (u x)) α N (truncPoly N (W.comp U)) := by
  rw [hasJetAt_truncPoly_iff, hasJetAt_def]
  have hu_tendsto : Tendsto u (𝓝 α) (𝓝 0) := by
    simpa only [hU0 0 hv1] using hu.tendsto_coeff_zero
  have h1 : (fun x ↦ G (u x) - W.eval (u x)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) := by
    rw [hasJetAt_def] at hG
    have hG' : (fun y ↦ G y - W.eval y) =O[𝓝 0] (fun y ↦ y ^ (M + 1)) := by
      simpa only [sub_zero] using hG
    have hexp : ∀ x : 𝕜, ((x - α) ^ v) ^ (M + 1) = (x - α) ^ (v * (M + 1)) :=
      fun x ↦ (pow_mul (x - α) v (M + 1)).symm
    exact ((hG'.comp_tendsto hu_tendsto).trans
      (((hu.isBigO_pow hvN hU0).pow (M + 1)).trans_eventuallyEq
        (Eventually.of_forall hexp))).trans (isBigO_pow_le α (by rw [mul_comm]; exact hNMv))
  have h2 : (fun x ↦ W.eval (u x) - W.eval (U.eval (x - α))) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (N + 1)) := by
    set S : 𝕜 → 𝕜 := fun x ↦ ∑ k ∈ Finset.range (W.natDegree + 1),
      W.coeff k * ∑ i ∈ Finset.range k, (u x) ^ i * (U.eval (x - α)) ^ (k - 1 - i)
    have hS_cont : ContinuousAt S α := by
      have hu_cont := hu.continuousAt
      have hU_cont : ContinuousAt (fun x ↦ U.eval (x - α)) α :=
        (U.continuous.comp (continuous_id.sub (continuous_const (y := α)))).continuousAt
      refine continuousAt_finset_sum_field _ fun _ _ ↦ continuousAt_const.mul ?_
      exact continuousAt_finset_sum_field _ fun i _ ↦ (hu_cont.pow i).mul (hU_cont.pow _)
    have heq : ∀ x : 𝕜, W.eval (u x) - W.eval (U.eval (x - α)) =
        (u x - U.eval (x - α)) * S x := by
      intro x
      rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, pow_sub_pow_eq_sub_mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hasJetAt_def] at hu
    have hprod := hu.mul (isBigO_one_of_continuousAt hS_cont)
    simp only [mul_one] at hprod
    exact hprod.congr' (Eventually.of_forall fun x ↦ (heq x).symm) EventuallyEq.rfl
  refine (h1.add h2).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; rw [eval_comp]; ring

end UnivariateComposition

/-! ### Bivariate composition at `(0, 0)` -/

section BivariateComposition

/-- Iterated partial derivative `∂₁^i ∂₂^j Q (p)` of a bivariate map `Q : 𝕜 × 𝕜 → 𝕜` at `p`,
defined via slice `iteratedDeriv` in the second variable followed by `iteratedDeriv` in the first
variable. -/
noncomputable def bivarPartialDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] (i j : ℕ)
    (Q : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) : 𝕜 :=
  iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ Q (u, v)) p.2) p.1

/-- Explicit slice-derivative unfolding of `bivarPartialDeriv`. -/
theorem bivarPartialDeriv_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (i j : ℕ)
    (Q : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    bivarPartialDeriv i j Q p =
      iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ Q (u, v)) p.2) p.1 := by rfl

@[simp, grind =]
theorem bivarPartialDeriv_zero_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Q : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) : bivarPartialDeriv 0 0 Q p = Q p := by
  simp [bivarPartialDeriv_def]

@[simp, grind =]
theorem bivarPartialDeriv_one_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Q : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    bivarPartialDeriv 1 0 Q p = deriv (fun u ↦ Q (u, p.2)) p.1 := by
  simp [bivarPartialDeriv_def]

@[simp, grind =]
theorem bivarPartialDeriv_zero_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Q : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    bivarPartialDeriv 0 1 Q p = deriv (fun v ↦ Q (p.1, v)) p.2 := by
  simp [bivarPartialDeriv_def]

section BivarGeneralHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma iteratedDeriv_finset_sum_zero {ι : Type*} (s : Finset ι) (k : ℕ)
    {f : ι → 𝕜 → 𝕜} (hf : ∀ a ∈ s, ContDiffAt 𝕜 k (f a) 0) :
    iteratedDeriv k (fun x ↦ ∑ a ∈ s, f a x) 0 = ∑ a ∈ s, iteratedDeriv k (f a) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) =
        fun x ↦ f a x + ∑ b ∈ s, f b x := funext fun _ ↦ Finset.sum_insert ha
    have hrest : ContDiffAt 𝕜 k (fun x ↦ ∑ b ∈ s, f b x) 0 :=
      ContDiffAt.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [hsum, iteratedDeriv_fun_add (hf a (Finset.mem_insert_self a s)) hrest,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

private lemma hasFiniteFPowerSeriesOnBall_partialSum {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) {r : ENNReal} (hr : 0 < r) :
    HasFiniteFPowerSeriesOnBall (p.partialSum n)
      (fun k ↦ if k < n then p k else 0) 0 n r := by
  refine HasFiniteFPowerSeriesOnBall.mk'
    (fun m hm ↦ by simp [Nat.not_lt.mpr hm]) hr fun y _ ↦ ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact congrFun (congrArg DFunLike.coe
    (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h)) _

private lemma partialSum_eq_bivar_sum (p : FormalMultilinearSeries 𝕜 (𝕜 × 𝕜) 𝕜) (N : ℕ) :
    ∃ c : ℕ → ℕ → 𝕜,
      (∀ a b, N < a + b → c a b = 0) ∧
      ∀ q : 𝕜 × 𝕜, p.partialSum (N + 1) q =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), c a b * q.1 ^ a * q.2 ^ b := by
  classical
  let term (k : ℕ) (I : Finset (Fin k)) : 𝕜 :=
    p k (I.piecewise (fun _ ↦ ((1 : 𝕜), (0 : 𝕜))) (fun _ ↦ ((0 : 𝕜), (1 : 𝕜))))
  let coeffOf (k a : ℕ) : 𝕜 :=
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I ↦ I.card = a), term k I
  let c (a b : ℕ) : 𝕜 := if a + b ≤ N then coeffOf (a + b) a else 0
  refine ⟨c, fun a b hab ↦ by simp [c, Nat.not_le.mpr hab], fun q ↦ ?_⟩
  rw [FormalMultilinearSeries.partialSum]
  have hq_decomp : q = q.1 • ((1 : 𝕜), (0 : 𝕜)) + q.2 • ((0 : 𝕜), (1 : 𝕜)) := by ext <;> simp
  have hstep : ∀ k : ℕ, p k (fun _ ↦ q) =
      ∑ I : Finset (Fin k), term k I * q.1 ^ I.card * q.2 ^ (k - I.card) := by
    intro k
    conv_lhs => rw [hq_decomp]
    change (p k).toMultilinearMap
      ((fun _ : Fin k ↦ q.1 • ((1 : 𝕜), (0 : 𝕜))) +
        fun _ : Fin k ↦ q.2 • ((0 : 𝕜), (1 : 𝕜))) = _
    rw [MultilinearMap.map_add_univ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpw : I.piecewise (fun _ : Fin k ↦ q.1 • ((1 : 𝕜), (0 : 𝕜)))
        (fun _ : Fin k ↦ q.2 • ((0 : 𝕜), (1 : 𝕜))) =
        fun m : Fin k ↦ (if m ∈ I then q.1 else q.2) •
          I.piecewise (fun _ ↦ ((1 : 𝕜), (0 : 𝕜))) (fun _ ↦ ((0 : 𝕜), (1 : 𝕜))) m := by
      funext m; by_cases hm : m ∈ I <;> simp [Finset.piecewise, hm]
    change p k (I.piecewise _ _) = _
    rw [hpw, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    have hprod : (∏ m : Fin k, if m ∈ I then q.1 else q.2) =
        q.1 ^ I.card * q.2 ^ (k - I.card) := by
      have hc_eq : Finset.univ.filter (fun m : Fin k ↦ m ∉ I) = Iᶜ := by ext m; simp
      have hi_eq : Finset.univ.filter (fun m : Fin k ↦ m ∈ I) = I := by ext m; simp
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hi_eq, hc_eq,
        Finset.card_compl, Fintype.card_fin]
    rw [hprod]; ring
  simp_rw [hstep]
  have hcard_split : ∀ k ∈ Finset.range (N + 1),
      (∑ I : Finset (Fin k), term k I * q.1 ^ I.card * q.2 ^ (k - I.card)) =
      ∑ a ∈ Finset.range (k + 1), coeffOf k a * q.1 ^ a * q.2 ^ (k - a) := by
    intro k _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
      (fun I _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin k))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [coeffOf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
  rw [Finset.sum_congr rfl hcard_split]
  symm
  calc
    ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), c a b * q.1 ^ a * q.2 ^ b
      = ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (k + 1),
          c a (k - a) * q.1 ^ a * q.2 ^ (k - a) := by
        have h1 : ∀ a ∈ Finset.range (N + 1),
            (∑ b ∈ Finset.range (N + 1), c a b * q.1 ^ a * q.2 ^ b) =
            ∑ b ∈ Finset.range (N + 1 - a), c a b * q.1 ^ a * q.2 ^ b := by
          intro a _
          refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le (N + 1) a))
            fun b _ hnot ↦ ?_).symm
          rw [Finset.mem_range] at hnot
          have hab : N < a + b := by lia
          simp [c, Nat.not_le.mpr hab]
        rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun ab ↦ ⟨ab.1 + ab.2, ab.1⟩) (fun ka ↦ ⟨ka.2, ka.1 - ka.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ hab; simp only [Finset.mem_sigma, Finset.mem_range] at hab ⊢; lia
        · rintro ⟨k, a⟩ hka; simp only [Finset.mem_sigma, Finset.mem_range] at hka ⊢; lia
        · rintro ⟨a, b⟩ hab
          simp only [Finset.mem_sigma, Finset.mem_range] at hab
          exact Sigma.ext rfl (heq_of_eq (by dsimp; lia))
        · rintro ⟨k, a⟩ hka
          simp only [Finset.mem_sigma, Finset.mem_range] at hka
          exact Sigma.ext (by dsimp; lia) (heq_of_eq rfl)
        · rintro ⟨a, b⟩ _; simp
    _ = ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (k + 1),
          coeffOf k a * q.1 ^ a * q.2 ^ (k - a) := by
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun a ha ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have heq_k : a + (k - a) = k :=
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        simp [c, heq_k, hkN]

private lemma bivarPartialDeriv_bivar_poly (N : ℕ) (c : ℕ → ℕ → 𝕜) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) :
    bivarPartialDeriv i j
      (fun q : 𝕜 × 𝕜 ↦ ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        c a b * q.1 ^ a * q.2 ^ b) (0, 0) =
      (i.factorial : 𝕜) * (j.factorial : 𝕜) * c i j := by
  have hinner : ∀ u : 𝕜,
      iteratedDeriv j (fun v : 𝕜 ↦ ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        c a b * u ^ a * v ^ b) 0 =
      ∑ a ∈ Finset.range (N + 1), (c a j * (j.factorial : 𝕜)) * u ^ a := by
    intro u
    rw [iteratedDeriv_finset_sum_zero (Finset.range (N + 1)) j
      (fun _ _ ↦ ContDiff.contDiffAt (by fun_prop))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iteratedDeriv_finset_sum_zero (Finset.range (N + 1)) j
      (fun _ _ ↦ ContDiff.contDiffAt (by fun_prop))]
    have hterm : ∀ b ∈ Finset.range (N + 1),
        iteratedDeriv j (fun v : 𝕜 ↦ c a b * u ^ a * v ^ b) 0 =
          if j = b then (c a b * u ^ a) * (b.factorial : 𝕜) else 0 := by
      intro b _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq (Finset.range (N + 1)) j (fun b ↦ (c a b * u ^ a) * (b.factorial : 𝕜)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h]
    ring
  rw [bivarPartialDeriv_def]
  simp_rw [hinner]
  rw [iteratedDeriv_finset_sum_zero (Finset.range (N + 1)) i
    (fun _ _ ↦ ContDiff.contDiffAt (by fun_prop))]
  have hterm2 : ∀ a ∈ Finset.range (N + 1),
      iteratedDeriv i (fun u : 𝕜 ↦ (c a j * (j.factorial : 𝕜)) * u ^ a) 0 =
        if i = a then (c a j * (j.factorial : 𝕜)) * (a.factorial : 𝕜) else 0 := by
    intro a _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm2,
    Finset.sum_ite_eq (Finset.range (N + 1)) i
      (fun a ↦ (c a j * (j.factorial : 𝕜)) * (a.factorial : 𝕜)),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h]
  ring

end BivarGeneralHelpers

section BivarCompleteHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma bivarPartialDeriv_eq_zero_of_series_zero :
    ∀ (M : ℕ) {R : 𝕜 × 𝕜 → 𝕜} {q : FormalMultilinearSeries 𝕜 (𝕜 × 𝕜) 𝕜} {r : ENNReal},
      HasFPowerSeriesOnBall R q (0, 0) r → (∀ m ≤ M, q m = 0) →
      ∀ {i j : ℕ}, i + j ≤ M → bivarPartialDeriv i j R (0, 0) = 0
  | 0, R, q, _, hR, hq, i, j, hij => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by lia
    rw [bivarPartialDeriv_zero_zero, ← hR.coeff_zero 0, hq 0 le_rfl]; rfl
  | M + 1, R, q, r, hR, hq, i, j, hij => by
    obtain ⟨ρ, hρ, hball⟩ := hR.analyticAt.exists_ball_analyticOnNhd
    rcases j with _ | j
    · rcases i with _ | i
      · rw [bivarPartialDeriv_zero_zero, ← hR.coeff_zero 0, hq 0 (Nat.zero_le _)]; rfl
      · set f₁ : 𝕜 × 𝕜 → 𝕜 := fun p ↦ fderiv 𝕜 R p (1, 0)
        have hf₁_ser : HasFPowerSeriesOnBall f₁
            ((ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), (0 : 𝕜))).compFormalMultilinearSeries
              q.derivSeries) (0, 0) r :=
          (ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), (0 : 𝕜))).comp_hasFPowerSeriesOnBall hR.fderiv
        have hq₁ : ∀ m ≤ M,
            ((ContinuousLinearMap.apply 𝕜 𝕜 ((1 : 𝕜), (0 : 𝕜))).compFormalMultilinearSeries
              q.derivSeries) m = 0 := fun m hm ↦ by
          ext v; simp [q.derivSeries_eq_zero (hq (m + 1) (by lia))]
        have hih :=
          bivarPartialDeriv_eq_zero_of_series_zero M hf₁_ser hq₁ (i := i) (j := 0) (by lia)
        have hev : (fun u ↦ f₁ (u, 0)) =ᶠ[𝓝 0] deriv (fun u ↦ R (u, 0)) := by
          have hu_mem : {u : 𝕜 | (u, (0 : 𝕜)) ∈ Metric.ball (0, 0) ρ} ∈ 𝓝 (0 : 𝕜) :=
            ((continuous_id.prodMk continuous_const).tendsto 0).eventually
              (isOpen_ball.mem_nhds (mem_ball_self hρ))
          filter_upwards [hu_mem] with u hu
          exact (((hball (u, 0) hu).differentiableAt.hasFDerivAt.comp_hasDerivAt u
            ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : 𝕜)))).deriv).symm
        rw [bivarPartialDeriv_def]
        simp only [iteratedDeriv_zero]
        rw [iteratedDeriv_succ', ← hev.iteratedDeriv_eq i]
        simpa [bivarPartialDeriv_def] using hih
    · set f₂ : 𝕜 × 𝕜 → 𝕜 := fun p ↦ fderiv 𝕜 R p (0, 1)
      have hf₂_ser : HasFPowerSeriesOnBall f₂
          ((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), (1 : 𝕜))).compFormalMultilinearSeries
            q.derivSeries) (0, 0) r :=
        (ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), (1 : 𝕜))).comp_hasFPowerSeriesOnBall hR.fderiv
      have hq₂ : ∀ m ≤ M,
          ((ContinuousLinearMap.apply 𝕜 𝕜 ((0 : 𝕜), (1 : 𝕜))).compFormalMultilinearSeries
            q.derivSeries) m = 0 := fun m hm ↦ by
        ext v; simp [q.derivSeries_eq_zero (hq (m + 1) (by lia))]
      have hih := bivarPartialDeriv_eq_zero_of_series_zero M hf₂_ser hq₂ (i := i) (j := j) (by lia)
      have hev : (fun u : 𝕜 ↦ iteratedDeriv j (fun v ↦ f₂ (u, v)) 0) =ᶠ[𝓝 0]
          (fun u : 𝕜 ↦ iteratedDeriv (j + 1) (fun v ↦ R (u, v)) 0) := by
        filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (half_pos hρ)] with u hu
        have hv_mem : {v : 𝕜 | (u, v) ∈ Metric.ball (0, 0) ρ} ∈ 𝓝 (0 : 𝕜) := by
          have hu0 : (u, (0 : 𝕜)) ∈ Metric.ball (0, 0) ρ := by
            rw [mem_ball, Prod.dist_eq]
            exact max_lt ((mem_ball.mp hu).trans (half_lt_self hρ)) (by simpa using hρ)
          exact ((continuous_const.prodMk continuous_id).tendsto 0).eventually
            (isOpen_ball.mem_nhds hu0)
        have hderiv : (fun v ↦ f₂ (u, v)) =ᶠ[𝓝 0] deriv (fun v ↦ R (u, v)) := by
          filter_upwards [hv_mem] with v hv
          exact (((hball (u, v) hv).differentiableAt.hasFDerivAt.comp_hasDerivAt v
            ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))).deriv).symm
        rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq j]
      rw [bivarPartialDeriv_def, ← hev.iteratedDeriv_eq i]
      exact hih

private lemma bivarPartialDeriv_add_at_zero {F G : 𝕜 × 𝕜 → 𝕜}
    (hF : AnalyticAt 𝕜 F (0, 0)) (hG : AnalyticAt 𝕜 G (0, 0)) (i j : ℕ) :
    bivarPartialDeriv i j (fun q ↦ F q + G q) (0, 0) =
      bivarPartialDeriv i j F (0, 0) + bivarPartialDeriv i j G (0, 0) := by
  obtain ⟨ρ₁, hρ₁, hFball⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨ρ₂, hρ₂, hGball⟩ := hG.exists_ball_analyticOnNhd
  have hslice : (fun u : 𝕜 ↦ iteratedDeriv j (fun v ↦ F (u, v) + G (u, v)) 0) =ᶠ[𝓝 0]
      (fun u : 𝕜 ↦ iteratedDeriv j (fun v ↦ F (u, v)) 0 +
        iteratedDeriv j (fun v ↦ G (u, v)) 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hρ₁ hρ₂)] with u hu
    have huF : AnalyticAt 𝕜 (fun v ↦ F (u, v)) 0 := by
      have hm : (u, (0 : 𝕜)) ∈ Metric.ball (0, 0) ρ₁ := by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt ((mem_ball.mp hu).trans_le (min_le_left _ _)) (by simpa using hρ₁)
      exact (hFball (u, 0) hm).comp (by fun_prop)
    have huG : AnalyticAt 𝕜 (fun v ↦ G (u, v)) 0 := by
      have hm : (u, (0 : 𝕜)) ∈ Metric.ball (0, 0) ρ₂ := by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt ((mem_ball.mp hu).trans_le (min_le_right _ _)) (by simpa using hρ₂)
      exact (hGball (u, 0) hm).comp (by fun_prop)
    exact iteratedDeriv_fun_add huF.contDiffAt huG.contDiffAt
  rw [bivarPartialDeriv_def, bivarPartialDeriv_def, bivarPartialDeriv_def,
    hslice.iteratedDeriv_eq i,
    iteratedDeriv_fun_add (hF.curry_left_iteratedDeriv_snd j).contDiffAt
      (hG.curry_left_iteratedDeriv_snd j).contDiffAt]

end BivarCompleteHelpers

/-- Bivariate composition rule for asymptotic Taylor jets at `(0, 0)`: if `Q` is analytic at
`(0, 0)` over a complete characteristic-zero nontrivially normed field, and `u`, `v` have order-`N`
jets `U`, `V` at `α` with `U.coeff 0 = 0` and `V.coeff 0 = 0`, then `x ↦ Q (u x, v x)` has order-`N`
jet obtained by substituting `(U, V)` into the bivariate Taylor polynomial of `Q` and truncating to
degree `N`. -/
theorem HasJetAt.bivar_comp_of_analyticAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {Q : 𝕜 × 𝕜 → 𝕜} {u v : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ}
    {U V : Polynomial 𝕜} (hQ : AnalyticAt 𝕜 Q (0, 0))
    (hu : HasJetAt u α N U) (hU0 : U.coeff 0 = 0)
    (hv : HasJetAt v α N V) (hV0 : V.coeff 0 = 0) :
    HasJetAt (fun x ↦ Q (u x, v x)) α N
      (truncPoly N (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (bivarPartialDeriv i j Q (0, 0) /
          ((i.factorial : 𝕜) * (j.factorial : 𝕜))) * U ^ i * V ^ j)) := by
  obtain ⟨p, r, hp⟩ := hQ
  obtain ⟨c, hc_high, hc_eq⟩ := partialSum_eq_bivar_sum p N
  have hc_val : ∀ {i j : ℕ}, i + j ≤ N →
      c i j = bivarPartialDeriv i j Q (0, 0) / ((i.factorial : 𝕜) * (j.factorial : 𝕜)) := by
    intro i j hij
    set p_tr : FormalMultilinearSeries 𝕜 (𝕜 × 𝕜) 𝕜 := fun k ↦ if k < N + 1 then p k else 0
    have htr_fin : HasFiniteFPowerSeriesOnBall (p.partialSum (N + 1)) p_tr (0, 0) (N + 1) r := by
      simpa only [Prod.mk_zero_zero] using
        hasFiniteFPowerSeriesOnBall_partialSum p (N + 1) hp.r_pos
    set R : 𝕜 × 𝕜 → 𝕜 := fun q ↦ Q q - p.partialSum (N + 1) q
    have hR_ser : HasFPowerSeriesOnBall R (p - p_tr) (0, 0) r :=
      hp.sub htr_fin.toHasFPowerSeriesOnBall
    have hp_sub : ∀ m ≤ N, (p - p_tr) m = 0 := fun m hm ↦ by
      ext w
      have hite : p_tr m = p m := ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hm) h
      change p m w - p_tr m w = 0
      rw [hite, sub_self]
    have hR_zero := bivarPartialDeriv_eq_zero_of_series_zero N hR_ser hp_sub hij
    have hQ_decomp : Q = fun q ↦ p.partialSum (N + 1) q + R q := by ext q; simp [R]
    have hQ_deriv : bivarPartialDeriv i j Q (0, 0) =
        (i.factorial : 𝕜) * (j.factorial : 𝕜) * c i j := by
      rw [hQ_decomp, bivarPartialDeriv_add_at_zero htr_fin.toHasFPowerSeriesOnBall.analyticAt
        hR_ser.analyticAt, hR_zero, add_zero, funext hc_eq,
        bivarPartialDeriv_bivar_poly N c (by lia) (by lia)]
    have hif : (i.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hjf : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [hQ_deriv, mul_div_cancel_left₀ _ (mul_ne_zero hif hjf)]
  let d (i j : ℕ) : 𝕜 :=
    bivarPartialDeriv i j Q (0, 0) / ((i.factorial : 𝕜) * (j.factorial : 𝕜))
  have hu_pow1 : u =O[𝓝 α] (fun x ↦ (x - α) ^ 1) :=
    hu.isBigO_pow (Nat.succ_le_succ (Nat.zero_le N)) fun j hj ↦ by
      obtain rfl : j = 0 := by lia
      exact hU0
  have hv_pow1 : v =O[𝓝 α] (fun x ↦ (x - α) ^ 1) :=
    hv.isBigO_pow (Nat.succ_le_succ (Nat.zero_le N)) fun j hj ↦ by
      obtain rfl : j = 0 := by lia
      exact hV0
  have huv_tendsto : Tendsto (fun x ↦ (u x, v x)) (𝓝 α) (𝓝 (0, 0)) :=
    (hU0 ▸ hu.tendsto_coeff_zero).prodMk_nhds (hV0 ▸ hv.tendsto_coeff_zero)
  have hrem1 : (fun x ↦ Q (u x, v x) - p.partialSum (N + 1) (u x, v x)) =O[𝓝 α]
      (fun x ↦ (x - α) ^ (N + 1)) := by
    have hO0 : (fun q : 𝕜 × 𝕜 ↦ Q q - p.partialSum (N + 1) q) =O[𝓝 (0, 0)]
        (fun q ↦ ‖q‖ ^ (N + 1)) := by
      simpa only [Prod.mk_zero_zero, zero_add] using
        hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)
    obtain ⟨Cu, hCu⟩ := isBigO_iff.mp hu_pow1
    obtain ⟨Cv, hCv⟩ := isBigO_iff.mp hv_pow1
    have hnorm : (fun x ↦ ‖(u x, v x)‖ ^ (N + 1)) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) := by
      rw [isBigO_iff]
      refine ⟨(max (max Cu Cv) 0) ^ (N + 1), ?_⟩
      filter_upwards [hCu, hCv] with x hxu hxv
      have hmax : ‖(u x, v x)‖ ≤ max (max Cu Cv) 0 * ‖x - α‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · calc ‖u x‖ ≤ Cu * ‖(x - α) ^ 1‖ := hxu
            _ ≤ max (max Cu Cv) 0 * ‖x - α‖ := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
                (norm_nonneg _)
        · calc ‖v x‖ ≤ Cv * ‖(x - α) ^ 1‖ := hxv
            _ ≤ max (max Cu Cv) 0 * ‖x - α‖ := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
                (norm_nonneg _)
      simp only [Real.norm_eq_abs, abs_norm, norm_pow]
      calc ‖(u x, v x)‖ ^ (N + 1)
        _ ≤ (max (max Cu Cv) 0 * ‖x - α‖) ^ (N + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hmax (N + 1)
        _ = (max (max Cu Cv) 0) ^ (N + 1) * ‖x - α‖ ^ (N + 1) := mul_pow _ _ _
    exact (hO0.comp_tendsto huv_tendsto).trans hnorm
  have hrem2 : (fun x ↦ p.partialSum (N + 1) (u x, v x) -
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        d i j * (u x) ^ i * (v x) ^ j) =O[𝓝 α] (fun x ↦ (x - α) ^ (N + 1)) := by
    simp_rw [hc_eq, ← Finset.sum_sub_distrib]
    refine isBigO_finset_sum_field _ fun i _ ↦ isBigO_finset_sum_field _ fun j _ ↦ ?_
    by_cases hij : i + j ≤ N
    · simp [hc_val hij, d, isBigO_zero]
    · have hci : c i j = 0 := hc_high i j (Nat.not_le.mp hij)
      have hterm : (fun x ↦ (0 * (u x) ^ i * (v x) ^ j - d i j * (u x) ^ i * (v x) ^ j)) =
          fun x ↦ (-d i j) * ((u x) ^ i * (v x) ^ j) := by ext x; ring
      rw [hci, hterm]
      have hexp : ∀ x : 𝕜, ((x - α) ^ 1) ^ i * ((x - α) ^ 1) ^ j = (x - α) ^ (i + j) :=
        fun _ ↦ by simp [pow_add]
      exact ((((hu_pow1.pow i).mul (hv_pow1.pow j)).trans_eventuallyEq
        (Eventually.of_forall hexp)).trans (isBigO_pow_le α (by lia))).const_mul_left (-d i j)
  have hpoly_jet : HasJetAt
      (fun x ↦ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        d i j * (u x) ^ i * (v x) ^ j) α N
      (truncPoly N (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (d i j) * U ^ i * V ^ j)) := by
    rw [hasJetAt_truncPoly_iff]
    refine HasJetAt.sum (Finset.range (N + 1)) fun i _ ↦ ?_
    refine HasJetAt.sum (Finset.range (N + 1)) fun j _ ↦ ?_
    have hmul : HasJetAt (fun x ↦ (u x) ^ i * (v x) ^ j) α N (U ^ i * V ^ j) := by
      have h1 := (hu.pow i).mul (hv.pow j)
      rwa [truncPoly_mul_left, truncPoly_mul_right, hasJetAt_truncPoly_iff] at h1
    simpa only [mul_assoc] using hmul.const_mul (d i j)
  rw [hasJetAt_def] at hpoly_jet ⊢
  exact ((hrem1.add hrem2).add hpoly_jet).congr'
    (Eventually.of_forall fun _ ↦ by dsimp; ring) EventuallyEq.rfl

end BivariateComposition

/-! ### Convergence order and local iterative convergence -/

section ConvergenceOrder

/-- Local convergence order at least `p` of an iteration map `Φ : 𝕜 → 𝕜` at `α`, defined by the
asymptotic error bound `Φ x - α = O((x - α) ^ p)` as `x → α`. -/
def HasConvergenceOrderAt {𝕜 : Type*} [NormedField 𝕜] (Φ : 𝕜 → 𝕜) (α : 𝕜) (p : ℕ) : Prop :=
  (fun x ↦ Φ x - α) =O[𝓝 α] (fun x ↦ (x - α) ^ p)

/-- Explicit big-O unfolding of `HasConvergenceOrderAt`. -/
theorem hasConvergenceOrderAt_def {𝕜 : Type*} [NormedField 𝕜] (Φ : 𝕜 → 𝕜) (α : 𝕜) (p : ℕ) :
    HasConvergenceOrderAt Φ α p = ((fun x ↦ Φ x - α) =O[𝓝 α] (fun x ↦ (x - α) ^ p)) := by rfl

@[simp, grind =]
theorem hasConvergenceOrderAt_iff {𝕜 : Type*} [NormedField 𝕜] {Φ : 𝕜 → 𝕜} {α : 𝕜} {p : ℕ} :
    HasConvergenceOrderAt Φ α p ↔ (fun x ↦ Φ x - α) =O[𝓝 α] (fun x ↦ (x - α) ^ p) := by rfl

/-- Asymptotic error constant `T` at order `p` for an iteration map `Φ : 𝕜 → 𝕜` around `α`,
expressing `Φ x - α - T * (x - α) ^ p = O((x - α) ^ (p + 1))` as `x → α`. -/
def HasAsymptoticErrorConst {𝕜 : Type*} [NormedField 𝕜] (Φ : 𝕜 → 𝕜) (α : 𝕜) (p : ℕ)
    (T : 𝕜) : Prop :=
  (fun x ↦ Φ x - α - T * (x - α) ^ p) =O[𝓝 α] (fun x ↦ (x - α) ^ (p + 1))

/-- Explicit big-O unfolding of `HasAsymptoticErrorConst`. -/
theorem hasAsymptoticErrorConst_def {𝕜 : Type*} [NormedField 𝕜] (Φ : 𝕜 → 𝕜) (α : 𝕜) (p : ℕ)
    (T : 𝕜) :
    HasAsymptoticErrorConst Φ α p T =
      ((fun x ↦ Φ x - α - T * (x - α) ^ p) =O[𝓝 α] (fun x ↦ (x - α) ^ (p + 1))) := by rfl

@[simp, grind =]
theorem hasAsymptoticErrorConst_iff {𝕜 : Type*} [NormedField 𝕜] {Φ : 𝕜 → 𝕜} {α : 𝕜} {p : ℕ}
    {T : 𝕜} :
    HasAsymptoticErrorConst Φ α p T ↔
      (fun x ↦ Φ x - α - T * (x - α) ^ p) =O[𝓝 α] (fun x ↦ (x - α) ^ (p + 1)) := by rfl

/-- Having an asymptotic error constant `T` at order `p` implies `HasConvergenceOrderAt Φ α p`. -/
theorem HasAsymptoticErrorConst.hasConvergenceOrderAt {𝕜 : Type*} [NormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {p : ℕ} {T : 𝕜}
    (h : HasAsymptoticErrorConst Φ α p T) : HasConvergenceOrderAt Φ α p := by
  rw [hasConvergenceOrderAt_iff]
  rw [hasAsymptoticErrorConst_iff] at h
  have h1 := h.trans (isBigO_pow_le α (Nat.le_succ p))
  have h2 := (isBigO_refl (fun x ↦ (x - α) ^ p) (𝓝 α)).const_mul_left T
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- Extracting the asymptotic error constant `P.coeff p` at order `p` (`1 ≤ p ≤ N`) from an
order-`N` jet `HasJetAt Φ α N P` satisfying `P.coeff 0 = α` and `P.coeff j = 0` for `1 ≤ j < p`. -/
theorem HasJetAt.hasAsymptoticErrorConst {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {N p : ℕ} {P : Polynomial 𝕜}
    (hΦ : HasJetAt Φ α N P) (hp1 : 1 ≤ p) (hpN : p ≤ N) (h0 : P.coeff 0 = α)
    (hvan : ∀ j, 1 ≤ j → j < p → P.coeff j = 0) :
    HasAsymptoticErrorConst Φ α p (P.coeff p) := by
  have hp_jet : HasJetAt Φ α p (truncPoly p P) := hasJetAt_truncPoly_iff.mpr (hΦ.of_le hpN)
  have hp0 : p ≠ 0 := by lia
  have htrunc : truncPoly p P = Polynomial.C α + Polynomial.monomial p (P.coeff p) := by
    ext k
    rw [coeff_truncPoly, coeff_add, coeff_C, coeff_monomial]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [h0, hp0]
    · by_cases hkp : k < p
      · simp [hkp.le, hk0, hkp.ne', hvan k (Nat.pos_of_ne_zero hk0) hkp]
      · rcases eq_or_lt_of_le (Nat.not_lt.mp hkp) with rfl | hgt
        · simp [hk0]
        · simp [Nat.not_le.mpr hgt, hk0, hgt.ne]
  rw [htrunc, hasJetAt_def] at hp_jet
  rw [hasAsymptoticErrorConst_iff]
  refine hp_jet.congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp; simp [eval_add, eval_C, eval_monomial, sub_sub]

/-- Extracting convergence order `p` (`1 ≤ p ≤ N + 1`) from an order-`N` jet `HasJetAt Φ α N P`
satisfying `P.coeff 0 = α` and `P.coeff j = 0` for `1 ≤ j < p`. -/
theorem HasJetAt.hasConvergenceOrderAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {N p : ℕ} {P : Polynomial 𝕜}
    (hΦ : HasJetAt Φ α N P) (hp1 : 1 ≤ p) (hpN : p ≤ N + 1) (h0 : P.coeff 0 = α)
    (hvan : ∀ j, 1 ≤ j → j < p → P.coeff j = 0) :
    HasConvergenceOrderAt Φ α p := by
  rw [hasConvergenceOrderAt_iff]
  have hsub : HasJetAt (fun x ↦ Φ x - α) α N (P - Polynomial.C α) :=
    hΦ.sub (HasJetAt.const α α N)
  refine hsub.isBigO_pow hpN fun j hj ↦ ?_
  rw [coeff_sub, coeff_C]
  rcases eq_or_ne j 0 with rfl | hj0
  · have : 0 < p := hp1
    simp [h0]
  · simp [hj0, hvan j (Nat.pos_of_ne_zero hj0) hj]

/-- Exactness (sharpness) of the convergence order: when the asymptotic error constant `T` at order
`p` is nonzero over a nontrivially normed field, `Φ` cannot have convergence order `p + 1` at
`α`. -/
theorem HasAsymptoticErrorConst.not_hasConvergenceOrderAt_succ {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {Φ : 𝕜 → 𝕜} {α : 𝕜} {p : ℕ} {T : 𝕜}
    (h : HasAsymptoticErrorConst Φ α p T) (hT : T ≠ 0) :
    ¬ HasConvergenceOrderAt Φ α (p + 1) := by
  intro hsucc
  rw [hasConvergenceOrderAt_iff] at hsucc
  rw [hasAsymptoticErrorConst_iff] at h
  have hmon : (fun x ↦ T * (x - α) ^ p) =O[𝓝 α] (fun x ↦ (x - α) ^ (p + 1)) :=
    (hsucc.sub h).congr' (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _) EventuallyEq.rfl
  exact hT (eq_zero_of_const_mul_pow_isBigO_pow_succ hmon)

/-- Local superlinear/higher-order convergence theorem: if `Φ` has convergence order `p ≥ 2` at
`α`, there exist a radius `δ > 0` and constant `C ≥ 0` such that the open ball `‖x - α‖ < δ` is
invariant under `Φ`, every iterate satisfies `‖Φ^[k + 1] x₀ - α‖ ≤ C * ‖Φ^[k] x₀ - α‖ ^ p`, and
`Φ^[k] x₀ → α` as `k → ∞`. -/
theorem HasConvergenceOrderAt.exists_ball_iterate_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {p : ℕ} (hp : 2 ≤ p) (hΦ : HasConvergenceOrderAt Φ α p) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖Φ^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖Φ^[k + 1] x₀ - α‖ ≤ C * ‖Φ^[k] x₀ - α‖ ^ p) ∧
      Filter.Tendsto (fun k ↦ Φ^[k] x₀) Filter.atTop (𝓝 α) := by
  rw [hasConvergenceOrderAt_iff] at hΦ
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp hΦ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hC₀
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_one : 1 ≤ C := le_max_right C₀ 1
  set δ : ℝ := min r (2 * C)⁻¹
  have hδ_pos : 0 < δ := lt_min hr (inv_pos.mpr (by positivity))
  have hδ_le_one : δ ≤ 1 :=
    (min_le_right r (2 * C)⁻¹).trans (inv_le_one_of_one_le₀ (by linarith))
  have hCδ : C * δ ^ (p - 1) ≤ 1 / 2 := by
    have hpow : δ ^ (p - 1) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_one (by lia)
    rw [pow_one] at hpow
    calc C * δ ^ (p - 1)
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hpow hC_pos.le
      _ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right r _) hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  have hstep : ∀ x, ‖x - α‖ < r → ‖Φ x - α‖ ≤ C * ‖x - α‖ ^ p := fun x hx ↦ by
    have hx_mem : x ∈ Metric.ball α r := by rwa [mem_ball_iff_norm]
    calc ‖Φ x - α‖
      _ ≤ C₀ * ‖(x - α) ^ p‖ := hball hx_mem
      _ = C₀ * ‖x - α‖ ^ p := by rw [norm_pow]
      _ ≤ C * ‖x - α‖ ^ p :=
        mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (pow_nonneg (norm_nonneg _) p)
  refine ⟨δ, hδ_pos, C, hC_pos.le, fun x₀ hx₀ ↦ ?_⟩
  have hgeom : ∀ k : ℕ, ‖Φ^[k] x₀ - α‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - α‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_δ : ‖Φ^[k] x₀ - α‖ < δ := by
        have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        exact (ih.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans_lt
          (by rwa [one_mul])
      rw [Function.iterate_succ_apply']
      have hp_split : p = p - 1 + 1 := (Nat.sub_add_cancel (by lia : 1 ≤ p)).symm
      calc ‖Φ (Φ^[k] x₀) - α‖
        _ ≤ C * ‖Φ^[k] x₀ - α‖ ^ p := hstep (Φ^[k] x₀) (hk_δ.trans_le (min_le_left r _))
        _ = (C * ‖Φ^[k] x₀ - α‖ ^ (p - 1)) * ‖Φ^[k] x₀ - α‖ := by
          conv_lhs => rw [hp_split, pow_succ]
          rw [← mul_assoc]
        _ ≤ (1 / 2 : ℝ) * ‖Φ^[k] x₀ - α‖ :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hk_δ.le (p - 1)) hC_pos.le).trans hCδ)
            (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x₀ - α‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x₀ - α‖ := by rw [pow_succ']; ring
  have hinvar : ∀ k : ℕ, ‖Φ^[k] x₀ - α‖ < δ := fun k ↦ by
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact ((hgeom k).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans_lt
      (by rwa [one_mul])
  refine ⟨hinvar, fun k ↦ ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact hstep (Φ^[k] x₀) ((hinvar k).trans_le (min_le_left r _))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hgeom ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x₀ - α‖

end ConvergenceOrder

/-! ### Concrete benchmark: Newton's method on `x^2 - α^2` -/

section Benchmark

/-- Concrete benchmark for the jet and error-constant calculus: Newton's iteration
`Φ(x) = x - (x^2 - α^2) / (2 x)` at a nonzero root `α` has exact asymptotic error constant
`(2 * α)⁻¹` at quadratic order `p = 2`. -/
theorem hasAsymptoticErrorConst_newton_sq_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {α : 𝕜} (hα : α ≠ 0) :
    HasAsymptoticErrorConst (fun x ↦ x - (x ^ 2 - α ^ 2) / (2 * x)) α 2 (2 * α)⁻¹ := by
  set P : Polynomial 𝕜 := Polynomial.C α + Polynomial.monomial 2 (2 * α)⁻¹
  have hjet : HasJetAt (fun x ↦ x - (x ^ 2 - α ^ 2) / (2 * x)) α 2 P := by
    rw [hasJetAt_def]
    have hcont : ContinuousAt (fun x : 𝕜 ↦ -(2 * α * x)⁻¹) α :=
      ((continuousAt_const.mul continuousAt_id).inv₀
        (mul_ne_zero (mul_ne_zero two_ne_zero hα) hα)).neg
    have hprod := (isBigO_one_of_continuousAt hcont).mul
      (isBigO_refl (fun x ↦ (x - α) ^ 3) (𝓝 α))
    simp only [one_mul] at hprod
    refine hprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_nhds hα] with x hx
    dsimp [P]
    rw [eval_add, eval_C, eval_monomial]
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    field_simp [hα, hx, h2]
    ring
  have hc2 : P.coeff 2 = (2 * α)⁻¹ := by simp [P]
  refine hc2 ▸ hjet.hasAsymptoticErrorConst (by decide) le_rfl ?_ ?_
  · simp [P]
  · intro j hj1 hj2
    obtain rfl : j = 1 := by lia
    simp [P, coeff_monomial]

/-- Sharpness witness: Newton's iteration on `x^2 - α^2` at `α ≠ 0` is strictly quadratic and does
not achieve cubic convergence order `3`. -/
theorem not_hasConvergenceOrderAt_newton_sq_sub_three {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {α : 𝕜} (hα : α ≠ 0) :
    ¬ HasConvergenceOrderAt (fun x ↦ x - (x ^ 2 - α ^ 2) / (2 * x)) α 3 :=
  (hasAsymptoticErrorConst_newton_sq_sub hα).not_hasConvergenceOrderAt_succ
    (inv_ne_zero (mul_ne_zero two_ne_zero hα))

end Benchmark

end PaperLib.NumericalAnalysis
