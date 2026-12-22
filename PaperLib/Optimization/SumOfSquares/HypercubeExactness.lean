module

public import PaperLib.Optimization.SumOfSquares.BooleanHypercube

import PaperLib.Optimization.Qubo.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Exactness of Sum-of-Squares Hierarchies on the Boolean Hypercube

Reusable sum-of-squares (SOS) exactness theory on the Boolean hypercube `{0, 1}^σ`:

1. **Boolean hypercube Lagrange indicator polynomials**: `boolToRealVec`, `hypercubeIndicator`
   (without requiring `[DecidableEq σ]`), evaluation Kronecker deltas, degree bound `≤ |σ|`,
   `rename` covariance, idempotence `(hypercubeIndicator b)^2 - hypercubeIndicator b` in the
   hypercube ideal, and `IsHypercubeIdealSOS (Fintype.card σ - 1) (hypercubeIndicator b)`.
2. **Exact Boolean multilinear reduction modulo `⟨X i ^ 2 - X i⟩`**: `IsMultilinear`, support
   uniqueness `eq_zero_of_isMultilinear_of_eval_eq_zero`, Lagrange interpolation identity
   `eq_sum_hypercubeIndicator_of_isMultilinear`, degree-preserving multilinear reduction
   `exists_multilinear_add_hypercubeIdeal`, and `hypercube_lagrange_reduction`.
3. **Unconstrained and constrained Boolean hypercube SOS exactness**: exactness theorems
   `isHypercubeIdealSOS_of_eval_nonneg` (order `d ≥ |σ| - 1`),
   `isConstrainedHypercubeSOS_of_eval_nonneg` (order `d ≥ |σ|` with degree guard
   `2 * |σ| + deg(g) ≤ 2 * d + 2`), and the degree-`≤ 2` constraint specialization
   `isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two`.
4. **Nontrivial `Fin 2` witnesses**: positive exactness witnesses, negative membership witness
   `¬ IsHypercubeIdealSOS 1 (-X 0)`, and degree-`0` sharpness witness showing `Fintype.card σ ≤ d`
   is necessary for constrained exactness.

## Main declarations

- `Optimization.SumOfSquares.boolToRealVec`,
  `Optimization.SumOfSquares.boolToRealVec_def`,
  `Optimization.SumOfSquares.boolToRealVec_apply`,
  `Optimization.SumOfSquares.boolToRealVec_injective`,
  `Optimization.SumOfSquares.isBinaryVec_boolToRealVec`,
  `Optimization.SumOfSquares.exists_boolToRealVec_eq_of_isBinaryVec`,
  `Optimization.SumOfSquares.hypercubeIndicator`,
  `Optimization.SumOfSquares.hypercubeIndicator_def`,
  `Optimization.SumOfSquares.eval_hypercubeIndicator_boolToRealVec`,
  `Optimization.SumOfSquares.eval_hypercubeIndicator_eq_ite_of_isBinaryVec`,
  `Optimization.SumOfSquares.totalDegree_hypercubeIndicator_le`,
  `Optimization.SumOfSquares.rename_hypercubeIndicator`,
  `Optimization.SumOfSquares.hypercubeIndicator_sq_sub_self`,
  `Optimization.SumOfSquares.isHypercubeIdealSOS_hypercubeIndicator`.
- `Optimization.SumOfSquares.IsMultilinear`,
  `Optimization.SumOfSquares.isMultilinear_def`,
  `Optimization.SumOfSquares.isMultilinear_iff`,
  `Optimization.SumOfSquares.isMultilinear_hypercubeIndicator`,
  `Optimization.SumOfSquares.eq_zero_of_isMultilinear_of_eval_eq_zero`,
  `Optimization.SumOfSquares.eq_sum_hypercubeIndicator_of_isMultilinear`,
  `Optimization.SumOfSquares.exists_multilinear_add_hypercubeIdeal`,
  `Optimization.SumOfSquares.hypercube_lagrange_reduction`.
- `Optimization.SumOfSquares.isHypercubeIdealSOS_of_eval_nonneg`,
  `Optimization.SumOfSquares.isHypercubeIdealSOS_iff_eval_nonneg_of_card_sub_one_le`,
  `Optimization.SumOfSquares.isConstrainedHypercubeSOS_of_eval_nonneg`,
  `Optimization.SumOfSquares.isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.isConstrainedHypercubeSOS_iff_eval_nonneg_of_totalDegree_le_two`.
- `Optimization.SumOfSquares.isConstrainedHypercubeSOS_exact_fin_two`,
  `Optimization.SumOfSquares.isHypercubeIdealSOS_hypercubeIndicator_fin_two`,
  `Optimization.SumOfSquares.not_isHypercubeIdealSOS_neg_X_zero_fin_two`,
  `Optimization.SumOfSquares.not_isConstrainedHypercubeSOS_deg_zero_fin_two`.

## References

* Adam Kurpisz, Aaron Potechin, Elias Wirth, *SoS Certification for Symmetric Quadratic
  Functions and Its Connection to Constrained Boolean Hypercube Optimization*, arXiv:2107.04100
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial

namespace Optimization.SumOfSquares

/-! ### Boolean hypercube embeddings and Lagrange indicator polynomials -/

section Indicators

/-- Embed a Boolean vector `b : σ → Bool` into `{0, 1}^σ ⊆ ℝ^σ` by sending `true ↦ 1` and
`false ↦ 0`. -/
def boolToRealVec {σ : Type*} (b : σ → Bool) : σ → ℝ := fun i ↦ if b i then 1 else 0

/-- Definitional formula for `Optimization.SumOfSquares.boolToRealVec`. -/
lemma boolToRealVec_def {σ : Type*} (b : σ → Bool) :
    boolToRealVec b = fun i ↦ if b i then 1 else 0 := rfl

/-- Coordinate evaluation of `Optimization.SumOfSquares.boolToRealVec`. -/
@[simp, grind =] lemma boolToRealVec_apply {σ : Type*} (b : σ → Bool) (i : σ) :
    boolToRealVec b i = if b i then 1 else 0 := rfl

/-- `Optimization.SumOfSquares.boolToRealVec` is injective. -/
theorem boolToRealVec_injective {σ : Type*} :
    Function.Injective (boolToRealVec (σ := σ)) := by
  intro b c hbc
  ext i
  have hi := congrFun hbc i
  cases hb : b i <;> cases hc : c i <;> simp_all [boolToRealVec_apply]

/-- Equality of Boolean embeddings reduces to equality of Boolean vectors. -/
@[simp] theorem boolToRealVec_inj {σ : Type*} {b c : σ → Bool} :
    boolToRealVec b = boolToRealVec c ↔ b = c :=
  boolToRealVec_injective.eq_iff

/-- Every Boolean embedding `boolToRealVec b` is a binary vector in `{0, 1}^σ`. -/
theorem isBinaryVec_boolToRealVec {σ : Type*} (b : σ → Bool) :
    PaperLib.UnitCommitment.IsBinaryVec (boolToRealVec b) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    cases b i <;> simp [boolToRealVec_apply]

/-- Every binary vector `x : σ → ℝ` arises as `boolToRealVec b` for some `b : σ → Bool`. -/
theorem exists_boolToRealVec_eq_of_isBinaryVec {σ : Type*} {x : σ → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) : ∃ b : σ → Bool, boolToRealVec b = x := by
  classical
  refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [boolToRealVec_apply, h0]
  · simp [boolToRealVec_apply, h1]

/-- Every binary vector `x : σ → ℝ` arises as `boolToRealVec b` for a unique `b : σ → Bool`. -/
theorem existsUnique_boolToRealVec_eq_of_isBinaryVec {σ : Type*} {x : σ → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) : ∃! b : σ → Bool, boolToRealVec b = x := by
  obtain ⟨b, hb⟩ := exists_boolToRealVec_eq_of_isBinaryVec hx
  exact ⟨b, hb, fun c hc ↦ boolToRealVec_injective (hc.trans hb.symm)⟩

/-- Lagrange indicator polynomial on `{0, 1}^σ` at vertex `b : σ → Bool`:
`∏ i : σ, if b i then X i else 1 - X i`. -/
noncomputable def hypercubeIndicator {σ : Type*} [Fintype σ] (b : σ → Bool) :
    MvPolynomial σ ℝ :=
  ∏ i : σ, if b i then X i else 1 - X i

/-- Definitional formula for `Optimization.SumOfSquares.hypercubeIndicator`. -/
lemma hypercubeIndicator_def {σ : Type*} [Fintype σ] (b : σ → Bool) :
    hypercubeIndicator b = ∏ i : σ, if b i then X i else 1 - X i := rfl

/-- Evaluating `hypercubeIndicator b` at `boolToRealVec c` returns `1` when `c = b` and `0`
otherwise. -/
@[simp, grind =] lemma eval_hypercubeIndicator_boolToRealVec {σ : Type*} [Fintype σ]
    (c b : σ → Bool) :
    eval (boolToRealVec c) (hypercubeIndicator b) = if c = b then 1 else 0 := by
  rw [hypercubeIndicator_def, map_prod]
  by_cases hcb : c = b
  · subst hcb
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases hc : c i <;> simp [boolToRealVec_apply, hc]
  · simp only [hcb, ↓reduceIte]
    have hne : ∃ i : σ, c i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hcb (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hc : c i <;> cases hb : b i <;> simp_all [boolToRealVec_apply]

/-- On any binary vector `x : σ → ℝ`, `hypercubeIndicator b` evaluates to `1` if
`x = boolToRealVec b` and `0` otherwise. -/
theorem eval_hypercubeIndicator_eq_ite_of_isBinaryVec {σ : Type*} [Fintype σ]
    {x : σ → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) (b : σ → Bool) :
    eval x (hypercubeIndicator b) =
      @ite ℝ (x = boolToRealVec b) (Classical.propDecidable _) 1 0 := by
  obtain ⟨c, rfl⟩ := exists_boolToRealVec_eq_of_isBinaryVec hx
  rw [eval_hypercubeIndicator_boolToRealVec]
  by_cases hcb : c = b
  · simp [hcb]
  · have hne : boolToRealVec c ≠ boolToRealVec b := fun h ↦ hcb (boolToRealVec_injective h)
    simp [hcb, hne]

private lemma totalDegree_boolFactor_le {σ : Type*} (b : σ → Bool) (i : σ) :
    (if b i then (X i : MvPolynomial σ ℝ) else 1 - X i).totalDegree ≤ 1 := by
  cases b i
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp [totalDegree_X]))
  · simp [totalDegree_X]

/-- Each Boolean hypercube indicator polynomial has total degree at most `Fintype.card σ`. -/
theorem totalDegree_hypercubeIndicator_le {σ : Type*} [Fintype σ] (b : σ → Bool) :
    (hypercubeIndicator b).totalDegree ≤ Fintype.card σ := by
  rw [hypercubeIndicator_def]
  refine (totalDegree_finsetProd Finset.univ _).trans ?_
  calc
    ∑ i : σ, (if b i then (X i : MvPolynomial σ ℝ) else 1 - X i).totalDegree
        ≤ ∑ _i : σ, 1 := Finset.sum_le_sum fun i _ ↦ totalDegree_boolFactor_le b i
    _ = Fintype.card σ := by simp

/-- Variable bijection covariance of `Optimization.SumOfSquares.hypercubeIndicator`. -/
theorem rename_hypercubeIndicator {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (b : σ → Bool) :
    MvPolynomial.rename e (hypercubeIndicator b) = hypercubeIndicator (b ∘ e.symm) := by
  rw [hypercubeIndicator_def, hypercubeIndicator_def, map_prod]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
    (Equiv.prod_comp e
      fun j : τ ↦ if b (e.symm j) then (X j : MvPolynomial τ ℝ) else 1 - X j)
  cases hb : b i <;> simp [hb]

private lemma boolFactor_sq_sub_self {σ : Type*} (b : σ → Bool) (i : σ) :
    (if b i then (X i : MvPolynomial σ ℝ) else 1 - X i) ^ 2 -
        (if b i then X i else 1 - X i) =
      X i ^ 2 - X i := by
  cases b i
  · simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · simp

private lemma exists_hypercubeIdeal_prod_boolFactor_sq_sub_self {σ : Type*} [Fintype σ]
    (b : σ → Bool) : ∀ S : Finset σ, S.Nonempty → ∃ r : σ → MvPolynomial σ ℝ,
      (∀ i : σ, (r i).totalDegree ≤ 2 * (S.card - 1)) ∧
        (∏ a ∈ S, if b a then (X a : MvPolynomial σ ℝ) else 1 - X a) ^ 2 -
            (∏ a ∈ S, if b a then X a else 1 - X a) =
          ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  let ℓ : σ → MvPolynomial σ ℝ := fun a ↦ if b a then X a else 1 - X a
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨rT, hrT_deg, hrT_eq⟩ := ih hT
      let p : MvPolynomial σ ℝ := ∏ t ∈ T, ℓ t
      have hp_deg : p.totalDegree ≤ T.card := by
        refine (totalDegree_finsetProd T _).trans ?_
        calc
          ∑ t ∈ T, (ℓ t).totalDegree ≤ ∑ _t ∈ T, 1 :=
              Finset.sum_le_sum fun t _ ↦ totalDegree_boolFactor_le b t
          _ = T.card := by simp
      have hcard_pos : 1 ≤ T.card := Finset.one_le_card.mpr hT
      have hcard_ins : (insert a T).card - 1 = T.card := by
        rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      refine ⟨fun i ↦ ℓ a ^ 2 * rT i + if i = a then p else 0, fun i ↦ ?_, ?_⟩
      · rw [hcard_ins]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · have hla2 : (ℓ a ^ 2).totalDegree ≤ 2 :=
            (totalDegree_pow _ 2).trans
              ((Nat.mul_le_mul_left 2 (totalDegree_boolFactor_le b a)).trans_eq (mul_one 2))
          have hrt := hrT_deg i
          exact (totalDegree_mul _ _).trans (by omega)
        · split_ifs
          · exact hp_deg.trans (by omega)
          · simp
      · rw [Finset.prod_insert ha,
          show (ℓ a * p) ^ 2 - ℓ a * p = ℓ a ^ 2 * (p ^ 2 - p) + p * (ℓ a ^ 2 - ℓ a) by ring,
          hrT_eq, boolFactor_sq_sub_self b a, Finset.mul_sum]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact congrArg (· + p * (X a ^ 2 - X a)) (Finset.sum_congr rfl fun i _ ↦ by ring)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨fun i ↦ if i = a then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
      rw [Finset.prod_insert ha, Finset.prod_empty, mul_one]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact boolFactor_sq_sub_self b a

/-- Each Boolean hypercube indicator is idempotent modulo `⟨X i ^ 2 - X i⟩` with multipliers of
total degree at most `2 * (Fintype.card σ - 1)`. -/
theorem hypercubeIndicator_sq_sub_self {σ : Type*} [Fintype σ] (b : σ → Bool) :
    ∃ r : σ → MvPolynomial σ ℝ,
      (∀ i : σ, (r i).totalDegree ≤ 2 * (Fintype.card σ - 1)) ∧
        (hypercubeIndicator b) ^ 2 - hypercubeIndicator b = ∑ i : σ, r i * (X i ^ 2 - X i) := by
  by_cases hne : (Finset.univ : Finset σ).Nonempty
  · obtain ⟨r, hr_deg, hr_eq⟩ :=
      exists_hypercubeIdeal_prod_boolFactor_sq_sub_self b Finset.univ hne
    refine ⟨r, fun i ↦ by simpa only [Finset.card_univ] using hr_deg i, ?_⟩
    simpa only [hypercubeIndicator_def] using hr_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun _ ↦ by simp, ?_⟩
    simp [hypercubeIndicator_def, hne]

/-- Every Boolean hypercube indicator `hypercubeIndicator b` belongs to the hypercube ideal SOS cone
of order `Fintype.card σ - 1`. -/
theorem isHypercubeIdealSOS_hypercubeIndicator {σ : Type*} [Fintype σ] (b : σ → Bool) :
    IsHypercubeIdealSOS (Fintype.card σ - 1) (hypercubeIndicator b) := by
  obtain ⟨r, hr_deg, hr_eq⟩ := hypercubeIndicator_sq_sub_self b
  have hdeg : (hypercubeIndicator b).totalDegree ≤ (Fintype.card σ - 1) + 1 :=
    (totalDegree_hypercubeIndicator_le b).trans (by omega)
  refine isHypercubeIdealSOS_iff.mpr
    ⟨(hypercubeIndicator b) ^ 2, fun i ↦ -r i, isBoundedDegreeSOS_sq hdeg, fun i ↦ ?_, ?_⟩
  · simpa only [totalDegree_neg] using hr_deg i
  · simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← hr_eq]
    ring

end Indicators

/-! ### Boolean multilinear polynomials and exact reduction modulo `⟨X i ^ 2 - X i⟩` -/

section MultilinearReduction

/-- A polynomial `p : MvPolynomial σ ℝ` is *multilinear* if every exponent vector `μ ∈ p.support`
has coordinate degree `μ i ≤ 1` for all `i : σ`. -/
def IsMultilinear {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ μ ∈ p.support, ∀ i : σ, μ i ≤ 1

/-- Definitional formula for `Optimization.SumOfSquares.IsMultilinear`. -/
lemma isMultilinear_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    IsMultilinear p = (∀ μ ∈ p.support, ∀ i : σ, μ i ≤ 1) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsMultilinear`. -/
@[simp, grind =] lemma isMultilinear_iff {σ : Type*} {p : MvPolynomial σ ℝ} :
    IsMultilinear p ↔ ∀ μ ∈ p.support, ∀ i : σ, μ i ≤ 1 := Iff.rfl

/-- The zero polynomial is multilinear. -/
theorem isMultilinear_zero {σ : Type*} : IsMultilinear (0 : MvPolynomial σ ℝ) := fun _ hμ ↦ by
  simp at hμ

/-- Every constant polynomial is multilinear. -/
theorem isMultilinear_C {σ : Type*} (c : ℝ) : IsMultilinear (C c : MvPolynomial σ ℝ) := by
  classical
  intro μ hμ i
  have hmem : μ ∈ ({0} : Finset (σ →₀ ℕ)) := by
    by_cases hc : c = 0
    · simp [hc] at hμ
    · simpa [support_C, hc] using hμ
  rw [Finset.mem_singleton.mp hmem]
  simp

/-- The constant polynomial `1` is multilinear. -/
theorem isMultilinear_one {σ : Type*} : IsMultilinear (1 : MvPolynomial σ ℝ) := by
  simpa only [map_one] using isMultilinear_C (σ := σ) 1

/-- Every coordinate variable `X i` is multilinear. -/
theorem isMultilinear_X {σ : Type*} (i : σ) : IsMultilinear (X i : MvPolynomial σ ℝ) := by
  classical
  intro μ hμ j
  rw [support_X, Finset.mem_singleton] at hμ
  subst hμ
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- A monomial `monomial μ c` is multilinear whenever `μ j ≤ 1` for all `j`. -/
theorem isMultilinear_monomial {σ : Type*} {μ : σ →₀ ℕ} (hμ : ∀ j : σ, μ j ≤ 1) (c : ℝ) :
    IsMultilinear (monomial μ c : MvPolynomial σ ℝ) := by
  classical
  intro ν hν j
  have hν_eq : ν = μ := Finset.mem_singleton.mp (support_monomial_subset hν)
  exact hν_eq ▸ hμ j

/-- Multilinear polynomials are closed under addition. -/
theorem IsMultilinear.add {σ : Type*} {p q : MvPolynomial σ ℝ}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p + q) := by
  classical
  intro μ hμ i
  rcases Finset.mem_union.mp (support_add hμ) with h | h
  · exact hp μ h i
  · exact hq μ h i

/-- Multilinear polynomials are closed under negation. -/
theorem IsMultilinear.neg {σ : Type*} {p : MvPolynomial σ ℝ} (hp : IsMultilinear p) :
    IsMultilinear (-p) := fun μ hμ i ↦ hp μ (by simpa only [support_neg] using hμ) i

/-- Multilinear polynomials are closed under subtraction. -/
theorem IsMultilinear.sub {σ : Type*} {p q : MvPolynomial σ ℝ}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Multilinear polynomials are closed under real scalar multiplication. -/
theorem IsMultilinear.smul {σ : Type*} (c : ℝ) {p : MvPolynomial σ ℝ} (hp : IsMultilinear p) :
    IsMultilinear (c • p) := fun μ hμ i ↦ hp μ (support_smul hμ) i

/-- Multilinear polynomials are closed under multiplication by constants `C c`. -/
theorem IsMultilinear.C_mul {σ : Type*} (c : ℝ) {p : MvPolynomial σ ℝ} (hp : IsMultilinear p) :
    IsMultilinear (C c * p) := by
  rw [← smul_eq_C_mul]
  exact hp.smul c

/-- Multilinear polynomials are closed under finite sums. -/
theorem IsMultilinear.sum {σ ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ k ∈ s, IsMultilinear (f k)) : IsMultilinear (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Every multilinear polynomial in `[Fintype σ]` variables has total degree at most
`Fintype.card σ`. -/
theorem IsMultilinear.totalDegree_le {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : IsMultilinear p) : p.totalDegree ≤ Fintype.card σ := by
  refine Finset.sup_le fun μ hμ ↦ ?_
  calc
    μ.degree = ∑ i ∈ μ.support, μ i := rfl
    _ ≤ ∑ _i ∈ μ.support, 1 := Finset.sum_le_sum fun i _ ↦ hp μ hμ i
    _ = μ.support.card := by simp
    _ ≤ Fintype.card σ := Finset.card_le_univ _

private lemma isMultilinear_prod_boolFactor {σ : Type*} (b : σ → Bool) :
    ∀ S : Finset σ,
      IsMultilinear (∏ i ∈ S, if b i then (X i : MvPolynomial σ ℝ) else 1 - X i) ∧
        ∀ μ ∈ (∏ i ∈ S, if b i then (X i : MvPolynomial σ ℝ) else 1 - X i).support,
          ∀ j ∉ S, μ j = 0 := by
  classical
  let ℓ : σ → MvPolynomial σ ℝ := fun a ↦ if b a then X a else 1 - X a
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa only [Finset.prod_empty] using isMultilinear_one, fun μ hμ j _ ↦ ?_⟩
    have hmem : μ ∈ ({0} : Finset (σ →₀ ℕ)) := by simpa using hμ
    simp [Finset.mem_singleton.mp hmem]
  | @insert a T ha ih =>
    rcases ih with ⟨ih_ml, ih_supp⟩
    have hℓ_supp : ∀ α ∈ (ℓ a).support, α = 0 ∨ α = Finsupp.single a 1 := fun α hα ↦ by
      cases hba : b a
      · have hℓa : ℓ a = 1 - X a := by simp [ℓ, hba]
        rw [hℓa] at hα
        rcases Finset.mem_union.mp (support_sub σ 1 (X a) hα) with h1 | hX
        · left
          have : α ∈ ({0} : Finset (σ →₀ ℕ)) := by simpa using h1
          exact Finset.mem_singleton.mp this
        · right
          rw [support_X, Finset.mem_singleton] at hX
          exact hX
      · have hℓa : ℓ a = X a := by simp [ℓ, hba]
        rw [hℓa, support_X, Finset.mem_singleton] at hα
        exact Or.inr hα
    rw [Finset.prod_insert ha]
    refine ⟨fun ν hν i ↦ ?_, fun ν hν j hj ↦ ?_⟩
    · rcases Finset.mem_add.mp (support_mul _ _ hν) with ⟨α, hα, β, hβ, rfl⟩
      rw [add_apply]
      rcases hℓ_supp α hα with rfl | rfl
      · simpa using ih_ml β hβ i
      · by_cases hi : i = a
        · subst hi
          simp [ih_supp β hβ i ha]
        · simp [Finsupp.single_eq_of_ne hi, ih_ml β hβ i]
    · rcases Finset.mem_add.mp (support_mul _ _ hν) with ⟨α, hα, β, hβ, rfl⟩
      have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a T)
      have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [add_apply, ih_supp β hβ j hjT, add_zero]
      rcases hℓ_supp α hα with rfl | rfl
      · rfl
      · simp [Finsupp.single_eq_of_ne hja]

/-- Every Boolean hypercube indicator polynomial `hypercubeIndicator b` is multilinear. -/
theorem isMultilinear_hypercubeIndicator {σ : Type*} [Fintype σ] (b : σ → Bool) :
    IsMultilinear (hypercubeIndicator b) :=
  (isMultilinear_prod_boolFactor b Finset.univ).1

/-- **Uniqueness on `{0, 1}^σ`**: a multilinear polynomial `q : MvPolynomial σ ℝ` that vanishes at
every Boolean point `boolToRealVec b` is identically zero. -/
theorem eq_zero_of_isMultilinear_of_eval_eq_zero {σ : Type*} {q : MvPolynomial σ ℝ}
    (hq : IsMultilinear q) (heval : ∀ b : σ → Bool, eval (boolToRealVec b) q = 0) :
    q = 0 := by
  classical
  by_contra hq0
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  obtain ⟨μ₀, hμ₀, hmin⟩ :=
    Finset.exists_min_image q.support (fun μ : σ →₀ ℕ ↦ μ.support.card) hne
  let b : σ → Bool := fun i ↦ decide (i ∈ μ₀.support)
  have hterm : ∀ μ ∈ q.support,
      ∏ i ∈ μ.support, boolToRealVec b i ^ μ i = if μ = μ₀ then 1 else 0 := by
    intro μ hμ
    by_cases hμ_eq : μ = μ₀
    · subst hμ_eq
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hb : b i = true := decide_eq_true hi
      simp [boolToRealVec_apply, hb]
    · simp only [hμ_eq, ↓reduceIte]
      have hnot_sub : ¬ μ.support ⊆ μ₀.support := by
        intro hsub
        have hsupp_eq : μ.support = μ₀.support :=
          Finset.eq_of_subset_of_card_le hsub (hmin μ hμ)
        apply hμ_eq
        ext i
        by_cases hi : i ∈ μ₀.support
        · have hi_μ : i ∈ μ.support := hsupp_eq ▸ hi
          have h1 : 1 ≤ μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_μ)
          have h2 : 1 ≤ μ₀ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have h3 : μ i ≤ 1 := hq μ hμ i
          have h4 : μ₀ i ≤ 1 := hq μ₀ hμ₀ i
          omega
        · have hi_μ : i ∉ μ.support := hsupp_eq ▸ hi
          rw [Finsupp.notMem_support_iff.mp hi_μ, Finsupp.notMem_support_iff.mp hi]
      obtain ⟨i, hi_μ, hi_μ₀⟩ := Finset.not_subset.mp hnot_sub
      refine Finset.prod_eq_zero hi_μ ?_
      have hb : b i = false := decide_eq_false hi_μ₀
      have hpos : μ i ≠ 0 := Finsupp.mem_support_iff.mp hi_μ
      simp [boolToRealVec_apply, hb, zero_pow hpos]
  have hev := heval b
  rw [eval_eq] at hev
  have hsum : ∑ μ ∈ q.support, q.coeff μ * ∏ i ∈ μ.support, boolToRealVec b i ^ μ i =
      q.coeff μ₀ := by
    calc
      ∑ μ ∈ q.support, q.coeff μ * ∏ i ∈ μ.support, boolToRealVec b i ^ μ i
          = ∑ μ ∈ q.support, (if μ = μ₀ then q.coeff μ else 0) :=
              Finset.sum_congr rfl fun μ hμ ↦ by rw [hterm μ hμ]; split_ifs <;> simp
      _ = q.coeff μ₀ := by simp [hμ₀]
  rw [hsum] at hev
  exact (mem_support_iff.mp hμ₀) hev

/-- Two multilinear polynomials that agree at every Boolean point `boolToRealVec b` are equal. -/
theorem eq_of_isMultilinear_of_eval_eq {σ : Type*} {p q : MvPolynomial σ ℝ}
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (heval : ∀ b : σ → Bool, eval (boolToRealVec b) p = eval (boolToRealVec b) q) : p = q :=
  sub_eq_zero.mp <| eq_zero_of_isMultilinear_of_eval_eq_zero (hp.sub hq) fun b ↦ by
    simp [map_sub, heval b]

/-- **Boolean Lagrange Interpolation**: every multilinear polynomial over `[Fintype σ]` equals
`∑ b : σ → Bool, C (eval (boolToRealVec b) p) * hypercubeIndicator b`. -/
theorem eq_sum_hypercubeIndicator_of_isMultilinear {σ : Type*} [Fintype σ]
    [Fintype (σ → Bool)] {p : MvPolynomial σ ℝ} (hp : IsMultilinear p) :
    p = ∑ b : σ → Bool, C (eval (boolToRealVec b) p) * hypercubeIndicator b := by
  refine eq_of_isMultilinear_of_eval_eq hp
    (IsMultilinear.sum fun b _ ↦ (isMultilinear_hypercubeIndicator b).C_mul _) fun c ↦ ?_
  rw [map_sum]
  simp only [map_mul, eval_C, eval_hypercubeIndicator_boolToRealVec]
  symm
  calc
    ∑ b : σ → Bool, eval (boolToRealVec b) p * (if c = b then (1 : ℝ) else 0)
        = ∑ b : σ → Bool, (if b = c then eval (boolToRealVec c) p else 0) :=
            Finset.sum_congr rfl fun b _ ↦ by
              by_cases hcb : c = b
              · subst hcb; simp
              · simp [hcb, Ne.symm hcb]
    _ = eval (boolToRealVec c) p := by simp

/-- The Boolean hypercube indicators form a partition of unity:
`∑ b : σ → Bool, hypercubeIndicator b = 1`. -/
theorem sum_hypercubeIndicator_eq_one {σ : Type*} [Fintype σ] [Fintype (σ → Bool)] :
    ∑ b : σ → Bool, hypercubeIndicator (σ := σ) b = 1 := by
  simpa only [map_one, one_mul] using
    (eq_sum_hypercubeIndicator_of_isMultilinear (σ := σ) isMultilinear_one).symm

private lemma exists_multilinear_monomial_add_hypercubeIdeal {σ : Type*} [Fintype σ] :
    ∀ (n : ℕ) (μ : σ →₀ ℕ), μ.degree = n →
      ∃ (m_ml : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
        IsMultilinear m_ml ∧ m_ml.totalDegree ≤ n ∧
          (∀ i : σ, (r i).totalDegree ≤ n - 2) ∧
          monomial μ (1 : ℝ) = m_ml + ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μ hdeg
    by_cases hml : ∀ i : σ, μ i ≤ 1
    · refine ⟨monomial μ (1 : ℝ), 0, isMultilinear_monomial hml 1, ?_, fun _ ↦ by simp, by simp⟩
      exact (totalDegree_monomial_le μ 1).trans hdeg.le
    · push Not at hml
      obtain ⟨i, hi⟩ := hml
      let μ₁ : σ →₀ ℕ := μ - Finsupp.single i 1
      let μ₂ : σ →₀ ℕ := μ - Finsupp.single i 2
      have h1 : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (by omega)
      have h2 : Finsupp.single i 2 ≤ μ := Finsupp.single_le_iff.mpr hi
      have hm1 : μ₁ + Finsupp.single i 1 = μ := tsub_add_cancel_of_le h1
      have hm2 : μ₂ + Finsupp.single i 2 = μ := tsub_add_cancel_of_le h2
      have hμ21 : μ₂ + Finsupp.single i 1 = μ₁ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [μ₁, μ₂]; omega
        · simp [μ₁, μ₂, Finsupp.single_eq_of_ne hj]
      have hdeg1 : μ₁.degree + 1 = n := by
        rw [← hdeg, ← hm1, map_add, Finsupp.degree_single]
      have hdeg2 : μ₂.degree + 2 = n := by
        rw [← hdeg, ← hm2, map_add, Finsupp.degree_single]
      obtain ⟨m_ml, r₁, hm_ml, hm_deg, hr₁_deg, h_eq⟩ := ih μ₁.degree (by omega) μ₁ rfl
      have hdiff : monomial μ (1 : ℝ) - monomial μ₁ (1 : ℝ) =
          monomial μ₂ (1 : ℝ) * (X i ^ 2 - X i) := by
        have hsq : (X i : MvPolynomial σ ℝ) ^ 2 = monomial (Finsupp.single i 2) 1 := by
          rw [X_pow_eq_monomial]
        have hX1 : (X i : MvPolynomial σ ℝ) = monomial (Finsupp.single i 1) 1 := rfl
        rw [← hm2, ← hμ21, hsq, hX1, mul_sub, monomial_mul_monomial, monomial_mul_monomial, one_mul]
      refine ⟨m_ml, fun j ↦ r₁ j + if j = i then monomial μ₂ (1 : ℝ) else 0,
        hm_ml, hm_deg.trans (by omega), fun j ↦ ?_, ?_⟩
      · refine (totalDegree_add _ _).trans (max_le ((hr₁_deg j).trans (by omega)) ?_)
        split_ifs
        · exact (totalDegree_monomial_le μ₂ 1).trans (show μ₂.degree ≤ n - 2 by omega)
        · simp
      · have heq_add : monomial μ (1 : ℝ) =
            monomial μ₁ (1 : ℝ) + monomial μ₂ (1 : ℝ) * (X i ^ 2 - X i) := by
          rw [← hdiff]; ring
        rw [heq_add, h_eq]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring

/-- **Exact Boolean Multilinear Reduction**: every polynomial `p : MvPolynomial σ ℝ` over
`[Fintype σ]` decomposes as `p_ml + ∑ i, r i * (X i ^ 2 - X i)` with `IsMultilinear p_ml`,
`p_ml.totalDegree ≤ p.totalDegree`, and `(r i).totalDegree ≤ p.totalDegree - 2`. -/
theorem exists_multilinear_add_hypercubeIdeal {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) :
    ∃ (p_ml : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
      IsMultilinear p_ml ∧ p_ml.totalDegree ≤ p.totalDegree ∧
        (∀ i : σ, (r i).totalDegree ≤ p.totalDegree - 2) ∧
        p = p_ml + ∑ i : σ, r i * (X i ^ 2 - X i) := by
  classical
  have hterm : ∀ μ ∈ p.support, ∃ (m_ml : MvPolynomial σ ℝ) (r : σ → MvPolynomial σ ℝ),
      IsMultilinear m_ml ∧ m_ml.totalDegree ≤ μ.degree ∧
        (∀ i : σ, (r i).totalDegree ≤ μ.degree - 2) ∧
        monomial μ (1 : ℝ) = m_ml + ∑ i : σ, r i * (X i ^ 2 - X i) :=
    fun μ _ ↦ exists_multilinear_monomial_add_hypercubeIdeal μ.degree μ rfl
  choose m_ml r_μ hm_ml hm_deg hr_deg h_eq using fun μ (hμ : μ ∈ p.support) ↦ hterm μ hμ
  let p_ml : MvPolynomial σ ℝ :=
    ∑ μ ∈ p.support.attach, C (p.coeff μ.val) * m_ml μ.val μ.property
  let r : σ → MvPolynomial σ ℝ := fun i ↦
    ∑ μ ∈ p.support.attach, C (p.coeff μ.val) * r_μ μ.val μ.property i
  have hdeg_le : ∀ μ : p.support, μ.val.degree ≤ p.totalDegree :=
    fun μ ↦ le_totalDegree μ.property
  refine ⟨p_ml, r, IsMultilinear.sum fun μ _ ↦ (hm_ml μ.val μ.property).C_mul _,
    ?_, fun i ↦ ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun μ _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hm_deg μ.val μ.property).trans (hdeg_le μ)
  · refine totalDegree_finsetSum_le fun μ _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hr_deg μ.val μ.property i).trans (Nat.sub_le_sub_right (hdeg_le μ) 2)
  · have hp_as_sum :
        p = ∑ μ ∈ p.support.attach, C (p.coeff μ.val) * monomial μ.val (1 : ℝ) := by
      calc
        p = ∑ μ ∈ p.support, monomial μ (p.coeff μ) := p.as_sum
        _ = ∑ μ ∈ p.support.attach, monomial μ.val (p.coeff μ.val) :=
            (Finset.sum_attach _ _).symm
        _ = ∑ μ ∈ p.support.attach, C (p.coeff μ.val) * monomial μ.val (1 : ℝ) :=
            Finset.sum_congr rfl fun μ _ ↦ by rw [C_mul_monomial, mul_one]
    have hideal : ∑ i : σ, r i * (X i ^ 2 - X i) =
        ∑ μ ∈ p.support.attach,
          C (p.coeff μ.val) * ∑ i : σ, r_μ μ.val μ.property i * (X i ^ 2 - X i) := by
      simp_rw [r, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hp_as_sum, hideal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← mul_add, ← h_eq μ.val μ.property]

/-- **Boolean Hypercube Lagrange Reduction**: every polynomial `p : MvPolynomial σ ℝ` over
`[Fintype σ]` equals its Boolean Lagrange interpolant
`∑ b : σ → Bool, C (eval (boolToRealVec b) p) * hypercubeIndicator b` modulo ideal multiples
`∑ i, r i * (X i ^ 2 - X i)` with `(r i).totalDegree ≤ p.totalDegree - 2`. -/
theorem hypercube_lagrange_reduction {σ : Type*} [Fintype σ] [Fintype (σ → Bool)]
    (p : MvPolynomial σ ℝ) :
    ∃ r : σ → MvPolynomial σ ℝ,
      (∀ i : σ, (r i).totalDegree ≤ p.totalDegree - 2) ∧
        p = (∑ b : σ → Bool, C (eval (boolToRealVec b) p) * hypercubeIndicator b) +
          ∑ i : σ, r i * (X i ^ 2 - X i) := by
  obtain ⟨p_ml, r, hp_ml, -, hr_deg, hp_eq⟩ := exists_multilinear_add_hypercubeIdeal p
  have heval : ∀ b : σ → Bool, eval (boolToRealVec b) p = eval (boolToRealVec b) p_ml := fun b ↦ by
    have hideal : eval (boolToRealVec b) (∑ i : σ, r i * (X i ^ 2 - X i)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, map_sub, map_pow, eval_X, (isBinaryVec_boolToRealVec b).sq_eq i, sub_self,
        mul_zero]
    conv_lhs => rw [hp_eq]
    rw [map_add, hideal, add_zero]
  refine ⟨r, hr_deg, ?_⟩
  conv_lhs => rw [hp_eq]
  rw [eq_sum_hypercubeIndicator_of_isMultilinear hp_ml]
  refine congrArg (· + ∑ i : σ, r i * (X i ^ 2 - X i)) ?_
  exact Finset.sum_congr rfl fun b _ ↦ by rw [heval b]

end MultilinearReduction

/-! ### Unconstrained and constrained Boolean hypercube SOS exactness -/

section Exactness

private lemma isHypercubeIdealSOS_ideal_sum {σ : Type*} [Fintype σ] {d : ℕ}
    {r : σ → MvPolynomial σ ℝ} (hr : ∀ i : σ, (r i).totalDegree ≤ 2 * d) :
    IsHypercubeIdealSOS d (∑ i : σ, r i * (X i ^ 2 - X i)) :=
  IsHypercubeIdealSOS.sum fun i _ ↦ isHypercubeIdealSOS_ideal_mul (hr i) i

/-- **Unconstrained Boolean Hypercube SOS Exactness**: over `[Fintype σ]`, if
`Fintype.card σ - 1 ≤ d` and `f : MvPolynomial σ ℝ` has total degree at most `2 * (d + 1)` and
is nonnegative on all binary vectors `{0, 1}^σ`, then `f ∈ IsHypercubeIdealSOS d`. -/
theorem isHypercubeIdealSOS_of_eval_nonneg {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℝ} (hd : Fintype.card σ - 1 ≤ d)
    (hdeg : f.totalDegree ≤ 2 * (d + 1))
    (hf : ∀ x : σ → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → 0 ≤ eval x f) :
    IsHypercubeIdealSOS d f := by
  classical
  obtain ⟨r, hr_deg, hf_eq⟩ := hypercube_lagrange_reduction f
  rw [hf_eq]
  refine (IsHypercubeIdealSOS.sum fun b _ ↦ ?_).add
    (isHypercubeIdealSOS_ideal_sum fun i ↦ (hr_deg i).trans (by omega))
  rw [← smul_eq_C_mul]
  exact ((isHypercubeIdealSOS_hypercubeIndicator b).mono hd).smul
    (hf (boolToRealVec b) (isBinaryVec_boolToRealVec b))

/-- Exact equivalence for `IsHypercubeIdealSOS d f` when `Fintype.card σ - 1 ≤ d`. -/
theorem isHypercubeIdealSOS_iff_eval_nonneg_of_card_sub_one_le {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ ℝ} (hd : Fintype.card σ - 1 ≤ d) :
    IsHypercubeIdealSOS d f ↔
      f.totalDegree ≤ 2 * (d + 1) ∧
        ∀ x : σ → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → 0 ≤ eval x f :=
  ⟨fun hf ↦ ⟨hf.totalDegree_le, fun _ hx ↦ hf.eval_nonneg hx⟩,
    fun ⟨hdeg, hf⟩ ↦ isHypercubeIdealSOS_of_eval_nonneg hd hdeg hf⟩

/-- **Constrained Boolean Hypercube SOS Exactness**: over `[Fintype σ]`, if `Fintype.card σ ≤ d`,
`f.totalDegree ≤ 2 * d + 2`, every constraint `g ∈ G` satisfies
`2 * Fintype.card σ + g.totalDegree ≤ 2 * d + 2`, and `f` is nonnegative on all binary vectors
satisfying `g(x) ≥ 0` for all `g ∈ G`, then `f ∈ IsConstrainedHypercubeSOS G d`. -/
theorem isConstrainedHypercubeSOS_of_eval_nonneg {σ : Type*} [Fintype σ]
    {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hd : Fintype.card σ ≤ d) (hf_deg : f.totalDegree ≤ 2 * d + 2)
    (hG_deg : ∀ g ∈ G, 2 * Fintype.card σ + g.totalDegree ≤ 2 * d + 2)
    (hf : ∀ x : σ → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → (∀ g ∈ G, 0 ≤ eval x g) →
      0 ≤ eval x f) :
    IsConstrainedHypercubeSOS G d f := by
  classical
  obtain ⟨r_f, hr_f_deg, hf_eq⟩ := hypercube_lagrange_reduction f
  rw [hf_eq]
  refine (IsConstrainedHypercubeSOS.sum fun b _ ↦ ?_).add
    (isConstrainedHypercubeSOS_of_isHypercubeIdealSOS G
      (isHypercubeIdealSOS_ideal_sum fun i ↦ (hr_f_deg i).trans (by omega)))
  set β : ℝ := eval (boolToRealVec b) f
  rcases le_or_gt 0 β with hβ_nonneg | hβ_neg
  · rw [← smul_eq_C_mul]
    exact isConstrainedHypercubeSOS_of_isHypercubeIdealSOS G
      (((isHypercubeIdealSOS_hypercubeIndicator b).mono (by omega)).smul hβ_nonneg)
  · have h_infeas : ∃ g ∈ G, eval (boolToRealVec b) g < 0 := by
      by_contra h_all
      push Not at h_all
      exact absurd (hf (boolToRealVec b) (isBinaryVec_boolToRealVec b) h_all) (not_le.mpr hβ_neg)
    obtain ⟨g, hg, hg_neg⟩ := h_infeas
    set α : ℝ := eval (boolToRealVec b) g
    have hw_pos : 0 < β / α := div_pos_of_neg_of_neg hβ_neg hg_neg
    let h_b : MvPolynomial σ ℝ := C (Real.sqrt (β / α)) * hypercubeIndicator b
    have hh_b_card : h_b.totalDegree ≤ Fintype.card σ := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact totalDegree_hypercubeIndicator_le b
    let p_b : MvPolynomial σ ℝ := h_b ^ 2
    have hp_b_sos : IsBoundedDegreeSOS d p_b := isBoundedDegreeSOS_sq (hh_b_card.trans hd)
    have hp_b_deg : p_b.totalDegree ≤ 2 * Fintype.card σ :=
      (totalDegree_pow h_b 2).trans (Nat.mul_le_mul_left 2 hh_b_card)
    have hpg_deg : (p_b * g).totalDegree ≤ 2 * d + 2 :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add hp_b_deg le_rfl).trans (hG_deg g hg))
    obtain ⟨r_b, hr_b_deg, hpg_eq⟩ := hypercube_lagrange_reduction (p_b * g)
    have heval_c : ∀ c : σ → Bool,
        eval (boolToRealVec c) (p_b * g) = if c = b then β else 0 := fun c ↦ by
      rw [map_mul]
      simp only [p_b, h_b, map_pow, map_mul, eval_C, eval_hypercubeIndicator_boolToRealVec]
      by_cases hcb : c = b
      · subst hcb
        simp only [↓reduceIte, mul_one, Real.sq_sqrt hw_pos.le]
        exact div_mul_cancel₀ β hg_neg.ne
      · simp only [hcb, ↓reduceIte, mul_zero, zero_pow two_ne_zero, zero_mul]
    have hsum_c : (∑ c : σ → Bool, C (eval (boolToRealVec c) (p_b * g)) * hypercubeIndicator c) =
        C β * hypercubeIndicator b := by
      calc
        ∑ c : σ → Bool, C (eval (boolToRealVec c) (p_b * g)) * hypercubeIndicator c
            = ∑ c : σ → Bool, if c = b then C β * hypercubeIndicator c else 0 :=
                Finset.sum_congr rfl fun c _ ↦ by rw [heval_c c]; split_ifs <;> simp
        _ = C β * hypercubeIndicator b := by simp
    have hterm_eq : C β * hypercubeIndicator b =
        0 + ∑ g' ∈ G, (if g' = g then p_b else 0) * g' + ∑ i : σ, (-r_b i) * (X i ^ 2 - X i) := by
      have hg_sum : ∑ g' ∈ G, (if g' = g then p_b else 0) * g' = p_b * g := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro g' _ hg'; simp [hg']
        · intro hng; exact False.elim (hng hg)
      have hideal_neg : ∑ i : σ, (-r_b i) * (X i ^ 2 - X i) =
          -(∑ i : σ, r_b i * (X i ^ 2 - X i)) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [zero_add, hg_sum, hideal_neg]
      rw [hsum_c] at hpg_eq
      rw [hpg_eq]
      ring
    rw [hterm_eq]
    refine isConstrainedHypercubeSOS_iff.mpr
      ⟨0, fun g' ↦ if g' = g then p_b else 0, fun i ↦ -r_b i, isBoundedDegreeSOS_zero _,
        fun g' _ ↦ ?_, fun i ↦ ?_, rfl⟩
    · dsimp only
      split_ifs
      exacts [hp_b_sos, isBoundedDegreeSOS_zero d]
    · rw [totalDegree_neg]
      exact (hr_b_deg i).trans (by omega)

/-- When all constraints in `G` have total degree at most `2`, `constrainedHalfDeg G d = d + 1`. -/
theorem constrainedHalfDeg_eq_add_one_of_totalDegree_le_two {σ : Type*}
    {G : Finset (MvPolynomial σ ℝ)} (hG : ∀ g ∈ G, g.totalDegree ≤ 2) (d : ℕ) :
    constrainedHalfDeg G d = d + 1 := by
  have hsup : G.sup MvPolynomial.totalDegree ≤ 2 := Finset.sup_le hG
  have hmax : max 1 ((G.sup MvPolynomial.totalDegree + 1) / 2) = 1 :=
    max_eq_left ((Nat.div_le_div_right (Nat.add_le_add_right hsup 1)).trans (by norm_num))
  rw [constrainedHalfDeg_def, hmax]

/-- **Degree-`≤ 2` Constrained Boolean Hypercube Exactness**: if `Fintype.card σ ≤ d`, every
constraint `g ∈ G` has total degree at most `2`, `f.totalDegree ≤ 2 * constrainedHalfDeg G d`, and
`f` is nonnegative on all binary feasible points of `G`, then `f ∈ IsConstrainedHypercubeSOS G d`.
-/
theorem isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two {σ : Type*} [Fintype σ]
    {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hd : Fintype.card σ ≤ d) (hG_deg : ∀ g ∈ G, g.totalDegree ≤ 2)
    (hf_deg : f.totalDegree ≤ 2 * constrainedHalfDeg G d)
    (hf : ∀ x : σ → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → (∀ g ∈ G, 0 ≤ eval x g) →
      0 ≤ eval x f) :
    IsConstrainedHypercubeSOS G d f := by
  rw [constrainedHalfDeg_eq_add_one_of_totalDegree_le_two hG_deg d] at hf_deg
  exact isConstrainedHypercubeSOS_of_eval_nonneg hd (by omega)
    (fun g hg ↦ by have := hG_deg g hg; omega) hf

/-- Exact equivalence for `IsConstrainedHypercubeSOS G d f` when `Fintype.card σ ≤ d` and every
constraint `g ∈ G` has total degree at most `2`. -/
theorem isConstrainedHypercubeSOS_iff_eval_nonneg_of_totalDegree_le_two {σ : Type*} [Fintype σ]
    {G : Finset (MvPolynomial σ ℝ)} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hd : Fintype.card σ ≤ d) (hG_deg : ∀ g ∈ G, g.totalDegree ≤ 2) :
    IsConstrainedHypercubeSOS G d f ↔
      f.totalDegree ≤ 2 * constrainedHalfDeg G d ∧
        ∀ x : σ → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → (∀ g ∈ G, 0 ≤ eval x g) →
          0 ≤ eval x f :=
  ⟨fun hf ↦ ⟨hf.totalDegree_le, fun _ hx hG ↦ hf.eval_nonneg hx hG⟩,
    fun ⟨hf_deg, hf⟩ ↦
      isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two hd hG_deg hf_deg hf⟩

end Exactness

/-! ### Nontrivial `Fin 2` positive, negative, and sharpness witnesses -/

section Witnesses

/-- Feasibility check on `{0, 1}^2`: any binary vector `x : Fin 2 → ℝ` with `x 0 + x 1 ≥ 1 / 2`
satisfies `0 ≤ x 0 + x 1 - 1`. -/
theorem eval_X_zero_add_X_one_sub_one_nonneg_fin_two {x : Fin 2 → ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x)
    (hG : ∀ g ∈ ({X (0 : Fin 2) + X 1 - C (1 / 2 : ℝ)} : Finset (MvPolynomial (Fin 2) ℝ)),
      0 ≤ eval x g) :
    0 ≤ eval x (X (0 : Fin 2) + X 1 - 1) := by
  have hg := hG (X 0 + X 1 - C (1 / 2 : ℝ)) (Finset.mem_singleton_self _)
  simp only [map_sub, map_add, eval_X, eval_C, map_one] at hg ⊢
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx 0 with h0 | h0 <;>
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx 1 with h1 | h1 <;> linarith

/-- Positive `Fin 2` witness via `isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two`:
`X 0 + X 1 - 1` belongs to `IsConstrainedHypercubeSOS {X 0 + X 1 - C (1 / 2)} 2`. -/
theorem isConstrainedHypercubeSOS_exact_fin_two :
    IsConstrainedHypercubeSOS
      ({X (0 : Fin 2) + X 1 - C (1 / 2 : ℝ)} : Finset (MvPolynomial (Fin 2) ℝ)) 2
      (X 0 + X 1 - 1) := by
  let G : Finset (MvPolynomial (Fin 2) ℝ) := {X (0 : Fin 2) + X 1 - C (1 / 2 : ℝ)}
  have hG_deg : ∀ g ∈ G, g.totalDegree ≤ 2 := fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]
    exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le (by simp [totalDegree_X])
        (by simp [totalDegree_X]))) (by simp))
  have hf_deg : (X (0 : Fin 2) + X 1 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
      2 * constrainedHalfDeg G 2 := by
    have h1 : (X (0 : Fin 2) + X 1 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))) (by simp))
    rw [constrainedHalfDeg_eq_add_one_of_totalDegree_le_two hG_deg 2]
    exact h1.trans (by omega)
  exact isConstrainedHypercubeSOS_of_eval_nonneg_of_totalDegree_le_two
    (by simp) hG_deg hf_deg fun _ hx hG ↦ eval_X_zero_add_X_one_sub_one_nonneg_fin_two hx hG

/-- Positive `Fin 2` witness for hypercube indicators: `hypercubeIndicator (fun _ ↦ true)`
belongs to `IsHypercubeIdealSOS 1`. -/
theorem isHypercubeIdealSOS_hypercubeIndicator_fin_two :
    IsHypercubeIdealSOS 1 (hypercubeIndicator (σ := Fin 2) (fun _ ↦ true)) := by
  simpa using isHypercubeIdealSOS_hypercubeIndicator (σ := Fin 2) (fun _ ↦ true)

/-- Negative `Fin 2` witness: `-X 0` does not belong to `IsHypercubeIdealSOS 1`. -/
theorem not_isHypercubeIdealSOS_neg_X_zero_fin_two :
    ¬ IsHypercubeIdealSOS 1 (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hbin : PaperLib.UnitCommitment.IsBinaryVec (![(1 : ℝ), 0]) :=
    (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr
    fun i ↦ by fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hev := h.eval_nonneg hbin
  simp only [map_neg, eval_X, Matrix.cons_val_zero] at hev
  linarith

/-- Sharpness `Fin 2` witness showing `Fintype.card σ ≤ d` is necessary for constrained
hypercube SOS exactness: `X 0 + X 1 - 1 ≥ 0` on all binary vectors satisfying
`X 0 + X 1 - C (1 / 2) ≥ 0`, yet
`X 0 + X 1 - 1 ∉ IsConstrainedHypercubeSOS {X 0 + X 1 - C (1 / 2)} 0`. -/
theorem not_isConstrainedHypercubeSOS_deg_zero_fin_two :
    ¬ IsConstrainedHypercubeSOS
      ({X (0 : Fin 2) + X 1 - C (1 / 2 : ℝ)} : Finset (MvPolynomial (Fin 2) ℝ)) 0
      (X 0 + X 1 - 1) := by
  intro h
  set g : MvPolynomial (Fin 2) ℝ := X (0 : Fin 2) + X 1 - C (1 / 2 : ℝ)
  obtain ⟨s₀, s, r, hs₀, hs, -, heq⟩ := isConstrainedHypercubeSOS_iff.mp h
  have hs_deg : (s g).totalDegree = 0 := by
    have hle := (hs g (Finset.mem_singleton_self g)).totalDegree_le
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℝ, s g = C c := ⟨(s g).coeff 0, totalDegree_eq_zero_iff_eq_C.mp hs_deg⟩
  have hbin10 : PaperLib.UnitCommitment.IsBinaryVec (![(1 : ℝ), 0]) :=
    (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hbin00 : PaperLib.UnitCommitment.IsBinaryVec (0 : Fin 2 → ℝ) :=
    PaperLib.UnitCommitment.isBinaryVec_zero
  have heval10 := congrArg (eval (![(1 : ℝ), 0])) heq
  have hideal10 : eval (![(1 : ℝ), 0]) (∑ i : Fin 2, r i * (X i ^ 2 - X i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hbin10.sq_eq i]
  have hev_g10 : eval (![(1 : ℝ), 0]) g = 1 / 2 := by
    simp only [g, map_sub, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [map_add, map_add, Finset.sum_singleton, hideal10, add_zero, map_mul,
    show s (X 0 + X 1 - C (1 / 2 : ℝ)) = s g from rfl, hc, eval_C,
    show eval (![(1 : ℝ), 0]) (X 0 + X 1 - C (1 / 2 : ℝ)) = eval (![(1 : ℝ), 0]) g from rfl,
    hev_g10] at heval10
  simp only [map_sub, map_add, eval_X, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    at heval10
  have hs₀_10 : 0 ≤ eval (![(1 : ℝ), 0]) s₀ := hs₀.eval_nonneg ![(1 : ℝ), 0]
  have hc_nonneg : 0 ≤ c := by
    have hsg_10 := (hs g (Finset.mem_singleton_self g)).eval_nonneg ![(1 : ℝ), 0]
    simpa [hc] using hsg_10
  have hc_zero : c = 0 := by linarith
  have heval00 := congrArg (eval (0 : Fin 2 → ℝ)) heq
  have hideal00 : eval (0 : Fin 2 → ℝ) (∑ i : Fin 2, r i * (X i ^ 2 - X i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_mul, map_sub, map_pow, eval_X, hbin00.sq_eq i, sub_self, mul_zero]
  rw [map_add, map_add, Finset.sum_singleton, hideal00, add_zero, map_mul,
    show s (X 0 + X 1 - C (1 / 2 : ℝ)) = s g from rfl, hc, hc_zero] at heval00
  simp only [map_sub, map_add, eval_X, Pi.zero_apply, map_one, map_zero,
    zero_mul, add_zero] at heval00
  have hs₀_00 : 0 ≤ eval (0 : Fin 2 → ℝ) s₀ := hs₀.eval_nonneg 0
  linarith

end Witnesses

end Optimization.SumOfSquares
