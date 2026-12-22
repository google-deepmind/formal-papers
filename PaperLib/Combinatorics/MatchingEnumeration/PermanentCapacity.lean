module

public import PaperLib.Combinatorics.MatchingEnumeration.Bregman
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic

/-!
# Gurvits Capacity, Egorychev–Falikman, and Fractional Brégman Bounds

This module develops **Gurvits's capacity method** for real-stable multivariate polynomials,
proving the **Gurvits permanent lower bound**, the **Egorychev–Falikman / van der Waerden
theorem** for doubly stochastic matrices (following Laurent–Schrijver), and **Samorodnitsky's
fractional Brégman–Minc upper bound** for row-stochastic matrices with bounded entries.

## Main declarations

- `Matrix.capacity`: Gurvits matrix capacity, with `capacity_def`, `capacity_nonneg`,
  `capacity_le`, `capacity_le_prod_rowSum`, `capacity_diagonal_mul_mul_diagonal`,
  `capacity_submatrix_equiv`, `capacity_eq_one_of_mem_doublyStochastic`, and
  `capacity_eq_exp_neg_sum_of_mem_doublyStochastic`.
- `Polynomial.derivative_eq_zero_or_eval_ne_zero_of_im_pos`: univariate Gauss–Lucas theorem for the
  open upper half-plane.
- `MvPolynomial.IsRealStable`: real-stability predicate on real multivariate polynomials, with
  `isRealStable_def`, `isRealStable_iff`, `isRealStable_zero`, `isRealStable_C`, `isRealStable_X`,
  `IsRealStable.mul`, `isRealStable_prod`, `isRealStable_linear_of_nonneg`,
  `IsRealStable.evalLastZero`, `IsRealStable.pderiv_last`, and `IsRealStable.pderivLastEvalZero`.
- `MvPolynomial.polyCapacity`, `MvPolynomial.polyCapacity_pderivLastEvalZero_ge`: polynomial
  capacity and Gurvits's one-variable inductive capacity bound.
- `Matrix.permanent_ge_factorial_div_pow_mul_capacity`: Gurvits's permanent lower bound for
  nonnegative square matrices.
- `Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic`: the Egorychev–Falikman /
  van der Waerden theorem for doubly stochastic matrices.
- `Matrix.permanent_le_prod_bregmanWeight_div_of_rowSum_eq_one`: Samorodnitsky's fractional
  Brégman–Minc upper bound.
- Concrete `Fin 2` equality, strict-inequality, and real-stability witnesses:
  `Matrix.permanent_uniformDoublyStochastic_fin_two`,
  `Matrix.factorial_div_pow_lt_permanent_one_fin_two`,
  `MvPolynomial.isRealStable_X_add_X_fin_two`,
  `MvPolynomial.not_isRealStable_X_sq_add_one_fin_two`.
-/

@[expose] public section

open Finset

namespace Matrix

section Capacity

variable {n : Type*} [Fintype n]

/-- **Gurvits matrix capacity**: for a square real matrix `Q`, the infimum of
`(∏ i, (Q *ᵥ z) i) / ∏ i, z i` over all entrywise strictly positive vectors `z : n → ℝ`. -/
noncomputable def capacity (Q : Matrix n n ℝ) : ℝ :=
  sInf ((fun z : n → ℝ ↦ (∏ i, (Q *ᵥ z) i) / ∏ i, z i) '' {z | ∀ i, 0 < z i})

lemma capacity_def (Q : Matrix n n ℝ) :
    Q.capacity = sInf ((fun z : n → ℝ ↦ (∏ i, (Q *ᵥ z) i) / ∏ i, z i) '' {z | ∀ i, 0 < z i}) :=
  rfl

/-- Every entrywise nonnegative matrix has nonnegative Gurvits capacity. -/
theorem capacity_nonneg {Q : Matrix n n ℝ} (hQ : ∀ i j, 0 ≤ Q i j) : 0 ≤ Q.capacity := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, hz, rfl⟩
  exact div_nonneg (prod_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hQ i j) (hz j).le)
    (prod_nonneg fun i _ ↦ (hz i).le)

/-- Evaluating the capacity objective at any entrywise positive vector upper-bounds the capacity
of a nonnegative matrix. -/
theorem capacity_le {Q : Matrix n n ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {z : n → ℝ} (hz : ∀ i, 0 < z i) :
    Q.capacity ≤ (∏ i, (Q *ᵥ z) i) / ∏ i, z i := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact div_nonneg (prod_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hQ i j) (hw j).le)
    (prod_nonneg fun i _ ↦ (hw i).le)

/-- The Gurvits capacity of a nonnegative matrix is at most the product of its row sums. -/
theorem capacity_le_prod_rowSum {Q : Matrix n n ℝ} (hQ : ∀ i j, 0 ≤ Q i j) :
    Q.capacity ≤ ∏ i, ∑ j, Q i j := by
  simpa [mulVec, dotProduct] using capacity_le hQ (z := fun _ ↦ 1) (fun _ ↦ zero_lt_one)

/-- Positive diagonal left- and right-scaling multiplies Gurvits capacity by the product of all
diagonal factors. -/
theorem capacity_diagonal_mul_mul_diagonal [DecidableEq n] (Q : Matrix n n ℝ) {a b : n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (diagonal a * Q * diagonal b).capacity = (∏ i, a i) * (∏ j, b j) * Q.capacity := by
  set c : ℝ := (∏ i, a i) * (∏ j, b j)
  have hc : 0 ≤ c := mul_nonneg (prod_nonneg fun i _ ↦ (ha i).le) (prod_nonneg fun j _ ↦ (hb j).le)
  have hbne : (∏ j, b j) ≠ 0 := (prod_pos fun j _ ↦ hb j).ne'
  rw [capacity_def, capacity_def, ← smul_eq_mul c, ← Real.sInf_smul_of_nonneg hc]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
  have hrow : ∀ (z : n → ℝ) i, ((diagonal a * Q * diagonal b) *ᵥ z) i =
      a i * (Q *ᵥ fun j ↦ b j * z j) i := fun z i ↦ by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
    congr 2; ext j; exact mulVec_diagonal b z j
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(∏ i, (Q *ᵥ fun j ↦ b j * z j) i) / ∏ j, (b j * z j),
      ⟨fun j ↦ b j * z j, fun j ↦ mul_pos (hb j) (hz j), rfl⟩, ?_⟩
    have hzne : (∏ j, z j) ≠ 0 := (prod_pos fun j _ ↦ hz j).ne'
    simp_rw [hrow, prod_mul_distrib]; dsimp [c]; field_simp [hbne, hzne]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun j ↦ w j / b j, fun j ↦ div_pos (hw j) (hb j), ?_⟩
    have hwne : (∏ j, w j) ≠ 0 := (prod_pos fun j _ ↦ hw j).ne'
    have hbw : (fun j ↦ b j * (w j / b j)) = w := funext fun j ↦ mul_div_cancel₀ _ (hb j).ne'
    simp_rw [hrow, hbw, prod_mul_distrib, prod_div_distrib]; dsimp [c]; field_simp [hbne, hwne]

/-- Reindexing rows and columns by equivalences leaves Gurvits capacity unchanged. -/
theorem capacity_submatrix_equiv {m : Type*} [Fintype m] (Q : Matrix n n ℝ)
    (e₁ e₂ : m ≃ n) : (Q.submatrix e₁ e₂).capacity = Q.capacity := by
  rw [capacity_def, capacity_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have heq : ∀ z : n → ℝ, (∏ i, (Q.submatrix e₁ e₂ *ᵥ (z ∘ e₂)) i) / ∏ i, z (e₂ i) =
      (∏ k, (Q *ᵥ z) k) / ∏ k, z k := fun z ↦ congrArg₂ (· / ·)
    (Fintype.prod_equiv e₁ _ _ fun i ↦ by
      simpa [mulVec, dotProduct] using
        Fintype.sum_equiv e₂ (fun j ↦ Q (e₁ i) (e₂ j) * z (e₂ j)) (fun k ↦ Q (e₁ i) k * z k)
          fun _ ↦ rfl)
    (Fintype.prod_equiv e₂ (z ∘ e₂) z fun _ ↦ rfl)
  exact ⟨fun ⟨z, hz, hr⟩ ↦ ⟨z ∘ e₂.symm, fun k ↦ hz (e₂.symm k), by
      simpa [Function.comp_def, hr] using (heq (z ∘ e₂.symm)).symm⟩,
    fun ⟨w, hw, hr⟩ ↦ ⟨w ∘ e₂, fun i ↦ hw (e₂ i), (heq w).trans hr⟩⟩

/-- Every doubly stochastic matrix has Gurvits capacity equal to `1`. -/
theorem capacity_eq_one_of_mem_doublyStochastic [DecidableEq n] {D : Matrix n n ℝ}
    (hD : D ∈ doublyStochastic ℝ n) : D.capacity = 1 := by
  apply le_antisymm
  · calc D.capacity ≤ ∏ i, ∑ j, D i j := capacity_le_prod_rowSum fun i j ↦ hD.1 i j
      _ = 1 := by simp [sum_row_of_mem_doublyStochastic hD]
  · refine le_csInf ⟨_, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [one_le_div (prod_pos fun i _ ↦ hz i)]
    calc ∏ j, z j = ∏ j, z j ^ (∑ i, D i j) := prod_congr rfl fun j _ ↦ by
            rw [sum_col_of_mem_doublyStochastic hD j, Real.rpow_one]
      _ = ∏ j, ∏ i, z j ^ D i j := prod_congr rfl fun j _ ↦ Real.rpow_sum_of_pos (hz j) _ _
      _ = ∏ i, ∏ j, z j ^ D i j := prod_comm
      _ ≤ ∏ i, (D *ᵥ z) i := prod_le_prod₀
            (fun i _ ↦ prod_nonneg fun j _ ↦ Real.rpow_nonneg (hz j).le _) fun i _ ↦ by
            simpa [mulVec, dotProduct] using Real.geom_mean_le_arith_mean_weighted univ
              (fun j ↦ D i j) z (fun j _ ↦ hD.1 i j)
              (sum_row_of_mem_doublyStochastic hD i) (fun j _ ↦ (hz j).le)

/-- **Capacity–Sinkhorn Lemma**: if positive exponential diagonal scaling
`diagonal (exp ∘ x) * Q * diagonal (exp ∘ y)` is doubly stochastic, then
`Q.capacity = Real.exp (- ∑ i, (x i + y i))`. -/
theorem capacity_eq_exp_neg_sum_of_mem_doublyStochastic [DecidableEq n] {Q : Matrix n n ℝ}
    {x y : n → ℝ}
    (hD : diagonal (fun i ↦ Real.exp (x i)) * Q * diagonal (fun j ↦ Real.exp (y j)) ∈
      doublyStochastic ℝ n) :
    Q.capacity = Real.exp (- ∑ i, (x i + y i)) := by
  have h1 := capacity_eq_one_of_mem_doublyStochastic hD
  rw [capacity_diagonal_mul_mul_diagonal Q (fun i ↦ Real.exp_pos (x i))
    (fun j ↦ Real.exp_pos (y j)), ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
    ← sum_add_distrib] at h1
  calc Q.capacity = Real.exp (- ∑ i, (x i + y i)) *
          (Real.exp (∑ i, (x i + y i)) * Q.capacity) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (- ∑ i, (x i + y i)) := by rw [h1, mul_one]

end Capacity

end Matrix

namespace Polynomial

/-- **Univariate Gauss–Lucas theorem for the open upper half-plane**: if a complex polynomial `f`
has no roots in `{z : ℂ | 0 < z.im}`, then either `f.derivative = 0` or `f.derivative` has no
roots in `{z : ℂ | 0 < z.im}`. -/
theorem derivative_eq_zero_or_eval_ne_zero_of_im_pos {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) :
    f.derivative = 0 ∨ ∀ z : ℂ, 0 < z.im → f.derivative.eval z ≠ 0 := by
  by_cases hdeg : 0 < f.degree
  · right; intro z hz hdz
    have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
    have hlog := (IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero (hf z hz)
    rw [hdz, zero_div] at hlog
    have hne : f.roots ≠ 0 := by
      intro h0
      have hcard := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f)
      have hnat : 0 < f.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg
      rw [h0, Multiset.card_zero] at hcard; omega
    have him_sum : ∀ s : Multiset ℂ, (∀ w ∈ s, 0 < (z - w).im) → s ≠ 0 →
        (s.map fun w ↦ 1 / (z - w)).sum.im < 0 := by
      intro s hs hsne
      induction s using Multiset.induction_on with
      | empty => exact absurd rfl hsne
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have ha_im : 0 < (z - a).im := hs a (Multiset.mem_cons_self a s)
        have ha_ne : z - a ≠ 0 := fun h ↦ by simp [h] at ha_im
        have ha_neg : (1 / (z - a)).im < 0 := by
          rw [one_div, Complex.inv_im]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha_im) (Complex.normSq_pos.mpr ha_ne)
        rcases eq_or_ne s 0 with rfl | hs'
        · simpa using ha_neg
        · exact add_neg ha_neg (ih (fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)) hs')
    have hpos : ∀ w ∈ f.roots, 0 < (z - w).im := fun w hw ↦ by
      have hw_im : w.im ≤ 0 := by
        by_contra! hwpos
        exact hf w hwpos ((Polynomial.mem_roots hf0).mp hw)
      rw [Complex.sub_im]; linarith
    have hlt := him_sum f.roots hpos hne
    rw [← hlog, Complex.zero_im] at hlt
    exact lt_irrefl 0 hlt
  · left; rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg), Polynomial.derivative_C]

end Polynomial

namespace MvPolynomial

section RealStable

variable {σ : Type*}

/-- A real multivariate polynomial `p` is **real-stable** if either `p = 0` or `p` has no zeros
with all coordinates in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def IsRealStable (p : MvPolynomial σ ℝ) : Prop :=
  p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → aeval z p ≠ 0

lemma isRealStable_def (p : MvPolynomial σ ℝ) :
    p.IsRealStable ↔ p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → aeval z p ≠ 0 := Iff.rfl

@[grind =]
lemma isRealStable_iff (p : MvPolynomial σ ℝ) :
    p.IsRealStable ↔ p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → aeval z p ≠ 0 := Iff.rfl

@[simp]
lemma isRealStable_zero : (0 : MvPolynomial σ ℝ).IsRealStable := Or.inl rfl

@[simp]
lemma isRealStable_one : (1 : MvPolynomial σ ℝ).IsRealStable :=
  Or.inr fun _ _ ↦ by simp

@[simp]
lemma isRealStable_C (c : ℝ) : (C c : MvPolynomial σ ℝ).IsRealStable := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact Or.inr fun z _ ↦ by simpa [Complex.ofReal_eq_zero] using hc

@[simp]
lemma isRealStable_X (i : σ) : (X i : MvPolynomial σ ℝ).IsRealStable :=
  Or.inr fun z hz h ↦ by
    have h0 : z i = 0 := by simpa using h
    have := hz i
    simp [h0] at this

/-- Real-stability is closed under multiplication. -/
theorem IsRealStable.mul {p q : MvPolynomial σ ℝ} (hp : p.IsRealStable) (hq : q.IsRealStable) :
    (p * q).IsRealStable := by
  rcases hp with rfl | hp
  · simp
  · rcases hq with rfl | hq
    · simp
    · exact Or.inr fun z hz ↦ by rw [map_mul]; exact mul_ne_zero (hp z hz) (hq z hz)

/-- Finite products of real-stable polynomials are real-stable. -/
theorem isRealStable_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i ∈ s, (f i).IsRealStable) : (∏ i ∈ s, f i).IsRealStable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Any linear form with nonnegative real coefficients is real-stable. -/
theorem isRealStable_linear_of_nonneg (s : Finset σ) {c : σ → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, C (c i) * X i).IsRealStable := by
  by_cases hall : ∀ i ∈ s, c i = 0
  · exact Or.inl (sum_eq_zero fun i hi ↦ by simp [hall i hi])
  · right; push Not at hall; rcases hall with ⟨i₀, hi₀, hc₀⟩
    intro z hz hzero
    have him : 0 < (aeval z (∑ i ∈ s, C (c i) * X i)).im := by
      simp only [map_sum, map_mul, aeval_C, aeval_X, Complex.im_sum, Complex.coe_algebraMap,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact sum_pos' (fun i hi ↦ mul_nonneg (hc i hi) (hz i).le)
        ⟨i₀, hi₀, mul_pos (lt_of_le_of_ne (hc i₀ hi₀) (Ne.symm hc₀)) (hz i₀)⟩
    rw [hzero] at him; simp at him

end RealStable

section HurwitzAndOperations

/-- Evaluation of `p : MvPolynomial (Fin (m + 1)) ℝ` setting `X (Fin.last m)` to `0`. -/
noncomputable def evalLastZero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  aeval (Fin.snoc X (0 : MvPolynomial (Fin m) ℝ)) p

lemma evalLastZero_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    evalLastZero p = aeval (Fin.snoc X (0 : MvPolynomial (Fin m) ℝ)) p := rfl

/-- Partial derivative with respect to `Fin.last m`, followed by setting `X (Fin.last m) = 0`. -/
noncomputable def pderivLastEvalZero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  evalLastZero (pderiv (Fin.last m) p)

lemma pderivLastEvalZero_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    pderivLastEvalZero p = evalLastZero (pderiv (Fin.last m) p) := rfl

@[simp]
lemma aeval_evalLastZero {m : ℕ} {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (p : MvPolynomial (Fin (m + 1)) ℝ) (z : Fin m → A) :
    aeval z (evalLastZero p) = aeval (Fin.snoc z 0) p := by
  have h : (aeval z).comp (aeval (Fin.snoc X (0 : MvPolynomial (Fin m) ℝ))) =
      aeval (Fin.snoc z (0 : A)) :=
    MvPolynomial.algHom_ext fun i ↦ by cases i using Fin.lastCases <;> simp
  exact AlgHom.congr_fun h p

@[simp]
lemma eval_evalLastZero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) (x : Fin m → ℝ) :
    eval x (evalLastZero p) = eval (Fin.snoc x 0) p := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, aeval_evalLastZero]

private noncomputable def evalLastPoly {m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (z : Fin m → A) (p : MvPolynomial (Fin (m + 1)) ℝ) : Polynomial A :=
  aeval (Fin.snoc (fun i ↦ Polynomial.C (z i)) Polynomial.X) p

private lemma eval_evalLastPoly {m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (z : Fin m → A) (p : MvPolynomial (Fin (m + 1)) ℝ) (t : A) :
    (evalLastPoly z p).eval t = aeval (Fin.snoc z t) p := by
  have h : ((Polynomial.aeval t).restrictScalars ℝ).comp
      (aeval (Fin.snoc (fun i ↦ Polynomial.C (z i)) Polynomial.X) :
        MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] Polynomial A) = aeval (Fin.snoc z t) :=
    MvPolynomial.algHom_ext fun i ↦ by cases i using Fin.lastCases <;> simp
  simpa [evalLastPoly] using AlgHom.congr_fun h p

private lemma eval_derivative_evalLastPoly {m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (z : Fin m → A) (p : MvPolynomial (Fin (m + 1)) ℝ) (t : A) :
    (evalLastPoly z p).derivative.eval t = aeval (Fin.snoc z t) (pderiv (Fin.last m) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalLastPoly]
  | add p q hp hq =>
    rw [evalLastPoly, map_add, Polynomial.derivative_add, Polynomial.eval_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    have hmul : evalLastPoly z (p * X i) =
        evalLastPoly z p *
          Fin.snoc (α := fun _ ↦ Polynomial A) (fun j ↦ Polynomial.C (z j)) Polynomial.X i :=
      by simp [evalLastPoly]
    rw [hmul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_evalLastPoly, pderiv_mul, map_add, map_mul, map_mul]
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp [pderiv_X_of_ne (Fin.castSucc_ne_last j)]

private lemma map_evalLastPoly_real {m : ℕ} (x : Fin m → ℝ) (p : MvPolynomial (Fin (m + 1)) ℝ) :
    (evalLastPoly x p).map (algebraMap ℝ ℂ) = evalLastPoly (fun i ↦ (x i : ℂ)) p := by
  have h : (Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).comp
      (aeval (Fin.snoc (fun i ↦ Polynomial.C (x i)) Polynomial.X) :
        MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] Polynomial ℝ) =
      aeval (Fin.snoc (fun i ↦ Polynomial.C (x i : ℂ)) Polynomial.X) :=
    MvPolynomial.algHom_ext fun i ↦ by cases i using Fin.lastCases <;> simp
  simpa [evalLastPoly] using AlgHom.congr_fun h p

private lemma coeff_evalLastZero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) (s : Fin m →₀ ℕ) :
    (evalLastZero p).coeff s = p.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc s 0)) := by
  let target : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc s 0)
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [evalLastZero_def, map_add, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply]
    conv_rhs => rw [← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply]
    exact congrArg₂ (· + ·) hp hq
  | monomial t a =>
    rw [evalLastZero_def, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
    by_cases ht0 : t (Fin.last m) = 0
    · simp only [ht0, pow_zero, mul_one]
      let u : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ t j.castSucc
      have hmon : C a * ∏ j : Fin m, X j ^ t j.castSucc = monomial u a := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
      rw [hmon, coeff_monomial, coeff_monomial]
      change (if s = u then a else 0) = if target = t then a else 0
      have hiff : s = u ↔ target = t := ⟨fun h ↦ by
        ext i; cases i using Fin.lastCases with
        | last => simp [target, ht0]
        | cast j => simpa [u, target] using DFunLike.congr_fun h j, fun h ↦ by
        ext j; simpa [u, target] using DFunLike.congr_fun h j.castSucc⟩
      exact if_congr hiff rfl rfl
    · rw [zero_pow ht0, mul_zero, mul_zero, ← lcoeff_apply, map_zero, coeff_monomial]
      change 0 = if target = t then a else 0
      split_ifs with h
      · exact False.elim (ht0 (by simpa [target] using (DFunLike.congr_fun h (Fin.last m)).symm))
      · rfl

private lemma coeff_pderivLastEvalZero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (s : Fin m →₀ ℕ) :
    (pderivLastEvalZero p).coeff s =
      p.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc s 1)) := by
  rw [pderivLastEvalZero_def, coeff_evalLastZero, coeff_pderiv]
  have hlast : (Finsupp.equivFunOnFinite.symm (Fin.snoc (⇑s) 0)) (Fin.last m) = 0 := by simp
  simp only [hlast, Nat.cast_zero, zero_add, mul_one]
  congr 1; ext i; cases i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]

private lemma continuous_aeval_complex {m : ℕ} {X : Type*} [TopologicalSpace X]
    (p : MvPolynomial (Fin m) ℝ) {φ : X → Fin m → ℂ} (hφ : ∀ i, Continuous fun x ↦ φ x i) :
    Continuous fun x ↦ aeval (φ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hφ i)

private lemma differentiable_aeval_complex {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    {φ : ℂ → Fin m → ℂ} (hφ : ∀ i, Differentiable ℂ fun s ↦ φ s i) :
    Differentiable ℂ fun s ↦ aeval (φ s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hφ i)

/-- One-variable Hurwitz lemma via the Maximum Modulus Principle. -/
private lemma hurwitz_polynomial_ball {g : Polynomial ℂ} (hg : g ≠ 0) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) {F : ℂ × ℝ → ℂ} (hF_cont : Continuous F) (hF0 : ∀ z, F (z, 0) = g.eval z)
    (hF_diff : ∀ ε : ℝ, 0 < ε → Differentiable ℂ fun z ↦ F (z, ε))
    (hF_ne : ∀ ε : ℝ, 0 < ε → ∀ z ∈ Metric.closedBall z₀ r, F (z, ε) ≠ 0) :
    g.eval z₀ ≠ 0 := by
  intro hz₀
  let S : Finset ℝ := (g.roots.toFinset.erase z₀).image fun w ↦ ‖w - z₀‖
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ w ∈ Metric.sphere z₀ ρ, g.eval w ≠ 0 := by
    by_cases hS : S.Nonempty
    · have hm_pos : 0 < S.min' hS := by
        rcases mem_image.mp (S.min'_mem hS) with ⟨u, hu, heq⟩
        rw [← heq]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hu).1)
      refine ⟨min r (S.min' hS / 2), lt_min hr (half_pos hm_pos), min_le_left _ _,
        fun w hw hgw ↦ ?_⟩
      have hdist : ‖w - z₀‖ = min r (S.min' hS / 2) := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hwne : w ≠ z₀ := fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist; linarith [lt_min hr (half_pos hm_pos)]
      have hle := S.min'_le _ (mem_image.mpr ⟨w, mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩)
      linarith [min_le_right r (S.min' hS / 2)]
    · refine ⟨r, hr, le_rfl, fun w hw hgw ↦ ?_⟩
      have hwne : w ≠ z₀ := fun h ↦ by rw [h, Metric.mem_sphere, dist_self] at hw; linarith
      exact hS ⟨‖w - z₀‖, mem_image.mpr ⟨w, mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩⟩
  rcases hρ_ex with ⟨ρ, hρ_pos, hρ_le, hρ_ne⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    ⟨z₀ + (ρ : ℂ), by simp [abs_of_pos hρ_pos]⟩ g.continuous.norm.continuousOn
  set M : ℝ := ‖g.eval w₀‖
  have hM_pos : 0 < M := norm_pos_iff.mpr (hρ_ne w₀ hw₀_mem)
  have hK : IsCompact (Metric.closedBall z₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ ρ).prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (M / 2) (half_pos hM_pos)
  set ε : ℝ := min (η / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hη_pos) zero_lt_one
  have hclose : ∀ z ∈ Metric.closedBall z₀ ρ, ‖F (z, ε) - g.eval z‖ < M / 2 := fun z hz ↦ by
    have hdist : dist (z, ε) (z, (0 : ℝ)) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hε_pos, max_lt_iff]
      exact ⟨hη_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)⟩
    have := hη (z, ε) ⟨hz, hε_pos.le, min_le_right _ _⟩ (z, 0) ⟨hz, le_rfl, zero_le_one⟩ hdist
    rwa [dist_eq_norm, hF0 z] at this
  have hdiff : DiffContOnCl ℂ (fun z ↦ (F (z, ε))⁻¹) (Metric.ball z₀ ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hρ_pos.ne']
    exact fun z hz ↦ ((hF_diff ε hε_pos z).inv
      (hF_ne ε hε_pos z (Metric.closedBall_subset_closedBall hρ_le hz))).differentiableWithinAt
  have hbound : ∀ z ∈ frontier (Metric.ball z₀ ρ), ‖(F (z, ε))⁻¹‖ ≤ (M / 2)⁻¹ := fun z hz ↦ by
    rw [frontier_ball z₀ hρ_pos.ne'] at hz
    have htri : ‖g.eval z‖ ≤ ‖F (z, ε)‖ + ‖F (z, ε) - g.eval z‖ := by
      calc ‖g.eval z‖ = ‖F (z, ε) - (F (z, ε) - g.eval z)‖ := by ring_nf
        _ ≤ ‖F (z, ε)‖ + ‖F (z, ε) - g.eval z‖ := norm_sub_le _ _
    have hM_le : M ≤ ‖g.eval z‖ := hw₀_min hz
    have hFge : M / 2 < ‖F (z, ε)‖ := by
      linarith [hM_le, hclose z (Metric.sphere_subset_closedBall hz)]
    rw [norm_inv]; exact inv_anti₀ (half_pos hM_pos) hFge.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hbound
    (subset_closure (Metric.mem_ball_self hρ_pos))
  have h0_lt : ‖F (z₀, ε)‖ < M / 2 := by
    simpa [hz₀] using hclose z₀ (Metric.mem_closedBall_self hρ_pos.le)
  have h0_pos : 0 < ‖F (z₀, ε)‖ :=
    norm_pos_iff.mpr (hF_ne ε hε_pos z₀ (Metric.mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_inv₀ h0_pos (half_pos hM_pos)] at hmax; linarith

private lemma prod_C_pow {m : ℕ} {A : Type*} [CommRing A] (x : Fin m → A) (s : Fin (m + 1) →₀ ℕ) :
    (∏ i : Fin m, Polynomial.C (x i) ^ s i.castSucc) =
      Polynomial.C (∏ i : Fin m, x i ^ s i.castSucc) := by
  rw [map_prod]; exact prod_congr rfl fun i _ ↦ (map_pow Polynomial.C _ _).symm

/-- Setting the last variable to `0` preserves real-stability. -/
theorem IsRealStable.evalLastZero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsRealStable) : (MvPolynomial.evalLastZero p).IsRealStable := by
  by_cases hq : MvPolynomial.evalLastZero p = 0
  · exact Or.inl hq
  · right
    have hp_nz := hp.resolve_left (by rintro rfl; exact hq (by simp [MvPolynomial.evalLastZero]))
    intro z₀ hz₀
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, eval x (MvPolynomial.evalLastZero p) ≠ 0 := by
      by_contra! hall; exact hq (MvPolynomial.funext fun x ↦ by simpa using hall x)
    let w : Fin m → ℂ := fun i ↦ (x i : ℂ)
    let γ : ℂ → Fin m → ℂ := fun s i ↦ z₀ i + s * (w i - z₀ i)
    let g : Polynomial ℂ :=
      aeval (fun i ↦ Polynomial.C (z₀ i) + Polynomial.X * Polynomial.C (w i - z₀ i))
        (MvPolynomial.evalLastZero p)
    have hg_eval : ∀ s : ℂ, g.eval s = aeval (γ s) (MvPolynomial.evalLastZero p) := fun s ↦ by
      have h : ((Polynomial.aeval s).restrictScalars ℝ).comp
          (aeval (fun i ↦ Polynomial.C (z₀ i) + Polynomial.X * Polynomial.C (w i - z₀ i)) :
            MvPolynomial (Fin m) ℝ →ₐ[ℝ] Polynomial ℂ) = aeval (γ s) :=
        MvPolynomial.algHom_ext fun i ↦ by simp [γ]
      simpa [g] using AlgHom.congr_fun h (MvPolynomial.evalLastZero p)
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      have h1 : g.eval 1 = 0 := by simp [h0]
      have hγ1 : γ 1 = w := by ext i; simp [γ]
      rw [hg_eval 1, hγ1] at h1
      have hcw : aeval w (MvPolynomial.evalLastZero p) =
          (eval x (MvPolynomial.evalLastZero p) : ℂ) := by
        have h : (Algebra.ofId ℝ ℂ).comp (aeval x) = aeval w :=
          MvPolynomial.algHom_ext fun i ↦ by simp [w]
        simpa [aeval_eq_eval] using (AlgHom.congr_fun h (MvPolynomial.evalLastZero p)).symm
      rw [hcw, Complex.ofReal_eq_zero] at h1; exact hx h1
    have hopen : ∃ r : ℝ, 0 < r ∧
        ∀ s ∈ Metric.closedBall (0 : ℂ) r, ∀ i : Fin m, 0 < (γ s i).im := by
      have hnhds : ∀ i : Fin m, ∃ r : ℝ, 0 < r ∧
          ∀ s ∈ Metric.closedBall (0 : ℂ) r, 0 < (γ s i).im := fun i ↦ by
        have hcont : Continuous fun s : ℂ ↦ (γ s i).im :=
          Complex.continuous_im.comp (continuous_const.add (continuous_id.mul continuous_const))
        have h0 : (0 : ℝ) < (γ 0 i).im := by simpa [γ] using hz₀ i
        rcases Metric.mem_nhds_iff.mp ((isOpen_Ioi.preimage hcont).mem_nhds h0) with ⟨δ, hδ, hsub⟩
        exact ⟨δ / 2, half_pos hδ, fun s hs ↦ hsub (lt_of_le_of_lt hs (half_lt_self hδ))⟩
      choose r hr_pos hr_im using hnhds
      by_cases hm : m = 0
      · subst hm; exact ⟨1, zero_lt_one, fun _ _ i ↦ Fin.elim0 i⟩
      · have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm⟩, mem_univ _⟩
        exact ⟨univ.inf' hne r, (lt_inf'_iff hne).mpr fun i _ ↦ hr_pos i, fun s hs i ↦
          hr_im i s (Metric.closedBall_subset_closedBall (inf'_le r (mem_univ i)) hs)⟩
    rcases hopen with ⟨r, hr_pos, hr_im⟩
    let F : ℂ × ℝ → ℂ := fun p_arg ↦ aeval (Fin.snoc (γ p_arg.1) ((p_arg.2 : ℂ) * Complex.I)) p
    have hF_cont : Continuous F := continuous_aeval_complex p fun i ↦ by
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (Complex.continuous_ofReal.comp continuous_snd).mul continuous_const
      | cast j =>
        simp only [Fin.snoc_castSucc, γ]
        exact continuous_const.add (continuous_fst.mul continuous_const)
    have hF_diff : ∀ ε : ℝ, 0 < ε → Differentiable ℂ fun s ↦ F (s, ε) := fun ε _ ↦
      differentiable_aeval_complex p fun i ↦ by
        cases i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact differentiable_const _
        | cast j =>
          simp only [Fin.snoc_castSucc, γ]
          exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
    have hF_ne : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Metric.closedBall (0 : ℂ) r, F (s, ε) ≠ 0 :=
      fun ε hε s hs ↦ hp_nz _ fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hε
        | cast j => simpa using hr_im s hs j
    simpa [hg_eval 0, γ] using hurwitz_polynomial_ball (F := F) hg_ne hr_pos hF_cont
      (fun s ↦ by simp [F, hg_eval s, aeval_evalLastZero]) hF_diff hF_ne

private noncomputable def revLast {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ s ∈ p.support,
    monomial (Finsupp.equivFunOnFinite.symm
        (Function.update (⇑s) (Fin.last m) (p.degreeOf (Fin.last m) - s (Fin.last m))))
      ((-1 : ℝ) ^ s (Fin.last m) * p.coeff s)

private lemma aeval_revLast {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (z : Fin m → ℂ) {u : ℂ} (hu : u ≠ 0) :
    aeval (Fin.snoc z u) (revLast p) =
      u ^ p.degreeOf (Fin.last m) * aeval (Fin.snoc z (-u⁻¹)) p := by
  set d := p.degreeOf (Fin.last m)
  rw [revLast, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hle : s (Fin.last m) ≤ d := MvPolynomial.monomial_le_degreeOf (Fin.last m) hs
  simp only [aeval_monomial, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finsupp.coe_equivFunOnFinite_symm,
    Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _)]
  have hpow : u ^ (d - s (Fin.last m)) = u ^ d * (u ^ s (Fin.last m))⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hu), ← pow_add, Nat.sub_add_cancel hle]
  rw [show p.degreeOf (Fin.last m) = d from rfl, hpow, neg_eq_neg_one_mul (u⁻¹), mul_pow, inv_pow]
  ring

private lemma coeff_evalLastPoly_degreeOf {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ)
    (z : Fin m → ℂ) :
    (evalLastPoly z p).coeff (p.degreeOf (Fin.last m)) =
      (-1 : ℂ) ^ p.degreeOf (Fin.last m) * aeval z (evalLastZero (revLast p)) := by
  set d := p.degreeOf (Fin.last m)
  rw [aeval_evalLastZero, revLast, map_sum, Finset.mul_sum]
  conv_lhs =>
    rw [evalLastPoly, p.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
  refine sum_congr rfl fun s hs ↦ ?_
  have hle : s (Fin.last m) ≤ d := MvPolynomial.monomial_le_degreeOf (Fin.last m) hs
  simp only [aeval_monomial, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finsupp.coe_equivFunOnFinite_symm,
    Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _)]
  have halg : (algebraMap ℝ (Polynomial ℂ)) (p.coeff s) = Polynomial.C (p.coeff s : ℂ) := rfl
  rw [halg, prod_C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
    show p.degreeOf (Fin.last m) = d from rfl]
  by_cases hsd : s (Fin.last m) = d
  · simp [hsd, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  · simp [Ne.symm hsd, zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle hsd))]

private lemma evalLastZero_revLast_ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p ≠ 0) : evalLastZero (revLast p) ≠ 0 := by
  set d := p.degreeOf (Fin.last m)
  obtain ⟨s₀, hs₀, hse⟩ :=
    Finset.exists_mem_eq_sup p.support (MvPolynomial.support_nonempty.mpr hp) fun s ↦ s (Fin.last m)
  have hs₀d : s₀ (Fin.last m) = d := hse.symm.trans (MvPolynomial.degreeOf_eq_sup _ _).symm
  let t₀ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ s₀ j.castSucc
  intro hzero
  have hcoeff : (evalLastZero (revLast p)).coeff t₀ = 0 := by simp [hzero]
  rw [coeff_evalLastZero, revLast, coeff_sum, sum_eq_single s₀] at hcoeff
  · rw [coeff_monomial, ite_eq_left] at hcoeff
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finsupp.mem_support_iff.mp hs₀) hcoeff
    · ext i; cases i using Fin.lastCases <;> simp [t₀, hs₀d, d]
  · intro s hs hne
    rw [coeff_monomial, ite_eq_right]; intro heq
    apply hne; ext i; cases i using Fin.lastCases with
    | last =>
      have := DFunLike.congr_fun heq (Fin.last m)
      have hle : s (Fin.last m) ≤ d := MvPolynomial.monomial_le_degreeOf (Fin.last m) hs
      simp at this; omega
    | cast j =>
      simpa [t₀, Function.update_of_ne (Fin.castSucc_ne_last j)] using
        (DFunLike.congr_fun heq j.castSucc).symm
  · exact fun hnot ↦ False.elim (hnot hs₀)

/-- Taking the partial derivative with respect to the last variable preserves real-stability. -/
theorem IsRealStable.pderiv_last {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsRealStable) : (pderiv (Fin.last m) p).IsRealStable := by
  by_cases hpd : pderiv (Fin.last m) p = 0
  · exact Or.inl hpd
  · right
    have hp0 : p ≠ 0 := by rintro rfl; exact hpd (by simp)
    have hp_nz := hp.resolve_left hp0
    have hd_pos : 0 < p.degreeOf (Fin.last m) := by
      by_contra! hd0; apply hpd; refine pderiv_eq_zero_of_notMem_vars ?_
      rw [MvPolynomial.mem_vars_iff_mem_support]
      rintro ⟨s, hs, hsmem⟩
      exact (Finsupp.mem_support_iff.mp hsmem)
        (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf (Fin.last m) hs).trans hd0))
    have hrev_rs : (revLast p).IsRealStable := Or.inr fun z hz ↦ by
      set z' : Fin m → ℂ := fun j ↦ z j.castSucc; set u : ℂ := z (Fin.last m)
      have hz_eq : z = Fin.snoc z' u := by ext i; cases i using Fin.lastCases <;> simp [z', u]
      have hu_ne : u ≠ 0 := fun h ↦ by have := hz (Fin.last m); simp [u, h] at this
      rw [hz_eq, aeval_revLast p z' hu_ne]
      refine mul_ne_zero (pow_ne_zero _ hu_ne) (hp_nz _ fun i ↦ ?_)
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos (hz (Fin.last m)) (Complex.normSq_pos.mpr hu_ne)
      | cast j => simpa [z'] using hz j.castSucc
    have hlead_nz := hrev_rs.evalLastZero.resolve_left (evalLastZero_revLast_ne_zero hp0)
    intro z hz
    set z' : Fin m → ℂ := fun j ↦ z j.castSucc
    have hz_eq : z = Fin.snoc z' (z (Fin.last m)) := by
      ext i; cases i using Fin.lastCases <;> simp [z']
    rw [hz_eq, ← eval_derivative_evalLastPoly]
    have hf_nz : ∀ w : ℂ, 0 < w.im → (evalLastPoly z' p).eval w ≠ 0 := fun w hw ↦ by
      rw [eval_evalLastPoly]; refine hp_nz _ fun i ↦ ?_
      cases i using Fin.lastCases with
      | last => simpa using hw
      | cast j => simpa [z'] using hz j.castSucc
    have hdeg_pos : 0 < (evalLastPoly z' p).degree := by
      have hcoeff_ne : (evalLastPoly z' p).coeff (p.degreeOf (Fin.last m)) ≠ 0 := by
        rw [coeff_evalLastPoly_degreeOf]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hlead_nz z' fun j ↦ hz j.castSucc)
      exact lt_of_lt_of_le (WithBot.coe_pos.mpr hd_pos) (Polynomial.le_degree_of_ne_zero hcoeff_ne)
    have hderiv_ne : (evalLastPoly z' p).derivative ≠ 0 := fun h0 ↦ by
      have hne0 : evalLastPoly z' p ≠ 0 := fun h ↦ by rw [h] at hdeg_pos; simp at hdeg_pos
      have hnat : 0 < (evalLastPoly z' p).natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg_pos
      have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff ((evalLastPoly z' p).natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hnat] at hc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne0) (by norm_cast) hc
    exact (Polynomial.derivative_eq_zero_or_eval_ne_zero_of_im_pos hf_nz).resolve_left hderiv_ne
      (z (Fin.last m)) (hz (Fin.last m))

/-- Taking the partial derivative in the last variable and setting it to `0` preserves
real-stability. -/
theorem IsRealStable.pderivLastEvalZero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsRealStable) : (MvPolynomial.pderivLastEvalZero p).IsRealStable :=
  hp.pderiv_last.evalLastZero

private lemma isRealStable_evalLastPoly_splits_nonpos {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsRealStable) (hp_nonneg : ∀ s, 0 ≤ p.coeff s) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    (evalLastPoly x p).Splits ∧ ∀ r ∈ (evalLastPoly x p).roots, r ≤ 0 := by
  set q : Polynomial ℝ := evalLastPoly x p
  by_cases hq : q = 0
  · rw [hq]; exact ⟨Polynomial.Splits.zero, fun r hr ↦ by simp at hr⟩
  · have hp_nz := hp.resolve_left (by rintro rfl; exact hq (by simp [q, evalLastPoly]))
    let qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
    have hqC_ne : qC ≠ 0 := Polynomial.map_ne_zero hq
    have hno_upper : ∀ w : ℂ, 0 < w.im → qC.eval w ≠ 0 := fun w hw ↦ by
      let F : ℂ × ℝ → ℂ := fun p_arg ↦
        aeval (Fin.snoc (fun i ↦ (x i : ℂ) + (p_arg.2 : ℂ) * Complex.I) p_arg.1) p
      have hF_cont : Continuous F := continuous_aeval_complex p fun i ↦ by
        cases i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact continuous_fst
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hF_diff : ∀ ε : ℝ, 0 < ε → Differentiable ℂ fun z ↦ F (z, ε) := fun ε _ ↦
        differentiable_aeval_complex p fun i ↦ by
          cases i using Fin.lastCases with
          | last => simp only [Fin.snoc_last]; exact differentiable_id
          | cast j => simp only [Fin.snoc_castSucc]; exact differentiable_const _
      have hF_ne : ∀ ε : ℝ, 0 < ε → ∀ z ∈ Metric.closedBall w (w.im / 2), F (z, ε) ≠ 0 :=
        fun ε hε z hz ↦ hp_nz _ fun i ↦ by
          cases i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last]
            have hdist : ‖z - w‖ ≤ w.im / 2 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have him := le_trans (by simpa using Complex.abs_im_le_norm (z - w)) hdist
            linarith [(abs_le.mp him).1]
          | cast j => simpa using hε
      exact hurwitz_polynomial_ball (F := F) hqC_ne (half_pos hw) hF_cont
        (fun z ↦ by simp [F, qC, q, map_evalLastPoly_real, eval_evalLastPoly]) hF_diff hF_ne
    have hall_real : ∀ w ∈ qC.roots, w.im = 0 := fun w hw ↦ by
      have hev : qC.eval w = 0 := (Polynomial.mem_roots hqC_ne).mp hw
      by_contra him; rcases lt_or_gt_of_ne him with hneg | hpos
      · have hconj : qC.eval (starRingEnd ℂ w) = 0 := by
          have hmap := Polynomial.hom_eval₂ q (algebraMap ℝ ℂ) (starRingEnd ℂ) w
          rw [show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext r; simp] at hmap
          rw [show qC = q.map (algebraMap ℝ ℂ) from rfl, Polynomial.eval_map] at hev ⊢
          rw [← hmap, hev, map_zero]
        exact hno_upper (starRingEnd ℂ w) (by simp [hneg]) hconj
      · exact hno_upper w hpos hev
    have hsplits : q.Splits := by
      rw [Polynomial.splits_iff_card_roots]
      have hCcard : qC.roots.card = q.natDegree := by
        have h1 := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits qC)
        rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at h1
      have hR_le : qC.roots.map Complex.re ≤ q.roots := by
        rw [Multiset.le_iff_count]; intro r; rw [Multiset.count_map]
        have hfilt : Multiset.filter (fun w : ℂ ↦ r = w.re) qC.roots =
            Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots :=
          Multiset.filter_congr fun w hw ↦
            ⟨fun hr ↦ Complex.ext (by simpa using hr) (by simp [hall_real w hw]),
             fun hw' ↦ by rw [← hw']; simp⟩
        rw [hfilt, show (Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots).card =
            Multiset.count (r : ℂ) qC.roots by simp [Multiset.count_eq_card_filter_eq, eq_comm],
          Polynomial.count_roots, Polynomial.count_roots]
        have hrm := (Polynomial.eq_rootMultiplicity_map
          (f := algebraMap ℝ ℂ) Complex.ofReal_injective r (p := q)).symm
        simpa [qC] using hrm.le
      exact le_antisymm (Polynomial.card_roots' q)
        (by calc q.natDegree = (qC.roots.map Complex.re).card := by rw [Multiset.card_map, hCcard]
            _ ≤ q.roots.card := Multiset.card_le_card hR_le)
    refine ⟨hsplits, fun r hr ↦ ?_⟩
    have hev0 : q.eval r = 0 := (Polynomial.mem_roots hq).mp hr
    by_contra! hr_pos
    have hcoeff_nonneg : ∀ k, 0 ≤ q.coeff k := fun k ↦ by
      rw [show q = evalLastPoly x p from rfl, evalLastPoly, p.as_sum, map_sum,
        ← Polynomial.lcoeff_apply, map_sum]
      refine sum_nonneg fun s _ ↦ ?_
      simp only [Polynomial.lcoeff_apply, aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last]
      rw [prod_C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact mul_nonneg (hp_nonneg s) (prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _)
      · exact le_rfl
    have hpos_eval : 0 < q.eval r := by
      rw [Polynomial.eval_eq_sum_range]
      have hlead_pos : 0 < q.coeff q.natDegree :=
        lt_of_le_of_ne (hcoeff_nonneg _) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hq))
      exact sum_pos' (fun k _ ↦ mul_nonneg (hcoeff_nonneg k) (pow_nonneg hr_pos.le _))
        ⟨q.natDegree, mem_range.mpr (Nat.lt_succ_self _), mul_pos hlead_pos (pow_pos hr_pos _)⟩
    linarith

end HurwitzAndOperations

section PolyCapacity

/-- **Polynomial capacity** of `p : MvPolynomial (Fin m) ℝ`: the infimum of
`eval x p / ∏ i, x i` over all entrywise strictly positive vectors `x : Fin m → ℝ`. -/
noncomputable def polyCapacity {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : ℝ :=
  sInf ((fun x : Fin m → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i})

lemma polyCapacity_def {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    p.polyCapacity = sInf ((fun x : Fin m → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) :=
  rfl

private lemma eval_nonneg_of_coeff_nonneg {m : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : ∀ s, 0 ≤ p.coeff s) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval x p := by
  rw [p.as_sum, map_sum]
  exact sum_nonneg fun s _ ↦ by
    rw [eval_monomial]
    exact mul_nonneg (hp s) (prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)

lemma polyCapacity_nonneg {m : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : ∀ s, 0 ≤ p.coeff s) :
    0 ≤ p.polyCapacity := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg hp fun i ↦ (hx i).le)
    (prod_nonneg fun i _ ↦ (hx i).le)

lemma polyCapacity_le {m : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : ∀ s, 0 ≤ p.coeff s)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) : p.polyCapacity ≤ eval x p / ∏ i, x i := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg hp fun i ↦ (hw i).le)
    (prod_nonneg fun i _ ↦ (hw i).le)

private lemma one_add_inv_pow_mono {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ m := by
  induction hkm with
  | refl => exact le_rfl
  | @step n hkn ih =>
    refine ih.trans ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkn))
    have hbern : 1 + (n : ℝ) * (-(1 / ((n : ℝ) + 1) ^ 2)) ≤
        (1 + -(1 / ((n : ℝ) + 1) ^ 2)) ^ n :=
      one_add_mul_le_pow (by
        have h1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith) n
    have hfactor : 1 + -(1 / ((n : ℝ) + 1) ^ 2) =
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) / (((n : ℝ) + 1) / (n : ℝ)) := by field_simp; ring
    rw [hfactor, div_pow] at hbern
    have hmul : 1 ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (1 + (n : ℝ) * (-(1 / ((n : ℝ) + 1) ^ 2))) := by
      have hdiff : (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
          (1 + (n : ℝ) * (-(1 / ((n : ℝ) + 1) ^ 2))) - 1 = 1 / ((n : ℝ) + 1) ^ 3 := by
        field_simp; ring
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 3 := by positivity
      linarith
    have hle := hmul.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
    rw [mul_div_assoc', ← pow_succ', one_le_div (by positivity)] at hle
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hle

private lemma natDegree_evalLastPoly_le_of_isHomogeneous {m d : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℝ} (hdeg : p.IsHomogeneous d) (x : Fin m → ℝ) :
    (evalLastPoly x p).natDegree ≤ d := by
  rw [evalLastPoly, p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hsd : s.degree = d := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hs) (hdeg.coeff_eq_zero hne)
  have hle : s (Fin.last m) ≤ d := by
    rw [← hsd, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (Fin.last m))
  dsimp only [Function.comp_apply]
  simp only [aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
  rw [prod_C_pow, ← mul_assoc, ← map_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

private lemma multiset_prod_one_add_le_pow {Λ : Multiset ℝ} {d : ℕ} (hd : 0 < d)
    (hcard : Λ.card = d) (hΛ : ∀ l ∈ Λ, 0 < l) {t : ℝ} (ht : 0 < t) :
    (Λ.map fun l ↦ 1 + l * t).prod ≤ (1 + Λ.sum * t / (d : ℝ)) ^ d := by
  let L : List ℝ := Λ.toList
  have hL : (L : Multiset ℝ) = Λ := Multiset.coe_toList Λ
  have hlen : L.length = d := by rw [← Multiset.coe_card, hL, hcard]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let f : Fin L.length → ℝ := fun i ↦ 1 + L[i.val] * t
  have hf_nn : ∀ i : Fin L.length, 0 ≤ f i := fun i ↦ by
    have hmem : L[i.val] ∈ Λ := by rw [← Multiset.mem_toList]; exact List.getElem_mem _
    have hpos : 0 < L[i.val] := hΛ _ hmem
    dsimp [f]; positivity
  have hgm := pow_le_pow_left₀ (prod_nonneg fun i _ ↦ Real.rpow_nonneg (hf_nn i) _)
    (Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin L.length ↦ 1 / (d : ℝ)) f
      (fun _ _ ↦ by positivity) (by simp [hlen, hd_pos.ne']) fun i _ ↦ hf_nn i) d
  have hlhs : (∏ i : Fin L.length, f i ^ (1 / (d : ℝ))) ^ d = ∏ i : Fin L.length, f i := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn i), one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
  have hprod_eq : (∏ i : Fin L.length, f i) = (Λ.map fun l ↦ 1 + l * t).prod := by
    rw [← hL, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [f]
  have hLsum : (∑ i : Fin L.length, L[i.val]) = Λ.sum := by
    rw [← Multiset.sum_toList, ← List.sum_ofFn]
    congr 1; exact List.ext_getElem (by simp [L]) fun i _ _ ↦ by simp [L]
  have hsum_eq : (∑ i : Fin L.length, 1 / (d : ℝ) * f i) = 1 + Λ.sum * t / (d : ℝ) := by
    rw [← Finset.mul_sum]; dsimp [f]
    rw [sum_add_distrib, ← sum_mul, hLsum]; simp [hlen]; field_simp [hd_pos.ne']
  rwa [hlhs, hprod_eq, hsum_eq] at hgm

private lemma le_of_forall_pos_le_div_add {a b c : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → c ≤ a / t + b) : c ≤ b := by
  by_contra! hlt
  set δ : ℝ := c - b; have hδ : 0 < δ := by linarith
  have h1 := h (a / δ + 1) (by positivity)
  have hfrac : a / (a / δ + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have : δ * (a / δ + 1) = a + δ := by field_simp [hδ.ne']
    linarith
  linarith

private lemma real_rooted_one_var_capacity_step {m : ℕ} {q : Polynomial ℝ}
    (hq_splits : q.Splits) (hq_roots : ∀ r ∈ q.roots, r ≤ 0)
    (hq_deg : q.natDegree ≤ m + 1) (hq_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t)
    {C₀ : ℝ} (hC₀_nonneg : 0 ≤ C₀) (hC₀ : ∀ t : ℝ, 0 < t → C₀ ≤ q.eval t / t) :
    ((m : ℝ) / ((m : ℝ) + 1)) ^ m * C₀ ≤ q.derivative.eval 0 := by
  have hfac_le_one : ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hmul_le : ∀ {y : ℝ}, C₀ ≤ y → ((m : ℝ) / ((m : ℝ) + 1)) ^ m * C₀ ≤ y := fun hy ↦
    (mul_le_mul_of_nonneg_right hfac_le_one hC₀_nonneg).trans (by rwa [one_mul])
  by_cases hq0 : q = 0
  · subst hq0
    have hC0 : C₀ = 0 := le_antisymm (by simpa using hC₀ 1 zero_lt_one) hC₀_nonneg
    simp [hC0]
  · by_cases hq_eval0 : q.eval 0 = 0
    · obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hq_eval0
      simp only [map_zero, sub_zero] at hg
      have hderiv0 : q.derivative.eval 0 = g.eval 0 := by
        rw [hg, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero]
      have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have htend : Filter.Tendsto (fun t : ℝ ↦ g.eval t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (g.eval 0)) :=
        g.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hmul_le (hderiv0 ▸ ge_of_tendsto htend ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hC₀ t ht
      rwa [hg, Polynomial.eval_mul, Polynomial.eval_X, mul_div_cancel_left₀ _ ht.ne'] at this
    · set q0 : ℝ := q.eval 0
      have hq0_pos : 0 < q0 := lt_of_le_of_ne (hq_nonneg 0 le_rfl) (Ne.symm hq_eval0)
      set d : ℕ := q.natDegree
      by_cases hd0 : d = 0
      · have hconst : q = Polynomial.C q0 := by
          have hc := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hq0_eq : q0 = q.coeff 0 := by
            conv_lhs => rw [show q0 = q.eval 0 from rfl, hc, Polynomial.eval_C]
          rwa [hq0_eq]
        have hC0 : C₀ = 0 := le_antisymm (le_of_forall_pos_le_div_add hq0_pos fun t ht ↦ by
          simpa [hconst] using hC₀ t ht) hC₀_nonneg
        rw [hC0, mul_zero, hconst, Polynomial.derivative_C, Polynomial.eval_zero]
      · have hcard : q.roots.card = d := Polynomial.splits_iff_card_roots.mp hq_splits
        have hroots_neg : ∀ r ∈ q.roots, r < 0 := fun r hr ↦
          lt_of_le_of_ne (hq_roots r hr) fun h0 ↦
            hq_eval0 (by simpa [h0] using (Polynomial.mem_roots hq0).mp hr)
        let Λ : Multiset ℝ := q.roots.map fun r ↦ (-r)⁻¹
        have hΛ_pos : ∀ l ∈ Λ, 0 < l := fun l hl ↦ by
          rcases Multiset.mem_map.mp hl with ⟨r, hr, rfl⟩
          exact inv_pos.mpr (neg_pos.mpr (hroots_neg r hr))
        have hΛ_card : Λ.card = d := by simp [Λ, hcard]
        have hq_eval_eq : ∀ t : ℝ, q.eval t = q0 * (Λ.map fun l ↦ 1 + l * t).prod := fun t ↦ by
          have hev : ∀ u : ℝ, q.eval u = q.leadingCoeff * (q.roots.map fun r ↦ u - r).prod :=
            fun u ↦ by
              conv_lhs => rw [hq_splits.eq_prod_roots]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
                Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
          rw [hev t, show q0 = q.eval 0 from rfl, hev 0, mul_assoc]; congr 1
          dsimp [Λ]; rw [Multiset.map_map, ← Multiset.prod_map_mul]
          refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
          have hr0 : r ≠ 0 := (hroots_neg r hr).ne
          simp only [Function.comp_apply, zero_sub]; field_simp [hr0]; ring
        have hq_deriv0 : q.derivative.eval 0 = q0 * Λ.sum := by
          have hlog := hq_splits.eval_derivative_div_eval_of_ne_zero hq_eval0
          rw [show (q.roots.map fun z ↦ 1 / (0 - z)).sum = Λ.sum by simp [Λ, one_div]] at hlog
          rw [← hlog, mul_div_cancel₀ _ hq0_pos.ne']
        by_cases hd1 : d = 1
        · obtain ⟨l, hl⟩ := Multiset.card_eq_one.mp (hΛ_card.trans hd1)
          refine hmul_le ?_
          rw [hq_deriv0, hl, Multiset.sum_singleton]
          refine le_of_forall_pos_le_div_add hq0_pos fun t ht ↦ ?_
          have h := hC₀ t ht
          rw [hq_eval_eq, hl, Multiset.map_singleton, Multiset.prod_singleton] at h
          rwa [show q0 * (1 + l * t) / t = q0 / t + q0 * l by field_simp [ht.ne']] at h
        · have hd2 : 2 ≤ d := by omega
          have hm1 : 1 ≤ m := by omega
          have hS_pos : 0 < Λ.sum := by
            have hne : Λ ≠ 0 := fun h ↦ by simp [h] at hΛ_card; omega
            obtain ⟨l₀, hl₀⟩ := Multiset.exists_mem_of_ne_zero hne
            rw [← Multiset.cons_erase hl₀, Multiset.sum_cons]
            have herase : 0 ≤ (Λ.erase l₀).sum :=
              Multiset.sum_nonneg fun x hx ↦ (hΛ_pos x (Multiset.mem_of_mem_erase hx)).le
            linarith [hΛ_pos l₀ hl₀]
          set S : ℝ := Λ.sum
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
            linarith
          set t : ℝ := (d : ℝ) / (((d : ℝ) - 1) * S)
          have ht_pos : 0 < t := by positivity
          have hamgm := multiset_prod_one_add_le_pow (by omega) hΛ_card hΛ_pos ht_pos
          have h1St : 1 + S * t / (d : ℝ) = (d : ℝ) / ((d : ℝ) - 1) := by
            dsimp [t]; field_simp [hd_pos.ne', hd1_pos.ne', hS_pos.ne']; ring
          have hC_bound : C₀ ≤ q.derivative.eval 0 * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) := by
            calc C₀ ≤ q.eval t / t := hC₀ t ht_pos
              _ = q0 * (Λ.map fun l ↦ 1 + l * t).prod / t := by rw [hq_eval_eq]
              _ ≤ q0 * (1 + S * t / (d : ℝ)) ^ d / t := by gcongr
              _ = q0 * ((d : ℝ) / ((d : ℝ) - 1)) ^ d / t := by rw [h1St]
              _ = (q0 * S) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) := by
                  rw [show ((d : ℝ) / ((d : ℝ) - 1)) ^ d =
                    ((d : ℝ) / ((d : ℝ) - 1)) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) by
                    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]]
                  dsimp [t]; field_simp [hd_pos.ne', hd1_pos.ne', hS_pos.ne']
              _ = q.derivative.eval 0 * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) := by rw [hq_deriv0]
          have hmono : ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ m := by
            have h1 := one_add_inv_pow_mono (k := d - 1) (m := m) (by omega) (by omega)
            have hcast : (((d - 1 : ℕ) : ℝ) + 1) / ((d - 1 : ℕ) : ℝ) = (d : ℝ) / ((d : ℝ) - 1) := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel]
            rwa [hcast] at h1
          have hcancel : ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ m = 1 := by
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            rw [← mul_pow, div_mul_div_cancel₀ (by positivity), div_self hm_pos.ne', one_pow]
          calc ((m : ℝ) / ((m : ℝ) + 1)) ^ m * C₀
              ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m *
                  (q.derivative.eval 0 * (((m : ℝ) + 1) / (m : ℝ)) ^ m) :=
                mul_le_mul_of_nonneg_left
                  (hC_bound.trans (mul_le_mul_of_nonneg_left hmono (by rw [hq_deriv0]; positivity)))
                  (by positivity)
            _ = q.derivative.eval 0 *
                  (((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ m) := by ring
            _ = q.derivative.eval 0 := by rw [hcancel, mul_one]

/-- **Gurvits's 1D Capacity Step**: for any homogeneous degree-`(m + 1)` real-stable polynomial
`p : MvPolynomial (Fin (m + 1)) ℝ` with nonnegative coefficients, differentiating in the last
variable and setting it to `0` decreases the polynomial capacity by at most `(m / (m + 1)) ^ m`. -/
theorem polyCapacity_pderivLastEvalZero_ge {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp_rs : p.IsRealStable) (hp_hom : p.IsHomogeneous (m + 1))
    (hp_nonneg : ∀ s, 0 ≤ p.coeff s) :
    ((m : ℝ) / ((m : ℝ) + 1)) ^ m * p.polyCapacity ≤ (pderivLastEvalZero p).polyCapacity := by
  refine le_csInf ⟨_, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hprod_pos : 0 < ∏ i : Fin m, x i := prod_pos fun i _ ↦ hx i
  rw [le_div_iff₀ hprod_pos]
  let q : Polynomial ℝ := evalLastPoly x p
  have hderiv : q.derivative.eval 0 = eval x (pderivLastEvalZero p) := by
    simpa [q, pderivLastEvalZero_def, eval_evalLastZero] using eval_derivative_evalLastPoly x p 0
  rw [← hderiv, mul_assoc]
  have ⟨hsplits, hroots⟩ := isRealStable_evalLastPoly_splits_nonpos hp_rs hp_nonneg hx
  have hq_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t := fun t ht ↦ by
    have hsnoc : ∀ i : Fin (m + 1), 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) x t i := fun i ↦ by
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ht
      | cast j => rw [Fin.snoc_castSucc]; exact (hx j).le
    simpa [q, eval_evalLastPoly] using eval_nonneg_of_coeff_nonneg hp_nonneg hsnoc
  have hC_le : ∀ t : ℝ, 0 < t → p.polyCapacity * (∏ i : Fin m, x i) ≤ q.eval t / t := fun t ht ↦ by
    have hsnoc_pos : ∀ i : Fin (m + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) x t i := fun i ↦ by
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ht
      | cast j => rw [Fin.snoc_castSucc]; exact hx j
    have hcap := polyCapacity_le hp_nonneg hsnoc_pos
    have hprod_snoc : (∏ i : Fin (m + 1), Fin.snoc x t i) = t * ∏ i : Fin m, x i := by
      rw [Fin.prod_univ_castSucc, mul_comm]; simp
    have hev : eval (Fin.snoc x t) p = q.eval t := by
      simpa [q] using (eval_evalLastPoly x p t).symm
    rwa [hprod_snoc, hev, ← div_div, le_div_iff₀ hprod_pos] at hcap
  exact real_rooted_one_var_capacity_step hsplits hroots
    (natDegree_evalLastPoly_le_of_isHomogeneous hp_hom x) hq_nonneg
    (mul_nonneg (polyCapacity_nonneg hp_nonneg) hprod_pos.le) hC_le

private lemma isHomogeneous_pderivLastEvalZero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsHomogeneous (m + 1)) : (pderivLastEvalZero p).IsHomogeneous m := by
  intro s hs
  rw [coeff_pderivLastEvalZero] at hs
  let target : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc s 1)
  have hdeg : target.degree = m + 1 := by
    by_contra hne; exact hs (hp.coeff_eq_zero hne)
  have hsum : target.degree = s.degree + 1 := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]; simp [target]
  have hs_deg : s.degree = m := by omega
  rwa [Finsupp.degree_eq_weight_one] at hs_deg

private theorem factorial_div_pow_mul_polyCapacity_le_coeff_ones :
    ∀ {m : ℕ} (p : MvPolynomial (Fin m) ℝ),
      p.IsRealStable → p.IsHomogeneous m → (∀ s, 0 ≤ p.coeff s) →
      (m.factorial : ℝ) / (m : ℝ) ^ m * p.polyCapacity ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
  | 0, p, _, _, _ => by
    have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 ↦ (1 : ℕ))) = 0 := by
      ext i; exact Fin.elim0 i
    rw [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, pow_zero, div_one, one_mul, h0]
    have hpC : p = C (p.coeff 0) := by
      ext s; rw [show s = 0 from by ext i; exact Fin.elim0 i]; simp
    have hset : ((fun x : Fin 0 → ℝ ↦ eval x p / ∏ i, x i) '' {x | ∀ i, 0 < x i}) =
        {p.coeff 0} := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hr⟩ ↦ by rw [← hr, hpC]; simp,
        fun hr ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by rw [hpC, hr]; simp⟩⟩
    rw [polyCapacity_def, hset, csInf_singleton]
  | m + 1, p, hp_rs, hp_hom, hp_nonneg => by
    have ih := factorial_div_pow_mul_polyCapacity_le_coeff_ones (pderivLastEvalZero p)
      hp_rs.pderivLastEvalZero (isHomogeneous_pderivLastEvalZero hp_hom)
      (fun s ↦ by rw [coeff_pderivLastEvalZero]; exact hp_nonneg _)
    have hcoeff : (pderivLastEvalZero p).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
      rw [coeff_pderivLastEvalZero]; congr 1; ext i; cases i using Fin.lastCases <;> simp
    rw [hcoeff] at ih
    have htel : ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
        ((m.factorial : ℝ) / (m : ℝ) ^ m) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ', div_pow]
        field_simp [hm_pos.ne']
    rw [htel, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (polyCapacity_pderivLastEvalZero_ge hp_rs hp_hom hp_nonneg) (by positivity)).trans ih

end PolyCapacity

end MvPolynomial

namespace Matrix

section GurvitsPermanent

private lemma coeff_ones_prod_linear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (∏ i : Fin m, ∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j).coeff
      (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = A.permanent := by
  classical
  rw [Finset.prod_sum, MvPolynomial.coeff_sum]
  let ones : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hprod : ∀ f : Fin m → Fin m,
      (∏ i : Fin m, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)) =
        MvPolynomial.monomial (∑ i : Fin m, Finsupp.single (f i) 1) (∏ i : Fin m, A i (f i)) := by
    intro f
    have haux : ∀ S : Finset (Fin m),
        (∏ i ∈ S, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)) =
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (f i) 1) (∏ i ∈ S, A i (f i)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a S ha ih =>
        rw [prod_insert ha, sum_insert ha, prod_insert ha, ih,
          show MvPolynomial.C (A a (f a)) * MvPolynomial.X (f a) =
            MvPolynomial.monomial (Finsupp.single (f a) 1) (A a (f a)) by
            rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one],
          MvPolynomial.monomial_mul_monomial]
    exact haux univ
  have hsum_eq : ∀ f : Fin m → Fin m,
      (∑ i : Fin m, Finsupp.single (f i) 1) = ones ↔ Function.Bijective f := fun f ↦ by
    constructor
    · intro h
      have hsurj : Function.Surjective f := fun j ↦ by
        have hj : (∑ i : Fin m, (Finsupp.single (f i) (1 : ℕ)) j) = 1 := by
          have := congrArg (FunLike.evalAddMonoidHom (Fin m →₀ ℕ) j) h
          rw [map_sum] at this; simpa [ones] using this
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by omega : ∑ i : Fin m, (Finsupp.single (f i) (1 : ℕ)) j ≠ 0)
        simp only [Finsupp.single_apply] at hi
        split_ifs at hi with hfi
        · exact ⟨i, hfi.symm⟩
        · exact False.elim (hi rfl)
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    · intro hbij
      ext j
      change (FunLike.evalAddMonoidHom (Fin m →₀ ℕ) j)
        (∑ i : Fin m, Finsupp.single (f i) 1) = ones j
      rw [map_sum]
      obtain ⟨i₀, hi₀⟩ := hbij.2 j
      rw [sum_eq_single i₀]
      · simp [ones, hi₀]
      · intro i _ hne
        exact Finsupp.single_eq_of_ne (fun hfi ↦ hne (hbij.1 (hfi.symm.trans hi₀.symm)))
      · intro hnot; exact False.elim (hnot (mem_univ i₀))
  have hpi : (Finset.univ : Finset (Fin m)).pi (fun _ ↦ (Finset.univ : Finset (Fin m))) =
      Finset.univ.image
        (fun (f : Fin m → Fin m) (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ f i) := by
    ext g; simp only [Finset.mem_pi, mem_univ, forall_true_left, mem_image, true_and]
    exact ⟨fun _ ↦ ⟨fun i ↦ g i (mem_univ i), rfl⟩, fun _ _ ↦ trivial⟩
  rw [hpi, Finset.sum_image (fun _ _ _ _ h ↦ funext fun i ↦ congrFun (congrFun h i) (mem_univ i))]
  have hterm : ∀ f : Fin m → Fin m,
      (∏ i : Fin m, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)).coeff ones =
      if Function.Bijective f then ∏ i : Fin m, A i (f i) else 0 := fun f ↦ by
    rw [hprod f, MvPolynomial.coeff_monomial]
    change (if ones = ∑ i : Fin m, Finsupp.single (f i) 1 then ∏ i : Fin m, A i (f i) else 0) =
      if Function.Bijective f then ∏ i : Fin m, A i (f i) else 0
    exact if_congr (eq_comm.trans (hsum_eq f)) rfl rfl
  calc ∑ f : Fin m → Fin m,
        (∏ x ∈ (univ : Finset (Fin m)).attach,
          MvPolynomial.C (A x.val (f x.val)) * MvPolynomial.X (f x.val)).coeff ones
      = ∑ f : Fin m → Fin m,
          (∏ i : Fin m, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)).coeff ones :=
        sum_congr rfl fun f _ ↦ by
          rw [Finset.prod_attach (univ : Finset (Fin m))
            (fun i ↦ MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i))]
    _ = ∑ f : Fin m → Fin m, if Function.Bijective f then ∏ i : Fin m, A i (f i) else 0 :=
        sum_congr rfl fun f _ ↦ hterm f
    _ = ∑ f ∈ univ.filter Function.Bijective, ∏ i : Fin m, A i (f i) := (Finset.sum_filter _ _).symm
    _ = A.permanent := by
        rw [← permanent_transpose, permanent]
        exact (Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ (σ : Fin m → Fin m))
          (fun σ _ ↦ mem_filter.mpr ⟨mem_univ _, Equiv.bijective σ⟩)
          (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
          (fun f hf ↦ ⟨Equiv.ofBijective f (mem_filter.mp hf).2, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm

/-- **Gurvits Permanent Lower Bound**: for every entrywise nonnegative square matrix
`A : Matrix ι ι ℝ`,
`((Fintype.card ι)! / (Fintype.card ι) ^ (Fintype.card ι)) * A.capacity ≤ A.permanent`. -/
theorem permanent_ge_factorial_div_pow_mul_capacity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι * A.capacity ≤
      A.permanent := by
  set m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let B : Matrix (Fin m) (Fin m) ℝ := A.submatrix e e
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ hA (e i) (e j)
  rw [← capacity_submatrix_equiv A e e, ← permanent_submatrix_equiv A e e]
  let p : MvPolynomial (Fin m) ℝ :=
    ∏ i : Fin m, ∑ j : Fin m, MvPolynomial.C (B i j) * MvPolynomial.X j
  have hp_rs : p.IsRealStable := MvPolynomial.isRealStable_prod univ _ fun i _ ↦
    MvPolynomial.isRealStable_linear_of_nonneg univ fun j _ ↦ hB i j
  have hp_hom : p.IsHomogeneous m := by
    simpa using MvPolynomial.IsHomogeneous.prod univ
      (fun i : Fin m ↦ ∑ j : Fin m, MvPolynomial.C (B i j) * MvPolynomial.X j)
      (fun _ ↦ 1) fun i _ ↦ MvPolynomial.IsHomogeneous.sum univ _ _ fun j _ ↦
        MvPolynomial.isHomogeneous_C_mul_X (B i j) j
  have hp_nonneg : ∀ s, 0 ≤ p.coeff s := by
    have haux : ∀ S : Finset (Fin m), ∀ s,
        0 ≤ (∏ i ∈ S, ∑ j : Fin m, MvPolynomial.C (B i j) * MvPolynomial.X j).coeff s := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => intro s; rw [prod_empty, MvPolynomial.coeff_one]; split_ifs <;> positivity
      | insert a S ha ih =>
        intro s; rw [prod_insert ha, MvPolynomial.coeff_mul]
        refine sum_nonneg fun p_idx _ ↦ mul_nonneg ?_ (ih p_idx.2)
        rw [MvPolynomial.coeff_sum]
        refine sum_nonneg fun j _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs <;> [exact mul_nonneg (hB a j) zero_le_one; exact mul_nonneg (hB a j) le_rfl]
    exact haux univ
  have hcap : p.polyCapacity = B.capacity := by
    rw [MvPolynomial.polyCapacity_def, capacity_def]; congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by simp [p, mulVec, dotProduct]⟩
  have hbound :=
    MvPolynomial.factorial_div_pow_mul_polyCapacity_le_coeff_ones p hp_rs hp_hom hp_nonneg
  rwa [hcap, coeff_ones_prod_linear B] at hbound

/-- **Egorychev–Falikman / van der Waerden Theorem**: every doubly stochastic `n × n` real matrix
satisfies `n! / n^n ≤ D.permanent`. -/
theorem permanent_ge_factorial_div_pow_of_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤ D.permanent := by
  have h := permanent_ge_factorial_div_pow_mul_capacity (fun i j ↦ hD.1 i j)
  rwa [capacity_eq_one_of_mem_doublyStochastic hD, mul_one] at h

end GurvitsPermanent

section FractionalBregman

private lemma permanent_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (A : Matrix ι ι ℝ) :
    (diagonal d * A).permanent = (∏ i, d i) * A.permanent := by
  rw [← permanent_transpose, ← permanent_transpose A, permanent, permanent, Finset.mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by simp

private lemma permanent_updateRow_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i : ι) (u v : ι → ℝ) :
    (M.updateRow i (u + v)).permanent =
      (M.updateRow i u).permanent + (M.updateRow i v).permanent := by
  rw [← permanent_transpose, ← permanent_transpose (M.updateRow i u),
    ← permanent_transpose (M.updateRow i v), permanent, permanent, permanent, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_univ i)]
  have hrest : ∀ w : ι → ℝ,
      (∏ k ∈ univ.erase i, (M.updateRow i w)ᵀ (σ k) k) = ∏ k ∈ univ.erase i, M k (σ k) := fun w ↦
    prod_congr rfl fun k hk ↦ by simp [updateRow_ne (mem_erase.mp hk).1]
  rw [hrest, hrest, hrest]
  simp only [transpose_apply, updateRow_self, Pi.add_apply, add_mul]

private lemma exists_second_frac_in_row {ι : Type*} [Fintype ι]
    {f : ι → ℝ} {r : ℕ} (hr : 0 < r) (hf_nn : ∀ j, 0 ≤ f j) (hsum : ∑ j, f j = 1)
    (hf_le : ∀ j, f j ≤ (r : ℝ)⁻¹) {j₁ : ι} (hj₁ : 0 < f j₁ ∧ f j₁ < (r : ℝ)⁻¹) :
    ∃ j₂ : ι, j₂ ≠ j₁ ∧ 0 < f j₂ ∧ f j₂ < (r : ℝ)⁻¹ := by
  classical
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_contra! hall
  let c : ℕ := ((univ.erase j₁).filter fun j ↦ f j = (r : ℝ)⁻¹).card
  have hsum_er : ∑ j ∈ univ.erase j₁, f j = (c : ℝ) * (r : ℝ)⁻¹ := by
    calc ∑ j ∈ univ.erase j₁, f j
        = ∑ j ∈ univ.erase j₁, if f j = (r : ℝ)⁻¹ then (r : ℝ)⁻¹ else 0 :=
          sum_congr rfl fun j hj ↦ by
            rcases eq_or_lt_of_le (hf_nn j) with h0 | hpos
            · have hu_ne : (0 : ℝ) ≠ (r : ℝ)⁻¹ := by positivity
              simp [← h0, hu_ne]
            · simp [le_antisymm (hf_le j) (hall j (mem_erase.mp hj).1 hpos)]
      _ = (c : ℝ) * (r : ℝ)⁻¹ := by simp [c, sum_ite, nsmul_eq_mul]
  rw [← add_sum_erase _ _ (mem_univ j₁), hsum_er] at hsum
  have hmul : (r : ℝ) * f j₁ + (c : ℝ) = (r : ℝ) := by
    calc (r : ℝ) * f j₁ + (c : ℝ) = (r : ℝ) * (f j₁ + (c : ℝ) * (r : ℝ)⁻¹) := by
          rw [mul_add, mul_left_comm, mul_inv_cancel₀ hr_pos.ne', mul_one]
      _ = (r : ℝ) := by rw [hsum, mul_one]
  have hlt1 : (r : ℝ) * f j₁ < 1 := by
    calc (r : ℝ) * f j₁ < (r : ℝ) * (r : ℝ)⁻¹ := mul_lt_mul_of_pos_left hj₁.2 hr_pos
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hgt0 : 0 < (r : ℝ) * f j₁ := mul_pos hr_pos hj₁.1
  have hnat1 : c < r := by exact_mod_cast (by linarith : (c : ℝ) < (r : ℝ))
  have hnat2 : r < c + 1 := by exact_mod_cast (by linarith : (r : ℝ) < (c : ℝ) + 1)
  omega

/-- **Samorodnitsky's Fractional Brégman–Minc Bound**: if `Q : Matrix ι ι ℝ` is entrywise
nonnegative with all row sums equal to `1` and entries bounded above by `1 / r i` for positive
integers `r i`, then `Q.permanent ≤ ∏ i, Real.bregmanWeight (r i) / r i`. -/
theorem permanent_le_prod_bregmanWeight_div_of_rowSum_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Q : Matrix ι ι ℝ} {r : ι → ℕ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1)
    (hr : ∀ i, 0 < r i) (hbound : ∀ i j, Q i j ≤ 1 / (r i : ℝ)) :
    Q.permanent ≤ ∏ i, Real.bregmanWeight (r i) / (r i : ℝ) := by
  classical
  simp only [one_div] at hbound
  let fracSet : Matrix ι ι ℝ → Finset (ι × ι) := fun M ↦
    univ.filter fun p : ι × ι ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < (r p.1 : ℝ)⁻¹
  suffices hmain : ∀ k : ℕ, ∀ M : Matrix ι ι ℝ, (fracSet M).card = k →
      (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j = 1) → (∀ i j, M i j ≤ (r i : ℝ)⁻¹) →
      M.permanent ≤ ∏ i, Real.bregmanWeight (r i) / (r i : ℝ) from
    hmain (fracSet Q).card Q rfl hQ_nonneg hrow hbound
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hcard hM_nonneg hM_row hM_bound
    by_cases hk0 : k = 0
    · have hempty : fracSet M = ∅ := card_eq_zero.mp (hcard.trans hk0)
      have h01 : ∀ i j, M i j = 0 ∨ M i j = (r i : ℝ)⁻¹ := fun i j ↦ by
        have hnot : (i, j) ∉ fracSet M := by simp [hempty]
        simp only [fracSet, mem_filter, mem_univ, true_and, not_and, not_lt] at hnot
        exact (eq_or_lt_of_le (hM_nonneg i j)).imp Eq.symm fun h ↦
          le_antisymm (hM_bound i j) (hnot h)
      let A : Matrix ι ι ℝ := diagonal (fun i ↦ (r i : ℝ)) * M
      have hA_eq : ∀ i j, A i j = (r i : ℝ) * M i j := fun i j ↦ by simp [A]
      have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
        rw [hA_eq]; rcases h01 i j with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by rw [h, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hr i).ne')])
      have hA_supp : ∀ i, A.rowSupportCard i = r i := fun i ↦ by
        have hsumA : ∑ j, A i j = (r i : ℝ) := by simp_rw [hA_eq, ← mul_sum, hM_row i, mul_one]
        have hsum_card : ∑ j, A i j = (A.rowSupportCard i : ℝ) := by
          rw [rowSupportCard_eq_card_filter, ← sum_boole]
          exact sum_congr rfl fun j _ ↦ by rcases hA01 i j with h | h <;> simp [h]
        exact Nat.cast_injective (hsum_card.symm.trans hsumA)
      have hbreg := permanent_le_prod_bregmanWeight_rowSupportCard (M := A) fun i j ↦ by
        rcases hA01 i j with h | h <;> simp [h]
      rw [permanent_diagonal_mul] at hbreg
      simp_rw [hA_supp] at hbreg
      rw [prod_div_distrib, le_div_iff₀ (prod_pos fun i _ ↦ Nat.cast_pos.mpr (hr i)), mul_comm]
      exact hbreg
    · rcases card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hk0) with ⟨⟨i₀, j₁⟩, hp₁⟩
      simp only [fracSet, mem_filter, mem_univ, true_and] at hp₁
      set u : ℝ := (r i₀ : ℝ)⁻¹
      obtain ⟨j₂, hj₂_ne, hp₂_pos, hp₂_lt⟩ :=
        exists_second_frac_in_row (hr i₀) (hM_nonneg i₀) (hM_row i₀) (hM_bound i₀) hp₁
      let pertRow : ℝ → ι → ℝ := fun t j ↦
        if j = j₁ then M i₀ j₁ + t else if j = j₂ then M i₀ j₂ - t else M i₀ j
      let pertMat : ℝ → Matrix ι ι ℝ := fun t ↦ M.updateRow i₀ (pertRow t)
      have hpert_row : ∀ t : ℝ, ∀ i : ι, ∑ j, pertMat t i j = 1 := fun t i ↦ by
        by_cases hi : i = i₀
        · rw [hi]; simp only [pertMat, updateRow_self]
          have hpair : ∀ f : ι → ℝ, ∑ j, f j =
              f j₁ + f j₂ + ∑ j ∈ (univ.erase j₁).erase j₂, f j := fun f ↦ by
            rw [← add_sum_erase _ _ (mem_univ j₁),
              ← add_sum_erase _ _ (mem_erase.mpr ⟨hj₂_ne, mem_univ j₂⟩), add_assoc]
          have hrest : ∑ j ∈ (univ.erase j₁).erase j₂, pertRow t j =
              ∑ j ∈ (univ.erase j₁).erase j₂, M i₀ j :=
            sum_congr rfl fun j hj ↦ by
              simp [pertRow, (mem_erase.mp (mem_of_mem_erase hj)).1, (mem_erase.mp hj).1]
          rw [hpair, hrest, show pertRow t j₁ + pertRow t j₂ = M i₀ j₁ + M i₀ j₂ by
            simp [pertRow, hj₂_ne], ← hpair, hM_row i₀]
        · simp [pertMat, updateRow_ne hi, hM_row i]
      set a : ℝ := max (-M i₀ j₁) (M i₀ j₂ - u)
      set b : ℝ := min (u - M i₀ j₁) (M i₀ j₂)
      have ha_neg : a < 0 := max_lt (by linarith [hp₁.1]) (by linarith [hp₂_lt])
      have hb_pos : 0 < b := lt_min (by linarith [hp₁.2]) hp₂_pos
      have hfeas : ∀ t : ℝ, a ≤ t → t ≤ b →
          (∀ i j, 0 ≤ pertMat t i j) ∧ (∀ i j, pertMat t i j ≤ (r i : ℝ)⁻¹) := fun t hat htb ↦ by
        have h1 : -M i₀ j₁ ≤ t := (le_max_left _ _).trans hat
        have h2 : M i₀ j₂ - u ≤ t := (le_max_right _ _).trans hat
        have h3 : t ≤ u - M i₀ j₁ := htb.trans (min_le_left _ _)
        have h4 : t ≤ M i₀ j₂ := htb.trans (min_le_right _ _)
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> by_cases hi : i = i₀
        · rw [hi]; simp only [pertMat, updateRow_self, pertRow]
          split_ifs <;> linarith [hM_nonneg i₀ j]
        · simpa [pertMat, updateRow_ne hi] using hM_nonneg i j
        · rw [hi]; simp only [pertMat, updateRow_self, pertRow]
          split_ifs <;> linarith [hM_bound i₀ j]
        · simpa [pertMat, updateRow_ne hi] using hM_bound i j
      have hsub : ∀ t : ℝ, fracSet (pertMat t) ⊆ fracSet M := fun t ⟨i, j⟩ hp ↦ by
        simp only [fracSet, mem_filter, mem_univ, true_and] at hp ⊢
        by_cases hi : i = i₀
        · subst hi; by_cases hj1 : j = j₁
          · subst hj1; exact hp₁
          · by_cases hj2 : j = j₂
            · subst hj2; exact ⟨hp₂_pos, hp₂_lt⟩
            · simpa [pertMat, updateRow_self, pertRow, hj1, hj2] using hp
        · simpa [pertMat, updateRow_ne hi] using hp
      have hdrop : ∀ t : ℝ, (i₀, j₁) ∉ fracSet (pertMat t) ∨ (i₀, j₂) ∉ fracSet (pertMat t) →
          (fracSet (pertMat t)).card < k := fun t hnot ↦ by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub t, fun heq ↦ ?_⟩)
        rcases hnot with h1 | h2
        · exact h1 (heq ▸ mem_filter.mpr ⟨mem_univ _, hp₁⟩)
        · exact h2 (heq ▸ mem_filter.mpr ⟨mem_univ _, hp₂_pos, hp₂_lt⟩)
      have ha_card : (fracSet (pertMat a)).card < k := hdrop a <| by
        rcases max_choice (-M i₀ j₁) (M i₀ j₂ - u) with ha1 | ha2
        · exact Or.inl (by simp [fracSet, pertMat, pertRow, show a = -M i₀ j₁ from ha1])
        · exact Or.inr (by
            simp [fracSet, pertMat, pertRow, hj₂_ne, show a = M i₀ j₂ - u from ha2, u])
      have hb_card : (fracSet (pertMat b)).card < k := hdrop b <| by
        rcases min_choice (u - M i₀ j₁) (M i₀ j₂) with hb1 | hb2
        · exact Or.inl (by simp [fracSet, pertMat, pertRow, show b = u - M i₀ j₁ from hb1, u])
        · exact Or.inr (by simp [fracSet, pertMat, pertRow, hj₂_ne, show b = M i₀ j₂ from hb2])
      have hab : a ≤ b := (ha_neg.trans hb_pos).le
      have hQa := ih _ ha_card (pertMat a) rfl (hfeas a le_rfl hab).1 (hpert_row a)
        (hfeas a le_rfl hab).2
      have hQb := ih _ hb_card (pertMat b) rfl (hfeas b hab le_rfl).1 (hpert_row b)
        (hfeas b hab le_rfl).2
      set lam : ℝ := b / (b - a)
      have hba_pos : 0 < b - a := by linarith
      have hlam_nn : 0 ≤ lam := div_nonneg hb_pos.le hba_pos.le
      have h1lam_nn : 0 ≤ 1 - lam := by
        rw [show 1 - lam = -a / (b - a) by dsimp [lam]; field_simp [hba_pos.ne']; ring]
        exact div_nonneg (by linarith) hba_pos.le
      have hrow_comb : M = M.updateRow i₀ (lam • pertRow a + (1 - lam) • pertRow b) := by
        ext i j; by_cases hi : i = i₀
        · rw [hi]
          have hlin : lam * a + (1 - lam) * b = 0 := by
            dsimp [lam]; field_simp [hba_pos.ne']; ring
          simp only [updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pertRow]
          split_ifs with hj1 hj2
          · subst hj1; linarith
          · subst hj2; linarith
          · linarith
        · simp [updateRow_ne hi]
      rw [hrow_comb, permanent_updateRow_add, permanent_updateRow_smul, permanent_updateRow_smul]
      set B : ℝ := ∏ i, Real.bregmanWeight (r i) / (r i : ℝ)
      calc lam * (pertMat a).permanent + (1 - lam) * (pertMat b).permanent
          ≤ lam * B + (1 - lam) * B :=
            add_le_add (mul_le_mul_of_nonneg_left hQa hlam_nn)
              (mul_le_mul_of_nonneg_left hQb h1lam_nn)
        _ = B := by ring

end FractionalBregman

section Witnesses

/-- **Equality witness in Egorychev–Falikman (`J_2`)**: the uniform `2 × 2` doubly stochastic
matrix `J_2` with all entries `1/2` is doubly stochastic and attains `per J_2 = 2!/2^2`. -/
theorem permanent_uniformDoublyStochastic_fin_two :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    J₂ ∈ doublyStochastic ℝ (Fin 2) ∧
      J₂.permanent = ((Fintype.card (Fin 2)).factorial : ℝ) /
        (Fintype.card (Fin 2) : ℝ) ^ Fintype.card (Fin 2) := by
  intro J₂
  refine ⟨(mem_doublyStochastic_iff_sum).mpr
    ⟨fun _ _ ↦ by norm_num [J₂], fun _ ↦ by simp [J₂], fun _ ↦ by simp [J₂]⟩, ?_⟩
  rw [permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin 2), (∏ i : Fin 2, J₂ (σ i) i) = 1 / 4 := fun σ ↦ by
    simp [J₂]; norm_num
  simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- **Strict-inequality witness in Egorychev–Falikman (`I_2`)**: the `2 × 2` identity matrix is
doubly stochastic and has permanent `1 > 2!/2^2 = 1/2`. -/
theorem factorial_div_pow_lt_permanent_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ doublyStochastic ℝ (Fin 2) ∧
      ((Fintype.card (Fin 2)).factorial : ℝ) / (Fintype.card (Fin 2) : ℝ) ^ Fintype.card (Fin 2) <
        (1 : Matrix (Fin 2) (Fin 2) ℝ).permanent := by
  refine ⟨Submonoid.one_mem _, ?_⟩
  rw [permanent_one, Fintype.card_fin]; norm_num [Nat.factorial]

end Witnesses

end Matrix

namespace MvPolynomial

section RealStableWitnesses

/-- Positive witness for `IsRealStable` on a nontrivial polynomial ring: `X 0 + X 1` is
real-stable. -/
theorem isRealStable_X_add_X_fin_two :
    (X (0 : Fin 2) + X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsRealStable := by
  have h := isRealStable_linear_of_nonneg (σ := Fin 2) univ (c := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one)
  simpa [Fin.sum_univ_two] using h

/-- Negative witness for `IsRealStable` on a nontrivial polynomial ring: `X 0 ^ 2 + 1` is not
real-stable (it vanishes at `(I, I)` in the open upper half-plane). -/
theorem not_isRealStable_X_sq_add_one_fin_two :
    ¬ ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + 1).IsRealStable := by
  rw [isRealStable_iff]; push Not
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Complex.I, fun _ ↦ by simp, by simp [Complex.I_sq]⟩
  have := congrArg (eval (fun _ : Fin 2 ↦ (0 : ℝ))) h0; simp at this

end RealStableWitnesses

end MvPolynomial
