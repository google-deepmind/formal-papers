module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Cleared Linear Differential Systems, Functional Independence, and Nonsingular Algebraic Points

This module formalizes polynomial-cleared first-order inhomogeneous linear differential systems over
$\mathbb{C}[z]$, functional algebraic independence over $\mathbb{C}(z)$ (represented via cleared
coefficients in $\mathbb{C}[z]$), and nonsingular nonzero algebraic evaluation points in
$\overline{\mathbb{Q}}^\times$ outside the roots of the clearing polynomial. All definitions and
theorems operate directly on canonical Mathlib carriers (`ℂ → ℂ`, `Polynomial ℂ`,
`Matrix ι ι (Polynomial ℂ)`, and `MvPolynomial ι (Polynomial ℂ)`).

We establish invariance under reindexing and left polynomial multiplication for cleared linear
differential systems, prove functional algebraic independence over $\mathbb{C}(z)$ for exponential
families $z \mapsto \exp(\mu_i z)$ with $\mathbb{Z}$-linearly independent real exponents $\mu_i$
(together with rank-$1$, univariate polynomial, and rank-$2$ specializations), characterize generic
nondegeneracy $T \neq 0$ by the existence of nonsingular nonzero algebraic evaluation points, and
provide nontrivial positive and negative witnesses for every predicate.

## Main declarations

* `SiegelShidlovsky.SatisfiesClearedLinearDiffEq`,
  `SiegelShidlovsky.satisfiesClearedLinearDiffEq_iff`: solution predicate for polynomial-cleared
  first-order inhomogeneous linear differential systems over $\mathbb{C}[z]$.
* `SiegelShidlovsky.satisfiesClearedLinearDiffEq_reindex`,
  `SiegelShidlovsky.SatisfiesClearedLinearDiffEq.mul_poly`,
  `SiegelShidlovsky.satisfiesClearedLinearDiffEq_exp_const_mul`,
  `SiegelShidlovsky.not_satisfiesClearedLinearDiffEq_const_one`: reindexing invariance, left
  polynomial scaling, diagonal exponential solutions, and constant-family non-solution.
* `SiegelShidlovsky.IsAlgIndepOverRatFunc`, `SiegelShidlovsky.isAlgIndepOverRatFunc_iff`,
  `SiegelShidlovsky.IsAlgIndepOverRatFunc.comp_injective`,
  `SiegelShidlovsky.isAlgIndepOverRatFunc_iff_injective_eval₂Hom`: functional algebraic independence
  over $\mathbb{C}(z)$, injective pullback, and evaluation ring-homomorphism injectivity.
* `SiegelShidlovsky.isAlgIndepOverRatFunc_exp_ofReal_mul`,
  `SiegelShidlovsky.isAlgIndepOverRatFunc_singleton_exp`,
  `SiegelShidlovsky.eval_poly_exp_eq_zero`,
  `SiegelShidlovsky.linearIndependent_one_sqrt_two`,
  `SiegelShidlovsky.isAlgIndepOverRatFunc_exp_pair_sqrt_two`: unconditional functional algebraic
  independence of exponential families with $\mathbb{Z}$-linearly independent real exponents.
* `SiegelShidlovsky.IsNonsingularAlgebraicPoint`,
  `SiegelShidlovsky.isNonsingularAlgebraicPoint_iff`,
  `SiegelShidlovsky.exists_nat_isNonsingularAlgebraicPoint_of_ne_zero`,
  `SiegelShidlovsky.exists_isNonsingularAlgebraicPoint_iff`: nonsingular nonzero algebraic
  evaluation points, bounded integer witnesses in $\{1, \dots, \deg T + 1\}$, and equivalence of
  existence with $T \neq 0$.
-/

@[expose] public section

open Finset Filter Polynomial
open scoped Topology

namespace SiegelShidlovsky

/-! ### Cleared First-Order Inhomogeneous Linear Differential Systems -/

/-- Predicate asserting that an $\iota$-indexed family $f : \iota \to \mathbb{C} \to \mathbb{C}$
over a finite index type $\iota$ is complex-differentiable on $\mathbb{C}$ and satisfies the
polynomial-cleared first-order inhomogeneous linear differential system
$T(z) f_i'(z) = b_i(z) + \sum_{j \in \iota} A_{i,j}(z) f_j(z)$ for all $i \in \iota$ and
$z \in \mathbb{C}$. -/
def SatisfiesClearedLinearDiffEq {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) : Prop :=
  (∀ i : ι, Differentiable ℂ (f i)) ∧
  ∀ (i : ι) (z : ℂ),
    T.eval z * deriv (f i) z =
      (b i).eval z + ∑ j : ι, (A i j).eval z * f j z

/-- Definitional unfolding lemma for `SiegelShidlovsky.SatisfiesClearedLinearDiffEq`. -/
lemma satisfiesClearedLinearDiffEq_def {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) :
    SatisfiesClearedLinearDiffEq T A b f =
      ((∀ i : ι, Differentiable ℂ (f i)) ∧
        ∀ (i : ι) (z : ℂ),
          T.eval z * deriv (f i) z =
            (b i).eval z + ∑ j : ι, (A i j).eval z * f j z) :=
  rfl

/-- Equivalence unfolding `SiegelShidlovsky.SatisfiesClearedLinearDiffEq`. -/
@[simp, grind =]
lemma satisfiesClearedLinearDiffEq_iff {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) :
    SatisfiesClearedLinearDiffEq T A b f ↔
      (∀ i : ι, Differentiable ℂ (f i)) ∧
      ∀ (i : ι) (z : ℂ),
        T.eval z * deriv (f i) z =
          (b i).eval z + ∑ j : ι, (A i j).eval z * f j z :=
  Iff.rfl

/-- Every coordinate function of a solution to `SiegelShidlovsky.SatisfiesClearedLinearDiffEq` is
complex-differentiable on $\mathbb{C}$. -/
theorem SatisfiesClearedLinearDiffEq.differentiable {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : SatisfiesClearedLinearDiffEq T A b f) (i : ι) :
    Differentiable ℂ (f i) :=
  hf.1 i

/-- Pointwise polynomial-cleared differential identity for any solution to
`SiegelShidlovsky.SatisfiesClearedLinearDiffEq`. -/
theorem SatisfiesClearedLinearDiffEq.mul_deriv_eq {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : SatisfiesClearedLinearDiffEq T A b f) (i : ι) (z : ℂ) :
    T.eval z * deriv (f i) z = (b i).eval z + ∑ j : ι, (A i j).eval z * f j z :=
  hf.2 i z

/-- Invariance of `SiegelShidlovsky.SatisfiesClearedLinearDiffEq` under reindexing the finite
coordinate type along an equivalence $e : \iota \simeq \kappa$. -/
theorem satisfiesClearedLinearDiffEq_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ))
    (b : ι → Polynomial ℂ) (f : ι → ℂ → ℂ) :
    SatisfiesClearedLinearDiffEq T (Matrix.reindex e e A) (b ∘ e.symm) (f ∘ e.symm) ↔
      SatisfiesClearedLinearDiffEq T A b f := by
  simp only [satisfiesClearedLinearDiffEq_iff, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  refine ⟨fun ⟨hd, heq⟩ ↦ ⟨fun i ↦ ?_, fun i z ↦ ?_⟩,
    fun ⟨hd, heq⟩ ↦ ⟨fun k ↦ hd (e.symm k), fun k z ↦ ?_⟩⟩
  · simpa using hd (e i)
  · have h := heq (e i) z
    rw [e.symm_apply_apply] at h
    rw [h]
    congr 1
    exact Equiv.sum_comp e.symm fun j ↦ (A i j).eval z * f j z
  · rw [heq (e.symm k) z]
    congr 1
    exact (Equiv.sum_comp e.symm fun j ↦ (A (e.symm k) j).eval z * f j z).symm

/-- Left-multiplying the clearing polynomial $T$, coefficient matrix $A$, and inhomogeneous vector
$b$ by any polynomial $P \in \mathbb{C}[z]$ preserves
`SiegelShidlovsky.SatisfiesClearedLinearDiffEq`. -/
theorem SatisfiesClearedLinearDiffEq.mul_poly {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : SatisfiesClearedLinearDiffEq T A b f) (P : Polynomial ℂ) :
    SatisfiesClearedLinearDiffEq (P * T) (P • A) (P • b) f := by
  refine ⟨hf.differentiable, fun i z ↦ ?_⟩
  rw [Polynomial.eval_mul, mul_assoc, hf.mul_deriv_eq i z, mul_add, Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul, mul_assoc]

/-- For any finite index type $\iota$ with decidable equality and any scalar family
$\mu : \iota \to \mathbb{C}$, the exponential family $f_i(z) = \exp(\mu_i z)$ satisfies the
homogeneous diagonal differential system $1 \cdot f_i'(z) = \mu_i f_i(z)$. -/
theorem satisfiesClearedLinearDiffEq_exp_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) :
    SatisfiesClearedLinearDiffEq 1 (Matrix.diagonal fun i ↦ Polynomial.C (μ i)) 0
      (fun i z ↦ Complex.exp (μ i * z)) := by
  rw [satisfiesClearedLinearDiffEq_iff]
  refine ⟨fun i ↦ ?_, fun i z ↦ ?_⟩
  · exact Complex.differentiable_exp.comp (differentiable_id.const_mul (μ i))
  · have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (μ i * w))
        (Complex.exp (μ i * z) * μ i) z := by
      simpa using ((hasDerivAt_id z).const_mul (μ i)).cexp
    rw [hd.deriv, eval_one, one_mul, Pi.zero_apply, eval_zero, zero_add]
    have hsum : (∑ j : ι, (Matrix.diagonal (fun k ↦ Polynomial.C (μ k)) i j).eval z *
        Complex.exp (μ j * z)) = μ i * Complex.exp (μ i * z) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Matrix.diagonal_apply_ne' _ hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, mul_comm]

/-- The $1$-tuple `![Complex.exp]` satisfies the cleared differential equation
$1 \cdot y_0'(z) = 0 + 1 \cdot y_0(z)$. -/
theorem satisfiesClearedLinearDiffEq_singleton_exp :
    SatisfiesClearedLinearDiffEq 1 1 0 ![Complex.exp] := by
  rw [satisfiesClearedLinearDiffEq_iff]
  refine ⟨fun i ↦ ?_, fun i z ↦ ?_⟩
  · fin_cases i
    exact Complex.differentiable_exp
  · fin_cases i
    simp [Complex.deriv_exp, Matrix.one_apply]

private lemma exp_ne_exp_sqrt_two_mul :
    Complex.exp ≠ fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z) := by
  intro h
  have hd := congrArg (fun g : ℂ → ℂ ↦ deriv g 0) h
  have hd1 : deriv Complex.exp 0 = 1 := by simp [Complex.deriv_exp]
  have hd2 : deriv (fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)) 0 = (Real.sqrt 2 : ℂ) := by
    have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * w))
        (Complex.exp ((Real.sqrt 2 : ℂ) * 0) * (Real.sqrt 2 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.sqrt 2 : ℂ)).cexp
    simpa using hderiv.deriv
  rw [hd1, hd2] at hd
  have hreal : (1 : ℝ) = Real.sqrt 2 := Complex.ofReal_injective hd
  exact irrational_sqrt_two ⟨1, by simpa using hreal.symm⟩

/-- Non-vacuity witness for `SiegelShidlovsky.SatisfiesClearedLinearDiffEq` on `Fin 2` with a
nonzero clearing polynomial and distinct coordinate functions. -/
theorem exists_satisfiesClearedLinearDiffEq :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
      (b : Fin 2 → Polynomial ℂ) (f : Fin 2 → ℂ → ℂ),
      T ≠ 0 ∧ SatisfiesClearedLinearDiffEq T A b f ∧ f 0 ≠ f 1 := by
  let μ : Fin 2 → ℂ := ![1, (Real.sqrt 2 : ℂ)]
  refine ⟨1, Matrix.diagonal (fun i ↦ Polynomial.C (μ i)), 0,
    fun i z ↦ Complex.exp (μ i * z), one_ne_zero,
    satisfiesClearedLinearDiffEq_exp_const_mul μ, ?_⟩
  simpa [μ] using exp_ne_exp_sqrt_two_mul

/-- On any nonempty finite index type $\iota$, the constant family $z \mapsto 1$ does not satisfy
the homogeneous identity differential system $(1, I_\iota, 0)$. -/
theorem not_satisfiesClearedLinearDiffEq_const_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ¬ SatisfiesClearedLinearDiffEq 1 (1 : Matrix ι ι (Polynomial ℂ)) 0
      (fun (_ : ι) (_ : ℂ) ↦ 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [satisfiesClearedLinearDiffEq_iff]
  rintro ⟨-, hsol⟩
  have h0 := hsol i₀ 0
  rw [deriv_const, eval_one, mul_zero, Pi.zero_apply, eval_zero, zero_add,
    Finset.sum_eq_single i₀] at h0
  · simp at h0
  · intro j _ hji
    simp [Matrix.one_apply_ne' hji]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- Non-tautology witness for `SiegelShidlovsky.SatisfiesClearedLinearDiffEq` on `Fin 2` with a
nonzero clearing polynomial and distinct coordinate functions. -/
theorem exists_not_satisfiesClearedLinearDiffEq :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
      (b : Fin 2 → Polynomial ℂ) (f : Fin 2 → ℂ → ℂ),
      T ≠ 0 ∧ ¬ SatisfiesClearedLinearDiffEq T A b f ∧ f 0 ≠ f 1 := by
  refine ⟨1, 1, 0, ![fun _ ↦ 1, fun _ ↦ 0], one_ne_zero, ?_,
    fun h ↦ one_ne_zero (congrFun h 0)⟩
  rw [satisfiesClearedLinearDiffEq_iff]
  rintro ⟨-, hsol⟩
  have h0 := hsol 0 0
  simp [Fin.sum_univ_two] at h0

/-! ### Functional Algebraic Independence over $\mathbb{C}(z)$ -/

/-- Functional algebraic independence of an $\iota$-indexed family
$f : \iota \to \mathbb{C} \to \mathbb{C}$ over $\mathbb{C}(z)$ (cleared to $\mathbb{C}[z]$):
every multivariate polynomial $Q \in (\mathbb{C}[z])[X_i]_{i \in \iota}$ vanishing pointwise at
$(z, (f_i(z))_{i \in \iota})$ for all $z \in \mathbb{C}$ is identically zero. -/
def IsAlgIndepOverRatFunc {ι : Type*} (f : ι → ℂ → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι (Polynomial ℂ),
    (∀ z : ℂ, MvPolynomial.eval (fun i : ι ↦ f i z)
      (MvPolynomial.map (Polynomial.evalRingHom z) Q) = 0) → Q = 0

/-- Definitional unfolding lemma for `SiegelShidlovsky.IsAlgIndepOverRatFunc`. -/
lemma isAlgIndepOverRatFunc_def {ι : Type*} (f : ι → ℂ → ℂ) :
    IsAlgIndepOverRatFunc f =
      (∀ Q : MvPolynomial ι (Polynomial ℂ),
        (∀ z : ℂ, MvPolynomial.eval (fun i : ι ↦ f i z)
          (MvPolynomial.map (Polynomial.evalRingHom z) Q) = 0) → Q = 0) :=
  rfl

/-- Equivalence unfolding `SiegelShidlovsky.IsAlgIndepOverRatFunc`. -/
@[simp, grind =]
lemma isAlgIndepOverRatFunc_iff {ι : Type*} (f : ι → ℂ → ℂ) :
    IsAlgIndepOverRatFunc f ↔
      ∀ Q : MvPolynomial ι (Polynomial ℂ),
        (∀ z : ℂ, MvPolynomial.eval (fun i : ι ↦ f i z)
          (MvPolynomial.map (Polynomial.evalRingHom z) Q) = 0) → Q = 0 :=
  Iff.rfl

/-- Pullback of `SiegelShidlovsky.IsAlgIndepOverRatFunc` along an injective index map
$g : \kappa \to \iota$. -/
theorem IsAlgIndepOverRatFunc.comp_injective {ι κ : Type*} {f : ι → ℂ → ℂ} {g : κ → ι}
    (hg : Function.Injective g) (hf : IsAlgIndepOverRatFunc f) :
    IsAlgIndepOverRatFunc (f ∘ g) := by
  intro Q hQ
  refine MvPolynomial.rename_injective _ hg ?_
  rw [map_zero]
  refine hf (MvPolynomial.rename g Q) fun z ↦ ?_
  rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
  exact hQ z

/-- Invariance of `SiegelShidlovsky.IsAlgIndepOverRatFunc` under reindexing along an equivalence
$e : \kappa \simeq \iota$. -/
theorem isAlgIndepOverRatFunc_comp_equiv {ι κ : Type*} (e : κ ≃ ι) (f : ι → ℂ → ℂ) :
    IsAlgIndepOverRatFunc (f ∘ e) ↔ IsAlgIndepOverRatFunc f := by
  refine ⟨fun h ↦ ?_, IsAlgIndepOverRatFunc.comp_injective e.injective⟩
  have h' := IsAlgIndepOverRatFunc.comp_injective e.symm.injective h
  rwa [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at h'

/-- Equivalence between `SiegelShidlovsky.IsAlgIndepOverRatFunc` and injectivity of the canonical
evaluation ring homomorphism `MvPolynomial.eval₂Hom` from `MvPolynomial ι (Polynomial ℂ)` into the
function ring `ℂ → ℂ`. -/
theorem isAlgIndepOverRatFunc_iff_injective_eval₂Hom {ι : Type*} (f : ι → ℂ → ℂ) :
    IsAlgIndepOverRatFunc f ↔
      Function.Injective
        (MvPolynomial.eval₂Hom (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).toRingHom f) := by
  let φ : MvPolynomial ι (Polynomial ℂ) →+* (ℂ → ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).toRingHom f
  have hpointwise : ∀ (Q : MvPolynomial ι (Polynomial ℂ)) (z : ℂ),
      φ Q z = MvPolynomial.eval (fun i : ι ↦ f i z)
        (MvPolynomial.map (Polynomial.evalRingHom z) Q) := by
    intro Q z
    let evz : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z
    change evz (φ Q) = _
    have hcomp : evz.comp φ =
        (MvPolynomial.eval (fun i : ι ↦ f i z)).comp
          (MvPolynomial.map (Polynomial.evalRingHom z)) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.map_C,
          Polynomial.coe_evalRingHom, MvPolynomial.eval_C]
        have h1 : evz.comp (algebraMap ℂ (ℂ → ℂ)) = RingHom.id ℂ := by ext c; rfl
        rw [h1, Polynomial.eval₂_id]
        rfl
      · intro i
        simp [φ, evz]
    exact RingHom.congr_fun hcomp Q
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero, isAlgIndepOverRatFunc_iff]
  refine ⟨fun h Q hQ ↦ h Q fun z ↦ ?_, fun h Q hQ ↦ h Q ?_⟩
  · rw [← hpointwise Q z, hQ, Pi.zero_apply]
  · ext z
    rw [hpointwise Q z, hQ z, Pi.zero_apply]

/-- Every coordinate function of a family satisfying `SiegelShidlovsky.IsAlgIndepOverRatFunc` is
not identically zero. -/
theorem IsAlgIndepOverRatFunc.ne_zero {ι : Type*} {f : ι → ℂ → ℂ}
    (hf : IsAlgIndepOverRatFunc f) (i : ι) : f i ≠ 0 := by
  intro hfi
  have hX : (MvPolynomial.X i : MvPolynomial ι (Polynomial ℂ)) = 0 :=
    hf (MvPolynomial.X i) fun z ↦ by
      rw [MvPolynomial.map_X, MvPolynomial.eval_X, hfi, Pi.zero_apply]
  exact MvPolynomial.X_ne_zero i hX

private lemma tendsto_ofReal_zero {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ (g x : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp hg
  simpa [Function.comp_def] using h

private lemma tendsto_poly_div_pow_atTop (p : Polynomial ℂ) (r : ℕ) (hdeg : p.natDegree ≤ r) :
    Tendsto (fun x : ℝ ↦ p.eval (x : ℂ) / (x : ℂ) ^ r) atTop (𝓝 (p.coeff r)) := by
  have hsum : ∀ x : ℝ, p.eval (x : ℂ) = ∑ k ∈ range (r + 1), p.coeff k * (x : ℂ) ^ k := by
    intro x
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x : ℂ)
  have hterm : ∀ k ∈ range (r + 1),
      Tendsto (fun x : ℝ ↦ p.coeff k * (x : ℂ) ^ k / (x : ℂ) ^ r) atTop
        (𝓝 (if k = r then p.coeff r else 0)) := by
    intro k hk
    rw [mem_range_succ_iff] at hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      simp [hx0]
    · simp only [hlt.ne, ↓reduceIte]
      have hreal : Tendsto (fun x : ℝ ↦ (x ^ (r - k))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlt))
      have hcomplex := tendsto_ofReal_zero hreal
      have hmul := tendsto_const_nhds.mul hcomplex (a := p.coeff k)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hpow : (x : ℂ) ^ r = (x : ℂ) ^ k * (x : ℂ) ^ (r - k) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      push_cast
      rw [hpow, mul_div_assoc]
      congr 1
      field_simp [hx0]
  have htot := tendsto_finsetSum (range (r + 1)) hterm
  have hsum_val : (∑ k ∈ range (r + 1), if k = r then p.coeff r else 0) = p.coeff r := by
    simp [Finset.sum_ite_eq']
  rw [hsum_val] at htot
  refine htot.congr fun x ↦ ?_
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum x]

private lemma tendsto_poly_mul_exp_neg_atTop (p : Polynomial ℂ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ p.eval (x : ℂ) * (Real.exp (-c * x) : ℂ)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simpa [Polynomial.eval_add, add_mul] using hp₁.add hp₂
  | monomial n a =>
    have h1 : Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have h2 : Tendsto (fun x : ℝ ↦ (c * x) ^ n * Real.exp (-(c * x))) atTop (𝓝 0) :=
      h1.comp (Filter.tendsto_id.const_mul_atTop hc)
    have h3 : Tendsto (fun x : ℝ ↦ (c ^ n)⁻¹ * ((c * x) ^ n * Real.exp (-(c * x))))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h2
    have h4 : Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-c * x)) atTop (𝓝 0) := by
      refine h3.congr fun x ↦ ?_
      have hc0 : c ^ n ≠ 0 := pow_ne_zero n hc.ne'
      rw [neg_mul]
      calc (c ^ n)⁻¹ * ((c * x) ^ n * Real.exp (-(c * x)))
        _ = ((c ^ n)⁻¹ * c ^ n) * (x ^ n * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = x ^ n * Real.exp (-(c * x)) := by rw [inv_mul_cancel₀ hc0, one_mul]
    have h5 := tendsto_ofReal_zero h4
    have h6 := tendsto_const_nhds.mul h5 (a := a)
    rw [mul_zero] at h6
    refine h6.congr fun x ↦ ?_
    push_cast
    rw [Polynomial.eval_monomial, mul_assoc]

private lemma tendsto_poly_mul_exp_neg_div_pow_atTop (p : Polynomial ℂ) {c : ℝ} (hc : 0 < c)
    (r : ℕ) :
    Tendsto (fun x : ℝ ↦ p.eval (x : ℂ) * (Real.exp (-c * x) : ℂ) / (x : ℂ) ^ r)
      atTop (𝓝 0) := by
  have hexp := tendsto_poly_mul_exp_neg_atTop p hc
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · simpa [hr0] using hexp
  · have hinv_real : Tendsto (fun x : ℝ ↦ (x ^ r)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hr_ne)
    have hinv := tendsto_ofReal_zero hinv_real
    have hprod := hexp.mul hinv
    rw [mul_zero] at hprod
    refine hprod.congr fun x ↦ ?_
    push_cast
    rw [div_eq_mul_inv]

private lemma injective_finsupp_real_weight {ι : Type*} {μ : ι → ℝ} (hlin : LinearIndependent ℤ μ) :
    Function.Injective (fun u : ι →₀ ℕ ↦ u.sum fun i k ↦ (k : ℝ) * μ i) := by
  intro u₁ u₂ heq
  classical
  let s : Finset ι := u₁.support ∪ u₂.support
  have hsum : ∑ i ∈ s, ((u₁ i : ℤ) - (u₂ i : ℤ)) • μ i = 0 := by
    have hs1 : u₁.sum (fun i k ↦ (k : ℝ) * μ i) = ∑ i ∈ s, (u₁ i : ℝ) * μ i :=
      Finsupp.sum_of_support_subset u₁ Finset.subset_union_left _ fun _ _ ↦ by simp
    have hs2 : u₂.sum (fun i k ↦ (k : ℝ) * μ i) = ∑ i ∈ s, (u₂ i : ℝ) * μ i :=
      Finsupp.sum_of_support_subset u₂ Finset.subset_union_right _ fun _ _ ↦ by simp
    have hsub : ∑ i ∈ s, ((u₁ i : ℝ) - (u₂ i : ℝ)) * μ i = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← hs1, ← hs2, heq, sub_self]
    simpa [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast] using hsub
  have hall := linearIndependent_iff'.mp hlin s (fun i ↦ (u₁ i : ℤ) - (u₂ i : ℤ)) hsum
  ext i
  by_cases hi : i ∈ s
  · have hi0 := hall i hi
    omega
  · simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, Classical.not_not] at hi
    rw [hi.1, hi.2]

private lemma finsupp_prod_exp_ofReal_mul {ι : Type*} (μ : ι → ℝ) (u : ι →₀ ℕ) (x : ℝ) :
    (u.prod fun i k ↦ Complex.exp ((μ i : ℂ) * (x : ℂ)) ^ k) =
      (Real.exp ((u.sum fun i k ↦ (k : ℝ) * μ i) * x) : ℂ) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      hu₁, hu₂, add_mul, Real.exp_add, Complex.ofReal_mul]
  | single i k =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.sum_single_index (by simp),
      ← Complex.exp_natCast_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- For any index type $\iota$ and any $\mathbb{Z}$-linearly independent real family
$\mu : \iota \to \mathbb{R}$, the exponential family $f_i(z) = \exp(\mu_i z)$ is functionally
algebraically independent over $\mathbb{C}(z)$. -/
theorem isAlgIndepOverRatFunc_exp_ofReal_mul {ι : Type*} {μ : ι → ℝ}
    (hlin : LinearIndependent ℤ μ) :
    IsAlgIndepOverRatFunc (fun i (z : ℂ) ↦ Complex.exp ((μ i : ℂ) * z)) := by
  rw [isAlgIndepOverRatFunc_iff]
  intro Q hQ
  by_contra hne
  classical
  let w : (ι →₀ ℕ) → ℝ := fun u ↦ u.sum fun i k ↦ (k : ℝ) * μ i
  have hwinj : Function.Injective w := injective_finsupp_real_weight hlin
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    Finset.exists_max_image Q.support w (MvPolynomial.support_nonempty.mpr hne)
  let pd : Polynomial ℂ := Q.coeff u₀
  have hpd_ne : pd ≠ 0 := MvPolynomial.mem_support_iff.mp hu₀_mem
  let r : ℕ := pd.natDegree
  have hlead_ne : pd.coeff r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpd_ne
  have hmain : Tendsto (fun x : ℝ ↦ pd.eval (x : ℂ) / (x : ℂ) ^ r) atTop (𝓝 (pd.coeff r)) :=
    tendsto_poly_div_pow_atTop pd r le_rfl
  have hlower : ∀ u ∈ Q.support.erase u₀,
      Tendsto (fun x : ℝ ↦
        (Q.coeff u).eval (x : ℂ) *
          (Real.exp (-(w u₀ - w u) * x) : ℂ) / (x : ℂ) ^ r)
        atTop (𝓝 0) := by
    intro u hu
    have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
    have hw_le : w u ≤ w u₀ := hu₀_max u (Finset.mem_erase.mp hu).2
    have hw_lt : w u < w u₀ := lt_of_le_of_ne hw_le fun heq ↦ hu_ne (hwinj heq)
    exact tendsto_poly_mul_exp_neg_div_pow_atTop (Q.coeff u) (sub_pos.mpr hw_lt) r
  have hsum_lower := tendsto_finsetSum (Q.support.erase u₀) hlower
  rw [Finset.sum_const_zero] at hsum_lower
  have htot := hmain.add hsum_lower
  rw [add_zero] at htot
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (𝓝 (pd.coeff r)) := by
    refine htot.congr fun x ↦ ?_
    have hx_eval := hQ (x : ℂ)
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq] at hx_eval
    simp only [Polynomial.coe_evalRingHom] at hx_eval
    have hsplit : (∑ u ∈ Q.support, (Q.coeff u).eval (x : ℂ) *
        ∏ i ∈ u.support, Complex.exp ((μ i : ℂ) * (x : ℂ)) ^ u i) =
        pd.eval (x : ℂ) * (Real.exp (w u₀ * x) : ℂ) +
          ∑ u ∈ Q.support.erase u₀,
            (Q.coeff u).eval (x : ℂ) * (Real.exp (w u * x) : ℂ) := by
      have hrewrite : ∀ u : ι →₀ ℕ,
          (∏ i ∈ u.support, Complex.exp ((μ i : ℂ) * (x : ℂ)) ^ u i) =
            (Real.exp (w u * x) : ℂ) := fun u ↦ finsupp_prod_exp_ofReal_mul μ u x
      simp_rw [hrewrite]
      exact (Finset.add_sum_erase Q.support
        (fun u ↦ (Q.coeff u).eval (x : ℂ) * (Real.exp (w u * x) : ℂ)) hu₀_mem).symm
    rw [hsplit] at hx_eval
    have hexp_ne : (Real.exp (w u₀ * x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hdiv : (pd.eval (x : ℂ) * (Real.exp (w u₀ * x) : ℂ) +
        ∑ u ∈ Q.support.erase u₀,
          (Q.coeff u).eval (x : ℂ) * (Real.exp (w u * x) : ℂ)) /
        ((x : ℂ) ^ r * (Real.exp (w u₀ * x) : ℂ)) = 0 := by
      dsimp only [pd]
      rw [hx_eval, zero_div]
    rw [← hdiv, add_div, mul_div_mul_right _ _ hexp_ne]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hratio : (Real.exp (w u * x) : ℂ) / (Real.exp (w u₀ * x) : ℂ) =
        (Real.exp (-(w u₀ - w u) * x) : ℂ) := by
      rw [← Complex.ofReal_div, ← Real.exp_sub]
      congr 2
      ring
    simp_rw [← div_eq_mul_inv]
    symm
    calc (Q.coeff u).eval (x : ℂ) * (Real.exp (w u * x) : ℂ) /
          ((x : ℂ) ^ r * (Real.exp (w u₀ * x) : ℂ))
      _ = (Q.coeff u).eval (x : ℂ) *
            ((Real.exp (w u * x) : ℂ) / (Real.exp (w u₀ * x) : ℂ)) / (x : ℂ) ^ r := by ring
      _ = (Q.coeff u).eval (x : ℂ) *
            (Real.exp (-(w u₀ - w u) * x) : ℂ) / (x : ℂ) ^ r := by rw [hratio]
  exact hlead_ne (tendsto_nhds_unique tendsto_const_nhds hzero).symm

/-- The $1$-tuple `![Complex.exp]` is functionally algebraically independent over
$\mathbb{C}(z)$. -/
theorem isAlgIndepOverRatFunc_singleton_exp : IsAlgIndepOverRatFunc ![Complex.exp] := by
  have hlin : LinearIndependent ℤ (![1] : Fin 1 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simpa using hg
  have h := isAlgIndepOverRatFunc_exp_ofReal_mul hlin
  convert h using 1
  ext i z
  fin_cases i
  simp

/-- Functional transcendence of `Complex.exp` in univariate polynomial form: any polynomial
$P \in (\mathbb{C}[z])[Y]$ satisfying $\sum_k p_k(z) \exp(k z) = 0$ for all $z \in \mathbb{C}$ is
identically zero. -/
theorem eval_poly_exp_eq_zero {P : Polynomial (Polynomial ℂ)}
    (hP : ∀ z : ℂ, Polynomial.eval (Complex.exp z) (P.map (Polynomial.evalRingHom z)) = 0) :
    P = 0 := by
  let e : MvPolynomial (Fin 1) (Polynomial ℂ) ≃ₐ[Polynomial ℂ] Polynomial (Polynomial ℂ) :=
    MvPolynomial.uniqueAlgEquiv (Polynomial ℂ) (Fin 1)
  suffices hQ0 : e.symm P = 0 by
    exact e.symm.injective (hQ0.trans (map_zero e.symm).symm)
  refine isAlgIndepOverRatFunc_singleton_exp (e.symm P) fun z ↦ ?_
  have hcomm : ∀ R : Polynomial (Polynomial ℂ),
      MvPolynomial.eval (fun i : Fin 1 ↦ ![Complex.exp] i z)
        (MvPolynomial.map (Polynomial.evalRingHom z) (e.symm R)) =
        Polynomial.eval (Complex.exp z) (R.map (Polynomial.evalRingHom z)) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp₁, hp₂]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [e, MvPolynomial.uniqueAlgEquiv]
  exact (hcomm P).trans (hP z)

/-- The pair $(1, \sqrt{2})$ is $\mathbb{Z}$-linearly independent in $\mathbb{R}$. -/
theorem linearIndependent_one_sqrt_two :
    LinearIndependent ℤ (![1, Real.sqrt 2] : Fin 2 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zsmul_eq_mul,
    mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply irrational_sqrt_two
    refine ⟨-(g 0 : ℚ) / (g 1 : ℚ), ?_⟩
    have hg1_r : (g 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    push_cast
    field_simp [hg1_r]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1] at hg
    simpa using hg
  fin_cases i
  · exact hg0
  · exact hg1

/-- The rank-$2$ pair `![Complex.exp, fun z ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)]` is functionally
algebraically independent over $\mathbb{C}(z)$. -/
theorem isAlgIndepOverRatFunc_exp_pair_sqrt_two :
    IsAlgIndepOverRatFunc ![Complex.exp, fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)] := by
  have h := isAlgIndepOverRatFunc_exp_ofReal_mul linearIndependent_one_sqrt_two
  convert h using 1
  ext i z
  fin_cases i <;> simp

/-- Non-vacuity witness for `SiegelShidlovsky.IsAlgIndepOverRatFunc` on `Fin 2` with distinct
coordinate functions. -/
theorem exists_isAlgIndepOverRatFunc :
    ∃ f : Fin 2 → ℂ → ℂ, IsAlgIndepOverRatFunc f ∧ f 0 ≠ f 1 :=
  ⟨![Complex.exp, fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)],
    isAlgIndepOverRatFunc_exp_pair_sqrt_two, exp_ne_exp_sqrt_two_mul⟩

/-- On any nonempty index type $\iota$, the identically zero family $0 : \iota \to \mathbb{C} \to
\mathbb{C}$ is not algebraically independent over $\mathbb{C}(z)$. -/
theorem not_isAlgIndepOverRatFunc_zero {ι : Type*} [Nonempty ι] :
    ¬ IsAlgIndepOverRatFunc (0 : ι → ℂ → ℂ) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  fun h ↦ h.ne_zero i₀ rfl

/-- Non-tautology witness for `SiegelShidlovsky.IsAlgIndepOverRatFunc` on `Fin 2`. -/
theorem exists_not_isAlgIndepOverRatFunc :
    ∃ f : Fin 2 → ℂ → ℂ, ¬ IsAlgIndepOverRatFunc f :=
  ⟨0, not_isAlgIndepOverRatFunc_zero⟩

/-! ### Nonsingular Nonzero Algebraic Evaluation Points -/

/-- Bundled nonsingular evaluation-point predicate asserting that $\alpha \in \mathbb{C}$ is
algebraic over $\mathbb{Q}$, nonzero ($\alpha \neq 0$), and not a root of the clearing polynomial
$T(z) \in \mathbb{C}[z]$ ($T(\alpha) \neq 0$). -/
def IsNonsingularAlgebraicPoint (T : Polynomial ℂ) (α : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ α ≠ 0 ∧ T.eval α ≠ 0

/-- Definitional unfolding lemma for `SiegelShidlovsky.IsNonsingularAlgebraicPoint`. -/
lemma isNonsingularAlgebraicPoint_def (T : Polynomial ℂ) (α : ℂ) :
    IsNonsingularAlgebraicPoint T α =
      (IsAlgebraic ℚ α ∧ α ≠ 0 ∧ T.eval α ≠ 0) :=
  rfl

/-- Equivalence unfolding `SiegelShidlovsky.IsNonsingularAlgebraicPoint`. -/
@[simp, grind =]
lemma isNonsingularAlgebraicPoint_iff (T : Polynomial ℂ) (α : ℂ) :
    IsNonsingularAlgebraicPoint T α ↔
      IsAlgebraic ℚ α ∧ α ≠ 0 ∧ T.eval α ≠ 0 :=
  Iff.rfl

/-- Every nonsingular algebraic evaluation point is algebraic over $\mathbb{Q}$. -/
theorem IsNonsingularAlgebraicPoint.isAlgebraic {T : Polynomial ℂ} {α : ℂ}
    (h : IsNonsingularAlgebraicPoint T α) : IsAlgebraic ℚ α :=
  h.1

/-- Every nonsingular algebraic evaluation point is nonzero. -/
theorem IsNonsingularAlgebraicPoint.ne_zero {T : Polynomial ℂ} {α : ℂ}
    (h : IsNonsingularAlgebraicPoint T α) : α ≠ 0 :=
  h.2.1

/-- A nonsingular algebraic evaluation point is not a root of the clearing polynomial $T$. -/
theorem IsNonsingularAlgebraicPoint.eval_ne_zero {T : Polynomial ℂ} {α : ℂ}
    (h : IsNonsingularAlgebraicPoint T α) : T.eval α ≠ 0 :=
  h.2.2

/-- Any polynomial $T \in \mathbb{C}[z]$ admitting a nonsingular algebraic point $\alpha$ is
nonzero. -/
theorem IsNonsingularAlgebraicPoint.clearingPoly_ne_zero {T : Polynomial ℂ} {α : ℂ}
    (h : IsNonsingularAlgebraicPoint T α) : T ≠ 0 := by
  rintro rfl
  exact h.eval_ne_zero Polynomial.eval_zero

/-- Every nonzero clearing polynomial $T \in \mathbb{C}[z] \setminus \{0\}$ admits a nonsingular
nonzero algebraic evaluation point $\alpha = (n : \mathbb{C})$ with integer
$1 \le n \le \deg T + 1$. -/
theorem exists_nat_isNonsingularAlgebraicPoint_of_ne_zero {T : Polynomial ℂ} (hT : T ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ T.natDegree + 1 ∧ IsNonsingularAlgebraicPoint T (n : ℂ) := by
  classical
  let S : Finset ℂ := (Finset.Icc 1 (T.natDegree + 1)).image (Nat.cast : ℕ → ℂ)
  have hcardS : S.card = T.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hcardR : T.roots.toFinset.card ≤ T.natDegree :=
    (Multiset.toFinset_card_le T.roots).trans (Polynomial.card_roots' T)
  have hnot_sub : ¬ S ⊆ T.roots.toFinset := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans hcardR
    omega
  obtain ⟨z, hzS, hzR⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨n, hnIcc, rfl⟩ := Finset.mem_image.mp hzS
  obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hnIcc
  refine ⟨n, hn1, hn_le, ?_, Nat.cast_ne_zero.mpr (by omega), ?_⟩
  · simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) n
  · intro heval
    exact hzR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hT).mpr heval))

/-- A clearing polynomial $T \in \mathbb{C}[z]$ admits a nonsingular nonzero algebraic evaluation
point $\alpha \in \overline{\mathbb{Q}}^\times$ if and only if $T \neq 0$. -/
theorem exists_isNonsingularAlgebraicPoint_iff (T : Polynomial ℂ) :
    (∃ α : ℂ, IsNonsingularAlgebraicPoint T α) ↔ T ≠ 0 := by
  refine ⟨fun ⟨_, hα⟩ ↦ hα.clearingPoly_ne_zero, fun hT ↦ ?_⟩
  obtain ⟨n, -, -, hn⟩ := exists_nat_isNonsingularAlgebraicPoint_of_ne_zero hT
  exact ⟨(n : ℂ), hn⟩

/-- For the constant clearing polynomial $T = 1$, $\alpha = 1 \in \mathbb{C}$ satisfies
`SiegelShidlovsky.IsNonsingularAlgebraicPoint`. -/
theorem isNonsingularAlgebraicPoint_one_one : IsNonsingularAlgebraicPoint 1 1 :=
  ⟨isAlgebraic_one, one_ne_zero, by simp⟩

/-- The origin $\alpha = 0$ is never a nonsingular nonzero algebraic point for any clearing
polynomial $T \in \mathbb{C}[z]$. -/
theorem not_isNonsingularAlgebraicPoint_zero (T : Polynomial ℂ) :
    ¬ IsNonsingularAlgebraicPoint T 0 := by
  simp

/-- Non-vacuity witness for `SiegelShidlovsky.IsNonsingularAlgebraicPoint`. -/
theorem exists_isNonsingularAlgebraicPoint :
    ∃ (T : Polynomial ℂ) (α : ℂ), T ≠ 0 ∧ IsNonsingularAlgebraicPoint T α :=
  ⟨1, 1, one_ne_zero, isNonsingularAlgebraicPoint_one_one⟩

/-- Non-tautology witness for `SiegelShidlovsky.IsNonsingularAlgebraicPoint` on a nonzero clearing
polynomial (witnessed at the origin $\alpha = 0$). -/
theorem exists_not_isNonsingularAlgebraicPoint :
    ∃ (T : Polynomial ℂ) (α : ℂ), T ≠ 0 ∧ ¬ IsNonsingularAlgebraicPoint T α :=
  ⟨1, 0, one_ne_zero, by simp⟩

end SiegelShidlovsky
