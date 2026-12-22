/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldComplex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graded `ℂ[X, Y, Z]`-Modules and the Explicit Three-Term Čech Complex on `ℙ²(ℂ)`

Develops an elementary, scheme-free theory of `ℤ`-graded `ℂ[X, Y, Z]`-modules (`GradedP2Module`),
degree-zero localizations (`GradedLoc`), and the explicit three-term Čech complex (`cechComplex`)
on the standard affine open cover `{D_+(X), D_+(Y), D_+(Z)}` of `ℙ²(ℂ)`, including exactness of
`cechComplex` on graded sequences exact in large degrees and Euler-characteristic additivity for
finite direct products.

## Main declarations

* `Projectivization.GradedP2Module`, `Projectivization.GradedP2Hom`,
  `Projectivization.GradedP2Module.actHomog`, `Projectivization.GradedP2Submodule`,
  `Projectivization.gradedQuot`, `Projectivization.gradedPi`, `Projectivization.GradedLoc`,
  `Projectivization.cechComplex`, `Projectivization.cechMap`,
  `Projectivization.cechComplex_isShortExact`, `Projectivization.cechComplex_pi_eulerChar`.
-/

@[expose] public section

namespace Projectivization

/-! ### Part 2: Graded `ℂ[X, Y, Z]`-modules and homogeneous polynomial action -/

/-- A `ℤ`-graded `ℂ[X, Y, Z]`-module represented by degree pieces `piece k` and three commuting
degree-`+1` `ℂ`-linear operators `act 0, act 1, act 2`. -/
structure GradedP2Module where
  /-- Degree-`k` graded piece. -/
  piece : ℤ → Type
  /-- Additive group structure on each graded piece. -/
  [addCommGroup : ∀ k, AddCommGroup (piece k)]
  /-- `ℂ`-vector space structure on each graded piece. -/
  [module : ∀ k, Module ℂ (piece k)]
  /-- Action of the three variables `X₀, X₁, X₂` raising degree by `1`. -/
  act : Fin 3 → ∀ k, piece k →ₗ[ℂ] piece (k + 1)
  /-- Commutativity of the variable actions. -/
  act_comm : ∀ i j k (x : piece k), act i (k + 1) (act j k x) = act j (k + 1) (act i k x)

attribute [instance] GradedP2Module.addCommGroup GradedP2Module.module

namespace GradedP2Module

/-- Degree-cast linear equivalence between equal-degree graded pieces. -/
def castPiece (M : GradedP2Module) {a b : ℤ} (h : a = b) : M.piece a ≃ₗ[ℂ] M.piece b :=
  h ▸ LinearEquiv.refl ℂ (M.piece a)

@[simp] theorem castPiece_refl (M : GradedP2Module) (a : ℤ) (x : M.piece a) :
    M.castPiece rfl x = x := rfl

@[simp] theorem castPiece_trans (M : GradedP2Module) {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : M.piece a) : M.castPiece h2 (M.castPiece h1 x) = M.castPiece (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem castPiece_act (M : GradedP2Module) (i : Fin 3) {a b : ℤ} (h : a = b) (x : M.piece a) :
    M.act i b (M.castPiece h x) = M.castPiece (by omega) (M.act i a x) := by
  subst h; rfl

/-- Iterated action of `X_i^n` raising degree from `k` to `k + n`. -/
def actPow (M : GradedP2Module) (i : Fin 3) : ∀ (n : ℕ) (k : ℤ), M.piece k →ₗ[ℂ] M.piece (k + n)
  | 0, k => (M.castPiece (by omega)).toLinearMap
  | n + 1, k => (M.castPiece (by omega)).toLinearMap.comp ((M.act i (k + n)).comp (M.actPow i n k))

theorem actPow_zero (M : GradedP2Module) (i : Fin 3) (k : ℤ) (x : M.piece k) :
    M.actPow i 0 k x = M.castPiece (by omega) x := rfl

theorem actPow_succ (M : GradedP2Module) (i : Fin 3) (n : ℕ) (k : ℤ) (x : M.piece k) :
    M.actPow i (n + 1) k x = M.castPiece (by omega) (M.act i (k + n) (M.actPow i n k x)) := rfl

@[simp] theorem castPiece_actPow (M : GradedP2Module) (i : Fin 3) (n : ℕ) {a b : ℤ} (h : a = b)
    (x : M.piece a) :
    M.actPow i n b (M.castPiece h x) = M.castPiece (by omega) (M.actPow i n a x) := by
  subst h; rfl

theorem actPow_add (M : GradedP2Module) (i : Fin 3) (m n : ℕ) (k : ℤ) (x : M.piece k) :
    M.actPow i (m + n) k x =
      M.castPiece (by omega) (M.actPow i n (k + m) (M.actPow i m k x)) := by
  induction n with
  | zero => rw [actPow_zero, castPiece_trans]; rfl
  | succ n ih =>
    change M.actPow i ((m + n) + 1) k x = _
    rw [actPow_succ, actPow_succ, ih, castPiece_act, castPiece_trans, castPiece_trans]

theorem act_actPow_comm (M : GradedP2Module) (i j : Fin 3) (n : ℕ) (k : ℤ) (x : M.piece k) :
    M.act i (k + n) (M.actPow j n k x) =
      M.castPiece (by omega) (M.actPow j n (k + 1) (M.act i k x)) := by
  induction n with
  | zero => rw [actPow_zero, actPow_zero, castPiece_act, castPiece_trans]
  | succ n ih =>
    rw [actPow_succ, actPow_succ, castPiece_act, M.act_comm, ih, castPiece_act, castPiece_trans,
      castPiece_trans]

theorem actPow_congr (M : GradedP2Module) (i : Fin 3) {m n : ℕ} (h : m = n) (k : ℤ)
    (x : M.piece k) : M.actPow i m k x = M.castPiece (by subst h; rfl) (M.actPow i n k x) := by
  subst h; rfl

theorem actPow_comm (M : GradedP2Module) (i j : Fin 3) (m n : ℕ) (k : ℤ) (x : M.piece k) :
    M.actPow i m (k + n) (M.actPow j n k x) =
      M.castPiece (by omega) (M.actPow j n (k + m) (M.actPow i m k x)) := by
  induction m with
  | zero => rw [actPow_zero, actPow_zero, castPiece_actPow, castPiece_trans]
  | succ m ih =>
    rw [actPow_succ, actPow_succ, ih, castPiece_act, M.act_actPow_comm, castPiece_actPow,
      castPiece_trans, castPiece_trans, castPiece_trans]

/-- Action of a monomial `X₀^{a} X₁^{b} X₂^{c}` raising degree from `k` to `k + (a + b + c)`. -/
def actMonom (M : GradedP2Module) (a b c : ℕ) (k : ℤ) :
    M.piece k →ₗ[ℂ] M.piece (k + (a + b + c : ℕ)) :=
  (M.castPiece (by omega)).toLinearMap.comp
    ((M.actPow 2 c ((k + a) + b)).comp
      ((M.actPow 1 b (k + a)).comp (M.actPow 0 a k)))

theorem actMonom_apply (M : GradedP2Module) (a b c : ℕ) (k : ℤ) (x : M.piece k) :
    M.actMonom a b c k x =
      M.castPiece (by omega)
        (M.actPow 2 c ((k + a) + b) (M.actPow 1 b (k + a) (M.actPow 0 a k x))) := rfl

theorem castPiece_actMonom (M : GradedP2Module) (a b c : ℕ) {u v : ℤ} (h : u = v)
    (x : M.piece u) :
    M.actMonom a b c v (M.castPiece h x) = M.castPiece (by omega) (M.actMonom a b c u x) := by
  subst h; rfl

theorem actMonom_add (M : GradedP2Module) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (k : ℤ) (x : M.piece k) :
    M.actMonom (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) k x =
      M.castPiece (by omega)
        (M.actMonom a₂ b₂ c₂ (k + (a₁ + b₁ + c₁ : ℕ)) (M.actMonom a₁ b₁ c₁ k x)) := by
  dsimp only [actMonom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [M.actPow_add 0 a₁ a₂ k x, M.actPow_add 1 b₁ b₂, M.actPow_add 2 c₁ c₂]
  simp only [castPiece_actPow, castPiece_trans]
  rw [M.actPow_comm 0 2 a₂ c₁]
  simp only [castPiece_actPow, castPiece_trans]
  rw [M.actPow_comm 0 1 a₂ b₁]
  simp only [castPiece_actPow, castPiece_trans]
  rw [M.actPow_comm 1 2 b₂ c₁]
  simp only [castPiece_actPow, castPiece_trans]

/-- Action of a homogeneous polynomial `P ∈ ℂ[X, Y, Z]` of degree `d` on `M`. -/
noncomputable def actHomog (M : GradedP2Module) (d : ℕ) (P : MvPolynomial (Fin 3) ℂ) (k : ℤ) :
    M.piece k →ₗ[ℂ] M.piece (k + d) :=
  ∑ e ∈ P.support,
    if h : e 0 + e 1 + e 2 = d then
      P.coeff e •
        ((M.castPiece (by omega)).toLinearMap.comp (M.actMonom (e 0) (e 1) (e 2) k))
    else 0

theorem actHomog_add (M : GradedP2Module) (d : ℕ) (P Q : MvPolynomial (Fin 3) ℂ) (k : ℤ)
    (x : M.piece k) :
    M.actHomog d (P + Q) k x = M.actHomog d P k x + M.actHomog d Q k x := by
  classical
  have hsum : ∀ (R : MvPolynomial (Fin 3) ℂ) (S : Finset (Fin 3 →₀ ℕ)),
      R.support ⊆ S →
      M.actHomog d R k x =
        ∑ e ∈ S, if h : e 0 + e 1 + e 2 = d then
          R.coeff e • M.castPiece (by omega) (M.actMonom (e 0) (e 1) (e 2) k x)
        else 0 := by
    intro R S hS
    simp only [actHomog, LinearMap.sum_apply,
      apply_dite (fun L : M.piece k →ₗ[ℂ] M.piece (k + d) ↦ L x),
      LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.zero_apply]
    refine Finset.sum_subset hS fun e _ he ↦ ?_
    have hc : R.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    split_ifs <;> simp [hc]
  let S := P.support ∪ Q.support
  rw [hsum (P + Q) S MvPolynomial.support_add, hsum P S Finset.subset_union_left,
    hsum Q S Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · simp [add_smul]
  · simp

theorem actHomog_smul (M : GradedP2Module) (d : ℕ) (c : ℂ) (P : MvPolynomial (Fin 3) ℂ) (k : ℤ)
    (x : M.piece k) :
    M.actHomog d (c • P) k x = c • M.actHomog d P k x := by
  classical
  simp only [actHomog, LinearMap.sum_apply, Finset.smul_sum,
    apply_dite (fun L : M.piece k →ₗ[ℂ] M.piece (k + d) ↦ L x),
    LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.zero_apply]
  have hsub : (c • P).support ⊆ P.support := MvPolynomial.support_smul
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [mul_smul]
  · intro e _ he
    have hc : (c • P).coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    split_ifs
    · simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_eq_zero] at hc
      rcases hc with rfl | h0
      · simp
      · simp [h0]
    · rfl

theorem actHomog_monomial (M : GradedP2Module) (d : ℕ) (e : Fin 3 →₀ ℕ) (c : ℂ)
    (he : e 0 + e 1 + e 2 = d) (k : ℤ) (x : M.piece k) :
    M.actHomog d (MvPolynomial.monomial e c) k x =
      c • M.castPiece (by omega) (M.actMonom (e 0) (e 1) (e 2) k x) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [actHomog]
  · simp [actHomog, MvPolynomial.support_monomial, hc, he]

theorem actHomog_X (M : GradedP2Module) (i : Fin 3) (k : ℤ) (x : M.piece k) :
    M.actHomog 1 (MvPolynomial.X i) k x = M.act i k x := by
  have hm : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
      (h1 : k + (a₁ + b₁ + c₁ : ℕ) = k + 1) (h2 : k + (a₂ + b₂ + c₂ : ℕ) = k + 1),
      M.castPiece h1 (M.actMonom a₁ b₁ c₁ k x) = M.castPiece h2 (M.actMonom a₂ b₂ c₂ k x) := by
    intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
  fin_cases i
  · change M.actHomog 1 (MvPolynomial.X 0) k x = M.act 0 k x
    rw [MvPolynomial.X, M.actHomog_monomial 1 (Finsupp.single (0 : Fin 3) 1) 1 (by simp), one_smul]
    rw [hm (show (Finsupp.single (0 : Fin 3) 1) 0 = 1 by simp)
      (show (Finsupp.single (0 : Fin 3) 1) 1 = 0 by simp)
      (show (Finsupp.single (0 : Fin 3) 1) 2 = 0 by simp) _ (by push_cast; omega)]
    rw [actMonom_apply, M.actPow_succ 0 0]
    simp only [actPow_zero, castPiece_act, castPiece_trans, castPiece_refl]
  · change M.actHomog 1 (MvPolynomial.X 1) k x = M.act 1 k x
    rw [MvPolynomial.X, M.actHomog_monomial 1 (Finsupp.single (1 : Fin 3) 1) 1 (by simp), one_smul]
    rw [hm (show (Finsupp.single (1 : Fin 3) 1) 0 = 0 by simp)
      (show (Finsupp.single (1 : Fin 3) 1) 1 = 1 by simp)
      (show (Finsupp.single (1 : Fin 3) 1) 2 = 0 by simp) _ (by push_cast; omega)]
    rw [actMonom_apply, M.actPow_succ 1 0]
    simp only [actPow_zero, castPiece_act, castPiece_trans, castPiece_refl]
  · change M.actHomog 1 (MvPolynomial.X 2) k x = M.act 2 k x
    rw [MvPolynomial.X, M.actHomog_monomial 1 (Finsupp.single (2 : Fin 3) 1) 1 (by simp), one_smul]
    rw [hm (show (Finsupp.single (2 : Fin 3) 1) 0 = 0 by simp)
      (show (Finsupp.single (2 : Fin 3) 1) 1 = 0 by simp)
      (show (Finsupp.single (2 : Fin 3) 1) 2 = 1 by simp) _ (by push_cast; omega)]
    rw [actMonom_apply, M.actPow_succ 2 0]
    simp only [actPow_zero, castPiece_act, castPiece_trans, castPiece_refl]

theorem actHomog_mul (M : GradedP2Module) {d₁ d₂ : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d₁) (hQ : Q.IsHomogeneous d₂) (k : ℤ) (x : M.piece k) :
    M.actHomog (d₁ + d₂) (P * Q) k x =
      M.castPiece (by omega) (M.actHomog d₁ P (k + d₂) (M.actHomog d₂ Q k x)) := by
  classical
  have hP_eq : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) := P.as_sum
  have hQ_eq : Q = ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e) := Q.as_sum
  have hdegP : ∀ e ∈ P.support, e 0 + e 1 + e 2 = d₁ := fun e he ↦ by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hdegQ : ∀ e ∈ Q.support, e 0 + e 1 + e 2 = d₂ := fun e he ↦ by
    have := hQ (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hsum_act : ∀ (d : ℕ) (s : Finset (Fin 3 →₀ ℕ))
      (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) ℂ) (k' : ℤ) (y : M.piece k'),
      M.actHomog d (∑ i ∈ s, f i) k' y = ∑ i ∈ s, M.actHomog d (f i) k' y := by
    intro d s f k' y
    induction s using Finset.cons_induction with
    | empty => simp [actHomog]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, M.actHomog_add, ih]
  conv_lhs => rw [hP_eq, hQ_eq, Finset.sum_mul]
  rw [hsum_act]
  conv_rhs => rw [hP_eq, hQ_eq]
  rw [hsum_act, map_sum]
  refine Finset.sum_congr rfl fun e1 he1 ↦ ?_
  rw [Finset.mul_sum, hsum_act, hsum_act, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e2 he2 ↦ ?_
  have hd1 := hdegP e1 he1
  have hd2 := hdegQ e2 he2
  rw [MvPolynomial.monomial_mul_monomial, M.actHomog_monomial (d₁ + d₂) (e1 + e2) _
      (by simp only [FunLike.coe_add, Pi.add_apply]; omega),
    M.actHomog_monomial d₂ e2 _ hd2, map_smul, M.actHomog_monomial d₁ e1 _ hd1, map_smul, map_smul]
  rw [smul_smul, mul_comm (Q.coeff e2)]
  congr 1
  have hm : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
      (h1 : k + (a₁ + b₁ + c₁ : ℕ) = k + (d₁ + d₂ : ℕ))
      (h2 : k + (a₂ + b₂ + c₂ : ℕ) = k + (d₁ + d₂ : ℕ)),
      M.castPiece h1 (M.actMonom a₁ b₁ c₁ k x) = M.castPiece h2 (M.actMonom a₂ b₂ c₂ k x) := by
    intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
  rw [castPiece_actMonom, castPiece_trans, castPiece_trans,
    hm (show (e1 + e2) 0 = e2 0 + e1 0 by simp [add_comm])
      (show (e1 + e2) 1 = e2 1 + e1 1 by simp [add_comm])
      (show (e1 + e2) 2 = e2 2 + e1 2 by simp [add_comm]) _ (by push_cast; omega),
    M.actMonom_add, castPiece_trans]

theorem actHomog_act_comm (M : GradedP2Module) {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (i : Fin 3) (k : ℤ) (x : M.piece k) :
    M.act i (k + d) (M.actHomog d P k x) =
      M.castPiece (by omega) (M.actHomog d P (k + 1) (M.act i k x)) := by
  have h1 := M.actHomog_mul (MvPolynomial.isHomogeneous_X ℂ i) hP k x
  have h2 := M.actHomog_mul hP (MvPolynomial.isHomogeneous_X ℂ i) k x
  rw [mul_comm] at h1
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : MvPolynomial (Fin 3) ℂ),
      M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
    intro a b hab; subst hab; intro _; rfl
  have hcast : ∀ {a b : ℤ} (hab : a = b) (y : M.piece a)
      (h₁ : a + d = k + (d + 1 : ℕ)) (h₂ : b + d = k + (d + 1 : ℕ)),
      M.castPiece h₁ (M.actHomog d P a y) =
        M.castPiece h₂ (M.actHomog d P b (M.castPiece hab y)) := by
    intro a b hab; subst hab; intro _ _ _; rfl
  have h2' : M.actHomog (d + 1) (P * MvPolynomial.X i) k x =
      M.castPiece (show (k + 1) + d = k + (d + 1 : ℕ) by push_cast; omega)
        (M.actHomog d P (k + 1)
          (M.castPiece (by norm_num) (M.actHomog 1 (MvPolynomial.X i) k x))) :=
    h2.trans (hcast (by norm_num) _ _ _)
  have heq : M.castPiece (show (k + d) + (1 : ℕ) = k + (1 + d : ℕ) by push_cast; omega)
      (M.actHomog 1 (MvPolynomial.X i) (k + d) (M.actHomog d P k x)) =
      M.castPiece (show (k + 1) + d = k + (1 + d : ℕ) by push_cast; omega)
        (M.actHomog d P (k + 1)
          (M.castPiece (by norm_num) (M.actHomog 1 (MvPolynomial.X i) k x))) := by
    rw [← h1, hcongr (Nat.add_comm 1 d) (P * MvPolynomial.X i), h2', castPiece_trans]
  have hX1 : M.castPiece (by norm_num) (M.actHomog 1 (MvPolynomial.X i) k x) = M.act i k x := by
    rw [M.actHomog_X]; rfl
  rw [M.actHomog_X, hX1] at heq
  have hfin := congrArg (M.castPiece (show k + (1 + d : ℕ) = (k + d) + 1 by push_cast; omega)) heq
  simpa only [castPiece_trans, castPiece_refl] using hfin

end GradedP2Module

/-- Degree-preserving morphism of `GradedP2Module`s. -/
structure GradedP2Hom (M N : GradedP2Module) where
  /-- Component linear map in degree `k`. -/
  map : ∀ k : ℤ, M.piece k →ₗ[ℂ] N.piece k
  /-- Compatibility with `X₀, X₁, X₂`. -/
  map_act : ∀ (i : Fin 3) (k : ℤ) (x : M.piece k), map (k + 1) (M.act i k x) = N.act i k (map k x)

namespace GradedP2Hom

@[ext] theorem ext {M N : GradedP2Module} {f g : GradedP2Hom M N}
    (h : ∀ k x, f.map k x = g.map k x) : f = g := by
  cases f; cases g; congr; funext k; exact LinearMap.ext (h k)

instance (M N : GradedP2Module) : AddCommGroup (GradedP2Hom M N) where
  add f g := ⟨fun k ↦ f.map k + g.map k, fun i k x ↦ by simp [f.map_act, g.map_act]⟩
  zero := ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩
  neg f := ⟨fun k ↦ -f.map k, fun i k x ↦ by simp [f.map_act]⟩
  nsmul n f := ⟨fun k ↦ n • f.map k, fun i k x ↦ by simp [f.map_act]⟩
  zsmul n f := ⟨fun k ↦ n • f.map k, fun i k x ↦ by simp [f.map_act]⟩
  add_assoc f g h := ext fun k x ↦ add_assoc (f.map k x) (g.map k x) (h.map k x)
  zero_add f := ext fun k x ↦ zero_add (f.map k x)
  add_zero f := ext fun k x ↦ add_zero (f.map k x)
  neg_add_cancel f := ext fun k x ↦ neg_add_cancel (f.map k x)
  add_comm f g := ext fun k x ↦ add_comm (f.map k x) (g.map k x)
  nsmul_zero f := ext fun k x ↦ zero_nsmul (f.map k x)
  nsmul_succ n f := ext fun k x ↦ succ_nsmul (f.map k x) n
  zsmul_zero' f := ext fun k x ↦ zero_zsmul (f.map k x)
  zsmul_succ' n f := ext fun k x ↦ by
    change ((n.succ : ℕ) : ℤ) • f.map k x = (n : ℤ) • f.map k x + f.map k x
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun k x ↦ by
    change Int.negSucc n • f.map k x = -(((n.succ : ℕ) : ℤ) • f.map k x)
    rw [negSucc_zsmul, natCast_zsmul]

instance (M N : GradedP2Module) : Module ℂ (GradedP2Hom M N) where
  smul c f := ⟨fun k ↦ c • f.map k, fun i k x ↦ by simp [f.map_act]⟩
  one_smul f := ext fun k x ↦ one_smul ℂ (f.map k x)
  mul_smul a b f := ext fun k x ↦ mul_smul a b (f.map k x)
  smul_zero c := ext fun _ _ ↦ smul_zero c
  smul_add c f g := ext fun k x ↦ smul_add c (f.map k x) (g.map k x)
  add_smul a b f := ext fun k x ↦ add_smul a b (f.map k x)
  zero_smul f := ext fun k x ↦ zero_smul ℂ (f.map k x)

theorem map_castPiece {M N : GradedP2Module} (f : GradedP2Hom M N) {a b : ℤ} (h : a = b)
    (x : M.piece a) : f.map b (M.castPiece h x) = N.castPiece h (f.map a x) := by
  subst h; rfl

theorem map_actPow {M N : GradedP2Module} (f : GradedP2Hom M N) (i : Fin 3) (n : ℕ) (k : ℤ)
    (x : M.piece k) : f.map (k + n) (M.actPow i n k x) = N.actPow i n k (f.map k x) := by
  induction n with
  | zero => rw [GradedP2Module.actPow_zero, GradedP2Module.actPow_zero, f.map_castPiece]
  | succ n ih =>
    rw [GradedP2Module.actPow_succ, GradedP2Module.actPow_succ, f.map_castPiece, f.map_act, ih]

end GradedP2Hom

/-- Finite direct product of `GradedP2Module`s. -/
def gradedPi {ι : Type} (M : ι → GradedP2Module) : GradedP2Module where
  piece k := ∀ i, (M i).piece k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  act j k := LinearMap.pi fun i ↦ ((M i).act j k).comp (LinearMap.proj i)
  act_comm j₁ j₂ k x := funext fun i ↦ (M i).act_comm j₁ j₂ k (x i)

/-- Graded submodule of a `GradedP2Module` closed under `X₀, X₁, X₂`. -/
structure GradedP2Submodule (M : GradedP2Module) where
  /-- Degree-`k` submodule. -/
  sub : ∀ k : ℤ, Submodule ℂ (M.piece k)
  /-- Closure under `X₀, X₁, X₂`. -/
  act_mem : ∀ (i : Fin 3) (k : ℤ) {x : M.piece k}, x ∈ sub k → M.act i k x ∈ sub (k + 1)

/-- Convert a `GradedP2Submodule` into a `GradedP2Module`. -/
def GradedP2Submodule.toModule {M : GradedP2Module} (N : GradedP2Submodule M) : GradedP2Module where
  piece k := N.sub k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  act i k := LinearMap.codRestrict (N.sub (k + 1)) ((M.act i k).comp (N.sub k).subtype)
    fun x ↦ N.act_mem i k x.property
  act_comm i j k x := Subtype.ext (M.act_comm i j k x.val)

/-- Inclusion morphism `N → M` of a graded submodule. -/
def GradedP2Submodule.inclusion {M : GradedP2Module} (N : GradedP2Submodule M) :
    GradedP2Hom N.toModule M where
  map k := (N.sub k).subtype
  map_act _ _ _ := rfl

/-- Quotient `M / N` by a graded submodule. -/
def gradedQuot {M : GradedP2Module} (N : GradedP2Submodule M) : GradedP2Module where
  piece k := M.piece k ⧸ N.sub k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  act i k := Submodule.mapQ (N.sub k) (N.sub (k + 1)) (M.act i k) fun _ hx ↦ N.act_mem i k hx
  act_comm i j k x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (M.act_comm i j k y)

/-- Quotient projection `M → M / N`. -/
def gradedQuotMk {M : GradedP2Module} (N : GradedP2Submodule M) :
    GradedP2Hom M (gradedQuot N) where
  map k := Submodule.mkQ (N.sub k)
  map_act _ _ _ := rfl

/-! ### Part 3: Degree-zero localization `GradedLoc` and the explicit Čech complex -/

/-- Iterate a step-`s` graded operator `T` `n` times. -/
def iterStep (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    ∀ (n : ℕ) (k : ℤ), M.piece k →ₗ[ℂ] M.piece (k + (n * s : ℕ))
  | 0, k => (M.castPiece (by omega)).toLinearMap
  | n + 1, k =>
      (M.castPiece (by push_cast; ring)).toLinearMap.comp
        ((T (k + (n * s : ℕ))).comp (iterStep M s T n k))

theorem iterStep_succ (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) (n : ℕ) (k : ℤ) (x : M.piece k) :
    iterStep M s T (n + 1) k x =
      M.castPiece (by push_cast; ring) (T (k + (n * s : ℕ)) (iterStep M s T n k x)) := rfl

theorem iterStep_add (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) (m n : ℕ) (k : ℤ) (x : M.piece k) :
    iterStep M s T (m + n) k x =
      M.castPiece (by push_cast; ring)
        (iterStep M s T n (k + (m * s : ℕ)) (iterStep M s T m k x)) := by
  induction n with
  | zero =>
    dsimp only [iterStep, LinearEquiv.coe_toLinearMap]
    rw [GradedP2Module.castPiece_trans]; rfl
  | succ n ih =>
    have hT : ∀ {u v : ℤ} (h : u = v) (y : M.piece u),
        T v (M.castPiece h y) = M.castPiece (by omega) (T u y) := by
      intro u v h; subst h; intro y; rfl
    change iterStep M s T ((m + n) + 1) k x = _
    dsimp only [iterStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, hT, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]

/-- Transition map `M_{r·s} → M_{N·s}` for `r ≤ N`. -/
def shiftTo (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s))
    {r N : ℕ} (h : r ≤ N) : M.piece (r * s : ℕ) →ₗ[ℂ] M.piece (N * s : ℕ) :=
  (M.castPiece (by
    have : r + (N - r) = N := Nat.add_sub_of_le h
    push_cast; nlinarith)).toLinearMap.comp
    (iterStep M s T (N - r) (r * s : ℕ))

theorem iterStep_congr (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) {a b : ℕ} (hab : a = b) (k : ℤ)
    (x : M.piece k) :
    iterStep M s T a k x = M.castPiece (by subst hab; rfl) (iterStep M s T b k x) := by
  subst hab; rfl

theorem shiftTo_refl (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) {r : ℕ} (h : r ≤ r)
    (x : M.piece (r * s : ℕ)) :
    shiftTo M s T h x = x := by
  dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [iterStep_congr M s T (Nat.sub_self r)]
  dsimp only [iterStep, LinearEquiv.coe_toLinearMap]
  rw [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]; rfl

theorem shiftTo_apply (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) {r N : ℕ} (h : r ≤ N)
    (x : M.piece (r * s : ℕ)) :
    shiftTo M s T h x =
      M.castPiece (by
        have : r + (N - r) = N := Nat.add_sub_of_le h
        push_cast; nlinarith) (iterStep M s T (N - r) (r * s : ℕ) x) := rfl

theorem shiftTo_trans (M : GradedP2Module) (s : ℕ)
    (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) {r N₁ N₂ : ℕ}
    (h1 : r ≤ N₁) (h2 : N₁ ≤ N₂) (x : M.piece (r * s : ℕ)) :
    shiftTo M s T h2 (shiftTo M s T h1 x) = shiftTo M s T (h1.trans h2) x := by
  dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hcast : ∀ {u v : ℤ} (h : u = v) (m : ℕ) (y : M.piece u),
      iterStep M s T m v (M.castPiece h y) = M.castPiece (by omega) (iterStep M s T m u y) := by
    intro u v h; subst h; intros; rfl
  rw [hcast, GradedP2Module.castPiece_trans]
  have hsub : (N₁ - r) + (N₂ - N₁) = N₂ - r := by omega
  rw [iterStep_congr M s T hsub.symm (r * s : ℕ) x, iterStep_add, GradedP2Module.castPiece_trans,
    GradedP2Module.castPiece_trans]

/-- Equivalence relation defining the degree-zero localization colimit. -/
def locSetoid (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Setoid (Σ r : ℕ, M.piece (r * s : ℕ)) where
  r p q := ∃ N, ∃ h1 : p.1 ≤ N, ∃ h2 : q.1 ≤ N,
    shiftTo M s T h1 p.2 = shiftTo M s T h2 q.2
  iseqv :=
    ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩,
     fun ⟨N, h1, h2, h⟩ ↦ ⟨N, h2, h1, h.symm⟩,
     fun {p q r} ⟨N1, hp1, hq1, h1⟩ ⟨N2, hq2, hr2, h2⟩ ↦ by
       refine ⟨max N1 N2, hp1.trans (le_max_left _ _), hr2.trans (le_max_right _ _), ?_⟩
       rw [← shiftTo_trans M s T hp1 (le_max_left _ _), h1,
         shiftTo_trans M s T hq1 (le_max_left _ _),
         ← shiftTo_trans M s T hq2 (le_max_right _ _), h2,
         shiftTo_trans M s T hr2 (le_max_right _ _)]⟩

/-- Degree-zero localization `(M_T)_0` as a `ℂ`-vector space. -/
abbrev GradedLoc (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Type :=
  Quotient (locSetoid M s T)

namespace GradedLoc

/-- Canonical constructor `x / T^r` in `GradedLoc M s T`. -/
def mk {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    (r : ℕ) (x : M.piece (r * s : ℕ)) : GradedLoc M s T :=
  Quotient.mk (locSetoid M s T) ⟨r, x⟩

theorem mk_eq_iff {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    {r₁ r₂ : ℕ} {x₁ : M.piece (r₁ * s : ℕ)} {x₂ : M.piece (r₂ * s : ℕ)} :
    mk (T := T) r₁ x₁ = mk (T := T) r₂ x₂ ↔
      ∃ N, ∃ h1 : r₁ ≤ N, ∃ h2 : r₂ ≤ N, shiftTo M s T h1 x₁ = shiftTo M s T h2 x₂ :=
  Quotient.eq (r := locSetoid M s T)

theorem mk_shiftTo {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    {r N : ℕ} (h : r ≤ N) (x : M.piece (r * s : ℕ)) :
    mk (T := T) N (shiftTo M s T h x) = mk (T := T) r x :=
  mk_eq_iff.mpr ⟨N, le_rfl, h, shiftTo_refl M s T le_rfl _⟩

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Zero (GradedLoc M s T) := ⟨mk (T := T) 0 0⟩

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Add (GradedLoc M s T) where
  add := Quotient.lift₂
    (fun p q ↦ mk (T := T) (max p.1 q.1)
      (shiftTo M s T (le_max_left p.1 q.1) p.2 + shiftTo M s T (le_max_right p.1 q.1) q.2))
    (fun p1 q1 p2 q2 ⟨Np, hp1, hp2, hp⟩ ⟨Nq, hq1, hq2, hq⟩ ↦ by
      rw [mk_eq_iff]
      let N := max (max Np Nq) (max (max p1.1 q1.1) (max p2.1 q2.1))
      have h1 : max p1.1 q1.1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : max p2.1 q2.1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨N, h1, h2, ?_⟩
      simp only [map_add, shiftTo_trans]
      have hNp : Np ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      have hNq : Nq ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      rw [← shiftTo_trans M s T hp1 hNp, hp, shiftTo_trans M s T hp2 hNp,
        ← shiftTo_trans M s T hq1 hNq, hq, shiftTo_trans M s T hq2 hNq])

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Neg (GradedLoc M s T) where
  neg := Quotient.lift (fun p ↦ mk (T := T) p.1 (-p.2)) fun p1 p2 ⟨N, h1, h2, h⟩ ↦
    mk_eq_iff.mpr ⟨N, h1, h2, by rw [map_neg, map_neg, h]⟩

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    SMul ℂ (GradedLoc M s T) where
  smul c := Quotient.lift (fun p ↦ mk (T := T) p.1 (c • p.2)) fun p1 p2 ⟨N, h1, h2, h⟩ ↦
    mk_eq_iff.mpr ⟨N, h1, h2, by rw [map_smul, map_smul, h]⟩

theorem add_mk {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    (r₁ r₂ : ℕ) (x₁ : M.piece (r₁ * s : ℕ)) (x₂ : M.piece (r₂ * s : ℕ)) :
    mk (T := T) r₁ x₁ + mk (T := T) r₂ x₂ =
      mk (T := T) (max r₁ r₂)
        (shiftTo M s T (le_max_left r₁ r₂) x₁ + shiftTo M s T (le_max_right r₁ r₂) x₂) := rfl

theorem mk_add_mk_same {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    (r : ℕ) (x₁ x₂ : M.piece (r * s : ℕ)) :
    mk (T := T) r x₁ + mk (T := T) r x₂ = mk (T := T) r (x₁ + x₂) := by
  rw [add_mk, mk_eq_iff]
  exact ⟨r, by omega, le_rfl, by simp only [map_add, shiftTo_trans, shiftTo_refl]⟩

theorem smul_mk {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    (c : ℂ) (r : ℕ) (x : M.piece (r * s : ℕ)) :
    c • mk (T := T) r x = mk (T := T) r (c • x) := rfl

theorem neg_mk {M : GradedP2Module} {s : ℕ} {T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    (r : ℕ) (x : M.piece (r * s : ℕ)) :
    -mk (T := T) r x = mk (T := T) r (-x) := rfl

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    AddCommGroup (GradedLoc M s T) where
  add_assoc a b c := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    change mk (T := T) _ _ + mk (T := T) _ _ = mk (T := T) _ _ + mk (T := T) _ _
    simp only [add_mk, mk_eq_iff]
    refine ⟨max (max a.1 b.1) c.1, le_rfl, by omega, ?_⟩
    simp only [map_add, shiftTo_trans, add_assoc]
  zero_add a := by
    induction a using Quotient.ind with | _ a =>
    change mk (T := T) 0 0 + mk (T := T) a.1 a.2 = mk (T := T) a.1 a.2
    rw [add_mk, mk_eq_iff]
    exact ⟨a.1, by omega, le_rfl, by simp only [map_zero, zero_add, shiftTo_trans, shiftTo_refl]⟩
  add_zero a := by
    induction a using Quotient.ind with | _ a =>
    change mk (T := T) a.1 a.2 + mk (T := T) 0 0 = mk (T := T) a.1 a.2
    rw [add_mk, mk_eq_iff]
    exact ⟨a.1, by omega, le_rfl, by simp only [map_zero, add_zero, shiftTo_trans, shiftTo_refl]⟩
  neg_add_cancel a := by
    induction a using Quotient.ind with | _ a =>
    change -mk (T := T) a.1 a.2 + mk (T := T) a.1 a.2 = mk (T := T) 0 0
    rw [neg_mk, mk_add_mk_same, neg_add_cancel, mk_eq_iff]
    exact ⟨a.1, le_rfl, Nat.zero_le _, by simp⟩
  add_comm a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    change mk (T := T) a.1 a.2 + mk (T := T) b.1 b.2 = mk (T := T) b.1 b.2 + mk (T := T) a.1 a.2
    rw [add_mk, add_mk, mk_eq_iff]
    exact ⟨max a.1 b.1, le_rfl, by omega, by simp only [map_add, shiftTo_trans, add_comm]⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (M : GradedP2Module) (s : ℕ) (T : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)) :
    Module ℂ (GradedLoc M s T) where
  one_smul a := by
    induction a using Quotient.ind with | _ a =>
    change (1 : ℂ) • mk (T := T) a.1 a.2 = mk (T := T) a.1 a.2
    rw [smul_mk, one_smul]
  mul_smul c d a := by
    induction a using Quotient.ind with | _ a =>
    change (c * d) • mk (T := T) a.1 a.2 = c • (d • mk (T := T) a.1 a.2)
    simp only [smul_mk, mul_smul]
  smul_zero c := by
    change c • mk (T := T) 0 0 = mk (T := T) 0 0
    rw [smul_mk, smul_zero]
  smul_add c a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    change c • (mk (T := T) a.1 a.2 + mk (T := T) b.1 b.2) =
      c • mk (T := T) a.1 a.2 + c • mk (T := T) b.1 b.2
    simp only [add_mk, smul_mk, smul_add, map_smul]
  add_smul c d a := by
    induction a using Quotient.ind with | _ a =>
    change (c + d) • mk (T := T) a.1 a.2 = c • mk (T := T) a.1 a.2 + d • mk (T := T) a.1 a.2
    rw [smul_mk, smul_mk, smul_mk, mk_add_mk_same, add_smul]
  zero_smul a := by
    induction a using Quotient.ind with | _ a =>
    change (0 : ℂ) • mk (T := T) a.1 a.2 = mk (T := T) 0 0
    rw [smul_mk, zero_smul, mk_eq_iff]
    exact ⟨a.1, le_rfl, Nat.zero_le _, by simp⟩

/-- Functorial map on degree-zero localizations induced by a graded map commuting with `T`. -/
def map {M N : GradedP2Module} {s : ℕ}
    {TM : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    {TN : ∀ k : ℤ, N.piece k →ₗ[ℂ] N.piece (k + s)}
    (f : GradedP2Hom M N)
    (hfT : ∀ k x, f.map (k + s) (TM k x) = TN k (f.map k x)) :
    GradedLoc M s TM →ₗ[ℂ] GradedLoc N s TN := by
  have hiter : ∀ (n : ℕ) (k : ℤ) (x : M.piece k),
      f.map (k + (n * s : ℕ)) (iterStep M s TM n k x) =
        iterStep N s TN n k (f.map k x) := by
    intro n; induction n with
    | zero => intro k x; simp [iterStep, f.map_castPiece]
    | succ n ih =>
      intro k x
      dsimp only [iterStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [f.map_castPiece, hfT, ih]
  have hshift : ∀ {r K : ℕ} (h : r ≤ K) (x : M.piece (r * s : ℕ)),
      f.map (K * s : ℕ) (shiftTo M s TM h x) = shiftTo N s TN h (f.map (r * s : ℕ) x) := by
    intro r K h x
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [f.map_castPiece, hiter]
  refine
    { toFun := Quotient.lift (fun p ↦ mk (T := TN) p.1 (f.map (p.1 * s : ℕ) p.2))
        fun p q ⟨K, h1, h2, h⟩ ↦ mk_eq_iff.mpr ⟨K, h1, h2, by rw [← hshift, ← hshift, h]⟩,
      map_add' := fun a b ↦ by
        induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b =>
        change mk (T := TN) (max a.1 b.1) _ = mk (T := TN) a.1 _ + mk (T := TN) b.1 _
        rw [add_mk, map_add, hshift, hshift],
      map_smul' := fun c a ↦ by
        induction a using Quotient.ind with | _ a =>
        change mk (T := TN) a.1 (f.map _ (c • a.2)) = c • mk (T := TN) a.1 _
        rw [map_smul, smul_mk] }

@[simp] theorem map_mk {M N : GradedP2Module} {s : ℕ}
    {TM : ∀ k : ℤ, M.piece k →ₗ[ℂ] M.piece (k + s)}
    {TN : ∀ k : ℤ, N.piece k →ₗ[ℂ] N.piece (k + s)}
    (f : GradedP2Hom M N) (hfT : ∀ k x, f.map (k + s) (TM k x) = TN k (f.map k x))
    (r : ℕ) (x : M.piece (r * s : ℕ)) :
    map f hfT (mk (T := TM) r x) = mk (T := TN) r (f.map (r * s : ℕ) x) := rfl

theorem map_exact {A B C : GradedP2Module} {s : ℕ}
    {TA : ∀ k : ℤ, A.piece k →ₗ[ℂ] A.piece (k + s)}
    {TB : ∀ k : ℤ, B.piece k →ₗ[ℂ] B.piece (k + s)}
    {TC : ∀ k : ℤ, C.piece k →ₗ[ℂ] C.piece (k + s)}
    (f : GradedP2Hom A B) (g : GradedP2Hom B C)
    (hfT : ∀ k x, f.map (k + s) (TA k x) = TB k (f.map k x))
    (hgT : ∀ k x, g.map (k + s) (TB k x) = TC k (g.map k x))
    (hfinj : ∀ k : ℕ, Function.Injective (f.map k))
    (hfg : ∀ (k : ℕ) (x : A.piece k), g.map k (f.map k x) = 0)
    (hmid : ∀ (k : ℕ) (y : B.piece k), g.map k y = 0 → ∃ x, f.map k x = y)
    (hgsurj : ∀ (r : ℕ) (c : C.piece (r * s : ℕ)),
      ∃ N, ∃ h : r ≤ N, ∃ b : B.piece (N * s : ℕ), g.map (N * s : ℕ) b = shiftTo C s TC h c) :
    Function.Injective (map f hfT) ∧ Function.Surjective (map g hgT) ∧
      LinearMap.range (map f hfT) = LinearMap.ker (map g hgT) := by
  have hshift_f : ∀ {r K : ℕ} (h : r ≤ K) (x : A.piece (r * s : ℕ)),
      f.map (K * s : ℕ) (shiftTo A s TA h x) = shiftTo B s TB h (f.map (r * s : ℕ) x) := by
    intro r K h x
    have hiter : ∀ (n : ℕ) (k : ℤ) (y : A.piece k),
        f.map (k + (n * s : ℕ)) (iterStep A s TA n k y) = iterStep B s TB n k (f.map k y) := by
      intro n; induction n with
      | zero => intro k y; simp [iterStep, f.map_castPiece]
      | succ n ih =>
        intro k y; dsimp only [iterStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [f.map_castPiece, hfT, ih]
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [f.map_castPiece, hiter]
  have hshift_g : ∀ {r K : ℕ} (h : r ≤ K) (y : B.piece (r * s : ℕ)),
      g.map (K * s : ℕ) (shiftTo B s TB h y) = shiftTo C s TC h (g.map (r * s : ℕ) y) := by
    intro r K h y
    have hiter : ∀ (n : ℕ) (k : ℤ) (z : B.piece k),
        g.map (k + (n * s : ℕ)) (iterStep B s TB n k z) = iterStep C s TC n k (g.map k z) := by
      intro n; induction n with
      | zero => intro k z; simp [iterStep, g.map_castPiece]
      | succ n ih =>
        intro k z; dsimp only [iterStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [g.map_castPiece, hgT, ih]
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [g.map_castPiece, hiter]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    change mk (T := TB) x.1 _ = mk (T := TB) y.1 _ at hxy
    rw [mk_eq_iff] at hxy
    rcases hxy with ⟨N, h1, h2, hN⟩
    change mk (T := TA) x.1 x.2 = mk (T := TA) y.1 y.2
    rw [mk_eq_iff]
    refine ⟨N, h1, h2, hfinj (N * s) ?_⟩
    rw [hshift_f, hshift_f, hN]
  · intro z
    induction z using Quotient.ind with | _ z =>
    obtain ⟨N, hN, b, hb⟩ := hgsurj z.1 z.2
    refine ⟨mk (T := TB) N b, ?_⟩
    change mk (T := TC) N (g.map (N * s : ℕ) b) = mk (T := TC) z.1 z.2
    rw [hb, mk_shiftTo]
  · ext y; induction y using Quotient.ind with | _ y =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Quotient.ind with | _ x =>
      rw [LinearMap.mem_ker, ← hx]
      change mk (T := TC) x.1 (g.map (x.1 * s : ℕ) (f.map (x.1 * s : ℕ) x.2)) = mk (T := TC) 0 0
      rw [hfg (x.1 * s) x.2, mk_eq_iff]
      exact ⟨x.1, le_rfl, Nat.zero_le _, by simp⟩
    · intro hy
      rw [LinearMap.mem_ker] at hy
      change mk (T := TC) y.1 (g.map (y.1 * s : ℕ) y.2) = mk (T := TC) 0 0 at hy
      rw [mk_eq_iff] at hy
      rcases hy with ⟨N, h1, _, hN⟩
      rw [map_zero, ← hshift_g] at hN
      obtain ⟨a, ha⟩ := hmid (N * s) _ hN
      refine ⟨mk (T := TA) N a, ?_⟩
      change mk (T := TB) N (f.map (N * s : ℕ) a) = mk (T := TB) y.1 y.2
      rw [ha, mk_shiftTo]

end GradedLoc

/-- Step-1 variable action `X_i`. -/
def step1 (M : GradedP2Module) (i : Fin 3) (k : ℤ) : M.piece k →ₗ[ℂ] M.piece (k + 1) :=
  M.act i k

/-- Step-2 variable action `X_i X_j`. -/
def step2 (M : GradedP2Module) (i j : Fin 3) (k : ℤ) : M.piece k →ₗ[ℂ] M.piece (k + 2) :=
  (M.castPiece (by omega)).toLinearMap.comp ((M.act j (k + 1)).comp (M.act i k))

/-- Step-3 variable action `X₀ X₁ X₂`. -/
def step3 (M : GradedP2Module) (k : ℤ) : M.piece k →ₗ[ℂ] M.piece (k + 3) :=
  (M.castPiece (by omega)).toLinearMap.comp
    ((M.act 2 ((k + 1) + 1)).comp ((M.act 1 (k + 1)).comp (M.act 0 k)))

theorem step1_apply (M : GradedP2Module) (i : Fin 3) (k : ℤ) (x : M.piece k) :
    step1 M i k x = M.act i k x := rfl

theorem step2_apply (M : GradedP2Module) (i j : Fin 3) (k : ℤ) (x : M.piece k) :
    step2 M i j k x = M.castPiece (by omega) (M.act j (k + 1) (M.act i k x)) := rfl

theorem step3_apply (M : GradedP2Module) (k : ℤ) (x : M.piece k) :
    step3 M k x = M.castPiece (by omega) (M.act 2 ((k + 1) + 1) (M.act 1 (k + 1) (M.act 0 k x))) :=
  rfl

theorem iterStep_step1 (M : GradedP2Module) (i : Fin 3) (n : ℕ) (k : ℤ) (x : M.piece k) :
    iterStep M 1 (step1 M i) n k x = M.castPiece (by push_cast; omega) (M.actPow i n k x) := by
  induction n with
  | zero =>
    dsimp only [iterStep, LinearEquiv.coe_toLinearMap]
    rw [GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
  | succ n ih =>
    dsimp only [iterStep, step1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, GradedP2Module.castPiece_act, GradedP2Module.actPow_succ,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]

theorem iterStep_step2 (M : GradedP2Module) (i j : Fin 3) (n : ℕ) (k : ℤ) (x : M.piece k) :
    iterStep M 2 (step2 M i j) n k x =
      M.castPiece (by push_cast; omega) (M.actPow j n (k + n) (M.actPow i n k x)) := by
  induction n with
  | zero =>
    dsimp only [iterStep, LinearEquiv.coe_toLinearMap]
    rw [GradedP2Module.actPow_zero, GradedP2Module.actPow_zero,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
  | succ n ih =>
    dsimp only [iterStep, step2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, GradedP2Module.castPiece_act, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans,
      M.act_actPow_comm i j n, GradedP2Module.castPiece_act, GradedP2Module.castPiece_trans,
      GradedP2Module.actPow_succ, GradedP2Module.actPow_succ, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_act, GradedP2Module.castPiece_trans,
      GradedP2Module.castPiece_trans]

theorem iterStep_step3 (M : GradedP2Module) (n : ℕ) (k : ℤ) (x : M.piece k) :
    iterStep M 3 (step3 M) n k x = M.castPiece (by push_cast; omega) (M.actMonom n n n k x) := by
  induction n with
  | zero =>
    dsimp only [iterStep, GradedP2Module.actMonom, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
  | succ n ih =>
    dsimp only [iterStep, step3, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [ih, GradedP2Module.castPiece_act, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_act]
    simp only [GradedP2Module.castPiece_trans]
    rw [M.actMonom_add n n n 1 1 1 k x]
    dsimp only [GradedP2Module.actMonom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    simp only [GradedP2Module.actPow_succ, GradedP2Module.actPow_zero,
      GradedP2Module.castPiece_act, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans]

/-- Restriction map `(M_{X_i})_0 → (M_{X_i X_j})_0` (`x / X_i^r ↦ (X_j^r x) / (X_i X_j)^r`). -/
def res12 (M : GradedP2Module) (i j : Fin 3) :
    GradedLoc M 1 (step1 M i) →ₗ[ℂ] GradedLoc M 2 (step2 M i j) := by
  have hcompat : ∀ {r N : ℕ} (h : r ≤ N) (x : M.piece (r * 1 : ℕ)),
      M.castPiece (by push_cast; omega) (M.actPow j N (N * 1 : ℕ) (shiftTo M 1 (step1 M i) h x)) =
        shiftTo M 2 (step2 M i j) h
          (M.castPiece (by push_cast; omega) (M.actPow j r (r * 1 : ℕ) x)) := by
    intro r N h x
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [iterStep_step1, iterStep_step2]
    simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    rw [M.actPow_comm i j (N - r) r, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans, M.actPow_congr j (show N = r + (N - r) by omega),
      M.actPow_add j r (N - r)]
    simp only [GradedP2Module.castPiece_trans]
  refine
    { toFun := Quotient.lift
        (fun p ↦ GradedLoc.mk (T := step2 M i j) p.1
          (M.castPiece (by push_cast; omega) (M.actPow j p.1 (p.1 * 1 : ℕ) p.2)))
        fun p q ⟨N, h1, h2, h⟩ ↦ GradedLoc.mk_eq_iff.mpr
          ⟨N, h1, h2, by rw [← hcompat h1, ← hcompat h2, h]⟩,
      map_add' := fun a b ↦ by
        induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b =>
        change GradedLoc.mk (T := step2 M i j) (max a.1 b.1) _ =
          GradedLoc.mk (T := step2 M i j) a.1 _ + GradedLoc.mk (T := step2 M i j) b.1 _
        rw [GradedLoc.add_mk, map_add, map_add, hcompat, hcompat],
      map_smul' := fun c a ↦ by
        induction a using Quotient.ind with | _ a =>
        change GradedLoc.mk (T := step2 M i j) a.1 _ = c • GradedLoc.mk (T := step2 M i j) a.1 _
        rw [GradedLoc.smul_mk, map_smul, map_smul] }

@[simp] theorem res12_mk (M : GradedP2Module) (i j : Fin 3) (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    res12 M i j (GradedLoc.mk (T := step1 M i) r x) =
      GradedLoc.mk (T := step2 M i j) r
        (M.castPiece (by push_cast; omega) (M.actPow j r (r * 1 : ℕ) x)) := rfl

/-- Restriction map `(M_{X_j})_0 → (M_{X_i X_j})_0` (`x / X_j^r ↦ (X_i^r x) / (X_i X_j)^r`). -/
def res12' (M : GradedP2Module) (i j : Fin 3) :
    GradedLoc M 1 (step1 M j) →ₗ[ℂ] GradedLoc M 2 (step2 M i j) := by
  have hcompat : ∀ {r N : ℕ} (h : r ≤ N) (x : M.piece (r * 1 : ℕ)),
      M.castPiece (by push_cast; omega) (M.actPow i N (N * 1 : ℕ) (shiftTo M 1 (step1 M j) h x)) =
        shiftTo M 2 (step2 M i j) h
          (M.castPiece (by push_cast; omega) (M.actPow i r (r * 1 : ℕ) x)) := by
    intro r N h x
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [iterStep_step1, iterStep_step2]
    simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    rw [M.actPow_congr i (show N = r + (N - r) by omega), M.actPow_add i r (N - r),
      GradedP2Module.castPiece_trans, M.actPow_comm i j r (N - r),
      GradedP2Module.castPiece_actPow, M.actPow_comm i j (N - r) (N - r)]
    simp only [GradedP2Module.castPiece_trans]
  refine
    { toFun := Quotient.lift
        (fun p ↦ GradedLoc.mk (T := step2 M i j) p.1
          (M.castPiece (by push_cast; omega) (M.actPow i p.1 (p.1 * 1 : ℕ) p.2)))
        fun p q ⟨N, h1, h2, h⟩ ↦ GradedLoc.mk_eq_iff.mpr
          ⟨N, h1, h2, by rw [← hcompat h1, ← hcompat h2, h]⟩,
      map_add' := fun a b ↦ by
        induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b =>
        change GradedLoc.mk (T := step2 M i j) (max a.1 b.1) _ =
          GradedLoc.mk (T := step2 M i j) a.1 _ + GradedLoc.mk (T := step2 M i j) b.1 _
        rw [GradedLoc.add_mk, map_add, map_add, hcompat, hcompat],
      map_smul' := fun c a ↦ by
        induction a using Quotient.ind with | _ a =>
        change GradedLoc.mk (T := step2 M i j) a.1 _ = c • GradedLoc.mk (T := step2 M i j) a.1 _
        rw [GradedLoc.smul_mk, map_smul, map_smul] }

@[simp] theorem res12'_mk (M : GradedP2Module) (i j : Fin 3) (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    res12' M i j (GradedLoc.mk (T := step1 M j) r x) =
      GradedLoc.mk (T := step2 M i j) r
        (M.castPiece (by push_cast; omega) (M.actPow i r (r * 1 : ℕ) x)) := rfl

/-- Restriction map `(M_{X_i X_j})_0 → (M_{X₀ X₁ X₂})_0` multiplying by `X_k^r`. -/
def res23 (M : GradedP2Module) (i j k : Fin 3) (hijk : ({i, j, k} : Finset (Fin 3)) = Finset.univ) :
    GradedLoc M 2 (step2 M i j) →ₗ[ℂ] GradedLoc M 3 (step3 M) := by
  have hperm : ∀ (n : ℕ) (d : ℤ) (x : M.piece d),
      M.actPow k n ((d + n) + n) (M.actPow j n (d + n) (M.actPow i n d x)) =
        M.castPiece (by push_cast; omega) (M.actMonom n n n d x) := by
    intro n d x
    have h012 : ∀ (y : M.piece d),
        M.actPow 2 n ((d + n) + n) (M.actPow 1 n (d + n) (M.actPow 0 n d y)) =
          M.castPiece (by push_cast; omega) (M.actMonom n n n d y) := fun y ↦ by
      dsimp only [GradedP2Module.actMonom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      try (exfalso; revert hijk; decide)
    · exact h012 x
    · change M.actPow 1 n _ (M.actPow 2 n _ (M.actPow 0 n _ x)) = _
      rw [← h012 x, M.actPow_comm 1 2 n n, GradedP2Module.castPiece_refl]
    · change M.actPow 2 n _ (M.actPow 0 n _ (M.actPow 1 n _ x)) = _
      rw [← h012 x, M.actPow_comm 0 1 n n, GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_refl]
    · change M.actPow 0 n _ (M.actPow 2 n _ (M.actPow 1 n _ x)) = _
      rw [← h012 x, M.actPow_comm 0 2 n n, GradedP2Module.castPiece_refl,
        M.actPow_comm 0 1 n n, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_refl]
    · change M.actPow 1 n _ (M.actPow 0 n _ (M.actPow 2 n _ x)) = _
      rw [← h012 x, M.actPow_comm 0 2 n n, GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_refl, M.actPow_comm 1 2 n n, GradedP2Module.castPiece_refl]
    · change M.actPow 0 n _ (M.actPow 1 n _ (M.actPow 2 n _ x)) = _
      rw [← h012 x, M.actPow_comm 1 2 n n, GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_refl, M.actPow_comm 0 2 n n, GradedP2Module.castPiece_refl,
        M.actPow_comm 0 1 n n, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_refl]
  have hcompat : ∀ {r N : ℕ} (h : r ≤ N) (x : M.piece (r * 2 : ℕ)),
      M.castPiece (by push_cast; omega) (M.actPow k N (N * 2 : ℕ) (shiftTo M 2 (step2 M i j) h x)) =
        shiftTo M 3 (step3 M) h
          (M.castPiece (by push_cast; omega) (M.actPow k r (r * 2 : ℕ) x)) := by
    intro r N h x
    dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [iterStep_step2, iterStep_step3]
    simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_actMonom,
      GradedP2Module.castPiece_trans]
    set d : ℕ := N - r
    have hL : M.actPow k N (((r * 2 : ℕ) + (d : ℕ)) + (d : ℕ))
        (M.actPow j d ((r * 2 : ℕ) + (d : ℕ)) (M.actPow i d (r * 2 : ℕ) x)) =
        M.castPiece (by push_cast; omega)
          (M.actPow k r (((r * 2 : ℕ) + (d : ℕ)) + (d : ℕ) + (d : ℕ))
            (M.actPow k d (((r * 2 : ℕ) + (d : ℕ)) + (d : ℕ))
              (M.actPow j d ((r * 2 : ℕ) + (d : ℕ)) (M.actPow i d (r * 2 : ℕ) x)))) := by
      rw [M.actPow_congr k (show N = d + r by omega), M.actPow_add k d r,
        GradedP2Module.castPiece_trans]
    have hR : M.actMonom d d d ((r * 2 : ℕ) + r) (M.actPow k r (r * 2 : ℕ) x) =
        M.castPiece (by push_cast; omega)
          (M.actPow k r ((r * 2 : ℕ) + (d + d + d : ℕ))
            (M.actMonom d d d (r * 2 : ℕ) x)) := by
      dsimp only [GradedP2Module.actMonom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [M.actPow_comm 0 k, GradedP2Module.castPiece_actPow, M.actPow_comm 1 k,
        GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_actPow, M.actPow_comm 2 k]
      simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    rw [hL, hR, hperm d]
    simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
  refine
    { toFun := Quotient.lift
        (fun p ↦ GradedLoc.mk (T := step3 M) p.1
          (M.castPiece (by push_cast; omega) (M.actPow k p.1 (p.1 * 2 : ℕ) p.2)))
        fun p q ⟨N, h1, h2, h⟩ ↦ GradedLoc.mk_eq_iff.mpr
          ⟨N, h1, h2, by rw [← hcompat h1, ← hcompat h2, h]⟩,
      map_add' := fun a b ↦ by
        induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b =>
        change GradedLoc.mk (T := step3 M) (max a.1 b.1) _ =
          GradedLoc.mk (T := step3 M) a.1 _ + GradedLoc.mk (T := step3 M) b.1 _
        rw [GradedLoc.add_mk, map_add, map_add, hcompat, hcompat],
      map_smul' := fun c a ↦ by
        induction a using Quotient.ind with | _ a =>
        change GradedLoc.mk (T := step3 M) a.1 _ = c • GradedLoc.mk (T := step3 M) a.1 _
        rw [GradedLoc.smul_mk, map_smul, map_smul] }

@[simp] theorem res23_mk (M : GradedP2Module) (i j k : Fin 3)
    (hijk : ({i, j, k} : Finset (Fin 3)) = Finset.univ) (r : ℕ) (x : M.piece (r * 2 : ℕ)) :
    res23 M i j k hijk (GradedLoc.mk (T := step2 M i j) r x) =
      GradedLoc.mk (T := step3 M) r
        (M.castPiece (by push_cast; omega) (M.actPow k r (r * 2 : ℕ) x)) := rfl

private lemma res23_comp_res12_eq (M : GradedP2Module)
    (i j k : Fin 3) (h1 : ({i, j, k} : Finset (Fin 3)) = Finset.univ)
    (h2 : ({i, k, j} : Finset (Fin 3)) = Finset.univ) (x : GradedLoc M 1 (step1 M i)) :
    res23 M i j k h1 (res12 M i j x) = res23 M i k j h2 (res12 M i k x) := by
  induction x using Quotient.ind with | _ p =>
  change res23 M i j k h1 (res12 M i j (GradedLoc.mk (T := step1 M i) p.1 p.2)) =
    res23 M i k j h2 (res12 M i k (GradedLoc.mk (T := step1 M i) p.1 p.2))
  simp only [res12_mk, res23_mk, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
  congr 1
  rw [M.actPow_comm k j p.1 p.1, GradedP2Module.castPiece_trans]

/-- The explicit three-term Čech complex `C•(M)_0` of a `GradedP2Module` on `ℙ²(ℂ)`. -/
def cechComplex (M : GradedP2Module) : ThreeTermComplex where
  C0 := GradedLoc M 1 (step1 M 0) × GradedLoc M 1 (step1 M 1) × GradedLoc M 1 (step1 M 2)
  C1 := GradedLoc M 2 (step2 M 0 1) × GradedLoc M 2 (step2 M 0 2) × GradedLoc M 2 (step2 M 1 2)
  C2 := GradedLoc M 3 (step3 M)
  d0 :=
    { toFun := fun s ↦
        (res12' M 0 1 s.2.1 - res12 M 0 1 s.1,
         res12' M 0 2 s.2.2 - res12 M 0 2 s.1,
         res12' M 1 2 s.2.2 - res12 M 1 2 s.2.1),
      map_add' := fun a b ↦ by ext <;> simp <;> abel,
      map_smul' := fun c a ↦ by ext <;> simp [smul_sub] }
  d1 :=
    { toFun := fun t ↦
        res23 M 1 2 0 (by decide) t.2.2 - res23 M 0 2 1 (by decide) t.2.1 +
          res23 M 0 1 2 (by decide) t.1,
      map_add' := fun a b ↦ by simp; abel,
      map_smul' := fun c a ↦ by simp [smul_sub, smul_add] }
  d1_comp_d0 := LinearMap.ext fun s ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    have h0 : res23 M 0 1 2 (by decide) (res12 M 0 1 s.1) =
        res23 M 0 2 1 (by decide) (res12 M 0 2 s.1) :=
      res23_comp_res12_eq M 0 1 2 (by decide) (by decide) s.1
    have h1 : res23 M 0 1 2 (by decide) (res12' M 0 1 s.2.1) =
        res23 M 1 2 0 (by decide) (res12 M 1 2 s.2.1) := by
      induction s.2.1 using Quotient.ind with | _ p =>
      change res23 M 0 1 2 (by decide) (res12' M 0 1 (GradedLoc.mk (T := step1 M 1) p.1 p.2)) =
        res23 M 1 2 0 (by decide) (res12 M 1 2 (GradedLoc.mk (T := step1 M 1) p.1 p.2))
      simp only [res12'_mk, res12_mk, res23_mk, GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_trans]
      congr 1
      rw [M.actPow_comm 2 0 p.1 p.1, GradedP2Module.castPiece_trans]
    have h2 : res23 M 0 2 1 (by decide) (res12' M 0 2 s.2.2) =
        res23 M 1 2 0 (by decide) (res12' M 1 2 s.2.2) := by
      induction s.2.2 using Quotient.ind with | _ p =>
      change res23 M 0 2 1 (by decide) (res12' M 0 2 (GradedLoc.mk (T := step1 M 2) p.1 p.2)) =
        res23 M 1 2 0 (by decide) (res12' M 1 2 (GradedLoc.mk (T := step1 M 2) p.1 p.2))
      simp only [res12'_mk, res23_mk, GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_trans]
      congr 1
      rw [M.actPow_comm 1 0 p.1 p.1, GradedP2Module.castPiece_trans]
    simp only [map_sub, h0, h1, h2]
    abel

theorem cechComplex_d0_apply (M : GradedP2Module) (s : (cechComplex M).C0) :
    (cechComplex M).d0 s =
      (res12' M 0 1 s.2.1 - res12 M 0 1 s.1,
       res12' M 0 2 s.2.2 - res12 M 0 2 s.1,
       res12' M 1 2 s.2.2 - res12 M 1 2 s.2.1) := rfl

theorem cechComplex_d1_apply (M : GradedP2Module) (t : (cechComplex M).C1) :
    (cechComplex M).d1 t =
      res23 M 1 2 0 (by decide) t.2.2 - res23 M 0 2 1 (by decide) t.2.1 +
        res23 M 0 1 2 (by decide) t.1 := rfl

theorem step1_comm {M N : GradedP2Module} (f : GradedP2Hom M N) (i : Fin 3) (k : ℤ)
    (x : M.piece k) : f.map (k + 1) (step1 M i k x) = step1 N i k (f.map k x) :=
  f.map_act i k x

theorem step2_comm {M N : GradedP2Module} (f : GradedP2Hom M N) (i j : Fin 3) (k : ℤ)
    (x : M.piece k) : f.map (k + 2) (step2 M i j k x) = step2 N i j k (f.map k x) := by
  dsimp only [step2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [f.map_castPiece, f.map_act, f.map_act]

theorem step3_comm {M N : GradedP2Module} (f : GradedP2Hom M N) (k : ℤ) (x : M.piece k) :
    f.map (k + 3) (step3 M k x) = step3 N k (f.map k x) := by
  dsimp only [step3, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [f.map_castPiece, f.map_act, f.map_act, f.map_act]

private lemma res12_map {M N : GradedP2Module} (f : GradedP2Hom M N) (i j : Fin 3)
    (x : GradedLoc M 1 (step1 M i)) :
    GradedLoc.map f (step2_comm f i j) (res12 M i j x) =
      res12 N i j (GradedLoc.map f (step1_comm f i) x) := by
  induction x using Quotient.ind with | _ p =>
  change GradedLoc.map f (step2_comm f i j)
      (res12 M i j (GradedLoc.mk (T := step1 M i) p.1 p.2)) =
    res12 N i j (GradedLoc.map f (step1_comm f i) (GradedLoc.mk (T := step1 M i) p.1 p.2))
  simp only [res12_mk, GradedLoc.map_mk]
  congr 1; rw [f.map_castPiece, f.map_actPow]

private lemma res12'_map {M N : GradedP2Module} (f : GradedP2Hom M N) (i j : Fin 3)
    (x : GradedLoc M 1 (step1 M j)) :
    GradedLoc.map f (step2_comm f i j) (res12' M i j x) =
      res12' N i j (GradedLoc.map f (step1_comm f j) x) := by
  induction x using Quotient.ind with | _ p =>
  change GradedLoc.map f (step2_comm f i j)
      (res12' M i j (GradedLoc.mk (T := step1 M j) p.1 p.2)) =
    res12' N i j (GradedLoc.map f (step1_comm f j) (GradedLoc.mk (T := step1 M j) p.1 p.2))
  simp only [res12'_mk, GradedLoc.map_mk]
  congr 1; rw [f.map_castPiece, f.map_actPow]

private lemma res23_map {M N : GradedP2Module} (f : GradedP2Hom M N) (i j k : Fin 3)
    (hijk : ({i, j, k} : Finset (Fin 3)) = Finset.univ) (x : GradedLoc M 2 (step2 M i j)) :
    GradedLoc.map f (step3_comm f) (res23 M i j k hijk x) =
      res23 N i j k hijk (GradedLoc.map f (step2_comm f i j) x) := by
  induction x using Quotient.ind with | _ p =>
  change GradedLoc.map f (step3_comm f)
      (res23 M i j k hijk (GradedLoc.mk (T := step2 M i j) p.1 p.2)) =
    res23 N i j k hijk
      (GradedLoc.map f (step2_comm f i j) (GradedLoc.mk (T := step2 M i j) p.1 p.2))
  simp only [res23_mk, GradedLoc.map_mk]
  congr 1; rw [f.map_castPiece, f.map_actPow]

/-- Induced morphism of Čech complexes from a `GradedP2Hom`. -/
def cechMap {M N : GradedP2Module} (f : GradedP2Hom M N) :
    ThreeTermComplex.Hom (cechComplex M) (cechComplex N) where
  f0 :=
    { toFun := fun s ↦ (GradedLoc.map f (step1_comm f 0) s.1,
        GradedLoc.map f (step1_comm f 1) s.2.1,
        GradedLoc.map f (step1_comm f 2) s.2.2),
      map_add' := fun a b ↦ Prod.ext (map_add _ a.1 b.1)
        (Prod.ext (map_add _ a.2.1 b.2.1) (map_add _ a.2.2 b.2.2)),
      map_smul' := fun c a ↦ Prod.ext (map_smul _ c a.1)
        (Prod.ext (map_smul _ c a.2.1) (map_smul _ c a.2.2)) }
  f1 :=
    { toFun := fun t ↦ (GradedLoc.map f (step2_comm f 0 1) t.1,
        GradedLoc.map f (step2_comm f 0 2) t.2.1,
        GradedLoc.map f (step2_comm f 1 2) t.2.2),
      map_add' := fun a b ↦ Prod.ext (map_add _ a.1 b.1)
        (Prod.ext (map_add _ a.2.1 b.2.1) (map_add _ a.2.2 b.2.2)),
      map_smul' := fun c a ↦ Prod.ext (map_smul _ c a.1)
        (Prod.ext (map_smul _ c a.2.1) (map_smul _ c a.2.2)) }
  f2 := GradedLoc.map f (step3_comm f)
  comm0 := LinearMap.ext fun s ↦ Prod.ext
    (by
      change GradedLoc.map f (step2_comm f 0 1) (res12' M 0 1 s.2.1 - res12 M 0 1 s.1) =
        res12' N 0 1 (GradedLoc.map f (step1_comm f 1) s.2.1) -
          res12 N 0 1 (GradedLoc.map f (step1_comm f 0) s.1)
      rw [map_sub, res12_map, res12'_map])
    (Prod.ext
      (by
        change GradedLoc.map f (step2_comm f 0 2) (res12' M 0 2 s.2.2 - res12 M 0 2 s.1) =
          res12' N 0 2 (GradedLoc.map f (step1_comm f 2) s.2.2) -
            res12 N 0 2 (GradedLoc.map f (step1_comm f 0) s.1)
        rw [map_sub, res12_map, res12'_map])
      (by
        change GradedLoc.map f (step2_comm f 1 2) (res12' M 1 2 s.2.2 - res12 M 1 2 s.2.1) =
          res12' N 1 2 (GradedLoc.map f (step1_comm f 2) s.2.2) -
            res12 N 1 2 (GradedLoc.map f (step1_comm f 1) s.2.1)
        rw [map_sub, res12_map, res12'_map]))
  comm1 := LinearMap.ext fun t ↦ by
    change GradedLoc.map f (step3_comm f)
        (res23 M 1 2 0 _ t.2.2 - res23 M 0 2 1 _ t.2.1 + res23 M 0 1 2 _ t.1) =
      res23 N 1 2 0 _ (GradedLoc.map f (step2_comm f 1 2) t.2.2) -
        res23 N 0 2 1 _ (GradedLoc.map f (step2_comm f 0 2) t.2.1) +
        res23 N 0 1 2 _ (GradedLoc.map f (step2_comm f 0 1) t.1)
    rw [map_add, map_sub, res23_map, res23_map, res23_map]

/-- Short exactness of `0 → C•(A) → C•(B) → C•(C) → 0` for any graded sequence that is exact in
nonnegative degrees and eventually surjective after multiplying by powers of each `X_i`. -/
theorem cechComplex_isShortExact {A B C : GradedP2Module}
    (f : GradedP2Hom A B) (g : GradedP2Hom B C)
    (hfinj : ∀ k : ℕ, Function.Injective (f.map k))
    (hfg : ∀ (k : ℕ) (x : A.piece k), g.map k (f.map k x) = 0)
    (hmid : ∀ (k : ℕ) (y : B.piece k), g.map k y = 0 → ∃ x, f.map k x = y)
    (hgsurj : ∀ (i : Fin 3) (k : ℕ) (c : C.piece k),
      ∃ N : ℕ, ∃ b : B.piece (k + N), g.map (k + N) b = C.actPow i N k c) :
    ThreeTermComplex.IsShortExact (cechMap f) (cechMap g) := by
  have hex1 : ∀ i : Fin 3,
      Function.Injective (GradedLoc.map f (step1_comm f i)) ∧
      Function.Surjective (GradedLoc.map g (step1_comm g i)) ∧
      LinearMap.range (GradedLoc.map f (step1_comm f i)) =
        LinearMap.ker (GradedLoc.map g (step1_comm g i)) := fun i ↦
    GradedLoc.map_exact f g (step1_comm f i) (step1_comm g i) hfinj hfg hmid fun r c ↦ by
      obtain ⟨N, b, hb⟩ := hgsurj i (r * 1) c
      refine ⟨r + N, Nat.le_add_right r N, B.castPiece (by push_cast; omega) b, ?_⟩
      rw [g.map_castPiece, hb]
      dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [iterStep_congr C 1 (step1 C i) (Nat.add_sub_cancel_left r N), iterStep_step1,
        GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
  have hex2 : ∀ i j : Fin 3,
      Function.Injective (GradedLoc.map f (step2_comm f i j)) ∧
      Function.Surjective (GradedLoc.map g (step2_comm g i j)) ∧
      LinearMap.range (GradedLoc.map f (step2_comm f i j)) =
        LinearMap.ker (GradedLoc.map g (step2_comm g i j)) := fun i j ↦
    GradedLoc.map_exact f g (step2_comm f i j) (step2_comm g i j) hfinj hfg hmid fun r c ↦ by
      obtain ⟨N, b, hb⟩ := hgsurj i (r * 2) c
      refine ⟨r + N, Nat.le_add_right r N,
        B.castPiece (by push_cast; omega) (B.actPow j N ((r * 2 : ℕ) + N) b), ?_⟩
      rw [g.map_castPiece, g.map_actPow, hb]
      dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [iterStep_congr C 2 (step2 C i j) (Nat.add_sub_cancel_left r N), iterStep_step2,
        GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
  have hex3 :
      Function.Injective (GradedLoc.map f (step3_comm f)) ∧
      Function.Surjective (GradedLoc.map g (step3_comm g)) ∧
      LinearMap.range (GradedLoc.map f (step3_comm f)) =
        LinearMap.ker (GradedLoc.map g (step3_comm g)) :=
    GradedLoc.map_exact f g (step3_comm f) (step3_comm g) hfinj hfg hmid fun r c ↦ by
      obtain ⟨N, b, hb⟩ := hgsurj 0 (r * 3) c
      refine ⟨r + N, Nat.le_add_right r N,
        B.castPiece (by push_cast; omega) (B.actPow 2 N (((r * 3 : ℕ) + N) + N)
          (B.actPow 1 N ((r * 3 : ℕ) + N) b)), ?_⟩
      rw [g.map_castPiece, g.map_actPow, g.map_actPow, hb]
      dsimp only [shiftTo, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [iterStep_congr C 3 (step3 C) (Nat.add_sub_cancel_left r N), iterStep_step3,
        GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
      dsimp only [GradedP2Module.actMonom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [GradedP2Module.castPiece_trans]
  obtain ⟨hi0, hs0, he0⟩ := hex1 0
  obtain ⟨hi1, hs1, he1⟩ := hex1 1
  obtain ⟨hi2, hs2, he2⟩ := hex1 2
  obtain ⟨hi01, hs01, he01⟩ := hex2 0 1
  obtain ⟨hi02, hs02, he02⟩ := hex2 0 2
  obtain ⟨hi12, hs12, he12⟩ := hex2 1 2
  obtain ⟨hi3, hs3, he3⟩ := hex3
  refine ⟨?_, ?_, hi3, ?_, ?_, hs3, ?_, ?_, he3⟩
  · intro x y hxy
    exact Prod.ext (hi0 (congrArg Prod.fst hxy))
      (Prod.ext (hi1 (congrArg (fun p ↦ p.2.1) hxy)) (hi2 (congrArg (fun p ↦ p.2.2) hxy)))
  · intro x y hxy
    exact Prod.ext (hi01 (congrArg Prod.fst hxy))
      (Prod.ext (hi02 (congrArg (fun p ↦ p.2.1) hxy)) (hi12 (congrArg (fun p ↦ p.2.2) hxy)))
  · rintro ⟨c0, c1, c2⟩
    obtain ⟨b0, rfl⟩ := hs0 c0; obtain ⟨b1, rfl⟩ := hs1 c1; obtain ⟨b2, rfl⟩ := hs2 c2
    exact ⟨(b0, b1, b2), rfl⟩
  · rintro ⟨c01, c02, c12⟩
    obtain ⟨b01, rfl⟩ := hs01 c01; obtain ⟨b02, rfl⟩ := hs02 c02; obtain ⟨b12, rfl⟩ := hs12 c12
    exact ⟨(b01, b02, b12), rfl⟩
  · ext ⟨b0, b1, b2⟩; constructor
    · rintro ⟨⟨a0, a1, a2⟩, h⟩
      have h0 : b0 ∈ LinearMap.ker (GradedLoc.map g (step1_comm g 0)) := by
        rw [← he0]; exact ⟨a0, congrArg Prod.fst h⟩
      have h1' : b1 ∈ LinearMap.ker (GradedLoc.map g (step1_comm g 1)) := by
        rw [← he1]; exact ⟨a1, congrArg (fun p ↦ p.2.1) h⟩
      have h2' : b2 ∈ LinearMap.ker (GradedLoc.map g (step1_comm g 2)) := by
        rw [← he2]; exact ⟨a2, congrArg (fun p ↦ p.2.2) h⟩
      exact Prod.ext h0 (Prod.ext h1' h2')
    · intro h
      have h0 : b0 ∈ LinearMap.range (GradedLoc.map f (step1_comm f 0)) := by
        rw [he0]; exact congrArg Prod.fst h
      have h1' : b1 ∈ LinearMap.range (GradedLoc.map f (step1_comm f 1)) := by
        rw [he1]; exact congrArg (fun p ↦ p.2.1) h
      have h2' : b2 ∈ LinearMap.range (GradedLoc.map f (step1_comm f 2)) := by
        rw [he2]; exact congrArg (fun p ↦ p.2.2) h
      rcases h0 with ⟨a0, rfl⟩; rcases h1' with ⟨a1, rfl⟩; rcases h2' with ⟨a2, rfl⟩
      exact ⟨(a0, a1, a2), rfl⟩
  · ext ⟨b01, b02, b12⟩; constructor
    · rintro ⟨⟨a01, a02, a12⟩, h⟩
      have h01 : b01 ∈ LinearMap.ker (GradedLoc.map g (step2_comm g 0 1)) := by
        rw [← he01]; exact ⟨a01, congrArg Prod.fst h⟩
      have h02 : b02 ∈ LinearMap.ker (GradedLoc.map g (step2_comm g 0 2)) := by
        rw [← he02]; exact ⟨a02, congrArg (fun p ↦ p.2.1) h⟩
      have h12 : b12 ∈ LinearMap.ker (GradedLoc.map g (step2_comm g 1 2)) := by
        rw [← he12]; exact ⟨a12, congrArg (fun p ↦ p.2.2) h⟩
      exact Prod.ext h01 (Prod.ext h02 h12)
    · intro h
      have h01 : b01 ∈ LinearMap.range (GradedLoc.map f (step2_comm f 0 1)) := by
        rw [he01]; exact congrArg Prod.fst h
      have h02 : b02 ∈ LinearMap.range (GradedLoc.map f (step2_comm f 0 2)) := by
        rw [he02]; exact congrArg (fun p ↦ p.2.1) h
      have h12 : b12 ∈ LinearMap.range (GradedLoc.map f (step2_comm f 1 2)) := by
        rw [he12]; exact congrArg (fun p ↦ p.2.2) h
      rcases h01 with ⟨a01, rfl⟩; rcases h02 with ⟨a02, rfl⟩; rcases h12 with ⟨a12, rfl⟩
      exact ⟨(a01, a02, a12), rfl⟩

/-- An isomorphism of `GradedP2Module`s given by mutual inverses induces an isomorphism of Čech
complexes. -/
def cechIsoOfInv {M N : GradedP2Module} (f : GradedP2Hom M N) (g : GradedP2Hom N M)
    (hfg : ∀ k x, f.map k (g.map k x) = x) (hgf : ∀ k x, g.map k (f.map k x) = x) :
    ThreeTermComplex.Iso (cechComplex M) (cechComplex N) :=
  let cf := cechMap f
  let cg := cechMap g
  have hloc : ∀ {P Q : GradedP2Module} {s : ℕ}
      {TP : ∀ k : ℤ, P.piece k →ₗ[ℂ] P.piece (k + s)}
      {TQ : ∀ k : ℤ, Q.piece k →ₗ[ℂ] Q.piece (k + s)}
      (u : GradedP2Hom P Q) (v : GradedP2Hom Q P)
      (hu : ∀ k x, u.map (k + s) (TP k x) = TQ k (u.map k x))
      (hv : ∀ k x, v.map (k + s) (TQ k x) = TP k (v.map k x))
      (hvu : ∀ k x, v.map k (u.map k x) = x)
      (x : GradedLoc P s TP), GradedLoc.map v hv (GradedLoc.map u hu x) = x := by
    intro P Q s TP TQ u v hu hv hvu x
    induction x using Quotient.ind with | _ p =>
    change GradedLoc.mk (T := TP) p.1 (v.map _ (u.map _ p.2)) = GradedLoc.mk (T := TP) p.1 p.2
    rw [hvu]
  { e0 := LinearEquiv.ofLinearMap cf.f0 cg.f0
      (LinearMap.ext fun ⟨a, b, c⟩ ↦
        Prod.ext (hloc g f _ _ hfg a) (Prod.ext (hloc g f _ _ hfg b) (hloc g f _ _ hfg c)))
      (LinearMap.ext fun ⟨a, b, c⟩ ↦
        Prod.ext (hloc f g _ _ hgf a) (Prod.ext (hloc f g _ _ hgf b) (hloc f g _ _ hgf c))),
    e1 := LinearEquiv.ofLinearMap cf.f1 cg.f1
      (LinearMap.ext fun ⟨a, b, c⟩ ↦
        Prod.ext (hloc g f _ _ hfg a) (Prod.ext (hloc g f _ _ hfg b) (hloc g f _ _ hfg c)))
      (LinearMap.ext fun ⟨a, b, c⟩ ↦
        Prod.ext (hloc f g _ _ hgf a) (Prod.ext (hloc f g _ _ hgf b) (hloc f g _ _ hgf c))),
    e2 := LinearEquiv.ofLinearMap cf.f2 cg.f2
      (LinearMap.ext fun a ↦ hloc g f (step3_comm g) (step3_comm f) hfg a)
      (LinearMap.ext fun a ↦ hloc f g (step3_comm f) (step3_comm g) hgf a),
    comm0 := cf.comm0_apply,
    comm1 := cf.comm1_apply }

private lemma finite_eulerChar_zero_of_subsingleton (C : ThreeTermComplex)
    (_ : Subsingleton C.H0) (_ : Subsingleton C.H1) (_ : Subsingleton C.H2) :
    C.IsFiniteCohomology ∧ C.eulerChar = 0 := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_⟩
  rw [ThreeTermComplex.eulerChar_def, Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  norm_num

/-- Finite-dimensional cohomology and Euler-characteristic additivity for a finite product of
`GradedP2Module`s indexed by a `Fintype`. -/
theorem cechComplex_pi_eulerChar {ι : Type} [Fintype ι] (M : ι → GradedP2Module)
    (hfin : ∀ i, (cechComplex (M i)).IsFiniteCohomology) :
    (cechComplex (gradedPi M)).IsFiniteCohomology ∧
      (cechComplex (gradedPi M)).eulerChar = ∑ i, (cechComplex (M i)).eulerChar := by
  classical
  suffices hsub : ∀ s : Finset ι,
      (cechComplex (gradedPi fun i : s ↦ M i.val)).IsFiniteCohomology ∧
      (cechComplex (gradedPi fun i : s ↦ M i.val)).eulerChar =
        ∑ i ∈ s, (cechComplex (M i)).eulerChar by
    let f : GradedP2Hom (gradedPi M) (gradedPi fun i : (Finset.univ : Finset ι) ↦ M i.val) :=
      { map := fun _ ↦
          { toFun := fun x i ↦ x i.val,
            map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl },
        map_act := fun _ _ _ ↦ rfl }
    let g : GradedP2Hom (gradedPi fun i : (Finset.univ : Finset ι) ↦ M i.val) (gradedPi M) :=
      { map := fun _ ↦
          { toFun := fun x i ↦ x ⟨i, Finset.mem_univ i⟩,
            map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl },
        map_act := fun _ _ _ ↦ rfl }
    let e := cechIsoOfInv f g (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    obtain ⟨hf, hchi⟩ := hsub Finset.univ
    exact ⟨e.isFiniteCohomology_iff.mpr hf, e.eulerChar_eq.trans hchi⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    have hsub0 : ∀ x : (cechComplex (gradedPi fun i : (∅ : Finset ι) ↦ M i.val)).H0, x = 0 := by
      rintro ⟨⟨a, b, c⟩, _⟩; apply Subtype.ext; apply Prod.ext
      · induction a using Quotient.ind with | _ p =>
        change GradedLoc.mk _ _ = GradedLoc.mk _ _
        rw [GradedLoc.mk_eq_iff]
        exact ⟨p.1, le_rfl, Nat.zero_le _, funext fun i ↦
            (Finset.notMem_empty i.val i.property).elim⟩
      · apply Prod.ext
        · induction b using Quotient.ind with | _ p =>
          change GradedLoc.mk _ _ = GradedLoc.mk _ _
          rw [GradedLoc.mk_eq_iff]
          exact ⟨p.1, le_rfl, Nat.zero_le _, funext fun i ↦
              (Finset.notMem_empty i.val i.property).elim⟩
        · induction c using Quotient.ind with | _ p =>
          change GradedLoc.mk _ _ = GradedLoc.mk _ _
          rw [GradedLoc.mk_eq_iff]
          exact ⟨p.1, le_rfl, Nat.zero_le _, funext fun i ↦
              (Finset.notMem_empty i.val i.property).elim⟩
    have hsub1 : ∀ x : (cechComplex (gradedPi fun i : (∅ : Finset ι) ↦ M i.val)).H1, x = 0 := by
      intro x; obtain ⟨⟨⟨a, b, c⟩, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]; refine ⟨0, ?_⟩
      rw [map_zero]; apply Prod.ext
      · induction a using Quotient.ind with | _ p =>
        change GradedLoc.mk _ _ = GradedLoc.mk _ _
        rw [GradedLoc.mk_eq_iff]
        exact ⟨p.1, Nat.zero_le _, le_rfl, funext fun i ↦
            (Finset.notMem_empty i.val i.property).elim⟩
      · apply Prod.ext
        · induction b using Quotient.ind with | _ p =>
          change GradedLoc.mk _ _ = GradedLoc.mk _ _
          rw [GradedLoc.mk_eq_iff]
          exact ⟨p.1, Nat.zero_le _, le_rfl, funext fun i ↦
              (Finset.notMem_empty i.val i.property).elim⟩
        · induction c using Quotient.ind with | _ p =>
          change GradedLoc.mk _ _ = GradedLoc.mk _ _
          rw [GradedLoc.mk_eq_iff]
          exact ⟨p.1, Nat.zero_le _, le_rfl, funext fun i ↦
              (Finset.notMem_empty i.val i.property).elim⟩
    have hsub2 : ∀ x : (cechComplex (gradedPi fun i : (∅ : Finset ι) ↦ M i.val)).H2, x = 0 := by
      intro x; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]; refine ⟨0, ?_⟩
      rw [map_zero]
      induction a using Quotient.ind with | _ p =>
      change GradedLoc.mk _ _ = GradedLoc.mk _ _
      rw [GradedLoc.mk_eq_iff]
      exact ⟨p.1, Nat.zero_le _, le_rfl, funext fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩
    have h0 := finite_eulerChar_zero_of_subsingleton
      (cechComplex (gradedPi fun i : (∅ : Finset ι) ↦ M i.val))
      ⟨fun x y ↦ (hsub0 x).trans (hsub0 y).symm⟩
      ⟨fun x y ↦ (hsub1 x).trans (hsub1 y).symm⟩
      ⟨fun x y ↦ (hsub2 x).trans (hsub2 y).symm⟩
    simpa [Finset.sum_empty] using h0
  | insert a s ha ih =>
    let f : GradedP2Hom (M a) (gradedPi fun i : (insert a s : Finset ι) ↦ M i.val) :=
      { map := fun k ↦
          { toFun := fun x i ↦
              if h : i.val = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) x h.symm else 0,
            map_add' := fun x y ↦ funext fun i ↦ by
              rcases i with ⟨j, hj⟩
              change (if h : j = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) (x + y) h.symm
                  else 0) =
                (if h : j = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) x h.symm else 0) +
                (if h : j = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) y h.symm else 0)
              by_cases h : j = a
              · subst h; simp
              · simp [h],
            map_smul' := fun c x ↦ funext fun i ↦ by
              rcases i with ⟨j, hj⟩
              change (if h : j = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) (c • x) h.symm
                  else 0) =
                c • (if h : j = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) x h.symm else 0)
              by_cases h : j = a
              · subst h; simp
              · simp [h] },
        map_act := fun j k x ↦ funext fun i ↦ by
          rcases i with ⟨l, hl⟩
          change (if h : l = a then
              Eq.rec (motive := fun c _ ↦ (M c).piece (k + 1)) ((M a).act j k x) h.symm else 0) =
            (M l).act j k (if h : l = a then
              Eq.rec (motive := fun c _ ↦ (M c).piece k) x h.symm else 0)
          by_cases h : l = a
          · subst h; simp
          · simp [h] }
    let g : GradedP2Hom (gradedPi fun i : (insert a s : Finset ι) ↦ M i.val)
        (gradedPi fun i : s ↦ M i.val) :=
      { map := fun _ ↦
          { toFun := fun x i ↦ x ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
            map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl },
        map_act := fun _ _ _ ↦ rfl }
    have hses : ThreeTermComplex.IsShortExact (cechMap f) (cechMap g) :=
      cechComplex_isShortExact f g
        (fun k x y hxy ↦ by
          have h := congr_fun hxy ⟨a, Finset.mem_insert_self a s⟩
          change (if ha' : a = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) x ha'.symm else 0)
            = (if ha' : a = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) y ha'.symm else 0)
            at h
          simpa using h)
        (fun k x ↦ funext fun i ↦ by
          have hne : i.val ≠ a := fun h ↦ ha (h ▸ i.property)
          change (if h : i.val = a then Eq.rec (motive := fun c _ ↦ (M c).piece k) x h.symm
            else 0) = 0
          simp [hne])
        (fun k y hy ↦ by
          refine ⟨y ⟨a, Finset.mem_insert_self a s⟩, funext fun i ↦ ?_⟩
          rcases i with ⟨j, hj⟩
          change (if h : j = a then
            Eq.rec (motive := fun c _ ↦ (M c).piece k) (y ⟨a, Finset.mem_insert_self a s⟩) h.symm
            else 0) = y ⟨j, hj⟩
          by_cases h : j = a
          · subst h; simp
          · have hi : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h
            have h0 := congr_fun hy ⟨j, hi⟩
            simp only [h, ↓reduceDIte]
            exact h0.symm)
        (fun j k c ↦ ⟨0, fun i ↦ if h : i.val ∈ s then (M i.val).castPiece (by omega)
            (c ⟨i.val, h⟩) else 0,
          funext fun i ↦ by
            change (if h : i.val ∈ s then (M i.val).castPiece (by omega) (c ⟨i.val, h⟩) else 0) =
              (M i.val).actPow j 0 k (c i)
            simp only [i.property, ↓reduceDIte, GradedP2Module.actPow_zero]⟩)
    have hBfin := ThreeTermComplex.isFiniteCohomology_mid hses (hfin a) ih.1
    refine ⟨hBfin, ?_⟩
    rw [ThreeTermComplex.eulerChar_ses hses (hfin a) hBfin ih.1, ih.2, Finset.sum_insert ha]

end Projectivization
