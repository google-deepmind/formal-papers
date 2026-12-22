module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Commuting Noncommutative Evaluation, Affine Automorphisms, and Coordinate Slices

This module extends multivariate polynomial algebra over `Mathlib.Algebra.MvPolynomial` and
`TauCeti.Algebra.MvPolynomial.Equiv` in three directions:

1. **Commuting noncommutative algebra evaluation (`MvPolynomial.aevalOfCommute`)**: given a
   commutative semiring `R`, a possibly noncommutative `R`-algebra `A`, and a pairwise commuting
   family `f : σ → A` (`∀ i j, Commute (f i) (f j)`), the subalgebra
   `Algebra.adjoin R (Set.range f)` is commutative (`Algebra.isMulCommutative_adjoin`), inducing a
   canonical `R`-algebra homomorphism `aevalOfCommute hf : MvPolynomial σ R →ₐ[R] A` sending
   `X i ↦ f i`. We prove its monomial and support-sum formulas via `Finset.noncommProd`, range
   identification, pairwise commutativity of evaluated polynomials, functoriality along `R`-algebra
   homomorphisms, uniqueness, agreement with `MvPolynomial.aeval` when `A` is commutative, and a
   concrete witness in `Matrix (Fin 2) (Fin 2) ℚ`.
2. **Coordinate affine variable automorphisms (`MvPolynomial.negVarsEquiv`,
   `MvPolynomial.affineVarEquiv`)**: over a commutative ring `R`, uniform variable negation
   `X j ↦ -X j` forms an involutive `R`-algebra automorphism `negVarsEquiv σ R` whose inverse is
   itself, and uniform affine changes of variables `X j ↦ (a : R) • X j + C b` (`a : Rˣ`, `b : R`)
   form `R`-algebra automorphisms `affineVarEquiv a b` with explicit inverse
   `affineVarEquiv a⁻¹ (-(a⁻¹ : R) * b)` and semidirect composition law.
3. **Coordinate specialization, lifting, and the irreducible vanishing-slice theorem
   (`MvPolynomial.coordSubst`, `MvPolynomial.coordLift`,
   `MvPolynomial.coordSubst_eq_zero_iff_X_sub_C_dvd`,
   `MvPolynomial.eq_C_mul_X_sub_C_of_irreducible_of_coordSubst_eq_zero`)**: for `j : Fin (d + 1)`
   and `a : R`, substituting `X j ↦ C a` while shifting the remaining coordinates along
   `j.succAbove` yields an `R`-algebra retraction `coordSubst j a` of the injective lifting map
   `coordLift j`. Identifying `coordSubst j a` with univariate evaluation via
   `MvPolynomial.finSuccEquiv'`, we prove over any commutative ring `R` that
   `coordSubst j a P = 0 ↔ (X j - C a) ∣ P`, deduce over any field `K` that every irreducible
   polynomial vanishing on `X j = a` is a nonzero scalar multiple of `X j - C a`, and record
   non-vacuity and sharpness witnesses in `MvPolynomial (Fin 2) ℂ`.

## Main declarations

* `MvPolynomial.aevalOfCommute`, `MvPolynomial.aevalOfCommute_X`, `MvPolynomial.aevalOfCommute_C`,
  `MvPolynomial.aevalOfCommute_monomial`, `MvPolynomial.aevalOfCommute_eq_sum`,
  `MvPolynomial.range_aevalOfCommute`, `MvPolynomial.commute_aevalOfCommute`,
  `MvPolynomial.algHom_comp_aevalOfCommute`, `MvPolynomial.commute_algHom_X`,
  `MvPolynomial.aevalOfCommute_unique`, `MvPolynomial.aevalOfCommute_comp_X`,
  `MvPolynomial.aevalOfCommute_eq_aeval`: commuting noncommutative algebra evaluation.
* `MvPolynomial.negVarsEquiv`, `MvPolynomial.negVarsEquiv_symm`, `MvPolynomial.negVarsEquiv_X`,
  `MvPolynomial.negVarsEquiv_C`, `MvPolynomial.negVarsEquiv_monomial`,
  `MvPolynomial.affineVarEquiv`, `MvPolynomial.affineVarEquiv_X`,
  `MvPolynomial.affineVarEquiv_C`, `MvPolynomial.affineVarEquiv_symm`,
  `MvPolynomial.affineVarEquiv_trans`: uniform negation and affine variable automorphisms.
* `MvPolynomial.coordSubst`, `MvPolynomial.coordLift`, `MvPolynomial.coordSubst_comp_coordLift`,
  `MvPolynomial.coordLift_injective`, `MvPolynomial.eval_coordSubst`, `MvPolynomial.eval_coordLift`,
  `MvPolynomial.not_isUnit_X_sub_C`, `MvPolynomial.coordSubst_eq_zero_iff_X_sub_C_dvd`,
  `MvPolynomial.irreducible_X_sub_C`,
  `MvPolynomial.eq_C_mul_X_sub_C_of_irreducible_of_coordSubst_eq_zero`,
  `MvPolynomial.irreducible_and_coordSubst_eq_zero_iff`: coordinate slicing and vanishing-slice
  characterization.
* `MvPolynomial.exists_not_commute_matrix_fin_two_rat`,
  `MvPolynomial.aevalOfCommute_matrix_fin_two_rat_witness`,
  `MvPolynomial.irreducible_vanishing_slice_complex_witness`,
  `MvPolynomial.reducible_vanishing_slice_complex_witness`: noncommutative and sharpness witnesses.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Commuting noncommutative algebra evaluation -/

section CommutingEval

variable {σ R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

open scoped IsMulCommutative in
/-- Evaluation of multivariate polynomials at a pairwise commuting family `f : σ → A` inside a
possibly noncommutative `R`-algebra `A`, factored through the commutative subalgebra
`Algebra.adjoin R (Set.range f)`. -/
noncomputable def aevalOfCommute {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) :
    MvPolynomial σ R →ₐ[R] A :=
  have : IsMulCommutative (Algebra.adjoin R (Set.range f)) :=
    Algebra.isMulCommutative_adjoin R fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ _ ↦ hi ▸ hj ▸ hf i j
  (Algebra.adjoin R (Set.range f)).val.comp
    (aeval fun i ↦ (⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin R (Set.range f)))

open scoped IsMulCommutative in
/-- Explicit factorization of `MvPolynomial.aevalOfCommute` through the commutative subalgebra
`Algebra.adjoin R (Set.range f)`. -/
theorem aevalOfCommute_def {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) :
    aevalOfCommute (R := R) hf =
      have : IsMulCommutative (Algebra.adjoin R (Set.range f)) :=
        Algebra.isMulCommutative_adjoin R fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ _ ↦ hi ▸ hj ▸ hf i j
      (Algebra.adjoin R (Set.range f)).val.comp
        (aeval fun i ↦ (⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin R (Set.range f))) :=
  rfl

@[simp]
theorem aevalOfCommute_X {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) (i : σ) :
    aevalOfCommute (R := R) hf (X i) = f i := by
  simp [aevalOfCommute]

theorem aevalOfCommute_C {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) (r : R) :
    aevalOfCommute (R := R) hf (C r) = algebraMap R A r :=
  algHom_C _ _

/-- Every value of `aevalOfCommute hf` lies in `Algebra.adjoin R (Set.range f)`. -/
theorem aevalOfCommute_mem_adjoin {f : σ → A} (hf : ∀ i j, Commute (f i) (f j))
    (p : MvPolynomial σ R) : aevalOfCommute (R := R) hf p ∈ Algebra.adjoin R (Set.range f) := by
  rw [aevalOfCommute]
  exact Subtype.coe_prop _

/-- The range of `aevalOfCommute hf` is precisely `Algebra.adjoin R (Set.range f)`. -/
theorem range_aevalOfCommute {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) :
    (aevalOfCommute (R := R) hf).range = Algebra.adjoin R (Set.range f) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact aevalOfCommute_mem_adjoin hf p
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aevalOfCommute_X hf i⟩

/-- Evaluation of a monomial `monomial d r` under `aevalOfCommute hf` as a scalar multiple of the
noncommutative product over `d.support`. -/
theorem aevalOfCommute_monomial {f : σ → A} (hf : ∀ i j, Commute (f i) (f j))
    (d : σ →₀ ℕ) (r : R) :
    aevalOfCommute (R := R) hf (monomial d r) =
      algebraMap R A r *
        d.support.noncommProd (fun i ↦ f i ^ d i)
          (fun i _ j _ _ ↦ (hf i j).pow_pow (d i) (d j)) := by
  open scoped IsMulCommutative in
  have : IsMulCommutative (Algebra.adjoin R (Set.range f)) :=
    Algebra.isMulCommutative_adjoin R fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ _ ↦ hi ▸ hj ▸ hf i j
  let g : σ → Algebra.adjoin R (Set.range f) := fun i ↦ ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hprod :
      ((d.prod fun i k ↦ g i ^ k : Algebra.adjoin R (Set.range f)) : A) =
        d.support.noncommProd (fun i ↦ f i ^ d i)
          (fun i _ j _ _ ↦ (hf i j).pow_pow (d i) (d j)) := by
    have hcomm : (d.support : Set σ).Pairwise (Function.onFun Commute fun i ↦ g i ^ d i) :=
      fun _ _ _ _ _ ↦ Commute.all _ _
    rw [Finsupp.prod, ← Finset.noncommProd_eq_prod (s := d.support) (f := fun i ↦ g i ^ d i)]
    simpa [g] using
      Finset.map_noncommProd d.support (fun i ↦ g i ^ d i) hcomm
        (Algebra.adjoin R (Set.range f)).val.toMonoidHom
  simpa [aevalOfCommute, aeval_monomial, g] using congrArg (algebraMap R A r * ·) hprod

/-- Expansion of `aevalOfCommute hf p` as a sum over `p.support`. -/
theorem aevalOfCommute_eq_sum {f : σ → A} (hf : ∀ i j, Commute (f i) (f j))
    (p : MvPolynomial σ R) :
    aevalOfCommute (R := R) hf p =
      ∑ d ∈ p.support, algebraMap R A (p.coeff d) *
        d.support.noncommProd (fun i ↦ f i ^ d i)
          (fun i _ j _ _ ↦ (hf i j).pow_pow (d i) (d j)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ aevalOfCommute_monomial hf d (p.coeff d)

/-- Any two images of `aevalOfCommute hf` commute in `A`. -/
theorem commute_aevalOfCommute {f : σ → A} (hf : ∀ i j, Commute (f i) (f j))
    (p q : MvPolynomial σ R) :
    Commute (aevalOfCommute (R := R) hf p) (aevalOfCommute (R := R) hf q) :=
  (Commute.all p q).map (aevalOfCommute (R := R) hf)

/-- An element of `A` that commutes with every `f i` commutes with every polynomial evaluation
`aevalOfCommute hf p`. -/
theorem commute_aevalOfCommute_of_forall {f : σ → A} (hf : ∀ i j, Commute (f i) (f j))
    {a : A} (ha : ∀ i, Commute a (f i)) (p : MvPolynomial σ R) :
    Commute a (aevalOfCommute (R := R) hf p) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (aevalOfCommute_mem_adjoin hf p)
    fun _ ⟨i, hi⟩ ↦ hi ▸ ha i

/-- Postcomposing `aevalOfCommute hf` with an `R`-algebra homomorphism `φ : A →ₐ[R] B` yields
`aevalOfCommute` at the commuting family `φ ∘ f`. -/
theorem algHom_comp_aevalOfCommute {B : Type*} [Semiring B] [Algebra R B]
    (φ : A →ₐ[R] B) {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) :
    φ.comp (aevalOfCommute (R := R) hf) =
      aevalOfCommute (R := R) (f := φ ∘ f) (fun i j ↦ (hf i j).map φ) := by
  ext i
  simp

/-- Pointwise form of `MvPolynomial.algHom_comp_aevalOfCommute`. -/
theorem algHom_comp_aevalOfCommute_apply {B : Type*} [Semiring B] [Algebra R B]
    (φ : A →ₐ[R] B) {f : σ → A} (hf : ∀ i j, Commute (f i) (f j)) (p : MvPolynomial σ R) :
    φ (aevalOfCommute (R := R) hf p) =
      aevalOfCommute (R := R) (f := φ ∘ f) (fun i j ↦ (hf i j).map φ) p :=
  DFunLike.congr_fun (algHom_comp_aevalOfCommute φ hf) p

/-- Images of indeterminates under any `R`-algebra homomorphism `φ : MvPolynomial σ R →ₐ[R] A`
commute pairwise. -/
theorem commute_algHom_X (φ : MvPolynomial σ R →ₐ[R] A) (i j : σ) :
    Commute (φ (X i)) (φ (X j)) :=
  (Commute.all (X i) (X j)).map φ

/-- Uniqueness of `aevalOfCommute`: every `R`-algebra homomorphism sending `X i ↦ f i` equals
`aevalOfCommute hf`. -/
theorem aevalOfCommute_unique {φ : MvPolynomial σ R →ₐ[R] A} {f : σ → A}
    (hf : ∀ i j, Commute (f i) (f j)) (hφ : ∀ i, φ (X i) = f i) :
    φ = aevalOfCommute (R := R) hf := by
  ext i
  rw [hφ i, aevalOfCommute_X]

/-- Every `R`-algebra homomorphism out of `MvPolynomial σ R` into a possibly noncommutative
`R`-algebra `A` is `aevalOfCommute` at the commuting family `fun i ↦ φ (X i)`. -/
theorem aevalOfCommute_comp_X (φ : MvPolynomial σ R →ₐ[R] A) :
    aevalOfCommute (R := R) (commute_algHom_X φ) = φ :=
  (aevalOfCommute_unique (commute_algHom_X φ) fun _ ↦ rfl).symm

/-- When the target algebra `A` is commutative, `aevalOfCommute` coincides with
`MvPolynomial.aeval`. -/
theorem aevalOfCommute_eq_aeval {B : Type*} [CommSemiring B] [Algebra R B]
    {f : σ → B} (hf : ∀ i j, Commute (f i) (f j) := fun _ _ ↦ Commute.all _ _) :
    aevalOfCommute (R := R) hf = aeval f := by
  ext i
  simp

end CommutingEval

/-! ### 2. Coordinate affine variable automorphisms -/

section AffineVarEquiv

variable {σ R : Type*} [CommRing R]

variable (σ R) in
/-- The involutive `R`-algebra automorphism of `MvPolynomial σ R` negating every variable,
`X j ↦ -X j`. -/
noncomputable def negVarsEquiv : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun j ↦ -X j) (aeval fun j ↦ -X j)
    (algHom_ext fun j ↦ by simp) (algHom_ext fun j ↦ by simp)

variable (σ R) in
/-- Explicit formula for the underlying `R`-algebra homomorphism of `MvPolynomial.negVarsEquiv`. -/
theorem negVarsEquiv_def :
    (negVarsEquiv σ R : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) = aeval fun j ↦ -X j :=
  rfl

@[simp]
theorem negVarsEquiv_symm : (negVarsEquiv σ R).symm = negVarsEquiv σ R :=
  rfl

@[simp]
theorem negVarsEquiv_X (j : σ) : negVarsEquiv σ R (X j) = -X j :=
  aeval_X _ j

@[simp]
theorem negVarsEquiv_C (r : R) : negVarsEquiv σ R (C r) = C r :=
  aeval_C _ r

/-- Negating variables multiplies each monomial `monomial d r` by `(-1) ^ d.degree`. -/
@[simp]
theorem negVarsEquiv_monomial (d : σ →₀ ℕ) (r : R) :
    negVarsEquiv σ R (monomial d r) = monomial d ((-1 : R) ^ d.degree * r) := by
  change aeval (fun j ↦ (-X j : MvPolynomial σ R)) (monomial d r) = _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hprod : (∏ i ∈ d.support, (-X i : MvPolynomial σ R) ^ d i) =
      C ((-1 : R) ^ d.degree) * ∏ i ∈ d.support, X i ^ d i := by
    have hneg : ∀ i : σ, (-X i : MvPolynomial σ R) ^ d i = C ((-1 : R) ^ d i) * X i ^ d i := by
      intro i
      rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
    rw [Finset.prod_congr rfl fun i _ ↦ hneg i, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, monomial_eq, Finsupp.prod, map_mul]
  ring

/-- `negVarsEquiv σ R` is involutive. -/
theorem negVarsEquiv_involutive : Function.Involutive (negVarsEquiv σ R) :=
  (negVarsEquiv σ R).symm_apply_apply

@[simp]
theorem negVarsEquiv_apply_apply (p : MvPolynomial σ R) :
    negVarsEquiv σ R (negVarsEquiv σ R p) = p :=
  negVarsEquiv_involutive p

@[simp]
theorem coeff_negVarsEquiv (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (negVarsEquiv σ R p).coeff d = (-1 : R) ^ d.degree * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    classical
    rw [negVarsEquiv_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    simp [hp, hq, mul_add]

/-- Evaluating `negVarsEquiv σ R p` in any commutative `R`-algebra at `x` equals evaluating `p` at
`-x`. -/
theorem aeval_negVarsEquiv {S : Type*} [CommRing S] [Algebra R S] (x : σ → S)
    (p : MvPolynomial σ R) : aeval x (negVarsEquiv σ R p) = aeval (-x) p := by
  have h : (aeval x).comp (negVarsEquiv σ R).toAlgHom = aeval (-x) :=
    algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun h p

@[simp]
theorem eval_negVarsEquiv (x : σ → R) (p : MvPolynomial σ R) :
    eval x (negVarsEquiv σ R p) = eval (-x) p :=
  aeval_negVarsEquiv x p

/-- The uniform affine variable `R`-algebra automorphism of `MvPolynomial σ R` sending each
indeterminate `X j` to `(a : R) • X j + C b`, with inverse
`affineVarEquiv a⁻¹ (-(a⁻¹ : R) * b)`. -/
noncomputable def affineVarEquiv (a : Rˣ) (b : R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ (a : R) • X j + C b)
    (aeval fun j ↦ (↑a⁻¹ : R) • X j + C (-(↑a⁻¹ : R) * b))
    (algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, aeval_X, aeval_C, algebraMap_eq,
        smul_add, smul_smul, Units.inv_mul, one_smul, smul_eq_C_mul, ← map_mul, add_assoc,
        ← map_add]
      have h0 : (↑a⁻¹ : R) * b + -(↑a⁻¹ : R) * b = 0 := by ring
      rw [h0, map_zero, add_zero]
      rfl)
    (algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, aeval_X, aeval_C, algebraMap_eq,
        smul_add, smul_smul, Units.mul_inv, one_smul, smul_eq_C_mul, ← map_mul, add_assoc,
        ← map_add]
      have h0 : (a : R) * (-(↑a⁻¹ : R) * b) + b = 0 := by
        calc
          (a : R) * (-(↑a⁻¹ : R) * b) + b = -((a : R) * (↑a⁻¹ : R)) * b + b := by ring
          _ = 0 := by rw [Units.mul_inv]; ring
      rw [h0, map_zero, add_zero]
      rfl)

/-- Explicit formula for the underlying `R`-algebra homomorphism of
`MvPolynomial.affineVarEquiv`. -/
theorem affineVarEquiv_def (a : Rˣ) (b : R) :
    (affineVarEquiv (σ := σ) a b : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) =
      aeval fun j ↦ (a : R) • X j + C b :=
  rfl

@[simp]
theorem affineVarEquiv_X (a : Rˣ) (b : R) (j : σ) :
    affineVarEquiv a b (X j) = (a : R) • X j + C b :=
  aeval_X _ j

@[simp]
theorem affineVarEquiv_C (a : Rˣ) (b r : R) :
    affineVarEquiv (σ := σ) a b (C r) = C r :=
  aeval_C _ r

/-- Explicit formula for the inverse of `MvPolynomial.affineVarEquiv`. -/
@[simp]
theorem affineVarEquiv_symm (a : Rˣ) (b : R) :
    (affineVarEquiv (σ := σ) a b).symm = affineVarEquiv a⁻¹ (-(↑a⁻¹ : R) * b) := by
  refine AlgEquiv.ext fun p ↦ ?_
  have h : (affineVarEquiv (σ := σ) a b).symm.toAlgHom =
      (affineVarEquiv (σ := σ) a⁻¹ (-(↑a⁻¹ : R) * b)).toAlgHom :=
    algHom_ext fun j ↦ by simp [affineVarEquiv]
  exact DFunLike.congr_fun h p

@[simp]
theorem affineVarEquiv_one_zero :
    affineVarEquiv (σ := σ) (1 : Rˣ) (0 : R) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun p ↦ ?_
  have h : (affineVarEquiv (σ := σ) (1 : Rˣ) (0 : R)).toAlgHom = AlgHom.id R _ :=
    algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun h p

/-- Composition law for uniform affine variable automorphisms. -/
theorem affineVarEquiv_trans (a₁ a₂ : Rˣ) (b₁ b₂ : R) :
    (affineVarEquiv (σ := σ) a₁ b₁).trans (affineVarEquiv a₂ b₂) =
      affineVarEquiv (a₁ * a₂) ((a₁ : R) * b₂ + b₁) := by
  refine AlgEquiv.ext fun p ↦ ?_
  have h : ((affineVarEquiv (σ := σ) a₁ b₁).trans (affineVarEquiv a₂ b₂)).toAlgHom =
      (affineVarEquiv (σ := σ) (a₁ * a₂) ((a₁ : R) * b₂ + b₁)).toAlgHom :=
    algHom_ext fun j ↦ by
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, affineVarEquiv_X,
        map_add, map_smul, affineVarEquiv_X, affineVarEquiv_C, affineVarEquiv_X, smul_add,
        smul_smul, Units.val_mul, smul_eq_C_mul, smul_eq_C_mul, ← map_mul, add_assoc, ← map_add]
  exact DFunLike.congr_fun h p

/-- Uniform variable negation is the affine automorphism with scale `-1` and shift `0`. -/
theorem negVarsEquiv_eq_affineVarEquiv :
    negVarsEquiv σ R = affineVarEquiv (-1 : Rˣ) (0 : R) := by
  refine AlgEquiv.ext fun p ↦ ?_
  have h : (negVarsEquiv σ R).toAlgHom = (affineVarEquiv (σ := σ) (-1 : Rˣ) (0 : R)).toAlgHom :=
    algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun h p

/-- Evaluating `affineVarEquiv a b p` in any commutative `R`-algebra at `x` equals evaluating `p`
at `fun j ↦ (a : R) • x j + algebraMap R S b`. -/
theorem aeval_affineVarEquiv {S : Type*} [CommRing S] [Algebra R S] (a : Rˣ) (b : R)
    (x : σ → S) (p : MvPolynomial σ R) :
    aeval x (affineVarEquiv a b p) = aeval (fun j ↦ (a : R) • x j + algebraMap R S b) p := by
  have h : (aeval x).comp (affineVarEquiv a b).toAlgHom =
      aeval (fun j ↦ (a : R) • x j + algebraMap R S b) :=
    algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun h p

@[simp]
theorem eval_affineVarEquiv (a : Rˣ) (b : R) (x : σ → R) (p : MvPolynomial σ R) :
    eval x (affineVarEquiv a b p) = eval (fun j ↦ (a : R) * x j + b) p := by
  simpa using aeval_affineVarEquiv a b x p

end AffineVarEquiv

/-! ### 3. Coordinate specialization, lifting, and the irreducible vanishing-slice theorem -/

section CoordSubstSemiring

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Coordinate specialization `MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R`
substituting `X j ↦ C a` and `X (j.succAbove i) ↦ X i`. -/
noncomputable def coordSubst (j : Fin (d + 1)) (a : R) :
    MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R :=
  aeval (j.insertNth (C a) X)

/-- Explicit definition of `MvPolynomial.coordSubst` as `aeval (j.insertNth (C a) X)`. -/
theorem coordSubst_def (j : Fin (d + 1)) (a : R) :
    coordSubst j a = aeval (j.insertNth (C a) X) :=
  rfl

/-- Coordinate lifting `MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin (d + 1)) R` renaming
`X i ↦ X (j.succAbove i)` so as to omit coordinate `j`. -/
noncomputable def coordLift (j : Fin (d + 1)) :
    MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin (d + 1)) R :=
  rename j.succAbove

/-- Explicit definition of `MvPolynomial.coordLift` as `rename j.succAbove`. -/
theorem coordLift_def (j : Fin (d + 1)) :
    coordLift (R := R) j = rename j.succAbove :=
  rfl

@[simp]
theorem coordSubst_X_self (j : Fin (d + 1)) (a : R) :
    coordSubst j a (X j) = C a := by
  simp [coordSubst]

@[simp]
theorem coordSubst_X_succAbove (j : Fin (d + 1)) (a : R) (i : Fin d) :
    coordSubst j a (X (j.succAbove i)) = X i := by
  simp [coordSubst]

theorem coordSubst_C (j : Fin (d + 1)) (a r : R) :
    coordSubst j a (C r) = C r :=
  algHom_C _ _

@[simp]
theorem coordLift_X (j : Fin (d + 1)) (i : Fin d) :
    coordLift (R := R) j (X i) = X (j.succAbove i) :=
  rename_X j.succAbove i

theorem coordLift_C (j : Fin (d + 1)) (r : R) :
    coordLift (R := R) j (C r) = C r :=
  algHom_C _ _

@[simp]
theorem coordSubst_comp_coordLift (j : Fin (d + 1)) (a : R) :
    (coordSubst j a).comp (coordLift j) = AlgHom.id R (MvPolynomial (Fin d) R) := by
  ext i
  simp

@[simp]
theorem coordSubst_coordLift (j : Fin (d + 1)) (a : R) (q : MvPolynomial (Fin d) R) :
    coordSubst j a (coordLift j q) = q :=
  DFunLike.congr_fun (coordSubst_comp_coordLift j a) q

/-- Coordinate lifting is injective over every commutative semiring. -/
theorem coordLift_injective (j : Fin (d + 1)) :
    Function.Injective (coordLift (R := R) j) :=
  rename_injective j.succAbove Fin.succAbove_right_injective

/-- Coordinate specialization is surjective over every commutative semiring. -/
theorem coordSubst_surjective (j : Fin (d + 1)) (a : R) :
    Function.Surjective (coordSubst j a) :=
  Function.RightInverse.surjective (coordSubst_coordLift j a)

/-- Evaluating `coordSubst j a P` in any commutative `R`-algebra at `x` equals evaluating `P` at
`j.insertNth (algebraMap R S a) x`. -/
theorem aeval_coordSubst {S : Type*} [CommSemiring S] [Algebra R S] (j : Fin (d + 1)) (a : R)
    (x : Fin d → S) (P : MvPolynomial (Fin (d + 1)) R) :
    aeval x (coordSubst j a P) = aeval (j.insertNth (algebraMap R S a) x) P := by
  have h : (aeval (R := R) x).comp (coordSubst j a) = aeval (j.insertNth (algebraMap R S a) x) := by
    refine algHom_ext fun k ↦ ?_
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove j k <;> simp
  exact DFunLike.congr_fun h P

@[simp]
theorem eval_coordSubst (j : Fin (d + 1)) (a : R) (x : Fin d → R)
    (P : MvPolynomial (Fin (d + 1)) R) :
    eval x (coordSubst j a P) = eval (j.insertNth a x) P := by
  simpa using aeval_coordSubst j a x P

/-- Evaluating `coordLift j q` in any commutative `R`-algebra at `x` equals evaluating `q` at
`x ∘ j.succAbove`. -/
theorem aeval_coordLift {S : Type*} [CommSemiring S] [Algebra R S] (j : Fin (d + 1))
    (x : Fin (d + 1) → S) (q : MvPolynomial (Fin d) R) :
    aeval x (coordLift j q) = aeval (x ∘ j.succAbove) q := by
  have h : (aeval (R := R) x).comp (coordLift j) = aeval (x ∘ j.succAbove) := by
    ext i
    simp
  exact DFunLike.congr_fun h q

@[simp]
theorem eval_coordLift (j : Fin (d + 1)) (x : Fin (d + 1) → R) (q : MvPolynomial (Fin d) R) :
    eval x (coordLift j q) = eval (x ∘ j.succAbove) q :=
  aeval_coordLift j x q

/-- Under `MvPolynomial.finSuccEquiv' R j`, coordinate specialization `coordSubst j a` corresponds
to univariate polynomial evaluation at `C a`. -/
theorem coordSubst_eq_polynomial_eval_finSuccEquiv' (j : Fin (d + 1)) (a : R)
    (P : MvPolynomial (Fin (d + 1)) R) :
    coordSubst j a P = Polynomial.eval (C a) (finSuccEquiv' R j P) :=
  (polynomial_eval_finSuccEquiv' j (C a) P).symm

/-- Under `MvPolynomial.finSuccEquiv' R j`, lifted polynomials become univariate constants. -/
@[simp]
theorem finSuccEquiv'_coordLift (j : Fin (d + 1)) (q : MvPolynomial (Fin d) R) :
    finSuccEquiv' R j (coordLift j q) = Polynomial.C q :=
  finSuccEquiv'_rename_succAbove j q

end CoordSubstSemiring

section CoordSubstCommRing

variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring, a linear coordinate factor `X j - C a` is not a unit. -/
theorem not_isUnit_X_sub_C {σ : Type*} [Nontrivial R] (j : σ) (a : R) :
    ¬ IsUnit (X j - C a : MvPolynomial σ R) := by
  intro hu
  have h0 : eval (fun _ ↦ a) (X j - C a) = 0 := by simp
  exact (hu.map (eval (fun _ ↦ a))).ne_zero h0

/-- Over any commutative ring `R`, a polynomial `P` vanishes on the coordinate hyperplane `X j = a`
if and only if `X j - C a` divides `P`. -/
theorem coordSubst_eq_zero_iff_X_sub_C_dvd {d : ℕ} (j : Fin (d + 1)) (a : R)
    (P : MvPolynomial (Fin (d + 1)) R) :
    coordSubst j a P = 0 ↔ (X j - C a) ∣ P := by
  rw [coordSubst_eq_polynomial_eval_finSuccEquiv', ← Polynomial.IsRoot.def,
    ← Polynomial.dvd_iff_isRoot]
  have hX : finSuccEquiv' R j (X j - C a) = Polynomial.X - Polynomial.C (C a) := by
    simp
  rw [← hX]
  exact map_dvd_iff (finSuccEquiv' R j)

end CoordSubstCommRing

section CoordSubstField

variable {K : Type*} [Field K]

/-- Over any field `K`, every linear coordinate factor `X j - C a` is irreducible. -/
theorem irreducible_X_sub_C {σ : Type*} (j : σ) (a : K) :
    Irreducible (X j - C a : MvPolynomial σ K) := by
  have hdeg : (X j - C a : MvPolynomial σ K).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_sub _ _).trans ?_
      simp [totalDegree_X]
    · have hcoeff : (X j - C a : MvPolynomial σ K).coeff (Finsupp.single j 1) = 1 := by
        classical
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_C]
        simp
      have hmem : Finsupp.single j 1 ∈ (X j - C a : MvPolynomial σ K).support := by
        rw [mem_support_iff, hcoeff]
        exact one_ne_zero
      simpa using le_totalDegree hmem
  refine ⟨not_isUnit_X_sub_C j a, fun p q hpq ↦ ?_⟩
  have hne : (X j - C a : MvPolynomial σ K) ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hdeg
    exact zero_ne_one hdeg
  have hp : p ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, zero_mul])
  have hq : q ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, mul_zero])
  have hsum : p.totalDegree + q.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain hp hq, ← hpq, hdeg]
  have hunit {r : MvPolynomial σ K} (hr : r ≠ 0) (hr0 : r.totalDegree = 0) : IsUnit r := by
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hr ?_, hr0⟩
    rw [totalDegree_eq_zero_iff_eq_C.mp hr0, h0, C_0]
  have hcases : p.totalDegree = 0 ∨ q.totalDegree = 0 := by omega
  exact hcases.imp (hunit hp) (hunit hq)

/-- **Irreducible vanishing-slice theorem**: over a field `K`, if an irreducible polynomial
`P ∈ MvPolynomial (Fin (d + 1)) K` vanishes identically upon substituting `X j = a`, then `P` is a
nonzero constant multiple of `X j - C a`. -/
theorem eq_C_mul_X_sub_C_of_irreducible_of_coordSubst_eq_zero {d : ℕ}
    {P : MvPolynomial (Fin (d + 1)) K} (hP : Irreducible P) {j : Fin (d + 1)} {a : K}
    (hsub : coordSubst j a P = 0) :
    ∃ c : K, c ≠ 0 ∧ P = C c * (X j - C a) := by
  obtain ⟨Q, hQ⟩ := (coordSubst_eq_zero_iff_X_sub_C_dvd j a P).mp hsub
  have huQ : IsUnit Q := (hP.isUnit_or_isUnit hQ).resolve_left (not_isUnit_X_sub_C j a)
  obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp huQ
  exact ⟨c, hc.ne_zero, by rw [hQ, mul_comm]⟩

/-- Characterization of irreducible polynomials vanishing on the coordinate hyperplane `X j = a`
over a field `K`. -/
theorem irreducible_and_coordSubst_eq_zero_iff {d : ℕ}
    {P : MvPolynomial (Fin (d + 1)) K} {j : Fin (d + 1)} {a : K} :
    Irreducible P ∧ coordSubst j a P = 0 ↔ ∃ c : K, c ≠ 0 ∧ P = C c * (X j - C a) := by
  refine ⟨fun ⟨hP, hsub⟩ ↦ eq_C_mul_X_sub_C_of_irreducible_of_coordSubst_eq_zero hP hsub, ?_⟩
  rintro ⟨c, hc, rfl⟩
  refine ⟨?_, by simp⟩
  have huc : IsUnit (C c : MvPolynomial (Fin (d + 1)) K) :=
    (isUnit_iff_ne_zero.mpr hc).map C
  exact (Associated.irreducible_iff ⟨huc.unit, by simp [mul_comm]⟩).mp (irreducible_X_sub_C j a)

end CoordSubstField

/-! ### 4. Concrete noncommutative and vanishing-slice witnesses -/

section Witnesses

/-- Witness that `Matrix (Fin 2) (Fin 2) ℚ` is genuinely noncommutative. -/
theorem exists_not_commute_matrix_fin_two_rat :
    ∃ M N : Matrix (Fin 2) (Fin 2) ℚ, M * N ≠ N * M := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else 0
  let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨M, N, fun h ↦ ?_⟩
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0) h
  simp [M, N, Matrix.mul_apply] at h00

/-- Concrete evaluation witness for `MvPolynomial.aevalOfCommute` on two commuting upper-triangular
`2 × 2` rational matrices inside the noncommutative algebra `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem aevalOfCommute_matrix_fin_two_rat_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = j then 2 else if i = 0 ∧ j = 1 then 3 else 0
    let f : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun k ↦ if k = 0 then A else B
    ∃ hf : ∀ i j, Commute (f i) (f j),
      aevalOfCommute (R := ℚ) hf (X 0 * X 1 + C (2 : ℚ)) =
        Matrix.of fun i j ↦ if i = j then 4 else if i = 0 ∧ j = 1 then 5 else 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = j then 2 else if i = 0 ∧ j = 1 then 3 else 0
  let f : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun k ↦ if k = 0 then A else B
  have hAB : Commute A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hf : ∀ i j, Commute (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact hAB
    · exact hAB.symm
    · exact Commute.refl _
  refine ⟨hf, ?_⟩
  simp only [map_add, map_mul, aevalOfCommute_X, aevalOfCommute_C]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f, A, B, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, Fin.sum_univ_two]

/-- Non-vacuity witness on `Fin 2` over `ℂ`: for any `a : ℂ`, `X 0 - C a` is irreducible and
vanishes under `coordSubst 0 a`. -/
theorem irreducible_vanishing_slice_complex_witness (a : ℂ) :
    Irreducible (X (0 : Fin 2) - C a : MvPolynomial (Fin 2) ℂ) ∧
      coordSubst (0 : Fin 2) a (X (0 : Fin 2) - C a) = 0 :=
  ⟨irreducible_X_sub_C 0 a, by simp⟩

/-- Sharpness witness on `Fin 2` over `ℂ`: the reducible polynomial
`(X 0 - C a) * (X 1 - C b)` vanishes under `coordSubst 0 a`, is not irreducible, and is not a
nonzero scalar multiple of `X 0 - C a`. -/
theorem reducible_vanishing_slice_complex_witness (a b : ℂ) :
    let P : MvPolynomial (Fin 2) ℂ := (X 0 - C a) * (X 1 - C b)
    coordSubst (0 : Fin 2) a P = 0 ∧
      ¬ Irreducible P ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧ P = C c * (X 0 - C a) := by
  intro P
  refine ⟨by simp [P], ?_, ?_⟩
  · intro hIrr
    rcases hIrr.isUnit_or_isUnit (rfl : P = (X 0 - C a) * (X 1 - C b)) with h0 | h1
    · exact not_isUnit_X_sub_C (0 : Fin 2) a h0
    · exact not_isUnit_X_sub_C (1 : Fin 2) b h1
  · rintro ⟨c, -, hEq⟩
    have hX0 : (X (0 : Fin 2) - C a : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (irreducible_X_sub_C (0 : Fin 2) a).ne_zero
    have hmul : (X (0 : Fin 2) - C a) * (X (1 : Fin 2) - C b) =
        (X (0 : Fin 2) - C a) * C c := by
      simpa [P, mul_comm] using hEq
    have h1 : (X (1 : Fin 2) - C b : MvPolynomial (Fin 2) ℂ) = C c :=
      mul_left_cancel₀ hX0 hmul
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin 2) ℂ ↦ Q.coeff (Finsupp.single 1 1)) h1
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_C, coeff_C] at hcoeff
    simp at hcoeff

end Witnesses

end MvPolynomial
