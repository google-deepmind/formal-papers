module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Data.Finsupp.Pointwise

/-!
# Multivariate Laurent Polynomial Algebra and the Antisymmetrizer

This module develops basic algebra and evaluation morphisms on the multivariate Laurent polynomial
ring `AddMonoidAlgebra R (Fin n →₀ ℤ)` together with the symmetric-group antisymmetrizer operator
`antisymmetrizer : AddMonoidAlgebra R (Fin n →₀ ℤ) →ₗ[R] AddMonoidAlgebra R (Fin n →₀ ℤ)`.

## Main declarations

- `TauCeti.laurentVar`: integer powers `X_i ^ k` (`k : ℤ`) of the `i`-th Laurent variable.
- `TauCeti.laurentVarUnit`: `X_i` bundled as a unit in `(AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ`.
- `TauCeti.toLaurentAlgHom`: canonical `R`-algebra embedding of `MvPolynomial (Fin n) R` into
  `AddMonoidAlgebra R (Fin n →₀ ℤ)`.
- `TauCeti.invertLaurent`: the `R`-algebra involution `X_i ↦ X_i⁻¹`.
- `TauCeti.renameLaurent`: `R`-algebra automorphism permuting variables along `Equiv.Perm (Fin n)`.
- `TauCeti.eval₂Laurent`, `TauCeti.evalLaurent`, `TauCeti.evalLaurentField`: ring homomorphisms
  evaluating multivariate Laurent polynomials at tuples of units (or nonzero elements of a field).
- `TauCeti.antisymmetrizer`: the `R`-linear antisymmetrizer `∑_{σ ∈ S_n} sgn(σ) σ(f)`, with
  permutation-sign equivariance (`renameLaurent_antisymmetrizer`, `antisymmetrizer_renameLaurent`)
  and transposition vanishing (`antisymmetrizer_eq_zero_of_renameLaurent_swap`).

## References

* Darij Grinberg, *The Pelletier-Ressayre hidden symmetry for Littlewood-Richardson
  coefficients*, arXiv:2008.06128 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace TauCeti

open Finset MvPolynomial

variable {R S K : Type*} {n : ℕ}

section CommSemiring

variable [CommSemiring R] [CommSemiring S]

/-- The `k`-th integer power `X_i ^ k` (`k : ℤ`) of the `i`-th Laurent variable in the multivariate
Laurent polynomial ring `AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
noncomputable def laurentVar (i : Fin n) (k : ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  AddMonoidAlgebra.single (Finsupp.single i k) 1

/-- Unfolding lemma for `laurentVar`. -/
theorem laurentVar_def (i : Fin n) (k : ℤ) :
    laurentVar (R := R) i k = AddMonoidAlgebra.single (Finsupp.single i k) 1 :=
  rfl

/-- Raising `X_i` to exponent `0` yields `1`. -/
@[simp, grind =]
theorem laurentVar_zero (i : Fin n) : laurentVar (R := R) i 0 = 1 := by
  rw [laurentVar_def, Finsupp.single_zero, AddMonoidAlgebra.one_def]

/-- Addition of integer exponents in `laurentVar` corresponds to multiplication. -/
theorem laurentVar_add (i : Fin n) (a b : ℤ) :
    laurentVar (R := R) i (a + b) = laurentVar i a * laurentVar i b := by
  rw [laurentVar_def, laurentVar_def, laurentVar_def, AddMonoidAlgebra.single_mul_single,
    Finsupp.single_add, mul_one]

/-- Right inverse identity `X_i ^ k * X_i ^ (-k) = 1`. -/
@[simp, grind =]
theorem laurentVar_mul_neg_self (i : Fin n) (k : ℤ) :
    laurentVar (R := R) i k * laurentVar i (-k) = 1 := by
  rw [← laurentVar_add, add_neg_cancel, laurentVar_zero]

/-- Left inverse identity `X_i ^ (-k) * X_i ^ k = 1`. -/
@[simp, grind =]
theorem laurentVar_neg_mul_self (i : Fin n) (k : ℤ) :
    laurentVar (R := R) i (-k) * laurentVar i k = 1 := by
  rw [← laurentVar_add, neg_add_cancel, laurentVar_zero]

/-- Natural-number powers of `laurentVar i k` multiply the exponent by `m`. -/
theorem laurentVar_pow (i : Fin n) (k : ℤ) (m : ℕ) :
    laurentVar (R := R) i k ^ m = laurentVar i (m * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← laurentVar_add]
    congr 1; push_cast; ring

/-- The unit in `(AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ` given by the `i`-th Laurent variable `X_i`. -/
noncomputable def laurentVarUnit (i : Fin n) : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ where
  val := laurentVar i 1
  inv := laurentVar i (-1)
  val_inv := laurentVar_mul_neg_self i 1
  inv_val := laurentVar_neg_mul_self i 1

/-- Underlying element of `laurentVarUnit i`. -/
@[simp, grind =]
theorem val_laurentVarUnit (i : Fin n) :
    (laurentVarUnit (R := R) i : AddMonoidAlgebra R (Fin n →₀ ℤ)) = laurentVar i 1 :=
  rfl

/-- Underlying inverse element of `laurentVarUnit i`. -/
@[simp, grind =]
theorem val_inv_laurentVarUnit (i : Fin n) :
    (((laurentVarUnit (R := R) i)⁻¹ : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
      AddMonoidAlgebra R (Fin n →₀ ℤ)) = laurentVar i (-1) :=
  rfl

/-- Integer powers of `laurentVarUnit i` coerce to `laurentVar i k`. -/
@[simp, grind =]
theorem val_zpow_laurentVarUnit (i : Fin n) (k : ℤ) :
    ((laurentVarUnit (R := R) i ^ k : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
      AddMonoidAlgebra R (Fin n →₀ ℤ)) = laurentVar i k := by
  cases k with
  | ofNat m => simp [laurentVar_pow]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_laurentVarUnit, laurentVar_pow]
    congr 1; omega

/-- A full product `∏ i, X_i ^ (e i)` equals the basis monomial `single e 1`. -/
theorem prod_laurentVar (e : Fin n → ℤ) :
    ∏ i : Fin n, laurentVar (R := R) i (e i) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm e) 1 := by
  have he : Finsupp.equivFunOnFinite.symm e = ∑ i : Fin n, Finsupp.single i (e i) := by
    ext j; simp [Finsupp.single_apply]
  rw [he]
  simp_rw [laurentVar_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, AddMonoidAlgebra.single_mul_single, one_mul]

/-- The canonical `R`-algebra embedding of multivariate polynomials `MvPolynomial (Fin n) R` into
multivariate Laurent polynomials `AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
noncomputable def toLaurentAlgHom :
    MvPolynomial (Fin n) R →ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  MvPolynomial.aeval fun i : Fin n ↦ laurentVar (R := R) i 1

/-- Unfolding lemma for `toLaurentAlgHom`. -/
theorem toLaurentAlgHom_def :
    toLaurentAlgHom (R := R) (n := n) =
      MvPolynomial.aeval fun i : Fin n ↦ laurentVar (R := R) i 1 :=
  rfl

/-- `toLaurentAlgHom` sends `MvPolynomial.X i` to `laurentVar i 1`. -/
@[simp, grind =]
theorem toLaurentAlgHom_X (i : Fin n) :
    toLaurentAlgHom (R := R) (MvPolynomial.X i) = laurentVar i 1 :=
  MvPolynomial.aeval_X _ i

/-- `toLaurentAlgHom` sends `MvPolynomial.C r` to `AddMonoidAlgebra.single 0 r`. -/
@[grind =]
theorem toLaurentAlgHom_C (r : R) :
    toLaurentAlgHom (R := R) (n := n) (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
  rw [toLaurentAlgHom_def, MvPolynomial.aeval_C]; rfl

/-- `toLaurentAlgHom` sends `X_i ^ m` (`m : ℕ`) to `laurentVar i m`. -/
theorem toLaurentAlgHom_X_pow (i : Fin n) (m : ℕ) :
    toLaurentAlgHom (R := R) ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m) =
      laurentVar i m := by
  rw [map_pow, toLaurentAlgHom_X, laurentVar_pow, mul_one]

/-- `toLaurentAlgHom` is injective over any commutative semiring `R`. -/
theorem toLaurentAlgHom_injective :
    Function.Injective (toLaurentAlgHom (R := R) (n := n)) := by
  let e : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ) :=
    Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have he : Function.Injective e := fun a b hab ↦ by
    ext i
    simpa [e] using congrArg (fun d : Fin n →₀ ℤ ↦ d i) hab
  have heq : ∀ p : MvPolynomial (Fin n) R,
      toLaurentAlgHom p = AddMonoidAlgebra.mapDomainRingHom R e p := by
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_))
    · change toLaurentAlgHom (MvPolynomial.C r) =
        AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single 0 r)
      simp
    · change toLaurentAlgHom (MvPolynomial.X i) =
        AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
      simp [e, laurentVar_def]
  intro p q hpq
  rw [heq p, heq q] at hpq
  exact AddMonoidAlgebra.mapDomain_injective he hpq

/-- Change of coefficient semiring preserves `laurentVar`. -/
@[simp, grind =]
theorem mapRingHom_laurentVar (f : R →+* S) (i : Fin n) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (laurentVar i k) = laurentVar i k := by
  rw [laurentVar_def, laurentVar_def, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- `toLaurentAlgHom` commutes with change of coefficient semiring. -/
theorem mapRingHom_toLaurentAlgHom (f : R →+* S) (p : MvPolynomial (Fin n) R) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (toLaurentAlgHom p) =
      toLaurentAlgHom (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih => simp [map_mul, ih]

/-- The `R`-algebra involution `X_i ↦ X_i⁻¹` on `AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
noncomputable def invertLaurent :
    AddMonoidAlgebra R (Fin n →₀ ℤ) ≃ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.neg (Fin n →₀ ℤ))

/-- Unfolding lemma for `invertLaurent`. -/
theorem invertLaurent_def :
    invertLaurent (R := R) (n := n) =
      AddMonoidAlgebra.domCongr R R (AddEquiv.neg (Fin n →₀ ℤ)) :=
  rfl

/-- `invertLaurent` negates the exponent of a single monomial. -/
@[simp, grind =]
theorem invertLaurent_single (d : Fin n →₀ ℤ) (r : R) :
    invertLaurent (AddMonoidAlgebra.single d r) = AddMonoidAlgebra.single (-d) r := by
  simp [invertLaurent_def]

/-- `invertLaurent` negates the exponent of `laurentVar i k`. -/
@[simp, grind =]
theorem invertLaurent_laurentVar (i : Fin n) (k : ℤ) :
    invertLaurent (laurentVar (R := R) i k) = laurentVar i (-k) := by
  rw [laurentVar_def, invertLaurent_single, ← Finsupp.single_neg, laurentVar_def]

/-- `invertLaurent` is an involution. -/
@[simp, grind =]
theorem invertLaurent_invertLaurent (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    invertLaurent (invertLaurent f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r => simp

/-- Renaming Laurent variables along a bijection `σ : Equiv.Perm (Fin n)`, sending `X_i` to
`X_{σ i}`. -/
noncomputable def renameLaurent (σ : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) ≃ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  AddMonoidAlgebra.domCongr R R (Finsupp.domCongr σ)

/-- Unfolding lemma for `renameLaurent`. -/
theorem renameLaurent_def (σ : Equiv.Perm (Fin n)) :
    renameLaurent (R := R) σ = AddMonoidAlgebra.domCongr R R (Finsupp.domCongr σ) :=
  rfl

/-- Action of `renameLaurent σ` on a single monomial. -/
@[simp, grind =]
theorem renameLaurent_single (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℤ) (r : R) :
    renameLaurent σ (AddMonoidAlgebra.single d r) =
      AddMonoidAlgebra.single (Finsupp.domCongr σ d) r := by
  simp [renameLaurent_def]

/-- `renameLaurent σ` sends `laurentVar i k` to `laurentVar (σ i) k`. -/
@[simp, grind =]
theorem renameLaurent_laurentVar (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℤ) :
    renameLaurent σ (laurentVar (R := R) i k) = laurentVar (σ i) k := by
  rw [laurentVar_def, renameLaurent_single, laurentVar_def]
  congr 1; ext j; simp [Finsupp.domCongr_apply, Finsupp.single_apply]

/-- Renaming along `Equiv.refl` is the identity. -/
@[simp, grind =]
theorem renameLaurent_refl (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    renameLaurent (Equiv.refl (Fin n)) f = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r => simp

/-- `renameLaurent` respects group multiplication in `Equiv.Perm (Fin n)`. -/
theorem renameLaurent_mul (σ τ : Equiv.Perm (Fin n)) (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    renameLaurent (σ * τ) f = renameLaurent σ (renameLaurent τ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r =>
    simp only [renameLaurent_single]
    congr 1; ext j; simp [Equiv.Perm.mul_def, Finsupp.domCongr_apply]

/-- `renameLaurent` intertwines `toLaurentAlgHom` with `MvPolynomial.rename`. -/
theorem renameLaurent_toLaurentAlgHom (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    renameLaurent σ (toLaurentAlgHom p) = toLaurentAlgHom (MvPolynomial.rename σ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih => simp [map_mul, ih]

end CommSemiring

section EvalLaurent

variable [CommRing R] [CommRing S]

/-- Monoid homomorphism sending an integer exponent vector `m : Multiplicative (Fin n →₀ ℤ)` to
`∏ i, x_i ^ (m i)` for a tuple of units `x : Fin n → Sˣ`. -/
noncomputable def evalLaurentMonoidHom (x : Fin n → Sˣ) :
    Multiplicative (Fin n →₀ ℤ) →* S where
  toFun m := m.toAdd.prod fun i k ↦ ((x i ^ k : Sˣ) : S)
  map_one' := by simp
  map_mul' a b := by
    change (a.toAdd + b.toAdd).prod (fun i k ↦ ((x i ^ k : Sˣ) : S)) =
      (a.toAdd.prod fun i k ↦ ((x i ^ k : Sˣ) : S)) *
        (b.toAdd.prod fun i k ↦ ((x i ^ k : Sˣ) : S))
    exact Finsupp.prod_add_index' (fun _ ↦ by simp) (fun i k₁ k₂ ↦ by rw [zpow_add, Units.val_mul])

/-- Pointwise evaluation formula for `evalLaurentMonoidHom`. -/
@[simp, grind =]
theorem evalLaurentMonoidHom_apply (x : Fin n → Sˣ) (m : Multiplicative (Fin n →₀ ℤ)) :
    evalLaurentMonoidHom x m = m.toAdd.prod fun i k ↦ ((x i ^ k : Sˣ) : S) :=
  rfl

/-- Evaluation of a multivariate Laurent polynomial `AddMonoidAlgebra R (Fin n →₀ ℤ)` along a ring
homomorphism `φ : R →+* S` at a tuple of units `x : Fin n → Sˣ`. -/
noncomputable def eval₂Laurent (φ : R →+* S) (x : Fin n → Sˣ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) →+* S :=
  AddMonoidAlgebra.liftNCRingHom φ (evalLaurentMonoidHom x) fun _ _ ↦ Commute.all _ _

/-- Unfolding lemma for `eval₂Laurent`. -/
theorem eval₂Laurent_def (φ : R →+* S) (x : Fin n → Sˣ) :
    eval₂Laurent (n := n) φ x =
      AddMonoidAlgebra.liftNCRingHom φ (evalLaurentMonoidHom x) fun _ _ ↦ Commute.all _ _ :=
  rfl

/-- Action of `eval₂Laurent` on a single monomial. -/
@[simp, grind =]
theorem eval₂Laurent_single (φ : R →+* S) (x : Fin n → Sˣ) (d : Fin n →₀ ℤ) (r : R) :
    eval₂Laurent φ x (AddMonoidAlgebra.single d r) =
      φ r * d.prod fun i k ↦ ((x i ^ k : Sˣ) : S) := by
  rw [eval₂Laurent_def, AddMonoidAlgebra.liftNCRingHom_single, evalLaurentMonoidHom_apply]
  rfl

/-- Action of `eval₂Laurent` on `laurentVar i k`. -/
@[simp, grind =]
theorem eval₂Laurent_laurentVar (φ : R →+* S) (x : Fin n → Sˣ) (i : Fin n) (k : ℤ) :
    eval₂Laurent φ x (laurentVar i k) = ((x i ^ k : Sˣ) : S) := by
  rw [laurentVar_def, eval₂Laurent_single, map_one, one_mul,
    Finsupp.prod_single_index (by simp)]

/-- Evaluation of a multivariate Laurent polynomial `AddMonoidAlgebra R (Fin n →₀ ℤ)` at a tuple of
units `x : Fin n → Sˣ` in a commutative `R`-algebra `S`. -/
noncomputable def evalLaurent [Algebra R S] (x : Fin n → Sˣ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) →+* S :=
  eval₂Laurent (algebraMap R S) x

/-- Unfolding lemma for `evalLaurent`. -/
theorem evalLaurent_def [Algebra R S] (x : Fin n → Sˣ) :
    evalLaurent (R := R) x = eval₂Laurent (algebraMap R S) x :=
  rfl

/-- Action of `evalLaurent` on a single monomial. -/
@[simp, grind =]
theorem evalLaurent_single [Algebra R S] (x : Fin n → Sˣ) (d : Fin n →₀ ℤ) (r : R) :
    evalLaurent (R := R) x (AddMonoidAlgebra.single d r) =
      algebraMap R S r * d.prod fun i k ↦ ((x i ^ k : Sˣ) : S) :=
  eval₂Laurent_single (algebraMap R S) x d r

/-- Action of `evalLaurent` on `laurentVar i k`. -/
@[simp, grind =]
theorem evalLaurent_laurentVar [Algebra R S] (x : Fin n → Sˣ) (i : Fin n) (k : ℤ) :
    evalLaurent (R := R) x (laurentVar i k) = ((x i ^ k : Sˣ) : S) :=
  eval₂Laurent_laurentVar (algebraMap R S) x i k

/-- `evalLaurent` restricted to `toLaurentAlgHom p` agrees with `MvPolynomial.aeval`. -/
@[simp, grind =]
theorem evalLaurent_toLaurentAlgHom [Algebra R S] (x : Fin n → Sˣ) (p : MvPolynomial (Fin n) R) :
    evalLaurent (R := R) x (toLaurentAlgHom p) = MvPolynomial.aeval (fun i ↦ (x i : S)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih => simp [map_mul, ih]

/-- `evalLaurent` after `invertLaurent` evaluates at the pointwise inverse tuple
`fun i ↦ (x i)⁻¹`. -/
theorem evalLaurent_invertLaurent [Algebra R S] (x : Fin n → Sˣ)
    (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    evalLaurent (R := R) x (invertLaurent f) = evalLaurent (fun i ↦ (x i)⁻¹) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r =>
    simp only [invertLaurent_single, evalLaurent_single]
    congr 1
    rw [Finsupp.prod_neg_index (fun _ ↦ by simp)]
    refine Finsupp.prod_congr fun i _ ↦ ?_
    rw [inv_zpow', zpow_neg]

/-- `evalLaurent` after `renameLaurent σ` evaluates at `x ∘ σ`. -/
theorem evalLaurent_renameLaurent [Algebra R S] (x : Fin n → Sˣ) (σ : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    evalLaurent (R := R) x (renameLaurent σ f) = evalLaurent (x ∘ σ) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r =>
    simp only [renameLaurent_single, evalLaurent_single]
    congr 1
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.prod_mapDomain_index_inj σ.injective]

/-- Evaluation of a multivariate Laurent polynomial `AddMonoidAlgebra R (Fin n →₀ ℤ)` over a field
`K` (an `R`-algebra) at a tuple of nonzero elements `x : Fin n → K` (`hx : ∀ i, x i ≠ 0`). -/
noncomputable def evalLaurentField [Field K] [Algebra R K] (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0) : AddMonoidAlgebra R (Fin n →₀ ℤ) →+* K :=
  evalLaurent fun i ↦ Units.mk0 (x i) (hx i)

/-- Unfolding lemma for `evalLaurentField`. -/
theorem evalLaurentField_def [Field K] [Algebra R K] (x : Fin n → K) (hx : ∀ i, x i ≠ 0) :
    evalLaurentField (R := R) x hx = evalLaurent fun i ↦ Units.mk0 (x i) (hx i) :=
  rfl

/-- Action of `evalLaurentField` on `laurentVar i k`. -/
@[simp, grind =]
theorem evalLaurentField_laurentVar [Field K] [Algebra R K] (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0) (i : Fin n) (k : ℤ) :
    evalLaurentField (R := R) x hx (laurentVar i k) = x i ^ k := by
  rw [evalLaurentField_def, evalLaurent_laurentVar, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- `evalLaurentField` restricted to `toLaurentAlgHom p` agrees with `MvPolynomial.aeval x p`. -/
@[simp, grind =]
theorem evalLaurentField_toLaurentAlgHom [Field K] [Algebra R K] (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0) (p : MvPolynomial (Fin n) R) :
    evalLaurentField (R := R) x hx (toLaurentAlgHom p) = MvPolynomial.aeval x p := by
  rw [evalLaurentField_def, evalLaurent_toLaurentAlgHom]; rfl

end EvalLaurent

section Antisymmetrizer

variable [CommRing R]

/-- The antisymmetrizer operator `∑_{σ ∈ S_n} sgn(σ) σ(f)` on multivariate Laurent polynomials
`AddMonoidAlgebra R (Fin n →₀ ℤ)`, bundled as an `R`-linear map. -/
noncomputable def antisymmetrizer :
    AddMonoidAlgebra R (Fin n →₀ ℤ) →ₗ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) where
  toFun f := ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • renameLaurent σ f
  map_add' f g := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, smul_comm]

/-- Unfolding lemma for `antisymmetrizer`. -/
theorem antisymmetrizer_def (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    antisymmetrizer f = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • renameLaurent σ f :=
  rfl

/-- Pointwise evaluation formula for `antisymmetrizer`. -/
@[simp, grind =]
theorem antisymmetrizer_apply (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    antisymmetrizer f = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • renameLaurent σ f :=
  rfl

/-- Applying `renameLaurent τ` to `antisymmetrizer f` multiplies by `Equiv.Perm.sign τ`. -/
theorem renameLaurent_antisymmetrizer (τ : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    renameLaurent τ (antisymmetrizer f) = Equiv.Perm.sign τ • antisymmetrizer f := by
  rw [antisymmetrizer_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  have hmap : renameLaurent τ (Equiv.Perm.sign σ • renameLaurent σ f) =
      Equiv.Perm.sign σ • renameLaurent (τ * σ) f := by
    rw [Units.smul_def, Units.smul_def, map_zsmul, renameLaurent_mul]
  have hsq : Equiv.Perm.sign τ * Equiv.Perm.sign τ = 1 := Int.units_mul_self _
  simp only [Equiv.coe_mulLeft]
  rw [hmap, map_mul, ← mul_smul, ← mul_assoc, hsq, one_mul]

/-- Precomposing with `renameLaurent τ` inside `antisymmetrizer` multiplies by
`Equiv.Perm.sign τ`. -/
theorem antisymmetrizer_renameLaurent (τ : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    antisymmetrizer (renameLaurent τ f) = Equiv.Perm.sign τ • antisymmetrizer f := by
  rw [antisymmetrizer_apply, antisymmetrizer_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  have hsq : Equiv.Perm.sign τ * Equiv.Perm.sign τ = 1 := Int.units_mul_self _
  simp only [Equiv.coe_mulRight]
  rw [← renameLaurent_mul, map_mul, ← mul_smul, ← mul_assoc,
    mul_comm (Equiv.Perm.sign τ) (Equiv.Perm.sign σ), mul_assoc, hsq, mul_one]

/-- If `f` is invariant under a transposition `Equiv.swap i j` (`i ≠ j`), then
`antisymmetrizer f = 0`. -/
theorem antisymmetrizer_eq_zero_of_renameLaurent_swap {i j : Fin n} (hij : i ≠ j)
    {f : AddMonoidAlgebra R (Fin n →₀ ℤ)} (hf : renameLaurent (Equiv.swap i j) f = f) :
    antisymmetrizer f = 0 := by
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hij
  have hs_sq : s * s = 1 := Equiv.swap_mul_self i j
  rw [antisymmetrizer_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign σ = 1)]
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ¬Equiv.Perm.sign σ = 1),
      Equiv.Perm.sign σ • renameLaurent σ f =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign σ = 1),
        -(Equiv.Perm.sign σ • renameLaurent σ f) := by
    refine Finset.sum_nbij' (fun σ ↦ σ * s) (fun σ ↦ σ * s)
      (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
      (fun σ _ ↦ by rw [mul_assoc, hs_sq, mul_one])
      (fun σ _ ↦ by rw [mul_assoc, hs_sq, mul_one])
      (fun σ _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hσ
      · rw [map_mul, hm1, hs_sign]; decide
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hσ, hs_sign]; decide
    · have hsign : Equiv.Perm.sign (σ * s) = -Equiv.Perm.sign σ := by
        rw [map_mul, hs_sign, mul_neg_one]
      have hren : renameLaurent σ f = renameLaurent (σ * s) f := by
        rw [renameLaurent_mul, hf]
      rw [hren, hsign, Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul, neg_neg]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `antisymmetrizer` is nonzero on
distinct-exponent monomials (`X_1` in `2` variables) while vanishing on transposition-invariant
inputs (`1`). -/
theorem exists_antisymmetrizer_witness [Nontrivial R] :
    antisymmetrizer (R := R) (n := 2) (laurentVar 1 1) ≠ 0 ∧
      antisymmetrizer (R := R) (n := 2) 1 = 0 := by
  refine ⟨fun h0 ↦ ?_, antisymmetrizer_eq_zero_of_renameLaurent_swap (i := 0) (j := 1)
    (by decide) (map_one _)⟩
  have h10 := congrArg (fun f : AddMonoidAlgebra R (Fin 2 →₀ ℤ) ↦
    f.coeff (Finsupp.single 1 1)) h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hsum : (∑ σ : Equiv.Perm (Fin 2),
      Equiv.Perm.sign σ • renameLaurent σ (laurentVar (R := R) 1 1)) =
      laurentVar 1 1 - laurentVar 0 1 := by
    rw [huniv, Finset.sum_pair (by decide), Equiv.Perm.sign_one, one_smul,
      Equiv.Perm.sign_swap (by decide), Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul, Equiv.Perm.one_def, renameLaurent_refl, renameLaurent_laurentVar,
      Equiv.swap_apply_right, sub_eq_add_neg]
  rw [antisymmetrizer_apply, hsum, laurentVar_def, laurentVar_def, sub_eq_add_neg,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, add_apply,
    zero_apply] at h10
  have hneg : (-AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : R)).coeff =
      -AddMonoidAlgebra.coeff
        (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : R)) :=
    map_neg AddMonoidAlgebra.coeffAddEquiv _
  rw [hneg, neg_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply] at h10
  have hne : Finsupp.single (0 : Fin 2) (1 : ℤ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have := congrArg (fun d : Fin 2 →₀ ℤ ↦ d 0) h
    simp at this
  simp [hne.symm] at h10

end Antisymmetrizer

end TauCeti
