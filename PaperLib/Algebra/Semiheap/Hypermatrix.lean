module

public import PaperLib.Algebra.Semiheap.TernaryAlgebra
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-3 Hypermatrices as Ternary Algebras

This module develops order-3 hypermatrices `Hypermatrix 3 V R` as ternary algebras over a
commutative semiring `R`. We establish multi-index bridges (`tripleIdx`, `tripleIdxEquiv`,
`tripleEntry`), construct the four associative ternary hypermatrix products (`ternaryProd₁` through
`ternaryProd₄`), lift them to bundled `TernaryAlgebra` wrappers (`HypermatrixLeftProd`,
`HypermatrixLeftSwapProd`, `HypermatrixRightSwapProd`, `HypermatrixRightProd`) together with
explicit `TernaryAlgEquiv` bridges to rectangular transpose matrices, and prove equivariance under
the orthogonal group representation `orthogonalRep`.

## Main declarations

- `Hypermatrix.tripleIdx`, `Hypermatrix.tripleIdxEquiv`, `Hypermatrix.sum_tripleIdx`,
  `Hypermatrix.tripleEntry`, `Hypermatrix.tripleExt`: 3-index constructors, summation bridge, and
  extensionality on `Hypermatrix 3 V R`.
- `Hypermatrix.ternaryProd₁`, `Hypermatrix.ternaryProd₂`, `Hypermatrix.ternaryProd₃`,
  `Hypermatrix.ternaryProd₄`: the four generalized-associative ternary contractions on order-3
  hypermatrices, with generalized associativity and `R`-trilinearity lemmas.
- `Hypermatrix.HypermatrixLeftProd`, `Hypermatrix.HypermatrixLeftSwapProd`,
  `Hypermatrix.HypermatrixRightSwapProd`, `Hypermatrix.HypermatrixRightProd`: bundled
  `TernaryAlgebra` carriers and `TernaryAlgEquiv` isomorphisms onto `TransposeTernaryMatrix`.
- `Hypermatrix.orthogonalRep`, `Hypermatrix.orthogonalRep_ternaryProd₁`,
  `Hypermatrix.orthogonalRep_ternaryProd₂`, `Hypermatrix.orthogonalRep_ternaryProd₃`,
  `Hypermatrix.orthogonalRep_ternaryProd₄`: orthogonal group representation on `Hypermatrix 3 V R`,
  product equivariance, and induced `TernaryAlgEquiv` automorphisms with biunit transport.

## References

* Viktor Abramov, *Biunits of ternary algebra of hypermatrices*, arXiv:2405.17907 (2024) (source
  licensed under CC BY 4.0).
-/

namespace Hypermatrix

@[expose] public section

/-! ### Section 1: Triple indexing and algebraic bridges -/

section TripleIndexing

variable {V R : Type*}

/-- Construct a length-3 multi-index `Fin 3 → V` from three coordinates `(i, j, k)`. -/
def tripleIdx (i j k : V) : Fin 3 → V
  | 0 => i
  | 1 => j
  | 2 => k

/-- Definitional unfolding of `tripleIdx`. -/
theorem tripleIdx_def (i j k : V) :
    tripleIdx i j k = fun a : Fin 3 ↦ match a with | 0 => i | 1 => j | 2 => k := rfl

/-- First coordinate of `tripleIdx i j k`. -/
@[simp, grind =] theorem tripleIdx_zero (i j k : V) : tripleIdx i j k 0 = i := rfl

/-- Second coordinate of `tripleIdx i j k`. -/
@[simp, grind =] theorem tripleIdx_one (i j k : V) : tripleIdx i j k 1 = j := rfl

/-- Third coordinate of `tripleIdx i j k`. -/
@[simp, grind =] theorem tripleIdx_two (i j k : V) : tripleIdx i j k 2 = k := rfl

/-- Reconstructing any `m : Fin 3 → V` from its three coordinates via `tripleIdx`. -/
@[simp] theorem tripleIdx_self (m : Fin 3 → V) : tripleIdx (m 0) (m 1) (m 2) = m := by
  funext a; fin_cases a <;> rfl

/-- Equivalence `(V × V × V) ≃ (Fin 3 → V)` induced by `tripleIdx`. -/
def tripleIdxEquiv : (V × V × V) ≃ (Fin 3 → V) where
  toFun p := tripleIdx p.1 p.2.1 p.2.2
  invFun m := (m 0, m 1, m 2)
  left_inv _ := rfl
  right_inv m := tripleIdx_self m

/-- Evaluation of `tripleIdxEquiv` on a triple. -/
@[simp, grind =] lemma tripleIdxEquiv_apply (p : V × V × V) :
    tripleIdxEquiv p = tripleIdx p.1 p.2.1 p.2.2 := rfl

/-- Evaluation of `tripleIdxEquiv.symm` on a multi-index. -/
@[simp, grind =] lemma tripleIdxEquiv_symm_apply (m : Fin 3 → V) :
    tripleIdxEquiv.symm m = (m 0, m 1, m 2) := rfl

/-- Reindex a sum over `Fin 3 → V` as a nested sum over three coordinates in `V`. -/
theorem sum_tripleIdx [Fintype V] {M : Type*} [AddCommMonoid M] (f : (Fin 3 → V) → M) :
    ∑ m : Fin 3 → V, f m = ∑ i : V, ∑ j : V, ∑ k : V, f (tripleIdx i j k) := by
  rw [← Equiv.sum_comp tripleIdxEquiv]; simp only [Fintype.sum_prod_type, tripleIdxEquiv_apply]

/-- Entry `A_{ijk}` of an order-3 hypermatrix `A : Hypermatrix 3 V R`. -/
def tripleEntry (A : Hypermatrix 3 V R) (i j k : V) : R := A (tripleIdx i j k)

/-- Definitional unfolding of `tripleEntry`. -/
theorem tripleEntry_def (A : Hypermatrix 3 V R) (i j k : V) :
    tripleEntry A i j k = A (tripleIdx i j k) := rfl

/-- Entry of the zero hypermatrix. -/
@[simp, grind =] theorem tripleEntry_zero [Zero R] (i j k : V) :
    tripleEntry (0 : Hypermatrix 3 V R) i j k = 0 := rfl

/-- Entry of the sum of two order-3 hypermatrices. -/
@[simp, grind =] theorem tripleEntry_add [Add R] (A B : Hypermatrix 3 V R) (i j k : V) :
    tripleEntry (A + B) i j k = tripleEntry A i j k + tripleEntry B i j k := rfl

/-- Entry of the negation of an order-3 hypermatrix. -/
@[simp, grind =] theorem tripleEntry_neg [Neg R] (A : Hypermatrix 3 V R) (i j k : V) :
    tripleEntry (-A) i j k = -tripleEntry A i j k := rfl

/-- Entry of the difference of two order-3 hypermatrices. -/
@[simp, grind =] theorem tripleEntry_sub [Sub R] (A B : Hypermatrix 3 V R) (i j k : V) :
    tripleEntry (A - B) i j k = tripleEntry A i j k - tripleEntry B i j k := rfl

/-- Entry of a scalar multiple of an order-3 hypermatrix. -/
@[simp, grind =] theorem tripleEntry_smul {S : Type*} [SMul S R] (r : S)
    (A : Hypermatrix 3 V R) (i j k : V) : tripleEntry (r • A) i j k = r • tripleEntry A i j k := rfl

/-- Extensionality for order-3 hypermatrices in terms of `tripleEntry`. -/
theorem tripleExt {A B : Hypermatrix 3 V R}
    (h : ∀ i j k : V, tripleEntry A i j k = tripleEntry B i j k) : A = B :=
  funext fun m ↦ by rw [← tripleIdx_self m]; exact h (m 0) (m 1) (m 2)

end TripleIndexing

/-! ### Section 2: Four generalized-associative ternary hypermatrix products -/

section SumHelpers

private lemma sum_three_swap {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → V → V → V → R) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, ∑ y : V, ∑ z : V, f a b c x y z) =
      ∑ x : V, ∑ y : V, ∑ z : V, ∑ a : V, ∑ b : V, ∑ c : V, f a b c x y z := by
  have hL : (∑ a : V, ∑ b : V, ∑ c : V, ∑ x : V, ∑ y : V, ∑ z : V, f a b c x y z) =
      ∑ t₁ : V × V × V, ∑ t₂ : V × V × V, f t₁.1 t₁.2.1 t₁.2.2 t₂.1 t₂.2.1 t₂.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hR : (∑ x : V, ∑ y : V, ∑ z : V, ∑ a : V, ∑ b : V, ∑ c : V, f a b c x y z) =
      ∑ t₂ : V × V × V, ∑ t₁ : V × V × V, f t₁.1 t₁.2.1 t₁.2.2 t₂.1 t₂.2.1 t₂.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

private lemma sum_one_in_two {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → R) :
    (∑ a : V, ∑ x : V, ∑ y : V, f a x y) = ∑ x : V, ∑ y : V, ∑ a : V, f a x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_one_in_three {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → V → R) :
    (∑ a : V, ∑ x : V, ∑ y : V, ∑ z : V, f a x y z) =
      ∑ x : V, ∑ y : V, ∑ z : V, ∑ a : V, f a x y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

private lemma sum_two_in_three {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → V → V → R) :
    (∑ a : V, ∑ b : V, ∑ x : V, ∑ y : V, ∑ z : V, f a b x y z) =
      ∑ x : V, ∑ y : V, ∑ z : V, ∑ a : V, ∑ b : V, f a b x y z := by
  have h1 : ∀ g : V → V → V → V → R,
      (∑ b : V, ∑ x : V, ∑ y : V, ∑ z : V, g b x y z) =
        ∑ x : V, ∑ y : V, ∑ z : V, ∑ b : V, g b x y z := fun _ ↦ sum_one_in_three _
  conv_lhs => enter [2, a]; rw [h1]
  rw [sum_one_in_three]

private lemma sum3_congr {V R : Type*} [Fintype V] [AddCommMonoid R]
    {f g : V → V → V → R} (h : ∀ a b c, f a b c = g a b c) :
    (∑ a : V, ∑ b : V, ∑ c : V, f a b c) = ∑ a : V, ∑ b : V, ∑ c : V, g a b c :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ h a b c

private lemma sum6_congr {V R : Type*} [Fintype V] [AddCommMonoid R]
    {f g : V → V → V → V → V → V → R} (h : ∀ a b c d e x, f a b c d e x = g a b c d e x) :
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ x : V, f a b c d e x) =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ x : V, g a b c d e x :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun x _ ↦ h a b c d e x

private lemma sum_npqr_to_rpqn {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → V → R) :
    (∑ n : V, ∑ p : V, ∑ q : V, ∑ r : V, f n p q r) =
      ∑ r : V, ∑ p : V, ∑ q : V, ∑ n : V, f n p q r := by
  rw [sum_one_in_three]; exact (sum_one_in_two fun r p q ↦ ∑ n : V, f n p q r).symm

private lemma sum_mnpqr_to_qrpmn {V R : Type*} [Fintype V] [AddCommMonoid R]
    (f : V → V → V → V → V → R) :
    (∑ m : V, ∑ n : V, ∑ p : V, ∑ q : V, ∑ r : V, f m n p q r) =
      ∑ q : V, ∑ r : V, ∑ p : V, ∑ m : V, ∑ n : V, f m n p q r := by
  rw [sum_two_in_three]; exact sum_one_in_two fun p q r ↦ ∑ m : V, ∑ n : V, f m n p q r

end SumHelpers

section TernaryProducts

variable {V R : Type*} [Fintype V]

section Definitions

variable [Mul R] [AddCommMonoid R]

/-- First generalized-associative ternary hypermatrix product:
`(A, B, C)_{ijk} = ∑ l m n, A_{ilm} B_{nlm} C_{njk}`. -/
def ternaryProd₁ (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R := fun idx ↦
  ∑ l : V, ∑ m : V, ∑ n : V,
    tripleEntry A (idx 0) l m * tripleEntry B n l m * tripleEntry C n (idx 1) (idx 2)

/-- Definitional unfolding of `ternaryProd₁`. -/
theorem ternaryProd₁_def (A B C : Hypermatrix 3 V R) :
    ternaryProd₁ A B C = fun idx ↦ ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) l m * tripleEntry B n l m * tripleEntry C n (idx 1) (idx 2) := rfl

/-- Entrywise evaluation of `ternaryProd₁`. -/
@[simp, grind =] theorem ternaryProd₁_apply (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V) :
    ternaryProd₁ A B C idx = ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) l m * tripleEntry B n l m * tripleEntry C n (idx 1) (idx 2) := rfl

/-- Second generalized-associative ternary hypermatrix product:
`(A, B, C)_{ijk} = ∑ l m n, A_{ilm} B_{nml} C_{njk}`. -/
def ternaryProd₂ (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R := fun idx ↦
  ∑ l : V, ∑ m : V, ∑ n : V,
    tripleEntry A (idx 0) l m * tripleEntry B n m l * tripleEntry C n (idx 1) (idx 2)

/-- Definitional unfolding of `ternaryProd₂`. -/
theorem ternaryProd₂_def (A B C : Hypermatrix 3 V R) :
    ternaryProd₂ A B C = fun idx ↦ ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) l m * tripleEntry B n m l * tripleEntry C n (idx 1) (idx 2) := rfl

/-- Entrywise evaluation of `ternaryProd₂`. -/
@[simp, grind =] theorem ternaryProd₂_apply (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V) :
    ternaryProd₂ A B C idx = ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) l m * tripleEntry B n m l * tripleEntry C n (idx 1) (idx 2) := rfl

/-- Third generalized-associative ternary hypermatrix product:
`(A, B, C)_{ijk} = ∑ l m n, A_{ijl} B_{nml} C_{mnk}`. -/
def ternaryProd₃ (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R := fun idx ↦
  ∑ l : V, ∑ m : V, ∑ n : V,
    tripleEntry A (idx 0) (idx 1) l * tripleEntry B n m l * tripleEntry C m n (idx 2)

/-- Definitional unfolding of `ternaryProd₃`. -/
theorem ternaryProd₃_def (A B C : Hypermatrix 3 V R) :
    ternaryProd₃ A B C = fun idx ↦ ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) (idx 1) l * tripleEntry B n m l * tripleEntry C m n (idx 2) := rfl

/-- Entrywise evaluation of `ternaryProd₃`. -/
@[simp, grind =] theorem ternaryProd₃_apply (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V) :
    ternaryProd₃ A B C idx = ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) (idx 1) l * tripleEntry B n m l * tripleEntry C m n (idx 2) := rfl

/-- Fourth generalized-associative ternary hypermatrix product:
`(A, B, C)_{ijk} = ∑ l m n, A_{ijl} B_{mnl} C_{mnk}`. -/
def ternaryProd₄ (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R := fun idx ↦
  ∑ l : V, ∑ m : V, ∑ n : V,
    tripleEntry A (idx 0) (idx 1) l * tripleEntry B m n l * tripleEntry C m n (idx 2)

/-- Definitional unfolding of `ternaryProd₄`. -/
theorem ternaryProd₄_def (A B C : Hypermatrix 3 V R) :
    ternaryProd₄ A B C = fun idx ↦ ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) (idx 1) l * tripleEntry B m n l * tripleEntry C m n (idx 2) := rfl

/-- Entrywise evaluation of `ternaryProd₄`. -/
@[simp, grind =] theorem ternaryProd₄_apply (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V) :
    ternaryProd₄ A B C idx = ∑ l : V, ∑ m : V, ∑ n : V,
      tripleEntry A (idx 0) (idx 1) l * tripleEntry B m n l * tripleEntry C m n (idx 2) := rfl

end Definitions

section Associativity

variable [CommSemiring R]

/-- Left para-associativity of `ternaryProd₁`. -/
theorem ternaryProd₁_assoc_left (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₁ (ternaryProd₁ A B C) F G = ternaryProd₁ A (ternaryProd₁ F C B) G := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₁_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_swap]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_npqr_to_rpqn]
  exact Finset.sum_congr rfl fun _ _ ↦ sum3_congr fun _ _ _ ↦ by ring

/-- Right para-associativity of `ternaryProd₁`. -/
theorem ternaryProd₁_assoc_right (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₁ A (ternaryProd₁ F C B) G = ternaryProd₁ A B (ternaryProd₁ C F G) := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₁_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  symm; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_npqr_to_rpqn]
  exact Finset.sum_congr rfl fun _ _ ↦ sum3_congr fun _ _ _ ↦ by ring

/-- Left para-associativity of `ternaryProd₂`. -/
theorem ternaryProd₂_assoc_left (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₂ (ternaryProd₂ A B C) F G = ternaryProd₂ A (ternaryProd₂ F C B) G := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₂_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_swap]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_npqr_to_rpqn]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
  exact sum3_congr fun _ _ _ ↦ by ring

/-- Right para-associativity of `ternaryProd₂`. -/
theorem ternaryProd₂_assoc_right (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₂ A (ternaryProd₂ F C B) G = ternaryProd₂ A B (ternaryProd₂ C F G) := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₂_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  symm; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_npqr_to_rpqn]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
  exact sum3_congr fun _ _ _ ↦ by ring

/-- Left para-associativity of `ternaryProd₃`. -/
theorem ternaryProd₃_assoc_left (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₃ (ternaryProd₃ A B C) F G = ternaryProd₃ A (ternaryProd₃ F C B) G := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₃_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_swap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [sum_mnpqr_to_qrpmn]
  refine sum3_congr fun _ _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right para-associativity of `ternaryProd₃`. -/
theorem ternaryProd₃_assoc_right (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₃ A (ternaryProd₃ F C B) G = ternaryProd₃ A B (ternaryProd₃ C F G) := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₃_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  symm; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [sum_mnpqr_to_qrpmn]
  refine sum3_congr fun _ _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left para-associativity of `ternaryProd₄`. -/
theorem ternaryProd₄_assoc_left (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₄ (ternaryProd₄ A B C) F G = ternaryProd₄ A (ternaryProd₄ F C B) G := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₄_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_swap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [sum_mnpqr_to_qrpmn]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    sum3_congr fun _ _ _ ↦ by ring

/-- Right para-associativity of `ternaryProd₄`. -/
theorem ternaryProd₄_assoc_right (A B C F G : Hypermatrix 3 V R) :
    ternaryProd₄ A (ternaryProd₄ F C B) G = ternaryProd₄ A B (ternaryProd₄ C F G) := by
  refine tripleExt fun i j k ↦ ?_
  simp only [tripleEntry_def, ternaryProd₄_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    Finset.sum_mul, Finset.mul_sum]
  symm; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [sum_mnpqr_to_qrpmn]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    sum3_congr fun _ _ _ ↦ by ring

end Associativity

section Trilinearity

section SemiringTrilinearity
variable [Semiring R]

/-- Additivity of `ternaryProd₁` in the first argument. -/
theorem ternaryProd₁_add_left (A₁ A₂ B C : Hypermatrix 3 V R) :
    ternaryProd₁ (A₁ + A₂) B C = ternaryProd₁ A₁ B C + ternaryProd₁ A₂ B C := by
  ext idx; simp [ternaryProd₁_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₁` in the middle argument. -/
theorem ternaryProd₁_add_mid (A B₁ B₂ C : Hypermatrix 3 V R) :
    ternaryProd₁ A (B₁ + B₂) C = ternaryProd₁ A B₁ C + ternaryProd₁ A B₂ C := by
  ext idx; simp [ternaryProd₁_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₁` in the third argument. -/
theorem ternaryProd₁_add_right (A B C₁ C₂ : Hypermatrix 3 V R) :
    ternaryProd₁ A B (C₁ + C₂) = ternaryProd₁ A B C₁ + ternaryProd₁ A B C₂ := by
  ext idx; simp [ternaryProd₁_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar compatibility of `ternaryProd₁` in the first argument. -/
theorem ternaryProd₁_smul_left (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₁ (r • A) B C = r • ternaryProd₁ A B C := by
  ext idx; simp [ternaryProd₁_apply, mul_assoc, Finset.mul_sum]

/-- Additivity of `ternaryProd₂` in the first argument. -/
theorem ternaryProd₂_add_left (A₁ A₂ B C : Hypermatrix 3 V R) :
    ternaryProd₂ (A₁ + A₂) B C = ternaryProd₂ A₁ B C + ternaryProd₂ A₂ B C := by
  ext idx; simp [ternaryProd₂_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₂` in the middle argument. -/
theorem ternaryProd₂_add_mid (A B₁ B₂ C : Hypermatrix 3 V R) :
    ternaryProd₂ A (B₁ + B₂) C = ternaryProd₂ A B₁ C + ternaryProd₂ A B₂ C := by
  ext idx; simp [ternaryProd₂_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₂` in the third argument. -/
theorem ternaryProd₂_add_right (A B C₁ C₂ : Hypermatrix 3 V R) :
    ternaryProd₂ A B (C₁ + C₂) = ternaryProd₂ A B C₁ + ternaryProd₂ A B C₂ := by
  ext idx; simp [ternaryProd₂_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar compatibility of `ternaryProd₂` in the first argument. -/
theorem ternaryProd₂_smul_left (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₂ (r • A) B C = r • ternaryProd₂ A B C := by
  ext idx; simp [ternaryProd₂_apply, mul_assoc, Finset.mul_sum]

/-- Additivity of `ternaryProd₃` in the first argument. -/
theorem ternaryProd₃_add_left (A₁ A₂ B C : Hypermatrix 3 V R) :
    ternaryProd₃ (A₁ + A₂) B C = ternaryProd₃ A₁ B C + ternaryProd₃ A₂ B C := by
  ext idx; simp [ternaryProd₃_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₃` in the middle argument. -/
theorem ternaryProd₃_add_mid (A B₁ B₂ C : Hypermatrix 3 V R) :
    ternaryProd₃ A (B₁ + B₂) C = ternaryProd₃ A B₁ C + ternaryProd₃ A B₂ C := by
  ext idx; simp [ternaryProd₃_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₃` in the third argument. -/
theorem ternaryProd₃_add_right (A B C₁ C₂ : Hypermatrix 3 V R) :
    ternaryProd₃ A B (C₁ + C₂) = ternaryProd₃ A B C₁ + ternaryProd₃ A B C₂ := by
  ext idx; simp [ternaryProd₃_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar compatibility of `ternaryProd₃` in the first argument. -/
theorem ternaryProd₃_smul_left (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₃ (r • A) B C = r • ternaryProd₃ A B C := by
  ext idx; simp [ternaryProd₃_apply, mul_assoc, Finset.mul_sum]

/-- Additivity of `ternaryProd₄` in the first argument. -/
theorem ternaryProd₄_add_left (A₁ A₂ B C : Hypermatrix 3 V R) :
    ternaryProd₄ (A₁ + A₂) B C = ternaryProd₄ A₁ B C + ternaryProd₄ A₂ B C := by
  ext idx; simp [ternaryProd₄_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₄` in the middle argument. -/
theorem ternaryProd₄_add_mid (A B₁ B₂ C : Hypermatrix 3 V R) :
    ternaryProd₄ A (B₁ + B₂) C = ternaryProd₄ A B₁ C + ternaryProd₄ A B₂ C := by
  ext idx; simp [ternaryProd₄_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ternaryProd₄` in the third argument. -/
theorem ternaryProd₄_add_right (A B C₁ C₂ : Hypermatrix 3 V R) :
    ternaryProd₄ A B (C₁ + C₂) = ternaryProd₄ A B C₁ + ternaryProd₄ A B C₂ := by
  ext idx; simp [ternaryProd₄_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar compatibility of `ternaryProd₄` in the first argument. -/
theorem ternaryProd₄_smul_left (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₄ (r • A) B C = r • ternaryProd₄ A B C := by
  ext idx; simp [ternaryProd₄_apply, mul_assoc, Finset.mul_sum]
end SemiringTrilinearity

section CommSemiringTrilinearity
variable [CommSemiring R]

/-- Scalar compatibility of `ternaryProd₁` in the middle argument. -/
theorem ternaryProd₁_smul_mid (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₁ A (r • B) C = r • ternaryProd₁ A B C := by
  ext idx; simp only [ternaryProd₁_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₁` in the third argument. -/
theorem ternaryProd₁_smul_right (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₁ A B (r • C) = r • ternaryProd₁ A B C := by
  ext idx; simp only [ternaryProd₁_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₂` in the middle argument. -/
theorem ternaryProd₂_smul_mid (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₂ A (r • B) C = r • ternaryProd₂ A B C := by
  ext idx; simp only [ternaryProd₂_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₂` in the third argument. -/
theorem ternaryProd₂_smul_right (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₂ A B (r • C) = r • ternaryProd₂ A B C := by
  ext idx; simp only [ternaryProd₂_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₃` in the middle argument. -/
theorem ternaryProd₃_smul_mid (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₃ A (r • B) C = r • ternaryProd₃ A B C := by
  ext idx; simp only [ternaryProd₃_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₃` in the third argument. -/
theorem ternaryProd₃_smul_right (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₃ A B (r • C) = r • ternaryProd₃ A B C := by
  ext idx; simp only [ternaryProd₃_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₄` in the middle argument. -/
theorem ternaryProd₄_smul_mid (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₄ A (r • B) C = r • ternaryProd₄ A B C := by
  ext idx; simp only [ternaryProd₄_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring

/-- Scalar compatibility of `ternaryProd₄` in the third argument. -/
theorem ternaryProd₄_smul_right (r : R) (A B C : Hypermatrix 3 V R) :
    ternaryProd₄ A B (r • C) = r • ternaryProd₄ A B C := by
  ext idx; simp only [ternaryProd₄_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]; exact sum3_congr fun _ _ _ ↦ by ring
end CommSemiringTrilinearity

end Trilinearity

end TernaryProducts

/-! ### Section 3: Wrapper ternary algebras and matrix algebra bridges -/

section WrapperAlgebras

/-- Wrapper equipping `Hypermatrix 3 V R` with `ternaryProd₁`. -/
@[ext] structure HypermatrixLeftProd (V R : Type*) where
  /-- Underlying order-3 hypermatrix. -/
  val : Hypermatrix 3 V R

namespace HypermatrixLeftProd
variable {V R : Type*}
instance instZero [Zero R] : Zero (HypermatrixLeftProd V R) := ⟨⟨0⟩⟩

instance instInhabited [Zero R] : Inhabited (HypermatrixLeftProd V R) := ⟨0⟩

instance instAdd [Add R] : Add (HypermatrixLeftProd V R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

instance instNeg [Neg R] : Neg (HypermatrixLeftProd V R) := ⟨fun A ↦ ⟨-A.val⟩⟩

instance instSub [Sub R] : Sub (HypermatrixLeftProd V R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (HypermatrixLeftProd V R) :=
  ⟨fun r A ↦ ⟨r • A.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : HypermatrixLeftProd V R).val = 0 := rfl

@[simp, grind =] lemma val_add [Add R] (A B : HypermatrixLeftProd V R) :
    (A + B).val = A.val + B.val := rfl

@[simp, grind =] lemma val_neg [Neg R] (A : HypermatrixLeftProd V R) : (-A).val = -A.val := rfl

@[simp, grind =] lemma val_sub [Sub R] (A B : HypermatrixLeftProd V R) :
    (A - B).val = A.val - B.val := rfl

@[simp, grind =] lemma val_smul {S : Type*} [SMul S R] (r : S) (A : HypermatrixLeftProd V R) :
    (r • A).val = r • A.val := rfl

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (HypermatrixLeftProd V R) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ HypermatrixLeftProd.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HypermatrixLeftProd V R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ HypermatrixLeftProd.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (HypermatrixLeftProd V R) :=
  Function.Injective.module S ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ HypermatrixLeftProd.ext) (fun _ _ ↦ rfl)

instance instTernar [Fintype V] [Mul R] [AddCommMonoid R] :
    Ternar (HypermatrixLeftProd V R) := ⟨fun A B C ↦ ⟨ternaryProd₁ A.val B.val C.val⟩⟩

@[simp, grind =] lemma val_br [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : HypermatrixLeftProd V R) :
    (Ternar.br A B C).val = ternaryProd₁ A.val B.val C.val := rfl

@[simp, grind =] lemma mk_br [Fintype V] [Mul R] [AddCommMonoid R] (A B C : Hypermatrix 3 V R) :
    Ternar.br (mk A) (mk B) (mk C) = ⟨ternaryProd₁ A B C⟩ := rfl

instance instSemiheap [Fintype V] [CommSemiring R] : Semiheap (HypermatrixLeftProd V R) where
  br_assoc_left A B C F G := congrArg mk (ternaryProd₁_assoc_left A.val B.val C.val F.val G.val)
  br_assoc_right A B C F G := congrArg mk
    ((ternaryProd₁_assoc_left A.val B.val C.val F.val G.val).trans
      (ternaryProd₁_assoc_right A.val B.val C.val F.val G.val))

instance instTernaryAlgebra [Fintype V] [CommSemiring R] :
    TernaryAlgebra R (HypermatrixLeftProd V R) where
  add_left' A₁ A₂ B C := congrArg mk (ternaryProd₁_add_left A₁.val A₂.val B.val C.val)
  add_mid' A B₁ B₂ C := congrArg mk (ternaryProd₁_add_mid A.val B₁.val B₂.val C.val)
  add_right' A B C₁ C₂ := congrArg mk (ternaryProd₁_add_right A.val B.val C₁.val C₂.val)
  smul_left' r A B C := congrArg mk (ternaryProd₁_smul_left r A.val B.val C.val)
  smul_mid' r A B C := congrArg mk (ternaryProd₁_smul_mid r A.val B.val C.val)
  smul_right' r A B C := congrArg mk (ternaryProd₁_smul_right r A.val B.val C.val)
end HypermatrixLeftProd

/-- Wrapper equipping `Hypermatrix 3 V R` with `ternaryProd₂`. -/
@[ext] structure HypermatrixLeftSwapProd (V R : Type*) where
  /-- Underlying order-3 hypermatrix. -/
  val : Hypermatrix 3 V R

namespace HypermatrixLeftSwapProd
variable {V R : Type*}
instance instZero [Zero R] : Zero (HypermatrixLeftSwapProd V R) := ⟨⟨0⟩⟩

instance instInhabited [Zero R] : Inhabited (HypermatrixLeftSwapProd V R) := ⟨0⟩

instance instAdd [Add R] : Add (HypermatrixLeftSwapProd V R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

instance instNeg [Neg R] : Neg (HypermatrixLeftSwapProd V R) := ⟨fun A ↦ ⟨-A.val⟩⟩

instance instSub [Sub R] : Sub (HypermatrixLeftSwapProd V R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (HypermatrixLeftSwapProd V R) :=
  ⟨fun r A ↦ ⟨r • A.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : HypermatrixLeftSwapProd V R).val = 0 := rfl

@[simp, grind =] lemma val_add [Add R] (A B : HypermatrixLeftSwapProd V R) :
    (A + B).val = A.val + B.val := rfl

@[simp, grind =] lemma val_neg [Neg R] (A : HypermatrixLeftSwapProd V R) : (-A).val = -A.val := rfl

@[simp, grind =] lemma val_sub [Sub R] (A B : HypermatrixLeftSwapProd V R) :
    (A - B).val = A.val - B.val := rfl

@[simp, grind =] lemma val_smul {S : Type*} [SMul S R] (r : S) (A : HypermatrixLeftSwapProd V R) :
    (r • A).val = r • A.val := rfl

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (HypermatrixLeftSwapProd V R) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ HypermatrixLeftSwapProd.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HypermatrixLeftSwapProd V R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ HypermatrixLeftSwapProd.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (HypermatrixLeftSwapProd V R) :=
  Function.Injective.module S ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ HypermatrixLeftSwapProd.ext) (fun _ _ ↦ rfl)

instance instTernar [Fintype V] [Mul R] [AddCommMonoid R] :
    Ternar (HypermatrixLeftSwapProd V R) := ⟨fun A B C ↦ ⟨ternaryProd₂ A.val B.val C.val⟩⟩

@[simp, grind =] lemma val_br [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : HypermatrixLeftSwapProd V R) :
    (Ternar.br A B C).val = ternaryProd₂ A.val B.val C.val := rfl

@[simp, grind =] lemma mk_br [Fintype V] [Mul R] [AddCommMonoid R] (A B C : Hypermatrix 3 V R) :
    Ternar.br (mk A) (mk B) (mk C) = ⟨ternaryProd₂ A B C⟩ := rfl

instance instSemiheap [Fintype V] [CommSemiring R] : Semiheap (HypermatrixLeftSwapProd V R) where
  br_assoc_left A B C F G := congrArg mk (ternaryProd₂_assoc_left A.val B.val C.val F.val G.val)
  br_assoc_right A B C F G := congrArg mk
    ((ternaryProd₂_assoc_left A.val B.val C.val F.val G.val).trans
      (ternaryProd₂_assoc_right A.val B.val C.val F.val G.val))

instance instTernaryAlgebra [Fintype V] [CommSemiring R] :
    TernaryAlgebra R (HypermatrixLeftSwapProd V R) where
  add_left' A₁ A₂ B C := congrArg mk (ternaryProd₂_add_left A₁.val A₂.val B.val C.val)
  add_mid' A B₁ B₂ C := congrArg mk (ternaryProd₂_add_mid A.val B₁.val B₂.val C.val)
  add_right' A B C₁ C₂ := congrArg mk (ternaryProd₂_add_right A.val B.val C₁.val C₂.val)
  smul_left' r A B C := congrArg mk (ternaryProd₂_smul_left r A.val B.val C.val)
  smul_mid' r A B C := congrArg mk (ternaryProd₂_smul_mid r A.val B.val C.val)
  smul_right' r A B C := congrArg mk (ternaryProd₂_smul_right r A.val B.val C.val)
end HypermatrixLeftSwapProd

/-- Wrapper equipping `Hypermatrix 3 V R` with `ternaryProd₃`. -/
@[ext] structure HypermatrixRightSwapProd (V R : Type*) where
  /-- Underlying order-3 hypermatrix. -/
  val : Hypermatrix 3 V R

namespace HypermatrixRightSwapProd
variable {V R : Type*}
instance instZero [Zero R] : Zero (HypermatrixRightSwapProd V R) := ⟨⟨0⟩⟩

instance instInhabited [Zero R] : Inhabited (HypermatrixRightSwapProd V R) := ⟨0⟩

instance instAdd [Add R] : Add (HypermatrixRightSwapProd V R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

instance instNeg [Neg R] : Neg (HypermatrixRightSwapProd V R) := ⟨fun A ↦ ⟨-A.val⟩⟩

instance instSub [Sub R] : Sub (HypermatrixRightSwapProd V R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (HypermatrixRightSwapProd V R) :=
  ⟨fun r A ↦ ⟨r • A.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : HypermatrixRightSwapProd V R).val = 0 := rfl

@[simp, grind =] lemma val_add [Add R] (A B : HypermatrixRightSwapProd V R) :
    (A + B).val = A.val + B.val := rfl

@[simp, grind =] lemma val_neg [Neg R] (A : HypermatrixRightSwapProd V R) : (-A).val = -A.val := rfl

@[simp, grind =] lemma val_sub [Sub R] (A B : HypermatrixRightSwapProd V R) :
    (A - B).val = A.val - B.val := rfl

@[simp, grind =] lemma val_smul {S : Type*} [SMul S R] (r : S) (A : HypermatrixRightSwapProd V R) :
    (r • A).val = r • A.val := rfl

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (HypermatrixRightSwapProd V R) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ HypermatrixRightSwapProd.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HypermatrixRightSwapProd V R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ HypermatrixRightSwapProd.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (HypermatrixRightSwapProd V R) :=
  Function.Injective.module S ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ HypermatrixRightSwapProd.ext) (fun _ _ ↦ rfl)

instance instTernar [Fintype V] [Mul R] [AddCommMonoid R] :
    Ternar (HypermatrixRightSwapProd V R) := ⟨fun A B C ↦ ⟨ternaryProd₃ A.val B.val C.val⟩⟩

@[simp, grind =] lemma val_br [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : HypermatrixRightSwapProd V R) :
    (Ternar.br A B C).val = ternaryProd₃ A.val B.val C.val := rfl

@[simp, grind =] lemma mk_br [Fintype V] [Mul R] [AddCommMonoid R] (A B C : Hypermatrix 3 V R) :
    Ternar.br (mk A) (mk B) (mk C) = ⟨ternaryProd₃ A B C⟩ := rfl

instance instSemiheap [Fintype V] [CommSemiring R] : Semiheap (HypermatrixRightSwapProd V R) where
  br_assoc_left A B C F G := congrArg mk (ternaryProd₃_assoc_left A.val B.val C.val F.val G.val)
  br_assoc_right A B C F G := congrArg mk
    ((ternaryProd₃_assoc_left A.val B.val C.val F.val G.val).trans
      (ternaryProd₃_assoc_right A.val B.val C.val F.val G.val))

instance instTernaryAlgebra [Fintype V] [CommSemiring R] :
    TernaryAlgebra R (HypermatrixRightSwapProd V R) where
  add_left' A₁ A₂ B C := congrArg mk (ternaryProd₃_add_left A₁.val A₂.val B.val C.val)
  add_mid' A B₁ B₂ C := congrArg mk (ternaryProd₃_add_mid A.val B₁.val B₂.val C.val)
  add_right' A B C₁ C₂ := congrArg mk (ternaryProd₃_add_right A.val B.val C₁.val C₂.val)
  smul_left' r A B C := congrArg mk (ternaryProd₃_smul_left r A.val B.val C.val)
  smul_mid' r A B C := congrArg mk (ternaryProd₃_smul_mid r A.val B.val C.val)
  smul_right' r A B C := congrArg mk (ternaryProd₃_smul_right r A.val B.val C.val)
end HypermatrixRightSwapProd

/-- Wrapper equipping `Hypermatrix 3 V R` with `ternaryProd₄`. -/
@[ext] structure HypermatrixRightProd (V R : Type*) where
  /-- Underlying order-3 hypermatrix. -/
  val : Hypermatrix 3 V R

namespace HypermatrixRightProd
variable {V R : Type*}
instance instZero [Zero R] : Zero (HypermatrixRightProd V R) := ⟨⟨0⟩⟩

instance instInhabited [Zero R] : Inhabited (HypermatrixRightProd V R) := ⟨0⟩

instance instAdd [Add R] : Add (HypermatrixRightProd V R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

instance instNeg [Neg R] : Neg (HypermatrixRightProd V R) := ⟨fun A ↦ ⟨-A.val⟩⟩

instance instSub [Sub R] : Sub (HypermatrixRightProd V R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (HypermatrixRightProd V R) :=
  ⟨fun r A ↦ ⟨r • A.val⟩⟩

@[simp, grind =] lemma val_zero [Zero R] : (0 : HypermatrixRightProd V R).val = 0 := rfl

@[simp, grind =] lemma val_add [Add R] (A B : HypermatrixRightProd V R) :
    (A + B).val = A.val + B.val := rfl

@[simp, grind =] lemma val_neg [Neg R] (A : HypermatrixRightProd V R) : (-A).val = -A.val := rfl

@[simp, grind =] lemma val_sub [Sub R] (A B : HypermatrixRightProd V R) :
    (A - B).val = A.val - B.val := rfl

@[simp, grind =] lemma val_smul {S : Type*} [SMul S R] (r : S) (A : HypermatrixRightProd V R) :
    (r • A).val = r • A.val := rfl

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (HypermatrixRightProd V R) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ HypermatrixRightProd.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HypermatrixRightProd V R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ HypermatrixRightProd.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (HypermatrixRightProd V R) :=
  Function.Injective.module S ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ HypermatrixRightProd.ext) (fun _ _ ↦ rfl)

instance instTernar [Fintype V] [Mul R] [AddCommMonoid R] :
    Ternar (HypermatrixRightProd V R) := ⟨fun A B C ↦ ⟨ternaryProd₄ A.val B.val C.val⟩⟩

@[simp, grind =] lemma val_br [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : HypermatrixRightProd V R) :
    (Ternar.br A B C).val = ternaryProd₄ A.val B.val C.val := rfl

@[simp, grind =] lemma mk_br [Fintype V] [Mul R] [AddCommMonoid R] (A B C : Hypermatrix 3 V R) :
    Ternar.br (mk A) (mk B) (mk C) = ⟨ternaryProd₄ A B C⟩ := rfl

instance instSemiheap [Fintype V] [CommSemiring R] : Semiheap (HypermatrixRightProd V R) where
  br_assoc_left A B C F G := congrArg mk (ternaryProd₄_assoc_left A.val B.val C.val F.val G.val)
  br_assoc_right A B C F G := congrArg mk
    ((ternaryProd₄_assoc_left A.val B.val C.val F.val G.val).trans
      (ternaryProd₄_assoc_right A.val B.val C.val F.val G.val))

instance instTernaryAlgebra [Fintype V] [CommSemiring R] :
    TernaryAlgebra R (HypermatrixRightProd V R) where
  add_left' A₁ A₂ B C := congrArg mk (ternaryProd₄_add_left A₁.val A₂.val B.val C.val)
  add_mid' A B₁ B₂ C := congrArg mk (ternaryProd₄_add_mid A.val B₁.val B₂.val C.val)
  add_right' A B C₁ C₂ := congrArg mk (ternaryProd₄_add_right A.val B.val C₁.val C₂.val)
  smul_left' r A B C := congrArg mk (ternaryProd₄_smul_left r A.val B.val C.val)
  smul_mid' r A B C := congrArg mk (ternaryProd₄_smul_mid r A.val B.val C.val)
  smul_right' r A B C := congrArg mk (ternaryProd₄_smul_right r A.val B.val C.val)
end HypermatrixRightProd

section MatrixAlgebraBridges

open scoped Matrix

/-- Explicit `TernaryAlgEquiv` identifying `HypermatrixLeftProd V R` with
`TransposeTernaryMatrix V (V × V) R`. -/
def leftProdEquivTransposeMatrix (V R : Type*) [Fintype V] [CommSemiring R] :
    TernaryAlgEquiv R (HypermatrixLeftProd V R) (TransposeTernaryMatrix V (V × V) R) where
  toFun A := ⟨Matrix.of fun i p ↦ tripleEntry A.val i p.1 p.2⟩
  invFun M := ⟨fun idx ↦ M.val (idx 0) (idx 1, idx 2)⟩
  left_inv A := HypermatrixLeftProd.ext <| tripleExt fun _ _ _ ↦ rfl
  right_inv M := TransposeTernaryMatrix.ext <| by ext _ ⟨_, _⟩; rfl
  map_add' _ _ := TransposeTernaryMatrix.ext <| by ext _ ⟨_, _⟩; rfl
  map_smul' _ _ := TransposeTernaryMatrix.ext <| by ext _ ⟨_, _⟩; rfl
  map_br' A B C := TransposeTernaryMatrix.ext <| by
    ext i ⟨j, k⟩
    simp only [TransposeTernaryMatrix.val_br, HypermatrixLeftProd.val_br,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, tripleEntry_def,
      ternaryProd₁_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
      Fintype.sum_prod_type, Finset.sum_mul]
    symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Evaluation of `leftProdEquivTransposeMatrix`. -/
@[simp, grind =] lemma leftProdEquivTransposeMatrix_apply {V R : Type*} [Fintype V]
    [CommSemiring R] (A : HypermatrixLeftProd V R) (i j k : V) :
    (leftProdEquivTransposeMatrix V R A).val i (j, k) = tripleEntry A.val i j k := rfl

/-- Evaluation of `(leftProdEquivTransposeMatrix V R).symm`. -/
@[simp, grind =] lemma leftProdEquivTransposeMatrix_symm_apply {V R : Type*} [Fintype V]
    [CommSemiring R] (M : TransposeTernaryMatrix V (V × V) R) (idx : Fin 3 → V) :
    ((leftProdEquivTransposeMatrix V R).symm M).val idx = M.val (idx 0) (idx 1, idx 2) := rfl

/-- Explicit `TernaryAlgEquiv` identifying `HypermatrixRightProd V R` with
`TransposeTernaryMatrix (V × V) V R`. -/
def rightProdEquivTransposeMatrix (V R : Type*) [Fintype V] [CommSemiring R] :
    TernaryAlgEquiv R (HypermatrixRightProd V R) (TransposeTernaryMatrix (V × V) V R) where
  toFun A := ⟨Matrix.of fun p k ↦ tripleEntry A.val p.1 p.2 k⟩
  invFun M := ⟨fun idx ↦ M.val (idx 0, idx 1) (idx 2)⟩
  left_inv A := HypermatrixRightProd.ext <| tripleExt fun _ _ _ ↦ rfl
  right_inv M := TransposeTernaryMatrix.ext <| by ext ⟨_, _⟩ _; rfl
  map_add' _ _ := TransposeTernaryMatrix.ext <| by ext ⟨_, _⟩ _; rfl
  map_smul' _ _ := TransposeTernaryMatrix.ext <| by ext ⟨_, _⟩ _; rfl
  map_br' A B C := TransposeTernaryMatrix.ext <| by
    ext ⟨i, j⟩ k
    simp only [TransposeTernaryMatrix.val_br, HypermatrixRightProd.val_br,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, tripleEntry_def,
      ternaryProd₄_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
      Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Evaluation of `rightProdEquivTransposeMatrix`. -/
@[simp, grind =] lemma rightProdEquivTransposeMatrix_apply {V R : Type*} [Fintype V]
    [CommSemiring R] (A : HypermatrixRightProd V R) (i j k : V) :
    (rightProdEquivTransposeMatrix V R A).val (i, j) k = tripleEntry A.val i j k := rfl

/-- Evaluation of `(rightProdEquivTransposeMatrix V R).symm`. -/
@[simp, grind =] lemma rightProdEquivTransposeMatrix_symm_apply {V R : Type*} [Fintype V]
    [CommSemiring R] (M : TransposeTernaryMatrix (V × V) V R) (idx : Fin 3 → V) :
    ((rightProdEquivTransposeMatrix V R).symm M).val idx = M.val (idx 0, idx 1) (idx 2) := rfl

end MatrixAlgebraBridges

end WrapperAlgebras

/-! ### Section 4: Orthogonal group representation and product equivariance -/

section OrthogonalRep

private lemma orthogonalRep_mul_aux {V R : Type*} [Fintype V] [CommRing R]
    (G H : V → V → R) (A : V → V → V → R) (p q r : V) :
    (∑ i : V, ∑ j : V, ∑ k : V,
      (∑ a : V, G p a * H a i) * (∑ b : V, G q b * H b j) * (∑ c : V, G r c * H c k) *
        A i j k) =
      ∑ a : V, ∑ b : V, ∑ c : V, G p a * G q b * G r c *
        ∑ i : V, ∑ j : V, ∑ k : V, H a i * H b j * H c k * A i j k := by
  have hprod (x y z : V → R) : (∑ a : V, x a) * (∑ b : V, y b) * (∑ c : V, z c) =
      ∑ a : V, ∑ b : V, ∑ c : V, x a * y b * z c := by
    have hxy : (∑ a : V, x a) * (∑ b : V, y b) = ∑ a : V, ∑ b : V, x a * y b := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hxy, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hL (i j k : V) :
      (∑ a : V, G p a * H a i) * (∑ b : V, G q b * H b j) * (∑ c : V, G r c * H c k) * A i j k =
      ∑ a : V, ∑ b : V, ∑ c : V,
        G p a * H a i * (G q b * H b j) * (G r c * H c k) * A i j k := by
    rw [hprod, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  have hR (a b c : V) : G p a * G q b * G r c *
      (∑ i : V, ∑ j : V, ∑ k : V, H a i * H b j * H c k * A i j k) =
      ∑ i : V, ∑ j : V, ∑ k : V, G p a * G q b * G r c * (H a i * H b j * H c k * A i j k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hL, hR]; rw [sum_three_swap]; exact sum6_congr fun _ _ _ _ _ _ ↦ by ring

/-- Diagonal orthogonal group representation `g ↦ (g ⊗ g ⊗ g)` on `Hypermatrix 3 V R`:
`(g • A)_{prs} = ∑ i j k, g_{p i} g_{r j} g_{s k} A_{ijk}`. -/
def orthogonalRep (V R : Type*) [Fintype V] [DecidableEq V] [CommRing R] :
    Representation R (Matrix.orthogonalGroup V R) (Hypermatrix 3 V R) where
  toFun g :=
    { toFun := fun A m ↦
        ∑ i : V, ∑ j : V, ∑ k : V,
          g.val (m 0) i * g.val (m 1) j * g.val (m 2) k * tripleEntry A i j k
      map_add' := fun A B ↦ funext fun _ ↦ by
        simp [tripleEntry_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, tripleEntry_smul, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
        exact sum3_congr fun _ _ _ ↦ by ring }
  map_one' := LinearMap.ext fun A ↦ funext fun m ↦ by
    change (∑ i : V, ∑ j : V, ∑ k : V, (1 : Matrix V V R) (m 0) i *
      (1 : Matrix V V R) (m 1) j * (1 : Matrix V V R) (m 2) k * tripleEntry A i j k) = A m
    simp only [Matrix.one_apply, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, tripleEntry_def, tripleIdx_self]
  map_mul' g h := LinearMap.ext fun A ↦ funext fun m ↦ by
    change (∑ i : V, ∑ j : V, ∑ k : V,
      (g.val * h.val) (m 0) i * (g.val * h.val) (m 1) j * (g.val * h.val)
          (m 2) k * tripleEntry A i j k) =
      ∑ a : V, ∑ b : V, ∑ c : V, g.val (m 0) a * g.val (m 1) b * g.val (m 2) c *
        tripleEntry (fun idx ↦ ∑ i : V, ∑ j : V, ∑ k : V,
          h.val (idx 0) i * h.val (idx 1) j * h.val (idx 2) k * tripleEntry A i j k) a b c
    simp only [Matrix.mul_apply, tripleEntry_def, tripleIdx_zero, tripleIdx_one, tripleIdx_two]
    exact orthogonalRep_mul_aux g.val h.val (tripleEntry A) (m 0) (m 1) (m 2)

/-- Coordinate formula for `orthogonalRep V R g A` at multi-index `m : Fin 3 → V`. -/
theorem orthogonalRep_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A : Hypermatrix 3 V R) (m : Fin 3 → V) :
    orthogonalRep V R g A m =
      ∑ i : V, ∑ j : V, ∑ k : V,
        g.val (m 0) i * g.val (m 1) j * g.val (m 2) k * tripleEntry A i j k := rfl

/-- Entrywise formula for `tripleEntry (orthogonalRep V R g A) p r s`. -/
theorem orthogonalRep_entry {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A : Hypermatrix 3 V R) (p r s : V) :
    tripleEntry (orthogonalRep V R g A) p r s =
      ∑ i : V, ∑ j : V, ∑ k : V,
        g.val p i * g.val r j * g.val s k * tripleEntry A i j k := rfl

private lemma sum_orthogonal_col_mul {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (a b : V) :
    ∑ u : V, g.val u a * g.val u b = if a = b then 1 else 0 := by
  have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' V R).mp g.prop) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using hg

private lemma sum_orthogonal_pair {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : V → V → R) (hG : ∀ a b : V, ∑ u : V, G u a * G u b = if a = b then 1 else 0)
    (x y : V → R) :
    ∑ u : V, (∑ a : V, G u a * x a) * (∑ b : V, G u b * y b) = ∑ a : V, x a * y a := by
  have hexp (u : V) : (∑ a : V, G u a * x a) * (∑ b : V, G u b * y b) =
      ∑ a : V, ∑ b : V, G u a * x a * (G u b * y b) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  calc ∑ b : V, ∑ u : V, G u a * x a * (G u b * y b)
      = ∑ b : V, x a * y b * ∑ u : V, G u a * G u b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ b : V, x a * y b * (if a = b then 1 else 0) := by simp_rw [hG]
    _ = x a * y a := by simp

private lemma sum_orthogonal_pair2 {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : V → V → R) (hG : ∀ a b : V, ∑ u : V, G u a * G u b = if a = b then 1 else 0)
    (F H : V → V → R) :
    ∑ u : V, ∑ v : V,
      (∑ l : V, G u l * ∑ m : V, G v m * F l m) *
      (∑ l : V, G u l * ∑ m : V, G v m * H l m) =
      ∑ l : V, ∑ m : V, F l m * H l m := by
  rw [Finset.sum_comm]
  calc ∑ v : V, ∑ u : V,
        (∑ l : V, G u l * ∑ m : V, G v m * F l m) *
        (∑ l : V, G u l * ∑ m : V, G v m * H l m)
      = ∑ v : V, ∑ l : V, (∑ m : V, G v m * F l m) * (∑ m : V, G v m * H l m) :=
        Finset.sum_congr rfl fun _ _ ↦ sum_orthogonal_pair G hG _ _
    _ = ∑ l : V, ∑ v : V, (∑ m : V, G v m * F l m) * (∑ m : V, G v m * H l m) := Finset.sum_comm
    _ = ∑ l : V, ∑ m : V, F l m * H l m :=
        Finset.sum_congr rfl fun _ _ ↦ sum_orthogonal_pair G hG _ _

private lemma orthogonal_contract_left {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : V → V → R) (hG : ∀ a b : V, ∑ u : V, G u a * G u b = if a = b then 1 else 0)
    (A B C : V → V → V → R) (p r s : V) :
    (∑ u : V, ∑ v : V, ∑ w : V,
      (∑ i : V, ∑ l : V, ∑ m : V, G p i * G u l * G v m * A i l m) *
      (∑ n : V, ∑ l : V, ∑ m : V, G w n * G u l * G v m * B n l m) *
      (∑ n : V, ∑ j : V, ∑ k : V, G w n * G r j * G s k * C n j k)) =
      ∑ i : V, ∑ j : V, ∑ k : V, G p i * G r j * G s k *
        ∑ l : V, ∑ m : V, ∑ n : V, A i l m * B n l m * C n j k := by
  have hrewA (u v : V) : (∑ i : V, ∑ l : V, ∑ m : V, G p i * G u l * G v m * A i l m) =
      ∑ l : V, G u l * ∑ m : V, G v m * ∑ i : V, G p i * A i l m := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hrewB (u v w : V) : (∑ n : V, ∑ l : V, ∑ m : V, G w n * G u l * G v m * B n l m) =
      ∑ l : V, G u l * ∑ m : V, G v m * ∑ n : V, G w n * B n l m := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hrewC (w : V) : (∑ n : V, ∑ j : V, ∑ k : V, G w n * G r j * G s k * C n j k) =
      ∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrewA, hrewB, hrewC]
  calc _ = ∑ w : V, (∑ u : V, ∑ v : V,
            (∑ l : V, G u l * ∑ m : V, G v m * ∑ i : V, G p i * A i l m) *
            (∑ l : V, G u l * ∑ m : V, G v m * ∑ n : V, G w n * B n l m)) *
          (∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k) := by
          rw [← sum_one_in_two]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; symm
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ w : V,
          (∑ l : V, ∑ m : V, (∑ i : V, G p i * A i l m) * (∑ n : V, G w n * B n l m)) *
          (∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sum_orthogonal_pair2 G hG]
    _ = ∑ l : V, ∑ m : V, (∑ i : V, G p i * A i l m) *
          ∑ w : V, (∑ n : V, G w n * B n l m) *
            (∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k) := by
          have hs1 (w : V) :
              (∑ l : V, ∑ m : V, (∑ i : V, G p i * A i l m) * (∑ n : V, G w n * B n l m)) *
                (∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k) =
              ∑ l : V, ∑ m : V, (∑ i : V, G p i * A i l m) * ((∑ n : V, G w n * B n l m) *
                (∑ n : V, G w n * ∑ j : V, ∑ k : V, G r j * G s k * C n j k)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          simp_rw [hs1]; rw [sum_one_in_two]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm
    _ = ∑ l : V, ∑ m : V, ∑ n : V, (∑ i : V, G p i * A i l m) * B n l m *
          (∑ j : V, ∑ k : V, G r j * G s k * C n j k) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_orthogonal_pair G hG, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    _ = _ := by
          have hL (l m n : V) :
              (∑ i : V, G p i * A i l m) * B n l m * (∑ j : V, ∑ k : V, G r j * G s k * C n j k) =
              ∑ i : V, ∑ j : V, ∑ k : V,
                G p i * A i l m * B n l m * (G r j * G s k * C n j k) := by
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          have hR (i j k : V) : G p i * G r j * G s k *
              (∑ l : V, ∑ m : V, ∑ n : V, A i l m * B n l m * C n j k) =
              ∑ l : V, ∑ m : V, ∑ n : V, G p i * G r j * G s k * (A i l m * B n l m * C n j k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          simp_rw [hL, hR]; rw [sum_three_swap]; exact sum6_congr fun _ _ _ _ _ _ ↦ by ring

private lemma orthogonal_contract_right {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : V → V → R) (hG : ∀ a b : V, ∑ u : V, G u a * G u b = if a = b then 1 else 0)
    (A B C : V → V → V → R) (p r s : V) :
    (∑ u : V, ∑ v : V, ∑ w : V,
      (∑ i : V, ∑ j : V, ∑ l : V, G p i * G r j * G u l * A i j l) *
      (∑ m : V, ∑ n : V, ∑ l : V, G v m * G w n * G u l * B m n l) *
      (∑ m : V, ∑ n : V, ∑ k : V, G v m * G w n * G s k * C m n k)) =
      ∑ i : V, ∑ j : V, ∑ k : V, G p i * G r j * G s k *
        ∑ l : V, ∑ m : V, ∑ n : V, A i j l * B m n l * C m n k := by
  have h1 (u : V) : (∑ i : V, ∑ j : V, ∑ l : V, G p i * G r j * G u l * A i j l) =
      ∑ l : V, ∑ i : V, ∑ j : V, G u l * G p i * G r j * A i j l := by
    rw [← sum_one_in_two]; exact sum3_congr fun _ _ _ ↦ by ring
  have h2 (u v w : V) : (∑ m : V, ∑ n : V, ∑ l : V, G v m * G w n * G u l * B m n l) =
      ∑ l : V, ∑ m : V, ∑ n : V, G u l * G v m * G w n * B m n l := by
    rw [← sum_one_in_two]; exact sum3_congr fun _ _ _ ↦ by ring
  have h3 (v w : V) : (∑ m : V, ∑ n : V, ∑ k : V, G v m * G w n * G s k * C m n k) =
      ∑ k : V, ∑ m : V, ∑ n : V, G s k * G v m * G w n * C m n k := by
    rw [← sum_one_in_two]; exact sum3_congr fun _ _ _ ↦ by ring
  simp_rw [h1, h2, h3]
  have hswap : (∑ u : V, ∑ v : V, ∑ w : V,
      (∑ l : V, ∑ i : V, ∑ j : V, G u l * G p i * G r j * A i j l) *
      (∑ l : V, ∑ m : V, ∑ n : V, G u l * G v m * G w n * B m n l) *
      (∑ k : V, ∑ m : V, ∑ n : V, G s k * G v m * G w n * C m n k)) =
      ∑ v : V, ∑ w : V, ∑ u : V,
        (∑ k : V, ∑ m : V, ∑ n : V, G s k * G v m * G w n * C m n k) *
        (∑ l : V, ∑ m : V, ∑ n : V, G u l * G v m * G w n * B m n l) *
        (∑ l : V, ∑ i : V, ∑ j : V, G u l * G p i * G r j * A i j l) := by
    rw [sum_one_in_two]; exact sum3_congr fun _ _ _ ↦ by ring
  rw [hswap, orthogonal_contract_left G hG (fun k m n ↦ C m n k) (fun l m n ↦ B m n l)
    (fun l i j ↦ A i j l) s p r, sum_one_in_two]
  refine sum3_congr fun i j k ↦ ?_; rw [← sum_one_in_two]; congr 1
  · ring
  · exact sum3_congr fun _ _ _ ↦ by ring

/-- Orthogonal equivariance of `ternaryProd₁`. -/
theorem orthogonalRep_ternaryProd₁ {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A B C : Hypermatrix 3 V R) :
    orthogonalRep V R g (ternaryProd₁ A B C) =
      ternaryProd₁ (orthogonalRep V R g A) (orthogonalRep V R g B) (orthogonalRep V R g C) := by
  refine tripleExt fun p r s ↦ ?_; symm
  simp only [tripleEntry_def, ternaryProd₁_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    orthogonalRep_apply]
  exact orthogonal_contract_left g.val (sum_orthogonal_col_mul g)
    (tripleEntry A) (tripleEntry B) (tripleEntry C) p r s

/-- Orthogonal equivariance of `ternaryProd₂`. -/
theorem orthogonalRep_ternaryProd₂ {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A B C : Hypermatrix 3 V R) :
    orthogonalRep V R g (ternaryProd₂ A B C) =
      ternaryProd₂ (orthogonalRep V R g A) (orthogonalRep V R g B) (orthogonalRep V R g C) := by
  refine tripleExt fun p r s ↦ ?_; symm
  simp only [tripleEntry_def, ternaryProd₂_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    orthogonalRep_apply]
  have hB (w v u : V) :
      (∑ n : V, ∑ m : V, ∑ l : V, g.val w n * g.val v m * g.val u l * B (tripleIdx n m l)) =
      ∑ n : V, ∑ l : V, ∑ m : V, g.val w n * g.val u l * g.val v m * B (tripleIdx n m l) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hB]
  exact orthogonal_contract_left g.val (sum_orthogonal_col_mul g)
    (tripleEntry A) (fun n l m ↦ tripleEntry B n m l) (tripleEntry C) p r s

/-- Orthogonal equivariance of `ternaryProd₃`. -/
theorem orthogonalRep_ternaryProd₃ {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A B C : Hypermatrix 3 V R) :
    orthogonalRep V R g (ternaryProd₃ A B C) =
      ternaryProd₃ (orthogonalRep V R g A) (orthogonalRep V R g B) (orthogonalRep V R g C) := by
  refine tripleExt fun p r s ↦ ?_; symm
  simp only [tripleEntry_def, ternaryProd₃_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    orthogonalRep_apply]
  have hB (w v u : V) :
      (∑ n : V, ∑ m : V, ∑ l : V, g.val w n * g.val v m * g.val u l * B (tripleIdx n m l)) =
      ∑ m : V, ∑ n : V, ∑ l : V, g.val v m * g.val w n * g.val u l * B (tripleIdx n m l) := by
    rw [Finset.sum_comm]; exact sum3_congr fun _ _ _ ↦ by ring
  simp_rw [hB]
  exact orthogonal_contract_right g.val (sum_orthogonal_col_mul g)
    (tripleEntry A) (fun m n l ↦ tripleEntry B n m l) (tripleEntry C) p r s

/-- Orthogonal equivariance of `ternaryProd₄`. -/
theorem orthogonalRep_ternaryProd₄ {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) (A B C : Hypermatrix 3 V R) :
    orthogonalRep V R g (ternaryProd₄ A B C) =
      ternaryProd₄ (orthogonalRep V R g A) (orthogonalRep V R g B) (orthogonalRep V R g C) := by
  refine tripleExt fun p r s ↦ ?_; symm
  simp only [tripleEntry_def, ternaryProd₄_apply, tripleIdx_zero, tripleIdx_one, tripleIdx_two,
    orthogonalRep_apply]
  exact orthogonal_contract_right g.val (sum_orthogonal_col_mul g)
    (tripleEntry A) (tripleEntry B) (tripleEntry C) p r s

/-- Auxiliary constructor bundling `orthogonalRep V R g` as a `TernaryAlgEquiv` on a hypermatrix
wrapper type `H`. -/
def mkOrthogonalEquiv {V R H : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [AddCommMonoid H] [Module R H] [Ternar H]
    (mk : Hypermatrix 3 V R → H) (val : H → Hypermatrix 3 V R)
    (hmk : ∀ A, val (mk A) = A) (hval : ∀ x, mk (val x) = x)
    (hadd : ∀ x y, val (x + y) = val x + val y) (hsmul : ∀ (r : R) x, val (r • x) = r • val x)
    (g : Matrix.orthogonalGroup V R)
    (br_eq : ∀ x y z, val (Ternar.br x y z) =
      orthogonalRep V R g⁻¹ (val (Ternar.br (mk (orthogonalRep V R g (val x)))
        (mk (orthogonalRep V R g (val y))) (mk (orthogonalRep V R g (val z)))))) :
    TernaryAlgEquiv R H H where
  toFun A := mk (orthogonalRep V R g (val A))
  invFun A := mk (orthogonalRep V R g⁻¹ (val A))
  left_inv A := by dsimp; rw [hmk, Representation.inv_self_apply, hval]
  right_inv A := by dsimp; rw [hmk, Representation.self_inv_apply, hval]
  map_add' A B := by
    rw [← hval (mk (orthogonalRep V R g (val A)) + mk (orthogonalRep V R g (val B)))]
    apply congrArg mk
    rw [hadd, (orthogonalRep V R g).map_add, hadd, hmk, hmk]
  map_smul' r A := by
    simp only [RingHom.id_apply]
    rw [← hval (r • mk (orthogonalRep V R g (val A)))]
    apply congrArg mk
    rw [hsmul, (orthogonalRep V R g).map_smul, hsmul, hmk]
  map_br' A B C := by
    have h := congrArg (fun X ↦ mk (orthogonalRep V R g X)) (br_eq A B C)
    simp only [Representation.self_inv_apply, hval] at h; exact h

/-- Bundled `TernaryAlgEquiv` automorphism of `HypermatrixLeftProd V R` induced by `g`. -/
def HypermatrixLeftProd.orthogonalEquiv (V R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) :
    TernaryAlgEquiv R (HypermatrixLeftProd V R) (HypermatrixLeftProd V R) :=
  mkOrthogonalEquiv HypermatrixLeftProd.mk HypermatrixLeftProd.val (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) g fun A B C ↦ by
    simp only [HypermatrixLeftProd.val_br, ← orthogonalRep_ternaryProd₁,
      Representation.inv_self_apply]

/-- Right biunit transport under `HypermatrixLeftProd.orthogonalEquiv`. -/
theorem HypermatrixLeftProd.isRightBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixLeftProd V R} :
    Semiheap.IsRightBiunit (HypermatrixLeftProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsRightBiunit e :=
  (HypermatrixLeftProd.orthogonalEquiv V R g).isRightBiunit_map_iff

/-- Left biunit transport under `HypermatrixLeftProd.orthogonalEquiv`. -/
theorem HypermatrixLeftProd.isLeftBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixLeftProd V R} :
    Semiheap.IsLeftBiunit (HypermatrixLeftProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsLeftBiunit e :=
  (HypermatrixLeftProd.orthogonalEquiv V R g).isLeftBiunit_map_iff

/-- Two-sided biunit transport under `HypermatrixLeftProd.orthogonalEquiv`. -/
theorem HypermatrixLeftProd.isBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixLeftProd V R} :
    Semiheap.IsBiunit (HypermatrixLeftProd.orthogonalEquiv V R g e) ↔ Semiheap.IsBiunit e :=
  (HypermatrixLeftProd.orthogonalEquiv V R g).isBiunit_map_iff

/-- Bundled `TernaryAlgEquiv` automorphism of `HypermatrixLeftSwapProd V R` induced by `g`. -/
def HypermatrixLeftSwapProd.orthogonalEquiv (V R : Type*) [Fintype V] [DecidableEq V]
    [CommRing R] (g : Matrix.orthogonalGroup V R) :
    TernaryAlgEquiv R (HypermatrixLeftSwapProd V R) (HypermatrixLeftSwapProd V R) :=
  mkOrthogonalEquiv HypermatrixLeftSwapProd.mk HypermatrixLeftSwapProd.val (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) g fun A B C ↦ by
    simp only [HypermatrixLeftSwapProd.val_br, ← orthogonalRep_ternaryProd₂,
      Representation.inv_self_apply]

/-- Right biunit transport under `HypermatrixLeftSwapProd.orthogonalEquiv`. -/
theorem HypermatrixLeftSwapProd.isRightBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixLeftSwapProd V R} :
    Semiheap.IsRightBiunit (HypermatrixLeftSwapProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsRightBiunit e :=
  (HypermatrixLeftSwapProd.orthogonalEquiv V R g).isRightBiunit_map_iff

/-- Left biunit transport under `HypermatrixLeftSwapProd.orthogonalEquiv`. -/
theorem HypermatrixLeftSwapProd.isLeftBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixLeftSwapProd V R} :
    Semiheap.IsLeftBiunit (HypermatrixLeftSwapProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsLeftBiunit e :=
  (HypermatrixLeftSwapProd.orthogonalEquiv V R g).isLeftBiunit_map_iff

/-- Two-sided biunit transport under `HypermatrixLeftSwapProd.orthogonalEquiv`. -/
theorem HypermatrixLeftSwapProd.isBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixLeftSwapProd V R} :
    Semiheap.IsBiunit (HypermatrixLeftSwapProd.orthogonalEquiv V R g e) ↔ Semiheap.IsBiunit e :=
  (HypermatrixLeftSwapProd.orthogonalEquiv V R g).isBiunit_map_iff

/-- Bundled `TernaryAlgEquiv` automorphism of `HypermatrixRightSwapProd V R` induced by `g`. -/
def HypermatrixRightSwapProd.orthogonalEquiv (V R : Type*) [Fintype V] [DecidableEq V]
    [CommRing R] (g : Matrix.orthogonalGroup V R) :
    TernaryAlgEquiv R (HypermatrixRightSwapProd V R) (HypermatrixRightSwapProd V R) :=
  mkOrthogonalEquiv HypermatrixRightSwapProd.mk HypermatrixRightSwapProd.val (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) g fun A B C ↦ by
    simp only [HypermatrixRightSwapProd.val_br, ← orthogonalRep_ternaryProd₃,
      Representation.inv_self_apply]

/-- Right biunit transport under `HypermatrixRightSwapProd.orthogonalEquiv`. -/
theorem HypermatrixRightSwapProd.isRightBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixRightSwapProd V R} :
    Semiheap.IsRightBiunit (HypermatrixRightSwapProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsRightBiunit e :=
  (HypermatrixRightSwapProd.orthogonalEquiv V R g).isRightBiunit_map_iff

/-- Left biunit transport under `HypermatrixRightSwapProd.orthogonalEquiv`. -/
theorem HypermatrixRightSwapProd.isLeftBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixRightSwapProd V R} :
    Semiheap.IsLeftBiunit (HypermatrixRightSwapProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsLeftBiunit e :=
  (HypermatrixRightSwapProd.orthogonalEquiv V R g).isLeftBiunit_map_iff

/-- Two-sided biunit transport under `HypermatrixRightSwapProd.orthogonalEquiv`. -/
theorem HypermatrixRightSwapProd.isBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R)
    {e : HypermatrixRightSwapProd V R} :
    Semiheap.IsBiunit (HypermatrixRightSwapProd.orthogonalEquiv V R g e) ↔ Semiheap.IsBiunit e :=
  (HypermatrixRightSwapProd.orthogonalEquiv V R g).isBiunit_map_iff

/-- Bundled `TernaryAlgEquiv` automorphism of `HypermatrixRightProd V R` induced by `g`. -/
def HypermatrixRightProd.orthogonalEquiv (V R : Type*) [Fintype V] [DecidableEq V] [CommRing R]
    (g : Matrix.orthogonalGroup V R) :
    TernaryAlgEquiv R (HypermatrixRightProd V R) (HypermatrixRightProd V R) :=
  mkOrthogonalEquiv HypermatrixRightProd.mk HypermatrixRightProd.val (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) g fun A B C ↦ by
    simp only [HypermatrixRightProd.val_br, ← orthogonalRep_ternaryProd₄,
      Representation.inv_self_apply]

/-- Right biunit transport under `HypermatrixRightProd.orthogonalEquiv`. -/
theorem HypermatrixRightProd.isRightBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixRightProd V R} :
    Semiheap.IsRightBiunit (HypermatrixRightProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsRightBiunit e :=
  (HypermatrixRightProd.orthogonalEquiv V R g).isRightBiunit_map_iff

/-- Left biunit transport under `HypermatrixRightProd.orthogonalEquiv`. -/
theorem HypermatrixRightProd.isLeftBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixRightProd V R} :
    Semiheap.IsLeftBiunit (HypermatrixRightProd.orthogonalEquiv V R g e) ↔
      Semiheap.IsLeftBiunit e :=
  (HypermatrixRightProd.orthogonalEquiv V R g).isLeftBiunit_map_iff

/-- Two-sided biunit transport under `HypermatrixRightProd.orthogonalEquiv`. -/
theorem HypermatrixRightProd.isBiunit_orthogonalEquiv_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (g : Matrix.orthogonalGroup V R) {e : HypermatrixRightProd V R} :
    Semiheap.IsBiunit (HypermatrixRightProd.orthogonalEquiv V R g e) ↔ Semiheap.IsBiunit e :=
  (HypermatrixRightProd.orthogonalEquiv V R g).isBiunit_map_iff

end OrthogonalRep

end

end Hypermatrix
