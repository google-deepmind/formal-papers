module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Krylov--Tuganbaev Formal Matrix Rings of Arbitrary Finite Order

This module defines Krylov--Tuganbaev formal matrix pairings `Ring.FormalMatrixPairing` over an
arbitrary index type `ι`, the associated formal matrix rings `Ring.FormalMatrix` of arbitrary finite
order (`[Fintype ι] [DecidableEq ι]`), their coordinatewise ring/module/algebra structures, their
diagonal corner idempotents and corner ring isomorphisms, subsingleton/nontriviality criteria,
reindexing equivalences, and canonical matrix and block-matrix formal matrix pairings.

## Main declarations

* `Ring.FormalMatrixPairing`, `Ring.FormalMatrix`
* `Ring.FormalMatrix.instRing`, `Ring.FormalMatrix.instModule`, `Ring.FormalMatrix.instAlgebra`
* `Ring.FormalMatrix.diagIdem`, `Ring.FormalMatrix.isIdempotentElem_diagIdem`,
  `Ring.FormalMatrix.orthogonalIdempotents_diagIdem`,
  `Ring.FormalMatrix.completeOrthogonalIdempotents_diagIdem`,
  `Ring.FormalMatrix.diagIdem_mul_mul_diagIdem`, `Ring.FormalMatrix.diagCornerRingEquiv`
* `Ring.FormalMatrix.subsingleton_iff`, `Ring.FormalMatrix.nontrivial_iff`
* `Ring.FormalMatrixPairing.reindex`, `Ring.FormalMatrix.reindexRingEquiv`
* `Ring.FormalMatrixPairing.ofMatrix`, `Ring.FormalMatrix.matrixRingEquiv`,
  `Ring.FormalMatrixPairing.ofBlockMatrix`

## References

* Valeriya Kirova, *Formal Matrix Rings with the Involution Property*, arXiv:2610.04709 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MulOpposite

namespace Ring

/-! ### 1. Formal Matrix Pairings -/

/-- A Krylov--Tuganbaev formal matrix pairing on an index type `ι` with diagonal rings `R i` and
off-diagonal `(R i, R j)`-bimodules `M i j` (`i ≠ j`), consisting of bi-additive diagonal pairings
`mulDiag : M i j →+ M j i →+ R i` and off-diagonal pairings `mulOff : M i j →+ M j k →+ M i k`
satisfying bimodule linearity, balancing, and mixed associativity. -/
@[ext]
structure FormalMatrixPairing {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)]
    (M : ι → ι → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
    [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] where
  /-- Bi-additive pairing `M i j →+ M j i →+ R i` for `i ≠ j`. -/
  mulDiag : ∀ {i j : ι}, i ≠ j → M i j →+ M j i →+ R i
  /-- Bi-additive off-diagonal pairing `M i j →+ M j k →+ M i k` for `i ≠ j`, `j ≠ k`, `i ≠ k`. -/
  mulOff : ∀ {i j k : ι}, i ≠ j → j ≠ k → i ≠ k → M i j →+ M j k →+ M i k
  /-- Left `R i`-linearity of `mulDiag`. -/
  mulDiag_smul_left : ∀ {i j : ι} (hij : i ≠ j) (r : R i) (x : M i j) (y : M j i),
    mulDiag hij (r • x) y = r * mulDiag hij x y
  /-- Right `R i`-linearity of `mulDiag`. -/
  mulDiag_smul_right : ∀ {i j : ι} (hij : i ≠ j) (r : R i) (x : M i j) (y : M j i),
    mulDiag hij x (op r • y) = mulDiag hij x y * r
  /-- `R j`-balancing of `mulDiag`. -/
  mulDiag_balance : ∀ {i j : ι} (hij : i ≠ j) (s : R j) (x : M i j) (y : M j i),
    mulDiag hij (op s • x) y = mulDiag hij x (s • y)
  /-- Left `R i`-linearity of `mulOff`. -/
  mulOff_smul_left : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r : R i)
    (x : M i j) (y : M j k), mulOff hij hjk hik (r • x) y = r • mulOff hij hjk hik x y
  /-- Right `R k`-linearity of `mulOff`. -/
  mulOff_smul_right : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t : R k)
    (x : M i j) (y : M j k), mulOff hij hjk hik x (op t • y) = op t • mulOff hij hjk hik x y
  /-- `R j`-balancing of `mulOff`. -/
  mulOff_balance : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s : R j)
    (x : M i j) (y : M j k), mulOff hij hjk hik (op s • x) y = mulOff hij hjk hik x (s • y)
  /-- Mixed associativity `(x · y) · z = x · (y · z)` in `M i j` via `mulDiag`. -/
  assoc_diag_self : ∀ {i j : ι} (hij : i ≠ j) (x : M i j) (y : M j i) (z : M i j),
    mulDiag hij x y • z = op (mulDiag hij.symm y z) • x
  /-- Mixed associativity `(x · y) · z = x · (y · z)` in `M i l` (`i ≠ j`, `j ≠ l`, `i ≠ l`). -/
  assoc_diag_off : ∀ {i j l : ι} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (x : M i j) (y : M j i) (z : M i l),
    mulDiag hij x y • z = mulOff hij hjl hil x (mulOff hij.symm hil hjl y z)
  /-- Mixed associativity `(x · y) · z = x · (y · z)` in `M i j` (`i ≠ j`, `j ≠ k`, `i ≠ k`). -/
  assoc_off_diag : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : M i j) (y : M j k) (z : M k j),
    mulOff hik hjk.symm hij (mulOff hij hjk hik x y) z = op (mulDiag hjk y z) • x
  /-- Mixed associativity `(x · y) · z = x · (y · z)` in `R i` (`i ≠ j`, `j ≠ k`, `i ≠ k`). -/
  assoc_off_self : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x : M i j)
    (y : M j k) (z : M k i),
    mulDiag hik (mulOff hij hjk hik x y) z = mulDiag hij x (mulOff hjk hik.symm hij.symm y z)
  /-- Mixed associativity `(x · y) · z = x · (y · z)` in `M i l` for distinct pairs. -/
  assoc_off_off : ∀ {i j k l : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hkl : k ≠ l)
    (hjl : j ≠ l) (hil : i ≠ l) (x : M i j) (y : M j k) (z : M k l),
    mulOff hik hkl hil (mulOff hij hjk hik x y) z = mulOff hij hjl hil x (mulOff hjk hkl hjl y z)

/-! ### 2. Formal Matrices and Coordinate Operations -/

/-- A formal matrix associated to a pairing `C : FormalMatrixPairing R M`, storing diagonal
entries `diag i : R i` and off-diagonal entries `offDiag i j hij : M i j` (`i ≠ j`). -/
@[ext]
structure FormalMatrix {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] (C : FormalMatrixPairing R M) where
  /-- Diagonal `(i, i)` entry in `R i`. -/
  diag : ∀ i : ι, R i
  /-- Off-diagonal `(i, j)` entry (`i ≠ j`) in `M i j`. -/
  offDiag : ∀ i j : ι, i ≠ j → M i j

namespace FormalMatrix
section BasicOps
variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] {C : FormalMatrixPairing R M}

/-- Zero formal matrix in `FormalMatrix C`. -/
instance instZero : Zero (FormalMatrix C) where zero := ⟨0, fun _ _ _ ↦ 0⟩

/-- Inhabited instance for `FormalMatrix C` via `0`. -/
instance instInhabited : Inhabited (FormalMatrix C) where default := 0

/-- Identity formal matrix in `FormalMatrix C`, with `1` on the diagonal and `0` off-diagonal. -/
instance instOne : One (FormalMatrix C) where one := ⟨1, fun _ _ _ ↦ 0⟩

/-- Coordinatewise addition on `FormalMatrix C`. -/
instance instAdd : Add (FormalMatrix C) where
  add x y := ⟨fun i ↦ x.diag i + y.diag i, fun i j hij ↦ x.offDiag i j hij + y.offDiag i j hij⟩

/-- Coordinatewise negation on `FormalMatrix C`. -/
instance instNeg : Neg (FormalMatrix C) where
  neg x := ⟨fun i ↦ -x.diag i, fun i j hij ↦ -x.offDiag i j hij⟩

/-- Coordinatewise subtraction on `FormalMatrix C`. -/
instance instSub : Sub (FormalMatrix C) where
  sub x y := ⟨fun i ↦ x.diag i - y.diag i, fun i j hij ↦ x.offDiag i j hij - y.offDiag i j hij⟩

/-- Natural-number scalar cast `n ↦ diag(n, ..., n)` on `FormalMatrix C`. -/
instance instNatCast : NatCast (FormalMatrix C) where
  natCast n := ⟨fun _ ↦ n, fun _ _ _ ↦ 0⟩

/-- Integer scalar cast `z ↦ diag(z, ..., z)` on `FormalMatrix C`. -/
instance instIntCast : IntCast (FormalMatrix C) where
  intCast z := ⟨fun _ ↦ z, fun _ _ _ ↦ 0⟩

/-- Coordinatewise `k`-scalar action on `FormalMatrix C`. -/
instance instSMul {k : Type*} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)] :
    SMul k (FormalMatrix C) where
  smul s x := ⟨fun i ↦ s • x.diag i, fun i j hij ↦ s • x.offDiag i j hij⟩

@[simp, grind =] theorem zero_diag (i : ι) : (0 : FormalMatrix C).diag i = 0 := rfl

@[simp, grind =] theorem zero_offDiag (i j : ι) (hij : i ≠ j) :
    (0 : FormalMatrix C).offDiag i j hij = 0 := rfl

@[simp, grind =] theorem one_diag (i : ι) : (1 : FormalMatrix C).diag i = 1 := rfl

@[simp, grind =] theorem one_offDiag (i j : ι) (hij : i ≠ j) :
    (1 : FormalMatrix C).offDiag i j hij = 0 := rfl

@[simp, grind =] theorem add_diag (x y : FormalMatrix C) (i : ι) :
    (x + y).diag i = x.diag i + y.diag i := rfl

@[simp, grind =] theorem add_offDiag (x y : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (x + y).offDiag i j hij = x.offDiag i j hij + y.offDiag i j hij := rfl

@[simp, grind =] theorem neg_diag (x : FormalMatrix C) (i : ι) : (-x).diag i = -x.diag i := rfl

@[simp, grind =] theorem neg_offDiag (x : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (-x).offDiag i j hij = -x.offDiag i j hij := rfl

@[simp, grind =] theorem sub_diag (x y : FormalMatrix C) (i : ι) :
    (x - y).diag i = x.diag i - y.diag i := rfl

@[simp, grind =] theorem sub_offDiag (x y : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (x - y).offDiag i j hij = x.offDiag i j hij - y.offDiag i j hij := rfl

@[simp, grind =] theorem natCast_diag (n : ℕ) (i : ι) : (n : FormalMatrix C).diag i = n := rfl

@[simp, grind =] theorem natCast_offDiag (n : ℕ) (i j : ι) (hij : i ≠ j) :
    (n : FormalMatrix C).offDiag i j hij = 0 := rfl

@[simp, grind =] theorem intCast_diag (z : ℤ) (i : ι) : (z : FormalMatrix C).diag i = z := rfl

@[simp, grind =] theorem intCast_offDiag (z : ℤ) (i j : ι) (hij : i ≠ j) :
    (z : FormalMatrix C).offDiag i j hij = 0 := rfl

@[simp, grind =] theorem smul_diag {k : Type*} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)]
    (s : k) (x : FormalMatrix C) (i : ι) : (s • x).diag i = s • x.diag i := rfl

@[simp, grind =] theorem smul_offDiag {k : Type*} [∀ i, SMul k (R i)] [∀ i j, SMul k (M i j)]
    (s : k) (x : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (s • x).offDiag i j hij = s • x.offDiag i j hij := rfl

/-- Additive commutative group structure on `FormalMatrix C`. -/
instance instAddCommGroup : AddCommGroup (FormalMatrix C) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := ⟨fun i ↦ n • x.diag i, fun i j hij ↦ n • x.offDiag i j hij⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul z x := ⟨fun i ↦ z • x.diag i, fun i j hij ↦ z • x.offDiag i j hij⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by
    ext <;> simp only [smul_diag, smul_offDiag, add_diag, add_offDiag, Nat.cast_succ, add_zsmul,
      one_zsmul, add_comm]
  zsmul_neg' _ _ := by
    ext <;> simp only [smul_diag, smul_offDiag, neg_diag, neg_offDiag, negSucc_zsmul,
      Nat.succ_eq_add_one, natCast_zsmul]
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

@[simp, grind =] theorem nsmul_diag (n : ℕ) (x : FormalMatrix C) (i : ι) :
    (n • x).diag i = n • x.diag i := rfl

@[simp, grind =] theorem nsmul_offDiag (n : ℕ) (x : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (n • x).offDiag i j hij = n • x.offDiag i j hij := rfl

@[simp, grind =] theorem zsmul_diag (z : ℤ) (x : FormalMatrix C) (i : ι) :
    (z • x).diag i = z • x.diag i := rfl

@[simp, grind =] theorem zsmul_offDiag (z : ℤ) (x : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (z • x).offDiag i j hij = z • x.offDiag i j hij := rfl

/-- Coordinatewise `k`-module structure on `FormalMatrix C`. -/
instance instModule {k : Type*} [Semiring k] [∀ i, Module k (R i)] [∀ i j, Module k (M i j)] :
    Module k (FormalMatrix C) where
  one_smul _ := by ext <;> exact one_smul k _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul k _

@[simp, grind =] theorem sum_diag {α : Type*} (s : Finset α) (f : α → FormalMatrix C) (i : ι) :
    (∑ a ∈ s, f a).diag i = ∑ a ∈ s, (f a).diag i :=
  map_sum (AddMonoidHom.mk ⟨fun x : FormalMatrix C ↦ x.diag i, rfl⟩ fun _ _ ↦ rfl) f s

@[simp, grind =] theorem sum_offDiag {α : Type*} (s : Finset α) (f : α → FormalMatrix C)
    (i j : ι) (hij : i ≠ j) :
    (∑ a ∈ s, f a).offDiag i j hij = ∑ a ∈ s, (f a).offDiag i j hij :=
  map_sum (AddMonoidHom.mk ⟨fun x : FormalMatrix C ↦ x.offDiag i j hij, rfl⟩ fun _ _ ↦ rfl) f s

private lemma dite_mulDiag_left {i j : ι} (hij : i ≠ j) (P : Prop) [Decidable P] (a : P → M i j)
    (b : M j i) : C.mulDiag hij (if h : P then a h else 0) b =
      if h : P then C.mulDiag hij (a h) b else 0 := by by_cases h : P <;> simp [h]

private lemma dite_mulDiag_right {i j : ι} (hij : i ≠ j) (a : M i j) (P : Prop) [Decidable P]
    (b : P → M j i) : C.mulDiag hij a (if h : P then b h else 0) =
      if h : P then C.mulDiag hij a (b h) else 0 := by by_cases h : P <;> simp [h]

private lemma dite_mulOff_left {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (P : Prop)
    [Decidable P] (a : P → M i j) (b : M j k) : C.mulOff hij hjk hik (if h : P then a h else 0) b =
      if h : P then C.mulOff hij hjk hik (a h) b else 0 := by by_cases h : P <;> simp [h]

private lemma dite_mulOff_right {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : M i j)
    (P : Prop) [Decidable P] (b : P → M j k) : C.mulOff hij hjk hik a (if h : P then b h else 0) =
      if h : P then C.mulOff hij hjk hik a (b h) else 0 := by by_cases h : P <;> simp [h]

private lemma dite_smul_left {A B : Type*} [Zero A] [Zero B] [SMulWithZero A B] (P : Prop)
    [Decidable P] (r : P → A) (m : B) :
    (if h : P then r h else 0) • m = if h : P then r h • m else 0 := by by_cases h : P <;> simp [h]

private lemma dite_smul_right {A B : Type*} [Zero B] [SMulZeroClass A B] (r : A) (P : Prop)
    [Decidable P] (m : P → B) :
    r • (if h : P then m h else 0) = if h : P then r • m h else 0 := by by_cases h : P <;> simp [h]

private lemma op_dite_zero {A : Type*} [Zero A] (P : Prop) [Decidable P] (r : P → A) :
    op (if h : P then r h else 0) = if h : P then op (r h) else 0 := by by_cases h : P <;> simp [h]

private lemma op_sum_eq {α A : Type*} [AddCommMonoid A] (s : Finset α) (f : α → A) :
    op (∑ a ∈ s, f a) = ∑ a ∈ s, op (f a) := map_sum opAddEquiv f s

private lemma dite_add_zero {α : Type*} [AddZeroClass α] (P : Prop) [Decidable P] (a b : P → α) :
    (if h : P then a h + b h else 0) = (if h : P then a h else 0) + (if h : P then b h else 0) := by
  by_cases h : P <;> simp [h]

private lemma dite_sum_zero {α β : Type*} [AddCommMonoid β] (P : Prop) [Decidable P]
    (s : Finset α) (f : P → α → β) :
    (if h : P then ∑ a ∈ s, f h a else 0) = ∑ a ∈ s, if h : P then f h a else 0 := by
  by_cases h : P <;> simp [h]
end BasicOps

section RingOps
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]
  {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
  [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
  {C : FormalMatrixPairing R M}

/-- Formal matrix multiplication on `FormalMatrix C`. -/
instance instMul : Mul (FormalMatrix C) where
  mul x y :=
    { diag := fun i ↦ x.diag i * y.diag i +
        ∑ k : ι, if hk : i ≠ k then C.mulDiag hk (x.offDiag i k hk) (y.offDiag k i hk.symm) else 0
      offDiag := fun i j hij ↦ x.diag i • y.offDiag i j hij + op (y.diag j) • x.offDiag i j hij +
        ∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
          C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1) (y.offDiag k j hk.2) else 0 }

@[simp, grind =] theorem mul_diag (x y : FormalMatrix C) (i : ι) :
    (x * y).diag i = x.diag i * y.diag i +
      ∑ k : ι, if hk : i ≠ k then
        C.mulDiag hk (x.offDiag i k hk) (y.offDiag k i hk.symm) else 0 := rfl

@[simp, grind =] theorem mul_offDiag (x y : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    (x * y).offDiag i j hij = x.diag i • y.offDiag i j hij + op (y.diag j) • x.offDiag i j hij +
      ∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
        C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1) (y.offDiag k j hk.2) else 0 := rfl

private lemma mul_assoc_diag (x y z : FormalMatrix C) (i : ι) :
    ((x * y) * z).diag i = (x * (y * z)).diag i := by
  simp only [mul_diag, mul_offDiag, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    apply_dite (· * z.diag i), apply_dite (x.diag i * ·), zero_mul, mul_zero,
    map_add, map_sum, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply,
    dite_mulDiag_left, dite_mulDiag_right, C.mulDiag_smul_left, C.mulDiag_smul_right,
    C.mulDiag_balance, dite_add_zero, Finset.sum_add_distrib, mul_assoc]
  have hswap :
      (∑ k : ι, if hik : i ≠ k then ∑ l : ι, if hl : i ≠ l ∧ l ≠ k then
        C.mulDiag hik (C.mulOff hl.1 hl.2 hik (x.offDiag i l hl.1) (y.offDiag l k hl.2))
          (z.offDiag k i hik.symm) else 0 else 0) =
      ∑ l : ι, if hil : i ≠ l then ∑ k : ι, if hk : l ≠ k ∧ k ≠ i then
        C.mulDiag hil (x.offDiag i l hil) (C.mulOff hk.1 hk.2 hil.symm (y.offDiag l k hk.1)
          (z.offDiag k i hk.2)) else 0 else 0 := by
    simp only [dite_sum_zero]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hil : i = l
    · subst hil; simp
    · by_cases hlk : l = k
      · subst hlk; simp
      · by_cases hik : i = k
        · subst hik; simp
        · simp only [ne_eq, hik, hil, hlk, Ne.symm hik, not_false_eq_true, and_self, ↓reduceDIte]
          exact C.assoc_off_self hil hlk hik _ _ _
  rw [hswap]; abel

private lemma mul_assoc_offDiag (x y z : FormalMatrix C) (i j : ι) (hij : i ≠ j) :
    ((x * y) * z).offDiag i j hij = (x * (y * z)).offDiag i j hij := by
  simp only [mul_diag, mul_offDiag, add_smul, smul_add, op_add, op_mul, op_sum_eq, mul_smul,
    Finset.sum_smul, Finset.smul_sum, map_add, map_sum, AddMonoidHom.add_apply,
    AddMonoidHom.finsetSum_apply, dite_smul_left, dite_smul_right, op_dite_zero,
    dite_mulOff_left, dite_mulOff_right, C.mulOff_smul_left, C.mulOff_smul_right, C.mulOff_balance,
    dite_add_zero, Finset.sum_add_distrib]
  have hcomm1 : op (z.diag j) • (x.diag i • y.offDiag i j hij) =
      x.diag i • (op (z.diag j) • y.offDiag i j hij) :=
    (smul_comm (x.diag i) (op (z.diag j)) (y.offDiag i j hij)).symm
  have hdiag_split :
      (∑ k : ι, if hk : i ≠ k then
        C.mulDiag hk (x.offDiag i k hk) (y.offDiag k i hk.symm) • z.offDiag i j hij else 0) =
      op (C.mulDiag hij.symm (y.offDiag j i hij.symm) (z.offDiag i j hij)) • x.offDiag i j hij +
        ∑ k : ι, if hk : i ≠ k ∧ k ≠ j then C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1)
          (C.mulOff hk.1.symm hij hk.2 (y.offDiag k i hk.1.symm) (z.offDiag i j hij)) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hij, ne_eq, not_false_eq_true, ↓reduceDIte]; rw [C.assoc_diag_self hij]; congr 1
    rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
      C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1) (C.mulOff hk.1.symm hij hk.2
        (y.offDiag k i hk.1.symm) (z.offDiag i j hij)) else 0) (Finset.mem_univ j)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, hkj, not_false_eq_true, and_self, ↓reduceDIte]
      exact C.assoc_diag_off hik hkj hij _ _ _
  have hsum_split :
      (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then ∑ l : ι, if hl : i ≠ l ∧ l ≠ k then
        C.mulOff hk.1 hk.2 hij (C.mulOff hl.1 hl.2 hk.1 (x.offDiag i l hl.1)
          (y.offDiag l k hl.2)) (z.offDiag k j hk.2) else 0 else 0) =
      (∑ k : ι, if hk : i ≠ k ∧ j ≠ k then
        op (C.mulDiag hk.2 (y.offDiag j k hk.2) (z.offDiag k j hk.2.symm)) •
          x.offDiag i j hij else 0) +
      ∑ l : ι, if hl : i ≠ l ∧ l ≠ j then ∑ k : ι, if hk : l ≠ k ∧ k ≠ j ∧ i ≠ k then
        C.mulOff hl.1 hl.2 hij (x.offDiag i l hl.1) (C.mulOff hk.1 hk.2.1 hl.2
          (y.offDiag l k hk.1) (z.offDiag k j hk.2.1)) else 0 else 0 := by
    conv_lhs => simp only [dite_sum_zero]; rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hfirst :
        (∑ k : ι, if hik : i ≠ k ∧ k ≠ j then if hij' : i ≠ j ∧ j ≠ k then
          C.mulOff hik.1 hik.2 hij (C.mulOff hij'.1 hij'.2 hik.1 (x.offDiag i j hij'.1)
            (y.offDiag j k hij'.2)) (z.offDiag k j hik.2) else 0 else 0) =
        ∑ k : ι, if hk : i ≠ k ∧ j ≠ k then
          op (C.mulDiag hk.2 (y.offDiag j k hk.2) (z.offDiag k j hk.2.symm)) •
            x.offDiag i j hij else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hik : i = k
        · subst hik; simp
        · simp only [ne_eq, hik, hij, hjk, Ne.symm hjk, not_false_eq_true, and_self, ↓reduceDIte]
          exact C.assoc_off_diag hij hjk hik _ _ _
    rw [hfirst]; congr 1
    rw [← Finset.sum_erase_add Finset.univ (fun l ↦ if hl : i ≠ l ∧ l ≠ j then
      ∑ k : ι, if hk : l ≠ k ∧ k ≠ j ∧ i ≠ k then C.mulOff hl.1 hl.2 hij (x.offDiag i l hl.1)
        (C.mulOff hk.1 hk.2.1 hl.2 (y.offDiag l k hk.1) (z.offDiag k j hk.2.1)) else 0 else 0)
      (Finset.mem_univ j)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    by_cases hil : i = l
    · subst hil; simp
    · simp only [hil, hlj, not_false_eq_true, and_self, ↓reduceDIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hlk : l = k
      · subst hlk; simp
      · by_cases hik : i = k
        · subst hik; simp
        · by_cases hkj : k = j
          · subst hkj; simp
          · simp only [hik, hkj, hlk, not_false_eq_true, and_self, ↓reduceDIte]
            exact C.assoc_off_off hil hlk hik hkj hlj hij _ _ _
  have hrhs_diag :
      (∑ k : ι, if hk : j ≠ k then
        op (C.mulDiag hk (y.offDiag j k hk) (z.offDiag k j hk.symm)) • x.offDiag i j hij else 0) =
      op (C.mulDiag hij.symm (y.offDiag j i hij.symm) (z.offDiag i j hij)) • x.offDiag i j hij +
        ∑ k : ι, if hk : i ≠ k ∧ j ≠ k then
          op (C.mulDiag hk.2 (y.offDiag j k hk.2) (z.offDiag k j hk.2.symm)) •
            x.offDiag i j hij else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hij.symm, ne_eq, not_false_eq_true, ↓reduceDIte]; congr 1
    rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k ∧ j ≠ k then
      op (C.mulDiag hk.2 (y.offDiag j k hk.2) (z.offDiag k j hk.2.symm)) •
        x.offDiag i j hij else 0) (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
  have hrhs_off :
      (∑ l : ι, if hl : i ≠ l ∧ l ≠ j then ∑ k : ι, if hk : l ≠ k ∧ k ≠ j then
        C.mulOff hl.1 hl.2 hij (x.offDiag i l hl.1) (C.mulOff hk.1 hk.2 hl.2
          (y.offDiag l k hk.1) (z.offDiag k j hk.2)) else 0 else 0) =
      (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1)
        (C.mulOff hk.1.symm hij hk.2 (y.offDiag k i hk.1.symm) (z.offDiag i j hij)) else 0) +
      ∑ l : ι, if hl : i ≠ l ∧ l ≠ j then ∑ k : ι, if hk : l ≠ k ∧ k ≠ j ∧ i ≠ k then
        C.mulOff hl.1 hl.2 hij (x.offDiag i l hl.1) (C.mulOff hk.1 hk.2.1 hl.2
          (y.offDiag l k hk.1) (z.offDiag k j hk.2.1)) else 0 else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl1 : i = l
    · subst hl1; simp
    · by_cases hl2 : l = j
      · subst hl2; simp
      · simp only [ne_eq, hl1, hl2, not_false_eq_true, and_self, ↓reduceDIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Ne.symm hl1, hij, not_false_eq_true, and_self, ↓reduceDIte]; congr 1
        rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : l ≠ k ∧ k ≠ j ∧ i ≠ k then
          C.mulOff hl1 hl2 hij (x.offDiag i l hl1) (C.mulOff hk.1 hk.2.1 hl2
            (y.offDiag l k hk.1) (z.offDiag k j hk.2.1)) else 0) (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
  rw [hcomm1, hdiag_split, hsum_split, hrhs_diag, hrhs_off]; abel

/-- Associative unital ring structure on `FormalMatrix C`. -/
instance instRing : Ring (FormalMatrix C) where
  left_distrib _ _ _ := by
    ext <;> simp only [mul_diag, mul_offDiag, add_diag, add_offDiag, mul_add, map_add,
      smul_add, add_smul, op_add, dite_add_zero, Finset.sum_add_distrib] <;> abel
  right_distrib _ _ _ := by
    ext <;> simp only [mul_diag, mul_offDiag, add_diag, add_offDiag, add_mul, map_add,
      AddMonoidHom.add_apply, smul_add, add_smul, dite_add_zero, Finset.sum_add_distrib] <;> abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc x y z := by
    ext i j hij; exacts [mul_assoc_diag x y z i, mul_assoc_offDiag x y z i j hij]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast n := n
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast z := z
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

/-- Canonical `k`-algebra structure on `FormalMatrix C` when each `R i` is a `k`-algebra and
each `M i j` is `k`-central on both sides. -/
instance instAlgebra {k : Type*} [CommSemiring k] [∀ i, Algebra k (R i)]
    [∀ i j, Module k (M i j)] [∀ i j, IsScalarTower k (R i) (M i j)]
    [∀ i j, IsScalarTower k (R j)ᵐᵒᵖ (M i j)] : Algebra k (FormalMatrix C) where
  algebraMap :=
    { toFun := fun r ↦ ⟨fun i ↦ algebraMap k (R i) r, fun _ _ _ ↦ 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r x := by
    ext i j hij
    · simp [Algebra.commutes]
    · simp only [mul_offDiag, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have h0 : (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
          C.mulOff hk.1 hk.2 hij 0 (x.offDiag k j hk.2) else 0) = 0 := by simp
      have h0' : (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
          C.mulOff hk.1 hk.2 hij (x.offDiag i k hk.1) 0 else 0) = 0 := by simp
      simp only [h0, h0', add_zero, smul_zero, zero_add]
      have hop : op (algebraMap k (R j) r) = r • (1 : (R j)ᵐᵒᵖ) :=
        congrArg op (Algebra.algebraMap_eq_smul_one r)
      rw [Algebra.algebraMap_eq_smul_one, hop, smul_assoc, smul_assoc, one_smul, one_smul]
  smul_def' r x := by
    ext i j hij
    · simp [Algebra.smul_def]
    · simp only [mul_offDiag, smul_offDiag, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have h0 : (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then
          C.mulOff hk.1 hk.2 hij 0 (x.offDiag k j hk.2) else 0) = 0 := by simp
      rw [h0, add_zero, smul_zero, add_zero, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

@[simp, grind =] theorem algebraMap_diag {k : Type*} [CommSemiring k] [∀ i, Algebra k (R i)]
    [∀ i j, Module k (M i j)] [∀ i j, IsScalarTower k (R i) (M i j)]
    [∀ i j, IsScalarTower k (R j)ᵐᵒᵖ (M i j)] (r : k) (i : ι) :
    (algebraMap k (FormalMatrix C) r).diag i = algebraMap k (R i) r := rfl

@[simp, grind =] theorem algebraMap_offDiag {k : Type*} [CommSemiring k] [∀ i, Algebra k (R i)]
    [∀ i j, Module k (M i j)] [∀ i j, IsScalarTower k (R i) (M i j)]
    [∀ i j, IsScalarTower k (R j)ᵐᵒᵖ (M i j)] (r : k) (i j : ι) (hij : i ≠ j) :
    (algebraMap k (FormalMatrix C) r).offDiag i j hij = 0 := rfl
end RingOps

/-! ### 3. Diagonal Corner Idempotents and Cardinality Criteria -/

section Idempotents
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]
  {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
  [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

/-- The `i`-th diagonal matrix unit `e_i = diag(0, ..., 1_{R i}, ..., 0)` in `FormalMatrix C`. -/
@[expose] def diagIdem (C : FormalMatrixPairing R M) (i : ι) : FormalMatrix C :=
  ⟨fun j ↦ if j = i then 1 else 0, fun _ _ _ ↦ 0⟩

@[simp, grind =] theorem diagIdem_diag (C : FormalMatrixPairing R M) (i j : ι) :
    (diagIdem C i).diag j = if j = i then 1 else 0 := rfl

@[simp, grind =] theorem diagIdem_offDiag (C : FormalMatrixPairing R M) (i j k : ι)
    (hjk : j ≠ k) : (diagIdem C i).offDiag j k hjk = 0 := rfl

variable [Fintype ι]

/-- Each diagonal unit `diagIdem C i` is an idempotent in `FormalMatrix C`. -/
theorem isIdempotentElem_diagIdem (C : FormalMatrixPairing R M) (i : ι) :
    IsIdempotentElem (diagIdem C i) := by
  ext j; · by_cases hji : j = i <;> simp [hji]
  · simp

/-- The diagonal units `diagIdem C` form an orthogonal family of idempotents. -/
theorem orthogonalIdempotents_diagIdem (C : FormalMatrixPairing R M) :
    OrthogonalIdempotents (diagIdem C) where
  idem := isIdempotentElem_diagIdem C
  ortho i j hij := by ext k; · by_cases hki : k = i <;> simp [hki, hij]
                      · simp

/-- The diagonal units `diagIdem C` form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_diagIdem (C : FormalMatrixPairing R M) :
    CompleteOrthogonalIdempotents (diagIdem C) where
  __ := orthogonalIdempotents_diagIdem C
  complete := by ext j <;> simp

/-- Corner compression `diagIdem C i * x * diagIdem C i` isolates the `(i, i)` diagonal entry. -/
@[simp, grind =] theorem diagIdem_mul_mul_diagIdem (C : FormalMatrixPairing R M) (i : ι)
    (x : FormalMatrix C) :
    diagIdem C i * x * diagIdem C i = ⟨fun j ↦ if j = i then x.diag j else 0, fun _ _ _ ↦ 0⟩ := by
  ext j k hjk
  · simp only [mul_diag, diagIdem_diag, diagIdem_offDiag, map_zero, AddMonoidHom.zero_apply]
    by_cases hji : j = i <;> simp [hji]
  · simp only [mul_offDiag, mul_diag, diagIdem_diag, diagIdem_offDiag, smul_zero, map_zero,
      AddMonoidHom.zero_apply, add_zero, zero_add]
    by_cases hji : j = i <;> by_cases hki : k = i
    · exact absurd (hji.trans hki.symm) hjk
    · simp [hji, hki]
    · simp [hji, hki]
    · simp [hji, hki]

private lemma diagCorner_eq (C : FormalMatrixPairing R M) (i : ι)
    (u : (isIdempotentElem_diagIdem C i).Corner) :
    u.val = ⟨fun j ↦ if j = i then u.val.diag j else 0, fun _ _ _ ↦ 0⟩ := by
  have h := diagIdem_mul_mul_diagIdem C i u.val
  rwa [(isIdempotentElem_diagIdem C i).mul_corner_val,
    (isIdempotentElem_diagIdem C i).corner_val_mul] at h

private lemma diagCorner_mem_aux (C : FormalMatrixPairing R M) (i : ι) (r : R i) :
    diagIdem C i * ⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩ =
      ⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩ ∧
    ⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩ * diagIdem C i =
      ⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩ := by
  constructor <;>
  · ext j
    · simp only [mul_diag, diagIdem_diag, diagIdem_offDiag, map_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp

/-- Canonical ring isomorphism `(isIdempotentElem_diagIdem C i).Corner ≃+* R i` identifying the
`i`-th diagonal corner of `FormalMatrix C` with `R i`. -/
@[expose] def diagCornerRingEquiv (C : FormalMatrixPairing R M) (i : ι) :
    (isIdempotentElem_diagIdem C i).Corner ≃+* R i where
  toFun u := u.val.diag i
  invFun r := ⟨⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩, by
    exact (Subsemigroup.mem_corner_iff (isIdempotentElem_diagIdem C i)).mpr
      (diagCorner_mem_aux C i r)⟩
  left_inv u := by
    apply Subtype.ext; have hu := diagCorner_eq C i u; ext j k hjk
    · dsimp only
      by_cases hij : i = j
      · subst hij; simp
      · have huj := congrArg (fun x : FormalMatrix C ↦ x.diag j) hu
        dsimp only at huj; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij))] at huj
        simp [hij, huj]
    · exact (congrArg (fun x : FormalMatrix C ↦ x.offDiag j k hjk) hu).symm
  right_inv _ := by simp
  map_mul' u v := by
    have huo : ∀ a b (hab : a ≠ b), u.val.offDiag a b hab = 0 := fun a b hab ↦
      congrArg (fun x : FormalMatrix C ↦ x.offDiag a b hab) (diagCorner_eq C i u)
    have hvo : ∀ a b (hab : a ≠ b), v.val.offDiag a b hab = 0 := fun a b hab ↦
      congrArg (fun x : FormalMatrix C ↦ x.offDiag a b hab) (diagCorner_eq C i v)
    simp [huo, hvo]
  map_add' _ _ := rfl

@[simp, grind =] theorem diagCornerRingEquiv_apply (C : FormalMatrixPairing R M) (i : ι)
    (u : (isIdempotentElem_diagIdem C i).Corner) : diagCornerRingEquiv C i u = u.val.diag i := rfl

@[simp, grind =] theorem diagCornerRingEquiv_symm_apply (C : FormalMatrixPairing R M) (i : ι)
    (r : R i) : ((diagCornerRingEquiv C i).symm r).val =
      ⟨fun j ↦ if hij : i = j then hij ▸ r else 0, fun _ _ _ ↦ 0⟩ := rfl
end Idempotents

section Cardinality
variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] {C : FormalMatrixPairing R M}

/-- `FormalMatrix C` is a subsingleton if and only if every diagonal ring `R i` is a
subsingleton. -/
theorem subsingleton_iff : Subsingleton (FormalMatrix C) ↔ ∀ i, Subsingleton (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun a b ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · let xa : FormalMatrix C := ⟨fun j ↦ if hij : i = j then hij ▸ a else 0, fun _ _ _ ↦ 0⟩
    let xb : FormalMatrix C := ⟨fun j ↦ if hij : i = j then hij ▸ b else 0, fun _ _ _ ↦ 0⟩
    simpa [xa, xb] using congrArg (fun z : FormalMatrix C ↦ z.diag i) (h.elim xa xb)
  · ext i j
    · exact (h i).elim _ _
    · have _ : Subsingleton (R i) := h i
      have _ : Subsingleton (M i j) := Module.subsingleton (R i) (M i j)
      exact Subsingleton.elim _ _

/-- `FormalMatrix C` is nontrivial if and only if at least one diagonal ring `R i` is
nontrivial. -/
theorem nontrivial_iff : Nontrivial (FormalMatrix C) ↔ ∃ i, Nontrivial (R i) := by
  simp only [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_forall]
end Cardinality
end FormalMatrix

/-! ### 4. Reindexing and Canonical Matrix / Block-Matrix Pairings -/

namespace FormalMatrixPairing
section Reindex
variable {ι ι' : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

/-- Reindexing a formal matrix pairing along an equivalence `e : ι' ≃ ι`. -/
@[expose] def reindex (e : ι' ≃ ι) (C : FormalMatrixPairing R M) :
    FormalMatrixPairing (fun i ↦ R (e i)) (fun i j ↦ M (e i) (e j)) where
  mulDiag hij := C.mulDiag (e.injective.ne hij)
  mulOff hij hjk hik := C.mulOff (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hik)
  mulDiag_smul_left _ := C.mulDiag_smul_left _
  mulDiag_smul_right _ := C.mulDiag_smul_right _
  mulDiag_balance _ := C.mulDiag_balance _
  mulOff_smul_left _ _ _ := C.mulOff_smul_left _ _ _
  mulOff_smul_right _ _ _ := C.mulOff_smul_right _ _ _
  mulOff_balance _ _ _ := C.mulOff_balance _ _ _
  assoc_diag_self _ := C.assoc_diag_self _
  assoc_diag_off _ _ _ := C.assoc_diag_off _ _ _
  assoc_off_diag _ _ _ := C.assoc_off_diag _ _ _
  assoc_off_self _ _ _ := C.assoc_off_self _ _ _
  assoc_off_off _ _ _ _ _ _ := C.assoc_off_off _ _ _ _ _ _

@[simp, grind =] theorem reindex_mulDiag (e : ι' ≃ ι) (C : FormalMatrixPairing R M)
    {i j : ι'} (hij : i ≠ j) (x : M (e i) (e j)) (y : M (e j) (e i)) :
    (C.reindex e).mulDiag hij x y = C.mulDiag (e.injective.ne hij) x y := rfl

@[simp, grind =] theorem reindex_mulOff (e : ι' ≃ ι) (C : FormalMatrixPairing R M)
    {i j k : ι'} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : M (e i) (e j)) (y : M (e j) (e k)) : (C.reindex e).mulOff hij hjk hik x y =
      C.mulOff (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hik) x y := rfl
end Reindex
end FormalMatrixPairing

namespace FormalMatrix
section ReindexEquiv
variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

private lemma offDiag_reindex_heq {ι ι' : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
    [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
    {e : ι' ≃ ι} {C : FormalMatrixPairing R M} (x : FormalMatrix (C.reindex e))
    {a₁ a₂ b₁ b₂ : ι'} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    x.offDiag a₁ b₁ h₁ ≍ x.offDiag a₂ b₂ h₂ := by subst ha; subst hb; rfl

private lemma offDiag_cast_eq {ι : Type*} (M : ι → ι → Type*) (f : ∀ i j, i ≠ j → M i j)
    {a₁ a₂ b₁ b₂ : ι} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    (ha ▸ hb ▸ f a₁ b₁ h₁) = f a₂ b₂ h₂ := by subst ha; subst hb; rfl

private lemma eqRec_add {α : Type*} {P : α → Type*} [∀ a, Add (P a)] {a b : α}
    (h : a = b) (x y : P a) : (h ▸ (x + y)) = (h ▸ x) + (h ▸ y) := by subst h; rfl

private lemma eqRec₂_add {α : Type*} {P : α → α → Type*} [∀ a b, Add (P a b)]
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ = a₂) (hb : b₁ = b₂) (x y : P a₁ b₁) :
    (ha ▸ hb ▸ (x + y)) = (ha ▸ hb ▸ x) + (ha ▸ hb ▸ y) := by subst ha; subst hb; rfl

private lemma eqRec₂_heq {α : Type*} {P : α → α → Type*} {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (x : P a₁ b₁) : (ha ▸ hb ▸ x) ≍ x := by subst ha; subst hb; rfl

private lemma reindexToFun_diag_eq {α : Type*} {P : α → Type*} (f : ∀ a, P a)
    {a₁ a₂ : α} (h : a₁ = a₂) : (h ▸ f a₁) = f a₂ := by subst h; rfl

private lemma reindexToFun_offDiag_eq {ι ι' : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
    [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
    (e : ι' ≃ ι) {C : FormalMatrixPairing R M} (x : FormalMatrix (C.reindex e))
    (i' j' : ι') (hij' : i' ≠ j') :
    (e.apply_symm_apply (e i') ▸ e.apply_symm_apply (e j') ▸
      x.offDiag (e.symm (e i')) (e.symm (e j')) (e.symm.injective.ne (e.injective.ne hij'))) =
      x.offDiag i' j' hij' := by
  rw [← heq_iff_eq]
  exact (eqRec₂_heq (e.apply_symm_apply (e i')) (e.apply_symm_apply (e j')) _).trans
    (offDiag_reindex_heq x (e.symm_apply_apply i') (e.symm_apply_apply j') _ hij')

private lemma reindexInv_mul {e : ι' ≃ ι} {C : FormalMatrixPairing R M} (a b : FormalMatrix C) :
    (⟨fun i' ↦ (a * b).diag (e i'),
      fun i' j' hij' ↦ (a * b).offDiag (e i') (e j') (e.injective.ne hij')⟩ :
        FormalMatrix (C.reindex e)) =
    ⟨fun i' ↦ a.diag (e i'), fun i' j' hij' ↦ a.offDiag (e i') (e j') (e.injective.ne hij')⟩ *
    ⟨fun i' ↦ b.diag (e i'), fun i' j' hij' ↦ b.offDiag (e i') (e j') (e.injective.ne hij')⟩ := by
  ext i' j' hij'
  · simp only [mul_diag, FormalMatrixPairing.reindex_mulDiag]; congr 1
    refine (Fintype.sum_equiv e _ _ fun k' ↦ ?_).symm
    by_cases hik' : i' = k' <;> simp [hik', e.injective.ne]
  · simp only [mul_offDiag, FormalMatrixPairing.reindex_mulOff]; congr 1
    refine (Fintype.sum_equiv e _ _ fun k' ↦ ?_).symm
    by_cases hik' : i' = k'
    · subst hik'; simp
    · by_cases hkj' : k' = j' <;> simp [hik', hkj', e.injective.ne]

/-- Ring equivalence `FormalMatrix (C.reindex e) ≃+* FormalMatrix C` induced by `e : ι' ≃ ι`. -/
@[expose] def reindexRingEquiv (e : ι' ≃ ι) (C : FormalMatrixPairing R M) :
    FormalMatrix (C.reindex e) ≃+* FormalMatrix C where
  toFun x :=
    { diag := fun i ↦ e.apply_symm_apply i ▸ x.diag (e.symm i)
      offDiag := fun i j hij ↦ e.apply_symm_apply i ▸ e.apply_symm_apply j ▸
        x.offDiag (e.symm i) (e.symm j) (e.symm.injective.ne hij) }
  invFun y :=
    ⟨fun i' ↦ y.diag (e i'), fun i' j' hij' ↦ y.offDiag (e i') (e j') (e.injective.ne hij')⟩
  left_inv x := by
    ext i' j' hij'
    · exact eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq x.diag (e.symm_apply_apply i')))
    · exact reindexToFun_offDiag_eq e x i' j' hij'
  right_inv y := by
    ext i j hij
    · exact reindexToFun_diag_eq y.diag (e.apply_symm_apply i)
    · exact offDiag_cast_eq M y.offDiag (e.apply_symm_apply i) (e.apply_symm_apply j) _ hij
  map_mul' x y := by
    let f : FormalMatrix C → FormalMatrix (C.reindex e) := fun y ↦
      ⟨fun i' ↦ y.diag (e i'), fun i' j' hij' ↦ y.offDiag (e i') (e j') (e.injective.ne hij')⟩
    let g : FormalMatrix (C.reindex e) → FormalMatrix C := fun x ↦
      { diag := fun i ↦ e.apply_symm_apply i ▸ x.diag (e.symm i)
        offDiag := fun i j hij ↦ e.apply_symm_apply i ▸ e.apply_symm_apply j ▸
          x.offDiag (e.symm i) (e.symm j) (e.symm.injective.ne hij) }
    have hfg : ∀ z, f (g z) = z := fun z ↦ by
      ext i' j' hij'
      · exact eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq z.diag (e.symm_apply_apply i')))
      · exact reindexToFun_offDiag_eq e z i' j' hij'
    have hgf : ∀ w, g (f w) = w := fun w ↦ by
      ext i j hij
      · exact reindexToFun_diag_eq w.diag (e.apply_symm_apply i)
      · exact offDiag_cast_eq M w.offDiag (e.apply_symm_apply i) (e.apply_symm_apply j) _ hij
    change g (x * y) = g x * g y
    calc g (x * y) = g (f (g x) * f (g y)) := by rw [hfg x, hfg y]
      _ = g (f (g x * g y)) := congrArg g (reindexInv_mul (g x) (g y)).symm
      _ = g x * g y := hgf _
  map_add' _ _ := by
    ext i j hij
    · exact eqRec_add (e.apply_symm_apply i) _ _
    · exact eqRec₂_add (e.apply_symm_apply i) (e.apply_symm_apply j) _ _

@[simp, grind =] theorem reindexRingEquiv_apply_diag (e : ι' ≃ ι) (C : FormalMatrixPairing R M)
    (x : FormalMatrix (C.reindex e)) (i' : ι') :
    (reindexRingEquiv e C x).diag (e i') = x.diag i' := by
  dsimp only [reindexRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq x.diag (e.symm_apply_apply i')))

@[simp, grind =] theorem reindexRingEquiv_apply_offDiag (e : ι' ≃ ι) (C : FormalMatrixPairing R M)
    (x : FormalMatrix (C.reindex e)) (i' j' : ι') (hij : e i' ≠ e j') :
    (reindexRingEquiv e C x).offDiag (e i') (e j') hij =
      x.offDiag i' j' (fun h ↦ hij (h ▸ rfl)) := by
  exact reindexToFun_offDiag_eq e x i' j' (fun h ↦ hij (h ▸ rfl))

@[simp, grind =] theorem reindexRingEquiv_symm_apply_diag (e : ι' ≃ ι)
    (C : FormalMatrixPairing R M) (y : FormalMatrix C) (i' : ι') :
    ((reindexRingEquiv e C).symm y).diag i' = y.diag (e i') := rfl

@[simp, grind =] theorem reindexRingEquiv_symm_apply_offDiag (e : ι' ≃ ι)
    (C : FormalMatrixPairing R M) (y : FormalMatrix C) (i' j' : ι') (hij' : i' ≠ j') :
    ((reindexRingEquiv e C).symm y).offDiag i' j' hij' =
      y.offDiag (e i') (e j') (e.injective.ne hij') := rfl
end ReindexEquiv
end FormalMatrix

namespace FormalMatrixPairing
/-- Canonical formal matrix pairing on `ι` with constant diagonal ring `A` and constant bimodules
`A`, assembling into ordinary `Matrix ι ι A`. -/
@[expose] def ofMatrix (ι A : Type*) [Ring A] :
    FormalMatrixPairing (fun _ : ι ↦ A) (fun _ _ : ι ↦ A) where
  mulDiag {_ _} _ := AddMonoidHom.mul
  mulOff {_ _ _} _ _ _ := AddMonoidHom.mul
  mulDiag_smul_left _ := mul_assoc
  mulDiag_smul_right _ r x y := (mul_assoc x y r).symm
  mulDiag_balance _ s x y := mul_assoc x s y
  mulOff_smul_left _ _ _ := mul_assoc
  mulOff_smul_right _ _ _ t x y := (mul_assoc x y t).symm
  mulOff_balance _ _ _ s x y := mul_assoc x s y
  assoc_diag_self _ := mul_assoc
  assoc_diag_off _ _ _ := mul_assoc
  assoc_off_diag _ _ _ := mul_assoc
  assoc_off_self _ _ _ := mul_assoc
  assoc_off_off _ _ _ _ _ _ := mul_assoc

@[simp, grind =] theorem ofMatrix_mulDiag {ι A : Type*} [Ring A] {i j : ι} (hij : i ≠ j)
    (x y : A) : (ofMatrix ι A).mulDiag hij x y = x * y := rfl

@[simp, grind =] theorem ofMatrix_mulOff {ι A : Type*} [Ring A] {i j k : ι} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (x y : A) : (ofMatrix ι A).mulOff hij hjk hik x y = x * y := rfl
end FormalMatrixPairing

namespace FormalMatrix
section MatrixEquiv
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]

/-- Canonical ring isomorphism `FormalMatrix (FormalMatrixPairing.ofMatrix ι A) ≃+* Matrix ι ι A`
identifying the constant formal matrix ring over `A` with the ordinary matrix ring `Matrix ι ι A`.
-/
@[expose]
def matrixRingEquiv : FormalMatrix (FormalMatrixPairing.ofMatrix ι A) ≃+* Matrix ι ι A where
  toFun x := Matrix.of fun i j ↦ if hij : i = j then x.diag i else x.offDiag i j hij
  invFun M := ⟨fun i ↦ M i i, fun i j _ ↦ M i j⟩
  left_inv x := by
    ext i j hij
    · simp
    · simp [hij]
  right_inv M := by ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' x y := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, mul_diag]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]; congr 1
      rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k then
        (FormalMatrixPairing.ofMatrix ι A).mulDiag hk (x.offDiag i k hk) (y.offDiag k i hk.symm)
        else 0) (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hik, hik.symm]
    · simp only [hij, ↓reduceDIte, mul_offDiag, smul_eq_mul, MulOpposite.smul_eq_mul_unop, unop_op]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      simp only [hij, ↓reduceDIte]
      have hsum :
          (∑ k : ι, if hk : i ≠ k ∧ k ≠ j then (FormalMatrixPairing.ofMatrix ι A).mulOff hk.1 hk.2
            hij (x.offDiag i k hk.1) (y.offDiag k j hk.2) else 0) =
          ∑ k ∈ (Finset.univ.erase i).erase j,
            (if hik : i = k then x.diag i else x.offDiag i k hik) *
              (if hkj : k = j then y.diag k else y.offDiag k j hkj) := by
        rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
          (FormalMatrixPairing.ofMatrix ι A).mulOff hk.1 hk.2 hij
            (x.offDiag i k hk.1) (y.offDiag k j hk.2) else 0) (Finset.mem_univ i),
          ← Finset.sum_erase_add (Finset.univ.erase i) (fun k ↦ if hk : i ≠ k ∧ k ≠ j then
            (FormalMatrixPairing.ofMatrix ι A).mulOff hk.1 hk.2 hij
              (x.offDiag i k hk.1) (y.offDiag k j hk.2) else 0)
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hik : i ≠ k := ((Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).symm
        simp [hik, hkj]
      rw [hsum]; abel
  map_add' x y := by ext i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem matrixRingEquiv_apply
    (x : FormalMatrix (FormalMatrixPairing.ofMatrix ι A)) (i j : ι) :
    matrixRingEquiv x i j = if hij : i = j then x.diag i else x.offDiag i j hij := rfl

@[simp, grind =] theorem matrixRingEquiv_symm_apply_diag (M : Matrix ι ι A) (i : ι) :
    (matrixRingEquiv.symm M).diag i = M i i := rfl

@[simp, grind =] theorem matrixRingEquiv_symm_apply_offDiag (M : Matrix ι ι A) (i j : ι)
    (hij : i ≠ j) : (matrixRingEquiv.symm M).offDiag i j hij = M i j := rfl
end MatrixEquiv
end FormalMatrix
end Ring

namespace Ring.FormalMatrix
section BlockMatrixBimodule
variable {m n k α : Type*}

/-- Left multiplication action of `Matrix m m α` on `Matrix m n α` (low priority so `m = n` uses
`Semiring.toModule`). -/
scoped instance (priority := 100) instSMulMatrixLeft
    [Fintype m] [Mul α] [AddCommMonoid α] :
    SMul (Matrix m m α) (Matrix m n α) where smul X Y := X * Y

/-- Left `Matrix m m α`-module structure on `Matrix m n α` via matrix multiplication. -/
scoped instance (priority := 100) instModuleMatrixLeft
    [Fintype m] [DecidableEq m] [Semiring α] :
    Module (Matrix m m α) (Matrix m n α) where
  one_smul := Matrix.one_mul; mul_smul _ _ _ := Matrix.mul_assoc _ _ _
  smul_zero := Matrix.mul_zero; smul_add := Matrix.mul_add
  add_smul _ _ _ := Matrix.add_mul _ _ _; zero_smul := Matrix.zero_mul

/-- Right multiplication action of `(Matrix n n α)ᵐᵒᵖ` on `Matrix m n α` (low priority so
`m = n` uses `Semiring.toOppositeModule`). -/
scoped instance (priority := 100) instSMulMatrixRight
    [Fintype n] [Mul α] [AddCommMonoid α] :
    SMul (Matrix n n α)ᵐᵒᵖ (Matrix m n α) where smul X Y := Y * X.unop

/-- Right `Matrix n n α`-module (`(Matrix n n α)ᵐᵒᵖ`-module) structure on `Matrix m n α`. -/
scoped instance (priority := 100) instModuleMatrixRight
    [Fintype n] [DecidableEq n] [Semiring α] :
    Module (Matrix n n α)ᵐᵒᵖ (Matrix m n α) where
  one_smul := Matrix.mul_one; mul_smul _ _ _ := (Matrix.mul_assoc _ _ _).symm
  smul_zero _ := Matrix.zero_mul _; smul_add _ _ _ := Matrix.add_mul _ _ _
  add_smul _ _ _ := Matrix.mul_add _ _ _; zero_smul _ := Matrix.mul_zero _

/-- Associativity of matrix multiplication makes left `Matrix m m α` and right `Matrix n n α`
actions commute on `Matrix m n α`. -/
scoped instance (priority := 100) instSMulCommClassMatrixLeftRight
    [Fintype m] [Fintype n] [Semiring α] :
    SMulCommClass (Matrix m m α) (Matrix n n α)ᵐᵒᵖ (Matrix m n α) where
  smul_comm _ _ _ := (Matrix.mul_assoc _ _ _).symm

/-- Scalar tower compatibility for left `Matrix m m α`-multiplication on `Matrix m n α`. -/
scoped instance (priority := 100) instIsScalarTowerMatrixLeft
    [Fintype m] [Monoid k] [Semiring α]
    [DistribMulAction k α] [IsScalarTower k α α] :
    IsScalarTower k (Matrix m m α) (Matrix m n α) where smul_assoc := Matrix.smul_mul

/-- Scalar tower compatibility for right `Matrix n n α`-multiplication on `Matrix m n α`. -/
scoped instance (priority := 100) instIsScalarTowerMatrixRight
    [Fintype n] [Monoid k] [Semiring α]
    [DistribMulAction k α] [SMulCommClass k α α] :
    IsScalarTower k (Matrix n n α)ᵐᵒᵖ (Matrix m n α) where
  smul_assoc r X Y := Matrix.mul_smul Y r X.unop
end BlockMatrixBimodule
end Ring.FormalMatrix

namespace Ring.FormalMatrixPairing
section BlockMatrix
open scoped Ring.FormalMatrix

/-- Canonical block-matrix formal matrix pairing attached to a dimension profile `d : ι → ℕ` over
a ring `A`, with diagonal blocks `Matrix (Fin (d i)) (Fin (d i)) A` and rectangular off-diagonal
blocks `Matrix (Fin (d i)) (Fin (d j)) A`. -/
@[expose] def ofBlockMatrix {ι : Type*} (d : ι → ℕ) (A : Type*) [Ring A] :
    FormalMatrixPairing (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) A)
      (fun i j ↦ Matrix (Fin (d i)) (Fin (d j)) A) where
  mulDiag {_ _} _ :=
    { toFun := Matrix.addMonoidHomMulLeft
      map_zero' := AddMonoidHom.ext Matrix.zero_mul
      map_add' := fun X₁ X₂ ↦ AddMonoidHom.ext (Matrix.add_mul X₁ X₂) }
  mulOff {_ _ _} _ _ _ :=
    { toFun := Matrix.addMonoidHomMulLeft
      map_zero' := AddMonoidHom.ext Matrix.zero_mul
      map_add' := fun X₁ X₂ ↦ AddMonoidHom.ext (Matrix.add_mul X₁ X₂) }
  mulDiag_smul_left _ r x y := show (r • x) * y = r • (x * y) from Matrix.mul_assoc r x y
  mulDiag_smul_right _ r x y := show x * (y * r) = (x * y) * r from (Matrix.mul_assoc x y r).symm
  mulDiag_balance _ s x y := show (x * s) * y = x * (s * y) from Matrix.mul_assoc x s y
  mulOff_smul_left _ _ _ r x y := show (r • x) * y = r • (x * y) from Matrix.mul_assoc r x y
  mulOff_smul_right _ _ _ t x y := show x * (y * t) = (x * y) * t from (Matrix.mul_assoc x y t).symm
  mulOff_balance _ _ _ s x y := show (x * s) * y = x * (s * y) from Matrix.mul_assoc x s y
  assoc_diag_self _ x y z := show (x * y) * z = x * (y * z) from Matrix.mul_assoc x y z
  assoc_diag_off _ _ _ x y z := show (x * y) * z = x * (y * z) from Matrix.mul_assoc x y z
  assoc_off_diag _ _ _ x y z := show (x * y) * z = x * (y * z) from Matrix.mul_assoc x y z
  assoc_off_self _ _ _ x y z := show (x * y) * z = x * (y * z) from Matrix.mul_assoc x y z
  assoc_off_off _ _ _ _ _ _ x y z := show (x * y) * z = x * (y * z) from Matrix.mul_assoc x y z

@[simp, grind =] theorem ofBlockMatrix_mulDiag {ι : Type*} (d : ι → ℕ) (A : Type*) [Ring A]
    {i j : ι} (hij : i ≠ j) (x : Matrix (Fin (d i)) (Fin (d j)) A)
    (y : Matrix (Fin (d j)) (Fin (d i)) A) : (ofBlockMatrix d A).mulDiag hij x y = x * y := rfl

@[simp, grind =] theorem ofBlockMatrix_mulOff {ι : Type*} (d : ι → ℕ) (A : Type*) [Ring A]
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : Matrix (Fin (d i)) (Fin (d j)) A) (y : Matrix (Fin (d j)) (Fin (d k)) A) :
    (ofBlockMatrix d A).mulOff hij hjk hik x y = x * y := rfl
end BlockMatrix
end Ring.FormalMatrixPairing


