module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Trace

/-!
# Presentation and Symmetries of the Weyl Algebra

This module constructs the universal Weyl algebra $W_\sigma(k)$ over a commutative semiring $k$ on
an arbitrary index type $\sigma$ and develops its universal property, canonical symmetries,
empty-index boundary isomorphism, and the Wintner–Wielandt trace obstruction:

- Weyl pairs (`IsWeylPair`) in any associative unital semiring $A$, homomorphism pushforward and
  injective/equivalence transfer (`IsWeylPair.map`, `IsWeylPair.map_iff`,
  `RingEquiv.isWeylPair_comp_iff`), and exact power commutation identities
  (`IsWeylPair.d_mul_x_pow_self`, `IsWeylPair.d_pow_mul_x_self`).
- The universal Weyl algebra (`WeylAlgebra k σ`) presented as the `RingQuot` of
  `FreeAlgebra k (σ ⊕ σ)` by the Heisenberg commutation relations (`WeylAlgebra.Rel`), together
  with canonical generators (`WeylAlgebra.X`, `WeylAlgebra.D`), universal property equivalence
  (`WeylAlgebra.lift`), algebra-homomorphism and algebra-equivalence extensionality
  (`WeylAlgebra.algHom_ext`, `WeylAlgebra.algHom_ext_iff`, `WeylAlgebra.algEquiv_ext`,
  `WeylAlgebra.algEquiv_ext_iff`), generation (`WeylAlgebra.adjoin_generators_eq_top`), structural
  induction (`WeylAlgebra.induction_on`), and the empty-index scalar isomorphism
  (`WeylAlgebra.isEmptyAlgEquiv`).
- Over a commutative ring $R$, the order-$4$ symplectic Fourier automorphism
  (`WeylAlgebra.fourierAlgEquiv`, `WeylAlgebra.eq_fourierAlgEquiv`) and formal transpose
  anti-isomorphism (`WeylAlgebra.transposeAlgEquiv`, `WeylAlgebra.eq_transposeAlgEquiv`).
- The Wintner–Wielandt trace obstruction (`IsWeylPair.not_of_module_end_charZero`,
  `WeylAlgebra.isEmpty_algHom_end_of_charZero`) ruling out Weyl pairs in endomorphism algebras of
  nontrivial finite free modules in characteristic zero, contrasted with an explicit $2 \times 2$
  matrix realization over $\mathbb{Z}/2\mathbb{Z}$ (`isWeylPair_charTwoMatrix`) and the non-Weyl
  zero pair (`IsWeylPair.not_zero`, `not_isWeylPair_zero_int`).

## Main declarations

- `IsWeylPair`, `IsWeylPair.map`, `IsWeylPair.map_iff`, `RingEquiv.isWeylPair_comp_iff`: predicate
  characterizing $\sigma$-indexed Heisenberg–Weyl generator pairs in a semiring and its transfer
  along ring homomorphisms and equivalences.
- `WeylAlgebra`, `WeylAlgebra.X`, `WeylAlgebra.D`, `WeylAlgebra.lift`,
  `WeylAlgebra.algHom_ext_iff`, `WeylAlgebra.algEquiv_ext`, `WeylAlgebra.algEquiv_ext_iff`,
  `WeylAlgebra.isEmptyAlgEquiv`: universal Weyl algebra, canonical coordinate and differential
  generators, universal property equivalence, extensionality, and empty-index scalar isomorphism.
- `WeylAlgebra.fourierAlgEquiv`, `WeylAlgebra.eq_fourierAlgEquiv`,
  `WeylAlgebra.transposeAlgEquiv`, `WeylAlgebra.eq_transposeAlgEquiv`: symplectic Fourier
  automorphism, formal transpose isomorphism onto the opposite algebra, and their uniqueness.
- `IsWeylPair.not_of_module_end_charZero`, `WeylAlgebra.isEmpty_algHom_end_of_charZero`:
  characteristic-zero finite-rank trace obstruction.
- `charTwoMatrixX`, `charTwoMatrixD`, `isWeylPair_charTwoMatrix`, `charTwoMatrixFin2X`,
  `charTwoMatrixFin2D`, `isWeylPair_charTwoMatrixFin2`, `IsWeylPair.not_zero`,
  `not_isWeylPair_zero_int`: explicit nontrivial $2 \times 2$ and multi-index $4 \times 4$ matrix
  Weyl pairs in characteristic $2$ and zero-pair non-Weyl witnesses.

## References

* K. R. W. Jones, *On Quantization, the Generalized Schr\"odinger Equation and Classical
  Mechanics*, arXiv:1212.6784 (2012) (source licensed under CC BY 3.0).
-/

public section

section WeylPairSemiring

variable {A B σ : Type*} [Semiring A] [Semiring B]

/-- Two $\sigma$-indexed families $x, d : \sigma \to A$ in a semiring `A` (`[Semiring A]`) form a
*Weyl pair* if the $x_i$ pairwise commute, the $d_i$ pairwise commute, $d_i$ commutes with $x_j$
for $i \neq j$, and $d_i x_i = x_i d_i + 1$ for every $i \in \sigma$. -/
@[expose]
def IsWeylPair (x d : σ → A) : Prop :=
  (∀ i j : σ, x i * x j = x j * x i) ∧
    (∀ i j : σ, d i * d j = d j * d i) ∧
    (∀ ⦃i j : σ⦄, i ≠ j → d i * x j = x j * d i) ∧
    (∀ i : σ, d i * x i = x i * d i + 1)

/-- Definitional equality for `IsWeylPair` in a semiring `A` (`[Semiring A]`). -/
theorem isWeylPair_def (x d : σ → A) :
    IsWeylPair x d =
      ((∀ i j : σ, x i * x j = x j * x i) ∧
        (∀ i j : σ, d i * d j = d j * d i) ∧
        (∀ ⦃i j : σ⦄, i ≠ j → d i * x j = x j * d i) ∧
        (∀ i : σ, d i * x i = x i * d i + 1)) :=
  rfl

/-- Unfolding equivalence characterizing `IsWeylPair x d` in a semiring `A` (`[Semiring A]`) by the
four Heisenberg–Weyl relations. -/
@[grind =]
theorem isWeylPair_iff {x d : σ → A} :
    IsWeylPair x d ↔
      (∀ i j : σ, x i * x j = x j * x i) ∧
        (∀ i j : σ, d i * d j = d j * d i) ∧
        (∀ ⦃i j : σ⦄, i ≠ j → d i * x j = x j * d i) ∧
        (∀ i : σ, d i * x i = x i * d i + 1) :=
  Iff.rfl

namespace IsWeylPair

/-- Coordinate elements in a Weyl pair in a semiring `A` (`[Semiring A]`) pairwise commute under
multiplication. -/
theorem x_mul_x {x d : σ → A} (h : IsWeylPair x d) (i j : σ) :
    x i * x j = x j * x i :=
  h.1 i j

/-- Differential elements in a Weyl pair in a semiring `A` (`[Semiring A]`) pairwise commute under
multiplication. -/
theorem d_mul_d {x d : σ → A} (h : IsWeylPair x d) (i j : σ) :
    d i * d j = d j * d i :=
  h.2.1 i j

/-- Distinct-index differential and coordinate elements in a Weyl pair in a semiring `A`
(`[Semiring A]`) commute. -/
theorem d_mul_x_of_ne {x d : σ → A} (h : IsWeylPair x d) {i j : σ} (hij : i ≠ j) :
    d i * x j = x j * d i :=
  h.2.2.1 hij

/-- Same-index differential and coordinate elements in a Weyl pair in a semiring `A`
(`[Semiring A]`) satisfy $d_i x_i = x_i d_i + 1$. -/
theorem d_mul_x_self {x d : σ → A} (h : IsWeylPair x d) (i : σ) :
    d i * x i = x i * d i + 1 :=
  h.2.2.2 i

/-- `Commute` form of `IsWeylPair.x_mul_x` in a semiring `A` (`[Semiring A]`). -/
theorem commute_x {x d : σ → A} (h : IsWeylPair x d) (i j : σ) :
    Commute (x i) (x j) :=
  h.x_mul_x i j

/-- `Commute` form of `IsWeylPair.d_mul_d` in a semiring `A` (`[Semiring A]`). -/
theorem commute_d {x d : σ → A} (h : IsWeylPair x d) (i j : σ) :
    Commute (d i) (d j) :=
  h.d_mul_d i j

/-- `Commute` form of `IsWeylPair.d_mul_x_of_ne` in a semiring `A` (`[Semiring A]`). -/
theorem commute_d_x_of_ne {x d : σ → A} (h : IsWeylPair x d) {i j : σ} (hij : i ≠ j) :
    Commute (d i) (x j) :=
  h.d_mul_x_of_ne hij

/-- Any ring homomorphism `f : A →+* B` between semirings `[Semiring A] [Semiring B]` pushes a Weyl
pair forward to a Weyl pair. -/
theorem map (f : A →+* B) {x d : σ → A} (h : IsWeylPair x d) :
    IsWeylPair (f ∘ x) (f ∘ d) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa only [Function.comp_apply, ← map_mul] using congrArg f (h.x_mul_x i j)
  · simpa only [Function.comp_apply, ← map_mul] using congrArg f (h.d_mul_d i j)
  · simpa only [Function.comp_apply, ← map_mul] using congrArg f (h.d_mul_x_of_ne hij)
  · simpa only [Function.comp_apply, ← map_mul, map_add, map_one] using
      congrArg f (h.d_mul_x_self i)

/-- Along an injective ring homomorphism `f : A →+* B` between semirings
`[Semiring A] [Semiring B]`, `f ∘ x` and `f ∘ d` form a Weyl pair in `B` if and only if `x` and `d`
form a Weyl pair in `A`. -/
theorem map_iff {f : A →+* B} (hf : Function.Injective f) {x d : σ → A} :
    IsWeylPair (f ∘ x) (f ∘ d) ↔ IsWeylPair x d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  refine ⟨fun i j ↦ hf ?_, fun i j ↦ hf ?_, fun i j hij ↦ hf ?_, fun i ↦ hf ?_⟩
  · simpa only [map_mul, Function.comp_apply] using h.x_mul_x i j
  · simpa only [map_mul, Function.comp_apply] using h.d_mul_d i j
  · simpa only [map_mul, Function.comp_apply] using h.d_mul_x_of_ne hij
  · simpa only [map_add, map_mul, map_one, Function.comp_apply] using h.d_mul_x_self i

/-- Power commutation identity $d_i x_i^m = x_i^m d_i + m \cdot x_i^{m - 1}$ in a semiring `A`
(`[Semiring A]`), valid for all $m \in \mathbb{N}$ (including $m = 0$). -/
theorem d_mul_x_pow_self {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    d i * x i ^ m = x i ^ m * d i + m • x i ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp [h.d_mul_x_self i]
    · calc
        d i * x i ^ (n + 2)
          = (d i * x i ^ (n + 1)) * x i := by rw [pow_succ, mul_assoc]
        _ = (x i ^ (n + 1) * d i + (n + 1) • x i ^ n) * x i := by rw [ih, Nat.add_sub_cancel]
        _ = x i ^ (n + 1) * (d i * x i) + ((n + 1) • x i ^ n) * x i := by
              rw [add_mul, mul_assoc]
        _ = x i ^ (n + 1) * (x i * d i + 1) + (n + 1) • (x i ^ n * x i) := by
              rw [h.d_mul_x_self i, smul_mul_assoc]
        _ = x i ^ (n + 2) * d i + (n + 2) • x i ^ (n + 1) := by
              rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, ← pow_succ, add_assoc,
                add_comm (x i ^ (n + 1)), ← succ_nsmul]

/-- Power commutation identity $d_i^m x_i = x_i d_i^m + m \cdot d_i^{m - 1}$ in a semiring `A`
(`[Semiring A]`), valid for all $m \in \mathbb{N}$ (including $m = 0$). -/
theorem d_pow_mul_x_self {x d : σ → A} (h : IsWeylPair x d) (i : σ) (m : ℕ) :
    d i ^ m * x i = x i * d i ^ m + m • d i ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp [h.d_mul_x_self i]
    · calc
        d i ^ (n + 2) * x i
          = d i * (d i ^ (n + 1) * x i) := by rw [pow_succ', mul_assoc]
        _ = d i * (x i * d i ^ (n + 1) + (n + 1) • d i ^ n) := by rw [ih, Nat.add_sub_cancel]
        _ = (d i * x i) * d i ^ (n + 1) + d i * ((n + 1) • d i ^ n) := by
              rw [mul_add, mul_assoc]
        _ = (x i * d i + 1) * d i ^ (n + 1) + (n + 1) • (d i * d i ^ n) := by
              rw [h.d_mul_x_self i, mul_smul_comm]
        _ = x i * d i ^ (n + 2) + (n + 2) • d i ^ (n + 1) := by
              rw [add_mul, one_mul, mul_assoc, ← pow_succ', ← pow_succ', add_assoc,
                add_comm (d i ^ (n + 1)), ← succ_nsmul]

end IsWeylPair

/-- Composing with a ring isomorphism `e : A ≃+* B` between semirings `[Semiring A] [Semiring B]`
preserves and reflects Weyl pairs. -/
@[simp, grind =]
theorem RingEquiv.isWeylPair_comp_iff (e : A ≃+* B) {x d : σ → A} :
    IsWeylPair (e ∘ x) (e ∘ d) ↔ IsWeylPair x d :=
  IsWeylPair.map_iff (f := e.toRingHom) e.injective

end WeylPairSemiring

section WeylPairRing

variable {A σ : Type*} [Ring A]

namespace IsWeylPair

/-- Additive commutator form $d_i x_i - x_i d_i = 1$ of the Weyl relation in a ring `A`
(`[Ring A]`). -/
theorem d_mul_x_sub_x_mul_d_self {x d : σ → A} (h : IsWeylPair x d) (i : σ) :
    d i * x i - x i * d i = 1 :=
  sub_eq_of_eq_add' (h.d_mul_x_self i)

end IsWeylPair

end WeylPairRing

namespace WeylAlgebra

/-- Generating binary relation on `FreeAlgebra k (σ ⊕ σ)` over `[CommSemiring k]` encoding the
Heisenberg–Weyl relations between `Sum.inl i` (representing $X_i$) and `Sum.inr i` (representing
$D_i$). -/
inductive Rel (k σ : Type*) [CommSemiring k] :
    FreeAlgebra k (σ ⊕ σ) → FreeAlgebra k (σ ⊕ σ) → Prop
  /-- Coordinate generators pairwise commute: $X_i X_j = X_j X_i$. -/
  | x_comm (i j : σ) :
      Rel k σ (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i))
  /-- Differential generators pairwise commute: $D_i D_j = D_j D_i$. -/
  | d_comm (i j : σ) :
      Rel k σ (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inr j))
        (FreeAlgebra.ι k (Sum.inr j) * FreeAlgebra.ι k (Sum.inr i))
  /-- Distinct-index differential and coordinate generators commute: $D_i X_j = X_j D_i$. -/
  | d_x_comm {i j : σ} (hij : i ≠ j) :
      Rel k σ (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inr i))
  /-- Same-index Heisenberg commutation relation: $D_i X_i = X_i D_i + 1$. -/
  | d_x_self (i : σ) :
      Rel k σ (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inl i))
        (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inr i) + 1)

end WeylAlgebra

/-- The universal Weyl algebra $W_\sigma(k)$ over a commutative semiring `k` (`[CommSemiring k]`)
on an index type $\sigma$, constructed as the quotient of the free $k$-algebra on
$\sigma \oplus \sigma$ by the Heisenberg–Weyl relations `WeylAlgebra.Rel k σ`. -/
@[expose]
def WeylAlgebra (k σ : Type*) [CommSemiring k] : Type _ :=
  RingQuot (WeylAlgebra.Rel k σ)

namespace WeylAlgebra

section Instances

/-- Semiring structure on `WeylAlgebra k σ` over `[CommSemiring k]`, inherited from `RingQuot`. -/
instance instSemiring (k σ : Type*) [CommSemiring k] : Semiring (WeylAlgebra k σ) :=
  inferInstanceAs (Semiring (RingQuot (Rel k σ)))

/-- Ring structure on `WeylAlgebra R σ` over `[CommRing R]`, inherited from `RingQuot`. -/
instance instRing (R σ : Type*) [CommRing R] : Ring (WeylAlgebra R σ) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ)))

/-- Default `0` inhabitant on `WeylAlgebra k σ` over `[CommSemiring k]`. -/
instance instInhabited (k σ : Type*) [CommSemiring k] : Inhabited (WeylAlgebra k σ) :=
  inferInstanceAs (Inhabited (RingQuot (Rel k σ)))

/-- Scalar action on `WeylAlgebra k σ` for `[CommSemiring R] [CommSemiring k] [Algebra R k]`,
delegated to `RingQuot` to avoid `ℕ`- and `ℤ`-algebra diamonds. -/
instance (priority := 900) instSMul (R k σ : Type*) [CommSemiring R] [CommSemiring k]
    [Algebra R k] : SMul R (WeylAlgebra k σ) :=
  inferInstanceAs (SMul R (RingQuot (Rel k σ)))

/-- `R`-algebra structure on `WeylAlgebra k σ` for `[CommSemiring R] [CommSemiring k]
[Algebra R k]`. -/
instance (priority := 900) instAlgebraTower (R k σ : Type*) [CommSemiring R] [CommSemiring k]
    [Algebra R k] : Algebra R (WeylAlgebra k σ) :=
  inferInstanceAs (Algebra R (RingQuot (Rel k σ)))

/-- Canonical `k`-algebra structure on `WeylAlgebra k σ` over `[CommSemiring k]`. -/
instance instAlgebra (k σ : Type*) [CommSemiring k] : Algebra k (WeylAlgebra k σ) :=
  inferInstance

/-- Scalar tower compatibility on `WeylAlgebra k σ` for `[CommSemiring R] [CommSemiring S]
[CommSemiring k] [SMul R S] [Algebra R k] [Algebra S k] [IsScalarTower R S k]`. -/
instance instIsScalarTower (R S k σ : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring k]
    [SMul R S] [Algebra R k] [Algebra S k] [IsScalarTower R S k] :
    IsScalarTower R S (WeylAlgebra k σ) :=
  inferInstanceAs (IsScalarTower R S (RingQuot (Rel k σ)))

/-- Commuting scalar actions on `WeylAlgebra k σ` for `[CommSemiring R] [CommSemiring S]
[CommSemiring k] [Algebra R k] [Algebra S k]`. -/
instance instSMulCommClass (R S k σ : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring k]
    [Algebra R k] [Algebra S k] :
    SMulCommClass R S (WeylAlgebra k σ) :=
  inferInstanceAs (SMulCommClass R S (RingQuot (Rel k σ)))

end Instances

section Presentation

variable (k : Type*) [CommSemiring k] {σ A : Type*} [Semiring A] [Algebra k A]

/-- The $i$-th coordinate generator $X_i \in W_\sigma(k)$ over `[CommSemiring k]`. -/
@[expose]
def X {σ : Type*} (i : σ) : WeylAlgebra k σ :=
  RingQuot.mkAlgHom k (Rel k σ) (FreeAlgebra.ι k (Sum.inl i))

/-- Definitional equality for `WeylAlgebra.X` over `[CommSemiring k]`. -/
theorem X_def {σ : Type*} (i : σ) :
    X k i = RingQuot.mkAlgHom k (Rel k σ) (FreeAlgebra.ι k (Sum.inl i)) :=
  rfl

/-- The $i$-th differential generator $D_i \in W_\sigma(k)$ over `[CommSemiring k]`. -/
@[expose]
def D {σ : Type*} (i : σ) : WeylAlgebra k σ :=
  RingQuot.mkAlgHom k (Rel k σ) (FreeAlgebra.ι k (Sum.inr i))

/-- Definitional equality for `WeylAlgebra.D` over `[CommSemiring k]`. -/
theorem D_def {σ : Type*} (i : σ) :
    D k i = RingQuot.mkAlgHom k (Rel k σ) (FreeAlgebra.ι k (Sum.inr i)) :=
  rfl

/-- Over `[CommSemiring k]`, the canonical generators `X k` and `D k` form a Weyl pair in
`WeylAlgebra k σ`. -/
theorem isWeylPair_X_D (σ : Type*) :
    IsWeylPair (X k (σ := σ)) (D k (σ := σ)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have h := RingQuot.mkAlgHom_rel k (Rel.x_comm (k := k) i j)
    rw [map_mul, map_mul] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel k (Rel.d_comm (k := k) i j)
    rw [map_mul, map_mul] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel k (Rel.d_x_comm (k := k) hij)
    rw [map_mul, map_mul] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel k (Rel.d_x_self (k := k) i)
    rw [map_mul, map_add, map_mul, map_one] at h
    exact h

variable {k}

/-- Coordinate generators in `WeylAlgebra k σ` over `[CommSemiring k]` pairwise commute. -/
theorem X_mul_X (i j : σ) : X k i * X k j = X k j * X k i :=
  (isWeylPair_X_D k σ).x_mul_x i j

/-- Differential generators in `WeylAlgebra k σ` over `[CommSemiring k]` pairwise commute. -/
theorem D_mul_D (i j : σ) : D k i * D k j = D k j * D k i :=
  (isWeylPair_X_D k σ).d_mul_d i j

/-- Distinct-index differential and coordinate generators in `WeylAlgebra k σ` over
`[CommSemiring k]` commute. -/
theorem D_mul_X_of_ne {i j : σ} (hij : i ≠ j) : D k i * X k j = X k j * D k i :=
  (isWeylPair_X_D k σ).d_mul_x_of_ne hij

/-- Same-index Heisenberg commutation relation $D_i X_i = X_i D_i + 1$ in `WeylAlgebra k σ` over
`[CommSemiring k]`. -/
@[grind =]
theorem D_mul_X_self (i : σ) : D k i * X k i = X k i * D k i + 1 :=
  (isWeylPair_X_D k σ).d_mul_x_self i

/-- Power commutation identity $D_i X_i^m = X_i^m D_i + m \cdot X_i^{m - 1}$ in
`WeylAlgebra k σ` over `[CommSemiring k]`. -/
theorem D_mul_X_pow_self (i : σ) (m : ℕ) :
    D k i * X k i ^ m = X k i ^ m * D k i + m • X k i ^ (m - 1) :=
  (isWeylPair_X_D k σ).d_mul_x_pow_self i m

/-- Power commutation identity $D_i^m X_i = X_i D_i^m + m \cdot D_i^{m - 1}$ in
`WeylAlgebra k σ` over `[CommSemiring k]`. -/
theorem D_pow_mul_X_self (i : σ) (m : ℕ) :
    D k i ^ m * X k i = X k i * D k i ^ m + m • D k i ^ (m - 1) :=
  (isWeylPair_X_D k σ).d_pow_mul_x_self i m

/-- `Commute` form of `WeylAlgebra.X_mul_X` over `[CommSemiring k]`. -/
theorem commute_X (i j : σ) : Commute (X k i) (X k j) :=
  (isWeylPair_X_D k σ).commute_x i j

/-- `Commute` form of `WeylAlgebra.D_mul_D` over `[CommSemiring k]`. -/
theorem commute_D (i j : σ) : Commute (D k i) (D k j) :=
  (isWeylPair_X_D k σ).commute_d i j

/-- `Commute` form of `WeylAlgebra.D_mul_X_of_ne` over `[CommSemiring k]`. -/
theorem commute_D_X_of_ne {i j : σ} (hij : i ≠ j) : Commute (D k i) (X k j) :=
  (isWeylPair_X_D k σ).commute_d_x_of_ne hij

/-- For `[CommSemiring k] [Semiring A] [Algebra k A]`, evaluating
`FreeAlgebra.lift k (Sum.elim x d)` on a Weyl pair `(x, d)` respects the generating
Heisenberg–Weyl relations `WeylAlgebra.Rel k σ`. -/
theorem lift_freeAlgebra_rel {x d : σ → A} (h : IsWeylPair x d)
    {u v : FreeAlgebra k (σ ⊕ σ)} (hrel : Rel k σ u v) :
    FreeAlgebra.lift k (Sum.elim x d) u = FreeAlgebra.lift k (Sum.elim x d) v := by
  rcases hrel with ⟨i, j⟩ | ⟨i, j⟩ | @⟨i, j, hij⟩ | ⟨i⟩
  · simp [h.x_mul_x i j]
  · simp [h.d_mul_d i j]
  · simp [h.d_mul_x_of_ne hij]
  · simp [h.d_mul_x_self i]

variable (k) in
/-- Universal property of the Weyl algebra for `[CommSemiring k] [Semiring A] [Algebra k A]`:
$k$-algebra homomorphisms $W_\sigma(k) \to A$ are in canonical bijection with Weyl pairs in $A$. -/
@[expose]
def lift :
    {p : (σ → A) × (σ → A) // IsWeylPair p.1 p.2} ≃ (WeylAlgebra k σ →ₐ[k] A) where
  toFun p :=
    RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2),
        fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel⟩
  invFun F :=
    ⟨(F ∘ X k, F ∘ D k), (isWeylPair_X_D k σ).map F.toRingHom⟩
  left_inv p := by
    ext i
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
        (FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel)
        (FreeAlgebra.ι k (Sum.inl i))).trans (by simp)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
        (FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel)
        (FreeAlgebra.ι k (Sum.inr i))).trans (by simp)
  right_inv F := by
    let F' : RingQuot (Rel k σ) →ₐ[k] A := F
    change RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (Sum.elim (F ∘ X k) (F ∘ D k)),
        fun _ _ hrel ↦ lift_freeAlgebra_rel ((isWeylPair_X_D k σ).map F.toRingHom) hrel⟩ = F'
    apply RingQuot.ringQuot_ext' k
    apply FreeAlgebra.hom_ext
    ext (i | i)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
        (FreeAlgebra.lift k (Sum.elim (F ∘ X k) (F ∘ D k)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel ((isWeylPair_X_D k σ).map F.toRingHom) hrel)
        (FreeAlgebra.ι k (Sum.inl i))).trans
          (FreeAlgebra.lift_ι_apply (Sum.elim (F ∘ X k) (F ∘ D k)) (Sum.inl i))
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
        (FreeAlgebra.lift k (Sum.elim (F ∘ X k) (F ∘ D k)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel ((isWeylPair_X_D k σ).map F.toRingHom) hrel)
        (FreeAlgebra.ι k (Sum.inr i))).trans
          (FreeAlgebra.lift_ι_apply (Sum.elim (F ∘ X k) (F ∘ D k)) (Sum.inr i))

/-- Definitional formula for `WeylAlgebra.lift` (`[CommSemiring k] [Semiring A] [Algebra k A]`) in
terms of `RingQuot.liftAlgHom` and `FreeAlgebra.lift`. -/
theorem lift_def (p : {p : (σ → A) × (σ → A) // IsWeylPair p.1 p.2}) :
    lift k p =
      RingQuot.liftAlgHom k
        ⟨FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2),
          fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel⟩ :=
  rfl

/-- Evaluating `WeylAlgebra.lift k p` (`[CommSemiring k] [Semiring A] [Algebra k A]`) on the
coordinate generator `X k i` returns `p.1.1 i`. -/
@[simp, grind =]
theorem lift_X (p : {p : (σ → A) × (σ → A) // IsWeylPair p.1 p.2}) (i : σ) :
    lift k p (X k i) = p.val.1 i := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
    (FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel)
    (FreeAlgebra.ι k (Sum.inl i))).trans (by simp)

/-- Evaluating `WeylAlgebra.lift k p` (`[CommSemiring k] [Semiring A] [Algebra k A]`) on the
differential generator `D k i` returns `p.1.2 i`. -/
@[simp, grind =]
theorem lift_D (p : {p : (σ → A) × (σ → A) // IsWeylPair p.1 p.2}) (i : σ) :
    lift k p (D k i) = p.val.2 i := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k σ)
    (FreeAlgebra.lift k (Sum.elim p.val.1 p.val.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.property hrel)
    (FreeAlgebra.ι k (Sum.inr i))).trans (by simp)

/-- Applying `(WeylAlgebra.lift k).symm` (`[CommSemiring k] [Semiring A] [Algebra k A]`) to a
$k$-algebra homomorphism `F` extracts the Weyl pair `(F ∘ X k, F ∘ D k)`. -/
@[simp, grind =]
theorem lift_symm_apply (F : WeylAlgebra k σ →ₐ[k] A) :
    ((lift k).symm F : (σ → A) × (σ → A)) = (F ∘ X k, F ∘ D k) :=
  rfl

/-- For `[CommSemiring k] [Semiring A] [Algebra k A]`, two $k$-algebra homomorphisms out of
`WeylAlgebra k σ` are equal if they agree on all coordinate generators `X k i` and differential
generators `D k i`. -/
@[ext (iff := false)]
theorem algHom_ext {f g : WeylAlgebra k σ →ₐ[k] A}
    (hX : ∀ i : σ, f (X k i) = g (X k i))
    (hD : ∀ i : σ, f (D k i) = g (D k i)) : f = g := by
  apply (lift k).symm.injective
  ext i
  · exact hX i
  · exact hD i

/-- For `[CommSemiring k] [Semiring A] [Algebra k A]`, two $k$-algebra homomorphisms out of
`WeylAlgebra k σ` coincide if and only if they agree on all generators `X k i` and `D k i`. -/
theorem algHom_ext_iff {f g : WeylAlgebra k σ →ₐ[k] A} :
    f = g ↔ (∀ i : σ, f (X k i) = g (X k i)) ∧ (∀ i : σ, f (D k i) = g (D k i)) :=
  ⟨fun h ↦ ⟨fun i ↦ congrArg (· (X k i)) h, fun i ↦ congrArg (· (D k i)) h⟩,
    fun ⟨hX, hD⟩ ↦ algHom_ext hX hD⟩

/-- For `[CommSemiring k] [Semiring A] [Algebra k A]`, two $k$-algebra equivalences out of
`WeylAlgebra k σ` are equal if they agree on all generators `X k i` and `D k i`. -/
@[ext (iff := false)]
theorem algEquiv_ext {f g : WeylAlgebra k σ ≃ₐ[k] A}
    (hX : ∀ i : σ, f (X k i) = g (X k i))
    (hD : ∀ i : σ, f (D k i) = g (D k i)) : f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext hX hD)

/-- For `[CommSemiring k] [Semiring A] [Algebra k A]`, two $k$-algebra equivalences out of
`WeylAlgebra k σ` coincide if and only if they agree on all generators `X k i` and `D k i`. -/
theorem algEquiv_ext_iff {f g : WeylAlgebra k σ ≃ₐ[k] A} :
    f = g ↔ (∀ i : σ, f (X k i) = g (X k i)) ∧ (∀ i : σ, f (D k i) = g (D k i)) :=
  ⟨fun h ↦ ⟨fun i ↦ congrArg (· (X k i)) h, fun i ↦ congrArg (· (D k i)) h⟩,
    fun ⟨hX, hD⟩ ↦ algEquiv_ext hX hD⟩

variable (k σ) in
/-- The canonical generating set $\{X_i \mid i \in \sigma\} \cup \{D_i \mid i \in \sigma\}$ of
`WeylAlgebra k σ` over `[CommSemiring k]`. -/
@[expose]
def generators : Set (WeylAlgebra k σ) :=
  Set.range (X k (σ := σ)) ∪ Set.range (D k (σ := σ))

variable (k σ) in
/-- Definitional equality for `WeylAlgebra.generators` over `[CommSemiring k]`. -/
theorem generators_def :
    generators k σ = Set.range (X k (σ := σ)) ∪ Set.range (D k (σ := σ)) :=
  rfl

/-- Membership characterization for `WeylAlgebra.generators k σ` over `[CommSemiring k]`. -/
@[simp, grind =]
theorem mem_generators_iff {w : WeylAlgebra k σ} :
    w ∈ generators k σ ↔ (∃ i : σ, X k i = w) ∨ (∃ i : σ, D k i = w) :=
  Iff.rfl

/-- Every coordinate generator `X k i` belongs to `WeylAlgebra.generators k σ` over
`[CommSemiring k]`. -/
theorem X_mem_generators (i : σ) : X k i ∈ generators k σ :=
  Or.inl ⟨i, rfl⟩

/-- Every differential generator `D k i` belongs to `WeylAlgebra.generators k σ` over
`[CommSemiring k]`. -/
theorem D_mem_generators (i : σ) : D k i ∈ generators k σ :=
  Or.inr ⟨i, rfl⟩

/-- Structural induction principle on `WeylAlgebra k σ` over `[CommSemiring k]`: a predicate closed
under scalars from `k`, the generators `X k i` and `D k i`, addition, and multiplication holds on
all of `WeylAlgebra k σ`. -/
@[elab_as_elim]
theorem induction_on {motive : WeylAlgebra k σ → Prop} (w : WeylAlgebra k σ)
    (halg : ∀ r : k, motive (algebraMap k (WeylAlgebra k σ) r))
    (hX : ∀ i : σ, motive (X k i))
    (hD : ∀ i : σ, motive (D k i))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  let mkW : FreeAlgebra k (σ ⊕ σ) →ₐ[k] WeylAlgebra k σ := RingQuot.mkAlgHom k (Rel k σ)
  have hsurj : Function.Surjective mkW := RingQuot.mkAlgHom_surjective k (Rel k σ)
  obtain ⟨u, rfl⟩ := hsurj w
  induction u with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact halg r
  | grade1 s =>
    rcases s with i | i
    · exact hX i
    · exact hD i
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

variable (k σ) in
/-- Over `[CommSemiring k]`, the canonical generators `X` and `D` generate `WeylAlgebra k σ` as a
$k$-algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin k (generators k σ) = ⊤ := by
  suffices ∀ w : WeylAlgebra k σ, w ∈ Algebra.adjoin k (generators k σ) from
    eq_top_iff.mpr fun w _ ↦ this w
  intro w
  induction w using induction_on with
  | halg r => exact (Algebra.adjoin k (generators k σ)).algebraMap_mem r
  | hX i => exact Algebra.subset_adjoin (X_mem_generators i)
  | hD i => exact Algebra.subset_adjoin (D_mem_generators i)
  | hadd a b ha hb => exact (Algebra.adjoin k (generators k σ)).add_mem ha hb
  | hmul a b ha hb => exact (Algebra.adjoin k (generators k σ)).mul_mem ha hb

end Presentation

section EmptyIndex

/-- Over any semiring `k` (`[Semiring k]`) and empty index type `σ` (`[IsEmpty σ]`), the empty
families form a Weyl pair in `k`. -/
theorem isWeylPair_isEmpty (k σ : Type*) [Semiring k] [IsEmpty σ] :
    IsWeylPair (IsEmpty.elim ‹IsEmpty σ› : σ → k) (IsEmpty.elim ‹IsEmpty σ›) :=
  ⟨isEmptyElim, isEmptyElim, fun {i} ↦ isEmptyElim i, isEmptyElim⟩

/-- For `(k σ : Type*) [CommSemiring k] [IsEmpty σ]`, the canonical scalar map identifies `k` with
`WeylAlgebra k σ` as a $k$-algebra. -/
@[expose]
def isEmptyAlgEquiv (k σ : Type*) [CommSemiring k] [IsEmpty σ] :
    k ≃ₐ[k] WeylAlgebra k σ :=
  AlgEquiv.ofAlgHom
    (Algebra.ofId k (WeylAlgebra k σ))
    (lift k ⟨(IsEmpty.elim ‹IsEmpty σ›, IsEmpty.elim ‹IsEmpty σ›), isWeylPair_isEmpty k σ⟩)
    (algHom_ext isEmptyElim isEmptyElim)
    (by ext)

/-- Definitional formula for `WeylAlgebra.isEmptyAlgEquiv` (`[CommSemiring k] [IsEmpty σ]`) in terms
of `Algebra.ofId` and `WeylAlgebra.lift`. -/
theorem isEmptyAlgEquiv_def (k σ : Type*) [CommSemiring k] [IsEmpty σ] :
    isEmptyAlgEquiv k σ =
      AlgEquiv.ofAlgHom
        (Algebra.ofId k (WeylAlgebra k σ))
        (lift k ⟨(IsEmpty.elim ‹IsEmpty σ›, IsEmpty.elim ‹IsEmpty σ›), isWeylPair_isEmpty k σ⟩)
        (algHom_ext isEmptyElim isEmptyElim)
        (by ext) :=
  rfl

/-- For `[CommSemiring k] [IsEmpty σ]`, applying `WeylAlgebra.isEmptyAlgEquiv k σ` to a scalar
`r : k` agrees with `algebraMap k (WeylAlgebra k σ) r`. -/
@[simp, grind =]
theorem isEmptyAlgEquiv_apply (k σ : Type*) [CommSemiring k] [IsEmpty σ] (r : k) :
    isEmptyAlgEquiv k σ r = algebraMap k (WeylAlgebra k σ) r :=
  rfl

/-- For `[CommSemiring k] [IsEmpty σ]`, applying `(WeylAlgebra.isEmptyAlgEquiv k σ).symm` to
`algebraMap k (WeylAlgebra k σ) r` returns `r`. -/
@[grind =]
theorem isEmptyAlgEquiv_symm_algebraMap (k σ : Type*) [CommSemiring k] [IsEmpty σ] (r : k) :
    (isEmptyAlgEquiv k σ).symm (algebraMap k (WeylAlgebra k σ) r) = r := by
  simp

end EmptyIndex

section Symmetries

variable {R σ : Type*} [CommRing R]

/-- Over `[CommRing R]`, the additive commutator relation $D_i X_i - X_i D_i = 1$ holds in
`WeylAlgebra R σ`. -/
theorem D_mul_X_sub_X_mul_D_self (i : σ) : D R i * X R i - X R i * D R i = 1 :=
  (isWeylPair_X_D R σ).d_mul_x_sub_x_mul_d_self i

variable (R σ) in
private theorem isWeylPair_neg_D_X :
    IsWeylPair (fun i : σ ↦ -D R i) (X R (σ := σ)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ X_mul_X i j, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [D_mul_D i j]
  · simp [D_mul_X_of_ne hij.symm]
  · rw [mul_neg, neg_mul, D_mul_X_self, neg_add, neg_add_cancel_right]

variable (R σ) in
private theorem isWeylPair_D_neg_X :
    IsWeylPair (D R (σ := σ)) (fun i : σ ↦ -X R i) := by
  refine ⟨fun i j ↦ D_mul_D i j, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [X_mul_X i j]
  · simp [D_mul_X_of_ne hij.symm]
  · rw [neg_mul, mul_neg, D_mul_X_self, neg_add, neg_add_cancel_right]

variable (R σ) in
/-- Over `[CommRing R]`, the formal symplectic Fourier $R$-algebra automorphism of
`WeylAlgebra R σ`, sending $X_i \mapsto -D_i$ and $D_i \mapsto X_i$, with inverse sending
$X_i \mapsto D_i$ and $D_i \mapsto -X_i$. -/
def fourierAlgEquiv :
    WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ :=
  AlgEquiv.ofAlgHom
    (lift R ⟨(fun i ↦ -D R i, X R), isWeylPair_neg_D_X R σ⟩)
    (lift R ⟨(D R, fun i ↦ -X R i), isWeylPair_D_neg_X R σ⟩)
    (by ext i <;> simp)
    (by ext i <;> simp)

/-- Over `[CommRing R]`, `fourierAlgEquiv R σ` maps `X R i` to `-D R i`. -/
@[simp, grind =]
theorem fourierAlgEquiv_X (i : σ) : fourierAlgEquiv R σ (X R i) = -D R i := by
  simp [fourierAlgEquiv]

/-- Over `[CommRing R]`, `fourierAlgEquiv R σ` maps `D R i` to `X R i`. -/
@[simp, grind =]
theorem fourierAlgEquiv_D (i : σ) : fourierAlgEquiv R σ (D R i) = X R i := by
  simp [fourierAlgEquiv]

/-- Over `[CommRing R]`, `(fourierAlgEquiv R σ).symm` maps `X R i` to `D R i`. -/
@[simp, grind =]
theorem fourierAlgEquiv_symm_X (i : σ) : (fourierAlgEquiv R σ).symm (X R i) = D R i := by
  simp [fourierAlgEquiv]

/-- Over `[CommRing R]`, `(fourierAlgEquiv R σ).symm` maps `D R i` to `-X R i`. -/
@[simp, grind =]
theorem fourierAlgEquiv_symm_D (i : σ) : (fourierAlgEquiv R σ).symm (D R i) = -X R i := by
  simp [fourierAlgEquiv]

/-- Uniqueness of the symplectic Fourier automorphism over `[CommRing R]`: any $R$-algebra
automorphism of `WeylAlgebra R σ` sending $X_i \mapsto -D_i$ and $D_i \mapsto X_i$ equals
`fourierAlgEquiv R σ`. -/
theorem eq_fourierAlgEquiv {e : WeylAlgebra R σ ≃ₐ[R] WeylAlgebra R σ}
    (hX : ∀ i : σ, e (X R i) = -D R i)
    (hD : ∀ i : σ, e (D R i) = X R i) : e = fourierAlgEquiv R σ :=
  algEquiv_ext (fun i ↦ (hX i).trans (fourierAlgEquiv_X i).symm)
    (fun i ↦ (hD i).trans (fourierAlgEquiv_D i).symm)

/-- Over `[CommRing R]`, applying `fourierAlgEquiv` twice negates every coordinate generator
$X_i$. -/
theorem fourierAlgEquiv_sq_X (i : σ) :
    fourierAlgEquiv R σ (fourierAlgEquiv R σ (X R i)) = -X R i := by
  simp

/-- Over `[CommRing R]`, applying `fourierAlgEquiv` twice negates every differential generator
$D_i$. -/
theorem fourierAlgEquiv_sq_D (i : σ) :
    fourierAlgEquiv R σ (fourierAlgEquiv R σ (D R i)) = -D R i := by
  simp

variable (R σ) in
/-- Over `[CommRing R]`, the fourfold iterate of the symplectic Fourier automorphism
`fourierAlgEquiv` is the identity automorphism of `WeylAlgebra R σ`. -/
theorem fourierAlgEquiv_pow_four :
    (fourierAlgEquiv R σ).trans
      ((fourierAlgEquiv R σ).trans
        ((fourierAlgEquiv R σ).trans (fourierAlgEquiv R σ))) = AlgEquiv.refl := by
  ext i <;> simp

variable (R σ) in
private theorem isWeylPair_op_X_neg_D :
    IsWeylPair (fun i : σ ↦ MulOpposite.op (X R i)) (fun i : σ ↦ MulOpposite.op (-D R i)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [← MulOpposite.op_mul, X_mul_X j i]
  · simp only [← MulOpposite.op_mul, neg_mul_neg, D_mul_D j i]
  · simp only [← MulOpposite.op_mul, mul_neg, neg_mul, D_mul_X_of_ne hij]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add,
      mul_neg, neg_mul, D_mul_X_self, neg_add, neg_add_cancel_right]

variable (R σ) in
private def transposeHom :
    WeylAlgebra R σ →ₐ[R] (WeylAlgebra R σ)ᵐᵒᵖ :=
  lift R ⟨(fun i ↦ MulOpposite.op (X R i), fun i ↦ MulOpposite.op (-D R i)),
    isWeylPair_op_X_neg_D R σ⟩

variable (R σ) in
/-- Over `[CommRing R]`, the formal transpose $R$-algebra isomorphism from `WeylAlgebra R σ` onto
its opposite algebra `(WeylAlgebra R σ)ᵐᵒᵖ`, sending $X_i \mapsto X_i^{\mathrm{op}}$ and
$D_i \mapsto (-D_i)^{\mathrm{op}}$. -/
def transposeAlgEquiv :
    WeylAlgebra R σ ≃ₐ[R] (WeylAlgebra R σ)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom
    (transposeHom R σ)
    (AlgHom.opComm (transposeHom R σ))
    (by
      ext y
      obtain ⟨w, rfl⟩ := MulOpposite.op_surjective y
      induction w using induction_on with
      | halg r => simp
      | hX i => simp [transposeHom]
      | hD i => simp [transposeHom]
      | hadd a b ha hb => simp_all [MulOpposite.op_add]
      | hmul a b ha hb => simp_all [← MulOpposite.op_mul])
    (by ext i <;> simp [transposeHom])

/-- Over `[CommRing R]`, `transposeAlgEquiv R σ` maps `X R i` to `MulOpposite.op (X R i)`. -/
@[simp, grind =]
theorem transposeAlgEquiv_X (i : σ) :
    transposeAlgEquiv R σ (X R i) = MulOpposite.op (X R i) := by
  simp [transposeAlgEquiv, transposeHom]

/-- Over `[CommRing R]`, `transposeAlgEquiv R σ` maps `D R i` to `-MulOpposite.op (D R i)`. -/
@[simp, grind =]
theorem transposeAlgEquiv_D (i : σ) :
    transposeAlgEquiv R σ (D R i) = -MulOpposite.op (D R i) := by
  simp [transposeAlgEquiv, transposeHom]

/-- Over `[CommRing R]`, `(transposeAlgEquiv R σ).symm` maps `MulOpposite.op (X R i)` to `X R i`. -/
@[simp, grind =]
theorem transposeAlgEquiv_symm_op_X (i : σ) :
    (transposeAlgEquiv R σ).symm (MulOpposite.op (X R i)) = X R i := by
  simp [transposeAlgEquiv, transposeHom]

/-- Over `[CommRing R]`, `(transposeAlgEquiv R σ).symm` maps `MulOpposite.op (D R i)` to
`-D R i`. -/
@[simp, grind =]
theorem transposeAlgEquiv_symm_op_D (i : σ) :
    (transposeAlgEquiv R σ).symm (MulOpposite.op (D R i)) = -D R i := by
  simp [transposeAlgEquiv, transposeHom]

/-- Uniqueness of the formal transpose isomorphism over `[CommRing R]`: any $R$-algebra isomorphism
from `WeylAlgebra R σ` to `(WeylAlgebra R σ)ᵐᵒᵖ` sending $X_i \mapsto X_i^{\mathrm{op}}$ and
$D_i \mapsto (-D_i)^{\mathrm{op}}$ equals `transposeAlgEquiv R σ`. -/
theorem eq_transposeAlgEquiv {e : WeylAlgebra R σ ≃ₐ[R] (WeylAlgebra R σ)ᵐᵒᵖ}
    (hX : ∀ i : σ, e (X R i) = MulOpposite.op (X R i))
    (hD : ∀ i : σ, e (D R i) = MulOpposite.op (-D R i)) : e = transposeAlgEquiv R σ :=
  algEquiv_ext (fun i ↦ (hX i).trans (transposeAlgEquiv_X i).symm)
    (fun i ↦ (hD i).trans ((MulOpposite.op_neg _).trans (transposeAlgEquiv_D i).symm))

end Symmetries

end WeylAlgebra

section TraceObstructionAndWitnesses

/-- **Wintner–Wielandt trace obstruction**: over a characteristic-zero commutative ring $K$, no
nontrivial finite free $K$-module $M$ admits a $\sigma$-indexed Weyl pair of $K$-linear
endomorphisms when $\sigma$ is nonempty. -/
theorem IsWeylPair.not_of_module_end_charZero {K M σ : Type*} [CommRing K] [CharZero K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M] [Nontrivial M]
    [Nonempty σ] {x d : σ → Module.End K M} : ¬ IsWeylPair x d := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hpos : 0 < Module.finrank K M := by
    rw [Module.finrank_eq_card_chooseBasisIndex]
    let b := Module.Free.chooseBasis K M
    have hne : Nonempty (Module.Free.ChooseBasisIndex K M) := by
      by_contra! hemp
      exact not_subsingleton M b.repr.subsingleton
    exact Fintype.card_pos
  have htr := congrArg (LinearMap.trace K M) (h.d_mul_x_sub_x_mul_d_self i)
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at htr
  exact Nat.cast_ne_zero.mpr hpos.ne' htr.symm

/-- Over a characteristic-zero commutative ring $K$, there is no $K$-algebra homomorphism from
`WeylAlgebra K σ` into `Module.End K M` for any nontrivial finite free $K$-module $M$ and nonempty
index type $\sigma$. -/
theorem WeylAlgebra.isEmpty_algHom_end_of_charZero (K M σ : Type*) [CommRing K] [CharZero K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M] [Nontrivial M]
    [Nonempty σ] : IsEmpty (WeylAlgebra K σ →ₐ[K] Module.End K M) :=
  ⟨fun F ↦ IsWeylPair.not_of_module_end_charZero
    ((WeylAlgebra.isWeylPair_X_D K σ).map F.toRingHom)⟩

/-- Upper-triangular $2 \times 2$ matrix unit $E_{01}$ over $\mathbb{Z}/2\mathbb{Z}$, serving as
the coordinate part of an explicit positive-characteristic finite-dimensional Weyl pair. -/
@[expose]
def charTwoMatrixX : Unit → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional equality for `charTwoMatrixX`. -/
theorem charTwoMatrixX_def :
    charTwoMatrixX = fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixX`. -/
@[simp, grind =]
theorem charTwoMatrixX_apply (u : Unit) (i j : Fin 2) :
    charTwoMatrixX u i j = if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Lower-triangular $2 \times 2$ matrix unit $E_{10}$ over $\mathbb{Z}/2\mathbb{Z}$, serving as
the differential part of an explicit positive-characteristic finite-dimensional Weyl pair. -/
@[expose]
def charTwoMatrixD : Unit → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional equality for `charTwoMatrixD`. -/
theorem charTwoMatrixD_def :
    charTwoMatrixD = fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixD`. -/
@[simp, grind =]
theorem charTwoMatrixD_apply (u : Unit) (i j : Fin 2) :
    charTwoMatrixD u i j = if i = 1 ∧ j = 0 then 1 else 0 :=
  rfl

/-- Sharpness witness for the Wintner–Wielandt trace obstruction: in characteristic $2$, the
$2 \times 2$ matrix units `charTwoMatrixX` and `charTwoMatrixD` form a Weyl pair in
$M_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem isWeylPair_charTwoMatrix : IsWeylPair charTwoMatrixX charTwoMatrixD := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hne ↦ (hne rfl).elim, fun () ↦ ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix generator `charTwoMatrixX ()` is nonzero in $M_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem charTwoMatrixX_ne_zero : charTwoMatrixX () ≠ 0 := by
  intro h
  have h01 : charTwoMatrixX () 0 1 = 0 := by rw [h]; rfl
  exact one_ne_zero h01

/-- In characteristic $2$, the matrix Weyl generator `charTwoMatrixX ()` is nilpotent of index
$2$. -/
theorem charTwoMatrixX_sq : charTwoMatrixX () ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- In characteristic $2$, the matrix Weyl generator `charTwoMatrixD ()` is nilpotent of index
$2$. -/
theorem charTwoMatrixD_sq : charTwoMatrixD () ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Multi-index (`Fin 2`) coordinate matrices over $\mathbb{Z}/2\mathbb{Z}$ acting as the Kronecker
products $E_{01} \otimes I_2$ (for index $0$) and $I_2 \otimes E_{01}$ (for index $1$) in
$M_{(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def charTwoMatrixFin2X : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2) :=
  fun k ↦ Matrix.of fun a b ↦
    if k = 0 then (if a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2 then 1 else 0)
    else (if a.1 = b.1 ∧ a.2 = 0 ∧ b.2 = 1 then 1 else 0)

/-- Definitional equality for `charTwoMatrixFin2X`. -/
theorem charTwoMatrixFin2X_def :
    charTwoMatrixFin2X = fun k ↦ Matrix.of fun a b ↦
      if k = 0 then (if a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2 then 1 else 0)
      else (if a.1 = b.1 ∧ a.2 = 0 ∧ b.2 = 1 then 1 else 0) :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixFin2X 0`. -/
@[simp, grind =]
theorem charTwoMatrixFin2X_zero_apply (a b : Fin 2 × Fin 2) :
    charTwoMatrixFin2X 0 a b = if a.1 = 0 ∧ b.1 = 1 ∧ a.2 = b.2 then 1 else 0 :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixFin2X 1`. -/
@[simp, grind =]
theorem charTwoMatrixFin2X_one_apply (a b : Fin 2 × Fin 2) :
    charTwoMatrixFin2X 1 a b = if a.1 = b.1 ∧ a.2 = 0 ∧ b.2 = 1 then 1 else 0 :=
  rfl

/-- Multi-index (`Fin 2`) differential matrices over $\mathbb{Z}/2\mathbb{Z}$ acting as the
Kronecker products $E_{10} \otimes I_2$ (for index $0$) and $I_2 \otimes E_{10}$ (for index $1$) in
$M_{(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def charTwoMatrixFin2D : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2) :=
  fun k ↦ Matrix.of fun a b ↦
    if k = 0 then (if a.1 = 1 ∧ b.1 = 0 ∧ a.2 = b.2 then 1 else 0)
    else (if a.1 = b.1 ∧ a.2 = 1 ∧ b.2 = 0 then 1 else 0)

/-- Definitional equality for `charTwoMatrixFin2D`. -/
theorem charTwoMatrixFin2D_def :
    charTwoMatrixFin2D = fun k ↦ Matrix.of fun a b ↦
      if k = 0 then (if a.1 = 1 ∧ b.1 = 0 ∧ a.2 = b.2 then 1 else 0)
      else (if a.1 = b.1 ∧ a.2 = 1 ∧ b.2 = 0 then 1 else 0) :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixFin2D 0`. -/
@[simp, grind =]
theorem charTwoMatrixFin2D_zero_apply (a b : Fin 2 × Fin 2) :
    charTwoMatrixFin2D 0 a b = if a.1 = 1 ∧ b.1 = 0 ∧ a.2 = b.2 then 1 else 0 :=
  rfl

/-- Matrix-entry evaluation formula for `charTwoMatrixFin2D 1`. -/
@[simp, grind =]
theorem charTwoMatrixFin2D_one_apply (a b : Fin 2 × Fin 2) :
    charTwoMatrixFin2D 1 a b = if a.1 = b.1 ∧ a.2 = 1 ∧ b.2 = 0 then 1 else 0 :=
  rfl

/-- Multi-index (`Fin 2`) nontrivial matrix witness for `IsWeylPair` in
$M_{(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)}(\mathbb{Z}/2\mathbb{Z})$, exercising all four
Heisenberg–Weyl relations including distinct indices $i \neq j$. -/
theorem isWeylPair_charTwoMatrixFin2 :
    IsWeylPair charTwoMatrixFin2X charTwoMatrixFin2D := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · rfl
  · fin_cases i <;> fin_cases j
    · rfl
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · rfl
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · ext a b; fin_cases a <;> fin_cases b <;> decide
    · exact (hij rfl).elim
  · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> decide

/-- In any nontrivial semiring `A` (`[Semiring A] [Nontrivial A]`) over a nonempty index type `σ`
(`[Nonempty σ]`), the zero pair `(0, 0)` is not a Weyl pair. -/
theorem IsWeylPair.not_zero {A σ : Type*} [Semiring A] [Nontrivial A] [Nonempty σ] :
    ¬ IsWeylPair (0 : σ → A) 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have h01 := h.d_mul_x_self i
  simp at h01

/-- Over $\mathbb{Z}$ on the singleton index type `Unit`, the zero pair `(0, 0)` is not a Weyl
pair. -/
theorem not_isWeylPair_zero_int : ¬ IsWeylPair (0 : Unit → ℤ) 0 :=
  IsWeylPair.not_zero

/-- Nontrivial positive witness for `IsWeylPair` in $M_2(\mathbb{Z}/2\mathbb{Z})$. -/
theorem exists_nontrivial_isWeylPair :
    ∃ x d : Unit → Matrix (Fin 2) (Fin 2) (ZMod 2), IsWeylPair x d :=
  ⟨charTwoMatrixX, charTwoMatrixD, isWeylPair_charTwoMatrix⟩

/-- Multi-index (`Fin 2`) nontrivial positive witness for `IsWeylPair` in
$M_{(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem exists_nontrivial_isWeylPair_fin2 :
    ∃ x d : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2), IsWeylPair x d :=
  ⟨charTwoMatrixFin2X, charTwoMatrixFin2D, isWeylPair_charTwoMatrixFin2⟩

/-- Nontrivial negative witness for `IsWeylPair` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isWeylPair :
    ∃ x d : Unit → ℤ, ¬ IsWeylPair x d :=
  ⟨0, 0, not_isWeylPair_zero_int⟩

end TraceObstructionAndWitnesses
