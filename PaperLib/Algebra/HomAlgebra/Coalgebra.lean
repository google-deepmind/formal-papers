module

public import PaperLib.Algebra.HomAlgebra.TransposedPoisson
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Hom-Coalgebras and Dual Algebra--Coalgebra Correspondence

Coordinate-free Hom-coalgebra predicates (`IsHomCoassociative`, `IsHomCocommutative`,
`IsHomCoLie`, `IsHomCoalgebraTransposedLeibniz`, `IsTransposedHomPoissonCoalgebra`), triple-tensor
permutation equivalences (`cyclicTensorPerm`, `swapLeft12`), the dual multiplication
`dualComulMul Δ` on `Module.Dual R A`, and the finite-dimensional algebra--coalgebra duality
equivalences over arbitrary commutative rings `R` (`[Module.Free R A] [Module.Finite R A]`).

## Main declarations

- `LinearMap.cyclicTensorPerm`, `LinearMap.swapLeft12`: triple-tensor permutation equivalences on
  `A ⊗[R] (A ⊗[R] A)`.
- `LinearMap.IsHomCoassociative`, `LinearMap.IsHomCocommutative`, `LinearMap.IsHomCoLie`,
  `LinearMap.IsHomCoalgebraTransposedLeibniz`, `LinearMap.IsTransposedHomPoissonCoalgebra`:
  Hom-coalgebra predicates with `_def`, `@[simp, grind =] _iff`, projections, and zero lemmas.
- `LinearMap.dualComulMul`, `LinearMap.isCommHomAssociative_dualComulMul_iff`,
  `LinearMap.isHomLieBracket_dualComulMul_iff`, `LinearMap.isAltMul_dualComulMul_iff`,
  `LinearMap.isTransposedHomLeibniz_dualComulMul_iff`,
  `LinearMap.isTransposedHomPoisson_dualComulMul_iff`: algebra/coalgebra duality on
  `Module.Dual R A`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

/-! ### 1. Triple-Tensor Permutations and Hom-Coalgebra Predicates -/

section Coalgebras
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Cyclic permutation equivalence `x ⊗ₜ (y ⊗ₜ z) ↦ y ⊗ₜ (z ⊗ₜ x)` on `A ⊗[R] (A ⊗[R] A)`. -/
def cyclicTensorPerm : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A)

theorem cyclicTensorPerm_def :
    (cyclicTensorPerm : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)) =
      (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A) := rfl

@[simp, grind =] theorem cyclicTensorPerm_tmul (x y z : A) :
    cyclicTensorPerm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (z ⊗ₜ[R] x) := rfl

@[simp, grind =] theorem cyclicTensorPerm_symm_tmul (x y z : A) :
    cyclicTensorPerm.symm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (x ⊗ₜ[R] y) := rfl

/-- Applying `cyclicTensorPerm` twice coincides with its inverse `cyclicTensorPerm.symm`. -/
theorem cyclicTensorPerm_comp_cyclicTensorPerm :
    (cyclicTensorPerm : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)).toLinearMap ∘ₗ
        cyclicTensorPerm.toLinearMap = cyclicTensorPerm.symm.toLinearMap := by
  ext x y z; simp

/-- Left-two swap equivalence `x ⊗ₜ (y ⊗ₜ z) ↦ y ⊗ₜ (x ⊗ₜ z)` on `A ⊗[R] (A ⊗[R] A)`. -/
def swapLeft12 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  ((TensorProduct.assoc R A A A).symm.trans
      (TensorProduct.congr (TensorProduct.comm R A A) (LinearEquiv.refl R A))).trans
    (TensorProduct.assoc R A A A)

theorem swapLeft12_def :
    (swapLeft12 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)) =
      ((TensorProduct.assoc R A A A).symm.trans
          (TensorProduct.congr (TensorProduct.comm R A A) (LinearEquiv.refl R A))).trans
        (TensorProduct.assoc R A A A) := rfl

@[simp, grind =] theorem swapLeft12_tmul (x y z : A) :
    swapLeft12 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl

@[simp, grind =] theorem swapLeft12_symm_tmul (x y z : A) :
    swapLeft12.symm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl

/-- `(Δ, α)` is *Hom-coassociative* if `(α ⊗ Δ) ∘ Δ = assoc ∘ (Δ ⊗ α) ∘ Δ`. -/
def IsHomCoassociative (Δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) : Prop :=
  TensorProduct.map α Δ ∘ₗ Δ =
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ Δ

theorem isHomCoassociative_def (Δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsHomCoassociative Δ α = (TensorProduct.map α Δ ∘ₗ Δ =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ Δ) := rfl

@[simp, grind =] theorem isHomCoassociative_iff {Δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsHomCoassociative Δ α ↔ TensorProduct.map α Δ ∘ₗ Δ =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ Δ := Iff.rfl

/-- The zero comultiplication is Hom-coassociative. -/
theorem isHomCoassociative_zero (α : Module.End R A) :
    IsHomCoassociative (0 : A →ₗ[R] A ⊗[R] A) α := by ext x; simp

/-- `Δ` is *Hom-cocommutative* if `τ ∘ Δ = Δ`. -/
def IsHomCocommutative (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ = Δ

theorem isHomCocommutative_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsHomCocommutative Δ = ((TensorProduct.comm R A A).toLinearMap ∘ₗ Δ = Δ) := rfl

@[simp, grind =] theorem isHomCocommutative_iff {Δ : A →ₗ[R] A ⊗[R] A} :
    IsHomCocommutative Δ ↔ (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ = Δ := Iff.rfl

/-- The zero comultiplication is Hom-cocommutative. -/
theorem isHomCocommutative_zero : IsHomCocommutative (0 : A →ₗ[R] A ⊗[R] A) := by ext x; simp

/-- `(δ, α)` is a *Hom-Lie coalgebra* if `τ ∘ δ = -δ` and `(id + ξ + ξ²) ∘ (α ⊗ δ) ∘ δ = 0`. -/
def IsHomCoLie (δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) : Prop :=
  (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ ∧
    (LinearMap.id + cyclicTensorPerm.toLinearMap +
        cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
      TensorProduct.map α δ ∘ₗ δ = 0

theorem isHomCoLie_def (δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsHomCoLie δ α = ((TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ ∧
      (LinearMap.id + cyclicTensorPerm.toLinearMap +
          cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
        TensorProduct.map α δ ∘ₗ δ = 0) := rfl

@[simp, grind =] theorem isHomCoLie_iff {δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} :
    IsHomCoLie δ α ↔ (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ ∧
      (LinearMap.id + cyclicTensorPerm.toLinearMap +
          cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
        TensorProduct.map α δ ∘ₗ δ = 0 := Iff.rfl

/-- Skew-cocommutativity projection from `LinearMap.IsHomCoLie`. -/
theorem IsHomCoLie.skew {δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} (h : IsHomCoLie δ α) :
    (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ := h.1

/-- Hom-co-Jacobi projection from `LinearMap.IsHomCoLie`. -/
theorem IsHomCoLie.cojacobi {δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A} (h : IsHomCoLie δ α) :
    (LinearMap.id + cyclicTensorPerm.toLinearMap +
        cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
      TensorProduct.map α δ ∘ₗ δ = 0 := h.2

/-- The zero cobracket defines a Hom-Lie coalgebra. -/
theorem isHomCoLie_zero (α : Module.End R A) : IsHomCoLie (0 : A →ₗ[R] A ⊗[R] A) α :=
  ⟨by ext x; simp, by ext x; simp⟩

/-- Coalgebraic transposed Hom-Leibniz identity:
`2 • ((α ⊗ δ) ∘ Δ) = assoc ∘ (Δ ⊗ α) ∘ δ + swapLeft12 ∘ (α ⊗ Δ) ∘ δ`. -/
def IsHomCoalgebraTransposedLeibniz (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) : Prop :=
  (2 : ℕ) • (TensorProduct.map α δ ∘ₗ Δ) =
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ δ +
      swapLeft12.toLinearMap ∘ₗ TensorProduct.map α Δ ∘ₗ δ

theorem isHomCoalgebraTransposedLeibniz_def (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsHomCoalgebraTransposedLeibniz Δ δ α = ((2 : ℕ) • (TensorProduct.map α δ ∘ₗ Δ) =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ δ +
        swapLeft12.toLinearMap ∘ₗ TensorProduct.map α Δ ∘ₗ δ) := rfl

@[simp, grind =] theorem isHomCoalgebraTransposedLeibniz_iff {Δ δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} :
    IsHomCoalgebraTransposedLeibniz Δ δ α ↔ (2 : ℕ) • (TensorProduct.map α δ ∘ₗ Δ) =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ TensorProduct.map Δ α ∘ₗ δ +
        swapLeft12.toLinearMap ∘ₗ TensorProduct.map α Δ ∘ₗ δ := Iff.rfl

/-- Zero coproducts satisfy the coalgebraic transposed Hom-Leibniz identity. -/
theorem isHomCoalgebraTransposedLeibniz_zero (α : Module.End R A) :
    IsHomCoalgebraTransposedLeibniz (0 : A →ₗ[R] A ⊗[R] A) 0 α := by ext x; simp

/-- `(Δ, δ, α)` is a *transposed Hom-Poisson coalgebra*. -/
def IsTransposedHomPoissonCoalgebra (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) : Prop :=
  IsHomCocommutative Δ ∧ IsHomCoassociative Δ α ∧ IsHomCoLie δ α ∧
    IsHomCoalgebraTransposedLeibniz Δ δ α

theorem isTransposedHomPoissonCoalgebra_def (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsTransposedHomPoissonCoalgebra Δ δ α = (IsHomCocommutative Δ ∧ IsHomCoassociative Δ α ∧
      IsHomCoLie δ α ∧ IsHomCoalgebraTransposedLeibniz Δ δ α) := rfl

@[simp, grind =] theorem isTransposedHomPoissonCoalgebra_iff {Δ δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} :
    IsTransposedHomPoissonCoalgebra Δ δ α ↔ IsHomCocommutative Δ ∧ IsHomCoassociative Δ α ∧
      IsHomCoLie δ α ∧ IsHomCoalgebraTransposedLeibniz Δ δ α := Iff.rfl

/-- Hom-cocommutativity projection from `LinearMap.IsTransposedHomPoissonCoalgebra`. -/
theorem IsTransposedHomPoissonCoalgebra.isHomCocommutative {Δ δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoissonCoalgebra Δ δ α) : IsHomCocommutative Δ := h.1

/-- Hom-coassociativity projection from `LinearMap.IsTransposedHomPoissonCoalgebra`. -/
theorem IsTransposedHomPoissonCoalgebra.isHomCoassociative {Δ δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoissonCoalgebra Δ δ α) :
    IsHomCoassociative Δ α := h.2.1

/-- Hom-Lie coalgebra projection from `LinearMap.IsTransposedHomPoissonCoalgebra`. -/
theorem IsTransposedHomPoissonCoalgebra.isHomCoLie {Δ δ : A →ₗ[R] A ⊗[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoissonCoalgebra Δ δ α) : IsHomCoLie δ α := h.2.2.1

/-- Coalgebraic transposed Hom-Leibniz projection from `LinearMap.IsTransposedHomPoissonCoalgebra`.
-/
theorem IsTransposedHomPoissonCoalgebra.isHomCoalgebraTransposedLeibniz
    {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (h : IsTransposedHomPoissonCoalgebra Δ δ α) : IsHomCoalgebraTransposedLeibniz Δ δ α := h.2.2.2

/-- The zero coproducts form a transposed Hom-Poisson coalgebra. -/
theorem isTransposedHomPoissonCoalgebra_zero (α : Module.End R A) :
    IsTransposedHomPoissonCoalgebra (0 : A →ₗ[R] A ⊗[R] A) 0 α :=
  ⟨isHomCocommutative_zero, isHomCoassociative_zero α, isHomCoLie_zero α,
    isHomCoalgebraTransposedLeibniz_zero α⟩

end Coalgebras

/-! ### 2. Dual Multiplication and Coalgebra Duality (`Module.Dual R A`) -/

section DualCoalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Dual multiplication `Δ^* : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A`
induced by a comultiplication `Δ : A →ₗ[R] A ⊗[R] A`. -/
def dualComulMul (Δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R (fun a b ↦ TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) ∘ₗ Δ)
    (fun _ _ _ ↦ by
      ext x; simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply, LinearMap.add_apply])
    (fun _ _ _ ↦ by
      ext x
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
        LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ by
      ext x; simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply, LinearMap.add_apply])
    (fun _ _ _ ↦ by
      ext x; simp only [TensorProduct.tmul_smul, map_smul, LinearMap.comp_apply,
        LinearMap.smul_apply])

theorem dualComulMul_def (Δ : A →ₗ[R] A ⊗[R] A) (a b : Module.Dual R A) :
    dualComulMul Δ a b = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) ∘ₗ Δ := rfl

@[simp, grind =] theorem dualComulMul_apply (Δ : A →ₗ[R] A ⊗[R] A) (a b : Module.Dual R A)
    (x : A) : dualComulMul Δ a b x = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ x) := rfl

private def triplePair (a b c : Module.Dual R A) : Module.Dual R (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (a ⊗ₜ[R] TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c))

@[simp] private lemma triplePair_tmul (a b c : Module.Dual R A) (x y z : A) :
    triplePair a b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = a x * (b y * c z) := rfl

/-- Pairing `a ⊗ₜ b` with `TensorProduct.map f g t` pulls `f` and `g` onto `a` and `b`. -/
theorem dualDistrib_map_right (f g : Module.End R A) (a b : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (TensorProduct.map f g t) =
      TensorProduct.dualDistrib R A A ((a ∘ₗ f) ⊗ₜ[R] (b ∘ₗ g)) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

/-- Pairing `a ⊗ₜ b` with `TensorProduct.comm R A A t` swaps `a` and `b`. -/
theorem dualDistrib_comm_right (a b : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (TensorProduct.comm R A A t) =
      TensorProduct.dualDistrib R A A (b ⊗ₜ[R] a) t :=
  t.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma triplePair_map_map (f : Module.End R A) (Δ : A →ₗ[R] A ⊗[R] A)
    (a b c : Module.Dual R A) (t : A ⊗[R] A) :
    triplePair a b c (TensorProduct.map f Δ t) =
      TensorProduct.dualDistrib R A A ((a ∘ₗ f) ⊗ₜ[R] dualComulMul Δ b c) t :=
  t.inductionOn (fun x y ↦ by
      simp only [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, dualComulMul_apply,
        LinearMap.comp_apply]
      change a (f x) * TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) (Δ y) =
        a (f x) * TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) (Δ y)
      rfl)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma triplePair_assoc_map (Δ : A →ₗ[R] A ⊗[R] A) (f : Module.End R A)
    (a b c : Module.Dual R A) (t : A ⊗[R] A) :
    triplePair a b c ((TensorProduct.assoc R A A A).toLinearMap (TensorProduct.map Δ f t)) =
      TensorProduct.dualDistrib R A A (dualComulMul Δ a b ⊗ₜ[R] (c ∘ₗ f)) t :=
  t.inductionOn (fun x y ↦ by
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.dualDistrib_apply,
        dualComulMul_apply, LinearMap.comp_apply]
      have h1 (u : A ⊗[R] A) :
          triplePair a b c (TensorProduct.assoc R A A A (u ⊗ₜ[R] f y)) =
            TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) u * c (f y) :=
        u.inductionOn (fun _ _ ↦ by simp [mul_assoc])
          (fun _ _ hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv, add_mul])
      exact h1 (Δ x))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma triplePair_cyclicTensorPerm (a b c : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair a b c (cyclicTensorPerm t) = triplePair c a b t :=
  t.inductionOn (fun _ yz ↦ yz.inductionOn (fun _ _ ↦ by simp [mul_left_comm, mul_comm])
      (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma triplePair_swapLeft12 (a b c : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair a b c (swapLeft12 t) = triplePair b a c t :=
  t.inductionOn (fun _ yz ↦ yz.inductionOn (fun _ _ ↦ by simp [mul_left_comm])
      (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

section FiniteFreeDual
variable [Module.Free R A] [Module.Finite R A]

/-- Extensionality on `A ⊗[R] A` via dual pure-tensor pairings when `A` is finite free. -/
theorem eq_of_dualDistrib_tmul_eq {t₁ t₂ : A ⊗[R] A}
    (h : ∀ a b : Module.Dual R A,
      TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) t₁ =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) t₂) : t₁ = t₂ := by
  let e : A ⊗[R] A ≃ₗ[R] Module.Dual R (Module.Dual R A ⊗[R] Module.Dual R A) :=
    (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R A)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A))
  apply e.injective; apply LinearMap.ext; intro z
  refine z.inductionOn (fun a b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : A ⊗[R] A) : e t (a ⊗ₜ[R] b) = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) t :=
    t.inductionOn (fun _ _ ↦ by simp [e]; ring) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b]

private lemma eq_of_triplePair_eq {t₁ t₂ : A ⊗[R] (A ⊗[R] A)}
    (h : ∀ a b c : Module.Dual R A, triplePair a b c t₁ = triplePair a b c t₂) : t₁ = t₂ := by
  let e₃ : A ⊗[R] (A ⊗[R] A) ≃ₗ[R]
      Module.Dual R (Module.Dual R A ⊗[R] Module.Dual R (A ⊗[R] A)) :=
    (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R (A ⊗[R] A))).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R (A ⊗[R] A)))
  apply e₃.injective; apply LinearMap.ext; intro w
  refine w.inductionOn (fun a ψ ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hψ :
      TensorProduct.dualDistrib R A A ((TensorProduct.dualDistribEquiv R A A).symm ψ) = ψ := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]; exact LinearEquiv.apply_symm_apply _ ψ
  rw [← hψ]
  refine ((TensorProduct.dualDistribEquiv R A A).symm ψ).inductionOn (fun b c ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
  have hev (t : A ⊗[R] (A ⊗[R] A)) :
      e₃ t (a ⊗ₜ[R] TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c)) = triplePair a b c t :=
    t.inductionOn (fun _ yz ↦ yz.inductionOn (fun _ _ ↦ by simp [e₃]; ring)
        (fun _ _ hu hv ↦ by
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply] at hu hv ⊢; rw [hu, hv]))
      (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b c]

/-- Dual algebra--coalgebra correspondence (associative part): `(dualComulMul Δ, α*)` is a
commutative Hom-associative algebra iff `(Δ, α)` is a Hom-cocommutative Hom-coassociative
coalgebra. -/
theorem isCommHomAssociative_dualComulMul_iff (Δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsCommHomAssociative (dualComulMul Δ) (Module.Dual.transpose α) ↔
      IsHomCocommutative Δ ∧ IsHomCoassociative Δ α := by
  have hcomm : IsSymmMul (dualComulMul Δ) ↔ IsHomCocommutative Δ := by
    rw [isSymmMul_iff, isHomCocommutative_iff]
    refine ⟨fun hs ↦ ?_, fun hc a b ↦ ?_⟩
    · ext x : 1; apply eq_of_dualDistrib_tmul_eq; intro a b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dualDistrib_comm_right]
      exact LinearMap.congr_fun (hs b a) x
    · ext x; simp only [dualComulMul_apply]
      have hcx := LinearMap.congr_fun hc x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcx
      rw [← dualDistrib_comm_right a b (Δ x), hcx]
  have hassoc : IsHomAssociative (dualComulMul Δ) (Module.Dual.transpose α) ↔
      IsHomCoassociative Δ α := by
    rw [isHomAssociative_iff, isHomCoassociative_iff]
    have hlhs (a b c : Module.Dual R A) (x : A) :
        dualComulMul Δ (dualComulMul Δ a b) (Module.Dual.transpose α c) x =
          triplePair a b c (((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            TensorProduct.map Δ α ∘ₗ Δ) x) := by
      simp only [LinearMap.comp_apply, triplePair_assoc_map, dualComulMul_apply]; rfl
    have hrhs (a b c : Module.Dual R A) (x : A) :
        dualComulMul Δ (Module.Dual.transpose α a) (dualComulMul Δ b c) x =
          triplePair a b c ((TensorProduct.map α Δ ∘ₗ Δ) x) := by
      simp only [LinearMap.comp_apply, triplePair_map_map, dualComulMul_apply]; rfl
    refine ⟨fun ha ↦ ?_, fun hco a b c ↦ ?_⟩
    · ext x : 1; apply eq_of_triplePair_eq; intro a b c
      exact (hrhs a b c x).symm.trans
        ((congrArg (fun φ ↦ φ x) (ha a b c)).symm.trans (hlhs a b c x))
    · ext x; rw [hlhs a b c x, hrhs a b c x, hco]
  rw [isCommHomAssociative_iff, hcomm, hassoc]

private lemma isSkewMul_dualComulMul_iff (δ : A →ₗ[R] A ⊗[R] A) :
    IsSkewMul (dualComulMul δ) ↔ (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ := by
  rw [isSkewMul_iff]
  refine ⟨fun hs ↦ ?_, fun hc a b ↦ ?_⟩
  · ext x : 1; apply eq_of_dualDistrib_tmul_eq; intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dualDistrib_comm_right,
      LinearMap.neg_apply, map_neg]
    have hx := LinearMap.congr_fun (hs b a) x
    simp only [LinearMap.neg_apply, dualComulMul_apply] at hx
    exact hx
  · ext x; simp only [dualComulMul_apply, LinearMap.neg_apply]
    have hx := LinearMap.congr_fun hc x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hx
    rw [← dualDistrib_comm_right a b (δ x), hx, map_neg, neg_neg]

/-- Characteristic-free dual algebra--coalgebra correspondence (Lie part): `(dualComulMul δ, α*)`
is a Hom-Lie bracket iff `(δ, α)` is a Hom-Lie coalgebra. -/
theorem isHomLieBracket_dualComulMul_iff (δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsHomLieBracket (dualComulMul δ) (Module.Dual.transpose α) ↔ IsHomCoLie δ α := by
  have hjac : IsHomJacobi (dualComulMul δ) (Module.Dual.transpose α) ↔
      (LinearMap.id + cyclicTensorPerm.toLinearMap +
          cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
        TensorProduct.map α δ ∘ₗ δ = 0 := by
    rw [isHomJacobi_iff]
    have hterm (a b c : Module.Dual R A) (x : A) :
        dualComulMul δ (Module.Dual.transpose α a) (dualComulMul δ b c) x =
          triplePair a b c ((TensorProduct.map α δ ∘ₗ δ) x) := by
      simp only [LinearMap.comp_apply, triplePair_map_map, dualComulMul_apply]; rfl
    have hsum (a b c : Module.Dual R A) (x : A) :
        dualComulMul δ (Module.Dual.transpose α a) (dualComulMul δ b c) x +
            dualComulMul δ (Module.Dual.transpose α b) (dualComulMul δ c a) x +
            dualComulMul δ (Module.Dual.transpose α c) (dualComulMul δ a b) x =
          triplePair a b c (((LinearMap.id + cyclicTensorPerm.toLinearMap +
              cyclicTensorPerm.toLinearMap ∘ₗ cyclicTensorPerm.toLinearMap) ∘ₗ
            TensorProduct.map α δ ∘ₗ δ) x) := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, map_add, triplePair_cyclicTensorPerm, hterm]; abel
    refine ⟨fun hj ↦ ?_, fun hcj a b c ↦ ?_⟩
    · ext x : 1; apply eq_of_triplePair_eq; intro a b c
      rw [LinearMap.zero_apply, map_zero, ← hsum a b c x]
      exact LinearMap.congr_fun (hj a b c) x
    · ext x; simp only [LinearMap.add_apply, LinearMap.zero_apply]
      rw [hsum a b c x, hcj, LinearMap.zero_apply, map_zero]
  rw [isHomLieBracket_iff, isHomCoLie_iff, isSkewMul_dualComulMul_iff, hjac]

/-- Over `[Invertible (2 : R)]`, `dualComulMul δ` is alternating iff `δ` is skew-cocommutative.
-/
theorem isAltMul_dualComulMul_iff [Invertible (2 : R)] (δ : A →ₗ[R] A ⊗[R] A) :
    IsAltMul (dualComulMul δ) ↔ (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ := by
  rw [isAltMul_iff_isSkewMul, isSkewMul_dualComulMul_iff]

/-- Dual algebra--coalgebra correspondence (transposed Hom-Leibniz part): `(dualComulMul Δ,
dualComulMul δ, α*)` satisfies `IsTransposedHomLeibniz` iff `(Δ, δ, α)` satisfies
`IsHomCoalgebraTransposedLeibniz`. -/
theorem isTransposedHomLeibniz_dualComulMul_iff (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsTransposedHomLeibniz (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α) ↔
      IsHomCoalgebraTransposedLeibniz Δ δ α := by
  rw [isTransposedHomLeibniz_iff, isHomCoalgebraTransposedLeibniz_iff]
  have h1 (a b c : Module.Dual R A) (x : A) :
      ((2 : ℕ) • dualComulMul Δ (Module.Dual.transpose α c) (dualComulMul δ a b)) x =
        triplePair c a b (((2 : ℕ) • (TensorProduct.map α δ ∘ₗ Δ)) x) := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_nsmul, triplePair_map_map,
      dualComulMul_apply]; rfl
  have h2 (a b c : Module.Dual R A) (x : A) :
      dualComulMul δ (dualComulMul Δ c a) (Module.Dual.transpose α b) x =
        triplePair c a b (((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          TensorProduct.map Δ α ∘ₗ δ) x) := by
    simp only [LinearMap.comp_apply, triplePair_assoc_map, dualComulMul_apply]; rfl
  have h3 (a b c : Module.Dual R A) (x : A) :
      dualComulMul δ (Module.Dual.transpose α a) (dualComulMul Δ c b) x =
        triplePair c a b ((swapLeft12.toLinearMap ∘ₗ TensorProduct.map α Δ ∘ₗ δ) x) := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, triplePair_swapLeft12,
      triplePair_map_map, dualComulMul_apply]; rfl
  refine ⟨fun htl ↦ ?_, fun hco a b c ↦ ?_⟩
  · ext x : 1; apply eq_of_triplePair_eq; intro c a b
    rw [LinearMap.add_apply, map_add, ← h1 a b c x, ← h2 a b c x, ← h3 a b c x]
    exact LinearMap.congr_fun (htl a b c) x
  · ext x
    rw [LinearMap.add_apply, h1 a b c x, h2 a b c x, h3 a b c x, ← map_add, ← LinearMap.add_apply,
      hco]

/-- Dual algebra--coalgebra correspondence (full transposed Hom-Poisson part): `(dualComulMul Δ,
dualComulMul δ, α*)` is a transposed Hom-Poisson algebra iff `(Δ, δ, α)` is a transposed
Hom-Poisson coalgebra. -/
theorem isTransposedHomPoisson_dualComulMul_iff (Δ δ : A →ₗ[R] A ⊗[R] A) (α : Module.End R A) :
    IsTransposedHomPoisson (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α) ↔
      IsTransposedHomPoissonCoalgebra Δ δ α := by
  rw [isTransposedHomPoisson_iff, isTransposedHomPoissonCoalgebra_iff,
    isCommHomAssociative_dualComulMul_iff, isHomLieBracket_dualComulMul_iff,
    isTransposedHomLeibniz_dualComulMul_iff]
  exact ⟨fun ⟨⟨hc, ha⟩, hl, htl⟩ ↦ ⟨hc, ha, hl, htl⟩,
    fun ⟨hc, ha, hl, htl⟩ ↦ ⟨⟨hc, ha⟩, hl, htl⟩⟩

end FiniteFreeDual
end DualCoalgebra

end LinearMap
