module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Algebra.Lie.Symplectic.Coordinates
public import TauCeti.Algebra.Lie.Symplectic.Killing
public import TauCeti.LinearAlgebra.RootSystem.Positive

import TauCeti.Algebra.Group.Submonoid.Telescoping
import TauCeti.Algebra.Lie.Weights.Basis
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic

/-!
# Explicit Cartan Subalgebra, Root System Base, and Height Functional for `sp (Fin n) K`

This file develops the explicit split Cartan subalgebra, root vectors, `sl₂`-triples, canonical
Bourbaki base of `LieAlgebra.IsKilling.rootSystem`, fundamental weights, dominant integral
characterization, height functional, and rank-one symplectic matrix decomposition for
`LieAlgebra.Symplectic.sp (Fin n) R` under standard Lean axioms.

## Main declarations

* `LieAlgebra.Symplectic.cartanGen`, `LieAlgebra.Symplectic.diagCartan`,
  `LieAlgebra.Symplectic.diagCartanEquiv`, `LieAlgebra.Symplectic.diagCartanBasis`,
  `LieAlgebra.Symplectic.eps`: explicit diagonal Cartan subalgebra of `sp (Fin n) R`, basis, and
  dual coordinate functionals.
* `LieAlgebra.Symplectic.diagCartan_normalizer_eq_self`,
  `LieAlgebra.Symplectic.instIsCartanSubalgebraDiagCartan`: self-normalization and Cartan
  subalgebra structure of `diagCartan n K`.
* `LieAlgebra.Symplectic.rootVecDiff`, `LieAlgebra.Symplectic.rootVecPosSum`,
  `LieAlgebra.Symplectic.rootVecNegSum`: explicit root vectors, adjoint eigenvalue equations,
  commutation relations, and `IsSl2Triple` certificates.
* `LieAlgebra.Symplectic.instIsTriangularizableDiagCartan`: splitting triangularizability of
  `sp (Fin n) K` over `diagCartan n K`.
* `LieAlgebra.Symplectic.simpleRoot`, `LieAlgebra.Symplectic.simpleCoroot`,
  `LieAlgebra.Symplectic.fundWeight`, `LieAlgebra.Symplectic.fundWeight_def`,
  `LieAlgebra.Symplectic.fundWeight_apply`, `LieAlgebra.Symplectic.fundWeightOrZero`,
  `LieAlgebra.Symplectic.spBase`: canonical Bourbaki base of
  `IsKilling.rootSystem (diagCartan n K)`, root-space classification, positive/negative roots,
  and dominant integral weights.
* `LieAlgebra.Symplectic.cartanHeightElem`, `LieAlgebra.Symplectic.spHeight`: explicit height
  functional matching `TauCeti.heightLinearMap` on `spBase n K`, with explicit evaluations on
  roots and positivity on `TauCeti.posRootCone`.
* `LieAlgebra.Symplectic.symplecticBar`, `LieAlgebra.Symplectic.rankOneSymp`,
  `LieAlgebra.Symplectic.rankOneSymp_eq_sum`: symplectic rank-one matrix `r (bar r)ᵀ` and its
  explicit root-vector expansion.

## References

* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix LieAlgebra LieModule Module

namespace LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Explicit diagonal Cartan subalgebra of `sp (Fin n) R` -/

section CommRing

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The `i`-th Cartan generator `hᵢ = E_{inl i, inl i} - E_{inr i, inr i}` of `sp (Fin n) R`. -/
def cartanGen (i : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inl i) (Sum.inl i) (1 : R) - Matrix.single (Sum.inr i) (Sum.inr i) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i⟩

@[simp] theorem val_cartanGen (i : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1 := (rfl)

@[simp] theorem val_cartanGen_inl_inl (i a b : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl a) (.inl b) =
      if i = a ∧ i = b then 1 else 0 := by simp [Matrix.single_apply]

@[simp] theorem val_cartanGen_inr_inr (i a b : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inr a) (.inr b) =
      if i = a ∧ i = b then -1 else 0 := by
  simp only [val_cartanGen, Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, false_and,
    ↓reduceIte, Sum.inr.injEq, zero_sub]
  split_ifs <;> simp

@[simp] theorem val_cartanGen_inl_inr (i a b : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl a) (.inr b) = 0 := by simp

@[simp] theorem val_cartanGen_inr_inl (i a b : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inr a) (.inl b) = 0 := by simp

theorem val_cartanGen_isDiag (i : Fin n) :
    (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).IsDiag := fun a b hab ↦ by
  rcases a with a | a <;> rcases b with b | b <;> simp_all

/-- The diagonal Cartan subalgebra of `sp (Fin n) R`, consisting of diagonal symplectic matrices. -/
def diagCartan : LieSubalgebra R (sp (Fin n) R) :=
  (TauCeti.diagonalCartan R (Fin n ⊕ Fin n)).comap (sp (Fin n) R).incl

@[simp] theorem mem_diagCartan_iff {x : sp (Fin n) R} :
    x ∈ diagCartan n R ↔ (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).IsDiag :=
  TauCeti.mem_diagonalCartan_iff_isDiag

theorem cartanGen_mem_diagCartan (i : Fin n) : cartanGen n R i ∈ diagCartan n R :=
  (mem_diagCartan_iff n R).mpr (val_cartanGen_isDiag n R i)

/-- The `i`-th Cartan generator viewed as an element of `diagCartan n R`. -/
def cartanGenDiag (i : Fin n) : diagCartan n R :=
  ⟨cartanGen n R i, cartanGen_mem_diagCartan n R i⟩

@[simp] theorem coe_cartanGenDiag (i : Fin n) :
    (cartanGenDiag n R i : sp (Fin n) R) = cartanGen n R i := (rfl)

/-- `diagCartan n R` is abelian because diagonal matrices commute. -/
instance instIsLieAbelianDiagCartan : IsLieAbelian (diagCartan n R) where
  trivial x y := Subtype.ext <| Subtype.ext <| by
    simpa using TauCeti.lie_eq_zero_of_isDiag
      ((mem_diagCartan_iff n R).mp x.property) ((mem_diagCartan_iff n R).mp y.property)

/-- Lower-right diagonal entries of a symplectic matrix are opposite to its upper-left ones. -/
theorem val_inr_inr_eq_neg_inl_inl (x : sp (Fin n) R) (i : Fin n) :
    (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inr i) (.inr i) =
      -(x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i) :=
  ((Matrix.mem_symplecticLieAlgebra_iff x.val).mp x.property).2.2 i i

private theorem val_mem_diagonalCartan (h : diagCartan n R) :
    ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) ∈
      TauCeti.diagonalCartan R (Fin n ⊕ Fin n) :=
  TauCeti.mem_diagonalCartan_iff_isDiag.mpr ((mem_diagCartan_iff n R).mp h.property)

/-- Linear equivalence `(Fin n → R) ≃ₗ[R] diagCartan n R` sending `d` to `diag(d, -d)`. -/
def diagCartanEquiv : (Fin n → R) ≃ₗ[R] diagCartan n R where
  toFun d :=
    ⟨⟨Matrix.diagonal (Sum.elim d (-d)), by
      rw [Matrix.mem_symplecticLieAlgebra_iff]
      refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun i j ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]⟩, (mem_diagCartan_iff n R).mpr (Matrix.isDiag_diagonal _)⟩
  map_add' d e := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.diagonal (Sum.elim (d + e) (-(d + e))) =
      Matrix.diagonal (Sum.elim d (-d)) + Matrix.diagonal (Sum.elim e (-e))
    ext a b
    by_cases hab : a = b
    · subst hab; rcases a with a | a <;> simp; ring
    · simp [hab]
  map_smul' c d := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.diagonal (Sum.elim (c • d) (-(c • d))) =
      c • Matrix.diagonal (Sum.elim d (-d))
    rw [← Matrix.diagonal_smul]
    congr 1; ext (a | a) <;> simp
  invFun h i := (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i)
  left_inv d := funext fun i ↦ by simp
  right_inv h := by
    apply Subtype.ext; apply Subtype.ext; ext a b
    by_cases hab : a = b
    · subst hab
      rcases a with i | i <;> simp [val_inr_inr_eq_neg_inl_inl]
    · simp [hab, ((mem_diagCartan_iff n R).mp h.property) hab]

@[simp] theorem val_diagCartanEquiv (d : Fin n → R) :
    ((diagCartanEquiv n R d : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.diagonal (Sum.elim d (-d)) := (rfl)

@[simp] theorem diagCartanEquiv_symm_apply (h : diagCartan n R) (i : Fin n) :
    (diagCartanEquiv n R).symm h i =
      ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i) := (rfl)

@[simp] theorem diagCartanEquiv_single (i : Fin n) :
    diagCartanEquiv n R (Pi.single i 1) = cartanGenDiag n R i := by
  apply Subtype.ext; apply Subtype.ext; ext (a | a) (b | b)
  · by_cases hab : a = b
    · subst hab; simp [Pi.single_apply, eq_comm]
    · simp [hab, show ¬(i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
  · simp
  · simp
  · by_cases hab : a = b
    · subst hab
      simp only [val_diagCartanEquiv, Matrix.diagonal_apply_eq, Sum.elim_inr, Pi.neg_apply,
        Pi.single_apply, coe_cartanGenDiag, val_cartanGen_inr_inr, and_self, eq_comm]
      split_ifs <;> simp
    · simp [hab, show ¬(i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]

/-- The standard basis of `diagCartan n R` given by the Cartan generators `hᵢ`. -/
noncomputable def diagCartanBasis : Module.Basis (Fin n) R (diagCartan n R) :=
  (Pi.basisFun R (Fin n)).map (diagCartanEquiv n R)

@[simp] theorem diagCartanBasis_apply (i : Fin n) :
    diagCartanBasis n R i = cartanGenDiag n R i := by simp [diagCartanBasis, Pi.basisFun_apply]

@[simp] theorem diagCartanBasis_repr_apply (h : diagCartan n R) (i : Fin n) :
    (diagCartanBasis n R).repr h i =
      ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i) := by
  simp [diagCartanBasis]

theorem eq_sum_cartanGenDiag (h : diagCartan n R) :
    h = ∑ i : Fin n,
      ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i) •
        cartanGenDiag n R i := by
  conv_lhs => rw [← (diagCartanBasis n R).sum_repr h]
  simp [diagCartanBasis_apply, diagCartanBasis_repr_apply]

/-- The `i`-th dual coordinate functional `εᵢ : (diagCartan n R)*` sending `diag(d, -d)`
to `d i`. -/
def eps (i : Fin n) : Dual R (diagCartan n R) where
  toFun h := ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eps_apply (i : Fin n) (h : diagCartan n R) :
    eps n R i h =
      ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (.inl i) (.inl i) := (rfl)

theorem eps_cartanGenDiag (i j : Fin n) :
    eps n R i (cartanGenDiag n R j) = if j = i then 1 else 0 := by simp

theorem dual_ext_cartanGenDiag {φ ψ : Dual R (diagCartan n R)}
    (h : ∀ i : Fin n, φ (cartanGenDiag n R i) = ψ (cartanGenDiag n R i)) : φ = ψ :=
  (diagCartanBasis n R).ext fun i ↦ by simpa using h i

theorem dual_eq_sum_eps (φ : Dual R (diagCartan n R)) :
    φ = ∑ i : Fin n, φ (cartanGenDiag n R i) • eps n R i :=
  dual_ext_cartanGenDiag n R fun j ↦ by simp [LinearMap.sum_apply]

theorem linearIndependent_eps : LinearIndependent R (eps n R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun φ : Dual R (diagCartan n R) ↦ φ (cartanGenDiag n R i)) hc
  simpa [LinearMap.sum_apply] using this

/-- The adjoint action of a diagonal symplectic matrix on any `x : sp (Fin n) R` scales each
entry `(a, b)` by the difference of its diagonal entries. -/
theorem val_lie_diagCartan_apply (h : diagCartan n R) (x : sp (Fin n) R) (a b : Fin n ⊕ Fin n) :
    (⁅(h : sp (Fin n) R), x⁆ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) a b =
      (((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) a a -
        ((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) b b) *
        (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) a b :=
  TauCeti.lie_apply_of_mem_diagonalCartan (val_mem_diagonalCartan n R h) x.val a b

/-- Self-normalization of `diagCartan n R` whenever `2` is regular in `R`. -/
theorem diagCartan_normalizer_eq_self (h2 : IsRegular (2 : R)) :
    (diagCartan n R).normalizer = diagCartan n R := by
  refine le_antisymm (fun x hx ↦ ?_) (diagCartan n R).le_normalizer
  rw [mem_diagCartan_iff]
  intro a b hab
  have hentry (i : Fin n) :
      ((cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) a a -
        (cartanGen n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) b b) *
        (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) a b = 0 := by
    have hdiag := (mem_diagCartan_iff n R).mp <|
      (LieSubalgebra.mem_normalizer_iff' (diagCartan n R) x).mp hx
        (cartanGen n R i) (cartanGen_mem_diagCartan n R i)
    have hl := val_lie_diagCartan_apply n R (cartanGenDiag n R i) x a b
    rw [coe_cartanGenDiag] at hl
    exact hl.symm.trans (hdiag hab)
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
    simpa [hij] using hentry i
  · by_cases hij : i = j
    · subst hij
      have h2x : (2 : R) * (x.val (.inl i) (.inr i)) = 0 := by
        simpa [sub_neg_eq_add, one_add_one_eq_two] using hentry i
      exact h2.left (by simpa using h2x)
    · simpa [hij] using hentry i
  · by_cases hij : i = j
    · subst hij
      have h2x : (2 : R) * (x.val (.inr i) (.inl i)) = 0 := by
        have h' : (-1 - (1 : R)) * (x.val (.inr i) (.inl i)) = 0 := by simpa using hentry i
        linear_combination -h'
      exact h2.left (by simpa using h2x)
    · simpa [hij] using hentry i
  · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inr h)
    simpa [hij] using hentry i

/-- Over any commutative ring in which `2` is regular, `diagCartan n R` is a Cartan subalgebra
of `sp (Fin n) R`. -/
theorem isCartanSubalgebra_diagCartan (h2 : IsRegular (2 : R)) :
    (diagCartan n R).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := diagCartan_normalizer_eq_self n R h2

/-! ## Explicit root vectors of `sp (Fin n) R` -/

/-- The difference root vector `X_{εᵢ - εⱼ} = E_{inl i, inl j} - E_{inr j, inr i}` in
`sp (Fin n) R`. For `i = j` this coincides with `cartanGen n R i`. -/
def rootVecDiff (i j : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inl i) (Sum.inl j) (1 : R) - Matrix.single (Sum.inr j) (Sum.inr i) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i j⟩

/-- The positive sum root vector `X_{εᵢ + εⱼ} = E_{inl i, inr j} + E_{inl j, inr i}` in
`sp (Fin n) R`. For `i = j` this equals `2 E_{inl i, inr i}` (`X_{2εᵢ}`). -/
def rootVecPosSum (i j : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inl i) (Sum.inr j) (1 : R) + Matrix.single (Sum.inl j) (Sum.inr i) 1, by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
      simp only [Matrix.add_apply, Matrix.single_apply, reduceCtorEq, false_and, and_false,
        ↓reduceIte, add_zero, neg_zero, Sum.inl.injEq, Sum.inr.injEq]
    rw [add_comm]
    congr 1 <;> simp [and_comm]⟩

/-- The negative sum root vector `X_{-εᵢ - εⱼ} = E_{inr i, inl j} + E_{inr j, inl i}` in
`sp (Fin n) R`. For `i = j` this equals `2 E_{inr i, inl i}` (`X_{-2εᵢ}`). -/
def rootVecNegSum (i j : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inr i) (Sum.inl j) (1 : R) + Matrix.single (Sum.inr j) (Sum.inl i) 1, by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
      simp only [Matrix.add_apply, Matrix.single_apply, reduceCtorEq, false_and, and_false,
        ↓reduceIte, add_zero, neg_zero, Sum.inl.injEq, Sum.inr.injEq]
    rw [add_comm]
    congr 1 <;> simp [and_comm]⟩

@[simp] theorem val_rootVecDiff (i j : Fin n) :
    (rootVecDiff n R i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr i) 1 := (rfl)

@[simp] theorem val_rootVecPosSum (i j : Fin n) :
    (rootVecPosSum n R i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inl j) (Sum.inr i) 1 := (rfl)

@[simp] theorem val_rootVecNegSum (i j : Fin n) :
    (rootVecNegSum n R i j : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1 := (rfl)

@[simp] theorem rootVecDiff_self (i : Fin n) : rootVecDiff n R i i = cartanGen n R i := (rfl)

theorem rootVecPosSum_comm (i j : Fin n) : rootVecPosSum n R i j = rootVecPosSum n R j i :=
  Subtype.ext (add_comm _ _)

theorem rootVecNegSum_comm (i j : Fin n) : rootVecNegSum n R i j = rootVecNegSum n R j i :=
  Subtype.ext (add_comm _ _)

/-- The long positive root vector `E_{inl i, inr i}` in `sp (Fin n) R`. -/
def rootVecPosLong (i : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inl i) (Sum.inr i) (1 : R), Matrix.single_inl_inr_mem_sp i⟩

/-- The long negative root vector `E_{inr i, inl i}` in `sp (Fin n) R`. -/
def rootVecNegLong (i : Fin n) : sp (Fin n) R :=
  ⟨Matrix.single (Sum.inr i) (Sum.inl i) (1 : R), Matrix.single_inr_inl_mem_sp i⟩

@[simp] theorem val_rootVecPosLong (i : Fin n) :
    (rootVecPosLong n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inl i) (Sum.inr i) 1 := (rfl)

@[simp] theorem val_rootVecNegLong (i : Fin n) :
    (rootVecNegLong n R i : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.single (Sum.inr i) (Sum.inl i) 1 := (rfl)

theorem rootVecPosSum_self (i : Fin n) :
    rootVecPosSum n R i i = (2 : R) • rootVecPosLong n R i := Subtype.ext (by simp [two_smul])

theorem rootVecNegSum_self (i : Fin n) :
    rootVecNegSum n R i i = (2 : R) • rootVecNegLong n R i := Subtype.ext (by simp [two_smul])

/-- Adjoint action of `h ∈ diagCartan n R` on `rootVecDiff n R i j`. -/
@[simp] theorem lie_diagCartan_rootVecDiff (h : diagCartan n R) (i j : Fin n) :
    ⁅(h : sp (Fin n) R), rootVecDiff n R i j⁆ =
      (eps n R i h - eps n R j h) • rootVecDiff n R i j := by
  have hh := val_mem_diagonalCartan n R h; apply Subtype.ext
  change ⁅((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    Matrix.single (Sum.inl i) (Sum.inl j) (1 : R) -
      Matrix.single (Sum.inr j) (Sum.inr i) 1⁆ = _
  rw [lie_sub, TauCeti.lie_single_of_mem_diagonalCartan hh,
    TauCeti.lie_single_of_mem_diagonalCartan hh, val_inr_inr_eq_neg_inl_inl,
    val_inr_inr_eq_neg_inl_inl]
  simp only [eps_apply, SetLike.val_smul, val_rootVecDiff, smul_sub]
  congr 2; ring

/-- Adjoint action of `h ∈ diagCartan n R` on `rootVecPosSum n R i j`. -/
@[simp] theorem lie_diagCartan_rootVecPosSum (h : diagCartan n R) (i j : Fin n) :
    ⁅(h : sp (Fin n) R), rootVecPosSum n R i j⁆ =
      (eps n R i h + eps n R j h) • rootVecPosSum n R i j := by
  have hh := val_mem_diagonalCartan n R h; apply Subtype.ext
  change ⁅((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    Matrix.single (Sum.inl i) (Sum.inr j) (1 : R) +
      Matrix.single (Sum.inl j) (Sum.inr i) 1⁆ = _
  rw [lie_add, TauCeti.lie_single_of_mem_diagonalCartan hh,
    TauCeti.lie_single_of_mem_diagonalCartan hh, val_inr_inr_eq_neg_inl_inl,
    val_inr_inr_eq_neg_inl_inl]
  simp only [eps_apply, SetLike.val_smul, val_rootVecPosSum, smul_add, sub_neg_eq_add]
  congr 2; ring

/-- Adjoint action of `h ∈ diagCartan n R` on `rootVecNegSum n R i j`. -/
@[simp] theorem lie_diagCartan_rootVecNegSum (h : diagCartan n R) (i j : Fin n) :
    ⁅(h : sp (Fin n) R), rootVecNegSum n R i j⁆ =
      (-(eps n R i h + eps n R j h)) • rootVecNegSum n R i j := by
  have hh := val_mem_diagonalCartan n R h; apply Subtype.ext
  change ⁅((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    Matrix.single (Sum.inr i) (Sum.inl j) (1 : R) +
      Matrix.single (Sum.inr j) (Sum.inl i) 1⁆ = _
  rw [lie_add, TauCeti.lie_single_of_mem_diagonalCartan hh,
    TauCeti.lie_single_of_mem_diagonalCartan hh, val_inr_inr_eq_neg_inl_inl,
    val_inr_inr_eq_neg_inl_inl]
  simp only [eps_apply, SetLike.val_smul, val_rootVecNegSum, smul_add]
  congr 1 <;> congr 1 <;> ring

/-- Adjoint action of `h ∈ diagCartan n R` on `rootVecPosLong n R i`. -/
@[simp] theorem lie_diagCartan_rootVecPosLong (h : diagCartan n R) (i : Fin n) :
    ⁅(h : sp (Fin n) R), rootVecPosLong n R i⁆ =
      ((2 : R) * eps n R i h) • rootVecPosLong n R i := by
  have hh := val_mem_diagonalCartan n R h; apply Subtype.ext
  change ⁅((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    Matrix.single (Sum.inl i) (Sum.inr i) (1 : R)⁆ = _
  rw [TauCeti.lie_single_of_mem_diagonalCartan hh, val_inr_inr_eq_neg_inl_inl]
  simp [eps_apply, two_mul]

/-- Adjoint action of `h ∈ diagCartan n R` on `rootVecNegLong n R i`. -/
@[simp] theorem lie_diagCartan_rootVecNegLong (h : diagCartan n R) (i : Fin n) :
    ⁅(h : sp (Fin n) R), rootVecNegLong n R i⁆ =
      (-((2 : R) * eps n R i h)) • rootVecNegLong n R i := by
  have hh := val_mem_diagonalCartan n R h; apply Subtype.ext
  change ⁅((h : sp (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R),
    Matrix.single (Sum.inr i) (Sum.inl i) (1 : R)⁆ = _
  rw [TauCeti.lie_single_of_mem_diagonalCartan hh, val_inr_inr_eq_neg_inl_inl]
  simp only [eps_apply, SetLike.val_smul, val_rootVecNegLong]
  congr 1; ring

/-- Positive sum root vectors all commute pairwise. -/
@[simp] theorem lie_rootVecPosSum_rootVecPosSum (i j k l : Fin n) :
    ⁅rootVecPosSum n R i j, rootVecPosSum n R k l⁆ = 0 := by
  apply Subtype.ext
  change (Matrix.single (Sum.inl i) (Sum.inr j) (1 : R) +
      Matrix.single (Sum.inl j) (Sum.inr i) 1) *
    (Matrix.single (Sum.inl k) (Sum.inr l) 1 + Matrix.single (Sum.inl l) (Sum.inr k) 1) -
    (Matrix.single (Sum.inl k) (Sum.inr l) 1 + Matrix.single (Sum.inl l) (Sum.inr k) 1) *
    (Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inl j) (Sum.inr i) 1) = 0
  simp [add_mul, mul_add, Matrix.single_mul_single_of_ne]

/-- Negative sum root vectors all commute pairwise. -/
@[simp] theorem lie_rootVecNegSum_rootVecNegSum (i j k l : Fin n) :
    ⁅rootVecNegSum n R i j, rootVecNegSum n R k l⁆ = 0 := by
  apply Subtype.ext
  change (Matrix.single (Sum.inr i) (Sum.inl j) (1 : R) +
      Matrix.single (Sum.inr j) (Sum.inl i) 1) *
    (Matrix.single (Sum.inr k) (Sum.inl l) 1 + Matrix.single (Sum.inr l) (Sum.inl k) 1) -
    (Matrix.single (Sum.inr k) (Sum.inl l) 1 + Matrix.single (Sum.inr l) (Sum.inl k) 1) *
    (Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1) = 0
  simp [add_mul, mul_add, Matrix.single_mul_single_of_ne]

/-- Long positive and negative root vectors on distinct indices commute. -/
theorem lie_rootVecPosSum_self_rootVecNegSum_self {i j : Fin n} (hij : i ≠ j) :
    ⁅rootVecPosSum n R i i, rootVecNegSum n R j j⁆ = 0 := by
  apply Subtype.ext
  change (Matrix.single (Sum.inl i) (Sum.inr i) (1 : R) +
      Matrix.single (Sum.inl i) (Sum.inr i) 1) *
    (Matrix.single (Sum.inr j) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl j) 1) -
    (Matrix.single (Sum.inr j) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl j) 1) *
    (Matrix.single (Sum.inl i) (Sum.inr i) 1 + Matrix.single (Sum.inl i) (Sum.inr i) 1) = 0
  simp [add_mul, mul_add, Matrix.single_mul_single_of_ne, hij, hij.symm]

/-- Bracket of long root vectors `E_{inl i, inr i}` and `E_{inr i, inl i}` equals `hᵢ`. -/
@[simp] theorem lie_rootVecPosLong_rootVecNegLong (i : Fin n) :
    ⁅rootVecPosLong n R i, rootVecNegLong n R i⁆ = cartanGen n R i := by
  apply Subtype.ext
  change Matrix.single (Sum.inl i) (Sum.inr i) (1 : R) *
      Matrix.single (Sum.inr i) (Sum.inl i) 1 -
    Matrix.single (Sum.inr i) (Sum.inl i) 1 * Matrix.single (Sum.inl i) (Sum.inr i) 1 =
      Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1
  simp

/-- Bracket of opposite difference root vectors `X_{εᵢ - εⱼ}` and `X_{εⱼ - εᵢ}` equals
`hᵢ - hⱼ` for `i ≠ j`. -/
theorem lie_rootVecDiff_swap {i j : Fin n} (hij : i ≠ j) :
    ⁅rootVecDiff n R i j, rootVecDiff n R j i⁆ = cartanGen n R i - cartanGen n R j := by
  apply Subtype.ext
  change (Matrix.single (Sum.inl i) (Sum.inl j) (1 : R) -
      Matrix.single (Sum.inr j) (Sum.inr i) 1) *
    (Matrix.single (Sum.inl j) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr j) 1) -
    (Matrix.single (Sum.inl j) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr j) 1) *
    (Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr i) 1) =
    (Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1) -
      (Matrix.single (Sum.inl j) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr j) 1)
  have _ := hij
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
    ne_eq, reduceCtorEq, not_false_eq_true, mul_one, sub_zero, zero_sub, sub_neg_eq_add]
  abel

/-- Bracket of opposite short sum root vectors `X_{εᵢ + εⱼ}` and `X_{-εᵢ - εⱼ}` equals
`hᵢ + hⱼ` for `i ≠ j`. -/
theorem lie_rootVecPosSum_rootVecNegSum {i j : Fin n} (hij : i ≠ j) :
    ⁅rootVecPosSum n R i j, rootVecNegSum n R i j⁆ = cartanGen n R i + cartanGen n R j := by
  apply Subtype.ext
  change (Matrix.single (Sum.inl i) (Sum.inr j) (1 : R) +
      Matrix.single (Sum.inl j) (Sum.inr i) 1) *
    (Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1) -
    (Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1) *
    (Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inl j) (Sum.inr i) 1) =
    (Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1) +
      (Matrix.single (Sum.inl j) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr j) 1)
  have h1 : Matrix.single (Sum.inl i) (Sum.inr j) (1 : R) *
      Matrix.single (Sum.inr i) (Sum.inl j) 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hij.symm]) _
  have h2 : Matrix.single (Sum.inl j) (Sum.inr i) (1 : R) *
      Matrix.single (Sum.inr j) (Sum.inl i) 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hij]) _
  have h3 : Matrix.single (Sum.inr i) (Sum.inl j) (1 : R) *
      Matrix.single (Sum.inl i) (Sum.inr j) 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hij.symm]) _
  have h4 : Matrix.single (Sum.inr j) (Sum.inl i) (1 : R) *
      Matrix.single (Sum.inl j) (Sum.inr i) 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hij]) _
  simp only [add_mul, mul_add, Matrix.single_mul_single_same, h1, h2, h3, h4,
    mul_one, add_zero, zero_add]
  abel

theorem cartanGen_ne_zero [Nontrivial R] (i : Fin n) : cartanGen n R i ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inl i)) h; simp at this

theorem cartanGen_sub_ne_zero [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    cartanGen n R i - cartanGen n R j ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inl i)) h; simp [hij.symm] at this

theorem cartanGen_add_ne_zero [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    cartanGen n R i + cartanGen n R j ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inl i)) h; simp [hij.symm] at this

theorem rootVecDiff_ne_zero [Nontrivial R] (i j : Fin n) : rootVecDiff n R i j ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inl j)) h; simp at this

theorem rootVecPosLong_ne_zero [Nontrivial R] (i : Fin n) : rootVecPosLong n R i ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inr i)) h; simp at this

theorem rootVecNegLong_ne_zero [Nontrivial R] (i : Fin n) : rootVecNegLong n R i ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inr i) (.inl i)) h; simp at this

theorem rootVecPosSum_ne_zero_of_ne [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    rootVecPosSum n R i j ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inl i) (.inr j)) h; simp [hij.symm] at this

theorem rootVecNegSum_ne_zero_of_ne [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    rootVecNegSum n R i j ≠ 0 := fun h ↦ by
  have := congrArg (fun x : sp (Fin n) R ↦ x.val (.inr i) (.inl j)) h; simp [hij.symm] at this

/-- `(hᵢ, E_{inl i, inr i}, E_{inr i, inl i})` is an `sl₂`-triple in `sp (Fin n) R`. -/
theorem isSl2Triple_rootVecPosLong [Nontrivial R] (i : Fin n) :
    IsSl2Triple (cartanGen n R i) (rootVecPosLong n R i) (rootVecNegLong n R i) where
  h_ne_zero := cartanGen_ne_zero n R i
  lie_e_f := lie_rootVecPosLong_rootVecNegLong n R i
  lie_h_e_nsmul := by
    simpa [two_smul] using lie_diagCartan_rootVecPosLong n R (cartanGenDiag n R i) i
  lie_h_f_nsmul := by
    simpa [two_smul] using lie_diagCartan_rootVecNegLong n R (cartanGenDiag n R i) i

/-- `(hᵢ - hⱼ, X_{εᵢ - εⱼ}, X_{εⱼ - εᵢ})` is an `sl₂`-triple in `sp (Fin n) R` for `i ≠ j`. -/
theorem isSl2Triple_rootVecDiff [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    IsSl2Triple (cartanGen n R i - cartanGen n R j)
      (rootVecDiff n R i j) (rootVecDiff n R j i) where
  h_ne_zero := cartanGen_sub_ne_zero n R hij
  lie_e_f := lie_rootVecDiff_swap n R hij
  lie_h_e_nsmul := by
    simpa [hij, hij.symm, sub_neg_eq_add, add_smul, two_smul] using
      lie_diagCartan_rootVecDiff n R (cartanGenDiag n R i - cartanGenDiag n R j) i j
  lie_h_f_nsmul := by
    simpa [hij, hij.symm, sub_eq_add_neg, add_smul, two_smul] using
      lie_diagCartan_rootVecDiff n R (cartanGenDiag n R i - cartanGenDiag n R j) j i

/-- `(hᵢ + hⱼ, X_{εᵢ + εⱼ}, X_{-εᵢ - εⱼ})` is an `sl₂`-triple in `sp (Fin n) R` for `i ≠ j`. -/
theorem isSl2Triple_rootVecPosSum [Nontrivial R] {i j : Fin n} (hij : i ≠ j) :
    IsSl2Triple (cartanGen n R i + cartanGen n R j)
      (rootVecPosSum n R i j) (rootVecNegSum n R i j) where
  h_ne_zero := cartanGen_add_ne_zero n R hij
  lie_e_f := lie_rootVecPosSum_rootVecNegSum n R hij
  lie_h_e_nsmul := by
    simpa [hij, hij.symm, add_smul, two_smul] using
      lie_diagCartan_rootVecPosSum n R (cartanGenDiag n R i + cartanGenDiag n R j) i j
  lie_h_f_nsmul := by
    simpa [hij, hij.symm, add_smul, two_smul] using
      lie_diagCartan_rootVecNegSum n R (cartanGenDiag n R i + cartanGenDiag n R j) i j

/-! ## Rank-one symplectic matrix decomposition -/

/-- The symplectic bar operation `bar(r₁, r₂) = (r₂, -r₁) = -J *ᵥ r` on `Fin n ⊕ Fin n → R`. -/
def symplecticBar (r : Fin n ⊕ Fin n → R) : Fin n ⊕ Fin n → R := -(Matrix.J (Fin n) R *ᵥ r)

@[simp] theorem symplecticBar_inl (r : Fin n ⊕ Fin n → R) (i : Fin n) :
    symplecticBar n R r (.inl i) = r (.inr i) := by
  simp [symplecticBar, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]

@[simp] theorem symplecticBar_inr (r : Fin n ⊕ Fin n → R) (i : Fin n) :
    symplecticBar n R r (.inr i) = -r (.inl i) := by
  simp [symplecticBar, Matrix.J, Matrix.fromBlocks_mulVec]

theorem symplecticBar_eq_vecMul_J (r : Fin n ⊕ Fin n → R) :
    symplecticBar n R r = r ᵥ* Matrix.J (Fin n) R := by rw [symplecticBar, Matrix.J_mulVec, neg_neg]

/-- The rank-one symplectic matrix `r (bar r)ᵀ ∈ sp (Fin n) R` attached to `r`. -/
def rankOneSymp (r : Fin n ⊕ Fin n → R) : sp (Fin n) R :=
  ⟨Matrix.vecMulVec r (symplecticBar n R r), by
    rw [mem_sp, symplecticBar_eq_vecMul_J]
    simp only [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
      Matrix.J_mulVec, Matrix.neg_vecMulVec, neg_neg]⟩

@[simp] theorem val_rankOneSymp (r : Fin n ⊕ Fin n → R) :
    (rankOneSymp n R r : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      Matrix.vecMulVec r (symplecticBar n R r) := (rfl)

private theorem sum_diag_add_offdiag (f : Fin n → Fin n → R) (i j : Fin n) :
    (∑ a : Fin n, f a a * (if a = i ∧ a = j then 1 else 0)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        f p.1 p.2 * (if p.1 = i ∧ p.2 = j then 1 else 0)) = f i j := by
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (by simp),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
        simp [show ¬(x.1 = i ∧ x.2 = i) from fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)])]
    simp
  · rw [Finset.sum_eq_zero (fun a _ ↦ by
        simp [show ¬(a = i ∧ a = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]),
      Finset.sum_eq_single (i, j) (fun x _ hx ↦ by
        simp [show ¬(x.1 = i ∧ x.2 = j) from fun ⟨h1, h2⟩ ↦ hx (Prod.ext h1 h2)])
        (fun h ↦ by simp [hij] at h)]
    simp

private theorem sum_sym_block (v : Fin n → R) (i j : Fin n) :
    (∑ a : Fin n, v a * v a * (if a = i ∧ a = j then 1 else 0)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        v p.1 * v p.2 *
          ((if p.1 = i ∧ p.2 = j then (1 : R) else 0) +
            if p.2 = i ∧ p.1 = j then 1 else 0)) = v i * v j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Finset.sum_eq_zero (fun a _ ↦ by
        simp [show ¬(a = i ∧ a = j) from fun ⟨h1, h2⟩ ↦ hij.ne (h1.symm.trans h2)]),
      Finset.sum_eq_single (i, j) (fun x hx hne ↦ by
        have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
        simp [show ¬(x.1 = i ∧ x.2 = j) from fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb),
          show ¬(x.2 = i ∧ x.1 = j) from fun ⟨ha, hb⟩ ↦ by omega])
        (fun h ↦ by simp [hij] at h)]
    simp [hij.ne]
  · rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (by simp),
      Finset.sum_eq_zero (fun x hx ↦ by
        have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
        simp [show ¬(x.1 = i ∧ x.2 = i) from fun ⟨ha, hb⟩ ↦ hlt.ne (ha.trans hb.symm),
          show ¬(x.2 = i ∧ x.1 = i) from fun ⟨ha, hb⟩ ↦ hlt.ne (hb.trans ha.symm)])]
    simp
  · rw [Finset.sum_eq_zero (fun a _ ↦ by
        simp [show ¬(a = i ∧ a = j) from fun ⟨h1, h2⟩ ↦ hji.ne' (h1.symm.trans h2)]),
      Finset.sum_eq_single (j, i) (fun x hx hne ↦ by
        have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
        simp [show ¬(x.1 = i ∧ x.2 = j) from fun ⟨ha, hb⟩ ↦ by omega,
          show ¬(x.2 = i ∧ x.1 = j) from fun ⟨ha, hb⟩ ↦ hne (Prod.ext hb ha)])
        (fun h ↦ by simp [hji] at h)]
    simp [hji.ne, mul_comm]

/-- Explicit integral expansion of `r (bar r)ᵀ` in the Cartan generators and root vectors. -/
theorem rankOneSymp_eq_sum_long (r : Fin n ⊕ Fin n → R) :
    rankOneSymp n R r =
      (∑ a : Fin n, (r (.inl a) * r (.inr a)) • cartanGen n R a +
        ∑ a : Fin n, (r (.inr a) * r (.inr a)) • rootVecNegLong n R a -
        ∑ a : Fin n, (r (.inl a) * r (.inl a)) • rootVecPosLong n R a) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        (r (.inl p.1) * r (.inr p.2)) • rootVecDiff n R p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((r (.inr p.1) * r (.inr p.2)) • rootVecNegSum n R p.1 p.2 -
         (r (.inl p.1) * r (.inl p.2)) • rootVecPosSum n R p.1 p.2)) := by
  apply Subtype.ext
  have hcoe : ∀ (x : sp (Fin n) R), (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      (sp (Fin n) R).incl.toLinearMap x := fun _ ↦ rfl
  rw [hcoe, hcoe]
  simp only [map_add, map_sub, map_sum, map_smul]
  change (rankOneSymp n R r : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = _
  ext a b
  simp only [val_rankOneSymp, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.smul_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    val_cartanGen, val_rootVecNegLong, val_rootVecPosLong, val_rootVecDiff, val_rootVecNegSum,
    val_rootVecPosSum, Matrix.single_apply, smul_eq_mul]
  rcases a with i | i <;> rcases b with j | j
  · simp only [symplecticBar_inl, reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero,
      add_zero, mul_zero, Finset.sum_const_zero, Sum.inl.injEq]
    exact (sum_diag_add_offdiag n R (fun a b ↦ r (.inl a) * r (.inr b)) i j).symm
  · simp only [symplecticBar_inr, reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero,
      add_zero, mul_zero, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq, zero_sub]
    have h := sum_sym_block n R (fun a ↦ r (.inl a)) i j
    rw [Finset.sum_neg_distrib, ← neg_add, h, mul_neg]
  · simp only [symplecticBar_inl, reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero,
      add_zero, mul_zero, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq, zero_add]
    exact (sum_sym_block n R (fun a ↦ r (.inr a)) i j).symm
  · simp only [symplecticBar_inr, reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero,
      add_zero, mul_zero, Finset.sum_const_zero, Sum.inr.injEq, zero_sub]
    have h := sum_diag_add_offdiag n R (fun a b ↦ r (.inl a) * r (.inr b)) j i
    have h1 : (∑ a : Fin n, r (.inl a) * r (.inr a) * -(if a = i ∧ a = j then (1 : R) else 0)) =
        -(∑ a : Fin n, r (.inl a) * r (.inr a) * (if a = j ∧ a = i then (1 : R) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases h' : a = i ∧ a = j <;> simp [h', and_comm]
    have h2 : (∑ x ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        r (.inl x.1) * r (.inr x.2) * -(if x.2 = i ∧ x.1 = j then (1 : R) else 0)) =
        -(∑ x ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          r (.inl x.1) * r (.inr x.2) * (if x.1 = j ∧ x.2 = i then (1 : R) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h1' : x.2 = i <;> by_cases h2' : x.1 = j <;> simp [h1', h2']
    rw [h1, h2, ← neg_add, h]; ring

end CommRing

/-! ## Characteristic-zero structure, root system base, weights, and height -/

section Field

variable (n : ℕ) (K : Type*) [Field K] [CharZero K]

/-- `diagCartan n K` is a Cartan subalgebra of `sp (Fin n) K` over every field of characteristic
zero. -/
instance instIsCartanSubalgebraDiagCartan : (diagCartan n K).IsCartanSubalgebra :=
  isCartanSubalgebra_diagCartan n K (IsRegular.of_ne_zero two_ne_zero)

theorem rootVecPosSum_ne_zero (i j : Fin n) : rootVecPosSum n K i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; rw [rootVecPosSum_self]
    exact smul_ne_zero two_ne_zero (rootVecPosLong_ne_zero n K i)
  · exact rootVecPosSum_ne_zero_of_ne n K hij

theorem rootVecNegSum_ne_zero (i j : Fin n) : rootVecNegSum n K i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; rw [rootVecNegSum_self]
    exact smul_ne_zero two_ne_zero (rootVecNegLong_ne_zero n K i)
  · exact rootVecNegSum_ne_zero_of_ne n K hij

/-- `(hᵢ, 2⁻¹ • X_{2εᵢ}, 2⁻¹ • X_{-2εᵢ})` is an `sl₂`-triple in `sp (Fin n) K`. -/
theorem isSl2Triple_rootVecPosSum_self (i : Fin n) :
    IsSl2Triple (cartanGen n K i)
      ((2 : K)⁻¹ • rootVecPosSum n K i i) ((2 : K)⁻¹ • rootVecNegSum n K i i) := by
  rw [rootVecPosSum_self, rootVecNegSum_self, smul_smul, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, one_smul]
  exact isSl2Triple_rootVecPosLong n K i

/-- Explicit root-vector decomposition of `r (bar r)ᵀ` over a field of characteristic zero. -/
theorem rankOneSymp_eq_sum (r : Fin n ⊕ Fin n → K) :
    rankOneSymp n K r =
      (∑ a : Fin n,
        ((r (.inl a) * r (.inr a)) • cartanGen n K a +
         (r (.inr a) ^ 2 / 2) • rootVecNegSum n K a a -
         (r (.inl a) ^ 2 / 2) • rootVecPosSum n K a a)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        (r (.inl p.1) * r (.inr p.2)) • rootVecDiff n K p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((r (.inr p.1) * r (.inr p.2)) • rootVecNegSum n K p.1 p.2 -
         (r (.inl p.1) * r (.inl p.2)) • rootVecPosSum n K p.1 p.2)) := by
  rw [rankOneSymp_eq_sum_long]; congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; congr 1
  · congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [rootVecNegSum_self, smul_smul, sq, div_mul_cancel₀ _ two_ne_zero]
  · exact Finset.sum_congr rfl fun a _ ↦ by
      rw [rootVecPosSum_self, smul_smul, sq, div_mul_cancel₀ _ two_ne_zero]

/-! ### Weight basis and splitting triangularizability -/

private def rootEntryWeight :
    TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin n) → Dual K (diagCartan n K)
  | .inl (i, j) => eps n K i - eps n K j
  | .inr (.inl p) =>
      Sym2.lift ⟨fun i j ↦ eps n K i + eps n K j, fun _ _ ↦ add_comm _ _⟩ p
  | .inr (.inr p) =>
      Sym2.lift ⟨fun i j ↦ -(eps n K i + eps n K j), fun a b ↦ by dsimp; rw [add_comm]⟩ p

omit [CharZero K] in
private theorem ite_sym2_eq_add_ite {i j a b : Fin n} (hij : i ≠ j) :
    (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (1 : K) else 0) =
      (if i = a ∧ j = b then 1 else 0) + (if j = a ∧ i = b then 1 else 0) := by
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
  · by_cases h2 : j = a ∧ i = b
    · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm hij]
    · have hne : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by tauto
      simp [h1, h2, hne]

omit [CharZero K] in
private theorem lie_rootEntryBasis (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin n))
    (h : diagCartan n K) :
    ⁅h, TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K p⁆ =
      rootEntryWeight n K p h • TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K p := by
  rcases p with ⟨i, j⟩ | (p | p)
  · have hb : TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K (.inl (i, j)) =
        rootVecDiff n K i j := Subtype.ext (by simp)
    rw [hb]; simp [rootEntryWeight]
  · induction p using Sym2.inductionOn with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have hb : TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K (.inr (.inl s(i, i))) =
            rootVecPosLong n K i := Subtype.ext <| by
          ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]
        rw [hb]; simp [rootEntryWeight, two_mul]
      · have hb : TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K (.inr (.inl s(i, j))) =
            rootVecPosSum n K i j := Subtype.ext <| by
          ext (a | a) (b | b) <;> simp [Matrix.single_apply, ite_sym2_eq_add_ite n K hij]
        rw [hb]; simp [rootEntryWeight]
  · induction p using Sym2.inductionOn with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have hb : TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K (.inr (.inr s(i, i))) =
            rootVecNegLong n K i := Subtype.ext <| by
          ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]
        rw [hb]; simp [rootEntryWeight, two_mul]
      · have hb : TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K (.inr (.inr s(i, j))) =
            rootVecNegSum n K i j := Subtype.ext <| by
          ext (a | a) (b | b) <;> simp [Matrix.single_apply, ite_sym2_eq_add_ite n K hij]
        rw [hb]; simp [rootEntryWeight]

/-- `sp (Fin n) K` is triangularizable over `diagCartan n K` without assuming algebraic closure. -/
instance instIsTriangularizableDiagCartan :
    LieModule.IsTriangularizable K (diagCartan n K) (sp (Fin n) K) :=
  (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K).isTriangularizable_of_weight_basis
    (lie_rootEntryBasis n K)

/-! ### Exact classification of roots and root spaces -/

theorem rootVecDiff_mem_rootSpace (i j : Fin n) :
    rootVecDiff n K i j ∈ rootSpace (diagCartan n K) (eps n K i - eps n K j : Dual K _) :=
  weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace _ _).mpr fun _ ↦ by simp

theorem rootVecPosSum_mem_rootSpace (i j : Fin n) :
    rootVecPosSum n K i j ∈ rootSpace (diagCartan n K) (eps n K i + eps n K j : Dual K _) :=
  weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace _ _).mpr fun _ ↦ by simp

theorem rootVecNegSum_mem_rootSpace (i j : Fin n) :
    rootVecNegSum n K i j ∈ rootSpace (diagCartan n K) (-(eps n K i + eps n K j) : Dual K _) :=
  weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace _ _).mpr fun _ ↦ by simp

theorem rootVecPosLong_mem_rootSpace (i : Fin n) :
    rootVecPosLong n K i ∈ rootSpace (diagCartan n K) ((2 : K) • eps n K i : Dual K _) :=
  weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace _ _).mpr fun _ ↦ by simp

theorem rootVecNegLong_mem_rootSpace (i : Fin n) :
    rootVecNegLong n K i ∈ rootSpace (diagCartan n K) (-((2 : K) • eps n K i) : Dual K _) :=
  weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace _ _).mpr fun _ ↦ by simp

theorem eps_sub_ne_zero {i j : Fin n} (hij : i ≠ j) : eps n K i - eps n K j ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : Dual K (diagCartan n K) ↦ φ (cartanGenDiag n K i)) h
  simp [hij] at this

theorem eps_add_ne_zero (i j : Fin n) : eps n K i + eps n K j ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : Dual K (diagCartan n K) ↦ φ (cartanGenDiag n K i)) h
  by_cases hij : i = j
  · subst hij
    simp only [LinearMap.add_apply, eps_cartanGenDiag, ↓reduceIte, LinearMap.zero_apply] at this
    exact two_ne_zero (by linear_combination this : (2 : K) = 0)
  · simp [hij] at this

/-- The nonzero difference root `εᵢ - εⱼ` as a `Weight` of `diagCartan n K`. -/
noncomputable def diffWeight {i j : Fin n} (_hij : i ≠ j) :
    Weight K (diagCartan n K) (sp (Fin n) K) where
  toFun := (eps n K i - eps n K j : Dual K (diagCartan n K))
  genWeightSpace_ne_bot' hbot := rootVecDiff_ne_zero n K i j <| by
    have hmem := rootVecDiff_mem_rootSpace n K i j
    change rootVecDiff n K i j ∈ genWeightSpace (sp (Fin n) K) _ at hmem
    rwa [hbot, LieSubmodule.mem_bot] at hmem

/-- The positive sum root `εᵢ + εⱼ` as a `Weight` of `diagCartan n K`. -/
noncomputable def posSumWeight (i j : Fin n) : Weight K (diagCartan n K) (sp (Fin n) K) where
  toFun := (eps n K i + eps n K j : Dual K (diagCartan n K))
  genWeightSpace_ne_bot' hbot := rootVecPosSum_ne_zero n K i j <| by
    have hmem := rootVecPosSum_mem_rootSpace n K i j
    change rootVecPosSum n K i j ∈ genWeightSpace (sp (Fin n) K) _ at hmem
    rwa [hbot, LieSubmodule.mem_bot] at hmem

/-- The negative sum root `-(εᵢ + εⱼ)` as a `Weight` of `diagCartan n K`. -/
noncomputable def negSumWeight (i j : Fin n) : Weight K (diagCartan n K) (sp (Fin n) K) where
  toFun := (-(eps n K i + eps n K j) : Dual K (diagCartan n K))
  genWeightSpace_ne_bot' hbot := rootVecNegSum_ne_zero n K i j <| by
    have hmem := rootVecNegSum_mem_rootSpace n K i j
    change rootVecNegSum n K i j ∈ genWeightSpace (sp (Fin n) K) _ at hmem
    rwa [hbot, LieSubmodule.mem_bot] at hmem

@[simp] theorem toLinear_diffWeight {i j : Fin n} (hij : i ≠ j) :
    (diffWeight n K hij).toLinear = eps n K i - eps n K j := LinearMap.ext fun _ ↦ rfl

@[simp] theorem toLinear_posSumWeight (i j : Fin n) :
    (posSumWeight n K i j).toLinear = eps n K i + eps n K j := LinearMap.ext fun _ ↦ rfl

@[simp] theorem toLinear_negSumWeight (i j : Fin n) :
    (negSumWeight n K i j).toLinear = -(eps n K i + eps n K j) := LinearMap.ext fun _ ↦ rfl

theorem diffWeight_isNonZero {i j : Fin n} (hij : i ≠ j) : (diffWeight n K hij).IsNonZero :=
  fun h ↦ eps_sub_ne_zero n K hij (by ext x; exact congrFun h x)

theorem posSumWeight_isNonZero (i j : Fin n) : (posSumWeight n K i j).IsNonZero :=
  fun h ↦ eps_add_ne_zero n K i j (by ext x; exact congrFun h x)

theorem negSumWeight_isNonZero (i j : Fin n) : (negSumWeight n K i j).IsNonZero :=
  fun h ↦ eps_add_ne_zero n K i j (neg_eq_zero.mp (by ext x; exact congrFun h x))

/-- The root space of `εᵢ - εⱼ` (`i ≠ j`) is the line spanned by `rootVecDiff n K i j`. -/
theorem rootSpace_diff_eq_span {i j : Fin n} (hij : i ≠ j) :
    (rootSpace (diagCartan n K) (eps n K i - eps n K j : Dual K _)).toSubmodule =
      K ∙ rootVecDiff n K i j :=
  IsKilling.toSubmodule_rootSpace_eq_span (diffWeight n K hij)
    (diffWeight_isNonZero n K hij) (rootVecDiff n K i j)
    (rootVecDiff_ne_zero n K i j) (rootVecDiff_mem_rootSpace n K i j)

/-- The root space of `εᵢ + εⱼ` is the line spanned by `rootVecPosSum n K i j`. -/
theorem rootSpace_posSum_eq_span (i j : Fin n) :
    (rootSpace (diagCartan n K) (eps n K i + eps n K j : Dual K _)).toSubmodule =
      K ∙ rootVecPosSum n K i j :=
  IsKilling.toSubmodule_rootSpace_eq_span (posSumWeight n K i j)
    (posSumWeight_isNonZero n K i j) (rootVecPosSum n K i j)
    (rootVecPosSum_ne_zero n K i j) (rootVecPosSum_mem_rootSpace n K i j)

/-- The root space of `-(εᵢ + εⱼ)` is the line spanned by `rootVecNegSum n K i j`. -/
theorem rootSpace_negSum_eq_span (i j : Fin n) :
    (rootSpace (diagCartan n K) (-(eps n K i + eps n K j) : Dual K _)).toSubmodule =
      K ∙ rootVecNegSum n K i j :=
  IsKilling.toSubmodule_rootSpace_eq_span (negSumWeight n K i j)
    (negSumWeight_isNonZero n K i j) (rootVecNegSum n K i j)
    (rootVecNegSum_ne_zero n K i j) (rootVecNegSum_mem_rootSpace n K i j)

/-- Every root of `diagCartan n K` in `sp (Fin n) K` is `εᵢ - εⱼ` (`i ≠ j`), `εᵢ + εⱼ`, or
`-(εᵢ + εⱼ)`. -/
theorem root_eq_diff_or_posSum_or_negSum (α : (diagCartan n K).root) :
    (∃ i j : Fin n, i ≠ j ∧ (α.val : Dual K (diagCartan n K)) = eps n K i - eps n K j) ∨
    (∃ i j : Fin n, (α.val : Dual K (diagCartan n K)) = eps n K i + eps n K j) ∨
    (∃ i j : Fin n, (α.val : Dual K (diagCartan n K)) = -(eps n K i + eps n K j)) := by
  obtain ⟨p, hp⟩ := ((TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) K)
    |>.genWeightSpace_ne_bot_iff_of_weight_basis (lie_rootEntryBasis n K) _).mp
    α.val.genWeightSpace_ne_bot
  have hlin : (α.val : Dual K (diagCartan n K)) = rootEntryWeight n K p :=
    LinearMap.ext fun h ↦ (congrFun hp h).symm
  rcases p with ⟨i, j⟩ | (p | p)
  · by_cases hij : i = j
    · subst hij; exfalso; apply LieSubalgebra.isNonZero_coe_root α; ext h
      simpa [rootEntryWeight] using congrArg (fun φ : Dual K (diagCartan n K) ↦ φ h) hlin
    · exact .inl ⟨i, j, hij, hlin⟩
  · induction p using Sym2.inductionOn with | _ i j => exact .inr (.inl ⟨i, j, hlin⟩)
  · induction p using Sym2.inductionOn with | _ i j => exact .inr (.inr ⟨i, j, hlin⟩)

theorem coroot_diffWeight {i j : Fin n} (hij : i ≠ j) :
    IsKilling.coroot (diffWeight n K hij) = cartanGenDiag n K i - cartanGenDiag n K j := by
  apply Subtype.ext
  have hneg : (-diffWeight n K hij : diagCartan n K → K) =
      (eps n K j - eps n K i : Dual K (diagCartan n K)) := by
    ext h; change -((eps n K i - eps n K j) h) = (eps n K j - eps n K i) h; simp
  have hf : rootVecDiff n K j i ∈ rootSpace (diagCartan n K) (-diffWeight n K hij) := by
    rw [hneg]; exact rootVecDiff_mem_rootSpace n K j i
  exact ((isSl2Triple_rootVecDiff n K hij).h_eq_coroot (diffWeight_isNonZero n K hij)
    (rootVecDiff_mem_rootSpace n K i j) hf).symm

theorem coroot_posSumWeight_of_ne {i j : Fin n} (hij : i ≠ j) :
    IsKilling.coroot (posSumWeight n K i j) = cartanGenDiag n K i + cartanGenDiag n K j := by
  apply Subtype.ext
  have hneg : (-posSumWeight n K i j : diagCartan n K → K) =
      (-(eps n K i + eps n K j) : Dual K (diagCartan n K)) := by
    ext h; change -((eps n K i + eps n K j) h) = (-(eps n K i + eps n K j)) h; simp
  have hf : rootVecNegSum n K i j ∈ rootSpace (diagCartan n K) (-posSumWeight n K i j) := by
    rw [hneg]; exact rootVecNegSum_mem_rootSpace n K i j
  exact ((isSl2Triple_rootVecPosSum n K hij).h_eq_coroot (posSumWeight_isNonZero n K i j)
    (rootVecPosSum_mem_rootSpace n K i j) hf).symm

theorem coroot_posSumWeight_self (i : Fin n) :
    IsKilling.coroot (posSumWeight n K i i) = cartanGenDiag n K i := by
  apply Subtype.ext
  have hpos : (posSumWeight n K i i : diagCartan n K → K) =
      ((2 : K) • eps n K i : Dual K (diagCartan n K)) := by
    ext h; change (eps n K i + eps n K i) h = ((2 : K) • eps n K i) h; simp [two_mul]
  have hneg : (-posSumWeight n K i i : diagCartan n K → K) =
      (-((2 : K) • eps n K i) : Dual K (diagCartan n K)) := by
    ext h; change -((eps n K i + eps n K i) h) = (-((2 : K) • eps n K i)) h; simp [two_mul]
  have he : rootVecPosLong n K i ∈ rootSpace (diagCartan n K) (posSumWeight n K i i) := by
    rw [hpos]; exact rootVecPosLong_mem_rootSpace n K i
  have hf : rootVecNegLong n K i ∈ rootSpace (diagCartan n K) (-posSumWeight n K i i) := by
    rw [hneg]; exact rootVecNegLong_mem_rootSpace n K i
  exact ((isSl2Triple_rootVecPosLong n K i).h_eq_coroot (posSumWeight_isNonZero n K i i)
    he hf).symm

theorem coroot_negSumWeight_of_ne {i j : Fin n} (hij : i ≠ j) :
    IsKilling.coroot (negSumWeight n K i j) = -(cartanGenDiag n K i + cartanGenDiag n K j) := by
  have heq : negSumWeight n K i j = -posSumWeight n K i j := Weight.ext fun h ↦ by
    change (-(eps n K i + eps n K j)) h = -((eps n K i + eps n K j) h); simp
  rw [heq, IsKilling.coroot_neg, coroot_posSumWeight_of_ne n K hij]

theorem coroot_negSumWeight_self (i : Fin n) :
    IsKilling.coroot (negSumWeight n K i i) = -cartanGenDiag n K i := by
  have heq : negSumWeight n K i i = -posSumWeight n K i i := Weight.ext fun h ↦ by
    change (-(eps n K i + eps n K i)) h = -((eps n K i + eps n K i) h); simp
  rw [heq, IsKilling.coroot_neg, coroot_posSumWeight_self n K i]

/-! ### Simple roots, simple coroots, fundamental weights, and canonical base -/

/-- The `i`-th Bourbaki simple root of `sp (Fin n) K`: `εᵢ - ε_{i+1}` for `i + 1 < n`, and
`2 • ε_{n-1}` at `i = n - 1`. -/
def simpleRoot (i : Fin n) : Dual K (diagCartan n K) :=
  if h : i.val + 1 < n then eps n K i - eps n K ⟨i.val + 1, h⟩
  else (2 : K) • eps n K i

/-- The `i`-th Bourbaki simple coroot of `sp (Fin n) K`: `hᵢ - h_{i+1}` for `i + 1 < n`, and
`h_{n-1}` at `i = n - 1`. -/
def simpleCoroot (i : Fin n) : diagCartan n K :=
  if h : i.val + 1 < n then cartanGenDiag n K i - cartanGenDiag n K ⟨i.val + 1, h⟩
  else cartanGenDiag n K i

omit [CharZero K] in
theorem simpleRoot_of_lt {i : Fin n} (h : i.val + 1 < n) :
    simpleRoot n K i = eps n K i - eps n K ⟨i.val + 1, h⟩ := dite_eq_left h

omit [CharZero K] in
theorem simpleRoot_of_not_lt {i : Fin n} (h : ¬i.val + 1 < n) :
    simpleRoot n K i = (2 : K) • eps n K i := dite_eq_right h

omit [CharZero K] in
theorem simpleCoroot_of_lt {i : Fin n} (h : i.val + 1 < n) :
    simpleCoroot n K i = cartanGenDiag n K i - cartanGenDiag n K ⟨i.val + 1, h⟩ := dite_eq_left h

omit [CharZero K] in
theorem simpleCoroot_of_not_lt {i : Fin n} (h : ¬i.val + 1 < n) :
    simpleCoroot n K i = cartanGenDiag n K i := dite_eq_right h

/-- The `k`-th fundamental weight `ω_k = ∑_{j ≤ k} ε_j` of `sp (Fin n) K`. -/
def fundWeight (k : Fin n) : Dual K (diagCartan n K) := ∑ j ∈ Finset.Iic k, eps n K j

omit [CharZero K] in
theorem fundWeight_def (k : Fin n) : fundWeight n K k = ∑ j ∈ Finset.Iic k, eps n K j := by rfl

omit [CharZero K] in
theorem fundWeight_apply (k : Fin n) (h : diagCartan n K) :
    fundWeight n K k h = ∑ j ∈ Finset.Iic k, eps n K j h := by
  rw [fundWeight, LinearMap.sum_apply]

/-- The `k`-th fundamental weight including the trivial weight `0` at `k = 0`:
`fundWeightOrZero n K 0 = 0`, and `fundWeightOrZero n K k.succ = fundWeight n K k`. -/
def fundWeightOrZero (k : Fin (n + 1)) : Dual K (diagCartan n K) :=
  if h : k.val = 0 then 0 else fundWeight n K ⟨k.val - 1, by omega⟩

omit [CharZero K] in
@[simp] theorem fundWeightOrZero_zero : fundWeightOrZero n K 0 = 0 := dite_eq_left rfl

omit [CharZero K] in
@[simp] theorem fundWeightOrZero_succ (k : Fin n) :
    fundWeightOrZero n K k.succ = fundWeight n K k := by simp [fundWeightOrZero]

omit [CharZero K] in
/-- Fundamental weights are dual to the simple coroots: `ω_k(α_j^∨) = δ_{k, j}`. -/
@[simp] theorem fundWeight_simpleCoroot (k j : Fin n) :
    fundWeight n K k (simpleCoroot n K j) = if k = j then 1 else 0 := by
  by_cases hj : j.val + 1 < n
  · rw [simpleCoroot_of_lt n K hj, fundWeight, map_sub, LinearMap.sum_apply, LinearMap.sum_apply]
    simp only [eps_cartanGenDiag, Finset.sum_ite_eq, Finset.mem_Iic]
    by_cases hkj : k = j
    · subst hkj
      have hnot : ¬(⟨k.val + 1, hj⟩ : Fin n) ≤ k := by simp [Fin.le_def]
      simp [hnot]
    · have hiff : j ≤ k ↔ (⟨j.val + 1, hj⟩ : Fin n) ≤ k := by
        simp only [Fin.le_def]; have : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h); omega
      simp [hkj, hiff]
  · rw [simpleCoroot_of_not_lt n K hj, fundWeight, LinearMap.sum_apply]
    simp only [eps_cartanGenDiag, Finset.sum_ite_eq, Finset.mem_Iic]
    have hiff : j ≤ k ↔ k = j := by
      have hk := k.isLt; simp only [Fin.le_def, Fin.ext_iff]; omega
    simp [hiff]

omit [CharZero K] in
/-- Every weight expands uniquely in the fundamental weights via its values on simple coroots. -/
theorem dual_eq_sum_fundWeight (lam : Dual K (diagCartan n K)) :
    lam = ∑ i : Fin n, lam (simpleCoroot n K i) • fundWeight n K i := by
  have hcoroot (j : Fin n) :
      lam (simpleCoroot n K j) =
        (∑ i : Fin n, lam (simpleCoroot n K i) • fundWeight n K i) (simpleCoroot n K j) := by
    simp [LinearMap.sum_apply]
  refine dual_ext_cartanGenDiag n K fun j ↦ ?_
  suffices ∀ m : ℕ, ∀ (a : Fin n), n - a.val = m →
      lam (cartanGenDiag n K a) =
        (∑ i : Fin n, lam (simpleCoroot n K i) • fundWeight n K i) (cartanGenDiag n K a) from
    this (n - j.val) j rfl
  intro m
  induction m with
  | zero => intro a ha; omega
  | succ m ih =>
    intro a ha
    by_cases hlt : a.val + 1 < n
    · have hnext := ih ⟨a.val + 1, hlt⟩ (by simp; omega)
      have hdiff := hcoroot a
      rw [simpleCoroot_of_lt n K hlt, map_sub, map_sub] at hdiff
      linear_combination hdiff + hnext
    · have hlast := hcoroot a; rwa [simpleCoroot_of_not_lt n K hlt] at hlast

/-- The `i`-th simple root as an index in `(diagCartan n K).root`. -/
noncomputable def simpleRootIdx (i : Fin n) : (diagCartan n K).root :=
  if h : i.val + 1 < n then
    ⟨diffWeight n K (show i ≠ ⟨i.val + 1, h⟩ by simp [Fin.ext_iff]),
      by simpa [LieSubalgebra.root] using
        diffWeight_isNonZero n K (show i ≠ ⟨i.val + 1, h⟩ by simp [Fin.ext_iff])⟩
  else
    ⟨posSumWeight n K i i, by simpa [LieSubalgebra.root] using posSumWeight_isNonZero n K i i⟩

theorem rootSystem_root_simpleRootIdx (i : Fin n) :
    (IsKilling.rootSystem (diagCartan n K)).root (simpleRootIdx n K i) = simpleRoot n K i := by
  unfold simpleRootIdx simpleRoot
  split_ifs with h
  · simp
  · ext x; simp [two_mul]

theorem rootSystem_coroot_simpleRootIdx (i : Fin n) :
    (IsKilling.rootSystem (diagCartan n K)).coroot (simpleRootIdx n K i) = simpleCoroot n K i := by
  unfold simpleRootIdx simpleCoroot
  split_ifs with h
  · simpa using coroot_diffWeight n K (show i ≠ ⟨i.val + 1, h⟩ by simp [Fin.ext_iff])
  · simpa using coroot_posSumWeight_self n K i

theorem simpleRootIdx_injective : Function.Injective (simpleRootIdx n K) := by
  intro i j hij
  have h := congrArg (fun α ↦ fundWeight n K i
    ((IsKilling.rootSystem (diagCartan n K)).coroot α)) hij
  rw [rootSystem_coroot_simpleRootIdx, rootSystem_coroot_simpleRootIdx] at h
  simp only [fundWeight_simpleCoroot, ↓reduceIte] at h
  by_contra hne; simp [hne] at h

private noncomputable def simpleRootSupport : Finset (diagCartan n K).root :=
  TauCeti.simpleSupport (simpleRootIdx_injective n K)

private theorem simpleRootIdx_mem_support (i : Fin n) :
    simpleRootIdx n K i ∈ (simpleRootSupport n K : Set (diagCartan n K).root) := by
  simp [simpleRootSupport]

/-- `simpleRoot n K` is linearly independent over `K`. -/
theorem linearIndependent_simpleRoot : LinearIndependent K (simpleRoot n K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hsum : (∑ i : Fin n, c i • simpleRoot n K i) (∑ j ∈ Finset.Iic k, cartanGenDiag n K j) =
      0 := by rw [hc]; simp
  have hval (i : Fin n) :
      simpleRoot n K i (∑ j ∈ Finset.Iic k, cartanGenDiag n K j) =
        if i = k then (if k.val + 1 < n then 1 else 2) else 0 := by
    by_cases hlt : i.val + 1 < n
    · rw [simpleRoot_of_lt n K hlt, map_sum]
      simp only [LinearMap.sub_apply, eps_cartanGenDiag, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_Iic]
      by_cases hik : i = k
      · subst hik
        have hnot : ¬(⟨i.val + 1, hlt⟩ : Fin n) ≤ i := by simp [Fin.le_def]
        simp [hlt, hnot]
      · have hiff : i ≤ k ↔ (⟨i.val + 1, hlt⟩ : Fin n) ≤ k := by
          simp only [Fin.le_def]; have : i.val ≠ k.val := fun h ↦ hik (Fin.ext h); omega
        simp [hik, hiff]
    · rw [simpleRoot_of_not_lt n K hlt, map_sum]
      simp only [LinearMap.smul_apply, eps_cartanGenDiag, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_Iic]
      by_cases hik : i = k
      · subst hik; simp [hlt]
      · have hnot : ¬i ≤ k := by
          have hk := k.isLt; simp only [Fin.le_def]
          have : i.val ≠ k.val := fun h ↦ hik (Fin.ext h); omega
        simp [hik, hnot]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hval, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  split_ifs at hsum
  · simpa using hsum
  · exact (mul_eq_zero.mp hsum).resolve_right two_ne_zero

omit [CharZero K] in
/-- `simpleCoroot n K` is linearly independent over `K`. -/
theorem linearIndependent_simpleCoroot : LinearIndependent K (simpleCoroot n K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fundWeight n K i) hc
  simpa [map_sum] using this

private theorem eps_sub_mem_closure {a b : Fin n} (hab : a ≤ b) :
    eps n K a - eps n K b ∈ AddSubmonoid.closure
      ((IsKilling.rootSystem (diagCartan n K)).root ''
        (simpleRootSupport n K : Set (diagCartan n K).root)) := by
  refine TauCeti.sub_mem_of_consecutive_sub_mem_fin (eps n K) (fun x y hxy ↦ ?_) hab
  have hx : x.val + 1 < n := hxy ▸ y.isLt
  have hy : (⟨x.val + 1, hx⟩ : Fin n) = y := Fin.ext hxy; subst hy
  refine AddSubmonoid.subset_closure ⟨simpleRootIdx n K x, simpleRootIdx_mem_support n K x, ?_⟩
  rw [rootSystem_root_simpleRootIdx, simpleRoot_of_lt n K hx]

private theorem eps_add_mem_closure (a b : Fin n) :
    eps n K a + eps n K b ∈ AddSubmonoid.closure
      ((IsKilling.rootSystem (diagCartan n K)).root ''
        (simpleRootSupport n K : Set (diagCartan n K).root)) := by
  refine TauCeti.add_mem_of_consecutive_sub_mem_fin (eps n K)
    (fun _ _ hxy ↦ eps_sub_mem_closure n K (Fin.le_def.mpr (by omega))) (fun c hc ↦ ?_) a b
  refine AddSubmonoid.subset_closure ⟨simpleRootIdx n K c, simpleRootIdx_mem_support n K c, ?_⟩
  rw [rootSystem_root_simpleRootIdx, simpleRoot_of_not_lt n K (by omega), two_smul]

private theorem cartanGenDiag_sub_mem_closure {a b : Fin n} (hab : a ≤ b) :
    cartanGenDiag n K a - cartanGenDiag n K b ∈ AddSubmonoid.closure
      ((IsKilling.rootSystem (diagCartan n K)).coroot ''
        (simpleRootSupport n K : Set (diagCartan n K).root)) := by
  refine TauCeti.sub_mem_of_consecutive_sub_mem_fin (cartanGenDiag n K) (fun x y hxy ↦ ?_) hab
  have hx : x.val + 1 < n := hxy ▸ y.isLt
  have hy : (⟨x.val + 1, hx⟩ : Fin n) = y := Fin.ext hxy; subst hy
  refine AddSubmonoid.subset_closure ⟨simpleRootIdx n K x, simpleRootIdx_mem_support n K x, ?_⟩
  rw [rootSystem_coroot_simpleRootIdx, simpleCoroot_of_lt n K hx]

private theorem cartanGenDiag_mem_closure (a : Fin n) :
    cartanGenDiag n K a ∈ AddSubmonoid.closure
      ((IsKilling.rootSystem (diagCartan n K)).coroot ''
        (simpleRootSupport n K : Set (diagCartan n K).root)) := by
  let c : Fin n := ⟨n - 1, by have := a.isLt; omega⟩
  have hc : cartanGenDiag n K c ∈ AddSubmonoid.closure
      ((IsKilling.rootSystem (diagCartan n K)).coroot ''
        (simpleRootSupport n K : Set (diagCartan n K).root)) := by
    refine AddSubmonoid.subset_closure ⟨simpleRootIdx n K c, simpleRootIdx_mem_support n K c, ?_⟩
    rw [rootSystem_coroot_simpleRootIdx, simpleCoroot_of_not_lt n K (by simp [c]; omega)]
  rw [← sub_add_cancel (cartanGenDiag n K a) (cartanGenDiag n K c)]
  exact AddSubmonoid.add_mem _
    (cartanGenDiag_sub_mem_closure n K (Fin.le_def.mpr (by simp [c]; omega))) hc

private theorem root_mem_closure_or_neg (α : (diagCartan n K).root) :
    (IsKilling.rootSystem (diagCartan n K)).root α ∈ AddSubmonoid.closure
        ((IsKilling.rootSystem (diagCartan n K)).root '' (simpleRootSupport n K : Set _)) ∨
      -(IsKilling.rootSystem (diagCartan n K)).root α ∈ AddSubmonoid.closure
        ((IsKilling.rootSystem (diagCartan n K)).root '' (simpleRootSupport n K : Set _)) := by
  rcases root_eq_diff_or_posSum_or_negSum n K α with
    ⟨i, j, hij, hα⟩ | ⟨i, j, hα⟩ | ⟨i, j, hα⟩
  · rw [IsKilling.rootSystem_root_apply, hα]
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl (eps_sub_mem_closure n K h.le)
    · exact .inr (by rw [neg_sub]; exact eps_sub_mem_closure n K h.le)
  · rw [IsKilling.rootSystem_root_apply, hα]; exact .inl (eps_add_mem_closure n K i j)
  · rw [IsKilling.rootSystem_root_apply, hα, neg_neg]; exact .inr (eps_add_mem_closure n K i j)

private theorem coroot_mem_closure_or_neg (α : (diagCartan n K).root) :
    (IsKilling.rootSystem (diagCartan n K)).coroot α ∈ AddSubmonoid.closure
        ((IsKilling.rootSystem (diagCartan n K)).coroot '' (simpleRootSupport n K : Set _)) ∨
      -(IsKilling.rootSystem (diagCartan n K)).coroot α ∈ AddSubmonoid.closure
        ((IsKilling.rootSystem (diagCartan n K)).coroot '' (simpleRootSupport n K : Set _)) := by
  rcases root_eq_diff_or_posSum_or_negSum n K α with
    ⟨i, j, hij, hα⟩ | ⟨i, j, hα⟩ | ⟨i, j, hα⟩
  · have hw : α.val = diffWeight n K hij := Weight.ext fun h ↦ by
      change (α.val : Dual K (diagCartan n K)) h = (eps n K i - eps n K j) h; rw [hα]
    rw [IsKilling.rootSystem_coroot_apply, hw, coroot_diffWeight]
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl (cartanGenDiag_sub_mem_closure n K h.le)
    · exact .inr (by rw [neg_sub]; exact cartanGenDiag_sub_mem_closure n K h.le)
  · have hw : α.val = posSumWeight n K i j := Weight.ext fun h ↦ by
      change (α.val : Dual K (diagCartan n K)) h = (eps n K i + eps n K j) h; rw [hα]
    rw [IsKilling.rootSystem_coroot_apply, hw]
    by_cases hij : i = j
    · subst hij; rw [coroot_posSumWeight_self]; exact .inl (cartanGenDiag_mem_closure n K i)
    · rw [coroot_posSumWeight_of_ne n K hij]
      exact .inl (AddSubmonoid.add_mem _ (cartanGenDiag_mem_closure n K i)
        (cartanGenDiag_mem_closure n K j))
  · have hw : α.val = negSumWeight n K i j := Weight.ext fun h ↦ by
      change (α.val : Dual K (diagCartan n K)) h = (-(eps n K i + eps n K j)) h; rw [hα]
    have hcor : (IsKilling.rootSystem (diagCartan n K)).coroot α =
        IsKilling.coroot (negSumWeight n K i j) := by
      rw [IsKilling.rootSystem_coroot_apply, hw]
    by_cases hij : i = j
    · subst hij
      have hneg : -(IsKilling.rootSystem (diagCartan n K)).coroot α = cartanGenDiag n K i := by
        rw [hcor, coroot_negSumWeight_self, neg_neg]
      exact .inr (hneg.symm ▸ cartanGenDiag_mem_closure n K i)
    · have hneg : -(IsKilling.rootSystem (diagCartan n K)).coroot α =
          cartanGenDiag n K i + cartanGenDiag n K j := by
        rw [hcor, coroot_negSumWeight_of_ne n K hij, neg_neg]
      exact .inr (hneg.symm ▸ AddSubmonoid.add_mem _ (cartanGenDiag_mem_closure n K i)
        (cartanGenDiag_mem_closure n K j))

/-- The canonical Bourbaki base of `LieAlgebra.IsKilling.rootSystem (diagCartan n K)`. -/
noncomputable def spBase : (IsKilling.rootSystem (diagCartan n K)).Base where
  support := simpleRootSupport n K
  linearIndepOn_root := TauCeti.linearIndepOn_simpleSupport (simpleRootIdx_injective n K) _ <| by
    have hcomp :
        (IsKilling.rootSystem (diagCartan n K)).root ∘ simpleRootIdx n K = simpleRoot n K :=
      funext (rootSystem_root_simpleRootIdx n K)
    rw [hcomp]; exact linearIndependent_simpleRoot n K
  linearIndepOn_coroot :=
    TauCeti.linearIndepOn_simpleSupport (simpleRootIdx_injective n K) _ <| by
      have hcomp :
          (IsKilling.rootSystem (diagCartan n K)).coroot ∘ simpleRootIdx n K = simpleCoroot n K :=
        funext (rootSystem_coroot_simpleRootIdx n K)
      rw [hcomp]; exact linearIndependent_simpleCoroot n K
  root_mem_or_neg_mem := root_mem_closure_or_neg n K
  coroot_mem_or_neg_mem := coroot_mem_closure_or_neg n K

theorem mem_spBase_support_iff {α : (diagCartan n K).root} :
    α ∈ (spBase n K).support ↔ ∃ i : Fin n, α = simpleRootIdx n K i := by
  change α ∈ TauCeti.simpleSupport (simpleRootIdx_injective n K) ↔ _
  simp [TauCeti.mem_simpleSupport, eq_comm]

theorem simpleRootIdx_mem_spBase_support (i : Fin n) :
    simpleRootIdx n K i ∈ (spBase n K).support := (mem_spBase_support_iff n K).mpr ⟨i, rfl⟩

/-! ### Positive and negative roots of `spBase n K` -/

private theorem eps_sub_mem_posRootCone {a b : Fin n} (hab : a ≤ b) :
    eps n K a - eps n K b ∈
      TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
  refine TauCeti.sub_mem_of_consecutive_sub_mem_fin (eps n K) (fun x y hxy ↦ ?_) hab
  have hx : x.val + 1 < n := hxy ▸ y.isLt
  have hy : (⟨x.val + 1, hx⟩ : Fin n) = y := Fin.ext hxy; subst hy
  have hmem := TauCeti.root_mem_posRootCone_of_mem_posRoots (IsKilling.rootSystem (diagCartan n K))
    (spBase n K) (TauCeti.support_subset_posRoots _ _ (simpleRootIdx_mem_spBase_support n K x))
  rwa [rootSystem_root_simpleRootIdx, simpleRoot_of_lt n K hx] at hmem

private theorem eps_add_mem_posRootCone (a b : Fin n) :
    eps n K a + eps n K b ∈
      TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
  refine TauCeti.add_mem_of_consecutive_sub_mem_fin (eps n K)
    (fun _ _ hxy ↦ eps_sub_mem_posRootCone n K (Fin.le_def.mpr (by omega))) (fun c hc ↦ ?_) a b
  have hmem := TauCeti.root_mem_posRootCone_of_mem_posRoots (IsKilling.rootSystem (diagCartan n K))
    (spBase n K) (TauCeti.support_subset_posRoots _ _ (simpleRootIdx_mem_spBase_support n K c))
  rwa [rootSystem_root_simpleRootIdx, simpleRoot_of_not_lt n K (by omega), two_smul] at hmem

private theorem neg_notMem_posRootCone_spBase {v : Dual K (diagCartan n K)}
    (hv : v ∈ TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K))
    (hv0 : v ≠ 0) :
    -v ∉ TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := fun hneg ↦
  hv0 ((TauCeti.isPointed_posRootCone _ _).eq_zero_of_mem_of_neg_mem hv hneg)

/-- Exact description of the positive roots of `spBase n K`:
precisely `εᵢ - εⱼ` (`i < j`) and `εᵢ + εⱼ` (`i ≤ j`). -/
theorem mem_posRoots_spBase_iff (α : (diagCartan n K).root) :
    α ∈ TauCeti.posRoots (IsKilling.rootSystem (diagCartan n K)) (spBase n K) ↔
      (∃ i j : Fin n, i < j ∧ (α.val : Dual K (diagCartan n K)) = eps n K i - eps n K j) ∨
      (∃ i j : Fin n, i ≤ j ∧ (α.val : Dual K (diagCartan n K)) = eps n K i + eps n K j) := by
  rw [TauCeti.mem_posRoots_iff_root_mem_posRootCone]
  constructor
  · intro hpos
    rcases root_eq_diff_or_posSum_or_negSum n K α with
      ⟨i, j, hij, hα⟩ | ⟨i, j, hα⟩ | ⟨i, j, hα⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact .inl ⟨i, j, hlt, hα⟩
      · exact absurd (by simpa [hα, neg_sub] using hpos)
          (neg_notMem_posRootCone_spBase n K (eps_sub_mem_posRootCone n K hgt.le)
            (eps_sub_ne_zero n K hgt.ne))
    · rcases le_total i j with hij | hji
      · exact .inr ⟨i, j, hij, hα⟩
      · exact .inr ⟨j, i, hji, by rw [hα, add_comm]⟩
    · exact absurd (by simpa [hα] using hpos)
        (neg_notMem_posRootCone_spBase n K (eps_add_mem_posRootCone n K i j)
          (eps_add_ne_zero n K i j))
  · rintro (⟨i, j, hlt, hα⟩ | ⟨i, j, _, hα⟩)
    · rw [IsKilling.rootSystem_root_apply, hα]; exact eps_sub_mem_posRootCone n K hlt.le
    · rw [IsKilling.rootSystem_root_apply, hα]; exact eps_add_mem_posRootCone n K i j

/-- Exact description of the negative roots of `spBase n K`:
precisely `εⱼ - εᵢ` (`i < j`) and `-(εᵢ + εⱼ)` (`i ≤ j`). -/
theorem mem_negRoots_spBase_iff (α : (diagCartan n K).root) :
    α ∈ TauCeti.negRoots (IsKilling.rootSystem (diagCartan n K)) (spBase n K) ↔
      (∃ i j : Fin n, i < j ∧ (α.val : Dual K (diagCartan n K)) = eps n K j - eps n K i) ∨
      (∃ i j : Fin n, i ≤ j ∧ (α.val : Dual K (diagCartan n K)) = -(eps n K i + eps n K j)) := by
  rw [TauCeti.mem_negRoots, ← TauCeti.mem_posRoots, mem_posRoots_spBase_iff]
  have hcone_of_pos :
      ((∃ i j : Fin n, i < j ∧ (α.val : Dual K (diagCartan n K)) = eps n K i - eps n K j) ∨
       (∃ i j : Fin n, i ≤ j ∧ (α.val : Dual K (diagCartan n K)) = eps n K i + eps n K j)) →
      (α.val : Dual K (diagCartan n K)) ∈
        TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
    rintro (⟨a, b, hab, h⟩ | ⟨a, b, _, h⟩)
    · rw [h]; exact eps_sub_mem_posRootCone n K hab.le
    · rw [h]; exact eps_add_mem_posRootCone n K a b
  constructor
  · intro hnotpos
    rcases root_eq_diff_or_posSum_or_negSum n K α with
      ⟨i, j, hij, hα⟩ | ⟨i, j, hα⟩ | ⟨i, j, hα⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact absurd (.inl ⟨i, j, hlt, hα⟩) hnotpos
      · exact .inl ⟨j, i, hgt, hα⟩
    · rcases le_total i j with hij | hji
      · exact absurd (.inr ⟨i, j, hij, hα⟩) hnotpos
      · exact absurd (.inr ⟨j, i, hji, by rw [hα, add_comm]⟩) hnotpos
    · rcases le_total i j with hij | hji
      · exact .inr ⟨i, j, hij, hα⟩
      · exact .inr ⟨j, i, hji, by rw [hα, add_comm]⟩
  · rintro (⟨i, j, hlt, hα⟩ | ⟨i, j, _, hα⟩) hpos
    · exact neg_notMem_posRootCone_spBase n K (eps_sub_mem_posRootCone n K hlt.le)
        (eps_sub_ne_zero n K hlt.ne) (by rw [neg_sub, ← hα]; exact hcone_of_pos hpos)
    · exact neg_notMem_posRootCone_spBase n K (eps_add_mem_posRootCone n K i j)
        (eps_add_ne_zero n K i j) (hα ▸ hcone_of_pos hpos)

/-! ### Dominant integral weights -/

/-- Dominant integrality relative to `spBase n K` is equivalent to taking natural-number values on
the explicit simple coroots `simpleCoroot n K i`. -/
theorem isDominantIntegral_spBase_iff (lam : Dual K (diagCartan n K)) :
    TauCeti.IsDominantIntegral (spBase n K) lam ↔
      ∀ i : Fin n, ∃ m : ℕ, lam (simpleCoroot n K i) = (m : K) := by
  rw [TauCeti.isDominantIntegral_iff]
  constructor
  · intro h i
    have hi := h (simpleRootIdx n K i) (simpleRootIdx_mem_spBase_support n K i)
    rwa [rootSystem_coroot_simpleRootIdx] at hi
  · intro h α hα
    obtain ⟨i, rfl⟩ := (mem_spBase_support_iff n K).mp hα
    rw [rootSystem_coroot_simpleRootIdx]
    exact h i

/-- Dominant integrality relative to `spBase n K` is equivalent to being a nonnegative integer
linear combination of the fundamental weights `fundWeight n K i`. -/
theorem isDominantIntegral_spBase_iff_exists_sum_fundWeight (lam : Dual K (diagCartan n K)) :
    TauCeti.IsDominantIntegral (spBase n K) lam ↔
      ∃ a : Fin n → ℕ, lam = ∑ i : Fin n, (a i : K) • fundWeight n K i := by
  rw [isDominantIntegral_spBase_iff]
  constructor
  · intro h; choose a ha using h
    refine ⟨a, ?_⟩
    conv_lhs => rw [dual_eq_sum_fundWeight n K lam]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, by simp [LinearMap.sum_apply]⟩

/-! ### Height functional -/

/-- The Cartan element `h_ht = ∑ i, ((2n - 2i - 1)/2) hᵢ ∈ diagCartan n K`. -/
noncomputable def cartanHeightElem : diagCartan n K :=
  ∑ i : Fin n, ((((2 * (n : ℤ) - 2 * (i.val : ℤ) - 1 : ℤ) : K) / 2)) • cartanGenDiag n K i

/-- The explicit height functional `spHeight n K : (diagCartan n K)* →ₗ[K] K`, defined by
evaluation at `cartanHeightElem n K`. -/
noncomputable def spHeight : Dual K (diagCartan n K) →ₗ[K] K :=
  LinearMap.applyₗ (cartanHeightElem n K)

omit [CharZero K] in
theorem spHeight_apply (lam : Dual K (diagCartan n K)) :
    spHeight n K lam = lam (cartanHeightElem n K) := (rfl)

omit [CharZero K] in
@[simp] theorem spHeight_eps (i : Fin n) :
    spHeight n K (eps n K i) = (((2 * (n : ℤ) - 2 * (i.val : ℤ) - 1 : ℤ) : K) / 2) := by
  simp [spHeight_apply, cartanHeightElem, map_sum]

/-- Every simple root has height `1`. -/
@[simp] theorem spHeight_simpleRoot (i : Fin n) : spHeight n K (simpleRoot n K i) = 1 := by
  unfold simpleRoot
  split_ifs with h
  · rw [map_sub, spHeight_eps, spHeight_eps]; push_cast; ring
  · rw [map_smul, spHeight_eps, smul_eq_mul]
    have hi : i.val + 1 = n := by have := i.isLt; omega
    have hcast : (n : K) = (i.val : K) + 1 := by exact_mod_cast hi.symm
    push_cast; rw [hcast]; ring

/-- Height of a difference weight `εᵢ - εⱼ` equals `j - i`. -/
@[simp] theorem spHeight_eps_sub (i j : Fin n) :
    spHeight n K (eps n K i - eps n K j) = (j.val : K) - (i.val : K) := by
  rw [map_sub, spHeight_eps, spHeight_eps]; push_cast; ring

/-- Height of a sum weight `εᵢ + εⱼ` equals `2n - (i + j) - 1`. -/
@[simp] theorem spHeight_eps_add (i j : Fin n) :
    spHeight n K (eps n K i + eps n K j) =
      ((2 * (n : ℤ) - ((i.val : ℤ) + (j.val : ℤ)) - 1 : ℤ) : K) := by
  rw [map_add, spHeight_eps, spHeight_eps]; push_cast; ring

/-- Height of a long root `2 • εᵢ` equals `2(n - i) - 1`. -/
theorem spHeight_two_smul_eps (i : Fin n) :
    spHeight n K ((2 : K) • eps n K i) = ((2 * ((n : ℤ) - (i.val : ℤ)) - 1 : ℤ) : K) := by
  rw [map_smul, spHeight_eps, smul_eq_mul]; push_cast; ring

/-- `spHeight n K` agrees with TauCeti's canonical `heightLinearMap` for `spBase n K`. -/
theorem spHeight_eq_heightLinearMap :
    spHeight n K =
      TauCeti.heightLinearMap (IsKilling.rootSystem (diagCartan n K)) (spBase n K) := by
  refine (spBase n K).toWeightBasis.ext fun α ↦ ?_
  rw [RootPairing.Base.toWeightBasis_apply, TauCeti.heightLinearMap_simpleRoot]
  obtain ⟨i, hi⟩ := (mem_spBase_support_iff n K).mp α.property
  rw [hi, rootSystem_root_simpleRootIdx, spHeight_simpleRoot]

/-- On the positive root cone `Q⁺`, `spHeight n K` takes natural-number values, vanishing only at
zero. -/
theorem exists_nat_spHeight_of_mem_posRootCone {ν : Dual K (diagCartan n K)}
    (hν : ν ∈ TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n K)) (spBase n K)) :
    ∃ m : ℕ, spHeight n K ν = (m : K) ∧ (m = 0 ↔ ν = 0) := by
  rw [spHeight_eq_heightLinearMap]
  obtain ⟨m, hm⟩ := TauCeti.exists_natCast_eq_heightLinearMap_of_mem_posRootCone
    (IsKilling.rootSystem (diagCartan n K)) (spBase n K) hν
  refine ⟨m, hm, fun hm0 ↦ ?_, ?_⟩
  · exact TauCeti.eq_zero_of_mem_posRootCone_of_heightLinearMap_eq_zero _ _ hν
      (by rw [hm, hm0, Nat.cast_zero])
  · rintro rfl; rw [map_zero] at hm; exact_mod_cast hm.symm

end Field

end LieAlgebra.Symplectic
