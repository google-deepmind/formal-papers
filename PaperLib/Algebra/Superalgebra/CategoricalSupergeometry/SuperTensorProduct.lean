module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.Hom

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Koszul Super-Tensor Products, Purely Even Morphism Bridges, and Odd Coordinate Lifts

This module constructs the Koszul super-tensor product `A \hat{⊗}_R B` of `ZMod 2`-graded
`R`-algebras on the underlying `R`-module `A ⊗[R] B`, proves its associative unital graded
`R`-algebra structure, Koszul supercommutativity, universal graded lifting property, and explicit
anticommutation / non-commutativity witnesses on `ExteriorAlgebra R R`, and establishes the
algebraic homomorphism bridges for purely even superalgebras, reduced body quotients, and finite
exterior odd coordinate tuples under standard Lean axioms.

## Main definitions

* `PaperLib.Superalgebra.SuperTensorProduct`, `PaperLib.Superalgebra.SuperTensorProduct.tmul`,
  `PaperLib.Superalgebra.SuperTensorProduct.toTensorEquiv`,
  `PaperLib.Superalgebra.SuperTensorProduct.toTensorLinearEquiv`,
  `PaperLib.Superalgebra.SuperTensorProduct.mulBilin`,
  `PaperLib.Superalgebra.SuperTensorProduct.projTensor`,
  `PaperLib.Superalgebra.SuperTensorProduct.grading`,
  `PaperLib.Superalgebra.SuperTensorProduct.projGrading`,
  `PaperLib.Superalgebra.SuperTensorProduct.instRing`,
  `PaperLib.Superalgebra.SuperTensorProduct.instAlgebra`,
  `PaperLib.Superalgebra.SuperTensorProduct.instDecomposition`,
  `PaperLib.Superalgebra.SuperTensorProduct.instGradedAlgebra`,
  `PaperLib.Superalgebra.SuperTensorProduct.instIsSuperCommutative`: Koszul super-tensor product
  and its internal `ZMod 2`-grading.
* `PaperLib.Superalgebra.SuperTensorProduct.inl`,
  `PaperLib.Superalgebra.SuperTensorProduct.inr`,
  `PaperLib.Superalgebra.SuperTensorProduct.liftLinear`,
  `PaperLib.Superalgebra.SuperTensorProduct.lift`: canonical factor inclusions and universal
  lifting homomorphism.
* `PaperLib.Superalgebra.purelyEvenGradedAlgHom`,
  `PaperLib.Superalgebra.algHomToEvenOfPurelyEven`,
  `PaperLib.Superalgebra.gradedAlgHomOfEven`,
  `PaperLib.Superalgebra.gradedAlgHomOfBodyQuotient`,
  `PaperLib.Superalgebra.bodyQuotientAlgHomOfPurelyEven`: purely even and reduced body quotient
  morphism bridges.
* `PaperLib.Superalgebra.stdBasis`, `PaperLib.Superalgebra.exteriorPiEval`,
  `PaperLib.Superalgebra.exteriorPiLift`,
  `PaperLib.Superalgebra.exteriorPiGradedAlgHomEquiv`: exterior odd coordinate universal property.

## Main results

* `PaperLib.Superalgebra.SuperTensorProduct.inductionOn`,
  `PaperLib.Superalgebra.SuperTensorProduct.mulBilin_tmul`,
  `PaperLib.Superalgebra.SuperTensorProduct.mulBilin_assoc`,
  `PaperLib.Superalgebra.SuperTensorProduct.tmul_mul_tmul_of_mem`,
  `PaperLib.Superalgebra.SuperTensorProduct.tmul_mem_grading`,
  `PaperLib.Superalgebra.SuperTensorProduct.mul_mem_grading`: Koszul multiplication and grading
  compatibility laws.
* `PaperLib.Superalgebra.SuperTensorProduct.lift_tmul`,
  `PaperLib.Superalgebra.SuperTensorProduct.lift_comp_inl`,
  `PaperLib.Superalgebra.SuperTensorProduct.lift_comp_inr`,
  `PaperLib.Superalgebra.SuperTensorProduct.hom_ext`: universal coproduct factorization and
  extensionality for supercommutative targets.
* `PaperLib.Superalgebra.SuperTensorProduct.inl_dualGrassmannGen_mul_inr_eq_neg`,
  `PaperLib.Superalgebra.SuperTensorProduct.inl_dualGrassmannGen_mul_inr_ne`,
  `PaperLib.Superalgebra.SuperTensorProduct.exists_mul_ne_mul_rat`: explicit Koszul
  anticommutation and non-commutativity witnesses on `ExteriorAlgebra R R`.

## Implementation notes

- overview of Koszul graded tensor products of
  superalgebras.
- `PaperLib.Superalgebra.SuperTensorProduct`,
  `PaperLib.Superalgebra.SuperTensorProduct.tmul`,
  `PaperLib.Superalgebra.SuperTensorProduct.toTensorEquiv`,
  `PaperLib.Superalgebra.SuperTensorProduct.toTensorLinearEquiv`,
  `PaperLib.Superalgebra.SuperTensorProduct.inductionOn`,
  `PaperLib.Superalgebra.SuperTensorProduct.mulBilin`,
  `PaperLib.Superalgebra.SuperTensorProduct.projTensor`,
  `PaperLib.Superalgebra.SuperTensorProduct.grading`,
  `PaperLib.Superalgebra.SuperTensorProduct.projGrading`,
  `PaperLib.Superalgebra.SuperTensorProduct.inl`,
  `PaperLib.Superalgebra.SuperTensorProduct.inr`,
  `PaperLib.Superalgebra.SuperTensorProduct.liftLinear`.
-
  - part (1): `PaperLib.Superalgebra.SuperTensorProduct.mulBilin_tmul_of_mem`,
    `PaperLib.Superalgebra.SuperTensorProduct.mulBilin_assoc`,
    `PaperLib.Superalgebra.SuperTensorProduct.instRing`,
    `PaperLib.Superalgebra.SuperTensorProduct.instAlgebra`,
    `PaperLib.Superalgebra.SuperTensorProduct.tmul_mul_tmul_of_mem`,
    `PaperLib.Superalgebra.SuperTensorProduct.tmul_one_mul_one_tmul`,
    `PaperLib.Superalgebra.SuperTensorProduct.instDecomposition`,
    `PaperLib.Superalgebra.SuperTensorProduct.instGradedAlgebra`,
    `PaperLib.Superalgebra.SuperTensorProduct.tmul_mem_grading`,
    `PaperLib.Superalgebra.SuperTensorProduct.mul_mem_grading`.
  - part (2): `PaperLib.Superalgebra.SuperTensorProduct.instIsSuperCommutative`,
    `PaperLib.Superalgebra.SuperTensorProduct.lift`,
    `PaperLib.Superalgebra.SuperTensorProduct.hom_ext`.
  - part (3): `PaperLib.Superalgebra.SuperTensorProduct.inl_dualGrassmannGen_mul_inr_eq_neg`,
    `PaperLib.Superalgebra.SuperTensorProduct.inl_dualGrassmannGen_mul_inr_ne`,
    `PaperLib.Superalgebra.SuperTensorProduct.exists_mul_ne_mul_rat`.
-
  - part (1): `PaperLib.Superalgebra.purelyEvenGradedAlgHom`,
    `PaperLib.Superalgebra.algHomToEvenOfPurelyEven`,
    `PaperLib.Superalgebra.gradedAlgHomOfEven`,
    `PaperLib.Superalgebra.gradedAlgHomOfBodyQuotient`,
    `PaperLib.Superalgebra.bodyQuotientAlgHomOfPurelyEven`.
  - part (2): `PaperLib.Superalgebra.stdBasis`,
    `PaperLib.Superalgebra.exteriorPiEval`,
    `PaperLib.Superalgebra.exteriorPiLift`,
    `PaperLib.Superalgebra.exteriorPiGradedAlgHomEquiv`.

## References

* V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lect. Notes
  Math. **11**, Amer. Math. Soc., Providence, RI, 2004, `doi:10.1090/cln/011`.
* C. Carmeli, L. Caston, and R. Fioresi, *Mathematical Foundations of Supersymmetry*, EMS Ser.
  Lect. Math., EMS Press, 2011, `doi:10.4171/097`.
* F. A. Berezin, *Introduction to Superanalysis*, Math. Phys. Appl. Math. **9**, D. Reidel,
  Dordrecht, 1987, `doi:10.1007/978-94-017-1963-6`.
* D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Math. Surveys (1980),
  `doi:10.1070/rm1980v035n01abeh001545`.
* M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Math., Springer, Berlin,
  1979, `doi:10.1007/bfb0070929`.
* Diego Arcis, Camilo González, Sebastián Márquez, *On the Hopf Algebra of Noncommutative
  Symmetric Functions in Superspace*, arXiv:2205.11813 (2022) (source licensed under CC BY 4.0).

## Tags

superalgebra, Koszul tensor product, ZMod 2-grading, supercommutative algebra, exterior algebra
-/

public section

open TensorProduct

namespace PaperLib
open _root_.Superalgebra

namespace Superalgebra

/-! ### Koszul super-tensor product of `ZMod 2`-graded `R`-algebras -/

/-- The Koszul super-tensor product `A \hat{⊗}_R B` on the underlying `R`-module `A ⊗[R] B`. -/
@[ext]
structure SuperTensorProduct (R : Type*) {A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) where
  /-- The underlying untwisted `R`-module tensor in `A ⊗[R] B`. -/
  toTensor : A ⊗[R] B

namespace SuperTensorProduct

section ModuleStructure
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}

/-- Pure tensor `a \hat{⊗} b` in `SuperTensorProduct R 𝒜 ℬ`. -/
@[expose]
def tmul (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) (a : A) (b : B) :
    SuperTensorProduct R 𝒜 ℬ := ⟨a ⊗ₜ[R] b⟩

/-- Definitional unfolding of `tmul 𝒜 ℬ a b`. -/
theorem tmul_def (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) (a : A) (b : B) :
    tmul 𝒜 ℬ a b = ⟨a ⊗ₜ[R] b⟩ := rfl

/-- Underlying tensor of `tmul 𝒜 ℬ a b` is `a ⊗ₜ[R] b`. -/
@[simp, grind =] theorem toTensor_tmul (a : A) (b : B) : (tmul 𝒜 ℬ a b).toTensor = a ⊗ₜ[R] b := rfl

/-- Underlying bijection between `SuperTensorProduct R 𝒜 ℬ` and `A ⊗[R] B`. -/
@[expose]
def toTensorEquiv (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) :
    SuperTensorProduct R 𝒜 ℬ ≃ A ⊗[R] B :=
  ⟨toTensor, fun x ↦ ⟨x⟩, fun x ↦ by cases x; rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `toTensorEquiv 𝒜 ℬ` is `toTensor`. -/
@[simp, grind =] theorem toTensorEquiv_apply (x : SuperTensorProduct R 𝒜 ℬ) :
    toTensorEquiv 𝒜 ℬ x = x.toTensor := rfl

/-- Inverse evaluation of `toTensorEquiv 𝒜 ℬ` wraps a tensor in `SuperTensorProduct.mk`. -/
@[simp, grind =] theorem toTensorEquiv_symm_apply (t : A ⊗[R] B) :
    (toTensorEquiv 𝒜 ℬ).symm t = ⟨t⟩ := rfl

/-- Canonical additive commutative group structure on `SuperTensorProduct R 𝒜 ℬ`. -/
instance instAddCommGroup : AddCommGroup (SuperTensorProduct R 𝒜 ℬ) :=
  (toTensorEquiv 𝒜 ℬ).addCommGroup

/-- Canonical `R`-module structure on `SuperTensorProduct R 𝒜 ℬ`. -/
instance instModule : Module R (SuperTensorProduct R 𝒜 ℬ) :=
  AddEquiv.module R (toTensorEquiv 𝒜 ℬ).addEquiv

/-- Canonical `R`-linear equivalence `SuperTensorProduct R 𝒜 ℬ ≃ₗ[R] A ⊗[R] B`. -/
@[expose]
def toTensorLinearEquiv (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) :
    SuperTensorProduct R 𝒜 ℬ ≃ₗ[R] A ⊗[R] B :=
  AddEquiv.linearEquiv R (toTensorEquiv 𝒜 ℬ).addEquiv

/-- Forward evaluation of `toTensorLinearEquiv 𝒜 ℬ` is `toTensor`. -/
@[simp, grind =] theorem toTensorLinearEquiv_apply (x : SuperTensorProduct R 𝒜 ℬ) :
    toTensorLinearEquiv 𝒜 ℬ x = x.toTensor := rfl

/-- Inverse evaluation of `toTensorLinearEquiv 𝒜 ℬ` wraps a tensor in `SuperTensorProduct.mk`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_apply (t : A ⊗[R] B) :
    (toTensorLinearEquiv 𝒜 ℬ).symm t = ⟨t⟩ := rfl

/-- `toTensor` sends `0` to `0`. -/
@[simp, grind =] theorem toTensor_zero : (0 : SuperTensorProduct R 𝒜 ℬ).toTensor = 0 := rfl

/-- `toTensor` preserves addition. -/
@[simp, grind =] theorem toTensor_add (x y : SuperTensorProduct R 𝒜 ℬ) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

/-- `toTensor` preserves negation. -/
@[simp, grind =] theorem toTensor_neg (x : SuperTensorProduct R 𝒜 ℬ) :
    (-x).toTensor = -x.toTensor := rfl

/-- `toTensor` preserves scalar multiplication by `ℤˣ`. -/
@[simp, grind =] theorem toTensor_units_smul (u : ℤˣ) (x : SuperTensorProduct R 𝒜 ℬ) :
    (u • x).toTensor = u • x.toTensor := rfl

/-- `toTensor` preserves scalar multiplication by `R`. -/
@[simp, grind =] theorem toTensor_smul (r : R) (x : SuperTensorProduct R 𝒜 ℬ) :
    (r • x).toTensor = r • x.toTensor := rfl

/-- Right zero absorption for pure tensors `tmul 𝒜 ℬ a 0 = 0`. -/
@[simp, grind =] theorem tmul_zero (a : A) : tmul 𝒜 ℬ a 0 = 0 :=
  SuperTensorProduct.ext (TensorProduct.tmul_zero B a)

/-- Left zero absorption for pure tensors `tmul 𝒜 ℬ 0 b = 0`. -/
@[simp, grind =] theorem zero_tmul (b : B) : tmul 𝒜 ℬ 0 b = 0 :=
  SuperTensorProduct.ext (TensorProduct.zero_tmul A b)

/-- Right additivity of pure tensors in `SuperTensorProduct R 𝒜 ℬ`. -/
theorem tmul_add (a : A) (b₁ b₂ : B) : tmul 𝒜 ℬ a (b₁ + b₂) = tmul 𝒜 ℬ a b₁ + tmul 𝒜 ℬ a b₂ :=
  SuperTensorProduct.ext (TensorProduct.tmul_add a b₁ b₂)

/-- Left additivity of pure tensors in `SuperTensorProduct R 𝒜 ℬ`. -/
theorem add_tmul (a₁ a₂ : A) (b : B) : tmul 𝒜 ℬ (a₁ + a₂) b = tmul 𝒜 ℬ a₁ b + tmul 𝒜 ℬ a₂ b :=
  SuperTensorProduct.ext (TensorProduct.add_tmul a₁ a₂ b)

/-- Left `R`-linearity of pure tensors in `SuperTensorProduct R 𝒜 ℬ`. -/
theorem smul_tmul' (r : R) (a : A) (b : B) : r • tmul 𝒜 ℬ a b = tmul 𝒜 ℬ (r • a) b :=
  SuperTensorProduct.ext (TensorProduct.smul_tmul' r a b)

/-- Induction principle on `SuperTensorProduct R 𝒜 ℬ` reducing to pure tensors and sums. -/
@[elab_as_elim]
theorem inductionOn {motive : SuperTensorProduct R 𝒜 ℬ → Prop} (x : SuperTensorProduct R 𝒜 ℬ)
    (tmul : ∀ a b, motive (tmul 𝒜 ℬ a b)) (add : ∀ p q, motive p → motive q → motive (p + q)) :
    motive x := by
  rcases x with ⟨t⟩
  exact TensorProduct.inductionOn t tmul fun p q ↦ add ⟨p⟩ ⟨q⟩

end ModuleStructure

section RingAndGrading
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- `R`-bilinear Koszul multiplication operator on `A ⊗[R] B`. -/
@[expose]
noncomputable def mulBilin : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map₂ (LinearMap.mul R A) ((LinearMap.mul R B).comp (proj ℬ 0)) +
    TensorProduct.map₂ ((LinearMap.mul R A).compl₂ (parityInvolution 𝒜))
      ((LinearMap.mul R B).comp (proj ℬ 1))

/-- Definitional unfolding of `mulBilin 𝒜 ℬ`. -/
theorem mulBilin_def : mulBilin 𝒜 ℬ =
    TensorProduct.map₂ (LinearMap.mul R A) ((LinearMap.mul R B).comp (proj ℬ 0)) +
      TensorProduct.map₂ ((LinearMap.mul R A).compl₂ (parityInvolution 𝒜))
        ((LinearMap.mul R B).comp (proj ℬ 1)) := rfl

/-- Total-parity `R`-linear projection onto degree `k : ZMod 2` on `SuperTensorProduct R 𝒜 ℬ`. -/
@[expose]
noncomputable def projTensor (k : ZMod 2) :
    SuperTensorProduct R 𝒜 ℬ →ₗ[R] SuperTensorProduct R 𝒜 ℬ :=
  (toTensorLinearEquiv 𝒜 ℬ).symm.toLinearMap.comp <|
    (TensorProduct.map (proj 𝒜 0) (proj ℬ k) + TensorProduct.map (proj 𝒜 1) (proj ℬ (k + 1))).comp
    (toTensorLinearEquiv 𝒜 ℬ).toLinearMap

/-- Definitional unfolding of `projTensor 𝒜 ℬ k`. -/
theorem projTensor_def (k : ZMod 2) : projTensor 𝒜 ℬ k =
    (toTensorLinearEquiv 𝒜 ℬ).symm.toLinearMap.comp ((TensorProduct.map (proj 𝒜 0) (proj ℬ k) +
      TensorProduct.map (proj 𝒜 1) (proj ℬ (k + 1))).comp (toTensorLinearEquiv 𝒜 ℬ).toLinearMap) :=
  rfl

/-- Internal `ZMod 2`-grading on `SuperTensorProduct R 𝒜 ℬ`. -/
@[expose]
noncomputable def grading (k : ZMod 2) : Submodule R (SuperTensorProduct R 𝒜 ℬ) :=
  LinearMap.range (projTensor 𝒜 ℬ k)

/-- Definitional unfolding of `grading 𝒜 ℬ k`. -/
theorem grading_def (k : ZMod 2) : grading 𝒜 ℬ k = LinearMap.range (projTensor 𝒜 ℬ k) := rfl

/-- Codomain-restricted total-parity projection onto `↥(grading 𝒜 ℬ k)`. -/
@[expose]
noncomputable def projGrading (k : ZMod 2) : SuperTensorProduct R 𝒜 ℬ →ₗ[R] ↥(grading 𝒜 ℬ k) :=
  (projTensor 𝒜 ℬ k).codRestrict (grading 𝒜 ℬ k) fun x ↦ ⟨x, rfl⟩

/-- Coercion of `projGrading 𝒜 ℬ k x` to `SuperTensorProduct R 𝒜 ℬ` equals `projTensor 𝒜 ℬ k x`. -/
@[simp, grind =] theorem coe_projGrading_apply (k : ZMod 2) (x : SuperTensorProduct R 𝒜 ℬ) :
    (projGrading 𝒜 ℬ k x : SuperTensorProduct R 𝒜 ℬ) = projTensor 𝒜 ℬ k x := rfl

variable {𝒜 ℬ}

/-- Pure-tensor evaluation formula for `mulBilin 𝒜 ℬ`. -/
@[simp, grind =] theorem mulBilin_tmul (a₁ : A) (b₁ : B) (a₂ : A) (b₂ : B) :
    mulBilin 𝒜 ℬ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) =
      (a₁ * a₂) ⊗ₜ[R] (proj ℬ 0 b₁ * b₂) +
        (a₁ * parityInvolution 𝒜 a₂) ⊗ₜ[R] (proj ℬ 1 b₁ * b₂) := rfl

/-- On pure tensors with `b₁ ∈ ℬ j₁` and `a₂ ∈ 𝒜 i₂`, `mulBilin 𝒜 ℬ` applies `koszulSign j₁ i₂`. -/
theorem mulBilin_tmul_of_mem {j₁ i₂ : ZMod 2} {b₁ : B} {a₂ : A}
    (hb₁ : b₁ ∈ ℬ j₁) (ha₂ : a₂ ∈ 𝒜 i₂) (a₁ : A) (b₂ : B) :
    mulBilin 𝒜 ℬ (a₁ ⊗ₜ[R] b₁) (a₂ ⊗ₜ[R] b₂) = koszulSign j₁ i₂ • ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂)) := by
  rw [mulBilin_tmul]; rcases eq_zero_or_eq_one j₁ with rfl | rfl
  · rw [proj_of_mem_same ℬ hb₁, proj_of_mem_ne ℬ hb₁ (by decide), zero_mul, TensorProduct.tmul_zero,
      add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne ℬ hb₁ (by decide), proj_of_mem_same ℬ hb₁, zero_mul, TensorProduct.tmul_zero,
      zero_add]; rcases eq_zero_or_eq_one i₂ with rfl | rfl
    · rw [parityInvolution_of_mem_zero 𝒜 ha₂, koszulSign_zero_right, one_smul]
    · rw [parityInvolution_of_mem_one 𝒜 ha₂, mul_neg, TensorProduct.neg_tmul, koszulSign_one_one,
        Units.neg_smul, one_smul]

/-- Associativity of the Koszul multiplication operator `mulBilin 𝒜 ℬ`. -/
theorem mulBilin_assoc (x y z : A ⊗[R] B) :
    mulBilin 𝒜 ℬ (mulBilin 𝒜 ℬ x y) z = mulBilin 𝒜 ℬ x (mulBilin 𝒜 ℬ y z) := by
  have hsmul₁ : ∀ (u : ℤˣ) (p q : A ⊗[R] B), mulBilin 𝒜 ℬ (u • p) q = u • mulBilin 𝒜 ℬ p q :=
    fun u _ _ ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hsmul₂ : ∀ (u : ℤˣ) (p q : A ⊗[R] B), mulBilin 𝒜 ℬ p (u • q) = u • mulBilin 𝒜 ℬ p q :=
    fun u _ _ ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine TensorProduct.inductionOn x (fun a₁ b₁ ↦ ?_) fun _ _ hp hq ↦ by
    simp only [map_add, LinearMap.add_apply, hp, hq]
  refine TensorProduct.inductionOn y (fun a₂ b₂ ↦ ?_) fun _ _ hp hq ↦ by
    simp only [map_add, LinearMap.add_apply, hp, hq]
  refine TensorProduct.inductionOn z (fun a₃ b₃ ↦ ?_) fun _ _ hp hq ↦ by simp only [map_add, hp, hq]
  refine DirectSum.Decomposition.inductionOn ℬ (by simp) (fun {j₁} u₁ ↦ ?_)
    (fun _ _ hp hq ↦ by simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp, hq]) b₁
  refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) (fun {i₂} v₂ ↦ ?_)
    (fun _ _ hp hq ↦ by simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hp, hq]) a₂
  refine DirectSum.Decomposition.inductionOn ℬ (by simp) (fun {j₂} u₂ ↦ ?_)
    (fun _ _ hp hq ↦ by simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp, hq]) b₂
  refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) (fun {i₃} v₃ ↦ ?_)
    (fun _ _ hp hq ↦ by simp only [TensorProduct.add_tmul, map_add, hp, hq]) a₃
  rw [mulBilin_tmul_of_mem u₁.property v₂.property, hsmul₁,
    mulBilin_tmul_of_mem (SetLike.GradedMul.mul_mem u₁.property u₂.property) v₃.property,
    mulBilin_tmul_of_mem u₂.property v₃.property, hsmul₂,
    mulBilin_tmul_of_mem u₁.property
        (SetLike.GradedMul.mul_mem v₂.property v₃.property), smul_smul, smul_smul,
    koszulSign_add_left, koszulSign_add_right, mul_assoc a₁, mul_assoc (u₁ : B),
    mul_comm (koszulSign j₂ i₃), mul_assoc]

/-- Left identity law for `mulBilin 𝒜 ℬ` with `1 ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem mulBilin_one_left (x : A ⊗[R] B) : mulBilin 𝒜 ℬ (1 ⊗ₜ[R] 1) x = x :=
  TensorProduct.inductionOn x (fun _ _ ↦ by
    rw [mulBilin_tmul, proj_of_mem_same ℬ (SetLike.one_mem_graded ℬ),
      proj_of_mem_ne ℬ (SetLike.one_mem_graded ℬ) (by decide), one_mul, one_mul, zero_mul,
      TensorProduct.tmul_zero, add_zero]) fun _ _ hp hq ↦ by rw [map_add, hp, hq]

/-- Right identity law for `mulBilin 𝒜 ℬ` with `1 ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem mulBilin_one_right (x : A ⊗[R] B) : mulBilin 𝒜 ℬ x (1 ⊗ₜ[R] 1) = x :=
  TensorProduct.inductionOn x (fun _ _ ↦ by
    rw [mulBilin_tmul, parityInvolution_one 𝒜, mul_one, mul_one, mul_one, ← TensorProduct.tmul_add,
      proj_zero_add_proj_one ℬ]) fun _ _ hp hq ↦ by rw [map_add, LinearMap.add_apply, hp, hq]

/-- Associative unital Koszul ring structure on `SuperTensorProduct R 𝒜 ℬ` with identity `1 ⊗ 1`. -/
noncomputable instance instRing : Ring (SuperTensorProduct R 𝒜 ℬ) where
  one := tmul 𝒜 ℬ 1 1
  mul x y := ⟨mulBilin 𝒜 ℬ x.toTensor y.toTensor⟩
  mul_assoc x y z := SuperTensorProduct.ext (mulBilin_assoc x.toTensor y.toTensor z.toTensor)
  one_mul x := SuperTensorProduct.ext (mulBilin_one_left x.toTensor)
  mul_one x := SuperTensorProduct.ext (mulBilin_one_right x.toTensor)
  left_distrib x y z :=
    SuperTensorProduct.ext (map_add (mulBilin 𝒜 ℬ x.toTensor) y.toTensor z.toTensor)
  right_distrib x y z := SuperTensorProduct.ext <| by
    change mulBilin 𝒜 ℬ (x.toTensor + y.toTensor) z.toTensor =
      mulBilin 𝒜 ℬ x.toTensor z.toTensor + mulBilin 𝒜 ℬ y.toTensor z.toTensor
    rw [map_add, LinearMap.add_apply]
  zero_mul x := SuperTensorProduct.ext <| by
    change mulBilin 𝒜 ℬ 0 x.toTensor = 0; rw [map_zero, LinearMap.zero_apply]
  mul_zero x := SuperTensorProduct.ext (map_zero (mulBilin 𝒜 ℬ x.toTensor))

/-- Underlying tensor of `1` in `SuperTensorProduct R 𝒜 ℬ` is `1 ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem toTensor_one : (1 : SuperTensorProduct R 𝒜 ℬ).toTensor = 1 ⊗ₜ[R] 1 := rfl

/-- Underlying tensor of `x * y` is `mulBilin 𝒜 ℬ x.toTensor y.toTensor`. -/
@[simp, grind =] theorem toTensor_mul (x y : SuperTensorProduct R 𝒜 ℬ) :
    (x * y).toTensor = mulBilin 𝒜 ℬ x.toTensor y.toTensor := rfl

/-- Koszul product law `(a₁ ⊗ b₁) * (a₂ ⊗ b₂) = (-1) ^ (j₁ * i₂) • ((a₁ * a₂) ⊗ (b₁ * b₂))`. -/
theorem tmul_mul_tmul_of_mem {j₁ i₂ : ZMod 2} {b₁ : B} {a₂ : A}
    (hb₁ : b₁ ∈ ℬ j₁) (ha₂ : a₂ ∈ 𝒜 i₂) (a₁ : A) (b₂ : B) :
    tmul 𝒜 ℬ a₁ b₁ * tmul 𝒜 ℬ a₂ b₂ = koszulSign j₁ i₂ • tmul 𝒜 ℬ (a₁ * a₂) (b₁ * b₂) :=
  SuperTensorProduct.ext (mulBilin_tmul_of_mem hb₁ ha₂ a₁ b₂)

/-- Multiplying `(a \hat{⊗} 1)` and `(1 \hat{⊗} b)` yields `a \hat{⊗} b`. -/
@[simp, grind =] theorem tmul_one_mul_one_tmul (a : A) (b : B) :
    tmul 𝒜 ℬ a 1 * tmul 𝒜 ℬ 1 b = tmul 𝒜 ℬ a b := by
  simpa using tmul_mul_tmul_of_mem (SetLike.one_mem_graded ℬ) (SetLike.one_mem_graded 𝒜) a b

/-- Canonical `R`-algebra structure on `SuperTensorProduct R 𝒜 ℬ`. -/
noncomputable instance instAlgebra : Algebra R (SuperTensorProduct R 𝒜 ℬ) :=
  Algebra.ofModule (fun _ _ _ ↦ SuperTensorProduct.ext (by simp))
    (fun _ _ _ ↦ SuperTensorProduct.ext (by simp))

/-- Action of `algebraMap R (SuperTensorProduct R 𝒜 ℬ)` sends `r` to `algebraMap R A r \hat{⊗} 1`.
-/
@[simp, grind =] theorem algebraMap_apply (r : R) :
    algebraMap R (SuperTensorProduct R 𝒜 ℬ) r = tmul 𝒜 ℬ (algebraMap R A r) 1 := by
  rw [Algebra.algebraMap_eq_smul_one]
  change r • tmul 𝒜 ℬ 1 1 = tmul 𝒜 ℬ (algebraMap R A r) 1
  rw [smul_tmul', Algebra.algebraMap_eq_smul_one]

/-- Pure-tensor formula for the total-parity projection `projTensor 𝒜 ℬ k`. -/
@[simp, grind =] theorem projTensor_tmul (k : ZMod 2) (a : A) (b : B) :
    projTensor 𝒜 ℬ k (tmul 𝒜 ℬ a b) =
      tmul 𝒜 ℬ (proj 𝒜 0 a) (proj ℬ k b) + tmul 𝒜 ℬ (proj 𝒜 1 a) (proj ℬ (k + 1) b) := rfl

/-- The even and odd total-parity projections sum to the identity on `SuperTensorProduct R 𝒜 ℬ`. -/
@[simp, grind =] theorem projTensor_add_projTensor (x : SuperTensorProduct R 𝒜 ℬ) :
    projTensor 𝒜 ℬ 0 x + projTensor 𝒜 ℬ 1 x = x :=
  inductionOn x (fun a b ↦ SuperTensorProduct.ext <| by
    change (proj 𝒜 0 a ⊗ₜ[R] proj ℬ 0 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ (0 + 1) b) +
      (proj 𝒜 0 a ⊗ₜ[R] proj ℬ 1 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ (1 + 1) b) = a ⊗ₜ[R] b
    rw [show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl, add_add_add_comm,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, add_comm (proj ℬ 1 b),
      proj_zero_add_proj_one ℬ, ← TensorProduct.add_tmul, proj_zero_add_proj_one 𝒜])
    fun _ _ hp hq ↦ by rw [map_add, map_add, add_add_add_comm, hp, hq]

/-- Idempotence of the total-parity projection `projTensor 𝒜 ℬ k`. -/
@[simp, grind =] theorem projTensor_projTensor_same (k : ZMod 2) (x : SuperTensorProduct R 𝒜 ℬ) :
    projTensor 𝒜 ℬ k (projTensor 𝒜 ℬ k x) = projTensor 𝒜 ℬ k x :=
  inductionOn x (fun _ _ ↦ by
    have hk_ne : k + 1 ≠ k := by revert k; decide
    rw [projTensor_tmul, map_add, projTensor_tmul, projTensor_tmul, proj_proj_self, proj_proj_self,
      proj_proj_of_ne 𝒜 (by decide), proj_proj_of_ne 𝒜 (by decide), proj_proj_of_ne ℬ hk_ne.symm,
      proj_proj_of_ne ℬ hk_ne]; simp) fun _ _ hp hq ↦ by rw [map_add, map_add, hp, hq]

/-- Distinct total-parity projections on `SuperTensorProduct R 𝒜 ℬ` are mutually orthogonal. -/
theorem projTensor_projTensor_of_ne {k l : ZMod 2} (hkl : k ≠ l)
    (x : SuperTensorProduct R 𝒜 ℬ) : projTensor 𝒜 ℬ k (projTensor 𝒜 ℬ l x) = 0 := by
  rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl
  · exact absurd rfl hkl
  · have h := congr_arg (projTensor 𝒜 ℬ 0) (projTensor_add_projTensor x)
    rw [map_add, projTensor_projTensor_same] at h; simpa using h
  · have h := congr_arg (projTensor 𝒜 ℬ 1) (projTensor_add_projTensor x)
    rw [map_add, projTensor_projTensor_same] at h; simpa using h
  · exact absurd rfl hkl

/-- Membership in `grading 𝒜 ℬ k` is characterized by invariance under `projTensor 𝒜 ℬ k`. -/
@[simp, grind =] theorem mem_grading_iff {k : ZMod 2} {x : SuperTensorProduct R 𝒜 ℬ} :
    x ∈ grading 𝒜 ℬ k ↔ projTensor 𝒜 ℬ k x = x :=
  ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, projTensor_projTensor_same], fun hx ↦ ⟨x, hx⟩⟩

/-- Internal direct-sum decomposition of `SuperTensorProduct R 𝒜 ℬ`. -/
noncomputable instance instDecomposition : DirectSum.Decomposition (grading 𝒜 ℬ) :=
  DirectSum.Decomposition.ofLinearMap (grading 𝒜 ℬ)
    ((DirectSum.lof R (ZMod 2) (fun k ↦ ↥(grading 𝒜 ℬ k)) 0).comp (projGrading 𝒜 ℬ 0) +
      (DirectSum.lof R (ZMod 2) (fun k ↦ ↥(grading 𝒜 ℬ k)) 1).comp (projGrading 𝒜 ℬ 1))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        coe_projGrading_apply, LinearMap.id_apply]; exact projTensor_add_projTensor x)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [show projGrading 𝒜 ℬ 0 (y : SuperTensorProduct R 𝒜 ℬ) = y from
            Subtype.ext (mem_grading_iff.mp y.property),
          show projGrading 𝒜 ℬ 1 (y : SuperTensorProduct R 𝒜 ℬ) = 0 from Subtype.ext <| by
            rw [coe_projGrading_apply, ← mem_grading_iff.mp y.property,
              projTensor_projTensor_of_ne (by decide : (1 : ZMod 2) ≠ 0), Submodule.coe_zero],
          map_zero, add_zero]
      · rw [show projGrading 𝒜 ℬ 0 (y : SuperTensorProduct R 𝒜 ℬ) = 0 from Subtype.ext <| by
            rw [coe_projGrading_apply, ← mem_grading_iff.mp y.property,
              projTensor_projTensor_of_ne (by decide : (0 : ZMod 2) ≠ 1), Submodule.coe_zero],
          show projGrading 𝒜 ℬ 1 (y : SuperTensorProduct R 𝒜 ℬ) = y from
            Subtype.ext (mem_grading_iff.mp y.property), map_zero, zero_add])

private lemma one_add_succ (m : ZMod 2) : 1 + (m + 1) = m := by revert m; decide

private lemma one_add_add_one (j : ZMod 2) : 1 + j + 1 = j := by revert j; decide

/-- If `a ∈ 𝒜 i` and `b ∈ ℬ j`, then `tmul 𝒜 ℬ a b` has total parity `i + j`. -/
theorem tmul_mem_grading {i j : ZMod 2} {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    tmul 𝒜 ℬ a b ∈ grading 𝒜 ℬ (i + j) := by
  rw [mem_grading_iff, projTensor_tmul]; rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add, proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb, proj_of_mem_ne 𝒜 ha (by decide),
      zero_tmul, add_zero]
  · rw [one_add_add_one j, proj_of_mem_ne 𝒜 ha (by decide), zero_tmul, zero_add,
      proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb]

private lemma projTensor_mul_projTensor_mem_grading (k l : ZMod 2)
    (x y : SuperTensorProduct R 𝒜 ℬ) :
    projTensor 𝒜 ℬ k x * projTensor 𝒜 ℬ l y ∈ grading 𝒜 ℬ (k + l) := by
  refine inductionOn x (fun a₁ b₁ ↦ inductionOn y (fun a₂ b₂ ↦ ?_) fun _ _ hp hq ↦ by
    rw [map_add, mul_add]; exact (grading 𝒜 ℬ (k + l)).add_mem hp hq) fun _ _ hp hq ↦ by
    rw [map_add, add_mul]; exact (grading 𝒜 ℬ (k + l)).add_mem hp hq
  rw [projTensor_tmul, projTensor_tmul, add_mul, mul_add, mul_add]
  have hmem : ∀ (i₁ j₁ i₂ j₂ : ZMod 2) (u₁ : A) (v₁ : B) (u₂ : A) (v₂ : B),
      u₁ ∈ 𝒜 i₁ → v₁ ∈ ℬ j₁ → u₂ ∈ 𝒜 i₂ → v₂ ∈ ℬ j₂ → i₁ + j₁ = k → i₂ + j₂ = l →
      tmul 𝒜 ℬ u₁ v₁ * tmul 𝒜 ℬ u₂ v₂ ∈ grading 𝒜 ℬ (k + l) := by
    intro i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hk hl
    rw [tmul_mul_tmul_of_mem hv₁ hu₂, show k + l = (i₁ + i₂) + (j₁ + j₂) by rw [← hk, ← hl]; abel]
    rcases Int.units_eq_one_or (koszulSign j₁ i₂) with h | h <;>
      simp [h, (grading 𝒜 ℬ _).neg_mem_iff,
        tmul_mem_grading (SetLike.GradedMul.mul_mem hu₁ hu₂) (SetLike.GradedMul.mul_mem hv₁ hv₂)]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (hmem 0 k 0 l _ _ _ _ (proj_mem 𝒜 0 a₁) (proj_mem ℬ k b₁) (proj_mem 𝒜 0 a₂) (proj_mem ℬ l b₂)
        (zero_add k) (zero_add l))
      (hmem 0 k 1 (l + 1) _ _ _ _ (proj_mem 𝒜 0 a₁) (proj_mem ℬ k b₁) (proj_mem 𝒜 1 a₂)
        (proj_mem ℬ (l + 1) b₂) (zero_add k) (one_add_succ l)))
    (Submodule.add_mem _
      (hmem 1 (k + 1) 0 l _ _ _ _ (proj_mem 𝒜 1 a₁) (proj_mem ℬ (k + 1) b₁) (proj_mem 𝒜 0 a₂)
        (proj_mem ℬ l b₂) (one_add_succ k) (zero_add l))
      (hmem 1 (k + 1) 1 (l + 1) _ _ _ _ (proj_mem 𝒜 1 a₁) (proj_mem ℬ (k + 1) b₁) (proj_mem 𝒜 1 a₂)
        (proj_mem ℬ (l + 1) b₂) (one_add_succ k) (one_add_succ l)))

/-- Koszul multiplication on `SuperTensorProduct R 𝒜 ℬ` respects the total-parity grading. -/
theorem mul_mem_grading {k l : ZMod 2} {x y : SuperTensorProduct R 𝒜 ℬ}
    (hx : x ∈ grading 𝒜 ℬ k) (hy : y ∈ grading 𝒜 ℬ l) : x * y ∈ grading 𝒜 ℬ (k + l) := by
  rw [← mem_grading_iff.mp hx, ← mem_grading_iff.mp hy]
  exact projTensor_mul_projTensor_mem_grading k l x y

/-- Canonical `ZMod 2`-graded `R`-algebra structure on `SuperTensorProduct R 𝒜 ℬ`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading 𝒜 ℬ) :=
  { instDecomposition with
    one_mem := by
      change tmul 𝒜 ℬ 1 1 ∈ grading 𝒜 ℬ 0
      simpa [zero_add] using tmul_mem_grading (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded ℬ)
    mul_mem := fun {_ _ _ _} hx hy ↦ mul_mem_grading hx hy }

private lemma projTensor_mul_projTensor_comm_koszul [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]
    (k l : ZMod 2) (x y : SuperTensorProduct R 𝒜 ℬ) :
    projTensor 𝒜 ℬ k x * projTensor 𝒜 ℬ l y =
      koszulSign k l • (projTensor 𝒜 ℬ l y * projTensor 𝒜 ℬ k x) := by
  refine inductionOn x (fun a₁ b₁ ↦ inductionOn y (fun a₂ b₂ ↦ ?_) fun _ _ hp hq ↦ by
    rw [map_add, mul_add, hp, hq, add_mul, smul_add]) fun _ _ hp hq ↦ by
    rw [map_add, add_mul, hp, hq, mul_add, smul_add]
  have hpiece : ∀ (i₁ j₁ i₂ j₂ : ZMod 2) (u₁ : A) (v₁ : B) (u₂ : A) (v₂ : B),
      u₁ ∈ 𝒜 i₁ → v₁ ∈ ℬ j₁ → u₂ ∈ 𝒜 i₂ → v₂ ∈ ℬ j₂ → i₁ + j₁ = k → i₂ + j₂ = l →
      tmul 𝒜 ℬ u₁ v₁ * tmul 𝒜 ℬ u₂ v₂ = koszulSign k l • (tmul 𝒜 ℬ u₂ v₂ * tmul 𝒜 ℬ u₁ v₁) := by
    intro i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hk hl
    rw [tmul_mul_tmul_of_mem hv₁ hu₂, tmul_mul_tmul_of_mem hv₂ hu₁,
      IsSuperCommutative.mul_comm_koszul hu₁ hu₂, IsSuperCommutative.mul_comm_koszul hv₁ hv₂]
    apply SuperTensorProduct.ext
    rcases eq_zero_or_eq_one i₁ with rfl | rfl <;> rcases eq_zero_or_eq_one j₁ with rfl | rfl <;>
      rcases eq_zero_or_eq_one i₂ with rfl | rfl <;> rcases eq_zero_or_eq_one j₂ with rfl | rfl <;>
      subst hk hl <;>
      simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [projTensor_tmul, projTensor_tmul, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
    smul_add, smul_add, smul_add,
    hpiece 0 k 0 l _ _ _ _ (proj_mem 𝒜 0 a₁) (proj_mem ℬ k b₁) (proj_mem 𝒜 0 a₂) (proj_mem ℬ l b₂)
      (zero_add k) (zero_add l),
    hpiece 0 k 1 (l + 1) _ _ _ _ (proj_mem 𝒜 0 a₁) (proj_mem ℬ k b₁) (proj_mem 𝒜 1 a₂)
      (proj_mem ℬ (l + 1) b₂) (zero_add k) (one_add_succ l),
    hpiece 1 (k + 1) 0 l _ _ _ _ (proj_mem 𝒜 1 a₁) (proj_mem ℬ (k + 1) b₁) (proj_mem 𝒜 0 a₂)
      (proj_mem ℬ l b₂) (one_add_succ k) (zero_add l),
    hpiece 1 (k + 1) 1 (l + 1) _ _ _ _ (proj_mem 𝒜 1 a₁) (proj_mem ℬ (k + 1) b₁) (proj_mem 𝒜 1 a₂)
      (proj_mem ℬ (l + 1) b₂) (one_add_succ k) (one_add_succ l)]; abel

/-- The Koszul super-tensor product of supercommutative `R`-superalgebras is supercommutative. -/
instance instIsSuperCommutative [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ] :
    IsSuperCommutative (grading 𝒜 ℬ) where
  mul_comm_koszul _ _ _ _ hx hy :=
    mem_grading_iff.mp hx ▸ mem_grading_iff.mp hy ▸ projTensor_mul_projTensor_comm_koszul _ _ _ _

variable (𝒜 ℬ) in
/-- Canonical left graded `R`-algebra inclusion `a ↦ a \hat{⊗} 1`. -/
@[expose]
noncomputable def inl : 𝒜 →ₐᵍ[R] grading 𝒜 ℬ where
  toFun a := tmul 𝒜 ℬ a 1
  map_one' := rfl
  map_mul' a₁ a₂ := SuperTensorProduct.ext <| by
    rw [toTensor_mul, toTensor_tmul, toTensor_tmul, toTensor_tmul, mulBilin_tmul,
      proj_of_mem_same ℬ (SetLike.one_mem_graded ℬ),
      proj_of_mem_ne ℬ (SetLike.one_mem_graded ℬ) (by decide), mul_one, zero_mul,
      TensorProduct.tmul_zero, add_zero]
  map_zero' := zero_tmul 1
  map_add' a₁ a₂ := add_tmul a₁ a₂ 1
  commutes' r := (algebraMap_apply r).symm
  map_mem ha := by simpa [add_zero] using tmul_mem_grading ha (SetLike.one_mem_graded ℬ)

variable (𝒜 ℬ) in
/-- Canonical right graded `R`-algebra inclusion `b ↦ 1 \hat{⊗} b`. -/
@[expose]
noncomputable def inr : ℬ →ₐᵍ[R] grading 𝒜 ℬ where
  toFun b := tmul 𝒜 ℬ 1 b
  map_one' := rfl
  map_mul' b₁ b₂ := SuperTensorProduct.ext <| by
    rw [toTensor_mul, toTensor_tmul, toTensor_tmul, toTensor_tmul, mulBilin_tmul,
      parityInvolution_one 𝒜, one_mul, ← TensorProduct.tmul_add, ← add_mul,
      proj_zero_add_proj_one ℬ]
  map_zero' := tmul_zero 1
  map_add' b₁ b₂ := tmul_add 1 b₁ b₂
  commutes' r := by
    rw [algebraMap_apply]; apply SuperTensorProduct.ext
    change (1 : A) ⊗ₜ[R] algebraMap R B r = algebraMap R A r ⊗ₜ[R] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  map_mem hb := by simpa [zero_add] using tmul_mem_grading (SetLike.one_mem_graded 𝒜) hb

/-- Left inclusion `inl 𝒜 ℬ` sends `a` to `tmul 𝒜 ℬ a 1`. -/
@[simp, grind =] theorem inl_apply (a : A) : inl 𝒜 ℬ a = tmul 𝒜 ℬ a 1 := rfl

/-- Right inclusion `inr 𝒜 ℬ` sends `b` to `tmul 𝒜 ℬ 1 b`. -/
@[simp, grind =] theorem inr_apply (b : B) : inr 𝒜 ℬ b = tmul 𝒜 ℬ 1 b := rfl

/-- Underlying `R`-linear map sending `a \hat{⊗} b ↦ f a * g b`. -/
@[expose]
noncomputable def liftLinear {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) : SuperTensorProduct R 𝒜 ℬ →ₗ[R] T :=
  (TensorProduct.lift
    ((LinearMap.mul R T).compl₁₂ f.toAlgHom.toLinearMap g.toAlgHom.toLinearMap)).comp
    (toTensorLinearEquiv 𝒜 ℬ).toLinearMap

/-- Pure-tensor evaluation formula `liftLinear f g (tmul 𝒜 ℬ a b) = f a * g b`. -/
@[simp, grind =] theorem liftLinear_tmul {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) (a : A) (b : B) : liftLinear f g (tmul 𝒜 ℬ a b) = f a * g b :=
  rfl

/-- `liftLinear f g` maps total-parity projections into `𝒯 k`. -/
theorem liftLinear_projTensor_mem {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) (k : ZMod 2) (x : SuperTensorProduct R 𝒜 ℬ) :
    liftLinear f g (projTensor 𝒜 ℬ k x) ∈ 𝒯 k :=
  inductionOn x (fun a b ↦ by
    rw [projTensor_tmul, map_add, liftLinear_tmul, liftLinear_tmul]
    have h₀ : f (proj 𝒜 0 a) * g (proj ℬ k b) ∈ 𝒯 k := by
      simpa [zero_add] using SetLike.GradedMul.mul_mem
        (GradedFunLike.map_mem f (proj_mem 𝒜 0 a)) (GradedFunLike.map_mem g (proj_mem ℬ k b))
    have h₁ : f (proj 𝒜 1 a) * g (proj ℬ (k + 1) b) ∈ 𝒯 k := by
      simpa [one_add_succ k] using SetLike.GradedMul.mul_mem
        (GradedFunLike.map_mem f (proj_mem 𝒜 1 a)) (GradedFunLike.map_mem g (proj_mem ℬ (k + 1) b))
    exact Submodule.add_mem (𝒯 k) h₀ h₁)
    fun _ _ hp hq ↦ by rw [map_add, map_add]; exact Submodule.add_mem (𝒯 k) hp hq

/-- Multiplicativity of `liftLinear f g` when `𝒯` is supercommutative. -/
theorem liftLinear_mul {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) (x y : SuperTensorProduct R 𝒜 ℬ) :
    liftLinear f g (x * y) = liftLinear f g x * liftLinear f g y := by
  refine inductionOn x (fun a₁ b₁ ↦ inductionOn y (fun a₂ b₂ ↦ ?_) fun _ _ hp hq ↦ by
    rw [mul_add, map_add, map_add, mul_add, hp, hq]) fun _ _ hp hq ↦ by
    rw [add_mul, map_add, map_add, add_mul, hp, hq]
  refine DirectSum.Decomposition.inductionOn ℬ (by simp) (fun {j₁} u₁ ↦ ?_)
    (fun _ _ hp hq ↦ by rw [tmul_add, add_mul, map_add, map_add, add_mul, hp, hq]) b₁
  refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) (fun {i₂} v₂ ↦ ?_)
    (fun _ _ hp hq ↦ by rw [add_tmul, mul_add, map_add, map_add, mul_add, hp, hq]) a₂
  rw [tmul_mul_tmul_of_mem u₁.property v₂.property]
  have hcomm := IsSuperCommutative.mul_comm_koszul
    (GradedFunLike.map_mem g u₁.property) (GradedFunLike.map_mem f v₂.property)
  rcases Int.units_eq_one_or (koszulSign j₁ i₂) with h | h
  · rw [h, one_smul] at hcomm ⊢
    rw [liftLinear_tmul, liftLinear_tmul, liftLinear_tmul, map_mul, map_mul, mul_assoc,
      ← mul_assoc (f v₂), ← hcomm, mul_assoc (g u₁), mul_assoc]
  · rw [h, Units.neg_smul, one_smul] at hcomm ⊢
    rw [map_neg, liftLinear_tmul, liftLinear_tmul, liftLinear_tmul, map_mul, map_mul]
    calc
      -(f a₁ * f v₂ * (g u₁ * g b₂)) = f a₁ * (-(f v₂ * g u₁) * g b₂) := by simp [mul_assoc]
      _ = f a₁ * g u₁ * (f v₂ * g b₂) := by rw [← hcomm]; simp [mul_assoc]

/-- Universal graded `R`-algebra homomorphism `grading 𝒜 ℬ →ₐᵍ[R] 𝒯` into any supercommutative
`R`-superalgebra `(T, 𝒯)` sending `a \hat{⊗} b ↦ f a * g b`. -/
@[expose]
noncomputable def lift {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) : grading 𝒜 ℬ →ₐᵍ[R] 𝒯 where
  toFun := liftLinear f g
  map_one' := by change liftLinear f g (tmul 𝒜 ℬ 1 1) = 1; simp
  map_mul' := liftLinear_mul f g
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by simp [algebraMap_apply, mul_one]
  map_mem {k x} hx := by
    change liftLinear f g x ∈ 𝒯 k; rw [← mem_grading_iff.mp hx]
    exact liftLinear_projTensor_mem f g k x

/-- Pure-tensor evaluation formula `lift f g (tmul 𝒜 ℬ a b) = f a * g b`. -/
@[simp, grind =] theorem lift_tmul {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) (a : A) (b : B) : lift f g (tmul 𝒜 ℬ a b) = f a * g b := rfl

/-- Composing `lift f g` with the left inclusion `inl 𝒜 ℬ` recovers `f`. -/
@[simp, grind =] theorem lift_comp_inl {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) : (lift f g).comp (inl 𝒜 ℬ) = f := by ext a; simp

/-- Composing `lift f g` with the right inclusion `inr 𝒜 ℬ` recovers `g`. -/
@[simp, grind =] theorem lift_comp_inr {T : Type*} [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (f : 𝒜 →ₐᵍ[R] 𝒯) (g : ℬ →ₐᵍ[R] 𝒯) : (lift f g).comp (inr 𝒜 ℬ) = g := by ext b; simp

/-- Two graded `R`-algebra homomorphisms out of `SuperTensorProduct R 𝒜 ℬ` are equal if they agree
on `inl 𝒜 ℬ` and `inr 𝒜 ℬ`. -/
theorem hom_ext {T : Type*} [Ring T] [Algebra R T] {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯]
    {h₁ h₂ : grading 𝒜 ℬ →ₐᵍ[R] 𝒯} (hl : h₁.comp (inl 𝒜 ℬ) = h₂.comp (inl 𝒜 ℬ))
    (hr : h₁.comp (inr 𝒜 ℬ) = h₂.comp (inr 𝒜 ℬ)) : h₁ = h₂ := by
  ext x; refine inductionOn x (fun a b ↦ ?_) fun _ _ hp hq ↦ by rw [map_add, map_add, hp, hq]
  have ha := GradedAlgHom.congr_fun hl a; have hb := GradedAlgHom.congr_fun hr b
  simp only [GradedAlgHom.comp_apply, inl_apply, inr_apply] at ha hb
  rw [← tmul_one_mul_one_tmul, map_mul, map_mul, ha, hb]

end RingAndGrading

section KoszulAnticommutationWitness

/-- In `ExteriorAlgebra R R \hat{⊗}_R ExteriorAlgebra R R`, the canonical odd left and right
generators `inl (ι 1) = ι 1 \hat{⊗} 1` and `inr (ι 1) = 1 \hat{⊗} ι 1` anticommute. -/
theorem inl_dualGrassmannGen_mul_inr_eq_neg (R : Type*) [CommRing R] :
    let ℰ := CliffordAlgebra.evenOdd (0 : QuadraticForm R R)
    inl ℰ ℰ (dualGrassmannGen R) * inr ℰ ℰ (dualGrassmannGen R) =
      -(inr ℰ ℰ (dualGrassmannGen R) * inl ℰ ℰ (dualGrassmannGen R)) := by
  intro ℰ
  rw [inl_apply, inr_apply, tmul_one_mul_one_tmul,
    tmul_mul_tmul_of_mem (dualGrassmannGen_mem_one R) (dualGrassmannGen_mem_one R) 1 1,
    koszulSign_one_one, Units.neg_smul, one_smul, one_mul, mul_one, neg_neg]

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, the odd left and right generators in
`ExteriorAlgebra R R \hat{⊗}_R ExteriorAlgebra R R` do not commute in the ungraded ring. -/
theorem inl_dualGrassmannGen_mul_inr_ne {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    let ℰ := CliffordAlgebra.evenOdd (0 : QuadraticForm R R)
    inl ℰ ℰ (dualGrassmannGen R) * inr ℰ ℰ (dualGrassmannGen R) ≠
      inr ℰ ℰ (dualGrassmannGen R) * inl ℰ ℰ (dualGrassmannGen R) := by
  intro ℰ hcomm
  let φ : ExteriorAlgebra R R →ₗ[R] R :=
    (exteriorAugmentation R R).toLinearMap.comp (dualGrassmannDeriv R)
  let L : (ExteriorAlgebra R R ⊗[R] ExteriorAlgebra R R) →ₗ[R] R :=
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ φ φ)
  have hL : L (dualGrassmannGen R ⊗ₜ[R] dualGrassmannGen R) = 1 := by simp [L, φ]
  have hneg := hcomm.symm.trans (inl_dualGrassmannGen_mul_inr_eq_neg R)
  rw [← hcomm, inl_apply, inr_apply, tmul_one_mul_one_tmul] at hneg
  have ht := congr_arg (fun z ↦ L z.toTensor) hneg
  rw [toTensor_neg, toTensor_tmul, map_neg, hL] at ht
  exact h2 (by linear_combination ht)

/-- `[Nontrivial]` non-commutativity witness: over `ℚ`, the Koszul super-tensor product
`ExteriorAlgebra ℚ ℚ \hat{⊗}_ℚ ExteriorAlgebra ℚ ℚ` is genuinely non-commutative as an ungraded
ring. -/
theorem exists_mul_ne_mul_rat :
    ∃ x y : SuperTensorProduct ℚ
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ))
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ)),
      x * y = -(y * x) ∧ x * y ≠ y * x := by
  let ℰ := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ)
  exact ⟨inl ℰ ℰ (dualGrassmannGen ℚ), inr ℰ ℰ (dualGrassmannGen ℚ),
    inl_dualGrassmannGen_mul_inr_eq_neg ℚ,
    inl_dualGrassmannGen_mul_inr_ne (by norm_num : (2 : ℚ) ≠ 0)⟩

end KoszulAnticommutationWitness

end SuperTensorProduct

/-! ### Purely even graded morphism bridges and exterior odd coordinate universal property -/

section PurelyEvenMaps
variable {R A C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
variable {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]

/-- Promote `f : C →ₐ[R] D` to a graded `R`-algebra homomorphism between purely even superalgebras.
-/
@[expose]
def purelyEvenGradedAlgHom {D : Type*} [Ring D] [Algebra R D] (f : C →ₐ[R] D) :
    purelyEvenGrading R C →ₐᵍ[R] purelyEvenGrading R D :=
  ⟨f, fun {i _} hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact mem_purelyEvenGrading_zero R D _
    · rw [(mem_purelyEvenGrading_one_iff R C).mp hx, map_zero]
      exact (purelyEvenGrading R D 1).zero_mem⟩

/-- Pointwise evaluation `purelyEvenGradedAlgHom f c = f c`. -/
@[simp, grind =] theorem purelyEvenGradedAlgHom_apply {D : Type*} [Ring D] [Algebra R D]
    (f : C →ₐ[R] D) (c : C) : purelyEvenGradedAlgHom f c = f c := rfl

/-- Restrict `g : purelyEvenGrading R C →ₐᵍ[R] 𝒜` to `C →ₐ[R] ↥(𝒜 0)`. -/
@[expose]
def algHomToEvenOfPurelyEven (g : purelyEvenGrading R C →ₐᵍ[R] 𝒜) : C →ₐ[R] ↥(𝒜 0) :=
  g.toAlgHom.codRestrict (SetLike.GradeZero.subalgebra 𝒜) fun c ↦
    GradedFunLike.map_mem g (mem_purelyEvenGrading_zero R C c)

/-- Ambient value of `algHomToEvenOfPurelyEven g c` in `A` equals `g c`. -/
@[simp, grind =] theorem coe_algHomToEvenOfPurelyEven_apply
    (g : purelyEvenGrading R C →ₐᵍ[R] 𝒜) (c : C) : (algHomToEvenOfPurelyEven g c : A) = g c := rfl

/-- Extend `f : C →ₐ[R] ↥(𝒜 0)` along `↥(𝒜 0) ↪ A` to `purelyEvenGrading R C →ₐᵍ[R] 𝒜`. -/
@[expose]
def gradedAlgHomOfEven (f : C →ₐ[R] ↥(𝒜 0)) : purelyEvenGrading R C →ₐᵍ[R] 𝒜 :=
  ⟨(SetLike.GradeZero.subalgebra 𝒜).val.comp f, fun {i c} hc ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact (f c).property
    · rw [(mem_purelyEvenGrading_one_iff R C).mp hc, map_zero]; exact (𝒜 1).zero_mem⟩

/-- Pointwise evaluation `gradedAlgHomOfEven f c = (f c : A)`. -/
@[simp, grind =] theorem gradedAlgHomOfEven_apply (f : C →ₐ[R] ↥(𝒜 0)) (c : C) :
    gradedAlgHomOfEven f c = (f c : A) := rfl

section BodyQuotientAdjunctionMaps
variable [IsSuperCommutative 𝒜]

/-- Precompose `f : A ⧸ bodyIdeal 𝒜 →ₐ[R] C` with `bodyQuotientMk 𝒜` as a graded homomorphism. -/
@[expose]
def gradedAlgHomOfBodyQuotient (f : A ⧸ bodyIdeal 𝒜 →ₐ[R] C) :
    𝒜 →ₐᵍ[R] purelyEvenGrading R C :=
  ⟨f.comp (bodyQuotientMk 𝒜), fun {i x} hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact mem_purelyEvenGrading_zero R C _
    · have h0 : bodyQuotientMk 𝒜 x = 0 := by
        rw [bodyQuotientMk_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_bodyIdeal_of_mem_one hx)
      change f (bodyQuotientMk 𝒜 x) ∈ purelyEvenGrading R C 1
      rw [h0, map_zero]; exact (purelyEvenGrading R C 1).zero_mem⟩

/-- Pointwise evaluation `gradedAlgHomOfBodyQuotient f a = f (bodyQuotientMk 𝒜 a)`. -/
@[simp, grind =] theorem gradedAlgHomOfBodyQuotient_apply (f : A ⧸ bodyIdeal 𝒜 →ₐ[R] C) (a : A) :
    gradedAlgHomOfBodyQuotient f a = f (bodyQuotientMk 𝒜 a) := rfl

/-- Descend `g : 𝒜 →ₐᵍ[R] purelyEvenGrading R C` across `bodyIdeal 𝒜` to `A ⧸ bodyIdeal 𝒜 →ₐ[R] C`.
-/
@[expose]
def bodyQuotientAlgHomOfPurelyEven (g : 𝒜 →ₐᵍ[R] purelyEvenGrading R C) :
    A ⧸ bodyIdeal 𝒜 →ₐ[R] C :=
  Ideal.Quotient.liftₐ (bodyIdeal 𝒜) g.toAlgHom fun x hx ↦ by
    have hmem : g x ∈ bodyIdeal (purelyEvenGrading R C) := map_mem_bodyIdeal g hx
    rwa [bodyIdeal_purelyEvenGrading, Ideal.mem_bot] at hmem

/-- Evaluation of `bodyQuotientAlgHomOfPurelyEven g` on a quotient class recovers `g a`. -/
@[simp, grind =] theorem bodyQuotientAlgHomOfPurelyEven_mk
    (g : 𝒜 →ₐᵍ[R] purelyEvenGrading R C) (a : A) :
    bodyQuotientAlgHomOfPurelyEven g (Ideal.Quotient.mk (bodyIdeal 𝒜) a) = g a := rfl

end BodyQuotientAdjunctionMaps

end PurelyEvenMaps

section ExteriorPiUniversal
variable {R n T : Type*} [CommRing R]

/-- Standard basis vector `n → R` equal to `1` at `j` and `0` elsewhere. -/
@[expose]
noncomputable def stdBasis (n : Type*) (R : Type*) [Zero R] [One R] (j : n) : n → R :=
  fun i ↦ if (Classical.propDecidable (i = j)).decide then 1 else 0

private lemma stdBasis_self (j : n) : stdBasis n R j j = 1 := by simp [stdBasis]

private lemma stdBasis_ne {j i : n} (hij : i ≠ j) : stdBasis n R j i = 0 := by simp [stdBasis, hij]

private lemma pi_eq_sum_stdBasis [Fintype n] (v : n → R) :
    v = ∑ i : n, v i • stdBasis n R i := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [stdBasis_self]
  · intro i _ hij; rw [Pi.smul_apply, stdBasis_ne hij.symm, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Evaluate `φ : ExteriorAlgebra R (n → R) → T` on the `j`-th standard basis generator in `↥(𝒯 1)`.
-/
@[expose]
noncomputable def exteriorPiEval (n : Type*) [Ring T] [Algebra R T]
    (𝒯 : ZMod 2 → Submodule R T) [GradedAlgebra 𝒯]
    (φ : CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] 𝒯) (j : n) : ↥(𝒯 1) :=
  ⟨φ (ExteriorAlgebra.ι R (stdBasis n R j)),
    GradedFunLike.map_mem φ (CliffordAlgebra.ι_mem_evenOdd_one _ _)⟩

/-- Ambient value of `exteriorPiEval n 𝒯 φ j` in `T` is `φ (ExteriorAlgebra.ι R (stdBasis n R j))`.
-/
@[simp, grind =] theorem coe_exteriorPiEval_apply (n : Type*) [Ring T] [Algebra R T]
    (𝒯 : ZMod 2 → Submodule R T) [GradedAlgebra 𝒯]
    (φ : CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] 𝒯) (j : n) :
    (exteriorPiEval n 𝒯 φ j : T) = φ (ExteriorAlgebra.ι R (stdBasis n R j)) := rfl

/-- Lift `y : n → ↥(𝒯 1)` to a graded `R`-algebra homomorphism `ExteriorAlgebra R (n → R) → T` when
`2` is invertible in `R`. -/
@[expose]
noncomputable def exteriorPiLift [Invertible (2 : R)] [Fintype n] [Ring T] [Algebra R T]
    {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (y : n → ↥(𝒯 1)) : CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] 𝒯 :=
  let L : (n → R) →ₗ[R] T := ∑ i : n, (LinearMap.proj i).smulRight (y i : T)
  have hL1 : ∀ v : n → R, L v ∈ 𝒯 1 := fun v ↦ by
    rw [LinearMap.sum_apply]; exact Submodule.sum_mem (𝒯 1) fun i _ ↦ (𝒯 1).smul_mem (v i)
        (y i).property
  have hsq : ∀ v : n → R, L v * L v = 0 := fun v ↦ mul_self_eq_zero_of_mem_one (hL1 v)
  GradedAlgHom.ofIsHomogeneousLinearMap (ExteriorAlgebra.lift R ⟨L, hsq⟩) <| by
    rw [LinearMap.isHomogeneous_def]; intro k x hx; rw [add_zero, AlgHom.toLinearMap_apply]
    induction x, hx using CliffordAlgebra.evenOdd_induction with
    | range_ι_pow v hv =>
      rcases eq_zero_or_eq_one k with rfl | rfl
      · obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
        rw [AlgHom.commutes]; exact SetLike.algebraMap_mem_graded 𝒯 r
      · obtain ⟨v, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
        rw [ExteriorAlgebra.lift_ι_apply]; exact hL1 v
    | add a b _ _ iha ihb => rw [map_add]; exact (𝒯 k).add_mem iha ihb
    | ι_mul_ι_mul m₁ m₂ a _ iha =>
      change (ExteriorAlgebra.lift R ⟨L, hsq⟩)
          (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * a) ∈ 𝒯 k
      rw [map_mul, map_mul, ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply]
      simpa [zero_add] using SetLike.mul_mem_graded (odd_mul_odd_mem_zero (hL1 m₁) (hL1 m₂)) iha

/-- Evaluation of `exteriorPiLift y` on a degree-1 generator `ExteriorAlgebra.ι R v`. -/
@[simp, grind =] theorem exteriorPiLift_ι_apply [Invertible (2 : R)] [Fintype n] [Ring T]
    [Algebra R T] {𝒯 : ZMod 2 → Submodule R T} [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (y : n → ↥(𝒯 1)) (v : n → R) :
    exteriorPiLift y (ExteriorAlgebra.ι R v) = ∑ i : n, v i • (y i : T) := by
  change (ExteriorAlgebra.lift R _) (ExteriorAlgebra.ι R v) = _
  rw [ExteriorAlgebra.lift_ι_apply, LinearMap.sum_apply]; rfl

/-- Canonical bijection between graded `R`-algebra homomorphisms `ExteriorAlgebra R (n → R) → T`
and odd coordinate tuples `n → ↥(𝒯 1)` when `2` is invertible in `R` and `n` is finite. -/
@[expose]
noncomputable def exteriorPiGradedAlgHomEquiv [Invertible (2 : R)] [Fintype n] [Ring T]
    [Algebra R T] (𝒯 : ZMod 2 → Submodule R T) [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯] :
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] 𝒯) ≃ (n → ↥(𝒯 1)) where
  toFun := exteriorPiEval n 𝒯
  invFun := exteriorPiLift
  left_inv φ := by
    apply GradedAlgHom.coe_toAlgHom_injective; apply ExteriorAlgebra.hom_ext; ext v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.coe_toAlgHom,
      exteriorPiLift_ι_apply]
    conv_rhs => rw [pi_eq_sum_stdBasis v]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, coe_exteriorPiEval_apply]
  right_inv y := by
    ext j; rw [coe_exteriorPiEval_apply, exteriorPiLift_ι_apply, Finset.sum_eq_single j]
    · rw [stdBasis_self, one_smul]
    · intro i _ hij; rw [stdBasis_ne hij, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Forward evaluation of `exteriorPiGradedAlgHomEquiv 𝒯` is `exteriorPiEval n 𝒯`. -/
@[simp, grind =] theorem exteriorPiGradedAlgHomEquiv_apply [Invertible (2 : R)] [Fintype n]
    [Ring T] [Algebra R T] (𝒯 : ZMod 2 → Submodule R T) [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (φ : CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] 𝒯) :
    exteriorPiGradedAlgHomEquiv 𝒯 φ = exteriorPiEval n 𝒯 φ := rfl

/-- Inverse evaluation of `exteriorPiGradedAlgHomEquiv 𝒯` is `exteriorPiLift`. -/
@[simp, grind =] theorem exteriorPiGradedAlgHomEquiv_symm_apply [Invertible (2 : R)] [Fintype n]
    [Ring T] [Algebra R T] (𝒯 : ZMod 2 → Submodule R T) [GradedAlgebra 𝒯] [IsSuperCommutative 𝒯]
    (y : n → ↥(𝒯 1)) : (exteriorPiGradedAlgHomEquiv 𝒯).symm y = exteriorPiLift y := rfl

end ExteriorPiUniversal

end Superalgebra
end PaperLib
