module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Novikov–Poisson Algebras and Quadratic Novikov Algebras

Coordinate-free `R`-bilinear theory of Novikov–Poisson algebras (Xu, *J. Algebra* 185 (1996) and
*J. Algebra* 190 (1997)) and quadratic Novikov algebras (Bordemann, 1997; Zhu–Chen, 2007) over an
arbitrary commutative ring `R`, without characteristic or finite-dimensionality restrictions:

1. **Bilinear predicates and algebra bridges** (`NovikovPoisson.IsLeftNovikovBilin`,
   `NovikovPoisson.IsCommAssocBilin`, `NovikovPoisson.IsNovikovPoissonBilin`,
   `NovikovPoisson.IsNovikovPoissonEnd`): `R`-bilinear formulations of left Novikov, commutative
   associative, and Novikov–Poisson structures and their endomorphisms, together with two-way
   bridges to `LeftNovikovRing`, `LeftNovikovAlgebra`, `Algebra`, and `LinearMap.BilinAlg`.
2. **Gel'fand–Dorfman–Filipov–Xu differential and averaging constructions**
   (`NovikovPoisson.rightOpMul`, `NovikovPoisson.shiftedRightOpMul`): every derivation `D` on a
   commutative associative `R`-bilinear algebra `(A, ·)` and translation element `a : A` define a
   Novikov–Poisson algebra via `x * y = x · D y + (a · x) · y`, while every averaging-type linear
   endomorphism satisfying `d (x · d y) = d x · d y` makes `x * y = x · d y` associative and left
   Novikov.
3. **Xu's unital Novikov–Poisson derivation and structure theorem**
   (`NovikovPoisson.xuDerivation`, `NovikovPoisson.xuDerivation_map_mul`,
   `NovikovPoisson.star_eq_shiftedRightOpMul_xuDerivation`,
   `NovikovPoisson.xuDerivation_commute_of_map_one`): when `(A, ·)` admits a left identity `e`,
   the linear map `x ↦ e * x - (e * e) · x = e * x - x * e` is a derivation of `(A, ·)` commuting
   with every `e`-fixing Novikov–Poisson endomorphism and reconstructing `star` as
   `x * y = x · ∂ y + ((e * e) · x) · y`.
4. **Tensor products of Novikov–Poisson algebras** (`NovikovPoisson.tensorCdot`,
   `NovikovPoisson.tensorStar`, `NovikovPoisson.IsNovikovPoissonBilin.tensor`,
   `NovikovPoisson.IsNovikovPoissonEnd.tensorMap`): `(x₁ ⊗ x₂) · (y₁ ⊗ y₂) = (x₁ · y₁) ⊗ (x₂ · y₂)`
   and `(x₁ ⊗ x₂) * (y₁ ⊗ y₂) = (x₁ * y₁) ⊗ (x₂ · y₂) + (x₁ · y₁) ⊗ (x₂ * y₂)` equip `A₁ ⊗[R] A₂`
   with a canonical Novikov–Poisson structure functorial in `TensorProduct.map α β`.
5. **Quadratic Novikov algebras, central commutators, and concrete witnesses**
   (`NovikovPoisson.IsQuadraticNovikovBilin`, `NovikovPoisson.novikovCenter`,
   `NovikovPoisson.IsQuadraticNovikovBilin.comm_mem_novikovCenter`): in any left Novikov algebra
   carrying a symmetric nondegenerate invariant `R`-bilinear form, every commutator `y * z - z * y`
   lies in the two-sided annihilator center `novikovCenter star`, forcing two-step nilpotency of the
   sub-adjacent Lie algebra, accompanied by concrete witnesses on `R × R` and `Polynomial R`.

## Main declarations

- `NovikovPoisson.IsLeftNovikovBilin`, `NovikovPoisson.instLeftNovikovRingBilinAlg`,
  `NovikovPoisson.instLeftNovikovAlgebraBilinAlg`, `LeftNovikovAlgebra.isLeftNovikovBilin_mul`.
- `NovikovPoisson.IsCommAssocBilin`, `Algebra.isCommAssocBilin_mul`,
  `NovikovPoisson.IsNovikovPoissonBilin`, `NovikovPoisson.IsNovikovPoissonEnd`.
- `NovikovPoisson.rightOpMul`, `NovikovPoisson.shiftedRightOpMul`,
  `NovikovPoisson.isNovikovPoissonBilin_shiftedRightOpMul_of_derivation`,
  `NovikovPoisson.isNovikovPoissonBilin_rightOpMul_of_derivation`,
  `NovikovPoisson.isNovikovPoissonBilin_mul_rightOpMul_derivation`,
  `NovikovPoisson.isNovikovPoissonBilin_mul_shiftedRightOpMul_derivation`,
  `NovikovPoisson.isAssociative_rightOpMul_of_averaging`,
  `NovikovPoisson.isLeftNovikovBilin_rightOpMul_of_averaging`.
- `NovikovPoisson.star_eq_cdot_star_one`, `NovikovPoisson.cdot_star_one_one_eq_star_one`,
  `NovikovPoisson.xuDerivation`, `NovikovPoisson.xuDerivation_eq_sub`,
  `NovikovPoisson.xuDerivation_map_mul`, `NovikovPoisson.star_eq_shiftedRightOpMul_xuDerivation`,
  `NovikovPoisson.xuDerivation_commute_of_map_one`.
- `NovikovPoisson.tensorCdot`, `NovikovPoisson.tensorStar`,
  `NovikovPoisson.IsCommAssocBilin.tensor`, `NovikovPoisson.IsNovikovPoissonBilin.tensor`,
  `NovikovPoisson.IsNovikovPoissonEnd.tensorMap`.
- `NovikovPoisson.IsQuadraticNovikovBilin`, `NovikovPoisson.novikovCenter`,
  `NovikovPoisson.IsQuadraticNovikovBilin.comm_mem_novikovCenter`,
  `NovikovPoisson.IsQuadraticNovikovBilin.commBracket_commBracket_eq_zero`,
  `NovikovPoisson.dualNumberMul`, `NovikovPoisson.hyperbolicForm`,
  `NovikovPoisson.isQuadraticNovikovBilin_dualNumber`, `NovikovPoisson.polynomialNovikovStar`,
  `NovikovPoisson.isNovikovPoissonBilin_polynomial`,
  `NovikovPoisson.exists_polynomialNovikovStar_ne_comm`.

## References

* Lamei Yuan, Hong You, *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*, arXiv:1204.6373
  (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace NovikovPoisson

/-! ### 1. Bilinear-Map Predicates and Algebra Bridges -/

section Predicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear map `star : A →ₗ[R] A →ₗ[R] A` is *left Novikov* if it satisfies
right-commutativity `(x * y) * z = (x * z) * y` and left-symmetry of the associator
`(x * y) * z - x * (y * z) = (y * x) * z - y * (x * z)`. -/
def IsLeftNovikovBilin (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, star (star x y) z = star (star x z) y) ∧
    (∀ x y z : A, star (star x y) z - star x (star y z) =
      star (star y x) z - star y (star x z))

/-- Definitional unfolding of `NovikovPoisson.IsLeftNovikovBilin`. -/
theorem isLeftNovikovBilin_def (star : A →ₗ[R] A →ₗ[R] A) :
    IsLeftNovikovBilin star ↔
      (∀ x y z : A, star (star x y) z = star (star x z) y) ∧
        (∀ x y z : A, star (star x y) z - star x (star y z) =
          star (star y x) z - star y (star x z)) := Iff.rfl

@[simp, grind =] theorem isLeftNovikovBilin_iff {star : A →ₗ[R] A →ₗ[R] A} :
    IsLeftNovikovBilin star ↔
      (∀ x y z : A, star (star x y) z = star (star x z) y) ∧
        (∀ x y z : A, star (star x y) z - star x (star y z) =
          star (star y x) z - star y (star x z)) := Iff.rfl

/-- Right-commutativity projection `(x * y) * z = (x * z) * y` for `IsLeftNovikovBilin`. -/
theorem IsLeftNovikovBilin.mul_right_comm {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin star) (x y z : A) :
    star (star x y) z = star (star x z) y := h.1 x y z

/-- Left-symmetric associator projection for `IsLeftNovikovBilin`. -/
theorem IsLeftNovikovBilin.assoc_symm {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin star) (x y z : A) :
    star (star x y) z - star x (star y z) = star (star y x) z - star y (star x z) := h.2 x y z

/-- Every left Novikov `R`-bilinear map is left-symmetric (`LinearMap.IsLeftSymmetric`). -/
theorem IsLeftNovikovBilin.isLeftSymmetric {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin star) : LinearMap.IsLeftSymmetric star := h.2

/-- Every left Novikov `R`-bilinear map is Lie-admissible (`LinearMap.IsLieAdmissible`). -/
theorem IsLeftNovikovBilin.isLieAdmissible {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin star) : LinearMap.IsLieAdmissible star :=
  h.isLeftSymmetric.isLieAdmissible

/-- The zero `R`-bilinear map is left Novikov. -/
theorem isLeftNovikovBilin_zero : IsLeftNovikovBilin (0 : A →ₗ[R] A →ₗ[R] A) := by simp

/-- Scalar multiples of a left Novikov `R`-bilinear map remain left Novikov. -/
theorem IsLeftNovikovBilin.smul {star : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin star) (r : R) : IsLeftNovikovBilin (r • star) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, h.mul_right_comm x y z]
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_sub, h.assoc_symm x y z]

/-- A left Novikov `R`-bilinear map `star` equips `LinearMap.BilinAlg star` with a
`LeftNovikovRing` structure. -/
@[instance_reducible]
def instLeftNovikovRingBilinAlg {star : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin star) :
    LeftNovikovRing (LinearMap.BilinAlg star) where
  __ := LinearMap.BilinAlg.leftPreLieRing h.isLeftSymmetric
  mul_right_comm' x y z := by ext; exact h.mul_right_comm x.val y.val z.val

/-- A left Novikov `R`-bilinear map `star` equips `LinearMap.BilinAlg star` with a
`LeftNovikovAlgebra R` structure. -/
@[instance_reducible]
def instLeftNovikovAlgebraBilinAlg {star : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin star) :
    @LeftNovikovAlgebra R (LinearMap.BilinAlg star) _ (instLeftNovikovRingBilinAlg h) :=
  let _ : LeftNovikovRing (LinearMap.BilinAlg star) := instLeftNovikovRingBilinAlg h
  {}

/-- An `R`-bilinear map `cdot : A →ₗ[R] A →ₗ[R] A` is *commutative and associative* if
`x · y = y · x` and `(x · y) · z = x · (y · z)` for all `x, y, z : A`. -/
def IsCommAssocBilin (cdot : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, cdot x y = cdot y x) ∧ (∀ x y z : A, cdot (cdot x y) z = cdot x (cdot y z))

/-- Definitional unfolding of `NovikovPoisson.IsCommAssocBilin`. -/
theorem isCommAssocBilin_def (cdot : A →ₗ[R] A →ₗ[R] A) :
    IsCommAssocBilin cdot ↔
      (∀ x y : A, cdot x y = cdot y x) ∧
        (∀ x y z : A, cdot (cdot x y) z = cdot x (cdot y z)) := Iff.rfl

@[simp, grind =] theorem isCommAssocBilin_iff {cdot : A →ₗ[R] A →ₗ[R] A} :
    IsCommAssocBilin cdot ↔
      (∀ x y : A, cdot x y = cdot y x) ∧
        (∀ x y z : A, cdot (cdot x y) z = cdot x (cdot y z)) := Iff.rfl

/-- Commutativity projection `x · y = y · x` for `IsCommAssocBilin`. -/
theorem IsCommAssocBilin.comm {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) (x y : A) : cdot x y = cdot y x := h.1 x y

/-- Associativity projection `(x · y) · z = x · (y · z)` for `IsCommAssocBilin`. -/
theorem IsCommAssocBilin.assoc {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) (x y z : A) : cdot (cdot x y) z = cdot x (cdot y z) := h.2 x y z

/-- Left-commutativity `x · (y · z) = y · (x · z)` for `IsCommAssocBilin`. -/
theorem IsCommAssocBilin.left_comm {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) (x y z : A) : cdot x (cdot y z) = cdot y (cdot x z) := by
  rw [← h.assoc, h.comm x y, h.assoc]

/-- Right-commutativity `(x · y) · z = (x · z) · y` for `IsCommAssocBilin`. -/
theorem IsCommAssocBilin.right_comm {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) (x y z : A) : cdot (cdot x y) z = cdot (cdot x z) y := by
  rw [h.assoc, h.comm y z, ← h.assoc]

/-- Every commutative associative `R`-bilinear map satisfies `LinearMap.IsAssociative`. -/
theorem IsCommAssocBilin.isAssociative {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) : LinearMap.IsAssociative cdot := h.2

/-- Every commutative associative `R`-bilinear map is left Novikov. -/
theorem IsCommAssocBilin.isLeftNovikovBilin {cdot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin cdot) : IsLeftNovikovBilin cdot := by
  refine ⟨h.right_comm, fun x y z ↦ ?_⟩
  rw [h.assoc x y z, h.assoc y x z, sub_self, sub_self]

/-- The zero `R`-bilinear map is commutative and associative. -/
theorem isCommAssocBilin_zero : IsCommAssocBilin (0 : A →ₗ[R] A →ₗ[R] A) := by simp

/-- A pair `(cdot, star)` of `R`-bilinear operations on `A` forms a *Novikov–Poisson `R`-algebra*
(Xu, 1996/1997) if `cdot` is commutative and associative, `star` is left Novikov, and the two
compatibility identities `(x · y) * z = x · (y * z)` and
`(x * y) · z - x * (y · z) = (y * x) · z - y * (x · z)` hold identically. -/
def IsNovikovPoissonBilin (cdot star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsCommAssocBilin cdot ∧ IsLeftNovikovBilin star ∧
    (∀ x y z : A, star (cdot x y) z = cdot x (star y z)) ∧
    (∀ x y z : A, cdot (star x y) z - star x (cdot y z) =
      cdot (star y x) z - star y (cdot x z))

/-- Definitional unfolding of `NovikovPoisson.IsNovikovPoissonBilin`. -/
theorem isNovikovPoissonBilin_def (cdot star : A →ₗ[R] A →ₗ[R] A) :
    IsNovikovPoissonBilin cdot star ↔
      IsCommAssocBilin cdot ∧ IsLeftNovikovBilin star ∧
        (∀ x y z : A, star (cdot x y) z = cdot x (star y z)) ∧
        (∀ x y z : A, cdot (star x y) z - star x (cdot y z) =
          cdot (star y x) z - star y (cdot x z)) := Iff.rfl

@[simp, grind =] theorem isNovikovPoissonBilin_iff {cdot star : A →ₗ[R] A →ₗ[R] A} :
    IsNovikovPoissonBilin cdot star ↔
      ((∀ x y : A, cdot x y = cdot y x) ∧
        (∀ x y z : A, cdot (cdot x y) z = cdot x (cdot y z))) ∧
        ((∀ x y z : A, star (star x y) z = star (star x z) y) ∧
          (∀ x y z : A, star (star x y) z - star x (star y z) =
            star (star y x) z - star y (star x z))) ∧
        (∀ x y z : A, star (cdot x y) z = cdot x (star y z)) ∧
        (∀ x y z : A, cdot (star x y) z - star x (cdot y z) =
          cdot (star y x) z - star y (cdot x z)) := Iff.rfl

/-- Projection to `IsCommAssocBilin cdot` from `IsNovikovPoissonBilin cdot star`. -/
theorem IsNovikovPoissonBilin.isCommAssocBilin {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) : IsCommAssocBilin cdot := h.1

/-- Projection to `IsLeftNovikovBilin star` from `IsNovikovPoissonBilin cdot star`. -/
theorem IsNovikovPoissonBilin.isLeftNovikovBilin {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) : IsLeftNovikovBilin star := h.2.1

/-- Mixed associativity `(x · y) * z = x · (y * z)` in a Novikov–Poisson algebra. -/
theorem IsNovikovPoissonBilin.star_cdot_assoc {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) (x y z : A) :
    star (cdot x y) z = cdot x (star y z) := h.2.2.1 x y z

/-- Mixed Leibniz symmetry `(x * y) · z - x * (y · z) = (y * x) · z - y * (x · z)` in a
Novikov–Poisson algebra. -/
theorem IsNovikovPoissonBilin.leibniz_symm {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) (x y z : A) :
    cdot (star x y) z - star x (cdot y z) = cdot (star y x) z - star y (cdot x z) := h.2.2.2 x y z

/-- Swapped mixed associativity `(x · y) * z = y · (x * z)` in a Novikov–Poisson algebra. -/
theorem IsNovikovPoissonBilin.star_cdot_comm_left {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) (x y z : A) :
    star (cdot x y) z = cdot y (star x z) := by
  rw [h.isCommAssocBilin.comm x y, h.star_cdot_assoc]

/-- Right-factor interchange `(x * y) · z = (x · z) * y` in a Novikov–Poisson algebra. -/
theorem IsNovikovPoissonBilin.cdot_star_right {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) (x y z : A) :
    cdot (star x y) z = star (cdot x z) y := by
  rw [h.isCommAssocBilin.comm (star x y) z, ← h.star_cdot_assoc, h.isCommAssocBilin.comm z x]

/-- Poisson-Leibniz identity `x * (y · z) - y * (x · z) = [x, y]_* · z` for the sub-adjacent
commutator bracket of `star` in a Novikov–Poisson algebra. -/
theorem IsNovikovPoissonBilin.star_cdot_sub_swap {cdot star : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoissonBilin cdot star) (x y z : A) :
    star x (cdot y z) - star y (cdot x z) = cdot (LinearMap.commBracket star x y) z := by
  have hleib := h.leibniz_symm x y z
  rw [LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply]
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hleib]; abel)

/-- An `R`-linear endomorphism `α : Module.End R A` is a *Novikov–Poisson endomorphism* of
`(cdot, star)` if it preserves both `cdot` and `star`. -/
def IsNovikovPoissonEnd (cdot star : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  (∀ x y : A, α (cdot x y) = cdot (α x) (α y)) ∧ (∀ x y : A, α (star x y) = star (α x) (α y))

/-- Definitional unfolding of `NovikovPoisson.IsNovikovPoissonEnd`. -/
theorem isNovikovPoissonEnd_def (cdot star : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsNovikovPoissonEnd cdot star α ↔
      (∀ x y : A, α (cdot x y) = cdot (α x) (α y)) ∧
        (∀ x y : A, α (star x y) = star (α x) (α y)) := Iff.rfl

@[simp, grind =] theorem isNovikovPoissonEnd_iff {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsNovikovPoissonEnd cdot star α ↔
      (∀ x y : A, α (cdot x y) = cdot (α x) (α y)) ∧
        (∀ x y : A, α (star x y) = star (α x) (α y)) := Iff.rfl

/-- Preservation of `cdot` by a Novikov–Poisson endomorphism. -/
theorem IsNovikovPoissonEnd.map_cdot {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsNovikovPoissonEnd cdot star α) (x y : A) : α (cdot x y) = cdot (α x) (α y) := h.1 x y

/-- Preservation of `star` by a Novikov–Poisson endomorphism. -/
theorem IsNovikovPoissonEnd.map_star {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsNovikovPoissonEnd cdot star α) (x y : A) : α (star x y) = star (α x) (α y) := h.2 x y

/-- The identity endomorphism is a Novikov–Poisson endomorphism. -/
theorem isNovikovPoissonEnd_id (cdot star : A →ₗ[R] A →ₗ[R] A) :
    IsNovikovPoissonEnd cdot star LinearMap.id := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of Novikov–Poisson endomorphisms is a Novikov–Poisson endomorphism. -/
theorem IsNovikovPoissonEnd.comp {cdot star : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (hα : IsNovikovPoissonEnd cdot star α) (hβ : IsNovikovPoissonEnd cdot star β) :
    IsNovikovPoissonEnd cdot star (α ∘ₗ β) :=
  ⟨fun x y ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, hβ.map_cdot, hα.map_cdot],
   fun x y ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, hβ.map_star, hα.map_star]⟩

end Predicates
end NovikovPoisson

section TypeclassBridges
namespace LeftNovikovAlgebra
/-- Every `LeftNovikovAlgebra R B` has a left Novikov multiplication map `LinearMap.mul R B`. -/
theorem isLeftNovikovBilin_mul {R B : Type*} [CommRing R] [LeftNovikovRing B]
    [LeftNovikovAlgebra R B] : NovikovPoisson.IsLeftNovikovBilin (LinearMap.mul R B) :=
  ⟨LeftNovikovRing.mul_right_comm, fun x y z ↦ LeftPreLieRing.assoc_symm x y z⟩
end LeftNovikovAlgebra

namespace Algebra
/-- Every commutative `R`-algebra `B` has a commutative associative multiplication map
`LinearMap.mul R B`. -/
theorem isCommAssocBilin_mul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] :
    NovikovPoisson.IsCommAssocBilin (LinearMap.mul R B) := ⟨mul_comm, mul_assoc⟩
end Algebra
end TypeclassBridges

namespace NovikovPoisson

/-! ### 2. Gel'fand–Dorfman–Filipov–Xu Differential and Averaging Constructions -/

section DifferentialAndAveraging
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Right-operator deformed bilinear multiplication `x * y = cdot x (D y)` associated to an
`R`-bilinear map `cdot` and an `R`-linear endomorphism `D : Module.End R A`. -/
def rightOpMul (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  cdot.compl₂ D

/-- Definitional unfolding of `NovikovPoisson.rightOpMul`. -/
theorem rightOpMul_def (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    rightOpMul cdot D = cdot.compl₂ D := rfl

@[simp, grind =] theorem rightOpMul_apply (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A)
    (x y : A) : rightOpMul cdot D x y = cdot x (D y) := rfl

@[simp] theorem rightOpMul_zero (cdot : A →ₗ[R] A →ₗ[R] A) : rightOpMul cdot 0 = 0 := by
  ext x y; simp

/-- Shifted Filipov–Xu differential bilinear multiplication
`x * y = cdot x (D y) + cdot (cdot a x) y` associated to `cdot`, `D : Module.End R A`, and a
translation element `a : A`. -/
def shiftedRightOpMul (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) (a : A) :
    A →ₗ[R] A →ₗ[R] A :=
  rightOpMul cdot D + cdot ∘ₗ cdot a

/-- Definitional unfolding of `NovikovPoisson.shiftedRightOpMul`. -/
theorem shiftedRightOpMul_def (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) (a : A) :
    shiftedRightOpMul cdot D a = rightOpMul cdot D + cdot ∘ₗ cdot a := rfl

@[simp, grind =] theorem shiftedRightOpMul_apply (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A)
    (a x y : A) : shiftedRightOpMul cdot D a x y = cdot x (D y) + cdot (cdot a x) y := rfl

@[simp] theorem shiftedRightOpMul_zero (cdot : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    shiftedRightOpMul cdot D 0 = rightOpMul cdot D := by ext x y; simp

/-- **Gel'fand–Dorfman–Filipov–Xu construction (shifted form)**: if `cdot` is commutative and
associative and `D : Module.End R A` satisfies the Leibniz derivation law for `cdot`, then for
every translation element `a : A`, `(cdot, shiftedRightOpMul cdot D a)` is a Novikov–Poisson
`R`-algebra. -/
theorem isNovikovPoissonBilin_shiftedRightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {D : Module.End R A} (hCA : IsCommAssocBilin cdot)
    (hD : ∀ x y : A, D (cdot x y) = cdot (D x) y + cdot x (D y)) (a : A) :
    IsNovikovPoissonBilin cdot (shiftedRightOpMul cdot D a) := by
  have hrc : ∀ x y z : A,
      shiftedRightOpMul cdot D a (shiftedRightOpMul cdot D a x y) z =
        shiftedRightOpMul cdot D a (shiftedRightOpMul cdot D a x z) y := fun x y z ↦ by
    simp only [shiftedRightOpMul_apply, map_add, LinearMap.add_apply]
    have t1 : cdot (cdot x (D y)) (D z) = cdot (cdot x (D z)) (D y) := hCA.right_comm x (D y) (D z)
    have t2 : cdot (cdot (cdot a x) y) (D z) = cdot (cdot a (cdot x (D z))) y := by
      rw [hCA.right_comm (cdot a x) y (D z), hCA.assoc a x (D z)]
    have t3 : cdot (cdot a (cdot x (D y))) z = cdot (cdot (cdot a x) z) (D y) := by
      rw [← hCA.assoc a x (D y), hCA.right_comm (cdot a x) (D y) z]
    have t4 : cdot (cdot a (cdot (cdot a x) y)) z = cdot (cdot a (cdot (cdot a x) z)) y := by
      rw [← hCA.assoc a (cdot a x) y, ← hCA.assoc a (cdot a x) z, hCA.right_comm]
    rw [t1, t2, t3, t4]; abel
  have hassoc : ∀ x y z : A,
      shiftedRightOpMul cdot D a (shiftedRightOpMul cdot D a x y) z -
          shiftedRightOpMul cdot D a x (shiftedRightOpMul cdot D a y z) =
        -(cdot (cdot x y) (D (D z) + D (cdot a z))) := fun x y z ↦ by
    have hayz : cdot (cdot a y) z = cdot y (cdot a z) := by rw [hCA.comm a y, hCA.assoc y a z]
    simp only [shiftedRightOpMul_apply, hayz, map_add, LinearMap.add_apply, hD y (D z),
      hD y (cdot a z)]
    have p1 : cdot x (cdot (D y) (D z)) = cdot (cdot x (D y)) (D z) := (hCA.assoc x _ _).symm
    have p2 : cdot x (cdot y (D (D z))) = cdot (cdot x y) (D (D z)) := (hCA.assoc x _ _).symm
    have p3 : cdot x (cdot (D y) (cdot a z)) = cdot (cdot a (cdot x (D y))) z := by
      rw [← hCA.assoc x (D y) (cdot a z), ← hCA.assoc (cdot x (D y)) a z,
        hCA.comm (cdot x (D y)) a]
    have p4 : cdot x (cdot y (D (cdot a z))) = cdot (cdot x y) (D (cdot a z)) :=
      (hCA.assoc x _ _).symm
    have p5 : cdot (cdot a x) (cdot y (D z)) = cdot (cdot (cdot a x) y) (D z) :=
      (hCA.assoc _ _ _).symm
    have p6 : cdot (cdot a x) (cdot y (cdot a z)) = cdot (cdot a (cdot (cdot a x) y)) z := by
      rw [← hCA.assoc (cdot a x) y (cdot a z), ← hCA.assoc _ a z, hCA.comm _ a]
    rw [p1, p2, p3, p4, p5, p6]; abel
  have hleib : ∀ x y z : A,
      cdot (shiftedRightOpMul cdot D a x y) z - shiftedRightOpMul cdot D a x (cdot y z) =
        -cdot (cdot x y) (D z) := fun x y z ↦ by
    simp only [shiftedRightOpMul_apply, hD y z, map_add, LinearMap.add_apply]
    rw [← hCA.assoc x (D y) z, ← hCA.assoc x y (D z), ← hCA.assoc (cdot a x) y z]; abel
  refine isNovikovPoissonBilin_def _ _ |>.mpr ⟨hCA, ⟨hrc, fun x y z ↦ ?_⟩, fun x y z ↦ ?_,
    fun x y z ↦ ?_⟩
  · rw [hassoc x y z, hassoc y x z, hCA.comm x y]
  · simp only [shiftedRightOpMul_apply, map_add]
    rw [hCA.assoc x y (D z), hCA.left_comm a x y, hCA.assoc x (cdot a y) z]
  · rw [hleib x y z, hleib y x z, hCA.comm x y]

/-- **Gel'fand–Dorfman–Xu construction**: if `cdot` is commutative and associative and
`D : Module.End R A` is a derivation of `cdot`, then `(cdot, rightOpMul cdot D)` is a
Novikov–Poisson `R`-algebra. -/
theorem isNovikovPoissonBilin_rightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {D : Module.End R A} (hCA : IsCommAssocBilin cdot)
    (hD : ∀ x y : A, D (cdot x y) = cdot (D x) y + cdot x (D y)) :
    IsNovikovPoissonBilin cdot (rightOpMul cdot D) := by
  simpa only [shiftedRightOpMul_zero] using
    isNovikovPoissonBilin_shiftedRightOpMul_of_derivation hCA hD 0

/-- Specialization of the Gel'fand–Dorfman–Xu construction to a `Derivation R B B` on a
commutative `R`-algebra `B`. -/
theorem isNovikovPoissonBilin_mul_rightOpMul_derivation {B : Type*} [CommRing B] [Algebra R B]
    (D : Derivation R B B) :
    IsNovikovPoissonBilin (LinearMap.mul R B) (rightOpMul (LinearMap.mul R B) D) := by
  refine isNovikovPoissonBilin_rightOpMul_of_derivation Algebra.isCommAssocBilin_mul fun x y ↦ ?_
  simpa only [LinearMap.mul_apply', Derivation.coeFn_coe, smul_eq_mul, mul_comm x (D y),
    mul_comm y (D x), add_comm (D y * x)] using D.leibniz x y

/-- Specialization of the shifted Filipov–Xu construction to a `Derivation R B B` and translation
element `a : B` on a commutative `R`-algebra `B`. -/
theorem isNovikovPoissonBilin_mul_shiftedRightOpMul_derivation {B : Type*} [CommRing B]
    [Algebra R B] (D : Derivation R B B) (a : B) :
    IsNovikovPoissonBilin (LinearMap.mul R B) (shiftedRightOpMul (LinearMap.mul R B) D a) := by
  refine isNovikovPoissonBilin_shiftedRightOpMul_of_derivation Algebra.isCommAssocBilin_mul
    (fun x y ↦ ?_) a
  simpa only [LinearMap.mul_apply', Derivation.coeFn_coe, smul_eq_mul, mul_comm x (D y),
    mul_comm y (D x), add_comm (D y * x)] using D.leibniz x y

/-- If `cdot` is associative and `d : Module.End R A` satisfies the averaging-type identity
`d (cdot x (d y)) = cdot (d x) (d y)`, then `rightOpMul cdot d` is associative. -/
theorem isAssociative_rightOpMul_of_averaging {cdot : A →ₗ[R] A →ₗ[R] A} {d : Module.End R A}
    (hassoc : LinearMap.IsAssociative cdot)
    (hd : ∀ x y : A, d (cdot x (d y)) = cdot (d x) (d y)) :
    LinearMap.IsAssociative (rightOpMul cdot d) := fun x y z ↦ by
  simp only [rightOpMul_apply, hassoc x (d y) (d z), hd y z]

/-- **Averaging Novikov construction** (Yuan–You, 2012): if `cdot` is commutative and associative
and `d : Module.End R A` satisfies `d (cdot x (d y)) = cdot (d x) (d y)`, then
`rightOpMul cdot d` (`x * y = cdot x (d y)`) is a left Novikov `R`-bilinear multiplication. -/
theorem isLeftNovikovBilin_rightOpMul_of_averaging {cdot : A →ₗ[R] A →ₗ[R] A} {d : Module.End R A}
    (hCA : IsCommAssocBilin cdot)
    (hd : ∀ x y : A, d (cdot x (d y)) = cdot (d x) (d y)) :
    IsLeftNovikovBilin (rightOpMul cdot d) :=
  ⟨fun x y z ↦ by simp only [rightOpMul_apply, hCA.right_comm x (d y) (d z)],
   (LinearMap.isLeftSymmetric_of_isAssociative
     (isAssociative_rightOpMul_of_averaging hCA.isAssociative hd))⟩

end DifferentialAndAveraging

/-! ### 3. Xu's Unital Novikov–Poisson Derivation and Structure Theorem -/

section XuUnitalTheorem
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- In a commutative associative `R`-bilinear algebra, any left identity `e` (`∀ x, cdot e x = x`)
is also a right identity (`∀ x, cdot x e = x`). -/
theorem IsCommAssocBilin.cdot_right_id {cdot : A →ₗ[R] A →ₗ[R] A}
    (hCA : IsCommAssocBilin cdot) {e : A} (he : ∀ x : A, cdot e x = x) (x : A) :
    cdot x e = x := by rw [hCA.comm x e, he x]

/-- In a Novikov–Poisson algebra `(cdot, star)` whose commutative associative product `cdot`
admits a left identity `e`, `star x y = cdot x (star e y)` holds for all `x, y : A`. -/
theorem star_eq_cdot_star_one {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) (x y : A) :
    star x y = cdot x (star e y) := by
  rw [← hNP.star_cdot_assoc x e y, hNP.isCommAssocBilin.cdot_right_id he x]

/-- In a Novikov–Poisson algebra `(cdot, star)` with left `cdot`-identity `e`, right
`cdot`-multiplication by `star e e` equals right `star`-multiplication by `e`. -/
theorem cdot_star_one_one_eq_star_one {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) (x : A) :
    cdot x (star e e) = star x e :=
  (star_eq_cdot_star_one hNP he x e).symm

/-- **Xu's linear operator** `x ↦ star e x - cdot (star e e) x` associated to two `R`-bilinear
maps `cdot, star` and an element `e : A`. -/
def xuDerivation (cdot star : A →ₗ[R] A →ₗ[R] A) (e : A) : Module.End R A :=
  star e - cdot (star e e)

/-- Definitional unfolding of `NovikovPoisson.xuDerivation`. -/
theorem xuDerivation_def (cdot star : A →ₗ[R] A →ₗ[R] A) (e : A) :
    xuDerivation cdot star e = star e - cdot (star e e) := rfl

@[simp, grind =] theorem xuDerivation_apply (cdot star : A →ₗ[R] A →ₗ[R] A) (e x : A) :
    xuDerivation cdot star e x = star e x - cdot (star e e) x := rfl

/-- In a Novikov–Poisson algebra `(cdot, star)` with left `cdot`-identity `e`, Xu's operator equals
the commutator with `e` under `star`: `xuDerivation cdot star e x = star e x - star x e`. -/
theorem xuDerivation_eq_sub {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) (x : A) :
    xuDerivation cdot star e x = star e x - star x e := by
  rw [xuDerivation_apply, hNP.isCommAssocBilin.comm (star e e) x,
    cdot_star_one_one_eq_star_one hNP he x]

/-- In a Novikov–Poisson algebra `(cdot, star)` with left `cdot`-identity `e`, `xuDerivation`
vanishes on `e`. -/
theorem xuDerivation_apply_one {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) :
    xuDerivation cdot star e e = 0 := by rw [xuDerivation_eq_sub hNP he e, sub_self]

/-- **Xu's unital Novikov–Poisson derivation theorem** (Xu, *J. Algebra* 190 (1997)): in any
Novikov–Poisson `R`-algebra `(cdot, star)` whose commutative associative product `cdot` admits a
left identity `e`, `xuDerivation cdot star e` is an `R`-linear derivation of `cdot`. -/
theorem xuDerivation_map_mul {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) (x y : A) :
    xuDerivation cdot star e (cdot x y) =
      cdot (xuDerivation cdot star e x) y + cdot x (xuDerivation cdot star e y) := by
  have hleib := hNP.leibniz_symm e x y
  rw [he y, star_eq_cdot_star_one hNP he x y, ← cdot_star_one_one_eq_star_one hNP he x,
    hNP.isCommAssocBilin.comm x (star e e)] at hleib
  have hassoc : cdot (star e e) (cdot x y) = cdot x (cdot (star e e) y) :=
    hNP.isCommAssocBilin.left_comm (star e e) x y
  simp only [xuDerivation_apply, map_sub, LinearMap.sub_apply, hassoc]
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hleib]; abel)

/-- **Xu's unital Novikov–Poisson structure theorem** (Xu, *J. Algebra* 190 (1997)): every
Novikov–Poisson `R`-algebra `(cdot, star)` admitting a left `cdot`-identity `e` coincides with the
shifted Filipov–Xu construction `shiftedRightOpMul cdot (xuDerivation cdot star e) (star e e)`. -/
theorem star_eq_shiftedRightOpMul_xuDerivation {cdot star : A →ₗ[R] A →ₗ[R] A}
    (hNP : IsNovikovPoissonBilin cdot star) {e : A} (he : ∀ x : A, cdot e x = x) :
    star = shiftedRightOpMul cdot (xuDerivation cdot star e) (star e e) := by
  ext x y
  rw [shiftedRightOpMul_apply, xuDerivation_apply, map_sub, star_eq_cdot_star_one hNP he x y,
    ← hNP.isCommAssocBilin.assoc x (star e e) y, hNP.isCommAssocBilin.comm x (star e e)]
  abel

/-- Any Novikov–Poisson endomorphism `α` fixing `e` (`α e = e`) commutes with
`xuDerivation cdot star e`. -/
theorem xuDerivation_commute_of_map_one {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {e : A} (hα : IsNovikovPoissonEnd cdot star α) (he : α e = e) :
    Commute α (xuDerivation cdot star e) := by
  ext x; simp only [mul_apply_eq_comp, xuDerivation_apply, map_sub, hα.map_star, hα.map_cdot, he]

end XuUnitalTheorem

/-! ### 4. Tensor Products of Novikov–Poisson Algebras -/

section TensorProduct
open TensorProduct

variable {R A₁ A₂ : Type*} [CommRing R]
variable [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

/-- Tensor product commutative associative multiplication on `A₁ ⊗[R] A₂`, characterized on pure
tensors by `(x₁ ⊗ₜ x₂) · (y₁ ⊗ₜ y₂) = cdot₁ x₁ y₁ ⊗ₜ cdot₂ x₂ y₂`. -/
def tensorCdot (cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) :=
  TensorProduct.map₂ cdot₁ cdot₂

/-- Definitional unfolding of `NovikovPoisson.tensorCdot`. -/
theorem tensorCdot_def (cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    tensorCdot cdot₁ cdot₂ = TensorProduct.map₂ cdot₁ cdot₂ := rfl

@[simp, grind =] theorem tensorCdot_tmul (cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ y₁ : A₁) (x₂ y₂ : A₂) :
    tensorCdot cdot₁ cdot₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) = cdot₁ x₁ y₁ ⊗ₜ[R] cdot₂ x₂ y₂ := rfl

/-- Tensor product Novikov multiplication on `A₁ ⊗[R] A₂` (Xu, 1996/1997), characterized on pure
tensors by `(x₁ ⊗ₜ x₂) * (y₁ ⊗ₜ y₂) = star₁ x₁ y₁ ⊗ₜ cdot₂ x₂ y₂ + cdot₁ x₁ y₁ ⊗ₜ star₂ x₂ y₂`. -/
def tensorStar (cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) :=
  TensorProduct.map₂ star₁ cdot₂ + TensorProduct.map₂ cdot₁ star₂

/-- Definitional unfolding of `NovikovPoisson.tensorStar`. -/
theorem tensorStar_def (cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    tensorStar cdot₁ star₁ cdot₂ star₂ =
      TensorProduct.map₂ star₁ cdot₂ + TensorProduct.map₂ cdot₁ star₂ := rfl

@[simp, grind =] theorem tensorStar_tmul (cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ y₁ : A₁) (x₂ y₂ : A₂) :
    tensorStar cdot₁ star₁ cdot₂ star₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) =
      star₁ x₁ y₁ ⊗ₜ[R] cdot₂ x₂ y₂ + cdot₁ x₁ y₁ ⊗ₜ[R] star₂ x₂ y₂ := rfl

private def trilinLeft {M : Type*} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.llcomp R M M (M →ₗ[R] M) f ∘ₗ g

private def trilinRight {M : Type*} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  (LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M)).flip g ∘ₗ (LinearMap.llcomp R M M M ∘ₗ f)

private def trilinSwapRight {M : Type*} [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M where
  toFun x := (T x).flip
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma tensor_bilin_ext {P : Type*} [AddCommGroup P] [Module R P]
    {B₁ B₂ : (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] P}
    (h : ∀ x₁ x₂ y₁ y₂, B₁ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) = B₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂)) :
    B₁ = B₂ :=
  TensorProduct.ext' fun x₁ x₂ ↦ TensorProduct.ext' fun y₁ y₂ ↦ h x₁ x₂ y₁ y₂

private lemma tensor_trilin_ext {P : Type*} [AddCommGroup P] [Module R P]
    {T₁ T₂ : (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] P}
    (h : ∀ x₁ x₂ y₁ y₂ z₁ z₂,
      T₁ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (z₁ ⊗ₜ[R] z₂) =
        T₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (z₁ ⊗ₜ[R] z₂)) :
    T₁ = T₂ :=
  TensorProduct.ext' fun x₁ x₂ ↦ TensorProduct.ext' fun y₁ y₂ ↦
    TensorProduct.ext' fun z₁ z₂ ↦ h x₁ x₂ y₁ y₂ z₁ z₂

/-- The tensor product of two commutative associative `R`-bilinear multiplications is commutative
and associative. -/
theorem IsCommAssocBilin.tensor {cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsCommAssocBilin cdot₁) (h₂ : IsCommAssocBilin cdot₂) :
    IsCommAssocBilin (tensorCdot cdot₁ cdot₂) := by
  have hcomm_map : tensorCdot cdot₁ cdot₂ = (tensorCdot cdot₁ cdot₂).flip :=
    tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
      simp only [LinearMap.flip_apply, tensorCdot_tmul, h₁.comm x₁ y₁, h₂.comm x₂ y₂]
  have hassoc_map :
      trilinLeft (tensorCdot cdot₁ cdot₂) (tensorCdot cdot₁ cdot₂) =
        trilinRight (tensorCdot cdot₁ cdot₂) (tensorCdot cdot₁ cdot₂) :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change tensorCdot cdot₁ cdot₂ (tensorCdot cdot₁ cdot₂ (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (z₁ ⊗ₜ z₂) =
        tensorCdot cdot₁ cdot₂ (x₁ ⊗ₜ x₂) (tensorCdot cdot₁ cdot₂ (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂))
      simp only [tensorCdot_tmul, h₁.assoc x₁ y₁ z₁, h₂.assoc x₂ y₂ z₂]
  exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcomm_map x) y,
    fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hassoc_map x) y) z⟩

/-- **Xu's tensor product theorem** (Xu, *J. Algebra* 185 (1996) and *J. Algebra* 190 (1997)):
the tensor product `(tensorCdot cdot₁ cdot₂, tensorStar cdot₁ star₁ cdot₂ star₂)` of two
Novikov–Poisson `R`-algebras is a Novikov–Poisson `R`-algebra. -/
theorem IsNovikovPoissonBilin.tensor {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsNovikovPoissonBilin cdot₁ star₁) (h₂ : IsNovikovPoissonBilin cdot₂ star₂) :
    IsNovikovPoissonBilin (tensorCdot cdot₁ cdot₂) (tensorStar cdot₁ star₁ cdot₂ star₂) := by
  let cdot := tensorCdot cdot₁ cdot₂
  let star := tensorStar cdot₁ star₁ cdot₂ star₂
  have hrc_map : trilinLeft star star = trilinSwapRight (trilinLeft star star) :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change star (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (z₁ ⊗ₜ z₂) =
        star (star (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂)) (y₁ ⊗ₜ y₂)
      simp only [star, tensorStar_tmul, map_add, LinearMap.add_apply]
      rw [h₁.isLeftNovikovBilin.mul_right_comm x₁ y₁ z₁,
        h₂.isCommAssocBilin.right_comm x₂ y₂ z₂,
        h₁.isCommAssocBilin.right_comm x₁ y₁ z₁,
        h₂.isLeftNovikovBilin.mul_right_comm x₂ y₂ z₂,
        h₁.cdot_star_right x₁ y₁ z₁, h₂.star_cdot_comm_left x₂ y₂ z₂,
        h₂.isCommAssocBilin.comm y₂ (star₂ x₂ z₂),
        h₁.cdot_star_right x₁ z₁ y₁, h₂.star_cdot_comm_left x₂ z₂ y₂,
        h₂.isCommAssocBilin.comm z₂ (star₂ x₂ y₂)]
      abel
  have hls_map :
      trilinLeft star star - trilinRight star star =
        (trilinLeft star star - trilinRight star star).flip :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      have key : ∀ a₁ b₁ : A₁, ∀ a₂ b₂ : A₂,
          star (star (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) (z₁ ⊗ₜ[R] z₂) -
              star (a₁ ⊗ₜ[R] a₂) (star (b₁ ⊗ₜ[R] b₂) (z₁ ⊗ₜ[R] z₂)) =
            (star₁ (star₁ a₁ b₁) z₁ - star₁ a₁ (star₁ b₁ z₁)) ⊗ₜ[R] cdot₂ (cdot₂ a₂ b₂) z₂ +
              (cdot₁ (star₁ a₁ b₁) z₁ - star₁ a₁ (cdot₁ b₁ z₁)) ⊗ₜ[R] star₂ (cdot₂ a₂ b₂) z₂ +
              star₁ (cdot₁ a₁ b₁) z₁ ⊗ₜ[R] (cdot₂ (star₂ a₂ b₂) z₂ - star₂ a₂ (cdot₂ b₂ z₂)) +
              cdot₁ (cdot₁ a₁ b₁) z₁ ⊗ₜ[R] (star₂ (star₂ a₂ b₂) z₂ - star₂ a₂ (star₂ b₂ z₂)) := by
        intro a₁ b₁ a₂ b₂
        simp only [star, tensorStar_tmul, map_add, LinearMap.add_apply, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub]
        rw [← h₂.isCommAssocBilin.assoc a₂ b₂ z₂, ← h₁.isCommAssocBilin.assoc a₁ b₁ z₁,
          ← h₂.star_cdot_assoc a₂ b₂ z₂, ← h₁.star_cdot_assoc a₁ b₁ z₁]
        abel
      change star (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (z₁ ⊗ₜ z₂) -
          star (x₁ ⊗ₜ x₂) (star (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂)) =
        star (star (y₁ ⊗ₜ y₂) (x₁ ⊗ₜ x₂)) (z₁ ⊗ₜ z₂) -
          star (y₁ ⊗ₜ y₂) (star (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂))
      rw [key x₁ y₁ x₂ y₂, key y₁ x₁ y₂ x₂,
        h₁.isLeftNovikovBilin.assoc_symm x₁ y₁ z₁, h₂.isCommAssocBilin.comm x₂ y₂,
        h₁.leibniz_symm x₁ y₁ z₁, h₁.isCommAssocBilin.comm x₁ y₁,
        h₂.leibniz_symm x₂ y₂ z₂, h₂.isLeftNovikovBilin.assoc_symm x₂ y₂ z₂]
  have hnp1_map : trilinLeft star cdot = trilinRight cdot star :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change star (cdot (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (z₁ ⊗ₜ z₂) =
        cdot (x₁ ⊗ₜ x₂) (star (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂))
      simp only [cdot, star, tensorCdot_tmul, tensorStar_tmul, map_add]
      rw [h₁.star_cdot_assoc x₁ y₁ z₁, h₂.isCommAssocBilin.assoc x₂ y₂ z₂,
        h₁.isCommAssocBilin.assoc x₁ y₁ z₁, h₂.star_cdot_assoc x₂ y₂ z₂]
  have hnp2_map :
      trilinLeft cdot star - trilinRight star cdot =
        (trilinLeft cdot star - trilinRight star cdot).flip :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      have key : ∀ a₁ b₁ : A₁, ∀ a₂ b₂ : A₂,
          cdot (star (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) (z₁ ⊗ₜ[R] z₂) -
              star (a₁ ⊗ₜ[R] a₂) (cdot (b₁ ⊗ₜ[R] b₂) (z₁ ⊗ₜ[R] z₂)) =
            (cdot₁ (star₁ a₁ b₁) z₁ - star₁ a₁ (cdot₁ b₁ z₁)) ⊗ₜ[R] cdot₂ (cdot₂ a₂ b₂) z₂ +
              cdot₁ (cdot₁ a₁ b₁) z₁ ⊗ₜ[R] (cdot₂ (star₂ a₂ b₂) z₂ - star₂ a₂ (cdot₂ b₂ z₂)) := by
        intro a₁ b₁ a₂ b₂
        simp only [cdot, star, tensorCdot_tmul, tensorStar_tmul, map_add, LinearMap.add_apply,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        rw [← h₂.isCommAssocBilin.assoc a₂ b₂ z₂, ← h₁.isCommAssocBilin.assoc a₁ b₁ z₁]
        abel
      change cdot (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (z₁ ⊗ₜ z₂) -
          star (x₁ ⊗ₜ x₂) (cdot (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂)) =
        cdot (star (y₁ ⊗ₜ y₂) (x₁ ⊗ₜ x₂)) (z₁ ⊗ₜ z₂) -
          star (y₁ ⊗ₜ y₂) (cdot (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂))
      rw [key x₁ y₁ x₂ y₂, key y₁ x₁ y₂ x₂, h₁.leibniz_symm x₁ y₁ z₁,
        h₂.isCommAssocBilin.comm x₂ y₂, h₁.isCommAssocBilin.comm x₁ y₁, h₂.leibniz_symm x₂ y₂ z₂]
  refine isNovikovPoissonBilin_def cdot star |>.mpr ⟨h₁.isCommAssocBilin.tensor h₂.isCommAssocBilin,
    ⟨fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hrc_map x) y) z,
     fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hls_map x) y) z⟩,
    fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hnp1_map x) y) z,
    fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hnp2_map x) y) z⟩

/-- If `α` and `β` are Novikov–Poisson endomorphisms of `(cdot₁, star₁)` and `(cdot₂, star₂)`,
then `TensorProduct.map α β` is a Novikov–Poisson endomorphism of their tensor product. -/
theorem IsNovikovPoissonEnd.tensorMap {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α : Module.End R A₁} {β : Module.End R A₂}
    (hα : IsNovikovPoissonEnd cdot₁ star₁ α) (hβ : IsNovikovPoissonEnd cdot₂ star₂ β) :
    IsNovikovPoissonEnd (tensorCdot cdot₁ cdot₂) (tensorStar cdot₁ star₁ cdot₂ star₂)
      (TensorProduct.map α β) := by
  let φ := TensorProduct.map α β
  let cdot := tensorCdot cdot₁ cdot₂
  let star := tensorStar cdot₁ star₁ cdot₂ star₂
  have hcdot : LinearMap.compr₂ cdot φ = (cdot.compl₂ φ) ∘ₗ φ :=
    tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
      change φ (cdot (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) = cdot (φ (x₁ ⊗ₜ x₂)) (φ (y₁ ⊗ₜ y₂))
      simp only [φ, cdot, tensorCdot_tmul, TensorProduct.map_tmul, hα.map_cdot, hβ.map_cdot]
  have hstar : LinearMap.compr₂ star φ = (star.compl₂ φ) ∘ₗ φ :=
    tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
      change φ (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) = star (φ (x₁ ⊗ₜ x₂)) (φ (y₁ ⊗ₜ y₂))
      simp only [φ, star, tensorStar_tmul, map_add, TensorProduct.map_tmul, hα.map_star,
        hβ.map_cdot, hα.map_cdot, hβ.map_star]
  exact ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcdot x) y,
    fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hstar x) y⟩

end TensorProduct

/-! ### 5. Quadratic Novikov Algebras, Central Commutators, and Concrete Witnesses -/

section QuadraticNovikov
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A pair `(star, B)` on an `R`-module `A` forms a *quadratic Novikov `R`-algebra*
(Bordemann, 1997; Zhu–Chen, 2007) if `star` is a left Novikov `R`-bilinear multiplication and
`B : LinearMap.BilinForm R A` is symmetric, nondegenerate, and invariant (`B (x * y) z =
B x (y * z)`). -/
def IsQuadraticNovikovBilin (star : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) : Prop :=
  IsLeftNovikovBilin star ∧ B.IsSymm ∧ B.Nondegenerate ∧
    (∀ x y z : A, B (star x y) z = B x (star y z))

/-- Definitional unfolding of `NovikovPoisson.IsQuadraticNovikovBilin`. -/
theorem isQuadraticNovikovBilin_def (star : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsQuadraticNovikovBilin star B ↔
      IsLeftNovikovBilin star ∧ B.IsSymm ∧ B.Nondegenerate ∧
        (∀ x y z : A, B (star x y) z = B x (star y z)) := Iff.rfl

@[grind =] theorem isQuadraticNovikovBilin_iff {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} :
    IsQuadraticNovikovBilin star B ↔
      IsLeftNovikovBilin star ∧ B.IsSymm ∧ B.Nondegenerate ∧
        (∀ x y z : A, B (star x y) z = B x (star y z)) := Iff.rfl

/-- Projection to `IsLeftNovikovBilin star` from `IsQuadraticNovikovBilin star B`. -/
theorem IsQuadraticNovikovBilin.isLeftNovikovBilin {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikovBilin star B) :
    IsLeftNovikovBilin star := h.1

/-- Projection to `B.IsSymm` from `IsQuadraticNovikovBilin star B`. -/
theorem IsQuadraticNovikovBilin.isSymm {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikovBilin star B) : B.IsSymm := h.2.1

/-- Projection to `B.Nondegenerate` from `IsQuadraticNovikovBilin star B`. -/
theorem IsQuadraticNovikovBilin.nondegenerate {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikovBilin star B) : B.Nondegenerate :=
  h.2.2.1

/-- Associative invariance `B (star x y) z = B x (star y z)` of a quadratic Novikov form. -/
theorem IsQuadraticNovikovBilin.invariant {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikovBilin star B) (x y z : A) :
    B (star x y) z = B x (star y z) := h.2.2.2 x y z

/-- In any quadratic Novikov algebra, `B` is invariant under the sub-adjacent Lie bracket:
`B ([x, y]_*) z = B x ([y, z]_*)`. -/
theorem IsQuadraticNovikovBilin.apply_commBracket {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticNovikovBilin star B) (x y z : A) :
    B (LinearMap.commBracket star x y) z = B x (LinearMap.commBracket star y z) := by
  simp only [LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply]
  rw [h.invariant x y z, h.isSymm.eq (star y x) z, ← h.invariant z y x,
    h.isSymm.eq (star z y) x]

/-- Two-sided annihilator center `{x : A | ∀ y : A, star x y = 0 ∧ star y x = 0}` of an
`R`-bilinear multiplication `star` as an `R`-submodule of `A`. -/
def novikovCenter (star : A →ₗ[R] A →ₗ[R] A) : Submodule R A where
  carrier := {x : A | ∀ y : A, star x y = 0 ∧ star y x = 0}
  zero_mem' y := by simp
  add_mem' {x₁ x₂} hx₁ hx₂ y := by simp [(hx₁ y).1, (hx₂ y).1, (hx₁ y).2, (hx₂ y).2]
  smul_mem' r {x} hx y := by simp [(hx y).1, (hx y).2]

/-- Definitional carrier characterization of `NovikovPoisson.novikovCenter`. -/
theorem novikovCenter_def (star : A →ₗ[R] A →ₗ[R] A) :
    (novikovCenter star : Set A) = {x : A | ∀ y : A, star x y = 0 ∧ star y x = 0} := rfl

@[simp, grind =] theorem mem_novikovCenter_iff {star : A →ₗ[R] A →ₗ[R] A} {x : A} :
    x ∈ novikovCenter star ↔ ∀ y : A, star x y = 0 ∧ star y x = 0 := Iff.rfl

/-- Left annihilation `star x y = 0` for `x ∈ novikovCenter star`. -/
theorem star_eq_zero_left_of_mem_novikovCenter {star : A →ₗ[R] A →ₗ[R] A} {x : A}
    (hx : x ∈ novikovCenter star) (y : A) : star x y = 0 := (hx y).1

/-- Right annihilation `star y x = 0` for `x ∈ novikovCenter star`. -/
theorem star_eq_zero_right_of_mem_novikovCenter {star : A →ₗ[R] A →ₗ[R] A} {x : A}
    (hx : x ∈ novikovCenter star) (y : A) : star y x = 0 := (hx y).2

/-- Every element of `novikovCenter star` lies in the Lie center of `LinearMap.commBracket star`. -/
theorem commBracket_eq_zero_of_mem_novikovCenter {star : A →ₗ[R] A →ₗ[R] A} {x : A}
    (hx : x ∈ novikovCenter star) (y : A) : LinearMap.commBracket star x y = 0 := by
  rw [LinearMap.commBracket_apply, (hx y).1, (hx y).2, sub_self]

/-- **Zhu–Chen central-commutator theorem** (Bordemann, 1997; Zhu–Chen, 2007): in any quadratic
Novikov `R`-algebra `(star, B)`, every commutator `star y z - star z y` belongs to
`novikovCenter star`. -/
theorem IsQuadraticNovikovBilin.comm_mem_novikovCenter {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : IsQuadraticNovikovBilin star B) (y z : A) :
    star y z - star z y ∈ novikovCenter star := by
  have hright : ∀ x : A, star x (star y z - star z y) = 0 := fun x ↦ by
    refine hQ.nondegenerate.1 _ fun w ↦ ?_
    have hls : star (star y z) w - star (star z y) w = star y (star z w) - star z (star y w) := by
      have h := hQ.isLeftNovikovBilin.assoc_symm y z w
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
    calc
      B (star x (star y z - star z y)) w
          = B x (star (star y z - star z y) w) := hQ.invariant _ _ _
      _ = B x (star (star y z) w - star (star z y) w) := by rw [map_sub, LinearMap.sub_apply]
      _ = B x (star y (star z w) - star z (star y w)) := by rw [hls]
      _ = B (star (star x y) z) w - B (star (star x z) y) w := by
            rw [map_sub, ← hQ.invariant x y (star z w), ← hQ.invariant x z (star y w),
              ← hQ.invariant (star x y) z w, ← hQ.invariant (star x z) y w]
      _ = 0 := by rw [hQ.isLeftNovikovBilin.mul_right_comm x y z, sub_self]
  refine mem_novikovCenter_iff.mpr fun x ↦ ⟨?_, hright x⟩
  refine hQ.nondegenerate.1 _ fun w ↦ ?_
  rw [hQ.invariant, hQ.isSymm.eq _ (star x w), hQ.invariant, hright w, map_zero]

/-- Two-step nilpotency of the sub-adjacent Lie algebra of any quadratic Novikov `R`-algebra:
`[x, [y, z]_*]_* = 0`. -/
theorem IsQuadraticNovikovBilin.commBracket_commBracket_eq_zero {star : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : IsQuadraticNovikovBilin star B) (x y z : A) :
    LinearMap.commBracket star x (LinearMap.commBracket star y z) = 0 := by
  have hmem := hQ.comm_mem_novikovCenter y z
  rw [LinearMap.commBracket_apply, LinearMap.commBracket_apply, (hmem x).2, (hmem x).1, sub_self]

end QuadraticNovikov

/-! ### 6. Characteristic-Free Concrete Witnesses -/

section ConcreteWitnesses
variable (R : Type*) [CommRing R]

/-- Dual-number `R`-bilinear multiplication `(a, b) * (c, d) = (a * c, a * d + b * c)` on
`R × R`. -/
def dualNumberMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun r y ↦ by ext <;> simp <;> ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp <;> ring
  map_smul' r x := by apply LinearMap.ext; intro y; ext <;> simp <;> ring

/-- Definitional evaluation of `NovikovPoisson.dualNumberMul` on pairs. -/
theorem dualNumberMul_def (x y : R × R) :
    dualNumberMul R x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

@[simp, grind =] theorem dualNumberMul_apply (x y : R × R) :
    dualNumberMul R x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

/-- Symmetric hyperbolic (anti-diagonal) `R`-bilinear form `B (a, b) (c, d) = a * d + b * c` on
`R × R`. -/
def hyperbolicForm : LinearMap.BilinForm R (R × R) where
  toFun x :=
    { toFun := fun y ↦ x.1 * y.2 + x.2 * y.1
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp; ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; simp; ring
  map_smul' r x := by apply LinearMap.ext; intro y; simp; ring

/-- Definitional evaluation of `NovikovPoisson.hyperbolicForm` on pairs. -/
theorem hyperbolicForm_def (x y : R × R) :
    hyperbolicForm R x y = x.1 * y.2 + x.2 * y.1 := rfl

@[simp, grind =] theorem hyperbolicForm_apply (x y : R × R) :
    hyperbolicForm R x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- `dualNumberMul R` is commutative and associative over every commutative ring `R`. -/
theorem isCommAssocBilin_dualNumberMul : IsCommAssocBilin (dualNumberMul R) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> (ext <;> simp <;> ring)

/-- `hyperbolicForm R` is symmetric over every commutative ring `R`. -/
theorem isSymm_hyperbolicForm : (hyperbolicForm R).IsSymm :=
  ⟨fun x y ↦ by simp only [hyperbolicForm_apply]; ring⟩

/-- `hyperbolicForm R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_hyperbolicForm : (hyperbolicForm R).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (hyperbolicForm R) := fun x hx ↦ by
    have hx1 : x.1 = 0 := by simpa using hx (0, 1)
    have hx2 : x.2 = 0 := by simpa using hx (1, 0)
    exact Prod.ext hx1 hx2
  exact ⟨hleft, fun y hy ↦ hleft y fun z ↦ by rw [(isSymm_hyperbolicForm R).eq y z]; exact hy z⟩

/-- `(dualNumberMul R, hyperbolicForm R)` is a quadratic Novikov `R`-algebra over every
commutative ring `R`. -/
theorem isQuadraticNovikovBilin_dualNumber :
    IsQuadraticNovikovBilin (dualNumberMul R) (hyperbolicForm R) :=
  ⟨(isCommAssocBilin_dualNumberMul R).isLeftNovikovBilin, isSymm_hyperbolicForm R,
    nondegenerate_hyperbolicForm R, fun x y z ↦ by
      simp only [hyperbolicForm_apply, dualNumberMul_apply]; ring⟩

/-- Over any nontrivial commutative ring `R`, `dualNumberMul R` and `hyperbolicForm R` are both
nonzero. -/
theorem dualNumber_quadratic_witness_ne_zero [Nontrivial R] :
    dualNumberMul R ≠ 0 ∧ hyperbolicForm R ≠ 0 := by
  refine ⟨fun h ↦ ?_, (nondegenerate_hyperbolicForm R).ne_zero⟩
  have h1 : (dualNumberMul R (1, 0) (1, 0)).1 = 0 := by rw [h]; rfl
  simp only [dualNumberMul_apply, mul_one] at h1
  exact one_ne_zero h1

/-- Canonical Witt-type Novikov multiplication `f * g = f * derivative g` on `Polynomial R`. -/
noncomputable def polynomialNovikovStar : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R :=
  rightOpMul (LinearMap.mul R (Polynomial R)) (Polynomial.derivative' (R := R))

/-- Definitional unfolding of `NovikovPoisson.polynomialNovikovStar`. -/
theorem polynomialNovikovStar_def :
    polynomialNovikovStar R =
      rightOpMul (LinearMap.mul R (Polynomial R)) (Polynomial.derivative' (R := R)) := rfl

@[simp, grind =] theorem polynomialNovikovStar_apply (f g : Polynomial R) :
    polynomialNovikovStar R f g = f * Polynomial.derivative g := rfl

/-- `(LinearMap.mul R (Polynomial R), polynomialNovikovStar R)` is a Novikov–Poisson `R`-algebra
over every commutative ring `R`. -/
theorem isNovikovPoissonBilin_polynomial :
    IsNovikovPoissonBilin (LinearMap.mul R (Polynomial R)) (polynomialNovikovStar R) :=
  isNovikovPoissonBilin_mul_rightOpMul_derivation (Polynomial.derivative' (R := R))

/-- Applying `xuDerivation` at the identity `1 : Polynomial R` to the polynomial Novikov–Poisson
algebra recovers `Polynomial.derivative`. -/
@[simp] theorem xuDerivation_polynomialNovikovStar :
    xuDerivation (LinearMap.mul R (Polynomial R)) (polynomialNovikovStar R) (1 : Polynomial R) =
      Polynomial.derivative := by
  apply LinearMap.ext; intro f
  simp only [xuDerivation_apply, LinearMap.mul_apply', polynomialNovikovStar_apply,
    Polynomial.derivative_one, mul_zero, zero_mul, one_mul, sub_zero]

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), the Novikov–Poisson
algebra on `Polynomial R` has a non-commutative Novikov product `polynomialNovikovStar R`. -/
theorem exists_polynomialNovikovStar_ne_comm [Nontrivial R] :
    ∃ f g : Polynomial R, polynomialNovikovStar R f g ≠ polynomialNovikovStar R g f := by
  refine ⟨1, Polynomial.X, fun h ↦ ?_⟩
  simp only [polynomialNovikovStar_apply, Polynomial.derivative_X, Polynomial.derivative_one,
    mul_one, mul_zero] at h
  exact one_ne_zero h

end ConcreteWitnesses

end NovikovPoisson
