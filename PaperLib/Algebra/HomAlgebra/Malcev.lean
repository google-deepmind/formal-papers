module

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Ring

/-!
# Hom-Lie Algebras, Hom-Malcev Algebras, and Non-Morphic Twisting

Foundational theory of Hom-bracket algebras, Hom-Lie algebras, Hom-Malcev algebras, morphisms,
invariant subalgebra restrictions, Yau twisting, and non-morphic twisting via cyclic morphism
defects over arbitrary commutative rings `R`:

1. **Hom-bracket algebras (`HomBracketAlgebra`)**: an `R`-module equipped with a twisting
   endomorphism `twist : M →ₗ[R] M` (via `HomModule R M`) and an alternating `R`-bilinear
   bracket `bracket : M →ₗ[R] M →ₗ[R] M` (`bracket x x = 0`).
2. **Hom-Jacobiator, Hom-Lie, Hom-Malcev, and multiplicativity**: `homJacobiator`,
   `IsHomLie`, `IsHomMalcev`, `IsMultiplicative`, and `IsHomLie.toIsHomMalcev`.
3. **Canonical embeddings**: `ofLieAlgebra`, `ofMalcevAlgebra`, and `ofCommutator`, identifying
   the Hom-Jacobiator of `ofMalcevAlgebra R M` with `-malcevJacobian`.
4. **Twisting and the non-morphic cyclic-defect theorem**: `twistBy`, `morphDefect`, Yau's
   twisting theorems (`IsHomLie.twistBy_of_map_bracket`, `IsHomMalcev.twistBy_of_map_bracket`),
   and the cyclic-defect formula
   `((ofMalcevAlgebra R M).twistBy α).homJacobiator x y z = -α (α (malcevJacobian x y z))`,
   yielding `isHomLie_ofLieAlgebra_twistBy_of_cyclic` and the exact Hom-Malcev criterion
   `isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic`.
5. **Morphisms and invariant subalgebras**: `HomBracketHom` and `HomBracketAlgebra.restrict` with
   `subtypeHom` and preservation of `IsHomLie`, `IsHomMalcev`, and `IsMultiplicative`.
6. **Domain-authentic witnesses**:
   - Positive Lie commutator witness `matrixTraceTwist` (`A ↦ A + tr(A) • 1`) on
     `Matrix (Fin 3) (Fin 3) ℚ`, where `morphDefect ≡ 0` and `(ofCommutator ...).twistBy α`
     is Hom-Lie despite `α (1 * 1) ≠ α 1 * α 1`.
   - Sharpness counterexample `SagleMalcev4 ℚ` with `α = diag(-1, 2, 1, 1)`, where cyclic
     `morphDefect` holds identically yet `¬ IsHomMalcev`.

## Main declarations

- `HomBracketAlgebra`, `HomBracketAlgebra.ofSkew`,
  `HomBracketAlgebra.ofSkewOfIsAddTorsionFree`, `HomBracketAlgebra.zero`
- `HomBracketAlgebra.homJacobiator`, `HomBracketAlgebra.IsHomLie`,
  `HomBracketAlgebra.IsHomMalcev`, `HomBracketAlgebra.IsMultiplicative`,
  `HomBracketAlgebra.IsHomLie.toIsHomMalcev`
- `HomBracketAlgebra.ofLieAlgebra`, `HomBracketAlgebra.ofMalcevAlgebra`,
  `HomBracketAlgebra.ofCommutator`, `HomBracketAlgebra.ofMalcevAlgebra_homJacobiator`
- `HomBracketAlgebra.twistBy`, `HomBracketAlgebra.morphDefect`,
  `HomBracketAlgebra.IsHomLie.twistBy_of_map_bracket`,
  `HomBracketAlgebra.IsHomMalcev.twistBy_of_map_bracket`,
  `HomBracketAlgebra.ofMalcevAlgebra_twistBy_homJacobiator_of_cyclic`,
  `HomBracketAlgebra.isHomLie_ofLieAlgebra_twistBy_of_cyclic`,
  `HomBracketAlgebra.isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic`
- `HomBracketHom`, `HomBracketAlgebra.restrict`, `HomBracketAlgebra.subtypeHom`
- `HomBracketAlgebra.matrixTraceTwist`, `HomBracketAlgebra.matrixTraceTwist_morphDefect`,
  `HomBracketAlgebra.isHomLie_ofCommutator_twistBy_matrixTraceTwist`,
  `HomBracketAlgebra.matrixTraceTwist_one_mul_one_ne`
- `HomBracketAlgebra.SagleMalcev4`, `HomBracketAlgebra.sagleMalcev4Twist`,
  `HomBracketAlgebra.sagleMalcev4Twist_cyclic_morphDefect`,
  `HomBracketAlgebra.not_isHomMalcev_ofMalcevAlgebra_twistBy_sagleMalcev4Twist`

## References

* Marwa Ennaceur, *Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras*,
  arXiv:2511.21026 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### 1. Hom-Bracket Algebras -/

/-- A *Hom-bracket algebra* over a commutative ring `R` is a Hom-module `(M, α)` over `R`
equipped with an alternating `R`-bilinear bracket `bracket : M →ₗ[R] M →ₗ[R] M` satisfying
`bracket x x = 0` for all `x : M`. -/
@[ext]
structure HomBracketAlgebra (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    extends HomModule R M where
  /-- The `R`-bilinear bracket map `M × M → M`. -/
  bracket : M →ₗ[R] M →ₗ[R] M
  /-- Alternating property: `[x, x] = 0` for all `x`. -/
  bracket_self : ∀ x : M, bracket x x = 0

namespace HomBracketAlgebra

section Basic

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

attribute [simp, grind =] bracket_self

/-- Left additivity of the bracket on a `HomBracketAlgebra`. -/
@[grind =] theorem bracket_add_left (H : HomBracketAlgebra R M) (x₁ x₂ y : M) :
    H.bracket (x₁ + x₂) y = H.bracket x₁ y + H.bracket x₂ y := by simp

/-- Right additivity of the bracket on a `HomBracketAlgebra`. -/
@[grind =] theorem bracket_add_right (H : HomBracketAlgebra R M) (x y₁ y₂ : M) :
    H.bracket x (y₁ + y₂) = H.bracket x y₁ + H.bracket x y₂ := by simp

/-- Left `R`-linearity of the bracket on a `HomBracketAlgebra`. -/
@[grind =] theorem bracket_smul_left (H : HomBracketAlgebra R M) (r : R) (x y : M) :
    H.bracket (r • x) y = r • H.bracket x y := by simp

/-- Right `R`-linearity of the bracket on a `HomBracketAlgebra`. -/
@[grind =] theorem bracket_smul_right (H : HomBracketAlgebra R M) (r : R) (x y : M) :
    H.bracket x (r • y) = r • H.bracket x y := by simp

/-- Vanishing of the bracket with `0` on the left. -/
@[grind =] theorem bracket_zero_left (H : HomBracketAlgebra R M) (y : M) :
    H.bracket 0 y = 0 := by simp

/-- Vanishing of the bracket with `0` on the right. -/
@[grind =] theorem bracket_zero_right (H : HomBracketAlgebra R M) (x : M) :
    H.bracket x 0 = 0 := by simp

/-- Negation in the first argument of the bracket. -/
@[grind =] theorem bracket_neg_left (H : HomBracketAlgebra R M) (x y : M) :
    H.bracket (-x) y = -H.bracket x y := by simp

/-- Negation in the second argument of the bracket. -/
@[grind =] theorem bracket_neg_right (H : HomBracketAlgebra R M) (x y : M) :
    H.bracket x (-y) = -H.bracket x y := by simp

/-- Subtraction in the first argument of the bracket. -/
@[grind =] theorem bracket_sub_left (H : HomBracketAlgebra R M) (x₁ x₂ y : M) :
    H.bracket (x₁ - x₂) y = H.bracket x₁ y - H.bracket x₂ y := by simp

/-- Subtraction in the second argument of the bracket. -/
@[grind =] theorem bracket_sub_right (H : HomBracketAlgebra R M) (x y₁ y₂ : M) :
    H.bracket x (y₁ - y₂) = H.bracket x y₁ - H.bracket x y₂ := by simp

/-- Skew-symmetry `[x, y] = -[y, x]` of a `HomBracketAlgebra` (characteristic-free). -/
theorem bracket_skew (H : HomBracketAlgebra R M) (x y : M) : H.bracket x y = -H.bracket y x := by
  have h := H.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Polarized skew-symmetry `[x, y] + [y, x] = 0` in any `HomBracketAlgebra`. -/
theorem bracket_add_swap (H : HomBracketAlgebra R M) (x y : M) :
    H.bracket x y + H.bracket y x = 0 := by
  rw [H.bracket_skew x y, neg_add_cancel]

/-- Constructs a `HomBracketAlgebra` from a skew-symmetric `R`-bilinear bracket when `2` is
invertible in `R`. -/
def ofSkew [Invertible (2 : R)] (twist : M →ₗ[R] M) (bracket : M →ₗ[R] M →ₗ[R] M)
    (hskew : ∀ x y : M, bracket x y = -bracket y x) : HomBracketAlgebra R M where
  twist := twist
  bracket := bracket
  bracket_self x := by
    have h2 : (2 : R) • bracket x x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hskew x x)
    calc
      bracket x x = (⅟(2 : R) * (2 : R)) • bracket x x := by rw [invOf_mul_self, one_smul]
      _ = ⅟(2 : R) • ((2 : R) • bracket x x) := mul_smul _ _ _
      _ = 0 := by rw [h2, smul_zero]

@[simp, grind =] theorem ofSkew_twist [Invertible (2 : R)] (twist : M →ₗ[R] M)
    (bracket : M →ₗ[R] M →ₗ[R] M) (hskew : ∀ x y : M, bracket x y = -bracket y x) (x : M) :
    (ofSkew twist bracket hskew).twist x = twist x := rfl

@[simp, grind =] theorem ofSkew_bracket [Invertible (2 : R)] (twist : M →ₗ[R] M)
    (bracket : M →ₗ[R] M →ₗ[R] M) (hskew : ∀ x y : M, bracket x y = -bracket y x) (x y : M) :
    (ofSkew twist bracket hskew).bracket x y = bracket x y := rfl

/-- Constructs a `HomBracketAlgebra` from a skew-symmetric `R`-bilinear bracket when `M` is
additively torsion-free. -/
def ofSkewOfIsAddTorsionFree [IsAddTorsionFree M] (twist : M →ₗ[R] M)
    (bracket : M →ₗ[R] M →ₗ[R] M) (hskew : ∀ x y : M, bracket x y = -bracket y x) :
    HomBracketAlgebra R M where
  twist := twist
  bracket := bracket
  bracket_self x := by
    refine eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0)
      (AddCommute.zero_right _) ?_
    rw [two_nsmul, smul_zero]
    exact add_eq_zero_iff_eq_neg.mpr (hskew x x)

@[simp, grind =] theorem ofSkewOfIsAddTorsionFree_twist [IsAddTorsionFree M] (twist : M →ₗ[R] M)
    (bracket : M →ₗ[R] M →ₗ[R] M) (hskew : ∀ x y : M, bracket x y = -bracket y x) (x : M) :
    (ofSkewOfIsAddTorsionFree twist bracket hskew).twist x = twist x := rfl

@[simp, grind =] theorem ofSkewOfIsAddTorsionFree_bracket [IsAddTorsionFree M] (twist : M →ₗ[R] M)
    (bracket : M →ₗ[R] M →ₗ[R] M) (hskew : ∀ x y : M, bracket x y = -bracket y x) (x y : M) :
    (ofSkewOfIsAddTorsionFree twist bracket hskew).bracket x y = bracket x y := rfl

variable (R M) in
/-- The zero Hom-bracket algebra on an `R`-module `M` with identity twist and zero bracket. -/
def zero : HomBracketAlgebra R M where
  twist := LinearMap.id
  bracket := 0
  bracket_self _ := rfl

@[simp, grind =] theorem zero_twist (x : M) : (HomBracketAlgebra.zero R M).twist x = x := rfl

@[simp, grind =] theorem zero_bracket (x y : M) :
    (HomBracketAlgebra.zero R M).bracket x y = 0 := rfl

/-- Inhabited instance on `HomBracketAlgebra R M`. -/
instance instInhabited : Inhabited (HomBracketAlgebra R M) := ⟨HomBracketAlgebra.zero R M⟩

end Basic

/-! ### 2. The Hom-Jacobiator, Hom-Lie, Hom-Malcev, and Multiplicative Classes -/

section HomJacobiator

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The *Hom-Jacobiator* of a Hom-bracket algebra `H`:
`J_H(x, y, z) = [α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]]`. -/
def homJacobiator (H : HomBracketAlgebra R M) (x y z : M) : M :=
  H.bracket (H.twist x) (H.bracket y z) + H.bracket (H.twist y) (H.bracket z x) +
    H.bracket (H.twist z) (H.bracket x y)

/-- Definitional unfolding of `HomBracketAlgebra.homJacobiator`. -/
theorem homJacobiator_def (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator x y z =
      H.bracket (H.twist x) (H.bracket y z) + H.bracket (H.twist y) (H.bracket z x) +
        H.bracket (H.twist z) (H.bracket x y) := rfl

/-- Cyclic invariance of `homJacobiator`: `J_H(y, z, x) = J_H(x, y, z)`. -/
theorem homJacobiator_cycle (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator y z x = H.homJacobiator x y z := by simp only [homJacobiator_def]; abel

/-- Right cyclic invariance of `homJacobiator`: `J_H(z, x, y) = J_H(x, y, z)`. -/
theorem homJacobiator_cycle_right (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator z x y = H.homJacobiator x y z := (H.homJacobiator_cycle z x y).symm

/-- Swapping the first two arguments negates `homJacobiator`: `J_H(y, x, z) = -J_H(x, y, z)`. -/
theorem homJacobiator_swap_left (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator y x z = -H.homJacobiator x y z := by
  simp only [homJacobiator_def]
  rw [H.bracket_skew x z, H.bracket_skew z y, H.bracket_skew y x, map_neg, map_neg, map_neg]
  abel

/-- Swapping the last two arguments negates `homJacobiator`: `J_H(x, z, y) = -J_H(x, y, z)`. -/
theorem homJacobiator_swap_right (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator x z y = -H.homJacobiator x y z := by
  rw [← H.homJacobiator_cycle x z y, H.homJacobiator_swap_left y z x, H.homJacobiator_cycle]

/-- Swapping the outer arguments negates `homJacobiator`: `J_H(z, y, x) = -J_H(x, y, z)`. -/
theorem homJacobiator_swap_outer (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator z y x = -H.homJacobiator x y z := by
  rw [H.homJacobiator_cycle_right y x z, H.homJacobiator_swap_left]

@[simp, grind =] theorem homJacobiator_self_left (H : HomBracketAlgebra R M) (x y : M) :
    H.homJacobiator x x y = 0 := by
  simp only [homJacobiator_def, bracket_self, map_zero, add_zero]
  rw [H.bracket_skew y x, map_neg, add_neg_cancel]

@[simp, grind =] theorem homJacobiator_self_outer (H : HomBracketAlgebra R M) (x y : M) :
    H.homJacobiator x y x = 0 := by
  rw [H.homJacobiator_cycle x x y, H.homJacobiator_self_left]

@[simp, grind =] theorem homJacobiator_self_right (H : HomBracketAlgebra R M) (y x : M) :
    H.homJacobiator y x x = 0 := by
  rw [← H.homJacobiator_cycle y x x, H.homJacobiator_self_left]

@[simp, grind =] theorem homJacobiator_zero_left (H : HomBracketAlgebra R M) (y z : M) :
    H.homJacobiator 0 y z = 0 := by simp [homJacobiator_def]

@[simp, grind =] theorem homJacobiator_zero_mid (H : HomBracketAlgebra R M) (x z : M) :
    H.homJacobiator x 0 z = 0 := by simp [homJacobiator_def]

@[simp, grind =] theorem homJacobiator_zero_right (H : HomBracketAlgebra R M) (x y : M) :
    H.homJacobiator x y 0 = 0 := by simp [homJacobiator_def]

@[simp, grind =] theorem homJacobiator_neg_left (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator (-x) y z = -H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_neg, LinearMap.neg_apply]; abel

@[simp, grind =] theorem homJacobiator_neg_mid (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator x (-y) z = -H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_neg, LinearMap.neg_apply]; abel

@[simp, grind =] theorem homJacobiator_neg_right (H : HomBracketAlgebra R M) (x y z : M) :
    H.homJacobiator x y (-z) = -H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_neg, LinearMap.neg_apply]; abel

/-- Additivity of `homJacobiator` in its first argument. -/
theorem homJacobiator_add_left (H : HomBracketAlgebra R M) (x₁ x₂ y z : M) :
    H.homJacobiator (x₁ + x₂) y z = H.homJacobiator x₁ y z + H.homJacobiator x₂ y z := by
  simp only [homJacobiator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `homJacobiator` in its second argument. -/
theorem homJacobiator_add_mid (H : HomBracketAlgebra R M) (x y₁ y₂ z : M) :
    H.homJacobiator x (y₁ + y₂) z = H.homJacobiator x y₁ z + H.homJacobiator x y₂ z := by
  simp only [homJacobiator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `homJacobiator` in its third argument. -/
theorem homJacobiator_add_right (H : HomBracketAlgebra R M) (x y z₁ z₂ : M) :
    H.homJacobiator x y (z₁ + z₂) = H.homJacobiator x y z₁ + H.homJacobiator x y z₂ := by
  simp only [homJacobiator_def, map_add, LinearMap.add_apply]; abel

@[simp, grind =] theorem homJacobiator_smul_left (H : HomBracketAlgebra R M) (r : R) (x y z : M) :
    H.homJacobiator (r • x) y z = r • H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

@[simp, grind =] theorem homJacobiator_smul_mid (H : HomBracketAlgebra R M) (r : R) (x y z : M) :
    H.homJacobiator x (r • y) z = r • H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

@[simp, grind =] theorem homJacobiator_smul_right (H : HomBracketAlgebra R M) (r : R)
    (x y z : M) : H.homJacobiator x y (r • z) = r • H.homJacobiator x y z := by
  simp only [homJacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

/-- A Hom-bracket algebra `H` is a *Hom-Lie algebra* if its Hom-Jacobiator vanishes identically:
`[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0` for all `x, y, z`. -/
class IsHomLie (H : HomBracketAlgebra R M) : Prop where
  /-- The Hom-Jacobi identity `J_H(x, y, z) = 0`. -/
  hom_jacobi : ∀ x y z : M, H.homJacobiator x y z = 0

/-- Characterization of `IsHomLie` via vanishing of `homJacobiator`. -/
@[simp, grind =]
theorem isHomLie_iff (H : HomBracketAlgebra R M) :
    H.IsHomLie ↔ ∀ x y z : M, H.homJacobiator x y z = 0 :=
  ⟨fun h ↦ h.hom_jacobi, fun h ↦ ⟨h⟩⟩

/-- A Hom-bracket algebra `H` is a *Hom-Malcev algebra* if it satisfies the Hom-Malcev identity
`J_H(α(x), α(y), [x, z]) = [J_H(x, y, z), α²(x)]` for all `x, y, z`. -/
class IsHomMalcev (H : HomBracketAlgebra R M) : Prop where
  /-- The Hom-Malcev identity `J_H(α(x), α(y), [x, z]) = [J_H(x, y, z), α²(x)]`. -/
  hom_malcev : ∀ x y z : M,
    H.homJacobiator (H.twist x) (H.twist y) (H.bracket x z) =
      H.bracket (H.homJacobiator x y z) (H.twist (H.twist x))

/-- Characterization of `IsHomMalcev`. -/
@[simp, grind =]
theorem isHomMalcev_iff (H : HomBracketAlgebra R M) :
    H.IsHomMalcev ↔
      ∀ x y z : M,
        H.homJacobiator (H.twist x) (H.twist y) (H.bracket x z) =
          H.bracket (H.homJacobiator x y z) (H.twist (H.twist x)) :=
  ⟨fun h ↦ h.hom_malcev, fun h ↦ ⟨h⟩⟩

/-- A Hom-bracket algebra `H` is *multiplicative* if its twisting map is a bracket endomorphism:
`α([x, y]) = [α(x), α(y)]` for all `x, y`. -/
class IsMultiplicative (H : HomBracketAlgebra R M) : Prop where
  /-- Multiplicativity of the twisting map: `α([x, y]) = [α(x), α(y)]`. -/
  map_bracket : ∀ x y : M, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (H : HomBracketAlgebra R M) :
    H.IsMultiplicative ↔ ∀ x y : M, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket, fun h ↦ ⟨h⟩⟩

/-- In a multiplicative Hom-bracket algebra, the twisting map preserves `homJacobiator`. -/
theorem IsMultiplicative.map_homJacobiator {H : HomBracketAlgebra R M} [H.IsMultiplicative]
    (x y z : M) :
    H.twist (H.homJacobiator x y z) = H.homJacobiator (H.twist x) (H.twist y) (H.twist z) := by
  simp only [homJacobiator_def, map_add, IsMultiplicative.map_bracket]

/-- Every Hom-Lie algebra is a Hom-Malcev algebra. -/
instance (priority := 100) IsHomLie.toIsHomMalcev {H : HomBracketAlgebra R M} [H.IsHomLie] :
    H.IsHomMalcev where
  hom_malcev x y z := by
    rw [IsHomLie.hom_jacobi, IsHomLie.hom_jacobi, map_zero, LinearMap.zero_apply]

/-- The zero Hom-bracket algebra is Hom-Lie. -/
instance instIsHomLieZero : (HomBracketAlgebra.zero R M).IsHomLie where
  hom_jacobi _ _ _ := by simp [homJacobiator_def]

/-- The zero Hom-bracket algebra is multiplicative. -/
instance instIsMultiplicativeZero : (HomBracketAlgebra.zero R M).IsMultiplicative where
  map_bracket _ _ := by simp

end HomJacobiator

/-! ### 3. Canonical Embeddings from Ordinary Lie, Malcev, and Associative Algebras -/

section Embeddings

section OrdinaryLie

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Viewing an ordinary Lie `R`-algebra `L` as an untwisted `HomBracketAlgebra` with
`twist = id`. -/
def ofLieAlgebra : HomBracketAlgebra R L where
  twist := LinearMap.id
  bracket :=
    LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
      (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
      (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)
  bracket_self := lie_self

@[simp, grind =] theorem ofLieAlgebra_twist (x : L) : (ofLieAlgebra R L).twist x = x := rfl

@[simp, grind =] theorem ofLieAlgebra_bracket (x y : L) :
    (ofLieAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

/-- Every ordinary Lie algebra embeds as an untwisted Hom-Lie algebra. -/
instance instIsHomLieOfLieAlgebra : (ofLieAlgebra R L).IsHomLie where
  hom_jacobi x y z := by
    simpa only [homJacobiator_def, ofLieAlgebra_twist, ofLieAlgebra_bracket] using
      lie_jacobi x y z

/-- `ofLieAlgebra R L` is multiplicative. -/
instance instIsMultiplicativeOfLieAlgebra : (ofLieAlgebra R L).IsMultiplicative where
  map_bracket _ _ := rfl

end OrdinaryLie

section OrdinaryMalcev

variable (R : Type u) (M : Type v) [CommRing R] [MalcevRing M] [MalcevAlgebra R M]

/-- Viewing an ordinary Malcev `R`-algebra `M` as an untwisted `HomBracketAlgebra` with
`twist = id`. -/
def ofMalcevAlgebra : HomBracketAlgebra R M where
  twist := LinearMap.id
  bracket :=
    LinearMap.mk₂ R (fun x y : M ↦ ⁅x, y⁆)
      (fun _ _ _ ↦ MalcevRing.add_lie _ _ _) (fun _ _ _ ↦ MalcevAlgebra.smul_lie _ _ _)
      (fun _ _ _ ↦ MalcevRing.lie_add _ _ _) (fun _ _ _ ↦ MalcevAlgebra.lie_smul _ _ _)
  bracket_self := MalcevRing.lie_self

@[simp, grind =] theorem ofMalcevAlgebra_twist (x : M) : (ofMalcevAlgebra R M).twist x = x := rfl

@[simp, grind =] theorem ofMalcevAlgebra_bracket (x y : M) :
    (ofMalcevAlgebra R M).bracket x y = ⁅x, y⁆ := rfl

/-- The Hom-Jacobiator of `ofMalcevAlgebra R M` equals `-malcevJacobian x y z`. -/
@[simp, grind =]
theorem ofMalcevAlgebra_homJacobiator (x y z : M) :
    (ofMalcevAlgebra R M).homJacobiator x y z = -malcevJacobian x y z := by
  simp only [homJacobiator_def, ofMalcevAlgebra_twist, ofMalcevAlgebra_bracket,
    malcevJacobian_apply]
  rw [MalcevRing.lie_skew x ⁅y, z⁆, MalcevRing.lie_skew y ⁅z, x⁆, MalcevRing.lie_skew z ⁅x, y⁆]
  abel

/-- Every ordinary Malcev algebra embeds as an untwisted Hom-Malcev algebra. -/
instance instIsHomMalcevOfMalcevAlgebra : (ofMalcevAlgebra R M).IsHomMalcev where
  hom_malcev x y z := by
    simp only [ofMalcevAlgebra_homJacobiator, ofMalcevAlgebra_twist, ofMalcevAlgebra_bracket,
      MalcevRing.malcev_jacobi, MalcevRing.neg_lie]

/-- `ofMalcevAlgebra R M` is multiplicative. -/
instance instIsMultiplicativeOfMalcevAlgebra : (ofMalcevAlgebra R M).IsMultiplicative where
  map_bracket _ _ := rfl

end OrdinaryMalcev

section OrdinaryCommutator

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Viewing an ordinary non-unital associative `R`-algebra `A` as an untwisted
`HomBracketAlgebra` under the commutator bracket `[x, y] = x * y - y * x`. -/
def ofCommutator : HomBracketAlgebra R A where
  twist := LinearMap.id
  bracket :=
    LinearMap.mk₂ R (fun x y : A ↦ x * y - y * x)
      (fun x₁ x₂ y ↦ by simp only [add_mul, mul_add]; abel)
      (fun r x y ↦ by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun x y₁ y₂ ↦ by simp only [mul_add, add_mul]; abel)
      (fun r x y ↦ by simp only [mul_smul_comm, smul_mul_assoc, smul_sub])
  bracket_self x := sub_self (x * x)

@[simp, grind =] theorem ofCommutator_twist (x : A) : (ofCommutator R A).twist x = x := rfl

@[simp, grind =] theorem ofCommutator_bracket (x y : A) :
    (ofCommutator R A).bracket x y = x * y - y * x := rfl

/-- The commutator `HomBracketAlgebra` of any non-unital associative algebra is Hom-Lie. -/
instance instIsHomLieOfCommutator : (ofCommutator R A).IsHomLie where
  hom_jacobi x y z := by
    simp only [homJacobiator_def, ofCommutator_twist, ofCommutator_bracket, mul_sub, sub_mul,
      mul_assoc]
    abel

/-- `ofCommutator R A` is multiplicative. -/
instance instIsMultiplicativeOfCommutator : (ofCommutator R A).IsMultiplicative where
  map_bracket _ _ := rfl

end OrdinaryCommutator

end Embeddings

/-! ### 4. Twisting, Yau's Theorems, Morphism Defect, and Cyclic-Defect Criteria -/

section Twisting

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Twisting a Hom-bracket algebra `H` by an arbitrary `R`-linear self-map `α : M →ₗ[R] M`:
replaces `H.twist` by `α ∘ H.twist` and `H.bracket` by `α ∘ H.bracket`. -/
def twistBy (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) : HomBracketAlgebra R M where
  twist := α.comp H.twist
  bracket :=
    { toFun := fun x ↦ α.comp (H.bracket x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  bracket_self x := by simp

@[simp, grind =] theorem twistBy_twist (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x : M) :
    (H.twistBy α).twist x = α (H.twist x) := rfl

@[simp, grind =] theorem twistBy_bracket (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (x y : M) : (H.twistBy α).bracket x y = α (H.bracket x y) := rfl

/-- The *morphism defect* of an `R`-linear self-map `α : M →ₗ[R] M` with respect to a
Hom-bracket algebra `H`: `Φ(x, y) = α([x, y]) - [α(x), α(y)]`. -/
def morphDefect (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y : M) : M :=
  α (H.bracket x y) - H.bracket (α x) (α y)

/-- Definitional unfolding of `HomBracketAlgebra.morphDefect`. -/
theorem morphDefect_def (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y : M) :
    H.morphDefect α x y = α (H.bracket x y) - H.bracket (α x) (α y) := rfl

/-- Left additivity of `morphDefect`. -/
theorem morphDefect_add_left (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x₁ x₂ y : M) :
    H.morphDefect α (x₁ + x₂) y = H.morphDefect α x₁ y + H.morphDefect α x₂ y := by
  simp only [morphDefect_def, map_add, LinearMap.add_apply]; abel

/-- Right additivity of `morphDefect`. -/
theorem morphDefect_add_right (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y₁ y₂ : M) :
    H.morphDefect α x (y₁ + y₂) = H.morphDefect α x y₁ + H.morphDefect α x y₂ := by
  simp only [morphDefect_def, map_add]; abel

@[simp, grind =] theorem morphDefect_smul_left (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (r : R) (x y : M) : H.morphDefect α (r • x) y = r • H.morphDefect α x y := by
  simp only [morphDefect_def, map_smul, LinearMap.smul_apply, smul_sub]

@[simp, grind =] theorem morphDefect_smul_right (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (r : R) (x y : M) : H.morphDefect α x (r • y) = r • H.morphDefect α x y := by
  simp only [morphDefect_def, map_smul, smul_sub]

@[simp, grind =] theorem morphDefect_zero_left (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (y : M) : H.morphDefect α 0 y = 0 := by simp [morphDefect_def]

@[simp, grind =] theorem morphDefect_zero_right (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (x : M) : H.morphDefect α x 0 = 0 := by simp [morphDefect_def]

@[simp, grind =] theorem morphDefect_neg_left (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (x y : M) : H.morphDefect α (-x) y = -H.morphDefect α x y := by
  simp only [morphDefect_def, map_neg, LinearMap.neg_apply]; abel

@[simp, grind =] theorem morphDefect_neg_right (H : HomBracketAlgebra R M) (α : M →ₗ[R] M)
    (x y : M) : H.morphDefect α x (-y) = -H.morphDefect α x y := by
  simp only [morphDefect_def, map_neg]; abel

@[simp, grind =] theorem morphDefect_self (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x : M) :
    H.morphDefect α x x = 0 := by simp [morphDefect_def]

/-- Skew-symmetry of `morphDefect`: `Φ(x, y) = -Φ(y, x)`. -/
theorem morphDefect_skew (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y : M) :
    H.morphDefect α x y = -H.morphDefect α y x := by
  simp only [morphDefect_def]
  rw [H.bracket_skew x y, H.bracket_skew (α x) (α y), map_neg]
  abel

/-- Vanishing of `morphDefect α x y` means `α([x, y]) = [α(x), α(y)]`. -/
theorem morphDefect_eq_zero_iff (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y : M) :
    H.morphDefect α x y = 0 ↔ α (H.bracket x y) = H.bracket (α x) (α y) :=
  sub_eq_zero

/-- Master decomposition of the Hom-Jacobiator of `H.twistBy α` in terms of `H.homJacobiator`
and the cyclic `morphDefect` sum:
`J_{H_α}(x, y, z) = α²(J_H(x, y, z)) + α(∑_cyc Φ([y, z], α_H(x)))`. -/
theorem twistBy_homJacobiator (H : HomBracketAlgebra R M) (α : M →ₗ[R] M) (x y z : M) :
    (H.twistBy α).homJacobiator x y z =
      α (α (H.homJacobiator x y z)) +
        α (H.morphDefect α (H.bracket y z) (H.twist x) +
           H.morphDefect α (H.bracket z x) (H.twist y) +
           H.morphDefect α (H.bracket x y) (H.twist z)) := by
  have hterm : ∀ u v : M,
      H.bracket (α u) (α v) = α (H.bracket u v) + H.morphDefect α v u := fun u v ↦ by
    rw [H.morphDefect_skew α v u, morphDefect_def]
    abel
  simp only [homJacobiator_def, twistBy_bracket, twistBy_twist, map_add,
    hterm (H.twist x) (H.bracket y z), hterm (H.twist y) (H.bracket z x),
    hterm (H.twist z) (H.bracket x y)]
  abel

/-- Yau twisting preserves multiplicativity when `α` preserves the bracket and commutes with
`H.twist`. -/
theorem IsMultiplicative.twistBy_of_map_bracket {H : HomBracketAlgebra R M} [H.IsMultiplicative]
    (α : M →ₗ[R] M) (hα : ∀ x y : M, α (H.bracket x y) = H.bracket (α x) (α y))
    (hcomm : ∀ x : M, α (H.twist x) = H.twist (α x)) :
    (H.twistBy α).IsMultiplicative where
  map_bracket x y := by
    simp only [twistBy_twist, twistBy_bracket]
    rw [← hcomm, IsMultiplicative.map_bracket, ← hα]

/-- **Yau's twisting theorem for Hom-Lie algebras**: if `H` is Hom-Lie and `α : M →ₗ[R] M`
preserves `H.bracket`, then `H.twistBy α` is Hom-Lie (without requiring `α` to commute with
`H.twist`). -/
theorem IsHomLie.twistBy_of_map_bracket {H : HomBracketAlgebra R M} [H.IsHomLie]
    (α : M →ₗ[R] M) (hα : ∀ x y : M, α (H.bracket x y) = H.bracket (α x) (α y)) :
    (H.twistBy α).IsHomLie where
  hom_jacobi x y z := by
    have hdef : ∀ u v : M, H.morphDefect α u v = 0 := fun u v ↦ by
      rw [morphDefect_def, hα, sub_self]
    rw [twistBy_homJacobiator, IsHomLie.hom_jacobi, hdef, hdef, hdef]
    simp

/-- **Yau's twisting theorem for Hom-Malcev algebras**: if `H` is Hom-Malcev and `α : M →ₗ[R] M`
preserves `H.bracket` and commutes with `H.twist`, then `H.twistBy α` is Hom-Malcev. -/
theorem IsHomMalcev.twistBy_of_map_bracket {H : HomBracketAlgebra R M} [H.IsHomMalcev]
    (α : M →ₗ[R] M) (hα : ∀ x y : M, α (H.bracket x y) = H.bracket (α x) (α y))
    (hcomm : ∀ x : M, α (H.twist x) = H.twist (α x)) :
    (H.twistBy α).IsHomMalcev where
  hom_malcev x y z := by
    have hdef : ∀ u v : M, H.morphDefect α u v = 0 := fun u v ↦ by
      rw [morphDefect_def, hα, sub_self]
    have hjac : ∀ a b c : M,
        (H.twistBy α).homJacobiator a b c = α (α (H.homJacobiator a b c)) := fun a b c ↦ by
      rw [twistBy_homJacobiator, hdef, hdef, hdef]
      simp
    have hmapJ : ∀ u v w : M,
        H.homJacobiator (α u) (α v) (α w) = α (H.homJacobiator u v w) := fun u v w ↦ by
      simp only [homJacobiator_def, ← hcomm, ← hα, map_add]
    rw [hjac, twistBy_twist, twistBy_twist, twistBy_bracket, hmapJ, IsHomMalcev.hom_malcev]
    rw [twistBy_bracket, hjac, twistBy_twist, ← hcomm (H.twist x), ← hα, ← hα]

/-- Yau twisting of an ordinary Malcev algebra along a `MalcevHom` yields a Hom-Malcev algebra. -/
instance instIsHomMalcevOfMalcevAlgebraTwistBy {M : Type v} [MalcevRing M] [MalcevAlgebra R M]
    (α : MalcevHom R M M) :
    ((ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M)).IsHomMalcev :=
  IsHomMalcev.twistBy_of_map_bracket (α : M →ₗ[R] M)
    (fun x y ↦ α.map_lie x y) fun _ ↦ rfl

/-- Yau twisting of an ordinary Malcev algebra along a `MalcevHom` is multiplicative. -/
instance instIsMultiplicativeOfMalcevAlgebraTwistBy {M : Type v} [MalcevRing M]
    [MalcevAlgebra R M] (α : MalcevHom R M M) :
    ((ofMalcevAlgebra R M).twistBy (α : M →ₗ[R] M)).IsMultiplicative :=
  IsMultiplicative.twistBy_of_map_bracket (α : M →ₗ[R] M)
    (fun x y ↦ α.map_lie x y) fun _ ↦ rfl

/-- General Hom-Jacobiator formula for a linear twist of an ordinary Malcev algebra `M`:
`J_{M_α}(x, y, z) = -α²(J(x, y, z)) + α(Φ([x, y], z) + Φ([y, z], x) + Φ([z, x], y))`. -/
theorem ofMalcevAlgebra_twistBy_homJacobiator {M : Type v} [MalcevRing M] [MalcevAlgebra R M]
    (α : M →ₗ[R] M) (x y z : M) :
    ((ofMalcevAlgebra R M).twistBy α).homJacobiator x y z =
      -α (α (malcevJacobian x y z)) +
        α ((ofMalcevAlgebra R M).morphDefect α ⁅x, y⁆ z +
           (ofMalcevAlgebra R M).morphDefect α ⁅y, z⁆ x +
           (ofMalcevAlgebra R M).morphDefect α ⁅z, x⁆ y) := by
  rw [twistBy_homJacobiator, ofMalcevAlgebra_homJacobiator]
  simp only [ofMalcevAlgebra_bracket, ofMalcevAlgebra_twist, map_neg]
  congr 2
  abel

/-- **Non-morphic cyclic-defect theorem**: if `α : M →ₗ[R] M` has vanishing cyclic morphism
defect `Φ([x, y], z) + Φ([y, z], x) + Φ([z, x], y) = 0` on a Malcev `R`-algebra `M`, then
the Hom-Jacobiator of `(ofMalcevAlgebra R M).twistBy α` is `-α²(J(x, y, z))`. -/
theorem ofMalcevAlgebra_twistBy_homJacobiator_of_cyclic {M : Type v} [MalcevRing M]
    [MalcevAlgebra R M] (α : M →ₗ[R] M)
    (hcyc : ∀ x y z : M,
      (ofMalcevAlgebra R M).morphDefect α ⁅x, y⁆ z +
        (ofMalcevAlgebra R M).morphDefect α ⁅y, z⁆ x +
        (ofMalcevAlgebra R M).morphDefect α ⁅z, x⁆ y = 0)
    (x y z : M) :
    ((ofMalcevAlgebra R M).twistBy α).homJacobiator x y z = -α (α (malcevJacobian x y z)) := by
  rw [ofMalcevAlgebra_twistBy_homJacobiator, hcyc x y z, map_zero, add_zero]

/-- Exact Hom-Malcev criterion under vanishing cyclic morphism defect:
`(ofMalcevAlgebra R M).twistBy α` is Hom-Malcev if and only if
`α²(J(α(x), α(y), α([x, z]))) = α([α²(J(x, y, z)), α²(x)])` for all `x, y, z`. -/
theorem isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic {M : Type v} [MalcevRing M]
    [MalcevAlgebra R M] (α : M →ₗ[R] M)
    (hcyc : ∀ x y z : M,
      (ofMalcevAlgebra R M).morphDefect α ⁅x, y⁆ z +
        (ofMalcevAlgebra R M).morphDefect α ⁅y, z⁆ x +
        (ofMalcevAlgebra R M).morphDefect α ⁅z, x⁆ y = 0) :
    ((ofMalcevAlgebra R M).twistBy α).IsHomMalcev ↔
      ∀ x y z : M,
        α (α (malcevJacobian (α x) (α y) (α ⁅x, z⁆))) =
          α ⁅α (α (malcevJacobian x y z)), α (α x)⁆ := by
  rw [isHomMalcev_iff]
  refine forall₃_congr fun x y z ↦ ?_
  rw [ofMalcevAlgebra_twistBy_homJacobiator_of_cyclic α hcyc,
    ofMalcevAlgebra_twistBy_homJacobiator_of_cyclic α hcyc]
  simp only [twistBy_twist, twistBy_bracket, ofMalcevAlgebra_twist, ofMalcevAlgebra_bracket,
    map_neg, LinearMap.neg_apply, neg_inj]

end Twisting

section LieTwisting

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Yau twisting of an ordinary Lie algebra along a `LieHom` yields a Hom-Lie algebra. -/
instance instIsHomLieOfLieAlgebraTwistBy (α : L →ₗ⁅R⁆ L) :
    ((ofLieAlgebra R L).twistBy (α : L →ₗ[R] L)).IsHomLie :=
  IsHomLie.twistBy_of_map_bracket (α : L →ₗ[R] L) fun x y ↦ α.map_lie (x := x) (y := y)

/-- Yau twisting of an ordinary Lie algebra along a `LieHom` is multiplicative. -/
instance instIsMultiplicativeOfLieAlgebraTwistBy (α : L →ₗ⁅R⁆ L) :
    ((ofLieAlgebra R L).twistBy (α : L →ₗ[R] L)).IsMultiplicative :=
  IsMultiplicative.twistBy_of_map_bracket (α : L →ₗ[R] L)
    (fun x y ↦ α.map_lie (x := x) (y := y)) fun _ ↦ rfl

/-- On an ordinary Lie algebra `L`, any linear map `α : L →ₗ[R] L` with vanishing cyclic
morphism defect twists `ofLieAlgebra R L` into a Hom-Lie algebra (and hence a Hom-Malcev
algebra). -/
theorem isHomLie_ofLieAlgebra_twistBy_of_cyclic (α : L →ₗ[R] L)
    (hcyc : ∀ x y z : L,
      (ofLieAlgebra R L).morphDefect α ⁅x, y⁆ z +
        (ofLieAlgebra R L).morphDefect α ⁅y, z⁆ x +
        (ofLieAlgebra R L).morphDefect α ⁅z, x⁆ y = 0) :
    ((ofLieAlgebra R L).twistBy α).IsHomLie where
  hom_jacobi x y z := by
    rw [twistBy_homJacobiator, IsHomLie.hom_jacobi]
    simp only [ofLieAlgebra_bracket, ofLieAlgebra_twist, map_zero, zero_add]
    have hcyc' :
        (ofLieAlgebra R L).morphDefect α ⁅y, z⁆ x +
          (ofLieAlgebra R L).morphDefect α ⁅z, x⁆ y +
          (ofLieAlgebra R L).morphDefect α ⁅x, y⁆ z = 0 := by
      have h := hcyc x y z
      abel_nf at h ⊢
      exact h
    rw [hcyc', map_zero]

end LieTwisting

end HomBracketAlgebra

/-! ### 5. Morphisms and Invariant Subalgebras -/

/-- A morphism of Hom-bracket algebras `f : H₁ → H₂` is a Hom-module morphism preserving the
bracket: `f([x, y]) = [f(x), f(y)]`. -/
@[ext]
structure HomBracketHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (H₁ : HomBracketAlgebra R M) (H₂ : HomBracketAlgebra R N) extends
    HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- Preservation of the bracket operation. -/
  map_bracket' :
    ∀ x y : M, toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)

namespace HomBracketHom

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {H₁ : HomBracketAlgebra R M} {H₂ : HomBracketAlgebra R N} {H₃ : HomBracketAlgebra R P}

/-- Coercion of a Hom-bracket morphism to a function `M → N`. -/
instance : FunLike (HomBracketHom H₁ H₂) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

@[simp, grind =] theorem coe_toHomModuleHom (f : HomBracketHom H₁ H₂) (x : M) :
    f.toHomModuleHom x = f x := rfl

@[simp] theorem map_add (f : HomBracketHom H₁ H₂) (x y : M) :
    f (x + y) = f x + f y := f.toLinearMap.map_add x y

@[simp] theorem map_zero (f : HomBracketHom H₁ H₂) : f 0 = 0 := f.toLinearMap.map_zero

@[simp] theorem map_neg (f : HomBracketHom H₁ H₂) (x : M) : f (-x) = -f x :=
  f.toLinearMap.map_neg x

@[simp] theorem map_sub (f : HomBracketHom H₁ H₂) (x y : M) :
    f (x - y) = f x - f y := f.toLinearMap.map_sub x y

@[simp] theorem map_smul (f : HomBracketHom H₁ H₂) (r : R) (x : M) :
    f (r • x) = r • f x := f.toLinearMap.map_smul r x

@[simp, grind =] theorem map_twist (f : HomBracketHom H₁ H₂) (x : M) :
    f (H₁.twist x) = H₂.twist (f x) := f.map_twist' x

@[simp, grind =] theorem map_bracket (f : HomBracketHom H₁ H₂) (x y : M) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) := f.map_bracket' x y

@[simp, grind =] theorem map_homJacobiator (f : HomBracketHom H₁ H₂) (x y z : M) :
    f (H₁.homJacobiator x y z) = H₂.homJacobiator (f x) (f y) (f z) := by
  simp [HomBracketAlgebra.homJacobiator_def]

/-- Identity Hom-bracket morphism. -/
def id (H : HomBracketAlgebra R M) : HomBracketHom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_bracket' _ _ := rfl

@[simp, grind =] theorem id_apply (H : HomBracketAlgebra R M) (x : M) :
    HomBracketHom.id H x = x := rfl

/-- Composition of Hom-bracket morphisms. -/
def comp (g : HomBracketHom H₂ H₃) (f : HomBracketHom H₁ H₂) : HomBracketHom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_bracket' x y := by change g (f (H₁.bracket x y)) = _; simp

@[simp, grind =] theorem comp_apply (g : HomBracketHom H₂ H₃) (f : HomBracketHom H₁ H₂) (x : M) :
    (g.comp f) x = g (f x) := rfl

@[simp] theorem comp_id (f : HomBracketHom H₁ H₂) : f.comp (HomBracketHom.id H₁) = f := rfl

@[simp] theorem id_comp (f : HomBracketHom H₁ H₂) : (HomBracketHom.id H₂).comp f = f := rfl

/-- Associativity of composition of Hom-bracket morphisms. -/
theorem comp_assoc {Q : Type*} [AddCommGroup Q] [Module R Q] {H₄ : HomBracketAlgebra R Q}
    (h : HomBracketHom H₃ H₄) (g : HomBracketHom H₂ H₃) (f : HomBracketHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end HomBracketHom

namespace HomBracketAlgebra

section Subalgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Pullback of `IsHomLie` along an injective `HomBracketHom`. -/
theorem IsHomLie.of_injective {H₁ : HomBracketAlgebra R M} {H₂ : HomBracketAlgebra R N}
    [H₂.IsHomLie] (f : HomBracketHom H₁ H₂) (hf : Function.Injective f) : H₁.IsHomLie where
  hom_jacobi x y z := hf <| by
    rw [f.map_homJacobiator, IsHomLie.hom_jacobi, f.map_zero]

/-- Pullback of `IsHomMalcev` along an injective `HomBracketHom`. -/
theorem IsHomMalcev.of_injective {H₁ : HomBracketAlgebra R M} {H₂ : HomBracketAlgebra R N}
    [H₂.IsHomMalcev] (f : HomBracketHom H₁ H₂) (hf : Function.Injective f) :
    H₁.IsHomMalcev where
  hom_malcev x y z := hf <| by
    simp only [f.map_homJacobiator, f.map_twist, f.map_bracket]
    exact IsHomMalcev.hom_malcev (f x) (f y) (f z)

/-- Pullback of `IsMultiplicative` along an injective `HomBracketHom`. -/
theorem IsMultiplicative.of_injective {H₁ : HomBracketAlgebra R M} {H₂ : HomBracketAlgebra R N}
    [H₂.IsMultiplicative] (f : HomBracketHom H₁ H₂) (hf : Function.Injective f) :
    H₁.IsMultiplicative where
  map_bracket x y := hf <| by
    simp only [f.map_twist, f.map_bracket]
    exact IsMultiplicative.map_bracket (f x) (f y)

/-- Restriction of a Hom-bracket algebra `H` to an `R`-submodule `S` closed under `H.twist` and
`H.bracket`. -/
def restrict (H : HomBracketAlgebra R M) (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) : HomBracketAlgebra R S where
  twist := H.twist.restrict h_twist
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨H.bracket x.val y.val, h_bracket x.val x.property y.val y.property⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (H.bracket x.val) y₁.val y₂.val)
          map_smul' := fun r y ↦ Subtype.ext (map_smul (H.bracket x.val) r y.val) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, LinearMap.add_apply,
          map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, LinearMap.smul_apply,
          map_smul, RingHom.id_apply] }
  bracket_self x := Subtype.ext (H.bracket_self x.val)

@[simp, grind =] theorem coe_restrict_twist (H : HomBracketAlgebra R M) (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) (x : S) :
    ((H.restrict S h_twist h_bracket).twist x : M) = H.twist x := rfl

@[simp, grind =] theorem coe_restrict_bracket (H : HomBracketAlgebra R M) (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) (x y : S) :
    ((H.restrict S h_twist h_bracket).bracket x y : M) = H.bracket x y := rfl

/-- Canonical inclusion `HomBracketHom` of an invariant subalgebra `H.restrict S ...` into `H`. -/
def subtypeHom (H : HomBracketAlgebra R M) (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) :
    HomBracketHom (H.restrict S h_twist h_bracket) H where
  toLinearMap := S.subtype
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

@[simp, grind =] theorem subtypeHom_apply (H : HomBracketAlgebra R M) (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) (x : S) :
    H.subtypeHom S h_twist h_bracket x = x := rfl

@[simp, grind =] theorem coe_restrict_homJacobiator (H : HomBracketAlgebra R M)
    (S : Submodule R M) (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) (x y z : S) :
    ((H.restrict S h_twist h_bracket).homJacobiator x y z : M) = H.homJacobiator x y z :=
  (H.subtypeHom S h_twist h_bracket).map_homJacobiator x y z

/-- Restriction of a Hom-Lie algebra to an invariant submodule is Hom-Lie. -/
instance instIsHomLieRestrict (H : HomBracketAlgebra R M) [H.IsHomLie] (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) :
    (H.restrict S h_twist h_bracket).IsHomLie :=
  IsHomLie.of_injective (H.subtypeHom S h_twist h_bracket) Subtype.coe_injective

/-- Restriction of a Hom-Malcev algebra to an invariant submodule is Hom-Malcev. -/
instance instIsHomMalcevRestrict (H : HomBracketAlgebra R M) [H.IsHomMalcev] (S : Submodule R M)
    (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) :
    (H.restrict S h_twist h_bracket).IsHomMalcev :=
  IsHomMalcev.of_injective (H.subtypeHom S h_twist h_bracket) Subtype.coe_injective

/-- Restriction of a multiplicative Hom-bracket algebra to an invariant submodule is
multiplicative. -/
instance instIsMultiplicativeRestrict (H : HomBracketAlgebra R M) [H.IsMultiplicative]
    (S : Submodule R M) (h_twist : ∀ x ∈ S, H.twist x ∈ S)
    (h_bracket : ∀ x ∈ S, ∀ y ∈ S, H.bracket x y ∈ S) :
    (H.restrict S h_twist h_bracket).IsMultiplicative :=
  IsMultiplicative.of_injective (H.subtypeHom S h_twist h_bracket) Subtype.coe_injective

end Subalgebra

/-! ### 6. Concrete Witnesses: Non-Associative-Morphic Lie Twist and 4D Sagle Sharpness -/

section Witnesses

/-- The `ℚ`-linear self-map `A ↦ A + tr(A) • 1` on `3 × 3` rational matrices, preserving the
Lie commutator bracket without preserving the associative matrix product. -/
def matrixTraceTwist : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ where
  toFun A := A + Matrix.trace A • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  map_add' A B := by simp only [Matrix.trace_add, add_smul]; abel
  map_smul' r A := by
    simp only [Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

@[simp, grind =] theorem matrixTraceTwist_apply (A : Matrix (Fin 3) (Fin 3) ℚ) :
    matrixTraceTwist A = A + Matrix.trace A • (1 : Matrix (Fin 3) (Fin 3) ℚ) := rfl

/-- `matrixTraceTwist` has identically zero morphism defect on the commutator Hom-Lie algebra
`ofCommutator ℚ (Matrix (Fin 3) (Fin 3) ℚ)`. -/
theorem matrixTraceTwist_morphDefect (A B : Matrix (Fin 3) (Fin 3) ℚ) :
    (ofCommutator ℚ (Matrix (Fin 3) (Fin 3) ℚ)).morphDefect matrixTraceTwist A B = 0 := by
  simp only [morphDefect_def, matrixTraceTwist_apply, ofCommutator_bracket, Matrix.trace_sub,
    Matrix.trace_mul_comm A B, sub_self, zero_smul, add_zero, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, smul_add, smul_smul]
  rw [mul_comm (Matrix.trace A) (Matrix.trace B)]
  abel

/-- Twisting `ofCommutator ℚ (Matrix (Fin 3) (Fin 3) ℚ)` by `matrixTraceTwist` produces a Hom-Lie
algebra. -/
theorem isHomLie_ofCommutator_twistBy_matrixTraceTwist :
    ((ofCommutator ℚ (Matrix (Fin 3) (Fin 3) ℚ)).twistBy matrixTraceTwist).IsHomLie :=
  IsHomLie.twistBy_of_map_bracket matrixTraceTwist fun A B ↦
    sub_eq_zero.mp (matrixTraceTwist_morphDefect A B)

/-- `matrixTraceTwist` is not an associative algebra endomorphism: `α(1 * 1) ≠ α(1) * α(1)`. -/
theorem matrixTraceTwist_one_mul_one_ne :
    matrixTraceTwist ((1 : Matrix (Fin 3) (Fin 3) ℚ) * 1) ≠
      matrixTraceTwist (1 : Matrix (Fin 3) (Fin 3) ℚ) *
        matrixTraceTwist (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) h
  simp only [mul_one, matrixTraceTwist_apply, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_add, mul_smul_comm] at h00
  norm_num at h00

/-- Four-dimensional Sagle Malcev algebra `Fin 4 → R` with basis brackets
`[e₀, e₁] = e₁`, `[e₀, e₂] = e₂`, `[e₀, e₃] = -e₃`, `[e₁, e₂] = e₃`, and all other
unordered basis brackets zero. -/
@[ext]
structure SagleMalcev4 (R : Type u) where
  /-- Coordinate function `Fin 4 → R` of an element of `SagleMalcev4 R`. -/
  coord : Fin 4 → R

namespace SagleMalcev4

section Algebra

variable {R : Type u}

/-- Zero element of `SagleMalcev4 R`. -/
instance instZero [Zero R] : Zero (SagleMalcev4 R) := ⟨⟨0⟩⟩

@[simp, grind =] theorem zero_coord [Zero R] (i : Fin 4) : (0 : SagleMalcev4 R).coord i = 0 := rfl

/-- Inhabited instance on `SagleMalcev4 R`. -/
instance instInhabited [Zero R] : Inhabited (SagleMalcev4 R) := ⟨0⟩

/-- Coordinatewise addition on `SagleMalcev4 R`. -/
instance instAdd [Add R] : Add (SagleMalcev4 R) := ⟨fun x y ↦ ⟨x.coord + y.coord⟩⟩

@[simp, grind =] theorem add_coord [Add R] (x y : SagleMalcev4 R) (i : Fin 4) :
    (x + y).coord i = x.coord i + y.coord i := rfl

/-- Coordinatewise negation on `SagleMalcev4 R`. -/
instance instNeg [Neg R] : Neg (SagleMalcev4 R) := ⟨fun x ↦ ⟨-x.coord⟩⟩

@[simp, grind =] theorem neg_coord [Neg R] (x : SagleMalcev4 R) (i : Fin 4) :
    (-x).coord i = -x.coord i := rfl

/-- Coordinatewise subtraction on `SagleMalcev4 R`. -/
instance instSub [Sub R] : Sub (SagleMalcev4 R) := ⟨fun x y ↦ ⟨x.coord - y.coord⟩⟩

@[simp, grind =] theorem sub_coord [Sub R] (x y : SagleMalcev4 R) (i : Fin 4) :
    (x - y).coord i = x.coord i - y.coord i := rfl

/-- Coordinatewise scalar action on `SagleMalcev4 R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (SagleMalcev4 R) := ⟨fun s x ↦ ⟨s • x.coord⟩⟩

@[simp, grind =] theorem smul_coord {S : Type*} [SMul S R] (s : S) (x : SagleMalcev4 R)
    (i : Fin 4) : (s • x).coord i = s • x.coord i := rfl

/-- Coordinatewise `AddCommGroup` structure on `SagleMalcev4 R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (SagleMalcev4 R) :=
  Function.Injective.addCommGroup SagleMalcev4.coord
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SagleMalcev4.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module R` structure on `SagleMalcev4 R`. -/
instance instModule [CommRing R] : Module R (SagleMalcev4 R) :=
  Function.Injective.module R ⟨⟨SagleMalcev4.coord, rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SagleMalcev4.mk h) fun _ _ ↦ rfl

/-- Skew-symmetric `R`-bilinear Sagle bracket on `SagleMalcev4 R`. -/
instance instBracket [CommRing R] : Bracket (SagleMalcev4 R) (SagleMalcev4 R) where
  bracket x y :=
    ⟨![0, x.coord 0 * y.coord 1 - y.coord 0 * x.coord 1,
      x.coord 0 * y.coord 2 - y.coord 0 * x.coord 2,
      -(x.coord 0 * y.coord 3 - y.coord 0 * x.coord 3) +
        (x.coord 1 * y.coord 2 - x.coord 2 * y.coord 1)]⟩

@[simp, grind =] theorem lie_coord_zero [CommRing R] (x y : SagleMalcev4 R) :
    ⁅x, y⁆.coord 0 = 0 := rfl

@[simp, grind =] theorem lie_coord_one [CommRing R] (x y : SagleMalcev4 R) :
    ⁅x, y⁆.coord 1 = x.coord 0 * y.coord 1 - y.coord 0 * x.coord 1 := rfl

@[simp, grind =] theorem lie_coord_two [CommRing R] (x y : SagleMalcev4 R) :
    ⁅x, y⁆.coord 2 = x.coord 0 * y.coord 2 - y.coord 0 * x.coord 2 := rfl

@[simp, grind =] theorem lie_coord_three [CommRing R] (x y : SagleMalcev4 R) :
    ⁅x, y⁆.coord 3 =
      -(x.coord 0 * y.coord 3 - y.coord 0 * x.coord 3) +
        (x.coord 1 * y.coord 2 - x.coord 2 * y.coord 1) := rfl

/-- Standard `i`-th basis vector `eᵢ` of `SagleMalcev4 R`. -/
def basisVec (R : Type u) [Zero R] [One R] (i : Fin 4) : SagleMalcev4 R :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp, grind =] theorem basisVec_coord (R : Type u) [Zero R] [One R] (i j : Fin 4) :
    (basisVec R i).coord j = if j = i then 1 else 0 := rfl

private lemma malcevJacobian_coord_zero [CommRing R] (x y z : SagleMalcev4 R) :
    (malcevJacobian x y z).coord 0 = 0 := by simp [malcevJacobian_apply]

private lemma malcevJacobian_coord_one [CommRing R] (x y z : SagleMalcev4 R) :
    (malcevJacobian x y z).coord 1 = 0 := by
  simp only [malcevJacobian_apply, add_coord, lie_coord_one, lie_coord_zero]; ring

private lemma malcevJacobian_coord_two [CommRing R] (x y z : SagleMalcev4 R) :
    (malcevJacobian x y z).coord 2 = 0 := by
  simp only [malcevJacobian_apply, add_coord, lie_coord_two, lie_coord_zero]; ring

private lemma malcevJacobian_coord_three [CommRing R] (x y z : SagleMalcev4 R) :
    (malcevJacobian x y z).coord 3 =
      3 * (x.coord 0 * (y.coord 1 * z.coord 2 - y.coord 2 * z.coord 1) +
        y.coord 0 * (z.coord 1 * x.coord 2 - z.coord 2 * x.coord 1) +
        z.coord 0 * (x.coord 1 * y.coord 2 - x.coord 2 * y.coord 1)) := by
  simp only [malcevJacobian_apply, add_coord, lie_coord_three, lie_coord_zero, lie_coord_one,
    lie_coord_two]
  ring

/-- Over every commutative ring `R`, `SagleMalcev4 R` is a `MalcevRing`. -/
instance instMalcevRing [CommRing R] : MalcevRing (SagleMalcev4 R) where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp; ring
  malcev_jacobi x y z := by
    ext i
    fin_cases i
    · simp [malcevJacobian_coord_zero]
    · simp [malcevJacobian_coord_zero, malcevJacobian_coord_one]
    · simp [malcevJacobian_coord_zero, malcevJacobian_coord_two]
    · change (malcevJacobian x y ⁅x, z⁆).coord 3 = ⁅malcevJacobian x y z, x⁆.coord 3
      rw [malcevJacobian_coord_three, lie_coord_three, malcevJacobian_coord_zero,
        malcevJacobian_coord_one, malcevJacobian_coord_two, malcevJacobian_coord_three]
      simp only [lie_coord_zero, lie_coord_one, lie_coord_two]
      ring

/-- Over every commutative ring `R`, `SagleMalcev4 R` is a `MalcevAlgebra R`. -/
instance instMalcevAlgebra [CommRing R] : MalcevAlgebra R (SagleMalcev4 R) where
  smul_lie r x y := by ext i; fin_cases i <;> simp <;> ring
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

end Algebra

end SagleMalcev4

/-- Diagonal twisting map `diag(-1, 2, 1, 1)` on `SagleMalcev4 ℚ`. -/
def sagleMalcev4Twist : SagleMalcev4 ℚ →ₗ[ℚ] SagleMalcev4 ℚ where
  toFun x := ⟨![-x.coord 0, 2 * x.coord 1, x.coord 2, x.coord 3]⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem sagleMalcev4Twist_coord_zero (x : SagleMalcev4 ℚ) :
    (sagleMalcev4Twist x).coord 0 = -x.coord 0 := rfl

@[simp, grind =] theorem sagleMalcev4Twist_coord_one (x : SagleMalcev4 ℚ) :
    (sagleMalcev4Twist x).coord 1 = 2 * x.coord 1 := rfl

@[simp, grind =] theorem sagleMalcev4Twist_coord_two (x : SagleMalcev4 ℚ) :
    (sagleMalcev4Twist x).coord 2 = x.coord 2 := rfl

@[simp, grind =] theorem sagleMalcev4Twist_coord_three (x : SagleMalcev4 ℚ) :
    (sagleMalcev4Twist x).coord 3 = x.coord 3 := rfl

/-- The diagonal map `sagleMalcev4Twist = diag(-1, 2, 1, 1)` has identically vanishing cyclic
morphism defect on `SagleMalcev4 ℚ`. -/
theorem sagleMalcev4Twist_cyclic_morphDefect (x y z : SagleMalcev4 ℚ) :
    (ofMalcevAlgebra ℚ (SagleMalcev4 ℚ)).morphDefect sagleMalcev4Twist ⁅x, y⁆ z +
      (ofMalcevAlgebra ℚ (SagleMalcev4 ℚ)).morphDefect sagleMalcev4Twist ⁅y, z⁆ x +
      (ofMalcevAlgebra ℚ (SagleMalcev4 ℚ)).morphDefect sagleMalcev4Twist ⁅z, x⁆ y = 0 := by
  ext i
  fin_cases i <;> simp [morphDefect_def] <;> ring

/-- **Sharpness counterexample**: despite having vanishing cyclic morphism defect on
`SagleMalcev4 ℚ`, twisting `ofMalcevAlgebra ℚ (SagleMalcev4 ℚ)` by `sagleMalcev4Twist` fails to
be a Hom-Malcev algebra, showing that the Lie/Jacobian-compatibility hypothesis is sharp. -/
theorem not_isHomMalcev_ofMalcevAlgebra_twistBy_sagleMalcev4Twist :
    ¬ ((ofMalcevAlgebra ℚ (SagleMalcev4 ℚ)).twistBy sagleMalcev4Twist).IsHomMalcev := by
  intro h
  have hiff := (isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic
    sagleMalcev4Twist sagleMalcev4Twist_cyclic_morphDefect).mp h
  have hval := hiff (SagleMalcev4.basisVec ℚ 0) (SagleMalcev4.basisVec ℚ 1)
    (SagleMalcev4.basisVec ℚ 2)
  have h3 := congrArg (fun w : SagleMalcev4 ℚ ↦ w.coord 3) hval
  simp only [SagleMalcev4.malcevJacobian_coord_zero, SagleMalcev4.malcevJacobian_coord_one,
    SagleMalcev4.malcevJacobian_coord_two, SagleMalcev4.malcevJacobian_coord_three,
    SagleMalcev4.lie_coord_zero, SagleMalcev4.lie_coord_one, SagleMalcev4.lie_coord_two,
    SagleMalcev4.lie_coord_three, sagleMalcev4Twist_coord_zero, sagleMalcev4Twist_coord_one,
    sagleMalcev4Twist_coord_two, sagleMalcev4Twist_coord_three, SagleMalcev4.basisVec_coord,
    ↓reduceIte, Fin.isValue, Fin.reduceEq] at h3
  have h09 := congrArg (· + 6) h3
  norm_num at h09

end Witnesses

end HomBracketAlgebra

end
