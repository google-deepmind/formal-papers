module

public import PaperLib.Algebra.HomAlgebra.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Tactic.FinCases

/-!
# Hom-Lie Algebras, Morphisms, Equivalences, and Canonical Constructions

Foundational theory of Hom-Lie algebras over an arbitrary commutative ring `R`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including multiplicativity,
alternativity, regularity, abelian Hom-Lie algebras, morphisms and equivalences, Lie-algebra
untwisted and Yau-twisted Hom-Lie algebras, zero-twist skew-symmetric algebras, and binary and
indexed direct products.

## Main definitions

- `PaperLib.HomLieAlgebra`: an `R`-module equipped with an `R`-linear twisting endomorphism
  `twist` and a skew-symmetric `R`-bilinear bracket satisfying the Hom-Jacobi identity.
- `PaperLib.HomLieAlgebra.IsMultiplicative`, `PaperLib.HomLieAlgebra.IsAlternating`,
  `PaperLib.HomLieAlgebra.IsRegular`, `PaperLib.HomLieAlgebra.IsAbelian`: structural typeclasses
  for multiplicative, alternating (`[x, x] = 0`), regular (`twist` bijective), and abelian
  Hom-Lie algebras.
- `PaperLib.HomLieAlgebra.toHomAlgebra`, `PaperLib.HomLieAlgebra.toAlternatingMap`,
  `PaperLib.HomLieAlgebra.IsRegular.twistEquiv`: embedding into multiplicative `HomAlgebra`,
  `2`-variable alternating map view, and linear automorphism bundled from regularity.
- `PaperLib.HomLieAlgebra.ofAlternating`, `PaperLib.HomLieAlgebra.ofLieAlgebra`,
  `PaperLib.HomLieAlgebra.ofLieAlgebraTwist`, `PaperLib.HomLieAlgebra.yauTwist`,
  `PaperLib.HomLieAlgebra.ofZeroTwist`, `PaperLib.HomLieAlgebra.abelian`,
  `PaperLib.HomLieAlgebra.zero`, `PaperLib.HomLieAlgebra.prod`, `PaperLib.HomLieAlgebra.pi`:
  canonical Hom-Lie algebra constructions.
- `PaperLib.HomLieHom`, `PaperLib.HomLieEquiv`: bundled Hom-Lie algebra morphisms and
  equivalences, embedding into `HomAlgebraHom`, product projections and injections
  (`PaperLib.HomLieHom.fst`, `PaperLib.HomLieHom.snd`, `PaperLib.HomLieHom.inl`,
  `PaperLib.HomLieHom.inr`), and equivalence transfer theorems.

## Main results

- `PaperLib.HomLieAlgebra.bracket_skew`, `PaperLib.HomLieAlgebra.bracket_add_symm`,
  `PaperLib.HomLieAlgebra.bracket_self`, `PaperLib.HomLieAlgebra.hom_jacobi`,
  `PaperLib.HomLieAlgebra.hom_jacobi_right`: skew-symmetry, alternativity when `2` is invertible,
  and left/right Hom-Jacobi identities.
- `PaperLib.HomLieAlgebra.IsMultiplicative.map_twistPow_bracket`: `α^n [x, y] = [α^n x, α^n y]`
  for all `n : ℕ`.
- `PaperLib.HomLieAlgebra.yauTwist`: Yau twisting of an arbitrary Hom-Lie algebra along a
  commuting bracket-preserving linear endomorphism.
- `PaperLib.HomLieEquiv.isMultiplicative_iff`, `PaperLib.HomLieEquiv.isAlternating_iff`,
  `PaperLib.HomLieEquiv.isRegular_iff`, `PaperLib.HomLieEquiv.isAbelian_iff`: transfer of
  structural properties along Hom-Lie equivalences.

## References

- J. T. Hartwig, D. Larsson, and S. D. Silvestrov, *Deformations of Lie algebras using
  $\sigma$-derivations*, Journal of Algebra **295** (2006), no. 2, 314–361
  (`doi:10.1016/j.jalgebra.2005.07.036`).
- A. Makhlouf and S. D. Silvestrov, *Hom-algebra structures*, Journal of Generalized Lie Theory
  and Applications **2** (2008), no. 2, 51–64 (`doi:10.4303/jglta/s070206`).
- Q. Jin and X. Li, *Hom-Lie algebra structures on semi-simple Lie algebras*, Journal of Algebra
  **319** (2008), no. 4, 1398–1408 (`doi:10.1016/j.jalgebra.2007.12.005`).
- D. Yau, *Hom-algebras and homology*, Journal of Lie Theory **19** (2009), no. 2, 409–421.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York–Berlin, 1972 (`doi:10.1007/978-1-4612-6398-2`).
- N. Jacobson, *Basic Algebra. I*, W. H. Freeman and Co., San Francisco, CA, 1974.
* Shadi Shaqaqha, Nadeen Kdaisat, *Extraction Algorithm of Hom-Lie Algebras Based on Solvable
  and Nilpotent Groups*, arXiv:2303.14826 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁

namespace PaperLib

/-! ### 1. Hom-Lie Algebras and Properties -/

section HomLieAlgebra

/-- A *Hom-Lie algebra* over a commutative ring `R` is an `R`-module `L` equipped with an
`R`-linear twisting endomorphism `twist : L →ₗ[R] L` and an `R`-bilinear map
`bracket : L →ₗ[R] L →ₗ[R] L` satisfying skew-symmetry `[x, y] = -[y, x]` and the Hom-Jacobi
identity `[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0`. -/
@[ext]
structure HomLieAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
    extends HomModule R L where
  /-- The `R`-bilinear bracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Skew-symmetry: `[x, y] = -[y, x]`. -/
  bracket_skew' : ∀ x y : L, bracket x y = -bracket y x
  /-- Hom-Jacobi identity: `[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0`. -/
  hom_jacobi' : ∀ x y z : L,
    bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
      bracket (twist z) (bracket x y) = 0

namespace HomLieAlgebra

section Basic

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]

/-- Skew-symmetry of the bracket in a Hom-Lie algebra: `[x, y] = -[y, x]`. -/
theorem bracket_skew (H : HomLieAlgebra R L) (x y : L) :
    H.bracket x y = -H.bracket y x :=
  H.bracket_skew' x y

/-- Anticommutativity `[x, y] + [y, x] = 0` of the Hom-Lie bracket. -/
theorem bracket_add_symm (H : HomLieAlgebra R L) (x y : L) :
    H.bracket x y + H.bracket y x = 0 := by
  rw [H.bracket_skew x y, neg_add_cancel]

/-- The Hom-Jacobi identity in a Hom-Lie algebra. -/
theorem hom_jacobi (H : HomLieAlgebra R L) (x y z : L) :
    H.bracket (H.twist x) (H.bracket y z) + H.bracket (H.twist y) (H.bracket z x) +
      H.bracket (H.twist z) (H.bracket x y) = 0 :=
  H.hom_jacobi' x y z

/-- Right-handed form of the Hom-Jacobi identity:
`[[y, z], α(x)] + [[z, x], α(y)] + [[x, y], α(z)] = 0`. -/
theorem hom_jacobi_right (H : HomLieAlgebra R L) (x y z : L) :
    H.bracket (H.bracket y z) (H.twist x) + H.bracket (H.bracket z x) (H.twist y) +
      H.bracket (H.bracket x y) (H.twist z) = 0 := by
  rw [H.bracket_skew (H.bracket y z) (H.twist x),
    H.bracket_skew (H.bracket z x) (H.twist y),
    H.bracket_skew (H.bracket x y) (H.twist z),
    ← neg_add, ← neg_add, neg_eq_zero, H.hom_jacobi x y z]

/-- Additivity of the Hom-Lie bracket in its first argument. -/
theorem bracket_add_left (H : HomLieAlgebra R L) (x₁ x₂ y : L) :
    H.bracket (x₁ + x₂) y = H.bracket x₁ y + H.bracket x₂ y :=
  congrArg (fun f ↦ f y) (map_add H.bracket x₁ x₂)

/-- Additivity of the Hom-Lie bracket in its second argument. -/
theorem bracket_add_right (H : HomLieAlgebra R L) (x y₁ y₂ : L) :
    H.bracket x (y₁ + y₂) = H.bracket x y₁ + H.bracket x y₂ :=
  map_add (H.bracket x) y₁ y₂

/-- Left zero bracket vanishes. -/
theorem bracket_zero_left (H : HomLieAlgebra R L) (y : L) : H.bracket 0 y = 0 := by
  simp

/-- Right zero bracket vanishes. -/
@[simp]
theorem bracket_zero_right (H : HomLieAlgebra R L) (x : L) : H.bracket x 0 = 0 := by
  simp

/-- Diagonal brackets satisfy `2 • [x, x] = 0` in any Hom-Lie algebra. -/
theorem two_nsmul_bracket_self (H : HomLieAlgebra R L) (x : L) :
    2 • H.bracket x x = 0 := by
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr (H.bracket_skew x x)

/-- Diagonal brackets vanish when `2` is invertible in `R`. -/
theorem bracket_self (H : HomLieAlgebra R L) [Invertible (2 : R)] (x : L) :
    H.bracket x x = 0 := by
  have h : (2 : R) • H.bracket x x = 0 := by
    simpa [two_smul, two_nsmul] using H.two_nsmul_bracket_self x
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h

/-- Equivalence between left and right Hom-Jacobi identities for a skew-symmetric bracket. -/
theorem hom_jacobi_iff_right (b : L →ₗ[R] L →ₗ[R] L) (hb : ∀ x y : L, b x y = -b y x)
    (α : L →ₗ[R] L) :
    (∀ x y z : L,
      b (α x) (b y z) + b (α y) (b z x) + b (α z) (b x y) = 0) ↔
      (∀ x y z : L,
        b (b y z) (α x) + b (b z x) (α y) + b (b x y) (α z) = 0) := by
  constructor
  · intro h x y z
    rw [hb (b y z) (α x), hb (b z x) (α y), hb (b x y) (α z),
      ← neg_add, ← neg_add, neg_eq_zero]
    exact h x y z
  · intro h x y z
    rw [hb (α x) (b y z), hb (α y) (b z x), hb (α z) (b x y),
      ← neg_add, ← neg_add, neg_eq_zero]
    exact h x y z

/-- Construct a `HomLieAlgebra` from an alternating bracket `[x, x] = 0` (which automatically
implies skew-symmetry in arbitrary characteristic) and the Hom-Jacobi identity. -/
@[expose]
def ofAlternating (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, bracket x x = 0)
    (hjacobi : ∀ x y z : L,
      bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
        bracket (twist z) (bracket x y) = 0) : HomLieAlgebra R L where
  twist := twist
  bracket := bracket
  bracket_skew' x y := by
    have h := hself (x + y)
    simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  hom_jacobi' := hjacobi

/-- The twisting map of `HomLieAlgebra.ofAlternating` is `twist`. -/
@[simp, grind =]
theorem ofAlternating_twist (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, bracket x x = 0)
    (hjacobi : ∀ x y z : L,
      bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
        bracket (twist z) (bracket x y) = 0) :
    (ofAlternating twist bracket hself hjacobi).twist = twist := rfl

/-- The bracket of `HomLieAlgebra.ofAlternating` is `bracket`. -/
@[simp, grind =]
theorem ofAlternating_bracket (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, bracket x x = 0)
    (hjacobi : ∀ x y z : L,
      bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
        bracket (twist z) (bracket x y) = 0) :
    (ofAlternating twist bracket hself hjacobi).bracket = bracket := rfl

/-- A Hom-Lie algebra `H` is *multiplicative* if `twist` preserves the bracket:
`α([x, y]) = [α(x), α(y)]` for all `x, y`. -/
class IsMultiplicative (H : HomLieAlgebra R L) : Prop where
  /-- Multiplicativity of the twisting map with respect to the bracket. -/
  map_bracket' : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `HomLieAlgebra.IsMultiplicative`. -/
@[grind =]
theorem isMultiplicative_iff (H : HomLieAlgebra R L) :
    H.IsMultiplicative ↔
      ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket', fun h ↦ ⟨h⟩⟩

/-- Multiplicativity of the twisting map in a multiplicative Hom-Lie algebra. -/
@[simp, grind =]
theorem IsMultiplicative.map_bracket {H : HomLieAlgebra R L} [H.IsMultiplicative] (x y : L) :
    H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  IsMultiplicative.map_bracket' x y

/-- Iterates `α^n` of the twisting map preserve the bracket in a multiplicative Hom-Lie
algebra. -/
@[simp, grind =]
theorem IsMultiplicative.map_twistPow_bracket {H : HomLieAlgebra R L} [H.IsMultiplicative]
    (n : ℕ) (x y : L) :
    H.twistPow n (H.bracket x y) = H.bracket (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- View a multiplicative Hom-Lie algebra as a multiplicative `HomAlgebra`. -/
@[expose]
def toHomAlgebra (H : HomLieAlgebra R L) [H.IsMultiplicative] : HomAlgebra R L where
  twist := H.twist
  mul := H.bracket
  map_mul' _ _ := IsMultiplicative.map_bracket _ _

/-- The twisting map of `H.toHomAlgebra` is `H.twist`. -/
@[simp, grind =]
theorem toHomAlgebra_twist (H : HomLieAlgebra R L) [H.IsMultiplicative] (x : L) :
    H.toHomAlgebra.twist x = H.twist x := rfl

/-- The multiplication of `H.toHomAlgebra` is `H.bracket`. -/
@[simp, grind =]
theorem toHomAlgebra_mul (H : HomLieAlgebra R L) [H.IsMultiplicative] (x y : L) :
    H.toHomAlgebra.mul x y = H.bracket x y := rfl

/-- A Hom-Lie algebra `H` is *alternating* if `[x, x] = 0` for all `x : L`. -/
class IsAlternating (H : HomLieAlgebra R L) : Prop where
  /-- Alternativity of the bracket: `[x, x] = 0`. -/
  bracket_self' : ∀ x : L, H.bracket x x = 0

/-- Characterization of `HomLieAlgebra.IsAlternating`. -/
@[grind =]
theorem isAlternating_iff (H : HomLieAlgebra R L) :
    H.IsAlternating ↔ ∀ x : L, H.bracket x x = 0 :=
  ⟨fun h ↦ h.bracket_self', fun h ↦ ⟨h⟩⟩

/-- Alternativity `[x, x] = 0` in an alternating Hom-Lie algebra. -/
theorem IsAlternating.bracket_self {H : HomLieAlgebra R L} [H.IsAlternating] (x : L) :
    H.bracket x x = 0 :=
  IsAlternating.bracket_self' x

/-- Every Hom-Lie algebra over a ring where `2` is invertible is alternating. -/
instance (priority := 100) IsAlternating.ofInvertibleTwo {H : HomLieAlgebra R L}
    [Invertible (2 : R)] : H.IsAlternating where
  bracket_self' := H.bracket_self

/-- Every Hom-Lie algebra built via `HomLieAlgebra.ofAlternating` is alternating. -/
instance instIsAlternatingOfAlternating (twist : L →ₗ[R] L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (hself : ∀ x : L, bracket x x = 0)
    (hjacobi : ∀ x y z : L,
      bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
        bracket (twist z) (bracket x y) = 0) :
    (ofAlternating twist bracket hself hjacobi).IsAlternating where
  bracket_self' := hself

/-- View the bracket of an alternating Hom-Lie algebra as a `2`-variable alternating map
`L [⋀^Fin 2]→ₗ[R] L`. -/
@[expose]
def toAlternatingMap (H : HomLieAlgebra R L) [H.IsAlternating] : L [⋀^Fin 2]→ₗ[R] L where
  toFun v := H.bracket (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv, IsAlternating.bracket_self]
    · dsimp at hv; rw [hv, IsAlternating.bracket_self]
    · exact absurd rfl hij

/-- Evaluation of `toAlternatingMap` on `![x, y]`. -/
@[simp, grind =]
theorem toAlternatingMap_apply (H : HomLieAlgebra R L) [H.IsAlternating] (x y : L) :
    H.toAlternatingMap ![x, y] = H.bracket x y := rfl

/-- A Hom-Lie algebra `H` is *regular* if its twisting endomorphism `H.twist` is bijective
(an `R`-linear automorphism). -/
class IsRegular (H : HomLieAlgebra R L) : Prop where
  /-- Bijectivity of the twisting endomorphism. -/
  bijective_twist : Function.Bijective H.twist

/-- Characterization of `HomLieAlgebra.IsRegular` via `Function.Bijective H.twist`. -/
@[grind =]
theorem isRegular_iff (H : HomLieAlgebra R L) :
    H.IsRegular ↔ Function.Bijective H.twist :=
  ⟨fun h ↦ h.bijective_twist, fun h ↦ ⟨h⟩⟩

/-- Bundle the twisting endomorphism of a regular Hom-Lie algebra as a linear equivalence. -/
@[expose]
noncomputable def IsRegular.twistEquiv (H : HomLieAlgebra R L) [H.IsRegular] : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective H.twist IsRegular.bijective_twist

/-- Evaluation of `IsRegular.twistEquiv` matches `H.twist`. -/
@[simp, grind =]
theorem IsRegular.twistEquiv_apply (H : HomLieAlgebra R L) [H.IsRegular] (x : L) :
    IsRegular.twistEquiv H x = H.twist x := rfl

/-- A Hom-Lie algebra `H` is *abelian* if `[x, y] = 0` for all `x, y`. -/
class IsAbelian (H : HomLieAlgebra R L) : Prop where
  /-- Vanishing of all brackets. -/
  bracket_eq_zero : ∀ x y : L, H.bracket x y = 0

/-- Characterization of `HomLieAlgebra.IsAbelian`. -/
@[grind =]
theorem isAbelian_iff (H : HomLieAlgebra R L) :
    H.IsAbelian ↔ ∀ x y : L, H.bracket x y = 0 :=
  ⟨fun h ↦ h.bracket_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Evaluation of the bracket in an abelian Hom-Lie algebra. -/
theorem IsAbelian.bracket_apply {H : HomLieAlgebra R L} [H.IsAbelian] (x y : L) :
    H.bracket x y = 0 :=
  IsAbelian.bracket_eq_zero x y

/-- Every abelian Hom-Lie algebra is multiplicative. -/
instance (priority := 100) IsAbelian.instIsMultiplicative {H : HomLieAlgebra R L} [H.IsAbelian] :
    H.IsMultiplicative where
  map_bracket' x y := by simp [IsAbelian.bracket_apply]

/-- Every abelian Hom-Lie algebra is alternating. -/
instance (priority := 100) IsAbelian.instIsAlternating {H : HomLieAlgebra R L} [H.IsAbelian] :
    H.IsAlternating where
  bracket_self' x := IsAbelian.bracket_apply x x

/-- Every Hom-Lie algebra on a subsingleton module is abelian. -/
instance instIsAbelianOfSubsingleton (H : HomLieAlgebra R L) [Subsingleton L] : H.IsAbelian where
  bracket_eq_zero _ _ := Subsingleton.elim _ _

/-! ### 2. Canonical Constructions -/

end Basic

section LieCanonical

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- Every `R`-Lie algebra is a multiplicative Hom-Lie algebra with twisting map `id_L`. -/
@[expose]
def ofLieAlgebra : HomLieAlgebra R L where
  twist := LinearMap.id
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun y₁ y₂ ↦ lie_add x y₁ y₂
          map_smul' := fun r y ↦ LieAlgebra.lie_smul r x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_lie x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ smul_lie r x y }
  bracket_skew' x y := (lie_skew x y).symm
  hom_jacobi' x y z := by
    simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact lie_jacobi x y z

/-- The twisting map of `ofLieAlgebra R L` is the identity. -/
@[simp, grind =]
theorem ofLieAlgebra_twist (x : L) :
    (ofLieAlgebra R L).twist x = x := rfl

/-- The bracket of `ofLieAlgebra R L` is the Lie bracket. -/
@[simp, grind =]
theorem ofLieAlgebra_bracket (x y : L) :
    (ofLieAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

/-- `ofLieAlgebra R L` is always multiplicative. -/
instance instIsMultiplicativeOfLieAlgebra :
    (ofLieAlgebra R L).IsMultiplicative where
  map_bracket' _ _ := rfl

/-- `ofLieAlgebra R L` is always alternating. -/
instance instIsAlternatingOfLieAlgebra :
    (ofLieAlgebra R L).IsAlternating where
  bracket_self' := lie_self

/-- `ofLieAlgebra R L` is always regular. -/
instance instIsRegularOfLieAlgebra :
    (ofLieAlgebra R L).IsRegular where
  bijective_twist := Function.bijective_id

/-- Yau's twisting construction on a Lie `R`-algebra `L` along a Lie algebra endomorphism
`α : L →ₗ⁅R⁆ L`, producing the multiplicative Hom-Lie algebra `(L, α ∘ [·, ·], α)`. -/
@[expose]
def ofLieAlgebraTwist (α : L →ₗ⁅R⁆ L) : HomLieAlgebra R L where
  twist := α.toLinearMap
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ α ⁅x, y⁆
          map_add' := fun y₁ y₂ ↦ by simp [lie_add]
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [add_lie]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [smul_lie] }
  bracket_skew' x y := by simp
  hom_jacobi' x y z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LieHom.coe_toLinearMap]
    calc α ⁅α x, α ⁅y, z⁆⁆ + α ⁅α y, α ⁅z, x⁆⁆ + α ⁅α z, α ⁅x, y⁆⁆
        = α (α ⁅x, ⁅y, z⁆⁆) + α (α ⁅y, ⁅z, x⁆⁆) + α (α ⁅z, ⁅x, y⁆⁆) := by simp
      _ = α (α (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆)) := by simp [map_add]
      _ = 0 := by rw [lie_jacobi, map_zero, map_zero]

/-- The twisting map of `ofLieAlgebraTwist α` is `α`. -/
@[simp, grind =]
theorem ofLieAlgebraTwist_twist (α : L →ₗ⁅R⁆ L) (x : L) :
    (ofLieAlgebraTwist α).twist x = α x := rfl

/-- The bracket of `ofLieAlgebraTwist α` is `α ⁅x, y⁆`. -/
@[simp, grind =]
theorem ofLieAlgebraTwist_bracket (α : L →ₗ⁅R⁆ L) (x y : L) :
    (ofLieAlgebraTwist α).bracket x y = α ⁅x, y⁆ := rfl

/-- `ofLieAlgebraTwist α` is always multiplicative. -/
instance instIsMultiplicativeOfLieAlgebraTwist (α : L →ₗ⁅R⁆ L) :
    (ofLieAlgebraTwist α).IsMultiplicative where
  map_bracket' x y := by simp

/-- `ofLieAlgebraTwist α` is always alternating. -/
instance instIsAlternatingOfLieAlgebraTwist (α : L →ₗ⁅R⁆ L) :
    (ofLieAlgebraTwist α).IsAlternating where
  bracket_self' x := by simp

end LieCanonical

section Canonical

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]

variable (R L) in
/-- Any skew-symmetric `R`-bilinear map `b : L →ₗ[R] L →ₗ[R] L` together with the zero twisting
map forms a multiplicative Hom-Lie algebra. -/
@[expose]
def ofZeroTwist (b : L →ₗ[R] L →ₗ[R] L) (hb : ∀ x y : L, b x y = -b y x) : HomLieAlgebra R L where
  twist := 0
  bracket := b
  bracket_skew' := hb
  hom_jacobi' x y z := by simp

/-- The twisting map of `ofZeroTwist` is `0`. -/
@[simp, grind =]
theorem ofZeroTwist_twist (b : L →ₗ[R] L →ₗ[R] L) (hb : ∀ x y : L, b x y = -b y x) (x : L) :
    (ofZeroTwist R L b hb).twist x = 0 := rfl

/-- The bracket of `ofZeroTwist` is `b`. -/
@[simp, grind =]
theorem ofZeroTwist_bracket (b : L →ₗ[R] L →ₗ[R] L) (hb : ∀ x y : L, b x y = -b y x) (x y : L) :
    (ofZeroTwist R L b hb).bracket x y = b x y := rfl

/-- `ofZeroTwist` is always multiplicative. -/
instance instIsMultiplicativeOfZeroTwist (b : L →ₗ[R] L →ₗ[R] L)
    (hb : ∀ x y : L, b x y = -b y x) : (ofZeroTwist R L b hb).IsMultiplicative where
  map_bracket' _ _ := by simp

variable (R L) in
/-- The abelian Hom-Lie algebra `(L, 0, α)` for any `R`-linear endomorphism `α : L →ₗ[R] L`. -/
@[expose]
def abelian (α : L →ₗ[R] L) : HomLieAlgebra R L where
  twist := α
  bracket := 0
  bracket_skew' _ _ := by simp
  hom_jacobi' _ _ _ := by simp

/-- The twisting map of `abelian R L α` is `α`. -/
@[simp, grind =]
theorem abelian_twist (α : L →ₗ[R] L) (x : L) : (abelian R L α).twist x = α x := rfl

/-- The bracket of `abelian R L α` is `0`. -/
@[simp, grind =]
theorem abelian_bracket (α : L →ₗ[R] L) (x y : L) : (abelian R L α).bracket x y = 0 := rfl

/-- `abelian R L α` is always abelian. -/
instance instIsAbelianAbelian (α : L →ₗ[R] L) : (abelian R L α).IsAbelian where
  bracket_eq_zero _ _ := rfl

variable (R L) in
/-- The trivial abelian Hom-Lie algebra `(L, 0, id_L)` with zero bracket and identity twist. -/
@[expose]
def zero : HomLieAlgebra R L := abelian R L LinearMap.id

/-- Evaluation of the twist map on `HomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_twist (x : L) : (zero R L).twist x = x := rfl

/-- Evaluation of the bracket on `HomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_bracket_apply (x y : L) : (zero R L).bracket x y = 0 := rfl

/-- `HomLieAlgebra.zero R L` is always abelian. -/
instance instIsAbelianZero : (zero R L).IsAbelian where
  bracket_eq_zero _ _ := rfl

/-- `HomLieAlgebra.zero R L` is always regular. -/
instance instIsRegularZero : (zero R L).IsRegular where
  bijective_twist := Function.bijective_id

/-- Inhabited instance on `HomLieAlgebra R L`. -/
instance instInhabited : Inhabited (HomLieAlgebra R L) := ⟨abelian R L LinearMap.id⟩

/-- **Yau twisting** of a Hom-Lie algebra `H = (L, [·, ·], γ)` by a bracket-preserving linear
endomorphism `α : L →ₗ[R] L`: replaces `[·, ·]` by `α ∘ [·, ·]` and `γ` by `α ∘ γ`. -/
@[expose]
def yauTwist (H : HomLieAlgebra R L) (α : L →ₗ[R] L)
    (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y)) : HomLieAlgebra R L where
  twist := α.comp H.twist
  bracket :=
    { toFun := fun x ↦ α.comp (H.bracket x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  bracket_skew' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [H.bracket_skew x y, map_neg]
  hom_jacobi' x y z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [← hα (H.twist x) (H.bracket y z), ← hα (H.twist y) (H.bracket z x),
      ← hα (H.twist z) (H.bracket x y)]
    simp only [← map_add, H.hom_jacobi, map_zero]

/-- Evaluation of the twist map of `H.yauTwist α hα`. -/
@[simp, grind =]
theorem yauTwist_twist_apply (H : HomLieAlgebra R L) (α : L →ₗ[R] L)
    (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y)) (x : L) :
    (H.yauTwist α hα).twist x = α (H.twist x) := rfl

/-- Evaluation of the bracket of `H.yauTwist α hα`. -/
@[simp, grind =]
theorem yauTwist_bracket_apply (H : HomLieAlgebra R L) (α : L →ₗ[R] L)
    (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y)) (x y : L) :
    (H.yauTwist α hα).bracket x y = α (H.bracket x y) := rfl

/-- Yau twisting preserves multiplicativity when `α` commutes with `H.twist`. -/
theorem isMultiplicative_yauTwist (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (α : L →ₗ[R] L) (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y))
    (hcomm : ∀ x : L, α (H.twist x) = H.twist (α x)) :
    (H.yauTwist α hα).IsMultiplicative where
  map_bracket' x y := by
    change α (H.twist (α (H.bracket x y))) = α (H.bracket (α (H.twist x)) (α (H.twist y)))
    rw [← hcomm, IsMultiplicative.map_bracket, ← hα]

/-- Yau twisting preserves alternativity. -/
instance instIsAlternatingYauTwist (H : HomLieAlgebra R L) [H.IsAlternating]
    (α : L →ₗ[R] L) (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y)) :
    (H.yauTwist α hα).IsAlternating where
  bracket_self' x := by simp [IsAlternating.bracket_self]

/-- Yau twisting preserves abelianness. -/
instance instIsAbelianYauTwist (H : HomLieAlgebra R L) [H.IsAbelian]
    (α : L →ₗ[R] L) (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y)) :
    (H.yauTwist α hα).IsAbelian where
  bracket_eq_zero x y := by simp [IsAbelian.bracket_apply]

/-- Yau twisting by a bijective endomorphism preserves regularity. -/
theorem isRegular_yauTwist (H : HomLieAlgebra R L) [H.IsRegular] (α : L →ₗ[R] L)
    (hα : ∀ x y : L, α (H.bracket x y) = H.bracket (α x) (α y))
    (hbij : Function.Bijective α) :
    (H.yauTwist α hα).IsRegular where
  bijective_twist := hbij.comp IsRegular.bijective_twist

/-- Direct product `(L₁ × L₂, [·, ·], α₁ × α₂)` of two Hom-Lie algebras. -/
@[expose]
def prod {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) : HomLieAlgebra R (L₁ × L₂) where
  twist := (H₁.toHomModule.prod H₂.toHomModule).twist
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2)
          map_add' := fun y₁ y₂ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun r y ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        Prod.ext (H₁.bracket_add_left x₁.1 x₂.1 y.1) (H₂.bracket_add_left x₁.2 x₂.2 y.2)
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext <;> simp }
  bracket_skew' x y := Prod.ext (H₁.bracket_skew x.1 y.1) (H₂.bracket_skew x.2 y.2)
  hom_jacobi' x y z := by
    ext
    · simpa using H₁.hom_jacobi x.1 y.1 z.1
    · simpa using H₂.hom_jacobi x.2 y.2 z.2

/-- Evaluation of the twisting map on a binary product Hom-Lie algebra. -/
@[simp, grind =]
theorem prod_twist_apply {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) (x : L₁ × L₂) :
    (H₁.prod H₂).twist x = (H₁.twist x.1, H₂.twist x.2) := rfl

/-- Evaluation of the bracket on a binary product Hom-Lie algebra. -/
@[simp, grind =]
theorem prod_bracket_apply {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) (x y : L₁ × L₂) :
    (H₁.prod H₂).bracket x y = (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2) := rfl

/-- The binary product of two multiplicative Hom-Lie algebras is multiplicative. -/
instance instIsMultiplicativeProd {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] : (H₁.prod H₂).IsMultiplicative where
  map_bracket' x y := by ext <;> simp

/-- The binary product of two alternating Hom-Lie algebras is alternating. -/
instance instIsAlternatingProd {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsAlternating] [H₂.IsAlternating] : (H₁.prod H₂).IsAlternating where
  bracket_self' x := by ext <;> simp [IsAlternating.bracket_self]

/-- The binary product of two regular Hom-Lie algebras is regular. -/
instance instIsRegularProd {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsRegular] [H₂.IsRegular] : (H₁.prod H₂).IsRegular where
  bijective_twist := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
    · have h₁ : H₁.twist x.1 = H₁.twist y.1 := congrArg Prod.fst h
      have h₂ : H₂.twist x.2 = H₂.twist y.2 := congrArg Prod.snd h
      exact Prod.ext ((IsRegular.bijective_twist (H := H₁)).1 h₁)
        ((IsRegular.bijective_twist (H := H₂)).1 h₂)
    · obtain ⟨x₁, hx₁⟩ := (IsRegular.bijective_twist (H := H₁)).2 y.1
      obtain ⟨x₂, hx₂⟩ := (IsRegular.bijective_twist (H := H₂)).2 y.2
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- The binary product of two abelian Hom-Lie algebras is abelian. -/
instance instIsAbelianProd {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsAbelian] [H₂.IsAbelian] : (H₁.prod H₂).IsAbelian where
  bracket_eq_zero x y := by ext <;> simp [IsAbelian.bracket_apply]

/-- Indexed direct product `∀ i, L i` of a family of Hom-Lie algebras over `R`. -/
@[expose]
def pi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (H : ∀ i, HomLieAlgebra R (L i)) : HomLieAlgebra R (∀ i, L i) where
  twist :=
    { toFun := fun x i ↦ (H i).twist (x i)
      map_add' := fun x y ↦ funext fun i ↦ map_add _ (x i) (y i)
      map_smul' := fun r x ↦ funext fun i ↦ map_smul _ r (x i) }
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y i ↦ (H i).bracket (x i) (y i)
          map_add' := fun y₁ y₂ ↦ funext fun i ↦ map_add _ (y₁ i) (y₂ i)
          map_smul' := fun r y ↦ funext fun i ↦ map_smul _ r (y i) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ funext fun i ↦ by
        simp [LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ funext fun i ↦ by
        simp [LinearMap.smul_apply] }
  bracket_skew' x y := funext fun i ↦ (H i).bracket_skew (x i) (y i)
  hom_jacobi' x y z := funext fun i ↦ (H i).hom_jacobi (x i) (y i) (z i)

/-- Evaluation of the twisting map on an indexed product Hom-Lie algebra. -/
@[simp, grind =]
theorem pi_twist_apply {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (H : ∀ i, HomLieAlgebra R (L i)) (x : ∀ i, L i) (i : ι) :
    (pi H).twist x i = (H i).twist (x i) := rfl

/-- Evaluation of the bracket on an indexed product Hom-Lie algebra. -/
@[simp, grind =]
theorem pi_bracket_apply {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module R (L i)] (H : ∀ i, HomLieAlgebra R (L i)) (x y : ∀ i, L i) (i : ι) :
    (pi H).bracket x y i = (H i).bracket (x i) (y i) := rfl

/-- An indexed product of multiplicative Hom-Lie algebras is multiplicative. -/
instance instIsMultiplicativePi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module R (L i)] (H : ∀ i, HomLieAlgebra R (L i)) [∀ i, (H i).IsMultiplicative] :
    (pi H).IsMultiplicative where
  map_bracket' x y := funext fun i ↦ by simp

/-- An indexed product of alternating Hom-Lie algebras is alternating. -/
instance instIsAlternatingPi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module R (L i)] (H : ∀ i, HomLieAlgebra R (L i)) [∀ i, (H i).IsAlternating] :
    (pi H).IsAlternating where
  bracket_self' x := funext fun i ↦ by simp [IsAlternating.bracket_self]

/-- An indexed product of regular Hom-Lie algebras is regular. -/
instance instIsRegularPi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module R (L i)] (H : ∀ i, HomLieAlgebra R (L i)) [∀ i, (H i).IsRegular] :
    (pi H).IsRegular where
  bijective_twist := by
    refine ⟨fun x y h ↦ funext fun i ↦ ?_, fun y ↦ ?_⟩
    · exact (IsRegular.bijective_twist (H := H i)).1 (congrFun h i)
    · choose x hx using fun i ↦ (IsRegular.bijective_twist (H := H i)).2 (y i)
      exact ⟨x, funext hx⟩

/-- An indexed product of abelian Hom-Lie algebras is abelian. -/
instance instIsAbelianPi {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module R (L i)] (H : ∀ i, HomLieAlgebra R (L i)) [∀ i, (H i).IsAbelian] :
    (pi H).IsAbelian where
  bracket_eq_zero x y := funext fun i ↦ by simp [IsAbelian.bracket_apply]

end Canonical

end HomLieAlgebra

end HomLieAlgebra

/-! ### 3. Morphisms of Hom-Lie Algebras -/

/-- A morphism of Hom-Lie algebras `f : H₁ → H₂` is a Hom-module morphism preserving brackets:
`f [x, y]₁ = [f x, f y]₂`. -/
structure HomLieHom {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) extends
    HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- Preservation of the Hom-Lie bracket. -/
  map_bracket' : ∀ x y : L₁,
    toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)

namespace HomLieHom

section Basic

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂} {H₃ : HomLieAlgebra R L₃}

/-- Coercion of a Hom-Lie algebra morphism to a function `L₁ → L₂`. -/
instance instFunLike : FunLike (HomLieHom H₁ H₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- `LinearMapClass` instance on `HomLieHom`. -/
instance instLinearMapClass : LinearMapClass (HomLieHom H₁ H₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Extensionality for `HomLieHom`. -/
@[ext]
theorem ext {f g : HomLieHom H₁ H₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `toHomModuleHom` on a Hom-Lie morphism. -/
@[simp, grind =]
theorem coe_toHomModuleHom (f : HomLieHom H₁ H₂) (x : L₁) : f.toHomModuleHom x = f x := rfl

/-- Evaluation of `toLinearMap` on a Hom-Lie morphism. -/
@[simp, grind =]
theorem coe_toLinearMap (f : HomLieHom H₁ H₂) (x : L₁) : f.toLinearMap x = f x := rfl

/-- A Hom-Lie morphism commutes with twisting maps. -/
@[simp, grind =]
theorem map_twist (f : HomLieHom H₁ H₂) (x : L₁) : f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

/-- Composition form of `map_twist`: `f ∘ α₁ = α₂ ∘ f`. -/
theorem comp_twist (f : HomLieHom H₁ H₂) :
    f.toLinearMap.comp H₁.twist = H₂.twist.comp f.toLinearMap :=
  LinearMap.ext fun x ↦ f.map_twist x

/-- A Hom-Lie morphism commutes with all iterates of the twisting maps. -/
@[simp, grind =]
theorem map_twistPow (f : HomLieHom H₁ H₂) (n : ℕ) (x : L₁) :
    f (H₁.twistPow n x) = H₂.twistPow n (f x) :=
  f.toHomModuleHom.map_twistPow n x

/-- A Hom-Lie morphism preserves the bracket. -/
@[simp, grind =]
theorem map_bracket (f : HomLieHom H₁ H₂) (x y : L₁) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) :=
  f.map_bracket' x y

/-- View a morphism of multiplicative Hom-Lie algebras as a `HomAlgebraHom`. -/
@[expose]
def toHomAlgebraHom (f : HomLieHom H₁ H₂) [H₁.IsMultiplicative] [H₂.IsMultiplicative] :
    HomAlgebraHom H₁.toHomAlgebra H₂.toHomAlgebra where
  toHomModuleHom := f.toHomModuleHom
  map_mul' := f.map_bracket'

/-- Evaluation of `HomLieHom.toHomAlgebraHom`. -/
@[simp, grind =]
theorem toHomAlgebraHom_apply (f : HomLieHom H₁ H₂)
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] (x : L₁) :
    f.toHomAlgebraHom x = f x := rfl

/-- Identity Hom-Lie morphism. -/
@[expose]
def id (H : HomLieAlgebra R L₁) : HomLieHom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_bracket' _ _ := rfl

/-- Evaluation of the identity Hom-Lie morphism. -/
@[simp, grind =]
theorem id_apply (H : HomLieAlgebra R L₁) (x : L₁) : HomLieHom.id H x = x := rfl

/-- Zero Hom-Lie morphism. -/
instance instZero : Zero (HomLieHom H₁ H₂) where
  zero :=
    { toLinearMap := 0
      map_twist' := fun _ ↦ by simp
      map_bracket' := fun _ _ ↦ by simp }

/-- Evaluation of the zero Hom-Lie morphism. -/
@[simp, grind =]
theorem zero_apply (x : L₁) : (0 : HomLieHom H₁ H₂) x = 0 := rfl

/-- Inhabited instance on `HomLieHom H₁ H₂`. -/
instance instInhabited : Inhabited (HomLieHom H₁ H₂) := ⟨0⟩

/-- Composition of Hom-Lie morphisms. -/
@[expose]
def comp (g : HomLieHom H₂ H₃) (f : HomLieHom H₁ H₂) : HomLieHom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_bracket' x y := by change g (f (H₁.bracket x y)) = _; simp

/-- Evaluation of a composition of Hom-Lie morphisms. -/
@[simp, grind =]
theorem comp_apply (g : HomLieHom H₂ H₃) (f : HomLieHom H₁ H₂) (x : L₁) :
    (g.comp f) x = g (f x) := rfl

/-- Left identity law for `HomLieHom.comp`. -/
@[simp]
theorem id_comp (f : HomLieHom H₁ H₂) : (HomLieHom.id H₂).comp f = f := by ext; rfl

/-- Right identity law for `HomLieHom.comp`. -/
@[simp]
theorem comp_id (f : HomLieHom H₁ H₂) : f.comp (HomLieHom.id H₁) = f := by ext; rfl

/-- Associativity of `HomLieHom.comp`. -/
theorem comp_assoc {L₄ : Type*} [AddCommGroup L₄] [Module R L₄] {H₄ : HomLieAlgebra R L₄}
    (h : HomLieHom H₃ H₄) (g : HomLieHom H₂ H₃) (f : HomLieHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

section Prod

variable (H₁ H₂)

/-- First projection `L₁ × L₂ → L₁` as a Hom-Lie morphism. -/
@[expose]
def fst : HomLieHom (H₁.prod H₂) H₁ where
  toLinearMap :=
    { toFun := Prod.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Second projection `L₁ × L₂ → L₂` as a Hom-Lie morphism. -/
@[expose]
def snd : HomLieHom (H₁.prod H₂) H₂ where
  toLinearMap :=
    { toFun := Prod.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Left injection `L₁ → L₁ × L₂` as a Hom-Lie morphism. -/
@[expose]
def inl : HomLieHom H₁ (H₁.prod H₂) where
  toLinearMap :=
    { toFun := fun x ↦ (x, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_twist' x := by ext <;> simp
  map_bracket' x y := by ext <;> simp

/-- Right injection `L₂ → L₁ × L₂` as a Hom-Lie morphism. -/
@[expose]
def inr : HomLieHom H₂ (H₁.prod H₂) where
  toLinearMap :=
    { toFun := fun x ↦ (0, x)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_twist' x := by ext <;> simp
  map_bracket' x y := by ext <;> simp

end Prod

/-- Evaluation of `HomLieHom.fst`. -/
@[simp, grind =]
theorem fst_apply (x : L₁ × L₂) : fst H₁ H₂ x = x.1 := rfl

/-- Evaluation of `HomLieHom.snd`. -/
@[simp, grind =]
theorem snd_apply (x : L₁ × L₂) : snd H₁ H₂ x = x.2 := rfl

/-- Surjectivity of `HomLieHom.fst`. -/
theorem fst_surjective : Function.Surjective (fst H₁ H₂) := fun x ↦ ⟨(x, 0), rfl⟩

/-- Surjectivity of `HomLieHom.snd`. -/
theorem snd_surjective : Function.Surjective (snd H₁ H₂) := fun x ↦ ⟨(0, x), rfl⟩

/-- Evaluation of `HomLieHom.inl`. -/
@[simp, grind =]
theorem inl_apply (x : L₁) : inl H₁ H₂ x = (x, 0) := rfl

/-- Evaluation of `HomLieHom.inr`. -/
@[simp, grind =]
theorem inr_apply (x : L₂) : inr H₁ H₂ x = (0, x) := rfl

/-- Injectivity of `HomLieHom.inl`. -/
theorem inl_injective : Function.Injective (inl H₁ H₂) := fun x₁ x₂ h ↦ by
  simpa using (Prod.ext_iff.mp h).1

/-- Injectivity of `HomLieHom.inr`. -/
theorem inr_injective : Function.Injective (inr H₁ H₂) := fun x₁ x₂ h ↦ by
  simpa using (Prod.ext_iff.mp h).2

/-- Product of two Hom-Lie morphisms `f : H₁ → H₂` and `g : H₁' → H₂'`. -/
@[expose]
def prodMap {L₁' : Type*} {L₂' : Type*} [AddCommGroup L₁'] [Module R L₁']
    [AddCommGroup L₂'] [Module R L₂'] {H₁' : HomLieAlgebra R L₁'} {H₂' : HomLieAlgebra R L₂'}
    (f : HomLieHom H₁ H₂) (g : HomLieHom H₁' H₂') :
    HomLieHom (H₁.prod H₁') (H₂.prod H₂') where
  toLinearMap :=
    { toFun := fun x ↦ (f x.1, g x.2)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }
  map_twist' x := by ext <;> simp
  map_bracket' x y := by ext <;> simp

/-- Evaluation of `HomLieHom.prodMap`. -/
@[simp, grind =]
theorem prodMap_apply {L₁' : Type*} {L₂' : Type*} [AddCommGroup L₁'] [Module R L₁']
    [AddCommGroup L₂'] [Module R L₂'] {H₁' : HomLieAlgebra R L₁'} {H₂' : HomLieAlgebra R L₂'}
    (f : HomLieHom H₁ H₂) (g : HomLieHom H₁' H₂') (x : L₁ × L₁') :
    f.prodMap g x = (f x.1, g x.2) := rfl

end Basic

section LieBridge

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [LieRing L₁] [LieAlgebra R L₁]
variable {L₂ : Type w} [LieRing L₂] [LieAlgebra R L₂]

/-- View a Lie algebra homomorphism `L₁ →ₗ⁅R⁆ L₂` as a `HomLieHom`. -/
@[expose]
def ofLieHom (f : L₁ →ₗ⁅R⁆ L₂) :
    HomLieHom (HomLieAlgebra.ofLieAlgebra R L₁) (HomLieAlgebra.ofLieAlgebra R L₂) where
  toLinearMap := f.toLinearMap
  map_twist' _ := rfl
  map_bracket' x y := f.map_lie x y

/-- Evaluation of `HomLieHom.ofLieHom`. -/
@[simp, grind =]
theorem ofLieHom_apply (f : L₁ →ₗ⁅R⁆ L₂) (x : L₁) : ofLieHom f x = f x := rfl

end LieBridge

end HomLieHom

/-! ### 4. Equivalences of Hom-Lie Algebras -/

/-- An equivalence (isomorphism) of Hom-Lie algebras `H₁ ≃ H₂`. -/
structure HomLieEquiv {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) extends
    HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- Preservation of the Hom-Lie bracket. -/
  map_bracket' : ∀ x y : L₁,
    toLinearEquiv (H₁.bracket x y) = H₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace HomLieEquiv

section Basic

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂} {H₃ : HomLieAlgebra R L₃}

/-- `EquivLike` instance on `HomLieEquiv`. -/
instance instEquivLike : EquivLike (HomLieEquiv H₁ H₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact HomModuleEquiv.ext (LinearEquiv.ext (congrFun h))

/-- `LinearEquivClass` instance on `HomLieEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (HomLieEquiv H₁ H₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Extensionality for `HomLieEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : HomLieEquiv H₁ H₂} (h : ∀ x : L₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of `toHomModuleEquiv`. -/
@[simp, grind =]
theorem coe_toHomModuleEquiv (e : HomLieEquiv H₁ H₂) (x : L₁) : e.toHomModuleEquiv x = e x := rfl

/-- Evaluation of `toLinearEquiv`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (e : HomLieEquiv H₁ H₂) (x : L₁) : e.toLinearEquiv x = e x := rfl

/-- A Hom-Lie equivalence commutes with twisting maps. -/
@[simp, grind =]
theorem map_twist (e : HomLieEquiv H₁ H₂) (x : L₁) : e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

/-- A Hom-Lie equivalence preserves the bracket. -/
@[simp, grind =]
theorem map_bracket (e : HomLieEquiv H₁ H₂) (x y : L₁) :
    e (H₁.bracket x y) = H₂.bracket (e x) (e y) :=
  e.map_bracket' x y

/-- Underlying Hom-Lie morphism of a Hom-Lie equivalence. -/
@[expose]
def toHomLieHom (e : HomLieEquiv H₁ H₂) : HomLieHom H₁ H₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist' := e.map_twist'
  map_bracket' := e.map_bracket'

/-- Evaluation of `toHomLieHom`. -/
@[simp, grind =]
theorem toHomLieHom_apply (e : HomLieEquiv H₁ H₂) (x : L₁) : e.toHomLieHom x = e x := rfl

/-- Identity Hom-Lie equivalence. -/
@[expose, refl]
def refl (H : HomLieAlgebra R L₁) : HomLieEquiv H H where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Evaluation of `HomLieEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (H : HomLieAlgebra R L₁) (x : L₁) : HomLieEquiv.refl H x = x := rfl

/-- Inhabited instance on `HomLieEquiv H H`. -/
instance instInhabited (H : HomLieAlgebra R L₁) : Inhabited (HomLieEquiv H H) :=
  ⟨HomLieEquiv.refl H⟩

/-- Inverse of a Hom-Lie equivalence. -/
@[expose, symm]
def symm (e : HomLieEquiv H₁ H₂) : HomLieEquiv H₂ H₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.bracket x y)) =
      e (H₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_bracket]
    simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply])

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (e : HomLieEquiv H₁ H₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (e : HomLieEquiv H₁ H₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of Hom-Lie equivalences. -/
@[expose, trans]
def trans (e₁ : HomLieEquiv H₁ H₂) (e₂ : HomLieEquiv H₂ H₃) : HomLieEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by change e₂ (e₁ (H₁.twist x)) = _; simp
  map_bracket' x y := by change e₂ (e₁ (H₁.bracket x y)) = _; simp

/-- Evaluation of a composition of Hom-Lie equivalences. -/
@[simp, grind =]
theorem trans_apply (e₁ : HomLieEquiv H₁ H₂) (e₂ : HomLieEquiv H₂ H₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left identity law for `HomLieEquiv.trans`. -/
@[simp]
theorem refl_trans (e : HomLieEquiv H₁ H₂) : (HomLieEquiv.refl H₁).trans e = e := by ext; rfl

/-- Right identity law for `HomLieEquiv.trans`. -/
@[simp]
theorem trans_refl (e : HomLieEquiv H₁ H₂) : e.trans (HomLieEquiv.refl H₂) = e := by ext; rfl

/-- Inversion reverses composition of Hom-Lie equivalences. -/
@[simp]
theorem symm_trans (e₁ : HomLieEquiv H₁ H₂) (e₂ : HomLieEquiv H₂ H₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext; rfl

/-- Construct a Hom-Lie equivalence from a bijective Hom-Lie morphism. -/
@[expose]
noncomputable def ofBijective (f : HomLieHom H₁ H₂) (hf : Function.Bijective f) :
    HomLieEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' x := f.map_twist x
  map_bracket' x y := f.map_bracket x y

/-- Evaluation of `HomLieEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : HomLieHom H₁ H₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

/-- Multiplicativity transfers along a Hom-Lie equivalence. -/
theorem isMultiplicative_iff (e : HomLieEquiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative := by
  simp only [HomLieAlgebra.isMultiplicative_iff]
  constructor
  · intro h x y
    apply (EquivLike.injective e.symm)
    simp only [map_twist, map_bracket]
    exact h (e.symm x) (e.symm y)
  · intro h x y
    apply (EquivLike.injective e)
    simp only [map_twist, map_bracket]
    exact h (e x) (e y)

/-- Alternativity transfers along a Hom-Lie equivalence. -/
theorem isAlternating_iff (e : HomLieEquiv H₁ H₂) :
    H₁.IsAlternating ↔ H₂.IsAlternating := by
  simp only [HomLieAlgebra.isAlternating_iff]
  constructor
  · intro h x
    apply (EquivLike.injective e.symm)
    simp only [map_bracket, map_zero]
    exact h (e.symm x)
  · intro h x
    apply (EquivLike.injective e)
    simp only [map_bracket, map_zero]
    exact h (e x)

/-- Regularity transfers along a Hom-Lie equivalence. -/
theorem isRegular_iff (e : HomLieEquiv H₁ H₂) :
    H₁.IsRegular ↔ H₂.IsRegular := by
  simp only [HomLieAlgebra.isRegular_iff]
  constructor
  · intro h
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · apply (EquivLike.injective e.symm)
      apply h.1
      rw [← e.symm.map_twist, ← e.symm.map_twist, hab]
    · obtain ⟨x, hx⟩ := h.2 (e.symm y)
      refine ⟨e x, ?_⟩
      rw [← e.map_twist, hx, e.apply_symm_apply]
  · intro h
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
    · apply (EquivLike.injective e)
      apply h.1
      rw [← e.map_twist, ← e.map_twist, hab]
    · obtain ⟨y, hy⟩ := h.2 (e x)
      refine ⟨e.symm y, ?_⟩
      rw [← e.symm.map_twist, hy, e.symm_apply_apply]

/-- Abelianness transfers along a Hom-Lie equivalence. -/
theorem isAbelian_iff (e : HomLieEquiv H₁ H₂) :
    H₁.IsAbelian ↔ H₂.IsAbelian := by
  simp only [HomLieAlgebra.isAbelian_iff]
  constructor
  · intro h x y
    apply (EquivLike.injective e.symm)
    simp only [map_bracket, map_zero]
    exact h (e.symm x) (e.symm y)
  · intro h x y
    apply (EquivLike.injective e)
    simp only [map_bracket, map_zero]
    exact h (e x) (e y)

end Basic

section LieBridge

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [LieRing L₁] [LieAlgebra R L₁]
variable {L₂ : Type w} [LieRing L₂] [LieAlgebra R L₂]

/-- View a Lie algebra equivalence `L₁ ≃ₗ⁅R⁆ L₂` as a `HomLieEquiv`. -/
@[expose]
def ofLieEquiv (e : L₁ ≃ₗ⁅R⁆ L₂) :
    HomLieEquiv (HomLieAlgebra.ofLieAlgebra R L₁) (HomLieAlgebra.ofLieAlgebra R L₂) where
  toLinearEquiv := e.toLinearEquiv
  map_twist' _ := rfl
  map_bracket' x y := e.map_lie x y

/-- Evaluation of `HomLieEquiv.ofLieEquiv`. -/
@[simp, grind =]
theorem ofLieEquiv_apply (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) : ofLieEquiv e x = e x := rfl

end LieBridge

end HomLieEquiv

/-- In a regular multiplicative Hom-Lie algebra, the twisting map `H.twist` is a Hom-Lie
automorphism `HomLieEquiv H H`. -/
@[expose]
noncomputable def HomLieAlgebra.IsRegular.twistHomLieEquiv {R : Type u} {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) [H.IsMultiplicative] [H.IsRegular] : HomLieEquiv H H where
  toLinearEquiv := HomLieAlgebra.IsRegular.twistEquiv H
  map_twist' _ := rfl
  map_bracket' x y := HomLieAlgebra.IsMultiplicative.map_bracket x y

/-- Evaluation of `HomLieAlgebra.IsRegular.twistHomLieEquiv`. -/
@[simp, grind =]
theorem HomLieAlgebra.IsRegular.twistHomLieEquiv_apply {R : Type u} {L : Type v}
    [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) [H.IsMultiplicative] [H.IsRegular] (x : L) :
    HomLieAlgebra.IsRegular.twistHomLieEquiv H x = H.twist x := rfl

end PaperLib
