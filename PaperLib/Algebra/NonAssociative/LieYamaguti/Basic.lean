module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.Lie.YangBaxter

/-!
# Lie-Yamaguti Algebras, Morphisms, and the Kinyon–Weinstein Construction

This module develops the foundational theory of Lie-Yamaguti algebras (originally introduced as
general Lie triple systems by Yamaguti in 1957/1958 and named Lie-Yamaguti algebras by Kinyon and
Weinstein in 2001) over arbitrary commutative rings `R`:

1. **Lie-Yamaguti algebras and elementary identities**: `LieYamaguti.Algebra`, encoding an
   `R`-bilinear binary bracket `bracket` and an `R`-trilinear ternary bracket `triple` satisfying
   the six defining identities (`bracket_skew`, `triple_skew_left`, `jacobi_add_triple`,
   `triple_bracket_cycle`, `triple_bracket_right`, `triple_triple`), together with polarized
   skew-symmetry (`bracket_add_swap`, `triple_add_swap`), diagonal vanishing under
   `[Invertible (2 : R)]` or `[IsAddTorsionFree G]`, and the canonical bridges `Algebra.trivial`,
   `Algebra.ofLieAlgebra`, `Algebra.ofLieTripleSystem`, and
   `Algebra.isLieTripleSystem_of_bracket_eq_zero`.
2. **Morphisms and equivalences**: `LieYamaguti.Hom` and `LieYamaguti.Equiv`, preserving both
   brackets and equipped with full `FunLike`/`LinearMapClass`/`EquivLike`/`LinearEquivClass`,
   extensionality, identity/reflexivity, composition/transitivity, and inversion APIs.
3. **Kinyon–Weinstein construction and non-Lie witness**: `LeftLeibnizAlgebra.toLieYamaguti`,
   `LeibnizHom.toLieYamagutiHom`, and `LeibnizEquiv.toLieYamagutiEquiv`, constructing a
   Lie-Yamaguti algebra on any left Leibniz algebra via `[x, y] = ⁅x, y⁆ - ⁅y, x⁆` and
   `{x, y, z} = -⁅⁅x, y⁆, z⁆`, together with the three-dimensional left Leibniz algebra
   `LieYamaguti.ThreeDimLeibniz R` witnessing over every nontrivial commutative ring `R` that
   diagonal brackets, the binary bracket, and the ternary bracket are all nonzero.

## Main declarations

- `LieYamaguti.Algebra`, `LieYamaguti.Algebra.ext`, `LieYamaguti.Algebra.bracket_add_swap`,
  `LieYamaguti.Algebra.triple_add_swap`, `LieYamaguti.Algebra.bracket_self`,
  `LieYamaguti.Algebra.bracket_self_of_isAddTorsionFree`, `LieYamaguti.Algebra.triple_self_left`,
  `LieYamaguti.Algebra.triple_self_left_of_isAddTorsionFree`.
- `LieYamaguti.Algebra.trivial`, `LieYamaguti.Algebra.ofLieAlgebra`,
  `LieYamaguti.Algebra.ofLieTripleSystem`,
  `LieYamaguti.Algebra.isLieTripleSystem_of_bracket_eq_zero`.
- `LieYamaguti.Hom`, `LieYamaguti.Equiv`.
- `LeftLeibnizAlgebra.toLieYamaguti`, `LeibnizHom.toLieYamagutiHom`,
  `LeibnizEquiv.toLieYamagutiEquiv`.
- `LieYamaguti.ThreeDimLeibniz`, `LieYamaguti.ThreeDimLeibniz.exists_lie_self_ne_zero`,
  `LieYamaguti.ThreeDimLeibniz.toLieYamaguti_bracket_ne_zero`,
  `LieYamaguti.ThreeDimLeibniz.toLieYamaguti_triple_ne_zero`.

## References

* A. Nourou Issa, *A note on representations of Lie-Yamaguti algebras induced by left Leibniz
  algebras*, arXiv:2501.16163 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁

namespace LieYamaguti

/-! ### 1. Lie-Yamaguti algebras and canonical bridges -/

/-- A *Lie-Yamaguti algebra* structure on an `R`-module `G`, consisting of an `R`-bilinear
binary bracket `bracket` and an `R`-trilinear ternary bracket `triple` satisfying Yamaguti's six
axioms (Yamaguti 1957/1958; Kinyon–Weinstein 2001). -/
@[ext]
structure Algebra (R : Type u) (G : Type v) [CommRing R] [AddCommGroup G] [Module R G] where
  /-- The `R`-bilinear binary bracket `[x, y]`. -/
  bracket : G →ₗ[R] G →ₗ[R] G
  /-- The `R`-trilinear ternary bracket `{x, y, z}`. -/
  triple : G →ₗ[R] G →ₗ[R] G →ₗ[R] G
  /-- Skew-symmetry of the binary bracket: `[x, y] = -[y, x]`. -/
  bracket_skew : ∀ x y : G, bracket x y = -bracket y x
  /-- Left skew-symmetry of the ternary bracket: `{x, y, z} = -{y, x, z}`. -/
  triple_skew_left : ∀ x y z : G, triple x y z = -triple y x z
  /-- Modified Jacobi identity combining the binary Jacobi sum and the cyclic ternary sum:
  `[[x, y], z] + [[y, z], x] + [[z, x], y] + ({x, y, z} + {y, z, x} + {z, x, y}) = 0`. -/
  jacobi_add_triple : ∀ x y z : G,
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y +
      (triple x y z + triple y z x + triple z x y) = 0
  /-- Cyclic vanishing of `{[x, y], z, w} + {[y, z], x, w} + {[z, x], y, w} = 0`. -/
  triple_bracket_cycle : ∀ x y z w : G,
    triple (bracket x y) z w + triple (bracket y z) x w + triple (bracket z x) y w = 0
  /-- Derivation law of `{x, y, -}` over the binary bracket:
  `{x, y, [u, v]} = [{x, y, u}, v] + [u, {x, y, v}]`. -/
  triple_bracket_right : ∀ x y u v : G,
    triple x y (bracket u v) = bracket (triple x y u) v + bracket u (triple x y v)
  /-- Derivation law of `{u, v, -}` over the ternary bracket:
  `{u, v, {x, y, z}} = {{u, v, x}, y, z} + {x, {u, v, y}, z} + {x, y, {u, v, z}}`. -/
  triple_triple : ∀ u v x y z : G,
    triple u v (triple x y z) =
      triple (triple u v x) y z + triple x (triple u v y) z + triple x y (triple u v z)

namespace Algebra

section SkewAndDiagonal

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Polarized skew-symmetry of the binary bracket: `[x, y] + [y, x] = 0`. -/
theorem bracket_add_swap (LY : Algebra R G) (x y : G) :
    LY.bracket x y + LY.bracket y x = 0 := by
  rw [LY.bracket_skew x y, neg_add_cancel]

/-- Polarized left skew-symmetry of the ternary bracket: `{x, y, z} + {y, x, z} = 0`. -/
theorem triple_add_swap (LY : Algebra R G) (x y z : G) :
    LY.triple x y z + LY.triple y x z = 0 := by
  rw [LY.triple_skew_left x y z, neg_add_cancel]

/-- Double diagonal binary bracket `2 • [x, x]` always vanishes. -/
theorem two_nsmul_bracket_self (LY : Algebra R G) (x : G) : 2 • LY.bracket x x = 0 := by
  rw [two_nsmul]; exact LY.bracket_add_swap x x

/-- Double diagonal ternary bracket `2 • {x, x, z}` always vanishes. -/
theorem two_nsmul_triple_self_left (LY : Algebra R G) (x z : G) :
    2 • LY.triple x x z = 0 := by
  rw [two_nsmul]; exact LY.triple_add_swap x x z

/-- When `2` is invertible in `R`, the diagonal binary bracket `[x, x]` vanishes. -/
@[simp] theorem bracket_self [Invertible (2 : R)] (LY : Algebra R G) (x : G) :
    LY.bracket x x = 0 := by
  have h : (2 : R) • LY.bracket x x = 0 := by rw [two_smul]; exact LY.bracket_add_swap x x
  rw [← invOf_smul_smul (2 : R) (LY.bracket x x), h, smul_zero]

/-- When `G` is additively torsion-free, the diagonal binary bracket `[x, x]` vanishes. -/
theorem bracket_self_of_isAddTorsionFree [IsAddTorsionFree G] (LY : Algebra R G) (x : G) :
    LY.bracket x x = 0 :=
  two_nsmul_eq_zero.mp (LY.two_nsmul_bracket_self x)

/-- When `2` is invertible in `R`, the diagonal ternary bracket `{x, x, z}` vanishes. -/
@[simp] theorem triple_self_left [Invertible (2 : R)] (LY : Algebra R G) (x z : G) :
    LY.triple x x z = 0 := by
  have h : (2 : R) • LY.triple x x z = 0 := by
    rw [two_smul]; exact LY.triple_add_swap x x z
  rw [← invOf_smul_smul (2 : R) (LY.triple x x z), h, smul_zero]

/-- When `G` is additively torsion-free, the diagonal ternary bracket `{x, x, z}` vanishes. -/
theorem triple_self_left_of_isAddTorsionFree [IsAddTorsionFree G] (LY : Algebra R G)
    (x z : G) : LY.triple x x z = 0 :=
  two_nsmul_eq_zero.mp (LY.two_nsmul_triple_self_left x z)

end SkewAndDiagonal

section Bridges

/-- The trivial (abelian) Lie-Yamaguti algebra structure on an `R`-module `G`, with both binary
and ternary brackets equal to zero. -/
def trivial (R : Type u) (G : Type v) [CommRing R] [AddCommGroup G] [Module R G] :
    Algebra R G where
  bracket := 0
  triple := 0
  bracket_skew _ _ := by simp
  triple_skew_left _ _ _ := by simp
  jacobi_add_triple _ _ _ := by simp
  triple_bracket_cycle _ _ _ _ := by simp
  triple_bracket_right _ _ _ _ := by simp
  triple_triple _ _ _ _ _ := by simp

/-- Every `Algebra R G` type is inhabited by the trivial Lie-Yamaguti structure. -/
instance instInhabited {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G] :
    Inhabited (Algebra R G) := ⟨trivial R G⟩

section TrivialAPI

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Definitional equality for the binary bracket of `Algebra.trivial R G`. -/
theorem trivial_bracket : (trivial R G).bracket = 0 := by rfl

/-- Definitional equality for the ternary bracket of `Algebra.trivial R G`. -/
theorem trivial_triple : (trivial R G).triple = 0 := by rfl

/-- Evaluating the binary bracket of `Algebra.trivial R G` gives `0`. -/
@[simp] theorem trivial_bracket_apply (x y : G) : (trivial R G).bracket x y = 0 := by rfl

/-- Evaluating the ternary bracket of `Algebra.trivial R G` gives `0`. -/
@[simp] theorem trivial_triple_apply (x y z : G) : (trivial R G).triple x y z = 0 := by rfl

end TrivialAPI

private lemma lie_jacobi_left {H : Type*} [LieRing H] (x y z : H) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h := congrArg Neg.neg (lie_jacobi x y z)
  rw [neg_zero] at h
  rw [← h, ← lie_skew z ⁅x, y⁆, ← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆]
  abel

/-- Every Lie `R`-algebra carries a canonical Lie-Yamaguti algebra structure with binary bracket
`⁅x, y⁆` and vanishing ternary bracket `0`. -/
def ofLieAlgebra (R : Type u) (G : Type v) [CommRing R] [LieRing G] [LieAlgebra R G] :
    Algebra R G where
  bracket := LieAlgebra.lieBracket R G
  triple := 0
  bracket_skew x y := by simp [lie_skew]
  triple_skew_left _ _ _ := by simp
  jacobi_add_triple x y z := by
    simp only [LieAlgebra.lieBracket_apply, LinearMap.zero_apply, add_zero]
    exact lie_jacobi_left x y z
  triple_bracket_cycle _ _ _ _ := by simp
  triple_bracket_right _ _ _ _ := by simp
  triple_triple _ _ _ _ _ := by simp

section OfLieAlgebraAPI

variable {R : Type u} {G : Type v} [CommRing R] [LieRing G] [LieAlgebra R G]

/-- Definitional equality for the binary bracket of `Algebra.ofLieAlgebra R G`. -/
theorem ofLieAlgebra_bracket :
    (ofLieAlgebra R G).bracket = LieAlgebra.lieBracket R G := by rfl

/-- Definitional equality for the ternary bracket of `Algebra.ofLieAlgebra R G`. -/
theorem ofLieAlgebra_triple : (ofLieAlgebra R G).triple = 0 := by rfl

/-- Evaluating the binary bracket of `Algebra.ofLieAlgebra R G` recovers `⁅x, y⁆`. -/
@[simp] theorem ofLieAlgebra_bracket_apply (x y : G) :
    (ofLieAlgebra R G).bracket x y = ⁅x, y⁆ := by rfl

/-- Evaluating the ternary bracket of `Algebra.ofLieAlgebra R G` gives `0`. -/
@[simp] theorem ofLieAlgebra_triple_apply (x y z : G) :
    (ofLieAlgebra R G).triple x y z = 0 := by rfl

end OfLieAlgebraAPI

section OfLieTripleSystem

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Every Lie triple system `T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G` induces a Lie-Yamaguti algebra
structure with vanishing binary bracket `0` and ternary bracket `T`. -/
def ofLieTripleSystem (T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G) (hT : LinearMap.IsLieTripleSystem T) :
    Algebra R G where
  bracket := 0
  triple := T
  bracket_skew _ _ := by simp
  triple_skew_left x y z := hT.swap_left y x z
  jacobi_add_triple x y z := by simpa using hT.2.1 x y z
  triple_bracket_cycle _ _ _ _ := by simp
  triple_bracket_right _ _ _ _ := by simp
  triple_triple := hT.2.2

/-- Definitional equality for the binary bracket of `Algebra.ofLieTripleSystem T hT`. -/
theorem ofLieTripleSystem_bracket (T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G)
    (hT : LinearMap.IsLieTripleSystem T) : (ofLieTripleSystem T hT).bracket = 0 := by rfl

/-- Definitional equality for the ternary bracket of `Algebra.ofLieTripleSystem T hT`. -/
theorem ofLieTripleSystem_triple (T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G)
    (hT : LinearMap.IsLieTripleSystem T) : (ofLieTripleSystem T hT).triple = T := by rfl

/-- Evaluating the binary bracket of `Algebra.ofLieTripleSystem T hT` gives `0`. -/
@[simp] theorem ofLieTripleSystem_bracket_apply (T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G)
    (hT : LinearMap.IsLieTripleSystem T) (x y : G) :
    (ofLieTripleSystem T hT).bracket x y = 0 := by rfl

/-- Evaluating the ternary bracket of `Algebra.ofLieTripleSystem T hT` recovers `T x y z`. -/
@[simp] theorem ofLieTripleSystem_triple_apply (T : G →ₗ[R] G →ₗ[R] G →ₗ[R] G)
    (hT : LinearMap.IsLieTripleSystem T) (x y z : G) :
    (ofLieTripleSystem T hT).triple x y z = T x y z := by rfl

/-- Conversely, a Lie-Yamaguti algebra with vanishing binary bracket whose ternary bracket
vanishes on repeated first two arguments defines a `LinearMap.IsLieTripleSystem`. -/
theorem isLieTripleSystem_of_bracket_eq_zero (LY : Algebra R G) (hbr : LY.bracket = 0)
    (hself : ∀ x z : G, LY.triple x x z = 0) :
    LinearMap.IsLieTripleSystem LY.triple := by
  refine ⟨hself, fun x y z ↦ ?_, LY.triple_triple⟩
  have hj := LY.jacobi_add_triple x y z
  simpa [hbr] using hj

/-- When `2` is invertible in `R`, any Lie-Yamaguti algebra with vanishing binary bracket defines
a `LinearMap.IsLieTripleSystem`. -/
theorem isLieTripleSystem_of_bracket_eq_zero_of_invertible_two [Invertible (2 : R)]
    (LY : Algebra R G) (hbr : LY.bracket = 0) :
    LinearMap.IsLieTripleSystem LY.triple :=
  LY.isLieTripleSystem_of_bracket_eq_zero hbr (fun x z ↦ LY.triple_self_left x z)

/-- When `G` is additively torsion-free, any Lie-Yamaguti algebra with vanishing binary bracket
defines a `LinearMap.IsLieTripleSystem`. -/
theorem isLieTripleSystem_of_bracket_eq_zero_of_isAddTorsionFree [IsAddTorsionFree G]
    (LY : Algebra R G) (hbr : LY.bracket = 0) :
    LinearMap.IsLieTripleSystem LY.triple :=
  LY.isLieTripleSystem_of_bracket_eq_zero hbr
    (fun x z ↦ LY.triple_self_left_of_isAddTorsionFree x z)

end OfLieTripleSystem

end Bridges

end Algebra

/-! ### 2. Homomorphisms and equivalences of Lie-Yamaguti algebras -/

/-- An `R`-linear homomorphism between Lie-Yamaguti algebras preserving both the binary bracket
and the ternary bracket. -/
structure Hom {R : Type u} {G₁ : Type v} {G₂ : Type w}
    [CommRing R] [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
    (LY₁ : Algebra R G₁) (LY₂ : Algebra R G₂) extends G₁ →ₗ[R] G₂ where
  /-- Compatibility of the underlying `R`-linear map with the binary bracket. -/
  map_bracket' : ∀ x y : G₁, toFun (LY₁.bracket x y) = LY₂.bracket (toFun x) (toFun y)
  /-- Compatibility of the underlying `R`-linear map with the ternary bracket. -/
  map_triple' : ∀ x y z : G₁,
    toFun (LY₁.triple x y z) = LY₂.triple (toFun x) (toFun y) (toFun z)

namespace Hom

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} {G₃ : Type w₁}
variable [CommRing R] [AddCommGroup G₁] [Module R G₁]
variable [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂} {LY₃ : Algebra R G₃}

attribute [coe] Hom.toLinearMap

/-- Coercion from a Lie-Yamaguti algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeOutLinearMap : CoeOut (Hom LY₁ LY₂) (G₁ →ₗ[R] G₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `LieYamaguti.Hom`. -/
instance instFunLike : FunLike (Hom LY₁ LY₂) G₁ G₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LieYamaguti.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom LY₁ LY₂) R G₁ G₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- The underlying function `f.toFun` of a `LieYamaguti.Hom` agrees with its coercion `⇑f`. -/
@[simp] theorem toFun_eq_coe (f : Hom LY₁ LY₂) : f.toFun = ⇑f := rfl

/-- Coercing `f : Hom LY₁ LY₂` via its underlying `R`-linear map gives the same function. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : Hom LY₁ LY₂) : ⇑(f : G₁ →ₗ[R] G₂) = f := rfl

/-- Evaluating a constructed `LieYamaguti.Hom` agrees with its underlying linear map. -/
@[simp] theorem mk_apply (f : G₁ →ₗ[R] G₂) (hb) (ht) (x : G₁) :
    (⟨f, hb, ht⟩ : Hom LY₁ LY₂) x = f x := rfl

/-- The underlying `R`-linear map of a constructed `LieYamaguti.Hom` is `f`. -/
@[simp] theorem toLinearMap_mk (f : G₁ →ₗ[R] G₂) (hb) (ht) :
    ((⟨f, hb, ht⟩ : Hom LY₁ LY₂) : G₁ →ₗ[R] G₂) = f := rfl

/-- A Lie-Yamaguti algebra homomorphism preserves binary brackets. -/
@[simp, grind =] theorem map_bracket (f : Hom LY₁ LY₂) (x y : G₁) :
    f (LY₁.bracket x y) = LY₂.bracket (f x) (f y) := f.map_bracket' x y

/-- A Lie-Yamaguti algebra homomorphism preserves ternary brackets. -/
@[simp, grind =] theorem map_triple (f : Hom LY₁ LY₂) (x y z : G₁) :
    f (LY₁.triple x y z) = LY₂.triple (f x) (f y) (f z) := f.map_triple' x y z

/-- Two Lie-Yamaguti algebra homomorphisms agreeing pointwise are equal. -/
@[ext] theorem ext {f g : Hom LY₁ LY₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity Lie-Yamaguti algebra homomorphism on `LY₁`. -/
def id : Hom LY₁ LY₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The identity `LieYamaguti.Hom` coerces to the identity function. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : Hom LY₁ LY₁) = _root_.id := by rfl

/-- Applying `LieYamaguti.Hom.id` leaves every element unchanged. -/
theorem id_apply (x : G₁) : (id : Hom LY₁ LY₁) x = x := by rfl

/-- The underlying `R`-linear map of `LieYamaguti.Hom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : ((id : Hom LY₁ LY₁) : G₁ →ₗ[R] G₁) = LinearMap.id := by rfl

/-- The zero homomorphism between Lie-Yamaguti algebras. -/
instance instZero : Zero (Hom LY₁ LY₂) :=
  ⟨{ toLinearMap := 0, map_bracket' := fun _ _ ↦ by simp, map_triple' := fun _ _ _ ↦ by simp }⟩

/-- Applying the zero `LieYamaguti.Hom` yields `0`. -/
@[simp] theorem zero_apply (x : G₁) : (0 : Hom LY₁ LY₂) x = 0 := by rfl

/-- `LieYamaguti.Hom LY₁ LY₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (Hom LY₁ LY₂) := ⟨0⟩

/-- Composition of Lie-Yamaguti algebra homomorphisms. -/
def comp (f : Hom LY₂ LY₃) (g : Hom LY₁ LY₂) : Hom LY₁ LY₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_bracket' _ _ := by simp
  map_triple' _ _ _ := by simp

/-- Composition of `LieYamaguti.Hom`s coerces to function composition. -/
@[simp, norm_cast] theorem coe_comp (f : Hom LY₂ LY₃) (g : Hom LY₁ LY₂) :
    ⇑(f.comp g) = f ∘ g := by rfl

/-- Evaluating `f.comp g` at `x` yields `f (g x)`. -/
theorem comp_apply (f : Hom LY₂ LY₃) (g : Hom LY₁ LY₂) (x : G₁) : f.comp g x = f (g x) := by rfl

/-- The underlying `R`-linear map of `f.comp g` is the linear composition of `f` and `g`. -/
@[simp] theorem toLinearMap_comp (f : Hom LY₂ LY₃) (g : Hom LY₁ LY₂) :
    (f.comp g : G₁ →ₗ[R] G₃) = (f : G₂ →ₗ[R] G₃).comp (g : G₁ →ₗ[R] G₂) := by rfl

/-- Right-composing with `LieYamaguti.Hom.id` leaves a homomorphism unchanged. -/
@[simp] theorem comp_id (f : Hom LY₁ LY₂) : f.comp id = f := by rfl

/-- Left-composing with `LieYamaguti.Hom.id` leaves a homomorphism unchanged. -/
@[simp] theorem id_comp (f : Hom LY₁ LY₂) : id.comp f = f := by rfl

/-- Associativity of composition of Lie-Yamaguti algebra homomorphisms. -/
theorem comp_assoc {G₄ : Type*} [AddCommGroup G₄] [Module R G₄] {LY₄ : Algebra R G₄}
    (f : Hom LY₃ LY₄) (g : Hom LY₂ LY₃) (h : Hom LY₁ LY₂) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

end Hom

/-- An `R`-linear equivalence between Lie-Yamaguti algebras preserving both the binary bracket
and the ternary bracket. -/
structure Equiv {R : Type u} {G₁ : Type v} {G₂ : Type w}
    [CommRing R] [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
    (LY₁ : Algebra R G₁) (LY₂ : Algebra R G₂) extends G₁ ≃ₗ[R] G₂ where
  /-- Compatibility of the underlying `R`-linear equivalence with the binary bracket. -/
  map_bracket' : ∀ x y : G₁, toFun (LY₁.bracket x y) = LY₂.bracket (toFun x) (toFun y)
  /-- Compatibility of the underlying `R`-linear equivalence with the ternary bracket. -/
  map_triple' : ∀ x y z : G₁,
    toFun (LY₁.triple x y z) = LY₂.triple (toFun x) (toFun y) (toFun z)

namespace Equiv

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} {G₃ : Type w₁}
variable [CommRing R] [AddCommGroup G₁] [Module R G₁]
variable [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂} {LY₃ : Algebra R G₃}

/-- Reinterprets a `LieYamaguti.Equiv` as a `LieYamaguti.Hom`. -/
def toHom (e : Equiv LY₁ LY₂) : Hom LY₁ LY₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  map_triple' := e.map_triple'

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a Lie-Yamaguti algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeOutLinearEquiv : CoeOut (Equiv LY₁ LY₂) (G₁ ≃ₗ[R] G₂) :=
  ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LieYamaguti.Equiv`. -/
instance instEquivLike : EquivLike (Equiv LY₁ LY₂) G₁ G₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `LieYamaguti.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv LY₁ LY₂) R G₁ G₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- The underlying function `e.toFun` of a `LieYamaguti.Equiv` agrees with `⇑e`. -/
@[simp] theorem toFun_eq_coe (e : Equiv LY₁ LY₂) : e.toFun = ⇑e := rfl

/-- Coercing `e : Equiv LY₁ LY₂` via its underlying `LinearEquiv` gives the same function. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv LY₁ LY₂) : ⇑(e : G₁ ≃ₗ[R] G₂) = e := rfl

/-- Coercing `e.toHom` to a function agrees with `⇑e`. -/
@[simp] theorem coe_toHom (e : Equiv LY₁ LY₂) : ⇑e.toHom = e := by rfl

/-- Evaluating `e.toHom` at `x` yields `e x`. -/
theorem toHom_apply (e : Equiv LY₁ LY₂) (x : G₁) : e.toHom x = e x := by rfl

/-- Evaluating a constructed `LieYamaguti.Equiv` agrees with its underlying linear equivalence. -/
@[simp] theorem mk_apply (e : G₁ ≃ₗ[R] G₂) (hb) (ht) (x : G₁) :
    (⟨e, hb, ht⟩ : Equiv LY₁ LY₂) x = e x := rfl

/-- The underlying `LinearEquiv` of a constructed `LieYamaguti.Equiv` is `e`. -/
@[simp] theorem toLinearEquiv_mk (e : G₁ ≃ₗ[R] G₂) (hb) (ht) :
    ((⟨e, hb, ht⟩ : Equiv LY₁ LY₂) : G₁ ≃ₗ[R] G₂) = e := rfl

/-- A Lie-Yamaguti algebra equivalence preserves binary brackets. -/
@[simp, grind =] theorem map_bracket (e : Equiv LY₁ LY₂) (x y : G₁) :
    e (LY₁.bracket x y) = LY₂.bracket (e x) (e y) := e.map_bracket' x y

/-- A Lie-Yamaguti algebra equivalence preserves ternary brackets. -/
@[simp, grind =] theorem map_triple (e : Equiv LY₁ LY₂) (x y z : G₁) :
    e (LY₁.triple x y z) = LY₂.triple (e x) (e y) (e z) := e.map_triple' x y z

/-- Two Lie-Yamaguti algebra equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : Equiv LY₁ LY₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity Lie-Yamaguti algebra equivalence on `LY₁`. -/
def refl : Equiv LY₁ LY₁ := ⟨LinearEquiv.refl R G₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Applying `LieYamaguti.Equiv.refl` leaves every element unchanged. -/
@[simp] theorem refl_apply (x : G₁) : (refl : Equiv LY₁ LY₁) x = x := by rfl

/-- The underlying `Hom` of `LieYamaguti.Equiv.refl` is `LieYamaguti.Hom.id`. -/
@[simp] theorem toHom_refl : (refl : Equiv LY₁ LY₁).toHom = Hom.id := by rfl

/-- `LieYamaguti.Equiv LY₁ LY₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (Equiv LY₁ LY₁) := ⟨refl⟩

/-- Inverse of a Lie-Yamaguti algebra equivalence. -/
@[symm]
def symm (e : Equiv LY₁ LY₂) : Equiv LY₂ LY₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective <| by
    change e (e.toLinearEquiv.symm (LY₂.bracket x y)) =
      e (LY₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [map_bracket, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]
  map_triple' x y z := e.toLinearEquiv.injective <| by
    change e (e.toLinearEquiv.symm (LY₂.triple x y z)) =
      e (LY₁.triple (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    simp only [map_triple, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e x) = x` for a `LieYamaguti.Equiv`. -/
@[simp] theorem symm_apply_apply (e : Equiv LY₁ LY₂) (x : G₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm x) = x` for a `LieYamaguti.Equiv`. -/
@[simp] theorem apply_symm_apply (e : Equiv LY₁ LY₂) (x : G₂) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

/-- The underlying `LinearEquiv` of `e.symm` is the inverse of the underlying `LinearEquiv`. -/
@[simp] theorem toLinearEquiv_symm (e : Equiv LY₁ LY₂) :
    (e.symm : G₂ ≃ₗ[R] G₁) = (e : G₁ ≃ₗ[R] G₂).symm := by rfl

/-- Double inversion of a `LieYamaguti.Equiv` recovers the original equivalence. -/
@[simp] theorem symm_symm (e : Equiv LY₁ LY₂) : e.symm.symm = e := by rfl

/-- The inverse of `LieYamaguti.Equiv.refl` is `LieYamaguti.Equiv.refl`. -/
@[simp] theorem symm_refl : (refl : Equiv LY₁ LY₁).symm = refl := by rfl

/-- Composition of Lie-Yamaguti algebra equivalences. -/
@[trans]
def trans (e₁ : Equiv LY₁ LY₂) (e₂ : Equiv LY₂ LY₃) : Equiv LY₁ LY₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' _ _ := by simp
  map_triple' _ _ _ := by simp

/-- Evaluating `e₁.trans e₂` at `x` yields `e₂ (e₁ x)`. -/
@[simp] theorem trans_apply (e₁ : Equiv LY₁ LY₂) (e₂ : Equiv LY₂ LY₃) (x : G₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- The underlying `Hom` of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp] theorem toHom_trans (e₁ : Equiv LY₁ LY₂) (e₂ : Equiv LY₂ LY₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- Left-composing `LieYamaguti.Equiv.refl` with `e` yields `e`. -/
@[simp] theorem refl_trans (e : Equiv LY₁ LY₂) : refl.trans e = e := by rfl

/-- Right-composing `e` with `LieYamaguti.Equiv.refl` yields `e`. -/
@[simp] theorem trans_refl (e : Equiv LY₁ LY₂) : e.trans refl = e := by rfl

/-- Composing `e` with `e.symm` yields `LieYamaguti.Equiv.refl`. -/
@[simp] theorem self_trans_symm (e : Equiv LY₁ LY₂) : e.trans e.symm = refl :=
  ext e.symm_apply_apply

/-- Composing `e.symm` with `e` yields `LieYamaguti.Equiv.refl`. -/
@[simp] theorem symm_trans_self (e : Equiv LY₁ LY₂) : e.symm.trans e = refl :=
  ext e.apply_symm_apply

end Equiv

end LieYamaguti

/-! ### 3. Kinyon–Weinstein construction on left Leibniz algebras -/

namespace LeftLeibnizAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- **Kinyon–Weinstein construction** (2001): every left Leibniz `R`-algebra `L` carries a
canonical Lie-Yamaguti algebra structure with binary bracket `[x, y] = ⁅x, y⁆ - ⁅y, x⁆` and
ternary bracket `{x, y, z} = -⁅⁅x, y⁆, z⁆`. -/
def toLieYamaguti : LieYamaguti.Algebra R L where
  bracket := bracketBil R L - (bracketBil R L).flip
  triple := LinearMap.mk₂ R (fun x y ↦ -(bracketBil R L ⁅x, y⁆))
    (fun _ _ _ ↦ by ext _; simp; abel)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp; abel)
    (fun _ _ _ ↦ by ext _; simp)
  bracket_skew x y := by
    change ⁅x, y⁆ - ⁅y, x⁆ = -(⁅y, x⁆ - ⁅x, y⁆)
    abel
  triple_skew_left x y z := by
    change -⁅⁅x, y⁆, z⁆ = -(-⁅⁅y, x⁆, z⁆)
    have h := lie_eq_zero_of_mem_leibnizKernel (R := R)
      (lie_add_swap_mem_leibnizKernel (R := R) x y) z
    rw [LeftLeibnizRing.add_lie] at h
    exact congrArg Neg.neg (eq_neg_of_add_eq_zero_left h)
  jacobi_add_triple x y z := by
    change (⁅⁅x, y⁆ - ⁅y, x⁆, z⁆ - ⁅z, ⁅x, y⁆ - ⁅y, x⁆⁆) +
        (⁅⁅y, z⁆ - ⁅z, y⁆, x⁆ - ⁅x, ⁅y, z⁆ - ⁅z, y⁆⁆) +
        (⁅⁅z, x⁆ - ⁅x, z⁆, y⁆ - ⁅y, ⁅z, x⁆ - ⁅x, z⁆⁆) +
        (-⁅⁅x, y⁆, z⁆ + -⁅⁅y, z⁆, x⁆ + -⁅⁅z, x⁆, y⁆) = 0
    have hswap : ∀ a b c : L, ⁅⁅a, b⁆ - ⁅b, a⁆, c⁆ = ⁅⁅a, b⁆, c⁆ + ⁅⁅a, b⁆, c⁆ := by
      intro a b c
      have h := lie_eq_zero_of_mem_leibnizKernel (R := R)
        (lie_add_swap_mem_leibnizKernel (R := R) a b) c
      rw [LeftLeibnizRing.add_lie] at h
      rw [LeftLeibnizRing.sub_lie, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add]
    rw [hswap x y z, hswap y z x, hswap z x y, LeftLeibnizRing.lie_sub, LeftLeibnizRing.lie_sub,
      LeftLeibnizRing.lie_sub, leibniz_lie z x y, leibniz_lie x y z, leibniz_lie y z x]
    abel
  triple_bracket_cycle x y z w := by
    change -⁅⁅⁅x, y⁆ - ⁅y, x⁆, z⁆, w⁆ + -⁅⁅⁅y, z⁆ - ⁅z, y⁆, x⁆, w⁆ +
        -⁅⁅⁅z, x⁆ - ⁅x, z⁆, y⁆, w⁆ = 0
    have hker : ⁅⁅x, y⁆ - ⁅y, x⁆, z⁆ + ⁅⁅y, z⁆ - ⁅z, y⁆, x⁆ + ⁅⁅z, x⁆ - ⁅x, z⁆, y⁆ ∈
        leibnizKernel R L := by
      rw [← mkLiezation_eq_zero_iff]
      set m := mkLiezation R L
      have hm : ∀ a b : L, m (⁅a, b⁆ - ⁅b, a⁆) = ⁅m a, m b⁆ + ⁅m a, m b⁆ := fun a b ↦ by
        rw [map_sub, m.map_lie, m.map_lie, ← lie_skew (m b) (m a), sub_neg_eq_add]
      rw [map_add, map_add, m.map_lie, m.map_lie, m.map_lie, hm x y, hm y z, hm z x]
      simp only [LieRing.add_lie]
      have hj := LieYamaguti.Algebra.lie_jacobi_left (m x) (m y) (m z)
      have h2 : (⁅⁅m x, m y⁆, m z⁆ + ⁅⁅m x, m y⁆, m z⁆) +
          (⁅⁅m y, m z⁆, m x⁆ + ⁅⁅m y, m z⁆, m x⁆) +
          (⁅⁅m z, m x⁆, m y⁆ + ⁅⁅m z, m x⁆, m y⁆) =
          (⁅⁅m x, m y⁆, m z⁆ + ⁅⁅m y, m z⁆, m x⁆ + ⁅⁅m z, m x⁆, m y⁆) +
            (⁅⁅m x, m y⁆, m z⁆ + ⁅⁅m y, m z⁆, m x⁆ + ⁅⁅m z, m x⁆, m y⁆) := by abel
      rw [h2, hj, zero_add]
    have hw := lie_eq_zero_of_mem_leibnizKernel hker w
    simp only [LeftLeibnizRing.add_lie] at hw
    rw [← (congrArg Neg.neg hw).trans neg_zero]
    abel
  triple_bracket_right x y u v := by
    change -⁅⁅x, y⁆, ⁅u, v⁆ - ⁅v, u⁆⁆ =
      (⁅-⁅⁅x, y⁆, u⁆, v⁆ - ⁅v, -⁅⁅x, y⁆, u⁆⁆) + (⁅u, -⁅⁅x, y⁆, v⁆⁆ - ⁅-⁅⁅x, y⁆, v⁆, u⁆)
    rw [LeftLeibnizRing.lie_sub, leibniz_lie ⁅x, y⁆ u v, leibniz_lie ⁅x, y⁆ v u]
    simp only [LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg]
    abel
  triple_triple u v x y z := by
    change -⁅⁅u, v⁆, -⁅⁅x, y⁆, z⁆⁆ =
      -⁅⁅-⁅⁅u, v⁆, x⁆, y⁆, z⁆ + -⁅⁅x, -⁅⁅u, v⁆, y⁆⁆, z⁆ + -⁅⁅x, y⁆, -⁅⁅u, v⁆, z⁆⁆
    simp only [LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, neg_neg]
    rw [leibniz_lie ⁅u, v⁆ ⁅x, y⁆ z, leibniz_lie ⁅u, v⁆ x y, LeftLeibnizRing.add_lie]

section ToLieYamagutiAPI

variable {R L}

/-- Definitional equality for the binary bracket of `LeftLeibnizAlgebra.toLieYamaguti R L`. -/
theorem toLieYamaguti_bracket :
    (toLieYamaguti R L).bracket = bracketBil R L - (bracketBil R L).flip := by rfl

/-- Evaluating the binary bracket of `LeftLeibnizAlgebra.toLieYamaguti R L` gives
`⁅x, y⁆ - ⁅y, x⁆`. -/
@[simp] theorem toLieYamaguti_bracket_apply (x y : L) :
    (toLieYamaguti R L).bracket x y = ⁅x, y⁆ - ⁅y, x⁆ := by rfl

/-- Evaluating the ternary bracket of `LeftLeibnizAlgebra.toLieYamaguti R L` gives
`-⁅⁅x, y⁆, z⁆`. -/
@[simp] theorem toLieYamaguti_triple_apply (x y z : L) :
    (toLieYamaguti R L).triple x y z = -⁅⁅x, y⁆, z⁆ := by rfl

end ToLieYamagutiAPI

end LeftLeibnizAlgebra

namespace LeibnizHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Every left Leibniz algebra homomorphism induces a homomorphism of the associated
Kinyon–Weinstein Lie-Yamaguti algebras. -/
def toLieYamagutiHom (f : LeibnizHom R L₁ L₂) :
    LieYamaguti.Hom (LeftLeibnizAlgebra.toLieYamaguti R L₁)
      (LeftLeibnizAlgebra.toLieYamaguti R L₂) where
  toLinearMap := f.toLinearMap
  map_bracket' x y := by
    change f (⁅x, y⁆ - ⁅y, x⁆) = ⁅f x, f y⁆ - ⁅f y, f x⁆
    simp [map_sub]
  map_triple' x y z := by
    change f (-⁅⁅x, y⁆, z⁆) = -⁅⁅f x, f y⁆, f z⁆
    simp

/-- Applying `f.toLieYamagutiHom` evaluates `f` pointwise. -/
@[simp] theorem toLieYamagutiHom_apply (f : LeibnizHom R L₁ L₂) (x : L₁) :
    f.toLieYamagutiHom x = f x := by rfl

/-- The underlying `R`-linear map of `f.toLieYamagutiHom` is `(f : L₁ →ₗ[R] L₂)`. -/
@[simp] theorem toLinearMap_toLieYamagutiHom (f : LeibnizHom R L₁ L₂) :
    (f.toLieYamagutiHom : L₁ →ₗ[R] L₂) = (f : L₁ →ₗ[R] L₂) := by rfl

/-- `LeibnizHom.toLieYamagutiHom` sends `LeibnizHom.id` to `LieYamaguti.Hom.id`. -/
@[simp] theorem toLieYamagutiHom_id :
    (LeibnizHom.id : LeibnizHom R L₁ L₁).toLieYamagutiHom = LieYamaguti.Hom.id := by rfl

/-- `LeibnizHom.toLieYamagutiHom` preserves composition of homomorphisms. -/
@[simp] theorem toLieYamagutiHom_comp
    {L₃ : Type w₁} [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]
    (f : LeibnizHom R L₂ L₃) (g : LeibnizHom R L₁ L₂) :
    (f.comp g).toLieYamagutiHom = f.toLieYamagutiHom.comp g.toLieYamagutiHom := by rfl

end LeibnizHom

namespace LeibnizEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Every left Leibniz algebra equivalence induces an equivalence of the associated
Kinyon–Weinstein Lie-Yamaguti algebras. -/
def toLieYamagutiEquiv (e : LeibnizEquiv R L₁ L₂) :
    LieYamaguti.Equiv (LeftLeibnizAlgebra.toLieYamaguti R L₁)
      (LeftLeibnizAlgebra.toLieYamaguti R L₂) where
  toLinearEquiv := e.toLinearEquiv
  map_bracket' x y := by
    change e (⁅x, y⁆ - ⁅y, x⁆) = ⁅e x, e y⁆ - ⁅e y, e x⁆
    simp [map_sub]
  map_triple' x y z := by
    change e (-⁅⁅x, y⁆, z⁆) = -⁅⁅e x, e y⁆, e z⁆
    simp

/-- Applying `e.toLieYamagutiEquiv` evaluates `e` pointwise. -/
@[simp] theorem toLieYamagutiEquiv_apply (e : LeibnizEquiv R L₁ L₂) (x : L₁) :
    e.toLieYamagutiEquiv x = e x := by rfl

/-- The underlying `R`-linear equivalence of `e.toLieYamagutiEquiv` is `(e : L₁ ≃ₗ[R] L₂)`. -/
@[simp] theorem toLinearEquiv_toLieYamagutiEquiv (e : LeibnizEquiv R L₁ L₂) :
    (e.toLieYamagutiEquiv : L₁ ≃ₗ[R] L₂) = (e : L₁ ≃ₗ[R] L₂) := by rfl

/-- The underlying `LieYamaguti.Hom` of `e.toLieYamagutiEquiv` agrees with
`e.toLeibnizHom.toLieYamagutiHom`. -/
@[simp] theorem toHom_toLieYamagutiEquiv (e : LeibnizEquiv R L₁ L₂) :
    e.toLieYamagutiEquiv.toHom = e.toLeibnizHom.toLieYamagutiHom := by rfl

/-- `LeibnizEquiv.toLieYamagutiEquiv` sends `LeibnizEquiv.refl` to `LieYamaguti.Equiv.refl`. -/
@[simp] theorem toLieYamagutiEquiv_refl :
    (LeibnizEquiv.refl : LeibnizEquiv R L₁ L₁).toLieYamagutiEquiv =
      LieYamaguti.Equiv.refl := by rfl

/-- `LeibnizEquiv.toLieYamagutiEquiv` commutes with inversion. -/
@[simp] theorem toLieYamagutiEquiv_symm (e : LeibnizEquiv R L₁ L₂) :
    e.symm.toLieYamagutiEquiv = e.toLieYamagutiEquiv.symm := by rfl

/-- `LeibnizEquiv.toLieYamagutiEquiv` preserves transitivity of equivalences. -/
@[simp] theorem toLieYamagutiEquiv_trans
    {L₃ : Type w₁} [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]
    (e₁ : LeibnizEquiv R L₁ L₂) (e₂ : LeibnizEquiv R L₂ L₃) :
    (e₁.trans e₂).toLieYamagutiEquiv =
      e₁.toLieYamagutiEquiv.trans e₂.toLieYamagutiEquiv := by rfl

end LeibnizEquiv

/-! ### 4. Three-dimensional non-Lie left Leibniz witness over any nontrivial ring -/

namespace LieYamaguti

/-- The three-dimensional free `R`-module `Fin 3 → R` equipped with the left Leibniz multiplication
`(x₀, x₁, x₂) · (y₀, y₁, y₂) = (0, x₁ y₀ - x₀ y₁, x₀ (y₀ + y₂))` (i.e., `e₀ · e₀ = e₂`,
`e₀ · e₁ = -e₁`, `e₁ · e₀ = e₁`, `e₀ · e₂ = e₂`, all other basis products `0`). Over any
nontrivial commutative ring `R`, this yields a non-Lie left Leibniz algebra whose associated
Kinyon–Weinstein Lie-Yamaguti algebra has both nonzero binary bracket and nonzero ternary
bracket. -/
@[ext]
structure ThreeDimLeibniz (R : Type u) where
  /-- Coordinate tuple `Fin 3 → R` representing an element of the 3-dimensional algebra. -/
  coeff : Fin 3 → R

namespace ThreeDimLeibniz

section AlgebraInstance

variable {R : Type u}

instance [Zero R] : Zero (ThreeDimLeibniz R) := ⟨⟨0⟩⟩

instance [Zero R] : Inhabited (ThreeDimLeibniz R) := ⟨0⟩

instance [Add R] : Add (ThreeDimLeibniz R) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

instance [Neg R] : Neg (ThreeDimLeibniz R) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

instance [Sub R] : Sub (ThreeDimLeibniz R) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

instance [SMul ℕ R] : SMul ℕ (ThreeDimLeibniz R) := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

instance [SMul ℤ R] : SMul ℤ (ThreeDimLeibniz R) := ⟨fun z x ↦ ⟨z • x.coeff⟩⟩

instance [SMul R R] : SMul R (ThreeDimLeibniz R) := ⟨fun r x ↦ ⟨r • x.coeff⟩⟩

@[simp] theorem zero_coeff [Zero R] (k : Fin 3) : (0 : ThreeDimLeibniz R).coeff k = 0 := rfl

@[simp] theorem add_coeff [Add R] (x y : ThreeDimLeibniz R) (k : Fin 3) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl

@[simp] theorem neg_coeff [Neg R] (x : ThreeDimLeibniz R) (k : Fin 3) :
    (-x).coeff k = -x.coeff k := rfl

@[simp] theorem sub_coeff [Sub R] (x y : ThreeDimLeibniz R) (k : Fin 3) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl

@[simp] theorem nsmul_coeff [SMul ℕ R] (n : ℕ) (x : ThreeDimLeibniz R) (k : Fin 3) :
    (n • x).coeff k = n • x.coeff k := rfl

@[simp] theorem zsmul_coeff [SMul ℤ R] (z : ℤ) (x : ThreeDimLeibniz R) (k : Fin 3) :
    (z • x).coeff k = z • x.coeff k := rfl

@[simp] theorem smul_coeff [SMul R R] (r : R) (x : ThreeDimLeibniz R) (k : Fin 3) :
    (r • x).coeff k = r • x.coeff k := rfl

/-- Construct an element of `ThreeDimLeibniz R` from its three coordinates. -/
def ofCoords (x₀ x₁ x₂ : R) : ThreeDimLeibniz R :=
  ⟨fun
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂⟩

@[simp] theorem ofCoords_coeff_zero (x₀ x₁ x₂ : R) : (ofCoords x₀ x₁ x₂).coeff 0 = x₀ := by rfl

@[simp] theorem ofCoords_coeff_one (x₀ x₁ x₂ : R) : (ofCoords x₀ x₁ x₂).coeff 1 = x₁ := by rfl

@[simp] theorem ofCoords_coeff_two (x₀ x₁ x₂ : R) : (ofCoords x₀ x₁ x₂).coeff 2 = x₂ := by rfl

/-- First canonical basis vector `e₀ = (1, 0, 0)`. -/
def e0 [Zero R] [One R] : ThreeDimLeibniz R := ofCoords 1 0 0

/-- Second canonical basis vector `e₁ = (0, 1, 0)`. -/
def e1 [Zero R] [One R] : ThreeDimLeibniz R := ofCoords 0 1 0

/-- Third canonical basis vector `e₂ = (0, 0, 1)`. -/
def e2 [Zero R] [One R] : ThreeDimLeibniz R := ofCoords 0 0 1

@[simp] theorem e0_coeff_zero [Zero R] [One R] : (e0 : ThreeDimLeibniz R).coeff 0 = 1 := by rfl

@[simp] theorem e0_coeff_one [Zero R] [One R] : (e0 : ThreeDimLeibniz R).coeff 1 = 0 := by rfl

@[simp] theorem e0_coeff_two [Zero R] [One R] : (e0 : ThreeDimLeibniz R).coeff 2 = 0 := by rfl

@[simp] theorem e1_coeff_zero [Zero R] [One R] : (e1 : ThreeDimLeibniz R).coeff 0 = 0 := by rfl

@[simp] theorem e1_coeff_one [Zero R] [One R] : (e1 : ThreeDimLeibniz R).coeff 1 = 1 := by rfl

@[simp] theorem e1_coeff_two [Zero R] [One R] : (e1 : ThreeDimLeibniz R).coeff 2 = 0 := by rfl

@[simp] theorem e2_coeff_zero [Zero R] [One R] : (e2 : ThreeDimLeibniz R).coeff 0 = 0 := by rfl

@[simp] theorem e2_coeff_one [Zero R] [One R] : (e2 : ThreeDimLeibniz R).coeff 1 = 0 := by rfl

@[simp] theorem e2_coeff_two [Zero R] [One R] : (e2 : ThreeDimLeibniz R).coeff 2 = 1 := by rfl

private lemma ext_fin3 {x y : ThreeDimLeibniz R}
    (h0 : x.coeff 0 = y.coeff 0) (h1 : x.coeff 1 = y.coeff 1)
    (h2 : x.coeff 2 = y.coeff 2) : x = y := by
  ext k
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

variable [CommRing R]

/-- `AddCommGroup` instance on `ThreeDimLeibniz R`. -/
instance instAddCommGroup : AddCommGroup (ThreeDimLeibniz R) :=
  Function.Injective.addCommGroup ThreeDimLeibniz.coeff (fun _ _ h ↦ ThreeDimLeibniz.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module R` instance on `ThreeDimLeibniz R`. -/
instance instModule : Module R (ThreeDimLeibniz R) :=
  Function.Injective.module R
    { toFun := ThreeDimLeibniz.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ThreeDimLeibniz.ext h) (fun _ _ ↦ rfl)

/-- Bracket `⁅x, y⁆ = (0, x₁ y₀ - x₀ y₁, x₀ (y₀ + y₂))` on `ThreeDimLeibniz R`. -/
instance instBracket : Bracket (ThreeDimLeibniz R) (ThreeDimLeibniz R) where
  bracket x y :=
    ofCoords 0 (x.coeff 1 * y.coeff 0 - x.coeff 0 * y.coeff 1)
      (x.coeff 0 * (y.coeff 0 + y.coeff 2))

@[simp] theorem lie_coeff_zero (x y : ThreeDimLeibniz R) : (⁅x, y⁆).coeff 0 = 0 := by rfl

@[simp] theorem lie_coeff_one (x y : ThreeDimLeibniz R) :
    (⁅x, y⁆).coeff 1 = x.coeff 1 * y.coeff 0 - x.coeff 0 * y.coeff 1 := by rfl

@[simp] theorem lie_coeff_two (x y : ThreeDimLeibniz R) :
    (⁅x, y⁆).coeff 2 = x.coeff 0 * (y.coeff 0 + y.coeff 2) := by rfl

/-- `LeftLeibnizRing` instance on `ThreeDimLeibniz R`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (ThreeDimLeibniz R) where
  add_lie x y z := by exact ext_fin3 (by simp) (by simp; ring) (by simp; ring)
  lie_add x y z := by exact ext_fin3 (by simp) (by simp; ring) (by simp; ring)
  leibniz_lie x y z := by exact ext_fin3 (by simp) (by simp; ring) (by simp; ring)

/-- `LeftLeibnizAlgebra R` instance on `ThreeDimLeibniz R`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (ThreeDimLeibniz R) where
  smul_lie r x y := by
    exact ext_fin3 (by simp) (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring)
  lie_smul r x y := by
    exact ext_fin3 (by simp) (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring)

end AlgebraInstance

section WitnessProperties

variable {R : Type u} [CommRing R]

/-- Evaluation of the diagonal bracket `⁅e₀, e₀⁆ = e₂`. -/
@[simp] theorem lie_e0_e0 : ⁅(e0 : ThreeDimLeibniz R), (e0 : ThreeDimLeibniz R)⁆ = e2 := by
  exact ext_fin3 (by simp) (by simp) (by simp)

/-- Evaluation of the Kinyon–Weinstein binary bracket `[e₀, e₂] = e₂`. -/
theorem toLieYamaguti_bracket_e0_e2 :
    (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).bracket e0 e2 = e2 := by
  exact ext_fin3 (by simp) (by simp) (by simp)

/-- Evaluation of the Kinyon–Weinstein ternary bracket `{e₀, e₁, e₀} = e₁`. -/
theorem toLieYamaguti_triple_e0_e1_e0 :
    (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).triple e0 e1 e0 = e1 := by
  exact ext_fin3 (by simp) (by simp) (by simp)

/-- Over any nontrivial commutative ring `R`, `e1 : ThreeDimLeibniz R` is nonzero. -/
theorem e1_ne_zero [Nontrivial R] : (e1 : ThreeDimLeibniz R) ≠ 0 := fun h ↦
  one_ne_zero (α := R) (by simpa using congrArg (fun x : ThreeDimLeibniz R ↦ x.coeff 1) h)

/-- Over any nontrivial commutative ring `R`, `e2 : ThreeDimLeibniz R` is nonzero. -/
theorem e2_ne_zero [Nontrivial R] : (e2 : ThreeDimLeibniz R) ≠ 0 := fun h ↦
  one_ne_zero (α := R) (by simpa using congrArg (fun x : ThreeDimLeibniz R ↦ x.coeff 2) h)

/-- Over any nontrivial commutative ring `R`, `ThreeDimLeibniz R` is not a Lie algebra:
`⁅e0, e0⁆ ≠ 0`. -/
theorem exists_lie_self_ne_zero [Nontrivial R] : ∃ x : ThreeDimLeibniz R, ⁅x, x⁆ ≠ 0 :=
  ⟨e0, by rw [lie_e0_e0]; exact e2_ne_zero⟩

/-- Over any nontrivial commutative ring `R`, the Kinyon–Weinstein binary bracket on
`ThreeDimLeibniz R` is nonzero (`[e0, e2] = e2 ≠ 0`). -/
theorem exists_toLieYamaguti_bracket_ne_zero [Nontrivial R] :
    ∃ x y : ThreeDimLeibniz R,
      (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).bracket x y ≠ 0 :=
  ⟨e0, e2, by rw [toLieYamaguti_bracket_e0_e2]; exact e2_ne_zero⟩

/-- Over any nontrivial commutative ring `R`, the Kinyon–Weinstein binary bracket map on
`ThreeDimLeibniz R` is nonzero. -/
theorem toLieYamaguti_bracket_ne_zero [Nontrivial R] :
    (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).bracket ≠ 0 := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_toLieYamaguti_bracket_ne_zero (R := R)
  exact hxy (by simp [h])

/-- Over any nontrivial commutative ring `R`, the Kinyon–Weinstein ternary bracket on
`ThreeDimLeibniz R` is nonzero (`{e0, e1, e0} = e1 ≠ 0`). -/
theorem exists_toLieYamaguti_triple_ne_zero [Nontrivial R] :
    ∃ x y z : ThreeDimLeibniz R,
      (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).triple x y z ≠ 0 :=
  ⟨e0, e1, e0, by rw [toLieYamaguti_triple_e0_e1_e0]; exact e1_ne_zero⟩

/-- Over any nontrivial commutative ring `R`, the Kinyon–Weinstein ternary bracket map on
`ThreeDimLeibniz R` is nonzero. -/
theorem toLieYamaguti_triple_ne_zero [Nontrivial R] :
    (LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)).triple ≠ 0 := fun h ↦ by
  obtain ⟨x, y, z, hxyz⟩ := exists_toLieYamaguti_triple_ne_zero (R := R)
  exact hxyz (by simp [h])

end WitnessProperties

end ThreeDimLeibniz

/-- Over any nontrivial commutative ring `R`, there exists a left Leibniz `R`-algebra that is
not a Lie algebra and whose Kinyon–Weinstein Lie-Yamaguti algebra has both nonzero binary bracket
and nonzero ternary bracket. -/
theorem exists_nonLie_leftLeibniz_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L),
      (∃ x : L, ⁅x, x⁆ ≠ 0) ∧
      (LeftLeibnizAlgebra.toLieYamaguti R L).bracket ≠ 0 ∧
      (LeftLeibnizAlgebra.toLieYamaguti R L).triple ≠ 0 :=
  ⟨ThreeDimLeibniz R, inferInstance, inferInstance,
    ThreeDimLeibniz.exists_lie_self_ne_zero,
    ThreeDimLeibniz.toLieYamaguti_bracket_ne_zero,
    ThreeDimLeibniz.toLieYamaguti_triple_ne_zero⟩

end LieYamaguti
