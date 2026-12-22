module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Crossed Homomorphisms of Lie Algebras and Semidirect Twisting

This module develops the general, characteristic-free theory of **crossed homomorphisms** between
Lie algebras over an arbitrary commutative ring `R`, together with action-induced Lie modules,
canonical specializations, morphisms and conjugation equivalences, twisted derivation actions,
semidirect graph sections, bidirectional semidirect sum twisting, and `[Nontrivial R]`
non-vacuity and sharpness witnesses on the three-dimensional Heisenberg Lie algebra:

1. **Action-induced Lie modules**: `LieAlgebra.ActModule ρ` is a diamond-free type synonym of `h`
   equipped with the `R`-Lie algebra structure of `h` (`LieAlgebra.ActModule.equiv ρ`) and the
   `g`-Lie module structure `⁅x, u⁆ = ρ x u` induced by `ρ : g →ₗ⁅R⁆ LieDerivation R h h`.
2. **Crossed homomorphisms**: `LieAlgebra.IsCrossedHom ρ H` and the bundled type
   `LieAlgebra.CrossedHom ρ` capture `R`-linear maps `H : g →ₗ[R] h` satisfying
   `H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆`.
3. **Canonical specializations**: for `ρ = 0`, crossed homomorphisms identify with Lie algebra
   homomorphisms (`CrossedHom.zeroActionEquiv`); for abelian `h`, crossed homomorphisms identify
   with Lie derivations (`CrossedHom.abelianEquivLieDerivation`, `LieModule.toAbelianAction`,
   `CrossedHom.toAbelianActionEquiv`); for `ρ = LieDerivation.ad R g`, they capture weight-`1`
   differential operators (`LieAlgebra.isCrossedHom_ad_iff`).
4. **Morphisms, equivalences, and conjugation**: `CrossedHom.Hom` and `CrossedHom.Equiv` form the
   morphism and isomorphism structures on crossed homomorphisms, characterized by componentwise
   bijectivity (`CrossedHom.Hom.isEquiv_iff_bijective`), transferring `IsCrossedHom` across
   equivalences, and admitting equivariant conjugation (`IsCrossedHom.conj`,
   `CrossedHom.conjEquiv`, `CrossedHom.pullbackEquiv`).
5. **Twisted Lie actions and semidirect twisting**: for any `H : g →ₗ[R] h`,
   `LieAlgebra.twistedActionLinear ρ H` (`x ↦ u ↦ ρ x u + ⁅H x, u⁆`) preserves Lie brackets if and
   only if the curvature defect `H ⁅x, y⁆ - (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆)` lands in
   `LieAlgebra.center R h` (`LieAlgebra.twistedActionLinear_map_lie_iff`), producing
   `IsCrossedHom.twistedAction`; graph sections `x ↦ ⟨H x, x⟩` into `h ⋊⁅ρ⁆ g` identify crossed
   homomorphisms with Lie algebra sections (`LieAlgebra.isCrossedHom_iff_graphSection_map_lie`,
   `CrossedHom.sectionEquiv`); `LieAlgebra.twistLinearEquiv` preserves Lie brackets if and only if
   `IsCrossedHom ρ H` (`LieAlgebra.twistLinearEquiv_map_lie_iff`, `IsCrossedHom.twistLieEquiv`);
   and `SemiDirectSum.projl ρ` is a crossed homomorphism (`SemiDirectSum.isCrossedHom_projl`).
6. **Heisenberg witnesses**: over any `[CommRing R] [Nontrivial R]`, `TauCeti.heisenberg R`
   furnishes an explicit map (`CrossedHom.heisenbergWeightOneMap`) that is a nonzero crossed
   homomorphism for `ad`, fails to be a Lie homomorphism (`¬ IsCrossedHom 0`), and has nonzero
   bracket-preserving `twistedActionLinear 0` whose `twistLinearEquiv` fails to preserve brackets.

## Main declarations

* `LieAlgebra.ActModule`, `LieAlgebra.ActModule.equiv`, `LieAlgebra.IsCrossedHom`,
  `LieAlgebra.CrossedHom`.
* `LieAlgebra.isCrossedHom_zero_action_iff`, `LieAlgebra.CrossedHom.zeroActionEquiv`,
  `LieAlgebra.isCrossedHom_of_isLieAbelian_iff`,
  `LieAlgebra.CrossedHom.abelianEquivLieDerivation`, `LieModule.toAbelianAction`,
  `LieAlgebra.CrossedHom.toAbelianActionEquiv`, `LieAlgebra.isCrossedHom_ad_iff`.
* `LieAlgebra.CrossedHom.Hom`, `LieAlgebra.CrossedHom.Equiv`,
  `LieAlgebra.CrossedHom.Hom.isEquiv_iff_bijective`, `LieAlgebra.lieEquiv_comm_action_iff`,
  `LieAlgebra.IsCrossedHom.conj`, `LieAlgebra.CrossedHom.conjEquiv`,
  `LieAlgebra.CrossedHom.pullbackEquiv`, `LieAlgebra.IsCrossedHom.pullback_equiv`.
* `LieAlgebra.twistedActionLinear`, `LieAlgebra.twistedActionLinear_map_lie_iff`,
  `LieAlgebra.IsCrossedHom.twistedAction`, `LieAlgebra.graphSection`,
  `LieAlgebra.isCrossedHom_iff_graphSection_map_lie`, `LieAlgebra.IsCrossedHom.graphLieHom`,
  `LieAlgebra.CrossedHom.sectionEquiv`, `LieAlgebra.twistLinearEquiv`,
  `LieAlgebra.twistLinearEquiv_map_lie_iff`, `LieAlgebra.IsCrossedHom.twistLieEquiv`,
  `LieAlgebra.SemiDirectSum.isCrossedHom_projl`, `LieAlgebra.SemiDirectSum.projlCrossedHom`.
* `LieAlgebra.CrossedHom.heisenbergWeightOneMap`,
  `LieAlgebra.CrossedHom.isCrossedHom_ad_heisenbergWeightOneMap`,
  `LieAlgebra.CrossedHom.heisenbergWeightOneMap_ne_zero`,
  `LieAlgebra.CrossedHom.exists_map_lie_ne_heisenbergWeightOneMap`,
  `LieAlgebra.CrossedHom.not_isCrossedHom_zero_heisenbergWeightOneMap`,
  `LieAlgebra.CrossedHom.twistedActionLinear_zero_heisenbergWeightOneMap_map_lie`,
  `LieAlgebra.CrossedHom.twistedActionLinear_zero_heisenbergWeightOneMap_ne_zero`,
  `LieAlgebra.CrossedHom.not_twistLinearEquiv_map_lie_heisenbergWeightOneMap`.

## References

* Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming Zhao, *Actions of monoidal categories and
  representations of Cartan type Lie algebras*, arXiv:1908.02549 (2019) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. Action-induced Lie module wrapper (`LieAlgebra.ActModule`) -/

/-- Type synonym of `h` carrying the `g`-Lie module structure `⁅x, u⁆ = ρ x u` induced by an
`R`-Lie algebra action `ρ : g →ₗ⁅R⁆ LieDerivation R h h`, avoiding any instance diamond with
`LieRing.toLieRingModule` when `g = h`. -/
@[ext]
structure ActModule {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [LieRing h] [LieAlgebra R h] (ρ : g →ₗ⁅R⁆ LieDerivation R h h) where
  /-- Wrap an element of `h` into `ActModule ρ`. -/
  toAct (ρ) ::
  /-- Extract the underlying element of `h` from `ActModule ρ`. -/
  ofAct : h

namespace ActModule

section Carrier

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
variable (ρ : g →ₗ⁅R⁆ LieDerivation R h h)

/-- Underlying bijection between `ActModule ρ` and `h`. -/
protected def toEquiv : ActModule ρ ≃ h where
  toFun := ofAct
  invFun := toAct ρ
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ActModule ρ` inherits the additive commutative group structure of `h`. -/
instance instAddCommGroup : AddCommGroup (ActModule ρ) :=
  (ActModule.toEquiv ρ).addCommGroup

/-- `ActModule ρ` inherits the `R`-module structure of `h`. -/
instance instModule : Module R (ActModule ρ) :=
  { ActModule.toEquiv ρ with map_add' _ _ := rfl : ActModule ρ ≃+ h }.module R

/-- `ActModule ρ` inherits the internal Lie bracket of `h`. -/
instance instBracketSelf : Bracket (ActModule ρ) (ActModule ρ) where
  bracket u v := toAct ρ ⁅u.ofAct, v.ofAct⁆

variable {ρ}

@[simp] theorem ofAct_toAct (v : h) : (toAct ρ v).ofAct = v := rfl

@[simp] theorem toAct_ofAct (u : ActModule ρ) : toAct ρ u.ofAct = u := rfl

@[simp, grind =] theorem ofAct_zero : (0 : ActModule ρ).ofAct = 0 := rfl

@[simp, grind =] theorem ofAct_add (u v : ActModule ρ) : (u + v).ofAct = u.ofAct + v.ofAct := rfl

@[simp, grind =] theorem ofAct_sub (u v : ActModule ρ) : (u - v).ofAct = u.ofAct - v.ofAct := rfl

@[simp, grind =] theorem ofAct_neg (u : ActModule ρ) : (-u).ofAct = -u.ofAct := rfl

@[simp, grind =] theorem ofAct_smul (r : R) (u : ActModule ρ) : (r • u).ofAct = r • u.ofAct := rfl

@[simp, grind =] theorem ofAct_lie_self (u v : ActModule ρ) :
    (⁅u, v⁆ : ActModule ρ).ofAct = ⁅u.ofAct, v.ofAct⁆ := rfl

@[simp, grind =] theorem toAct_zero : toAct ρ (0 : h) = 0 := rfl

@[simp, grind =] theorem toAct_add (u v : h) : toAct ρ (u + v) = toAct ρ u + toAct ρ v := rfl

@[simp, grind =] theorem toAct_sub (u v : h) : toAct ρ (u - v) = toAct ρ u - toAct ρ v := rfl

@[simp, grind =] theorem toAct_neg (u : h) : toAct ρ (-u) = -toAct ρ u := rfl

@[simp, grind =] theorem toAct_smul (r : R) (u : h) : toAct ρ (r • u) = r • toAct ρ u := rfl

variable (ρ)

/-- `ActModule ρ` inherits the `LieRing` structure of `h`. -/
instance instLieRing : LieRing (ActModule ρ) where
  add_lie u v w := by ext; exact add_lie u.ofAct v.ofAct w.ofAct
  lie_add u v w := by ext; exact lie_add u.ofAct v.ofAct w.ofAct
  lie_self u := by ext; exact lie_self u.ofAct
  leibniz_lie u v w := by ext; exact leibniz_lie u.ofAct v.ofAct w.ofAct

/-- `ActModule ρ` inherits the `R`-Lie algebra structure of `h`. -/
instance instLieAlgebra : LieAlgebra R (ActModule ρ) where
  lie_smul r u v := by ext; exact lie_smul r u.ofAct v.ofAct

/-- Canonical `R`-Lie algebra isomorphism between `ActModule ρ` and `h`. -/
def equiv : ActModule ρ ≃ₗ⁅R⁆ h where
  toFun := ofAct
  invFun := toAct ρ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply (u : ActModule ρ) : equiv ρ u = u.ofAct := rfl

@[simp, grind =] theorem equiv_symm_apply (v : h) : (equiv ρ).symm v = toAct ρ v := rfl

/-- `ActModule ρ` is abelian whenever `h` is abelian. -/
instance instIsLieAbelian [IsLieAbelian h] : IsLieAbelian (ActModule ρ) where
  trivial u v := by ext; exact trivial_lie_zero h h u.ofAct v.ofAct

/-- `ActModule ρ` is nontrivial whenever `h` is nontrivial. -/
instance instNontrivial [Nontrivial h] : Nontrivial (ActModule ρ) :=
  (ActModule.toEquiv ρ).nontrivial

/-- `ActModule ρ` is a subsingleton whenever `h` is a subsingleton. -/
instance instSubsingleton [Subsingleton h] : Subsingleton (ActModule ρ) :=
  (ActModule.toEquiv ρ).subsingleton

/-- Action-induced `LieRingModule g (ActModule ρ)` given by `⁅x, u⁆ = toAct ρ (ρ x u.ofAct)`. -/
instance instLieRingModule : LieRingModule g (ActModule ρ) where
  bracket x u := toAct ρ (ρ x u.ofAct)
  add_lie x y u := by ext; simp [map_add]
  lie_add x u v := by ext; simp [map_add]
  leibniz_lie x y u := by ext; simp [LieHom.map_lie]

variable {ρ} in
/-- Unfolding formula for the `g`-action on `ActModule ρ`. -/
@[simp, grind =] theorem lie_def (x : g) (u : ActModule ρ) :
    (⁅x, u⁆ : ActModule ρ) = toAct ρ (ρ x u.ofAct) := rfl

/-- Evaluating `equiv ρ` on `⁅x, u⁆` recovers `ρ x (equiv ρ u)`. -/
theorem equiv_lie (x : g) (u : ActModule ρ) :
    equiv ρ ⁅x, u⁆ = ρ x (equiv ρ u) := rfl

/-- Action-induced `LieModule R g (ActModule ρ)` associated to `ρ`. -/
instance instLieModule : LieModule R g (ActModule ρ) where
  smul_lie r x u := by ext; simp [map_smul]
  lie_smul r x u := by ext; simp [map_smul]

end Carrier

end ActModule

/-! ### 2. Crossed homomorphism predicate and bundled type -/

section Defs

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]

/-- An `R`-linear map `H : g →ₗ[R] h` is a *crossed homomorphism* with respect to the Lie algebra
action `ρ : g →ₗ⁅R⁆ LieDerivation R h h` if
`H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆` for all `x y : g`. -/
def IsCrossedHom (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) : Prop :=
  ∀ x y : g, H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆

/-- Unfolded characterization of `LieAlgebra.IsCrossedHom`. -/
theorem isCrossedHom_def (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    IsCrossedHom ρ H ↔ ∀ x y : g, H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆ :=
  Iff.rfl

/-- The zero `R`-linear map is a crossed homomorphism for every action `ρ`. -/
@[simp] theorem isCrossedHom_zero (ρ : g →ₗ⁅R⁆ LieDerivation R h h) :
    IsCrossedHom ρ (0 : g →ₗ[R] h) := by
  intro x y; simp

/-- Evaluating a crossed homomorphism on a Lie bracket. -/
theorem IsCrossedHom.map_lie {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (x y : g) :
    H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆ :=
  hH x y

/-- Bundled crossed homomorphism from `g` to `h` with respect to an `R`-Lie algebra action
`ρ : g →ₗ⁅R⁆ LieDerivation R h h`. -/
structure CrossedHom (ρ : g →ₗ⁅R⁆ LieDerivation R h h) extends toLinearMap : g →ₗ[R] h where
  /-- The crossed homomorphism identity `H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆`. -/
  protected map_lie_crossed' (x y : g) :
    toLinearMap ⁅x, y⁆ = ρ x (toLinearMap y) - ρ y (toLinearMap x) + ⁅toLinearMap x, toLinearMap y⁆

/-- The underlying `R`-linear map of a bundled `LieAlgebra.CrossedHom`. -/
add_decl_doc CrossedHom.toLinearMap

namespace CrossedHom

variable {ρ : g →ₗ⁅R⁆ LieDerivation R h h}

/-- Function coercion on bundled crossed homomorphisms. -/
instance instFunLike : FunLike (CrossedHom ρ) g h where
  coe H := H.toLinearMap
  coe_injective H₁ H₂ h := by
    cases H₁; cases H₂; congr; exact DFunLike.coe_injective h

/-- `R`-linear map class instance on `CrossedHom ρ`. -/
instance instLinearMapClass : LinearMapClass (CrossedHom ρ) R g h where
  map_add H := H.toLinearMap.map_add'
  map_smulₛₗ H := H.toLinearMap.map_smul'

attribute [coe] toLinearMap

/-- Coercion from `CrossedHom ρ` to `g →ₗ[R] h`. -/
instance instCoeToLinearMap : CoeOut (CrossedHom ρ) (g →ₗ[R] h) :=
  ⟨toLinearMap⟩

@[simp, grind =]
theorem coe_toLinearMap (H : CrossedHom ρ) : ⇑(H : g →ₗ[R] h) = H := rfl

@[simp]
theorem mk_coe (f : g →ₗ[R] h) (hf) : ((⟨f, hf⟩ : CrossedHom ρ) : g → h) = f := rfl

/-- Two bundled crossed homomorphisms are equal if they agree pointwise on `g`. -/
@[ext]
theorem ext {H₁ H₂ : CrossedHom ρ} (h : ∀ x : g, H₁ x = H₂ x) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

/-- Crossed bracket identity for a bundled crossed homomorphism. -/
@[simp, grind =]
theorem map_lie_crossed (H : CrossedHom ρ) (x y : g) :
    H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆ :=
  H.map_lie_crossed' x y

/-- The zero crossed homomorphism. -/
instance instZero : Zero (CrossedHom ρ) where
  zero := ⟨0, isCrossedHom_zero ρ⟩

/-- `CrossedHom ρ` is inhabited by `0`. -/
instance instInhabited : Inhabited (CrossedHom ρ) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply (x : g) : (0 : CrossedHom ρ) x = 0 := rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : CrossedHom ρ).toLinearMap = 0 := rfl

/-- Every bundled `CrossedHom ρ` satisfies `IsCrossedHom ρ`. -/
@[simp]
theorem isCrossedHom (H : CrossedHom ρ) : IsCrossedHom ρ H.toLinearMap :=
  H.map_lie_crossed

end CrossedHom

/-- Bundle a proof `hH : IsCrossedHom ρ H` into `CrossedHom ρ`. -/
def IsCrossedHom.toCrossedHom {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) : CrossedHom ρ :=
  ⟨H, hH⟩

@[simp, grind =]
theorem IsCrossedHom.toCrossedHom_toLinearMap {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) : hH.toCrossedHom.toLinearMap = H := rfl

@[simp, grind =]
theorem IsCrossedHom.toCrossedHom_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (x : g) : hH.toCrossedHom x = H x := rfl

end Defs

end LieAlgebra

/-! ### 3. Canonical specializations: zero action, abelian target, and adjoint action -/

section AbelianModuleAction

namespace LieModule

/-- For any abelian `R`-Lie algebra `h` carrying a `g`-Lie module structure, the module action of
`g` on `h` acts trivially on the vanishing internal bracket of `h` and therefore defines a
canonical `R`-Lie algebra homomorphism `g →ₗ⁅R⁆ LieDerivation R h h`. -/
def toAbelianAction (R g h : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
    [LieRing h] [LieAlgebra R h] [IsLieAbelian h] [LieRingModule g h] [LieModule R g h] :
    g →ₗ⁅R⁆ LieDerivation R h h where
  toFun x :=
    { toLinearMap := LieModule.toEnd R g h x
      leibniz' := fun u v ↦ by simp [trivial_lie_zero h h] }
  map_add' x y := by ext u; simp
  map_smul' r x := by ext u; simp
  map_lie' {x y} := by ext u; simp

/-- Pointwise formula for `LieModule.toAbelianAction`. -/
@[simp, grind =]
theorem toAbelianAction_apply_apply (R g h : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
    [LieRing h] [LieAlgebra R h] [IsLieAbelian h] [LieRingModule g h] [LieModule R g h]
    (x : g) (u : h) :
    toAbelianAction R g h x u = ⁅x, u⁆ := rfl

/-- Underlying linear endomorphism of `LieModule.toAbelianAction R g h x`. -/
theorem toAbelianAction_toLinearMap (R g h : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
    [LieRing h] [LieAlgebra R h] [IsLieAbelian h] [LieRingModule g h] [LieModule R g h] (x : g) :
    (toAbelianAction R g h x).toLinearMap = LieModule.toEnd R g h x := rfl

end LieModule

/-- Every Lie algebra homomorphism `f : g →ₗ⁅R⁆ h` is a crossed homomorphism for the zero action. -/
theorem LieHom.isCrossedHom_zero_action {R g h : Type*} [CommRing R]
    [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h] (f : g →ₗ⁅R⁆ h) :
    LieAlgebra.IsCrossedHom (0 : g →ₗ⁅R⁆ LieDerivation R h h) f.toLinearMap := by
  intro x y; simp

end AbelianModuleAction

namespace LieAlgebra

section Specializations

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]

/-- Relative to the zero action `ρ = 0`, an `R`-linear map `H : g →ₗ[R] h` is a crossed
homomorphism if and only if `H` preserves Lie brackets. -/
theorem isCrossedHom_zero_action_iff {H : g →ₗ[R] h} :
    IsCrossedHom (0 : g →ₗ⁅R⁆ LieDerivation R h h) H ↔ ∀ x y : g, H ⁅x, y⁆ = ⁅H x, H y⁆ := by
  simp [isCrossedHom_def]

/-- When the target Lie algebra `h` is abelian, `H : g →ₗ[R] h` is a crossed homomorphism with
respect to `ρ` if and only if `H ⁅x, y⁆ = ρ x (H y) - ρ y (H x)` for all `x y : g`. -/
theorem isCrossedHom_of_isLieAbelian_iff [IsLieAbelian h] {ρ : g →ₗ⁅R⁆ LieDerivation R h h}
    {H : g →ₗ[R] h} :
    IsCrossedHom ρ H ↔ ∀ x y : g, H ⁅x, y⁆ = ρ x (H y) - ρ y (H x) := by
  simp [isCrossedHom_def, trivial_lie_zero h h]

/-- Relative to the adjoint action `LieDerivation.ad R g`, `H : g →ₗ[R] g` is a crossed
homomorphism (a differential operator of weight `1`) if and only if
`H ⁅x, y⁆ = ⁅x, H y⁆ + ⁅H x, y⁆ + ⁅H x, H y⁆` for all `x y : g`. -/
theorem isCrossedHom_ad_iff {H : g →ₗ[R] g} :
    IsCrossedHom (LieDerivation.ad R g) H ↔
      ∀ x y : g, H ⁅x, y⁆ = ⁅x, H y⁆ + ⁅H x, y⁆ + ⁅H x, H y⁆ := by
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [LieDerivation.ad_apply_apply, LieDerivation.ad_apply_apply, sub_eq_add_neg,
    ← lie_skew (H x) y]

namespace CrossedHom

/-- Canonical equivalence between crossed homomorphisms for the zero action and Lie algebra
homomorphisms `g →ₗ⁅R⁆ h`. -/
def zeroActionEquiv : CrossedHom (0 : g →ₗ⁅R⁆ LieDerivation R h h) ≃ (g →ₗ⁅R⁆ h) where
  toFun H :=
    { __ := H.toLinearMap
      map_lie' := fun {x y} ↦ (isCrossedHom_zero_action_iff.mp H.isCrossedHom) x y }
  invFun f := f.isCrossedHom_zero_action.toCrossedHom
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem zeroActionEquiv_apply (H : CrossedHom (0 : g →ₗ⁅R⁆ LieDerivation R h h)) (x : g) :
    zeroActionEquiv H x = H x := rfl

@[simp, grind =]
theorem zeroActionEquiv_toLinearMap (H : CrossedHom (0 : g →ₗ⁅R⁆ LieDerivation R h h)) :
    (zeroActionEquiv H).toLinearMap = H.toLinearMap := rfl

@[simp, grind =]
theorem zeroActionEquiv_symm_apply (f : g →ₗ⁅R⁆ h) (x : g) :
    zeroActionEquiv.symm f x = f x := rfl

@[simp, grind =]
theorem zeroActionEquiv_symm_toLinearMap (f : g →ₗ⁅R⁆ h) :
    (zeroActionEquiv.symm f).toLinearMap = f.toLinearMap := rfl

/-- When `h` is abelian, crossed homomorphisms `CrossedHom ρ` identify canonically with Lie
derivations `LieDerivation R g (ActModule ρ)`. -/
def abelianEquivLieDerivation [IsLieAbelian h] {ρ : g →ₗ⁅R⁆ LieDerivation R h h} :
    CrossedHom ρ ≃ LieDerivation R g (ActModule ρ) where
  toFun H :=
    { toLinearMap := (ActModule.equiv ρ).symm.toLinearEquiv.toLinearMap.comp H.toLinearMap
      leibniz' := fun x y ↦ by
        ext
        simpa using (isCrossedHom_of_isLieAbelian_iff.mp H.isCrossedHom) x y }
  invFun D :=
    { toLinearMap := (ActModule.equiv ρ).toLinearEquiv.toLinearMap.comp D.toLinearMap
      map_lie_crossed' := fun x y ↦ by simp [trivial_lie_zero h h] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem abelianEquivLieDerivation_apply [IsLieAbelian h] {ρ : g →ₗ⁅R⁆ LieDerivation R h h}
    (H : CrossedHom ρ) (x : g) :
    abelianEquivLieDerivation H x = ActModule.toAct ρ (H x) := rfl

@[simp, grind =]
theorem abelianEquivLieDerivation_symm_apply [IsLieAbelian h] {ρ : g →ₗ⁅R⁆ LieDerivation R h h}
    (D : LieDerivation R g (ActModule ρ)) (x : g) :
    abelianEquivLieDerivation.symm D x = (D x).ofAct := rfl

/-- For any abelian `h` equipped with a `g`-Lie module structure, crossed homomorphisms for
`LieModule.toAbelianAction R g h` identify canonically with `LieDerivation R g h`. -/
def toAbelianActionEquiv [IsLieAbelian h] [LieRingModule g h] [LieModule R g h] :
    CrossedHom (LieModule.toAbelianAction R g h) ≃ LieDerivation R g h where
  toFun H :=
    { toLinearMap := H.toLinearMap
      leibniz' := fun x y ↦ (isCrossedHom_of_isLieAbelian_iff.mp H.isCrossedHom) x y }
  invFun D :=
    { toLinearMap := D.toLinearMap
      map_lie_crossed' := fun x y ↦ by simp [trivial_lie_zero h h] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem toAbelianActionEquiv_apply [IsLieAbelian h] [LieRingModule g h] [LieModule R g h]
    (H : CrossedHom (LieModule.toAbelianAction R g h)) (x : g) :
    toAbelianActionEquiv H x = H x := rfl

@[simp, grind =]
theorem toAbelianActionEquiv_symm_apply [IsLieAbelian h] [LieRingModule g h] [LieModule R g h]
    (D : LieDerivation R g h) (x : g) :
    toAbelianActionEquiv.symm D x = D x := rfl

/-- Weight-`1` Leibniz expansion for a bundled crossed homomorphism relative to `ad`. -/
theorem map_lie_ad (H : CrossedHom (LieDerivation.ad R g)) (x y : g) :
    H ⁅x, y⁆ = ⁅x, H y⁆ + ⁅H x, y⁆ + ⁅H x, H y⁆ :=
  isCrossedHom_ad_iff.mp H.isCrossedHom x y

end CrossedHom

end Specializations

/-! ### 4. Morphisms, equivalences, and conjugation of crossed homomorphisms -/

namespace CrossedHom

section Morphisms

variable {R g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ : Type*} [CommRing R]
variable [LieRing g₁] [LieAlgebra R g₁] [LieRing h₁] [LieAlgebra R h₁]
variable [LieRing g₂] [LieAlgebra R g₂] [LieRing h₂] [LieAlgebra R h₂]
variable [LieRing g₃] [LieAlgebra R g₃] [LieRing h₃] [LieAlgebra R h₃]
variable [LieRing g₄] [LieAlgebra R g₄] [LieRing h₄] [LieAlgebra R h₄]

/-- A morphism from `(ρ', H')` to `(ρ, H)` consists of Lie algebra homomorphisms
`dom : g₁ →ₗ⁅R⁆ g₂` and `cod : h₁ →ₗ⁅R⁆ h₂` intertwining the underlying linear maps and the
derivation actions. -/
@[ext]
structure Hom (ρ' : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H' : g₁ →ₗ[R] h₁)
    (ρ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂) (H : g₂ →ₗ[R] h₂) where
  /-- The Lie algebra homomorphism on the source Lie algebras. -/
  dom : g₁ →ₗ⁅R⁆ g₂
  /-- The Lie algebra homomorphism on the target Lie algebras. -/
  cod : h₁ →ₗ⁅R⁆ h₂
  /-- Intertwining of the linear maps: `H (dom x) = cod (H' x)`. -/
  comp_comm : ∀ x : g₁, H (dom x) = cod (H' x)
  /-- Equivariance with respect to the actions: `cod (ρ' x u) = ρ (dom x) (cod u)`. -/
  action_comm : ∀ (x : g₁) (u : h₁), cod (ρ' x u) = ρ (dom x) (cod u)

/-- An isomorphism (equivalence) from `(ρ', H')` to `(ρ, H)` consists of Lie algebra isomorphisms
`dom : g₁ ≃ₗ⁅R⁆ g₂` and `cod : h₁ ≃ₗ⁅R⁆ h₂` intertwining the linear maps and derivation actions. -/
@[ext]
structure Equiv (ρ' : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H' : g₁ →ₗ[R] h₁)
    (ρ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂) (H : g₂ →ₗ[R] h₂) where
  /-- The Lie algebra isomorphism on the source Lie algebras. -/
  dom : g₁ ≃ₗ⁅R⁆ g₂
  /-- The Lie algebra isomorphism on the target Lie algebras. -/
  cod : h₁ ≃ₗ⁅R⁆ h₂
  /-- Intertwining of the linear maps: `H (dom x) = cod (H' x)`. -/
  comp_comm : ∀ x : g₁, H (dom x) = cod (H' x)
  /-- Equivariance with respect to the actions: `cod (ρ' x u) = ρ (dom x) (cod u)`. -/
  action_comm : ∀ (x : g₁) (u : h₁), cod (ρ' x u) = ρ (dom x) (cod u)

namespace Hom

variable {ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁} {H₁ : g₁ →ₗ[R] h₁}
variable {ρ₂ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂} {H₂ : g₂ →ₗ[R] h₂}
variable {ρ₃ : g₃ →ₗ⁅R⁆ LieDerivation R h₃ h₃} {H₃ : g₃ →ₗ[R] h₃}
variable {ρ₄ : g₄ →ₗ⁅R⁆ LieDerivation R h₄ h₄} {H₄ : g₄ →ₗ[R] h₄}

/-- Linear-map composition form of `Hom.comp_comm`. -/
theorem comp_toLinearMap (f : Hom ρ₁ H₁ ρ₂ H₂) :
    H₂.comp f.dom.toLinearMap = f.cod.toLinearMap.comp H₁ := by
  ext x; exact f.comp_comm x

/-- Equivalence between the pointwise and `LinearMap.comp` forms of `comp_comm`. -/
theorem comp_toLinearMap_iff (dom : g₁ →ₗ⁅R⁆ g₂) (cod : h₁ →ₗ⁅R⁆ h₂) :
    H₂.comp dom.toLinearMap = cod.toLinearMap.comp H₁ ↔ ∀ x : g₁, H₂ (dom x) = cod (H₁ x) :=
  LinearMap.ext_iff

/-- Identity morphism on `(ρ₁, H₁)`. -/
def id (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) : Hom ρ₁ H₁ ρ₁ H₁ where
  dom := LieHom.id
  cod := LieHom.id
  comp_comm _ := rfl
  action_comm _ _ := rfl

@[simp, grind =] theorem id_dom (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) :
    (id ρ₁ H₁).dom = LieHom.id := rfl

@[simp, grind =] theorem id_cod (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) :
    (id ρ₁ H₁).cod = LieHom.id := rfl

/-- Composition of morphisms of crossed homomorphisms. -/
def comp (f₂ : Hom ρ₂ H₂ ρ₃ H₃) (f₁ : Hom ρ₁ H₁ ρ₂ H₂) : Hom ρ₁ H₁ ρ₃ H₃ where
  dom := f₂.dom.comp f₁.dom
  cod := f₂.cod.comp f₁.cod
  comp_comm x := by simp only [LieHom.comp_apply, f₂.comp_comm, f₁.comp_comm]
  action_comm x u := by simp only [LieHom.comp_apply, f₁.action_comm, f₂.action_comm]

@[simp, grind =] theorem comp_dom (f₂ : Hom ρ₂ H₂ ρ₃ H₃) (f₁ : Hom ρ₁ H₁ ρ₂ H₂) :
    (f₂.comp f₁).dom = f₂.dom.comp f₁.dom := rfl

@[simp, grind =] theorem comp_cod (f₂ : Hom ρ₂ H₂ ρ₃ H₃) (f₁ : Hom ρ₁ H₁ ρ₂ H₂) :
    (f₂.comp f₁).cod = f₂.cod.comp f₁.cod := rfl

@[simp] theorem id_comp (f : Hom ρ₁ H₁ ρ₂ H₂) : (id ρ₂ H₂).comp f = f := by ext <;> rfl

@[simp] theorem comp_id (f : Hom ρ₁ H₁ ρ₂ H₂) : f.comp (id ρ₁ H₁) = f := by ext <;> rfl

@[simp] theorem comp_assoc (f₃ : Hom ρ₃ H₃ ρ₄ H₄) (f₂ : Hom ρ₂ H₂ ρ₃ H₃)
    (f₁ : Hom ρ₁ H₁ ρ₂ H₂) :
    (f₃.comp f₂).comp f₁ = f₃.comp (f₂.comp f₁) := by ext <;> rfl

end Hom

namespace Equiv

variable {ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁} {H₁ : g₁ →ₗ[R] h₁}
variable {ρ₂ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂} {H₂ : g₂ →ₗ[R] h₂}
variable {ρ₃ : g₃ →ₗ⁅R⁆ LieDerivation R h₃ h₃} {H₃ : g₃ →ₗ[R] h₃}

/-- Forget the inverses of a `CrossedHom.Equiv` to obtain a `CrossedHom.Hom`. -/
def toHom (e : Equiv ρ₁ H₁ ρ₂ H₂) : Hom ρ₁ H₁ ρ₂ H₂ where
  dom := e.dom.toLieHom
  cod := e.cod.toLieHom
  comp_comm := e.comp_comm
  action_comm := e.action_comm

@[simp, grind =] theorem toHom_dom (e : Equiv ρ₁ H₁ ρ₂ H₂) : e.toHom.dom = e.dom.toLieHom := rfl

@[simp, grind =] theorem toHom_cod (e : Equiv ρ₁ H₁ ρ₂ H₂) : e.toHom.cod = e.cod.toLieHom := rfl

/-- Linear-map composition form of `Equiv.comp_comm`. -/
theorem comp_toLinearMap (e : Equiv ρ₁ H₁ ρ₂ H₂) :
    H₂.comp e.dom.toLinearMap = e.cod.toLinearMap.comp H₁ :=
  e.toHom.comp_toLinearMap

/-- Reflexive isomorphism on `(ρ₁, H₁)`. -/
def refl (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) : Equiv ρ₁ H₁ ρ₁ H₁ where
  dom := LieEquiv.refl
  cod := LieEquiv.refl
  comp_comm _ := rfl
  action_comm _ _ := rfl

@[simp, grind =] theorem refl_dom (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) :
    (refl ρ₁ H₁).dom = LieEquiv.refl := rfl

@[simp, grind =] theorem refl_cod (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) :
    (refl ρ₁ H₁).cod = LieEquiv.refl := rfl

@[simp] theorem refl_toHom (ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁) (H₁ : g₁ →ₗ[R] h₁) :
    (refl ρ₁ H₁).toHom = Hom.id ρ₁ H₁ := rfl

/-- Inverse of an isomorphism of crossed homomorphisms. -/
def symm (e : Equiv ρ₁ H₁ ρ₂ H₂) : Equiv ρ₂ H₂ ρ₁ H₁ where
  dom := e.dom.symm
  cod := e.cod.symm
  comp_comm y := e.cod.injective <| by simp [← e.comp_comm]
  action_comm y v := e.cod.injective <| by simp [e.action_comm]

@[simp, grind =] theorem symm_dom (e : Equiv ρ₁ H₁ ρ₂ H₂) : e.symm.dom = e.dom.symm := rfl

@[simp, grind =] theorem symm_cod (e : Equiv ρ₁ H₁ ρ₂ H₂) : e.symm.cod = e.cod.symm := rfl

@[simp] theorem symm_symm (e : Equiv ρ₁ H₁ ρ₂ H₂) : e.symm.symm = e := by ext <;> rfl

/-- Transitivity of isomorphisms of crossed homomorphisms. -/
def trans (e₁ : Equiv ρ₁ H₁ ρ₂ H₂) (e₂ : Equiv ρ₂ H₂ ρ₃ H₃) : Equiv ρ₁ H₁ ρ₃ H₃ where
  dom := e₁.dom.trans e₂.dom
  cod := e₁.cod.trans e₂.cod
  comp_comm x := by simp only [LieEquiv.trans_apply, e₂.comp_comm, e₁.comp_comm]
  action_comm x u := by simp only [LieEquiv.trans_apply, e₁.action_comm, e₂.action_comm]

@[simp, grind =] theorem trans_dom (e₁ : Equiv ρ₁ H₁ ρ₂ H₂) (e₂ : Equiv ρ₂ H₂ ρ₃ H₃) :
    (e₁.trans e₂).dom = e₁.dom.trans e₂.dom := rfl

@[simp, grind =] theorem trans_cod (e₁ : Equiv ρ₁ H₁ ρ₂ H₂) (e₂ : Equiv ρ₂ H₂ ρ₃ H₃) :
    (e₁.trans e₂).cod = e₁.cod.trans e₂.cod := rfl

@[simp] theorem trans_toHom (e₁ : Equiv ρ₁ H₁ ρ₂ H₂) (e₂ : Equiv ρ₂ H₂ ρ₃ H₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

@[simp] theorem symm_trans_self (e : Equiv ρ₁ H₁ ρ₂ H₂) :
    e.symm.trans e = refl ρ₂ H₂ := by ext <;> simp

@[simp] theorem self_trans_symm (e : Equiv ρ₁ H₁ ρ₂ H₂) :
    e.trans e.symm = refl ρ₁ H₁ := by ext <;> simp

private lemma isCrossedHom_of_equiv (e : Equiv ρ₁ H₁ ρ₂ H₂) (h₁ : IsCrossedHom ρ₁ H₁) :
    IsCrossedHom ρ₂ H₂ := by
  intro x y
  obtain ⟨x', rfl⟩ := e.dom.surjective x
  obtain ⟨y', rfl⟩ := e.dom.surjective y
  simp only [LieEquiv.coe_toLieHom, ← LieEquiv.map_lie, e.comp_comm, h₁ x' y', map_add, map_sub,
    e.action_comm]

/-- An equivalence of pairs `(ρ₁, H₁) ≃ (ρ₂, H₂)` preserves and reflects `IsCrossedHom`. -/
theorem isCrossedHom_iff (e : Equiv ρ₁ H₁ ρ₂ H₂) :
    IsCrossedHom ρ₁ H₁ ↔ IsCrossedHom ρ₂ H₂ :=
  ⟨isCrossedHom_of_equiv e, isCrossedHom_of_equiv e.symm⟩

end Equiv

namespace Hom

variable {ρ₁ : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁} {H₁ : g₁ →ₗ[R] h₁}
variable {ρ₂ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂} {H₂ : g₂ →ₗ[R] h₂}

/-- A morphism `f : Hom ρ₁ H₁ ρ₂ H₂` is an equivalence if it comes from some `Equiv`. -/
def IsEquiv (f : Hom ρ₁ H₁ ρ₂ H₂) : Prop :=
  ∃ e : Equiv ρ₁ H₁ ρ₂ H₂, e.toHom = f

/-- Unfolded definition of `Hom.IsEquiv`. -/
theorem isEquiv_def (f : Hom ρ₁ H₁ ρ₂ H₂) :
    f.IsEquiv ↔ ∃ e : Equiv ρ₁ H₁ ρ₂ H₂, e.toHom = f := Iff.rfl

/-- Promote a `CrossedHom.Hom` with bijective source and target maps to a `CrossedHom.Equiv`. -/
noncomputable def equivOfBijective (f : Hom ρ₁ H₁ ρ₂ H₂)
    (hg : Function.Bijective f.dom) (hh : Function.Bijective f.cod) :
    Equiv ρ₁ H₁ ρ₂ H₂ where
  dom := LieEquiv.ofBijective f.dom hg
  cod := LieEquiv.ofBijective f.cod hh
  comp_comm := f.comp_comm
  action_comm := f.action_comm

@[simp]
theorem equivOfBijective_toHom (f : Hom ρ₁ H₁ ρ₂ H₂)
    (hg : Function.Bijective f.dom) (hh : Function.Bijective f.cod) :
    (f.equivOfBijective hg hh).toHom = f := by
  ext <;> simp [equivOfBijective]

/-- A `CrossedHom.Hom` upgrades to a `CrossedHom.Equiv` if and only if both `dom` and `cod` are
bijective. -/
theorem isEquiv_iff_bijective (f : Hom ρ₁ H₁ ρ₂ H₂) :
    f.IsEquiv ↔ Function.Bijective f.dom ∧ Function.Bijective f.cod := by
  refine ⟨?_, fun ⟨hg, hh⟩ ↦ ⟨f.equivOfBijective hg hh, f.equivOfBijective_toHom hg hh⟩⟩
  rintro ⟨e, rfl⟩
  exact ⟨e.dom.bijective, e.cod.bijective⟩

end Hom

end Morphisms

end CrossedHom

section Conjugation

variable {R g' h' g h : Type*} [CommRing R]
variable [LieRing g'] [LieAlgebra R g'] [LieRing h'] [LieAlgebra R h']
variable [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]

/-- A Lie algebra automorphism `Φ : h ≃ₗ⁅R⁆ h` commutes with an action `ρ` if and only if
conjugating `ρ x` by `Φ` leaves `ρ x` invariant. -/
theorem lieEquiv_comm_action_iff (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (Φ : h ≃ₗ⁅R⁆ h) :
    (∀ (x : g) (u : h), Φ (ρ x u) = ρ x (Φ u)) ↔
      ∀ (x : g) (u : h), Φ (ρ x (Φ.symm u)) = ρ x u := by
  refine ⟨fun hΦ x u ↦ ?_, fun hΦ x u ↦ ?_⟩
  · rw [hΦ x (Φ.symm u), Φ.apply_symm_apply]
  · simpa using hΦ x (Φ u)

/-- Canonical `CrossedHom.Equiv` `(LieEquiv.refl, Φ)` from `(ρ, H)` to `(ρ, Φ ∘ H)` for any
target automorphism `Φ : h ≃ₗ⁅R⁆ h` commuting with `ρ`. -/
def CrossedHom.conjEquiv {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : g →ₗ[R] h) (Φ : h ≃ₗ⁅R⁆ h)
    (hΦ : ∀ (x : g) (u : h), Φ (ρ x u) = ρ x (Φ u)) :
    CrossedHom.Equiv ρ H ρ (Φ.toLinearMap ∘ₗ H) where
  dom := LieEquiv.refl
  cod := Φ
  comp_comm _ := rfl
  action_comm := hΦ

@[simp, grind =] theorem CrossedHom.conjEquiv_dom {ρ : g →ₗ⁅R⁆ LieDerivation R h h}
    (H : g →ₗ[R] h) (Φ : h ≃ₗ⁅R⁆ h) (hΦ : ∀ (x : g) (u : h), Φ (ρ x u) = ρ x (Φ u)) :
    (CrossedHom.conjEquiv H Φ hΦ).dom = LieEquiv.refl := rfl

@[simp, grind =] theorem CrossedHom.conjEquiv_cod {ρ : g →ₗ⁅R⁆ LieDerivation R h h}
    (H : g →ₗ[R] h) (Φ : h ≃ₗ⁅R⁆ h) (hΦ : ∀ (x : g) (u : h), Φ (ρ x u) = ρ x (Φ u)) :
    (CrossedHom.conjEquiv H Φ hΦ).cod = Φ := rfl

/-- Post-composing a crossed homomorphism `H` with a `ρ`-equivariant Lie algebra automorphism
`Φ : h ≃ₗ⁅R⁆ h` produces a crossed homomorphism. -/
theorem IsCrossedHom.conj {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (Φ : h ≃ₗ⁅R⁆ h)
    (hΦ : ∀ (x : g) (u : h), Φ (ρ x u) = ρ x (Φ u)) :
    IsCrossedHom ρ (Φ.toLinearMap ∘ₗ H) :=
  (CrossedHom.conjEquiv H Φ hΦ).isCrossedHom_iff.mp hH

/-- Given equivariant Lie algebra isomorphisms `dom : g' ≃ₗ⁅R⁆ g` and `cod : h' ≃ₗ⁅R⁆ h`,
`(dom, cod)` defines a canonical `CrossedHom.Equiv` from `cod.symm ∘ H ∘ dom` to `H`. -/
def CrossedHom.pullbackEquiv {ρ' : g' →ₗ⁅R⁆ LieDerivation R h' h'}
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : g →ₗ[R] h)
    (dom : g' ≃ₗ⁅R⁆ g) (cod : h' ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g') (u : h'), cod (ρ' x u) = ρ (dom x) (cod u)) :
    CrossedHom.Equiv ρ' (cod.symm.toLinearMap ∘ₗ H ∘ₗ dom.toLinearMap) ρ H where
  dom := dom
  cod := cod
  comp_comm x := (cod.apply_symm_apply (H (dom x))).symm
  action_comm := hφ

@[simp, grind =] theorem CrossedHom.pullbackEquiv_dom {ρ' : g' →ₗ⁅R⁆ LieDerivation R h' h'}
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : g →ₗ[R] h)
    (dom : g' ≃ₗ⁅R⁆ g) (cod : h' ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g') (u : h'), cod (ρ' x u) = ρ (dom x) (cod u)) :
    (CrossedHom.pullbackEquiv H dom cod hφ).dom = dom := rfl

@[simp, grind =] theorem CrossedHom.pullbackEquiv_cod {ρ' : g' →ₗ⁅R⁆ LieDerivation R h' h'}
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : g →ₗ[R] h)
    (dom : g' ≃ₗ⁅R⁆ g) (cod : h' ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g') (u : h'), cod (ρ' x u) = ρ (dom x) (cod u)) :
    (CrossedHom.pullbackEquiv H dom cod hφ).cod = cod := rfl

/-- Pulling back a crossed homomorphism `H` along equivariant Lie algebra isomorphisms
`(dom, cod)` yields a crossed homomorphism `cod.symm ∘ H ∘ dom`. -/
theorem IsCrossedHom.pullback_equiv {ρ' : g' →ₗ⁅R⁆ LieDerivation R h' h'}
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h} (hH : IsCrossedHom ρ H)
    (dom : g' ≃ₗ⁅R⁆ g) (cod : h' ≃ₗ⁅R⁆ h)
    (hφ : ∀ (x : g') (u : h'), cod (ρ' x u) = ρ (dom x) (cod u)) :
    IsCrossedHom ρ' (cod.symm.toLinearMap ∘ₗ H ∘ₗ dom.toLinearMap) :=
  (CrossedHom.pullbackEquiv H dom cod hφ).isCrossedHom_iff.mpr hH

end Conjugation

/-! ### 5. Twisted Lie actions and semidirect sum twisting -/

section Twisting

variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]

/-- Candidate twisted `R`-linear derivation map `g →ₗ[R] LieDerivation R h h` sending `x` to the
derivation `u ↦ ρ x u + ⁅H x, u⁆`. -/
def twistedActionLinear (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    g →ₗ[R] LieDerivation R h h :=
  ρ.toLinearMap + (LieDerivation.ad R h).toLinearMap.comp H

/-- Unfolded linear-map decomposition of `LieAlgebra.twistedActionLinear`. -/
theorem twistedActionLinear_def (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    twistedActionLinear ρ H = ρ.toLinearMap + (LieDerivation.ad R h).toLinearMap.comp H := rfl

@[simp, grind =]
theorem twistedActionLinear_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (x : g) (u : h) :
    twistedActionLinear ρ H x u = ρ x u + ⁅H x, u⁆ := by
  simp [twistedActionLinear]

private lemma lie_twistedActionLinear (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (x y : g) :
    ⁅twistedActionLinear ρ H x, twistedActionLinear ρ H y⁆ =
      ρ ⁅x, y⁆ + LieDerivation.ad R h (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆) := by
  have hx : twistedActionLinear ρ H x = ρ x + LieDerivation.ad R h (H x) := rfl
  have hy : twistedActionLinear ρ H y = ρ y + LieDerivation.ad R h (H y) := rfl
  rw [hx, hy, add_lie, lie_add, lie_add, ρ.map_lie, LieDerivation.lie_der_ad_eq_ad_der,
    ← lie_skew (LieDerivation.ad R h (H x)) (ρ y), LieDerivation.lie_der_ad_eq_ad_der,
    ← (LieDerivation.ad R h).map_lie, map_add, map_sub]
  abel

/-- **Central-Curvature Criterion**: `twistedActionLinear ρ H` preserves Lie brackets if and only
if for all `x y : g`, the curvature defect `H ⁅x, y⁆ - (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆)` lies
in the center `LieAlgebra.center R h`. -/
theorem twistedActionLinear_map_lie_iff (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    (∀ x y : g,
      twistedActionLinear ρ H ⁅x, y⁆ = ⁅twistedActionLinear ρ H x, twistedActionLinear ρ H y⁆) ↔
      ∀ x y : g, H ⁅x, y⁆ - (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆) ∈ LieAlgebra.center R h := by
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have hlhs : twistedActionLinear ρ H ⁅x, y⁆ = ρ ⁅x, y⁆ + LieDerivation.ad R h (H ⁅x, y⁆) := rfl
  rw [hlhs, lie_twistedActionLinear, add_left_cancel_iff, ← sub_eq_zero, ← map_sub,
    ← LieHom.mem_ker, LieDerivation.ad_ker_eq_center]

/-- Bundled Lie algebra action `g →ₗ⁅R⁆ LieDerivation R h h` constructed from an `R`-linear map
`H` whose curvature defect lands in `LieAlgebra.center R h`. -/
def twistedActionOfCentralCurvature (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (hcurv : ∀ x y : g,
      H ⁅x, y⁆ - (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆) ∈ LieAlgebra.center R h) :
    g →ₗ⁅R⁆ LieDerivation R h h where
  __ := twistedActionLinear ρ H
  map_lie' {x y} := (twistedActionLinear_map_lie_iff ρ H).mpr hcurv x y

@[simp, grind =]
theorem twistedActionOfCentralCurvature_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (hcurv : ∀ x y : g,
      H ⁅x, y⁆ - (ρ x (H y) - ρ y (H x) + ⁅H x, H y⁆) ∈ LieAlgebra.center R h)
    (x : g) (u : h) :
    twistedActionOfCentralCurvature ρ H hcurv x u = ρ x u + ⁅H x, u⁆ :=
  twistedActionLinear_apply ρ H x u

/-- **Twisted Action Lemma**: a crossed homomorphism `hH : IsCrossedHom ρ H` twists `ρ` into a new
Lie algebra action `hH.twistedAction : g →ₗ⁅R⁆ LieDerivation R h h` given by
`hH.twistedAction x u = ρ x u + ⁅H x, u⁆`. -/
def IsCrossedHom.twistedAction {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) : g →ₗ⁅R⁆ LieDerivation R h h :=
  twistedActionOfCentralCurvature ρ H fun x y ↦ by rw [hH x y, sub_self]; exact zero_mem _

/-- Underlying linear map of `IsCrossedHom.twistedAction`. -/
theorem IsCrossedHom.twistedAction_toLinearMap {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) : hH.twistedAction.toLinearMap = twistedActionLinear ρ H := rfl

@[simp, grind =]
theorem IsCrossedHom.twistedAction_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (x : g) (u : h) :
    hH.twistedAction x u = ρ x u + ⁅H x, u⁆ :=
  twistedActionLinear_apply ρ H x u

/-- Twisted Lie algebra action associated to a bundled `CrossedHom ρ`. -/
def CrossedHom.twistedAction {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ) :
    g →ₗ⁅R⁆ LieDerivation R h h :=
  H.isCrossedHom.twistedAction

@[simp, grind =]
theorem CrossedHom.twistedAction_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ)
    (x : g) (u : h) :
    H.twistedAction x u = ρ x u + ⁅H x, u⁆ :=
  H.isCrossedHom.twistedAction_apply x u

/-- The `R`-linear graph section `g →ₗ[R] h ⋊⁅ρ⁆ g` sending `x ↦ ⟨H x, x⟩`. -/
def graphSection (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) : g →ₗ[R] h ⋊⁅ρ⁆ g :=
  (SemiDirectSum.inl ρ).toLinearMap.comp H + (SemiDirectSum.inr ρ).toLinearMap

/-- Unfolded decomposition of `LieAlgebra.graphSection`. -/
theorem graphSection_def (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    graphSection ρ H =
      (SemiDirectSum.inl ρ).toLinearMap.comp H + (SemiDirectSum.inr ρ).toLinearMap := rfl

@[simp, grind =]
theorem graphSection_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) (x : g) :
    graphSection ρ H x = ⟨H x, x⟩ := by
  ext <;> simp [graphSection]

/-- Every linear graph section `graphSection ρ H` is injective. -/
theorem graphSection_injective (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    Function.Injective (graphSection ρ H) := fun x y hxy ↦ by
  have h := congrArg SemiDirectSum.right hxy
  simpa using h

/-- **Bidirectional Graph Section Theorem**: `H : g →ₗ[R] h` is a crossed homomorphism with respect
to `ρ` if and only if its graph section `x ↦ ⟨H x, x⟩` into `h ⋊⁅ρ⁆ g` preserves Lie brackets. -/
theorem isCrossedHom_iff_graphSection_map_lie (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    IsCrossedHom ρ H ↔
      ∀ x y : g, graphSection ρ H ⁅x, y⁆ = ⁅graphSection ρ H x, graphSection ρ H y⁆ := by
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [SemiDirectSum.ext_iff]
  simp only [graphSection_apply, SemiDirectSum.lie_eq_mk, and_true]
  exact ⟨fun hH ↦ by rw [hH]; abel, fun hH ↦ by rw [hH]; abel⟩

/-- Bundled Lie algebra homomorphism `g →ₗ⁅R⁆ h ⋊⁅ρ⁆ g` sending `x ↦ ⟨H x, x⟩` for a crossed
homomorphism `hH : IsCrossedHom ρ H`. -/
def IsCrossedHom.graphLieHom {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) : g →ₗ⁅R⁆ h ⋊⁅ρ⁆ g where
  __ := graphSection ρ H
  map_lie' {x y} := (isCrossedHom_iff_graphSection_map_lie ρ H).mp hH x y

@[simp, grind =]
theorem IsCrossedHom.graphLieHom_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (x : g) :
    hH.graphLieHom x = ⟨H x, x⟩ :=
  graphSection_apply ρ H x

/-- The graph Lie homomorphism `hH.graphLieHom` is injective. -/
theorem IsCrossedHom.graphLieHom_injective {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) :
    Function.Injective hH.graphLieHom :=
  graphSection_injective ρ H

/-- `hH.graphLieHom` is a section of `SemiDirectSum.projr ρ`. -/
@[simp, grind =]
theorem IsCrossedHom.projr_comp_graphLieHom {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) :
    (SemiDirectSum.projr ρ).comp hH.graphLieHom = LieHom.id := by
  ext x; simp

/-- Composing `SemiDirectSum.projl ρ` with `hH.graphLieHom` recovers `H`. -/
@[simp, grind =]
theorem IsCrossedHom.projl_comp_graphLieHom {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) :
    (SemiDirectSum.projl ρ).comp hH.graphLieHom.toLinearMap = H := by
  ext x; simp

/-- Canonical equivalence between bundled crossed homomorphisms `CrossedHom ρ` and Lie algebra
sections `s : g →ₗ⁅R⁆ h ⋊⁅ρ⁆ g` of `SemiDirectSum.projr ρ`. -/
def CrossedHom.sectionEquiv (ρ : g →ₗ⁅R⁆ LieDerivation R h h) :
    CrossedHom ρ ≃ { s : g →ₗ⁅R⁆ h ⋊⁅ρ⁆ g // (SemiDirectSum.projr ρ).comp s = LieHom.id } where
  toFun H := ⟨H.isCrossedHom.graphLieHom, H.isCrossedHom.projr_comp_graphLieHom⟩
  invFun s :=
    { toLinearMap := (SemiDirectSum.projl ρ).comp s.val.toLinearMap
      map_lie_crossed' := fun x y ↦ by
        have hs : ∀ z : g, (s.val z).right = z := fun z ↦ by
          simpa using LieHom.congr_fun s.property z
        have hsec : graphSection ρ ((SemiDirectSum.projl ρ).comp s.val.toLinearMap) =
            s.val.toLinearMap := by
          ext z <;> simp [hs]
        refine (isCrossedHom_iff_graphSection_map_lie ρ _).mpr (fun a b ↦ ?_) x y
        rw [hsec]; exact s.val.map_lie' }
  left_inv H := by
    ext x
    change (graphSection ρ H.toLinearMap x).left = H x
    simp
  right_inv s := by
    apply Subtype.ext; ext x
    · simp
    · simpa using (LieHom.congr_fun s.property x).symm

@[simp, grind =]
theorem CrossedHom.sectionEquiv_apply_coe (ρ : g →ₗ⁅R⁆ LieDerivation R h h)
    (H : CrossedHom ρ) (x : g) :
    (CrossedHom.sectionEquiv ρ H).val x = ⟨H x, x⟩ :=
  H.isCrossedHom.graphLieHom_apply x

@[simp, grind =]
theorem CrossedHom.sectionEquiv_symm_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h)
    (s : { s : g →ₗ⁅R⁆ h ⋊⁅ρ⁆ g // (SemiDirectSum.projr ρ).comp s = LieHom.id }) (x : g) :
    (CrossedHom.sectionEquiv ρ).symm s x = (s.val x).left := rfl

/-- Candidate `R`-linear shear equivalence `(h ⋊⁅ρ'⁆ g) ≃ₗ[R] (h ⋊⁅ρ⁆ g)` sending
`⟨u, x⟩ ↦ ⟨H x + u, x⟩` with inverse `⟨u, x⟩ ↦ ⟨u - H x, x⟩`. -/
def twistLinearEquiv (ρ' ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h) :
    (h ⋊⁅ρ'⁆ g) ≃ₗ[R] (h ⋊⁅ρ⁆ g) where
  toFun z := ⟨H z.right + z.left, z.right⟩
  invFun z := ⟨z.left - H z.right, z.right⟩
  map_add' z w := by ext <;> simp [map_add]; abel
  map_smul' r z := by ext <;> simp [smul_add]
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

@[simp, grind =]
theorem twistLinearEquiv_apply (ρ' ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (z : h ⋊⁅ρ'⁆ g) :
    twistLinearEquiv ρ' ρ H z = ⟨H z.right + z.left, z.right⟩ := rfl

@[simp, grind =]
theorem twistLinearEquiv_symm_apply (ρ' ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (z : h ⋊⁅ρ⁆ g) :
    (twistLinearEquiv ρ' ρ H).symm z = ⟨z.left - H z.right, z.right⟩ := rfl

/-- **Bidirectional Semidirect Twisting Isomorphism Theorem**: assuming
`∀ x u, ρ' x u = ρ x u + ⁅H x, u⁆`, the linear equivalence
`twistLinearEquiv ρ' ρ H : (h ⋊⁅ρ'⁆ g) ≃ₗ[R] (h ⋊⁅ρ⁆ g)` preserves Lie brackets if and only if
`IsCrossedHom ρ H`. -/
theorem twistLinearEquiv_map_lie_iff (ρ' ρ : g →ₗ⁅R⁆ LieDerivation R h h) (H : g →ₗ[R] h)
    (hρ' : ∀ (x : g) (u : h), ρ' x u = ρ x u + ⁅H x, u⁆) :
    (∀ z w : h ⋊⁅ρ'⁆ g,
      twistLinearEquiv ρ' ρ H ⁅z, w⁆ =
        ⁅twistLinearEquiv ρ' ρ H z, twistLinearEquiv ρ' ρ H w⁆) ↔
      IsCrossedHom ρ H := by
  have hdiff : ∀ z w : h ⋊⁅ρ'⁆ g,
      (twistLinearEquiv ρ' ρ H ⁅z, w⁆).left -
          (⁅twistLinearEquiv ρ' ρ H z, twistLinearEquiv ρ' ρ H w⁆).left =
        H ⁅z.right, w.right⁆ -
          (ρ z.right (H w.right) - ρ w.right (H z.right) + ⁅H z.right, H w.right⁆) := by
    intro z w
    simp only [twistLinearEquiv_apply, SemiDirectSum.lie_eq_mk, hρ', map_add, add_lie, lie_add,
      ← lie_skew (H w.right) z.left]
    abel
  refine ⟨fun hlie x y ↦ ?_, fun hH z w ↦ ?_⟩
  · have hxy := congrArg SemiDirectSum.left (hlie ⟨0, x⟩ ⟨0, y⟩)
    have hzero := sub_eq_zero.mpr hxy
    rw [hdiff ⟨0, x⟩ ⟨0, y⟩] at hzero
    exact sub_eq_zero.mp hzero
  · ext
    · exact sub_eq_zero.mp ((hdiff z w).trans (sub_eq_zero.mpr (hH z.right w.right)))
    · rfl

/-- **Semidirect Twisting Isomorphism**: every crossed homomorphism `hH : IsCrossedHom ρ H` induces
a canonical Lie algebra isomorphism `(h ⋊⁅hH.twistedAction⁆ g) ≃ₗ⁅R⁆ (h ⋊⁅ρ⁆ g)` sending
`⟨u, x⟩ ↦ ⟨H x + u, x⟩`. -/
def IsCrossedHom.twistLieEquiv {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) :
    (h ⋊⁅hH.twistedAction⁆ g) ≃ₗ⁅R⁆ (h ⋊⁅ρ⁆ g) where
  __ := twistLinearEquiv hH.twistedAction ρ H
  map_lie' {z w} :=
    (twistLinearEquiv_map_lie_iff hH.twistedAction ρ H hH.twistedAction_apply).mpr hH z w

@[simp, grind =]
theorem IsCrossedHom.twistLieEquiv_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (z : h ⋊⁅hH.twistedAction⁆ g) :
    hH.twistLieEquiv z = ⟨H z.right + z.left, z.right⟩ := rfl

@[simp, grind =]
theorem IsCrossedHom.twistLieEquiv_symm_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} {H : g →ₗ[R] h}
    (hH : IsCrossedHom ρ H) (z : h ⋊⁅ρ⁆ g) :
    hH.twistLieEquiv.symm z = ⟨z.left - H z.right, z.right⟩ := rfl

/-- Bundled semidirect twisting Lie algebra isomorphism for `H : CrossedHom ρ`. -/
def CrossedHom.twistLieEquiv {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ) :
    (h ⋊⁅H.twistedAction⁆ g) ≃ₗ⁅R⁆ (h ⋊⁅ρ⁆ g) :=
  H.isCrossedHom.twistLieEquiv

@[simp, grind =]
theorem CrossedHom.twistLieEquiv_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ)
    (z : h ⋊⁅H.twistedAction⁆ g) :
    H.twistLieEquiv z = ⟨H z.right + z.left, z.right⟩ := rfl

@[simp, grind =]
theorem CrossedHom.twistLieEquiv_symm_apply {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ)
    (z : h ⋊⁅ρ⁆ g) :
    H.twistLieEquiv.symm z = ⟨z.left - H z.right, z.right⟩ := rfl

namespace SemiDirectSum

/-- The left factor projection `SemiDirectSum.projl ρ : (h ⋊⁅ρ⁆ g) →ₗ[R] h` is a crossed
homomorphism with respect to the pulled-back action `ρ.comp (SemiDirectSum.projr ρ)`. -/
theorem isCrossedHom_projl (ρ : g →ₗ⁅R⁆ LieDerivation R h h) :
    IsCrossedHom (ρ.comp (projr ρ)) (projl ρ) := by
  intro z w
  simp only [projl_mk, lie_eq_mk, LieHom.comp_apply, projr_mk]
  abel

/-- `SemiDirectSum.projl ρ` bundled as a `CrossedHom` for `ρ.comp (SemiDirectSum.projr ρ)`. -/
def projlCrossedHom (ρ : g →ₗ⁅R⁆ LieDerivation R h h) :
    CrossedHom (ρ.comp (projr ρ)) :=
  (isCrossedHom_projl ρ).toCrossedHom

@[simp, grind =]
theorem projlCrossedHom_apply (ρ : g →ₗ⁅R⁆ LieDerivation R h h) (z : h ⋊⁅ρ⁆ g) :
    projlCrossedHom ρ z = z.left := rfl

@[simp, grind =]
theorem projlCrossedHom_toLinearMap (ρ : g →ₗ⁅R⁆ LieDerivation R h h) :
    (projlCrossedHom ρ).toLinearMap = projl ρ := rfl

end SemiDirectSum

end Twisting

/-! ### 6. Heisenberg non-vacuity and central-curvature sharpness witnesses -/

namespace CrossedHom

section Witnesses

variable (R : Type*) [CommRing R]

/-- Explicit `R`-linear endomorphism of `TauCeti.heisenberg R` sending
`a X + b Y + c Z ↦ a X + c Z`. Over any nontrivial commutative ring `R`, this single operator is:
1. a nonzero crossed homomorphism with respect to `LieDerivation.ad R (TauCeti.heisenberg R)`,
2. **not** a Lie algebra homomorphism (`¬ IsCrossedHom 0`), and
3. a sharpness witness whose `twistedActionLinear 0` is nonzero and preserves Lie brackets (since
   its curvature lands in the center), whereas its `twistLinearEquiv` fails to preserve brackets. -/
def heisenbergWeightOneMap : TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R where
  toFun A :=
    (A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergX R +
      (A : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R
  map_add' A B := by
    have h01 : ((A + B : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1 =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 + (B : Matrix (Fin 3) (Fin 3) R) 0 1 := rfl
    have h02 : ((A + B : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 2 =
      (A : Matrix (Fin 3) (Fin 3) R) 0 2 + (B : Matrix (Fin 3) (Fin 3) R) 0 2 := rfl
    rw [h01, h02, add_smul, add_smul]
    abel
  map_smul' r A := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      mul_smul]

/-- Coordinate formula for `CrossedHom.heisenbergWeightOneMap`. -/
theorem heisenbergWeightOneMap_apply (A : TauCeti.heisenberg R) :
    heisenbergWeightOneMap R A =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergX R +
        (A : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R := rfl

@[simp, grind =]
theorem heisenbergWeightOneMap_heisenbergX :
    heisenbergWeightOneMap R (TauCeti.heisenbergX R) = TauCeti.heisenbergX R := by
  simp [heisenbergWeightOneMap_apply]

@[simp, grind =]
theorem heisenbergWeightOneMap_heisenbergY :
    heisenbergWeightOneMap R (TauCeti.heisenbergY R) = 0 := by
  simp [heisenbergWeightOneMap_apply]

@[simp, grind =]
theorem heisenbergWeightOneMap_heisenbergZ :
    heisenbergWeightOneMap R (TauCeti.heisenbergZ R) = TauCeti.heisenbergZ R := by
  simp [heisenbergWeightOneMap_apply]

/-- `heisenbergWeightOneMap R` is a crossed homomorphism with respect to the adjoint action on
`TauCeti.heisenberg R` over every commutative ring `R`. -/
theorem isCrossedHom_ad_heisenbergWeightOneMap :
    IsCrossedHom (LieDerivation.ad R (TauCeti.heisenberg R)) (heisenbergWeightOneMap R) := by
  rw [isCrossedHom_ad_iff]
  intro A B
  rw [TauCeti.lie_eq_smul_heisenbergZ A B, map_smul, heisenbergWeightOneMap_heisenbergZ]
  rw [heisenbergWeightOneMap_apply R A, heisenbergWeightOneMap_apply R B]
  simp only [lie_add, add_lie, lie_smul, smul_lie, TauCeti.lie_heisenbergZ,
    TauCeti.heisenbergZ_lie, lie_self, smul_zero, add_zero]
  rw [TauCeti.lie_eq_smul_heisenbergZ A (TauCeti.heisenbergX R),
    TauCeti.lie_eq_smul_heisenbergZ (TauCeti.heisenbergX R) B]
  simp only [TauCeti.coe_heisenbergX, Matrix.single_apply, smul_smul, ← add_smul]
  congr 1; norm_num; ring

/-- Relative to the zero action `0`, `twistedActionLinear 0 (heisenbergWeightOneMap R)` preserves
Lie brackets over every commutative ring `R` because every commutator and central coordinate in
`TauCeti.heisenberg R` lies in `LieAlgebra.center R (TauCeti.heisenberg R)`. -/
theorem twistedActionLinear_zero_heisenbergWeightOneMap_map_lie (A B : TauCeti.heisenberg R) :
    twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) ⁅A, B⁆ =
      ⁅twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) A,
        twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) B⁆ := by
  refine (twistedActionLinear_map_lie_iff _ _).mpr (fun U V ↦ ?_) A B
  have hZ : TauCeti.heisenbergZ R ∈ LieAlgebra.center R (TauCeti.heisenberg R) := by
    rw [← TauCeti.lie_heisenbergX_heisenbergY]
    exact TauCeti.lie_mem_center_heisenberg _ _
  have hUV : heisenbergWeightOneMap R ⁅U, V⁆ ∈ LieAlgebra.center R (TauCeti.heisenberg R) := by
    rw [TauCeti.lie_eq_smul_heisenbergZ U V, map_smul, heisenbergWeightOneMap_heisenbergZ]
    exact Submodule.smul_mem _ _ hZ
  have hcomm : ⁅heisenbergWeightOneMap R U, heisenbergWeightOneMap R V⁆ ∈
      LieAlgebra.center R (TauCeti.heisenberg R) :=
    TauCeti.lie_mem_center_heisenberg _ _
  simpa using sub_mem hUV hcomm

/-- Bundled Lie algebra action built from `twistedActionLinear 0 (heisenbergWeightOneMap R)`. -/
def heisenbergCentralCurvatureAction :
    TauCeti.heisenberg R →ₗ⁅R⁆ LieDerivation R (TauCeti.heisenberg R) (TauCeti.heisenberg R) where
  __ := twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R)
  map_lie' {A B} := twistedActionLinear_zero_heisenbergWeightOneMap_map_lie R A B

@[simp, grind =]
theorem heisenbergCentralCurvatureAction_apply (A u : TauCeti.heisenberg R) :
    heisenbergCentralCurvatureAction R A u = ⁅heisenbergWeightOneMap R A, u⁆ := by
  change twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) A u = _
  simp

/-- Over any nontrivial commutative ring `R`, `heisenbergWeightOneMap R` is nonzero. -/
theorem heisenbergWeightOneMap_ne_zero [Nontrivial R] :
    heisenbergWeightOneMap R ≠ 0 := by
  intro h0
  have hZ := congrArg (fun f : TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R ↦
    f (TauCeti.heisenbergZ R)) h0
  simp only [heisenbergWeightOneMap_heisenbergZ, LinearMap.zero_apply] at hZ
  exact TauCeti.heisenbergZ_ne_zero hZ

/-- Over any nontrivial commutative ring `R`, `heisenbergWeightOneMap R` fails to preserve Lie
brackets (so a crossed homomorphism need not be a Lie algebra homomorphism). -/
theorem exists_map_lie_ne_heisenbergWeightOneMap [Nontrivial R] :
    ∃ A B : TauCeti.heisenberg R,
      heisenbergWeightOneMap R ⁅A, B⁆ ≠
        ⁅heisenbergWeightOneMap R A, heisenbergWeightOneMap R B⁆ := by
  refine ⟨TauCeti.heisenbergX R, TauCeti.heisenbergY R, ?_⟩
  simp [TauCeti.heisenbergZ_ne_zero]

/-- Over any nontrivial commutative ring `R`, `heisenbergWeightOneMap R` is **not** a crossed
homomorphism for the zero action `0`. -/
theorem not_isCrossedHom_zero_heisenbergWeightOneMap [Nontrivial R] :
    ¬ IsCrossedHom (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) := by
  rw [isCrossedHom_zero_action_iff]
  push Not
  exact exists_map_lie_ne_heisenbergWeightOneMap R

/-- Over any nontrivial commutative ring `R`, the central-curvature twisted map
`twistedActionLinear 0 (heisenbergWeightOneMap R)` is nonzero. -/
theorem twistedActionLinear_zero_heisenbergWeightOneMap_ne_zero [Nontrivial R] :
    twistedActionLinear (0 : TauCeti.heisenberg R →ₗ⁅R⁆ _) (heisenbergWeightOneMap R) ≠ 0 := by
  intro h0
  have hXY := congrArg
    (fun φ : TauCeti.heisenberg R →ₗ[R]
        LieDerivation R (TauCeti.heisenberg R) (TauCeti.heisenberg R) ↦
      φ (TauCeti.heisenbergX R) (TauCeti.heisenbergY R)) h0
  simp only [twistedActionLinear_apply, _root_.zero_apply, LieDerivation.zero_apply, zero_add,
    heisenbergWeightOneMap_heisenbergX, TauCeti.lie_heisenbergX_heisenbergY,
    LinearMap.zero_apply] at hXY
  exact TauCeti.heisenbergZ_ne_zero hXY

/-- **Sharpness of Bidirectional Semidirect Twisting**: over any nontrivial commutative ring `R`,
`heisenbergCentralCurvatureAction R` satisfies `ρ' A u = 0 A u + ⁅H A, u⁆` as a genuine Lie
algebra action, yet `twistLinearEquiv` fails to preserve Lie brackets because `H` is only a
central-curvature map and not a crossed homomorphism for `0`. -/
theorem not_twistLinearEquiv_map_lie_heisenbergWeightOneMap [Nontrivial R] :
    ¬ ∀ z w : TauCeti.heisenberg R ⋊⁅heisenbergCentralCurvatureAction R⁆ TauCeti.heisenberg R,
      twistLinearEquiv (heisenbergCentralCurvatureAction R) 0 (heisenbergWeightOneMap R) ⁅z, w⁆ =
        ⁅twistLinearEquiv (heisenbergCentralCurvatureAction R) 0 (heisenbergWeightOneMap R) z,
          twistLinearEquiv (heisenbergCentralCurvatureAction R) 0
            (heisenbergWeightOneMap R) w⁆ := by
  rw [twistLinearEquiv_map_lie_iff (heisenbergCentralCurvatureAction R) 0 (heisenbergWeightOneMap R)
    (fun A u ↦ by simp)]
  exact not_isCrossedHom_zero_heisenbergWeightOneMap R

end Witnesses

end CrossedHom

end LieAlgebra
