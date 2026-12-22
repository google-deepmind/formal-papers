module

public import PaperLib.AlgebraicTopology.SegalGammaSet.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Internal Hom Enrichment and $\mathbb{S}[\pm 1]$-Modules

Building on Segal's category $\Gamma^{\mathrm{op}}$ and $\mathbb{S}$-modules, this module
constructs smash-shifted $\mathbb{S}$-modules, the closed internal hom
$\underline{\mathrm{Hom}}_{\mathbb{S}}(M, N)$, and the canonical $\mathbb{S}$-module enrichment
$\underline{\mathrm{Hom}}_{\Gamma\mathcal{C}}(F, G)$ on reduced functors $\Gamma^{\mathrm{op}} \to
\mathcal{C}$. Reusing Mathlib's pointed sign monoid `SignType` ($\{-1, 0, 1\}$), it develops its
additive group action and $\mathbb{Z}/3\mathbb{Z}$ Teichmüller bridge, constructs the spherical
monoid $\mathbb{S}$-module $\mathbb{S}[\pm 1]$, and establishes $\mathbb{S}[\pm 1]$-modules,
sub-$\mathbb{S}[\pm 1]$-modules, kernels, images, and $\mathbb{S}[\pm 1]$-enriched internal homs.

## Main declarations

- `SModule.shift`, `SModule.internalHom`, `GammaObj`, `gammaInternalHom`: smash-shifted
  $\mathbb{S}$-modules, internal hom $\underline{\mathrm{Hom}}_{\mathbb{S}}(M, N)$, reduced
  $\Gamma\mathcal{C}$-objects in an arbitrary category $\mathcal{C}$, and the enrichment
  $\underline{\mathrm{Hom}}_{\Gamma\mathcal{C}}(F, G)$ in $\mathbb{S}$-modules.
- `SignType.card_eq`, `SignType.cast_int_injective`, `SignType.abs_cast_int_le_one`,
  `SignType.act`, `SignType.equivZModThree`, `SpmElem`, `spmSModule`, `spmObjOneEquiv`,
  `spmUnit`, `spmNeg`: additive group action and $\mathbb{Z}/3\mathbb{Z}$ Teichmüller equivalence
  on Mathlib's `SignType` ($\{-1, 0, 1\}$), and spherical monoid $\mathbb{S}$-module
  $\mathbb{S}[\pm 1](k_+) = \{-1, 0, 1\} \wedge k_+$.
- `SpmModule`, `SpmModule.Hom`, `SpmModule.prod`, `SubSpmModule`, `SpmModule.Hom.ker`,
  `SpmModule.Hom.range`, `SpmModule.internalHom`, `gammaInternalHomSpm`:
  $\mathbb{S}[\pm 1]$-modules, submodules, kernels, images, and enriched internal homs.
-/

@[expose] public section

section InternalHomAndEnrichment

open CategoryTheory

universe v u

namespace SModule

/-- Smash-shifted $\mathbb{S}$-module $N(k_+ \wedge -)$ with carrier $N((k \cdot \ell)_+)$ at arity
$\ell \in \mathbb{N}$. -/
@[simps] def shift (N : SModule.{u}) (k : ℕ) : SModule.{u} where
  obj ℓ := N.obj (k * ℓ)
  zero ℓ := N.zero (k * ℓ)
  subsingleton_zero := N.subsingleton_zero
  map g := N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g)
  map_zero _ := N.map_zero _
  map_id ℓ x := by rw [SegalGammaOp.smashMap_id]; exact N.map_id (k * ℓ) x
  map_comp g₁ g₂ x := by
    have hcomp : SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) (g₁ ≫ g₂) =
        SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g₁ ≫
          SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g₂ := by
      rw [← SegalGammaOp.smashMap_comp, Category.id_comp]
    rw [hcomp, N.map_comp]

/-- Functoriality of `SModule.shift` along a morphism $f : k_{1+} \longrightarrow k_{2+}$ in
$\Gamma^{\mathrm{op}}$. -/
def shiftMap (N : SModule.{u}) {k₁ k₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) : N.shift k₁ ⟶ N.shift k₂ :=
  homMk (fun ℓ ↦ N.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ))))
    (fun _ ↦ N.map_zero _)
    (fun {ℓ₁ ℓ₂} g (x : N.obj (k₁ * ℓ₁)) ↦ by
      change N.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ₂)))
          (N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k₁)) g) x) =
        N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k₂)) g)
          (N.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ₁))) x)
      rw [← N.map_comp, ← N.map_comp, ← SegalGammaOp.smashMap_comp, ← SegalGammaOp.smashMap_comp,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id])

/-- Levelwise evaluation of `SModule.shiftMap`. -/
@[simp, grind =] lemma shiftMap_app (N : SModule.{u}) {k₁ k₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) (ℓ : ℕ) (x : (N.shift k₁).obj ℓ) :
    (N.shiftMap f).app ℓ x = N.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ))) x := rfl

/-- `SModule.shiftMap` sends the identity morphism in $\Gamma^{\mathrm{op}}$ to the identity. -/
@[simp, grind =] lemma shiftMap_id (N : SModule.{u}) (k : ℕ) :
    N.shiftMap (𝟙 (SegalGammaOp.mk k)) = 𝟙 (N.shift k) :=
  hom_ext fun ℓ (x : N.obj (k * ℓ)) ↦ by
    change N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) (𝟙 (SegalGammaOp.mk ℓ))) x = x
    rw [SegalGammaOp.smashMap_id]
    exact N.map_id (k * ℓ) x

/-- `SModule.shiftMap` preserves composition of morphisms in $\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma shiftMap_comp (N : SModule.{u}) {k₁ k₂ k₃ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (g : SegalGammaOp.mk k₂ ⟶ SegalGammaOp.mk k₃) :
    N.shiftMap (f ≫ g) = N.shiftMap f ≫ N.shiftMap g :=
  hom_ext fun ℓ (x : N.obj (k₁ * ℓ)) ↦ by
    change N.map (SegalGammaOp.smashMap (f ≫ g) (𝟙 (SegalGammaOp.mk ℓ))) x =
      N.map (SegalGammaOp.smashMap g (𝟙 (SegalGammaOp.mk ℓ)))
        (N.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ))) x)
    rw [← N.map_comp, ← SegalGammaOp.smashMap_comp, Category.id_comp]

/-- Covariant functoriality of `SModule.shift` along a morphism $\psi : N_1 \longrightarrow N_2$ of
$\mathbb{S}$-modules. -/
def Hom.shift {N₁ N₂ : SModule.{u}} (ψ : N₁ ⟶ N₂) (k : ℕ) : N₁.shift k ⟶ N₂.shift k :=
  homMk (fun ℓ ↦ ψ.app (k * ℓ)) (fun ℓ ↦ app_zero ψ (k * ℓ))
    (fun g x ↦ naturality ψ (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g) x)

/-- Levelwise evaluation of `SModule.Hom.shift`. -/
@[simp, grind =] lemma Hom.shift_app {N₁ N₂ : SModule.{u}} (ψ : N₁ ⟶ N₂) (k ℓ : ℕ)
    (x : (N₁.shift k).obj ℓ) : (Hom.shift ψ k).app ℓ x = ψ.app (k * ℓ) x := rfl

/-- `SModule.Hom.shift` sends the identity morphism to the identity on the shifted module. -/
@[simp, grind =] lemma Hom.shift_id (N : SModule.{u}) (k : ℕ) :
    Hom.shift (𝟙 N) k = 𝟙 (N.shift k) := hom_ext fun _ _ ↦ rfl

/-- `SModule.Hom.shift` preserves composition of $\mathbb{S}$-module morphisms. -/
@[simp, grind =] lemma Hom.shift_comp {N₁ N₂ N₃ : SModule.{u}} (ψ₁ : N₁ ⟶ N₂) (ψ₂ : N₂ ⟶ N₃)
    (k : ℕ) : Hom.shift (ψ₁ ≫ ψ₂) k = Hom.shift ψ₁ k ≫ Hom.shift ψ₂ k := hom_ext fun _ _ ↦ rfl

/-- Canonical isomorphism $N(0_+ \wedge -) \cong 0$ of $\mathbb{S}$-modules. -/
def shiftZeroIso (N : SModule.{u}) : N.shift 0 ≅ zeroObj where
  hom := zeroHom (N.shift 0) zeroObj
  inv := zeroHom zeroObj (N.shift 0)
  hom_inv_id := hom_ext fun ℓ x ↦ (N.eq_zero_of_arity_eq_zero (Nat.zero_mul ℓ) x).symm
  inv_hom_id := hom_ext fun _ _ ↦ rfl

/-- Canonical isomorphism $N(1_+ \wedge -) \cong N$ induced by the left unitor of the smash
product. -/
def shiftOneIso (N : SModule.{u}) : N.shift 1 ≅ N where
  hom := homMk (fun ℓ ↦ N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom)
    (fun _ ↦ N.map_zero _)
    (fun {ℓ₁ ℓ₂} g (x : N.obj (1 * ℓ₁)) ↦ by
      change N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₂)).hom
          (N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk 1)) g) x) =
        N.map g (N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₁)).hom x)
      rw [← N.map_comp, ← N.map_comp, SegalGammaOp.smashLeftUnitor_naturality])
  inv := homMk (fun ℓ ↦ N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv)
    (fun _ ↦ N.map_zero _)
    (fun {ℓ₁ ℓ₂} g (x : N.obj ℓ₁) ↦ by
      change N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₂)).inv (N.map g x) =
        N.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk 1)) g)
          (N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₁)).inv x)
      rw [← N.map_comp, ← N.map_comp, SegalGammaOp.smashLeftUnitor_inv_naturality])
  hom_inv_id := hom_ext fun ℓ (x : N.obj (1 * ℓ)) ↦ by
    change N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv
        (N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom x) = x
    rw [← N.map_comp, Iso.hom_inv_id]
    exact N.map_id (1 * ℓ) x
  inv_hom_id := hom_ext fun ℓ (x : N.obj ℓ) ↦ by
    change N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom
        (N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv x) = x
    rw [← N.map_comp, Iso.inv_hom_id, N.map_id]

/-- Levelwise forward action of `SModule.shiftOneIso`. -/
@[simp, grind =] lemma shiftOneIso_hom_app (N : SModule.{u}) (ℓ : ℕ) (x : (N.shift 1).obj ℓ) :
    N.shiftOneIso.hom.app ℓ x =
      N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom x := rfl

/-- Levelwise inverse action of `SModule.shiftOneIso`. -/
@[simp, grind =] lemma shiftOneIso_inv_app (N : SModule.{u}) (ℓ : ℕ) (x : N.obj ℓ) :
    N.shiftOneIso.inv.app ℓ x =
      N.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv x := rfl

/-- Internal hom $\underline{\mathrm{Hom}}_{\mathbb{S}}(M, N)$ of $\mathbb{S}$-modules, with level
$k$ given by $\mathrm{Hom}_{\mathbb{S}}(M, N(k_+ \wedge -))$. -/
@[simps] def internalHom (M N : SModule.{u}) : SModule.{u} where
  obj k := M ⟶ N.shift k
  zero k := zeroHom M (N.shift k)
  subsingleton_zero := ⟨fun φ ψ ↦ hom_ext fun ℓ x ↦
    (N.eq_zero_of_arity_eq_zero (Nat.zero_mul ℓ) (φ.app ℓ x)).trans
      (N.eq_zero_of_arity_eq_zero (Nat.zero_mul ℓ) (ψ.app ℓ x)).symm⟩
  map f φ := φ ≫ N.shiftMap f
  map_zero _ := zeroHom_comp _
  map_id k φ := by rw [N.shiftMap_id, Category.comp_id]
  map_comp f g φ := by rw [N.shiftMap_comp, Category.assoc]

/-- Canonical identification $\underline{\mathrm{Hom}}_{\mathbb{S}}(M, N)(1_+) \simeq
\mathrm{Hom}_{\mathbb{S}}(M, N)$. -/
@[simps] def internalHomObjOneEquiv (M N : SModule.{u}) : (internalHom M N).obj 1 ≃ (M ⟶ N) where
  toFun φ := φ ≫ N.shiftOneIso.hom
  invFun ψ := ψ ≫ N.shiftOneIso.inv
  left_inv (φ : M ⟶ N.shift 1) := by simp; rfl
  right_inv ψ := by simp

/-- Bifunctoriality of `SModule.internalHom` contravariant in the source and covariant in the
target. -/
def internalHomMap {M₁ M₂ N₁ N₂ : SModule.{u}} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂) :
    internalHom M₁ N₁ ⟶ internalHom M₂ N₂ :=
  homMk (fun k φ ↦ f ≫ φ ≫ Hom.shift g k)
    (fun k ↦ by change f ≫ zeroHom M₁ (N₁.shift k) ≫ Hom.shift g k = zeroHom M₂ (N₂.shift k); simp)
    (fun {k₁ k₂} h (φ : M₁ ⟶ N₁.shift k₁) ↦ hom_ext fun ℓ x ↦ by
      change g.app (k₂ * ℓ) (N₁.map (SegalGammaOp.smashMap h (𝟙 (SegalGammaOp.mk ℓ)))
          (φ.app ℓ (f.app ℓ x))) =
        N₂.map (SegalGammaOp.smashMap h (𝟙 (SegalGammaOp.mk ℓ)))
          (g.app (k₁ * ℓ) (φ.app ℓ (f.app ℓ x)))
      exact naturality g (SegalGammaOp.smashMap h (𝟙 (SegalGammaOp.mk ℓ))) _)

/-- Levelwise evaluation of `SModule.internalHomMap`. -/
@[simp, grind =] lemma internalHomMap_app {M₁ M₂ N₁ N₂ : SModule.{u}} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂)
    (k : ℕ) (φ : (internalHom M₁ N₁).obj k) :
    (internalHomMap f g).app k φ = f ≫ φ ≫ Hom.shift g k := rfl

end SModule

/-- Reduced $\Gamma\mathcal{C}$-objects: covariant functors $F : \Gamma^{\mathrm{op}} \to
\mathcal{C}$ such that $F(0_+)$ is a zero (both initial and terminal) object of $\mathcal{C}$. -/
@[ext] structure GammaObj (C : Type u) [Category.{v} C] : Type (max u v) where
  /-- Underlying covariant functor $\Gamma^{\mathrm{op}} \to \mathcal{C}$. -/
  toFunctor : SegalGammaOp ⥤ C
  /-- Reducedness condition asserting that $F(0_+)$ is a zero object of $\mathcal{C}$. -/
  isZero_zero : Limits.IsZero (toFunctor.obj (SegalGammaOp.mk 0))

namespace GammaObj

variable {C : Type u} [Category.{v} C]

/-- Morphisms of reduced $\Gamma\mathcal{C}$-objects are natural transformations of underlying
functors. -/
instance instCategory : Category.{v} (GammaObj C) where
  Hom F G := F.toFunctor ⟶ G.toFunctor
  id F := 𝟙 F.toFunctor
  comp η θ := η ≫ θ

/-- Extensionality for morphisms in `GammaObj` by componentwise equality. -/
@[ext] lemma hom_ext {F G : GammaObj C} {η θ : F ⟶ G}
    (h : ∀ X : SegalGammaOp, η.app X = θ.app X) : η = θ := NatTrans.ext (funext h)

/-- Componentwise evaluation of the identity morphism in `GammaObj`. -/
@[simp, grind =] lemma id_app (F : GammaObj C) (X : SegalGammaOp) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.toFunctor.obj X) := rfl

/-- Componentwise evaluation of a composite morphism in `GammaObj`. -/
@[simp, grind =] lemma comp_app {F G H : GammaObj C} (η : F ⟶ G) (θ : G ⟶ H) (X : SegalGammaOp) :
    (η ≫ θ).app X = η.app X ≫ θ.app X := rfl

/-- Canonical zero morphism $F \longrightarrow G$ in $\Gamma\mathcal{C}$ factoring levelwise
through the zero object $F(0_+)$. -/
noncomputable def zeroHom (F G : GammaObj C) : F ⟶ G where
  app X := F.toFunctor.map (SegalGammaOp.zeroHom X (SegalGammaOp.mk 0)) ≫
    F.isZero_zero.to_ (G.toFunctor.obj X)
  naturality _ _ _ := by
    simp only [← Category.assoc, ← F.toFunctor.map_comp, SegalGammaOp.comp_zeroHom]
    rw [Category.assoc]; congr 1; exact F.isZero_zero.eq_of_src _ _

/-- Componentwise evaluation of `GammaObj.zeroHom`. -/
@[simp] lemma zeroHom_app (F G : GammaObj C) (X : SegalGammaOp) :
    (zeroHom F G).app X =
      F.toFunctor.map (SegalGammaOp.zeroHom X (SegalGammaOp.mk 0)) ≫
        F.isZero_zero.to_ (G.toFunctor.obj X) := rfl

/-- Postcomposing `GammaObj.zeroHom` with any morphism yields `GammaObj.zeroHom`. -/
@[simp] lemma zeroHom_comp {F G H : GammaObj C} (η : G ⟶ H) :
    zeroHom F G ≫ η = zeroHom F H :=
  hom_ext fun X ↦ by
    rw [comp_app, zeroHom_app, zeroHom_app, Category.assoc]
    congr 1; exact F.isZero_zero.eq_of_src _ _

/-- Smash-shifted $\Gamma\mathcal{C}$-object $G(k_+ \wedge -)$ defined by precomposing $G$ with
`SegalGammaOp.smashLeft`. -/
def shift (G : GammaObj C) (k : ℕ) : GammaObj C where
  toFunctor := SegalGammaOp.smashLeft (SegalGammaOp.mk k) ⋙ G.toFunctor
  isZero_zero := G.isZero_zero

/-- Underlying functor of `GammaObj.shift`. -/
@[simp, grind =] lemma shift_toFunctor (G : GammaObj C) (k : ℕ) :
    (G.shift k).toFunctor = SegalGammaOp.smashLeft (SegalGammaOp.mk k) ⋙ G.toFunctor := rfl

/-- Functoriality of `GammaObj.shift` in $k_+ \in \Gamma^{\mathrm{op}}$. -/
def shiftMap (G : GammaObj C) {k₁ k₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) : G.shift k₁ ⟶ G.shift k₂ :=
  Functor.whiskerRight (SegalGammaOp.smashLeftNatTrans f) G.toFunctor

/-- Componentwise evaluation of `GammaObj.shiftMap`. -/
@[simp, grind =] lemma shiftMap_app (G : GammaObj C) {k₁ k₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) (X : SegalGammaOp) :
    (G.shiftMap f).app X = G.toFunctor.map ((SegalGammaOp.smashLeftNatTrans f).app X) := rfl

/-- `GammaObj.shiftMap` sends the identity morphism to the identity on the shifted object. -/
@[simp, grind =] lemma shiftMap_id (G : GammaObj C) (k : ℕ) :
    G.shiftMap (𝟙 (SegalGammaOp.mk k)) = 𝟙 (G.shift k) :=
  hom_ext fun X ↦ by
    rw [shiftMap_app, SegalGammaOp.smashLeftNatTrans_id, NatTrans.id_app, G.toFunctor.map_id,
      id_app]
    rfl

/-- `GammaObj.shiftMap` preserves composition of morphisms in $\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma shiftMap_comp (G : GammaObj C) {k₁ k₂ k₃ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (g : SegalGammaOp.mk k₂ ⟶ SegalGammaOp.mk k₃) :
    G.shiftMap (f ≫ g) = G.shiftMap f ≫ G.shiftMap g :=
  hom_ext fun X ↦ by
    rw [shiftMap_app, comp_app, shiftMap_app, shiftMap_app, SegalGammaOp.smashLeftNatTrans_comp,
      NatTrans.comp_app, G.toFunctor.map_comp]
    rfl

/-- There is at most one morphism $F \longrightarrow G(0_+ \wedge -)$ in $\Gamma\mathcal{C}$. -/
lemma subsingleton_hom_shift_zero (F G : GammaObj C) : Subsingleton (F ⟶ G.shift 0) :=
  ⟨fun _ _ ↦ hom_ext fun X ↦
    (G.isZero_zero.of_iso (G.toFunctor.mapIso (SegalGammaOp.smashZeroLeftIso X))).eq_of_tgt _ _⟩

end GammaObj

/-- Natural $\mathbb{S}$-module enrichment $\underline{\mathrm{Hom}}_{\Gamma\mathcal{C}}(F, G)$ on
reduced $\Gamma\mathcal{C}$-objects, given at arity $k \in \mathbb{N}$ by
$\mathrm{Hom}_{\Gamma\mathcal{C}}(F, G(k_+ \wedge -))$. -/
noncomputable def gammaInternalHom {C : Type u} [Category.{v} C]
    (F G : GammaObj C) : SModule.{v} where
  obj k := F ⟶ G.shift k
  zero k := GammaObj.zeroHom F (G.shift k)
  subsingleton_zero := GammaObj.subsingleton_hom_shift_zero F G
  map f η := η ≫ G.shiftMap f
  map_zero _ := GammaObj.zeroHom_comp _
  map_id k η := by rw [G.shiftMap_id, Category.comp_id]
  map_comp f g η := by rw [G.shiftMap_comp, Category.assoc]

/-- Level-$k$ carrier of `gammaInternalHom` is the hom type $F \longrightarrow G(k_+ \wedge -)$. -/
@[simp, grind =] lemma gammaInternalHom_obj {C : Type u} [Category.{v} C] (F G : GammaObj C)
    (k : ℕ) : (gammaInternalHom F G).obj k = (F ⟶ G.shift k) := rfl

/-- Level-$k$ basepoint of `gammaInternalHom` is `GammaObj.zeroHom`. -/
@[simp, grind =] lemma gammaInternalHom_zero {C : Type u} [Category.{v} C] (F G : GammaObj C)
    (k : ℕ) : (gammaInternalHom F G).zero k = GammaObj.zeroHom F (G.shift k) := rfl

/-- Functorial action of `gammaInternalHom` acts by postcomposition with `GammaObj.shiftMap`. -/
@[simp, grind =] lemma gammaInternalHom_map {C : Type u} [Category.{v} C] (F G : GammaObj C)
    {k₁ k₂ : ℕ} (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) (η : (gammaInternalHom F G).obj k₁) :
    (gammaInternalHom F G).map f η = η ≫ G.shiftMap f := rfl

end InternalHomAndEnrichment

section SignedMonoid

open CategoryTheory

namespace SignType

/-- The pointed sign monoid `SignType` has cardinality $3$. -/
@[simp, grind =] lemma card_eq : Fintype.card SignType = 3 := rfl

/-- Injectivity of the canonical integer cast `SignType.cast : SignType → ℤ`. -/
theorem cast_int_injective : Function.Injective (SignType.cast : SignType → ℤ)
  | .zero, .zero, _ | .pos, .pos, _ | .neg, .neg, _ => rfl
  | .zero, .pos, h | .zero, .neg, h | .pos, .zero, h
  | .pos, .neg, h | .neg, .zero, h | .neg, .pos, h => nomatch h

/-- Every element of `SignType` has integer absolute value at most $1$. -/
theorem abs_cast_int_le_one (a : SignType) : |(a : ℤ)| ≤ 1 := by
  cases a with | zero => simp | pos => simp | neg => simp

/-- Pointed action of `SignType` ($\{-1, 0, 1\}$) on any additive commutative group via
$c \mapsto (c : \mathbb{Z}) \cdot x$. -/
def act {A : Type*} [AddCommGroup A] (c : SignType) (x : A) : A := (c : ℤ) • x

/-- Definitional unfolding of `SignType.act`. -/
lemma act_def {A : Type*} [AddCommGroup A] (c : SignType) (x : A) :
    act c x = (c : ℤ) • x := rfl

/-- Acting by $0 \in \{-1, 0, 1\}$ annihilates every element. -/
@[simp, grind =] lemma act_zero_left {A : Type*} [AddCommGroup A] (x : A) : act 0 x = 0 :=
  zero_smul ℤ x

/-- Acting by $1 \in \{-1, 0, 1\}$ is the identity. -/
@[simp, grind =] lemma act_one_left {A : Type*} [AddCommGroup A] (x : A) : act 1 x = x :=
  one_smul ℤ x

/-- Acting by $-1 \in \{-1, 0, 1\}$ is additive negation. -/
@[simp, grind =] lemma act_negOne_left {A : Type*} [AddCommGroup A] (x : A) :
    act (-1) x = -x := neg_one_smul ℤ x

/-- Every sign element fixes the additive identity $0$. -/
@[simp, grind =] lemma act_zero_right {A : Type*} [AddCommGroup A] (c : SignType) :
    act c (0 : A) = 0 := smul_zero (c : ℤ)

/-- Distributivity of `SignType.act` over addition in an additive commutative group. -/
@[simp, grind =] lemma act_add {A : Type*} [AddCommGroup A] (c : SignType) (x y : A) :
    act c (x + y) = act c x + act c y := smul_add (c : ℤ) x y

/-- Multiplicativity of `SignType.act` with respect to multiplication in `SignType`. -/
@[simp, grind =] lemma act_mul {A : Type*} [AddCommGroup A] (c₁ c₂ : SignType) (x : A) :
    act (c₁ * c₂) x = act c₁ (act c₂ x) := by
  rw [act_def, act_def, act_def, coe_mul, mul_smul]

/-- Acting by any element of `SignType` does not increase the seminorm. -/
lemma norm_act_le {A : Type*} [SeminormedAddCommGroup A] (c : SignType) (x : A) :
    ‖act c x‖ ≤ ‖x‖ := by
  cases c with | zero => simp | pos => simp | neg => simp

/-- Multiplicative Teichmüller equivalence between `SignType` ($\{-1, 0, 1\}$) and
$\mathbb{Z}/3\mathbb{Z}$. -/
def equivZModThree : SignType ≃* ZMod 3 where
  toFun | .zero => 0 | .pos => 1 | .neg => 2
  invFun x := match x.val with | 0 => .zero | 1 => .pos | _ => .neg
  left_inv | .zero => rfl | .pos => rfl | .neg => rfl
  right_inv x := by fin_cases x <;> rfl
  map_mul'
    | .zero, .zero | .zero, .pos | .zero, .neg
    | .pos, .zero | .pos, .pos | .pos, .neg
    | .neg, .zero | .neg, .pos | .neg, .neg => rfl

/-- `SignType.equivZModThree` maps $0$ to $0 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[simp, grind =] lemma equivZModThree_zero : equivZModThree 0 = 0 := rfl

/-- `SignType.equivZModThree` maps $1$ to $1 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[grind =] lemma equivZModThree_one : equivZModThree 1 = 1 := rfl

/-- `SignType.equivZModThree` maps $-1$ to $2 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[simp, grind =] lemma equivZModThree_negOne : equivZModThree (-1) = 2 := rfl

/-- The inverse of `SignType.equivZModThree` maps $0 \in \mathbb{Z}/3\mathbb{Z}$ to $0$. -/
@[simp, grind =] lemma equivZModThree_symm_zero : equivZModThree.symm 0 = 0 := rfl

/-- The inverse of `SignType.equivZModThree` maps $1 \in \mathbb{Z}/3\mathbb{Z}$ to $1$. -/
@[grind =] lemma equivZModThree_symm_one : equivZModThree.symm 1 = 1 := rfl

/-- The inverse of `SignType.equivZModThree` maps $2 \in \mathbb{Z}/3\mathbb{Z}$ to $-1$. -/
@[simp, grind =] lemma equivZModThree_symm_two : equivZModThree.symm 2 = -1 := rfl

end SignType

/-- Carrier elements of the spherical monoid algebra $\mathbb{S}[\pm 1](k_+) =
\{-1, 0, 1\} \wedge k_+$ at arity $k \in \mathbb{N}$. -/
inductive SpmElem (k : ℕ) : Type
  /-- Distinguished basepoint $* \in \mathbb{S}[\pm 1](k_+)$. -/
  | zero : SpmElem k
  /-- Positive generator $(+1, i + 1) \in \mathbb{S}[\pm 1](k_+)$ for $i \in \mathrm{Fin}\;k$. -/
  | pos (i : Fin k) : SpmElem k
  /-- Negative generator $(-1, i + 1) \in \mathbb{S}[\pm 1](k_+)$ for $i \in \mathrm{Fin}\;k$. -/
  | neg (i : Fin k) : SpmElem k

namespace SpmElem

/-- Decidable equality on elements of $\mathbb{S}[\pm 1](k_+)$. -/
instance instDecidableEq (k : ℕ) : DecidableEq (SpmElem k)
  | zero, zero => isTrue rfl
  | pos i, pos j => decidable_of_iff (i = j) ⟨congrArg pos, pos.inj⟩
  | neg i, neg j => decidable_of_iff (i = j) ⟨congrArg neg, neg.inj⟩
  | zero, pos _ | zero, neg _ | pos _, zero | pos _, neg _ | neg _, zero | neg _, pos _ =>
    isFalse fun h ↦ nomatch h

/-- Smash constructor $\{-1, 0, 1\} \times k_+ \to \mathbb{S}[\pm 1](k_+)$ collapsing both
basepoints to `SpmElem.zero`. -/
def mkSign {k : ℕ} (c : SignType) (i : Fin (k + 1)) : SpmElem k :=
  Fin.cases zero (fun j ↦ match c with
    | SignType.zero => zero
    | SignType.pos => pos j
    | SignType.neg => neg j) i

/-- `SpmElem.mkSign` with sign $0$ collapses to `SpmElem.zero`. -/
@[simp, grind =] lemma mkSign_zero_left {k : ℕ} (i : Fin (k + 1)) : mkSign 0 i = zero :=
  Fin.cases rfl (fun _ ↦ rfl) i

/-- `SpmElem.mkSign` at basepoint $0 \in k_+$ collapses to `SpmElem.zero`. -/
@[simp, grind =] lemma mkSign_zero_right {k : ℕ} (c : SignType) :
    mkSign c (0 : Fin (k + 1)) = zero := rfl

/-- `SpmElem.mkSign` at sign $1$ and $j + 1$ produces `SpmElem.pos`. -/
@[simp, grind =] lemma mkSign_one_succ {k : ℕ} (j : Fin k) : mkSign 1 j.succ = pos j := rfl

/-- `SpmElem.mkSign` at sign $-1$ and $j + 1$ produces `SpmElem.neg`. -/
@[simp, grind =] lemma mkSign_negOne_succ {k : ℕ} (j : Fin k) : mkSign (-1) j.succ = neg j := rfl

/-- Every element of $\mathbb{S}[\pm 1](k_+)$ is in the image of `SpmElem.mkSign`. -/
lemma exists_mkSign {k : ℕ} (w : SpmElem k) : ∃ (c : SignType) (i : Fin (k + 1)), w = mkSign c i :=
  match w with | zero => ⟨0, 0, rfl⟩ | pos j => ⟨1, j.succ, rfl⟩ | neg j => ⟨-1, j.succ, rfl⟩

/-- Sign-flipping involution on $\mathbb{S}[\pm 1](k_+)$ swapping `SpmElem.pos` and
`SpmElem.neg`. -/
def negMap {k : ℕ} : SpmElem k → SpmElem k | zero => zero | pos i => neg i | neg i => pos i

/-- `SpmElem.negMap` fixes `SpmElem.zero`. -/
@[simp, grind =] lemma negMap_zero {k : ℕ} : negMap (zero : SpmElem k) = zero := rfl

/-- `SpmElem.negMap` sends `SpmElem.pos` to `SpmElem.neg`. -/
@[simp, grind =] lemma negMap_pos {k : ℕ} (i : Fin k) : negMap (pos i) = neg i := rfl

/-- `SpmElem.negMap` sends `SpmElem.neg` to `SpmElem.pos`. -/
@[simp, grind =] lemma negMap_neg {k : ℕ} (i : Fin k) : negMap (neg i) = pos i := rfl

/-- `SpmElem.negMap` is an involution. -/
@[simp, grind =] lemma negMap_negMap {k : ℕ} (x : SpmElem k) : negMap (negMap x) = x := by
  cases x <;> rfl

/-- `SpmElem.negMap` negates the sign argument of `SpmElem.mkSign`. -/
@[simp, grind =] lemma negMap_mkSign {k : ℕ} (c : SignType) (i : Fin (k + 1)) :
    negMap (mkSign c i) = mkSign (-c) i :=
  Fin.cases rfl (fun _ ↦ match c with | .zero => rfl | .pos => rfl | .neg => rfl) i

/-- Functorial action $\mathbb{S}[\pm 1](f) : \mathbb{S}[\pm 1](k_+) \to
\mathbb{S}[\pm 1](\ell_+)$ along $f : k_+ \longrightarrow \ell_+$ in $\Gamma^{\mathrm{op}}$. -/
def map {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) : SpmElem k → SpmElem ℓ
  | zero => zero
  | pos i => mkSign 1 (f i.succ)
  | neg i => mkSign (-1) (f i.succ)

/-- `SpmElem.map` preserves `SpmElem.zero`. -/
@[simp, grind =] lemma map_zero {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) :
    map f zero = zero := rfl

/-- Evaluation of `SpmElem.map` on a positive generator. -/
@[simp, grind =] lemma map_pos {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (i : Fin k) :
    map f (pos i) = mkSign 1 (f i.succ) := rfl

/-- Evaluation of `SpmElem.map` on a negative generator. -/
@[simp, grind =] lemma map_neg {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (i : Fin k) :
    map f (neg i) = mkSign (-1) (f i.succ) := rfl

/-- Compatibility of `SpmElem.map` with `SpmElem.mkSign`. -/
@[simp, grind =] lemma map_mkSign {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (c : SignType) (i : Fin (k + 1)) : map f (mkSign c i) = mkSign c (f i) :=
  Fin.cases (by simp)
    (fun _ ↦ by cases c with | zero => simp | pos => simp | neg => simp) i

/-- `SpmElem.map` along the identity morphism in $\Gamma^{\mathrm{op}}$ is the identity. -/
@[simp, grind =] lemma map_id (k : ℕ) (x : SpmElem k) : map (𝟙 (SegalGammaOp.mk k)) x = x := by
  obtain ⟨c, i, rfl⟩ := exists_mkSign x; simp

/-- `SpmElem.map` preserves composition of morphisms in $\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma map_comp {k ℓ m : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk m) (x : SpmElem k) :
    map (f ≫ g) x = map g (map f x) := by obtain ⟨c, i, rfl⟩ := exists_mkSign x; simp

/-- `SpmElem.negMap` commutes with `SpmElem.map`. -/
@[simp, grind =] lemma negMap_map {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (x : SpmElem k) : negMap (map f x) = map f (negMap x) := by
  obtain ⟨c, i, rfl⟩ := exists_mkSign x; simp

end SpmElem

/-- The spherical monoid $\mathbb{S}$-module $\mathbb{S}[\pm 1] : \Gamma^{\mathrm{op}} \to
\mathsf{Set}_*$ given by $\mathbb{S}[\pm 1](k_+) = \{-1, 0, 1\} \wedge k_+$. -/
@[simps] def spmSModule : SModule.{0} where
  obj k := SpmElem k
  zero _ := SpmElem.zero
  subsingleton_zero := ⟨fun a b ↦ by
    cases a with
    | zero => cases b with | zero => rfl | pos j => exact Fin.elim0 j | neg j => exact Fin.elim0 j
    | pos i => exact Fin.elim0 i
    | neg i => exact Fin.elim0 i⟩
  map f := SpmElem.map f
  map_zero _ := rfl
  map_id := SpmElem.map_id
  map_comp := SpmElem.map_comp

/-- Level-$1$ pointed identification $\mathbb{S}[\pm 1](1_+) \simeq \{-1, 0, 1\}$. -/
@[simps] def spmObjOneEquiv : spmSModule.obj 1 ≃ SignType where
  toFun | SpmElem.zero => 0 | SpmElem.pos _ => 1 | SpmElem.neg _ => -1
  invFun | .zero => .zero | .pos => .pos 0 | .neg => .neg 0
  left_inv x := by
    cases x with
    | zero => rfl
    | pos i => rw [Subsingleton.elim i 0]
    | neg i => rw [Subsingleton.elim i 0]
  right_inv | .zero => rfl | .pos => rfl | .neg => rfl

/-- Canonical unit $\mathbb{S}$-module morphism $\mathbb{S} \longrightarrow \mathbb{S}[\pm 1]$
sending $0 \mapsto *$ and $i + 1 \mapsto (+1, i + 1)$. -/
@[simps! app] def spmUnit : sphereSModule ⟶ spmSModule :=
  SModule.homMk (fun _ i ↦ SpmElem.mkSign 1 i) (fun _ ↦ rfl)
    (fun f i ↦ (SpmElem.map_mkSign f 1 i).symm)

/-- Canonical involutive $\mathbb{S}$-module endomorphism on $\mathbb{S}[\pm 1]$ swapping
positive and negative generators. -/
@[simps! app] def spmNeg : spmSModule ⟶ spmSModule :=
  SModule.homMk (fun _ ↦ SpmElem.negMap) (fun _ ↦ rfl) (fun f x ↦ SpmElem.negMap_map f x)

/-- The sign-reversal endomorphism `spmNeg` on $\mathbb{S}[\pm 1]$ is an involution. -/
@[simp, grind =] lemma spmNeg_comp_spmNeg : spmNeg ≫ spmNeg = 𝟙 spmSModule :=
  SModule.hom_ext fun _ x ↦ SpmElem.negMap_negMap x

end SignedMonoid

section SpmModules

open CategoryTheory

universe v u

/-- An $\mathbb{S}[\pm 1]$-module: an $\mathbb{S}$-module $M$ equipped with an involutive
$\mathbb{S}$-module endomorphism representing multiplication by $-1 \in \{-1, 0, 1\}$. -/
structure SpmModule : Type (u + 1) extends SModule.{u} where
  /-- Involutive negation endomorphism $-1 : M \longrightarrow M$. -/
  neg : toSModule ⟶ toSModule
  /-- The negation endomorphism is an involution: $(-1) \circ (-1) = \mathrm{id}_M$. -/
  neg_comp_neg : neg ≫ neg = 𝟙 toSModule

namespace SpmModule

attribute [simp, grind =] SpmModule.neg_comp_neg
/-- Pointwise involutivity of `SpmModule.neg` at every arity $k$. -/
@[simp, grind =] lemma neg_app_neg_app (M : SpmModule.{u}) (k : ℕ) (x : M.obj k) :
    M.neg.app k (M.neg.app k x) = x :=
  congrArg (fun φ : M.toSModule ⟶ M.toSModule ↦ φ.app k x) M.neg_comp_neg

/-- Pointed action of `SignType` ($\{-1, 0, 1\}$) by endomorphisms of an
$\mathbb{S}[\pm 1]$-module $M$. -/
def smul (M : SpmModule.{u}) : SignType → (M.toSModule ⟶ M.toSModule)
  | SignType.zero => SModule.zeroHom M.toSModule M.toSModule
  | SignType.pos => 𝟙 M.toSModule
  | SignType.neg => M.neg

/-- `SpmModule.smul` at $0$ is the zero endomorphism. -/
@[simp, grind =] lemma smul_zero (M : SpmModule.{u}) :
    M.smul 0 = SModule.zeroHom M.toSModule M.toSModule := rfl

/-- `SpmModule.smul` at $1$ is the identity endomorphism. -/
@[simp, grind =] lemma smul_one (M : SpmModule.{u}) : M.smul 1 = 𝟙 M.toSModule := rfl

/-- `SpmModule.smul` at $-1$ is the negation endomorphism `SpmModule.neg`. -/
@[simp, grind =] lemma smul_negOne (M : SpmModule.{u}) : M.smul (-1) = M.neg := rfl

/-- Compatibility of `SpmModule.smul` with multiplication in `SignType`. -/
@[simp, grind =] lemma smul_mul (M : SpmModule.{u}) (c₁ c₂ : SignType) :
    M.smul (c₁ * c₂) = M.smul c₂ ≫ M.smul c₁ := by
  cases c₁ with
  | zero => cases c₂ with | zero => simp | pos => simp | neg => simp
  | pos => cases c₂ with | zero => simp | pos => simp | neg => simp
  | neg => cases c₂ with | zero => simp | pos => simp | neg => simp

/-- Smash-product action $\mathbb{S}[\pm 1](k_+) \times M(\ell_+) \to M((k \cdot \ell)_+)$
induced by `SpmModule.smul` and coordinate inclusions. -/
def smashAct (M : SpmModule.{u}) {k ℓ : ℕ} (w : SpmElem k) (x : M.obj ℓ) : M.obj (k * ℓ) :=
  match w with
  | SpmElem.zero => M.zero (k * ℓ)
  | SpmElem.pos i =>
    M.map ((SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv ≫
      SegalGammaOp.smashMap (SegalGammaOp.coordIncl k i) (𝟙 (SegalGammaOp.mk ℓ))) x
  | SpmElem.neg i =>
    M.map ((SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv ≫
      SegalGammaOp.smashMap (SegalGammaOp.coordIncl k i) (𝟙 (SegalGammaOp.mk ℓ))) (M.neg.app ℓ x)

/-- Evaluation of `SpmModule.smashAct` on a positive generator `SpmElem.pos`. -/
@[simp, grind =] lemma smashAct_pos (M : SpmModule.{u}) {k ℓ : ℕ} (i : Fin k) (x : M.obj ℓ) :
    M.smashAct (SpmElem.pos i) x =
      M.map ((SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv ≫
        SegalGammaOp.smashMap (SegalGammaOp.coordIncl k i) (𝟙 (SegalGammaOp.mk ℓ))) x := rfl

/-- Evaluation of `SpmModule.smashAct` on a negative generator `SpmElem.neg`. -/
@[simp, grind =] lemma smashAct_neg (M : SpmModule.{u}) {k ℓ : ℕ} (i : Fin k) (x : M.obj ℓ) :
    M.smashAct (SpmElem.neg i) x =
      M.map ((SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv ≫
        SegalGammaOp.smashMap (SegalGammaOp.coordIncl k i) (𝟙 (SegalGammaOp.mk ℓ)))
        (M.neg.app ℓ x) := rfl

/-- Left basepoint absorption for `SpmModule.smashAct`. -/
@[simp, grind =] lemma smashAct_zero_left (M : SpmModule.{u}) {k ℓ : ℕ} (x : M.obj ℓ) :
    M.smashAct (SpmElem.zero : SpmElem k) x = M.zero (k * ℓ) := rfl

/-- Right basepoint absorption for `SpmModule.smashAct`. -/
@[simp, grind =] lemma smashAct_zero_right (M : SpmModule.{u}) {k ℓ : ℕ} (w : SpmElem k) :
    M.smashAct w (M.zero ℓ) = M.zero (k * ℓ) := by cases w <;> simp

/-- Unified evaluation of `SpmModule.smashAct` on elements constructed via `SpmElem.mkSign`. -/
lemma smashAct_mkSign (M : SpmModule.{u}) {k ℓ : ℕ} (c : SignType) (i : Fin (k + 1))
    (x : M.obj ℓ) :
    M.smashAct (SpmElem.mkSign c i) x =
      M.map ((SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv ≫
        SegalGammaOp.smashMap (SegalGammaOp.elemMap i) (𝟙 (SegalGammaOp.mk ℓ)))
          ((M.smul c).app ℓ x) :=
  Fin.cases (by simp)
    (fun _ ↦ by
      cases c with
      | zero => simp
      | pos => simp [SegalGammaOp.coordIncl_eq_elemMap]
      | neg => simp [SegalGammaOp.coordIncl_eq_elemMap]) i

/-- Bifunctorial naturality of `SpmModule.smashAct` with respect to `SegalGammaOp.smashMap`. -/
theorem smashAct_naturality (M : SpmModule.{u}) {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) (g : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
    (w : SpmElem k₁) (x : M.obj ℓ₁) :
    M.map (SegalGammaOp.smashMap f g) (M.smashAct w x) =
      M.smashAct (SpmElem.map f w) (M.map g x) := by
  obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
  rw [SpmElem.map_mkSign, M.smashAct_mkSign, M.smashAct_mkSign, ← M.map_comp,
    SModule.naturality (M.smul c) g x, ← M.map_comp]
  congr 1
  calc
    (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₁)).inv ≫
        SegalGammaOp.smashMap (SegalGammaOp.elemMap i) (𝟙 (SegalGammaOp.mk ℓ₁)) ≫
          SegalGammaOp.smashMap f g
      = (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₁)).inv ≫
          SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk 1)) g ≫
            SegalGammaOp.smashMap (SegalGammaOp.elemMap (f i)) (𝟙 (SegalGammaOp.mk ℓ₂)) := by
        rw [← SegalGammaOp.smashMap_comp, ← SegalGammaOp.smashMap_comp, Category.id_comp,
          Category.comp_id, Category.id_comp, SegalGammaOp.elemMap_comp]
    _ = g ≫ (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₂)).inv ≫
          SegalGammaOp.smashMap (SegalGammaOp.elemMap (f i)) (𝟙 (SegalGammaOp.mk ℓ₂)) := by
        rw [← Category.assoc, SegalGammaOp.smashLeftUnitor_inv_naturality g, Category.assoc]

/-- Morphisms $\phi : M \longrightarrow N$ of $\mathbb{S}[\pm 1]$-modules: morphisms of underlying
$\mathbb{S}$-modules commuting with the negation involution. -/
@[ext] structure Hom (M N : SpmModule.{u}) : Type u where
  /-- Underlying morphism of $\mathbb{S}$-modules. -/
  toHom : M.toSModule ⟶ N.toSModule
  /-- Equivariance with respect to the negation involution $-1$. -/
  map_neg' : M.neg ≫ toHom = toHom ≫ N.neg

/-- Category structure on $\mathbb{S}[\pm 1]$-modules. -/
instance instLargeCategory : LargeCategory SpmModule.{u} where
  Hom := Hom
  id M := ⟨𝟙 M.toSModule, by simp⟩
  comp φ ψ := ⟨φ.toHom ≫ ψ.toHom, by
    rw [← Category.assoc, φ.map_neg', Category.assoc, ψ.map_neg', Category.assoc]⟩

/-- Construct a morphism $M \longrightarrow N$ of $\mathbb{S}[\pm 1]$-modules from an
$\mathbb{S}$-module morphism commuting with negation at every level. -/
def homMk {M N : SpmModule.{u}} (toHom : M.toSModule ⟶ N.toSModule)
    (map_neg : ∀ (k : ℕ) (x : M.obj k),
      toHom.app k (M.neg.app k x) = N.neg.app k (toHom.app k x)) : M ⟶ N :=
  ⟨toHom, SModule.hom_ext map_neg⟩

/-- Extensionality for $\mathbb{S}[\pm 1]$-module morphisms by levelwise evaluation. -/
@[ext] lemma hom_ext {M N : SpmModule.{u}} {φ ψ : M ⟶ N}
    (h : ∀ (k : ℕ) (x : M.obj k), φ.toHom.app k x = ψ.toHom.app k x) : φ = ψ :=
  Hom.ext (SModule.hom_ext h)

/-- Underlying $\mathbb{S}$-module morphism of `SpmModule.homMk`. -/
@[simp, grind =] lemma homMk_toHom {M N : SpmModule.{u}} (toHom : M.toSModule ⟶ N.toSModule)
    (map_neg : ∀ (k : ℕ) (x : M.obj k),
      toHom.app k (M.neg.app k x) = N.neg.app k (toHom.app k x)) :
    (homMk toHom map_neg).toHom = toHom := rfl

/-- Every $\mathbb{S}[\pm 1]$-module morphism commutes with negation at every arity. -/
@[simp, grind =] lemma map_neg {M N : SpmModule.{u}} (φ : M ⟶ N) (k : ℕ) (x : M.obj k) :
    φ.toHom.app k (M.neg.app k x) = N.neg.app k (φ.toHom.app k x) :=
  congrArg (fun η : M.toSModule ⟶ N.toSModule ↦ η.app k x) φ.map_neg'

/-- Morphisms of $\mathbb{S}[\pm 1]$-modules intertwine `SpmModule.smul` actions. -/
@[simp, grind =] lemma map_smul {M N : SpmModule.{u}} (φ : M ⟶ N) (c : SignType) (k : ℕ)
    (x : M.obj k) : φ.toHom.app k ((M.smul c).app k x) = (N.smul c).app k (φ.toHom.app k x) := by
  cases c with | zero => simp | pos => simp | neg => simp

/-- Underlying $\mathbb{S}$-module morphism of the identity in `SpmModule`. -/
@[simp, grind =] lemma id_toHom (M : SpmModule.{u}) : (𝟙 M : M ⟶ M).toHom = 𝟙 M.toSModule := rfl

/-- Underlying $\mathbb{S}$-module morphism of a composite in `SpmModule`. -/
@[simp, grind =] lemma comp_toHom {M N P : SpmModule.{u}} (φ : M ⟶ N) (ψ : N ⟶ P) :
    (φ ≫ ψ).toHom = φ.toHom ≫ ψ.toHom := rfl

/-- Faithful forgetful functor from $\mathbb{S}[\pm 1]$-modules to $\mathbb{S}$-modules. -/
@[simps] def forgetToSModule : SpmModule.{u} ⥤ SModule.{u} where
  obj M := M.toSModule
  map φ := φ.toHom

/-- Faithfulness of `SpmModule.forgetToSModule`. -/
instance instFaithfulForgetToSModule : forgetToSModule.{u}.Faithful where
  map_injective h := Hom.ext h

/-- Zero $\mathbb{S}[\pm 1]$-module with singleton carrier at every arity. -/
@[simps!] def zeroObj : SpmModule.{u} where
  toSModule := SModule.zeroObj
  neg := 𝟙 SModule.zeroObj
  neg_comp_neg := Category.id_comp _

/-- Zero morphism $M \longrightarrow N$ of $\mathbb{S}[\pm 1]$-modules. -/
@[simps! toHom] def zeroHom (M N : SpmModule.{u}) : M ⟶ N :=
  homMk (SModule.zeroHom M.toSModule N.toSModule) (fun _ _ ↦ by simp)

/-- `SpmModule.zeroObj` is a zero object in `SpmModule`. -/
theorem isZero_zeroObj : Limits.IsZero (SpmModule.zeroObj.{u}) where
  unique_to N := ⟨⟨⟨zeroHom zeroObj N⟩, fun φ ↦ hom_ext fun k ⟨⟩ ↦ SModule.app_zero φ.toHom k⟩⟩
  unique_from M := ⟨⟨⟨zeroHom M zeroObj⟩, fun _ ↦ hom_ext fun _ _ ↦ rfl⟩⟩

/-- The category of $\mathbb{S}[\pm 1]$-modules has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject SpmModule.{u} := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

/-- Binary product $M \times N$ of $\mathbb{S}[\pm 1]$-modules with componentwise negation. -/
@[simps! toSModule] def prod (M N : SpmModule.{u}) : SpmModule.{u} where
  toSModule := M.toSModule.prod N.toSModule
  neg := SModule.prodLift (SModule.fst M.toSModule N.toSModule ≫ M.neg)
    (SModule.snd M.toSModule N.toSModule ≫ N.neg)
  neg_comp_neg := SModule.hom_ext fun k p ↦ Prod.ext (M.neg_app_neg_app k p.1)
    (N.neg_app_neg_app k p.2)

/-- Negation in a binary product of $\mathbb{S}[\pm 1]$-modules acts componentwise. -/
@[simp, grind =] lemma prod_neg_app (M N : SpmModule.{u}) (k : ℕ) (p : M.obj k × N.obj k) :
    (prod M N).neg.app k p = (M.neg.app k p.1, N.neg.app k p.2) := rfl

/-- First projection $M \times N \longrightarrow M$ of $\mathbb{S}[\pm 1]$-modules. -/
@[simps! toHom] def fst (M N : SpmModule.{u}) : prod M N ⟶ M :=
  homMk (SModule.fst M.toSModule N.toSModule) (fun _ _ ↦ rfl)

/-- Second projection $M \times N \longrightarrow N$ of $\mathbb{S}[\pm 1]$-modules. -/
@[simps! toHom] def snd (M N : SpmModule.{u}) : prod M N ⟶ N :=
  homMk (SModule.snd M.toSModule N.toSModule) (fun _ _ ↦ rfl)

/-- Universal lift $\langle \phi, \psi \rangle : P \longrightarrow M \times N$ of
$\mathbb{S}[\pm 1]$-module morphisms. -/
@[simps! toHom] def prodLift {P M N : SpmModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) : P ⟶ prod M N :=
  homMk (SModule.prodLift φ.toHom ψ.toHom) (fun k x ↦ Prod.ext (map_neg φ k x) (map_neg ψ k x))

/-- Postcomposing `SpmModule.prodLift` with `SpmModule.fst` recovers the first factor. -/
@[simp, grind =] lemma prodLift_fst {P M N : SpmModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) :
    prodLift φ ψ ≫ fst M N = φ := hom_ext fun _ _ ↦ rfl

/-- Postcomposing `SpmModule.prodLift` with `SpmModule.snd` recovers the second factor. -/
@[simp, grind =] lemma prodLift_snd {P M N : SpmModule.{u}} (φ : P ⟶ M) (ψ : P ⟶ N) :
    prodLift φ ψ ≫ snd M N = ψ := hom_ext fun _ _ ↦ rfl

/-- Universal property bijection $\mathrm{Hom}_{\mathbb{S}[\pm 1]}(P, M \times N) \simeq
\mathrm{Hom}_{\mathbb{S}[\pm 1]}(P, M) \times \mathrm{Hom}_{\mathbb{S}[\pm 1]}(P, N)$. -/
@[simps] def prodHomEquiv (P M N : SpmModule.{u}) : (P ⟶ prod M N) ≃ (P ⟶ M) × (P ⟶ N) where
  toFun η := (η ≫ fst M N, η ≫ snd M N)
  invFun fg := prodLift fg.1 fg.2
  left_inv _ := hom_ext fun _ _ ↦ Prod.ext rfl rfl
  right_inv fg := Prod.ext (prodLift_fst fg.1 fg.2) (prodLift_snd fg.1 fg.2)

/-- Internal hom $\underline{\mathrm{Hom}}_{\mathbb{S}}(M, N)$ upgraded to an
$\mathbb{S}[\pm 1]$-module when the target $N$ is an $\mathbb{S}[\pm 1]$-module. -/
@[simps! toSModule] def internalHom (M : SModule.{u}) (N : SpmModule.{u}) : SpmModule.{u} where
  toSModule := M.internalHom N.toSModule
  neg := SModule.internalHomMap (𝟙 M) N.neg
  neg_comp_neg := SModule.hom_ext fun k (φ : M ⟶ N.toSModule.shift k) ↦
    SModule.hom_ext fun ℓ x ↦ N.neg_app_neg_app (k * ℓ) (φ.app ℓ x)

/-- Negation on `SpmModule.internalHom` acts by postcomposition with shifted negation. -/
@[simp, grind =] lemma internalHom_neg_app (M : SModule.{u}) (N : SpmModule.{u}) (k : ℕ)
    (φ : (internalHom M N).obj k) :
    (internalHom M N).neg.app k φ =
      (φ : M ⟶ N.toSModule.shift k) ≫ SModule.Hom.shift N.neg k :=
  Category.id_comp ((φ : M ⟶ N.toSModule.shift k) ≫ SModule.Hom.shift N.neg k)

end SpmModule

/-- The spherical monoid algebra $\mathbb{S}[\pm 1]$ viewed as an $\mathbb{S}[\pm 1]$-module over
itself via `spmNeg`. -/
@[simps!] def spmSpmModule : SpmModule.{0} where
  toSModule := spmSModule
  neg := spmNeg
  neg_comp_neg := spmNeg_comp_spmNeg

/-- A sub-$\mathbb{S}[\pm 1]$-module of $M$: a sub-$\mathbb{S}$-module $S \subseteq M$ closed under
the negation involution at every arity. -/
@[ext] structure SubSpmModule (M : SpmModule.{u}) : Type u extends SubSModule M.toSModule where
  /-- Closure of $S(k_+)$ under `SpmModule.neg` for every $k \in \mathbb{N}$. -/
  neg_mem' : ∀ {k : ℕ} {x : M.obj k}, x ∈ carrier k → M.neg.app k x ∈ carrier k

namespace SubSpmModule

variable {M N : SpmModule.{u}}

/-- Every sub-$\mathbb{S}[\pm 1]$-module is closed under `SpmModule.neg`. -/
lemma neg_mem (S : SubSpmModule M) {k : ℕ} {x : M.obj k} (hx : x ∈ S.carrier k) :
    M.neg.app k x ∈ S.carrier k := S.neg_mem' hx

/-- Closure of a sub-$\mathbb{S}[\pm 1]$-module under `SignType` endomorphisms. -/
theorem smul_mem (S : SubSpmModule M) (c : SignType) {k : ℕ} {x : M.obj k}
    (hx : x ∈ S.carrier k) : (M.smul c).app k x ∈ S.carrier k := by
  cases c with | zero => exact S.zero_mem k | pos => exact hx | neg => exact S.neg_mem hx

/-- Partial order on sub-$\mathbb{S}[\pm 1]$-modules by levelwise subset inclusion. -/
instance instPartialOrder : PartialOrder (SubSpmModule M) where
  le S₁ S₂ := S₁.toSubSModule ≤ S₂.toSubSModule
  le_refl _ _ _ hx := hx
  le_trans _ _ _ h₁₂ h₂₃ k _ hx := h₂₃ k (h₁₂ k hx)
  le_antisymm _ _ h₁₂ h₂₁ := SubSpmModule.ext (funext fun k ↦ Set.Subset.antisymm (h₁₂ k) (h₂₁ k))

/-- Characterization of inclusion of sub-$\mathbb{S}[\pm 1]$-modules by levelwise subsets. -/
@[simp, grind =] lemma le_iff {S₁ S₂ : SubSpmModule M} :
    S₁ ≤ S₂ ↔ ∀ k : ℕ, S₁.carrier k ⊆ S₂.carrier k := Iff.rfl

/-- Top sub-$\mathbb{S}[\pm 1]$-module containing all elements of $M$ at every level. -/
@[simps!] def topSub (M : SpmModule.{u}) : SubSpmModule M where
  toSubSModule := SubSModule.topSub M.toSModule
  neg_mem' _ := trivial

/-- Bottom (zero) sub-$\mathbb{S}[\pm 1]$-module containing only the basepoint at every level. -/
@[simps!] def botSub (M : SpmModule.{u}) : SubSpmModule M where
  toSubSModule := SubSModule.botSub M.toSModule
  neg_mem' hx := by
    rw [SubSModule.botSub_carrier, Set.mem_singleton_iff] at hx ⊢
    rw [hx, SModule.app_zero]

/-- Underlying $\mathbb{S}[\pm 1]$-module structure on $S \subseteq M$. -/
@[simps! toSModule] def toSpmModule (S : SubSpmModule M) : SpmModule.{u} where
  toSModule := S.toSubSModule.toSModule
  neg := SModule.homMk (fun _ x ↦ ⟨M.neg.app _ x.val, S.neg_mem x.property⟩)
    (fun k ↦ Subtype.ext (SModule.app_zero M.neg k))
    (fun f x ↦ Subtype.ext (SModule.naturality M.neg f x.val))
  neg_comp_neg := SModule.hom_ext fun k x ↦ Subtype.ext (M.neg_app_neg_app k x.val)

/-- Underlying value of negation in `SubSpmModule.toSpmModule`. -/
@[simp, grind =] lemma toSpmModule_neg_coe (S : SubSpmModule M) (k : ℕ) (x : S.toSpmModule.obj k) :
    (S.toSpmModule.neg.app k x).val = M.neg.app k x.val := rfl

/-- Canonical inclusion morphism $S \hookrightarrow M$ of $\mathbb{S}[\pm 1]$-modules. -/
@[simps! toHom] def subtype (S : SubSpmModule M) : S.toSpmModule ⟶ M :=
  SpmModule.homMk S.toSubSModule.subtype (fun _ _ ↦ rfl)

/-- Inclusion morphism $S_1 \longrightarrow S_2$ associated to $S_1 \le S_2$. -/
@[simps! toHom] def inclusion {S₁ S₂ : SubSpmModule M} (h : S₁ ≤ S₂) :
    S₁.toSpmModule ⟶ S₂.toSpmModule :=
  SpmModule.homMk (SubSModule.inclusion h) (fun _ _ ↦ rfl)

/-- Canonical inclusion $S \hookrightarrow M$ is a monomorphism of $\mathbb{S}[\pm 1]$-modules. -/
instance instMonoSubtype (S : SubSpmModule M) : Mono S.subtype :=
  ⟨fun _ _ h ↦ SpmModule.hom_ext fun k x ↦ Subtype.ext (congrArg (fun η ↦ η.toHom.app k x) h)⟩

/-- Inclusion $S_1 \hookrightarrow S_2$ ($S_1 \le S_2$) is a monomorphism of
$\mathbb{S}[\pm 1]$-modules. -/
instance instMonoInclusion {S₁ S₂ : SubSpmModule M} (h : S₁ ≤ S₂) : Mono (inclusion h) :=
  ⟨fun _ _ heq ↦ SpmModule.hom_ext fun k x ↦
    Subtype.ext (congrArg (fun η ↦ (η.toHom.app k x).val) heq)⟩

/-- Preimage sub-$\mathbb{S}[\pm 1]$-module $\phi^{-1}(T) \subseteq M$ along $\phi$. -/
def comap (φ : M ⟶ N) (T : SubSpmModule N) : SubSpmModule M where
  toSubSModule := T.toSubSModule.comap φ.toHom
  neg_mem' {k x} hx := by
    change φ.toHom.app k (M.neg.app k x) ∈ T.carrier k
    rw [SpmModule.map_neg]; exact T.neg_mem hx

/-- Membership criterion for `SubSpmModule.comap`. -/
@[simp, grind =] lemma mem_comap_iff (φ : M ⟶ N) (T : SubSpmModule N) {k : ℕ} {x : M.obj k} :
    x ∈ (T.comap φ).carrier k ↔ φ.toHom.app k x ∈ T.carrier k := Iff.rfl

/-- Image sub-$\mathbb{S}[\pm 1]$-module $\phi(S) \subseteq N$ along $\phi$. -/
def map (φ : M ⟶ N) (S : SubSpmModule M) : SubSpmModule N where
  toSubSModule := S.toSubSModule.map φ.toHom
  neg_mem' := by
    rintro k _ ⟨x, hx, rfl⟩; exact ⟨M.neg.app k x, S.neg_mem hx, SpmModule.map_neg φ k x⟩

/-- Membership criterion for `SubSpmModule.map`. -/
@[simp, grind =] lemma mem_map_iff (φ : M ⟶ N) (S : SubSpmModule M) {k : ℕ} {y : N.obj k} :
    y ∈ (S.map φ).carrier k ↔ ∃ x ∈ S.carrier k, φ.toHom.app k x = y := Iff.rfl

/-- Cartesian product $S_1 \times S_2 \subseteq M \times N$ of sub-$\mathbb{S}[\pm 1]$-modules. -/
def prod (S₁ : SubSpmModule M) (S₂ : SubSpmModule N) : SubSpmModule (M.prod N) where
  toSubSModule := S₁.toSubSModule.prod S₂.toSubSModule
  neg_mem' hp := ⟨S₁.neg_mem hp.1, S₂.neg_mem hp.2⟩

/-- Membership criterion for `SubSpmModule.prod`. -/
@[simp, grind =] lemma mem_prod_iff (S₁ : SubSpmModule M) (S₂ : SubSpmModule N) {k : ℕ}
    {p : M.obj k × N.obj k} :
    p ∈ (S₁.prod S₂).carrier k ↔ p.1 ∈ S₁.carrier k ∧ p.2 ∈ S₂.carrier k := Iff.rfl

/-- On $\mathbb{S}[\pm 1]$, the bottom sub-$\mathbb{S}[\pm 1]$-module
$\bot \subseteq \mathbb{S}[\pm 1]$ contains $* \in \mathbb{S}[\pm 1](1_+)$ and excludes
$(+1, 1) \in \mathbb{S}[\pm 1](1_+)$. -/
theorem zero_mem_and_pos_notMem_botSub_spmSpmModule :
    SpmElem.zero ∈ (botSub spmSpmModule).carrier 1 ∧
      SpmElem.pos 0 ∉ (botSub spmSpmModule).carrier 1 :=
  ⟨(botSub spmSpmModule).zero_mem 1, fun h ↦ by
    change SpmElem.pos 0 ∈ ({SpmElem.zero} : Set (SpmElem 1)) at h
    rw [Set.mem_singleton_iff] at h; cases h⟩

/-- Non-vacuity and non-tautology witness for `SubSpmModule` on `spmSpmModule`. -/
theorem exists_proper_subSpmModule :
    ∃ (S : SubSpmModule spmSpmModule) (x y : spmSpmModule.obj 1),
      x ∈ S.carrier 1 ∧ y ∉ S.carrier 1 :=
  ⟨botSub spmSpmModule, SpmElem.zero, SpmElem.pos 0, zero_mem_and_pos_notMem_botSub_spmSpmModule⟩

end SubSpmModule

namespace SpmModule.Hom

variable {M N : SpmModule.{u}}

/-- Kernel sub-$\mathbb{S}[\pm 1]$-module $\ker(\phi) \subseteq M$ of $\phi$. -/
def ker (φ : M ⟶ N) : SubSpmModule M := (SubSpmModule.botSub N).comap φ

/-- Definitional unfolding of `SpmModule.Hom.ker`. -/
lemma ker_def (φ : M ⟶ N) : ker φ = (SubSpmModule.botSub N).comap φ := rfl

/-- Pointwise membership characterization of `SpmModule.Hom.ker`. -/
@[simp, grind =] lemma mem_ker_iff (φ : M ⟶ N) {k : ℕ} {x : M.obj k} :
    x ∈ (ker φ).carrier k ↔ φ.toHom.app k x = N.zero k := Iff.rfl

/-- Image (range) sub-$\mathbb{S}[\pm 1]$-module $\mathrm{im}(\phi) \subseteq N$ of $\phi$. -/
def range (φ : M ⟶ N) : SubSpmModule N := (SubSpmModule.topSub M).map φ

/-- Definitional unfolding of `SpmModule.Hom.range`. -/
lemma range_def (φ : M ⟶ N) : range φ = (SubSpmModule.topSub M).map φ := rfl

/-- Pointwise membership characterization of `SpmModule.Hom.range`. -/
@[simp, grind =] lemma mem_range_iff (φ : M ⟶ N) {k : ℕ} {y : N.obj k} :
    y ∈ (range φ).carrier k ↔ ∃ x : M.obj k, φ.toHom.app k x = y :=
  ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, trivial, hx⟩⟩

end SpmModule.Hom

/-- Functoriality of `GammaObj.shift` along a morphism $\theta : G_1 \longrightarrow G_2$ in
$\Gamma\mathcal{C}$. -/
def GammaObj.shiftHom {C : Type u} [Category.{v} C] {G₁ G₂ : GammaObj C}
    (θ : G₁ ⟶ G₂) (k : ℕ) : G₁.shift k ⟶ G₂.shift k :=
  Functor.whiskerLeft (SegalGammaOp.smashLeft (SegalGammaOp.mk k)) θ

/-- Componentwise evaluation of `GammaObj.shiftHom`. -/
@[simp, grind =] lemma GammaObj.shiftHom_app {C : Type u} [Category.{v} C] {G₁ G₂ : GammaObj C}
    (θ : G₁ ⟶ G₂) (k : ℕ) (X : SegalGammaOp) :
    (GammaObj.shiftHom θ k).app X = θ.app (SegalGammaOp.smash (SegalGammaOp.mk k) X) := rfl

/-- `GammaObj.shiftHom` sends the identity morphism to the identity on the shifted object. -/
@[simp, grind =] lemma GammaObj.shiftHom_id {C : Type u} [Category.{v} C] (G : GammaObj C)
    (k : ℕ) : GammaObj.shiftHom (𝟙 G) k = 𝟙 (G.shift k) := GammaObj.hom_ext fun _ ↦ rfl

/-- `GammaObj.shiftHom` preserves composition of morphisms in $\Gamma\mathcal{C}$. -/
@[simp, grind =] lemma GammaObj.shiftHom_comp {C : Type u} [Category.{v} C] {G₁ G₂ G₃ : GammaObj C}
    (θ₁ : G₁ ⟶ G₂) (θ₂ : G₂ ⟶ G₃) (k : ℕ) :
    GammaObj.shiftHom (θ₁ ≫ θ₂) k = GammaObj.shiftHom θ₁ k ≫ GammaObj.shiftHom θ₂ k :=
  GammaObj.hom_ext fun _ ↦ rfl

/-- Natural $\mathbb{S}[\pm 1]$-module enrichment
$\underline{\mathrm{Hom}}_{\Gamma\mathcal{C}}(F, G)$ induced by an involutive endomorphism
$\nu : G \longrightarrow G$ ($\nu \circ \nu = \mathrm{id}_G$) in $\Gamma\mathcal{C}$. -/
noncomputable def gammaInternalHomSpm {C : Type u} [Category.{v} C]
    (F G : GammaObj C) (ν : G ⟶ G) (hν : ν ≫ ν = 𝟙 G) : SpmModule.{v} where
  toSModule := gammaInternalHom F G
  neg := SModule.homMk (fun k η ↦ η ≫ GammaObj.shiftHom ν k)
    (fun _ ↦ GammaObj.zeroHom_comp _)
    (fun {k₁ k₂} f (η : F ⟶ G.shift k₁) ↦ GammaObj.hom_ext fun X ↦ by
      change ((η ≫ G.shiftMap f) ≫ GammaObj.shiftHom ν k₂).app X =
        ((η ≫ GammaObj.shiftHom ν k₁) ≫ G.shiftMap f).app X
      simp only [GammaObj.comp_app, GammaObj.shiftHom_app, GammaObj.shiftMap_app, Category.assoc]
      congr 1; exact ν.naturality ((SegalGammaOp.smashLeftNatTrans f).app X))
  neg_comp_neg := SModule.hom_ext fun k (η : F ⟶ G.shift k) ↦ by
    change (η ≫ GammaObj.shiftHom ν k) ≫ GammaObj.shiftHom ν k = η
    rw [Category.assoc, ← GammaObj.shiftHom_comp, hν, GammaObj.shiftHom_id, Category.comp_id]

/-- Underlying $\mathbb{S}$-module of `gammaInternalHomSpm` is `gammaInternalHom`. -/
@[simp, grind =] lemma gammaInternalHomSpm_toSModule {C : Type u} [Category.{v} C]
    (F G : GammaObj C) (ν : G ⟶ G) (hν : ν ≫ ν = 𝟙 G) :
    (gammaInternalHomSpm F G ν hν).toSModule = gammaInternalHom F G := rfl

/-- Levelwise negation on `gammaInternalHomSpm` acts by postcomposition with shifted $\nu$. -/
@[simp, grind =] lemma gammaInternalHomSpm_neg_app {C : Type u} [Category.{v} C]
    (F G : GammaObj C) (ν : G ⟶ G) (hν : ν ≫ ν = 𝟙 G) (k : ℕ)
    (η : (gammaInternalHomSpm F G ν hν).obj k) :
    (gammaInternalHomSpm F G ν hν).neg.app k η =
      (η : F ⟶ G.shift k) ≫ GammaObj.shiftHom ν k := rfl

end SpmModules
