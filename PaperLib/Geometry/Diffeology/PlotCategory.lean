module

public import PaperLib.Geometry.Diffeology.VectorSpace
public import PaperLib.Geometry.Diffeology.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Category.Cat.Limit

/-!
# The Site `Cart`, Plot Categories `PlotCat X`, and Smooth Direct Sum Characterizations

Formalizes the site `Cart` of open subsets of Euclidean spaces, the plot category `PlotCat X`,
the equalizer plot category `EqualizerPlotCat V V₁ V₂`, and the Remark 3.5 smooth direct sum
characterization:

1. **The site `Cart`**: small concrete category of `(dim : ℕ, opens : Opens 𝔼^{dim})` with
   `DSmoothMap` morphisms, equivalent to `ContDiffOn ℝ ∞` (`Cart.homEquivContDiffOn`).
2. **The category `PlotCat X`**: concrete category of open-domain plots `(dom, map)` with
   `plotDomainFunctor X : PlotCat X ⥤ Cart` and postcomposition `PlotCat.postcomp`.
3. **The equalizer plot category `EqualizerPlotCat V V₁ V₂`**: compatible plot pairs into
   `V₁, V₂ ≤ V`, proved to be the equalizer (`isLimitEqualizerFork`, `isoEqualizer`) and
   pullback (`isPullback`, `isoPullback`) over `Cart` in `Cat`.
4. **Smooth direct sum equivalence (`addPlotFunctor_isCatIso_iff`)**: `addPlotFunctor V V₁ V₂` is
   an isomorphism of categories iff `V₁, V₂` are complementary with smooth projections, iff
   addition induces a `DSmoothLinearEquiv (V₁ × V₂) V`, holding automatically on fine spaces.
5. **Nontrivial witnesses**: splitting on `ℝ × ℝ`, non-splitting diffeology on `ℝ × ℝ` whose
   coordinate subspaces are linearly diffeomorphic to `ℝ`, and `PlotCat (ℝ ⊕ ℝ)`.

## Main declarations

* `Diffeology.Cart`, `Diffeology.Cart.Hom`, `Diffeology.Cart.dSmooth_iff_contDiffOn`,
  `Diffeology.Cart.homEquivContDiffOn`, `Diffeology.PlotCat`, `Diffeology.PlotCat.Hom`,
  `Diffeology.plotDomainFunctor`, `Diffeology.PlotCat.postcomp`.
* `Diffeology.EqualizerPlotCat`, `Diffeology.EqualizerPlotCat.Hom`,
  `Diffeology.EqualizerPlotCat.equalizerFork`, `Diffeology.EqualizerPlotCat.isLimitEqualizerFork`,
  `Diffeology.EqualizerPlotCat.isPullback`, `Diffeology.EqualizerPlotCat.isoEqualizer`,
  `Diffeology.EqualizerPlotCat.isoPullback`.
* `Diffeology.addPlotFunctor`, `Diffeology.dSmoothLinearEquivOfIsCompl`,
  `Diffeology.addPlotFunctor_isCatIso_iff`,
  `Diffeology.addPlotFunctor_isCatIso_iff_dSmoothLinearEquiv`,
  `Diffeology.addPlotFunctor_isCatIso_of_isFine`.
* `Diffeology.exists_isCatIso_addPlotFunctor_prod_real`,
  `Diffeology.exists_nonSplitting_diffeology_prod_real`,
  `Diffeology.plotCat_sum_factorization`, `Diffeology.isEmpty_hom_plotCat_sum_inl_inr`.

## References

* Ekaterina Pervova, *Finite-dimensional diffeological vector spaces being and not being
  coproducts*, arXiv:2212.02297 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set TauCeti.Diffeology
open scoped ContDiff Topology

namespace Diffeology


/-! ### 1. The site `Cart` of open subsets of Cartesian spaces -/

/-- An object of `Cart`: dimension `dim : ℕ` and open subset `opens ⊆ 𝔼^{dim}`. -/
@[ext] structure Cart : Type where
  /-- Dimension of the ambient Euclidean space. -/
  dim : ℕ
  /-- Open subset of `EuclideanSpace ℝ (Fin dim)`. -/
  opens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim))

namespace Cart

/-- Construct a `Cart` object from `k : ℕ` and an open subset `U ⊆ EuclideanSpace ℝ (Fin k)`. -/
abbrev of (k : ℕ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) : Cart := ⟨k, U⟩

/-- Full Euclidean space `EuclideanSpace ℝ (Fin k)` viewed as an object of `Cart`. -/
abbrev univ (k : ℕ) : Cart := ⟨k, ⊤⟩

/-- Equivalence identifying `Cart` with `(k : ℕ) × TopologicalSpace.Opens (EuclideanSpace ℝ (Fin
k))`.
-/
def equivSigma : Cart ≃ (k : ℕ) × TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) where
  toFun U := ⟨U.dim, U.opens⟩
  invFun U := ⟨U.1, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instCoeSort : CoeSort Cart Type := ⟨fun U ↦ U.opens⟩

/-- Morphisms in `Cart`, wrapping bundled smooth maps `DSmoothMap U.opens V.opens`. -/
@[ext] structure Hom (U V : Cart) : Type where
  /-- Internal constructor wrapping a bundled smooth map. -/
  _mkInternal ::
  /-- Underlying smooth map between open subsets of Euclidean spaces. -/
  hom' : DSmoothMap U.opens V.opens

instance instSmallCategory : SmallCategory Cart where
  Hom U V := Hom U V
  id U := ⟨DSmoothMap.id U.opens⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance instConcreteCategory :
    ConcreteCategory.{0} Cart (fun U V ↦ DSmoothMap U.opens V.opens) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Convert a morphism in `Cart` back into a `DSmoothMap`. -/
abbrev Hom.hom {U V : Cart} (f : Hom U V) := ConcreteCategory.hom (C := Cart) f

/-- Typecheck a `DSmoothMap U.opens V.opens` as a morphism in `Cart`. -/
abbrev ofHom {U V : Cart} (f : DSmoothMap U.opens V.opens) : U ⟶ V :=
  ConcreteCategory.ofHom (C := Cart) f

@[simp] theorem hom_id {U : Cart} : (𝟙 U : U ⟶ U).hom = DSmoothMap.id U.opens := rfl

@[simp] theorem hom_comp {U V W : Cart} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {U V : Cart} {f g : U ⟶ V} (hf : f.hom = g.hom) : f = g := Hom.ext hf

/-- Pointwise extensionality for morphisms in `Cart`. -/
theorem hom_ext_apply {U V : Cart} {f g : U ⟶ V} (w : ∀ x : U.opens, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp] theorem ofHom_id {U : Cart} : ofHom (DSmoothMap.id U.opens) = 𝟙 U := rfl

@[simp] theorem ofHom_comp {U V W : Cart} (f : DSmoothMap U.opens V.opens)
    (g : DSmoothMap V.opens W.opens) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

@[simp] theorem ofHom_apply {U V : Cart} (f : DSmoothMap U.opens V.opens) (x : U.opens) :
    (ofHom f) x = f x := rfl

section ContDiffEquiv

/-- A map `f : 𝔼^{U.dim} → 𝔼^{V.dim}` taking `U.opens` into `V.opens` restricts to a smooth map
`U.opens → V.opens` iff `f` is `C^∞` on `U.opens`. -/
theorem dSmooth_iff_contDiffOn {U V : Cart}
    {f : EuclideanSpace ℝ (Fin U.dim) → EuclideanSpace ℝ (Fin V.dim)}
    (hmaps : MapsTo f U.opens V.opens) :
    DSmooth (fun x : U.opens ↦ (⟨f x.val, hmaps x.property⟩ : V.opens)) ↔
        ContDiffOn ℝ ∞ f U.opens := by
  rw [dSmooth_inducedDiffeology_rng Subtype.val]; exact dSmooth_open_iff_contDiffOn U.opens.isOpen

/-- Construct a `Cart` morphism from a `C^∞` map `f` on `U.opens` mapping into `V.opens`. -/
def ofContDiffOn {U V : Cart}
    {f : EuclideanSpace ℝ (Fin U.dim) → EuclideanSpace ℝ (Fin V.dim)}
    (hf : ContDiffOn ℝ ∞ f U.opens) (hmaps : MapsTo f U.opens V.opens) : U ⟶ V :=
  ofHom ⟨fun x ↦ ⟨f x.val, hmaps x.property⟩, (dSmooth_iff_contDiffOn hmaps).mpr hf⟩

@[simp] theorem ofContDiffOn_apply {U V : Cart}
    {f : EuclideanSpace ℝ (Fin U.dim) → EuclideanSpace ℝ (Fin V.dim)}
    (hf : ContDiffOn ℝ ∞ f U.opens) (hmaps : MapsTo f U.opens V.opens) (x : U.opens) :
    (ofContDiffOn hf hmaps x : EuclideanSpace ℝ (Fin V.dim)) = f x.val := rfl

/-- Ambient Euclidean extension of `f : U ⟶ V` by `0` outside `U.opens`. -/
def toAmbientFun {U V : Cart} (f : U ⟶ V) :
    EuclideanSpace ℝ (Fin U.dim) → EuclideanSpace ℝ (Fin V.dim) := by
  classical
  exact fun x ↦ if hx : x ∈ U.opens then (f ⟨x, hx⟩).val else 0

@[simp] theorem toAmbientFun_mem {U V : Cart} (f : U ⟶ V) {x : EuclideanSpace ℝ (Fin U.dim)}
    (hx : x ∈ U.opens) : toAmbientFun f x = (f ⟨x, hx⟩).val := by
  classical
  simp [toAmbientFun, hx]

@[simp] theorem toAmbientFun_notMem {U V : Cart} (f : U ⟶ V) {x : EuclideanSpace ℝ (Fin U.dim)}
    (hx : x ∉ U.opens) : toAmbientFun f x = 0 := by
  classical
  simp [toAmbientFun, hx]

/-- The ambient extension of a `Cart`-morphism maps `U.opens` into `V.opens`. -/
theorem mapsTo_toAmbientFun {U V : Cart} (f : U ⟶ V) : MapsTo (toAmbientFun f) U.opens V.opens :=
  fun x hx ↦ (toAmbientFun_mem f hx).symm ▸ (f ⟨x, hx⟩).property

/-- The ambient extension of a `Cart`-morphism is `C^∞` on `U.opens`. -/
theorem contDiffOn_toAmbientFun {U V : Cart} (f : U ⟶ V) :
    ContDiffOn ℝ ∞ (toAmbientFun f) U.opens := by
  rw [← dSmooth_iff_contDiffOn (mapsTo_toAmbientFun f)]
  exact (funext fun x ↦ Subtype.ext (toAmbientFun_mem f x.property) :
    (fun x : U.opens ↦ (⟨toAmbientFun f x.val, mapsTo_toAmbientFun f x.property⟩ : V.opens)) =
        f.hom) ▸
    f.hom.dSmooth

/-- Equivalence identifying `U ⟶ V` in `Cart` with `C^∞` maps `U.opens → V.opens` extended
by zero outside `U.opens`. -/
def homEquivContDiffOn (U V : Cart) :
    (U ⟶ V) ≃ { g : EuclideanSpace ℝ (Fin U.dim) → EuclideanSpace ℝ (Fin V.dim) //
      ContDiffOn ℝ ∞ g U.opens ∧ MapsTo g U.opens V.opens ∧ ∀ x ∉ U.opens, g x = 0 } where
  toFun f := ⟨toAmbientFun f, contDiffOn_toAmbientFun f, mapsTo_toAmbientFun f,
    fun _ hx ↦ toAmbientFun_notMem f hx⟩
  invFun g := ofContDiffOn g.property.1 g.property.2.1
  left_inv f := hom_ext_apply fun x ↦ Subtype.ext (toAmbientFun_mem f x.property)
  right_inv g := Subtype.ext <| funext fun x ↦ by
    by_cases hx : x ∈ U.opens
    · exact toAmbientFun_mem _ hx
    · exact (toAmbientFun_notMem _ hx).trans (g.property.2.2 x hx).symm

end ContDiffEquiv
end Cart

/-! ### 2. The category `PlotCat X` of open-domain plots -/

universe u v w

/-- An open-domain plot of `X`: an object `dom : Cart` and a smooth map `DSmoothMap dom.opens X`. -/
@[ext] structure PlotCat (X : Type u) [DiffeologicalSpace X] : Type u where
  /-- Domain open subset in `Cart`. -/
  dom : Cart
  /-- Underlying smooth map from `dom.opens` into `X`. -/
  map : DSmoothMap dom.opens X

namespace PlotCat
section Category
variable {X : Type u} [DiffeologicalSpace X]

/-- Construct a `PlotCat X` object from a global plot `p : EuclideanSpace ℝ (Fin n) → X`. -/
def ofPlot {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p) : PlotCat X :=
  ⟨Cart.univ n, ⟨fun x ↦ p x.val, hp.dSmooth.comp dSmooth_subtype_val⟩⟩

instance instCoeSort : CoeSort (PlotCat X) Type := ⟨fun p ↦ p.dom.opens⟩

/-- Morphisms `p ⟶ q` in `PlotCat X`: `Cart`-morphisms `hom' : p.dom ⟶ q.dom` with
`q.map.comp hom'.hom = p.map`. -/
@[ext] structure Hom (p q : PlotCat X) : Type where
  /-- Underlying morphism between plot domains in `Cart`. -/
  hom' : p.dom ⟶ q.dom
  /-- Triangle commutativity `q.map.comp hom'.hom = p.map`. -/
  comm : q.map.comp hom'.hom = p.map

instance instCategory : Category.{0, u} (PlotCat X) where
  Hom p q := Hom p q
  id p := ⟨𝟙 p.dom, by simp [DSmoothMap.comp_id]⟩
  comp f g := ⟨f.hom' ≫ g.hom', by rw [Cart.hom_comp, ← DSmoothMap.comp_assoc, g.comm, f.comm]⟩

/-- Subtype of smooth domain maps commuting with `p.map` and `q.map`. -/
abbrev HomSubtype (p q : PlotCat X) : Type :=
  { f : DSmoothMap p.dom.opens q.dom.opens // q.map.comp f = p.map }

instance instFunLikeHomSubtype (p q : PlotCat X) :
    FunLike (HomSubtype p q) p.dom.opens q.dom.opens where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance instConcreteCategory : ConcreteCategory.{0} (PlotCat X) HomSubtype where
  hom f := ⟨f.hom'.hom, f.comm⟩
  ofHom f := ⟨Cart.ofHom f.val, f.property⟩

@[simp] theorem hom'_id (p : PlotCat X) : (𝟙 p : p ⟶ p).hom' = 𝟙 p.dom := rfl

@[simp] theorem hom'_comp {p q r : PlotCat X} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).hom' = f.hom' ≫ g.hom' := rfl

@[simp] theorem eqToHom_hom' {p q : PlotCat X} (h : p = q) :
    (eqToHom h).hom' = eqToHom (congrArg PlotCat.dom h) := by subst h; rfl

/-- Extensionality for `PlotCat X` objects via `eqToHom` on their domains. -/
theorem ext_of_eqToHom {p q : PlotCat X} (hdom : p.dom = q.dom)
    (hmap : q.map.comp (eqToHom hdom).hom = p.map) : p = q := by
  rcases p with ⟨dp, mp⟩; rcases q with ⟨dq, mq⟩
  dsimp at hdom; cases hdom; simp only [eqToHom_refl, Cart.hom_id, DSmoothMap.comp_id] at hmap
  subst hmap; rfl

/-- Pointwise extensionality for morphisms in `PlotCat X`. -/
theorem hom_ext_apply {p q : PlotCat X} {f g : p ⟶ q} (w : ∀ x : p.dom.opens, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w
end Category

section Functoriality
/-- The domain forgetful functor `plotDomainFunctor X : PlotCat X ⥤ Cart` sending `(U, p) ↦ U`. -/
def _root_.Diffeology.plotDomainFunctor (X : Type u) [DiffeologicalSpace X] : PlotCat X ⥤ Cart where
  obj p := p.dom
  map f := f.hom'

@[simp] theorem _root_.Diffeology.plotDomainFunctor_obj {X : Type u} [DiffeologicalSpace X]
    (p : PlotCat X) : (plotDomainFunctor X).obj p = p.dom := rfl

@[simp] theorem _root_.Diffeology.plotDomainFunctor_map {X : Type u} [DiffeologicalSpace X]
    {p q : PlotCat X} (f : p ⟶ q) : (plotDomainFunctor X).map f = f.hom' := rfl

/-- Covariant postcomposition functor `PlotCat X ⥤ PlotCat Y` induced by `f : DSmoothMap X Y`. -/
def postcomp {X : Type u} {Y : Type v} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (f : DSmoothMap X Y) : PlotCat X ⥤ PlotCat Y where
  obj p := ⟨p.dom, f.comp p.map⟩
  map g := ⟨g.hom', by rw [DSmoothMap.comp_assoc, g.comm]⟩

@[simp] theorem postcomp_obj {X : Type u} {Y : Type v} [DiffeologicalSpace X]
    [DiffeologicalSpace Y] (f : DSmoothMap X Y) (p : PlotCat X) :
    (postcomp f).obj p = ⟨p.dom, f.comp p.map⟩ := rfl

@[simp] theorem postcomp_map_hom' {X : Type u} {Y : Type v} [DiffeologicalSpace X]
    [DiffeologicalSpace Y] (f : DSmoothMap X Y) {p q : PlotCat X} (g : p ⟶ q) :
    ((postcomp f).map g).hom' = g.hom' := rfl

/-- Postcomposition commutes strictly with `plotDomainFunctor`. -/
theorem postcomp_comp_plotDomainFunctor {X : Type u} {Y : Type v} [DiffeologicalSpace X]
    [DiffeologicalSpace Y] (f : DSmoothMap X Y) :
    postcomp f ⋙ plotDomainFunctor Y = plotDomainFunctor X := rfl
end Functoriality
end PlotCat

/-! ### 3. The equalizer plot category `EqualizerPlotCat` and limits in `Cat` -/

/-- Category of pairs of compatible open-domain plots `(U, p₁, p₂)` into `V₁, V₂ ≤ V`. -/
@[ext] structure EqualizerPlotCat (V : Type u) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    (V₁ V₂ : Submodule ℝ V) : Type u where
  /-- Common domain object in `Cart`. -/
  dom : Cart
  /-- Smooth plot component valued in `V₁`. -/
  fst : DSmoothMap dom.opens V₁
  /-- Smooth plot component valued in `V₂`. -/
  snd : DSmoothMap dom.opens V₂

namespace EqualizerPlotCat
section Category
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  {V₁ V₂ : Submodule ℝ V}

instance instCoeSort : CoeSort (EqualizerPlotCat V V₁ V₂) Type := ⟨fun p ↦ p.dom.opens⟩

/-- Morphisms in `EqualizerPlotCat V V₁ V₂`: `Cart`-morphisms commuting with `fst` and `snd`. -/
@[ext] structure Hom (p q : EqualizerPlotCat V V₁ V₂) : Type where
  /-- Underlying morphism between plot domains in `Cart`. -/
  hom' : p.dom ⟶ q.dom
  /-- Commutativity with the first plot component. -/
  comm_fst : q.fst.comp hom'.hom = p.fst
  /-- Commutativity with the second plot component. -/
  comm_snd : q.snd.comp hom'.hom = p.snd

instance instCategory : Category.{0, u} (EqualizerPlotCat V V₁ V₂) where
  Hom p q := Hom p q
  id p := ⟨𝟙 p.dom, by simp [DSmoothMap.comp_id], by simp [DSmoothMap.comp_id]⟩
  comp f g := ⟨f.hom' ≫ g.hom',
    by rw [Cart.hom_comp, ← DSmoothMap.comp_assoc, g.comm_fst, f.comm_fst],
    by rw [Cart.hom_comp, ← DSmoothMap.comp_assoc, g.comm_snd, f.comm_snd]⟩

@[simp] theorem hom'_id (p : EqualizerPlotCat V V₁ V₂) : (𝟙 p : p ⟶ p).hom' = 𝟙 p.dom := rfl

@[simp] theorem hom'_comp {p q r : EqualizerPlotCat V V₁ V₂} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).hom' = f.hom' ≫ g.hom' := rfl

@[simp] theorem eqToHom_hom' {p q : EqualizerPlotCat V V₁ V₂} (h : p = q) :
    (eqToHom h).hom' = eqToHom (congrArg EqualizerPlotCat.dom h) := by subst h; rfl

/-- Extensionality for objects of `EqualizerPlotCat V V₁ V₂` via `eqToHom` on their domains. -/
theorem ext_of_eqToHom {p q : EqualizerPlotCat V V₁ V₂} (hdom : p.dom = q.dom)
    (hfst : q.fst.comp (eqToHom hdom).hom = p.fst)
    (hsnd : q.snd.comp (eqToHom hdom).hom = p.snd) : p = q := by
  rcases p with ⟨dp, fp, sp⟩; rcases q with ⟨dq, fq, sq⟩
  dsimp at hdom; cases hdom; simp only [eqToHom_refl, Cart.hom_id, DSmoothMap.comp_id] at hfst hsnd
  subst hfst; subst hsnd; rfl
end Category

section ProjectionsAndUniversal
variable (V : Type u) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  (V₁ V₂ : Submodule ℝ V)

/-- First plot-category projection `EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₁`. -/
def fstFunctor : EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₁ where
  obj p := ⟨p.dom, p.fst⟩
  map f := ⟨f.hom', f.comm_fst⟩

/-- Second plot-category projection `EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₂`. -/
def sndFunctor : EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₂ where
  obj p := ⟨p.dom, p.snd⟩
  map f := ⟨f.hom', f.comm_snd⟩

/-- Canonical embedding `EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₁ × PlotCat V₂`. -/
def inclProdFunctor : EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V₁ × PlotCat V₂ where
  obj p := (⟨p.dom, p.fst⟩, ⟨p.dom, p.snd⟩)
  map f := (⟨f.hom', f.comm_fst⟩, ⟨f.hom', f.comm_snd⟩)

/-- First domain-projection functor `PlotCat V₁ × PlotCat V₂ ⥤ Cart`. -/
def domProjLeft : PlotCat V₁ × PlotCat V₂ ⥤ Cart :=
  CategoryTheory.Prod.fst (PlotCat V₁) (PlotCat V₂) ⋙ plotDomainFunctor V₁

/-- Second domain-projection functor `PlotCat V₁ × PlotCat V₂ ⥤ Cart`. -/
def domProjRight : PlotCat V₁ × PlotCat V₂ ⥤ Cart :=
  CategoryTheory.Prod.snd (PlotCat V₁) (PlotCat V₂) ⋙ plotDomainFunctor V₂

private lemma prod_comp_fst {C D : Type*} [Category C] [Category D] {x y z : C × D}
    (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

private lemma eqToHom_prod_fst {C D : Type*} [Category C] [Category D] {x y : C × D} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by subst h; rfl

private lemma prod_eqToHom_comp_eq {C D : Type*} [Category C] [Category D] {x y x' y' : C × D}
    (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y')
    (h1 : f.1 = eqToHom (congrArg Prod.fst hx) ≫ g.1 ≫ eqToHom (congrArg Prod.fst hy).symm)
    (h2 : f.2 = eqToHom (congrArg Prod.snd hx) ≫ g.2 ≫ eqToHom (congrArg Prod.snd hy).symm) :
    f = eqToHom hx ≫ g ≫ eqToHom hy.symm := by
  subst hx; subst hy; exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- Universal lift of any functor `H : C ⥤ PlotCat V₁ × PlotCat V₂` equalizing `domProjLeft` and
`domProjRight` to a functor `C ⥤ EqualizerPlotCat V V₁ V₂`. -/
def liftFunctor {C : Type w} [Category.{v} C] (H : C ⥤ PlotCat V₁ × PlotCat V₂)
    (hH : H ⋙ domProjLeft V V₁ V₂ = H ⋙ domProjRight V V₁ V₂) :
    C ⥤ EqualizerPlotCat V V₁ V₂ where
  obj x := ⟨(H.obj x).1.dom, (H.obj x).1.map,
    (H.obj x).2.map.comp (eqToHom (Functor.congr_obj hH x)).hom⟩
  map {x y} f :=
    ⟨(H.map f).1.hom', (H.map f).1.comm, by
      have hx : (H.obj x).1.dom = (H.obj x).2.dom := Functor.congr_obj hH x
      have hy : (H.obj y).1.dom = (H.obj y).2.dom := Functor.congr_obj hH y
      have hmap0 : (H.map f).1.hom' = eqToHom hx ≫ (H.map f).2.hom' ≫ eqToHom hy.symm :=
        Functor.congr_hom hH f
      have hmap : (H.map f).1.hom' ≫ eqToHom hy = eqToHom hx ≫ (H.map f).2.hom' := by
        rw [hmap0, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      calc ((H.obj y).2.map.comp (eqToHom hy).hom).comp (H.map f).1.hom'.hom
          = (H.obj y).2.map.comp ((H.map f).1.hom' ≫ eqToHom hy).hom := by
            rw [DSmoothMap.comp_assoc, Cart.hom_comp]
        _ = (H.obj y).2.map.comp (eqToHom hx ≫ (H.map f).2.hom').hom := by rw [hmap]
        _ = ((H.obj y).2.map.comp (H.map f).2.hom'.hom).comp (eqToHom hx).hom := by
            rw [Cart.hom_comp, ← DSmoothMap.comp_assoc]
        _ = (H.obj x).2.map.comp (eqToHom hx).hom := by rw [(H.map f).2.comm]⟩
  map_id x := EqualizerPlotCat.Hom.ext (congrArg (fun k ↦ k.1.hom') (H.map_id x))
  map_comp f g := EqualizerPlotCat.Hom.ext (congrArg (fun k ↦ k.1.hom') (H.map_comp f g))

/-- Postcomposing `liftFunctor` with `inclProdFunctor` recovers `H`. -/
theorem liftFunctor_comp {C : Type w} [Category.{v} C] (H : C ⥤ PlotCat V₁ × PlotCat V₂)
    (hH : H ⋙ domProjLeft V V₁ V₂ = H ⋙ domProjRight V V₁ V₂) :
    liftFunctor V V₁ V₂ H hH ⋙ inclProdFunctor V V₁ V₂ = H := by
  have hobj : ∀ x, (liftFunctor V V₁ V₂ H hH ⋙ inclProdFunctor V V₁ V₂).obj x = H.obj x :=
    fun x ↦ Prod.ext rfl (PlotCat.ext_of_eqToHom _ rfl)
  refine CategoryTheory.Functor.ext hobj
    (fun x y f ↦ prod_eqToHom_comp_eq (hobj x) (hobj y) _ _ ?_ ?_)
  · apply PlotCat.Hom.ext
    rw [PlotCat.hom'_comp, PlotCat.hom'_comp, PlotCat.eqToHom_hom', PlotCat.eqToHom_hom']
    have h1 : eqToHom (congrArg PlotCat.dom (congrArg Prod.fst (hobj x))) = 𝟙 (H.obj x).1.dom :=
      eqToHom_refl _ _
    have h2 : eqToHom (congrArg PlotCat.dom (congrArg Prod.fst (hobj y)).symm) =
        𝟙 (H.obj y).1.dom := eqToHom_refl _ _
    rw [h1, h2]; exact Category.id_comp (H.map f).1.hom' ▸ Category.comp_id (H.map f).1.hom' ▸ rfl
  · apply PlotCat.Hom.ext
    rw [PlotCat.hom'_comp, PlotCat.hom'_comp, PlotCat.eqToHom_hom', PlotCat.eqToHom_hom']
    exact Functor.congr_hom hH f

/-- Uniqueness of the equalizer lift into `EqualizerPlotCat V V₁ V₂`. -/
theorem eq_liftFunctor_of_comp {C : Type w} [Category.{v} C] (H : C ⥤ PlotCat V₁ × PlotCat V₂)
    (hH : H ⋙ domProjLeft V V₁ V₂ = H ⋙ domProjRight V V₁ V₂)
    (M : C ⥤ EqualizerPlotCat V V₁ V₂) (hM : M ⋙ inclProdFunctor V V₁ V₂ = H) :
    M = liftFunctor V V₁ V₂ H hH := by
  have hobj : ∀ x, M.obj x = (liftFunctor V V₁ V₂ H hH).obj x := fun x ↦ by
    have hx := Functor.congr_obj hM x
    have h1 : (⟨(M.obj x).dom, (M.obj x).fst⟩ : PlotCat V₁) = (H.obj x).1 := congrArg Prod.fst hx
    have h2 : (⟨(M.obj x).dom, (M.obj x).snd⟩ : PlotCat V₂) = (H.obj x).2 := congrArg Prod.snd hx
    have hdom1 : (M.obj x).dom = (H.obj x).1.dom := congrArg PlotCat.dom h1
    have hfst : (H.obj x).1.map.comp (eqToHom hdom1).hom = (M.obj x).fst := by
      simpa [PlotCat.eqToHom_hom'] using (eqToHom h1).comm
    have hc : (H.obj x).1.dom = (H.obj x).2.dom := Functor.congr_obj hH x
    have h2c : (H.obj x).2.map.comp (eqToHom (hdom1.trans hc)).hom = (M.obj x).snd := by
      simpa [PlotCat.eqToHom_hom'] using (eqToHom h2).comm
    have hsnd : ((H.obj x).2.map.comp (eqToHom hc).hom).comp (eqToHom hdom1).hom = (M.obj x).snd :=
      by rw [DSmoothMap.comp_assoc, ← Cart.hom_comp, eqToHom_trans, h2c]
    exact EqualizerPlotCat.ext_of_eqToHom hdom1 hfst hsnd
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ EqualizerPlotCat.Hom.ext ?_)
  have hhom := congrArg (fun k ↦ (Prod.fst k).hom') (Functor.congr_hom hM f)
  rw [prod_comp_fst, prod_comp_fst, eqToHom_prod_fst, eqToHom_prod_fst, PlotCat.hom'_comp,
    PlotCat.hom'_comp, PlotCat.eqToHom_hom', PlotCat.eqToHom_hom'] at hhom
  rw [EqualizerPlotCat.hom'_comp, EqualizerPlotCat.hom'_comp,
    EqualizerPlotCat.eqToHom_hom', EqualizerPlotCat.eqToHom_hom']
  dsimp only [liftFunctor]; exact hhom

end ProjectionsAndUniversal

section CatLimitAndPullback
variable (V : Type) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  (V₁ V₂ : Submodule ℝ V)

/-- Equalizer fork in `Cat` for `EqualizerPlotCat V V₁ V₂`. -/
def equalizerFork : Fork (domProjLeft V V₁ V₂).toCatHom (domProjRight V V₁ V₂).toCatHom :=
  Fork.ofι (inclProdFunctor V V₁ V₂).toCatHom rfl

/-- `EqualizerPlotCat V V₁ V₂` is the limit equalizer of `domProjLeft` and `domProjRight` in
`Cat`. -/
def isLimitEqualizerFork : IsLimit (equalizerFork V V₁ V₂) :=
  Fork.IsLimit.mk _
    (fun s ↦ (liftFunctor V V₁ V₂ s.ι.toFunctor (congrArg Cat.Hom.toFunctor s.condition)).toCatHom)
    (fun s ↦ Cat.Hom.ext
      (liftFunctor_comp V V₁ V₂ s.ι.toFunctor (congrArg Cat.Hom.toFunctor s.condition)))
    (fun s m hm ↦ Cat.Hom.ext
      (eq_liftFunctor_of_comp V V₁ V₂ s.ι.toFunctor (congrArg Cat.Hom.toFunctor s.condition)
        m.toFunctor (congrArg Cat.Hom.toFunctor hm)))

/-- Canonical isomorphism in `Cat` between `EqualizerPlotCat V V₁ V₂` and `equalizer`. -/
def isoEqualizer :
    Cat.of (EqualizerPlotCat V V₁ V₂) ≅
      equalizer (domProjLeft V V₁ V₂).toCatHom (domProjRight V V₁ V₂).toCatHom :=
  (isLimitEqualizerFork V V₁ V₂).conePointUniqueUpToIso (limit.isLimit _)

private def pairFunctor {C : Type*} [Category C] (F₁ : C ⥤ PlotCat V₁) (F₂ : C ⥤ PlotCat V₂) :
    C ⥤ PlotCat V₁ × PlotCat V₂ where
  obj x := (F₁.obj x, F₂.obj x)
  map f := (F₁.map f, F₂.map f)

private lemma pullbackCone_cond_fun
    (s : PullbackCone (plotDomainFunctor V₁).toCatHom (plotDomainFunctor V₂).toCatHom) :
    pairFunctor V V₁ V₂ (Cat.Hom.toFunctor (PullbackCone.fst s))
        (Cat.Hom.toFunctor (PullbackCone.snd s)) ⋙ domProjLeft V V₁ V₂ =
      pairFunctor V V₁ V₂ (Cat.Hom.toFunctor (PullbackCone.fst s))
        (Cat.Hom.toFunctor (PullbackCone.snd s)) ⋙ domProjRight V V₁ V₂ :=
  congrArg Cat.Hom.toFunctor (PullbackCone.condition s)

/-- `EqualizerPlotCat V V₁ V₂` is the pullback in `Cat` of `plotDomainFunctor V₁` and
`plotDomainFunctor V₂` over `Cart`. -/
theorem isPullback :
    IsPullback (fstFunctor V V₁ V₂).toCatHom (sndFunctor V V₁ V₂).toCatHom
      (plotDomainFunctor V₁).toCatHom (plotDomainFunctor V₂).toCatHom where
  w := rfl
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk (fst := (fstFunctor V V₁ V₂).toCatHom)
      (snd := (sndFunctor V V₁ V₂).toCatHom) rfl
      (fun s ↦ (liftFunctor V V₁ V₂ _ (pullbackCone_cond_fun V V₁ V₂ s)).toCatHom)
      (fun s ↦ Cat.Hom.ext <| congrArg (· ⋙ CategoryTheory.Prod.fst _ _)
        (liftFunctor_comp V V₁ V₂ _ (pullbackCone_cond_fun V V₁ V₂ s)))
      (fun s ↦ Cat.Hom.ext <| congrArg (· ⋙ CategoryTheory.Prod.snd _ _)
        (liftFunctor_comp V V₁ V₂ _ (pullbackCone_cond_fun V V₁ V₂ s)))
      (fun s m hm₁ hm₂ ↦ by
        refine Cat.Hom.ext (eq_liftFunctor_of_comp V V₁ V₂ _ (pullbackCone_cond_fun V V₁ V₂ s)
          m.toFunctor ?_)
        have hobj : ∀ x, (m.toFunctor ⋙ inclProdFunctor V V₁ V₂).obj x =
            (pairFunctor V V₁ V₂ (Cat.Hom.toFunctor (PullbackCone.fst s))
              (Cat.Hom.toFunctor (PullbackCone.snd s))).obj x := fun x ↦ Prod.ext
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor hm₁) x)
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor hm₂) x)
        exact CategoryTheory.Functor.ext hobj fun x y f ↦
          prod_eqToHom_comp_eq (hobj x) (hobj y) _ _
            (Functor.congr_hom (congrArg Cat.Hom.toFunctor hm₁) f)
            (Functor.congr_hom (congrArg Cat.Hom.toFunctor hm₂) f))⟩

/-- Canonical isomorphism in `Cat` between `EqualizerPlotCat V V₁ V₂` and `pullback`. -/
def isoPullback :
    Cat.of (EqualizerPlotCat V V₁ V₂) ≅
      pullback (plotDomainFunctor V₁).toCatHom (plotDomainFunctor V₂).toCatHom :=
  (isPullback V V₁ V₂).isoPullback

end CatLimitAndPullback
end EqualizerPlotCat

/-! ### 4. The sum functor `addPlotFunctor` and Remark 3.5 equivalence -/

/-- Smooth linear equivalence `(V₁ × V₂) ≃ₗᵈ V` induced by algebraic complementarity `IsCompl V₁ V₂`
together with smoothness of both canonical linear projections. -/
def dSmoothLinearEquivOfIsCompl {V : Type u} [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [IsDiffeologicalModule ℝ V] {V₁ V₂ : Submodule ℝ V} (h : IsCompl V₁ V₂)
    (h₁ : DSmooth (V₁.projectionOnto V₂ h)) (h₂ : DSmooth (V₂.projectionOnto V₁ h.symm)) :
    DSmoothLinearEquiv (V₁ × V₂) V where
  toLinearEquiv :=
    { toFun := fun p ↦ (p.1 : V) + (p.2 : V)
      invFun := fun v ↦ (V₁.projectionOnto V₂ h v, V₂.projectionOnto V₁ h.symm v)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext
        (by dsimp only; rw [map_add, Submodule.projectionOnto_apply_left,
          Submodule.projectionOnto_apply_right, add_zero])
        (by dsimp only; rw [map_add, Submodule.projectionOnto_apply_right,
          Submodule.projectionOnto_apply_left, zero_add])
      right_inv := fun v ↦ Submodule.projection_add_projection_eq_self h v
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add, RingHom.id_apply] }
  dSmooth_toFun :=
    (dSmooth_subtype_val.comp dSmooth_fst).add_comp (dSmooth_subtype_val.comp dSmooth_snd)
  dSmooth_invFun := h₁.prodMk h₂

@[simp] theorem dSmoothLinearEquivOfIsCompl_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    [DiffeologicalSpace V] [IsDiffeologicalModule ℝ V] {V₁ V₂ : Submodule ℝ V}
    (h : IsCompl V₁ V₂) (h₁ : DSmooth (V₁.projectionOnto V₂ h))
    (h₂ : DSmooth (V₂.projectionOnto V₁ h.symm)) (x : V₁) (y : V₂) :
    dSmoothLinearEquivOfIsCompl h h₁ h₂ (x, y) = (x : V) + (y : V) := rfl

private lemma dSmooth_of_plot_eval {V W : Type u} [DiffeologicalSpace V] [DiffeologicalSpace W]
    (f : V → W) (hval : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin n) → V), IsPlot p →
      ∃ s : DSmoothMap (Cart.univ n).opens W, ∀ z : EuclideanSpace ℝ (Fin n), f (p z) =
        s ⟨z, Set.mem_univ z⟩) :
    DSmooth f := fun n p hp ↦ by
  obtain ⟨s, hs⟩ := hval n p hp
  let ι : DSmoothMap (EuclideanSpace ℝ (Fin n)) (Cart.univ n).opens :=
    ⟨fun z ↦ ⟨z, Set.mem_univ z⟩, dSmooth_id.subtype_mk _⟩
  exact ((funext hs : f ∘ p = s.comp ι) ▸ (s.comp ι).dSmooth).isPlot

section AddPlotFunctor
variable (V : Type u) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  [IsDiffeologicalModule ℝ V] (V₁ V₂ : Submodule ℝ V)

/-- Pointwise sum `x ↦ (p.fst x : V) + (p.snd x : V)` of a pair of plots in `EqualizerPlotCat`. -/
def EqualizerPlotCat.sumMap (p : EqualizerPlotCat V V₁ V₂) : DSmoothMap p.dom.opens V :=
  ⟨fun x ↦ (p.fst x : V) + (p.snd x : V),
    (dSmooth_subtype_val.comp p.fst.dSmooth).add_comp (dSmooth_subtype_val.comp p.snd.dSmooth)⟩

@[simp] theorem EqualizerPlotCat.sumMap_apply (p : EqualizerPlotCat V V₁ V₂) (x : p.dom.opens) :
    p.sumMap V V₁ V₂ x = (p.fst x : V) + (p.snd x : V) := rfl

/-- The sum functor `EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V`, sending `(U, p₁, p₂)` to
`(U, p₁ + p₂)` and acting as the identity on underlying `Cart` morphisms. -/
def addPlotFunctor : EqualizerPlotCat V V₁ V₂ ⥤ PlotCat V where
  obj p := ⟨p.dom, p.sumMap V V₁ V₂⟩
  map f := ⟨f.hom', DSmoothMap.ext fun x ↦ by
    simp [EqualizerPlotCat.sumMap, ← f.comm_fst, ← f.comm_snd]⟩

@[simp] theorem addPlotFunctor_obj (p : EqualizerPlotCat V V₁ V₂) :
    (addPlotFunctor V V₁ V₂).obj p = ⟨p.dom, p.sumMap V V₁ V₂⟩ := rfl

@[simp] theorem addPlotFunctor_map_hom' {p q : EqualizerPlotCat V V₁ V₂} (f : p ⟶ q) :
    ((addPlotFunctor V V₁ V₂).map f).hom' = f.hom' := rfl

/-- `addPlotFunctor` intertwines the domain forgetful functors into `Cart`. -/
theorem addPlotFunctor_comp_plotDomainFunctor :
    addPlotFunctor V V₁ V₂ ⋙ plotDomainFunctor V =
      EqualizerPlotCat.fstFunctor V V₁ V₂ ⋙ plotDomainFunctor V₁ := rfl

private def projPlotFunctor (h : IsCompl V₁ V₂)
    (h₁ : DSmooth (V₁.projectionOnto V₂ h)) (h₂ : DSmooth (V₂.projectionOnto V₁ h.symm)) :
    PlotCat V ⥤ EqualizerPlotCat V V₁ V₂ where
  obj q := ⟨q.dom, (⟨V₁.projectionOnto V₂ h, h₁⟩ : DSmoothMap V V₁).comp q.map,
    (⟨V₂.projectionOnto V₁ h.symm, h₂⟩ : DSmoothMap V V₂).comp q.map⟩
  map f := ⟨f.hom', DSmoothMap.ext fun x ↦ by simp [DSmoothMap.comp_apply, ← f.comm],
    DSmoothMap.ext fun x ↦ by simp [DSmoothMap.comp_apply, ← f.comm]⟩

private lemma projPlotFunctor_comp_addPlotFunctor_obj (h : IsCompl V₁ V₂)
    (h₁ : DSmooth (V₁.projectionOnto V₂ h)) (h₂ : DSmooth (V₂.projectionOnto V₁ h.symm))
    (p : EqualizerPlotCat V V₁ V₂) :
    (addPlotFunctor V V₁ V₂ ⋙ projPlotFunctor V V₁ V₂ h h₁ h₂).obj p = p := by
  refine EqualizerPlotCat.ext rfl ?_ ?_
  · refine heq_of_eq (DSmoothMap.ext fun (x : p.dom.opens) ↦ ?_)
    change V₁.projectionOnto V₂ h ((p.fst x : V) + (p.snd x : V)) = p.fst x
    rw [map_add, Submodule.projectionOnto_apply_left,
      Submodule.projectionOnto_apply_right, add_zero]
  · refine heq_of_eq (DSmoothMap.ext fun (x : p.dom.opens) ↦ ?_)
    change V₂.projectionOnto V₁ h.symm ((p.fst x : V) + (p.snd x : V)) = p.snd x
    rw [map_add, Submodule.projectionOnto_apply_right,
      Submodule.projectionOnto_apply_left, zero_add]

private lemma addPlotFunctor_comp_projPlotFunctor_obj (h : IsCompl V₁ V₂)
    (h₁ : DSmooth (V₁.projectionOnto V₂ h)) (h₂ : DSmooth (V₂.projectionOnto V₁ h.symm))
    (q : PlotCat V) :
    (projPlotFunctor V V₁ V₂ h h₁ h₂ ⋙ addPlotFunctor V V₁ V₂).obj q = q := by
  refine PlotCat.ext rfl (heq_of_eq (DSmoothMap.ext fun (x : q.dom.opens) ↦ ?_))
  change (V₁.projectionOnto V₂ h (q.map x) : V) + (V₂.projectionOnto V₁ h.symm (q.map x) : V) = _
  exact Submodule.projection_add_projection_eq_self h (q.map x)

/-- **Remark 3.5 Equivalence Theorem**: `addPlotFunctor V V₁ V₂` is an isomorphism of categories
iff `V₁` and `V₂` are algebraic complements in `V` whose canonical projections are smooth. -/
theorem addPlotFunctor_isCatIso_iff :
    (∃ G : PlotCat V ⥤ EqualizerPlotCat V V₁ V₂,
      addPlotFunctor V V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor V V₁ V₂ = 𝟭 _) ↔
      ∃ h : IsCompl V₁ V₂,
        DSmooth (V₁.projectionOnto V₂ h) ∧ DSmooth (V₂.projectionOnto V₁ h.symm) := by
  constructor
  · rintro ⟨G, hL, hR⟩
    have hdisj : Disjoint V₁ V₂ := by
      rw [Submodule.disjoint_def]; intro v hv₁ hv₂
      let U0 : Cart := Cart.univ 0
      let r₁ : EqualizerPlotCat V V₁ V₂ := ⟨U0, DSmoothMap.const _ ⟨v, hv₁⟩, DSmoothMap.const _ 0⟩
      let r₂ : EqualizerPlotCat V V₁ V₂ := ⟨U0, DSmoothMap.const _ 0, DSmoothMap.const _ ⟨v, hv₂⟩⟩
      have hadd_eq : (addPlotFunctor V V₁ V₂).obj r₁ = (addPlotFunctor V V₁ V₂).obj r₂ :=
        PlotCat.ext rfl (heq_of_eq (DSmoothMap.ext fun _ ↦ by
          simp [addPlotFunctor, EqualizerPlotCat.sumMap, r₁, r₂]))
      have hr_eq : r₁ = r₂ := (Functor.congr_obj hL r₁).symm.trans
        ((congrArg G.obj hadd_eq).trans (Functor.congr_obj hL r₂))
      have hfst : r₁.fst = r₂.fst := by
        simpa [EqualizerPlotCat.eqToHom_hom', DSmoothMap.comp_id] using
          (eqToHom hr_eq).comm_fst.symm
      exact congrArg Subtype.val (DFunLike.congr_fun hfst ⟨0, Set.mem_univ 0⟩)
    have hcodisj : Codisjoint V₁ V₂ := by
      rw [codisjoint_iff, eq_top_iff]; intro v _
      let qv : PlotCat V := ⟨Cart.univ 0, DSmoothMap.const _ v⟩
      have hobj := Functor.congr_obj hR qv
      let x0 : (G.obj qv).dom.opens :=
        (eqToHom (congrArg PlotCat.dom hobj).symm).hom ⟨0, Set.mem_univ 0⟩
      have hsum : ((G.obj qv).fst x0 : V) + ((G.obj qv).snd x0 : V) = v :=
        DFunLike.congr_fun (eqToHom hobj).comm.symm x0
      rw [← hsum]; exact Submodule.add_mem_sup ((G.obj qv).fst x0).property
          ((G.obj qv).snd x0).property
    have hcompl : IsCompl V₁ V₂ := ⟨hdisj, hcodisj⟩
    have hproj_point : ∀ (q : PlotCat V) (x : q.dom.opens),
        ∃ (hdom : (G.obj q).dom = q.dom),
          (G.obj q).fst ((eqToHom hdom.symm).hom x) = V₁.projectionOnto V₂ hcompl (q.map x) ∧
          (G.obj q).snd ((eqToHom hdom.symm).hom x) =
            V₂.projectionOnto V₁ hcompl.symm (q.map x) := by
      intro q x
      have hobj := Functor.congr_obj hR q
      have hdom : (G.obj q).dom = q.dom := congrArg PlotCat.dom hobj
      refine ⟨hdom, ?_⟩
      let q0 : PlotCat V := ⟨Cart.univ 0, DSmoothMap.const _ (q.map x)⟩
      let pt : q0 ⟶ q := ⟨Cart.ofHom (DSmoothMap.const _ x), by ext z; rfl⟩
      have hobj0 := Functor.congr_obj hR q0
      have hpt_hom : (G.map pt).hom' = eqToHom (congrArg PlotCat.dom hobj0) ≫ pt.hom' ≫
          eqToHom (congrArg PlotCat.dom hobj).symm := by
        have h1 := congrArg PlotCat.Hom.hom' (Functor.congr_hom hR pt)
        rwa [PlotCat.hom'_comp, PlotCat.hom'_comp, PlotCat.eqToHom_hom', PlotCat.eqToHom_hom'] at h1
      let z0 : (G.obj q0).dom.opens :=
        (eqToHom (congrArg PlotCat.dom hobj0).symm).hom ⟨0, Set.mem_univ 0⟩
      have harg : (G.map pt).hom'.hom z0 = (eqToHom hdom.symm).hom x := by rw [hpt_hom]; rfl
      have hc1 := DFunLike.congr_fun (G.map pt).comm_fst z0
      have hc2 := DFunLike.congr_fun (G.map pt).comm_snd z0
      rw [DSmoothMap.comp_apply, harg] at hc1 hc2
      have hsum0 : ((G.obj q0).fst z0 : V) + ((G.obj q0).snd z0 : V) = q.map x :=
        DFunLike.congr_fun (eqToHom hobj0).comm.symm z0
      have hleft : (G.obj q0).fst z0 = V₁.projectionOnto V₂ hcompl (q.map x) := by
        have h := congrArg (V₁.projectionOnto V₂ hcompl) hsum0
        rwa [map_add, Submodule.projectionOnto_apply_left,
          Submodule.projectionOnto_apply_right, add_zero] at h
      have hright : (G.obj q0).snd z0 = V₂.projectionOnto V₁ hcompl.symm (q.map x) := by
        have h := congrArg (V₂.projectionOnto V₁ hcompl.symm) hsum0
        rwa [map_add, Submodule.projectionOnto_apply_right,
          Submodule.projectionOnto_apply_left, zero_add] at h
      exact ⟨hc1.trans hleft, hc2.trans hright⟩
    refine ⟨hcompl, dSmooth_of_plot_eval _ fun n p hp ↦ ?_,
        dSmooth_of_plot_eval _ fun n p hp ↦ ?_⟩
    · let q : PlotCat V := ⟨Cart.univ n, ⟨fun x ↦ p x.val, hp.dSmooth.comp dSmooth_subtype_val⟩⟩
      have hdom : (G.obj q).dom = Cart.univ n := congrArg PlotCat.dom (Functor.congr_obj hR q)
      refine ⟨(G.obj q).fst.comp (eqToHom hdom.symm).hom, fun z ↦ ?_⟩
      obtain ⟨_, h1, _⟩ := hproj_point q ⟨z, Set.mem_univ z⟩; simpa [q] using h1.symm
    · let q : PlotCat V := ⟨Cart.univ n, ⟨fun x ↦ p x.val, hp.dSmooth.comp dSmooth_subtype_val⟩⟩
      have hdom : (G.obj q).dom = Cart.univ n := congrArg PlotCat.dom (Functor.congr_obj hR q)
      refine ⟨(G.obj q).snd.comp (eqToHom hdom.symm).hom, fun z ↦ ?_⟩
      obtain ⟨_, _, h2⟩ := hproj_point q ⟨z, Set.mem_univ z⟩; simpa [q] using h2.symm
  · rintro ⟨hcompl, h₁, h₂⟩
    refine ⟨projPlotFunctor V V₁ V₂ hcompl h₁ h₂, ?_, ?_⟩
    · refine CategoryTheory.Functor.ext
        (projPlotFunctor_comp_addPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂)
        fun p q f ↦ EqualizerPlotCat.Hom.ext ?_
      rw [EqualizerPlotCat.hom'_comp, EqualizerPlotCat.hom'_comp,
        EqualizerPlotCat.eqToHom_hom', EqualizerPlotCat.eqToHom_hom']
      have h1 : eqToHom (congrArg EqualizerPlotCat.dom
          (projPlotFunctor_comp_addPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂ p)) = 𝟙 p.dom :=
        eqToHom_refl p.dom _
      have h2 : eqToHom (congrArg EqualizerPlotCat.dom
          (projPlotFunctor_comp_addPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂ q).symm) = 𝟙 q.dom :=
        eqToHom_refl q.dom _
      rw [h1, h2]; exact Category.id_comp f.hom' ▸ Category.comp_id f.hom' ▸ rfl
    · refine CategoryTheory.Functor.ext
        (addPlotFunctor_comp_projPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂)
        fun p q f ↦ PlotCat.Hom.ext ?_
      rw [PlotCat.hom'_comp, PlotCat.hom'_comp, PlotCat.eqToHom_hom', PlotCat.eqToHom_hom']
      have h1 : eqToHom (congrArg PlotCat.dom
          (addPlotFunctor_comp_projPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂ p)) = 𝟙 p.dom :=
        eqToHom_refl p.dom _
      have h2 : eqToHom (congrArg PlotCat.dom
          (addPlotFunctor_comp_projPlotFunctor_obj V V₁ V₂ hcompl h₁ h₂ q).symm) = 𝟙 q.dom :=
        eqToHom_refl q.dom _
      rw [h1, h2]; exact Category.id_comp f.hom' ▸ Category.comp_id f.hom' ▸ rfl

/-- Algebraic-and-smooth splitting of `V₁` and `V₂` is equivalent to the addition map
`V₁ × V₂ → V` extending to a `DSmoothLinearEquiv (V₁ × V₂) V`. -/
theorem dSmoothLinearEquiv_isCompl_iff :
    (∃ h : IsCompl V₁ V₂,
      DSmooth (V₁.projectionOnto V₂ h) ∧ DSmooth (V₂.projectionOnto V₁ h.symm)) ↔
      ∃ e : DSmoothLinearEquiv (V₁ × V₂) V,
        ∀ (x : V₁) (y : V₂), e (x, y) = (x : V) + (y : V) := by
  constructor
  · rintro ⟨h, h₁, h₂⟩; exact ⟨dSmoothLinearEquivOfIsCompl h h₁ h₂, fun _ _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    have hdisj : Disjoint V₁ V₂ := by
      rw [Submodule.disjoint_def]; intro v hv₁ hv₂
      exact congrArg Subtype.val (congrArg Prod.fst
        (EquivLike.injective e (by simp [he] : e (⟨v, hv₁⟩, 0) = e (0, ⟨v, hv₂⟩))))
    have hsum : ∀ v, ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := fun v ↦ by
      rw [← he (e.symm v).1 (e.symm v).2, e.apply_symm_apply v]
    have hcodisj : Codisjoint V₁ V₂ := by
      rw [codisjoint_iff, eq_top_iff]; intro v _
      exact hsum v ▸ Submodule.add_mem_sup (e.symm v).1.property (e.symm v).2.property
    have hcompl : IsCompl V₁ V₂ := ⟨hdisj, hcodisj⟩
    have hfst : ⇑(V₁.projectionOnto V₂ hcompl) = fun v ↦ (e.symm v).1 := funext fun v ↦ by
      have h := congrArg (V₁.projectionOnto V₂ hcompl) (hsum v)
      rwa [map_add, Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right, add_zero, eq_comm] at h
    have hsnd : ⇑(V₂.projectionOnto V₁ hcompl.symm) = fun v ↦ (e.symm v).2 := funext fun v ↦ by
      have h := congrArg (V₂.projectionOnto V₁ hcompl.symm) (hsum v)
      rwa [map_add, Submodule.projectionOnto_apply_right,
        Submodule.projectionOnto_apply_left, zero_add, eq_comm] at h
    exact ⟨hcompl, hfst ▸ dSmooth_fst.comp e.dSmooth_invFun,
      hsnd ▸ dSmooth_snd.comp e.dSmooth_invFun⟩

/-- Categorical equivalence of `addPlotFunctor` with `DSmoothLinearEquiv (V₁ × V₂) V` via the
addition map. -/
theorem addPlotFunctor_isCatIso_iff_dSmoothLinearEquiv :
    (∃ G : PlotCat V ⥤ EqualizerPlotCat V V₁ V₂,
      addPlotFunctor V V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor V V₁ V₂ = 𝟭 _) ↔
      ∃ e : DSmoothLinearEquiv (V₁ × V₂) V,
        ∀ (x : V₁) (y : V₂), e (x, y) = (x : V) + (y : V) :=
  (addPlotFunctor_isCatIso_iff V V₁ V₂).trans (dSmoothLinearEquiv_isCompl_iff V V₁ V₂)

end AddPlotFunctor

/-- On any fine diffeological vector space, every algebraic direct sum decomposition is smooth and
renders `addPlotFunctor` an isomorphism of categories. -/
theorem addPlotFunctor_isCatIso_of_isFine {V : Type u} [AddCommGroup V] [Module ℝ V]
    [DiffeologicalSpace V] [IsFineDiffeologicalVectorSpace V] {V₁ V₂ : Submodule ℝ V}
    (h : IsCompl V₁ V₂) :
    let : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
    ∃ G : PlotCat V ⥤ EqualizerPlotCat V V₁ V₂,
      addPlotFunctor V V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor V V₁ V₂ = 𝟭 _ := by
  let : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  exact (addPlotFunctor_isCatIso_iff V V₁ V₂).mpr ⟨h,
    IsFineDiffeologicalVectorSpace.dSmooth_linearMap (V₁.projectionOnto V₂ h),
    IsFineDiffeologicalVectorSpace.dSmooth_linearMap (V₂.projectionOnto V₁ h.symm)⟩

/-! ### 5. Nontrivial witnesses (`ℝ × ℝ`, non-splitting on `ℝ × ℝ`, and `ℝ ⊕ ℝ`) -/

section Witnesses

private lemma isCompl_prod_ker :
    IsCompl (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; rintro ⟨x, y⟩ hy hx; exact Prod.ext hx hy
  · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, y⟩ _
    rw [show (x, y) = (x, (0 : ℝ)) + ((0 : ℝ), y) by simp]
    exact Submodule.add_mem_sup (show ((x, (0 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) from rfl)
      (show (((0 : ℝ), y) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) from rfl)

/-- Positive witness on `ℝ × ℝ`: the coordinate subspaces `ℝ × {0}` and `{0} × ℝ` give a
smooth direct sum decomposition, so `addPlotFunctor` is an isomorphism of categories and yields a
`DSmoothLinearEquiv` with the product. -/
theorem exists_isCatIso_addPlotFunctor_prod_real :
    let V₁ := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
    let V₂ := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
    (∃ G : PlotCat (ℝ × ℝ) ⥤ EqualizerPlotCat (ℝ × ℝ) V₁ V₂,
      addPlotFunctor (ℝ × ℝ) V₁ V₂ ⋙ G = 𝟭 _ ∧ G ⋙ addPlotFunctor (ℝ × ℝ) V₁ V₂ = 𝟭 _) ∧
      ∃ e : DSmoothLinearEquiv (V₁ × V₂) (ℝ × ℝ),
        ∀ (x : V₁) (y : V₂), e (x, y) = (x : ℝ × ℝ) + (y : ℝ × ℝ) :=
  ⟨addPlotFunctor_isCatIso_of_isFine isCompl_prod_ker,
    (addPlotFunctor_isCatIso_iff_dSmoothLinearEquiv (ℝ × ℝ) _ _).mp
      (addPlotFunctor_isCatIso_of_isFine isCompl_prod_ker)⟩

/-- Negative non-splitting witness on `ℝ × ℝ`: pulling back the standard diffeology on `ℝ` along
`(x, y) ↦ x - y` equips `ℝ × ℝ` with a diffeological vector space structure whose coordinate
subspaces `ℝ × {0}` and `{0} × ℝ` are both linearly diffeomorphic to `ℝ` and form an algebraic
direct sum, yet `addPlotFunctor` is not an isomorphism of categories. -/
theorem exists_nonSplitting_diffeology_prod_real :
    let V₁ := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
    let V₂ := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
    ∃ (d : DiffeologicalSpace (ℝ × ℝ)) (hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d),
      IsCompl V₁ V₂ ∧
      Nonempty (@DSmoothLinearEquiv V₁ ℝ _ _
        (@TauCeti.Diffeology.instDiffeologicalSpaceSubtype (ℝ × ℝ) d (· ∈ V₁)) _ _ _) ∧
      Nonempty (@DSmoothLinearEquiv V₂ ℝ _ _
        (@TauCeti.Diffeology.instDiffeologicalSpaceSubtype (ℝ × ℝ) d (· ∈ V₂)) _ _ _) ∧
      ¬ ∃ G : @PlotCat (ℝ × ℝ) d ⥤ @EqualizerPlotCat (ℝ × ℝ) _ _ d V₁ V₂,
        @addPlotFunctor (ℝ × ℝ) _ _ d hd V₁ V₂ ⋙ G = 𝟭 _ ∧
          G ⋙ @addPlotFunctor (ℝ × ℝ) _ _ d hd V₁ V₂ = 𝟭 _ := by
  let V₁ := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  let V₂ := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
  let φ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
  let d : DiffeologicalSpace (ℝ × ℝ) := inducedDiffeology φ
  let hd : @IsDiffeologicalModule ℝ (ℝ × ℝ) _ _ _ _ d := isDiffeologicalModule_induced_linearMap φ
  refine ⟨d, hd, isCompl_prod_ker, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact
      { toLinearEquiv :=
          { toFun := fun u ↦ u.val.1, invFun := fun x ↦ ⟨(x, 0), rfl⟩
            left_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm hy))
            right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        dSmooth_toFun := fun n p hp ↦ by
          rw [show (fun u : V₁ ↦ u.val.1) ∘ p = φ ∘ Subtype.val ∘ p from funext fun z ↦ by
            have hz : (p z).val.2 = 0 := (p z).property; dsimp [φ]; rw [hz, sub_zero]]
          exact (@isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ n _).mp
            ((@isPlot_subtype_iff (ℝ × ℝ) d (· ∈ V₁) n p).mp hp)
        dSmooth_invFun := fun n q hq ↦ by
          rw [@isPlot_subtype_iff (ℝ × ℝ) d (· ∈ V₁), @isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ,
            show (φ ∘ Subtype.val ∘ (fun x : ℝ ↦ (⟨(x, 0), rfl⟩ : V₁)) ∘ q) = q from
              funext fun z ↦ by simp [φ]]
          exact hq }
  · exact
      { toLinearEquiv :=
          { toFun := fun u ↦ u.val.2, invFun := fun y ↦ ⟨(0, y), rfl⟩
            left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ Subtype.ext (Prod.ext (Eq.symm hx) rfl)
            right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        dSmooth_toFun := fun n p hp ↦ by
          rw [show (fun u : V₂ ↦ u.val.2) ∘ p =
              Neg.neg ∘ (φ ∘ Subtype.val ∘ p) from funext fun z ↦ by
            have hz : (p z).val.1 = 0 := (p z).property; dsimp [φ]; rw [hz, zero_sub, neg_neg]]
          exact dSmooth_neg n _ ((@isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ n _).mp
            ((@isPlot_subtype_iff (ℝ × ℝ) d (· ∈ V₂) n p).mp hp))
        dSmooth_invFun := fun n q hq ↦ by
          rw [@isPlot_subtype_iff (ℝ × ℝ) d (· ∈ V₂), @isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ,
            show (φ ∘ Subtype.val ∘ (fun y : ℝ ↦ (⟨(0, y), rfl⟩ : V₂)) ∘ q) = Neg.neg ∘ q from
              funext fun z ↦ by simp [φ]]
          exact dSmooth_neg n q hq }
  · rw [@addPlotFunctor_isCatIso_iff (ℝ × ℝ) _ _ d hd V₁ V₂]
    rintro ⟨hcompl, hπ₁, _⟩
    classical
    let p : EuclideanSpace ℝ (Fin 1) → ℝ × ℝ := fun z ↦ if z 0 = 0 then (1, 1) else (0, 0)
    have hp : @IsPlot (ℝ × ℝ) d 1 p := by
      rw [@isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ,
        show φ ∘ p = fun _ ↦ (0 : ℝ) from
          funext fun z ↦ by by_cases hz : z 0 = 0 <;> simp [φ, p, hz]]
      exact isPlot_const
    have hcont : Continuous (φ ∘ Subtype.val ∘ V₁.projectionOnto V₂ hcompl ∘ p) :=
      ((@isPlot_inducedDiffeology_iff ℝ (ℝ × ℝ) _ φ 1 _).mp
        ((@isPlot_subtype_iff (ℝ × ℝ) d (· ∈ V₁) 1 _).mp (hπ₁ 1 p hp))).contDiff.continuous
    have hval : ∀ z : EuclideanSpace ℝ (Fin 1),
        (φ ∘ Subtype.val ∘ V₁.projectionOnto V₂ hcompl ∘ p) z = if z = 0 then 1 else 0 := fun z ↦ by
      by_cases hz : z = 0
      · have hproj11 : (V₁.projectionOnto V₂ hcompl (1, 1) : ℝ × ℝ) = (1, 0) := by
          have h := congrArg (V₁.projectionOnto V₂ hcompl)
            (by simp : ((1, 1) : ℝ × ℝ) = (⟨(1, 0), rfl⟩ : V₁).val + (⟨(0, 1), rfl⟩ : V₂).val)
          rw [map_add, Submodule.projectionOnto_apply_left,
            Submodule.projectionOnto_apply_right, add_zero] at h
          exact congrArg Subtype.val h
        simp [hz, p, hproj11, φ]
      · have hz0 : z 0 ≠ 0 := fun h ↦ hz (by ext i; fin_cases i; exact h)
        have hproj0 : (V₁.projectionOnto V₂ hcompl (0, 0) : ℝ × ℝ) = (0, 0) :=
          congrArg Subtype.val (map_zero _)
        simp [hz, p, hz0, hproj0, φ]
    have hpre : (φ ∘ Subtype.val ∘ V₁.projectionOnto V₂ hcompl ∘ p) ⁻¹' ({0}ᶜ : Set ℝ) =
        ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext z; rw [mem_preimage, hval z]; by_cases hz : z = 0 <;> simp [hz]
    exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1)) (hpre ▸ hcont.isOpen_preimage _
      isOpen_compl_singleton)

private lemma plotCat_sum_lift {X S : Type u} [DiffeologicalSpace X] [DiffeologicalSpace S]
    (p : PlotCat S) (hne : Nonempty p.dom.opens) (inj : DSmoothMap X S)
    (hinj : IsInduction inj) (hsub : ∀ x : p.dom.opens, p.map x ∈ range inj) :
    ∃ q : PlotCat X, q.dom = p.dom ∧ (PlotCat.postcomp inj).obj q = p := by
  classical
  obtain ⟨x₀⟩ := hne; obtain ⟨y₀, _⟩ := hsub x₀
  let g : p.dom.opens → X := fun x ↦ if hx : p.map x ∈ range inj then hx.choose else y₀
  have hcomp : ⇑inj ∘ g = p.map := funext fun x ↦ by
    have hx := hsub x; have hg : g x = hx.choose := dite_eq_left hx
    rw [Function.comp_apply, hg]; exact hx.choose_spec
  exact ⟨⟨p.dom, ⟨g, hinj.dSmooth_iff.mpr (hcomp.symm ▸ p.map.dSmooth)⟩⟩, rfl,
    PlotCat.ext rfl (heq_of_eq (DSmoothMap.ext (congrFun hcomp)))⟩

/-- Connected-domain factorization for `PlotCat (X ⊕ Y)`: every plot on a nonempty preconnected
open domain factors through `DSmoothMap.inl` or `DSmoothMap.inr`. -/
theorem plotCat_sum_factorization {X Y : Type u} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (p : PlotCat (X ⊕ Y))
    (hconn : _root_.IsPreconnected (p.dom.opens : Set (EuclideanSpace ℝ (Fin p.dom.dim))))
    (hne : (p.dom.opens : Set (EuclideanSpace ℝ (Fin p.dom.dim))).Nonempty) :
    (∃ q : PlotCat X, q.dom = p.dom ∧ (PlotCat.postcomp DSmoothMap.inl).obj q = p) ∨
      (∃ q : PlotCat Y, q.dom = p.dom ∧ (PlotCat.postcomp DSmoothMap.inr).obj q = p) := by
  have hne' : Nonempty p.dom.opens := ⟨⟨hne.some, hne.some_mem⟩⟩
  have hpre : PreconnectedSpace p.dom.opens := isPreconnected_iff_preconnectedSpace.mp hconn
  have hcont : Continuous[inferInstance, @dTopology (X ⊕ Y) _] p.map := by
    have hc := p.map.continuous
    rwa [dTopology_subtype_of_isOpen p.dom.opens.isOpen,
      IsDTopologyCompatible.dTop_eq (EuclideanSpace ℝ (Fin p.dom.dim))] at hc
  rw [continuous_def] at hcont
  have hUL_open : IsOpen[@dTopology (X ⊕ Y) _] (range (Sum.inl : X → X ⊕ Y)) := by
    rw [@dTopology_sum X Y _ _, @isOpen_sum_iff X Y dTopology dTopology]
    exact ⟨by simp [preimage_range], by simp⟩
  have hUR_open : IsOpen[@dTopology (X ⊕ Y) _] (range (Sum.inr : Y → X ⊕ Y)) := by
    rw [@dTopology_sum X Y _ _, @isOpen_sum_iff X Y dTopology dTopology]
    exact ⟨by simp, by simp [preimage_range]⟩
  have hcover : (p.map ⁻¹' range Sum.inl) ∪ (p.map ⁻¹' range Sum.inr) = univ :=
    eq_univ_iff_forall.mpr fun x ↦ by
      rcases hpx : p.map x with a | b
      · exact Or.inl ⟨a, hpx.symm⟩
      · exact Or.inr ⟨b, hpx.symm⟩
  have hdisj : Disjoint (p.map ⁻¹' range Sum.inl) (p.map ⁻¹' range Sum.inr) :=
    Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ by cases ha.trans hb.symm
  rcases hpre.isPreconnected_univ.subset_or_subset (hcont _ hUL_open) (hcont _ hUR_open)
      (hdisj.mono Subset.rfl Subset.rfl) (hcover ▸ subset_rfl) with hsubL | hsubR
  · exact Or.inl (plotCat_sum_lift p hne' DSmoothMap.inl isInduction_inl fun x ↦ hsubL (mem_univ x))
  · exact Or.inr (plotCat_sum_lift p hne' DSmoothMap.inr isInduction_inr fun x ↦ hsubR (mem_univ x))

/-- Witness on `ℝ ⊕ ℝ`: no plot in `PlotCat ℝ` with nonempty domain admits a morphism from its
`inl`-image to any `inr`-image inside `PlotCat (ℝ ⊕ ℝ)`. -/
theorem isEmpty_hom_plotCat_sum_inl_inr (p q : PlotCat ℝ)
    (hne : (p.dom.opens : Set (EuclideanSpace ℝ (Fin p.dom.dim))).Nonempty) :
    IsEmpty (((PlotCat.postcomp DSmoothMap.inl).obj p : PlotCat (ℝ ⊕ ℝ)) ⟶
      (PlotCat.postcomp DSmoothMap.inr).obj q) :=
  ⟨fun f ↦ by
    obtain ⟨x₀, hx₀⟩ := hne
    have h : (Sum.inr (q.map (f.hom'.hom ⟨x₀, hx₀⟩)) : ℝ ⊕ ℝ) = Sum.inl (p.map ⟨x₀, hx₀⟩) :=
      DFunLike.congr_fun f.comm ⟨x₀, hx₀⟩
    cases h⟩

end Witnesses

end Diffeology
