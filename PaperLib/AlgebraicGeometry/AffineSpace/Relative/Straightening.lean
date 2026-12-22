module

public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Charts
public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.GraphIdeal

import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Scheme Sections, Translations, and Geometric Section Straightening

Given a base scheme $S$ and an index type $n$, any coordinate tuple $v \colon n \to \Gamma(S, \top)$
determines a *coordinate section* `coordSection v : S ⟶ 𝔸(n; S)` (with `zeroSection n S` at
$v = 0$) and a *fiberwise translation* `translate v : 𝔸(n; S) ⟶ 𝔸(n; S)` over $S$. For two
coordinate index types $n_1, n_2$ and $\sigma \colon n_2 \to \Gamma(\mathbb{A}(n_1; S), \top)$, we
construct the *section graph morphism* `sectionGraph σ : 𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` (with
`relativeZeroSection n₁ n₂ S` at $\sigma = 0$) and the *scheme-theoretic section-straightening
endomorphism* `sectionStraightening σ : 𝔸(n₁ ⊕ n₂; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` fixing the $n_1$-coordinates
and subtracting `(reindex Sum.inl S).appTop (σ j)` from each $n_2$-coordinate.

Building on `Charts`, `GraphIdeal`, and `TauCeti.AlgebraicGeometry.IdealSheaf.Section`, we prove:
(1) `coordSectionEquiv` identifies $n \to \Gamma(S, \top)$ with sections of `𝔸(n; S) ↘ S`, stable
under pullback (`isPullback_coordSection_map`), factoring over `Spec (.of A)` via
`MvPolynomial.aeval` (`coordSection_spec_eq`), forming closed immersions
(`isClosedImmersion_coordSection`) determined by both their vanishing ideal sheaves and
global-section kernels; (2) `translate` gives an additive $S$-automorphism action intertwined over
`Spec (.of A)` with `PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom`; (3) `sumIsoHom`
intertwines `sectionStraightening σ` and `sectionGraph σ` with `translate (-σ)` and
`coordSection σ` over `𝔸(n₁; S)`, rectifying closed-immersion section graphs onto
`relativeZeroSection`; and (4) over `Spec (.of ℤ)` on `Fin 2`, `coordSection 1` and `zeroSection`
have distinct vanishing ideal sheaves and are rectified by `translate (-1)`.

## Main declarations

* `PaperLib.AlgebraicGeometry.AffineSpace.coordSection`,
  `PaperLib.AlgebraicGeometry.AffineSpace.zeroSection`,
  `PaperLib.AlgebraicGeometry.AffineSpace.translate`,
  `PaperLib.AlgebraicGeometry.AffineSpace.translateIso`,
  `PaperLib.AlgebraicGeometry.AffineSpace.translateAsOverIso`: coordinate sections and translations
  on `𝔸(n; S)` and `𝔸(n; S).asOver S`.
* `PaperLib.AlgebraicGeometry.AffineSpace.sectionGraph`,
  `PaperLib.AlgebraicGeometry.AffineSpace.relativeZeroSection`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionStraightening`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionStraighteningIso`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionStraighteningAsOverIso`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionStraighteningOverLeftIso`: relative section graphs
  and scheme-theoretic section straightening over $S$ and over `𝔸(n₁; S)`.
* `PaperLib.AlgebraicGeometry.AffineSpace.coordSectionEquiv`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isPullback_coordSection_map`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isClosedImmersion_coordSection`,
  `PaperLib.AlgebraicGeometry.AffineSpace.coordSection_spec_eq`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ker_coordSection_eq_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ker_coordSection_appTop_eq_iff`: section bijection, base
  change, closed-immersion structure, affine `aeval` comparison, and kernel injectivity.
* `PaperLib.AlgebraicGeometry.AffineSpace.translate_neg_specIso_hom`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sumIsoHom_sectionStraightening`,
  `PaperLib.AlgebraicGeometry.AffineSpace.coordSection_sumIsoHom`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isClosedImmersion_sectionGraph`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ker_sectionGraph_eq_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionGraph_sectionStraightening`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sectionGraph_sectionStraightening_self`,
  `PaperLib.AlgebraicGeometry.AffineSpace.coordSection_one_ne_zeroSection_spec_int`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ker_coordSection_one_ne_ker_zeroSection_spec_int`,
  `PaperLib.AlgebraicGeometry.AffineSpace.coordSection_one_translate_neg_one_spec_int`: affine
  polynomial intertwining, iterated-sum rectification of section graphs, and `Spec (.of ℤ)`
  witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace

namespace PaperLib.AlgebraicGeometry.AffineSpace

universe u

private lemma spec_map_appTop_ΓSpecIso_inv {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (φ r) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r).symm

/-! ### 1. Coordinate Sections, Translations, and Relative Section Straightening -/

section Definitions

/-- The coordinate section `S ⟶ 𝔸(n; S)` of `𝔸(n; S) ↘ S` determined by an `n`-tuple
`v : n → Γ(S, ⊤)` of global regular functions on `S`. -/
noncomputable def coordSection {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    S ⟶ 𝔸(n; S) :=
  homOfVector (𝟙 S) v

/-- Definitional characterization of `coordSection`. -/
lemma coordSection_def {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    coordSection v = homOfVector (𝟙 S) v := by rfl

/-- `coordSection v` is a section of the canonical structure projection `𝔸(n; S) ↘ S`. -/
@[simp, reassoc]
lemma coordSection_over {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    coordSection v ≫ 𝔸(n; S) ↘ S = 𝟙 S := by
  rw [coordSection_def, homOfVector_over]

/-- Pulling back the `i`-th coordinate `coord S i` along `coordSection v` recovers `v i`. -/
@[simp]
lemma coordSection_appTop_coord {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) (i : n) :
    (coordSection v).appTop (coord S i) = v i := by
  rw [coordSection_def, homOfVector_appTop_coord]

/-- The zero coordinate section `S ⟶ 𝔸(n; S)` corresponding to the zero tuple `0 : n → Γ(S, ⊤)`. -/
noncomputable def zeroSection (n : Type u) (S : Scheme.{u}) : S ⟶ 𝔸(n; S) :=
  coordSection (0 : n → Γ(S, ⊤))

/-- Definitional characterization of `zeroSection`. -/
lemma zeroSection_def (n : Type u) (S : Scheme.{u}) :
    zeroSection n S = coordSection (0 : n → Γ(S, ⊤)) := by rfl

/-- Evaluating `coordSection` at the zero tuple `0` gives `zeroSection n S`. -/
lemma coordSection_zero (n : Type u) (S : Scheme.{u}) :
    coordSection (0 : n → Γ(S, ⊤)) = zeroSection n S := by rfl

/-- `zeroSection n S` is a section of the canonical structure projection `𝔸(n; S) ↘ S`. -/
@[simp, reassoc]
lemma zeroSection_over (n : Type u) (S : Scheme.{u}) :
    zeroSection n S ≫ 𝔸(n; S) ↘ S = 𝟙 S := by
  rw [zeroSection_def, coordSection_over]

/-- Pulling back any coordinate `coord S i` along `zeroSection n S` yields `0`. -/
@[simp]
lemma zeroSection_appTop_coord (n : Type u) (S : Scheme.{u}) (i : n) :
    (zeroSection n S).appTop (coord S i) = 0 := by
  rw [zeroSection_def, coordSection_appTop_coord, Pi.zero_apply]

/-- The fiberwise `S`-translation endomorphism `𝔸(n; S) ⟶ 𝔸(n; S)` associated to a coordinate
tuple `v : n → Γ(S, ⊤)`, pulling back each coordinate `coord S i` to
`coord S i + (𝔸(n; S) ↘ S).appTop (v i)`. -/
noncomputable def translate {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (fun i ↦ coord S i + (𝔸(n; S) ↘ S).appTop (v i))

/-- Definitional characterization of `translate`. -/
lemma translate_def {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    translate v =
      homOfVector (𝔸(n; S) ↘ S) (fun i ↦ coord S i + (𝔸(n; S) ↘ S).appTop (v i)) := by rfl

/-- `translate v` commutes with the canonical structure morphism `𝔸(n; S) ↘ S`. -/
@[simp, reassoc]
lemma translate_over {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    translate v ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S := by
  rw [translate_def, homOfVector_over]

/-- `translate v` pulls back `coord S i` to `coord S i + (𝔸(n; S) ↘ S).appTop (v i)`. -/
@[simp]
lemma translate_appTop_coord {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) (i : n) :
    (translate v).appTop (coord S i) = coord S i + (𝔸(n; S) ↘ S).appTop (v i) := by
  rw [translate_def, homOfVector_appTop_coord]

/-- Translating by the zero tuple `0` is the identity morphism on `𝔸(n; S)`. -/
@[simp]
lemma translate_zero {n : Type u} {S : Scheme.{u}} :
    translate (0 : n → Γ(S, ⊤)) = 𝟙 𝔸(n; S) := by
  apply hom_ext
  · rw [translate_over, Category.id_comp]
  · intro i
    rw [translate_appTop_coord, Pi.zero_apply, map_zero, add_zero, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]

/-- Composing `translate v` followed by `translate w` equals `translate (v + w)`. -/
@[reassoc (attr := simp)]
lemma translate_comp {n : Type u} {S : Scheme.{u}} (v w : n → Γ(S, ⊤)) :
    translate v ≫ translate w = translate (v + w) := by
  apply hom_ext
  · rw [Category.assoc, translate_over, translate_over, translate_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translate_appTop_coord, map_add,
      translate_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, translate_over, translate_appTop_coord,
        Pi.add_apply, map_add,
      add_assoc]

/-- Composing `translate v` with `translate (-v)` yields the identity on `𝔸(n; S)`. -/
lemma translate_neg_cancel {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    translate v ≫ translate (-v) = 𝟙 𝔸(n; S) := by
  rw [translate_comp, add_neg_cancel, translate_zero]

/-- Composing `translate (-v)` with `translate v` yields the identity on `𝔸(n; S)`. -/
lemma translate_cancel_neg {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    translate (-v) ≫ translate v = 𝟙 𝔸(n; S) := by
  rw [translate_comp, neg_add_cancel, translate_zero]

/-- The `S`-automorphism of `𝔸(n; S)` induced by fiberwise translation along `v : n → Γ(S, ⊤)`,
with inverse `translate (-v)`. -/
@[expose, simps]
noncomputable def translateIso {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    𝔸(n; S) ≅ 𝔸(n; S) where
  hom := translate v
  inv := translate (-v)
  hom_inv_id := translate_neg_cancel v
  inv_hom_id := translate_cancel_neg v

/-- Fiberwise translation `translate v` bundled as an endomorphism of `𝔸(n; S).asOver S` in the
slice category `Over S`. -/
noncomputable def translateAsOver {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    𝔸(n; S).asOver S ⟶ 𝔸(n; S).asOver S :=
  Over.homMk (translate v) (translate_over v)

/-- Definitional characterization of `translateAsOver`. -/
lemma translateAsOver_def {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    translateAsOver v = Over.homMk (translate v) (translate_over v) := by rfl

/-- The underlying scheme morphism of `translateAsOver v` is `translate v`. -/
@[simp]
lemma translateAsOver_left {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    (translateAsOver v).left = translate v := by rfl

/-- Translating by `0` in `Over S` is the identity morphism on `𝔸(n; S).asOver S`. -/
@[simp]
lemma translateAsOver_zero {n : Type u} {S : Scheme.{u}} :
    translateAsOver (0 : n → Γ(S, ⊤)) = 𝟙 (𝔸(n; S).asOver S) := by
  ext1
  rw [translateAsOver_left, Over.id_left, translate_zero]
  rfl

/-- Additive composition law for `translateAsOver` in `Over S`. -/
@[reassoc (attr := simp)]
lemma translateAsOver_comp {n : Type u} {S : Scheme.{u}} (v w : n → Γ(S, ⊤)) :
    translateAsOver v ≫ translateAsOver w = translateAsOver (v + w) := by
  ext1
  exact translate_comp v w

/-- Fiberwise translation along `v : n → Γ(S, ⊤)` bundled as an automorphism of
`𝔸(n; S).asOver S` in `Over S`. -/
@[expose, simps]
noncomputable def translateAsOverIso {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    𝔸(n; S).asOver S ≅ 𝔸(n; S).asOver S where
  hom := translateAsOver v
  inv := translateAsOver (-v)
  hom_inv_id := (translateAsOver_comp v (-v)).trans
    ((congrArg translateAsOver (add_neg_cancel v)).trans translateAsOver_zero)
  inv_hom_id := (translateAsOver_comp (-v) v).trans
    ((congrArg translateAsOver (neg_add_cancel v)).trans translateAsOver_zero)

/-- Given a tuple `σ : n₂ → Γ(𝔸(n₁; S), ⊤)` of global functions on `𝔸(n₁; S)`, `sectionGraph σ`
is the relative section graph morphism `𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` of the first-factor projection
`reindex Sum.inl S`. -/
noncomputable def sectionGraph {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) : 𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S) :=
  homOfVector (𝔸(n₁; S) ↘ S) (Sum.elim (coord S) σ)

/-- Definitional characterization of `sectionGraph`. -/
lemma sectionGraph_def {n₁ n₂ : Type u} {S : Scheme.{u}} (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph σ = homOfVector (𝔸(n₁; S) ↘ S) (Sum.elim (coord S) σ) := by rfl

/-- `sectionGraph σ` commutes with the canonical structure morphisms to `S`. -/
@[simp, reassoc]
lemma sectionGraph_over {n₁ n₂ : Type u} {S : Scheme.{u}} (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph σ ≫ 𝔸(n₁ ⊕ n₂; S) ↘ S = 𝔸(n₁; S) ↘ S := by
  rw [sectionGraph_def, homOfVector_over]

/-- `sectionGraph σ` pulls back a left-summand coordinate `coord S (.inl i)` to `coord S i`. -/
@[simp]
lemma sectionGraph_appTop_coord_inl {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) (i : n₁) :
    (sectionGraph σ).appTop (coord S (.inl i)) = coord S i := by
  rw [sectionGraph_def, homOfVector_appTop_coord, Sum.elim_inl]

/-- `sectionGraph σ` pulls back a right-summand coordinate `coord S (.inr j)` to `σ j`. -/
@[simp]
lemma sectionGraph_appTop_coord_inr {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) (j : n₂) :
    (sectionGraph σ).appTop (coord S (.inr j)) = σ j := by
  rw [sectionGraph_def, homOfVector_appTop_coord, Sum.elim_inr]

/-- `sectionGraph σ` is a section of the first-factor projection `reindex Sum.inl S`. -/
@[reassoc (attr := simp)]
lemma sectionGraph_reindex_inl {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph σ ≫ reindex Sum.inl S = 𝟙 𝔸(n₁; S) := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, sectionGraph_over, Category.id_comp]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      sectionGraph_appTop_coord_inl, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- The relative zero section `𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` setting all `n₂`-coordinates to `0`. -/
noncomputable def relativeZeroSection (n₁ n₂ : Type u) (S : Scheme.{u}) :
    𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S) :=
  sectionGraph (0 : n₂ → Γ(𝔸(n₁; S), ⊤))

/-- Definitional characterization of `relativeZeroSection`. -/
lemma relativeZeroSection_def (n₁ n₂ : Type u) (S : Scheme.{u}) :
    relativeZeroSection n₁ n₂ S = sectionGraph (0 : n₂ → Γ(𝔸(n₁; S), ⊤)) := by rfl

/-- Evaluating `sectionGraph` at the zero tuple `0` gives `relativeZeroSection n₁ n₂ S`. -/
lemma sectionGraph_zero (n₁ n₂ : Type u) (S : Scheme.{u}) :
    sectionGraph (0 : n₂ → Γ(𝔸(n₁; S), ⊤)) = relativeZeroSection n₁ n₂ S := by rfl

/-- `relativeZeroSection n₁ n₂ S` commutes with the canonical projections to `S`. -/
@[simp, reassoc]
lemma relativeZeroSection_over (n₁ n₂ : Type u) (S : Scheme.{u}) :
    relativeZeroSection n₁ n₂ S ≫ 𝔸(n₁ ⊕ n₂; S) ↘ S = 𝔸(n₁; S) ↘ S := by
  rw [relativeZeroSection_def, sectionGraph_over]

/-- `relativeZeroSection n₁ n₂ S` pulls back `coord S (.inl i)` to `coord S i`. -/
@[simp]
lemma relativeZeroSection_appTop_coord_inl (n₁ n₂ : Type u) (S : Scheme.{u}) (i : n₁) :
    (relativeZeroSection n₁ n₂ S).appTop (coord S (.inl i)) = coord S i := by
  rw [relativeZeroSection_def, sectionGraph_appTop_coord_inl]

/-- `relativeZeroSection n₁ n₂ S` pulls back `coord S (.inr j)` to `0`. -/
@[simp]
lemma relativeZeroSection_appTop_coord_inr (n₁ n₂ : Type u) (S : Scheme.{u}) (j : n₂) :
    (relativeZeroSection n₁ n₂ S).appTop (coord S (.inr j)) = 0 := by
  rw [relativeZeroSection_def, sectionGraph_appTop_coord_inr, Pi.zero_apply]

/-- `relativeZeroSection n₁ n₂ S` is a section of `reindex Sum.inl S`. -/
@[reassoc (attr := simp)]
lemma relativeZeroSection_reindex_inl (n₁ n₂ : Type u) (S : Scheme.{u}) :
    relativeZeroSection n₁ n₂ S ≫ reindex Sum.inl S = 𝟙 𝔸(n₁; S) := by
  rw [relativeZeroSection_def, sectionGraph_reindex_inl]

/-- The scheme-theoretic section-straightening endomorphism `𝔸(n₁ ⊕ n₂; S) ⟶ 𝔸(n₁ ⊕ n₂; S)`
associated to `σ : n₂ → Γ(𝔸(n₁; S), ⊤)`, fixing the `n₁`-coordinates and subtracting the pullback
`(reindex Sum.inl S).appTop (σ j)` from each `n₂`-coordinate `coord S (.inr j)`. -/
noncomputable def sectionStraightening {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) : 𝔸(n₁ ⊕ n₂; S) ⟶ 𝔸(n₁ ⊕ n₂; S) :=
  homOfVector (𝔸(n₁ ⊕ n₂; S) ↘ S)
    (Sum.elim (fun i ↦ coord S (.inl i))
      (fun j ↦ coord S (.inr j) - (reindex Sum.inl S).appTop (σ j)))

/-- Definitional characterization of `sectionStraightening`. -/
lemma sectionStraightening_def {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening σ =
      homOfVector (𝔸(n₁ ⊕ n₂; S) ↘ S)
        (Sum.elim (fun i ↦ coord S (.inl i))
          (fun j ↦ coord S (.inr j) - (reindex Sum.inl S).appTop (σ j))) := by rfl

/-- `sectionStraightening σ` commutes with the canonical structure morphism `𝔸(n₁ ⊕ n₂; S) ↘ S`. -/
@[simp, reassoc]
lemma sectionStraightening_over {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening σ ≫ 𝔸(n₁ ⊕ n₂; S) ↘ S = 𝔸(n₁ ⊕ n₂; S) ↘ S := by
  rw [sectionStraightening_def, homOfVector_over]

/-- `sectionStraightening σ` fixes each left-summand coordinate `coord S (.inl i)`. -/
@[simp]
lemma sectionStraightening_appTop_coord_inl {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) (i : n₁) :
    (sectionStraightening σ).appTop (coord S (.inl i)) = coord S (.inl i) := by
  rw [sectionStraightening_def, homOfVector_appTop_coord, Sum.elim_inl]

/-- `sectionStraightening σ` pulls back `coord S (.inr j)` to
`coord S (.inr j) - (reindex Sum.inl S).appTop (σ j)`. -/
@[simp]
lemma sectionStraightening_appTop_coord_inr {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) (j : n₂) :
    (sectionStraightening σ).appTop (coord S (.inr j)) =
      coord S (.inr j) - (reindex Sum.inl S).appTop (σ j) := by
  rw [sectionStraightening_def, homOfVector_appTop_coord, Sum.elim_inr]

/-- `sectionStraightening σ` commutes with the first-factor projection `reindex Sum.inl S`. -/
@[reassoc (attr := simp)]
lemma sectionStraightening_reindex_inl {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening σ ≫ reindex Sum.inl S = reindex Sum.inl S := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, sectionStraightening_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      sectionStraightening_appTop_coord_inl]

/-- Straightening along the zero tuple `0` is the identity morphism on `𝔸(n₁ ⊕ n₂; S)`. -/
@[simp]
lemma sectionStraightening_zero {n₁ n₂ : Type u} {S : Scheme.{u}} :
    sectionStraightening (0 : n₂ → Γ(𝔸(n₁; S), ⊤)) = 𝟙 𝔸(n₁ ⊕ n₂; S) := by
  apply hom_ext
  · rw [sectionStraightening_over, Category.id_comp]
  · rintro (i | j)
    · rw [sectionStraightening_appTop_coord_inl, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    · rw [sectionStraightening_appTop_coord_inr, Pi.zero_apply, map_zero, sub_zero,
        Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- Composing `sectionStraightening σ₁` followed by `sectionStraightening σ₂` equals
`sectionStraightening (σ₁ + σ₂)`. -/
@[reassoc (attr := simp)]
lemma sectionStraightening_comp {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ₁ σ₂ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening σ₁ ≫ sectionStraightening σ₂ = sectionStraightening (σ₁ + σ₂) := by
  apply hom_ext
  · rw [Category.assoc, sectionStraightening_over, sectionStraightening_over,
      sectionStraightening_over]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sectionStraightening_appTop_coord_inl,
        sectionStraightening_appTop_coord_inl, sectionStraightening_appTop_coord_inl]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sectionStraightening_appTop_coord_inr,
        map_sub,
        sectionStraightening_appTop_coord_inr, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        sectionStraightening_reindex_inl, sectionStraightening_appTop_coord_inr, Pi.add_apply,
        map_add, sub_sub]

/-- Composing `sectionStraightening σ` with `sectionStraightening (-σ)` yields the identity on
`𝔸(n₁ ⊕ n₂; S)`. -/
lemma sectionStraightening_neg_cancel {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening σ ≫ sectionStraightening (-σ) = 𝟙 𝔸(n₁ ⊕ n₂; S) := by
  rw [sectionStraightening_comp, add_neg_cancel, sectionStraightening_zero]

/-- Composing `sectionStraightening (-σ)` with `sectionStraightening σ` yields the identity on
`𝔸(n₁ ⊕ n₂; S)`. -/
lemma sectionStraightening_cancel_neg {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraightening (-σ) ≫ sectionStraightening σ = 𝟙 𝔸(n₁ ⊕ n₂; S) := by
  rw [sectionStraightening_comp, neg_add_cancel, sectionStraightening_zero]

/-- The scheme-theoretic section-straightening automorphism of `𝔸(n₁ ⊕ n₂; S)` associated to
`σ : n₂ → Γ(𝔸(n₁; S), ⊤)`, with inverse `sectionStraightening (-σ)`. -/
@[expose, simps]
noncomputable def sectionStraighteningIso {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) : 𝔸(n₁ ⊕ n₂; S) ≅ 𝔸(n₁ ⊕ n₂; S) where
  hom := sectionStraightening σ
  inv := sectionStraightening (-σ)
  hom_inv_id := sectionStraightening_neg_cancel σ
  inv_hom_id := sectionStraightening_cancel_neg σ

/-- `sectionStraightening σ` bundled as an endomorphism of `𝔸(n₁ ⊕ n₂; S).asOver S` in `Over S`. -/
noncomputable def sectionStraighteningAsOver {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    𝔸(n₁ ⊕ n₂; S).asOver S ⟶ 𝔸(n₁ ⊕ n₂; S).asOver S :=
  Over.homMk (sectionStraightening σ) (sectionStraightening_over σ)

/-- Definitional characterization of `sectionStraighteningAsOver`. -/
lemma sectionStraighteningAsOver_def {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraighteningAsOver σ =
      Over.homMk (sectionStraightening σ) (sectionStraightening_over σ) := by rfl

/-- The underlying scheme morphism of `sectionStraighteningAsOver σ` is `sectionStraightening σ`. -/
@[simp]
lemma sectionStraighteningAsOver_left {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    (sectionStraighteningAsOver σ).left = sectionStraightening σ := by rfl

/-- `sectionStraighteningAsOver` at `0` is the identity in `Over S`. -/
@[simp]
lemma sectionStraighteningAsOver_zero {n₁ n₂ : Type u} {S : Scheme.{u}} :
    sectionStraighteningAsOver (0 : n₂ → Γ(𝔸(n₁; S), ⊤)) = 𝟙 (𝔸(n₁ ⊕ n₂; S).asOver S) := by
  ext1
  rw [sectionStraighteningAsOver_left, Over.id_left, sectionStraightening_zero]
  rfl

/-- Additive composition law for `sectionStraighteningAsOver` in `Over S`. -/
@[reassoc (attr := simp)]
lemma sectionStraighteningAsOver_comp {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ₁ σ₂ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraighteningAsOver σ₁ ≫ sectionStraighteningAsOver σ₂ =
      sectionStraighteningAsOver (σ₁ + σ₂) := by
  ext1
  exact sectionStraightening_comp σ₁ σ₂

/-- `sectionStraightening σ` bundled as an automorphism of `𝔸(n₁ ⊕ n₂; S).asOver S` in `Over S`. -/
@[expose, simps]
noncomputable def sectionStraighteningAsOverIso {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    𝔸(n₁ ⊕ n₂; S).asOver S ≅ 𝔸(n₁ ⊕ n₂; S).asOver S where
  hom := sectionStraighteningAsOver σ
  inv := sectionStraighteningAsOver (-σ)
  hom_inv_id := (sectionStraighteningAsOver_comp σ (-σ)).trans
    ((congrArg sectionStraighteningAsOver (add_neg_cancel σ)).trans
      sectionStraighteningAsOver_zero)
  inv_hom_id := (sectionStraighteningAsOver_comp (-σ) σ).trans
    ((congrArg sectionStraighteningAsOver (neg_add_cancel σ)).trans
      sectionStraighteningAsOver_zero)

/-- `sectionStraightening σ` bundled as an endomorphism of `Over.mk (reindex Sum.inl S)` in the
slice category `Over 𝔸(n₁; S)`. -/
noncomputable def sectionStraighteningOverLeft {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    Over.mk (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S) ⟶
      Over.mk (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S) :=
  Over.homMk (sectionStraightening σ) (sectionStraightening_reindex_inl σ)

/-- Definitional characterization of `sectionStraighteningOverLeft`. -/
lemma sectionStraighteningOverLeft_def {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraighteningOverLeft σ =
      Over.homMk (sectionStraightening σ) (sectionStraightening_reindex_inl σ) := by rfl

/-- The underlying scheme morphism of `sectionStraighteningOverLeft σ` is
`sectionStraightening σ`. -/
@[simp]
lemma sectionStraighteningOverLeft_left {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    (sectionStraighteningOverLeft σ).left = sectionStraightening σ := by rfl

/-- `sectionStraighteningOverLeft` at `0` is the identity in `Over 𝔸(n₁; S)`. -/
@[simp]
lemma sectionStraighteningOverLeft_zero {n₁ n₂ : Type u} {S : Scheme.{u}} :
    sectionStraighteningOverLeft (0 : n₂ → Γ(𝔸(n₁; S), ⊤)) =
      𝟙 (Over.mk (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S)) := by
  ext1
  rw [sectionStraighteningOverLeft_left, Over.id_left, sectionStraightening_zero]
  rfl

/-- Additive composition law for `sectionStraighteningOverLeft` in `Over 𝔸(n₁; S)`. -/
@[reassoc (attr := simp)]
lemma sectionStraighteningOverLeft_comp {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ₁ σ₂ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionStraighteningOverLeft σ₁ ≫ sectionStraighteningOverLeft σ₂ =
      sectionStraighteningOverLeft (σ₁ + σ₂) := by
  ext1
  exact sectionStraightening_comp σ₁ σ₂

/-- `sectionStraightening σ` bundled as an automorphism of `Over.mk (reindex Sum.inl S)` in the
slice category `Over 𝔸(n₁; S)`. -/
@[expose, simps]
noncomputable def sectionStraighteningOverLeftIso {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    Over.mk (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S) ≅
      Over.mk (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S) where
  hom := sectionStraighteningOverLeft σ
  inv := sectionStraighteningOverLeft (-σ)
  hom_inv_id := (sectionStraighteningOverLeft_comp σ (-σ)).trans
    ((congrArg sectionStraighteningOverLeft (add_neg_cancel σ)).trans
      sectionStraighteningOverLeft_zero)
  inv_hom_id := (sectionStraighteningOverLeft_comp (-σ) σ).trans
    ((congrArg sectionStraighteningOverLeft (neg_add_cancel σ)).trans
      sectionStraighteningOverLeft_zero)

end Definitions

/-! ### 2. Closed-Immersion Coordinate Sections and Pullback Stability -/

section Sections

private lemma coordSection_right_inv {n : Type u} {S : Scheme.{u}}
    (s : { s : S ⟶ 𝔸(n; S) // s ≫ 𝔸(n; S) ↘ S = 𝟙 S }) :
    (⟨coordSection (fun i ↦ s.val.appTop (coord S i)), coordSection_over _⟩ :
        { s : S ⟶ 𝔸(n; S) // s ≫ 𝔸(n; S) ↘ S = 𝟙 S }) = s := by
  ext1
  apply hom_ext
  · rw [coordSection_over, s.property]
  · intro i
    exact coordSection_appTop_coord _ i

/-- Bijection between `n`-tuples `n → Γ(S, ⊤)` of global regular functions on `S` and scheme
sections `{ s : S ⟶ 𝔸(n; S) // s ≫ 𝔸(n; S) ↘ S = 𝟙 S }` of `𝔸(n; S) ↘ S`. -/
noncomputable def coordSectionEquiv (n : Type u) (S : Scheme.{u}) :
    (n → Γ(S, ⊤)) ≃ { s : S ⟶ 𝔸(n; S) // s ≫ 𝔸(n; S) ↘ S = 𝟙 S } where
  toFun v := ⟨coordSection v, coordSection_over v⟩
  invFun s i := s.val.appTop (coord S i)
  left_inv v := funext (coordSection_appTop_coord v)
  right_inv := coordSection_right_inv

/-- Definitional characterization of `coordSectionEquiv` on tuples. -/
lemma coordSectionEquiv_def (n : Type u) (S : Scheme.{u}) (v : n → Γ(S, ⊤)) :
    coordSectionEquiv n S v = ⟨coordSection v, coordSection_over v⟩ := by rfl

/-- The underlying morphism of `coordSectionEquiv n S v` is `coordSection v`. -/
@[simp]
lemma coordSectionEquiv_apply_coe (n : Type u) (S : Scheme.{u}) (v : n → Γ(S, ⊤)) :
    (coordSectionEquiv n S v : S ⟶ 𝔸(n; S)) = coordSection v := by rfl

/-- Evaluating `(coordSectionEquiv n S).symm` at a section `s` pulls back `coord S i`. -/
@[simp]
lemma coordSectionEquiv_symm_apply (n : Type u) (S : Scheme.{u})
    (s : { s : S ⟶ 𝔸(n; S) // s ≫ 𝔸(n; S) ↘ S = 𝟙 S }) (i : n) :
    (coordSectionEquiv n S).symm s i = s.val.appTop (coord S i) := by rfl

/-- Over any base scheme `S` and index type `n`, `coordSection` is injective. -/
theorem coordSection_injective (n : Type u) (S : Scheme.{u}) :
    Function.Injective (coordSection (n := n) (S := S)) := by
  intro v w h
  exact (coordSectionEquiv n S).injective (Subtype.ext h)

/-- Two coordinate sections `coordSection v` and `coordSection w` are equal if and only if
`v = w`. -/
@[simp]
theorem coordSection_inj {n : Type u} {S : Scheme.{u}} {v w : n → Γ(S, ⊤)} :
    coordSection v = coordSection w ↔ v = w :=
  (coordSection_injective n S).eq_iff

/-- Base-change compatibility of coordinate sections: pulling back `v : n → Γ(S, ⊤)` along
`f : T ⟶ S` makes `coordSection (f.appTop ∘ v) ≫ map n f = f ≫ coordSection v`. -/
@[reassoc]
lemma coordSection_map {n : Type u} {T S : Scheme.{u}} (f : T ⟶ S) (v : n → Γ(S, ⊤)) :
    coordSection (f.appTop ∘ v) ≫ map n f = f ≫ coordSection v := by
  apply hom_ext
  · rw [Category.assoc, map_over, coordSection_over_assoc, Category.assoc, coordSection_over,
      Category.comp_id]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      coordSection_appTop_coord, Function.comp_apply,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordSection_appTop_coord]

/-- For every scheme morphism `f : T ⟶ S` and every coordinate tuple `v : n → Γ(S, ⊤)`, the
diagram formed by `coordSection (f.appTop ∘ v)`, `f`, `map n f`, and `coordSection v` is a
Cartesian pullback square in `Scheme`. -/
theorem isPullback_coordSection_map {n : Type u} {T S : Scheme.{u}} (f : T ⟶ S)
    (v : n → Γ(S, ⊤)) :
    IsPullback (coordSection (f.appTop ∘ v)) f (map n f) (coordSection v) := by
  have hw : coordSection (f.appTop ∘ v) ≫ map n f = f ≫ coordSection v := coordSection_map f v
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s ↦ s.fst ≫ 𝔸(n; T) ↘ T)
    (fun s ↦ ?_)
    (fun s ↦ ?_)
    (fun s m hm₁ ↦ Function.const _ ?_)
  · apply hom_ext
    · rw [Category.assoc, coordSection_over, Category.comp_id]
    · intro i
      calc
        ((s.fst ≫ 𝔸(n; T) ↘ T) ≫ coordSection (f.appTop ∘ v)).appTop (coord T i)
            = (s.fst ≫ 𝔸(n; T) ↘ T).appTop (f.appTop (v i)) := by
              rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordSection_appTop_coord,
                Function.comp_apply]
        _ = (s.fst ≫ (𝔸(n; T) ↘ T ≫ f)).appTop (v i) := by
              rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc]
        _ = (s.fst ≫ map n f ≫ 𝔸(n; S) ↘ S).appTop (v i) := by rw [map_over]
        _ = (s.snd ≫ coordSection v ≫ 𝔸(n; S) ↘ S).appTop (v i) := by
              rw [← Category.assoc, s.condition, Category.assoc]
        _ = s.snd.appTop (v i) := by rw [coordSection_over, Category.comp_id]
        _ = (s.snd ≫ coordSection v).appTop (coord S i) := by
              rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordSection_appTop_coord]
        _ = (s.fst ≫ map n f).appTop (coord S i) := by rw [s.condition]
        _ = s.fst.appTop (coord T i) := by rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          map_appTop_coord]
  · calc
      (s.fst ≫ 𝔸(n; T) ↘ T) ≫ f = s.fst ≫ map n f ≫ 𝔸(n; S) ↘ S := by
        rw [Category.assoc, map_over]
      _ = (s.snd ≫ coordSection v) ≫ 𝔸(n; S) ↘ S := by rw [← Category.assoc, s.condition]
      _ = s.snd := by rw [Category.assoc, coordSection_over, Category.comp_id]
  · calc
      m = m ≫ (coordSection (f.appTop ∘ v) ≫ 𝔸(n; T) ↘ T) := by
        rw [coordSection_over, Category.comp_id]
      _ = (m ≫ coordSection (f.appTop ∘ v)) ≫ 𝔸(n; T) ↘ T := (Category.assoc _ _ _).symm
      _ = s.fst ≫ 𝔸(n; T) ↘ T := by rw [hm₁]

/-- Over an affine base `Spec (.of A)`, `coordSection v` factors as `Spec.map` of polynomial
evaluation `MvPolynomial.aeval σ` followed by `(SpecIso n (.of A)).inv`, where
`σ i = (Scheme.ΓSpecIso (.of A)).hom (v i)`. -/
theorem coordSection_spec_eq {n : Type u} {A : Type u} [CommRing A]
    (v : n → Γ(Spec (.of A), ⊤)) :
    coordSection v =
      Spec.map
          (CommRingCat.ofHom
            (MvPolynomial.aeval (R := A)
              (fun i ↦ (Scheme.ΓSpecIso (.of A)).hom (v i))).toRingHom) ≫
        (SpecIso n (.of A)).inv := by
  let σ : n → A := fun i ↦ (Scheme.ΓSpecIso (.of A)).hom (v i)
  change coordSection v =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := A) σ).toRingHom) ≫
      (SpecIso n (.of A)).inv
  apply hom_ext
  · rw [coordSection_over, Category.assoc, SpecIso_inv_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have hc : (MvPolynomial.aeval (R := A) σ).toRingHom.comp MvPolynomial.C = RingHom.id A := by
      ext a
      simp
    rw [hc, CommRingCat.ofHom_id, Spec.map_id]
  · intro i
    rw [coordSection_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      SpecIso_inv_appTop_coord,
      spec_map_appTop_ΓSpecIso_inv]
    simp [σ]

/-- Every coordinate section `coordSection v : S ⟶ 𝔸(n; S)` is a closed immersion of schemes. -/
instance isClosedImmersion_coordSection {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    IsClosedImmersion (coordSection v) :=
  Scheme.Hom.isClosedImmersion_of_comp_eq_id (coordSection v) (coordSection_over v)

/-- The zero coordinate section `zeroSection n S : S ⟶ 𝔸(n; S)` is a closed immersion of
schemes. -/
instance isClosedImmersion_zeroSection (n : Type u) (S : Scheme.{u}) :
    IsClosedImmersion (zeroSection n S) := by
  rw [zeroSection_def]
  infer_instance

/-- Two coordinate sections `coordSection v` and `coordSection w` have equal vanishing ideal
sheaves if and only if `v = w`. -/
@[simp]
theorem ker_coordSection_eq_iff {n : Type u} {S : Scheme.{u}} {v w : n → Γ(S, ⊤)} :
    (coordSection v).ker = (coordSection w).ker ↔ v = w :=
  (Scheme.Hom.ker_eq_ker_iff_of_comp_eq_id (coordSection v) (coordSection w)
    (coordSection_over v) (coordSection_over w)).trans coordSection_inj

private lemma mem_ker_appTop_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Γ(Y, ⊤)) :
    s ∈ RingHom.ker f.appTop.hom ↔ f.appTop s = 0 :=
  RingHom.mem_ker

/-- Two coordinate sections `coordSection v` and `coordSection w` have equal kernels on global
sections `Γ(𝔸(n; S), ⊤) →+* Γ(S, ⊤)` if and only if `v = w`. -/
@[simp]
theorem ker_coordSection_appTop_eq_iff {n : Type u} {S : Scheme.{u}} {v w : n → Γ(S, ⊤)} :
    RingHom.ker (coordSection v).appTop.hom = RingHom.ker (coordSection w).appTop.hom ↔
      v = w := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : coord S i - (𝔸(n; S) ↘ S).appTop (w i) ∈
      RingHom.ker (coordSection w).appTop.hom := by
    rw [mem_ker_appTop_iff, map_sub, coordSection_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop,
      coordSection_over, Scheme.Hom.id_appTop, CommRingCat.id_apply, sub_self]
  rw [← h, mem_ker_appTop_iff, map_sub, coordSection_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop,
    coordSection_over, Scheme.Hom.id_appTop, CommRingCat.id_apply, sub_eq_zero] at hmem
  exact hmem

end Sections

/-! ### 3. Translation Action and Affine Polynomial Comparison -/

section Translate

/-- Postcomposing a coordinate section `coordSection w` with `translate v` shifts the underlying
coordinate tuple to `w + v`. -/
@[reassoc (attr := simp)]
lemma coordSection_translate {n : Type u} {S : Scheme.{u}} (w v : n → Γ(S, ⊤)) :
    coordSection w ≫ translate v = coordSection (w + v) := by
  apply hom_ext
  · rw [Category.assoc, translate_over, coordSection_over, coordSection_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translate_appTop_coord, map_add,
      coordSection_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coordSection_over, Scheme.Hom.id_appTop,
        CommRingCat.id_apply, coordSection_appTop_coord,
      Pi.add_apply]

/-- Postcomposing `zeroSection n S` with `translate v` recovers `coordSection v`. -/
@[reassoc (attr := simp)]
lemma zeroSection_translate {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    zeroSection n S ≫ translate v = coordSection v := by
  rw [zeroSection_def, coordSection_translate, zero_add]

/-- Translating `coordSection v` by `-v` rectifies it onto `zeroSection n S`. -/
lemma coordSection_translate_neg_self {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    coordSection v ≫ translate (-v) = zeroSection n S := by
  rw [coordSection_translate, add_neg_cancel, coordSection_zero]

/-- Over an affine base `Spec (.of A)`, `(SpecIso n (.of A)).inv` intertwines `Spec.map` of
`PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom σ` with `translate (-v)`, where
`σ i = (Scheme.ΓSpecIso (.of A)).hom (v i)`. -/
@[reassoc]
theorem specIso_inv_translate_neg {n : Type u} {A : Type u} [CommRing A]
    (v : n → Γ(Spec (.of A), ⊤)) :
    (SpecIso n (.of A)).inv ≫ translate (-v) =
      Spec.map
          (CommRingCat.ofHom
            (PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom
              (fun i ↦ (Scheme.ΓSpecIso (.of A)).hom (v i))).toRingHom) ≫
        (SpecIso n (.of A)).inv := by
  let σ : n → A := fun i ↦ (Scheme.ΓSpecIso (.of A)).hom (v i)
  change (SpecIso n (.of A)).inv ≫ translate (-v) =
    Spec.map (CommRingCat.ofHom (PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom σ).toRingHom)
      ≫ (SpecIso n (.of A)).inv
  apply hom_ext
  · rw [Category.assoc, translate_over, SpecIso_inv_over, Category.assoc, SpecIso_inv_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc :
        (PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom σ).toRingHom.comp MvPolynomial.C =
          MvPolynomial.C := by
      ext a
      simp
    rw [hc]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translate_appTop_coord, map_add,
      Pi.neg_apply, map_neg, map_neg,
      SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        SpecIso_inv_over,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, SpecIso_inv_appTop_coord]
    have hv : v i = (Scheme.ΓSpecIso (.of A)).inv (σ i) := by
      simp [σ]
    rw [hv, spec_map_appTop_ΓSpecIso_inv, spec_map_appTop_ΓSpecIso_inv]
    simp [sub_eq_add_neg]

/-- Over an affine base `Spec (.of A)`, `(SpecIso n (.of A)).hom` intertwines `translate (-v)`
with `Spec.map` of `PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom σ`, where
`σ i = (Scheme.ΓSpecIso (.of A)).hom (v i)`. -/
@[reassoc]
theorem translate_neg_specIso_hom {n : Type u} {A : Type u} [CommRing A]
    (v : n → Γ(Spec (.of A), ⊤)) :
    translate (-v) ≫ (SpecIso n (.of A)).hom =
      (SpecIso n (.of A)).hom ≫
        Spec.map
          (CommRingCat.ofHom
            (PaperLib.AlgebraicGeometry.sectionStraighteningAlgHom
              (fun i ↦ (Scheme.ΓSpecIso (.of A)).hom (v i))).toRingHom) := by
  rw [← Iso.inv_comp_eq, specIso_inv_translate_neg_assoc, Iso.inv_hom_id, Category.comp_id]

end Translate

/-! ### 4. Iterated-Sum Intertwining and Geometric Rectification of Section Graphs -/

section Rectification

/-- Under the iterated-sum morphism `sumIsoHom n₁ n₂ S : 𝔸(n₂; 𝔸(n₁; S)) ⟶ 𝔸(n₁ ⊕ n₂; S)`,
`sectionStraightening σ` intertwines with fiberwise translation `translate (-σ)` over the base
scheme `𝔸(n₁; S)`. -/
@[reassoc]
theorem sumIsoHom_sectionStraightening {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sumIsoHom n₁ n₂ S ≫ sectionStraightening σ = translate (-σ) ≫ sumIsoHom n₁ n₂ S := by
  apply hom_ext
  · rw [Category.assoc, sectionStraightening_over, sumIsoHom_over, Category.assoc, sumIsoHom_over,
      translate_over_assoc]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sectionStraightening_appTop_coord_inl,
        sumIsoHom_appTop_coord_inl,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inl,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, translate_over]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sectionStraightening_appTop_coord_inr,
        map_sub,
        sumIsoHom_appTop_coord_inr, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          sumIsoHom_reindex_inl,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inr,
          translate_appTop_coord, Pi.neg_apply,
        map_neg, sub_eq_add_neg]

/-- Under `sumIsoHom n₁ n₂ S : 𝔸(n₂; 𝔸(n₁; S)) ⟶ 𝔸(n₁ ⊕ n₂; S)`, the coordinate section
`coordSection σ` over `𝔸(n₁; S)` maps to the section graph morphism `sectionGraph σ`. -/
@[reassoc]
theorem coordSection_sumIsoHom {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    coordSection σ ≫ sumIsoHom n₁ n₂ S = sectionGraph σ := by
  apply hom_ext
  · rw [Category.assoc, sumIsoHom_over, coordSection_over_assoc, sectionGraph_over]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inl,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coordSection_over,
        Scheme.Hom.id_appTop, CommRingCat.id_apply, sectionGraph_appTop_coord_inl]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inr,
        coordSection_appTop_coord,
        sectionGraph_appTop_coord_inr]

/-- Postcomposing `sectionGraph σ` with `sumIsoInv n₁ n₂ S` recovers `coordSection σ` over
`𝔸(n₁; S)`. -/
@[reassoc]
theorem sectionGraph_sumIsoInv {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph σ ≫ sumIsoInv n₁ n₂ S = coordSection σ := by
  rw [← coordSection_sumIsoHom σ, Category.assoc, sumIsoHom_sumIsoInv, Category.comp_id]

private instance isSeparated_reindex_inl (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsSeparated (reindex (Sum.inl : n₁ → n₁ ⊕ n₂) S) :=
  MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_reindex_inl_inr n₁ n₂ S).flip
    inferInstance

/-- Every section graph morphism `sectionGraph σ : 𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` is a closed
immersion of schemes. -/
instance isClosedImmersion_sectionGraph {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    IsClosedImmersion (sectionGraph σ) :=
  Scheme.Hom.isClosedImmersion_of_comp_eq_id (sectionGraph σ) (sectionGraph_reindex_inl σ)

/-- The relative zero section `relativeZeroSection n₁ n₂ S : 𝔸(n₁; S) ⟶ 𝔸(n₁ ⊕ n₂; S)` is a
closed immersion of schemes. -/
instance isClosedImmersion_relativeZeroSection (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsClosedImmersion (relativeZeroSection n₁ n₂ S) := by
  rw [relativeZeroSection_def]
  infer_instance

/-- Over any scheme `S` and index types `n₁, n₂`, `sectionGraph` is injective. -/
theorem sectionGraph_injective (n₁ n₂ : Type u) (S : Scheme.{u}) :
    Function.Injective (sectionGraph (n₁ := n₁) (n₂ := n₂) (S := S)) := by
  intro σ τ h
  apply coordSection_injective n₂ 𝔸(n₁; S)
  rw [← sectionGraph_sumIsoInv σ, ← sectionGraph_sumIsoInv τ, h]

/-- Two section graph morphisms `sectionGraph σ` and `sectionGraph τ` are equal if and only if
`σ = τ`. -/
@[simp]
theorem sectionGraph_inj {n₁ n₂ : Type u} {S : Scheme.{u}} {σ τ : n₂ → Γ(𝔸(n₁; S), ⊤)} :
    sectionGraph σ = sectionGraph τ ↔ σ = τ :=
  (sectionGraph_injective n₁ n₂ S).eq_iff

/-- Two section graph morphisms `sectionGraph σ` and `sectionGraph τ` have equal vanishing ideal
sheaves if and only if `σ = τ`. -/
@[simp]
theorem ker_sectionGraph_eq_iff {n₁ n₂ : Type u} {S : Scheme.{u}}
    {σ τ : n₂ → Γ(𝔸(n₁; S), ⊤)} :
    (sectionGraph σ).ker = (sectionGraph τ).ker ↔ σ = τ :=
  (Scheme.Hom.ker_eq_ker_iff_of_comp_eq_id (sectionGraph σ) (sectionGraph τ)
    (sectionGraph_reindex_inl σ) (sectionGraph_reindex_inl τ)).trans sectionGraph_inj

/-- Two section graph morphisms `sectionGraph σ` and `sectionGraph τ` have equal kernels on global
sections `Γ(𝔸(n₁ ⊕ n₂; S), ⊤) →+* Γ(𝔸(n₁; S), ⊤)` if and only if `σ = τ`. -/
@[simp]
theorem ker_sectionGraph_appTop_eq_iff {n₁ n₂ : Type u} {S : Scheme.{u}}
    {σ τ : n₂ → Γ(𝔸(n₁; S), ⊤)} :
    RingHom.ker (sectionGraph σ).appTop.hom = RingHom.ker (sectionGraph τ).appTop.hom ↔
      σ = τ := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : coord S (.inr j) - (reindex Sum.inl S).appTop (τ j) ∈
      RingHom.ker (sectionGraph τ).appTop.hom := by
    rw [mem_ker_appTop_iff, map_sub, sectionGraph_appTop_coord_inr, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop,
      sectionGraph_reindex_inl, Scheme.Hom.id_appTop, CommRingCat.id_apply, sub_self]
  rw [← h, mem_ker_appTop_iff, map_sub, sectionGraph_appTop_coord_inr, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop,
    sectionGraph_reindex_inl, Scheme.Hom.id_appTop, CommRingCat.id_apply, sub_eq_zero] at hmem
  exact hmem

/-- Postcomposing `sectionGraph τ` with `sectionStraightening σ` shifts the section tuple by `-σ`,
yielding `sectionGraph (τ - σ)`. -/
@[reassoc (attr := simp)]
theorem sectionGraph_sectionStraightening {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ τ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph τ ≫ sectionStraightening σ = sectionGraph (τ - σ) := by
  rw [← coordSection_sumIsoHom τ, Category.assoc, sumIsoHom_sectionStraightening,
    coordSection_translate_assoc, ← sub_eq_add_neg, coordSection_sumIsoHom]

/-- `sectionStraightening σ` rectifies the section graph `sectionGraph σ` onto the relative zero
section `relativeZeroSection n₁ n₂ S`. -/
theorem sectionGraph_sectionStraightening_self {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    sectionGraph σ ≫ sectionStraightening σ = relativeZeroSection n₁ n₂ S := by
  rw [sectionGraph_sectionStraightening, sub_self, sectionGraph_zero]

/-- Applying the inverse straightening `sectionStraightening (-σ)` to `relativeZeroSection n₁ n₂ S`
recovers `sectionGraph σ`. -/
@[reassoc (attr := simp)]
theorem relativeZeroSection_sectionStraightening_neg {n₁ n₂ : Type u} {S : Scheme.{u}}
    (σ : n₂ → Γ(𝔸(n₁; S), ⊤)) :
    relativeZeroSection n₁ n₂ S ≫ sectionStraightening (-σ) = sectionGraph σ := by
  rw [relativeZeroSection_def, sectionGraph_sectionStraightening, zero_sub, neg_neg]

end Rectification

/-! ### 5. Concrete Section and Rectification Witness over `Spec (.of ℤ)` -/

section Witness

private lemma one_ne_zero_spec_int_fin_two :
    (1 : Fin 2 → Γ(Spec (.of ℤ), ⊤)) ≠ 0 := by
  intro h
  have h₀ : (1 : Γ(Spec (.of ℤ), ⊤)) = 0 := congrFun h 0
  have h₁ : (1 : ℤ) = 0 := by
    simpa only [map_one, map_zero] using congrArg (Scheme.ΓSpecIso (.of ℤ)).hom h₀
  exact one_ne_zero h₁

/-- Over `Spec (.of ℤ)` and index type `Fin 2`, the constant unit coordinate section
`coordSection 1` and the zero section `zeroSection (Fin 2) (Spec (.of ℤ))` are distinct closed
immersions into `𝔸(Fin 2; Spec (.of ℤ))`. -/
theorem coordSection_one_ne_zeroSection_spec_int :
    coordSection (1 : Fin 2 → Γ(Spec (.of ℤ), ⊤)) ≠ zeroSection (Fin 2) (Spec (.of ℤ)) := by
  rw [zeroSection_def, ne_eq, coordSection_inj]
  exact one_ne_zero_spec_int_fin_two

/-- Over `Spec (.of ℤ)` and index type `Fin 2`, the constant unit coordinate section
`coordSection 1` and the zero section `zeroSection (Fin 2) (Spec (.of ℤ))` have distinct vanishing
ideal sheaves on `𝔸(Fin 2; Spec (.of ℤ))`. -/
theorem ker_coordSection_one_ne_ker_zeroSection_spec_int :
    (coordSection (1 : Fin 2 → Γ(Spec (.of ℤ), ⊤))).ker ≠
      (zeroSection (Fin 2) (Spec (.of ℤ))).ker := by
  rw [zeroSection_def, ne_eq, ker_coordSection_eq_iff]
  exact one_ne_zero_spec_int_fin_two

/-- Over `Spec (.of ℤ)` and index type `Fin 2`, translating `coordSection 1` by `-1` rectifies it
onto `zeroSection (Fin 2) (Spec (.of ℤ))`. -/
theorem coordSection_one_translate_neg_one_spec_int :
    coordSection (1 : Fin 2 → Γ(Spec (.of ℤ), ⊤)) ≫
        translate (-1 : Fin 2 → Γ(Spec (.of ℤ), ⊤)) =
      zeroSection (Fin 2) (Spec (.of ℤ)) :=
  coordSection_translate_neg_self (1 : Fin 2 → Γ(Spec (.of ℤ), ⊤))

end Witness

end PaperLib.AlgebraicGeometry.AffineSpace
