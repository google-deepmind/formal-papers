module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring

/-!
# Coordinate Charts, Iterated Sums, and Fiber Products of Relative Affine Spaces

For an index type $I$ in `Type u` and a base scheme $S$ in `Scheme.{u}`, Mathlib constructs the
relative affine space $\mathbb{A}(I; S)$ together with its coordinate sections
`coord S i : Γ(𝔸(I; S), ⊤)`, universal vector-morphism builder `homOfVector`, base-change map
`map`, and contravariant coordinate reindexing morphism `reindex`. `TauCeti` equips
`𝔸(I; S).asOver S` with its commutative ring-scheme structure in `Over S` via `homAsOverEquiv` and
`homAsOverRingEquiv`.

This module develops the structural chart calculus, slice-category functoriality, empty-index
collapse, iterated fiber-base sum decomposition, and relative fiber-product decomposition of
$\mathbb{A}(I; S)$:

1. **Coordinate reindexing isomorphisms and slice/ring-scheme compatibility**:
   bijections $e \colon n \simeq m$ induce scheme isomorphisms
   `reindexIso e S : 𝔸(n; S) ≅ 𝔸(m; S)` and `Over S`-isomorphisms
   `reindexAsOverIso e S : 𝔸(n; S).asOver S ≅ 𝔸(m; S).asOver S`, functorial in `refl`, `symm`,
   `trans`, and base change `map`, and compatible with `TauCeti`'s ring-scheme point equivalences
   `homAsOverEquiv` and `homAsOverRingEquiv`. For `[Unique n]`, `homOverUniqueEquiv` and
   `homAsOverUniqueRingEquiv` identify $S$-morphisms into the relative affine line $\mathbb{A}^1_S$
   with global sections $\Gamma(X, \top)$.
2. **Empty-index collapse**: for `[IsEmpty n]`, `fromBaseOfIsEmpty n S : S ⟶ 𝔸(n; S)` is the
   canonical inverse to the structure projection `𝔸(n; S) ↘ S`, assembling into
   `emptyIso n S : 𝔸(n; S) ≅ S` natural in $S$.
3. **Iterated fiber-base sum decomposition**: explicit mutually inverse morphisms `sumIsoHom` and
   `sumIsoInv` assemble into `sumIso n m S : 𝔸(m; 𝔸(n; S)) ≅ 𝔸(n ⊕ m; S)` over $\mathbb{A}(n; S)$
   and over $S$, natural with respect to base change `f : S ⟶ T`.
4. **Relative fiber-product decomposition and concrete non-triviality**: `liftSum` pairs morphisms
   into `𝔸(n; S)` and `𝔸(m; S)` into `𝔸(n ⊕ m; S)`, proving directly that `reindex Sum.inl S` and
   `reindex Sum.inr S` exhibit `𝔸(n ⊕ m; S)` as the fiber product $\mathbb{A}(n; S) \times_S
   \mathbb{A}(m; S)$ (`isPullback_reindex_inl_inr`, `sumIsoPullback`). Over
   $\mathrm{Spec}\,\mathbb{Z}$, `reindexIso_swap_fin_two_spec_int_hom_ne_id` witnesses that swapping
   the two coordinates of $\mathbb{A}^2_{\mathbb{Z}}$ is a non-identity automorphism.

## Main declarations

* `PaperLib.AlgebraicGeometry.AffineSpace.reindexIso`: coordinate reindexing isomorphism
  `𝔸(n; S) ≅ 𝔸(m; S)` attached to `e : n ≃ m`.
* `PaperLib.AlgebraicGeometry.AffineSpace.reindexAsOver`,
  `PaperLib.AlgebraicGeometry.AffineSpace.reindexAsOverIso`: slice-category reindexing morphisms
  and isomorphisms in `Over S`, with `homAsOverEquiv_comp_reindexAsOver` and
  `homAsOverRingEquiv_comp_reindexAsOver`.
* `PaperLib.AlgebraicGeometry.AffineSpace.homOverUniqueEquiv`,
  `PaperLib.AlgebraicGeometry.AffineSpace.homAsOverUniqueRingEquiv`: identifications of
  $S$-morphisms into a singleton-indexed relative affine line with global functions.
* `PaperLib.AlgebraicGeometry.AffineSpace.fromBaseOfIsEmpty`,
  `PaperLib.AlgebraicGeometry.AffineSpace.emptyIso`: canonical isomorphism `𝔸(n; S) ≅ S` for
  `[IsEmpty n]`.
* `PaperLib.AlgebraicGeometry.AffineSpace.sumIsoHom`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sumIsoInv`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sumIso`: iterated affine-space isomorphism
  `𝔸(m; 𝔸(n; S)) ≅ 𝔸(n ⊕ m; S)` and base-change naturality (`map_map_sumIsoHom`, `map_sumIsoInv`).
* `PaperLib.AlgebraicGeometry.AffineSpace.liftSum`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isPullback_reindex_inl_inr`,
  `PaperLib.AlgebraicGeometry.AffineSpace.sumIsoPullback`: universal sum-lifting morphism and
  canonical pullback isomorphism `𝔸(n ⊕ m; S) ≅ pullback (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S)`.
* `PaperLib.AlgebraicGeometry.AffineSpace.reindexIso_swap_fin_two_spec_int_hom_ne_id`: concrete
  witness over `Spec (.of ℤ)` that the coordinate-swap automorphism of $\mathbb{A}^2_{\mathbb{Z}}$
  is not the identity.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open scoped CommRingObj

namespace PaperLib.AlgebraicGeometry.AffineSpace

universe u

private lemma reindex_comp_fn {n m k : Type u} (i : m → n) (j : k → m) (S : Scheme.{u}) :
    reindex (i ∘ j) S = reindex i S ≫ reindex j S := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, reindex_over, reindex_over]
  · intro x
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, reindex_appTop_coord,
      reindex_appTop_coord, Function.comp_apply]

/-! ### 1. Coordinate Reindexing Isomorphisms and Slice/Ring-Scheme Compatibility -/

section Reindex

/-- Composing `reindex e.symm S` with `reindex e S` for an equivalence `e : n ≃ m` yields the
identity morphism on `𝔸(n; S)`. -/
@[reassoc (attr := simp)]
lemma reindex_symm_comp_reindex {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    reindex e.symm S ≫ reindex e S = 𝟙 𝔸(n; S) := by
  rw [← reindex_comp_fn, e.symm_comp_self, reindex_id]

/-- Composing `reindex e S` with `reindex e.symm S` for an equivalence `e : n ≃ m` yields the
identity morphism on `𝔸(m; S)`. -/
@[reassoc (attr := simp)]
lemma reindex_comp_reindex_symm {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    reindex e S ≫ reindex e.symm S = 𝟙 𝔸(m; S) :=
  reindex_symm_comp_reindex e.symm S

/-- A bijection `e : n ≃ m` of coordinate index types induces a canonical scheme isomorphism
`𝔸(n; S) ≅ 𝔸(m; S)` whose forward map pulls back the `j`-th coordinate to the `e.symm j`-th
coordinate, making `reindexIso` covariant in `e`. -/
@[expose, simps]
noncomputable def reindexIso {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    𝔸(n; S) ≅ 𝔸(m; S) where
  hom := reindex e.symm S
  inv := reindex e S
  hom_inv_id := reindex_symm_comp_reindex e S
  inv_hom_id := reindex_comp_reindex_symm e S

/-- The forward morphism of `reindexIso e S` commutes with the canonical projections to `S`. -/
@[reassoc]
lemma reindexIso_hom_over {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (reindexIso e S).hom ≫ 𝔸(m; S) ↘ S = 𝔸(n; S) ↘ S :=
  reindex_over e.symm S

/-- The inverse morphism of `reindexIso e S` commutes with the canonical projections to `S`. -/
@[reassoc]
lemma reindexIso_inv_over {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (reindexIso e S).inv ≫ 𝔸(n; S) ↘ S = 𝔸(m; S) ↘ S :=
  reindex_over e S

/-- Reindexing coordinates along the identity equivalence gives the identity isomorphism of
`𝔸(n; S)`. -/
@[simp]
lemma reindexIso_refl (n : Type u) (S : Scheme.{u}) :
    reindexIso (Equiv.refl n) S = Iso.refl 𝔸(n; S) := by
  ext1
  exact reindex_id S

/-- Inverting `reindexIso e S` corresponds to inverting the index equivalence `e`. -/
@[simp]
lemma reindexIso_symm {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (reindexIso e S).symm = reindexIso e.symm S :=
  rfl

/-- `reindexIso` is functorial with respect to composition (`Equiv.trans`) of index bijections. -/
@[simp]
lemma reindexIso_trans {n m k : Type u} (e : n ≃ m) (e' : m ≃ k) (S : Scheme.{u}) :
    reindexIso (e.trans e') S = reindexIso e S ≪≫ reindexIso e' S := by
  ext1
  simp only [reindexIso_hom, Iso.trans_hom]
  exact reindex_comp_fn e.symm e'.symm S

/-- Base-change naturality of `(reindexIso e ·).hom` along a scheme morphism `f : S ⟶ T`. -/
@[reassoc]
lemma map_reindexIso_hom {n m : Type u} (e : n ≃ m) {S T : Scheme.{u}} (f : S ⟶ T) :
    map n f ≫ (reindexIso e T).hom = (reindexIso e S).hom ≫ map m f :=
  map_reindex e.symm f

/-- Base-change naturality of `(reindexIso e ·).inv` along a scheme morphism `f : S ⟶ T`. -/
@[reassoc]
lemma map_reindexIso_inv {n m : Type u} (e : n ≃ m) {S T : Scheme.{u}} (f : S ⟶ T) :
    map m f ≫ (reindexIso e T).inv = (reindexIso e S).inv ≫ map n f :=
  map_reindex e f

/-- Contravariant coordinate reindexing `reindex i S` bundled as a morphism in the slice category
`Over S`. -/
noncomputable def reindexAsOver {n m : Type u} (i : m → n) (S : Scheme.{u}) :
    𝔸(n; S).asOver S ⟶ 𝔸(m; S).asOver S :=
  Over.homMk (reindex i S) (reindex_over i S)

/-- Definitional characterization of `reindexAsOver`. -/
lemma reindexAsOver_def {n m : Type u} (i : m → n) (S : Scheme.{u}) :
    reindexAsOver i S = Over.homMk (reindex i S) (reindex_over i S) := by rfl

/-- The underlying scheme morphism of `reindexAsOver i S` is `reindex i S`. -/
@[simp]
lemma reindexAsOver_left {n m : Type u} (i : m → n) (S : Scheme.{u}) :
    (reindexAsOver i S).left = reindex i S := by rfl

/-- Reindexing along `id` in `Over S` is the identity morphism. -/
@[simp]
lemma reindexAsOver_id (n : Type u) (S : Scheme.{u}) :
    reindexAsOver (id : n → n) S = 𝟙 (𝔸(n; S).asOver S) := by
  ext1
  rw [reindexAsOver_left, Over.id_left, reindex_id]
  rfl

/-- Contravariant composition law for `reindexAsOver` in `Over S`. -/
@[reassoc (attr := simp)]
lemma reindexAsOver_comp {n m k : Type u} (i : m → n) (j : k → m) (S : Scheme.{u}) :
    reindexAsOver i S ≫ reindexAsOver j S = reindexAsOver (i ∘ j) S := by
  ext1
  simp only [Over.comp_left, reindexAsOver_left]
  exact (reindex_comp_fn i j S).symm

/-- A bijection `e : n ≃ m` induces an isomorphism `𝔸(n; S).asOver S ≅ 𝔸(m; S).asOver S` in the
slice category `Over S`. -/
@[expose, simps]
noncomputable def reindexAsOverIso {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    𝔸(n; S).asOver S ≅ 𝔸(m; S).asOver S where
  hom := reindexAsOver e.symm S
  inv := reindexAsOver e S
  hom_inv_id := (reindexAsOver_comp e.symm e S).trans
    ((congrArg (reindexAsOver · S) e.symm_comp_self).trans (reindexAsOver_id n S))
  inv_hom_id := (reindexAsOver_comp e e.symm S).trans
    ((congrArg (reindexAsOver · S) e.self_comp_symm).trans (reindexAsOver_id m S))

/-- `reindexAsOverIso` sends `Equiv.refl` to the identity isomorphism in `Over S`. -/
@[simp]
lemma reindexAsOverIso_refl (n : Type u) (S : Scheme.{u}) :
    reindexAsOverIso (Equiv.refl n) S = Iso.refl (𝔸(n; S).asOver S) := by
  ext1
  exact reindexAsOver_id n S

/-- `reindexAsOverIso` commutes with `.symm`. -/
@[simp]
lemma reindexAsOverIso_symm {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (reindexAsOverIso e S).symm = reindexAsOverIso e.symm S :=
  rfl

/-- `reindexAsOverIso` is covariant with respect to `Equiv.trans`. -/
@[simp]
lemma reindexAsOverIso_trans {n m k : Type u} (e : n ≃ m) (e' : m ≃ k) (S : Scheme.{u}) :
    reindexAsOverIso (e.trans e') S = reindexAsOverIso e S ≪≫ reindexAsOverIso e' S := by
  ext1
  simp only [reindexAsOverIso_hom, Iso.trans_hom, reindexAsOver_comp]
  rfl

/-- Postcomposing an `S`-point `f : T ⟶ 𝔸(n; S).asOver S` with `reindexAsOver i S` precomposes its
tuple of global coordinate functions `homAsOverEquiv T f` with `i`. -/
@[simp]
lemma homAsOverEquiv_comp_reindexAsOver {n m : Type u} (i : m → n) {S : Scheme.{u}}
    (T : Over S) (f : T ⟶ 𝔸(n; S).asOver S) :
    homAsOverEquiv T (f ≫ reindexAsOver i S) = homAsOverEquiv T f ∘ i := by
  ext j
  rw [Function.comp_apply, homAsOverEquiv_comp, homAsOverEquiv_apply T f]
  exact congrArg f.left.appTop ((homAsOverEquiv_apply _ (reindexAsOver i S) j).trans
    ((congrArg (fun g : 𝔸(n; S) ⟶ 𝔸(m; S) ↦ g.appTop (coord S j))
      (reindexAsOver_left i S)).trans (reindex_appTop_coord i S j)))

/-- Compatibility of `reindexAsOver` with `TauCeti`'s ring-of-points isomorphism
`homAsOverRingEquiv`: postcomposition with `reindexAsOver i S` applies the coordinate projection
ring homomorphism `RingHom.pi (fun j ↦ Pi.evalRingHom _ (i j))`. -/
lemma homAsOverRingEquiv_comp_reindexAsOver {n m : Type u} (i : m → n) {S : Scheme.{u}}
    (T : Over S) (f : T ⟶ 𝔸(n; S).asOver S) :
    homAsOverRingEquiv T (f ≫ reindexAsOver i S) =
      RingHom.pi (fun j ↦ Pi.evalRingHom _ (i j)) (homAsOverRingEquiv T f) := by
  ext j
  simp only [homAsOverRingEquiv_apply, homAsOverEquiv_comp_reindexAsOver, Function.comp_apply,
    RingHom.pi_apply, Pi.evalRingHom_apply]

/-- For a singleton index type `n` (`[Unique n]`), `S`-morphisms `X ⟶ 𝔸(n; S)` correspond
bijectively to global functions `Γ(X, ⊤)` on `X`. -/
noncomputable def homOverUniqueEquiv (n : Type u) [Unique n] {S X : Scheme.{u}} [X.Over S] :
    { f : X ⟶ 𝔸(n; S) // f.IsOver S } ≃ Γ(X, ⊤) :=
  (homOverEquiv S).trans (Equiv.funUnique n Γ(X, ⊤))

/-- Definitional characterization of `homOverUniqueEquiv`. -/
lemma homOverUniqueEquiv_def (n : Type u) [Unique n] {S X : Scheme.{u}} [X.Over S] :
    homOverUniqueEquiv (S := S) (X := X) n =
      (homOverEquiv S).trans (Equiv.funUnique n Γ(X, ⊤)) := by rfl

/-- Evaluating `homOverUniqueEquiv` pulls back the unique coordinate `coord S default`. -/
@[simp]
lemma homOverUniqueEquiv_apply (n : Type u) [Unique n] {S X : Scheme.{u}} [X.Over S]
    (f : { f : X ⟶ 𝔸(n; S) // f.IsOver S }) :
    homOverUniqueEquiv n f = f.val.appTop (coord S default) := by
  rw [homOverUniqueEquiv_def]
  rfl

/-- The underlying morphism of `(homOverUniqueEquiv n).symm s` is
`homOfVector (X ↘ S) (fun _ ↦ s)`. -/
@[simp]
lemma homOverUniqueEquiv_symm_apply_coe (n : Type u) [Unique n] {S X : Scheme.{u}} [X.Over S]
    (s : Γ(X, ⊤)) :
    ((homOverUniqueEquiv (S := S) (X := X) n).symm s : X ⟶ 𝔸(n; S)) =
      homOfVector (X ↘ S) (fun _ : n ↦ s) := by
  rw [homOverUniqueEquiv_def]
  rfl

/-- For a singleton index type `n` (`[Unique n]`), the ring of `T`-points of the relative affine
line `𝔸(n; S).asOver S` in `Over S` is canonically ring-isomorphic to `Γ(T.left, ⊤)`. -/
noncomputable def homAsOverUniqueRingEquiv (n : Type u) [Unique n] {S : Scheme.{u}}
    (T : Over S) : (T ⟶ 𝔸(n; S).asOver S) ≃+* Γ(T.left, ⊤) :=
  (homAsOverRingEquiv (n := n) T).trans (RingEquiv.piUnique _)

/-- Definitional characterization of `homAsOverUniqueRingEquiv`. -/
lemma homAsOverUniqueRingEquiv_def (n : Type u) [Unique n] {S : Scheme.{u}} (T : Over S) :
    homAsOverUniqueRingEquiv n T =
      (homAsOverRingEquiv (n := n) T).trans (RingEquiv.piUnique _) := by rfl

/-- Evaluating `homAsOverUniqueRingEquiv` at a `T`-point pulls back `coord S default`. -/
@[simp]
lemma homAsOverUniqueRingEquiv_apply (n : Type u) [Unique n] {S : Scheme.{u}} (T : Over S)
    (f : T ⟶ 𝔸(n; S).asOver S) :
    homAsOverUniqueRingEquiv n T f = f.left.appTop (coord S default) := by
  simp only [homAsOverUniqueRingEquiv_def, RingEquiv.trans_apply, homAsOverRingEquiv_apply,
    RingEquiv.piUnique_apply, homAsOverEquiv_apply]

/-- The underlying scheme morphism of `(homAsOverUniqueRingEquiv n T).symm s` is
`homOfVector T.hom (fun _ ↦ s)`. -/
@[simp]
lemma homAsOverUniqueRingEquiv_symm_apply_left (n : Type u) [Unique n] {S : Scheme.{u}}
    (T : Over S) (s : Γ(T.left, ⊤)) :
    ((homAsOverUniqueRingEquiv n T).symm s).left = homOfVector T.hom (fun _ : n ↦ s) := by
  simp only [homAsOverUniqueRingEquiv_def, RingEquiv.symm_trans_apply,
    RingEquiv.piUnique_symm_apply, homAsOverRingEquiv_symm_apply, homAsOverEquiv_symm_apply_left]
  rfl

end Reindex

/-! ### 2. Empty-Index Collapse Isomorphism -/

section Empty

/-- When the coordinate index type `n` is empty, the canonical section `S ⟶ 𝔸(n; S)` of the
structure projection `𝔸(n; S) ↘ S` determined by the empty tuple of global functions. -/
noncomputable def fromBaseOfIsEmpty (n : Type u) [IsEmpty n] (S : Scheme.{u}) : S ⟶ 𝔸(n; S) :=
  homOfVector (𝟙 S) isEmptyElim

/-- Definitional characterization of `fromBaseOfIsEmpty`. -/
lemma fromBaseOfIsEmpty_def (n : Type u) [IsEmpty n] (S : Scheme.{u}) :
    fromBaseOfIsEmpty n S = homOfVector (𝟙 S) isEmptyElim := by rfl

/-- `fromBaseOfIsEmpty n S` is a section of the canonical structure morphism `𝔸(n; S) ↘ S`. -/
@[simp, reassoc]
lemma fromBaseOfIsEmpty_over (n : Type u) [IsEmpty n] (S : Scheme.{u}) :
    fromBaseOfIsEmpty n S ≫ 𝔸(n; S) ↘ S = 𝟙 S := by
  rw [fromBaseOfIsEmpty_def, homOfVector_over]

/-- Composing the structure morphism `𝔸(n; S) ↘ S` with `fromBaseOfIsEmpty n S` yields the identity
on `𝔸(n; S)` when `[IsEmpty n]`. -/
@[reassoc (attr := simp)]
lemma over_comp_fromBaseOfIsEmpty (n : Type u) [IsEmpty n] (S : Scheme.{u}) :
    (𝔸(n; S) ↘ S) ≫ fromBaseOfIsEmpty n S = 𝟙 𝔸(n; S) := by
  apply hom_ext
  · rw [Category.assoc, fromBaseOfIsEmpty_over, Category.comp_id, Category.id_comp]
  · intro i
    exact isEmptyElim i

/-- Relative affine space over `S` indexed by an empty type `n` collapses canonically to `S`. -/
@[expose, simps]
noncomputable def emptyIso (n : Type u) [IsEmpty n] (S : Scheme.{u}) : 𝔸(n; S) ≅ S where
  hom := 𝔸(n; S) ↘ S
  inv := fromBaseOfIsEmpty n S
  hom_inv_id := over_comp_fromBaseOfIsEmpty n S
  inv_hom_id := fromBaseOfIsEmpty_over n S

/-- Base-change naturality of `fromBaseOfIsEmpty` along any scheme morphism `f : S ⟶ T`. -/
@[reassoc]
lemma comp_fromBaseOfIsEmpty (n : Type u) [IsEmpty n] {S T : Scheme.{u}} (f : S ⟶ T) :
    f ≫ fromBaseOfIsEmpty n T = fromBaseOfIsEmpty n S ≫ map n f := by
  apply hom_ext
  · rw [Category.assoc, fromBaseOfIsEmpty_over, Category.comp_id, Category.assoc, map_over,
      fromBaseOfIsEmpty_over_assoc]
  · intro i
    exact isEmptyElim i

end Empty

/-! ### 3. Iterated Fiber-Base Sum Decomposition -/

section Sum

/-- The canonical comparison morphism `𝔸(m; 𝔸(n; S)) ⟶ 𝔸(n ⊕ m; S)` combining the pulled-back base
coordinates on `𝔸(n; S)` with the relative fiber coordinates on `𝔸(m; 𝔸(n; S))`. -/
noncomputable def sumIsoHom (n m : Type u) (S : Scheme.{u}) :
    𝔸(m; 𝔸(n; S)) ⟶ 𝔸(n ⊕ m; S) :=
  homOfVector ((𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)) ≫ 𝔸(n; S) ↘ S)
    (Sum.elim (fun i ↦ (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i)) (coord 𝔸(n; S)))

/-- Definitional characterization of `sumIsoHom`. -/
lemma sumIsoHom_def (n m : Type u) (S : Scheme.{u}) :
    sumIsoHom n m S =
      homOfVector ((𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)) ≫ 𝔸(n; S) ↘ S)
        (Sum.elim (fun i ↦ (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i)) (coord 𝔸(n; S))) := by rfl

/-- The canonical inverse comparison morphism `𝔸(n ⊕ m; S) ⟶ 𝔸(m; 𝔸(n; S))` projecting onto the
first summand `𝔸(n; S)` via `reindex Sum.inl S` and supplying the second-summand coordinates. -/
noncomputable def sumIsoInv (n m : Type u) (S : Scheme.{u}) :
    𝔸(n ⊕ m; S) ⟶ 𝔸(m; 𝔸(n; S)) :=
  homOfVector (reindex Sum.inl S) (fun j ↦ coord S (.inr j))

/-- Definitional characterization of `sumIsoInv`. -/
lemma sumIsoInv_def (n m : Type u) (S : Scheme.{u}) :
    sumIsoInv n m S = homOfVector (reindex Sum.inl S) (fun j ↦ coord S (.inr j)) := by rfl

/-- `sumIsoHom` commutes with the iterated structure morphism to `S`. -/
@[simp, reassoc]
lemma sumIsoHom_over (n m : Type u) (S : Scheme.{u}) :
    sumIsoHom n m S ≫ 𝔸(n ⊕ m; S) ↘ S = (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)) ≫ 𝔸(n; S) ↘ S := by
  rw [sumIsoHom_def, homOfVector_over]

/-- `sumIsoHom` pulls back a left-summand coordinate `coord S (.inl i)` to the pullback of
`coord S i` along `𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)`. -/
@[simp]
lemma sumIsoHom_appTop_coord_inl (n m : Type u) (S : Scheme.{u}) (i : n) :
    (sumIsoHom n m S).appTop (coord S (.inl i)) =
      (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i) := by
  rw [sumIsoHom_def, homOfVector_appTop_coord, Sum.elim_inl]

/-- `sumIsoHom` pulls back a right-summand coordinate `coord S (.inr j)` to the fiber coordinate
`coord 𝔸(n; S) j`. -/
@[simp]
lemma sumIsoHom_appTop_coord_inr (n m : Type u) (S : Scheme.{u}) (j : m) :
    (sumIsoHom n m S).appTop (coord S (.inr j)) = coord 𝔸(n; S) j := by
  rw [sumIsoHom_def, homOfVector_appTop_coord, Sum.elim_inr]

/-- Composing `sumIsoInv` with the projection `𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)` recovers
`reindex Sum.inl S`. -/
@[reassoc (attr := simp)]
lemma sumIsoInv_over_left (n m : Type u) (S : Scheme.{u}) :
    sumIsoInv n m S ≫ 𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S) = reindex Sum.inl S := by
  rw [sumIsoInv_def, homOfVector_over]

/-- `sumIsoInv` commutes with the structure projections down to the base scheme `S`. -/
@[reassoc]
lemma sumIsoInv_over (n m : Type u) (S : Scheme.{u}) :
    sumIsoInv n m S ≫ (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)) ≫ 𝔸(n; S) ↘ S = 𝔸(n ⊕ m; S) ↘ S := by
  rw [sumIsoInv_over_left_assoc, reindex_over]

/-- `sumIsoInv` pulls back the `j`-th fiber coordinate on `𝔸(m; 𝔸(n; S))` to `coord S (.inr j)`. -/
@[simp]
lemma sumIsoInv_appTop_coord (n m : Type u) (S : Scheme.{u}) (j : m) :
    (sumIsoInv n m S).appTop (coord 𝔸(n; S) j) = coord S (.inr j) := by
  rw [sumIsoInv_def, homOfVector_appTop_coord]

/-- `sumIsoInv` pulls back the pulled-back base coordinate
`(𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i)` to `coord S (.inl i)`. -/
@[simp]
lemma sumIsoInv_appTop_over_appTop_coord (n m : Type u) (S : Scheme.{u}) (i : n) :
    (sumIsoInv n m S).appTop ((𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)).appTop (coord S i)) =
      coord S (.inl i) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sumIsoInv_over_left,
    reindex_appTop_coord]

/-- Composing `sumIsoHom` with `reindex Sum.inl S` recovers the projection
`𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S)`. -/
@[reassoc (attr := simp)]
lemma sumIsoHom_reindex_inl (n m : Type u) (S : Scheme.{u}) :
    sumIsoHom n m S ≫ reindex Sum.inl S = 𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S) := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, sumIsoHom_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      sumIsoHom_appTop_coord_inl]

/-- `sumIsoHom` followed by `sumIsoInv` is the identity on `𝔸(m; 𝔸(n; S))`. -/
@[reassoc (attr := simp)]
lemma sumIsoHom_sumIsoInv (n m : Type u) (S : Scheme.{u}) :
    sumIsoHom n m S ≫ sumIsoInv n m S = 𝟙 𝔸(m; 𝔸(n; S)) := by
  apply hom_ext
  · rw [Category.assoc, sumIsoInv_over_left, sumIsoHom_reindex_inl, Category.id_comp]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoInv_appTop_coord,
      sumIsoHom_appTop_coord_inr, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- `sumIsoInv` followed by `sumIsoHom` is the identity on `𝔸(n ⊕ m; S)`. -/
@[reassoc (attr := simp)]
lemma sumIsoInv_sumIsoHom (n m : Type u) (S : Scheme.{u}) :
    sumIsoInv n m S ≫ sumIsoHom n m S = 𝟙 𝔸(n ⊕ m; S) := by
  apply hom_ext
  · rw [Category.assoc, sumIsoHom_over, sumIsoInv_over, Category.id_comp]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inl,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sumIsoInv_over_left,
        reindex_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inr,
        sumIsoInv_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- Canonical isomorphism `𝔸(m; 𝔸(n; S)) ≅ 𝔸(n ⊕ m; S)` identifying an iterated relative affine
space with the relative affine space indexed by the disjoint union `n ⊕ m`. -/
@[expose, simps]
noncomputable def sumIso (n m : Type u) (S : Scheme.{u}) :
    𝔸(m; 𝔸(n; S)) ≅ 𝔸(n ⊕ m; S) where
  hom := sumIsoHom n m S
  inv := sumIsoInv n m S
  hom_inv_id := sumIsoHom_sumIsoInv n m S
  inv_hom_id := sumIsoInv_sumIsoHom n m S

/-- Base-change naturality of `sumIsoHom` along a scheme morphism `f : S ⟶ T`. -/
@[reassoc]
lemma map_map_sumIsoHom (n m : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    map m (map n f) ≫ sumIsoHom n m T = sumIsoHom n m S ≫ map (n ⊕ m) f := by
  apply hom_ext
  · rw [Category.assoc, sumIsoHom_over, map_over_assoc, map_over, Category.assoc, map_over,
      sumIsoHom_over_assoc]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inl,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, map_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        map_appTop_coord, sumIsoHom_appTop_coord_inl]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumIsoHom_appTop_coord_inr,
        map_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
        sumIsoHom_appTop_coord_inr]

/-- Base-change naturality of `sumIsoInv` along a scheme morphism `f : S ⟶ T`. -/
@[reassoc]
lemma map_sumIsoInv (n m : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    map (n ⊕ m) f ≫ sumIsoInv n m T = sumIsoInv n m S ≫ map m (map n f) := by
  have : Mono (sumIsoHom n m T) := (inferInstance : IsIso (sumIso n m T).hom).mono_of_iso
  rw [← cancel_mono (sumIsoHom n m T), Category.assoc, sumIsoInv_sumIsoHom, Category.comp_id,
    Category.assoc, map_map_sumIsoHom, sumIsoInv_sumIsoHom_assoc]

end Sum

/-! ### 4. Relative Fiber Product Decomposition and Concrete Witness -/

section PullbackSum

/-- Given morphisms `a : W ⟶ 𝔸(n; S)` and `b : W ⟶ 𝔸(m; S)`, `liftSum a b : W ⟶ 𝔸(n ⊕ m; S)`
combines the base morphism `a ≫ 𝔸(n; S) ↘ S` with the pulled-back coordinates from `a` on `n` and
`b` on `m`. When `a` and `b` agree over `S`, this is their universal lift to the fiber product. -/
noncomputable def liftSum {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) : W ⟶ 𝔸(n ⊕ m; S) :=
  homOfVector (a ≫ 𝔸(n; S) ↘ S)
    (Sum.elim (fun i ↦ a.appTop (coord S i)) (fun j ↦ b.appTop (coord S j)))

/-- Definitional characterization of `liftSum`. -/
lemma liftSum_def {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) :
    liftSum a b =
      homOfVector (a ≫ 𝔸(n; S) ↘ S)
        (Sum.elim (fun i ↦ a.appTop (coord S i)) (fun j ↦ b.appTop (coord S j))) := by rfl

/-- `liftSum a b` projects to `S` via `a ≫ 𝔸(n; S) ↘ S`. -/
@[reassoc (attr := simp)]
lemma liftSum_over {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) :
    liftSum a b ≫ 𝔸(n ⊕ m; S) ↘ S = a ≫ 𝔸(n; S) ↘ S := by
  rw [liftSum_def, homOfVector_over]

/-- `liftSum a b` pulls back a left-summand coordinate `coord S (.inl i)` via `a`. -/
@[simp]
lemma liftSum_appTop_coord_inl {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) (i : n) :
    (liftSum a b).appTop (coord S (.inl i)) = a.appTop (coord S i) := by
  rw [liftSum_def, homOfVector_appTop_coord, Sum.elim_inl]

/-- `liftSum a b` pulls back a right-summand coordinate `coord S (.inr j)` via `b`. -/
@[simp]
lemma liftSum_appTop_coord_inr {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) (j : m) :
    (liftSum a b).appTop (coord S (.inr j)) = b.appTop (coord S j) := by
  rw [liftSum_def, homOfVector_appTop_coord, Sum.elim_inr]

/-- Projecting `liftSum a b` onto the first summand `𝔸(n; S)` recovers `a`. -/
@[reassoc (attr := simp)]
lemma liftSum_reindex_inl {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) :
    liftSum a b ≫ reindex Sum.inl S = a := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, liftSum_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      liftSum_appTop_coord_inl]

/-- When `a` and `b` commute over `S`, projecting `liftSum a b` onto the second summand `𝔸(m; S)`
recovers `b`. -/
@[reassoc]
lemma liftSum_reindex_inr {W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    {a : W ⟶ 𝔸(n; S)} {b : W ⟶ 𝔸(m; S)}
    (hab : a ≫ 𝔸(n; S) ↘ S = b ≫ 𝔸(m; S) ↘ S) :
    liftSum a b ≫ reindex Sum.inr S = b := by
  apply hom_ext
  · rw [Category.assoc, reindex_over, liftSum_over, hab]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      liftSum_appTop_coord_inr]

/-- Precomposing `liftSum a b` with a scheme morphism `g : V ⟶ W` distributes into both factors. -/
@[reassoc]
lemma comp_liftSum {V W : Scheme.{u}} {n m : Type u} {S : Scheme.{u}}
    (g : V ⟶ W) (a : W ⟶ 𝔸(n; S)) (b : W ⟶ 𝔸(m; S)) :
    g ≫ liftSum a b = liftSum (g ≫ a) (g ≫ b) := by
  apply hom_ext
  · rw [Category.assoc, liftSum_over, liftSum_over, Category.assoc]
  · rintro (i | j)
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, liftSum_appTop_coord_inl,
        liftSum_appTop_coord_inl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, liftSum_appTop_coord_inr,
        liftSum_appTop_coord_inr, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The coordinate projections `reindex Sum.inl S : 𝔸(n ⊕ m; S) ⟶ 𝔸(n; S)` and
`reindex Sum.inr S : 𝔸(n ⊕ m; S) ⟶ 𝔸(m; S)` exhibit `𝔸(n ⊕ m; S)` as the fiber product
`𝔸(n; S) ×_S 𝔸(m; S)` over `S`. -/
theorem isPullback_reindex_inl_inr (n m : Type u) (S : Scheme.{u}) :
    IsPullback (reindex (Sum.inl : n → n ⊕ m) S) (reindex (Sum.inr : m → n ⊕ m) S)
      (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) := by
  have hw : reindex (Sum.inl : n → n ⊕ m) S ≫ 𝔸(n; S) ↘ S =
      reindex (Sum.inr : m → n ⊕ m) S ≫ 𝔸(m; S) ↘ S := by
    rw [reindex_over, reindex_over]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s ↦ liftSum s.fst s.snd)
    (fun s ↦ liftSum_reindex_inl s.fst s.snd)
    (fun s ↦ liftSum_reindex_inr s.condition)
    (fun s k hk₁ hk₂ ↦ ?_)
  apply hom_ext
  · calc
      k ≫ 𝔸(n ⊕ m; S) ↘ S = (k ≫ reindex Sum.inl S) ≫ 𝔸(n; S) ↘ S := by
        rw [Category.assoc, reindex_over]
      _ = s.fst ≫ 𝔸(n; S) ↘ S := by rw [hk₁]
      _ = liftSum s.fst s.snd ≫ 𝔸(n ⊕ m; S) ↘ S := (liftSum_over s.fst s.snd).symm
  · rintro (i | j)
    · calc
        k.appTop (coord S (.inl i)) = (k ≫ reindex Sum.inl S).appTop (coord S i) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord]
        _ = s.fst.appTop (coord S i) := by rw [hk₁]
        _ = (liftSum s.fst s.snd).appTop (coord S (.inl i)) :=
          (liftSum_appTop_coord_inl s.fst s.snd i).symm
    · calc
        k.appTop (coord S (.inr j)) = (k ≫ reindex Sum.inr S).appTop (coord S j) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord]
        _ = s.snd.appTop (coord S j) := by rw [hk₂]
        _ = (liftSum s.fst s.snd).appTop (coord S (.inr j)) :=
          (liftSum_appTop_coord_inr s.fst s.snd j).symm

/-- Canonical isomorphism `𝔸(n ⊕ m; S) ≅ pullback (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S)` induced by the
universal pullback square `isPullback_reindex_inl_inr`. -/
noncomputable def sumIsoPullback (n m : Type u) (S : Scheme.{u}) :
    𝔸(n ⊕ m; S) ≅ pullback (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) :=
  (isPullback_reindex_inl_inr n m S).isoPullback

/-- Definitional characterization of `sumIsoPullback`. -/
lemma sumIsoPullback_def (n m : Type u) (S : Scheme.{u}) :
    sumIsoPullback n m S = (isPullback_reindex_inl_inr n m S).isoPullback := by rfl

/-- Composing `(sumIsoPullback n m S).hom` with `pullback.fst` recovers `reindex Sum.inl S`. -/
@[reassoc (attr := simp)]
lemma sumIsoPullback_hom_fst (n m : Type u) (S : Scheme.{u}) :
    (sumIsoPullback n m S).hom ≫ pullback.fst (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) =
      reindex Sum.inl S :=
  (isPullback_reindex_inl_inr n m S).isoPullback_hom_fst

/-- Composing `(sumIsoPullback n m S).hom` with `pullback.snd` recovers `reindex Sum.inr S`. -/
@[reassoc (attr := simp)]
lemma sumIsoPullback_hom_snd (n m : Type u) (S : Scheme.{u}) :
    (sumIsoPullback n m S).hom ≫ pullback.snd (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) =
      reindex Sum.inr S :=
  (isPullback_reindex_inl_inr n m S).isoPullback_hom_snd

/-- Composing `(sumIsoPullback n m S).inv` with `reindex Sum.inl S` recovers `pullback.fst`. -/
@[reassoc (attr := simp)]
lemma sumIsoPullback_inv_reindex_inl (n m : Type u) (S : Scheme.{u}) :
    (sumIsoPullback n m S).inv ≫ reindex Sum.inl S =
      pullback.fst (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) :=
  (isPullback_reindex_inl_inr n m S).isoPullback_inv_fst

/-- Composing `(sumIsoPullback n m S).inv` with `reindex Sum.inr S` recovers `pullback.snd`. -/
@[reassoc (attr := simp)]
lemma sumIsoPullback_inv_reindex_inr (n m : Type u) (S : Scheme.{u}) :
    (sumIsoPullback n m S).inv ≫ reindex Sum.inr S =
      pullback.snd (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S) :=
  (isPullback_reindex_inl_inr n m S).isoPullback_inv_snd

/-- Explicit formula for the inverse of `sumIsoPullback` in terms of `liftSum` applied to the two
canonical pullback projections. -/
lemma sumIsoPullback_inv_eq_liftSum (n m : Type u) (S : Scheme.{u}) :
    (sumIsoPullback n m S).inv =
      liftSum (pullback.fst (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S))
        (pullback.snd (𝔸(n; S) ↘ S) (𝔸(m; S) ↘ S)) := by
  apply (isPullback_reindex_inl_inr n m S).hom_ext
  · rw [sumIsoPullback_inv_reindex_inl, liftSum_reindex_inl]
  · rw [sumIsoPullback_inv_reindex_inr, liftSum_reindex_inr pullback.condition]

/-- Concrete non-degeneracy witness over `Spec (.of ℤ)`: swapping the two coordinates of the
affine plane `𝔸(Fin 2; Spec (.of ℤ))` via `reindexIso (Equiv.swap 0 1)` produces a non-identity
automorphism. -/
theorem reindexIso_swap_fin_two_spec_int_hom_ne_id :
    (reindexIso (Equiv.swap (0 : Fin 2) 1) (Spec (.of ℤ))).hom ≠
      𝟙 𝔸(Fin 2; Spec (.of ℤ)) := by
  intro h
  have h₁ := congrArg ((SpecIso (Fin 2) (.of ℤ)).inv ≫ ·) h
  have h₂ := congrArg
    (fun φ ↦ (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) (CommRingCat.of ℤ)))).hom
      (φ.appTop (coord (Spec (.of ℤ)) 0))) h₁
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindexIso_hom, reindex_appTop_coord,
    Equiv.symm_swap, Equiv.swap_apply_left, SpecIso_inv_appTop_coord, Category.comp_id,
    SpecIso_inv_appTop_coord] at h₂
  simp only [Iso.inv_hom_id_apply] at h₂
  have h₃ := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0)) h₂
  simp at h₃

end PullbackSum

end PaperLib.AlgebraicGeometry.AffineSpace
