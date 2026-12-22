/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Abelian.CotorsionPair

/-!
# Resolution Hulls, Gorenstein Projectives, and Wakamatsu Tilting Subcategories

This module develops positive $\mathrm{Ext}$-self-orthogonal subcategories, infinite right and left
resolution hulls, relative right Gorenstein and Gorenstein projective subcategories, and Wakamatsu
tilting pairs, subcategories, and modules in abelian categories admitting $\mathrm{Ext}$ groups,
extending `CategoryTheory.ObjectProperty.positiveExtLeftOrthogonal`, `positiveExtRightOrthogonal`,
`TauCeti.additiveClosure`, and `CategoryTheory.Abelian.IsCotorsionPair`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.ObjectProperty.IsPosExtSelfOrthogonal`: positive $\mathrm{Ext}$-self-orthogonality
  $\mathcal{W} \subseteq {}^{\perp_{\ge 1}}\mathcal{W}$ of a subcategory $\mathcal{W}$.
* `CategoryTheory.ObjectProperty.rightResolutionHull`,
  `CategoryTheory.ObjectProperty.leftResolutionHull`: infinite right and left resolution hulls
  $\mathcal{X}_{\mathcal{W}}$ and ${}_{\mathcal{C}}\mathcal{X}$.
* `CategoryTheory.ObjectProperty.rightGorenstein`,
  `CategoryTheory.Abelian.rightGorensteinProjective`: relative right Gorenstein subcategory
  $\mathrm{r}\mathbf{G}(\mathcal{W})$ and Gorenstein projective subcategory
  $\mathrm{GP}(\mathcal{B}) := \mathrm{r}\mathbf{G}(\mathrm{Proj}(\mathcal{B}))$.
* `CategoryTheory.Abelian.IsWakamatsuTiltingPair`,
  `CategoryTheory.Abelian.IsWakamatsuTiltingSubcategory`,
  `CategoryTheory.Abelian.IsWakamatsuTiltingModule`: Wakamatsu tilting pairs, subcategories, and
  modules relative to an object $R$.

## Main results

* `TauCeti.strictMap_additiveClosure_le`, `TauCeti.map_additiveClosure_le`,
  `TauCeti.strictMap_additiveClosure_le_self_iff`: preservation of `TauCeti.additiveClosure` under
  additive functors.
* `CategoryTheory.ObjectProperty.posExtLeftOrthogonal_isoClosure`,
  `CategoryTheory.ObjectProperty.posExtRightOrthogonal_isoClosure`,
  `CategoryTheory.ObjectProperty.instIsClosedUnderKernelsOfEpiPosExtLeftOrthogonal`,
  `CategoryTheory.ObjectProperty.instIsClosedUnderCokernelsOfMonoPosExtRightOrthogonal`,
  `CategoryTheory.ObjectProperty.posExtLeftOrthogonal_strictMap_additiveClosure`: closure and
  additive-functor invariance of positive $\mathrm{Ext}$-orthogonals.
* `CategoryTheory.ObjectProperty.rightResolutionHull_eq_rightGorenstein`,
  `CategoryTheory.Abelian.rightGorensteinProjective_eq_rightResolutionHull`,
  `CategoryTheory.ObjectProperty.leftResolutionHull_isProjective_eq_top`: identification of
  relative right Gorenstein subcategories with right resolution hulls for self-orthogonal
  subcategories, and exhaustiveness of `leftResolutionHull (isProjective B)` under enough
  projectives.
* `CategoryTheory.ObjectProperty.rightResolutionHull_biprod`,
  `CategoryTheory.ObjectProperty.leftResolutionHull_biprod`,
  `CategoryTheory.ShortComplex.ShortExact.nonempty_retract_cokernel_comp`,
  `CategoryTheory.ObjectProperty.isStableUnderRetracts_rightResolutionHull`,
  `CategoryTheory.ObjectProperty.additiveClosure_le_rightResolutionHull_additiveClosure_iff`:
  binary biproduct and retract stability of resolution hulls.
* `CategoryTheory.Abelian.isWakamatsuTiltingSubcategory_iff_pair`,
  `CategoryTheory.Abelian.isWakamatsuTiltingSubcategory_iff_of_enoughProjectives`,
  `CategoryTheory.Abelian.isWakamatsuTiltingPair_isoClosure_iff`,
  `CategoryTheory.Abelian.isWakamatsuTiltingSubcategory_isProjective`,
  `CategoryTheory.Abelian.isWakamatsuTiltingModule_self`: characterizations and canonical examples
  of Wakamatsu tilting pairs, subcategories, and modules, with concrete witnesses and
  non-examples in `ModuleCat.{0} ℤ`.

## References

* T. Wakamatsu, *On modules with trivial self-extensions*, J. Algebra (1988),
  `doi:10.1016/0021-8693(88)90215-3`.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, Walter de Gruyter (2000),
  `doi:10.1515/9783110803662`.
* F. Mantese and I. Reiten, *Wakamatsu tilting modules*, J. Algebra (2004),
  `doi:10.1016/j.jalgebra.2004.03.023`.
* A. Beligiannis and I. Reiten, *Homological and homotopical aspects of torsion theories*,
  Mem. Amer. Math. Soc. (2007), `doi:10.1090/memo/0883`.
* H. Krause, *Homological Theory of Representations*, Cambridge University Press (2021),
  `doi:10.1017/9781108979108`.
* Y. Wang, H. Luo, Y.-Z. Liu, J. He, and D. Wu, *Wakamatsu tilting subcategories and weak
  support tau-tilting subcategories in recollements*, `arXiv:2409.07026` (2024),
  `doi:10.48550/arxiv.2409.07026`.

## Tags

abelian category, Ext-orthogonal, resolution hull, Gorenstein projective, Wakamatsu tilting
-/

public section

universe w w' v v' u u'

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

/-! ### Closure properties of `isProjective` and `TauCeti.additiveClosure` -/

namespace CategoryTheory.ObjectProperty

section ProjectiveAndAdditiveClosure
variable {B : Type u} [Category.{v} B]

/-- The isomorphism closure of `isProjective B` equals `isProjective B`:
$\overline{\mathrm{Proj}(\mathcal{B})}^{\cong} = \mathrm{Proj}(\mathcal{B})$. -/
@[simp] theorem isoClosure_isProjective : (isProjective B).isoClosure = isProjective B :=
  (isProjective B).isoClosure_eq_self

/-- For every object `M` in a preadditive category with finite biproducts,
`(additiveClosure M).isoClosure = additiveClosure M`. -/
@[simp] theorem isoClosure_additiveClosure [Preadditive B] [Limits.HasFiniteBiproducts B] (M : B) :
    (TauCeti.additiveClosure M).isoClosure = TauCeti.additiveClosure M :=
  (TauCeti.additiveClosure M).isoClosure_eq_self

end ProjectiveAndAdditiveClosure

end CategoryTheory.ObjectProperty

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

section AdditiveFunctorImages
variable {B : Type u} {A : Type u'} [Category.{v} B] [Category.{v'} A]
  [Preadditive B] [Preadditive A] [HasFiniteBiproducts B] [HasFiniteBiproducts A]

/-- Any additive functor `L : B ⥤ A` maps the strict image of `additiveClosure M` into
`additiveClosure (L.obj M)`: $L(\mathrm{add}(M)) \subseteq \mathrm{add}(L(M))$. -/
theorem strictMap_additiveClosure_le (L : B ⥤ A) [L.Additive] (M : B) :
    (additiveClosure M).strictMap L ≤ additiveClosure (L.obj M) := by
  rintro _ ⟨X, hX⟩
  obtain ⟨k, ⟨r⟩⟩ := additiveClosure_iff.mp hX
  exact additiveClosure_iff.mpr
    ⟨k, ⟨(r.map L).trans (L.mapBiproduct (fun _ : Fin k ↦ M)).retract⟩⟩

/-- Any additive functor `L : B ⥤ A` maps the essential image of `additiveClosure M` into
`additiveClosure (L.obj M)`: $L^{\cong}(\mathrm{add}(M)) \subseteq \mathrm{add}(L(M))$. -/
theorem map_additiveClosure_le (L : B ⥤ A) [L.Additive] (M : B) :
    (additiveClosure M).map L ≤ additiveClosure (L.obj M) := by
  rw [← ObjectProperty.isoClosure_strictMap, ObjectProperty.isoClosure_le_iff]
  exact strictMap_additiveClosure_le L M

/-- For an additive endofunctor `H : B ⥤ B`, $H(\mathrm{add}(M)) \subseteq \mathrm{add}(M)$ holds
if and only if $H(M) \in \mathrm{add}(M)$. -/
theorem strictMap_additiveClosure_le_self_iff (H : B ⥤ B) [H.Additive] (M : B) :
    (additiveClosure M).strictMap H ≤ additiveClosure M ↔ additiveClosure M (H.obj M) :=
  ⟨fun h ↦ h (H.obj M) ((additiveClosure M).strictMap_obj H (additiveClosure_self M)),
   fun h ↦ (strictMap_additiveClosure_le H M).trans (additiveClosure_mono h)⟩

end AdditiveFunctorImages

end TauCeti

/-! ### Positive `Ext`-orthogonal complements and self-orthogonal subcategories -/

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section PosExtSelfOrthogonal
variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B]

/-- A subcategory `W : ObjectProperty B` is positive `Ext`-self-orthogonal if
`W ≤ W.positiveExtLeftOrthogonal` ($\mathcal{W} \subseteq {}^{\perp_{\ge 1}}\mathcal{W}$). -/
@[expose] def IsPosExtSelfOrthogonal (W : ObjectProperty B) : Prop :=
  W ≤ W.positiveExtLeftOrthogonal

/-- Definitional formula for `W.IsPosExtSelfOrthogonal`. -/
lemma isPosExtSelfOrthogonal_def (W : ObjectProperty B) :
    W.IsPosExtSelfOrthogonal = (W ≤ W.positiveExtLeftOrthogonal) := rfl

/-- `W` is positive `Ext`-self-orthogonal iff `Ext^{k+1}(X, Y) = 0` for all `X, Y ∈ W`. -/
@[grind =] theorem isPosExtSelfOrthogonal_iff {W : ObjectProperty B} :
    IsPosExtSelfOrthogonal.{w} W ↔
      ∀ ⦃X Y : B⦄, W X → W Y → ∀ (k : ℕ) (e : Ext.{w} X Y (k + 1)), e = 0 :=
  ⟨fun h _ _ hX hY k e ↦
     extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp (h _ hX) k) hY e,
   fun h _ hX ↦ positiveExtLeftOrthogonal_iff.mpr fun k ↦
     extLeftOrthogonal_iff.mpr fun _ hY e ↦ h hX hY k e⟩

/-- Symmetry of positive `Ext`-self-orthogonality:
$\mathcal{W} \subseteq {}^{\perp_{\ge 1}}\mathcal{W} \iff
\mathcal{W} \subseteq \mathcal{W}^{\perp_{\ge 1}}$. -/
theorem le_posExtLeftOrthogonal_iff_le_posExtRightOrthogonal (W : ObjectProperty B) :
    W ≤ W.positiveExtLeftOrthogonal ↔ W ≤ W.positiveExtRightOrthogonal :=
  ⟨fun h _ hY ↦ positiveExtRightOrthogonal_iff.mpr fun k ↦
     extRightOrthogonal_iff.mpr fun _ hX e ↦
       extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp (h _ hX) k) hY e,
   fun h _ hX ↦ positiveExtLeftOrthogonal_iff.mpr fun k ↦
     extLeftOrthogonal_iff.mpr fun _ hY e ↦
       extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp (h _ hY) k) hX e⟩

/-- Antitone heredity of `IsPosExtSelfOrthogonal`: any subproperty `W₁ ≤ W₂` of a self-orthogonal
property `W₂` is self-orthogonal. -/
theorem IsPosExtSelfOrthogonal.anti {W₁ W₂ : ObjectProperty B} (hle : W₁ ≤ W₂)
    (h₂ : IsPosExtSelfOrthogonal.{w} W₂) : IsPosExtSelfOrthogonal.{w} W₁ :=
  hle.trans (h₂.trans (positiveExtLeftOrthogonal_antitone hle))

/-- Left positive `Ext`-orthogonal invariance under `isoClosure`:
${}^{\perp_{\ge 1}}(\overline{\mathcal{W}}^{\cong}) = {}^{\perp_{\ge 1}}\mathcal{W}$. -/
@[simp] theorem posExtLeftOrthogonal_isoClosure (W : ObjectProperty B) :
    W.isoClosure.positiveExtLeftOrthogonal = W.positiveExtLeftOrthogonal := by
  refine le_antisymm (positiveExtLeftOrthogonal_antitone W.le_isoClosure) fun X hX ↦
    positiveExtLeftOrthogonal_iff.mpr fun k ↦
      extLeftOrthogonal_iff.mpr fun Y ⟨Y', hY', ⟨e⟩⟩ x ↦ ?_
  exact (extRightOrthogonalObj_iff X (k + 1) Y).mp
    ((extRightOrthogonalObj X (k + 1)).prop_of_iso e.symm
      ((extRightOrthogonalObj_iff X (k + 1) Y').mpr
        (extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp hX k) hY'))) x

/-- Right positive `Ext`-orthogonal invariance under `isoClosure`:
$(\overline{\mathcal{W}}^{\cong})^{\perp_{\ge 1}} = \mathcal{W}^{\perp_{\ge 1}}$. -/
@[simp] theorem posExtRightOrthogonal_isoClosure (W : ObjectProperty B) :
    W.isoClosure.positiveExtRightOrthogonal = W.positiveExtRightOrthogonal := by
  refine le_antisymm (positiveExtRightOrthogonal_antitone W.le_isoClosure) fun Y hY ↦
    positiveExtRightOrthogonal_iff.mpr fun k ↦
      extRightOrthogonal_iff.mpr fun X ⟨X', hX', ⟨e⟩⟩ x ↦ ?_
  exact ext_eq_zero_of_iso e
    (extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp hY k) hX') x

/-- `W.isoClosure` is positive `Ext`-self-orthogonal if and only if `W` is. -/
theorem isPosExtSelfOrthogonal_isoClosure_iff (W : ObjectProperty B) :
    IsPosExtSelfOrthogonal.{w} W.isoClosure ↔ IsPosExtSelfOrthogonal.{w} W := by
  rw [isPosExtSelfOrthogonal_def, posExtLeftOrthogonal_isoClosure, isoClosure_le_iff,
    isPosExtSelfOrthogonal_def]

/-- `W.positiveExtLeftOrthogonal` is closed under kernels of epimorphisms. -/
instance instIsClosedUnderKernelsOfEpiPosExtLeftOrthogonal (W : ObjectProperty B) :
    W.positiveExtLeftOrthogonal.IsClosedUnderKernelsOfEpi :=
  (isClosedUnderKernelsOfEpi_iff_shortExact _).mpr fun _ hS h₂ h₃ ↦
    positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS h₂ h₃

/-- `C'.positiveExtRightOrthogonal` is closed under cokernels of monomorphisms. -/
instance instIsClosedUnderCokernelsOfMonoPosExtRightOrthogonal (C' : ObjectProperty B) :
    C'.positiveExtRightOrthogonal.IsClosedUnderCokernelsOfMono :=
  (isClosedUnderCokernelsOfMono_iff_shortExact _).mpr fun _ hS h₁ h₂ ↦
    positiveExtRightOrthogonal_prop_X₃_of_shortExact hS h₁ h₂

/-- `additiveClosure M` is positive `Ext`-self-orthogonal if and only if `M` is self-orthogonal
(`Abelian.IsSelfOrthogonal M`, i.e., $\mathrm{Ext}^j_{\mathcal{B}}(M, M) = 0$ for all $j \ge 1$). -/
theorem isPosExtSelfOrthogonal_additiveClosure_iff (M : B) :
    IsPosExtSelfOrthogonal.{w} (additiveClosure M) ↔ IsSelfOrthogonal M := by
  rw [isPosExtSelfOrthogonal_def, positiveExtLeftOrthogonal_additiveClosure, additiveClosure_le_iff,
    posExtLeftOrthogonalObj_iff, isSelfOrthogonal_iff]

/-- Projective objects lie in every left positive `Ext`-orthogonal:
$\mathrm{Proj}(\mathcal{B}) \subseteq {}^{\perp_{\ge 1}}\mathcal{W}$. -/
theorem isProjective_le_posExtLeftOrthogonal (W : ObjectProperty B) :
    isProjective B ≤ W.positiveExtLeftOrthogonal :=
  fun Q hQ ↦ by have : Projective Q := hQ; exact W.positiveExtLeftOrthogonal_of_projective Q

/-- The right positive `Ext`-orthogonal of `isProjective B` is all of `B`:
$(\mathrm{Proj}(\mathcal{B}))^{\perp_{\ge 1}} = \mathcal{B}$. -/
@[simp] theorem posExtRightOrthogonal_isProjective_eq_top :
    (isProjective B).positiveExtRightOrthogonal = ⊤ :=
  top_unique fun _ _ ↦ positiveExtRightOrthogonal_iff.mpr fun _ ↦
    extRightOrthogonal_iff.mpr fun X hX e ↦ by
      have : Projective X := hX; exact Ext.eq_zero_of_projective e

/-- The projective subcategory `isProjective B` is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_isProjective : IsPosExtSelfOrthogonal.{w} (isProjective B) :=
  isProjective_le_posExtLeftOrthogonal (isProjective B)

/-- Inclusion ${}^{\perp_{\ge 1}}\mathcal{W} \subseteq {}^{\perp_1}\mathcal{W}$. -/
theorem posExtLeftOrthogonal_le_extLeftOrthogonal_one (W : ObjectProperty B) :
    W.positiveExtLeftOrthogonal ≤ W.extLeftOrthogonal 1 :=
  W.positiveExtLeftOrthogonal_le_extLeftOrthogonal_succ 0

/-- Inclusion $\mathcal{W}^{\perp_{\ge 1}} \subseteq \mathcal{W}^{\perp_1}$. -/
theorem posExtRightOrthogonal_le_extRightOrthogonal_one (W : ObjectProperty B) :
    W.positiveExtRightOrthogonal ≤ W.extRightOrthogonal 1 :=
  W.positiveExtRightOrthogonal_le_extRightOrthogonal_succ 0

end PosExtSelfOrthogonal

section PosExtAdditiveFunctor
variable {B : Type u} {A : Type u'} [Category.{v} B] [Category.{v'} A]
  [Preadditive B] [HasFiniteBiproducts B] [Abelian A] [HasExt.{w'} A]

/-- For any additive functor `L : B ⥤ A` into an abelian category with `Ext`,
${}^{\perp_{\ge 1}} L(\mathrm{add}(M)) = {}^{\perp_{\ge 1}}\mathrm{add}(L(M))$. -/
theorem posExtLeftOrthogonal_strictMap_additiveClosure (L : B ⥤ A) [L.Additive] (M : B) :
    ((additiveClosure M).strictMap L).positiveExtLeftOrthogonal =
      (additiveClosure (L.obj M)).positiveExtLeftOrthogonal := by
  refine le_antisymm ?_ (positiveExtLeftOrthogonal_antitone (strictMap_additiveClosure_le L M))
  rw [positiveExtLeftOrthogonal_additiveClosure]
  exact fun X hX ↦ posExtLeftOrthogonalObj_iff (L.obj M) X |>.mpr fun k e ↦
    extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp hX k)
      ((additiveClosure M).strictMap_obj L (additiveClosure_self M)) e

/-- Dual right orthogonal identity
$L(\mathrm{add}(M))^{\perp_{\ge 1}} = \mathrm{add}(L(M))^{\perp_{\ge 1}}$. -/
theorem posExtRightOrthogonal_strictMap_additiveClosure (L : B ⥤ A) [L.Additive] (M : B) :
    ((additiveClosure M).strictMap L).positiveExtRightOrthogonal =
      (additiveClosure (L.obj M)).positiveExtRightOrthogonal := by
  refine le_antisymm ?_ (positiveExtRightOrthogonal_antitone (strictMap_additiveClosure_le L M))
  rw [positiveExtRightOrthogonal_additiveClosure]
  exact fun Y hY ↦ posExtRightOrthogonalObj_iff (L.obj M) Y |>.mpr fun k e ↦
    extRightOrthogonal_iff.mp (positiveExtRightOrthogonal_iff.mp hY k)
      ((additiveClosure M).strictMap_obj L (additiveClosure_self M)) e

/-- For any additive functor `L : B ⥤ A`, $L(\mathrm{add}(M))$ is positive `Ext`-self-orthogonal if
and only if $\mathrm{add}(L(M))$ is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_strictMap_additiveClosure_iff (L : B ⥤ A) [L.Additive] (M : B) :
    IsPosExtSelfOrthogonal.{w'} ((additiveClosure M).strictMap L) ↔
      IsPosExtSelfOrthogonal.{w'} (additiveClosure (L.obj M)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.anti (strictMap_additiveClosure_le L M)⟩
  rw [isPosExtSelfOrthogonal_additiveClosure_iff, isSelfOrthogonal_iff]
  have hLM := (additiveClosure M).strictMap_obj L (additiveClosure_self M)
  exact fun k e ↦ isPosExtSelfOrthogonal_iff.mp h hLM hLM k e

end PosExtAdditiveFunctor

/-! ### Resolution hulls and relative right Gorenstein subcategories -/

section ResolutionAndGorenstein
variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B]

/-- The right resolution hull $\mathcal{X}_{\mathcal{W}} \subseteq \mathcal{B}$: objects
$X \in {}^{\perp_{\ge 1}}\mathcal{W}$ admitting sequences $Z_k \in {}^{\perp_{\ge 1}}\mathcal{W}$,
$W_k \in \mathcal{W}$ ($k \ge 0$), an isomorphism $X \cong Z_0$, and short exact sequences
$0 \to Z_k \xrightarrow{f_k} W_k \xrightarrow{g_k} Z_{k+1} \to 0$ for all $k \ge 0$. -/
@[expose] def rightResolutionHull (W : ObjectProperty B) : ObjectProperty B :=
  fun X ↦ W.positiveExtLeftOrthogonal X ∧
    ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
      (hz : ∀ k, f k ≫ g k = 0),
      _root_.Nonempty (X ≅ Z 0) ∧
      (∀ k, W.positiveExtLeftOrthogonal (Z k)) ∧
      (∀ k, W (Wseq k)) ∧
      (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact)

/-- Definitional formula for `rightResolutionHull W`. -/
lemma rightResolutionHull_def (W : ObjectProperty B) :
    rightResolutionHull.{w} W = fun X ↦ W.positiveExtLeftOrthogonal X ∧
      ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, W.positiveExtLeftOrthogonal (Z k)) ∧
        (∀ k, W (Wseq k)) ∧ (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) := rfl

/-- Membership characterization of `rightResolutionHull W X`. -/
@[grind =] theorem rightResolutionHull_iff {W : ObjectProperty B} {X : B} :
    rightResolutionHull.{w} W X ↔ W.positiveExtLeftOrthogonal X ∧
      ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, W.positiveExtLeftOrthogonal (Z k)) ∧
        (∀ k, W (Wseq k)) ∧ (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) := Iff.rfl

/-- Every object in `W.rightResolutionHull` lies in `W.positiveExtLeftOrthogonal`. -/
theorem rightResolutionHull_le_posExtLeftOrthogonal (W : ObjectProperty B) :
    rightResolutionHull.{w} W ≤ W.positiveExtLeftOrthogonal := fun _ hX ↦ hX.1

/-- Dually, the left resolution hull ${}_{\mathcal{C}'}\mathcal{X} \subseteq \mathcal{B}$: objects
$X \in (\mathcal{C}')^{\perp_{\ge 1}}$ admitting sequences
$Z_k \in (\mathcal{C}')^{\perp_{\ge 1}}$, $C_k \in \mathcal{C}'$ ($k \ge 0$), $X \cong Z_0$, and
short exact sequences $0 \to Z_{k+1} \xrightarrow{f_k} C_k \xrightarrow{g_k} Z_k \to 0$ for all
$k \ge 0$. -/
@[expose] def leftResolutionHull (C' : ObjectProperty B) : ObjectProperty B :=
  fun X ↦ C'.positiveExtRightOrthogonal X ∧
    ∃ (Z Cseq : ℕ → B) (f : ∀ k, Z (k + 1) ⟶ Cseq k) (g : ∀ k, Cseq k ⟶ Z k)
      (hz : ∀ k, f k ≫ g k = 0),
      _root_.Nonempty (X ≅ Z 0) ∧
      (∀ k, C'.positiveExtRightOrthogonal (Z k)) ∧
      (∀ k, C' (Cseq k)) ∧
      (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact)

/-- Definitional formula for `leftResolutionHull C'`. -/
lemma leftResolutionHull_def (C' : ObjectProperty B) :
    leftResolutionHull.{w} C' = fun X ↦ C'.positiveExtRightOrthogonal X ∧
      ∃ (Z Cseq : ℕ → B) (f : ∀ k, Z (k + 1) ⟶ Cseq k) (g : ∀ k, Cseq k ⟶ Z k)
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, C'.positiveExtRightOrthogonal (Z k)) ∧
        (∀ k, C' (Cseq k)) ∧ (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) := rfl

/-- Membership characterization of `leftResolutionHull C' X`. -/
@[grind =] theorem leftResolutionHull_iff {C' : ObjectProperty B} {X : B} :
    leftResolutionHull.{w} C' X ↔ C'.positiveExtRightOrthogonal X ∧
      ∃ (Z Cseq : ℕ → B) (f : ∀ k, Z (k + 1) ⟶ Cseq k) (g : ∀ k, Cseq k ⟶ Z k)
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, C'.positiveExtRightOrthogonal (Z k)) ∧
        (∀ k, C' (Cseq k)) ∧ (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) := Iff.rfl

/-- Every object in `C'.leftResolutionHull` lies in `C'.positiveExtRightOrthogonal`. -/
theorem leftResolutionHull_le_posExtRightOrthogonal (C' : ObjectProperty B) :
    leftResolutionHull.{w} C' ≤ C'.positiveExtRightOrthogonal := fun _ hX ↦ hX.1

/-- The relative right Gorenstein subcategory $\mathrm{r}\mathbf{G}(\mathcal{W}) \subseteq
\mathcal{B}$: objects $X \in {}^{\perp_{\ge 1}}\mathcal{W}$ admitting $Z_k \in \mathcal{B}$,
$W_k \in \mathcal{W}$ ($k \ge 0$), $X \cong Z_0$, and short exact sequences
$0 \to Z_k \xrightarrow{f_k} W_k \xrightarrow{g_k} Z_{k+1} \to 0$ such that
$f_k^* : \mathrm{Hom}_{\mathcal{B}}(W_k, W') \to \mathrm{Hom}_{\mathcal{B}}(Z_k, W')$ is surjective
for every $k \ge 0$ and $W' \in \mathcal{W}$. -/
@[expose] def rightGorenstein (W : ObjectProperty B) : ObjectProperty B :=
  fun X ↦ W.positiveExtLeftOrthogonal X ∧
    ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
      (hz : ∀ k, f k ≫ g k = 0),
      _root_.Nonempty (X ≅ Z 0) ∧
      (∀ k, W (Wseq k)) ∧
      (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) ∧
      (∀ (k : ℕ) ⦃W' : B⦄, W W' → Function.Surjective (fun ψ : Wseq k ⟶ W' ↦ f k ≫ ψ))

/-- Definitional formula for `rightGorenstein W`. -/
lemma rightGorenstein_def (W : ObjectProperty B) :
    rightGorenstein.{w} W = fun X ↦ W.positiveExtLeftOrthogonal X ∧
      ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, W (Wseq k)) ∧
        (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) ∧
        (∀ (k : ℕ) ⦃W' : B⦄, W W' → Function.Surjective (fun ψ : Wseq k ⟶ W' ↦ f k ≫ ψ)) := rfl

/-- Membership characterization of `rightGorenstein W X`. -/
@[grind =] theorem rightGorenstein_iff {W : ObjectProperty B} {X : B} :
    rightGorenstein.{w} W X ↔ W.positiveExtLeftOrthogonal X ∧
      ∃ (Z Wseq : ℕ → B) (f : ∀ k, Z k ⟶ Wseq k) (g : ∀ k, Wseq k ⟶ Z (k + 1))
        (hz : ∀ k, f k ≫ g k = 0),
        _root_.Nonempty (X ≅ Z 0) ∧ (∀ k, W (Wseq k)) ∧
        (∀ k, (ShortComplex.mk (f k) (g k) (hz k)).ShortExact) ∧
        (∀ (k : ℕ) ⦃W' : B⦄, W W' → Function.Surjective (fun ψ : Wseq k ⟶ W' ↦ f k ≫ ψ)) :=
  Iff.rfl

/-- `W.rightResolutionHull` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRightResolutionHull (W : ObjectProperty B) :
    (rightResolutionHull.{w} W).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨hpos, Z, Wseq, f, g, hz, ⟨e0⟩, hZ, hW, hS⟩ ↦
    ⟨W.positiveExtLeftOrthogonal.prop_of_iso e hpos, Z, Wseq, f, g, hz, ⟨e.symm ≪≫ e0⟩, hZ, hW, hS⟩

/-- `C'.leftResolutionHull` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsLeftResolutionHull (C' : ObjectProperty B) :
    (leftResolutionHull.{w} C').IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨hpos, Z, Cseq, f, g, hz, ⟨e0⟩, hZ, hC, hS⟩ ↦
    ⟨C'.positiveExtRightOrthogonal.prop_of_iso e hpos, Z, Cseq, f, g, hz, ⟨e.symm ≪≫ e0⟩, hZ, hC,
      hS⟩

/-- `W.rightGorenstein` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRightGorenstein (W : ObjectProperty B) :
    (rightGorenstein.{w} W).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨hpos, Z, Wseq, f, g, hz, ⟨e0⟩, hW, hS, hsurj⟩ ↦
    ⟨W.positiveExtLeftOrthogonal.prop_of_iso e hpos, Z, Wseq, f, g, hz, ⟨e.symm ≪≫ e0⟩, hW, hS,
      hsurj⟩

/-- General inclusion $\mathcal{X}_{\mathcal{W}} \subseteq \mathrm{r}\mathbf{G}(\mathcal{W})$. -/
theorem rightResolutionHull_le_rightGorenstein (W : ObjectProperty B) :
    rightResolutionHull.{w} W ≤ rightGorenstein.{w} W := by
  rintro X ⟨hpos, Z, Wseq, f, g, hz, he0, hZ, hW, hS⟩
  refine ⟨hpos, Z, Wseq, f, g, hz, he0, hW, hS, fun k W' hW' φ ↦ ?_⟩
  exact (hS k).exists_f_comp_eq_of_ext_eq_zero
    (fun e ↦ extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp (hZ (k + 1)) 0) hW' e) φ

/-- When `W` is positive `Ext`-self-orthogonal, $\mathcal{X}_{\mathcal{W}} =
\mathrm{r}\mathbf{G}(\mathcal{W})$. -/
theorem rightResolutionHull_eq_rightGorenstein {W : ObjectProperty B}
    (hso : IsPosExtSelfOrthogonal.{w} W) :
    rightResolutionHull.{w} W = rightGorenstein.{w} W := by
  refine le_antisymm W.rightResolutionHull_le_rightGorenstein ?_
  rintro X ⟨hpos, Z, Wseq, f, g, hz, ⟨e0⟩, hW, hS, hsurj⟩
  refine ⟨hpos, Z, Wseq, f, g, hz, ⟨e0⟩, ?_, hW, hS⟩
  intro k
  induction k with
  | zero => exact W.positiveExtLeftOrthogonal.prop_of_iso e0 hpos
  | succ k ih =>
    rw [positiveExtLeftOrthogonal_iff]
    intro m
    rw [extLeftOrthogonal_iff]
    intro W' hW' e
    cases m with
    | zero =>
      have hg : (Ext.mk₀ (g k)).comp e (zero_add 1) = 0 :=
        isPosExtSelfOrthogonal_iff.mp hso (hW k) hW' 0 _
      obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ (hS k) W' e hg (add_zero 1)
      obtain ⟨ψ, hψ⟩ := hsurj k hW' (Ext.addEquiv₀ x₁)
      have hx₁ : x₁ = (Ext.mk₀ (f k)).comp (Ext.mk₀ ψ) (zero_add 0) := by
        dsimp at hψ; rw [Ext.mk₀_comp_mk₀, hψ, Ext.mk₀_addEquiv₀_apply]
      rw [hx₁, ShortComplex.ShortExact.extClass_comp_assoc]
    | succ m =>
      have hg : (Ext.mk₀ (g k)).comp e (zero_add (m + 2)) = 0 :=
        isPosExtSelfOrthogonal_iff.mp hso (hW k) hW' (m + 1) _
      obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ (hS k) W' e hg
        (show 1 + (m + 1) = m + 2 by omega)
      rw [extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp ih m) hW' x₁, Ext.comp_zero]

private noncomputable def projSyzygySeq [EnoughProjectives B] (X : B) : ℕ → B
  | 0 => X
  | k + 1 => kernel (Projective.π (projSyzygySeq X k))

/-- If `B` has enough projectives, `(isProjective B).leftResolutionHull = ⊤`
(${}_{\mathrm{Proj}(\mathcal{B})}\mathcal{X} = \mathcal{B}$). -/
@[simp] theorem leftResolutionHull_isProjective_eq_top [EnoughProjectives B] :
    leftResolutionHull.{w} (isProjective B) = ⊤ := by
  refine top_unique fun X _ ↦ ?_
  have htop : (isProjective B).positiveExtRightOrthogonal = ⊤ :=
    posExtRightOrthogonal_isProjective_eq_top
  refine ⟨by rw [htop]; trivial, projSyzygySeq X, fun k ↦ Projective.over (projSyzygySeq X k),
    fun k ↦ kernel.ι (Projective.π (projSyzygySeq X k)),
    fun k ↦ Projective.π (projSyzygySeq X k),
    fun k ↦ kernel.condition _, ⟨Iso.refl X⟩,
    fun _ ↦ by rw [htop]; trivial,
    fun _ ↦ inferInstance,
    fun k ↦ kernelSequence_shortExact (Projective.π (projSyzygySeq X k))⟩

/-- Monotonicity of `rightResolutionHull` when `W₁ ≤ W₂` have equal `positiveExtLeftOrthogonal`s.
-/
theorem rightResolutionHull_mono_of_posExtLeftOrthogonal_eq {W₁ W₂ : ObjectProperty B}
    (hle : W₁ ≤ W₂) (heq : W₁.positiveExtLeftOrthogonal = W₂.positiveExtLeftOrthogonal) :
    rightResolutionHull.{w} W₁ ≤ rightResolutionHull.{w} W₂ := by
  rintro X ⟨hpos, Z, Wseq, f, g, hz, he0, hZ, hW, hS⟩
  rw [heq] at hpos
  exact ⟨hpos, Z, Wseq, f, g, hz, he0, fun k ↦ heq ▸ hZ k, fun k ↦ hle _ (hW k), hS⟩

/-- Monotonicity of `leftResolutionHull` when `C₁ ≤ C₂` have equal `positiveExtRightOrthogonal`s.
-/
theorem leftResolutionHull_mono_of_posExtRightOrthogonal_eq {C₁ C₂ : ObjectProperty B}
    (hle : C₁ ≤ C₂) (heq : C₁.positiveExtRightOrthogonal = C₂.positiveExtRightOrthogonal) :
    leftResolutionHull.{w} C₁ ≤ leftResolutionHull.{w} C₂ := by
  rintro X ⟨hpos, Z, Cseq, f, g, hz, he0, hZ, hC, hS⟩
  rw [heq] at hpos
  exact ⟨hpos, Z, Cseq, f, g, hz, he0, fun k ↦ heq ▸ hZ k, fun k ↦ hle _ (hC k), hS⟩

omit [HasExt.{w} B] in
private lemma shortExact_comp_iso_middle {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hz : f ≫ g = 0) (e : Y ≅ Y') (hS : (ShortComplex.mk f g hz).ShortExact) :
    (ShortComplex.mk (f ≫ e.hom) (e.inv ≫ g) (by simp [hz])).ShortExact :=
  ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk f g hz)
    (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp) (by simp)) hS

/-- Invariance of `rightResolutionHull` under `isoClosure`:
$\mathcal{X}_{\overline{\mathcal{W}}^{\cong}} = \mathcal{X}_{\mathcal{W}}$. -/
@[simp] theorem rightResolutionHull_isoClosure (W : ObjectProperty B) :
    rightResolutionHull.{w} W.isoClosure = rightResolutionHull.{w} W := by
  refine le_antisymm ?_ (rightResolutionHull_mono_of_posExtLeftOrthogonal_eq W.le_isoClosure
    W.posExtLeftOrthogonal_isoClosure.symm)
  rintro X ⟨hpos, Z, Wseq, f, g, hz, he0, hZ, hW, hS⟩
  rw [posExtLeftOrthogonal_isoClosure] at hpos
  choose W' hW' heW using hW
  let eW : ∀ k, Wseq k ≅ W' k := fun k ↦ Classical.choice (heW k)
  exact ⟨hpos, Z, W', fun k ↦ f k ≫ (eW k).hom, fun k ↦ (eW k).inv ≫ g k,
    fun k ↦ by simp [hz k], he0, fun k ↦ W.posExtLeftOrthogonal_isoClosure ▸ hZ k, hW',
    fun k ↦ shortExact_comp_iso_middle (hz k) (eW k) (hS k)⟩

/-- Invariance of `leftResolutionHull` under `isoClosure`:
${}_{\overline{\mathcal{C}'}^{\cong}}\mathcal{X} = {}_{\mathcal{C}'}\mathcal{X}$. -/
@[simp] theorem leftResolutionHull_isoClosure (C' : ObjectProperty B) :
    leftResolutionHull.{w} C'.isoClosure = leftResolutionHull.{w} C' := by
  refine le_antisymm ?_ (leftResolutionHull_mono_of_posExtRightOrthogonal_eq C'.le_isoClosure
    C'.posExtRightOrthogonal_isoClosure.symm)
  rintro X ⟨hpos, Z, Cseq, f, g, hz, he0, hZ, hC, hS⟩
  rw [posExtRightOrthogonal_isoClosure] at hpos
  choose C₀ hC₀ heC using hC
  let eC : ∀ k, Cseq k ≅ C₀ k := fun k ↦ Classical.choice (heC k)
  exact ⟨hpos, Z, C₀, fun k ↦ f k ≫ (eC k).hom, fun k ↦ (eC k).inv ≫ g k,
    fun k ↦ by simp [hz k], he0, fun k ↦ C'.posExtRightOrthogonal_isoClosure ▸ hZ k, hC₀,
    fun k ↦ shortExact_comp_iso_middle (hz k) (eC k) (hS k)⟩

/-- Invariance of `rightGorenstein` under `isoClosure`:
$\mathrm{r}\mathbf{G}(\overline{\mathcal{W}}^{\cong}) = \mathrm{r}\mathbf{G}(\mathcal{W})$. -/
@[simp] theorem rightGorenstein_isoClosure (W : ObjectProperty B) :
    rightGorenstein.{w} W.isoClosure = rightGorenstein.{w} W := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨hpos, Z, Wseq, f, g, hz, he0, hW, hS, hsurj⟩
    rw [posExtLeftOrthogonal_isoClosure] at hpos
    choose W₀ hW₀ heW using hW
    let eW : ∀ k, Wseq k ≅ W₀ k := fun k ↦ Classical.choice (heW k)
    refine ⟨hpos, Z, W₀, fun k ↦ f k ≫ (eW k).hom, fun k ↦ (eW k).inv ≫ g k,
      fun k ↦ by simp [hz k], he0, hW₀, fun k ↦ shortExact_comp_iso_middle (hz k) (eW k) (hS k),
      fun k W' hW' φ ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := hsurj k (W.le_isoClosure W' hW') φ
    exact ⟨(eW k).inv ≫ ψ, by simp [hψ]⟩
  · rintro X ⟨hpos, Z, Wseq, f, g, hz, he0, hW, hS, hsurj⟩
    refine ⟨W.posExtLeftOrthogonal_isoClosure.symm ▸ hpos, Z, Wseq, f, g, hz, he0,
      fun k ↦ W.le_isoClosure _ (hW k), hS, fun k W' ⟨W'', hW'', ⟨e⟩⟩ φ ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := hsurj k hW'' (φ ≫ e.hom)
    refine ⟨ψ ≫ e.inv, ?_⟩; dsimp at hψ ⊢
    rw [← Category.assoc, hψ, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Binary biproduct closure of `W.rightResolutionHull` when `W` is closed under binary biproducts.
-/
theorem rightResolutionHull_biprod {W : ObjectProperty B}
    (hbiprod : ∀ ⦃X Y : B⦄, W X → W Y → W (X ⊞ Y)) {X Y : B}
    (hX : rightResolutionHull.{w} W X) (hY : rightResolutionHull.{w} W Y) :
    rightResolutionHull.{w} W (X ⊞ Y) := by
  obtain ⟨hposX, ZX, WX, fX, gX, hzX, ⟨eX⟩, hZX, hWX, hSX⟩ := hX
  obtain ⟨hposY, ZY, WY, fY, gY, hzY, ⟨eY⟩, hZY, hWY, hSY⟩ := hY
  refine ⟨W.positiveExtLeftOrthogonal.prop_biprod_of_isClosedUnderBinaryProducts hposX hposY,
    fun k ↦ ZX k ⊞ ZY k, fun k ↦ WX k ⊞ WY k, fun k ↦ biprod.map (fX k) (fY k),
    fun k ↦ biprod.map (gX k) (gY k), fun k ↦ ?_, ⟨biprod.mapIso eX eY⟩,
    fun k ↦ W.positiveExtLeftOrthogonal.prop_biprod_of_isClosedUnderBinaryProducts (hZX k) (hZY k),
    fun k ↦ hbiprod (hWX k) (hWY k), fun k ↦ (hSX k).biprod (hSY k)⟩
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hzX k, hzY k]

/-- `W.rightResolutionHull` is closed under binary products whenever `W` is. -/
instance instIsClosedUnderBinaryProductsRightResolutionHull (W : ObjectProperty B)
    [W.IsClosedUnderBinaryProducts] :
    (rightResolutionHull.{w} W).IsClosedUnderBinaryProducts :=
  (rightResolutionHull.{w} W).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ ↦
    rightResolutionHull_biprod fun _ _ h₁ h₂ ↦ W.prop_biprod_of_isClosedUnderBinaryProducts h₁ h₂

/-- Binary biproduct closure of `C'.leftResolutionHull` when `C'` is closed under binary biproducts.
-/
theorem leftResolutionHull_biprod {C' : ObjectProperty B}
    (hbiprod : ∀ ⦃X Y : B⦄, C' X → C' Y → C' (X ⊞ Y)) {X Y : B}
    (hX : leftResolutionHull.{w} C' X) (hY : leftResolutionHull.{w} C' Y) :
    leftResolutionHull.{w} C' (X ⊞ Y) := by
  obtain ⟨hposX, ZX, CX, fX, gX, hzX, ⟨eX⟩, hZX, hCX, hSX⟩ := hX
  obtain ⟨hposY, ZY, CY, fY, gY, hzY, ⟨eY⟩, hZY, hCY, hSY⟩ := hY
  refine ⟨C'.positiveExtRightOrthogonal.prop_biprod_of_isClosedUnderBinaryProducts hposX hposY,
    fun k ↦ ZX k ⊞ ZY k, fun k ↦ CX k ⊞ CY k, fun k ↦ biprod.map (fX k) (fY k),
    fun k ↦ biprod.map (gX k) (gY k), fun k ↦ ?_, ⟨biprod.mapIso eX eY⟩,
    fun k ↦ C'.positiveExtRightOrthogonal.prop_biprod_of_isClosedUnderBinaryProducts
      (hZX k) (hZY k),
    fun k ↦ hbiprod (hCX k) (hCY k), fun k ↦ (hSX k).biprod (hSY k)⟩
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hzX k, hzY k]

/-- `C'.leftResolutionHull` is closed under binary products whenever `C'` is. -/
instance instIsClosedUnderBinaryProductsLeftResolutionHull (C' : ObjectProperty B)
    [C'.IsClosedUnderBinaryProducts] :
    (leftResolutionHull.{w} C').IsClosedUnderBinaryProducts :=
  (leftResolutionHull.{w} C').isClosedUnderBinaryProducts_of_prop_biprod fun _ _ ↦
    leftResolutionHull_biprod fun _ _ h₁ h₂ ↦ C'.prop_biprod_of_isClosedUnderBinaryProducts h₁ h₂

/-- Every self-orthogonal property `W` containing a zero object satisfies
`W ≤ W.rightResolutionHull` via $0 \to W_0 \xrightarrow{\mathrm{id}} W_0 \to 0 \to 0$ followed by
zeros. -/
theorem le_rightResolutionHull_of_containsZero {W : ObjectProperty B} [W.ContainsZero]
    (hso : IsPosExtSelfOrthogonal.{w} W) : W ≤ rightResolutionHull.{w} W := by
  obtain ⟨Z₀, hZ₀, hWZ₀⟩ := W.exists_prop_of_containsZero
  have hposZ₀ : W.positiveExtLeftOrthogonal Z₀ :=
    positiveExtLeftOrthogonal_iff.mpr fun k ↦ extLeftOrthogonal_iff.mpr fun _ _ _ ↦
      (subsingleton_ext_of_isZero_left hZ₀ _ (k + 1)).elim _ _
  intro X hX
  let Z : ℕ → B := fun k ↦ match k with | 0 => X | _ + 1 => Z₀
  let f : ∀ k, Z k ⟶ Z k := fun k ↦ match k with | 0 => 𝟙 X | _ + 1 => 𝟙 Z₀
  let g : ∀ k, Z k ⟶ Z (k + 1) := fun _ ↦ 0
  have hz : ∀ k, f k ≫ g k = 0 := fun _ ↦ comp_zero
  refine ⟨hso X hX, Z, Z, f, g, hz, ⟨Iso.refl X⟩, ?_, ?_, ?_⟩
  · rintro (_ | _); exacts [hso X hX, hposZ₀]
  · rintro (_ | _); exacts [hX, hWZ₀]
  · rintro (_ | _)
    · exact (ShortComplex.Splitting.ofIsIsoOfIsZero
        (ShortComplex.mk (𝟙 X) (0 : X ⟶ Z₀) comp_zero) inferInstance hZ₀).shortExact
    · exact (ShortComplex.Splitting.ofIsIsoOfIsZero
        (ShortComplex.mk (𝟙 Z₀) (0 : Z₀ ⟶ Z₀) comp_zero) inferInstance hZ₀).shortExact

/-- Dually, every self-orthogonal property `C'` containing a zero object satisfies
`C' ≤ C'.leftResolutionHull`. -/
theorem le_leftResolutionHull_of_containsZero {C' : ObjectProperty B} [C'.ContainsZero]
    (hso : IsPosExtSelfOrthogonal.{w} C') : C' ≤ leftResolutionHull.{w} C' := by
  obtain ⟨Z₀, hZ₀, hCZ₀⟩ := C'.exists_prop_of_containsZero
  have hsoR := (le_posExtLeftOrthogonal_iff_le_posExtRightOrthogonal C').mp hso
  have hposZ₀ : C'.positiveExtRightOrthogonal Z₀ :=
    positiveExtRightOrthogonal_iff.mpr fun k ↦ extRightOrthogonal_iff.mpr fun _ _ _ ↦
      (subsingleton_ext_of_isZero_right _ hZ₀ (k + 1)).elim _ _
  intro X hX
  let Z : ℕ → B := fun k ↦ match k with | 0 => X | _ + 1 => Z₀
  let f : ∀ k, Z (k + 1) ⟶ Z k := fun _ ↦ 0
  let g : ∀ k, Z k ⟶ Z k := fun k ↦ match k with | 0 => 𝟙 X | _ + 1 => 𝟙 Z₀
  have hz : ∀ k, f k ≫ g k = 0 := fun _ ↦ zero_comp
  refine ⟨hsoR X hX, Z, Z, f, g, hz, ⟨Iso.refl X⟩, ?_, ?_, ?_⟩
  · rintro (_ | _); exacts [hsoR X hX, hposZ₀]
  · rintro (_ | _); exacts [hX, hCZ₀]
  · rintro (_ | _)
    · exact (ShortComplex.Splitting.ofIsZeroOfIsIso
        (ShortComplex.mk (0 : Z₀ ⟶ X) (𝟙 X) zero_comp) hZ₀ inferInstance).shortExact
    · exact (ShortComplex.Splitting.ofIsZeroOfIsIso
        (ShortComplex.mk (0 : Z₀ ⟶ Z₀) (𝟙 Z₀) zero_comp) hZ₀ inferInstance).shortExact

end ResolutionAndGorenstein

section ResolutionAdditiveFunctor
variable {B : Type u} {A : Type u'} [Category.{v} B] [Category.{v'} A]
  [Preadditive B] [HasFiniteBiproducts B] [Abelian A] [HasExt.{w'} A]

/-- For any additive functor `L : B ⥤ A`,
$\mathcal{X}_{L(\mathrm{add}(M))} \subseteq \mathcal{X}_{\mathrm{add}(L(M))}$. -/
theorem rightResolutionHull_strictMap_additiveClosure_le (L : B ⥤ A) [L.Additive] (M : B) :
    rightResolutionHull.{w'} ((additiveClosure M).strictMap L) ≤
      rightResolutionHull.{w'} (additiveClosure (L.obj M)) :=
  rightResolutionHull_mono_of_posExtLeftOrthogonal_eq (strictMap_additiveClosure_le L M)
    (posExtLeftOrthogonal_strictMap_additiveClosure L M)

end ResolutionAdditiveFunctor

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Limits CategoryTheory.Abelian

/-- In any short exact sequence `0 ⟶ Y ⟶ T₀ ⟶ Z ⟶ 0` (`S`) with `Ext¹(Z, T₀) = 0`, if `X` is a
retract of `Y` via `r : Retract X S.X₁`, then `cokernel (r.i ≫ S.f)` is a retract of `S.X₃ ⊞ S.X₂`.
-/
theorem nonempty_retract_cokernel_comp {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B]
    {S : ShortComplex B} (hS : S.ShortExact) (horth : IsExtOrthogonal.{w} S.X₃ S.X₂ 1)
    {X : B} (r : Retract X S.X₁) :
    Nonempty (Retract (cokernel (r.i ≫ S.f)) (S.X₃ ⊞ S.X₂)) := by
  obtain ⟨β, hβ⟩ := hS.exists_f_comp_eq_of_ext_eq_zero horth (S.f - r.r ≫ r.i ≫ S.f)
  let fX : X ⟶ S.X₂ := r.i ≫ S.f
  let πQ : S.X₂ ⟶ cokernel fX := cokernel.π fX
  have hβ_fX : fX ≫ β = 0 := by
    change (r.i ≫ S.f) ≫ β = 0
    rw [Category.assoc, hβ, Preadditive.comp_sub, ← Category.assoc r.i r.r, r.retract,
      Category.id_comp, sub_self]
  have hg_fX : fX ≫ S.g = 0 := by
    change (r.i ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]
  let ιQ : cokernel fX ⟶ S.X₃ ⊞ S.X₂ :=
    cokernel.desc fX (biprod.lift S.g β) (by apply biprod.hom_ext <;> simp [hg_fX, hβ_fX])
  have hp_cond : S.f ≫ (𝟙 S.X₂ - β) ≫ πQ = 0 := by
    have h1 : S.f ≫ (𝟙 S.X₂ - β) = r.r ≫ fX := by
      rw [Preadditive.comp_sub, Category.comp_id, hβ, sub_sub_cancel]
    rw [← Category.assoc, h1, Category.assoc, cokernel.condition, comp_zero]
  let pZ : S.X₃ ⟶ cokernel fX := hS.gIsCokernel.desc (CokernelCofork.ofπ _ hp_cond)
  have hpZ_g : S.g ≫ pZ = (𝟙 S.X₂ - β) ≫ πQ :=
    hS.gIsCokernel.fac (CokernelCofork.ofπ _ hp_cond) WalkingParallelPair.one
  refine ⟨{ i := ιQ, r := biprod.desc pZ πQ, retract := ?_ }⟩
  rw [← cancel_epi πQ, ← Category.assoc, cokernel.π_desc, biprod.lift_desc, hpZ_g,
    Preadditive.sub_comp, Category.id_comp, sub_add_cancel, Category.comp_id]

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

section RetractClosureOfResolutionHull
variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B]

private structure RetractResStep (W : ObjectProperty B) (A : B) where
  W₀ : B
  A' : B
  f₀ : A ⟶ W₀
  g₀ : W₀ ⟶ A'
  zero : f₀ ≫ g₀ = 0
  shortExact : (ShortComplex.mk f₀ g₀ zero).ShortExact
  prop_W₀ : W W₀
  prop_A' : (rightResolutionHull.{w} W).retractClosure A'

private noncomputable def buildRetractResSeq {W : ObjectProperty B}
    (step : ∀ {A : B}, (rightResolutionHull.{w} W).retractClosure A → RetractResStep.{w} W A)
    {A₀ : B} (hA₀ : (rightResolutionHull.{w} W).retractClosure A₀) :
    ℕ → Σ A : B, PLift ((rightResolutionHull.{w} W).retractClosure A)
  | 0 => ⟨A₀, ⟨hA₀⟩⟩
  | n + 1 =>
    let cur := buildRetractResSeq step hA₀ n
    let st := step cur.2.down
    ⟨st.A', ⟨st.prop_A'⟩⟩

private lemma nonempty_retractResStep {W : ObjectProperty B} [W.ContainsZero]
    (hso : IsPosExtSelfOrthogonal.{w} W)
    (hbiprod : ∀ ⦃X Y : B⦄, W X → W Y → W (X ⊞ Y))
    {A : B} (hA : (rightResolutionHull.{w} W).retractClosure A) :
    _root_.Nonempty (RetractResStep.{w} W A) := by
  have hHullSelf := le_rightResolutionHull_of_containsZero hso
  obtain ⟨B', ⟨_, Z, Wseq, f, g, hz, ⟨e0⟩, hZ, hW, hS⟩, ⟨rAB⟩⟩ := hA
  let rAZ0 : Retract A (Z 0) := rAB.trans e0.retract
  have hZ1 : rightResolutionHull.{w} W (Z 1) :=
    ⟨hZ 1, fun k ↦ Z (k + 1), fun k ↦ Wseq (k + 1), fun k ↦ f (k + 1), fun k ↦ g (k + 1),
      fun k ↦ hz (k + 1), ⟨Iso.refl _⟩, fun k ↦ hZ (k + 1), fun k ↦ hW (k + 1),
      fun k ↦ hS (k + 1)⟩
  have horth : IsExtOrthogonal.{w} (Z 1) (Wseq 0) 1 :=
    fun e ↦ extLeftOrthogonal_iff.mp (positiveExtLeftOrthogonal_iff.mp (hZ 1) 0) (hW 0) e
  have hmono_f0 : Mono (f 0) := (hS 0).mono_f
  have hmono_comp : Mono (rAZ0.i ≫ f 0) := mono_comp _ _
  exact ⟨{
    W₀ := Wseq 0
    A' := cokernel (rAZ0.i ≫ f 0)
    f₀ := rAZ0.i ≫ f 0
    g₀ := cokernel.π (rAZ0.i ≫ f 0)
    zero := cokernel.condition _
    shortExact := cokernelSequence_shortExact (rAZ0.i ≫ f 0)
    prop_W₀ := hW 0
    prop_A' := ⟨Z 1 ⊞ Wseq 0,
      rightResolutionHull_biprod hbiprod hZ1 (hHullSelf _ (hW 0)),
      (hS 0).nonempty_retract_cokernel_comp horth rAZ0⟩
  }⟩

/-- If `W` is positive `Ext`-self-orthogonal, contains a zero object, and is closed under binary
biproducts, then `W.rightResolutionHull` is closed under retracts. -/
theorem isStableUnderRetracts_rightResolutionHull {W : ObjectProperty B} [W.ContainsZero]
    (hso : IsPosExtSelfOrthogonal.{w} W)
    (hbiprod : ∀ ⦃X Y : B⦄, W X → W Y → W (X ⊞ Y)) :
    (rightResolutionHull.{w} W).IsStableUnderRetracts := by
  -- Step 1: Choose a single coinductive resolving step for every object in the retract closure.
  let step : ∀ {A : B}, (rightResolutionHull.{w} W).retractClosure A → RetractResStep.{w} W A :=
    fun hA ↦ Classical.choice (nonempty_retractResStep hso hbiprod hA)
  -- Step 2: Assemble the infinite right resolution by iterating `buildRetractResSeq`.
  refine ⟨fun {A B'} r hB' ↦ ?_⟩
  have hA₀ : (rightResolutionHull.{w} W).retractClosure A := ⟨B', hB', ⟨r⟩⟩
  have hS_pos : (rightResolutionHull.{w} W).retractClosure ≤ W.positiveExtLeftOrthogonal :=
    fun _ ⟨_, hY, ⟨rXY⟩⟩ ↦ W.positiveExtLeftOrthogonal.prop_of_retract rXY hY.1
  let seq := buildRetractResSeq step hA₀
  exact ⟨hS_pos A hA₀, fun k ↦ (seq k).1, fun k ↦ (step (seq k).2.down).W₀,
    fun k ↦ (step (seq k).2.down).f₀, fun k ↦ (step (seq k).2.down).g₀,
    fun k ↦ (step (seq k).2.down).zero, ⟨Iso.refl A⟩,
    fun k ↦ hS_pos _ (seq k).2.down,
    fun k ↦ (step (seq k).2.down).prop_W₀,
    fun k ↦ (step (seq k).2.down).shortExact⟩

/-- When `additiveClosure M` is positive `Ext`-self-orthogonal,
$\mathrm{add}(R) \subseteq \mathcal{X}_{\mathrm{add}(M)} \iff R \in \mathcal{X}_{\mathrm{add}(M)}$.
-/
theorem additiveClosure_le_rightResolutionHull_additiveClosure_iff {R M : B}
    (hM : IsPosExtSelfOrthogonal.{w} (additiveClosure M)) :
    additiveClosure R ≤ rightResolutionHull.{w} (additiveClosure M) ↔
      rightResolutionHull.{w} (additiveClosure M) R := by
  have : (rightResolutionHull.{w} (additiveClosure M)).IsStableUnderRetracts :=
    isStableUnderRetracts_rightResolutionHull hM fun _ _ ↦ additiveClosure_biprod
  have : (rightResolutionHull.{w} (additiveClosure M)).ContainsZero :=
    ⟨0, isZero_zero B,
      le_rightResolutionHull_of_containsZero hM 0 (additiveClosure_zero (isZero_zero B))⟩
  have : (rightResolutionHull.{w} (additiveClosure M)).IsClosedUnderFiniteProducts := .mk'
  exact additiveClosure_le_iff

end RetractClosureOfResolutionHull

end CategoryTheory.ObjectProperty

/-! ### Gorenstein projective subcategory and Wakamatsu tilting subcategories and modules -/

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TauCeti ZeroObject

section GorensteinProjectiveDef
variable (B : Type u) [Category.{v} B] [Abelian B] [HasExt.{w} B]

/-- The Gorenstein projective subcategory $\mathrm{GP}(\mathcal{B}) :=
\mathrm{r}\mathbf{G}(\mathrm{Proj}(\mathcal{B}))$. -/
@[expose] def rightGorensteinProjective : ObjectProperty B := rightGorenstein.{w} (isProjective B)

/-- Definitional formula for `rightGorensteinProjective B`. -/
lemma rightGorensteinProjective_def :
    rightGorensteinProjective.{w} B = rightGorenstein.{w} (isProjective B) := rfl

end GorensteinProjectiveDef

section WakamatsuTilting
variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B]

/-- Membership in `rightGorensteinProjective B` is equivalent to membership in
`rightGorenstein (isProjective B)`. -/
@[simp, grind =] theorem rightGorensteinProjective_iff {X : B} :
    rightGorensteinProjective.{w} B X ↔ rightGorenstein.{w} (isProjective B) X := Iff.rfl

/-- Because `isProjective B` is positive `Ext`-self-orthogonal,
$\mathrm{GP}(\mathcal{B}) = \mathcal{X}_{\mathrm{Proj}(\mathcal{B})}$. -/
theorem rightGorensteinProjective_eq_rightResolutionHull :
    rightGorensteinProjective.{w} B = rightResolutionHull.{w} (isProjective B) :=
  (rightResolutionHull_eq_rightGorenstein isPosExtSelfOrthogonal_isProjective).symm

/-- A pair `(C', W)` of subcategories of `B` is a Wakamatsu tilting pair if both `C'` and `W` are
positive `Ext`-self-orthogonal, `C' ≤ W.rightResolutionHull`, and `W ≤ C'.leftResolutionHull`. -/
@[expose] def IsWakamatsuTiltingPair (C' W : ObjectProperty B) : Prop :=
  IsPosExtSelfOrthogonal.{w} C' ∧ IsPosExtSelfOrthogonal.{w} W ∧
    C' ≤ rightResolutionHull.{w} W ∧ W ≤ leftResolutionHull.{w} C'

/-- Definitional formula for `IsWakamatsuTiltingPair C' W`. -/
lemma isWakamatsuTiltingPair_def (C' W : ObjectProperty B) :
    IsWakamatsuTiltingPair.{w} C' W =
      (IsPosExtSelfOrthogonal.{w} C' ∧ IsPosExtSelfOrthogonal.{w} W ∧
        C' ≤ rightResolutionHull.{w} W ∧ W ≤ leftResolutionHull.{w} C') := rfl

/-- Characterization of `IsWakamatsuTiltingPair C' W` in terms of positive `Ext`-self-orthogonality
and resolution hulls. -/
@[grind =] theorem isWakamatsuTiltingPair_iff {C' W : ObjectProperty B} :
    IsWakamatsuTiltingPair.{w} C' W ↔
      IsPosExtSelfOrthogonal.{w} C' ∧ IsPosExtSelfOrthogonal.{w} W ∧
        C' ≤ rightResolutionHull.{w} W ∧ W ≤ leftResolutionHull.{w} C' := Iff.rfl

/-- A subcategory `W : ObjectProperty B` is a Wakamatsu tilting subcategory if `W` is positive
`Ext`-self-orthogonal, `isProjective B ≤ W.rightResolutionHull`, and
`W ≤ (isProjective B).leftResolutionHull`. -/
@[expose] def IsWakamatsuTiltingSubcategory (W : ObjectProperty B) : Prop :=
  IsPosExtSelfOrthogonal.{w} W ∧
    isProjective B ≤ rightResolutionHull.{w} W ∧
    W ≤ leftResolutionHull.{w} (isProjective B)

/-- Definitional formula for `IsWakamatsuTiltingSubcategory W`. -/
lemma isWakamatsuTiltingSubcategory_def (W : ObjectProperty B) :
    IsWakamatsuTiltingSubcategory.{w} W =
      (IsPosExtSelfOrthogonal.{w} W ∧
        isProjective B ≤ rightResolutionHull.{w} W ∧
        W ≤ leftResolutionHull.{w} (isProjective B)) := rfl

/-- Characterization of `IsWakamatsuTiltingSubcategory W` via positive `Ext`-self-orthogonality and
resolution hulls. -/
@[grind =] theorem isWakamatsuTiltingSubcategory_iff {W : ObjectProperty B} :
    IsWakamatsuTiltingSubcategory.{w} W ↔
      IsPosExtSelfOrthogonal.{w} W ∧
        isProjective B ≤ rightResolutionHull.{w} W ∧
        W ≤ leftResolutionHull.{w} (isProjective B) := Iff.rfl

/-- Given objects `R, M : B`, `M` is a Wakamatsu tilting module relative to `R` if
$\mathrm{Ext}^{k+1}_{\mathcal{B}}(R, R) = 0$ and $\mathrm{Ext}^{k+1}_{\mathcal{B}}(M, M) = 0$ for
all `k : ℕ`, $R \in \mathcal{X}_{\mathrm{add}(M)}$, and $M \in {}_{\mathrm{add}(R)}\mathcal{X}$. -/
@[expose] def IsWakamatsuTiltingModule (R M : B) : Prop :=
  IsSelfOrthogonal R ∧ IsSelfOrthogonal M ∧
    rightResolutionHull.{w} (additiveClosure M) R ∧
    leftResolutionHull.{w} (additiveClosure R) M

/-- Definitional formula for `IsWakamatsuTiltingModule R M`. -/
lemma isWakamatsuTiltingModule_def (R M : B) :
    IsWakamatsuTiltingModule.{w} R M =
      (IsSelfOrthogonal R ∧ IsSelfOrthogonal M ∧
        rightResolutionHull.{w} (additiveClosure M) R ∧
        leftResolutionHull.{w} (additiveClosure R) M) := rfl

/-- Characterization of `IsWakamatsuTiltingModule R M` via self-orthogonality and resolution hulls
of `additiveClosure`. -/
@[grind =] theorem isWakamatsuTiltingModule_iff {R M : B} :
    IsWakamatsuTiltingModule.{w} R M ↔
      IsSelfOrthogonal R ∧ IsSelfOrthogonal M ∧
        rightResolutionHull.{w} (additiveClosure M) R ∧
        leftResolutionHull.{w} (additiveClosure R) M := Iff.rfl

/-- `W` is a Wakamatsu tilting subcategory if and only if `(isProjective B, W)` is a Wakamatsu
tilting pair. -/
theorem isWakamatsuTiltingSubcategory_iff_pair {W : ObjectProperty B} :
    IsWakamatsuTiltingSubcategory.{w} W ↔ IsWakamatsuTiltingPair.{w} (isProjective B) W :=
  ⟨fun ⟨hW, h1, h2⟩ ↦ ⟨isPosExtSelfOrthogonal_isProjective, hW, h1, h2⟩,
   fun ⟨_, hW, h1, h2⟩ ↦ ⟨hW, h1, h2⟩⟩

/-- When `B` has enough projectives, `W` is a Wakamatsu tilting subcategory if and only if `W` is
positive `Ext`-self-orthogonal and `isProjective B ≤ W.rightResolutionHull`. -/
theorem isWakamatsuTiltingSubcategory_iff_of_enoughProjectives [EnoughProjectives B]
    {W : ObjectProperty B} :
    IsWakamatsuTiltingSubcategory.{w} W ↔
      IsPosExtSelfOrthogonal.{w} W ∧ isProjective B ≤ rightResolutionHull.{w} W := by
  rw [isWakamatsuTiltingSubcategory_iff, leftResolutionHull_isProjective_eq_top]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, le_top⟩⟩

/-- `(W₁.isoClosure, W₂.isoClosure)` is a Wakamatsu tilting pair if and only if `(W₁, W₂)` is. -/
theorem isWakamatsuTiltingPair_isoClosure_iff {W₁ W₂ : ObjectProperty B} :
    IsWakamatsuTiltingPair.{w} W₁.isoClosure W₂.isoClosure ↔
      IsWakamatsuTiltingPair.{w} W₁ W₂ := by
  simp only [isWakamatsuTiltingPair_iff, isPosExtSelfOrthogonal_isoClosure_iff,
    rightResolutionHull_isoClosure, leftResolutionHull_isoClosure, isoClosure_le_iff]

/-- `isProjective B` is a Wakamatsu tilting subcategory of `B`. -/
theorem isWakamatsuTiltingSubcategory_isProjective :
    IsWakamatsuTiltingSubcategory.{w} (isProjective B) := by
  have : (isProjective B).ContainsZero := ⟨0, isZero_zero B, (isZero_zero B).projective⟩
  exact ⟨isPosExtSelfOrthogonal_isProjective,
    le_rightResolutionHull_of_containsZero isPosExtSelfOrthogonal_isProjective,
    le_leftResolutionHull_of_containsZero isPosExtSelfOrthogonal_isProjective⟩

/-- Every self-orthogonal object `X : B` is a Wakamatsu tilting module relative to itself. -/
theorem isWakamatsuTiltingModule_self {X : B} (hX : IsSelfOrthogonal X) :
    IsWakamatsuTiltingModule.{w} X X := by
  have hadd : IsPosExtSelfOrthogonal.{w} (additiveClosure X) :=
    (isPosExtSelfOrthogonal_additiveClosure_iff X).mpr hX
  exact ⟨hX, hX,
    le_rightResolutionHull_of_containsZero hadd X (additiveClosure_self X),
    le_leftResolutionHull_of_containsZero hadd X (additiveClosure_self X)⟩

end WakamatsuTilting

/-! ### Wakamatsu tilting and non-tilting witnesses in `Ab = ModuleCat ℤ` -/

section AbWitnesses

/-- In $\mathbf{Ab} = \mathbb{Z}\text{-}\mathbf{Mod}$, $\mathbb{Z}$ (`intMod`) is a Wakamatsu
tilting module relative to $\mathbb{Z}$. -/
theorem isWakamatsuTiltingModule_intMod_self : IsWakamatsuTiltingModule.{0} intMod intMod :=
  isWakamatsuTiltingModule_self
    (isSelfOrthogonal_iff.{0}.mpr fun _ e ↦ Ext.eq_zero_of_projective e)

/-- $\mathbf{Ab} = \mathbb{Z}\text{-}\mathbf{Mod}$ (`⊤`) is not positive `Ext`-self-orthogonal. -/
theorem not_isPosExtSelfOrthogonal_top_ab :
    ¬ IsPosExtSelfOrthogonal.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) :=
  fun h ↦ not_isExtOrthogonal_modTwoIntCoker_intMod_one
    (fun e ↦ isPosExtSelfOrthogonal_iff.mp h trivial trivial 0 e)

/-- In any abelian category `B` with `Ext`, `rightResolutionHull (additiveClosure 0)` consists only
of zero objects. -/
theorem isZero_of_rightResolutionHull_additiveClosure_zero {B : Type u} [Category.{v} B]
    [Abelian B] [HasExt.{w} B] {X : B}
    (hX : rightResolutionHull.{w} (additiveClosure (0 : B)) X) : IsZero X := by
  obtain ⟨_, _, _, f, _, _, ⟨e0⟩, _, hW, hS⟩ := hX
  have : Mono (f 0) := (hS 0).mono_f
  exact (IsZero.of_mono_eq_zero (f 0) (hom_eq_zero_of_additiveClosure_right (hW 0)
    (fun g ↦ (isZero_zero B).eq_of_tgt g 0) _)).of_iso e0

/-- In $\mathbf{Ab}$, $\mathrm{add}(0)$ is not a Wakamatsu tilting subcategory. -/
theorem not_isWakamatsuTiltingSubcategory_additiveClosure_zero_ab :
    ¬ IsWakamatsuTiltingSubcategory.{0} (additiveClosure (0 : ModuleCat.{0} ℤ)) :=
  fun h ↦ not_isZero_intMod
    (isZero_of_rightResolutionHull_additiveClosure_zero (h.2.1 intMod projective_intMod))

/-- $(\mathrm{Proj}(\mathbf{Ab}), \mathrm{add}(0))$ is not a Wakamatsu tilting pair. -/
theorem not_isWakamatsuTiltingPair_isProjective_additiveClosure_zero_ab :
    ¬ IsWakamatsuTiltingPair.{0} (isProjective (ModuleCat.{0} ℤ))
        (additiveClosure (0 : ModuleCat.{0} ℤ)) :=
  fun h ↦ not_isWakamatsuTiltingSubcategory_additiveClosure_zero_ab
    (isWakamatsuTiltingSubcategory_iff_pair.mpr h)

/-- In $\mathbf{Ab}$, `0` is not a Wakamatsu tilting module relative to $\mathbb{Z}$ (`intMod`). -/
theorem not_isWakamatsuTiltingModule_intMod_zero :
    ¬ IsWakamatsuTiltingModule.{0} intMod (0 : ModuleCat.{0} ℤ) :=
  fun h ↦ not_isZero_intMod (isZero_of_rightResolutionHull_additiveClosure_zero h.2.2.1)

end AbWitnesses

end CategoryTheory.Abelian
