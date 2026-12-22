module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward

/-!
# Global Sections, Triviality Criteria, and the Picard Functor

For an invertible `𝒪_X`-module `M` on a scheme `X`, a section `s ∈ Γ(M, U)` is nowhere vanishing on
`U` when its nonvanishing locus `X_s` equals `U`. Globally (`U = ⊤`), nowhere-vanishing sections
correspond bijectively to isomorphisms `𝒪_X ≅ M`, yielding a global-section characterization of
triviality in the Picard group `LineBundleClass X`. We also package contravariant pullback of
line-bundle classes into the multiplicative and additive Picard functors and establish the exact
compatibility of nonvanishing loci with scheme pullbacks (`Y_{f^* s} = f⁻¹(X_s)`) and tensor
products (`X_{s ⊗ t} = X_s ∩ X_t`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.IsNowhereVanishing`: predicate that `M.nonvanishingLocus s = U`,
  together with positive and negative witnesses on `Spec ℤ`
  (`AlgebraicGeometry.Scheme.Modules.exists_isNowhereVanishing_spec_int`,
  `AlgebraicGeometry.Scheme.Modules.exists_not_isNowhereVanishing_spec_int`).
* `AlgebraicGeometry.Scheme.Modules.isIso_unitHomEquivTop_symm_iff`: the morphism `𝒪_X ⟶ M`
  determined by `s ∈ Γ(M, ⊤)` is an isomorphism if and only if `M.nonvanishingLocus s = ⊤`.
* `AlgebraicGeometry.Scheme.Modules.unitIsoEquivNonvanishingSection`: canonical equivalence between
  isomorphisms `𝒪_X ≅ M` and nowhere-vanishing global sections `{s : Γ(M, ⊤) // X_s = ⊤}`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top`:
  `[L] = 1` in `Pic(X)` if and only if `L` admits a global section `s` with `X_s = ⊤`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exists_linearEquiv_basicOpen_eq_nonvanishingLocus`:
  when `[L] = 1`, existence of `Φ : Γ(L, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤)` with `D(Φ s) = X_s`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullbackMulEquiv`: group isomorphism
  `Pic(X) ≃* Pic(Y)` induced by a scheme isomorphism `e : Y ≅ X`.
* `TauCeti.AlgebraicGeometry.picardFunctor` and `TauCeti.AlgebraicGeometry.picardAddFunctor`:
  the contravariant Picard functors `Schemeᵒᵖ ⥤ CommGrpCat` and `Schemeᵒᵖ ⥤ AddCommGrpCat`.
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_pullbackSections`:
  `((pullback f).obj M).nonvanishingLocus (f.pullbackSections M U s) = f ⁻¹ᵁ M.nonvanishingLocus s`.
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_sectionsFunctor_μ_tmul` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.tmulSection`: tensor-product section construction and
  the identity `X_{s ⊗ t} = X_s ⊓ X_t`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory
open scoped TensorProduct

universe u

/-! ### Nowhere-vanishing sections and trivializations from global sections -/

namespace AlgebraicGeometry.Scheme.Modules

section NowhereVanishing

variable {X : Scheme.{u}} (M : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- A section `s ∈ Γ(M, U)` of an invertible `𝒪_X`-module `M` over an open subset `U` is
**nowhere vanishing** on `U` if its nonvanishing locus `X_s` equals `U`. -/
def IsNowhereVanishing {U : X.Opens} (s : Γ(M, U)) : Prop := M.nonvanishingLocus s = U

variable {M}

/-- Definitional equality unfolding `M.IsNowhereVanishing s` as `M.nonvanishingLocus s = U`. -/
theorem isNowhereVanishing_def {U : X.Opens} (s : Γ(M, U)) :
    M.IsNowhereVanishing s = (M.nonvanishingLocus s = U) := by rfl

/-- A section `s ∈ Γ(M, U)` is nowhere vanishing on `U` if and only if its nonvanishing locus
equals `U`. -/
@[simp, grind =] theorem isNowhereVanishing_iff {U : X.Opens} {s : Γ(M, U)} :
    M.IsNowhereVanishing s ↔ M.nonvanishingLocus s = U := Iff.rfl

/-- Since `X_s ≤ U` always holds, `s` is nowhere vanishing on `U` if and only if `U ≤ X_s`. -/
theorem isNowhereVanishing_iff_le {U : X.Opens} {s : Γ(M, U)} :
    M.IsNowhereVanishing s ↔ U ≤ M.nonvanishingLocus s :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (M.nonvanishingLocus_le s) h⟩

/-- A section `s ∈ Γ(M, U)` is nowhere vanishing on `U` if and only if its germ generates the stalk
at every point of `U`. -/
theorem isNowhereVanishing_iff_forall_mem {U : X.Opens} {s : Γ(M, U)} :
    M.IsNowhereVanishing s ↔
      ∀ x (hx : x ∈ U), Submodule.span (X.presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤ := by
  rw [isNowhereVanishing_iff_le]
  exact ⟨fun h x hx ↦ (mem_nonvanishingLocus_iff_of_mem hx).mp (h hx),
    fun h x hx ↦ (mem_nonvanishingLocus_iff_of_mem hx).mpr (h x hx)⟩

/-- A global section `s ∈ Γ(M, ⊤)` is nowhere vanishing on `X` if and only if `X_s = ⊤`. -/
theorem isNowhereVanishing_top_iff {s : Γ(M, ⊤)} :
    M.IsNowhereVanishing s ↔ M.nonvanishingLocus s = ⊤ := Iff.rfl

/-- A global section `s ∈ Γ(M, ⊤)` is nowhere vanishing on `X` if and only if every point of `X`
lies in `X_s`. -/
theorem isNowhereVanishing_top_iff_forall {s : Γ(M, ⊤)} :
    M.IsNowhereVanishing s ↔ ∀ x : X, x ∈ M.nonvanishingLocus s := by
  rw [isNowhereVanishing_iff_le]; exact ⟨fun h x ↦ h (Opens.mem_top x), fun h x _ ↦ h x⟩

/-- Nowhere-vanishing sections are preserved and reflected under isomorphisms of invertible
sheaves. -/
theorem isNowhereVanishing_hom_app {N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (φ : M ≅ N) {U : X.Opens}
    {s : Γ(M, U)} :
    N.IsNowhereVanishing (φ.hom.app U s) ↔ M.IsNowhereVanishing s := by
  rw [isNowhereVanishing_iff, isNowhereVanishing_iff, nonvanishingLocus_hom_app]

/-- Restricting a nowhere-vanishing section to a smaller open subset yields a nowhere-vanishing
section. -/
theorem IsNowhereVanishing.map {U W : X.Opens} {s : Γ(M, U)} (hs : M.IsNowhereVanishing s)
    (j : W ⟶ U) :
    M.IsNowhereVanishing (M.presheaf.map j.op s) := by
  rw [isNowhereVanishing_iff] at hs ⊢; rw [nonvanishingLocus_map, hs, inf_eq_left.mpr j.le]

/-- On the structure sheaf `𝒪_X`, a regular function `r ∈ Γ(X, U)` is nowhere vanishing on `U` if
and only if its basic open `D(r)` equals `U`. -/
theorem isNowhereVanishing_unit_iff {U : X.Opens} (r : Γ(X, U)) :
    IsNowhereVanishing (SheafOfModules.unit X.ringCatSheaf)
      (show Γ(SheafOfModules.unit X.ringCatSheaf, U) from r) ↔ X.basicOpen r = U :=
  (isNowhereVanishing_iff (M := SheafOfModules.unit X.ringCatSheaf)).trans
    (by rw [nonvanishingLocus_unit])

/-- The constant regular function `1 ∈ Γ(X, U)` is nowhere vanishing as a section of `𝒪_X`. -/
theorem isNowhereVanishing_unit_one (U : X.Opens) :
    IsNowhereVanishing (SheafOfModules.unit X.ringCatSheaf)
      (show Γ(SheafOfModules.unit X.ringCatSheaf, U) from (1 : Γ(X, U))) :=
  (isNowhereVanishing_unit_iff (1 : Γ(X, U))).mpr X.basicOpen_one

/-- On any nonempty open subset `U`, the zero section of an invertible sheaf is not nowhere
vanishing. -/
theorem not_isNowhereVanishing_zero {U : X.Opens} [Nonempty U] :
    ¬ M.IsNowhereVanishing (0 : Γ(M, U)) := by
  rw [isNowhereVanishing_iff, nonvanishingLocus_zero]
  intro h
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
  have hmem : x ∈ (⊥ : X.Opens) := h.symm ▸ hx
  exact hmem

/-- Positive non-vacuity witness: on `Spec ℤ`, the global unit section `1` of the structure sheaf
is nowhere vanishing. -/
theorem exists_isNowhereVanishing_spec_int :
    ∃ s : Γ(SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf, ⊤),
      IsNowhereVanishing (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) s :=
  ⟨(1 : Γ(Spec (.of ℤ), ⊤)), isNowhereVanishing_unit_one ⊤⟩

/-- Negative non-tautology witness: on `Spec ℤ`, the zero global section of the structure sheaf is
not nowhere vanishing. -/
theorem exists_not_isNowhereVanishing_spec_int :
    ∃ s : Γ(SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf, ⊤),
      ¬ IsNowhereVanishing (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) s := by
  let x₀ : Spec (.of ℤ) := Classical.arbitrary (Spec (.of ℤ))
  let _ : Nonempty (⊤ : (Spec (.of ℤ)).Opens) := ⟨⟨x₀, Opens.mem_top x₀⟩⟩
  exact ⟨0, not_isNowhereVanishing_zero (M := SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)⟩

end NowhereVanishing

section UnitIso

variable {X : Scheme.{u}}

private lemma unitHomEquivTop_symm_eq_unitHomEquiv_symm (M : X.Modules) (s : Γ(M, ⊤)) :
    M.unitHomEquivTop.symm s = M.unitHomEquiv.symm (M.sectionsEquivTop.symm s) := by
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦ ?_
  induction U with | op U =>
  ext
  have heval : (M.sectionsEquivTop.symm s).eval (op U) = M.presheaf.map U.leTop.op s := by
    rw [PresheafOfModules.sections.eval, sectionsEquivTop_symm_val]
  have h1 := (unitHomEquivTop_symm_val_app M s U 1).trans
    (one_smul Γ(X, U) (M.presheaf.map U.leTop.op s))
  have h2 := (TauCeti.SheafOfModules.unitHomEquiv_symm_val_app
    (M.sectionsEquivTop.symm s) (op U) 1).trans ((one_smul _ _).trans heval)
  exact h1.trans h2.symm

/-- For an invertible `𝒪_X`-module `M`, the unique `𝒪_X`-module morphism `φ_s : 𝒪_X ⟶ M` sending
`1 ∈ Γ(X, ⊤)` to a global section `s ∈ Γ(M, ⊤)` is an isomorphism if and only if
`M.nonvanishingLocus s = ⊤`. -/
theorem isIso_unitHomEquivTop_symm_iff (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (s : Γ(M, ⊤)) :
    IsIso (M.unitHomEquivTop.symm s) ↔ M.nonvanishingLocus s = ⊤ := by
  constructor
  · intro hIso
    let φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ≅ M :=
      @asIso X.Modules _ _ _ (M.unitHomEquivTop.symm s) hIso
    let one : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) := (1 : Γ(X, ⊤))
    have hone : φ.hom.app ⊤ one = s := by
      change (M.unitHomEquivTop.symm s).val.app (op ⊤) (1 : Γ(X, ⊤)) = s
      rw [unitHomEquivTop_symm_val_app, Subsingleton.elim (⊤ : X.Opens).leTop (𝟙 ⊤),
        op_id, M.presheaf.map_id, ConcreteCategory.id_apply, one_smul]
    rw [← hone, nonvanishingLocus_hom_app φ, nonvanishingLocus_unit, X.basicOpen_one]
  · intro hs
    rw [unitHomEquivTop_symm_eq_unitHomEquiv_symm]
    refine TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M.sectionsEquivTop.symm s) fun W ↦ ?_
    rw [PresheafOfModules.sections.eval, sectionsEquivTop_symm_val]
    exact (le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs.symm.le W.unop W.unop.leTop

/-- For an invertible `𝒪_X`-module `M`, the `𝒪_X`-module morphism `φ_s : 𝒪_X ⟶ M` associated to
`s ∈ Γ(M, ⊤)` is an isomorphism if and only if `s` is nowhere vanishing on `X`. -/
theorem isIso_unitHomEquivTop_symm_iff_isNowhereVanishing (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (s : Γ(M, ⊤)) :
    IsIso (M.unitHomEquivTop.symm s) ↔ M.IsNowhereVanishing s :=
  isIso_unitHomEquivTop_symm_iff M s

/-- For any isomorphism `ψ : 𝒪_X ≅ M` into an invertible sheaf `M`, the image global section
`s = ψ(X)(1)` has nonvanishing locus equal to `⊤`. -/
theorem nonvanishingLocus_unitHomEquivTop_hom {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (ψ : SheafOfModules.unit X.ringCatSheaf ≅ M) :
    M.nonvanishingLocus (M.unitHomEquivTop ψ.hom) = ⊤ :=
  (isIso_unitHomEquivTop_symm_iff M (M.unitHomEquivTop ψ.hom)).mp
    (by rw [Equiv.symm_apply_apply]; exact ψ.isIso_hom)

/-- For any isomorphism `ψ : 𝒪_X ≅ M` into an invertible sheaf `M`, the image global section
`ψ(X)(1)` is nowhere vanishing on `X`. -/
theorem isNowhereVanishing_unitHomEquivTop_hom {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (ψ : SheafOfModules.unit X.ringCatSheaf ≅ M) :
    M.IsNowhereVanishing (M.unitHomEquivTop ψ.hom) :=
  nonvanishingLocus_unitHomEquivTop_hom ψ

/-- Every isomorphism `ψ : 𝒪_X ≅ M` into an invertible `𝒪_X`-module `M` arises as `φ_s` for a
unique nowhere-vanishing global section `s = ψ(X)(1) ∈ Γ(M, ⊤)`. -/
theorem existsUnique_nonvanishingLocus_eq_top_and_unitHomEquivTop_symm_eq {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (ψ : SheafOfModules.unit X.ringCatSheaf ≅ M) :
    ∃! s : Γ(M, ⊤), M.nonvanishingLocus s = ⊤ ∧ M.unitHomEquivTop.symm s = ψ.hom := by
  refine ⟨M.unitHomEquivTop ψ.hom,
    ⟨nonvanishingLocus_unitHomEquivTop_hom ψ, Equiv.symm_apply_apply _ _⟩, ?_⟩
  rintro s ⟨-, hs⟩
  exact (M.unitHomEquivTop.apply_symm_apply s).symm.trans (congrArg M.unitHomEquivTop hs)

/-- Canonical equivalence between `𝒪_X`-module isomorphisms `𝒪_X ≅ M` and nowhere-vanishing global
sections `{s : Γ(M, ⊤) // M.nonvanishingLocus s = ⊤}` of an invertible sheaf `M`. -/
noncomputable def unitIsoEquivNonvanishingSection (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    (SheafOfModules.unit X.ringCatSheaf ≅ M) ≃ {s : Γ(M, ⊤) // M.nonvanishingLocus s = ⊤} where
  toFun ψ := ⟨M.unitHomEquivTop ψ.hom, nonvanishingLocus_unitHomEquivTop_hom ψ⟩
  invFun s := @asIso _ _ _ _ (M.unitHomEquivTop.symm s.val)
    ((isIso_unitHomEquivTop_symm_iff M s.val).mpr s.property)
  left_inv ψ := Iso.ext (Equiv.symm_apply_apply _ ψ.hom)
  right_inv s := Subtype.ext (Equiv.apply_symm_apply _ s.val)

/-- Definitional unfolding of `unitIsoEquivNonvanishingSection M ψ` as the subtype pairing
`M.unitHomEquivTop ψ.hom` with its proof of nonvanishing on `⊤`. -/
theorem unitIsoEquivNonvanishingSection_def (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (ψ : SheafOfModules.unit X.ringCatSheaf ≅ M) :
    M.unitIsoEquivNonvanishingSection ψ =
      ⟨M.unitHomEquivTop ψ.hom, nonvanishingLocus_unitHomEquivTop_hom ψ⟩ := by rfl

/-- The underlying global section of `unitIsoEquivNonvanishingSection M ψ` is
`M.unitHomEquivTop ψ.hom`. -/
@[simp, grind =] theorem unitIsoEquivNonvanishingSection_apply {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (ψ : SheafOfModules.unit X.ringCatSheaf ≅ M) :
    (M.unitIsoEquivNonvanishingSection ψ : Γ(M, ⊤)) = M.unitHomEquivTop ψ.hom := by rfl

/-- The underlying morphism of `(unitIsoEquivNonvanishingSection M).symm s` is
`M.unitHomEquivTop.symm s.1`. -/
@[simp, grind =] theorem unitIsoEquivNonvanishingSection_symm_apply_hom {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (s : {s : Γ(M, ⊤) // M.nonvanishingLocus s = ⊤}) :
    (M.unitIsoEquivNonvanishingSection.symm s).hom = M.unitHomEquivTop.symm s.val := by rfl

/-- Evaluating an isomorphism `α : M ≅ 𝒪_X` on global sections produces a `Γ(X, ⊤)`-linear
equivalence `Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤)`. -/
noncomputable def sectionsTopLinearEquivOfIsoUnit {M : X.Modules} (α : M ≅ 𝟙_ X.Modules) :
    Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤) where
  toFun s := α.hom.app ⊤ s
  invFun r := α.inv.app ⊤ r
  left_inv s := congr($(α.hom_inv_id).app ⊤ s)
  right_inv r := congr($(α.inv_hom_id).app ⊤ r)
  map_add' := map_add _
  map_smul' r s := (Hom.app_smul α.hom r s).trans (unit_smul_eq_mul X ⊤ r (α.hom.app ⊤ s))

/-- Definitional unfolding of the underlying function of `sectionsTopLinearEquivOfIsoUnit α` as
`α.hom.app ⊤`. -/
theorem sectionsTopLinearEquivOfIsoUnit_def {M : X.Modules} (α : M ≅ 𝟙_ X.Modules) :
    (sectionsTopLinearEquivOfIsoUnit α : Γ(M, ⊤) → Γ(X, ⊤)) = α.hom.app ⊤ := by rfl

/-- Evaluating `sectionsTopLinearEquivOfIsoUnit α` on a global section `s` applies `α.hom.app ⊤`. -/
@[simp, grind =]
theorem sectionsTopLinearEquivOfIsoUnit_apply {M : X.Modules} (α : M ≅ 𝟙_ X.Modules)
    (s : Γ(M, ⊤)) :
    sectionsTopLinearEquivOfIsoUnit α s = α.hom.app ⊤ s := by rfl

/-- Evaluating `(sectionsTopLinearEquivOfIsoUnit α).symm` on a regular function `r` applies
`α.inv.app ⊤`. -/
@[simp, grind =]
theorem sectionsTopLinearEquivOfIsoUnit_symm_apply {M : X.Modules} (α : M ≅ 𝟙_ X.Modules)
    (r : Γ(X, ⊤)) :
    (sectionsTopLinearEquivOfIsoUnit α).symm r = α.inv.app ⊤ r := by rfl

/-- For an invertible `𝒪_X`-module `M`, under the global-section isomorphism
`Φ : Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤)` induced by `α : M ≅ 𝒪_X`, the basic open set `D(Φ s)` equals
the nonvanishing locus `X_s`. -/
theorem basicOpen_sectionsTopLinearEquivOfIsoUnit {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (α : M ≅ 𝟙_ X.Modules)
    (s : Γ(M, ⊤)) :
    X.basicOpen (sectionsTopLinearEquivOfIsoUnit α s) = M.nonvanishingLocus s :=
  (nonvanishingLocus_unit (X := X) (U := ⊤)
    (sectionsTopLinearEquivOfIsoUnit α s)).symm.trans (nonvanishingLocus_hom_app α s)

end UnitIso

end AlgebraicGeometry.Scheme.Modules

/-! ### Global-section triviality criterion and the contravariant Picard functor -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace LineBundleClass

section Triviality

variable {X : Scheme.{u}}

/-- The class `[L] ∈ Pic(X)` is trivial (`mk L = 1`) if and only if `L` admits a global section
`s ∈ Γ(L.obj, ⊤)` with `L.obj.nonvanishingLocus s = ⊤`. -/
theorem mk_eq_one_iff_exists_nonvanishingLocus_eq_top {L : InvertibleSheaf X} :
    mk L = 1 ↔ ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = ⊤ := by
  rw [mk_eq_one_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨L.obj.unitHomEquivTop e.symm.hom,
      Scheme.Modules.nonvanishingLocus_unitHomEquivTop_hom e.symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨(L.obj.unitIsoEquivNonvanishingSection.symm ⟨s, hs⟩).symm⟩

/-- The class `[L] ∈ Pic(X)` is trivial (`mk L = 1`) if and only if `L` admits a nowhere-vanishing
global section. -/
theorem mk_eq_one_iff_exists_isNowhereVanishing {L : InvertibleSheaf X} :
    mk L = 1 ↔ ∃ s : Γ(L.obj, ⊤), L.obj.IsNowhereVanishing s :=
  mk_eq_one_iff_exists_nonvanishingLocus_eq_top

/-- Whenever `[L] = 1` in `Pic(X)`, there exists a `Γ(X, ⊤)`-linear isomorphism
`Φ : Γ(L.obj, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤)` carrying nonvanishing loci to standard basic opens:
`X.basicOpen (Φ s) = L.obj.nonvanishingLocus s` for every `s ∈ Γ(L.obj, ⊤)`. -/
theorem exists_linearEquiv_basicOpen_eq_nonvanishingLocus {L : InvertibleSheaf X}
    (h : mk L = 1) :
    ∃ Φ : Γ(L.obj, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(X, ⊤),
      ∀ s : Γ(L.obj, ⊤), X.basicOpen (Φ s) = L.obj.nonvanishingLocus s := by
  obtain ⟨α⟩ := mk_eq_one_iff.mp h
  exact ⟨Scheme.Modules.sectionsTopLinearEquivOfIsoUnit α,
    Scheme.Modules.basicOpen_sectionsTopLinearEquivOfIsoUnit α⟩

/-- Whenever `[L] = 1` in `Pic(X)`, the nonvanishing locus of every global section `s ∈ Γ(L.obj, ⊤)`
is the basic open `D(g)` of some global regular function `g ∈ Γ(X, ⊤)`. -/
theorem exists_basicOpen_eq_nonvanishingLocus {L : InvertibleSheaf X} (h : mk L = 1)
    (s : Γ(L.obj, ⊤)) :
    ∃ g : Γ(X, ⊤), X.basicOpen g = L.obj.nonvanishingLocus s := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_basicOpen_eq_nonvanishingLocus h
  exact ⟨Φ s, hΦ s⟩

end Triviality

section PullbackMulEquiv

variable {X Y Z : Scheme.{u}}

/-- An isomorphism of schemes `e : Y ≅ X` induces a group isomorphism `Pic(X) ≃* Pic(Y)` via
pullback along `e.hom`, with inverse given by pullback along `e.inv`. -/
noncomputable def pullbackMulEquiv (e : Y ≅ X) : LineBundleClass X ≃* LineBundleClass Y where
  toFun := pullbackHom e.hom
  invFun := pullbackHom e.inv
  left_inv a := by
    simp only [pullbackHom_apply, pullback_comp, e.inv_hom_id, pullback_id]
  right_inv b := by
    simp only [pullbackHom_apply, pullback_comp, e.hom_inv_id, pullback_id]
  map_mul' := map_mul (pullbackHom e.hom)

/-- The underlying monoid homomorphism of `pullbackMulEquiv e` is `pullbackHom e.hom`. -/
theorem pullbackMulEquiv_def (e : Y ≅ X) :
    (pullbackMulEquiv e).toMonoidHom = pullbackHom e.hom := by rfl

/-- Evaluating `pullbackMulEquiv e` on `a` pulls back `a` along `e.hom`. -/
@[simp, grind =] theorem pullbackMulEquiv_apply (e : Y ≅ X) (a : LineBundleClass X) :
    pullbackMulEquiv e a = pullback e.hom a := pullbackHom_apply e.hom a

/-- Evaluating `(pullbackMulEquiv e).symm` on `b` pulls back `b` along `e.inv`. -/
@[simp, grind =] theorem pullbackMulEquiv_symm_apply (e : Y ≅ X) (b : LineBundleClass Y) :
    (pullbackMulEquiv e).symm b = pullback e.inv b := pullbackHom_apply e.inv b

/-- The inverse of `pullbackMulEquiv e` is `pullbackMulEquiv e.symm`. -/
theorem pullbackMulEquiv_symm (e : Y ≅ X) :
    (pullbackMulEquiv e).symm = pullbackMulEquiv e.symm := by rfl

/-- Pulling back along the identity isomorphism `Iso.refl X` gives `MulEquiv.refl`. -/
@[simp, grind =] theorem pullbackMulEquiv_refl (X : Scheme.{u}) :
    pullbackMulEquiv (Iso.refl X) = MulEquiv.refl (LineBundleClass X) := by
  ext a; simp

/-- Pulling back along a composite isomorphism `e₁ ≪≫ e₂` equals the contravariant composition
`(pullbackMulEquiv e₂).trans (pullbackMulEquiv e₁)`. -/
@[simp, grind =] theorem pullbackMulEquiv_trans (e₁ : Z ≅ Y) (e₂ : Y ≅ X) :
    pullbackMulEquiv (e₁ ≪≫ e₂) = (pullbackMulEquiv e₂).trans (pullbackMulEquiv e₁) := by
  ext a; simp

end PullbackMulEquiv

end LineBundleClass

/-- The contravariant Picard functor `Schemeᵒᵖ ⥤ CommGrpCat`, assigning to each scheme `X` its
multiplicative Picard group `LineBundleClass X` and to each morphism `f : Y ⟶ X` the pullback
homomorphism `LineBundleClass.pullbackHom f`. -/
@[expose] noncomputable def picardFunctor : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj X := CommGrpCat.of (LineBundleClass X.unop)
  map f := CommGrpCat.ofHom (LineBundleClass.pullbackHom f.unop)
  map_id _ := by ext a; simp
  map_comp _ _ := by ext a; simp [unop_comp]

/-- Definitional unfolding of `picardFunctor` into its functor fields. -/
theorem picardFunctor_def :
    picardFunctor.{u} =
      { obj := fun X ↦ CommGrpCat.of (LineBundleClass X.unop)
        map := fun f ↦ CommGrpCat.ofHom (LineBundleClass.pullbackHom f.unop)
        map_id := picardFunctor.map_id
        map_comp := picardFunctor.map_comp } := rfl

/-- Object evaluation of `picardFunctor` at `op X`. -/
@[simp, grind =] theorem picardFunctor_obj (X : Scheme.{u}) :
    picardFunctor.obj (op X) = CommGrpCat.of (LineBundleClass X) := rfl

/-- Morphism evaluation of `picardFunctor` at `f.op`. -/
@[simp, grind =] theorem picardFunctor_map {X Y : Scheme.{u}} (f : Y ⟶ X) :
    picardFunctor.map f.op = CommGrpCat.ofHom (LineBundleClass.pullbackHom f) := rfl

/-- Applying `picardFunctor.map f.op` to a line-bundle class `a` pulls `a` back along `f`. -/
theorem picardFunctor_map_apply {X Y : Scheme.{u}} (f : Y ⟶ X) (a : LineBundleClass X) :
    picardFunctor.map f.op a = LineBundleClass.pullback f a := LineBundleClass.pullbackHom_apply f a

/-- The additive contravariant Picard functor `Schemeᵒᵖ ⥤ AddCommGrpCat`, viewing `Pic(X)` as an
additive commutative group via `Additive (LineBundleClass X)`. -/
@[expose] noncomputable def picardAddFunctor : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (Additive (LineBundleClass X.unop))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive (LineBundleClass.pullbackHom f.unop))
  map_id X := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a ↦
    Additive.toMul.injective <|
      (LineBundleClass.pullbackHom_apply (𝟙 X.unop) (Additive.toMul a)).trans
        (LineBundleClass.pullback_id (Additive.toMul a))
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a ↦
    Additive.toMul.injective <|
      (LineBundleClass.pullbackHom_apply (g.unop ≫ f.unop) (Additive.toMul a)).trans <|
        (LineBundleClass.pullback_comp g.unop f.unop (Additive.toMul a)).symm.trans <|
          ((LineBundleClass.pullbackHom_apply g.unop _).trans
            (congrArg (LineBundleClass.pullback g.unop)
              (LineBundleClass.pullbackHom_apply f.unop (Additive.toMul a)))).symm

/-- Definitional unfolding of `picardAddFunctor` into its functor fields. -/
theorem picardAddFunctor_def :
    picardAddFunctor.{u} =
      { obj := fun X ↦ AddCommGrpCat.of (Additive (LineBundleClass X.unop))
        map := fun f ↦
          AddCommGrpCat.ofHom (MonoidHom.toAdditive (LineBundleClass.pullbackHom f.unop))
        map_id := picardAddFunctor.map_id
        map_comp := picardAddFunctor.map_comp } := rfl

/-- Object evaluation of `picardAddFunctor` at `op X`. -/
@[simp, grind =] theorem picardAddFunctor_obj (X : Scheme.{u}) :
    picardAddFunctor.obj (op X) = AddCommGrpCat.of (Additive (LineBundleClass X)) := rfl

/-- Morphism evaluation of `picardAddFunctor` at `f.op`. -/
@[simp, grind =] theorem picardAddFunctor_map {X Y : Scheme.{u}} (f : Y ⟶ X) :
    picardAddFunctor.map f.op =
      AddCommGrpCat.ofHom (MonoidHom.toAdditive (LineBundleClass.pullbackHom f)) := rfl

/-- Applying `picardAddFunctor.map f.op` to an additive line-bundle class pulls back the
underlying class along `f`. -/
theorem picardAddFunctor_map_apply {X Y : Scheme.{u}} (f : Y ⟶ X)
    (a : Additive (LineBundleClass X)) :
    picardAddFunctor.map f.op a =
      Additive.ofMul (LineBundleClass.pullback f (Additive.toMul a)) :=
  congrArg Additive.ofMul (LineBundleClass.pullbackHom_apply f (Additive.toMul a))

/-! ### Pullback and tensor-product laws for nonvanishing loci -/

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

section PullbackAndTensorNonvanishing

variable {X Y : Scheme.{u}}

private lemma nonvanishingLocus_pullbackSections_of_iso_unit
    (f : Y ⟶ X) (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (α : M ≅ 𝟙_ X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).nonvanishingLocus (f.pullbackSections M U s) =
      f ⁻¹ᵁ M.nonvanishingLocus s := by
  let β : (Scheme.Modules.pullback f).obj M ≅ 𝟙_ Y.Modules :=
    (Scheme.Modules.pullback f).mapIso α ≪≫ Scheme.Modules.pullbackObjUnitIso f
  have hβ : β.hom.app (f ⁻¹ᵁ U) (f.pullbackSections M U s) = f.app U (α.hom.app U s) := by
    have h1 := f.pullbackSections_naturality M U α.hom s
    have h2 := f.pullbackObjUnitIso_hom_app_pullbackSections_ε U (α.hom.app U s)
    simp only [sectionsFunctor_ε] at h2
    simp only [β, Iso.trans_hom, Functor.mapIso_hom, Hom.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg ((Scheme.Modules.pullbackObjUnitIso f).hom.app (f ⁻¹ᵁ U)) h1).trans h2
  have hunitX := nonvanishingLocus_unit (X := X) (U := U) (α.hom.app U s)
  have hunitY := nonvanishingLocus_unit (X := Y) (U := f ⁻¹ᵁ U) (f.app U (α.hom.app U s))
  rw [← nonvanishingLocus_hom_app β, hβ]
  exact hunitY.trans ((f.preimage_basicOpen (α.hom.app U s)).symm.trans
    (congrArg (f ⁻¹ᵁ ·) (hunitX.symm.trans (nonvanishingLocus_hom_app α s))))

private lemma nonvanishingLocus_restrict_eq_preimage
    (W : X.Opens) (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (V₀ : W.toScheme.Opens) (s₀ : Γ(M.restrict W.ι, V₀)) :
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme (M.restrict W.ι) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme).prop_of_iso
        ((restrictFunctorIsoPullback W.ι).app M).symm inferInstance
    (M.restrict W.ι).nonvanishingLocus s₀ =
      W.ι ⁻¹ᵁ M.nonvanishingLocus ((M.restrictAppIso W.ι V₀).hom s₀) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme (M.restrict W.ι) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme).prop_of_iso
      ((restrictFunctorIsoPullback W.ι).app M).symm inferInstance
  have key (V : W.toScheme.Opens) (hV : V ≤ V₀) :
      V ≤ (M.restrict W.ι).nonvanishingLocus s₀ ↔
        W.ι ''ᵁ V ≤ M.nonvanishingLocus ((M.restrictAppIso W.ι V₀).hom s₀) := by
    rw [le_nonvanishingLocus_iff s₀ (homOfLE hV),
      le_nonvanishingLocus_iff _ (homOfLE (W.ι.image_mono hV))]
    constructor
    · intro h Z k
      let V' : W.toScheme.Opens := W.ι ⁻¹ᵁ Z
      have hZV : W.ι ''ᵁ V' = Z := by
        rw [W.ι.image_preimage_eq_opensRange_inf, W.opensRange_ι]
        exact inf_eq_right.mpr
          (k.le.trans ((W.ι.image_le_opensRange V).trans_eq W.opensRange_ι))
      have hV' : V' ≤ V := by
        rw [← W.ι.preimage_image_eq V]
        exact W.ι.preimage_mono k.le
      have hbij := h V' (homOfLE hV')
      have hX_cancel {A B : X.Opens} (hAB : A = B) (x : Γ(X, A)) :
          X.presheaf.map (eqToHom hAB).op (X.presheaf.map (eqToHom hAB.symm).op x) = x := by
        subst hAB; simp
      have hM_cancel {A B : X.Opens} (hAB : A = B) (m : Γ(M, A)) :
          M.presheaf.map (eqToHom hAB).op (M.presheaf.map (eqToHom hAB.symm).op m) = m := by
        subst hAB; simp
      let eR : Γ(X, Z) ≃ Γ(W.toScheme, V') :=
        { toFun r := (W.ι.appIso V').hom (X.presheaf.map (eqToHom hZV).op r)
          invFun r' := X.presheaf.map (eqToHom hZV.symm).op ((W.ι.appIso V').inv r')
          left_inv r := by dsimp only; rw [Iso.hom_inv_id_apply]; exact hX_cancel hZV.symm r
          right_inv r' := by
            dsimp only
            exact (congrArg (W.ι.appIso V').hom (hX_cancel hZV _)).trans
              (Iso.inv_hom_id_apply _ r') }
      let eM : Γ(M.restrict W.ι, V') ≃ Γ(M, Z) :=
        { toFun m := M.presheaf.map (eqToHom hZV.symm).op ((M.restrictAppIso W.ι V').hom m)
          invFun m' := (M.restrictAppIso W.ι V').inv (M.presheaf.map (eqToHom hZV).op m')
          left_inv m := by
            dsimp only
            exact (congrArg (M.restrictAppIso W.ι V').inv (hM_cancel hZV _)).trans
              (Iso.hom_inv_id_apply _ m)
          right_inv m' := by dsimp only; rw [Iso.inv_hom_id_apply]; exact hM_cancel hZV.symm m' }
      have hcomp : (fun r : Γ(X, Z) ↦ r • M.presheaf.map
          (k ≫ homOfLE (W.ι.image_mono hV)).op ((M.restrictAppIso W.ι V₀).hom s₀)) =
          eM ∘ (fun r' : Γ(W.toScheme, V') ↦ r' • (M.restrict W.ι).presheaf.map
            (homOfLE hV' ≫ homOfLE hV).op s₀) ∘ eR := by
        ext r
        dsimp only [Function.comp_apply, eR, eM, Equiv.coe_fn_mk]
        have hsmul := smul_restrictAppIso_hom_apply W.ι M V'
          ((W.ι.appIso V').hom (X.presheaf.map (eqToHom hZV).op r))
          ((M.restrict W.ι).presheaf.map (homOfLE (hV'.trans hV)).op s₀)
        have hmap := map_restrictAppIso_hom_apply W.ι M (homOfLE (hV'.trans hV)).op s₀
        simp only [Iso.hom_inv_id_apply] at hsmul
        have hsub : homOfLE hV' ≫ homOfLE hV = homOfLE (hV'.trans hV) := rfl
        rw [hsub, hsmul, hmap, Modules.map_smul]
        congr 1
        · exact (hX_cancel hZV.symm r).symm
        · symm
          rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← op_comp]
          exact congrArg
            (fun g : Z ⟶ W.ι ''ᵁ V₀ ↦ M.presheaf.map g.op ((M.restrictAppIso W.ι V₀).hom s₀))
            (Subsingleton.elim _ _)
      rw [hcomp]
      exact eM.bijective.comp (hbij.comp eR.bijective)
    · intro h V' j
      have hbij := h (W.ι ''ᵁ V') (homOfLE (W.ι.image_mono j.le))
      let eR : Γ(W.toScheme, V') ≃ Γ(X, W.ι ''ᵁ V') :=
        { toFun := (W.ι.appIso V').inv
          invFun := (W.ι.appIso V').hom
          left_inv := Iso.inv_hom_id_apply _
          right_inv := Iso.hom_inv_id_apply _ }
      let eM : Γ(M, W.ι ''ᵁ V') ≃ Γ(M.restrict W.ι, V') :=
        { toFun := (M.restrictAppIso W.ι V').inv
          invFun := (M.restrictAppIso W.ι V').hom
          left_inv := Iso.inv_hom_id_apply _
          right_inv := Iso.hom_inv_id_apply _ }
      have hcomp : (fun r' : Γ(W.toScheme, V') ↦ r' • (M.restrict W.ι).presheaf.map
          (j ≫ homOfLE hV).op s₀) =
          eM ∘ (fun r : Γ(X, W.ι ''ᵁ V') ↦ r • M.presheaf.map
            (homOfLE (W.ι.image_mono j.le) ≫ homOfLE (W.ι.image_mono hV)).op
              ((M.restrictAppIso W.ι V₀).hom s₀)) ∘ eR := by
        ext r'
        dsimp only [Function.comp_apply, eR, eM, Equiv.coe_fn_mk]
        have hsmul := smul_restrictAppIso_inv_apply W.ι M V'
          ((W.ι.appIso V').inv r')
          (M.presheaf.map (homOfLE (W.ι.image_mono (j.le.trans hV))).op
            ((M.restrictAppIso W.ι V₀).hom s₀))
        have hmap := restrictAppIso_inv_map_apply W.ι M (homOfLE (j.le.trans hV)).op
          ((M.restrictAppIso W.ι V₀).hom s₀)
        simp only [Iso.inv_hom_id_apply] at hsmul
        simp only [Iso.hom_inv_id_apply] at hmap
        have hsub1 : j ≫ homOfLE hV = homOfLE (j.le.trans hV) := rfl
        have hsub2 : homOfLE (W.ι.image_mono j.le) ≫ homOfLE (W.ι.image_mono hV) =
            homOfLE (W.ι.image_mono (j.le.trans hV)) := rfl
        rw [hsub1, hsub2, hmap, hsmul]
      rw [hcomp]
      exact eM.bijective.comp (hbij.comp eR.bijective)
  apply le_antisymm
  · have hle := nonvanishingLocus_le s₀
    have h1 := (key _ hle).mp le_rfl
    exact fun y hy ↦ h1 ⟨y, hy, rfl⟩
  · have hle : W.ι ⁻¹ᵁ M.nonvanishingLocus ((M.restrictAppIso W.ι V₀).hom s₀) ≤ V₀ := by
      intro y hy
      have hy' : W.ι y ∈ W.ι ''ᵁ V₀ := nonvanishingLocus_le _ hy
      rwa [W.ι.apply_mem_image_iff] at hy'
    refine (key _ hle).mpr ?_
    rw [W.ι.image_preimage_eq_opensRange_inf]
    exact inf_le_right

private lemma nonvanishingLocus_pullbackSections_ι
    (W : X.Opens) (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback W.ι).obj M).nonvanishingLocus (W.ι.pullbackSections M U s) =
      W.ι ⁻¹ᵁ M.nonvanishingLocus s := by
  let φ : M.restrict W.ι ≅ (Scheme.Modules.pullback W.ι).obj M :=
    (restrictFunctorIsoPullback W.ι).app M
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme (M.restrict W.ι) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.toScheme).prop_of_iso φ.symm
      inferInstance
  let s₀ : Γ(M.restrict W.ι, W.ι ⁻¹ᵁ U) :=
    ((restrictAdjunction W.ι).unit.app M).app U s
  have hu : φ.hom.app (W.ι ⁻¹ᵁ U) s₀ = W.ι.pullbackSections M U s := by
    have hu₀ := congr($((restrictAdjunction W.ι).unit_leftAdjointUniq_hom_app
      (pullbackPushforwardAdjunction W.ι) M).app U s)
    exact hu₀.trans (W.ι.pullbackSections_apply M U s).symm
  rw [← hu, nonvanishingLocus_hom_app φ,
    nonvanishingLocus_restrict_eq_preimage W M (W.ι ⁻¹ᵁ U) s₀]
  have happ : (M.restrictAppIso W.ι (W.ι ⁻¹ᵁ U)).hom s₀ =
      M.presheaf.map (homOfLE (W.ι.image_preimage_le U)).op s := rfl
  rw [happ, nonvanishingLocus_map]
  apply SetLike.ext
  intro y
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨⟨y, nonvanishingLocus_le s hy, rfl⟩, hy⟩⟩

/-- Pulling back a section `s ∈ Γ(M, U)` of an invertible `𝒪_X`-module `M` along a morphism of
schemes `f : Y ⟶ X` takes its nonvanishing locus to the preimage open `f ⁻¹ᵁ X_s`. -/
@[simp, grind =] theorem nonvanishingLocus_pullbackSections
    (f : Y ⟶ X) (M : X.Modules) [hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).nonvanishingLocus (f.pullbackSections M U s) =
      f ⁻¹ᵁ M.nonvanishingLocus s := by
  obtain ⟨ι, W, hW, htriv⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp hM
  apply SetLike.ext
  intro y
  by_cases hyU : y ∈ f ⁻¹ᵁ U
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW.iSup_eq_top.ge (Opens.mem_top (f.base y)))
    let V := W i
    have hyV : y ∈ f ⁻¹ᵁ V := hi
    let y' : (f ⁻¹ᵁ V).toScheme := ⟨y, hyV⟩
    let α : (Scheme.Modules.pullback V.ι).obj M ≅ 𝟙_ V.toScheme.Modules :=
      ((restrictFunctorIsoPullback V.ι).app M).symm ≪≫ (htriv i).some.symm
    have hsq : (f ⁻¹ᵁ V).ι ≫ f = f ∣_ V ≫ V.ι := (morphismRestrict_ι f V).symm
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (f ⁻¹ᵁ V).toScheme
        ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M) :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (f ⁻¹ᵁ V).toScheme
        ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj ((Scheme.Modules.pullback f).obj M)))
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (f ⁻¹ᵁ V).toScheme
        ((Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V)).obj M) :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (f ⁻¹ᵁ V).toScheme
        ((Scheme.Modules.pullback (f ∣_ V)).obj ((Scheme.Modules.pullback V.ι).obj M)))
    have hcongr := Scheme.Hom.pullbackSectionsLE_congr ((f ⁻¹ᵁ V).ι ≫ f) M U
      (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U) le_rfl hsq s
    simp only [Scheme.Hom.pullbackSectionsLE_self] at hcongr
    have hle_sub : ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U ≤ (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := fun z hz ↦ by
      change V.ι.base ((f ∣_ V).base z) ∈ U
      have hpt : V.ι.base ((f ∣_ V).base z) = ((f ⁻¹ᵁ V).ι ≫ f).base z :=
        congrArg (fun g : (f ⁻¹ᵁ V).toScheme ⟶ X ↦ g.base z) hsq.symm
      exact hpt.symm ▸ hz
    have hle_comp : ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U ≤ (f ∣_ V ≫ V.ι) ⁻¹ᵁ U := hle_sub
    have hcomp2 := V.ι.pullbackSectionsLE_comp M U (f ∣_ V) (V.ι ⁻¹ᵁ U) le_rfl hle_sub s
    simp only [Scheme.Hom.pullbackSectionsLE_self] at hcomp2
    have hchain : ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.pullback f).obj M)).nonvanishingLocus
          ((f ⁻¹ᵁ V).ι.pullbackSections ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U)
            (f.pullbackSections M U s)) =
        (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U) ⊓ (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ M.nonvanishingLocus s) := by
      rw [← f.pullbackSections_comp M U (f ⁻¹ᵁ V).ι s]
      refine (nonvanishingLocus_hom_app ((pullbackComp (f ⁻¹ᵁ V).ι f).app M).symm _).trans ?_
      refine (nonvanishingLocus_hom_app ((pullbackCongr hsq).app M)
        (((f ⁻¹ᵁ V).ι ≫ f).pullbackSections M U s)).symm.trans ?_
      refine (congrArg _ hcongr).trans ?_
      refine (nonvanishingLocus_hom_app ((pullbackComp (f ∣_ V) V.ι).app M).symm _).symm.trans ?_
      change ((Scheme.Modules.pullback (f ∣_ V)).obj
        ((Scheme.Modules.pullback V.ι).obj M)).nonvanishingLocus
          (((pullbackComp (f ∣_ V) V.ι).inv.app M).app (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U)
            ((f ∣_ V ≫ V.ι).pullbackSectionsLE M U (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U) hle_comp s)) = _
      rw [hcomp2, Scheme.Hom.pullbackSectionsLE_apply, nonvanishingLocus_map,
        nonvanishingLocus_pullbackSections_of_iso_unit (f ∣_ V) _ α,
        nonvanishingLocus_pullbackSections_ι]
    have hLHS := (nonvanishingLocus_pullbackSections_ι (f ⁻¹ᵁ V)
      ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) (f.pullbackSections M U s)).symm.trans hchain
    have hmem := SetLike.ext_iff.mp hLHS y'
    have hy1 : y' ∈ ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ U := hyU
    have hy2 :
        (f ∣_ V).base y' ∈ V.ι ⁻¹ᵁ M.nonvanishingLocus s ↔ y ∈ f ⁻¹ᵁ M.nonvanishingLocus s := by
      change V.ι.base ((f ∣_ V).base y') ∈ M.nonvanishingLocus s ↔ f.base y ∈ M.nonvanishingLocus s
      have hpt : V.ι.base ((f ∣_ V).base y') = f.base y :=
        congrArg (fun g : (f ⁻¹ᵁ V).toScheme ⟶ X ↦ g.base y') hsq.symm
      rw [hpt]
    exact hmem.trans ⟨fun ⟨_, h⟩ ↦ hy2.mp h, fun h ↦ ⟨hy1, hy2.mpr h⟩⟩
  · refine iff_of_false
      (fun h ↦ hyU (nonvanishingLocus_le _ h))
      (fun h ↦ hyU (nonvanishingLocus_le s h))

/-- Pulling back a section `s ∈ Γ(M, U)` along `f : Y ⟶ X` and restricting to `V ≤ f ⁻¹ᵁ U`
yields nonvanishing locus `V ⊓ f ⁻¹ᵁ X_s`. -/
@[simp, grind =] theorem nonvanishingLocus_pullbackSectionsLE
    (f : Y ⟶ X) (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).nonvanishingLocus (f.pullbackSectionsLE M U V hV s) =
      V ⊓ f ⁻¹ᵁ M.nonvanishingLocus s := by
  rw [f.pullbackSectionsLE_apply, nonvanishingLocus_map, nonvanishingLocus_pullbackSections]

/-- Global specialization of `nonvanishingLocus_pullbackSections`: for `s ∈ Γ(M, ⊤)`,
`Y_{f^* s} = f ⁻¹ᵁ X_s`. -/
theorem nonvanishingLocus_pullbackSections_top
    (f : Y ⟶ X) (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).obj M).nonvanishingLocus (f.pullbackSections M ⊤ s) =
      f ⁻¹ᵁ M.nonvanishingLocus s :=
  nonvanishingLocus_pullbackSections f M ⊤ s

/-- If a global section `s ∈ Γ(M, ⊤)` has `X_s = ⊤`, then its pulled-back global section has
`Y_{f^* s} = ⊤`. -/
theorem nonvanishingLocus_pullbackSections_top_eq_top_of_eq_top
    (f : Y ⟶ X) {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {s : Γ(M, ⊤)} (hs : M.nonvanishingLocus s = ⊤) :
    ((Scheme.Modules.pullback f).obj M).nonvanishingLocus (f.pullbackSections M ⊤ s) = ⊤ := by
  rw [nonvanishingLocus_pullbackSections, hs, Scheme.Hom.preimage_top]

/-- Pulling back a nowhere-vanishing section `s ∈ Γ(M, U)` along `f : Y ⟶ X` produces a
nowhere-vanishing section over `f ⁻¹ᵁ U`. -/
theorem IsNowhereVanishing.pullbackSections
    (f : Y ⟶ X) {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} {s : Γ(M, U)} (hs : M.IsNowhereVanishing s) :
    ((Scheme.Modules.pullback f).obj M).IsNowhereVanishing (f.pullbackSections M U s) := by
  rw [isNowhereVanishing_iff] at hs ⊢; rw [nonvanishingLocus_pullbackSections, hs]

private noncomputable def pullbackIsoUnitOfLe
    {M : X.Modules} {V W : X.Opens} (hVW : V ≤ W)
    (e : SheafOfModules.unit W.toScheme.ringCatSheaf ≅ M.restrict W.ι) :
    (Scheme.Modules.pullback V.ι).obj M ≅ 𝟙_ V.toScheme.Modules :=
  let k : V.toScheme ⟶ W.toScheme := X.homOfLE hVW
  (pullbackCongr (X.homOfLE_ι hVW)).symm.app M ≪≫
    ((pullbackComp k W.ι).app M).symm ≪≫
    (Scheme.Modules.pullback k).mapIso
      (((restrictFunctorIsoPullback W.ι).app M).symm ≪≫ e.symm) ≪≫
    pullbackObjUnitIso k

private lemma nonvanishingLocus_sectionsFunctor_μ_tmul_of_iso_unit
    (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    (α : M ≅ 𝟙_ X.Modules) (β : N ≅ 𝟙_ X.Modules)
    (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).nonvanishingLocus
        (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)) =
      M.nonvanishingLocus s ⊓ N.nonvanishingLocus t := by
  let γ : M ⊗ N ≅ 𝟙_ X.Modules := (α ⊗ᵢ β) ≪≫ λ_ (𝟙_ X.Modules)
  let r₁ : Γ(X, U) := α.hom.app U s
  let r₂ : Γ(X, U) := β.hom.app U t
  have hγ : γ.hom.app U (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)) =
      (show Γ(𝟙_ X.Modules, U) from r₁ * r₂) := by
    have hnat := congr($((Functor.LaxMonoidal.μ_natural (sectionsFunctor U) α.hom β.hom).symm)
      (s ⊗ₜ t))
    have hunit := X.leftUnitor_hom_app_μ_tmul U r₁ r₂
    simp only [γ, Iso.trans_hom, tensorIso_hom, Hom.comp_app]
    exact (congrArg ((λ_ (𝟙_ X.Modules)).hom.app U) hnat).trans hunit
  have hunitM := nonvanishingLocus_unit (X := X) (U := U) r₁
  have hunitN := nonvanishingLocus_unit (X := X) (U := U) r₂
  have hunitMN := nonvanishingLocus_unit (X := X) (U := U) (r₁ * r₂)
  refine (nonvanishingLocus_hom_app γ
    (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t))).symm.trans ?_
  rw [hγ]
  exact hunitMN.trans ((X.basicOpen_mul r₁ r₂).trans
    (congrArg₂ (· ⊓ ·)
      (hunitM.symm.trans (nonvanishingLocus_hom_app α s))
      (hunitN.symm.trans (nonvanishingLocus_hom_app β t))))

-- Intentionally `@[grind =]` rather than `@[simp]`: `simpNF` rejects `@[simp]` because
-- `sectionsFunctor_obj` simplifies inside the implicit type arguments of `ConcreteCategory.hom`.
/-- For sections `s ∈ Γ(M, U)` and `t ∈ Γ(N, U)` of invertible `𝒪_X`-modules `M` and `N`, the
nonvanishing locus of their tensor-product section `s ⊗ t ∈ Γ(M ⊗ N, U)` is `X_s ⊓ X_t`. -/
@[grind =] theorem nonvanishingLocus_sectionsFunctor_μ_tmul
    (M N : X.Modules)
    [hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).nonvanishingLocus
        (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)) =
      M.nonvanishingLocus s ⊓ N.nonvanishingLocus t := by
  obtain ⟨ι₁, W₁, hW₁, htriv₁⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp hM
  obtain ⟨ι₂, W₂, hW₂, htriv₂⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp hN
  apply SetLike.ext
  intro x
  by_cases hxU : x ∈ U
  · obtain ⟨i₁, hi₁⟩ := Opens.mem_iSup.mp (hW₁.iSup_eq_top.ge (Opens.mem_top x))
    obtain ⟨i₂, hi₂⟩ := Opens.mem_iSup.mp (hW₂.iSup_eq_top.ge (Opens.mem_top x))
    let V : X.Opens := W₁ i₁ ⊓ W₂ i₂
    let x' : V.toScheme := ⟨x, hi₁, hi₂⟩
    let α₁ := pullbackIsoUnitOfLe (M := M) (V := V) inf_le_left (htriv₁ i₁).some
    let α₂ := pullbackIsoUnitOfLe (M := N) (V := V) inf_le_right (htriv₂ i₂).some
    let δIso : (Scheme.Modules.pullback V.ι).obj (M ⊗ N) ≅
        (Scheme.Modules.pullback V.ι).obj M ⊗ (Scheme.Modules.pullback V.ι).obj N :=
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback V.ι) M N)
    let st : Γ(M ⊗ N, U) := Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)
    have hpull := nonvanishingLocus_pullbackSections V.ι (M ⊗ N) U st
    have hδ := V.ι.δ_app_pullbackSections_μ M U N s t
    have hkey : ((Scheme.Modules.pullback V.ι).obj (M ⊗ N)).nonvanishingLocus
        (V.ι.pullbackSections (M ⊗ N) U st) =
        V.ι ⁻¹ᵁ (M.nonvanishingLocus s ⊓ N.nonvanishingLocus t) := by
      refine (nonvanishingLocus_hom_app δIso (V.ι.pullbackSections (M ⊗ N) U st)).symm.trans ?_
      change (((Scheme.Modules.pullback V.ι).obj M) ⊗
        ((Scheme.Modules.pullback V.ι).obj N)).nonvanishingLocus
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback V.ι) M N).app (V.ι ⁻¹ᵁ U)
            (V.ι.pullbackSections (M ⊗ N) U st)) = _
      rw [hδ, nonvanishingLocus_sectionsFunctor_μ_tmul_of_iso_unit _ _ α₁ α₂,
        nonvanishingLocus_pullbackSections V.ι M U s,
        nonvanishingLocus_pullbackSections V.ι N U t]
      rfl
    exact SetLike.ext_iff.mp (hpull.symm.trans hkey) x'
  · refine iff_of_false
      (fun h ↦ hxU (nonvanishingLocus_le _ h))
      (fun h ↦ hxU (nonvanishingLocus_le s h.1))

/-- The lax monoidal section-pairing `Γ(M, U) ⊗ Γ(N, U) → Γ(M ⊗ N, U)` commutes with restriction
along inclusions `j : V ⟶ U` of open subsets. -/
theorem presheaf_map_sectionsFunctor_μ_tmul
    (M N : X.Modules) {U V : X.Opens} (j : V ⟶ U) (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).presheaf.map j.op (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)) =
      Functor.LaxMonoidal.μ (sectionsFunctor V) M N
        (M.presheaf.map j.op s ⊗ₜ N.presheaf.map j.op t) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf := SheafOfModules.forget _
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  exact (PresheafOfModules.naturality_apply (Functor.LaxMonoidal.μ F M N) j.op (s ⊗ₜ t)).symm

/-- The tensor product of two nowhere-vanishing sections over `U` is nowhere vanishing over `U`. -/
theorem IsNowhereVanishing.sectionsFunctor_μ_tmul
    {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)}
    (hs : M.IsNowhereVanishing s) (ht : N.IsNowhereVanishing t) :
    (M ⊗ N).IsNowhereVanishing (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (s ⊗ₜ t)) := by
  rw [isNowhereVanishing_iff] at hs ht
  exact isNowhereVanishing_iff.mpr
    (by rw [nonvanishingLocus_sectionsFunctor_μ_tmul, hs, ht, inf_idem])

end PullbackAndTensorNonvanishing

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- `InvertibleSheaf.pullback` form of the nonvanishing-locus pullback formula:
`((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus (f.pullbackSections L.obj U s) =
f ⁻¹ᵁ L.obj.nonvanishingLocus s`. -/
theorem nonvanishingLocus_pullbackSections (f : Y ⟶ X) (L : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus (f.pullbackSections L.obj U s) =
      f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
  Scheme.Modules.nonvanishingLocus_pullbackSections f L.obj U s

/-- `InvertibleSheaf.pullback` form of the restricted section pullback formula on `V ≤ f ⁻¹ᵁ U`. -/
theorem nonvanishingLocus_pullbackSectionsLE
    (f : Y ⟶ X) (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (s : Γ(L.obj, U)) :
    ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
        (f.pullbackSectionsLE L.obj U V hV s) =
      V ⊓ f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
  Scheme.Modules.nonvanishingLocus_pullbackSectionsLE f L.obj U V hV s

/-- The pure-tensor section `s ⊗ t ∈ Γ((InvertibleSheaf.tensorProduct L K).obj, U)` attached to
local sections `s ∈ Γ(L.obj, U)` and `t ∈ Γ(K.obj, U)` of invertible sheaves `L` and `K`. -/
noncomputable def tmulSection (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    Γ((InvertibleSheaf.tensorProduct L K).obj, U) :=
  (InvertibleSheaf.tensorProductObjIso L K).inv.app U
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj (s ⊗ₜ t))

/-- Definitional unfolding of `tmulSection L K U s t` as the image of `μ (s ⊗ₜ t)` under
`(InvertibleSheaf.tensorProductObjIso L K).inv.app U`. -/
theorem tmulSection_def (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U s t =
      (InvertibleSheaf.tensorProductObjIso L K).inv.app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj (s ⊗ₜ t)) := by rfl

/-- Applying `InvertibleSheaf.tensorProductObjIso` to `tmulSection L K U s t` recovers the
lax monoidal tensor-product section `μ (s ⊗ₜ t)`. -/
@[simp, grind =]
theorem tensorProductObjIso_hom_app_tmulSection (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    (InvertibleSheaf.tensorProductObjIso L K).hom.app U (tmulSection L K U s t) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj (s ⊗ₜ t) :=
  congr($((InvertibleSheaf.tensorProductObjIso L K).inv_hom_id).app U
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj (s ⊗ₜ t)))

/-- The nonvanishing locus of `tmulSection L K U s t` is the intersection of the nonvanishing loci
of `s` and `t`. -/
@[simp, grind =] theorem nonvanishingLocus_tmulSection (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    (InvertibleSheaf.tensorProduct L K).obj.nonvanishingLocus (tmulSection L K U s t) =
      L.obj.nonvanishingLocus s ⊓ K.obj.nonvanishingLocus t := by
  refine (Scheme.Modules.nonvanishingLocus_hom_app
    (InvertibleSheaf.tensorProductObjIso L K).symm _).trans ?_
  exact Scheme.Modules.nonvanishingLocus_sectionsFunctor_μ_tmul L.obj K.obj U s t

/-- `tmulSection` preserves nowhere-vanishing sections over `U`. -/
theorem isNowhereVanishing_tmulSection {L K : InvertibleSheaf X} {U : X.Opens}
    {s : Γ(L.obj, U)} {t : Γ(K.obj, U)}
    (hs : L.obj.IsNowhereVanishing s) (ht : K.obj.IsNowhereVanishing t) :
    (InvertibleSheaf.tensorProduct L K).obj.IsNowhereVanishing (tmulSection L K U s t) := by
  rw [Scheme.Modules.isNowhereVanishing_iff] at hs ht ⊢
  rw [nonvanishingLocus_tmulSection, hs, ht, inf_idem]

/-- `tmulSection` commutes with restriction along inclusions `j : V ⟶ U` of open subsets. -/
@[simp, grind =] theorem map_tmulSection (L K : InvertibleSheaf X) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    (InvertibleSheaf.tensorProduct L K).obj.presheaf.map j.op (tmulSection L K U s t) =
      tmulSection L K V (L.obj.presheaf.map j.op s) (K.obj.presheaf.map j.op t) := by
  have hnat := (InvertibleSheaf.tensorProductObjIso L K).inv.mapPresheaf.naturality_apply j.op
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj (s ⊗ₜ t))
  exact hnat.symm.trans (congrArg ((InvertibleSheaf.tensorProductObjIso L K).inv.app V)
    (Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul L.obj K.obj j s t))

/-- `tmulSection` viewed as a `Γ(X, U)`-bilinear map `Γ(L.obj, U) →ₗ[Γ(X, U)] Γ(K.obj, U) →ₗ ...`
for clean algebraic manipulation of pure-tensor sections. -/
private noncomputable def tmulSectionBilin (L K : InvertibleSheaf X) (U : X.Opens) :
    ((Scheme.Modules.sectionsFunctor U).obj L.obj) →ₗ[Γ(X, U)]
      ((Scheme.Modules.sectionsFunctor U).obj K.obj) →ₗ[Γ(X, U)]
        ((Scheme.Modules.sectionsFunctor U).obj (InvertibleSheaf.tensorProduct L K).obj) :=
  LinearMap.compr₂ (TensorProduct.mk Γ(X, U) _ _)
    (((Scheme.Modules.sectionsFunctor U).map (InvertibleSheaf.tensorProductObjIso L K).inv).hom ∘ₗ
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L.obj K.obj).hom)

/-- `tmulSection` vanishes when the left section argument is zero. -/
@[simp, grind =] theorem tmulSection_zero_left (L K : InvertibleSheaf X) (U : X.Opens)
    (t : Γ(K.obj, U)) :
    tmulSection L K U 0 t = 0 := LinearMap.map_zero₂ (tmulSectionBilin L K U) t

/-- `tmulSection` vanishes when the right section argument is zero. -/
@[simp, grind =] theorem tmulSection_zero_right (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    tmulSection L K U s 0 = 0 := map_zero (tmulSectionBilin L K U s)

/-- `tmulSection` preserves negation in the left section argument. -/
@[simp, grind =] theorem tmulSection_neg_left (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U (-s) t = -tmulSection L K U s t :=
  LinearMap.map_neg₂ (tmulSectionBilin L K U) s t

/-- `tmulSection` preserves negation in the right section argument. -/
@[simp, grind =] theorem tmulSection_neg_right (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U s (-t) = -tmulSection L K U s t :=
  map_neg (tmulSectionBilin L K U s) t

/-- `tmulSection` is additive in the left section argument. -/
theorem tmulSection_add_left (L K : InvertibleSheaf X) (U : X.Opens) (s₁ s₂ : Γ(L.obj, U))
    (t : Γ(K.obj, U)) :
    tmulSection L K U (s₁ + s₂) t = tmulSection L K U s₁ t + tmulSection L K U s₂ t :=
  LinearMap.map_add₂ (tmulSectionBilin L K U) s₁ s₂ t

/-- `tmulSection` is additive in the right section argument. -/
theorem tmulSection_add_right (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t₁ t₂ : Γ(K.obj, U)) :
    tmulSection L K U s (t₁ + t₂) = tmulSection L K U s t₁ + tmulSection L K U s t₂ :=
  map_add (tmulSectionBilin L K U s) t₁ t₂

/-- `tmulSection` preserves subtraction in the left section argument. -/
theorem tmulSection_sub_left (L K : InvertibleSheaf X) (U : X.Opens)
    (s₁ s₂ : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U (s₁ - s₂) t = tmulSection L K U s₁ t - tmulSection L K U s₂ t :=
  LinearMap.map_sub₂ (tmulSectionBilin L K U) s₁ s₂ t

/-- `tmulSection` preserves subtraction in the right section argument. -/
theorem tmulSection_sub_right (L K : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t₁ t₂ : Γ(K.obj, U)) :
    tmulSection L K U s (t₁ - t₂) = tmulSection L K U s t₁ - tmulSection L K U s t₂ :=
  map_sub (tmulSectionBilin L K U s) t₁ t₂

/-- `tmulSection` is `Γ(X, U)`-linear in the left section argument. -/
theorem tmulSection_smul_left (L K : InvertibleSheaf X) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U (r • s) t = r • tmulSection L K U s t :=
  LinearMap.map_smul₂ (tmulSectionBilin L K U) r s t

/-- `tmulSection` is `Γ(X, U)`-linear in the right section argument. -/
theorem tmulSection_smul_right (L K : InvertibleSheaf X) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(K.obj, U)) :
    tmulSection L K U s (r • t) = r • tmulSection L K U s t :=
  map_smul (tmulSectionBilin L K U s) r t

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
