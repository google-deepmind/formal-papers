module

public import PaperLib.AlgebraicGeometry.GroupScheme.ClosedSubgroupLattice.Basic
public import PaperLib.AlgebraicGeometry.GroupScheme.ClosedSubgroupLattice.CartierDual
public import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.UniversalProperty

/-!
# Open Subgroup Semilattices, Identity-Component Functoriality, and Étale Triviality

For any group scheme `G: Grp (Over S)` over an arbitrary base scheme `S`, the morphism property
`TauCeti.openSubgroupMorphismProperty S` contains identities, is closed under composition, and is
stable under base change in `Grp (Over S)`. Consequently, `TauCeti.OpenSubgroupScheme G` carries:
1. A bounded-above meet-semilattice structure (`OrderTop`, `SemilatticeInf`) via scheme-theoretic
   intersection `(P₁ ⊓ P₂).1 = P₁.1 ⊓ P₂.1`, together with contravariant pullback preimages
   `OpenSubgroupScheme.comap f` along arbitrary homomorphisms `f: G ⟶ H` preserving `⊤` and `⊓`
   and characterized on `Z`-valued points in `Over S` (generalizing the subobject semilattice and
   preimage theory of to `OpenSubgroupScheme`).
2. Over any base field `K`, automatic separatedness `instIsSeparatedGrpSpecField`, a `BoundedOrder`
   structure when `G.X.left` is locally connected (with bottom element
   `⊥ = identityComponentOpenSubgroup G`), compatibility of the clopen subgroup embedding
   `OpenSubgroupScheme.toClosedSubgroupScheme` with `⊤`, `⊓`, and `comap`, and the sharp bottom
   characterization `toClosedSubgroupScheme ⊥ = ⊥ ↔ IsOpenImmersion η[G.X].left` (hence
   `↔ Etale G.X.hom` when `G` is flat and locally of finite presentation over `Spec K`).
3. Functoriality `TauCeti.GroupScheme.identityComponentMap` of `G ↦ G⁰` with respect to arbitrary
   homomorphisms `f: G ⟶ H` of locally connected group schemes over `Spec K`, general triviality
   `TauCeti.GroupScheme.identityComponentEtaleIso: identityComponent G ≅ Grp.trivial _` for any
   étale group scheme over `Spec K`, and `[Nontrivial]` separation witnesses contrasting `μ_{2, ℚ}`
   (`⊥ < ⊤` in `OpenSubgroupScheme`, `toClosedSubgroupScheme ⊥ = ⊥`) with `𝔾_{m, ℚ}` (`⊥ = ⊤` in
   `OpenSubgroupScheme`, `toClosedSubgroupScheme ⊥ = ⊤ ≠ ⊥`).

## Main declarations

* `TauCeti.OpenSubgroupScheme.instOrderTop`, `TauCeti.OpenSubgroupScheme.instSemilatticeInf`,
  `TauCeti.OpenSubgroupScheme.instBoundedOrder`.
* `TauCeti.OpenSubgroupScheme.comap`, `TauCeti.OpenSubgroupScheme.comap_inf`,
  `TauCeti.OpenSubgroupScheme.toClosedSubgroupScheme_inf`,
  `TauCeti.OpenSubgroupScheme.toClosedSubgroupScheme_comap`,
  `TauCeti.OpenSubgroupScheme.toClosedSubgroupScheme_bot_eq_bot_iff_etale`.
* `TauCeti.GroupScheme.identityComponentMap`, `TauCeti.GroupScheme.identityComponentIsoOfIso`,
  `TauCeti.GroupScheme.identityComponentEtaleIso`,
  `TauCeti.GroupScheme.instNontrivialOpenSubgroupSchemeRootsOfUnityTwoRat`,
  `TauCeti.GroupScheme.toClosedSubgroupScheme_bot_ne_bot_multiplicativeGroupScheme_rat`.

## References

* Konstantin Ardakov, Peter Schneider, *The Bernstein center in natural characteristic*,
  arXiv:2105.06128 (2021) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti

universe u

/-- Every group scheme `G : Grp (Over (Spec K))` over a field `K` has separated structural
morphism. -/
instance GroupScheme.instIsSeparatedGrpSpecField {K : Type u} [Field K]
    (G : Grp (Over (Spec (.of K)))) : IsSeparated G.X.hom :=
  GroupScheme.isSeparated_spec_field G.X

namespace OpenSubgroupScheme

section ArbitraryBase

variable {S : Scheme.{u}} {G H L : Grp (Over S)}

/-- `openSubgroupMorphismProperty S` contains identities and is closed under composition. -/
instance isMultiplicative_openSubgroupMorphismProperty :
    (openSubgroupMorphismProperty S).IsMultiplicative where
  id_mem X := by
    rw [openSubgroupMorphismProperty_iff]
    change IsOpenImmersion (𝟙 X.X.left); infer_instance
  comp_mem f g hf hg := by
    rw [openSubgroupMorphismProperty_iff] at hf hg ⊢
    change IsOpenImmersion (f.hom.hom.left ≫ g.hom.hom.left); infer_instance

/-- `openSubgroupMorphismProperty S` is stable under base change in `Grp (Over S)`. -/
instance isStableUnderBaseChange_openSubgroupMorphismProperty :
    (openSubgroupMorphismProperty S).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _} _ _ _ _ hp hg := by
    rw [openSubgroupMorphismProperty_iff] at hg ⊢
    exact MorphismProperty.of_isPullback (hp.map (Grp.forget (Over S) ⋙ Over.forget S)) hg

/-- The top open subgroup scheme `⊤` of `G`, represented by `𝟙 G`. -/
noncomputable instance instTop : Top (OpenSubgroupScheme G) where
  top := mk (𝟙 G)

/-- Explicit formula `⊤ = mk (𝟙 G)` in `OpenSubgroupScheme G`. -/
theorem top_def (G : Grp (Over S)) : (⊤ : OpenSubgroupScheme G) = mk (𝟙 G) := by rfl

/-- The underlying subobject of `⊤ : OpenSubgroupScheme G` is `⊤ : Subobject G`. -/
@[simp]
theorem coe_top (G : Grp (Over S)) : ((⊤ : OpenSubgroupScheme G) : Subobject G) = ⊤ :=
  (coe_mk (𝟙 G)).trans (Subobject.mk_eq_top_of_isIso (𝟙 G))

/-- `OpenSubgroupScheme G` has top element `⊤`. -/
noncomputable instance instOrderTop : OrderTop (OpenSubgroupScheme G) where
  le_top _ := Subtype.coe_le_coe.mp (coe_top G ▸ le_top)

/-- Contravariant pullback preimage `f⁻¹(Q)` of an open subgroup scheme `Q` of `H` along an
arbitrary homomorphism `f : G ⟶ H` in `Grp (Over S)`. -/
@[expose]
noncomputable def comap (f : G ⟶ H) (Q : OpenSubgroupScheme H) : OpenSubgroupScheme G :=
  ⟨(Subobject.pullback f).obj Q.val,
    MorphismProperty.of_isPullback (Subobject.isPullback f Q.val) Q.property⟩

/-- Explicit `Subobject.pullback` formula for `OpenSubgroupScheme.comap`. -/
theorem comap_def (f : G ⟶ H) (Q : OpenSubgroupScheme H) :
    comap f Q = ⟨(Subobject.pullback f).obj Q.val,
      MorphismProperty.of_isPullback (Subobject.isPullback f Q.val) Q.property⟩ := by rfl

/-- The underlying subobject of `comap f Q` is `(Subobject.pullback f).obj Q.val`. -/
@[simp, grind =]
theorem coe_comap (f : G ⟶ H) (Q : OpenSubgroupScheme H) :
    (comap f Q).val = (Subobject.pullback f).obj Q.val := by rfl

/-- Pullback preimage along the identity homomorphism `𝟙 G` is the identity on
`OpenSubgroupScheme G`. -/
@[simp, grind =]
theorem comap_id (P : OpenSubgroupScheme G) : comap (𝟙 G) P = P :=
  Subtype.ext (Subobject.pullback_id P.val)

/-- Contravariant composition law `comap (f ≫ g) R = comap f (comap g R)` for open subgroup
schemes. -/
@[simp, grind =]
theorem comap_comp (f : G ⟶ H) (g : H ⟶ L) (R : OpenSubgroupScheme L) :
    comap (f ≫ g) R = comap f (comap g R) :=
  Subtype.ext (Subobject.pullback_comp f g R.val)

/-- Pullback preimage `comap f` preserves the top open subgroup scheme `⊤`. -/
@[simp, grind =]
theorem comap_top (f : G ⟶ H) : comap f (⊤ : OpenSubgroupScheme H) = ⊤ :=
  Subtype.ext (by rw [coe_comap, coe_top, coe_top, Subobject.pullback_top])

/-- Pullback preimage `comap f` on open subgroup schemes is monotone. -/
theorem comap_mono (f : G ⟶ H) : Monotone (OpenSubgroupScheme.comap f) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp ((Subobject.pullback f).monotone (Subtype.coe_le_coe.mpr h))

/-- For an open subgroup immersion `j : K ⟶ H`, `pullback.fst f j` is an open immersion on
underlying schemes. -/
instance isOpenImmersion_pullback_fst_left (f : G ⟶ H) {K : Grp (Over S)} (j : K ⟶ H)
    [IsOpenImmersion j.hom.hom.left] :
    IsOpenImmersion (pullback.fst f j).hom.hom.left :=
  (openSubgroupMorphismProperty_iff S (pullback.fst f j)).mp
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback f j).flip
      ((openSubgroupMorphismProperty_iff S j).mpr inferInstance))

/-- Pulling back `mk j` along `f : G ⟶ H` yields `mk (pullback.fst f j)`. -/
@[simp]
theorem comap_mk (f : G ⟶ H) {K : Grp (Over S)} (j : K ⟶ H) [IsOpenImmersion j.hom.hom.left] :
    comap f (mk j) = mk (pullback.fst f j) := by
  apply Subtype.ext
  rw [coe_comap, coe_mk, coe_mk]
  exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback f j).flip

/-- A group-scheme homomorphism `u : T ⟶ G` factors through `comap f Q` iff `u ≫ f` factors through
`Q`. -/
@[grind =]
theorem factors_comap_iff {T : Grp (Over S)} (f : G ⟶ H) (Q : OpenSubgroupScheme H)
    (u : T ⟶ G) : (comap f Q).val.Factors u ↔ Q.val.Factors (u ≫ f) :=
  Limits.pullback_factors_iff f Q.val u

/-- Functor-of-points characterization of `OpenSubgroupScheme.comap`: for any `Z : Over S`, a
`Z`-valued point `x : Z ⟶ G.X` factors through `comap f Q` iff `x ≫ f.hom.hom` factors through
`Q`. -/
theorem exists_comp_arrow_comap_iff {Z : Over S} (f : G ⟶ H) (Q : OpenSubgroupScheme H)
    (x : Z ⟶ G.X) :
    (∃ y : Z ⟶ ((comap f Q).val : Grp (Over S)).X, y ≫ (comap f Q).val.arrow.hom.hom = x) ↔
      ∃ z : Z ⟶ (Q.val : Grp (Over S)).X, z ≫ Q.val.arrow.hom.hom = x ≫ f.hom.hom := by
  have hp := (Subobject.isPullback f Q.val).map (Grp.forget (Over S))
  let pπ : ((comap f Q).val : Grp (Over S)).X ⟶ (Q.val : Grp (Over S)).X :=
    (Subobject.pullbackπ f Q.val).hom.hom
  have hcomm : pπ ≫ Q.val.arrow.hom.hom = ((comap f Q).val).arrow.hom.hom ≫ f.hom.hom := hp.w
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y ≫ pπ, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨hp.lift z x hz, hp.lift_snd z x hz⟩⟩
  exact (Category.assoc y pπ Q.val.arrow.hom.hom).trans
    ((congrArg (y ≫ ·) hcomm).trans
      ((Category.assoc y ((comap f Q).val).arrow.hom.hom f.hom.hom).symm.trans
        (congrArg (· ≫ f.hom.hom) hy)))

/-- Scheme-theoretic intersection `P₁ ⊓ P₂` of two open subgroup schemes of `G`. -/
noncomputable instance instInf : Min (OpenSubgroupScheme G) where
  min P₁ P₂ := ⟨P₁.val ⊓ P₂.val, by
    rw [Subobject.inf_eq_map_pullback]
    have hpull : openSubgroupMorphismProperty S
        ((Subobject.pullback P₁.val.arrow).obj P₂.val).arrow :=
      MorphismProperty.of_isPullback (Subobject.isPullback P₁.val.arrow P₂.val) P₂.property
    let Q := ((Subobject.pullback P₁.val.arrow).obj P₂.val).arrow
    rw [← Subobject.mk_arrow ((Subobject.pullback P₁.val.arrow).obj P₂.val),
      Subobject.map_mk, ← Subobject.underlyingIso_hom_comp_eq_mk (Q ≫ P₁.val.arrow),
      (openSubgroupMorphismProperty S).cancel_left_of_respectsIso]
    exact (openSubgroupMorphismProperty S).comp_mem Q P₁.val.arrow hpull P₁.property⟩

/-- The underlying subobject of `P₁ ⊓ P₂` in `OpenSubgroupScheme G` is `P₁.val ⊓ P₂.val`. -/
@[simp, grind =]
theorem coe_inf (P₁ P₂ : OpenSubgroupScheme G) :
    ((P₁ ⊓ P₂ : OpenSubgroupScheme G) : Subobject G) = P₁.val ⊓ P₂.val := by rfl

/-- `OpenSubgroupScheme G` forms a meet-semilattice under scheme-theoretic intersection. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (OpenSubgroupScheme G) where
  inf P₁ P₂ := P₁ ⊓ P₂
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := Subtype.coe_le_coe.mp (le_inf (Subtype.coe_le_coe.mpr h₁)
    (Subtype.coe_le_coe.mpr h₂))

/-- Pullback preimage `comap f` on open subgroup schemes preserves binary intersections. -/
@[simp, grind =]
theorem comap_inf (f : G ⟶ H) (Q₁ Q₂ : OpenSubgroupScheme H) :
    comap f (Q₁ ⊓ Q₂) = comap f Q₁ ⊓ comap f Q₂ :=
  Subtype.ext (Subobject.inf_pullback f Q₁.val Q₂.val)

/-- Functor-of-points characterization of `P₁ ⊓ P₂` in `OpenSubgroupScheme G`: for every
`Z : Over S`, a `Z`-point `x : Z ⟶ G.X` factors through `P₁ ⊓ P₂` iff `x` factors through `P₁` and
through `P₂`. -/
theorem exists_comp_arrow_inf_iff {Z : Over S} (P₁ P₂ : OpenSubgroupScheme G) (x : Z ⟶ G.X) :
    (∃ y : Z ⟶ ((P₁ ⊓ P₂ : OpenSubgroupScheme G).val : Grp (Over S)).X,
        y ≫ (P₁ ⊓ P₂ : OpenSubgroupScheme G).val.arrow.hom.hom = x) ↔
      (∃ y₁ : Z ⟶ (P₁.val : Grp (Over S)).X, y₁ ≫ P₁.val.arrow.hom.hom = x) ∧
      (∃ y₂ : Z ⟶ (P₂.val : Grp (Over S)).X, y₂ ≫ P₂.val.arrow.hom.hom = x) := by
  have hp := (Subobject.inf_isPullback P₁.val P₂.val).map (Grp.forget (Over S))
  let i₁ : ((P₁.val ⊓ P₂.val : Subobject G) : Grp (Over S)).X ⟶ (P₁.val : Grp (Over S)).X :=
    (Subobject.ofLE (P₁.val ⊓ P₂.val) P₁.val (by simp)).hom.hom
  let i₂ : ((P₁.val ⊓ P₂.val : Subobject G) : Grp (Over S)).X ⟶ (P₂.val : Grp (Over S)).X :=
    (Subobject.ofLE (P₁.val ⊓ P₂.val) P₂.val (by simp)).hom.hom
  have h1 : i₁ ≫ P₁.val.arrow.hom.hom = (P₁.val ⊓ P₂.val).arrow.hom.hom :=
    congrArg (fun g ↦ g.hom.hom) (Subobject.ofLE_arrow (Subobject.inf_le_left P₁.val P₂.val))
  have h2 : i₂ ≫ P₂.val.arrow.hom.hom = (P₁.val ⊓ P₂.val).arrow.hom.hom :=
    congrArg (fun g ↦ g.hom.hom) (Subobject.ofLE_arrow (Subobject.inf_le_right P₁.val P₂.val))
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y ≫ i₁, ?_⟩, ⟨y ≫ i₂, ?_⟩⟩,
    fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨hp.lift y₁ y₂ (hy₁.trans hy₂.symm), ?_⟩⟩
  · exact (Category.assoc y i₁ _).trans (h1.symm ▸ hy)
  · exact (Category.assoc y i₂ _).trans (h2.symm ▸ hy)
  · change hp.lift y₁ y₂ (hy₁.trans hy₂.symm) ≫ (P₁.val ⊓ P₂.val).arrow.hom.hom = x
    rw [← h1]
    exact (Category.assoc (hp.lift y₁ y₂ (hy₁.trans hy₂.symm)) i₁ _).symm.trans
      ((congrArg (· ≫ P₁.val.arrow.hom.hom) (hp.lift_fst y₁ y₂ _)).trans hy₁)

end ArbitraryBase

section FieldBase

variable {K : Type u} [Field K]
variable {G H : Grp (Over (Spec (.of K)))}

/-- Over any field `K`, if `G` has locally connected underlying space, `OpenSubgroupScheme G` is a
bounded order with bottom element `identityComponentOpenSubgroup G` and top element `⊤`. -/
noncomputable instance instBoundedOrder [LocallyConnectedSpace G.X.left] :
    BoundedOrder (OpenSubgroupScheme G) where
  __ := instOrderTop
  __ := GroupScheme.instOrderBotOpenSubgroupScheme G

/-- For any homomorphism `f : G ⟶ H` between locally connected group schemes over `Spec K`, the
identity-component open subgroup of `G` is contained in the pullback of the identity-component open
subgroup of `H`. -/
theorem bot_le_comap_bot [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left]
    (f : G ⟶ H) : (⊥ : OpenSubgroupScheme G) ≤ comap f ⊥ :=
  bot_le

/-- Over a field `K`, `OpenSubgroupScheme.toClosedSubgroupScheme` preserves `⊤`. -/
@[simp, grind =]
theorem toClosedSubgroupScheme_top :
    toClosedSubgroupScheme (⊤ : OpenSubgroupScheme G) = ⊤ :=
  Subtype.ext (by rw [coe_toClosedSubgroupScheme, coe_top, ClosedSubgroupScheme.coe_top])

/-- Over a field `K`, `OpenSubgroupScheme.toClosedSubgroupScheme` preserves binary intersections. -/
@[simp, grind =]
theorem toClosedSubgroupScheme_inf (P₁ P₂ : OpenSubgroupScheme G) :
    toClosedSubgroupScheme (P₁ ⊓ P₂) =
      toClosedSubgroupScheme P₁ ⊓ toClosedSubgroupScheme P₂ :=
  Subtype.ext (by
    rw [coe_toClosedSubgroupScheme, coe_inf, ClosedSubgroupScheme.coe_inf,
      coe_toClosedSubgroupScheme, coe_toClosedSubgroupScheme])

/-- Over a field `K`, `OpenSubgroupScheme.toClosedSubgroupScheme` commutes with contravariant
pullback preimages `comap f`. -/
@[simp, grind =]
theorem toClosedSubgroupScheme_comap (f : G ⟶ H) (Q : OpenSubgroupScheme H) :
    toClosedSubgroupScheme (comap f Q) =
      ClosedSubgroupScheme.comap f (toClosedSubgroupScheme Q) :=
  Subtype.ext (by
    rw [coe_toClosedSubgroupScheme, coe_comap, ClosedSubgroupScheme.coe_comap,
      coe_toClosedSubgroupScheme])

/-- Over a field `K`, for a locally connected group scheme `G`,
`toClosedSubgroupScheme (⊥ : OpenSubgroupScheme G)` equals the trivial closed subgroup scheme
`⊥ : ClosedSubgroupScheme G` if and only if the identity section `η[G.X].left` is an open
immersion. -/
theorem toClosedSubgroupScheme_bot_eq_bot_iff_isOpenImmersion_unit
    [LocallyConnectedSpace G.X.left] :
    toClosedSubgroupScheme (⊥ : OpenSubgroupScheme G) = ⊥ ↔ IsOpenImmersion η[G.X].left := by
  have h0 : (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G).hom.hom.left = η[G.X].left := by
    change (toUnit (𝟙_ (Over (Spec (.of K)))) ≫ η[G.X]).left = η[G.X].left
    rw [toUnit_unique (toUnit (𝟙_ (Over (Spec (.of K))))) (𝟙 _), Category.id_comp]
  constructor
  · intro hbot
    have hmk : Subobject.mk (GroupScheme.identityComponentι G) =
        Subobject.mk (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) := by
      have hc := congrArg Subtype.val hbot
      simpa only [coe_toClosedSubgroupScheme, GroupScheme.bot_eq_identityComponentOpenSubgroup,
        GroupScheme.coe_identityComponentOpenSubgroup, ClosedSubgroupScheme.bot_def,
        ClosedSubgroupScheme.coe_mk] using hc
    let e := Subobject.isoOfMkEqMk (GroupScheme.identityComponentι G)
      (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) hmk
    have heinv : e.inv ≫ GroupScheme.identityComponentι G =
        (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) := by
      rw [Subobject.isoOfMkEqMk_inv, Subobject.ofMkLEMk_comp]
    have hmem : openSubgroupMorphismProperty (Spec (.of K))
        (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) := by
      rw [← heinv, (openSubgroupMorphismProperty (Spec (.of K))).cancel_left_of_respectsIso,
        openSubgroupMorphismProperty_iff]
      exact GroupScheme.isOpenImmersion_identityComponentι G
    rw [openSubgroupMorphismProperty_iff, h0] at hmem
    exact hmem
  · intro hopen
    have : IsOpenImmersion (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G).hom.hom.left := by
      rw [h0]; exact hopen
    let P₀ : OpenSubgroupScheme G := mk (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G)
    have hle : (⊥ : OpenSubgroupScheme G) ≤ P₀ := bot_le
    have hcoe_le : ((⊥ : OpenSubgroupScheme G) : Subobject G) ≤ ⊥ := by
      have hP₀ : (P₀ : Subobject G) = ⊥ :=
        (coe_mk (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G)).trans
          (Subobject.mk_eq_bot_iff_zero.mpr rfl)
      exact hP₀ ▸ Subtype.coe_le_coe.mpr hle
    apply Subtype.ext
    rw [coe_toClosedSubgroupScheme, ClosedSubgroupScheme.coe_bot]
    exact le_antisymm hcoe_le bot_le

/-- For a flat, locally finitely presented group scheme `G` over `Spec K`, the identity component
`G⁰` coincides with the trivial closed subgroup scheme `⊥` if and only if `G` is étale over
`Spec K`. -/
theorem toClosedSubgroupScheme_bot_eq_bot_iff_etale
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    toClosedSubgroupScheme (⊥ : OpenSubgroupScheme G) = ⊥ ↔ Etale G.X.hom := by
  rw [toClosedSubgroupScheme_bot_eq_bot_iff_isOpenImmersion_unit,
    ← GroupScheme.etale_grp_iff_isOpenImmersion_unit]

end FieldBase

end OpenSubgroupScheme

namespace GroupScheme

section ArbitraryBaseOpenUnit

variable {S : Scheme.{u}}

/-- When `η[G.X].left` is an open immersion, the zero homomorphism `0 : Grp.trivial (Over S) ⟶ G`
is an open immersion on underlying schemes. -/
theorem isOpenImmersion_zero_left_of_isOpenImmersion_unit (G : Grp (Over S))
    [h : IsOpenImmersion η[G.X].left] :
    IsOpenImmersion (0 : Grp.trivial (Over S) ⟶ G).hom.hom.left := by
  have h0 : (0 : Grp.trivial (Over S) ⟶ G).hom.hom.left = η[G.X].left := by
    change (toUnit (𝟙_ (Over S)) ≫ η[G.X]).left = η[G.X].left
    rw [toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
  rw [h0]
  exact h

/-- For any étale group scheme `G` over `S`, the zero homomorphism `0 : Grp.trivial (Over S) ⟶ G`
is an open immersion on underlying schemes. -/
instance isOpenImmersion_zero_left_of_etale (G : Grp (Over S)) [Etale G.X.hom] :
    IsOpenImmersion (0 : Grp.trivial (Over S) ⟶ G).hom.hom.left := by
  have : IsOpenImmersion η[G.X].left := (etale_grp_iff_isOpenImmersion_unit G).mp inferInstance
  exact isOpenImmersion_zero_left_of_isOpenImmersion_unit G

end ArbitraryBaseOpenUnit

section IdentityComponentFunctoriality

variable {K : Type u} [Field K]

/-- Functorial homomorphism `G⁰ ⟶ H⁰` induced by any homomorphism `f : G ⟶ H` between locally
connected group schemes over `Spec K`. -/
noncomputable def identityComponentMap {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (f : G ⟶ H) :
    identityComponent G ⟶ identityComponent H :=
  liftToIdentityComponent (identityComponentι G ≫ f)

/-- Explicit `liftToIdentityComponent` formula for `identityComponentMap`. -/
theorem identityComponentMap_def {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (f : G ⟶ H) :
    identityComponentMap f = liftToIdentityComponent (identityComponentι G ≫ f) := by rfl

/-- `identityComponentMap f` intertwines the identity-component inclusions `identityComponentι`. -/
@[reassoc (attr := simp)]
theorem identityComponentMap_comp_ι {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (f : G ⟶ H) :
    identityComponentMap f ≫ identityComponentι H = identityComponentι G ≫ f :=
  liftToIdentityComponent_comp (identityComponentι G ≫ f)

/-- Uniqueness characterization of `identityComponentMap f`. -/
theorem eq_identityComponentMap {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (f : G ⟶ H)
    (g : identityComponent G ⟶ identityComponent H)
    (hg : g ≫ identityComponentι H = identityComponentι G ≫ f) :
    g = identityComponentMap f :=
  (cancel_mono (identityComponentι H)).mp (hg.trans (identityComponentMap_comp_ι f).symm)

/-- Functoriality of `identityComponentMap` on identities. -/
@[simp]
theorem identityComponentMap_id (G : Grp (Over (Spec (.of K))))
    [LocallyConnectedSpace G.X.left] :
    identityComponentMap (𝟙 G) = 𝟙 (identityComponent G) :=
  (eq_identityComponentMap (𝟙 G) (𝟙 (identityComponent G))
    (by rw [Category.id_comp, Category.comp_id])).symm

/-- Functoriality of `identityComponentMap` under composition of group-scheme homomorphisms. -/
@[simp, reassoc]
theorem identityComponentMap_comp {G H L : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left]
    [LocallyConnectedSpace L.X.left] (f : G ⟶ H) (g : H ⟶ L) :
    identityComponentMap (f ≫ g) = identityComponentMap f ≫ identityComponentMap g :=
  (eq_identityComponentMap (f ≫ g) (identityComponentMap f ≫ identityComponentMap g)
    (by rw [Category.assoc, identityComponentMap_comp_ι, ← Category.assoc,
      identityComponentMap_comp_ι, Category.assoc])).symm

/-- Canonical isomorphism `G⁰ ≅ H⁰` induced by an isomorphism `e : G ≅ H` of locally connected group
schemes over `Spec K`. -/
noncomputable def identityComponentIsoOfIso {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (e : G ≅ H) :
    identityComponent G ≅ identityComponent H where
  hom := identityComponentMap e.hom
  inv := identityComponentMap e.inv
  hom_inv_id := by rw [← identityComponentMap_comp, e.hom_inv_id, identityComponentMap_id]
  inv_hom_id := by rw [← identityComponentMap_comp, e.inv_hom_id, identityComponentMap_id]

/-- The forward morphism of `identityComponentIsoOfIso e` is `identityComponentMap e.hom`. -/
@[simp]
theorem identityComponentIsoOfIso_hom {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (e : G ≅ H) :
    (identityComponentIsoOfIso e).hom = identityComponentMap e.hom := by rfl

/-- The inverse morphism of `identityComponentIsoOfIso e` is `identityComponentMap e.inv`. -/
@[simp]
theorem identityComponentIsoOfIso_inv {G H : Grp (Over (Spec (.of K)))}
    [LocallyConnectedSpace G.X.left] [LocallyConnectedSpace H.X.left] (e : G ≅ H) :
    (identityComponentIsoOfIso e).inv = identityComponentMap e.inv := by rfl

/-- For every étale group scheme `G` over a field `K`, the identity component `G⁰` is canonically
isomorphic to the trivial group scheme `Spec K`. -/
noncomputable def identityComponentEtaleIso (G : Grp (Over (Spec (.of K)))) [Etale G.X.hom] :
    identityComponent G ≅ Grp.trivial (Over (Spec (.of K))) :=
  identityComponentIsoOfConnectedOpenSubgroup (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G)

/-- Explicit `identityComponentIsoOfConnectedOpenSubgroup` formula for `identityComponentEtaleIso`.
-/
theorem identityComponentEtaleIso_def (G : Grp (Over (Spec (.of K)))) [Etale G.X.hom] :
    identityComponentEtaleIso G =
      identityComponentIsoOfConnectedOpenSubgroup (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) := by
  rfl

/-- Composing the forward isomorphism `G⁰ ≅ Spec K` with the zero homomorphism into an étale group
scheme `G` recovers `identityComponentι G` (hence `identityComponentι G = 0`). -/
@[reassoc]
theorem identityComponentEtaleIso_hom_comp_zero (G : Grp (Over (Spec (.of K)))) [Etale G.X.hom] :
    (identityComponentEtaleIso G).hom ≫ (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) =
      identityComponentι G := by
  rw [identityComponentEtaleIso_def]
  exact identityComponentIsoOfConnectedOpenSubgroup_hom_comp
    (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G)

/-- Composing the inverse isomorphism `Spec K ≅ G⁰` with `identityComponentι G` recovers the zero
homomorphism into an étale group scheme `G`. -/
@[reassoc (attr := simp)]
theorem identityComponentEtaleIso_inv_comp_ι (G : Grp (Over (Spec (.of K)))) [Etale G.X.hom] :
    (identityComponentEtaleIso G).inv ≫ identityComponentι G =
      (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G) := by
  rw [identityComponentEtaleIso_def]
  exact identityComponentIsoOfConnectedOpenSubgroup_inv_comp
    (0 : Grp.trivial (Over (Spec (.of K))) ⟶ G)

end IdentityComponentFunctoriality

section Witnesses

/-- On `μ_{2, ℚ}`, the identity-component open subgroup `⊥` is strictly smaller than `⊤`. -/
theorem bot_lt_top_openSubgroupScheme_rootsOfUnity_two_rat :
    (⊥ : OpenSubgroupScheme (RootsOfUnityGroup.groupScheme ℚ 2)) < ⊤ := by
  refine lt_of_le_of_ne bot_le ?_
  intro hEq
  have hsub : ((⊥ : OpenSubgroupScheme (RootsOfUnityGroup.groupScheme ℚ 2)) :
      Subobject (RootsOfUnityGroup.groupScheme ℚ 2)) = ⊤ := by
    rw [hEq, OpenSubgroupScheme.coe_top]
  rw [bot_eq_identityComponentOpenSubgroup, coe_identityComponentOpenSubgroup] at hsub
  exact not_isIso_identityComponentι_rootsOfUnity_two_rat
    ((Subobject.isIso_iff_mk_eq_top _).mpr hsub)

/-- `OpenSubgroupScheme (RootsOfUnityGroup.groupScheme ℚ 2)` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialOpenSubgroupSchemeRootsOfUnityTwoRat :
    Nontrivial (OpenSubgroupScheme (RootsOfUnityGroup.groupScheme ℚ 2)) :=
  ⟨⟨⊥, ⊤, bot_lt_top_openSubgroupScheme_rootsOfUnity_two_rat.ne⟩⟩

/-- Since `μ_{2, ℚ}` is étale over `Spec ℚ`, its bottom open subgroup maps to `⊥` in
`ClosedSubgroupScheme`. -/
theorem toClosedSubgroupScheme_bot_eq_bot_rootsOfUnity_two_rat :
    OpenSubgroupScheme.toClosedSubgroupScheme
      (⊥ : OpenSubgroupScheme (RootsOfUnityGroup.groupScheme ℚ 2)) = ⊥ :=
  (OpenSubgroupScheme.toClosedSubgroupScheme_bot_eq_bot_iff_etale
    (G := RootsOfUnityGroup.groupScheme ℚ 2)).mpr etale_rootsOfUnity_two_rat

/-- Because `𝔾_{m, ℚ}` is connected, `⊥ = ⊤` in `OpenSubgroupScheme (𝔾_{m, ℚ})`. -/
theorem bot_eq_top_openSubgroupScheme_multiplicativeGroupScheme_rat :
    (⊥ : OpenSubgroupScheme (DiagonalizableGroup.multiplicativeGroupScheme ℚ)) = ⊤ := by
  apply Subtype.ext
  rw [bot_eq_identityComponentOpenSubgroup, coe_identityComponentOpenSubgroup,
    OpenSubgroupScheme.coe_top]
  have := isIso_identityComponentι_multiplicativeGroupScheme_rat
  exact Subobject.mk_eq_top_of_isIso _

/-- On `𝔾_{m, ℚ}`, `toClosedSubgroupScheme ⊥ = ⊤ ≠ ⊥` in `ClosedSubgroupScheme (𝔾_{m, ℚ})`,
confirming non-étaleness of `𝔾_{m, ℚ} ⟶ Spec ℚ` on a `[Nontrivial]` connected group scheme. -/
theorem toClosedSubgroupScheme_bot_ne_bot_multiplicativeGroupScheme_rat :
    OpenSubgroupScheme.toClosedSubgroupScheme
      (⊥ : OpenSubgroupScheme (DiagonalizableGroup.multiplicativeGroupScheme ℚ)) ≠ ⊥ := by
  let G := DiagonalizableGroup.multiplicativeGroupScheme ℚ
  rw [bot_eq_top_openSubgroupScheme_multiplicativeGroupScheme_rat,
    OpenSubgroupScheme.toClosedSubgroupScheme_top]
  intro htop_bot
  have hsub : (⊤ : Subobject G) = ⊥ := by
    have hc := congrArg Subtype.val htop_bot
    rwa [ClosedSubgroupScheme.coe_top, ClosedSubgroupScheme.coe_bot] at hc
  have hid_zero : CategoryStruct.id G = 0 := by
    rw [← Subobject.bot_factors_iff_zero, ← hsub]
    exact Subobject.top_factors _
  obtain ⟨x, y, hxy⟩ := nontrivial_multiplicativeGroupScheme_rat
  have hleft : CategoryStruct.id G.X.left = G.X.hom ≫ η[G.X].left :=
    congrArg (fun g ↦ g.hom.hom.left) hid_zero
  have hx := congrArg (fun k : G.X.left ⟶ _ ↦ k x) hleft
  have hy := congrArg (fun k : G.X.left ⟶ _ ↦ k y) hleft
  simp only [Scheme.Hom.comp_apply] at hx hy
  change x = _ at hx
  change y = _ at hy
  have hpt : G.X.hom x = G.X.hom y := Subsingleton.elim _ _
  exact hxy ((hx.trans (congrArg _ hpt)).trans hy.symm)

end Witnesses

end GroupScheme

end TauCeti
