module

public import PaperLib.AlgebraicGeometry.GroupScheme.DivisionShear
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic

/-!
# Closed Subgroup Semilattices, Pullback Preimages, Kernels, and Equalizers

For a group scheme `G : Grp (Over S)` over an arbitrary base scheme `S`, the forgetful functor
`Grp.forget (Over S)` creates and preserves all limits and `Grp.forget (Over S) ⋙ Over.forget S`
preserves all connected limits (in particular pullbacks and equalizers). Consequently,
`TauCeti.closedSubgroupMorphismProperty S` is multiplicative and stable under base change, endowing
`TauCeti.ClosedSubgroupScheme G` with:
1. A bounded-above meet-semilattice structure (`OrderTop`, `SemilatticeInf`) via scheme-theoretic
   intersection `(P₁ ⊓ P₂).1 = P₁.1 ⊓ P₂.1`, and a bottom element `⊥` (`OrderBot`, `BoundedOrder`)
   represented by `0 : Grp.trivial (Over S) ⟶ G` whenever `G.X.hom` is separated.
2. Contravariant pullback preimages `ClosedSubgroupScheme.comap f` along arbitrary homomorphisms
   `f : G ⟶ H`, preserving `⊤` and `⊓`, with `comap f ⊥ = ⊥ ↔ Mono f` when `G` and `H` are
   separated (contrasted with `comap (0 : G ⟶ H) ⊥ = ⊤` and the nontrivial counterexample on
   `RootsOfUnityGroup.groupScheme ℚ 2`).
3. Closed normal kernels `ClosedSubgroupScheme.ker f = comap f ⊥` and closed equalizer subgroup
   schemes `ClosedSubgroupScheme.eqLocus f g` whenever `H.X.hom` is separated, together with full
   `Z`-point factorization characterizations in `Over S`.

## Main declarations

* `TauCeti.ClosedSubgroupScheme.instOrderTop`, `TauCeti.ClosedSubgroupScheme.instOrderBot`,
  `TauCeti.ClosedSubgroupScheme.instSemilatticeInf`,
  `TauCeti.ClosedSubgroupScheme.instBoundedOrder`.
* `TauCeti.ClosedSubgroupScheme.comap`, `TauCeti.ClosedSubgroupScheme.comap_inf`,
  `TauCeti.ClosedSubgroupScheme.comap_bot_eq_bot_iff`, `TauCeti.ClosedSubgroupScheme.ker`,
  `TauCeti.ClosedSubgroupScheme.eqLocus`,
  `TauCeti.ClosedSubgroupScheme.comap_zero_bot_ne_bot_rootsOfUnity_two_rat`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti

universe u

namespace ClosedSubgroupScheme

/-! ### Limit preservation, preimages, intersection semilattice, and closed kernels/equalizers -/

variable {S : Scheme.{u}} {G H L : Grp (Over S)}

/-- `Grp.forget (Over S)` preserves limits of every shape admitted by `Over S`. -/
noncomputable instance preservesLimitsOfShape_grpForget {J : Type*} [Category* J]
    [HasLimitsOfShape J (Over S)] :
    PreservesLimitsOfShape J (Grp.forget (Over S)) :=
  preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Grp.forget (Over S))

/-- The composite forgetful functor `Grp.forget (Over S) ⋙ Over.forget S` preserves all connected
small limits (in particular, pullbacks and equalizers). -/
noncomputable instance preservesConnectedLimits_grpForget_comp_overForget
    {J : Type u} [SmallCategory J] [IsConnected J] [HasLimitsOfShape J Scheme.{u}] :
    PreservesLimitsOfShape J (Grp.forget (Over S) ⋙ Over.forget S) :=
  comp_preservesLimitsOfShape (Grp.forget (Over S)) (Over.forget S)

/-- `closedSubgroupMorphismProperty S` contains identities and is closed under composition. -/
instance isMultiplicative_closedSubgroupMorphismProperty :
    (closedSubgroupMorphismProperty S).IsMultiplicative where
  id_mem X := by
    rw [closedSubgroupMorphismProperty_iff]
    change IsClosedImmersion (𝟙 X.X.left); infer_instance
  comp_mem f g hf hg := by
    rw [closedSubgroupMorphismProperty_iff] at hf hg ⊢
    change IsClosedImmersion (f.hom.hom.left ≫ g.hom.hom.left); infer_instance

/-- `closedSubgroupMorphismProperty S` is stable under base change in `Grp (Over S)`. -/
instance isStableUnderBaseChange_closedSubgroupMorphismProperty :
    (closedSubgroupMorphismProperty S).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _} _ _ _ _ hp hg := by
    rw [closedSubgroupMorphismProperty_iff] at hg ⊢
    exact MorphismProperty.of_isPullback (hp.map (Grp.forget (Over S) ⋙ Over.forget S)) hg

/-- The top closed subgroup scheme `⊤` of `G`, represented by `𝟙 G`. -/
noncomputable instance instTop : Top (ClosedSubgroupScheme G) where
  top := mk (𝟙 G)

/-- Explicit formula `⊤ = mk (𝟙 G)` in `ClosedSubgroupScheme G`. -/
theorem top_def (G : Grp (Over S)) : (⊤ : ClosedSubgroupScheme G) = mk (𝟙 G) := by rfl

/-- The underlying subobject of `⊤ : ClosedSubgroupScheme G` is `⊤ : Subobject G`. -/
@[simp]
theorem coe_top (G : Grp (Over S)) : ((⊤ : ClosedSubgroupScheme G) : Subobject G) = ⊤ :=
  (coe_mk (𝟙 G)).trans (Subobject.mk_eq_top_of_isIso (𝟙 G))

/-- `ClosedSubgroupScheme G` has top element `⊤`. -/
noncomputable instance instOrderTop : OrderTop (ClosedSubgroupScheme G) where
  le_top _ := Subtype.coe_le_coe.mp (coe_top G ▸ le_top)

/-- For a separated group scheme `G`, the zero morphism `0 : Grp.trivial (Over S) ⟶ G` is a closed
immersion on underlying schemes (equal to `η[G.X].left`). -/
instance isClosedImmersion_zero_left [IsSeparated G.X.hom] :
    IsClosedImmersion (0 : Grp.trivial (Over S) ⟶ G).hom.hom.left := by
  have h0 : (0 : Grp.trivial (Over S) ⟶ G).hom.hom.left = η[G.X].left := by
    change (toUnit (𝟙_ (Over S)) ≫ η[G.X]).left = η[G.X].left
    rw [toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
  rw [h0]
  exact GroupScheme.isClosedImmersion_unit_of_isSeparated G.X

/-- When `G` is separated over `S`, the bottom closed subgroup scheme `⊥` is represented by
`0 : Grp.trivial (Over S) ⟶ G`. -/
noncomputable instance instBot [IsSeparated G.X.hom] : Bot (ClosedSubgroupScheme G) where
  bot := mk (0 : Grp.trivial (Over S) ⟶ G)

/-- Explicit formula `⊥ = mk (0 : Grp.trivial (Over S) ⟶ G)` when `G` is separated over `S`. -/
theorem bot_def (G : Grp (Over S)) [IsSeparated G.X.hom] :
    (⊥ : ClosedSubgroupScheme G) = mk (0 : Grp.trivial (Over S) ⟶ G) := by rfl

/-- When `G` is separated over `S`, the underlying subobject of `⊥ : ClosedSubgroupScheme G` is
`⊥ : Subobject G`. -/
@[simp]
theorem coe_bot (G : Grp (Over S)) [IsSeparated G.X.hom] :
    ((⊥ : ClosedSubgroupScheme G) : Subobject G) = ⊥ :=
  (coe_mk (0 : Grp.trivial (Over S) ⟶ G)).trans (Subobject.mk_eq_bot_iff_zero.mpr rfl)

/-- When `G` is separated over `S`, `ClosedSubgroupScheme G` is bounded below by `⊥`. -/
noncomputable instance instOrderBot [IsSeparated G.X.hom] : OrderBot (ClosedSubgroupScheme G) where
  bot_le _ := Subtype.coe_le_coe.mp (coe_bot G ▸ bot_le)

/-- Contravariant pullback preimage `f⁻¹(Q)` of a closed subgroup scheme `Q` of `H` along an
arbitrary homomorphism `f : G ⟶ H` in `Grp (Over S)`. -/
@[expose]
noncomputable def comap (f : G ⟶ H) (Q : ClosedSubgroupScheme H) : ClosedSubgroupScheme G :=
  ⟨(Subobject.pullback f).obj Q.val,
    MorphismProperty.of_isPullback (Subobject.isPullback f Q.val) Q.property⟩

/-- Explicit `Subobject.pullback` formula for `ClosedSubgroupScheme.comap`. -/
theorem comap_def (f : G ⟶ H) (Q : ClosedSubgroupScheme H) :
    comap f Q = ⟨(Subobject.pullback f).obj Q.val,
      MorphismProperty.of_isPullback (Subobject.isPullback f Q.val) Q.property⟩ := rfl

/-- The underlying subobject of `comap f Q` is `(Subobject.pullback f).obj Q.1`. -/
@[simp, grind =]
theorem coe_comap (f : G ⟶ H) (Q : ClosedSubgroupScheme H) :
    (comap f Q).val = (Subobject.pullback f).obj Q.val := rfl

/-- Pullback preimage along the identity homomorphism `𝟙 G` is the identity on
`ClosedSubgroupScheme G`. -/
@[simp, grind =]
theorem comap_id (P : ClosedSubgroupScheme G) : comap (𝟙 G) P = P :=
  Subtype.ext (Subobject.pullback_id P.val)

/-- Contravariant composition law `comap (f ≫ g) R = comap f (comap g R)` for closed subgroup
schemes. -/
@[simp, grind =]
theorem comap_comp (f : G ⟶ H) (g : H ⟶ L) (R : ClosedSubgroupScheme L) :
    comap (f ≫ g) R = comap f (comap g R) :=
  Subtype.ext (Subobject.pullback_comp f g R.val)

/-- Pullback preimage `comap f` preserves the top closed subgroup scheme `⊤`. -/
@[simp, grind =]
theorem comap_top (f : G ⟶ H) : comap f (⊤ : ClosedSubgroupScheme H) = ⊤ :=
  Subtype.ext (by rw [coe_comap, coe_top, coe_top, Subobject.pullback_top])

/-- Pullback preimage `comap f` is monotone. -/
theorem comap_mono (f : G ⟶ H) : Monotone (ClosedSubgroupScheme.comap f) :=
  fun _ _ h ↦ Subtype.coe_le_coe.mp ((Subobject.pullback f).monotone (Subtype.coe_le_coe.mpr h))

/-- For a closed immersion `i : K ⟶ H`, `pullback.fst f i` is a closed immersion on underlying
schemes. -/
instance isClosedImmersion_pullback_fst_left (f : G ⟶ H) {K : Grp (Over S)} (i : K ⟶ H)
    [IsClosedImmersion i.hom.hom.left] :
    IsClosedImmersion (pullback.fst f i).hom.hom.left :=
  (closedSubgroupMorphismProperty_iff S (pullback.fst f i)).mp
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback f i).flip
      ((closedSubgroupMorphismProperty_iff S i).mpr inferInstance))

/-- Pulling back `mk i` along `f : G ⟶ H` yields `mk (pullback.fst f i)`. -/
@[simp]
theorem comap_mk (f : G ⟶ H) {K : Grp (Over S)} (i : K ⟶ H) [IsClosedImmersion i.hom.hom.left] :
    comap f (mk i) = mk (pullback.fst f i) := by
  apply Subtype.ext
  rw [coe_comap, coe_mk, coe_mk]
  exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback f i).flip

/-- A group-scheme homomorphism `u : T ⟶ G` factors through `comap f Q` iff `u ≫ f` factors through
`Q`. -/
@[grind =]
theorem factors_comap_iff {T : Grp (Over S)} (f : G ⟶ H) (Q : ClosedSubgroupScheme H)
    (u : T ⟶ G) : (comap f Q).val.Factors u ↔ Q.val.Factors (u ≫ f) :=
  Limits.pullback_factors_iff f Q.val u

/-- Functor-of-points characterization of `comap f Q`: for any `Z : Over S`, a `Z`-valued point
`x : Z ⟶ G.X` factors through `comap f Q` iff `x ≫ f.hom.hom` factors through `Q`. -/
theorem exists_comp_arrow_comap_iff {Z : Over S} (f : G ⟶ H) (Q : ClosedSubgroupScheme H)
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

/-- Scheme-theoretic intersection `P₁ ⊓ P₂` of two closed subgroup schemes of `G`. -/
noncomputable instance instInf : Min (ClosedSubgroupScheme G) where
  min P₁ P₂ := ⟨P₁.val ⊓ P₂.val, by
    rw [Subobject.inf_eq_map_pullback]
    have hpull : closedSubgroupMorphismProperty S
        ((Subobject.pullback P₁.val.arrow).obj P₂.val).arrow :=
      MorphismProperty.of_isPullback (Subobject.isPullback P₁.val.arrow P₂.val) P₂.property
    let Q := ((Subobject.pullback P₁.val.arrow).obj P₂.val).arrow
    rw [← Subobject.mk_arrow ((Subobject.pullback P₁.val.arrow).obj P₂.val),
      Subobject.map_mk, ← Subobject.underlyingIso_hom_comp_eq_mk (Q ≫ P₁.val.arrow),
      (closedSubgroupMorphismProperty S).cancel_left_of_respectsIso]
    exact (closedSubgroupMorphismProperty S).comp_mem Q P₁.val.arrow hpull P₁.property⟩

/-- The underlying subobject of `P₁ ⊓ P₂` in `ClosedSubgroupScheme G` is `P₁.1 ⊓ P₂.1`. -/
@[simp, grind =]
theorem coe_inf (P₁ P₂ : ClosedSubgroupScheme G) :
    ((P₁ ⊓ P₂ : ClosedSubgroupScheme G) : Subobject G) = P₁.val ⊓ P₂.val := rfl

/-- `ClosedSubgroupScheme G` forms a meet-semilattice under scheme-theoretic intersection. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (ClosedSubgroupScheme G) where
  inf P₁ P₂ := P₁ ⊓ P₂
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := Subtype.coe_le_coe.mp (le_inf (Subtype.coe_le_coe.mpr h₁)
    (Subtype.coe_le_coe.mpr h₂))

/-- When `G` is separated over `S`, `ClosedSubgroupScheme G` is a bounded order. -/
noncomputable instance instBoundedOrder [IsSeparated G.X.hom] :
    BoundedOrder (ClosedSubgroupScheme G) where
  __ := instOrderTop
  __ := instOrderBot

/-- Pullback preimage `comap f` preserves binary intersections. -/
@[simp, grind =]
theorem comap_inf (f : G ⟶ H) (Q₁ Q₂ : ClosedSubgroupScheme H) :
    comap f (Q₁ ⊓ Q₂) = comap f Q₁ ⊓ comap f Q₂ :=
  Subtype.ext (Subobject.inf_pullback f Q₁.val Q₂.val)

/-- Functor-of-points characterization of `P₁ ⊓ P₂`: for every `Z : Over S`, a `Z`-point
`x : Z ⟶ G.X` factors through `P₁ ⊓ P₂` iff `x` factors through `P₁` and through `P₂`. -/
theorem exists_comp_arrow_inf_iff {Z : Over S} (P₁ P₂ : ClosedSubgroupScheme G) (x : Z ⟶ G.X) :
    (∃ y : Z ⟶ ((P₁ ⊓ P₂ : ClosedSubgroupScheme G).val : Grp (Over S)).X,
        y ≫ (P₁ ⊓ P₂ : ClosedSubgroupScheme G).val.arrow.hom.hom = x) ↔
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

private lemma subobject_eq_of_factors_iff {C : Type*} [Category* C] {X : C} {A B : Subobject X}
    (h : ∀ {W : C} (u : W ⟶ X), A.Factors u ↔ B.Factors u) : A = B := by
  have hAB : B.Factors A.arrow := (h A.arrow).mp (Subobject.factors_self A)
  have hBA : A.Factors B.arrow := (h B.arrow).mpr (Subobject.factors_self B)
  exact le_antisymm
    (Subobject.le_of_comm (B.factorThru A.arrow hAB) (B.factorThru_arrow A.arrow hAB))
    (Subobject.le_of_comm (A.factorThru B.arrow hBA) (A.factorThru_arrow B.arrow hBA))

/-- When the target `H` is separated over `S`, the kernel inclusion `kernel.ι f : kernel f ⟶ G` is
a closed immersion on underlying schemes. -/
instance isClosedImmersion_kernel_ι_left (f : G ⟶ H) [IsSeparated H.X.hom] :
    IsClosedImmersion (kernel.ι f).hom.hom.left := by
  have := GroupScheme.isClosedImmersion_unit_of_isSeparated H.X
  exact MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left f).flip inferInstance

/-- For every homomorphism `f : G ⟶ H` in `Grp (Over S)`, the kernel inclusion
`(kernel.ι f).hom.hom : (kernel f).X ⟶ G.X` is a normal subgroup-scheme homomorphism in `Over S`. -/
instance isNormal_kernel_ι_hom (f : G ⟶ H) : IsMonHom.Normal (kernel.ι f).hom.hom :=
  IsMonHom.Normal.of_isPullback_η f.hom.hom (GroupScheme.isPullback_kernel_hom f)

/-- The closed kernel subgroup scheme `Ker_cl(f) ∈ ClosedSubgroupScheme G` of `f : G ⟶ H` into a
separated target `H`. -/
noncomputable def ker (f : G ⟶ H) [IsSeparated H.X.hom] : ClosedSubgroupScheme G :=
  mk (kernel.ι f)

/-- Explicit `mk` formula for `ClosedSubgroupScheme.ker`. -/
theorem ker_def (f : G ⟶ H) [IsSeparated H.X.hom] : ker f = mk (kernel.ι f) := by rfl

/-- The underlying subobject of `ker f` is `kernelSubobject f`. -/
@[simp, grind =]
theorem coe_ker (f : G ⟶ H) [IsSeparated H.X.hom] : (ker f).val = kernelSubobject f :=
  coe_mk (kernel.ι f)

/-- When `H` is separated over `S`, the closed kernel `ker f` equals `comap f ⊥`. -/
theorem ker_eq_comap_bot (f : G ⟶ H) [IsSeparated H.X.hom] : ker f = comap f ⊥ := by
  refine Subtype.ext (subobject_eq_of_factors_iff fun u ↦ ?_)
  rw [coe_ker, coe_comap, coe_bot, Limits.kernelSubobject_factors_iff,
    Limits.pullback_factors_iff, Subobject.bot_factors_iff_zero]

/-- Functor-of-points characterization of `ker f`: for every `Z : Over S`, a `Z`-valued point
`x : Z ⟶ G.X` factors through `ker f` if and only if `x ≫ f.hom.hom = 1`. -/
theorem exists_comp_arrow_ker_iff {Z : Over S} (f : G ⟶ H) [IsSeparated H.X.hom] (x : Z ⟶ G.X) :
    (∃ y : Z ⟶ ((ker f).val : Grp (Over S)).X, y ≫ (ker f).val.arrow.hom.hom = x) ↔
      x ≫ f.hom.hom = 1 := by
  let e : ((ker f).val : Grp (Over S)) ≅ kernel f := mkIso (kernel.ι f)
  have hsub : e.inv.hom.hom ≫ (ker f).val.arrow.hom.hom = (kernel.ι f).hom.hom :=
    congrArg (fun k ↦ k.hom.hom) (mkIso_inv_comp_arrow (kernel.ι f))
  have hsub_hom : e.hom.hom.hom ≫ (kernel.ι f).hom.hom = (ker f).val.arrow.hom.hom := by
    rw [← hsub, ← Category.assoc]
    have hid : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
      congrArg (fun k ↦ k.hom.hom) e.hom_inv_id
    rw [hid, Category.id_comp]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨GroupScheme.kernelLift x hx ≫ e.inv.hom.hom, ?_⟩⟩
  · rw [← hy, ← hsub_hom, Category.assoc, Category.assoc,
      GroupScheme.kernel_ι_comp_hom, MonObj.comp_one, MonObj.comp_one]
  · rw [Category.assoc, hsub, GroupScheme.kernelLift_ι]

/-- When `G` and `H` are separated over `S`, `comap f ⊥ = ⊥` holds if and only if `f` is a
monomorphism in `Grp (Over S)`. -/
theorem comap_bot_eq_bot_iff [IsSeparated G.X.hom] [IsSeparated H.X.hom] (f : G ⟶ H) :
    comap f ⊥ = ⊥ ↔ Mono f := by
  rw [← ker_eq_comap_bot, ← Subtype.coe_inj, coe_ker, coe_bot, Subobject.mk_eq_bot_iff_zero]
  refine ⟨fun h ↦ ⟨fun {T} u v huv ↦ ?_⟩, fun _ ↦ (cancel_mono f).mp (by simp)⟩
  apply Grp.hom_ext
  have h1 : (kernel.ι f).hom.hom = 1 := congrArg (fun g : kernel f ⟶ G ↦ g.hom.hom) h
  have hdiv : (u.hom.hom * (v.hom.hom)⁻¹) ≫ f.hom.hom = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp,
      show u.hom.hom ≫ f.hom.hom = v.hom.hom ≫ f.hom.hom from
        congrArg (fun g : T ⟶ H ↦ g.hom.hom) huv,
      mul_inv_cancel]
  have hlift := GroupScheme.kernelLift_ι (f := f) (u.hom.hom * (v.hom.hom)⁻¹) hdiv
  rw [h1, MonObj.comp_one] at hlift
  exact mul_inv_eq_one.mp hlift.symm

/-- Pullback preimage `comap f` preserves `⊥` along any monomorphism `f : G ⟶ H` between separated
group schemes. -/
theorem comap_bot_of_mono [IsSeparated G.X.hom] [IsSeparated H.X.hom] (f : G ⟶ H) [Mono f] :
    comap f ⊥ = ⊥ :=
  (comap_bot_eq_bot_iff f).mpr inferInstance

/-- Along the zero homomorphism `0 : G ⟶ H` into a separated target `H`, `comap 0 ⊥ = ⊤`. -/
@[simp, grind =]
theorem comap_zero_bot (G H : Grp (Over S)) [IsSeparated H.X.hom] :
    comap (0 : G ⟶ H) ⊥ = ⊤ := by
  refine Subtype.ext (subobject_eq_of_factors_iff fun u ↦ ?_)
  rw [coe_comap, coe_bot, coe_top, Limits.pullback_factors_iff, Subobject.bot_factors_iff_zero]
  simp [Subobject.top_factors]

/-- Every roots-of-unity group scheme `RootsOfUnityGroup.groupScheme R n` is separated over
`Spec (.of R)`. -/
instance instIsSeparatedRootsOfUnityHom (R : Type u) [CommRing R] (n : ℕ) :
    IsSeparated (RootsOfUnityGroup.groupScheme R n).X.hom :=
  GroupScheme.isSeparated_rootsOfUnity_hom R n

/-- Non-monomorphism witness on `μ₂ = RootsOfUnityGroup.groupScheme ℚ 2`: the pullback preimage of
`⊥` along `0 : μ₂ ⟶ μ₂` equals `⊤` and is strictly larger than `⊥`. -/
theorem comap_zero_bot_ne_bot_rootsOfUnity_two_rat :
    comap (0 : RootsOfUnityGroup.groupScheme ℚ 2 ⟶ RootsOfUnityGroup.groupScheme ℚ 2) ⊥ ≠ ⊥ := by
  rw [comap_zero_bot]
  intro htop_bot
  have hsub : (⊤ : Subobject (RootsOfUnityGroup.groupScheme ℚ 2)) = ⊥ := by
    have := congrArg Subtype.val htop_bot
    rwa [coe_top, coe_bot] at this
  have hid_zero : CategoryStruct.id (RootsOfUnityGroup.groupScheme ℚ 2) = 0 := by
    rw [← Subobject.bot_factors_iff_zero, ← hsub]
    exact Subobject.top_factors _
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (RootsOfUnityGroup.groupScheme ℚ 2).X.left
  have hleft :
      CategoryStruct.id (RootsOfUnityGroup.groupScheme ℚ 2).X.left =
        (RootsOfUnityGroup.groupScheme ℚ 2).X.hom ≫
          η[(RootsOfUnityGroup.groupScheme ℚ 2).X].left :=
    congrArg (fun g ↦ g.hom.hom.left) hid_zero
  have hx := congrArg (fun k : (RootsOfUnityGroup.groupScheme ℚ 2).X.left ⟶ _ ↦ k x) hleft
  have hy := congrArg (fun k : (RootsOfUnityGroup.groupScheme ℚ 2).X.left ⟶ _ ↦ k y) hleft
  simp only [Scheme.Hom.comp_apply] at hx hy
  change x = _ at hx
  change y = _ at hy
  have hpt : (RootsOfUnityGroup.groupScheme ℚ 2).X.hom x =
      (RootsOfUnityGroup.groupScheme ℚ 2).X.hom y := Subsingleton.elim _ _
  exact hxy ((hx.trans (congrArg _ hpt)).trans hy.symm)

/-- When the target `H` is separated over `S`, the equalizer `equalizer.ι f g : equalizer f g ⟶ G`
in `Grp (Over S)` is a closed immersion on underlying schemes. -/
instance isClosedImmersion_equalizer_ι_left (f g : G ⟶ H) [IsSeparated H.X.hom] :
    IsClosedImmersion (equalizer.ι f g).hom.hom.left := by
  let isoOver : (equalizer f g).X ≅ equalizer f.hom.hom g.hom.hom :=
    PreservesEqualizer.iso (Grp.forget (Over S)) f g
  have hfac_left : isoOver.inv.left ≫ (equalizer.ι f g).hom.hom.left =
      (equalizer.ι f.hom.hom g.hom.hom).left :=
    congrArg Over.Hom.left (PreservesEqualizer.iso_inv_ι (Grp.forget (Over S)) f g)
  have : IsClosedImmersion (isoOver.inv.left ≫ (equalizer.ι f g).hom.hom.left) := by
    rw [hfac_left]; infer_instance
  rwa [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)] at this

/-- The closed equalizer subgroup scheme `Eq_cl(f, g) ∈ ClosedSubgroupScheme G` of `f, g : G ⟶ H`
into a separated target `H`. -/
noncomputable def eqLocus (f g : G ⟶ H) [IsSeparated H.X.hom] : ClosedSubgroupScheme G :=
  mk (equalizer.ι f g)

/-- Explicit `mk` formula for `ClosedSubgroupScheme.eqLocus`. -/
theorem eqLocus_def (f g : G ⟶ H) [IsSeparated H.X.hom] : eqLocus f g = mk (equalizer.ι f g) := by
  rfl

/-- The underlying subobject of `eqLocus f g` is `equalizerSubobject f g`. -/
@[simp, grind =]
theorem coe_eqLocus (f g : G ⟶ H) [IsSeparated H.X.hom] :
    (eqLocus f g).val = equalizerSubobject f g :=
  coe_mk (equalizer.ι f g)

/-- Functor-of-points characterization of `eqLocus f g`: for every `Z : Over S`, a `Z`-valued point
`x : Z ⟶ G.X` factors through `eqLocus f g` if and only if `x ≫ f.hom.hom = x ≫ g.hom.hom`. -/
theorem exists_comp_arrow_eqLocus_iff {Z : Over S} (f g : G ⟶ H) [IsSeparated H.X.hom]
    (x : Z ⟶ G.X) :
    (∃ y : Z ⟶ ((eqLocus f g).val : Grp (Over S)).X, y ≫ (eqLocus f g).val.arrow.hom.hom = x) ↔
      x ≫ f.hom.hom = x ≫ g.hom.hom := by
  let e : ((eqLocus f g).val : Grp (Over S)) ≅ equalizer f g := mkIso (equalizer.ι f g)
  let isoOver : (equalizer f g).X ≅ equalizer f.hom.hom g.hom.hom :=
    PreservesEqualizer.iso (Grp.forget (Over S)) f g
  have hsub : e.inv.hom.hom ≫ (eqLocus f g).val.arrow.hom.hom = (equalizer.ι f g).hom.hom :=
    congrArg (fun k ↦ k.hom.hom) (mkIso_inv_comp_arrow (equalizer.ι f g))
  have hsub_hom : e.hom.hom.hom ≫ (equalizer.ι f g).hom.hom = (eqLocus f g).val.arrow.hom.hom := by
    rw [← hsub, ← Category.assoc]
    have hid : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
      congrArg (fun k ↦ k.hom.hom) e.hom_inv_id
    rw [hid, Category.id_comp]
  have hiso : isoOver.inv ≫ (equalizer.ι f g).hom.hom = equalizer.ι f.hom.hom g.hom.hom :=
    PreservesEqualizer.iso_inv_ι (Grp.forget (Over S)) f g
  refine ⟨fun ⟨y, hy⟩ ↦ ?_,
    fun hx ↦ ⟨equalizer.lift x hx ≫ isoOver.inv ≫ e.inv.hom.hom, ?_⟩⟩
  · have hcond : (equalizer.ι f g).hom.hom ≫ f.hom.hom = (equalizer.ι f g).hom.hom ≫ g.hom.hom :=
      congrArg (fun k ↦ k.hom.hom) (equalizer.condition f g)
    calc x ≫ f.hom.hom
      _ = (y ≫ e.hom.hom.hom ≫ (equalizer.ι f g).hom.hom) ≫ f.hom.hom := by rw [hsub_hom, hy]
      _ = y ≫ e.hom.hom.hom ≫ ((equalizer.ι f g).hom.hom ≫ f.hom.hom) := by
          simp only [Category.assoc]
      _ = y ≫ e.hom.hom.hom ≫ ((equalizer.ι f g).hom.hom ≫ g.hom.hom) := by rw [hcond]
      _ = (y ≫ (e.hom.hom.hom ≫ (equalizer.ι f g).hom.hom)) ≫ g.hom.hom := by
          simp only [Category.assoc]
      _ = x ≫ g.hom.hom := by rw [hsub_hom, hy]
  · calc (equalizer.lift x hx ≫ isoOver.inv ≫ e.inv.hom.hom) ≫ (eqLocus f g).val.arrow.hom.hom
      _ = equalizer.lift x hx ≫ isoOver.inv ≫ (e.inv.hom.hom ≫
          (eqLocus f g).val.arrow.hom.hom) := by
          simp only [Category.assoc]
      _ = equalizer.lift x hx ≫ equalizer.ι f.hom.hom g.hom.hom := by rw [hsub, hiso]
      _ = x := equalizer.lift_ι x hx

end ClosedSubgroupScheme

end TauCeti
