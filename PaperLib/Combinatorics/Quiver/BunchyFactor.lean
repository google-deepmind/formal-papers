module

public import PaperLib.Combinatorics.Quiver.MinimalResolvingFactor
public import PaperLib.Combinatorics.Quiver.ResolvingMorphism

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Bunchy Quivers, MacDonald's `B(V)` Factor, and Synchronizing Factor Conjectures

This module develops the theory of bunchy, almost bunchy, and weakly almost bunchy finite quivers,
constructs MacDonald's maximal right-resolving bunchy factor `B(V)` together with its universal
factorization and minimal-synchronizing uniqueness theorems, and formulates the O'Brien–Gormley
(`OG`) and bunchy factor conjectures along with their structural implications:

1. **Universe transfer for finite quivers** (`Quiver.exists_equiv_typeZero`,
   `Quiver.exists_equiv_of_lift`): shrinking arbitrary finite quivers to `Type 0` with `Quiver.{0}`
   and lifting `Type 0` finite quivers to any target universe pair `(u, v)`.
2. **Bunchy, almost bunchy, and weakly almost bunchy quivers** (`Quiver.IsBunchy`,
   `Quiver.IsAlmostBunchy`, `Quiver.IsWeaklyAlmostBunchy`): bijectivity of `minimalResolvingMap V`
   on every follower set, hierarchy of the three notions, isomorphism invariance, preservation under
   right-resolving factors (`Quiver.IsBunchy.isBunchy_of_factor`), and concrete checks on
   `SingleObj (Fin k)`, `TwoCycleVertex`, and `TwoResetVertex`.
3. **Bunchy congruences and MacDonald's `B(V)` theorem** (`Quiver.HasBunchyCollapse`,
   `Quiver.bunchySetoid`, `Quiver.BunchyFactor`, `Quiver.IsBunchy.factor_through_bunchyFactor`,
   `Quiver.exists_unique_bunchyFactor`, `Quiver.unique_minimal_sync_bunchy_factor`,
   `Quiver.bunchyFactor_equiv_singleObj_of_isAperiodic`): quotient characterization of bunchiness,
   existence of the coarsest/finest bunchy congruence `bunchySetoid V`, universal factorization of
   right resolvers to bunchy targets through `B(V)`, uniqueness of minimal synchronizing bunchy
   factors, and single-bouquet collapse in the aperiodic constant-outdegree case.
4. **Minimal synchronizing factors and open conjectures** (`Quiver.IsMinimalSyncFactor`,
   `Quiver.exists_minimalSyncFactor_le`, `Quiver.OGConjecture`,
   `Quiver.BunchyFactorConjecture₀`, `Quiver.BunchyFactorConjecture`,
   `Quiver.bunchyFactorConjecture₀_iff_bunchyFactorConjecture`,
   `Quiver.bunchyFactorConjecture_imp_ogConjecture`): equivalence between the existential and
   canonical `B(V)` formulations of the bunchy factor conjecture and proof that it implies the
   O'Brien–Gormley conjecture in every universe.

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂

namespace Quiver

section UniverseTransfer

private noncomputable def equivFinOfFinite (α : Type*) [Finite α] : α ≃ Fin (Nat.card α) :=
  let _ := Fintype.ofFinite α
  (Fintype.equivFin α).trans (finCongr Nat.card_eq_fintype_card.symm)

/-- Every finite quiver `(W : Type u₁, [Quiver.{v₁} W])` is quiver-isomorphic to a finite quiver
whose vertex and arrow types both live in `Type 0`. -/
theorem exists_equiv_typeZero (W : Type u₁) [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] :
    ∃ (W₀ : Type 0) (_ : Quiver.{0} W₀) (_ : Finite W₀)
      (_ : ∀ a b : W₀, Finite (a ⟶ b)), Nonempty (Quiver.Equiv W W₀) := by
  let eObj : W ≃ Fin (Nat.card W) := equivFinOfFinite W
  let instQ : Quiver.{0} (Fin (Nat.card W)) :=
    { Hom := fun x y ↦ Fin (Nat.card (eObj.symm x ⟶ eObj.symm y)) }
  let instFH : ∀ a b : Fin (Nat.card W), @Finite (instQ.Hom a b) := fun a b ↦ by
    change Finite (Fin _); infer_instance
  exact ⟨Fin (Nat.card W), instQ, inferInstance, instFH, ⟨{
    objEquiv := eObj
    homEquiv := fun {a b} ↦ (equivFinOfFinite (a ⟶ b)).trans
      (finCongr (by rw [eObj.symm_apply_apply, eObj.symm_apply_apply])) }⟩⟩

/-- Every finite quiver `(W : Type 0, [Quiver.{0} W])` is quiver-isomorphic to a finite quiver
whose vertex type lives in `Type u` and whose arrow types live in `Type v`. -/
theorem exists_equiv_of_lift (W : Type 0) [Quiver.{0} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] :
    ∃ (W' : Type u) (_ : Quiver.{v} W') (_ : Finite W')
      (_ : ∀ a b : W', Finite (a ⟶ b)), Nonempty (Quiver.Equiv W W') := by
  let instQ : Quiver.{v} (ULift.{u} W) := { Hom := fun a b ↦ ULift.{v} (a.down ⟶ b.down) }
  exact ⟨ULift.{u} W, instQ, Finite.of_equiv W _root_.Equiv.ulift.symm,
    fun a b ↦ Finite.of_equiv (a.down ⟶ b.down) _root_.Equiv.ulift.symm,
    ⟨{ objEquiv := _root_.Equiv.ulift.symm, homEquiv := fun {_ _} ↦ _root_.Equiv.ulift.symm }⟩⟩

end UniverseTransfer

section BunchyDefinitions

/-- A finite quiver `V` is *bunchy* if `minimalResolvingMap V` maps `followerSet I'` bijectively
onto `followerSet (minimalResolvingMap V I')` for every vertex `I' : V`. -/
def IsBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ I' : V, Set.BijOn (minimalResolvingMap V) (followerSet I')
    (followerSet (minimalResolvingMap V I'))

lemma isBunchy_def (V : Type u) [Quiver.{v} V] :
    IsBunchy V = ∀ I' : V, Set.BijOn (minimalResolvingMap V) (followerSet I')
      (followerSet (minimalResolvingMap V I')) := by rfl

@[simp, grind =] theorem isBunchy_iff (V : Type u) [Quiver.{v} V] :
    IsBunchy V ↔ ∀ I' : V, Set.BijOn (minimalResolvingMap V) (followerSet I')
      (followerSet (minimalResolvingMap V I')) := Iff.rfl

private lemma minimalResolvingMap_image_followerSet {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (I' : V) :
    minimalResolvingMap V '' followerSet I' = followerSet (minimalResolvingMap V I') := by
  let π := minimalResolvingPrefunctor V
  have hπ := minimalResolvingPrefunctor_isRightResolver V
  ext J
  simp only [Set.mem_image, mem_followerSet_iff]
  constructor
  · rintro ⟨J', ⟨e⟩, rfl⟩
    exact ⟨(π.map e).cast (minimalResolvingPrefunctor_obj V I')
      (minimalResolvingPrefunctor_obj V J')⟩
  · rintro ⟨g⟩
    obtain ⟨⟨J', e⟩, hstar⟩ :=
      (hπ.star_bijective I').2 ⟨J, g.cast (minimalResolvingPrefunctor_obj V I').symm rfl⟩
    rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at hstar
    exact ⟨J', ⟨e⟩, (minimalResolvingPrefunctor_obj V J').symm.trans hstar.1⟩

/-- A finite quiver `V` is bunchy iff `minimalResolvingMap V` is injective on `followerSet I'`
for every vertex `I' : V`. -/
theorem isBunchy_iff_injOn_followerSet (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsBunchy V ↔ ∀ I' : V, Set.InjOn (minimalResolvingMap V) (followerSet I') := by
  rw [isBunchy_iff]
  refine forall_congr' fun I' ↦ ⟨fun h ↦ h.injOn, fun hinj ↦ ?_⟩
  rw [← minimalResolvingMap_image_followerSet I']
  exact hinj.bijOn_image

/-- A finite quiver `V` is bunchy iff `(followerSet I').ncard = (followerSet (minimalResolvingMap V
I')).ncard` for every vertex `I' : V`. -/
theorem isBunchy_iff_forall_followerSet_ncard (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsBunchy V ↔
      ∀ I' : V, (followerSet I').ncard = (followerSet (minimalResolvingMap V I')).ncard := by
  rw [isBunchy_iff_injOn_followerSet]
  refine forall_congr' fun I' ↦ ?_
  rw [← minimalResolvingMap_image_followerSet I']
  exact (Set.ncard_image_iff (Set.toFinite (followerSet I'))).symm.trans eq_comm

/-- For a bunchy quiver `V`, at most one follower of `I'` lies in each `minimalResolvingMap V`
fiber. -/
theorem IsBunchy.ncard_preimage_inter_followerSet_le_one {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsBunchy V) (I' : V) (J : MinimalResolvingFactor V) :
    (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I').ncard ≤ 1 := by
  have hinj := (isBunchy_iff_injOn_followerSet V).mp hV I'
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ ?_
  exact hinj ha.2 hb.2 (ha.1.trans hb.1.symm)

/-- A finite quiver `V` is *almost bunchy* if for every pair `(I, J)` of vertices in `M(V)`, at
most one preimage `I'` of `I` has at least `2` followers projecting to `J`. -/
def IsAlmostBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ I J : MinimalResolvingFactor V, ∀ I₁' I₂' : V,
    minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
      2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard →
      2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard → I₁' = I₂'

lemma isAlmostBunchy_def (V : Type u) [Quiver.{v} V] :
    IsAlmostBunchy V = ∀ I J : MinimalResolvingFactor V, ∀ I₁' I₂' : V,
      minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
        2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard →
        2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard → I₁' = I₂' := by rfl

theorem isAlmostBunchy_iff (V : Type u) [Quiver.{v} V] :
    IsAlmostBunchy V ↔ ∀ I J : MinimalResolvingFactor V, ∀ I₁' I₂' : V,
      minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
        2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard →
        2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard → I₁' = I₂' := Iff.rfl

/-- A finite quiver `V` is *weakly almost bunchy* if whenever `I ⟶ J` in `M(V)` has multiplicity
at least `2`, at most one preimage `I'` of `I` has `Nat.card (I ⟶ J)` distinct followers in the
`J`-fiber. -/
def IsWeaklyAlmostBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  ∀ I J : MinimalResolvingFactor V, 2 ≤ Nat.card (I ⟶ J) → ∀ I₁' I₂' : V,
    minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
      (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard = Nat.card (I ⟶ J) →
      (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard = Nat.card (I ⟶ J) → I₁' = I₂'

lemma isWeaklyAlmostBunchy_def (V : Type u) [Quiver.{v} V] :
    IsWeaklyAlmostBunchy V = ∀ I J : MinimalResolvingFactor V, 2 ≤ Nat.card (I ⟶ J) →
      ∀ I₁' I₂' : V, minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard = Nat.card (I ⟶ J) →
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard = Nat.card (I ⟶ J) →
        I₁' = I₂' := by rfl

theorem isWeaklyAlmostBunchy_iff (V : Type u) [Quiver.{v} V] :
    IsWeaklyAlmostBunchy V ↔ ∀ I J : MinimalResolvingFactor V, 2 ≤ Nat.card (I ⟶ J) →
      ∀ I₁' I₂' : V, minimalResolvingMap V I₁' = I → minimalResolvingMap V I₂' = I →
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard = Nat.card (I ⟶ J) →
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₂').ncard = Nat.card (I ⟶ J) →
        I₁' = I₂' := Iff.rfl

theorem IsBunchy.isAlmostBunchy {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsBunchy V) : IsAlmostBunchy V := by
  intro _ J I₁' _ _ _ h1 _
  have hle := hV.ncard_preimage_inter_followerSet_le_one I₁' J
  omega

theorem IsAlmostBunchy.isWeaklyAlmostBunchy {V : Type u} [Quiver.{v} V]
    (hV : IsAlmostBunchy V) : IsWeaklyAlmostBunchy V :=
  fun I J hcard I₁' I₂' h1 h2 hc1 hc2 ↦
    hV I J I₁' I₂' h1 h2 (hc1 ▸ hcard) (hc2 ▸ hcard)

theorem IsBunchy.isWeaklyAlmostBunchy {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsBunchy V) : IsWeaklyAlmostBunchy V :=
  hV.isAlmostBunchy.isWeaklyAlmostBunchy

private lemma equiv_followerSet_ncard_inter {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (e : Quiver.Equiv V W) (I' : V)
    (J : MinimalResolvingFactor V) :
    (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I').ncard =
      (minimalResolvingMap W ⁻¹'
        {(MinimalResolvingFactor.equivOfFactor e.toPrefunctor_isIso.isRightResolver).objEquiv J} ∩
          followerSet (e.objEquiv I')).ncard := by
  let eM := MinimalResolvingFactor.equivOfFactor e.toPrefunctor_isIso.isRightResolver
  have hmap : ∀ u : V, eM.objEquiv (minimalResolvingMap V u) =
      minimalResolvingMap W (e.objEquiv u) :=
    MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap _
  have himg : e.objEquiv '' (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I') =
      minimalResolvingMap W ⁻¹' {eM.objEquiv J} ∩ followerSet (e.objEquiv I') := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      mem_followerSet_iff]
    constructor
    · rintro ⟨u, ⟨huJ, ⟨f⟩⟩, rfl⟩
      exact ⟨(hmap u).symm.trans (congrArg eM.objEquiv huJ), ⟨e.homEquiv f⟩⟩
    · rintro ⟨hwJ, ⟨g⟩⟩
      refine ⟨e.objEquiv.symm w, ⟨eM.objEquiv.injective ?_, ⟨e.homEquiv.symm ?_⟩⟩,
        e.objEquiv.apply_symm_apply w⟩
      · rw [hmap, e.objEquiv.apply_symm_apply, hwJ]
      · exact g.cast rfl (e.objEquiv.apply_symm_apply w).symm
  rw [← himg]
  exact (Set.ncard_image_of_injective _ e.objEquiv.injective).symm

/-- Every right resolver from a bunchy quiver `V` onto `W` yields a bunchy quiver `W`. -/
theorem IsBunchy.isBunchy_of_factor {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (hV : IsBunchy V) {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsBunchy W := by
  rw [isBunchy_iff_injOn_followerSet] at hV ⊢
  intro x' y₁ hy₁ y₂ hy₂ hmy
  obtain ⟨I', rfl⟩ := hφ.obj_surjective x'
  obtain ⟨g₁⟩ := (mem_followerSet_iff _ _).mp hy₁
  obtain ⟨g₂⟩ := (mem_followerSet_iff _ _).mp hy₂
  obtain ⟨⟨J₁', f₁⟩, hstar₁⟩ := (hφ.star_bijective I').2 ⟨y₁, g₁⟩
  obtain ⟨⟨J₂', f₂⟩, hstar₂⟩ := (hφ.star_bijective I').2 ⟨y₂, g₂⟩
  rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at hstar₁ hstar₂
  let eM := MinimalResolvingFactor.equivOfFactor hφ
  have h1 := MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hφ J₁'
  have h2 := MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hφ J₂'
  have hmV : minimalResolvingMap V J₁' = minimalResolvingMap V J₂' :=
    eM.objEquiv.injective (by rw [h1, h2, hstar₁.1, hstar₂.1, hmy])
  have hJeq := hV I' ((mem_followerSet_iff _ _).mpr ⟨f₁⟩) ((mem_followerSet_iff _ _).mpr ⟨f₂⟩) hmV
  rw [← hstar₁.1, ← hstar₂.1, hJeq]

private lemma isAlmostBunchy_of_equiv {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (e : Quiver.Equiv V W) (hW : IsAlmostBunchy W) :
    IsAlmostBunchy V := by
  let eM := MinimalResolvingFactor.equivOfFactor e.toPrefunctor_isIso.isRightResolver
  have hmap (u : V) : eM.objEquiv (minimalResolvingMap V u) =
      minimalResolvingMap W (e.objEquiv u) :=
    MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap _ u
  intro I J I₁' I₂' hi₁ hi₂ hc₁ hc₂
  rw [equiv_followerSet_ncard_inter e I₁' J] at hc₁
  rw [equiv_followerSet_ncard_inter e I₂' J] at hc₂
  exact e.objEquiv.injective (hW (eM.objEquiv I) (eM.objEquiv J) _ _
    (by rw [← hmap I₁', hi₁]) (by rw [← hmap I₂', hi₂]) hc₁ hc₂)

private lemma isWeaklyAlmostBunchy_of_equiv {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (e : Quiver.Equiv V W) (hW : IsWeaklyAlmostBunchy W) :
    IsWeaklyAlmostBunchy V := by
  let eM := MinimalResolvingFactor.equivOfFactor e.toPrefunctor_isIso.isRightResolver
  have hmap (u : V) : eM.objEquiv (minimalResolvingMap V u) =
      minimalResolvingMap W (e.objEquiv u) :=
    MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap _ u
  intro I J hcard I₁' I₂' hi₁ hi₂ hc₁ hc₂
  have hhom := Nat.card_congr (eM.homEquiv (a := I) (b := J))
  rw [hhom] at hcard hc₁ hc₂
  rw [equiv_followerSet_ncard_inter e I₁' J] at hc₁
  rw [equiv_followerSet_ncard_inter e I₂' J] at hc₂
  exact e.objEquiv.injective (hW (eM.objEquiv I) (eM.objEquiv J) hcard _ _
    (by rw [← hmap I₁', hi₁]) (by rw [← hmap I₂', hi₂]) hc₁ hc₂)

namespace Equiv

theorem isBunchy_iff {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (e : Quiver.Equiv V W) : IsBunchy V ↔ IsBunchy W :=
  ⟨fun h ↦ h.isBunchy_of_factor e.toPrefunctor_isIso.isRightResolver,
    fun h ↦ h.isBunchy_of_factor e.symm.toPrefunctor_isIso.isRightResolver⟩

theorem isAlmostBunchy_iff {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (e : Quiver.Equiv V W) : IsAlmostBunchy V ↔ IsAlmostBunchy W :=
  ⟨isAlmostBunchy_of_equiv e.symm, isAlmostBunchy_of_equiv e⟩

theorem isWeaklyAlmostBunchy_iff {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (e : Quiver.Equiv V W) :
    IsWeaklyAlmostBunchy V ↔ IsWeaklyAlmostBunchy W :=
  ⟨isWeaklyAlmostBunchy_of_equiv e.symm, isWeaklyAlmostBunchy_of_equiv e⟩

end Equiv

section Examples

local instance instFiniteHomSingleObjFinBunchy (k : ℕ) (a b : SingleObj (Fin k)) :
    Finite (a ⟶ b) := by
  obtain rfl : a = SingleObj.star (Fin k) := SingleObj.ext
  obtain rfl : b = SingleObj.star (Fin k) := SingleObj.ext
  exact Finite.of_equiv (Fin k) (SingleObj.toHom (α := Fin k))

local instance instFiniteHomTwoResetVertexBunchy (a b : TwoResetVertex) : Finite (a ⟶ b) :=
  Finite.of_injective _ twoResetPrefunctor_isRightResolver.map_injective

local instance instFiniteHomTwoCycleVertexBunchy (a b : TwoCycleVertex) : Finite (a ⟶ b) :=
  Finite.of_injective _ twoCyclePrefunctor_isBiResolver.isRightResolver.map_injective

theorem isBunchy_singleObj_fin (k : ℕ) : IsBunchy (SingleObj (Fin k)) := by
  rw [isBunchy_iff_injOn_followerSet]
  intro _ x _ y _ _
  exact (SingleObj.ext : x = SingleObj.star (Fin k)).trans
    (SingleObj.ext : y = SingleObj.star (Fin k)).symm

theorem isBunchy_twoCycleVertex : IsBunchy TwoCycleVertex := by
  rw [isBunchy_iff_injOn_followerSet]
  intro I' x hx y hy _
  obtain ⟨fx⟩ := (mem_followerSet_iff I' x).mp hx
  obtain ⟨fy⟩ := (mem_followerSet_iff I' y).mp hy
  cases I' <;> cases x <;> cases y <;> first | rfl | exact fx.elim | exact fy.elim

theorem not_isBunchy_twoResetVertex : ¬ IsBunchy TwoResetVertex := by
  rw [isBunchy_iff_injOn_followerSet]
  intro h
  have h0 : TwoResetVertex.zero ∈ followerSet TwoResetVertex.zero :=
    (mem_followerSet_iff _ _).mpr ⟨()⟩
  have h1 : TwoResetVertex.one ∈ followerSet TwoResetVertex.zero :=
    (mem_followerSet_iff _ _).mpr ⟨()⟩
  have hsub : Subsingleton (MinimalResolvingFactor TwoResetVertex) :=
    (Nat.card_eq_one_iff_unique.mp card_minimalResolvingFactor_twoResetVertex).1
  exact absurd (h TwoResetVertex.zero h0 h1 (Subsingleton.elim _ _)) (by decide)

theorem not_isWeaklyAlmostBunchy_twoResetVertex : ¬ IsWeaklyAlmostBunchy TwoResetVertex := by
  rw [isWeaklyAlmostBunchy_iff]
  intro h
  obtain ⟨e⟩ := minimalResolvingFactor_twoResetVertex_equiv
  let I := minimalResolvingMap TwoResetVertex TwoResetVertex.zero
  have hsub : Subsingleton (MinimalResolvingFactor TwoResetVertex) :=
    (Nat.card_eq_one_iff_unique.mp card_minimalResolvingFactor_twoResetVertex).1
  have hcardII : Nat.card (I ⟶ I) = 2 := by
    rw [Nat.card_congr (e.homEquiv (a := I) (b := I))]
    have hEI : e.objEquiv I = SingleObj.star (Fin 2) := SingleObj.ext
    rw [hEI, Nat.card_congr (SingleObj.toHom (α := Fin 2)).symm, Nat.card_fin]
  have eFin : TwoResetVertex ≃ Fin 2 :=
    { toFun := fun | .zero => 0 | .one => 1, invFun := fun i ↦ if i.val = 0 then .zero else .one
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by match i, hi with | 0, _ => rfl | 1, _ => rfl }
  have hpre : ∀ u : TwoResetVertex,
      (minimalResolvingMap TwoResetVertex ⁻¹' {I} ∩ followerSet u).ncard = 2 := by
    intro u
    have huniv : minimalResolvingMap TwoResetVertex ⁻¹' {I} ∩ followerSet u = Set.univ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_followerSet_iff,
        Set.mem_univ, iff_true]
      exact ⟨Subsingleton.elim _ _, ⟨()⟩⟩
    rw [huniv, Set.ncard_univ, Nat.card_congr eFin, Nat.card_fin]
  have heq := h I I (hcardII ▸ le_rfl) TwoResetVertex.zero TwoResetVertex.one rfl
    (Subsingleton.elim _ _) ((hpre .zero).trans hcardII.symm) ((hpre .one).trans hcardII.symm)
  exact absurd heq (by decide)

theorem not_isAlmostBunchy_twoResetVertex : ¬ IsAlmostBunchy TwoResetVertex :=
  fun h ↦ not_isWeaklyAlmostBunchy_twoResetVertex h.isWeaklyAlmostBunchy

end Examples

end BunchyDefinitions

section BunchyCongruence

/-- A congruence `S : Setoid V` has *bunchy collapse* if whenever a single vertex `I : V` has
outgoing arrows to `J₁` and `J₂` lying in the same `maxRightResolvingSetoid V`-class, we already
have `S.r J₁ J₂`. -/
def HasBunchyCollapse (V : Type u) [Quiver.{v} V] (S : Setoid V) : Prop :=
  ∀ I J₁ J₂ : V, Nonempty (I ⟶ J₁) → Nonempty (I ⟶ J₂) →
    (maxRightResolvingSetoid V).r J₁ J₂ → S.r J₁ J₂

lemma hasBunchyCollapse_def (V : Type u) [Quiver.{v} V] (S : Setoid V) :
    HasBunchyCollapse V S = ∀ I J₁ J₂ : V, Nonempty (I ⟶ J₁) → Nonempty (I ⟶ J₂) →
      (maxRightResolvingSetoid V).r J₁ J₂ → S.r J₁ J₂ := by rfl

@[simp, grind =] theorem hasBunchyCollapse_iff (V : Type u) [Quiver.{v} V] (S : Setoid V) :
    HasBunchyCollapse V S ↔ ∀ I J₁ J₂ : V, Nonempty (I ⟶ J₁) → Nonempty (I ⟶ J₂) →
      (maxRightResolvingSetoid V).r J₁ J₂ → S.r J₁ J₂ := Iff.rfl

/-- For a right-resolving congruence `S` on a finite quiver `V`, the quotient `CongruenceQuotient V
S` is bunchy iff `S` satisfies `HasBunchyCollapse V S`. -/
theorem isBunchy_congruenceQuotient_iff {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S) :
    IsBunchy (CongruenceQuotient V S) ↔ HasBunchyCollapse V S := by
  let πS := congruenceQuotientMap hS
  have hπS := congruenceQuotientMap_isRightResolver hS
  let eM := MinimalResolvingFactor.equivOfFactor hπS
  have hmap := MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hπS
  rw [isBunchy_iff_injOn_followerSet, hasBunchyCollapse_iff]
  constructor
  · intro hb I J₁ J₂ ⟨f₁⟩ ⟨f₂⟩ hR
    have hy₁ : πS.obj J₁ ∈ followerSet (πS.obj I) := (mem_followerSet_iff _ _).mpr ⟨πS.map f₁⟩
    have hy₂ : πS.obj J₂ ∈ followerSet (πS.obj I) := (mem_followerSet_iff _ _).mpr ⟨πS.map f₂⟩
    have hm : minimalResolvingMap (CongruenceQuotient V S) (πS.obj J₁) =
        minimalResolvingMap (CongruenceQuotient V S) (πS.obj J₂) := by
      rw [← hmap J₁, ← hmap J₂, (minimalResolvingMap_eq_iff V J₁ J₂).mpr hR]
    have hq := hb (πS.obj I) hy₁ hy₂ hm
    rw [congruenceQuotientMap_obj, congruenceQuotientMap_obj] at hq
    exact Quotient.exact (s := S) hq
  · intro hc x y₁ hy₁ y₂ hy₂ hm
    obtain ⟨I, rfl⟩ := hπS.obj_surjective x
    obtain ⟨g₁⟩ := (mem_followerSet_iff _ _).mp hy₁
    obtain ⟨g₂⟩ := (mem_followerSet_iff _ _).mp hy₂
    obtain ⟨⟨J₁, f₁⟩, hs₁⟩ := (hπS.star_bijective I).2 ⟨y₁, g₁⟩
    obtain ⟨⟨J₂, f₂⟩, hs₂⟩ := (hπS.star_bijective I).2 ⟨y₂, g₂⟩
    rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at hs₁ hs₂
    have hj₁ : Quotient.mk S J₁ = y₁ := (congruenceQuotientMap_obj hS J₁).symm.trans hs₁.1
    have hj₂ : Quotient.mk S J₂ = y₂ := (congruenceQuotientMap_obj hS J₂).symm.trans hs₂.1
    have hmV : minimalResolvingMap V J₁ = minimalResolvingMap V J₂ := by
      apply eM.objEquiv.injective
      rw [hmap J₁, hmap J₂, congruenceQuotientMap_obj, congruenceQuotientMap_obj, hj₁, hj₂, hm]
    rw [← hj₁, ← hj₂]
    exact Quotient.sound (s := S)
      (hc I J₁ J₂ ⟨f₁⟩ ⟨f₂⟩ ((minimalResolvingMap_eq_iff V J₁ J₂).mp hmV))

/-- The *bunchy congruence* `bunchySetoid V`: the infimum of all right-resolving congruences on
`V` satisfying `HasBunchyCollapse V`. -/
def bunchySetoid (V : Type u) [Quiver.{v} V] : Setoid V :=
  sInf {S : Setoid V | IsRightResolvingCongruence V S ∧ HasBunchyCollapse V S}

lemma bunchySetoid_def (V : Type u) [Quiver.{v} V] :
    bunchySetoid V =
      sInf {S : Setoid V | IsRightResolvingCongruence V S ∧ HasBunchyCollapse V S} := by rfl

theorem bunchySetoid_le_maxRightResolvingSetoid (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    bunchySetoid V ≤ maxRightResolvingSetoid V :=
  sInf_le ⟨maxRightResolvingSetoid_isRightResolvingCongruence V, fun _ _ _ _ _ h ↦ h⟩

theorem bunchySetoid_hasBunchyCollapse (V : Type u) [Quiver.{v} V] :
    HasBunchyCollapse V (bunchySetoid V) := by
  intro I J₁ J₂ h1 h2 hR
  rw [bunchySetoid_def, Setoid.sInf_iff]
  exact fun S hS ↦ hS.2 I J₁ J₂ h1 h2 hR

private lemma bunchySetoid_star_rel_iff_of_nonempty {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {I J K : V} (hIJ : (bunchySetoid V).r I J)
    (e₀ : Star I) (he₀ : (bunchySetoid V).r e₀.1 K) :
    (∀ e : Star I, (bunchySetoid V).r e.1 K ↔ (maxRightResolvingSetoid V).r e.1 K) ∧
      (∀ e : Star J, (bunchySetoid V).r e.1 K ↔ (maxRightResolvingSetoid V).r e.1 K) := by
  have hleR := bunchySetoid_le_maxRightResolvingSetoid V
  have hbc := bunchySetoid_hasBunchyCollapse V
  refine ⟨fun e ↦ ⟨fun h ↦ hleR h, fun hR ↦ ?_⟩, fun e ↦ ⟨fun h ↦ hleR h, fun hR ↦ ?_⟩⟩
  · have hRe0 :=
      (maxRightResolvingSetoid V).trans' hR ((maxRightResolvingSetoid V).symm' (hleR he₀))
    exact (bunchySetoid V).trans' (hbc I e.1 e₀.1 ⟨e.2⟩ ⟨e₀.2⟩ hRe0) he₀
  · rw [bunchySetoid_def, Setoid.sInf_iff]
    rintro S ⟨hS_cong, hS_bc⟩
    have hSIJ : S.r I J := (Setoid.sInf_iff.mp hIJ) S ⟨hS_cong, hS_bc⟩
    have hSe0 : S.r e₀.1 K := (Setoid.sInf_iff.mp he₀) S ⟨hS_cong, hS_bc⟩
    have hposI : 0 < Nat.card {a : Star I // Quotient.mk S a.1 = Quotient.mk S K} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨e₀, Quotient.sound hSe0⟩⟩, inferInstance⟩
    rw [(isRightResolvingCongruence_iff V S).mp hS_cong hSIJ (Quotient.mk S K)] at hposI
    obtain ⟨⟨eS, heS⟩⟩ := (Nat.card_pos_iff.mp hposI).1
    have hSeSK : S.r eS.1 K := Quotient.exact heS
    have hReS := (maxRightResolvingSetoid V).trans' hR
      ((maxRightResolvingSetoid V).symm' (le_maxRightResolvingSetoid hS_cong hSeSK))
    exact S.trans' (hS_bc J e.1 eS.1 ⟨e.2⟩ ⟨eS.2⟩ hReS) hSeSK

private lemma bunchySetoid_card_eq_of_nonempty {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {I J K : V} (hIJ : (bunchySetoid V).r I J)
    (e₀ : Star I) (he₀ : (bunchySetoid V).r e₀.1 K) :
    Nat.card {e : Star I // Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} =
      Nat.card {e : Star J //
        Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} := by
  obtain ⟨hI, hJ⟩ := bunchySetoid_star_rel_iff_of_nonempty hIJ e₀ he₀
  let eqI : {e : Star I // Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} ≃
      {e : Star I // Quotient.mk (maxRightResolvingSetoid V) e.1 =
        Quotient.mk (maxRightResolvingSetoid V) K} :=
    _root_.Equiv.subtypeEquiv (_root_.Equiv.refl (Star I)) fun e ↦
      Quotient.eq.trans ((hI e).trans Quotient.eq.symm)
  let eqJ : {e : Star J // Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} ≃
      {e : Star J // Quotient.mk (maxRightResolvingSetoid V) e.1 =
        Quotient.mk (maxRightResolvingSetoid V) K} :=
    _root_.Equiv.subtypeEquiv (_root_.Equiv.refl (Star J)) fun e ↦
      Quotient.eq.trans ((hJ e).trans Quotient.eq.symm)
  rw [Nat.card_congr eqI, Nat.card_congr eqJ]
  exact (isRightResolvingCongruence_iff V _).mp
    (maxRightResolvingSetoid_isRightResolvingCongruence V)
    (bunchySetoid_le_maxRightResolvingSetoid V hIJ) (Quotient.mk (maxRightResolvingSetoid V) K)

/-- On a finite quiver `V`, `bunchySetoid V` is a right-resolving congruence. -/
theorem bunchySetoid_isRightResolvingCongruence (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsRightResolvingCongruence V (bunchySetoid V) := by
  rw [isRightResolvingCongruence_iff]
  intro I J hIJ C
  obtain ⟨K, rfl⟩ := Quotient.exists_rep C
  by_cases hI : ∃ e₀ : Star I, (bunchySetoid V).r e₀.1 K
  · exact bunchySetoid_card_eq_of_nonempty hIJ hI.choose hI.choose_spec
  · by_cases hJ : ∃ e₀ : Star J, (bunchySetoid V).r e₀.1 K
    · exact (bunchySetoid_card_eq_of_nonempty ((bunchySetoid V).symm' hIJ)
        hJ.choose hJ.choose_spec).symm
    · have _ : IsEmpty {e : Star I //
          Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} :=
        ⟨fun ⟨e, he⟩ ↦ hI ⟨e, Quotient.exact he⟩⟩
      have _ : IsEmpty {e : Star J //
          Quotient.mk (bunchySetoid V) e.1 = Quotient.mk (bunchySetoid V) K} :=
        ⟨fun ⟨e, he⟩ ↦ hJ ⟨e, Quotient.exact he⟩⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- MacDonald's maximal right-resolving bunchy factor `B(V)` of a quiver `V`. -/
@[expose] def BunchyFactor (V : Type u) [Quiver.{v} V] : Type u :=
  CongruenceQuotient V (bunchySetoid V)

noncomputable instance instQuiverBunchyFactor (V : Type u) [Quiver.{v} V] :
    Quiver.{0} (BunchyFactor V) :=
  instQuiverCongruenceQuotient V (bunchySetoid V)

instance instFiniteBunchyFactor (V : Type u) [Quiver.{v} V] [Finite V] :
    Finite (BunchyFactor V) :=
  instFiniteCongruenceQuotient V (bunchySetoid V)

instance instFiniteHomBunchyFactor (V : Type u) [Quiver.{v} V] (x y : BunchyFactor V) :
    Finite (x ⟶ y) :=
  instFiniteHomCongruenceQuotient V (bunchySetoid V) x y

/-- The canonical vertex quotient map `V → BunchyFactor V`. -/
def bunchyFactorMap (V : Type u) [Quiver.{v} V] : V → BunchyFactor V :=
  Quotient.mk (bunchySetoid V)

lemma bunchyFactorMap_def (V : Type u) [Quiver.{v} V] :
    bunchyFactorMap V = Quotient.mk (bunchySetoid V) := by rfl

theorem bunchyFactorMap_surjective (V : Type u) [Quiver.{v} V] :
    Function.Surjective (bunchyFactorMap V) :=
  Quotient.mk_surjective

theorem bunchyFactorMap_eq_iff (V : Type u) [Quiver.{v} V] (I J : V) :
    bunchyFactorMap V I = bunchyFactorMap V J ↔ (bunchySetoid V).r I J :=
  Quotient.eq

/-- The canonical right-resolving quotient prefunctor `V ⥤q BunchyFactor V`. -/
noncomputable def bunchyFactorPrefunctor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] : V ⥤q BunchyFactor V :=
  congruenceQuotientMap (bunchySetoid_isRightResolvingCongruence V)

@[simp, grind =] theorem bunchyFactorPrefunctor_obj (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (I : V) :
    (bunchyFactorPrefunctor V).obj I = bunchyFactorMap V I :=
  congruenceQuotientMap_obj (bunchySetoid_isRightResolvingCongruence V) I

theorem bunchyFactorPrefunctor_isRightResolver (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    (bunchyFactorPrefunctor V).IsRightResolver :=
  congruenceQuotientMap_isRightResolver (bunchySetoid_isRightResolvingCongruence V)

theorem isRightResolvingFactor_bunchyFactor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsRightResolvingFactor (BunchyFactor V) V :=
  (isRightResolvingFactor_iff _ _).mpr
    ⟨bunchyFactorPrefunctor V, bunchyFactorPrefunctor_isRightResolver V⟩

theorem BunchyFactor.isBunchy (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsBunchy (BunchyFactor V) :=
  (isBunchy_congruenceQuotient_iff (bunchySetoid_isRightResolvingCongruence V)).mpr
    (bunchySetoid_hasBunchyCollapse V)

theorem BunchyFactor.isStronglyConnected {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsStronglyConnected V) :
    IsStronglyConnected (BunchyFactor V) :=
  (bunchyFactorPrefunctor_isRightResolver V).isStronglyConnected hV

/-- **MacDonald's Theorem (2) (Universal factorization through `B(V)`)**: any right resolver
`φ : V ⥤q W` onto a finite bunchy quiver `W` factors as `ψ ⋙q δ = φ` for right resolvers
`ψ : V ⥤q BunchyFactor V` and `δ : BunchyFactor V ⥤q W`. -/
theorem IsBunchy.factor_through_bunchyFactor
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (hW : IsBunchy W) {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    ∃ (ψ : V ⥤q BunchyFactor V) (δ : BunchyFactor V ⥤q W),
      ψ.IsRightResolver ∧ δ.IsRightResolver ∧ ψ ⋙q δ = φ := by
  classical
  let B := bunchySetoid V
  let mkB : V → BunchyFactor V := bunchyFactorMap V
  have hK_cong : IsRightResolvingCongruence V (Setoid.ker φ.obj) :=
    ker_obj_isRightResolvingCongruence hφ
  have hK_bc : HasBunchyCollapse V (Setoid.ker φ.obj) := by
    intro I J₁ J₂ ⟨f₁⟩ ⟨f₂⟩ hR
    have h1 := MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hφ J₁
    have h2 := MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hφ J₂
    have hmW : minimalResolvingMap W (φ.obj J₁) = minimalResolvingMap W (φ.obj J₂) := by
      rw [← h1, ← h2, (minimalResolvingMap_eq_iff V J₁ J₂).mpr hR]
    exact (isBunchy_iff_injOn_followerSet W).mp hW (φ.obj I)
      ((mem_followerSet_iff _ _).mpr ⟨φ.map f₁⟩)
      ((mem_followerSet_iff _ _).mpr ⟨φ.map f₂⟩) hmW
  have hBleK : B ≤ Setoid.ker φ.obj := sInf_le ⟨hK_cong, hK_bc⟩
  let δ₀ : BunchyFactor V → W := Quotient.lift φ.obj fun _ _ h ↦ hBleK h
  have hδ₀_mk : ∀ I : V, δ₀ (mkB I) = φ.obj I := fun _ ↦ rfl
  have huniq : ∀ (x y₁ y₂ : BunchyFactor V), δ₀ y₁ = δ₀ y₂ →
      Nonempty (x ⟶ y₁) → Nonempty (x ⟶ y₂) → y₁ = y₂ := by
    intro x y₁ y₂ hdy ⟨g₁⟩ ⟨g₂⟩
    change Fin (Nat.card {e : Star x.out // mkB e.1 = y₁}) at g₁
    change Fin (Nat.card {e : Star x.out // mkB e.1 = y₂}) at g₂
    obtain ⟨⟨e₁, he₁⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (Fin.pos g₁).ne')).1
    obtain ⟨⟨e₂, he₂⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (Fin.pos g₂).ne')).1
    have hφeq : φ.obj e₁.1 = φ.obj e₂.1 := by
      rw [← hδ₀_mk e₁.1, ← hδ₀_mk e₂.1, he₁, he₂, hdy]
    rw [← he₁, ← he₂]
    exact Quotient.sound (s := B) (bunchySetoid_hasBunchyCollapse V x.out e₁.1 e₂.1
      ⟨e₁.2⟩ ⟨e₂.2⟩ (le_maxRightResolvingSetoid hK_cong hφeq))
  have hhomEquiv : ∀ (x y : BunchyFactor V), Nonempty (x ⟶ y) → (x ⟶ y) ≃ (δ₀ x ⟶ δ₀ y) := by
    intro x y hne
    have hiff : ∀ e : Star x.out, mkB e.1 = y ↔ φ.obj e.1 = δ₀ y := fun e ↦
      ⟨fun he ↦ by rw [← he, hδ₀_mk], fun hφe ↦ huniq x (mkB e.1) y
        (by rw [hδ₀_mk, hφe]) ⟨⟨0, Nat.card_pos_iff.mpr ⟨⟨⟨e, rfl⟩⟩, inferInstance⟩⟩⟩ hne⟩
    let eStar : Star x.out ≃ Star (φ.obj x.out) :=
      _root_.Equiv.ofBijective (φ.star x.out) (hφ.star_bijective x.out)
    have eq1 : {e : Star x.out // Quotient.mk B e.1 = y} ≃
        {f : Star (φ.obj x.out) // f.1 = δ₀ y} :=
      (_root_.Equiv.subtypeEquiv (_root_.Equiv.refl (Star x.out)) hiff).trans
        (_root_.Equiv.subtypeEquiv eStar fun e ↦ by
          change φ.obj e.1 = δ₀ y ↔ (φ.star x.out e).1 = δ₀ y; rfl)
    have eq2 : {f : Star (φ.obj x.out) // f.1 = δ₀ y} ≃ (φ.obj x.out ⟶ δ₀ y) :=
      { toFun := fun s ↦ s.val.2.cast rfl s.property
        invFun := fun f ↦ ⟨⟨δ₀ y, f⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hx : δ₀ x = φ.obj x.out := by
      rw [← hδ₀_mk x.out]
      exact congrArg δ₀ (Quotient.out_eq (x : Quotient B)).symm
    have eq3 : (φ.obj x.out ⟶ δ₀ y) ≃ (δ₀ x ⟶ δ₀ y) :=
      Equiv.cast (congrArg (fun z ↦ (z ⟶ δ₀ y)) hx.symm)
    exact (finCongr (Nat.card_congr ((eq1.trans eq2).trans eq3))).trans
      (equivFinOfFinite (δ₀ x ⟶ δ₀ y)).symm
  let δ : BunchyFactor V ⥤q W := { obj := δ₀, map := fun {x y} g ↦ (hhomEquiv x y ⟨g⟩) g }
  have hδ : δ.IsRightResolver := by
    rw [Prefunctor.isRightResolver_iff]
    refine ⟨fun w ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨I, rfl⟩ := hφ.obj_surjective w; exact ⟨mkB I, rfl⟩
    · rintro ⟨y₁, g₁⟩ ⟨y₂, g₂⟩ hstar
      simp only [Prefunctor.star_apply, Sigma.mk.inj_iff] at hstar
      obtain rfl : y₁ = y₂ := huniq x y₁ y₂ hstar.1 ⟨g₁⟩ ⟨g₂⟩
      congr 1; exact (hhomEquiv x y₁ ⟨g₁⟩).injective (eq_of_heq hstar.2)
    · rintro ⟨w, f⟩
      have hx : δ₀ x = φ.obj x.out :=
        (congrArg δ₀ (Quotient.out_eq (x : Quotient B)).symm).trans (hδ₀_mk x.out)
      obtain ⟨⟨J, e⟩, hstar⟩ := (hφ.star_bijective x.out).2 ⟨w, f.cast hx rfl⟩
      rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at hstar
      let y : BunchyFactor V := mkB J
      have hne : Nonempty (x ⟶ y) :=
        ⟨⟨0, Nat.card_pos_iff.mpr ⟨⟨⟨J, e⟩, rfl⟩, inferInstance⟩⟩⟩
      have hyw : δ₀ y = w := (hδ₀_mk J).trans hstar.1
      refine ⟨⟨y, (hhomEquiv x y hne).symm (f.cast rfl hyw.symm)⟩, ?_⟩
      simp only [Prefunctor.star_apply, Sigma.mk.inj_iff]
      exact ⟨hyw, (heq_of_eq ((hhomEquiv x y hne).apply_symm_apply _)).trans
        (Quiver.Hom.cast_heq rfl hyw.symm f)⟩
  let π := bunchyFactorPrefunctor V
  have hπ_hom : ∀ {I J : V}, (I ⟶ J) → (mkB I ⟶ mkB J) := fun {I J} e ↦
    (π.map e).cast (bunchyFactorPrefunctor_obj V I) (bunchyFactorPrefunctor_obj V J)
  let ψ : V ⥤q BunchyFactor V :=
    { obj := mkB, map := fun {I J} e ↦ (hhomEquiv (mkB I) (mkB J) ⟨hπ_hom e⟩).symm (φ.map e) }
  have hcomp : ψ ⋙q δ = φ := Prefunctor.ext (fun _ ↦ rfl) fun {I J} e ↦
    (hhomEquiv (mkB I) (mkB J) ⟨hπ_hom e⟩).apply_symm_apply (φ.map e)
  have hψ : ψ.IsRightResolver := by
    rw [Prefunctor.isRightResolver_iff]
    refine ⟨bunchyFactorMap_surjective V, fun I ↦ ?_⟩
    have hsc : δ.star (ψ.obj I) ∘ ψ.star I = φ.star I := by
      funext ⟨J, e⟩
      simp only [Function.comp_apply, Prefunctor.star_apply]
      exact Sigma.ext rfl (heq_of_eq
        ((hhomEquiv (mkB I) (mkB J) ⟨hπ_hom e⟩).apply_symm_apply (φ.map e)))
    exact (Function.Bijective.of_comp_iff' (hδ.star_bijective (ψ.obj I)) (ψ.star I)).mp
      (hsc ▸ hφ.star_bijective I)
  exact ⟨ψ, δ, hψ, hδ, hcomp⟩

/-- If `V` is already bunchy, then `BunchyFactor V` is canonically quiver-isomorphic to `V`. -/
noncomputable def BunchyFactor.equivSelfOfIsBunchy {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsBunchy V) : Quiver.Equiv (BunchyFactor V) V := by
  have hbot : bunchySetoid V = ⊥ := by
    refine le_antisymm (sInf_le ⟨bot_isRightResolvingCongruence V, ?_⟩) bot_le
    intro I J₁ J₂ ⟨f₁⟩ ⟨f₂⟩ hR
    exact (isBunchy_iff_injOn_followerSet V).mp hV I ((mem_followerSet_iff _ _).mpr ⟨f₁⟩)
      ((mem_followerSet_iff _ _).mpr ⟨f₂⟩) ((minimalResolvingMap_eq_iff V J₁ J₂).mpr hR)
  have hiso : (bunchyFactorPrefunctor V).IsIso := by
    refine (bunchyFactorPrefunctor_isRightResolver V).isIso_of_obj_bijective ⟨?_, ?_⟩
    · intro I₁ I₂ h
      rwa [bunchyFactorPrefunctor_obj, bunchyFactorPrefunctor_obj, bunchyFactorMap_eq_iff,
        hbot] at h
    · intro x
      obtain ⟨I, rfl⟩ := bunchyFactorMap_surjective V x
      exact ⟨I, bunchyFactorPrefunctor_obj V I⟩
  exact hiso.equiv.symm

/-- Canonical quiver isomorphism `BunchyFactor V ≃q BunchyFactor W` induced by a right resolver
`φ : V ⥤q W` whenever `BunchyFactor V` also factors through `W`. -/
noncomputable def BunchyFactor.equivOfFactor {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hBW : IsRightResolvingFactor (BunchyFactor V) W) :
    Quiver.Equiv (BunchyFactor V) (BunchyFactor W) := by
  have hex₁ : ∃ δ : BunchyFactor V ⥤q BunchyFactor W, δ.IsRightResolver := by
    obtain ⟨_, δ₁, _, hδ₁, _⟩ := (BunchyFactor.isBunchy W).factor_through_bunchyFactor
      (hφ.comp (bunchyFactorPrefunctor_isRightResolver W))
    exact ⟨δ₁, hδ₁⟩
  have hex₂ : ∃ δ : BunchyFactor W ⥤q BunchyFactor V, δ.IsRightResolver := by
    obtain ⟨γ, hγ⟩ := (isRightResolvingFactor_iff _ _).mp hBW
    obtain ⟨_, δ₂, _, hδ₂, _⟩ := (BunchyFactor.isBunchy V).factor_through_bunchyFactor hγ
    exact ⟨δ₂, hδ₂⟩
  exact (hex₁.choose_spec.isIso_of_isRightResolver hex₂.choose_spec).equiv

/-- Canonical quiver isomorphism `BunchyFactor V ≃q BunchyFactor W` induced by a quiver
isomorphism `e : Quiver.Equiv V W`. -/
noncomputable def BunchyFactor.equivOfEquiv {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (e : Quiver.Equiv V W) :
    Quiver.Equiv (BunchyFactor V) (BunchyFactor W) :=
  BunchyFactor.equivOfFactor e.toPrefunctor_isIso.isRightResolver
    ((isRightResolvingFactor_bunchyFactor V).trans e.symm.isRightResolvingFactor)

/-- **MacDonald's Theorem (1) (Existence and universality of `B(V)`)**: `BunchyFactor V` is a
bunchy right-resolving factor of `V` lying above every finite bunchy right-resolving factor of `V`
under `≤_R`, uniquely up to quiver isomorphism. -/
theorem exists_unique_bunchyFactor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsBunchy (BunchyFactor V) ∧
      IsRightResolvingFactor (BunchyFactor V) V ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsBunchy W → IsRightResolvingFactor W V → IsRightResolvingFactor W (BunchyFactor V)) ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsBunchy W → IsRightResolvingFactor W V →
        (∀ {U : Type 0} [Quiver.{0} U] [Finite U] [∀ a b : U, Finite (a ⟶ b)],
          IsBunchy U → IsRightResolvingFactor U V → IsRightResolvingFactor U W) →
        Nonempty (Quiver.Equiv W (BunchyFactor V))) := by
  refine ⟨BunchyFactor.isBunchy V, isRightResolvingFactor_bunchyFactor V, ?_, ?_⟩
  · intro W _ _ _ hBW hWV
    obtain ⟨φ, hφ⟩ := (isRightResolvingFactor_iff W V).mp hWV
    obtain ⟨_, δ, _, hδ, _⟩ := hBW.factor_through_bunchyFactor hφ
    exact (isRightResolvingFactor_iff W (BunchyFactor V)).mpr ⟨δ, hδ⟩
  · intro W _ _ _ hBW hWV hmax
    obtain ⟨φ, hφ⟩ := (isRightResolvingFactor_iff W V).mp hWV
    obtain ⟨_, δ, _, hδ, _⟩ := hBW.factor_through_bunchyFactor hφ
    have hWB : IsRightResolvingFactor W (BunchyFactor V) :=
      (isRightResolvingFactor_iff W (BunchyFactor V)).mpr ⟨δ, hδ⟩
    obtain ⟨B₀, _, _, _, ⟨eB⟩⟩ := exists_equiv_typeZero (BunchyFactor V)
    have hBW' : IsRightResolvingFactor (BunchyFactor V) W :=
      (IsRightResolvingFactor.congr_left eB).mpr (hmax ((eB.isBunchy_iff).mp
        (BunchyFactor.isBunchy V))
        ((IsRightResolvingFactor.congr_left eB).mp (isRightResolvingFactor_bunchyFactor V)))
    obtain ⟨e⟩ := hWB.antisymm hBW'; exact ⟨e.symm⟩

private def pushSetoid {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) (S : Setoid V) : Setoid W :=
  Relation.EqvGen.setoid fun x₁ x₂ ↦ ∃ I₁ I₂ : V, φ.obj I₁ = x₁ ∧ φ.obj I₂ = x₂ ∧ S.r I₁ I₂

private lemma pushSetoid_rel_of_rel {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) {S : Setoid V} {I₁ I₂ : V} (h : S.r I₁ I₂) :
    (pushSetoid φ S).r (φ.obj I₁) (φ.obj I₂) :=
  Relation.EqvGen.rel _ _ ⟨I₁, I₂, rfl, rfl, h⟩

private lemma natCard_sigma_eq_of_natCard_eq {ι : Type*} [Finite ι]
    {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Finite (β i)]
    (h : ∀ i, Nat.card (α i) = Nat.card (β i)) :
    Nat.card (Σ i, α i) = Nat.card (Σ i, β i) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i ↦ Fintype.ofFinite (α i)
  let _ := fun i ↦ Fintype.ofFinite (β i)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [← Nat.card_eq_fintype_card] using h i

private noncomputable def starFiberSigmaEquiv {V : Type u} [Quiver.{v} V] {S : Setoid V}
    {β : Type*} (q : Quotient S → β) (I : V) (D : β) :
    {e : Star I // q (Quotient.mk S e.1) = D} ≃
      Σ B : {B : Quotient S // q B = D}, {e : Star I // Quotient.mk S e.1 = B.val} where
  toFun e := ⟨⟨Quotient.mk S e.val.1, e.property⟩, ⟨e.val, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, he⟩⟩; cases he; rfl

private lemma natCard_star_fiber_eq_of_comp {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} {β : Type*} (q : Quotient S → β) {I J : V}
    (h : ∀ B : Quotient S,
      Nat.card {e : Star I // Quotient.mk S e.1 = B} =
        Nat.card {e : Star J // Quotient.mk S e.1 = B}) (D : β) :
    Nat.card {e : Star I // q (Quotient.mk S e.1) = D} =
      Nat.card {e : Star J // q (Quotient.mk S e.1) = D} := by
  have _ : Finite (Quotient S) := Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective
  rw [Nat.card_congr (starFiberSigmaEquiv q I D), Nat.card_congr (starFiberSigmaEquiv q J D)]
  exact natCard_sigma_eq_of_natCard_eq fun B ↦ h B.val

private lemma pushSetoid_isRightResolvingCongruence {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W}
    (hφ : φ.IsRightResolver) {S : Setoid V} (hS : IsRightResolvingCongruence V S) :
    IsRightResolvingCongruence W (pushSetoid φ S) := by
  rw [isRightResolvingCongruence_iff]
  intro x₁ x₂ hx C
  let R := pushSetoid φ S
  let q : Quotient S → Quotient R :=
    Quotient.lift (fun I ↦ Quotient.mk R (φ.obj I)) fun _ _ h ↦
      Quotient.sound (pushSetoid_rel_of_rel φ h)
  have hq : ∀ I : V, q (Quotient.mk S I) = Quotient.mk R (φ.obj I) := fun _ ↦ rfl
  change Relation.EqvGen _ x₁ x₂ at hx
  induction hx using Relation.EqvGen.rec generalizing C with
  | rel x y hxy =>
      obtain ⟨I, J, rfl, rfl, hSIJ⟩ := hxy
      let eI : Star I ≃ Star (φ.obj I) := _root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)
      let eJ : Star J ≃ Star (φ.obj J) := _root_.Equiv.ofBijective (φ.star J) (hφ.star_bijective J)
      have eqI : {e : Star I // q (Quotient.mk S e.1) = C} ≃
          {f : Star (φ.obj I) // Quotient.mk R f.1 = C} :=
        _root_.Equiv.subtypeEquiv eI fun e ↦ by
          change q (Quotient.mk S e.1) = C ↔ Quotient.mk R (φ.obj e.1) = C; rw [hq]
      have eqJ : {e : Star J // q (Quotient.mk S e.1) = C} ≃
          {f : Star (φ.obj J) // Quotient.mk R f.1 = C} :=
        _root_.Equiv.subtypeEquiv eJ fun e ↦ by
          change q (Quotient.mk S e.1) = C ↔ Quotient.mk R (φ.obj e.1) = C; rw [hq]
      rw [← Nat.card_congr eqI, ← Nat.card_congr eqJ]
      exact natCard_star_fiber_eq_of_comp q ((isRightResolvingCongruence_iff V S).mp hS hSIJ) C
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih C).symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact (ih₁ C).trans (ih₂ C)

private lemma path_comp_heq {W : Type*} [Quiver W] {a b b' c c' : W}
    (hb : b = b') (hc : c = c') {s₁ : Path a b} {s₁' : Path a b'}
    {s₂ : Path b c} {s₂' : Path b' c'} (h1 : HEq s₁ s₁') (h2 : HEq s₂ s₂') :
    HEq (s₁.comp s₂) (s₁'.comp s₂') := by
  subst hb hc; cases eq_of_heq h1; cases eq_of_heq h2; rfl

private lemma mapPath_cast_right_heq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) {a b₁ b₂ : V} (hb : b₁ = b₂) (p : Path a b₁) :
    HEq (φ.mapPath (p.cast rfl hb)) (φ.mapPath p) := by
  subst hb; rfl

private lemma path_vertices_cast {W : Type*} [Quiver W] {a₁ a₂ b₁ b₂ : W}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Path a₁ b₁) : (p.cast ha hb).vertices = p.vertices := by
  subst ha hb; rfl

private lemma path_vertices_of_heq {W : Type*} [Quiver W] {a₁ a₂ b₁ b₂ : W}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {p₁ : Path a₁ b₁} {p₂ : Path a₂ b₂} (hp : HEq p₁ p₂) :
    p₁.vertices = p₂.vertices := by
  subst ha hb; cases eq_of_heq hp; rfl

private lemma liftEnd_eq_of_isBunchy_of_hom {B : Type u} [Quiver.{v} B] [Finite B]
    [∀ a b : B, Finite (a ⟶ b)] (hB : IsBunchy B) {K : Type u₁} [Quiver.{v₁} K]
    {ρ : B ⥤q K} (hρ : ρ.IsRightResolver) (x : B) {y : K} (g₁ g₂ : ρ.obj x ⟶ y) :
    Prefunctor.liftEnd hρ x g₁.toPath = Prefunctor.liftEnd hρ x g₂.toPath := by
  let s₁ := (_root_.Equiv.ofBijective (ρ.star x) (hρ.star_bijective x)).symm ⟨y, g₁⟩
  let s₂ := (_root_.Equiv.ofBijective (ρ.star x) (hρ.star_bijective x)).symm ⟨y, g₂⟩
  have hs₁ : ρ.star x s₁ = ⟨y, g₁⟩ :=
    (_root_.Equiv.ofBijective (ρ.star x) (hρ.star_bijective x)).apply_symm_apply ⟨y, g₁⟩
  have hs₂ : ρ.star x s₂ = ⟨y, g₂⟩ :=
    (_root_.Equiv.ofBijective (ρ.star x) (hρ.star_bijective x)).apply_symm_apply ⟨y, g₂⟩
  have hR : (maxRightResolvingSetoid B).r s₁.1 s₂.1 :=
    le_maxRightResolvingSetoid (ker_obj_isRightResolvingCongruence hρ)
      ((congrArg Sigma.fst hs₁).trans (congrArg Sigma.fst hs₂).symm)
  rw [Prefunctor.liftEnd_hom hρ x g₁, Prefunctor.liftEnd_hom hρ x g₂]
  exact (isBunchy_iff_injOn_followerSet B).mp hB x
    ((mem_followerSet_iff x s₁.1).mpr ⟨s₁.2⟩)
    ((mem_followerSet_iff x s₂.1).mpr ⟨s₂.2⟩)
    ((minimalResolvingMap_eq_iff B s₁.1 s₂.1).mpr hR)

private lemma liftEnd_eq_of_vertices_eq_of_isBunchy {B : Type u} [Quiver.{v} B] [Finite B]
    [∀ a b : B, Finite (a ⟶ b)] (hB : IsBunchy B) {K : Type u₁} [Quiver.{v₁} K]
    {ρ : B ⥤q K} (hρ : ρ.IsRightResolver) (x : B) {y₁ y₂ : K}
    (w₁ : Path (ρ.obj x) y₁) (w₂ : Path (ρ.obj x) y₂)
    (hvert : w₁.vertices = w₂.vertices) :
    Prefunctor.liftEnd hρ x w₁ = Prefunctor.liftEnd hρ x w₂ := by
  induction w₁ generalizing y₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons _ _ =>
          exfalso
          have hlen := congrArg List.length hvert
          simp only [Path.vertices_length, Path.length_nil, Path.length_cons] at hlen; omega
  | @cons b₁ c₁ p₁ _ ih =>
      cases w₂ with
      | nil =>
          exfalso
          have hlen := congrArg List.length hvert
          simp only [Path.vertices_length, Path.length_cons, Path.length_nil] at hlen; omega
      | @cons b₂ _ p₂ e₂ =>
          simp only [Path.vertices_cons, List.concat_eq_append] at hvert
          obtain ⟨hvp, hvc⟩ := List.append_inj' hvert rfl
          have hcy : c₁ = y₂ := List.singleton_inj.mp hvc
          subst hcy
          have hb : b₁ = b₂ := by
            have hlast : p₁.vertices.getLast p₁.vertices_ne_nil =
                p₂.vertices.getLast p₂.vertices_ne_nil := by simp only [hvp]
            rwa [Path.vertices_getLast p₁, Path.vertices_getLast p₂] at hlast
          subst hb
          have hp := ih p₂ hvp
          rw [Prefunctor.liftEnd_cons, Prefunctor.liftEnd_cons]
          have hcast : ∀ {a₁ a₂ : B} (ha : a₁ = a₂) {z : K} (g : ρ.obj a₁ ⟶ z),
              Prefunctor.liftEnd hρ a₁ g.toPath =
                Prefunctor.liftEnd hρ a₂ (g.cast (congrArg ρ.obj ha) rfl).toPath := by
            rintro _ _ rfl _ _; rfl
          rw [hcast hp.symm (e₂.cast (Prefunctor.obj_liftEnd hρ x p₂).symm rfl)]
          exact liftEnd_eq_of_isBunchy_of_hom hB hρ (Prefunctor.liftEnd hρ x p₁) _ _

private lemma stabilityRel_of_isBunchy_of_ker_le {B : Type u} [Quiver.{v} B] [Finite B]
    [∀ a b : B, Finite (a ⟶ b)] (hB : IsBunchy B)
    {H : Type u₁} [Quiver.{v₁} H] {δ : B ⥤q H} (hδ : δ.IsRightResolver)
    (hsδ : Prefunctor.IsSynchronizing hδ)
    {K : Type u₂} [Quiver.{v₂} K] {ρ : B ⥤q K} (hρ : ρ.IsRightResolver)
    (hle : Setoid.ker δ.obj ≤ Setoid.ker ρ.obj)
    {x₁ x₂ : B} (hobj : δ.obj x₁ = δ.obj x₂) :
    Prefunctor.StabilityRel hρ x₁ x₂ := by
  have hρobj : ρ.obj x₁ = ρ.obj x₂ := hle hobj
  refine (Prefunctor.stabilityRel_iff hρ x₁ x₂).mpr ⟨hρobj, fun {y} u ↦ ?_⟩
  let lp₁ := Prefunctor.liftPath hρ x₁ u
  let z₁ := lp₁.1
  let p₁ : Path x₁ z₁ := lp₁.2
  have hz₁ : ρ.obj z₁ = y := by
    change ρ.obj (Prefunctor.liftPath hρ x₁ u).1 = y
    rw [← Prefunctor.liftEnd_def hρ x₁ u]; exact Prefunctor.obj_liftEnd hρ x₁ u
  let u₁ : Path (δ.obj x₁) (δ.obj z₁) := δ.mapPath p₁
  have hs_rel := (Prefunctor.isSynchronizing_iff hδ).mp hsδ x₁ x₂ hobj
  obtain ⟨w, v₁, hv₁⟩ := ((Prefunctor.stabilityRel_iff hδ x₁ x₂).mp hs_rel).2 u₁
  let lq₁ := Prefunctor.liftPath hδ z₁ v₁
  let m := lq₁.1
  let q₁ : Path z₁ m := lq₁.2
  have hmw : δ.obj m = w := by
    change δ.obj (Prefunctor.liftPath hδ z₁ v₁).1 = w
    rw [← Prefunctor.liftEnd_def hδ z₁ v₁]; exact Prefunctor.obj_liftEnd hδ z₁ v₁
  have hmq_heq : HEq (δ.mapPath q₁) v₁ :=
    (Path.cast_eq_iff_heq rfl hmw _ _).mp (Prefunctor.mapPath_liftPath hδ z₁ v₁)
  have hmpq : (δ.mapPath (p₁.comp q₁)).cast rfl hmw = u₁.comp v₁ := by
    rw [Prefunctor.mapPath_comp, Path.cast_eq_iff_heq]
    exact path_comp_heq rfl hmw (HEq.refl u₁) hmq_heq
  have hm_eq₁ : Prefunctor.liftEnd hδ x₁ (u₁.comp v₁) = m :=
    Prefunctor.liftEnd_eq_of_mapPath hδ hmw hmpq
  let lr₂ := Prefunctor.liftPath hδ x₂ ((u₁.cast hobj rfl).comp v₁)
  have hm_eq₂ : lr₂.1 = m :=
    (Prefunctor.liftEnd_def hδ x₂ _).symm.trans (hv₁.symm.trans hm_eq₁)
  let r₂' : Path x₂ m := lr₂.2.cast rfl hm_eq₂
  let v : Path y (ρ.obj m) := (ρ.mapPath q₁).cast hz₁ rfl
  refine ⟨ρ.obj m, v, ?_⟩
  have hleft : Prefunctor.liftEnd hρ x₁ (u.comp v) = m := by
    refine Prefunctor.liftEnd_eq_of_mapPath hρ (p := p₁.comp q₁) rfl ?_
    rw [Prefunctor.mapPath_comp, Path.cast_eq_iff_heq]
    exact path_comp_heq hz₁ rfl
      ((Path.cast_eq_iff_heq rfl hz₁ _ _).mp (Prefunctor.mapPath_liftPath hρ x₁ u))
      (Path.cast_heq hz₁ rfl _).symm
  have hright : Prefunctor.liftEnd hρ x₂ ((u.cast hρobj rfl).comp v) = m := by
    have hlr₂_w : δ.obj lr₂.1 = w := by
      change δ.obj (Prefunctor.liftPath hδ x₂ _).1 = w
      rw [← Prefunctor.liftEnd_def]; exact Prefunctor.obj_liftEnd hδ x₂ _
    have hr_heq : HEq (δ.mapPath r₂') ((u₁.cast hobj rfl).comp v₁) :=
      (mapPath_cast_right_heq δ hm_eq₂ lr₂.2).trans
        ((Path.cast_eq_iff_heq rfl hlr₂_w _ _).mp
          (Prefunctor.mapPath_liftPath hδ x₂ ((u₁.cast hobj rfl).comp v₁)))
    have hvert_δ : (δ.mapPath (p₁.comp q₁)).vertices = (δ.mapPath r₂').vertices := by
      have hpq_v := path_vertices_of_heq rfl hmw ((Path.cast_eq_iff_heq rfl hmw _ _).mp hmpq)
      rw [hpq_v, Path.vertices_comp, ← path_vertices_cast hobj rfl u₁, ← Path.vertices_comp]
      exact (path_vertices_of_heq rfl hmw hr_heq).symm
    rw [Prefunctor.vertices_mapPath, Prefunctor.vertices_mapPath] at hvert_δ
    have hvert_ρ : (p₁.comp q₁).vertices.map ρ.obj = r₂'.vertices.map ρ.obj := by
      refine List.ext_getElem
        (by simpa only [List.length_map] using congrArg List.length hvert_δ) fun i hi₁ hi₂ ↦ ?_
      have hget := (List.ext_getElem_iff.mp hvert_δ).2 i (by simpa using hi₁) (by simpa using hi₂)
      simp only [List.getElem_map] at hget ⊢; exact hle hget
    have hu_heq : HEq (ρ.mapPath (p₁.comp q₁)) (u.comp v) := by
      rw [Prefunctor.mapPath_comp]
      exact path_comp_heq hz₁ rfl
        ((Path.cast_eq_iff_heq rfl hz₁ _ _).mp (Prefunctor.mapPath_liftPath hρ x₁ u))
        (Path.cast_heq hz₁ rfl _).symm
    have hvert_K : ((u.cast hρobj rfl).comp v).vertices = (ρ.mapPath r₂').vertices := by
      rw [Path.vertices_comp, path_vertices_cast hρobj rfl u, ← Path.vertices_comp,
        ← path_vertices_of_heq rfl rfl hu_heq, Prefunctor.vertices_mapPath,
        Prefunctor.vertices_mapPath, hvert_ρ]
    exact (liftEnd_eq_of_vertices_eq_of_isBunchy hB hρ x₂ _ _ hvert_K).trans
      (Prefunctor.liftEnd_mapPath hρ r₂')
  exact hleft.trans hright.symm

private lemma sup_isRightResolvingCongruence {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S₁ S₂ : Setoid V}
    (hS₁ : IsRightResolvingCongruence V S₁) (hS₂ : IsRightResolvingCongruence V S₂) :
    IsRightResolvingCongruence V (S₁ ⊔ S₂) := by
  rw [← sSup_pair]
  refine sSup_isRightResolvingCongruence {S₁, S₂} fun T hT ↦ ?_
  rcases hT with rfl | rfl <;> assumption

private lemma factor_through_sup_quotient {B : Type u} [Quiver.{v} B] [Finite B]
    [∀ a b : B, Finite (a ⟶ b)] (hB : IsBunchy B)
    {H₁ : Type u₁} [Quiver.{v₁} H₁] [Finite H₁] [∀ a b : H₁, Finite (a ⟶ b)]
    {δ₁ : B ⥤q H₁} (hδ₁ : δ₁.IsRightResolver) (hsδ₁ : Prefunctor.IsSynchronizing hδ₁)
    {H₂ : Type u₂} [Quiver.{v₂} H₂] {δ₂ : B ⥤q H₂} (hδ₂ : δ₂.IsRightResolver)
    (hsδ₂ : Prefunctor.IsSynchronizing hδ₂) :
    IsSynchronizingFactor (CongruenceQuotient B (Setoid.ker δ₁.obj ⊔ Setoid.ker δ₂.obj)) H₁ := by
  let S : Setoid B := Setoid.ker δ₁.obj ⊔ Setoid.ker δ₂.obj
  have hS : IsRightResolvingCongruence B S :=
    sup_isRightResolvingCongruence (ker_obj_isRightResolvingCongruence hδ₁)
      (ker_obj_isRightResolvingCongruence hδ₂)
  let H₃ := CongruenceQuotient B S
  have hK₁ : Setoid.ker δ₁.obj ≤ S := le_sup_left
  have hK₂ : Setoid.ker δ₂.obj ≤ S := le_sup_right
  let R₁ := pushSetoid δ₁ S
  have hR₁ : IsRightResolvingCongruence H₁ R₁ := pushSetoid_isRightResolvingCongruence hδ₁ hS
  have hR₁_rel : ∀ {h₁ h₂ : H₁} {x₁ x₂ : B},
      δ₁.obj x₁ = h₁ → δ₁.obj x₂ = h₂ → R₁.r h₁ h₂ → S.r x₁ x₂ := by
    intro h₁ h₂ x₁ x₂ hx₁ hx₂ hr
    change Relation.EqvGen _ h₁ h₂ at hr
    induction hr using Relation.EqvGen.rec generalizing x₁ x₂ with
    | rel a b hab =>
        obtain ⟨a₁, a₂, ha₁, ha₂, hSa⟩ := hab
        exact S.trans' (hK₁ (hx₁.trans ha₁.symm)) (S.trans' hSa (hK₁ (ha₂.trans hx₂.symm)))
    | refl _ => exact hK₁ (hx₁.trans hx₂.symm)
    | symm _ _ _ ih => exact S.symm' (ih hx₂ hx₁)
    | trans _ _ _ _ _ ih₁ ih₂ =>
        rename_i _ b _ _ _
        obtain ⟨xmid, hxmid⟩ := hδ₁.obj_surjective b
        exact S.trans' (ih₁ hx₁ hxmid) (ih₂ hxmid hx₂)
  let qFun : CongruenceQuotient H₁ R₁ → H₃ :=
    Quotient.lift (fun h ↦ Quotient.mk S (hδ₁.obj_surjective h).choose) fun h₁ h₂ hr ↦
      Quotient.sound (hR₁_rel (hδ₁.obj_surjective h₁).choose_spec
        (hδ₁.obj_surjective h₂).choose_spec hr)
  have hq_mk : ∀ x : B, qFun (Quotient.mk R₁ (δ₁.obj x)) = Quotient.mk S x := fun x ↦
    Quotient.sound (hK₁ (hδ₁.obj_surjective (δ₁.obj x)).choose_spec)
  have hq_inj : Function.Injective qFun := by
    intro a b hab
    obtain ⟨h₁, rfl⟩ := Quotient.exists_rep (a : Quotient R₁)
    obtain ⟨h₂, rfl⟩ := Quotient.exists_rep (b : Quotient R₁)
    obtain ⟨x₁, rfl⟩ := hδ₁.obj_surjective h₁; obtain ⟨x₂, rfl⟩ := hδ₁.obj_surjective h₂
    rw [hq_mk x₁, hq_mk x₂] at hab
    exact Quotient.sound (pushSetoid_rel_of_rel δ₁ (Quotient.exact (s := S) hab))
  have hq_surj : Function.Surjective qFun := fun y ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep (y : Quotient S)
    exact ⟨Quotient.mk R₁ (δ₁.obj x), hq_mk x⟩
  let qEquiv : CongruenceQuotient H₁ R₁ ≃ H₃ := _root_.Equiv.ofBijective qFun ⟨hq_inj, hq_surj⟩
  have hcard : ∀ a b : CongruenceQuotient H₁ R₁,
      Nat.card {f : Star a.out // Quotient.mk R₁ f.1 = b} =
        Nat.card {e : Star (qEquiv a).out // Quotient.mk S e.1 = qEquiv b} := by
    intro a b
    obtain ⟨x, hx⟩ := hδ₁.obj_surjective a.out
    have ha : (Quotient.mk R₁ (δ₁.obj x) : CongruenceQuotient H₁ R₁) = a :=
      hx ▸ Quotient.out_eq (a : Quotient R₁)
    have hSx : S.r x (qEquiv a).out := Quotient.exact (s := S) <|
      ((hq_mk x).symm.trans (congrArg qFun ha)).trans (Quotient.out_eq (qEquiv a : Quotient S)).symm
    have h1 := (isRightResolvingCongruence_iff B S).mp hS hSx (qEquiv b)
    let eStar : Star x ≃ Star (δ₁.obj x) :=
      _root_.Equiv.ofBijective (δ₁.star x) (hδ₁.star_bijective x)
    have h2 : {e : Star x // Quotient.mk S e.1 = qEquiv b} ≃
        {f : Star (δ₁.obj x) // Quotient.mk R₁ f.1 = b} :=
      _root_.Equiv.subtypeEquiv eStar fun e ↦ by
        change Quotient.mk S e.1 = qEquiv b ↔ Quotient.mk R₁ (δ₁.obj e.1) = b
        have hq_eq : qEquiv (Quotient.mk R₁ (δ₁.obj e.1)) = Quotient.mk S e.1 := hq_mk e.1
        rw [← hq_eq]; exact qEquiv.injective.eq_iff
    have h3 : {f : Star (δ₁.obj x) // Quotient.mk R₁ f.1 = b} ≃
        {f : Star a.out // Quotient.mk R₁ f.1 = b} :=
      Equiv.cast (congrArg (fun z ↦ {f : Star z // Quotient.mk R₁ f.1 = b}) hx)
    exact (Nat.card_congr (h2.trans h3)).symm.trans h1
  let iso : Quiver.Equiv (CongruenceQuotient H₁ R₁) H₃ :=
    { objEquiv := qEquiv, homEquiv := fun {a b} ↦ finCongr (hcard a b) }
  let γ₁ : H₁ ⥤q H₃ := congruenceQuotientMap hR₁ ⋙q iso.toPrefunctor
  have hγ₁ : γ₁.IsRightResolver :=
    (congruenceQuotientMap_isRightResolver hR₁).comp iso.toPrefunctor_isIso.isRightResolver
  let ρ₁ : B ⥤q H₃ := δ₁ ⋙q γ₁
  have hρ₁ : ρ₁.IsRightResolver := hδ₁.comp hγ₁
  have hρ₁_obj : ρ₁.obj = Quotient.mk S := funext fun x ↦ by
    change qEquiv ((congruenceQuotientMap hR₁).obj (δ₁.obj x)) = Quotient.mk S x
    rw [congruenceQuotientMap_obj]; exact hq_mk x
  have hK₁' : Setoid.ker δ₁.obj ≤ Setoid.ker ρ₁.obj := fun a b h ↦ by
    rw [Setoid.ker_def, hρ₁_obj]; exact Quotient.sound (s := S) (hK₁ h)
  have hK₂' : Setoid.ker δ₂.obj ≤ Setoid.ker ρ₁.obj := fun a b h ↦ by
    rw [Setoid.ker_def, hρ₁_obj]; exact Quotient.sound (s := S) (hK₂ h)
  have hsρ₁ : Prefunctor.IsSynchronizing hρ₁ := by
    rw [Prefunctor.isSynchronizing_iff]
    intro x₁ x₂ hobj
    have hS12 : (Setoid.ker δ₁.obj ⊔ Setoid.ker δ₂.obj).r x₁ x₂ :=
      Quotient.exact (s := S) (hρ₁_obj ▸ hobj : Quotient.mk S x₁ = Quotient.mk S x₂)
    rw [Setoid.sup_eq_eqvGen] at hS12
    change Relation.EqvGen _ x₁ x₂ at hS12; clear hobj
    induction hS12 using Relation.EqvGen.rec with
    | rel a b hab =>
        rcases hab with hab | hab
        · exact stabilityRel_of_isBunchy_of_ker_le hB hδ₁ hsδ₁ hρ₁ hK₁' hab
        · exact stabilityRel_of_isBunchy_of_ker_le hB hδ₂ hsδ₂ hρ₁ hK₂' hab
    | refl _ => exact Prefunctor.StabilityRel.refl hρ₁ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (isSynchronizingFactor_iff H₃ H₁).mpr
    ⟨γ₁, hγ₁, ((Prefunctor.isSynchronizing_comp_iff hδ₁ hγ₁).mp hsρ₁).2⟩

/-- **MacDonald's Theorem (3) (Uniqueness of minimal synchronizing bunchy factors)**: any two
`≤_S`-minimal synchronizing bunchy factors `H₁` and `H₂` of a finite quiver `V` are
quiver-isomorphic. -/
theorem unique_minimal_sync_bunchy_factor
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {H₁ : Type u₁} [Quiver.{v₁} H₁] [Finite H₁] [∀ a b : H₁, Finite (a ⟶ b)]
    {H₂ : Type u₂} [Quiver.{v₂} H₂] [Finite H₂] [∀ a b : H₂, Finite (a ⟶ b)]
    (hS₁ : IsSynchronizingFactor H₁ V) (hB₁ : IsBunchy H₁)
    (hmin₁ : ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      IsBunchy W → IsSynchronizingFactor W V → IsSynchronizingFactor W H₁ →
        Nonempty (Quiver.Equiv W H₁))
    (hS₂ : IsSynchronizingFactor H₂ V) (hB₂ : IsBunchy H₂)
    (hmin₂ : ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      IsBunchy W → IsSynchronizingFactor W V → IsSynchronizingFactor W H₂ →
        Nonempty (Quiver.Equiv W H₂)) :
    Nonempty (Quiver.Equiv H₁ H₂) := by
  obtain ⟨φ₁, hφ₁, hsφ₁⟩ := (isSynchronizingFactor_iff H₁ V).mp hS₁
  obtain ⟨φ₂, hφ₂, hsφ₂⟩ := (isSynchronizingFactor_iff H₂ V).mp hS₂
  obtain ⟨ψ₁, δ₁, hψ₁, hδ₁, hcomp₁⟩ := hB₁.factor_through_bunchyFactor hφ₁
  obtain ⟨ψ₂, δ₂, hψ₂, hδ₂, hcomp₂⟩ := hB₂.factor_through_bunchyFactor hφ₂
  have hsδ₁ := ((Prefunctor.isSynchronizing_comp_iff hψ₁ hδ₁).mp (hcomp₁ ▸ hsφ₁)).2
  have hsδ₂ := ((Prefunctor.isSynchronizing_comp_iff hψ₂ hδ₂).mp (hcomp₂ ▸ hsφ₂)).2
  let S : Setoid (BunchyFactor V) := Setoid.ker δ₁.obj ⊔ Setoid.ker δ₂.obj
  have hS := sup_isRightResolvingCongruence (ker_obj_isRightResolvingCongruence hδ₁)
    (ker_obj_isRightResolvingCongruence hδ₂)
  let H₃ := CongruenceQuotient (BunchyFactor V) S
  have hB₃ : IsBunchy H₃ :=
    (BunchyFactor.isBunchy V).isBunchy_of_factor (congruenceQuotientMap_isRightResolver hS)
  have hS₃₁ : IsSynchronizingFactor H₃ H₁ :=
    factor_through_sup_quotient (BunchyFactor.isBunchy V) hδ₁ hsδ₁ hδ₂ hsδ₂
  have hS₃₂ : IsSynchronizingFactor H₃ H₂ := by
    have haux := factor_through_sup_quotient (BunchyFactor.isBunchy V) hδ₂ hsδ₂ hδ₁ hsδ₁
    rwa [sup_comm] at haux
  obtain ⟨H₀, _, _, _, ⟨e₀⟩⟩ := exists_equiv_typeZero H₃
  have hB₀ : IsBunchy H₀ := (e₀.isBunchy_iff).mp hB₃
  have hS₀₁ : IsSynchronizingFactor H₀ H₁ := (IsSynchronizingFactor.congr_left e₀).mp hS₃₁
  have hS₀₂ : IsSynchronizingFactor H₀ H₂ := (IsSynchronizingFactor.congr_left e₀).mp hS₃₂
  obtain ⟨e₁⟩ := hmin₁ H₀ hB₀ (hS₀₁.trans hS₁) hS₀₁
  obtain ⟨e₂⟩ := hmin₂ H₀ hB₀ (hS₀₁.trans hS₁) hS₀₂
  exact ⟨e₁.symm.trans e₂⟩

private lemma exists_star_of_path_pos {V : Type u} [Quiver.{v} V] :
    ∀ {a b : V} (p : Path a b), 0 < p.length → Nonempty (Star a)
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .cons p e, _ => by
      cases p with
      | nil => exact ⟨⟨_, e⟩⟩
      | cons p' e' => exact exists_star_of_path_pos (p'.cons e') (Nat.succ_pos _)

private lemma path_end_eq_iterate_of_unique_follower {B : Type u} [Quiver.{v} B]
    (f : B → B) (hf : ∀ x y : B, Nonempty (x ⟶ y) → y = f x) :
    ∀ {a b : B} (p : Path a b), b = f^[p.length] a
  | _, _, .nil => rfl
  | a, c, .cons (b := b) p e => by
      rw [Path.length_cons]
      calc c = f b := hf b c ⟨e⟩
        _ = f (f^[p.length] a) := congrArg f (path_end_eq_iterate_of_unique_follower f hf p)
        _ = f^[p.length + 1] a := (Function.iterate_succ_apply' f p.length a).symm

private lemma iterate_mul_eq_self {α : Type*} (f : α → α) {x : α} {d : ℕ} (hd : f^[d] x = x) :
    ∀ q : ℕ, f^[d * q] x = x
  | 0 => rfl
  | q + 1 => by
      calc f^[d * (q + 1)] x = f^[d * q + d] x := by rw [Nat.mul_succ]
        _ = f^[d * q] (f^[d] x) := Function.iterate_add_apply f (d * q) d x
        _ = f^[d * q] x := by rw [hd]
        _ = x := iterate_mul_eq_self f hd q

/-- Every strongly connected, aperiodic, finite quiver with constant out-degree `k` has
`BunchyFactor V` quiver-isomorphic to the single-vertex `k`-loop bouquet `SingleObj (Fin k)`. -/
theorem bunchyFactor_equiv_singleObj_of_isAperiodic
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (haper : IsAperiodic V) {k : ℕ}
    (hdeg : HasConstantOutDegree V k) :
    Nonempty (Quiver.Equiv (BunchyFactor V) (SingleObj (Fin k))) := by
  classical
  let B := BunchyFactor V
  let π := bunchyFactorPrefunctor V
  have hπ := bunchyFactorPrefunctor_isRightResolver V
  have hB_sc : IsStronglyConnected B := BunchyFactor.isStronglyConnected hV
  have hB_aper : IsAperiodic B := Prefunctor.isAperiodic_codomain π haper
  have hB_deg : HasConstantOutDegree B k := (hπ.hasConstantOutDegree_iff k).mp hdeg
  have hB_bun : IsBunchy B := BunchyFactor.isBunchy V
  obtain ⟨m₀, hm₀⟩ := hB_aper.cycleLengths_nonempty
  obtain ⟨hm₀_pos, i₀, c₀, hc₀⟩ := (mem_cycleLengths_iff B m₀).mp hm₀
  obtain ⟨eMB⟩ := MinimalResolvingFactor.equivSingleObjOfConstantOutDegree ⟨i₀⟩ hB_deg
  have hsubM : Subsingleton (MinimalResolvingFactor B) :=
    ⟨fun x y ↦ eMB.objEquiv.injective
      ((SingleObj.ext : eMB.objEquiv x = SingleObj.star (Fin k)).trans
        (SingleObj.ext : eMB.objEquiv y = SingleObj.star (Fin k)).symm)⟩
  have hsubF : ∀ x : B, (followerSet x).Subsingleton := fun x y₁ hy₁ y₂ hy₂ ↦
    (isBunchy_iff_injOn_followerSet B).mp hB_bun x hy₁ hy₂ (Subsingleton.elim _ _)
  have hk_pos : 0 < k := by
    obtain ⟨s₀⟩ := exists_star_of_path_pos c₀ (hc₀.symm ▸ hm₀_pos)
    rw [← (hasConstantOutDegree_iff B k).mp hB_deg i₀]
    exact Nat.card_pos_iff.mpr ⟨⟨s₀⟩, inferInstance⟩
  have hexF : ∀ x : B, ∃ y : B, Nonempty (x ⟶ y) := fun x ↦ by
    have hpos : 0 < Nat.card (Star x) := ((hasConstantOutDegree_iff B k).mp hB_deg x) ▸ hk_pos
    obtain ⟨⟨y, e⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨y, ⟨e⟩⟩
  let f : B → B := fun x ↦ (hexF x).choose
  have hf_uniq : ∀ x y : B, Nonempty (x ⟶ y) → y = f x := fun x y hxy ↦
    hsubF x ((mem_followerSet_iff x y).mpr hxy)
      ((mem_followerSet_iff x (f x)).mpr (hexF x).choose_spec)
  have hit_cyc : ∀ m ∈ cycleLengths B, f^[m] i₀ = i₀ := fun m hm ↦ by
    obtain ⟨_, i, c, rfl⟩ := (mem_cycleLengths_iff B m).mp hm
    have hc : f^[c.length] i = i := (path_end_eq_iterate_of_unique_follower f hf_uniq c).symm
    obtain ⟨p⟩ := hB_sc i i₀
    rw [path_end_eq_iterate_of_unique_follower f hf_uniq p, ← Function.iterate_add_apply,
      Nat.add_comm, Function.iterate_add_apply, hc]
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ f^[d] i₀ = i₀
  have hexP : ∃ d, P d :=
    ⟨m₀, hm₀_pos, hit_cyc m₀ ((mem_cycleLengths_iff B m₀).mpr ⟨hm₀_pos, i₀, c₀, hc₀⟩)⟩
  let d := Nat.find hexP
  have hd_spec : P d := Nat.find_spec hexP
  have hd_dvd : ∀ m ∈ cycleLengths B, d ∣ m := fun m hm ↦ by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hmod
    have hhit := hit_cyc m hm
    rw [← Nat.div_add_mod m d, Nat.add_comm (d * (m / d)) (m % d),
      Function.iterate_add_apply, iterate_mul_eq_self f hd_spec.2 (m / d)] at hhit
    exact Nat.find_min hexP (Nat.mod_lt m hd_spec.1) ⟨Nat.pos_of_ne_zero hmod, hhit⟩
  have hd1 : d = 1 :=
    Nat.eq_one_of_dvd_one ((isAperiodic_iff B).mp hB_aper ▸ dvd_period_iff.mpr hd_dvd)
  have hf_fix : f i₀ = i₀ := by simpa [hd1] using hd_spec.2
  have hsubB : Subsingleton B := ⟨fun x y ↦ by
    obtain ⟨px⟩ := hB_sc i₀ x; obtain ⟨py⟩ := hB_sc i₀ y
    have hfx : ∀ n : ℕ, f^[n] i₀ = i₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hf_fix]
    rw [path_end_eq_iterate_of_unique_follower f hf_uniq px,
      path_end_eq_iterate_of_unique_follower f hf_uniq py, hfx px.length, hfx py.length]⟩
  have hhom : ∀ x y : B, (x ⟶ y) ≃ (SingleObj.star (Fin k) ⟶ SingleObj.star (Fin k)) := fun x y ↦ by
    have hstar : (x ⟶ y) ≃ Star x :=
      { toFun := fun g ↦ ⟨y, g⟩
        invFun := fun s ↦ s.2.cast rfl (Subsingleton.elim s.1 y)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨z, g⟩ ↦ by obtain rfl : z = y := Subsingleton.elim z y; rfl }
    have hcard : Nat.card (x ⟶ y) = k :=
      (Nat.card_congr hstar).trans ((hasConstantOutDegree_iff B k).mp hB_deg x)
    exact ((equivFinOfFinite (x ⟶ y)).trans (finCongr hcard)).trans
      (SingleObj.toHom (α := Fin k)).symm
  let eqObj : B ≃ SingleObj (Fin k) :=
    { toFun := fun _ ↦ SingleObj.star (Fin k), invFun := fun _ ↦ i₀
      left_inv := fun x ↦ Subsingleton.elim i₀ x
      right_inv := fun y ↦ (SingleObj.ext : y = SingleObj.star (Fin k)).symm }
  exact ⟨{ objEquiv := eqObj
           homEquiv := fun {x y} ↦ (hhom x y).trans
             (Equiv.cast (congrArg (fun z ↦ (SingleObj.star (Fin k) ⟶ z)) SingleObj.ext)) }⟩

end BunchyCongruence

section Conjectures

/-- A finite quiver `O` is a *minimal synchronizing factor* of `V` if `IsSynchronizingFactor O V`
and every finite synchronizing factor `W` of both `V` and `O` is quiver-isomorphic to `O`. -/
def IsMinimalSyncFactor (O : Type u₁) [Quiver.{v₁} O] (V : Type u) [Quiver.{v} V] : Prop :=
  IsSynchronizingFactor O V ∧
    ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      IsSynchronizingFactor W V → IsSynchronizingFactor W O → Nonempty (Quiver.Equiv W O)

lemma isMinimalSyncFactor_def (O : Type u₁) [Quiver.{v₁} O] (V : Type u) [Quiver.{v} V] :
    IsMinimalSyncFactor O V = (IsSynchronizingFactor O V ∧
      ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsSynchronizingFactor W V → IsSynchronizingFactor W O → Nonempty (Quiver.Equiv W O)) :=
  by rfl

theorem isMinimalSyncFactor_iff (O : Type u₁) [Quiver.{v₁} O] (V : Type u) [Quiver.{v} V] :
    IsMinimalSyncFactor O V ↔ IsSynchronizingFactor O V ∧
      ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsSynchronizingFactor W V → IsSynchronizingFactor W O → Nonempty (Quiver.Equiv W O) :=
  Iff.rfl

theorem IsMinimalSyncFactor.equiv_of_isSynchronizingFactor
    {O : Type u₁} [Quiver.{v₁} O] {V : Type u} [Quiver.{v} V] (hO : IsMinimalSyncFactor O V)
    {W : Type u₂} [Quiver.{v₂} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (hWV : IsSynchronizingFactor W V) (hWO : IsSynchronizingFactor W O) :
    Nonempty (Quiver.Equiv W O) := by
  obtain ⟨W₀, _, _, _, ⟨e⟩⟩ := exists_equiv_typeZero W
  obtain ⟨e'⟩ := hO.2 W₀
    ((IsSynchronizingFactor.congr_left e).mp hWV) ((IsSynchronizingFactor.congr_left e).mp hWO)
  exact ⟨e.trans e'⟩

theorem IsMinimalSyncFactor.of_le_universal
    {O : Type u₁} [Quiver.{v₁} O] {V : Type u} [Quiver.{v} V] (hOV : IsSynchronizingFactor O V)
    (hmin : ∀ (W : Type u₂) [Quiver.{v₂} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      IsSynchronizingFactor W V → IsSynchronizingFactor W O → Nonempty (Quiver.Equiv W O)) :
    IsMinimalSyncFactor O V := by
  refine ⟨hOV, fun W _ _ _ hWV hWO ↦ ?_⟩
  obtain ⟨W', _, _, _, ⟨e⟩⟩ := exists_equiv_of_lift.{u₂, v₂} W
  obtain ⟨e'⟩ := hmin W'
    ((IsSynchronizingFactor.congr_left e).mp hWV) ((IsSynchronizingFactor.congr_left e).mp hWO)
  exact ⟨e.trans e'⟩

/-- Every finite synchronizing factor `W` of `V` lies above a `≤_S`-minimal synchronizing factor
`O : Type 0` of `V`. -/
theorem exists_minimalSyncFactor_le
    {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] (hWV : IsSynchronizingFactor W V) :
    ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
      IsMinimalSyncFactor O V ∧ IsSynchronizingFactor O W := by
  classical
  let N : Set ℕ :=
    {n : ℕ | ∃ (U : Type 0) (_ : Quiver.{0} U) (_ : Finite U) (_ : ∀ a b : U, Finite (a ⟶ b)),
      IsSynchronizingFactor U V ∧ IsSynchronizingFactor U W ∧ Nat.card U = n}
  have hN : N.Nonempty := by
    obtain ⟨W₀, instQ, instF, instFH, ⟨e⟩⟩ := exists_equiv_typeZero W
    exact ⟨Nat.card W₀, W₀, instQ, instF, instFH,
      (IsSynchronizingFactor.congr_left e).mp hWV, e.isSynchronizingFactor, rfl⟩
  obtain ⟨O, instQ, instF, instFH, hOV, hOW, hOcard⟩ := Nat.sInf_mem hN
  refine ⟨O, instQ, instF, instFH, ⟨hOV, fun U instQU instFU instFHU hUV hUO ↦ ?_⟩, hOW⟩
  have hle : Nat.card O ≤ Nat.card U :=
    hOcard ▸ Nat.sInf_le ⟨U, instQU, instFU, instFHU, hUV, hUO.trans hOW, rfl⟩
  obtain ⟨φ, hφ, _⟩ := (isSynchronizingFactor_iff U O).mp hUO
  exact ⟨(hφ.isIso_of_obj_bijective (hφ.obj_surjective.bijective_of_nat_card_le hle)).equiv.symm⟩

/-- **O'Brien–Gormley (`OG`) Conjecture**: every finite strongly connected quiver `V` admits a
unique minimal synchronizing factor up to quiver isomorphism. -/
def OGConjecture : Prop :=
  ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)], IsStronglyConnected V →
    ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
      IsMinimalSyncFactor O V ∧
        ∀ (O' : Type 0) [Quiver.{0} O'] [Finite O'] [∀ a b : O', Finite (a ⟶ b)],
          IsMinimalSyncFactor O' V → Nonempty (Quiver.Equiv O' O)

lemma ogConjecture_def : OGConjecture.{u, v} =
    ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)], IsStronglyConnected V →
      ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
        IsMinimalSyncFactor O V ∧
          ∀ (O' : Type 0) [Quiver.{0} O'] [Finite O'] [∀ a b : O', Finite (a ⟶ b)],
            IsMinimalSyncFactor O' V → Nonempty (Quiver.Equiv O' O) := by rfl

/-- `OGConjecture.{u, v}` is equivalent to the existence, for every finite strongly connected
quiver `V`, of a `≤_S`-least synchronizing factor `O` lying below all finite synchronizing factors
`W : Type u₁` of `V`. -/
theorem ogConjecture_iff_exists_least :
    OGConjecture.{u, v} ↔
      ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)],
        IsStronglyConnected V →
          ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
            IsSynchronizingFactor O V ∧
              ∀ (W : Type u₁) [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
                IsSynchronizingFactor W V → IsSynchronizingFactor O W := by
  constructor
  · intro hOG V _ _ _ hV
    obtain ⟨O, instQ, instF, instFH, hOmin, hOuniq⟩ := hOG V hV
    refine ⟨O, instQ, instF, instFH, hOmin.1, fun W _ _ _ hWV ↦ ?_⟩
    obtain ⟨O', _, _, _, hO'min, hO'W⟩ := exists_minimalSyncFactor_le hWV
    obtain ⟨e⟩ := hOuniq O' hO'min
    exact (IsSynchronizingFactor.congr_left e).mp hO'W
  · intro hleast V _ _ _ hV
    obtain ⟨O, instQ, instF, instFH, hOV, hOleast⟩ := hleast V hV
    refine ⟨O, instQ, instF, instFH, ⟨hOV, fun W _ _ _ hWV hWO ↦ ?_⟩, fun O' _ _ _ hO'min ↦ ?_⟩
    · obtain ⟨W', _, _, _, ⟨e⟩⟩ := exists_equiv_of_lift.{u₁, v₁} W
      have hOW := (IsSynchronizingFactor.congr_right e).mpr
        (hOleast W' ((IsSynchronizingFactor.congr_left e).mp hWV))
      obtain ⟨e'⟩ := hWO.antisymm hOW; exact ⟨e'.symm⟩
    · obtain ⟨O'', _, _, _, ⟨e⟩⟩ := exists_equiv_of_lift.{u₁, v₁} O'
      have hOO' := (IsSynchronizingFactor.congr_right e).mpr
        (hOleast O'' ((IsSynchronizingFactor.congr_left e).mp hO'min.1))
      obtain ⟨e'⟩ := hO'min.2 O hOV hOO'; exact ⟨e'.symm⟩

/-- **Bunchy Factor Conjecture (existential form)**: every finite strongly connected quiver `V`
admits a bunchy synchronizing factor `B : Type 0`. -/
def BunchyFactorConjecture₀ : Prop :=
  ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)], IsStronglyConnected V →
    ∃ (B : Type 0) (_ : Quiver.{0} B) (_ : Finite B) (_ : ∀ a b : B, Finite (a ⟶ b)),
      IsBunchy B ∧ IsSynchronizingFactor B V

lemma bunchyFactorConjecture₀_def : BunchyFactorConjecture₀.{u, v} =
    ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)], IsStronglyConnected V →
      ∃ (B : Type 0) (_ : Quiver.{0} B) (_ : Finite B) (_ : ∀ a b : B, Finite (a ⟶ b)),
        IsBunchy B ∧ IsSynchronizingFactor B V := by rfl

/-- **Bunchy Factor Conjecture (canonical `B(V)` form)**: for every finite strongly connected
quiver `V`, MacDonald's maximal right-resolving bunchy factor `BunchyFactor V` is a synchronizing
factor of `V`. -/
def BunchyFactorConjecture : Prop :=
  ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)],
    IsStronglyConnected V → IsSynchronizingFactor (BunchyFactor V) V

lemma bunchyFactorConjecture_def : BunchyFactorConjecture.{u, v} =
    ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)],
      IsStronglyConnected V → IsSynchronizingFactor (BunchyFactor V) V := by rfl

theorem bunchyFactorConjecture₀_iff_bunchyFactorConjecture :
    BunchyFactorConjecture₀.{u, v} ↔ BunchyFactorConjecture.{u, v} := by
  constructor
  · intro h0 V _ _ _ hV
    obtain ⟨B, _, _, _, hB, hBV⟩ := h0 V hV
    obtain ⟨φ, hφ, hsφ⟩ := (isSynchronizingFactor_iff B V).mp hBV
    obtain ⟨ψ, δ, hψ, hδ, hcomp⟩ := hB.factor_through_bunchyFactor hφ
    exact (isSynchronizingFactor_iff (BunchyFactor V) V).mpr
      ⟨ψ, hψ, ((Prefunctor.isSynchronizing_comp_iff hψ hδ).mp (hcomp ▸ hsφ)).1⟩
  · intro h V _ _ _ hV
    obtain ⟨B₀, instQ, instF, instFH, ⟨e⟩⟩ := exists_equiv_typeZero (BunchyFactor V)
    exact ⟨B₀, instQ, instF, instFH, (e.isBunchy_iff).mp (BunchyFactor.isBunchy V),
      (IsSynchronizingFactor.congr_left e).mp (h V hV)⟩

private theorem bunchyFactorConjecture₀_zero_of_bunchyFactorConjecture
    (hBFC : BunchyFactorConjecture.{u, v}) : BunchyFactorConjecture₀.{0, 0} := by
  intro W _ _ _ hW
  obtain ⟨W', _, _, _, ⟨eW⟩⟩ := exists_equiv_of_lift.{u, v} W
  have hBW' := hBFC W' ((eW.isStronglyConnected_iff).mp hW)
  obtain ⟨B₀, instQ, instF, instFH, ⟨eB⟩⟩ := exists_equiv_typeZero (BunchyFactor W')
  exact ⟨B₀, instQ, instF, instFH, (eB.isBunchy_iff).mp (BunchyFactor.isBunchy W'),
    (IsSynchronizingFactor.congr_right eW.symm).mp ((IsSynchronizingFactor.congr_left eB).mp hBW')⟩

/-- The Bunchy Factor Conjecture implies the O'Brien–Gormley (`OG`) Conjecture in every
universe pair `(u, v)`. -/
theorem bunchyFactorConjecture_imp_ogConjecture :
    BunchyFactorConjecture.{u, v} → OGConjecture.{u, v} := by
  intro hBFC V _ _ _ hV
  have hBFC₀ := bunchyFactorConjecture₀_zero_of_bunchyFactorConjecture hBFC
  obtain ⟨B₀, _, _, _, ⟨eB⟩⟩ := exists_equiv_typeZero (BunchyFactor V)
  obtain ⟨O, instQO, instFO, instFHO, hOmin, _⟩ :=
    exists_minimalSyncFactor_le ((IsSynchronizingFactor.congr_left eB).mp (hBFC V hV))
  have isBunchy_of_min :
      ∀ (M : Type 0) [Quiver.{0} M] [Finite M] [∀ a b : M, Finite (a ⟶ b)],
        IsMinimalSyncFactor M V → IsBunchy M := fun M _ _ _ hMmin ↦ by
    obtain ⟨φ, hφ, _⟩ := (isSynchronizingFactor_iff M V).mp hMmin.1
    obtain ⟨BM, _, _, _, hBM_bun, hBM_sync⟩ := hBFC₀ M (hφ.isStronglyConnected hV)
    obtain ⟨eM⟩ := hMmin.2 BM (hBM_sync.trans hMmin.1) hBM_sync
    exact (eM.isBunchy_iff).mp hBM_bun
  refine ⟨O, instQO, instFO, instFHO, hOmin, fun O' _ _ _ hO'min ↦ ?_⟩
  exact unique_minimal_sync_bunchy_factor hO'min.1 (isBunchy_of_min O' hO'min)
    (fun W _ _ _ _ hWV hWO' ↦ hO'min.2 W hWV hWO') hOmin.1 (isBunchy_of_min O hOmin)
    (fun W _ _ _ _ hWV hWO ↦ hOmin.2 W hWV hWO)

end Conjectures

end Quiver
