/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.DenseAtomic
public import Mathlib.Data.Fintype.Order

/-!
# Supremum Grothendieck Topologies on Frames and Dense-to-Sup Sheaf Equivalence

Given any frame `H : Type u` (`[Order.Frame H]`) viewed as a preorder category, this module
constructs the **supremum (canonical join) Grothendieck topology** `supTopology H`, in which a
sieve `S : Sieve h` covers `h : H` iff `sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} = h`, and
establishes its order-theoretic, consistency, and sheaf-equivalence API unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Supremum Grothendieck topology on frames**: membership characterizations via `sSup`,
   indexed `iSup`, `Sieve.ofArrows`, and `Sieve.generate`, together with the failure of consistency
   (`¬ (supTopology H).IsConsistent`) since `⊥ : Sieve ⊥` covers `⊥ : H`.
2. **Dense-to-sup sheaf equivalence for complete Boolean algebras**: for any
   `[CompleteBooleanAlgebra B]`, the full and faithful inclusion
   `CategoryTheory.subtypeNeBotInclusion B : {b : B // b ≠ ⊥} ⥤ B` is
   `supTopology B`-cover-dense, exhibits `({b : B // b ≠ ⊥}, dense)` as a dense subsite of
   `(B, supTopology B)`, identifies the induced topology with `dense`, and induces a canonical
   equivalence of sheaf categories `Sheaf dense A ≌ Sheaf (supTopology B) A` (with a `Type w`
   specialization under `UnivLE.{u, w}`).
3. **Concrete `[Nontrivial]` witnesses on `Bool`**: explicit covering, non-consistency, and
   `Type 0`-sheaf equivalence instantiations on `Bool`.

## Main definitions

* `CategoryTheory.GrothendieckTopology.supTopology`: the supremum (canonical join) Grothendieck
  topology on a frame `H`.
* `CategoryTheory.subtypeNeBotInclusion`: canonical full and faithful inclusion
  `{b : B // b ≠ ⊥} ⥤ B` for a Boolean algebra `B`.
* `CategoryTheory.GrothendieckTopology.instIsDenseSubsiteSubtypeNeBotInclusionDenseSup`: dense
  subsite structure exhibiting `({b : B // b ≠ ⊥}, dense)` inside `(B, supTopology B)`.
* `CategoryTheory.GrothendieckTopology.sheafDenseEquivSupTopology`,
  `CategoryTheory.GrothendieckTopology.sheafDenseEquivSupTopologyTypes`,
  `CategoryTheory.GrothendieckTopology.sheafDenseEquivSupTopologyBool`: canonical sheaf category
  equivalences `Sheaf dense A ≌ Sheaf (supTopology B) A` and specializations to `Type w` and
  `Bool`.

## Main results

* `CategoryTheory.GrothendieckTopology.supTopology_def`,
  `CategoryTheory.GrothendieckTopology.mem_supTopology_iff`,
  `CategoryTheory.GrothendieckTopology.mem_supTopology_iff_iSup`,
  `CategoryTheory.GrothendieckTopology.ofArrows_mem_supTopology_iff`,
  `CategoryTheory.GrothendieckTopology.sieve_generate_mem_supTopology_iff`: sieve, indexed-arrow,
  and presieve-generation characterizations of `supTopology H`.
* `CategoryTheory.GrothendieckTopology.bot_mem_supTopology_bot`,
  `CategoryTheory.GrothendieckTopology.not_isConsistent_supTopology`: inconsistency of
  `supTopology H` for every frame `H`.
* `CategoryTheory.subtypeNeBotInclusion_def`, `CategoryTheory.subtypeNeBotInclusion_obj`,
  `CategoryTheory.instFullSubtypeNeBotInclusion`,
  `CategoryTheory.instFaithfulSubtypeNeBotInclusion`,
  `CategoryTheory.isCoverDense_subtypeNeBotInclusion_supTopology`: fullness, faithfulness, and
  `supTopology B`-cover-density of `subtypeNeBotInclusion B`.
* `CategoryTheory.GrothendieckTopology.functorPushforward_subtypeNeBotInclusion_mem_iff`,
  `CategoryTheory.GrothendieckTopology.inducedTopology_subtypeNeBotInclusion_supTopology`,
  `CategoryTheory.GrothendieckTopology.sheafDenseEquivSupTopology_inverse_obj_obj`,
  `CategoryTheory.GrothendieckTopology.sheafDenseEquivSupTopologyTypes_inverse_obj_obj`: pushforward
  characterization of `dense`, identification of the induced topology with `dense`, and inverse
  restriction formulas.
* `CategoryTheory.GrothendieckTopology.mem_supTopology_bool_true_iff`,
  `CategoryTheory.GrothendieckTopology.not_isConsistent_supTopology_bool`: concrete `[Nontrivial]`
  witnesses on `Bool`.

## Implementation notes

* General constructions and theorems are universe-polymorphic over `H : Type u`, `B : Type u`, and
  `A : Type w` with `[Category.{w'} A]`.
* `sheafDenseEquivSupTopology` specializes `Functor.IsDenseSubsite.sheafEquiv` via the cover-dense
  and dense-subsite instances on `subtypeNeBotInclusion B`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Exposés II--III, doi:10.1007/bfb0081551, Zbl 0234.00007.
* [S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*][MM92] (1992), Springer, Appendix, §4, Corollary 3, and Chapters III and VI.
* [P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002),
  Oxford University Press, Vol. 1, Section C2.2.
* Michel Viana Smykalla, Hugo Luiz Mariano, *Relating forcing relations*, arXiv:2605.26896
  (2026) (source licensed under CC BY 4.0).

## Tags

Grothendieck topology, frame, complete Boolean algebra, dense topology, dense subsite,
sheaf equivalence
-/

public section

universe w' w u

namespace CategoryTheory

open Category Opposite

/-! ### 1. Supremum Grothendieck topology on a frame -/

namespace GrothendieckTopology

section Frame

/-- The **supremum (canonical join) Grothendieck topology** on a frame `H` viewed as a preorder
category: a sieve `S : Sieve h` covers `h` iff `sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} = h`.
-/
@[expose]
def supTopology (H : Type u) [Order.Frame H] : GrothendieckTopology H where
  sieves h := {S : Sieve h | sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} = h}
  top_mem' h :=
    le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) (le_sSup ⟨le_rfl, Sieve.top_apply _⟩)
  pullback_stable' {X Y S} f hS := by
    refine le_antisymm (sSup_le fun _ ⟨hw, _⟩ ↦ hw) ?_
    have hX : sSup {z : H | ∃ hz : z ≤ X, S (homOfLE hz)} = X := hS
    calc
      Y = Y ⊓ X := (inf_of_le_left f.le).symm
      _ = Y ⊓ sSup {z : H | ∃ hz : z ≤ X, S (homOfLE hz)} := by rw [hX]
      _ = ⨆ z ∈ {z : H | ∃ hz : z ≤ X, S (homOfLE hz)}, Y ⊓ z := inf_sSup_eq
      _ ≤ sSup {w : H | ∃ hw : w ≤ Y, (S.pullback f) (homOfLE hw)} :=
        iSup₂_le fun _ ⟨_, hSz⟩ ↦
          le_sSup ⟨inf_le_left, S.downward_closed hSz (homOfLE inf_le_right)⟩
  transitive' {X S} hS R hR := by
    refine le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) ?_
    have hSX : sSup {y : H | ∃ hy : y ≤ X, S (homOfLE hy)} = X := hS
    refine le_trans hSX.symm.le (sSup_le fun y ⟨hy, hSy⟩ ↦ ?_)
    have hRy : sSup {z : H | ∃ hz : z ≤ y, (R.pullback (homOfLE hy)) (homOfLE hz)} = y :=
      hR hSy
    exact le_trans hRy.symm.le (sSup_le fun z ⟨hz, hRz⟩ ↦ le_sSup ⟨hz.trans hy, hRz⟩)

/-- Definitional expansion of `GrothendieckTopology.supTopology`. -/
theorem supTopology_def (H : Type u) [Order.Frame H] :
    (supTopology H).sieves =
      fun h : H ↦ {S : Sieve h | sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} = h} :=
  rfl

/-- Membership characterization for the supremum Grothendieck topology on a frame `H`. -/
@[simp, grind =]
theorem mem_supTopology_iff {H : Type u} [Order.Frame H] {h : H} {S : Sieve h} :
    S ∈ supTopology H h ↔ sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} = h :=
  Iff.rfl

/-- Supremum-over-arrows form of `mem_supTopology_iff`. -/
theorem mem_supTopology_iff_iSup {H : Type u} [Order.Frame H] {h : H} {S : Sieve h} :
    S ∈ supTopology H h ↔ (⨆ (y : H) (hy : y ≤ h) (_ : S (homOfLE hy)), y) = h := by
  rw [mem_supTopology_iff]
  have hEq : sSup {y : H | ∃ hy : y ≤ h, S (homOfLE hy)} =
      ⨆ (y : H) (hy : y ≤ h) (_ : S (homOfLE hy)), y := by
    refine le_antisymm (sSup_le fun y ⟨hy, hSy⟩ ↦ ?_) (iSup₂_le fun y hy ↦ iSup_le fun hSy ↦ ?_)
    · exact le_iSup₂_of_le y hy (le_iSup_of_le hSy le_rfl)
    · exact le_sSup ⟨hy, hSy⟩
  rw [hEq]

/-- A sieve generated by an indexed family `(g_i : y_i ⟶ h)_{i : ι}` covers `h` in `supTopology H`
if and only if `⨆ i, y_i = h`. -/
theorem ofArrows_mem_supTopology_iff {H : Type u} [Order.Frame H] {ι : Type*} {h : H} (y : ι → H)
    (g : ∀ i, y i ⟶ h) :
    Sieve.ofArrows y g ∈ supTopology H h ↔ (⨆ i, y i) = h := by
  rw [mem_supTopology_iff]
  have hEq : sSup {z : H | ∃ hz : z ≤ h, Sieve.ofArrows y g (homOfLE hz)} = ⨆ i, y i := by
    refine le_antisymm (sSup_le fun z ⟨_, hSz⟩ ↦ ?_) (iSup_le fun i ↦ ?_)
    · obtain ⟨w, u, b, ⟨i⟩, _⟩ := hSz
      exact (u.le).trans (le_iSup y i)
    · exact le_sSup ⟨(g i).le, Sieve.ofArrows_mk y g i⟩
  rw [hEq]

/-- A sieve generated by a presieve `R : Presieve h` covers `h` in `supTopology H` if and only if
`sSup {y : H | ∃ f : y ⟶ h, R f} = h`. -/
theorem sieve_generate_mem_supTopology_iff {H : Type u} [Order.Frame H] {h : H} (R : Presieve h) :
    Sieve.generate R ∈ supTopology H h ↔ sSup {y : H | ∃ f : y ⟶ h, R f} = h := by
  rw [mem_supTopology_iff]
  have hEq : sSup {y : H | ∃ hy : y ≤ h, Sieve.generate R (homOfLE hy)} =
      sSup {y : H | ∃ f : y ⟶ h, R f} := by
    refine le_antisymm (sSup_le fun z ⟨_, hRz⟩ ↦ ?_) (sSup_le fun y ⟨f, hRf⟩ ↦ ?_)
    · obtain ⟨w, u, f, hRf, _⟩ := hRz
      exact (u.le).trans (le_sSup ⟨f, hRf⟩)
    · exact le_sSup ⟨f.le, Sieve.le_generate R y f hRf⟩
  rw [hEq]

/-- The empty sieve `⊥` covers the bottom element `⊥ : H` in `supTopology H`. -/
theorem bot_mem_supTopology_bot (H : Type u) [Order.Frame H] :
    (⊥ : Sieve (⊥ : H)) ∈ supTopology H ⊥ := by
  rw [mem_supTopology_iff]
  exact le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) bot_le

/-- Because `⊥ : Sieve ⊥` covers `⊥ : H`, the supremum Grothendieck topology on any frame `H` is
never consistent (`¬ (supTopology H).IsConsistent`). -/
theorem not_isConsistent_supTopology (H : Type u) [Order.Frame H] :
    ¬ (supTopology H).IsConsistent :=
  fun h ↦ h.bot_notMem (⊥ : H) (bot_mem_supTopology_bot H)

end Frame

end GrothendieckTopology

/-! ### 2. Dense-to-sup sheaf equivalence for complete Boolean algebras -/

section CompleteBooleanAlgebra

/-- Canonical full and faithful inclusion `{b : B // b ≠ ⊥} ⥤ B` from the nonzero forcing poset of
a Boolean algebra `B` into `B`. -/
@[expose]
def subtypeNeBotInclusion (B : Type u) [BooleanAlgebra B] : {b : B // b ≠ ⊥} ⥤ B :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

/-- Definitional unfolding of `subtypeNeBotInclusion`. -/
theorem subtypeNeBotInclusion_def (B : Type u) [BooleanAlgebra B] :
    subtypeNeBotInclusion B = Monotone.functor (f := Subtype.val) fun _ _ h ↦ h :=
  rfl

/-- Object action of `subtypeNeBotInclusion`. -/
@[simp, grind =]
theorem subtypeNeBotInclusion_obj (B : Type u) [BooleanAlgebra B] (b : {b : B // b ≠ ⊥}) :
    (subtypeNeBotInclusion B).obj b = b.val :=
  rfl

/-- `subtypeNeBotInclusion B` is full because `{b : B // b ≠ ⊥}` carries the induced order. -/
instance instFullSubtypeNeBotInclusion (B : Type u) [BooleanAlgebra B] :
    (subtypeNeBotInclusion B).Full where
  map_surjective h := ⟨homOfLE h.le, rfl⟩

/-- `subtypeNeBotInclusion B` is faithful because preorder categories are thin. -/
instance instFaithfulSubtypeNeBotInclusion (B : Type u) [BooleanAlgebra B] :
    (subtypeNeBotInclusion B).Faithful where

/-- For every complete Boolean algebra `B`, `subtypeNeBotInclusion B : {b : B // b ≠ ⊥} ⥤ B` is
cover-dense for `GrothendieckTopology.supTopology B`: every nonzero `b : B` is in the image, while
`⊥ : B` is covered by the empty sieve. -/
instance isCoverDense_subtypeNeBotInclusion_supTopology (B : Type u) [CompleteBooleanAlgebra B] :
    (subtypeNeBotInclusion B).IsCoverDense (GrothendieckTopology.supTopology B) where
  is_cover b := by
    rw [GrothendieckTopology.mem_supTopology_iff]
    refine le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) ?_
    by_cases hb : b = ⊥
    · subst hb; exact bot_le
    · exact le_sSup ⟨le_rfl, ⟨⟨⟨b, hb⟩, 𝟙 b, 𝟙 b, rfl⟩⟩⟩

namespace GrothendieckTopology

/-- For a complete Boolean algebra `B`, a sieve `S` on a nonzero element `b : {b : B // b ≠ ⊥}` has
pushforward along `subtypeNeBotInclusion B` covering `b.1` in `supTopology B` if and only if `S`
belongs to the double-negation dense topology `dense b`. -/
theorem functorPushforward_subtypeNeBotInclusion_mem_iff {B : Type u} [CompleteBooleanAlgebra B]
    {b : {b : B // b ≠ ⊥}} (S : Sieve b) :
    S.functorPushforward (subtypeNeBotInclusion B) ∈
        supTopology B ((subtypeNeBotInclusion B).obj b) ↔
      S ∈ (dense : GrothendieckTopology {b : B // b ≠ ⊥}) b := by
  rw [mem_supTopology_iff, dense_covering]
  constructor
  · intro hsup q hqb
    have hq_eq : q.val = q.val ⊓ sSup {y : B | ∃ hy : y ≤ (subtypeNeBotInclusion B).obj b,
        S.functorPushforward (subtypeNeBotInclusion B) (homOfLE hy)} := by
      rw [hsup]
      exact (inf_of_le_left (hqb.le : q.val ≤ (subtypeNeBotInclusion B).obj b)).symm
    rw [inf_sSup_eq] at hq_eq
    have hex : ∃ y, ∃ hy : y ≤ (subtypeNeBotInclusion B).obj b,
        ∃ _ : S.functorPushforward (subtypeNeBotInclusion B) (homOfLE hy),
        q.val ⊓ y ≠ ⊥ := by
      by_contra! hall
      have hbot : (⨆ y ∈ {y : B | ∃ hy : y ≤ (subtypeNeBotInclusion B).obj b,
          S.functorPushforward (subtypeNeBotInclusion B) (homOfLE hy)}, q.val ⊓ y) = ⊥ :=
        iSup₂_eq_bot.mpr fun y ⟨hy, hSy⟩ ↦ hall y hy hSy
      exact q.property (hq_eq.trans hbot)
    obtain ⟨y, _, ⟨c, g, f, hSg, _⟩, hne⟩ := hex
    have hqc : q.val ⊓ y ≤ c.val := inf_le_right.trans f.le
    let r : {b : B // b ≠ ⊥} := ⟨q.val ⊓ y, hne⟩
    have hrq : r ≤ q := inf_le_left
    have hrc : r ≤ c := hqc
    refine ⟨r, homOfLE hrq, ?_⟩
    exact Subsingleton.elim (homOfLE hrq ≫ hqb) (homOfLE hrc ≫ g) ▸
      S.downward_closed hSg (homOfLE hrc)
  · intro hdense
    refine le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) ?_
    set x := sSup {y : B | ∃ hy : y ≤ (subtypeNeBotInclusion B).obj b,
      S.functorPushforward (subtypeNeBotInclusion B) (homOfLE hy)}
    by_contra hnot
    have hpne : (subtypeNeBotInclusion B).obj b \ x ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
    let p : {b : B // b ≠ ⊥} := ⟨(subtypeNeBotInclusion B).obj b \ x, hpne⟩
    have hpb : p ≤ b := sdiff_le
    obtain ⟨c, hcp, hSc⟩ := hdense (homOfLE hpb)
    have hcb : c.val ≤ (subtypeNeBotInclusion B).obj b := hcp.le.trans hpb
    have hcx : c.val ≤ x :=
      le_sSup ⟨hcb, ⟨c, homOfLE hcb, 𝟙 ((subtypeNeBotInclusion B).obj c), hSc, rfl⟩⟩
    have hc_sdiff : c.val ≤ (subtypeNeBotInclusion B).obj b \ x := hcp.le
    have hc_compl : c.val ≤ xᶜ := hc_sdiff.trans (sdiff_eq.le.trans inf_le_right)
    exact c.property (le_bot_iff.mp ((le_inf hc_compl hcx).trans_eq (compl_inf_self x)))

/-- For any complete Boolean algebra `B`, `subtypeNeBotInclusion B : {b : B // b ≠ ⊥} ⥤ B` exhibits
`({b : B // b ≠ ⊥}, dense)` as a dense subsite of `(B, supTopology B)`. -/
instance instIsDenseSubsiteSubtypeNeBotInclusionDenseSup (B : Type u) [CompleteBooleanAlgebra B] :
    (subtypeNeBotInclusion B).IsDenseSubsite
      (dense : GrothendieckTopology {b : B // b ≠ ⊥}) (supTopology B) where
  functorPushforward_mem_iff := fun {X} {S} ↦ functorPushforward_subtypeNeBotInclusion_mem_iff S

/-- On `{b : B // b ≠ ⊥}` for a complete Boolean algebra `B`, the topology induced from
`supTopology B` along `subtypeNeBotInclusion B` equals `GrothendieckTopology.dense`. -/
@[simp]
theorem inducedTopology_subtypeNeBotInclusion_supTopology (B : Type u) [CompleteBooleanAlgebra B] :
    (subtypeNeBotInclusion B).inducedTopology (supTopology B) =
      (dense : GrothendieckTopology {b : B // b ≠ ⊥}) := by
  ext b S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  exact functorPushforward_subtypeNeBotInclusion_mem_iff S

/-- For any complete Boolean algebra `B` and category `A` admitting the requisite small limits,
the category of `dense`-sheaves on `B \ {⊥}` is equivalent to the category of
`supTopology B`-sheaves on `B`. -/
@[expose]
noncomputable def sheafDenseEquivSupTopology (B : Type u) [CompleteBooleanAlgebra B]
    (A : Type w) [Category.{w'} A]
    [∀ X : Bᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X (subtypeNeBotInclusion B).op) A] :
    Sheaf (dense : GrothendieckTopology {b : B // b ≠ ⊥}) A ≌ Sheaf (supTopology B) A :=
  Functor.IsDenseSubsite.sheafEquiv
    (dense : GrothendieckTopology {b : B // b ≠ ⊥}) (supTopology B) (subtypeNeBotInclusion B) A

/-- Underlying presheaf formula for the inverse functor of `sheafDenseEquivSupTopology`:
it acts by precomposition along `(subtypeNeBotInclusion B).op`. -/
@[simp]
theorem sheafDenseEquivSupTopology_inverse_obj_obj (B : Type u) [CompleteBooleanAlgebra B]
    (A : Type w) [Category.{w'} A]
    [∀ X : Bᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X (subtypeNeBotInclusion B).op) A]
    (G : Sheaf (supTopology B) A) :
    ((sheafDenseEquivSupTopology B A).inverse.obj G).obj =
      (subtypeNeBotInclusion B).op ⋙ G.obj :=
  rfl

/-- Specialization of `sheafDenseEquivSupTopology` to `Type w`-valued sheaves whenever
`UnivLE.{u, w}` holds (in particular for `Type u`). -/
@[expose]
noncomputable def sheafDenseEquivSupTopologyTypes (B : Type u) [CompleteBooleanAlgebra B]
    [UnivLE.{u, w}] :
    Sheaf (dense : GrothendieckTopology {b : B // b ≠ ⊥}) (Type w) ≌
      Sheaf (supTopology B) (Type w) :=
  sheafDenseEquivSupTopology B (Type w)

/-- Underlying presheaf formula for the inverse functor of `sheafDenseEquivSupTopologyTypes`:
it acts by precomposition along `(subtypeNeBotInclusion B).op`. -/
@[simp]
theorem sheafDenseEquivSupTopologyTypes_inverse_obj_obj (B : Type u) [CompleteBooleanAlgebra B]
    [UnivLE.{u, w}] (G : Sheaf (supTopology B) (Type w)) :
    ((sheafDenseEquivSupTopologyTypes B).inverse.obj G).obj =
      (subtypeNeBotInclusion B).op ⋙ G.obj :=
  rfl

end GrothendieckTopology

end CompleteBooleanAlgebra

/-! ### 3. Concrete `[Nontrivial]` witnesses on `Bool` -/

namespace GrothendieckTopology

/-- On `[Nontrivial] Bool`, a sieve `S` covers `true` in `supTopology Bool` if and only if
`S (𝟙 true)` holds (since `false` joins with nothing else to give `true`). -/
theorem mem_supTopology_bool_true_iff (S : Sieve (true : Bool)) :
    S ∈ supTopology Bool true ↔ S (𝟙 true) := by
  rw [mem_supTopology_iff]
  refine ⟨fun hsup ↦ ?_, fun htop ↦
    le_antisymm (sSup_le fun _ ⟨hy, _⟩ ↦ hy) (le_sSup ⟨le_rfl, htop⟩)⟩
  by_contra hnt
  have hsub : {y : Bool | ∃ hy : y ≤ true, S (homOfLE hy)} ⊆ {false} := by
    intro y ⟨hy, hSy⟩
    cases y
    · rfl
    · exact (hnt hSy).elim
  have hle : sSup {y : Bool | ∃ hy : y ≤ true, S (homOfLE hy)} ≤ false :=
    (sSup_le_sSup hsub).trans_eq sSup_singleton
  rw [hsup] at hle
  exact (by decide : ¬ (true : Bool) ≤ false) hle

/-- Concrete `[Nontrivial]` consistency witness: `supTopology Bool` is not consistent because `⊥`
covers `false = ⊥`. -/
theorem not_isConsistent_supTopology_bool : ¬ (supTopology Bool).IsConsistent :=
  not_isConsistent_supTopology Bool

/-- Concrete `[Nontrivial]` sheaf equivalence on `Bool`:
`Sheaf dense (Type 0) ≌ Sheaf (supTopology Bool) (Type 0)`. -/
@[expose]
noncomputable def sheafDenseEquivSupTopologyBool :
    Sheaf (dense : GrothendieckTopology {b : Bool // b ≠ ⊥}) (Type 0) ≌
      Sheaf (supTopology Bool) (Type 0) :=
  sheafDenseEquivSupTopologyTypes Bool

end GrothendieckTopology

end CategoryTheory
