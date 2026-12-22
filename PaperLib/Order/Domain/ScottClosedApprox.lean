/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.ChainContinuous
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.Constructions

/-!
# Scott-Closed Approximation on Lower-Set Lattices

This module develops Scott-closed approximation relations on complete lattices under standard Lean
axioms — both Erné's all-Scott-closed convention (`Order.ScottClosedBelow`, $\prec_M$) and
Ho–Zhao's nonempty Scott-closed convention (`Order.Beneath`, $\prec_M^+$) — together with the
corresponding continuity notions (`Order.IsScottClosedContinuous`, `Order.IsCContinuous`).

We prove that the two conventions differ only at the bottom pair `(⊥, ⊥)`, so continuity
coincides and interpolation at any nonzero left endpoint is equivalent
(`Order.beneath_iff_scottClosedBelow_or_eq_bot`,
`Order.isCContinuous_iff_isScottClosedContinuous`,
`Order.exists_between_beneath_iff_scottClosedBelow`).
On the lower-set lattice `LowerSet Q` of any preorder `Q`, we establish compactness of finitely
generated lower sets, compact generation (algebraicity), a countable domain basis when `Q` is
countable, the finite-upper-bound characterization of `ScottClosedBelow`, and automatic
Scott-closed continuity and $C$-continuity. Finally, we show that the Cantor open-set lattice
`TopologicalSpace.Opens (ℕ → Bool)` fails both continuity notions.

## Main definitions

- `Order.ScottClosedBelow`, `Order.Beneath`: the Scott-closed approximation relations $\prec_M$
  (all Scott-closed test sets) and $\prec_M^+$ (nonempty Scott-closed test sets) on a complete
  lattice, with unfolding, topological closedness, auxiliary (`le`, `mono`, `trans`), and
  Scott-closed lower-section lemmas.
- `Order.IsScottClosedContinuous`, `Order.IsCContinuous`: continuity classes for
  `ScottClosedBelow` and `Beneath`, with unfolding equivalences.

## Main results

- `Order.beneath_iff_scottClosedBelow_or_eq_bot`:
  `Beneath a b ↔ ScottClosedBelow a b ∨ (a = ⊥ ∧ b = ⊥)`.
- `Order.isCContinuous_iff_isScottClosedContinuous`,
  `Order.exists_between_beneath_iff_scottClosedBelow`: equivalence of $C$-continuity and
  Scott-closed continuity, and equivalence of interpolation at nonzero left endpoints.
- `LowerSet.isCompactElement_lowerClosure_of_finite`, `LowerSet.instIsCompactlyGenerated`,
  `LowerSet.instHasCountableBasis`: compactness of finitely generated lower sets `lowerClosure s`,
  algebraicity of `LowerSet Q`, and countable domain basis when `Q` is countable.
- `PaperLib.LowerSet.scottClosedBelow_iff_forall_finite_bddAbove`: `ScottClosedBelow A E` holds iff
  every finite subset of `A` has an upper bound in `E`.
- `PaperLib.LowerSet.isScottClosedContinuous`, `PaperLib.LowerSet.isCContinuous`: every lower-set
  lattice `LowerSet Q` is Scott-closed continuous and $C$-continuous.
- `Order.not_isScottClosedContinuous_opens_cantor`, `Order.not_isCContinuous_opens_cantor`:
  `[Nontrivial]` counterexample showing that `TopologicalSpace.Opens (ℕ → Bool)` is neither
  Scott-closed continuous nor $C$-continuous.

## References

* [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*][gierz_et_al_1980] (1980), Springer-Verlag,
  DOI `10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`, `MR614752`.
* [G. Grätzer, *Lattice Theory: Foundation*][gratzer2011] (2011), Springer,
  DOI `10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`, `MR2768581`.
* [J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*][goubault_larrecq_2013]
  (2013), Cambridge University Press, DOI `10.1017/cbo9781139524438`.

## Tags

domain theory, Scott-closed approximation, C-continuity, lower sets, algebraic lattice
-/

public section

open Set

namespace Order

section ScottClosedBelow

variable {M : Type*} [CompleteLattice M]

/-- In a complete lattice `M`, `a` is *Scott-closed below* `b` (`a ≺_M b`, Erné's $\mathcal D^\vee$
approximation relation) if every Scott-closed subset `F` of `M` (including `∅`) with `b ≤ sSup F`
contains `a`. -/
@[expose]
def ScottClosedBelow (a b : M) : Prop :=
  ∀ ⦃F : Set M⦄, IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F

/-- Unfolding equation for `Order.ScottClosedBelow`. -/
theorem scottClosedBelow_def (a b : M) :
    ScottClosedBelow a b =
      (∀ ⦃F : Set M⦄, IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F) :=
  rfl

/-- Characterization of `Order.ScottClosedBelow`. -/
@[grind =]
theorem scottClosedBelow_iff {a b : M} :
    ScottClosedBelow a b ↔
      ∀ ⦃F : Set M⦄, IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F :=
  Iff.rfl

/-- Characterization of `Order.ScottClosedBelow` via topological closedness in the Scott
topology. -/
theorem scottClosedBelow_iff_isClosed [TopologicalSpace M] [Topology.IsScott M Set.univ]
    {a b : M} :
    ScottClosedBelow a b ↔ ∀ ⦃F : Set M⦄, IsClosed F → b ≤ sSup F → a ∈ F := by
  simp only [scottClosedBelow_iff, Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed,
    and_imp]

/-- In a complete lattice `M`, `a` is *beneath* `b` (`a ≺_M^+ b`, Ho–Zhao's relation) if every
nonempty Scott-closed subset `F` of `M` with `b ≤ sSup F` contains `a`. -/
@[expose]
def Beneath (a b : M) : Prop :=
  ∀ ⦃F : Set M⦄, F.Nonempty → IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F

/-- Unfolding equation for `Order.Beneath`. -/
theorem beneath_def (a b : M) :
    Beneath a b =
      (∀ ⦃F : Set M⦄, F.Nonempty → IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F) :=
  rfl

/-- Characterization of `Order.Beneath`. -/
@[grind =]
theorem beneath_iff {a b : M} :
    Beneath a b ↔
      ∀ ⦃F : Set M⦄, F.Nonempty → IsLowerSet F → DirSupClosed F → b ≤ sSup F → a ∈ F :=
  Iff.rfl

/-- Characterization of `Order.Beneath` via topological closedness in the Scott topology. -/
theorem beneath_iff_isClosed [TopologicalSpace M] [Topology.IsScott M Set.univ] {a b : M} :
    Beneath a b ↔ ∀ ⦃F : Set M⦄, F.Nonempty → IsClosed F → b ≤ sSup F → a ∈ F := by
  simp only [beneath_iff, Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed, and_imp]

/-- `ScottClosedBelow` implies `Beneath`. -/
theorem ScottClosedBelow.beneath {a b : M} (h : ScottClosedBelow a b) : Beneath a b :=
  fun _ _ hlow hdir hle ↦ h hlow hdir hle

/-- `Beneath a b` implies `a ≤ b`. -/
theorem Beneath.le {a b : M} (h : Beneath a b) : a ≤ b :=
  h ⟨b, Set.mem_Iic.mpr le_rfl⟩ (IsLowerSet.Iic b) (DirSupClosed.Iic (a := b))
    (le_sSup (Set.mem_Iic.mpr le_rfl))

/-- `ScottClosedBelow a b` implies `a ≤ b`. -/
theorem ScottClosedBelow.le {a b : M} (h : ScottClosedBelow a b) : a ≤ b :=
  h.beneath.le

/-- `ScottClosedBelow` is antitone on the left and monotone on the right. -/
theorem ScottClosedBelow.mono {a' a b b' : M} (ha : a' ≤ a) (hab : ScottClosedBelow a b)
    (hb : b ≤ b') : ScottClosedBelow a' b' :=
  fun _ hlow hdir hle ↦ hlow ha (hab hlow hdir (hb.trans hle))

/-- `Beneath` is antitone on the left and monotone on the right. -/
theorem Beneath.mono {a' a b b' : M} (ha : a' ≤ a) (hab : Beneath a b) (hb : b ≤ b') :
    Beneath a' b' :=
  fun _ hne hlow hdir hle ↦ hlow ha (hab hne hlow hdir (hb.trans hle))

/-- `ScottClosedBelow` is transitive. -/
theorem ScottClosedBelow.trans {a b c : M} (hab : ScottClosedBelow a b)
    (hbc : ScottClosedBelow b c) : ScottClosedBelow a c :=
  hbc.mono hab.le le_rfl

/-- `Beneath` is transitive. -/
theorem Beneath.trans {a b c : M} (hab : Beneath a b) (hbc : Beneath b c) : Beneath a c :=
  hbc.mono hab.le le_rfl

/-- No element is `ScottClosedBelow` the bottom element `⊥`. -/
@[simp]
theorem not_scottClosedBelow_bot (a : M) : ¬ ScottClosedBelow a ⊥ :=
  fun h ↦ h isLowerSet_empty DirSupClosed.empty (by simp)

/-- The bottom element `⊥` is beneath every element `b`. -/
@[simp]
theorem bot_beneath (b : M) : Beneath ⊥ b :=
  fun _ ⟨_, hx⟩ hlow _ _ ↦ hlow bot_le hx

/-- An element is beneath `⊥` if and only if it equals `⊥`. -/
@[simp]
theorem beneath_bot_iff {a : M} : Beneath a ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp h.le, fun h ↦ by subst h; exact bot_beneath ⊥⟩

/-- For `b ≠ ⊥`, `Beneath a b` and `ScottClosedBelow a b` coincide. -/
theorem beneath_iff_scottClosedBelow_of_ne_bot {a b : M} (hb : b ≠ ⊥) :
    Beneath a b ↔ ScottClosedBelow a b := by
  refine ⟨fun h F hlow hdir hle ↦ ?_, ScottClosedBelow.beneath⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact absurd (le_bot_iff.mp (by simpa using hle)) hb
  · exact h hne hlow hdir hle

/-- The nonempty-test relation `Beneath` differs from `ScottClosedBelow` exclusively by the pair
`(⊥, ⊥)`. -/
theorem beneath_iff_scottClosedBelow_or_eq_bot {a b : M} :
    Beneath a b ↔ ScottClosedBelow a b ∨ (a = ⊥ ∧ b = ⊥) := by
  by_cases hb : b = ⊥
  · subst hb
    simp [beneath_bot_iff]
  · simp [beneath_iff_scottClosedBelow_of_ne_bot hb, hb]

/-- The lower section `{a | ScottClosedBelow a b}` is a lower set. -/
theorem isLowerSet_setOf_scottClosedBelow (b : M) : IsLowerSet {a : M | ScottClosedBelow a b} :=
  fun _ _ hle h ↦ h.mono hle le_rfl

/-- The lower section `{a | ScottClosedBelow a b}` is closed under directed suprema. -/
theorem dirSupClosed_setOf_scottClosedBelow (b : M) :
    DirSupClosed {a : M | ScottClosedBelow a b} := by
  intro D hD hne hdir u hu F hlow hdirF hbF
  exact hdirF (fun d hdD ↦ hD hdD hlow hdirF hbF) hne hdir hu

/-- The lower section `{a | Beneath a b}` is a lower set. -/
theorem isLowerSet_setOf_beneath (b : M) : IsLowerSet {a : M | Beneath a b} :=
  fun _ _ hle h ↦ h.mono hle le_rfl

/-- The lower section `{a | Beneath a b}` is closed under directed suprema. -/
theorem dirSupClosed_setOf_beneath (b : M) : DirSupClosed {a : M | Beneath a b} := by
  intro D hD hne hdir u hu F hFne hlow hdirF hbF
  exact hdirF (fun d hdD ↦ hD hdD hFne hlow hdirF hbF) hne hdir hu

end ScottClosedBelow

/-- A complete lattice `M` is *Scott-closed continuous* ($\mathcal D^\vee$-continuous /
$\mathcal D^\vee$-distributive in Erné's sense) if every element equals the join of all elements
`ScottClosedBelow` it. -/
class IsScottClosedContinuous (M : Type*) [CompleteLattice M] : Prop where
  /-- Every element is the supremum of its `ScottClosedBelow` lower section. -/
  sSup_scottClosedBelow : ∀ b : M, sSup {a : M | ScottClosedBelow a b} = b

/-- A complete lattice `M` is *$C$-continuous* (in Ho–Zhao's sense) if every element equals the join
of all elements `Beneath` it. -/
class IsCContinuous (M : Type*) [CompleteLattice M] : Prop where
  /-- Every element is the supremum of its `Beneath` lower section. -/
  sSup_beneath : ∀ b : M, sSup {a : M | Beneath a b} = b

section ScottClosedContinuity

variable {M : Type*} [CompleteLattice M]

/-- Unfolding characterization of `Order.IsScottClosedContinuous`. -/
@[simp, grind =]
theorem isScottClosedContinuous_iff :
    IsScottClosedContinuous M ↔ ∀ b : M, sSup {a : M | ScottClosedBelow a b} = b :=
  ⟨fun h ↦ h.sSup_scottClosedBelow, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Order.IsCContinuous`. -/
@[simp, grind =]
theorem isCContinuous_iff :
    IsCContinuous M ↔ ∀ b : M, sSup {a : M | Beneath a b} = b :=
  ⟨fun h ↦ h.sSup_beneath, fun h ↦ ⟨h⟩⟩

/-- On any complete lattice, Ho–Zhao's $C$-continuity is equivalent to Erné's
`IsScottClosedContinuous`. -/
theorem isCContinuous_iff_isScottClosedContinuous :
    IsCContinuous M ↔ IsScottClosedContinuous M := by
  rw [isCContinuous_iff, isScottClosedContinuous_iff]
  refine forall_congr' fun b ↦ ?_
  by_cases hb : b = ⊥
  · subst hb
    have h1 : {a : M | Beneath a ⊥} = {⊥} := by
      ext a
      simp [beneath_bot_iff]
    have h2 : {a : M | ScottClosedBelow a ⊥} = ∅ := by
      ext a
      simp
    simp only [h1, h2, sSup_singleton, sSup_empty]
  · have heq : {a : M | Beneath a b} = {a : M | ScottClosedBelow a b} := by
      ext a
      exact beneath_iff_scottClosedBelow_of_ne_bot hb
    rw [heq]

/-- For a pair `(a, b)` with nonzero left endpoint `a ≠ ⊥`, interpolation for `Beneath` is
equivalent to interpolation for `ScottClosedBelow`. -/
theorem exists_between_beneath_iff_scottClosedBelow {a b : M} (ha : a ≠ ⊥) :
    (∃ c : M, Beneath a c ∧ Beneath c b) ↔
      ∃ c : M, ScottClosedBelow a c ∧ ScottClosedBelow c b := by
  refine ⟨?_, fun ⟨c, hac, hcb⟩ ↦ ⟨c, hac.beneath, hcb.beneath⟩⟩
  rintro ⟨c, hac, hcb⟩
  have hc : c ≠ ⊥ := fun h ↦ ha (le_bot_iff.mp (h ▸ hac.le))
  have hb : b ≠ ⊥ := fun h ↦ hc (le_bot_iff.mp (h ▸ hcb.le))
  exact ⟨c, (beneath_iff_scottClosedBelow_of_ne_bot hc).mp hac,
    (beneath_iff_scottClosedBelow_of_ne_bot hb).mp hcb⟩

end ScottClosedContinuity

end Order

/-! ### Finite Upper Bounds and Continuity on `LowerSet Q` -/

namespace LowerSet

section AlgebraicAndBasis

variable {Q : Type*} [Preorder Q]

/-- For every finite subset `s : Set Q`, the generated lower set `lowerClosure s : LowerSet Q` is
a compact element of `LowerSet Q`. -/
theorem isCompactElement_lowerClosure_of_finite {s : Set Q} (hs : s.Finite) :
    IsCompactElement (lowerClosure s) := by
  rw [← LowerSet.iSup_Iic s]
  refine IsCompactElement.biSup hs fun y _ ↦ ?_
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro D _ _ hle
  have hy : y ∈ sSup D := hle le_rfl
  rw [LowerSet.mem_sSup_iff] at hy
  obtain ⟨d, hdD, hyd⟩ := hy
  exact ⟨d, hdD, fun z hzy ↦ d.lower hzy hyd⟩

/-- Every lower-set complete lattice `LowerSet Q` is compactly generated (algebraic). -/
instance instIsCompactlyGenerated : IsCompactlyGenerated (LowerSet Q) where
  exists_isLUB E := by
    refine ⟨{K | ∃ q ∈ E, K = LowerSet.Iic q}, ?_, ?_⟩
    · rintro _ ⟨q, _, rfl⟩
      have hEq : LowerSet.Iic q = lowerClosure ({q} : Set Q) := by
        ext x; simp
      rw [hEq]
      exact isCompactElement_lowerClosure_of_finite (Set.finite_singleton q)
    · rw [isLUB_iff_sSup_eq]
      apply le_antisymm
      · exact sSup_le fun _ ⟨q, hqE, hEq⟩ x hx ↦ E.lower (by rw [hEq] at hx; exact hx) hqE
      · intro x hxE
        change x ∈ sSup {K | ∃ q ∈ E, K = LowerSet.Iic q}
        rw [LowerSet.mem_sSup_iff]
        exact ⟨LowerSet.Iic x, ⟨x, hxE, rfl⟩, LowerSet.mem_Iic_iff.mpr le_rfl⟩

/-- When `Q` is countable, `LowerSet Q` has a countable domain basis consisting of all finitely
generated lower sets `lowerClosure (F : Set Q)` (`F : Finset Q`). -/
instance instHasCountableBasis [Countable Q] : Order.HasCountableBasis (LowerSet Q) where
  exists_countable_basis := by
    let B : Set (LowerSet Q) := Set.range (fun F : Finset Q ↦ lowerClosure (F : Set Q))
    refine ⟨B, Set.countable_range _, fun E ↦ ?_⟩
    have hmem0 : (⊥ : LowerSet Q) ∈ B ∩ {X | Order.WayBelow X E} :=
      ⟨⟨∅, by simp⟩, Order.bot_wayBelow E⟩
    refine ⟨⟨⊥, hmem0⟩, ?_, ?_⟩
    · rintro _ ⟨⟨F₁, rfl⟩, hW₁⟩ _ ⟨⟨F₂, rfl⟩, hW₂⟩
      classical
      have hsup : lowerClosure ((F₁ ∪ F₂ : Finset Q) : Set Q) =
          lowerClosure (F₁ : Set Q) ⊔ lowerClosure (F₂ : Set Q) := by
        apply le_antisymm
        · rw [lowerClosure_le]
          intro x hx
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h1 | h2
          · exact Or.inl (subset_lowerClosure h1)
          · exact Or.inr (subset_lowerClosure h2)
        · exact sup_le
            (lowerClosure_mono (Finset.coe_subset.mpr Finset.subset_union_left))
            (lowerClosure_mono (Finset.coe_subset.mpr Finset.subset_union_right))
      refine ⟨lowerClosure ((F₁ ∪ F₂ : Finset Q) : Set Q), ⟨⟨F₁ ∪ F₂, rfl⟩, ?_⟩, ?_, ?_⟩
      · rw [hsup]; exact hW₁.sup_left hW₂
      · rw [hsup]; exact le_sup_left
      · rw [hsup]; exact le_sup_right
    · refine ⟨fun X hX ↦ hX.2.le, fun U hU x hxE ↦ ?_⟩
      have hx_mem : lowerClosure (({x} : Finset Q) : Set Q) ∈
          B ∩ {X | Order.WayBelow X E} := by
        refine ⟨⟨{x}, rfl⟩,
          (isCompactElement_lowerClosure_of_finite ({x} : Finset Q).finite_toSet).wayBelow_of_le
            ?_⟩
        rw [lowerClosure_le]
        simpa using hxE
      exact hU hx_mem (subset_lowerClosure (by simp))

end AlgebraicAndBasis

end LowerSet

namespace PaperLib.LowerSet

section FiniteUpperBounds

variable {Q : Type*} [Preorder Q]

private lemma exists_upperBound_of_finite_directed {α : Type*} [Preorder α]
    {𝒟 : Set α} (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn (· ≤ ·) 𝒟)
    {S : Set α} (hSfin : S.Finite) (hSsub : S ⊆ 𝒟) :
    ∃ D ∈ 𝒟, ∀ s ∈ S, s ≤ D := by
  revert hSsub
  refine Set.Finite.induction_on (motive := fun S _ ↦ S ⊆ 𝒟 → ∃ D ∈ 𝒟, ∀ s ∈ S, s ≤ D) S hSfin
    ?_ ?_
  · intro _
    obtain ⟨D, hD⟩ := h𝒟ne
    exact ⟨D, hD, fun _ hs ↦ False.elim hs⟩
  · intro a S haS _ ih hsub
    obtain ⟨D₁, hD₁, hSD₁⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hsub)
    obtain ⟨D, hD, haD, hD₁D⟩ := h𝒟dir a (hsub (Set.mem_insert _ _)) D₁ hD₁
    refine ⟨D, hD, fun s hs ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hs with rfl | hsS
    · exact haD
    · exact (hSD₁ s hsS).trans hD₁D

/-- On the lower-set lattice `LowerSet Q` of a preorder `Q`, `ScottClosedBelow A E` holds if and
only if every finite subset `F ⊆ A` has a common upper bound `e ∈ E` (note that for `F = ∅`, this
forces `E` to be nonempty). -/
theorem scottClosedBelow_iff_forall_finite_bddAbove {A E : LowerSet Q} :
    Order.ScottClosedBelow A E ↔
      ∀ ⦃F : Set Q⦄, F.Finite → F ⊆ A → ∃ e ∈ E, ∀ q ∈ F, q ≤ e := by
  constructor
  · -- Step 1: test `H_F := {D ≤ E | ¬ F ⊆ D}` against `ScottClosedBelow A E`.
    intro hAE F hFfin hFA
    by_contra hno
    push Not at hno
    let H : Set (LowerSet Q) := {D : LowerSet Q | D ≤ E ∧ ¬ (F ⊆ D)}
    have hHlow : IsLowerSet H :=
      fun _ _ hle ⟨hDE, hnF⟩ ↦ ⟨hle.trans hDE, fun hsub ↦ hnF (hsub.trans hle)⟩
    have hHdir : DirSupClosed H := by
      intro 𝒟 h𝒟 h𝒟ne h𝒟dir U hUlub
      refine ⟨hUlub.2 fun D hD ↦ (h𝒟 hD).1, fun hFU ↦ ?_⟩
      have hUeq : U = sSup 𝒟 := hUlub.sSup_eq.symm
      subst hUeq
      have hch : ∀ q ∈ F, ∃ D ∈ 𝒟, q ∈ D := fun q hq ↦ LowerSet.mem_sSup_iff.mp (hFU hq)
      choose d hd𝒟 hqd using hch
      have himg_sub : Set.range (fun q : F ↦ d q.val q.property) ⊆ 𝒟 := by
        rintro _ ⟨⟨q, hqF⟩, rfl⟩
        exact hd𝒟 q hqF
      have himg_fin : (Set.range (fun q : F ↦ d q.val q.property)).Finite :=
        have := hFfin.to_subtype
        Set.finite_range _
      obtain ⟨D, hD𝒟, hD_ub⟩ :=
        exists_upperBound_of_finite_directed h𝒟ne h𝒟dir himg_fin himg_sub
      have hFD : F ⊆ D := fun q hqF ↦
        (hD_ub _ ⟨⟨q, hqF⟩, rfl⟩) (hqd q hqF)
      exact (h𝒟 hD𝒟).2 hFD
    have hEsup : E ≤ sSup H := by
      intro q hqE
      change q ∈ sSup H
      rw [LowerSet.mem_sSup_iff]
      refine ⟨LowerSet.Iic q, ⟨fun x hx ↦ E.lower hx hqE, fun hFq ↦ ?_⟩,
        LowerSet.mem_Iic_iff.mpr le_rfl⟩
      obtain ⟨x, hxF, hxq⟩ := hno q hqE
      exact hxq (hFq hxF)
    exact (hAE hHlow hHdir hEsup).2 hFA
  · -- Step 2: approximate `A` as the directed join of `lowerClosure F` (`F ⊆ A` finite).
    intro hfin ℋ hℋlow hℋdir hEsup
    have hIic_mem : ∀ q ∈ E, LowerSet.Iic q ∈ ℋ := by
      intro q hqE
      obtain ⟨D, hDℋ, hqD⟩ := LowerSet.mem_sSup_iff.mp (hEsup hqE)
      exact hℋlow (fun _ hx ↦ D.lower hx hqD) hDℋ
    let ℱ : Set (LowerSet Q) :=
      {K : LowerSet Q | ∃ F : Set Q, F.Finite ∧ F ⊆ A ∧ K = lowerClosure F}
    have hℱsub : ℱ ⊆ ℋ := by
      rintro _ ⟨F, hFfin, hFA, rfl⟩
      obtain ⟨qF, hqFE, hqF_ub⟩ := hfin hFfin hFA
      exact hℋlow (lowerClosure_le.mpr fun x hxF ↦ hqF_ub x hxF) (hIic_mem qF hqFE)
    have hℱne : ℱ.Nonempty := ⟨⊥, ∅, Set.finite_empty, Set.empty_subset _, by simp⟩
    have hℱdir : DirectedOn (· ≤ ·) ℱ := by
      rintro _ ⟨F₁, hF₁fin, hF₁A, rfl⟩ _ ⟨F₂, hF₂fin, hF₂A, rfl⟩
      refine ⟨lowerClosure (F₁ ∪ F₂),
        ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, Set.union_subset hF₁A hF₂A, rfl⟩,
        lowerClosure_mono Set.subset_union_left,
        lowerClosure_mono Set.subset_union_right⟩
    have hAlub : IsLUB ℱ A := by
      refine ⟨?_, fun B hB x hxA ↦ ?_⟩
      · rintro _ ⟨F, _, hFA, rfl⟩
        exact lowerClosure_le.mpr hFA
      · exact hB ⟨{x}, Set.finite_singleton x, Set.singleton_subset_iff.mpr hxA, rfl⟩
          (subset_lowerClosure (Set.mem_singleton x))
    exact hℋdir hℱsub hℱne hℱdir hAlub

end FiniteUpperBounds

/-- Every lower-set complete lattice `LowerSet Q` is Scott-closed continuous. -/
theorem isScottClosedContinuous (Q : Type*) [Preorder Q] :
    Order.IsScottClosedContinuous (LowerSet Q) where
  sSup_scottClosedBelow E := by
    apply le_antisymm
    · exact sSup_le fun A hAE ↦ hAE.le
    · intro q hqE
      change q ∈ sSup {a : LowerSet Q | Order.ScottClosedBelow a E}
      rw [LowerSet.mem_sSup_iff]
      refine ⟨LowerSet.Iic q, ?_, LowerSet.mem_Iic_iff.mpr le_rfl⟩
      rw [Set.mem_ofPred_eq, scottClosedBelow_iff_forall_finite_bddAbove]
      intro F _ hFq
      exact ⟨q, hqE, fun x hxF ↦ hFq hxF⟩

/-- Every lower-set complete lattice `LowerSet Q` is $C$-continuous. -/
theorem isCContinuous (Q : Type*) [Preorder Q] :
    Order.IsCContinuous (LowerSet Q) :=
  let _ := isScottClosedContinuous Q
  Order.isCContinuous_iff_isScottClosedContinuous.mpr inferInstance

/-- Canonical `Order.IsScottClosedContinuous` instance on `LowerSet Q`. -/
instance instIsScottClosedContinuous {Q : Type*} [Preorder Q] :
    Order.IsScottClosedContinuous (LowerSet Q) :=
  isScottClosedContinuous Q

/-- Canonical `Order.IsCContinuous` instance on `LowerSet Q`. -/
instance instIsCContinuous {Q : Type*} [Preorder Q] :
    Order.IsCContinuous (LowerSet Q) :=
  isCContinuous Q

end PaperLib.LowerSet

/-! ### `[Nontrivial]` Witnesses for `IsScottClosedContinuous` and `IsCContinuous` -/

namespace Order

private lemma exists_mem_ne_of_mem_opens_cantor {U : TopologicalSpace.Opens (ℕ → Bool)}
    {x : ℕ → Bool} (hxU : x ∈ U) : ∃ y ∈ U, y ≠ x := by
  have hnhds : (U : Set (ℕ → Bool)) ∈ nhds x := U.isOpen.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, htU⟩ := hnhds
  let n₀ : ℕ := I.sup id + 1
  have hn₀ : n₀ ∉ I := fun hmem ↦
    (Nat.lt_succ_self (I.sup id)).not_ge (Finset.le_sup (f := id) hmem)
  let y : ℕ → Bool := fun k ↦ if k = n₀ then !(x n₀) else x k
  have hyU : y ∈ U := htU fun i hi ↦ by
    have hne : (i : ℕ) ≠ n₀ := fun heq ↦ hn₀ (heq ▸ hi)
    have hyeq : y i = x i := by simp [y, hne]
    rw [hyeq]
    exact mem_of_mem_nhds (ht i)
  refine ⟨y, hyU, fun heq ↦ ?_⟩
  have hval := congrFun heq n₀
  simp [y] at hval

/-- Negative `[Nontrivial]` witness: the Cantor open-set lattice
`TopologicalSpace.Opens (ℕ → Bool)` is not Scott-closed continuous: every nonempty open set
contains two distinct points, so every element `ScottClosedBelow` `⊤` is `⊥`. -/
theorem not_isScottClosedContinuous_opens_cantor :
    ¬ IsScottClosedContinuous (TopologicalSpace.Opens (ℕ → Bool)) := by
  intro h
  have htop : sSup {U : TopologicalSpace.Opens (ℕ → Bool) | ScottClosedBelow U ⊤} = ⊤ :=
    IsScottClosedContinuous.sSup_scottClosedBelow ⊤
  have hsub : ∀ U : TopologicalSpace.Opens (ℕ → Bool), ScottClosedBelow U ⊤ → U = ⊥ := by
    intro U hU
    apply le_bot_iff.mp
    intro x hxU
    obtain ⟨y, hyU, hyx⟩ := exists_mem_ne_of_mem_opens_cantor hxU
    let V₁ : TopologicalSpace.Opens (ℕ → Bool) := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    let V₂ : TopologicalSpace.Opens (ℕ → Bool) := ⟨{y}ᶜ, isClosed_singleton.isOpen_compl⟩
    let F : Set (TopologicalSpace.Opens (ℕ → Bool)) := Set.Iic V₁ ∪ Set.Iic V₂
    have hFlow : IsLowerSet F := (IsLowerSet.Iic V₁).union (IsLowerSet.Iic V₂)
    have hFdir : DirSupClosed F := (DirSupClosed.Iic (a := V₁)).union (DirSupClosed.Iic (a := V₂))
    have hFsup : (⊤ : TopologicalSpace.Opens (ℕ → Bool)) ≤ sSup F := by
      intro z _
      rw [TopologicalSpace.Opens.mem_sSup]
      by_cases hzx : z = x
      · refine ⟨V₂, Or.inr (Set.mem_Iic.mpr le_rfl), ?_⟩
        change z ≠ y
        exact hzx ▸ hyx.symm
      · exact ⟨V₁, Or.inl (Set.mem_Iic.mpr le_rfl), hzx⟩
    rcases hU hFlow hFdir hFsup with h1 | h2
    · exact h1 hxU rfl
    · exact h2 hyU rfl
  have hbot : sSup {U : TopologicalSpace.Opens (ℕ → Bool) | ScottClosedBelow U ⊤} = ⊥ :=
    le_bot_iff.mp (sSup_le fun U hU ↦ (hsub U hU).le)
  rw [hbot] at htop
  exact bot_ne_top htop

/-- Negative `[Nontrivial]` witness: `TopologicalSpace.Opens (ℕ → Bool)` is not
$C$-continuous. -/
theorem not_isCContinuous_opens_cantor :
    ¬ IsCContinuous (TopologicalSpace.Opens (ℕ → Bool)) :=
  fun h ↦ not_isScottClosedContinuous_opens_cantor (isCContinuous_iff_isScottClosedContinuous.mp h)

private example : IsScottClosedContinuous (LowerSet Bool) := inferInstance

private example : IsCContinuous (LowerSet Bool) := inferInstance

private example : ¬ ScottClosedBelow (⊥ : LowerSet Bool) ⊥ := not_scottClosedBelow_bot ⊥

private example : Beneath (⊥ : LowerSet Bool) ⊥ := bot_beneath ⊥

end Order
