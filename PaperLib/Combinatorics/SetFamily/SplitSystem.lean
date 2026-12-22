module

public import PaperLib.Combinatorics.SetFamily.Split
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Split Systems, Restrictions, $x$-Pairs, and $k$-Weak Compatibility

This module develops finite split systems `Finset.SplitSystem X` on a finite ambient set
`X : Finset α`, restriction onto subsets `Y ⊆ X` (`Finset.SplitSystem.restrict`), label-bijection
isomorphisms (`Finset.SplitSystem.mapEquiv`, `Finset.SplitSystem.Iso`), `x`-pairs
(`Finset.SplitSystem.xPairs`), Buneman's pairwise compatibility (`Finset.SplitSystem.IsCompatible`),
and the forbidden-configuration hierarchy of $k$-weakly compatible split systems
(`Finset.kWeakForbidden`, `Finset.SplitSystem.IsKWeaklyCompatible`,
`Finset.SplitSystem.IsWeaklyCompatible`, `Finset.SplitSystem.IsTwoWeaklyCompatible`).

## Main declarations

* `Finset.SplitSystem`: finite collections of splits on `X` (`Finset (Split X)`).
* `Finset.SplitSystem.restrict`, `Finset.SplitSystem.mapEquiv`, `Finset.SplitSystem.Iso`:
  restriction and label-permutation equivalence of split systems.
* `Finset.SplitSystem.xPairs`: the derived split system `∂_x S` of `x`-pairs on `X.erase x`.
* `Finset.SplitSystem.IsCompatible`: Buneman pairwise compatibility of a split system.
* `Finset.kWeakForbidden`, `Finset.SplitSystem.IsKWeaklyCompatible`,
  `Finset.SplitSystem.IsWeaklyCompatible`, `Finset.SplitSystem.IsTwoWeaklyCompatible`: $k$-weak
  compatibility defined by the forbidden configuration
  `{1,...,k} ∪ {i} | {k+1,...,2k+2} \ {i}` for `k + 1 ≤ i ≤ 2k + 2`, hereditary closure under
  subsystems and restrictions, and the explicit six-element characterization
  `Finset.SplitSystem.isTwoWeaklyCompatible_iff_not_exists_six`.
* `Finset.SplitSystem.not_isTwoWeaklyCompatible_kWeakForbidden_two`,
  `Finset.SplitSystem.isTwoWeaklyCompatible_of_card_lt_six`,
  `Finset.SplitSystem.isTwoWeaklyCompatible_of_forall_size_le_two`: base-case and separation
  witnesses.

## References

* Pei Wu, Stefan Grünewald, *On the maximum size of 2-weakly compatible split systems*,
  arXiv:2608.23275 (2026) (source licensed under CC BY 4.0).
-/

open Finset Function

namespace Finset

section SplitCarrier

variable {α : Type*} [DecidableEq α]

/-- A finite collection of splits of a finite ambient set `X`. -/
public abbrev SplitSystem (X : Finset α) : Type _ := Finset (Split X)

end SplitCarrier

public section

section ForbiddenConfig

/-- The canonical forbidden configuration on `{1, ..., 2k + 2}` defining $k$-weak
compatibility: `{ {1,...,k} ∪ {i} | {k+1,...,2k+2} \ {i} : k + 1 ≤ i ≤ 2k + 2 }`. -/
def kWeakForbidden (k : ℕ) : SplitSystem (Icc 1 (2 * k + 2)) :=
  (Icc (k + 1) (2 * k + 2)).attach.image fun i ↦
    Split.ofSubset (Icc 1 (2 * k + 2)) (insert i.val (Icc 1 k)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · have hi := mem_Icc.mp i.property
        exact mem_Icc.mpr ⟨by omega, hi.2⟩
      · have hxk := mem_Icc.mp hx
        exact mem_Icc.mpr ⟨hxk.1, by omega⟩)

/-- Definitional unfolding of `Finset.kWeakForbidden`. -/
lemma kWeakForbidden_def (k : ℕ) :
    kWeakForbidden k = (Icc (k + 1) (2 * k + 2)).attach.image fun i ↦
      Split.ofSubset (Icc 1 (2 * k + 2)) (insert i.val (Icc 1 k)) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · have hi := mem_Icc.mp i.property; exact mem_Icc.mpr ⟨by omega, hi.2⟩
        · have hxk := mem_Icc.mp hx; exact mem_Icc.mpr ⟨hxk.1, by omega⟩) := by rfl

end ForbiddenConfig

namespace SplitSystem

section Operations

variable {α : Type*} [DecidableEq α]

/-- Restriction of a split system `S` on `X` to a subset `Y ⊆ X`. -/
def restrict {X Y : Finset α} (S : SplitSystem X) (hY : Y ⊆ X) : SplitSystem Y :=
  S.image (Split.restrict hY)

/-- Definitional unfolding of `Finset.SplitSystem.restrict`. -/
lemma restrict_def {X Y : Finset α} (S : SplitSystem X) (hY : Y ⊆ X) :
    S.restrict hY = S.image (Split.restrict hY) := by rfl

@[simp]
theorem mem_restrict {X Y : Finset α} {S : SplitSystem X} {hY : Y ⊆ X} {t : Split Y} :
    t ∈ S.restrict hY ↔ ∃ s ∈ S, s.restrict hY = t := by
  simp [restrict_def]

@[simp]
theorem restrict_self {X : Finset α} (S : SplitSystem X) :
    S.restrict Subset.rfl = S := by
  ext t
  simp

/-- Restricting a split system to `Y ⊆ X` and then to `Z ⊆ Y` equals restricting directly to `Z`.
-/
theorem restrict_restrict {X Y Z : Finset α} (S : SplitSystem X)
    (hY : Y ⊆ X) (hZ : Z ⊆ Y) :
    (S.restrict hY).restrict hZ = S.restrict (hZ.trans hY) := by
  ext t
  simp only [mem_restrict]
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (Split.restrict_restrict hY hZ s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.restrict hY, ⟨s, hs, rfl⟩, Split.restrict_restrict hY hZ s⟩

@[gcongr]
theorem restrict_mono {X Y : Finset α} {S₁ S₂ : SplitSystem X} (h : S₁ ⊆ S₂)
    (hY : Y ⊆ X) : S₁.restrict hY ⊆ S₂.restrict hY :=
  image_subset_image h

theorem card_restrict_le {X Y : Finset α} (S : SplitSystem X) (hY : Y ⊆ X) :
    #(S.restrict hY) ≤ #S :=
  card_image_le

/-- Transport a split system along a bijection `e : ↥X ≃ ↥Y`. -/
def mapEquiv {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (S : SplitSystem X) : SplitSystem Y :=
  S.map (Split.mapEquiv e).toEmbedding

/-- Definitional unfolding of `Finset.SplitSystem.mapEquiv`. -/
lemma mapEquiv_def {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (S : SplitSystem X) :
    mapEquiv e S = S.map (Split.mapEquiv e).toEmbedding := by rfl

@[simp]
theorem mem_mapEquiv {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) {S : SplitSystem X} {t : Split Y} :
    t ∈ mapEquiv e S ↔ (Split.mapEquiv e).symm t ∈ S := by
  simp [mapEquiv_def]

/-- Two split systems `S₁` on `X` and `S₂` on `Y` are isomorphic if `S₂` is obtained from `S₁`
by a label bijection `e : ↥X ≃ ↥Y`. -/
def Iso {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (S₁ : SplitSystem X) (S₂ : SplitSystem Y) : Prop :=
  ∃ e : ↥X ≃ ↥Y, mapEquiv e S₁ = S₂

/-- Definitional unfolding of `Finset.SplitSystem.Iso`. -/
lemma iso_def {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (S₁ : SplitSystem X) (S₂ : SplitSystem Y) :
    Iso S₁ S₂ = ∃ e : ↥X ≃ ↥Y, mapEquiv e S₁ = S₂ := by rfl

/-- The split system `∂_x S` on `X.erase x` consisting of all `x`-pairs of `S`, namely splits
`A | B` of `X \ {x}` such that both `(A + x) | B` and `A | (B + x)` belong to `S`. -/
noncomputable def xPairs {X : Finset α} (S : SplitSystem X) (x : α) : SplitSystem (X.erase x) :=
  univ.filter fun s' : Split (X.erase x) ↦
    ∃ (hx : x ∈ X) (A : Finset α) (hA : A ⊆ X.erase x),
      s' = Split.ofSubset (X.erase x) A hA ∧
      Split.ofSubset X (insert x A) (insert_subset hx (hA.trans (erase_subset x X))) ∈ S ∧
      Split.ofSubset X A (hA.trans (erase_subset x X)) ∈ S

/-- Definitional unfolding of `Finset.SplitSystem.xPairs`. -/
lemma xPairs_def {X : Finset α} (S : SplitSystem X) (x : α) :
    S.xPairs x = univ.filter fun s' : Split (X.erase x) ↦
      ∃ (hx : x ∈ X) (A : Finset α) (hA : A ⊆ X.erase x),
        s' = Split.ofSubset (X.erase x) A hA ∧
        Split.ofSubset X (insert x A) (insert_subset hx (hA.trans (erase_subset x X))) ∈ S ∧
        Split.ofSubset X A (hA.trans (erase_subset x X)) ∈ S := by rfl

/-- Explicit membership criterion for `s' ∈ S.xPairs x` when `x ∈ X` and `s' = A | (X.erase x \ A)`.
-/
theorem mem_xPairs_iff {X : Finset α} {S : SplitSystem X} {x : α} (hx : x ∈ X)
    {A : Finset α} (hA : A ⊆ X.erase x) :
    Split.ofSubset (X.erase x) A hA ∈ S.xPairs x ↔
      Split.ofSubset X (insert x A) (insert_subset hx (hA.trans (erase_subset x X))) ∈ S ∧
      Split.ofSubset X A (hA.trans (erase_subset x X)) ∈ S := by
  classical
  rw [xPairs_def, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨_, B, hB, hEq, hIns, hNo⟩
    rw [Split.ofSubset_eq_ofSubset_iff] at hEq
    rcases hEq with rfl | hEq
    · exact ⟨hIns, hNo⟩
    · have hBA : B = (X.erase x) \ A := by
        rw [hEq, sdiff_sdiff_eq_self hB]
      have h1 : X \ insert x B = A := by
        ext y
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨hyX, hny⟩
          have hyne : y ≠ x := fun hyx ↦ hny (Or.inl hyx)
          have hyB : y ∉ B := fun hyB ↦ hny (Or.inr hyB)
          rw [hBA, mem_sdiff] at hyB
          by_contra hyA
          exact hyB ⟨mem_erase.mpr ⟨hyne, hyX⟩, hyA⟩
        · intro hyA
          have hyne : y ≠ x := fun hyx ↦ (mem_erase.mp (hA hyA)).1 hyx
          refine ⟨(erase_subset x X) (hA hyA), fun hc ↦ ?_⟩
          rcases hc with rfl | hyB
          · exact hyne rfl
          · rw [hBA, mem_sdiff] at hyB
            exact hyB.2 hyA
      have h2 : X \ B = insert x A := by
        ext y
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨hyX, hyB⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · rw [hBA, mem_sdiff] at hyB
            by_contra hyA
            exact hyB ⟨mem_erase.mpr ⟨hyx, hyX⟩, fun ha ↦ hyA (Or.inr ha)⟩
        · rintro (rfl | hyA)
          · exact ⟨hx, fun hxB ↦ (mem_erase.mp (hB hxB)).1 rfl⟩
          · refine ⟨(erase_subset x X) (hA hyA), fun hyB ↦ ?_⟩
            rw [hBA, mem_sdiff] at hyB
            exact hyB.2 hyA
      have hs1 : Split.ofSubset X (insert x B) (insert_subset hx (hB.trans (erase_subset x X))) =
          Split.ofSubset X A (hA.trans (erase_subset x X)) := by
        rw [← Split.ofSubset_sdiff X (insert x B) _]
        congr 1
      have hs2 : Split.ofSubset X B (hB.trans (erase_subset x X)) =
          Split.ofSubset X (insert x A) (insert_subset hx (hA.trans (erase_subset x X))) := by
        rw [← Split.ofSubset_sdiff X B _]
        congr 1
      exact ⟨hs2 ▸ hNo, hs1 ▸ hIns⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hx, A, hA, rfl, h1, h2⟩

/-- Every `x`-pair of `S` belongs to the restriction `S|_{X \ {x}}`. -/
theorem xPairs_subset_restrict {X : Finset α} (S : SplitSystem X) (x : α) :
    S.xPairs x ⊆ S.restrict (erase_subset x X) := by
  intro s' hs'
  rw [xPairs_def, mem_filter] at hs'
  rcases hs'.2 with ⟨_, A, hA, rfl, _, hNo⟩
  rw [mem_restrict]
  refine ⟨Split.ofSubset X A (hA.trans (erase_subset x X)), hNo, ?_⟩
  rw [Split.restrict_ofSubset]
  congr 1
  exact inter_eq_left.mpr hA

/-- Buneman pairwise compatibility of a split system: for every pair of splits in `S`, one can
select one part from each split with empty intersection. -/
def IsCompatible {X : Finset α} (S : SplitSystem X) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∃ A₁ ∈ s₁.parts, ∃ A₂ ∈ s₂.parts, Disjoint A₁ A₂

/-- Definitional unfolding of `Finset.SplitSystem.IsCompatible`. -/
lemma isCompatible_def {X : Finset α} (S : SplitSystem X) :
    S.IsCompatible =
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∃ A₁ ∈ s₁.parts, ∃ A₂ ∈ s₂.parts, Disjoint A₁ A₂) := by rfl

/-- A split system `S` on `X` is *$k$-weakly compatible* if no restriction `S|_Y` onto a
`(2k + 2)`-element subset `Y ⊆ X` contains a split system isomorphic to `kWeakForbidden k`. -/
def IsKWeaklyCompatible (k : ℕ) {X : Finset α} (S : SplitSystem X) : Prop :=
  ¬ ∃ (Y : Finset α) (hY : Y ⊆ X) (e : ↥(Icc 1 (2 * k + 2)) ≃ ↥Y),
      mapEquiv e (kWeakForbidden k) ⊆ S.restrict hY

/-- Definitional unfolding of `Finset.SplitSystem.IsKWeaklyCompatible`. -/
lemma isKWeaklyCompatible_def (k : ℕ) {X : Finset α} (S : SplitSystem X) :
    S.IsKWeaklyCompatible k =
      (¬ ∃ (Y : Finset α) (hY : Y ⊆ X) (e : ↥(Icc 1 (2 * k + 2)) ≃ ↥Y),
        mapEquiv e (kWeakForbidden k) ⊆ S.restrict hY) := by rfl

/-- A split system is *weakly compatible* if it is `1`-weakly compatible. -/
def IsWeaklyCompatible {X : Finset α} (S : SplitSystem X) : Prop :=
  S.IsKWeaklyCompatible 1

/-- Definitional unfolding of `Finset.SplitSystem.IsWeaklyCompatible`. -/
lemma isWeaklyCompatible_def {X : Finset α} (S : SplitSystem X) :
    S.IsWeaklyCompatible = S.IsKWeaklyCompatible 1 := by rfl

/-- A split system is *$2$-weakly compatible* if it is `2`-weakly compatible. -/
def IsTwoWeaklyCompatible {X : Finset α} (S : SplitSystem X) : Prop :=
  S.IsKWeaklyCompatible 2

/-- Definitional unfolding of `Finset.SplitSystem.IsTwoWeaklyCompatible`. -/
lemma isTwoWeaklyCompatible_def {X : Finset α} (S : SplitSystem X) :
    S.IsTwoWeaklyCompatible = S.IsKWeaklyCompatible 2 := by rfl

/-- Subsystems of a $k$-weakly compatible split system are $k$-weakly compatible. -/
theorem IsKWeaklyCompatible.subset {k : ℕ} {X : Finset α} {S₁ S₂ : SplitSystem X}
    (hS : S₂.IsKWeaklyCompatible k) (hsub : S₁ ⊆ S₂) : S₁.IsKWeaklyCompatible k := by
  rw [isKWeaklyCompatible_def] at hS ⊢
  rintro ⟨Y, hY, e, hinc⟩
  exact hS ⟨Y, hY, e, hinc.trans (restrict_mono hsub hY)⟩

/-- Restrictions of a $k$-weakly compatible split system are $k$-weakly compatible. -/
theorem IsKWeaklyCompatible.restrict {k : ℕ} {X Y : Finset α} {S : SplitSystem X}
    (hS : S.IsKWeaklyCompatible k) (hY : Y ⊆ X) :
    (S.restrict hY).IsKWeaklyCompatible k := by
  rw [isKWeaklyCompatible_def] at hS ⊢
  rintro ⟨Z, hZ, e, hinc⟩
  rw [restrict_restrict] at hinc
  exact hS ⟨Z, hZ.trans hY, e, hinc⟩

/-- Subsystems of a $2$-weakly compatible split system are $2$-weakly compatible. -/
theorem IsTwoWeaklyCompatible.subset {X : Finset α} {S₁ S₂ : SplitSystem X}
    (hS : S₂.IsTwoWeaklyCompatible) (hsub : S₁ ⊆ S₂) : S₁.IsTwoWeaklyCompatible :=
  IsKWeaklyCompatible.subset hS hsub

/-- Restrictions of a $2$-weakly compatible split system are $2$-weakly compatible. -/
theorem IsTwoWeaklyCompatible.restrict {X Y : Finset α} {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) (hY : Y ⊆ X) :
    (S.restrict hY).IsTwoWeaklyCompatible :=
  IsKWeaklyCompatible.restrict hS hY

private lemma six_equiv_of_distinct {x₁ x₂ y₁ y₂ y₃ y₄ : α}
    (h12 : x₁ ≠ x₂) (h1y1 : x₁ ≠ y₁) (h1y2 : x₁ ≠ y₂) (h1y3 : x₁ ≠ y₃) (h1y4 : x₁ ≠ y₄)
    (h2y1 : x₂ ≠ y₁) (h2y2 : x₂ ≠ y₂) (h2y3 : x₂ ≠ y₃) (h2y4 : x₂ ≠ y₄)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy14 : y₁ ≠ y₄)
    (hy23 : y₂ ≠ y₃) (hy24 : y₂ ≠ y₄) (hy34 : y₃ ≠ y₄) :
    let Y : Finset α := {x₁, x₂, y₁, y₂, y₃, y₄}
    ∃ e : ↥(Icc 1 6) ≃ ↥Y,
      e ⟨1, by simp⟩ = ⟨x₁, by simp [Y]⟩ ∧
      e ⟨2, by simp⟩ = ⟨x₂, by simp [Y]⟩ ∧
      e ⟨3, by simp⟩ = ⟨y₁, by simp [Y]⟩ ∧
      e ⟨4, by simp⟩ = ⟨y₂, by simp [Y]⟩ ∧
      e ⟨5, by simp⟩ = ⟨y₃, by simp [Y]⟩ ∧
      e ⟨6, by simp⟩ = ⟨y₄, by simp [Y]⟩ := by
  intro Y
  let f : ↥(Icc 1 6) → ↥Y := fun n ↦
    if n.val = 1 then ⟨x₁, by simp [Y]⟩
    else if n.val = 2 then ⟨x₂, by simp [Y]⟩
    else if n.val = 3 then ⟨y₁, by simp [Y]⟩
    else if n.val = 4 then ⟨y₂, by simp [Y]⟩
    else if n.val = 5 then ⟨y₃, by simp [Y]⟩
    else ⟨y₄, by simp [Y]⟩
  have hfinj : Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨ha1, ha6⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hb6⟩ := mem_Icc.mp hb
    have hval : (f ⟨a, ha⟩).val = (f ⟨b, hb⟩).val := congrArg Subtype.val hab
    dsimp only [f] at hval
    interval_cases a <;> interval_cases b <;>
      first | rfl | exact absurd hval h12 | exact absurd hval.symm h12 |
        exact absurd hval h1y1 | exact absurd hval.symm h1y1 |
        exact absurd hval h1y2 | exact absurd hval.symm h1y2 |
        exact absurd hval h1y3 | exact absurd hval.symm h1y3 |
        exact absurd hval h1y4 | exact absurd hval.symm h1y4 |
        exact absurd hval h2y1 | exact absurd hval.symm h2y1 |
        exact absurd hval h2y2 | exact absurd hval.symm h2y2 |
        exact absurd hval h2y3 | exact absurd hval.symm h2y3 |
        exact absurd hval h2y4 | exact absurd hval.symm h2y4 |
        exact absurd hval hy12 | exact absurd hval.symm hy12 |
        exact absurd hval hy13 | exact absurd hval.symm hy13 |
        exact absurd hval hy14 | exact absurd hval.symm hy14 |
        exact absurd hval hy23 | exact absurd hval.symm hy23 |
        exact absurd hval hy24 | exact absurd hval.symm hy24 |
        exact absurd hval hy34 | exact absurd hval.symm hy34
  have hfsurj : Surjective f := by
    rintro ⟨z, hz⟩
    simp only [Y, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, by simp⟩, rfl⟩
    · exact ⟨⟨2, by simp⟩, by simp [f]⟩
    · exact ⟨⟨3, by simp⟩, by simp [f]⟩
    · exact ⟨⟨4, by simp⟩, by simp [f]⟩
    · exact ⟨⟨5, by simp⟩, by simp [f]⟩
    · exact ⟨⟨6, by simp⟩, by simp [f]⟩
  exact ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma transport_ofSubset_insert_Icc_two {Y : Finset α} (e : ↥(Icc 1 6) ≃ ↥Y)
    {j : ℕ} (hj : j ∈ Icc 3 6)
    (hsub : insert j (Icc 1 2) ⊆ Icc 1 6) :
    (Split.ofSubset (Icc 1 6) (insert j (Icc 1 2)) hsub).transport e =
      Split.ofSubset Y {(e ⟨1, by simp⟩).val, (e ⟨2, by simp⟩).val,
        (e ⟨j, by obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, hj6⟩⟩).val} (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (e ⟨1, by simp⟩).property
        · exact (e ⟨2, by simp⟩).property
        · exact (e ⟨j, by
            obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, hj6⟩⟩).property) := by
  rw [Split.transport_ofSubset]
  congr 1
  ext z
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists, mem_insert,
    mem_Icc, mem_singleton]
  constructor
  · rintro ⟨a, ha, (rfl | ⟨ha1, ha2⟩), rfl⟩
    · exact Or.inr (Or.inr rfl)
    · have : a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by simp, Or.inr ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨2, by simp, Or.inr ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj
      exact ⟨j, by omega, Or.inl rfl, rfl⟩

private lemma mem_restrict_of_eq {X Y₁ Y₂ : Finset α} {S : SplitSystem X}
    {hY₁ : Y₁ ⊆ X} {hY₂ : Y₂ ⊆ X} (heq : Y₁ = Y₂)
    (e : ↥(Icc 1 6) ≃ ↥Y₁) (hinc : mapEquiv e (kWeakForbidden 2) ⊆ S.restrict hY₁)
    (j : ℕ) (hj : j ∈ Icc 3 6)
    (A : Finset α) (hA : A ⊆ Y₂)
    (hAeq : A = {(e ⟨1, by simp⟩).val, (e ⟨2, by simp⟩).val,
      (e ⟨j, by obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, hj6⟩⟩).val}) :
    Split.ofSubset Y₂ A hA ∈ S.restrict hY₂ := by
  subst heq
  subst hAeq
  have hsub : insert j (Icc 1 2) ⊆ Icc 1 6 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, hj6⟩
    · obtain ⟨hz1, hz2⟩ := mem_Icc.mp hz; exact mem_Icc.mpr ⟨hz1, by omega⟩
  have htrans := transport_ofSubset_insert_Icc_two e hj hsub
  have heq_split : Split.ofSubset Y₁
      {(e ⟨1, by simp⟩).val, (e ⟨2, by simp⟩).val,
        (e ⟨j, by obtain ⟨hj3, hj6⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, hj6⟩⟩).val} hA =
      (Split.ofSubset (Icc 1 6) (insert j (Icc 1 2)) hsub).transport e := htrans.symm
  rw [heq_split]
  apply hinc
  rw [mem_mapEquiv, Split.mapEquiv_symm_apply, Split.transport_symm_transport]
  rw [kWeakForbidden_def, mem_image]
  exact ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩

/-- Explicit characterization of $2$-weak compatibility in terms of six distinct taxa and four
splits realizing `{x₁x₂y₁|y₂y₃y₄, x₁x₂y₂|y₁y₃y₄, x₁x₂y₃|y₁y₂y₄, x₁x₂y₄|y₁y₂y₃}`. -/
theorem isTwoWeaklyCompatible_iff_not_exists_six {X : Finset α} (S : SplitSystem X) :
    S.IsTwoWeaklyCompatible ↔
      ¬ ∃ (x₁ x₂ y₁ y₂ y₃ y₄ : α)
        (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
        (hy₁ : y₁ ∈ X) (hy₂ : y₂ ∈ X) (hy₃ : y₃ ∈ X) (hy₄ : y₄ ∈ X),
        [x₁, x₂, y₁, y₂, y₃, y₄].Nodup ∧
        let Y : Finset α := {x₁, x₂, y₁, y₂, y₃, y₄}
        have hY : Y ⊆ X := by
          intro z hz
          simp only [Y, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        (Split.ofSubset Y {x₁, x₂, y₁} (by simp [Y]) ∈ S.restrict hY ∧
         Split.ofSubset Y {x₁, x₂, y₂} (by simp [Y]) ∈ S.restrict hY ∧
         Split.ofSubset Y {x₁, x₂, y₃} (by simp [Y]) ∈ S.restrict hY ∧
         Split.ofSubset Y {x₁, x₂, y₄} (by simp [Y]) ∈ S.restrict hY) := by
  classical
  rw [isTwoWeaklyCompatible_def, isKWeaklyCompatible_def]
  constructor
  · intro hS ⟨x₁, x₂, y₁, y₂, y₃, y₄, hx₁, hx₂, hy₁, hy₂, hy₃, hy₄, hnd,
      h1, h2, h3, h4⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h12, h1y1, h1y2, h1y3, h1y4⟩,
      ⟨h2y1, h2y2, h2y3, h2y4⟩, ⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
    let Y : Finset α := {x₁, x₂, y₁, y₂, y₃, y₄}
    have hY : Y ⊆ X := by
      intro z hz
      simp only [Y, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨e, he1, he2, he3, he4, he5, he6⟩ :=
      six_equiv_of_distinct h12 h1y1 h1y2 h1y3 h1y4 h2y1 h2y2 h2y3 h2y4 hy12 hy13 hy14 hy23 hy24
        hy34.1
    apply hS
    refine ⟨Y, hY, e, ?_⟩
    intro t ht
    rw [mem_mapEquiv, Split.mapEquiv_symm_apply] at ht
    rw [kWeakForbidden_def, mem_image] at ht
    rcases ht with ⟨⟨i, hi⟩, _, hti⟩
    obtain ⟨hi3, hi6⟩ := mem_Icc.mp hi
    have hsub : insert i (Icc 1 2) ⊆ Icc 1 6 := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_Icc.mpr ⟨by omega, hi6⟩
      · obtain ⟨hz1, hz2⟩ := mem_Icc.mp hz; exact mem_Icc.mpr ⟨hz1, by omega⟩
    have hte : t = (Split.ofSubset (Icc 1 6) (insert i (Icc 1 2)) hsub).transport e := by
      calc t = (t.transport e.symm).transport e := (Split.transport_symm_transport e.symm t).symm
        _ = (Split.ofSubset (Icc 1 6) (insert i (Icc 1 2)) hsub).transport e := by
          congr 1; exact hti.symm
    rw [hte, transport_ofSubset_insert_Icc_two e hi]
    have he1v : (e ⟨1, by simp⟩).val = x₁ := congrArg Subtype.val he1
    have he2v : (e ⟨2, by simp⟩).val = x₂ := congrArg Subtype.val he2
    interval_cases i
    · have he3v : (e ⟨3, by simp⟩).val = y₁ := congrArg Subtype.val he3
      simpa only [he1v, he2v, he3v] using h1
    · have he4v : (e ⟨4, by simp⟩).val = y₂ := congrArg Subtype.val he4
      simpa only [he1v, he2v, he4v] using h2
    · have he5v : (e ⟨5, by simp⟩).val = y₃ := congrArg Subtype.val he5
      simpa only [he1v, he2v, he5v] using h3
    · have he6v : (e ⟨6, by simp⟩).val = y₄ := congrArg Subtype.val he6
      simpa only [he1v, he2v, he6v] using h4
  · intro h ⟨Y, hY, e, hinc⟩
    apply h
    let x₁ : α := (e ⟨1, by simp⟩).val
    let x₂ : α := (e ⟨2, by simp⟩).val
    let y₁ : α := (e ⟨3, by simp⟩).val
    let y₂ : α := (e ⟨4, by simp⟩).val
    let y₃ : α := (e ⟨5, by simp⟩).val
    let y₄ : α := (e ⟨6, by simp⟩).val
    have hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup := by
      have hinj : Injective (fun k : Fin 6 ↦ (e ⟨k.val + 1, by simp; omega⟩).val) := by
        intro a b hab
        have := e.injective (Subtype.ext hab)
        ext; exact Nat.succ.inj (congrArg Subtype.val this)
      rw [show [x₁, x₂, y₁, y₂, y₃, y₄] = List.ofFn (fun k : Fin 6 ↦
        (e ⟨k.val + 1, by simp; omega⟩).val) from rfl]
      exact (List.nodup_ofFn).mpr hinj
    have hYeq : Y = ({x₁, x₂, y₁, y₂, y₃, y₄} : Finset α) := by
      ext z
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        obtain ⟨⟨k, hk⟩, hke⟩ := e.surjective ⟨z, hz⟩
        obtain ⟨hk1, hk6⟩ := mem_Icc.mp hk
        have hval : (e ⟨k, hk⟩).val = z := congrArg Subtype.val hke
        interval_cases k
        · exact Or.inl hval.symm
        · exact Or.inr (Or.inl hval.symm)
        · exact Or.inr (Or.inr (Or.inl hval.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hval.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hval.symm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hval.symm))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact (e ⟨1, by simp⟩).property
        · exact (e ⟨2, by simp⟩).property
        · exact (e ⟨3, by simp⟩).property
        · exact (e ⟨4, by simp⟩).property
        · exact (e ⟨5, by simp⟩).property
        · exact (e ⟨6, by simp⟩).property
    have hx₁ : x₁ ∈ X := hY (e ⟨1, by simp⟩).property
    have hx₂ : x₂ ∈ X := hY (e ⟨2, by simp⟩).property
    have hy₁ : y₁ ∈ X := hY (e ⟨3, by simp⟩).property
    have hy₂ : y₂ ∈ X := hY (e ⟨4, by simp⟩).property
    have hy₃ : y₃ ∈ X := hY (e ⟨5, by simp⟩).property
    have hy₄ : y₄ ∈ X := hY (e ⟨6, by simp⟩).property
    refine ⟨x₁, x₂, y₁, y₂, y₃, y₄, hx₁, hx₂, hy₁, hy₂, hy₃, hy₄, hnd, ?_⟩
    exact ⟨mem_restrict_of_eq hYeq e hinc 3 (by simp) _ _ rfl,
      mem_restrict_of_eq hYeq e hinc 4 (by simp) _ _ rfl,
      mem_restrict_of_eq hYeq e hinc 5 (by simp) _ _ rfl,
      mem_restrict_of_eq hYeq e hinc 6 (by simp) _ _ rfl⟩

private lemma transport_refl {X : Finset α} (s : Split X) :
    s.transport (Equiv.refl ↥X) = s := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = Split.ofSubset X A hA := Split.ext (hs.trans (Split.parts_ofSubset X A hA).symm)
  rw [hs', Split.transport_ofSubset]
  congr 1
  ext x
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists, Equiv.refl_apply]
  exact ⟨fun ⟨_, _, hxA, h⟩ ↦ h ▸ hxA, fun hxA ↦ ⟨x, hA hxA, hxA, rfl⟩⟩

/-- The canonical forbidden configuration `kWeakForbidden 2` is not $2$-weakly compatible. -/
theorem not_isTwoWeaklyCompatible_kWeakForbidden_two :
    ¬ (kWeakForbidden 2).IsTwoWeaklyCompatible := by
  rw [isTwoWeaklyCompatible_def, isKWeaklyCompatible_def, not_not]
  refine ⟨Icc 1 6, Subset.rfl, Equiv.refl _, ?_⟩
  intro t ht
  rw [mem_mapEquiv, Split.mapEquiv_symm_apply, Equiv.refl_symm, transport_refl] at ht
  simpa using ht

/-- Every split system on fewer than `6` elements is $2$-weakly compatible. -/
theorem isTwoWeaklyCompatible_of_card_lt_six {X : Finset α} (S : SplitSystem X)
    (hcard : #X < 6) : S.IsTwoWeaklyCompatible := by
  rw [isTwoWeaklyCompatible_def, isKWeaklyCompatible_def]
  rintro ⟨Y, hY, e, _⟩
  have h1 := Fintype.card_congr e
  simp only [Fintype.card_coe, Nat.card_Icc] at h1
  have h2 := card_le_card hY
  omega

/-- Every split system whose splits all have size at most `2` is $2$-weakly compatible. -/
theorem isTwoWeaklyCompatible_of_forall_size_le_two {X : Finset α} (S : SplitSystem X)
    (hsize : ∀ s ∈ S, s.size ≤ 2) : S.IsTwoWeaklyCompatible := by
  rw [isTwoWeaklyCompatible_iff_not_exists_six]
  rintro ⟨x₁, x₂, y₁, y₂, y₃, y₄, hx₁, hx₂, hy₁, hy₂, hy₃, hy₄, hnd, h1, _, _, _⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨h12, h1y1, h1y2, h1y3, h1y4⟩,
    ⟨h2y1, h2y2, h2y3, h2y4⟩, ⟨hy12, hy13, hy14⟩, ⟨hy23, hy24⟩, hy34⟩
  rw [mem_restrict] at h1
  rcases h1 with ⟨s, hs, hres⟩
  have hle : s.size ≤ 2 := hsize s hs
  rcases s.isSplit with ⟨A, hA, hsA⟩
  have hs' : s = Split.ofSubset X A hA := Split.ext (hsA.trans (Split.parts_ofSubset X A hA).symm)
  rw [hs', Split.restrict_ofSubset] at hres
  have hsz := congrArg Split.size hres
  rw [Split.size_ofSubset, Split.size_ofSubset] at hsz
  let Y : Finset α := {x₁, x₂, y₁, y₂, y₃, y₄}
  have hcardY : #Y = 6 := by
    simp [Y, h12, h1y1, h1y2, h1y3, h1y4, h2y1, h2y2, h2y3, h2y4, hy12, hy13, hy14,
      hy23, hy24, hy34.1]
  have hcard1 : #({x₁, x₂, y₁} : Finset α) = 3 := by simp [h12, h1y1, h2y1]
  have hsub1 : ({x₁, x₂, y₁} : Finset α) ⊆ Y := by
    intro z hz; simp only [Y, mem_insert, mem_singleton] at hz ⊢; tauto
  have hcard2 : #(Y \ {x₁, x₂, y₁}) = 3 := by
    have := card_sdiff_add_card_eq_card hsub1
    omega
  change min #(A ∩ Y) #(Y \ (A ∩ Y)) = min #({x₁, x₂, y₁} : Finset α) #(Y \ {x₁, x₂, y₁}) at hsz
  rw [hcard1, hcard2, min_self] at hsz
  have hle1 : #(A ∩ Y) ≤ #A := card_le_card inter_subset_left
  have hle2 : #(Y \ (A ∩ Y)) ≤ #(X \ A) := by
    refine card_le_card ?_
    intro z hz
    rw [mem_sdiff] at hz ⊢
    refine ⟨?_, fun hzA ↦ hz.2 (mem_inter.mpr ⟨hzA, hz.1⟩)⟩
    have hzY := hz.1
    simp only [Y, mem_insert, mem_singleton] at hzY
    rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [hs', Split.size_ofSubset] at hle
  omega

end Operations

end SplitSystem

end

end Finset
