module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Piercing Numbers, Matchings, and the $(p, q)$ Property for Finite Set Families

Combinatorial set-family infrastructure for Helly- and Hadwiger–Debrunner-type piercing problems
under standard Lean axioms:
- **The $(p, q)$ property and matching number**: `SetFamily.HasPQProperty`,
  `SetFamily.matchingNumber`, monotonicity, attainment, and
  `SetFamily.hasPQProperty_succ_two_iff_matchingNumber_le`.
- **Point piercing and extended piercing number**: `SetFamily.IsPiercedByPoints`,
  `SetFamily.piercingNumber`, `SetFamily.natPiercingNumber`, finiteness (`∅ ∉ ℱ`), subset-free
  upper bounds, weak duality $\nu(\mathcal{F}) \le \tau(\mathcal{F})$, `SetFamily.mapFamily`
  pushforward/pullback monotonicity, and `Equiv` invariance.
- **Isolated sets and pairwise intersections**: `SetFamily.IsIsolatedIn`,
  `SetFamily.HasNoIsolatedSets`, `SetFamily.pairwiseIntersections`,
  `SetFamily.allNonemptyIntersections`, compactness/convexity preservation, and $(p + 1, 2)$
  reductions.
- **Finite hypergraph witnesses**: `SetFamily.finThreePairFamily` realizing
  $1 = \nu(\mathcal{F}) < \tau(\mathcal{F}) = 2$.

## Main declarations

- `SetFamily.HasPQProperty`, `SetFamily.matchingNumber`,
  `SetFamily.hasPQProperty_succ_two_iff_matchingNumber_le`, `SetFamily.IsPiercedByPoints`,
  `SetFamily.piercingNumber`, `SetFamily.natPiercingNumber`, `SetFamily.mapFamily`.
- `SetFamily.IsIsolatedIn`, `SetFamily.HasNoIsolatedSets`, `SetFamily.pairwiseIntersections`,
  `SetFamily.allNonemptyIntersections`, `SetFamily.finThreePairFamily`,
  `SetFamily.piercingNumber_finThreePairFamily`.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

namespace SetFamily

/-! ### 1. The $(p, q)$ property and matching number -/

section PQAndMatching

variable {α : Type*}

/-- A finite family of sets `ℱ` has the *`(p, q)` property* if among every `p` distinct members
of `ℱ`, some `q` have nonempty common intersection. -/
def HasPQProperty (p q : ℕ) (ℱ : Finset (Set α)) : Prop :=
  ∀ 𝒢 ⊆ ℱ, 𝒢.card = p → ∃ ℋ ⊆ 𝒢, ℋ.card = q ∧ (⋂₀ (ℋ : Set (Set α))).Nonempty

theorem hasPQProperty_def (p q : ℕ) (ℱ : Finset (Set α)) :
    HasPQProperty p q ℱ =
      (∀ 𝒢 ⊆ ℱ, 𝒢.card = p → ∃ ℋ ⊆ 𝒢, ℋ.card = q ∧ (⋂₀ (ℋ : Set (Set α))).Nonempty) := by rfl

@[grind =] theorem hasPQProperty_iff {p q : ℕ} {ℱ : Finset (Set α)} :
    HasPQProperty p q ℱ ↔
      ∀ 𝒢 ⊆ ℱ, 𝒢.card = p → ∃ ℋ ⊆ 𝒢, ℋ.card = q ∧ (⋂₀ (ℋ : Set (Set α))).Nonempty := by rfl

@[simp] theorem hasPQProperty_empty {p q : ℕ} (hp : 1 ≤ p) :
    HasPQProperty p q (∅ : Finset (Set α)) := fun _ h𝒢 hcard ↦ by
  rw [Finset.subset_empty.mp h𝒢, Finset.card_empty] at hcard; omega

/-- Any family with strictly fewer than `p` members vacuously satisfies the `(p, q)` property. -/
theorem hasPQProperty_of_card_lt {p q : ℕ} {ℱ : Finset (Set α)} (h : ℱ.card < p) :
    HasPQProperty p q ℱ := fun _ h𝒢 hcard ↦
  absurd (hcard ▸ Finset.card_le_card h𝒢) (not_le_of_gt h)

/-- The `(p, q)` property is hereditary under taking subfamilies. -/
theorem HasPQProperty.mono_family {p q : ℕ} {ℱ₁ ℱ₂ : Finset (Set α)}
    (h : HasPQProperty p q ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : HasPQProperty p q ℱ₁ :=
  fun 𝒢 h𝒢 hcard ↦ h 𝒢 (h𝒢.trans hsub) hcard

/-- If `ℱ` has the `(p, q)` property, then `ℱ` also has the `(p + 1, q)` property. -/
theorem HasPQProperty.hasPQProperty_succ_left {p q : ℕ} {ℱ : Finset (Set α)}
    (h : HasPQProperty p q ℱ) : HasPQProperty (p + 1) q ℱ := fun 𝒢 h𝒢 hcard ↦ by
  obtain ⟨𝒢', h𝒢'sub, h𝒢'card⟩ :=
    Finset.exists_subset_card_eq (hcard ▸ Nat.le_succ p : p ≤ 𝒢.card)
  obtain ⟨ℋ, hℋ, hℋcard, hne⟩ := h 𝒢' (h𝒢'sub.trans h𝒢) h𝒢'card
  exact ⟨ℋ, hℋ.trans h𝒢'sub, hℋcard, hne⟩

/-- Monotonicity of `SetFamily.HasPQProperty` in the first parameter `p ≤ p'`. -/
theorem HasPQProperty.mono_left {p p' q : ℕ} {ℱ : Finset (Set α)}
    (h : HasPQProperty p q ℱ) (hp : p ≤ p') : HasPQProperty p' q ℱ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp; clear hp
  induction d with
  | zero => simpa using h
  | succ _ ih => exact ih.hasPQProperty_succ_left

/-- Antitonicity of `SetFamily.HasPQProperty` in the second parameter `q' ≤ q`. -/
theorem HasPQProperty.mono_right {p q q' : ℕ} {ℱ : Finset (Set α)}
    (h : HasPQProperty p q ℱ) (hq : q' ≤ q) : HasPQProperty p q' ℱ := fun 𝒢 h𝒢 hcard ↦ by
  obtain ⟨ℋ, hℋ, hℋcard, ⟨x, hx⟩⟩ := h 𝒢 h𝒢 hcard
  obtain ⟨ℋ', hℋ'sub, hℋ'card⟩ := Finset.exists_subset_card_eq (hℋcard ▸ hq : q' ≤ ℋ.card)
  exact ⟨ℋ', hℋ'sub.trans hℋ, hℋ'card, ⟨x, fun S hS ↦ hx S (hℋ'sub hS)⟩⟩

/-- The *matching number* `ν(ℱ)` of a finite set family `ℱ`, defined as the maximum cardinality of
a pairwise disjoint subfamily of `ℱ`. -/
noncomputable def matchingNumber (ℱ : Finset (Set α)) : ℕ :=
  sSup { k : ℕ | ∃ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint ∧ ℳ.card = k }

theorem matchingNumber_def (ℱ : Finset (Set α)) :
    matchingNumber ℱ =
      sSup { k : ℕ | ∃ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint ∧ ℳ.card = k } := by rfl

private lemma bddAbove_matchingCardSet (ℱ : Finset (Set α)) :
    BddAbove { k : ℕ | ∃ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint ∧ ℳ.card = k } :=
  ⟨ℱ.card, fun _ ⟨_, hsub, _, hcard⟩ ↦ hcard ▸ Finset.card_le_card hsub⟩

private lemma nonempty_matchingCardSet (ℱ : Finset (Set α)) :
    { k : ℕ | ∃ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint ∧ ℳ.card = k }.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, by simp, Finset.card_empty⟩

@[simp] theorem matchingNumber_empty : matchingNumber (∅ : Finset (Set α)) = 0 := by
  rw [matchingNumber_def]; apply le_antisymm _ (Nat.zero_le _)
  refine csSup_le (nonempty_matchingCardSet ∅) fun k ⟨ℳ, hsub, _, hcard⟩ ↦ ?_
  simp [Finset.subset_empty.mp hsub, hcard.symm]

/-- Every pairwise disjoint subfamily `ℳ ⊆ ℱ` has cardinality at most `matchingNumber ℱ`. -/
theorem card_le_matchingNumber_of_pairwiseDisjoint {ℱ ℳ : Finset (Set α)} (hsub : ℳ ⊆ ℱ)
    (hdisj : (ℳ : Set (Set α)).Pairwise Disjoint) : ℳ.card ≤ matchingNumber ℱ :=
  le_csSup (bddAbove_matchingCardSet ℱ) ⟨ℳ, hsub, hdisj, rfl⟩

/-- There exists a pairwise disjoint subfamily of `ℱ` attaining `matchingNumber ℱ`. -/
theorem exists_pairwiseDisjoint_card_eq_matchingNumber (ℱ : Finset (Set α)) :
    ∃ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint ∧ ℳ.card = matchingNumber ℱ :=
  Nat.sSup_mem (nonempty_matchingCardSet ℱ) (bddAbove_matchingCardSet ℱ)

/-- Upper-bound characterization of `SetFamily.matchingNumber`. -/
theorem matchingNumber_le_iff {ℱ : Finset (Set α)} {p : ℕ} :
    matchingNumber ℱ ≤ p ↔ ∀ ℳ ⊆ ℱ, (ℳ : Set (Set α)).Pairwise Disjoint → ℳ.card ≤ p := by
  refine ⟨fun hp ℳ hsub hdisj ↦ (card_le_matchingNumber_of_pairwiseDisjoint hsub hdisj).trans hp,
    fun h ↦ ?_⟩
  obtain ⟨ℳ, hsub, hdisj, hcard⟩ := exists_pairwiseDisjoint_card_eq_matchingNumber ℱ
  exact hcard ▸ h ℳ hsub hdisj

/-- The matching number is monotone under family inclusion. -/
theorem matchingNumber_mono {ℱ₁ ℱ₂ : Finset (Set α)} (hsub : ℱ₁ ⊆ ℱ₂) :
    matchingNumber ℱ₁ ≤ matchingNumber ℱ₂ :=
  matchingNumber_le_iff.mpr fun _ hℳ hdisj ↦
    card_le_matchingNumber_of_pairwiseDisjoint (hℳ.trans hsub) hdisj

/-- The matching number never exceeds the cardinality of the family. -/
theorem matchingNumber_le_card (ℱ : Finset (Set α)) : matchingNumber ℱ ≤ ℱ.card :=
  matchingNumber_le_iff.mpr fun _ hℳ _ ↦ Finset.card_le_card hℳ

/-- A finite set family `ℱ` satisfies the `(p + 1, 2)` property if and only if its matching number
is at most `p`. -/
theorem hasPQProperty_succ_two_iff_matchingNumber_le {p : ℕ} {ℱ : Finset (Set α)} :
    HasPQProperty (p + 1) 2 ℱ ↔ matchingNumber ℱ ≤ p := by
  classical
  rw [hasPQProperty_iff, matchingNumber_le_iff]; constructor
  · intro hpq ℳ hℳ hdisj; by_contra! hlt
    obtain ⟨𝒢, h𝒢ℳ, h𝒢card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨ℋ, hℋ𝒢, hℋcard, hne⟩ := hpq 𝒢 (h𝒢ℳ.trans hℳ) h𝒢card
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hℋcard
    have hA : A ∈ ℳ := h𝒢ℳ (hℋ𝒢 (Finset.mem_insert_self A {B}))
    have hB : B ∈ ℳ := h𝒢ℳ (hℋ𝒢 (by simp))
    rw [Finset.coe_insert, Finset.coe_singleton, Set.sInter_insert, Set.sInter_singleton] at hne
    exact Set.not_disjoint_iff_nonempty_inter.mpr hne (hdisj hA hB hAB)
  · intro hle 𝒢 h𝒢 h𝒢card; by_contra hno
    have hdisj : (𝒢 : Set (Set α)).Pairwise Disjoint := fun A hA B hB hAB ↦ by
      by_contra hndisj; rw [Set.not_disjoint_iff_nonempty_inter] at hndisj
      refine hno ⟨{A, B}, ?_, Finset.card_pair hAB, by simpa using hndisj⟩
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hXB
      · exact hA
      · exact (Finset.mem_singleton.mp hXB) ▸ hB
    have hle' := hle 𝒢 h𝒢 hdisj; omega

end PQAndMatching

/-! ### 2. Point piercing, extended piercing number, and bijection invariance -/

section PointPiercing

variable {α β γ : Type*}

/-- A finite set family `ℱ` is *pierced by `k` points* if there exists a `k`-element subset
`C ⊆ ⋃₀ ℱ` that has nonempty intersection with every member of `ℱ`. -/
def IsPiercedByPoints (ℱ : Finset (Set α)) (k : ℕ) : Prop :=
  ∃ C : Finset α, (C : Set α) ⊆ ⋃₀ (ℱ : Set (Set α)) ∧ C.card = k ∧
    ∀ F ∈ ℱ, (F ∩ (C : Set α)).Nonempty

theorem isPiercedByPoints_def (ℱ : Finset (Set α)) (k : ℕ) :
    IsPiercedByPoints ℱ k = (∃ C : Finset α, (C : Set α) ⊆ ⋃₀ (ℱ : Set (Set α)) ∧ C.card = k ∧
      ∀ F ∈ ℱ, (F ∩ (C : Set α)).Nonempty) := by rfl

@[grind =] theorem isPiercedByPoints_iff {ℱ : Finset (Set α)} {k : ℕ} :
    IsPiercedByPoints ℱ k ↔ ∃ C : Finset α, (C : Set α) ⊆ ⋃₀ (ℱ : Set (Set α)) ∧ C.card = k ∧
      ∀ F ∈ ℱ, (F ∩ (C : Set α)).Nonempty := by rfl

@[simp] theorem isPiercedByPoints_empty_iff {k : ℕ} :
    IsPiercedByPoints (∅ : Finset (Set α)) k ↔ k = 0 := by
  rw [isPiercedByPoints_iff]; refine ⟨?_, fun h ↦ h ▸ ⟨∅, by simp, rfl, by simp⟩⟩
  rintro ⟨C, hC, rfl, -⟩
  simp only [Finset.coe_empty, Set.sUnion_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hC
  simp [hC]

/-- A set family containing the empty set cannot be pierced by any number of points. -/
theorem not_isPiercedByPoints_of_empty_mem {ℱ : Finset (Set α)} (hemp : ∅ ∈ ℱ) (k : ℕ) :
    ¬ IsPiercedByPoints ℱ k := fun ⟨_, _, _, hhit⟩ ↦ (hhit ∅ hemp).choose_spec.1

/-- Extended *piercing number* `τ(ℱ) ∈ ℕ∞` of a finite set family `ℱ`, equal to the smallest
`k : ℕ` such that `ℱ` is pierced by `k` points, and `⊤` if no such `k` exists. -/
noncomputable def piercingNumber (ℱ : Finset (Set α)) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ IsPiercedByPoints ℱ k }

theorem piercingNumber_def (ℱ : Finset (Set α)) :
    piercingNumber ℱ = sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ IsPiercedByPoints ℱ k } := by rfl

/-- Natural-valued piercing number `ENat.toNat (piercingNumber ℱ)`. -/
noncomputable def natPiercingNumber (ℱ : Finset (Set α)) : ℕ := ENat.toNat (piercingNumber ℱ)

theorem natPiercingNumber_def (ℱ : Finset (Set α)) :
    natPiercingNumber ℱ = ENat.toNat (piercingNumber ℱ) := by rfl

/-- Any valid `k`-point piercing bounds `piercingNumber ℱ` from above by `k`. -/
theorem piercingNumber_le_of_isPiercedByPoints {ℱ : Finset (Set α)} {k : ℕ}
    (h : IsPiercedByPoints ℱ k) : piercingNumber ℱ ≤ k := sInf_le ⟨k, rfl, h⟩

@[simp] theorem piercingNumber_empty : piercingNumber (∅ : Finset (Set α)) = 0 := by
  rw [← Nat.cast_zero]
  exact le_antisymm (piercingNumber_le_of_isPiercedByPoints (isPiercedByPoints_empty_iff.mpr rfl))
    bot_le

@[simp] theorem natPiercingNumber_empty : natPiercingNumber (∅ : Finset (Set α)) = 0 := by
  simp [natPiercingNumber_def]

/-- A finite set family `ℱ` admits a finite point transversal if and only if `∅ ∉ ℱ`. -/
theorem exists_isPiercedByPoints_iff_empty_notMem {ℱ : Finset (Set α)} :
    (∃ k : ℕ, IsPiercedByPoints ℱ k) ↔ ∅ ∉ ℱ := by
  classical
  refine ⟨fun ⟨k, hk⟩ hemp ↦ not_isPiercedByPoints_of_empty_mem hemp k hk, fun hemp ↦ ?_⟩
  have hne : ∀ F : ℱ, F.val.Nonempty := fun F ↦
    Set.ne_empty_iff_nonempty.mp fun heq ↦ hemp (heq ▸ F.property)
  choose pt hpt using hne; let C : Finset α := ℱ.attach.image pt
  refine ⟨C.card, C, ?_, rfl, fun F hF ↦ ⟨pt ⟨F, hF⟩, hpt ⟨F, hF⟩,
    Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_attach ℱ ⟨F, hF⟩))⟩⟩
  intro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨F, -, rfl⟩
  exact Set.mem_sUnion.mpr ⟨F.val, F.property, hpt F⟩

/-- `piercingNumber ℱ = ⊤` if and only if `∅ ∈ ℱ`. -/
@[simp] theorem piercingNumber_eq_top_iff {ℱ : Finset (Set α)} :
    piercingNumber ℱ = ⊤ ↔ ∅ ∈ ℱ := by
  rw [piercingNumber_def, sInf_eq_top]
  refine ⟨fun h ↦ ?_, by
    rintro hemp _ ⟨k, rfl, hk⟩; exact (not_isPiercedByPoints_of_empty_mem hemp k hk).elim⟩
  by_contra hemp; obtain ⟨k, hk⟩ := exists_isPiercedByPoints_iff_empty_notMem.mpr hemp
  exact ENat.natCast_ne_top k (h k ⟨k, rfl, hk⟩)

/-- `piercingNumber ℱ` is finite if and only if `∅ ∉ ℱ`. -/
theorem piercingNumber_ne_top_iff {ℱ : Finset (Set α)} :
    piercingNumber ℱ ≠ ⊤ ↔ ∅ ∉ ℱ := piercingNumber_eq_top_iff.not

/-- When `∅ ∉ ℱ`, `natPiercingNumber ℱ` casts back to `piercingNumber ℱ`. -/
theorem coe_natPiercingNumber {ℱ : Finset (Set α)} (hemp : ∅ ∉ ℱ) :
    (natPiercingNumber ℱ : ℕ∞) = piercingNumber ℱ :=
  ENat.natCast_toNat (piercingNumber_ne_top_iff.mpr hemp)

/-- When `∅ ∉ ℱ`, `ℱ` is pierced by `natPiercingNumber ℱ` points. -/
theorem isPiercedByPoints_natPiercingNumber {ℱ : Finset (Set α)} (hemp : ∅ ∉ ℱ) :
    IsPiercedByPoints ℱ (natPiercingNumber ℱ) := by
  obtain ⟨k₀, hk₀⟩ := exists_isPiercedByPoints_iff_empty_notMem.mpr hemp
  rcases csInf_mem (s := { n : ℕ∞ | ∃ k : ℕ, n = k ∧ IsPiercedByPoints ℱ k })
    ⟨k₀, k₀, rfl, hk₀⟩ with ⟨k, hk_eq, hpk⟩
  have hnat : natPiercingNumber ℱ = k := by
    rw [natPiercingNumber_def, piercingNumber_def, hk_eq, ENat.toNat_natCast]
  exact hnat ▸ hpk

/-- Upper-bound characterization of `piercingNumber ℱ`: `τ(ℱ) ≤ k` holds if and only if there
exists a finite set `C` of cardinality at most `k` meeting every member of `ℱ`. -/
theorem piercingNumber_le_natCast_iff {ℱ : Finset (Set α)} {k : ℕ} :
    piercingNumber ℱ ≤ (k : ℕ∞) ↔
      ∃ C : Finset α, C.card ≤ k ∧ ∀ F ∈ ℱ, (F ∩ (C : Set α)).Nonempty := by
  classical
  constructor
  · intro hle
    have hemp : ∅ ∉ ℱ := piercingNumber_ne_top_iff.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
    obtain ⟨C, -, hcard, hhit⟩ := isPiercedByPoints_natPiercingNumber hemp
    exact ⟨C, hcard ▸ Nat.cast_le.mp ((coe_natPiercingNumber hemp).trans_le hle), hhit⟩
  · rintro ⟨C, hcard, hhit⟩
    let C' : Finset α := C.filter fun x ↦ x ∈ ⋃₀ (ℱ : Set (Set α))
    have hsub : (C' : Set α) ⊆ ⋃₀ (ℱ : Set (Set α)) := fun x hx ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hhit' : ∀ F ∈ ℱ, (F ∩ (C' : Set α)).Nonempty := fun F hF ↦ by
      obtain ⟨x, hxF, hxC⟩ := hhit F hF
      exact ⟨x, hxF, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxC, Set.mem_sUnion.mpr ⟨F, hF, hxF⟩⟩)⟩
    exact (piercingNumber_le_of_isPiercedByPoints ⟨C', hsub, rfl, hhit'⟩).trans
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hcard))

/-- Natural-valued upper-bound characterization when `∅ ∉ ℱ`. -/
theorem natPiercingNumber_le_iff {ℱ : Finset (Set α)} {k : ℕ} (hemp : ∅ ∉ ℱ) :
    natPiercingNumber ℱ ≤ k ↔
      ∃ C : Finset α, C.card ≤ k ∧ ∀ F ∈ ℱ, (F ∩ (C : Set α)).Nonempty := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber hemp, piercingNumber_le_natCast_iff]

/-- Monotonicity of `piercingNumber` under subfamily inclusion. -/
theorem piercingNumber_mono {ℱ₁ ℱ₂ : Finset (Set α)} (hsub : ℱ₁ ⊆ ℱ₂) :
    piercingNumber ℱ₁ ≤ piercingNumber ℱ₂ := by
  by_cases hemp : ∅ ∈ ℱ₂
  · rw [piercingNumber_eq_top_iff.mpr hemp]; exact le_top
  · rw [← coe_natPiercingNumber hemp, piercingNumber_le_natCast_iff]
    obtain ⟨C, -, hcard, hhit⟩ := isPiercedByPoints_natPiercingNumber hemp
    exact ⟨C, hcard.le, fun F hF ↦ hhit F (hsub hF)⟩

/-- Any family of nonempty sets has piercing number at most its cardinality. -/
theorem piercingNumber_le_card {ℱ : Finset (Set α)} (hemp : ∅ ∉ ℱ) :
    piercingNumber ℱ ≤ ℱ.card := by
  classical
  rw [piercingNumber_le_natCast_iff]
  have hne : ∀ F : ℱ, F.val.Nonempty := fun F ↦
    Set.ne_empty_iff_nonempty.mp fun heq ↦ hemp (heq ▸ F.property)
  choose pt hpt using hne
  refine ⟨ℱ.attach.image pt, Finset.card_image_le.trans (by simp), fun F hF ↦
    ⟨pt ⟨F, hF⟩, hpt ⟨F, hF⟩,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_attach ℱ ⟨F, hF⟩))⟩⟩

/-- Weak matching–piercing duality: `(matchingNumber ℱ : ℕ∞) ≤ piercingNumber ℱ`. -/
theorem coe_matchingNumber_le_piercingNumber (ℱ : Finset (Set α)) :
    (matchingNumber ℱ : ℕ∞) ≤ piercingNumber ℱ := by
  classical
  by_cases hemp : ∅ ∈ ℱ
  · rw [piercingNumber_eq_top_iff.mpr hemp]; exact le_top
  · rw [← coe_natPiercingNumber hemp, Nat.cast_le, matchingNumber_le_iff]
    obtain ⟨C, -, hcard, hhit⟩ := isPiercedByPoints_natPiercingNumber hemp
    intro ℳ hℳ hdisj
    have hne : ∀ M : ℳ, (M.val ∩ (C : Set α)).Nonempty := fun M ↦ hhit M.val (hℳ M.property)
    choose f hf using hne
    let g : ℳ → C := fun M ↦ ⟨f M, Finset.mem_coe.mp (hf M).2⟩
    have hinj : Function.Injective g := by
      intro M₁ M₂ hEq; by_contra hneM
      have hval : f M₁ = f M₂ := congrArg Subtype.val hEq
      have hM₁M₂ : M₁.val ≠ M₂.val := fun hvalM ↦ hneM (Subtype.ext hvalM)
      exact Set.not_disjoint_iff_nonempty_inter.mpr
        ⟨f M₁, (hf M₁).1, hval ▸ (hf M₂).1⟩ (hdisj M₁.property M₂.property hM₁M₂)
    simpa [hcard] using Fintype.card_le_of_injective g hinj

/-- Natural-valued weak duality when `∅ ∉ ℱ`. -/
theorem matchingNumber_le_natPiercingNumber {ℱ : Finset (Set α)} (hemp : ∅ ∉ ℱ) :
    matchingNumber ℱ ≤ natPiercingNumber ℱ := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber hemp]
  exact coe_matchingNumber_le_piercingNumber ℱ

/-- Pushforward of a finite set family along a map `f : α → β`, taking each `S ∈ ℱ` to `f '' S`. -/
noncomputable def mapFamily (f : α → β) (ℱ : Finset (Set α)) : Finset (Set β) := by
  classical exact ℱ.image (Set.image f)

theorem mapFamily_def (f : α → β) (ℱ : Finset (Set α)) :
    mapFamily f ℱ =
      @Finset.image (Set α) (Set β) (Classical.decEq (Set β)) (Set.image f) ℱ := by rfl

@[simp, grind =] theorem mem_mapFamily_iff {f : α → β} {ℱ : Finset (Set α)} {T : Set β} :
    T ∈ mapFamily f ℱ ↔ ∃ S ∈ ℱ, f '' S = T := by classical simp [mapFamily_def]

@[simp] theorem mapFamily_empty (f : α → β) : mapFamily f (∅ : Finset (Set α)) = ∅ := by
  ext T; simp

@[simp] theorem mapFamily_id (ℱ : Finset (Set α)) : mapFamily id ℱ = ℱ := by ext S; simp

@[simp] theorem mapFamily_comp (g : β → γ) (f : α → β) (ℱ : Finset (Set α)) :
    mapFamily g (mapFamily f ℱ) = mapFamily (g ∘ f) ℱ := by
  ext U; simp only [mem_mapFamily_iff]; constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩; exact ⟨S, hS, (Set.image_image g f S).symm⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨f '' S, ⟨S, hS, rfl⟩, Set.image_image g f S⟩

/-- Pushing forward along a map never increases the cardinality of a finite set family. -/
theorem card_mapFamily_le (f : α → β) (ℱ : Finset (Set α)) :
    (mapFamily f ℱ).card ≤ ℱ.card := by rw [mapFamily_def]; exact Finset.card_image_le

/-- If every set in `ℱ` contains the `f`-image of some set in `𝒢`, then `piercingNumber ℱ ≤
piercingNumber 𝒢`. -/
theorem piercingNumber_le_of_forall_exists_image_subset {f : β → α}
    {ℱ : Finset (Set α)} {𝒢 : Finset (Set β)} (h : ∀ F ∈ ℱ, ∃ G ∈ 𝒢, f '' G ⊆ F) :
    piercingNumber ℱ ≤ piercingNumber 𝒢 := by
  classical
  by_cases hemp : ∅ ∈ 𝒢
  · rw [piercingNumber_eq_top_iff.mpr hemp]; exact le_top
  · rw [← coe_natPiercingNumber hemp, piercingNumber_le_natCast_iff]
    obtain ⟨C, -, hcard, hhit⟩ := isPiercedByPoints_natPiercingNumber hemp
    refine ⟨C.image f, Finset.card_image_le.trans hcard.le, fun F hF ↦ ?_⟩
    obtain ⟨G, hG, hsub⟩ := h F hF; obtain ⟨y, hyG, hyC⟩ := hhit G hG
    exact ⟨f y, hsub (Set.mem_image_of_mem f hyG),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_coe.mp hyC))⟩

/-- If every set in `ℱ` contains some set in `𝒢`, then `piercingNumber ℱ ≤ piercingNumber 𝒢`. -/
theorem piercingNumber_le_of_forall_subset {ℱ 𝒢 : Finset (Set α)}
    (h : ∀ F ∈ ℱ, ∃ G ∈ 𝒢, G ⊆ F) : piercingNumber ℱ ≤ piercingNumber 𝒢 :=
  piercingNumber_le_of_forall_exists_image_subset (f := id) fun F hF ↦
    let ⟨G, hG, hGF⟩ := h F hF; ⟨G, hG, by simpa using hGF⟩

/-- Pushing a set family forward along any map `f : α → β` cannot increase its piercing number. -/
theorem piercingNumber_mapFamily_le (f : α → β) (ℱ : Finset (Set α)) :
    piercingNumber (mapFamily f ℱ) ≤ piercingNumber ℱ :=
  piercingNumber_le_of_forall_exists_image_subset fun _ hT ↦
    let ⟨S, hS, hEq⟩ := mem_mapFamily_iff.mp hT; ⟨S, hS, hEq.subset⟩

/-- `Finset.image` form of pushforward monotonicity for `SetFamily.piercingNumber`. -/
theorem piercingNumber_image_le [DecidableEq (Set β)] (f : α → β) (ℱ : Finset (Set α)) :
    piercingNumber (ℱ.image (Set.image f)) ≤ piercingNumber ℱ := by
  have heq : ℱ.image (Set.image f) = mapFamily f ℱ := by ext T; simp
  exact heq ▸ piercingNumber_mapFamily_le f ℱ

private lemma hasPQProperty_mapFamily_of_equiv (e : α ≃ β)
    {p q : ℕ} {ℱ : Finset (Set α)} (h : HasPQProperty p q ℱ) :
    HasPQProperty p q (mapFamily e ℱ) := by
  classical
  intro 𝒢 h𝒢 hcard
  let pre : Finset (Set α) := 𝒢.image (Set.image e.symm)
  have hpre_sub : pre ⊆ ℱ := fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    obtain ⟨S₀, hS₀, rfl⟩ := mem_mapFamily_iff.mp (h𝒢 hT)
    simpa [Set.image_image] using hS₀
  have hinj : Function.Injective (Set.image e.symm) := Set.image_injective.mpr e.symm.injective
  obtain ⟨ℋ, hℋ, hℋcard, ⟨x, hx⟩⟩ := h pre hpre_sub
    ((Finset.card_image_of_injective 𝒢 hinj).trans hcard)
  have hinj' : Function.Injective (Set.image e) := Set.image_injective.mpr e.injective
  refine ⟨ℋ.image (Set.image e), fun T hT ↦ ?_,
    (Finset.card_image_of_injective ℋ hinj').trans hℋcard, ⟨e x, fun T hT ↦ ?_⟩⟩
  · rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.mp (hℋ hS) with ⟨T₀, hT₀, rfl⟩
    simpa [Set.image_image] using hT₀
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hT) with ⟨S, hS, rfl⟩
    exact Set.mem_image_of_mem e (hx S hS)

/-- Invariance of `SetFamily.HasPQProperty` under any bijection `α ≃ β`. -/
@[simp] theorem hasPQProperty_mapFamily_equiv_iff (e : α ≃ β)
    {p q : ℕ} {ℱ : Finset (Set α)} :
    HasPQProperty p q (mapFamily e ℱ) ↔ HasPQProperty p q ℱ := by
  refine ⟨fun h ↦ ?_, hasPQProperty_mapFamily_of_equiv e⟩
  have h' := hasPQProperty_mapFamily_of_equiv e.symm h
  rwa [mapFamily_comp, Equiv.symm_comp_self, mapFamily_id] at h'

/-- Invariance of `SetFamily.matchingNumber` under any bijection `α ≃ β`. -/
@[simp] theorem matchingNumber_mapFamily_equiv (e : α ≃ β) (ℱ : Finset (Set α)) :
    matchingNumber (mapFamily e ℱ) = matchingNumber ℱ := by
  apply le_antisymm
  · rw [← hasPQProperty_succ_two_iff_matchingNumber_le, hasPQProperty_mapFamily_equiv_iff,
      hasPQProperty_succ_two_iff_matchingNumber_le]
  · rw [← hasPQProperty_succ_two_iff_matchingNumber_le, ← hasPQProperty_mapFamily_equiv_iff e,
      hasPQProperty_succ_two_iff_matchingNumber_le]

private lemma isPiercedByPoints_mapFamily_of_equiv (e : α ≃ β) {ℱ : Finset (Set α)} {k : ℕ}
    (h : IsPiercedByPoints ℱ k) : IsPiercedByPoints (mapFamily e ℱ) k := by
  classical
  obtain ⟨C, hC_sub, hC_card, hhit⟩ := h
  refine ⟨C.image e, fun y hy ↦ ?_,
    (Finset.card_image_of_injective C e.injective).trans hC_card, fun T hT ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hxC, rfl⟩
    obtain ⟨S, hS, hxS⟩ := Set.mem_sUnion.mp (hC_sub (Finset.mem_coe.mpr hxC))
    exact Set.mem_sUnion.mpr ⟨e '' S, mem_mapFamily_iff.mpr ⟨S, hS, rfl⟩,
      Set.mem_image_of_mem e hxS⟩
  · obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT; obtain ⟨x, hxS, hxC⟩ := hhit S hS
    exact ⟨e x, Set.mem_image_of_mem e hxS,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_coe.mp hxC))⟩

/-- Invariance of `SetFamily.IsPiercedByPoints` under any bijection `α ≃ β`. -/
@[simp] theorem isPiercedByPoints_mapFamily_equiv_iff (e : α ≃ β) {ℱ : Finset (Set α)} {k : ℕ} :
    IsPiercedByPoints (mapFamily e ℱ) k ↔ IsPiercedByPoints ℱ k := by
  refine ⟨fun h ↦ ?_, isPiercedByPoints_mapFamily_of_equiv e⟩
  have h' := isPiercedByPoints_mapFamily_of_equiv e.symm h
  rwa [mapFamily_comp, Equiv.symm_comp_self, mapFamily_id] at h'

/-- Invariance of `SetFamily.piercingNumber` under any bijection `α ≃ β`. -/
@[simp] theorem piercingNumber_mapFamily_equiv (e : α ≃ β) (ℱ : Finset (Set α)) :
    piercingNumber (mapFamily e ℱ) = piercingNumber ℱ := by
  apply le_antisymm (piercingNumber_mapFamily_le e ℱ)
  have h := piercingNumber_mapFamily_le e.symm (mapFamily e ℱ)
  rwa [mapFamily_comp, Equiv.symm_comp_self, mapFamily_id] at h

/-- Invariance of `SetFamily.natPiercingNumber` under any bijection `α ≃ β`. -/
@[simp] theorem natPiercingNumber_mapFamily_equiv (e : α ≃ β) (ℱ : Finset (Set α)) :
    natPiercingNumber (mapFamily e ℱ) = natPiercingNumber ℱ := by simp [natPiercingNumber_def]

end PointPiercing

/-! ### 3. Isolated sets and pairwise intersections -/

section IsolatedAndPairwise

variable {α : Type*}

/-- A set `S` is *isolated* in `ℱ` if `S ∈ ℱ` and `S` is disjoint from every other member of
`ℱ`. -/
def IsIsolatedIn (ℱ : Finset (Set α)) (S : Set α) : Prop :=
  S ∈ ℱ ∧ ∀ S' ∈ ℱ, S' ≠ S → Disjoint S S'

theorem isIsolatedIn_def (ℱ : Finset (Set α)) (S : Set α) :
    IsIsolatedIn ℱ S = (S ∈ ℱ ∧ ∀ S' ∈ ℱ, S' ≠ S → Disjoint S S') := by rfl

@[grind =] theorem isIsolatedIn_iff {ℱ : Finset (Set α)} {S : Set α} :
    IsIsolatedIn ℱ S ↔ S ∈ ℱ ∧ ∀ S' ∈ ℱ, S' ≠ S → Disjoint S S' := by rfl

/-- A set family `ℱ` *has no isolated sets* if no member of `ℱ` is isolated in `ℱ`. -/
def HasNoIsolatedSets (ℱ : Finset (Set α)) : Prop := ∀ S ∈ ℱ, ¬ IsIsolatedIn ℱ S

theorem hasNoIsolatedSets_def (ℱ : Finset (Set α)) :
    HasNoIsolatedSets ℱ = (∀ S ∈ ℱ, ¬ IsIsolatedIn ℱ S) := by rfl

/-- `ℱ` has no isolated sets if and only if every `S ∈ ℱ` has nonempty intersection with some
other member `S' ∈ ℱ` (`S' ≠ S`). -/
@[grind =] theorem hasNoIsolatedSets_iff {ℱ : Finset (Set α)} :
    HasNoIsolatedSets ℱ ↔ ∀ S ∈ ℱ, ∃ S' ∈ ℱ, S' ≠ S ∧ (S ∩ S').Nonempty := by
  rw [hasNoIsolatedSets_def]; refine forall₂_congr fun S hS ↦ ?_; rw [isIsolatedIn_iff]
  constructor
  · intro hnot; push Not at hnot; obtain ⟨S', hS', hne, hnd⟩ := hnot hS
    exact ⟨S', hS', hne, Set.not_disjoint_iff_nonempty_inter.mp hnd⟩
  · rintro ⟨S', hS', hne, hinter⟩ ⟨-, hdisj⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hdisj S' hS' hne)

@[simp] theorem hasNoIsolatedSets_empty : HasNoIsolatedSets (∅ : Finset (Set α)) := by
  simp [hasNoIsolatedSets_iff]

/-- A set family without isolated sets never contains the empty set. -/
theorem HasNoIsolatedSets.empty_notMem {ℱ : Finset (Set α)} (h : HasNoIsolatedSets ℱ) :
    ∅ ∉ ℱ := fun hemp ↦ by obtain ⟨_, -, -, _, hx, -⟩ := hasNoIsolatedSets_iff.mp h ∅ hemp; exact hx

/-- Every member of a set family without isolated sets is nonempty. -/
theorem HasNoIsolatedSets.nonempty_of_mem {ℱ : Finset (Set α)} (h : HasNoIsolatedSets ℱ)
    {S : Set α} (hS : S ∈ ℱ) : S.Nonempty :=
  let ⟨_, _, _, hne⟩ := hasNoIsolatedSets_iff.mp h S hS; hne.mono Set.inter_subset_left

/-- The finite family `ℱ'` of nonempty pairwise intersections `S ∩ S'` of distinct sets
`S, S' ∈ ℱ`. -/
noncomputable def pairwiseIntersections (ℱ : Finset (Set α)) : Finset (Set α) := by
  classical exact (ℱ.offDiag.filter fun p ↦ (p.1 ∩ p.2).Nonempty).image fun p ↦ p.1 ∩ p.2

theorem pairwiseIntersections_def [DecidableEq (Set α)] (ℱ : Finset (Set α)) :
    pairwiseIntersections ℱ =
      (ℱ.offDiag.filter fun p ↦ ¬ (p.1 ∩ p.2 = ∅)).image fun p ↦ p.1 ∩ p.2 := by
  classical ext T; simp [pairwiseIntersections, ← ne_eq]

@[simp, grind =] theorem mem_pairwiseIntersections_iff {ℱ : Finset (Set α)} {T : Set α} :
    T ∈ pairwiseIntersections ℱ ↔
      ∃ S ∈ ℱ, ∃ S' ∈ ℱ, S ≠ S' ∧ (S ∩ S').Nonempty ∧ T = S ∩ S' := by
  classical
  dsimp only [pairwiseIntersections]; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨S, S'⟩, hp, rfl⟩; rw [Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨S, hp.1.1, S', hp.1.2.1, hp.1.2.2, hp.2, rfl⟩
  · rintro ⟨S, hS, S', hS', hne, hinter, rfl⟩
    exact ⟨(S, S'), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hS, hS', hne⟩, hinter⟩, rfl⟩

@[simp] theorem pairwiseIntersections_empty :
    pairwiseIntersections (∅ : Finset (Set α)) = ∅ := by ext T; simp

/-- Every member of `pairwiseIntersections ℱ` is nonempty. -/
theorem nonempty_of_mem_pairwiseIntersections {ℱ : Finset (Set α)} {T : Set α}
    (hT : T ∈ pairwiseIntersections ℱ) : T.Nonempty := by
  obtain ⟨_, -, _, -, -, hne, rfl⟩ := mem_pairwiseIntersections_iff.mp hT; exact hne

/-- The empty set never belongs to `pairwiseIntersections ℱ`. -/
theorem empty_notMem_pairwiseIntersections (ℱ : Finset (Set α)) :
    ∅ ∉ pairwiseIntersections ℱ := fun h ↦
  Set.not_nonempty_empty (nonempty_of_mem_pairwiseIntersections h)

/-- In a Hausdorff space, pairwise intersections of compact members of `ℱ` are compact. -/
theorem isCompact_of_mem_pairwiseIntersections [TopologicalSpace α] [T2Space α]
    {ℱ : Finset (Set α)} (hcomp : ∀ S ∈ ℱ, IsCompact S) {T : Set α}
    (hT : T ∈ pairwiseIntersections ℱ) : IsCompact T := by
  obtain ⟨S, hS, S', hS', -, -, rfl⟩ := mem_pairwiseIntersections_iff.mp hT
  exact (hcomp S hS).inter (hcomp S' hS')

/-- Pairwise intersections of convex members of `ℱ` are convex. -/
theorem convex_of_mem_pairwiseIntersections {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] {ℱ : Finset (Set E)} (hconv : ∀ S ∈ ℱ, Convex 𝕜 S) {T : Set E}
    (hT : T ∈ pairwiseIntersections ℱ) : Convex 𝕜 T := by
  obtain ⟨S, hS, S', hS', -, -, rfl⟩ := mem_pairwiseIntersections_iff.mp hT
  exact (hconv S hS).inter (hconv S' hS')

/-- The finite family of all nonempty intersections `S ∩ S'` with `S, S' ∈ ℱ` (allowing
`S = S'`). -/
noncomputable def allNonemptyIntersections (ℱ : Finset (Set α)) : Finset (Set α) := by
  classical exact ((ℱ ×ˢ ℱ).filter fun p ↦ (p.1 ∩ p.2).Nonempty).image fun p ↦ p.1 ∩ p.2

theorem allNonemptyIntersections_def [DecidableEq (Set α)] (ℱ : Finset (Set α)) :
    allNonemptyIntersections ℱ =
      ((ℱ ×ˢ ℱ).filter fun p ↦ ¬ (p.1 ∩ p.2 = ∅)).image fun p ↦ p.1 ∩ p.2 := by
  classical ext T; simp [allNonemptyIntersections, ← ne_eq]

@[simp, grind =] theorem mem_allNonemptyIntersections_iff {ℱ : Finset (Set α)} {T : Set α} :
    T ∈ allNonemptyIntersections ℱ ↔
      ∃ S ∈ ℱ, ∃ S' ∈ ℱ, (S ∩ S').Nonempty ∧ T = S ∩ S' := by
  classical
  dsimp only [allNonemptyIntersections]; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨S, S'⟩, hp, rfl⟩; rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨S, hp.1.1, S', hp.1.2, hp.2, rfl⟩
  · rintro ⟨S, hS, S', hS', hinter, rfl⟩
    exact ⟨(S, S'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, hS'⟩, hinter⟩, rfl⟩

@[simp] theorem allNonemptyIntersections_empty :
    allNonemptyIntersections (∅ : Finset (Set α)) = ∅ := by ext T; simp

/-- Distinct-pair nonempty intersections form a subfamily of all nonempty two-fold intersections. -/
theorem pairwiseIntersections_subset_allNonemptyIntersections (ℱ : Finset (Set α)) :
    pairwiseIntersections ℱ ⊆ allNonemptyIntersections ℱ := fun _ hT ↦ by
  obtain ⟨S, hS, S', hS', -, hne, rfl⟩ := mem_pairwiseIntersections_iff.mp hT
  exact mem_allNonemptyIntersections_iff.mpr ⟨S, hS, S', hS', hne, rfl⟩

/-- Every member of `allNonemptyIntersections ℱ` is nonempty. -/
theorem nonempty_of_mem_allNonemptyIntersections {ℱ : Finset (Set α)} {T : Set α}
    (hT : T ∈ allNonemptyIntersections ℱ) : T.Nonempty := by
  obtain ⟨_, -, _, -, hne, rfl⟩ := mem_allNonemptyIntersections_iff.mp hT; exact hne

/-- When `ℱ` has no isolated sets, `pairwiseIntersections ℱ` has the `(r + 1, 2)` property if and
only if `allNonemptyIntersections ℱ` has the `(r + 1, 2)` property. -/
theorem hasPQProperty_succ_two_pairwiseIntersections_iff_allNonemptyIntersections
    {r : ℕ} {ℱ : Finset (Set α)} (hno : HasNoIsolatedSets ℱ) :
    HasPQProperty (r + 1) 2 (pairwiseIntersections ℱ) ↔
      HasPQProperty (r + 1) 2 (allNonemptyIntersections ℱ) := by
  classical
  refine ⟨?_, fun h ↦ h.mono_family (pairwiseIntersections_subset_allNonemptyIntersections ℱ)⟩
  rw [hasPQProperty_succ_two_iff_matchingNumber_le, hasPQProperty_succ_two_iff_matchingNumber_le]
  intro hr; rw [matchingNumber_le_iff]; intro ℳ hℳ hdisj
  have hex : ∀ T : ℳ, ∃ P ∈ pairwiseIntersections ℱ, P ⊆ T.val := fun T ↦ by
    obtain ⟨S, hS, S', hS', hne, hEq⟩ := mem_allNonemptyIntersections_iff.mp (hℳ T.property)
    by_cases hSS' : S = S'
    · subst hSS'
      obtain ⟨U, hU, hUS, hSU⟩ := hasNoIsolatedSets_iff.mp hno S hS
      exact ⟨S ∩ U, mem_pairwiseIntersections_iff.mpr ⟨S, hS, U, hU, hUS.symm, hSU, rfl⟩,
        hEq.symm ▸ (Set.inter_self S).symm ▸ Set.inter_subset_left⟩
    · exact ⟨T.val, mem_pairwiseIntersections_iff.mpr ⟨S, hS, S', hS', hSS', hne, hEq⟩,
        Set.Subset.rfl⟩
  choose f hf_mem hf_sub using hex
  let ℳ' : Finset (Set α) := ℳ.attach.image f
  have hℳ'_sub : ℳ' ⊆ pairwiseIntersections ℱ := fun P hP ↦ by
    rcases Finset.mem_image.mp hP with ⟨T, -, rfl⟩; exact hf_mem T
  have hinj : Function.Injective f := fun T₁ T₂ hEq ↦ by
    by_contra hneT
    have hval : T₁.val ≠ T₂.val := fun hv ↦ hneT (Subtype.ext hv)
    have hd : Disjoint (f T₁) (f T₂) :=
      (hdisj T₁.property T₂.property hval).mono (hf_sub T₁) (hf_sub T₂)
    rw [hEq, disjoint_self] at hd
    exact Set.not_nonempty_empty (hd ▸ nonempty_of_mem_pairwiseIntersections (hf_mem T₂))
  have hℳ'_disj : (ℳ' : Set (Set α)).Pairwise Disjoint := fun P₁ hP₁ P₂ hP₂ hneP ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP₁) with ⟨T₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hP₂) with ⟨T₂, -, rfl⟩
    exact (hdisj T₁.property T₂.property fun hv ↦ hneP (congrArg f (Subtype.ext hv))).mono
      (hf_sub T₁) (hf_sub T₂)
  have hcard_eq : ℳ'.card = ℳ.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact hcard_eq ▸ (card_le_matchingNumber_of_pairwiseDisjoint hℳ'_sub hℳ'_disj).trans hr

/-- If `ℱ` has the `(p + 1, 2)` property and `L` meets every member of `pairwiseIntersections ℱ`,
then any family `𝒢` of intersections `S ∩ L` (`S ∈ ℱ`) also has the `(p + 1, 2)` property. -/
theorem hasPQProperty_succ_two_of_pierces_pairwiseIntersections
    {p : ℕ} {ℱ 𝒢 : Finset (Set α)} {L : Set α} (hpq : HasPQProperty (p + 1) 2 ℱ)
    (hpierce : ∀ T ∈ pairwiseIntersections ℱ, (T ∩ L).Nonempty)
    (h𝒢 : ∀ G ∈ 𝒢, ∃ S ∈ ℱ, G = S ∩ L) : HasPQProperty (p + 1) 2 𝒢 := by
  classical
  rw [hasPQProperty_succ_two_iff_matchingNumber_le] at hpq ⊢
  rw [matchingNumber_le_iff]; intro ℳ hℳ hdisj
  choose g hg_mem hg_eq using fun M : ℳ ↦ h𝒢 M.val (hℳ M.property)
  have hinj : Function.Injective g := fun M₁ M₂ hEq ↦
    Subtype.ext (by rw [hg_eq M₁, hg_eq M₂, hEq])
  let 𝒩 : Finset (Set α) := ℳ.attach.image g
  have h𝒩_sub : 𝒩 ⊆ ℱ := fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨M, -, rfl⟩; exact hg_mem M
  have h𝒩_disj : (𝒩 : Set (Set α)).Pairwise Disjoint := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨M₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨M₂, -, rfl⟩
    by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
    obtain ⟨x, ⟨hx₁, hx₂⟩, hxL⟩ := hpierce (g M₁ ∩ g M₂)
      (mem_pairwiseIntersections_iff.mpr ⟨g M₁, hg_mem M₁, g M₂, hg_mem M₂, hneS, hnd, rfl⟩)
    exact Set.not_disjoint_iff_nonempty_inter.mpr
      ⟨x, (hg_eq M₁).symm ▸ ⟨hx₁, hxL⟩, (hg_eq M₂).symm ▸ ⟨hx₂, hxL⟩⟩
      (hdisj M₁.property M₂.property fun hv ↦ hneS (congrArg g (Subtype.ext hv)))
  have hcard : 𝒩.card = ℳ.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact hcard ▸ (card_le_matchingNumber_of_pairwiseDisjoint h𝒩_sub h𝒩_disj).trans hpq

end IsolatedAndPairwise

/-! ### 4. Concrete finite hypergraph witnesses -/

section Witnesses

/-- The singleton empty-set family `{∅}` cannot be pierced by `k` points for any `k : ℕ`. -/
theorem not_isPiercedByPoints_singleton_empty (α : Type*) (k : ℕ) :
    ¬ IsPiercedByPoints ({∅} : Finset (Set α)) k :=
  not_isPiercedByPoints_of_empty_mem (Finset.mem_singleton_self ∅) k

/-- The three two-element subsets `{{0, 1}, {1, 2}, {0, 2}}` of `Fin 3`, forming a finite
2-uniform hypergraph without isolated sets with `matchingNumber = 1` and `piercingNumber = 2`. -/
noncomputable def finThreePairFamily : Finset (Set (Fin 3)) := by
  classical exact {{0, 1}, {1, 2}, {0, 2}}

theorem finThreePairFamily_def [DecidableEq (Set (Fin 3))] :
    finThreePairFamily = {{0, 1}, {1, 2}, {0, 2}} := by
  classical ext S; simp [finThreePairFamily]

@[simp, grind =] theorem mem_finThreePairFamily_iff {S : Set (Fin 3)} :
    S ∈ finThreePairFamily ↔ S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 2} := by
  classical simp [finThreePairFamily]

/-- `SetFamily.finThreePairFamily` has no isolated sets, satisfies the `(2, 2)` property, and has
`matchingNumber = 1` strictly less than `piercingNumber = 2` (`natPiercingNumber = 2`). -/
theorem piercingNumber_finThreePairFamily :
    HasNoIsolatedSets finThreePairFamily ∧
      HasPQProperty 2 2 finThreePairFamily ∧
      matchingNumber finThreePairFamily = 1 ∧
      piercingNumber finThreePairFamily = 2 ∧ natPiercingNumber finThreePairFamily = 2 := by
  classical
  have h01_ne_12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ Set.mem_insert 0 {1}; simp at h0
  have h01_ne_02 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      h ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    simp at h1
  have hinter : ∀ A ∈ finThreePairFamily, ∀ B ∈ finThreePairFamily, (A ∩ B).Nonempty :=
    fun A hA B hB ↦ by
      rcases mem_finThreePairFamily_iff.mp hA with rfl | rfl | rfl <;>
        rcases mem_finThreePairFamily_iff.mp hB with rfl | rfl | rfl <;>
        (first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
               | exact ⟨2, by decide, by decide⟩)
  have hnoIso : HasNoIsolatedSets finThreePairFamily := by
    rw [hasNoIsolatedSets_iff]; intro S hS
    rcases mem_finThreePairFamily_iff.mp hS with rfl | rfl | rfl
    · exact ⟨{1, 2}, mem_finThreePairFamily_iff.mpr (Or.inr (Or.inl rfl)),
        h01_ne_12.symm, ⟨1, by decide, by decide⟩⟩
    · exact ⟨{0, 1}, mem_finThreePairFamily_iff.mpr (Or.inl rfl),
        h01_ne_12, ⟨1, by decide, by decide⟩⟩
    · exact ⟨{0, 1}, mem_finThreePairFamily_iff.mpr (Or.inl rfl),
        h01_ne_02, ⟨0, by decide, by decide⟩⟩
  have hpq : HasPQProperty 2 2 finThreePairFamily := by
    rw [hasPQProperty_iff]; intro 𝒢 h𝒢 hcard; obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨{A, B}, Finset.Subset.refl _, Finset.card_pair hAB,
      by simpa using hinter A (h𝒢 (Finset.mem_insert_self A {B})) B (h𝒢 (by simp))⟩
  have hmatch : matchingNumber finThreePairFamily = 1 := by
    apply le_antisymm (hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq)
    have hsub : ({{0, 1}} : Finset (Set (Fin 3))) ⊆ finThreePairFamily := fun S hS ↦ by
      rw [Finset.mem_singleton.mp hS]; exact mem_finThreePairFamily_iff.mpr (Or.inl rfl)
    simpa using card_le_matchingNumber_of_pairwiseDisjoint hsub (by simp)
  have hτ_le2 : piercingNumber finThreePairFamily ≤ (2 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]
    refine ⟨{0, 1}, (Finset.card_insert_le _ _).trans (by simp), fun F hF ↦ ?_⟩
    rcases mem_finThreePairFamily_iff.mp hF with rfl | rfl | rfl <;>
      first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
  have hτ_not1 : ¬ piercingNumber finThreePairFamily ≤ (1 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]; rintro ⟨C, hcard, hhit⟩
    obtain ⟨x₁, hx₁F, hx₁C⟩ := hhit {0, 1} (mem_finThreePairFamily_iff.mpr (Or.inl rfl))
    obtain ⟨x₂, hx₂F, hx₂C⟩ := hhit {1, 2} (mem_finThreePairFamily_iff.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨x₃, hx₃F, hx₃C⟩ := hhit {0, 2} (mem_finThreePairFamily_iff.mpr (Or.inr (Or.inr rfl)))
    have hsub := Finset.card_le_one.mp hcard
    have h12 : x₁ = x₂ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₂ (Finset.mem_coe.mp hx₂C)
    have h13 : x₁ = x₃ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₃ (Finset.mem_coe.mp hx₃C)
    rw [← h12] at hx₂F; rw [← h13] at hx₃F
    fin_cases x₁ <;> simp at hx₁F hx₂F hx₃F
  have hτ_eq2 : piercingNumber finThreePairFamily = 2 := by
    apply le_antisymm hτ_le2; by_contra! hlt
    rw [← coe_natPiercingNumber hnoIso.empty_notMem] at hlt hτ_not1
    have hlt_nat : natPiercingNumber finThreePairFamily < 2 := by exact_mod_cast hlt
    exact hτ_not1 (by exact_mod_cast Nat.le_of_lt_succ hlt_nat)
  exact ⟨hnoIso, hpq, hmatch, hτ_eq2, by rw [natPiercingNumber_def, hτ_eq2]; rfl⟩

end Witnesses

end SetFamily
