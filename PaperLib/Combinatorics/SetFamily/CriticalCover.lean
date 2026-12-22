module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Covering Numbers of Finite Set Families and Critical Down-Sets

This module develops covering numbers `Finset.coveringNum` for finite set families
`ℋ : Finset (Finset α)`, downward-closed restrictions `Finset.inducedFamily` and
`Finset.downwardClosure`, the pair graph `Finset.pairGraph` / `Finset.pairGraphOn`,
critical downward-closed covering families (`Finset.IsCriticalCover`), minimum-size
disjoint partitions, extraction of critical induced sub-families of prescribed covering
number, and connected-component decomposition of critical covers.

## Main declarations

- `Finset.IsFamilyCover`, `Finset.IsCoveredBy`, `Finset.coveringNum`: covers and covering
  numbers of a finite set `V` by a finite set family `ℋ`.
- `Finset.inducedFamily`, `Finset.downwardClosure`: restriction of a family to subsets of `U`
  and downward closure of a finite family.
- `Finset.pairGraph`, `Finset.pairGraphOn`: the pair graph `G(ℋ)` with edges `{u, v} ∈ ℋ`
  and its restriction to `V`.
- `Finset.IsCriticalCover`: critical downward-closed covering family on `V`.
- `Finset.exists_partition_card_eq_coveringNum`: every downward-closed cover admits a
  minimum-size partition of `V` into nonempty sets.
- `Finset.exists_subset_isCriticalCover`: extraction of a critical induced sub-family of
  prescribed covering number `r + 1`.
- `Finset.isCriticalCover_components`: decomposition of a critical down-set into connected
  components of its pair graph.
- `Finset.singletonCoverFamilyFin2`, `Finset.isCriticalCover_singletonCoverFamilyFin2`,
  `Finset.not_isCriticalCover_empty_fin2`: non-vacuity and non-tautology witnesses on `Fin 2`.
-/

@[expose] public section

namespace Finset

section BasicDefs

variable {α : Type*}

/-- A sub-family `𝒞 ⊆ ℋ` covers a finite set `V` if every element of `V` belongs to some
member of `𝒞`. -/
def IsFamilyCover (ℋ : Finset (Finset α)) (V : Finset α) (𝒞 : Finset (Finset α)) : Prop :=
  𝒞 ⊆ ℋ ∧ ∀ v ∈ V, ∃ Q ∈ 𝒞, v ∈ Q

lemma isFamilyCover_def (ℋ : Finset (Finset α)) (V : Finset α) (𝒞 : Finset (Finset α)) :
    ℋ.IsFamilyCover V 𝒞 ↔ 𝒞 ⊆ ℋ ∧ ∀ v ∈ V, ∃ Q ∈ 𝒞, v ∈ Q := Iff.rfl

lemma isFamilyCover_iff_biUnion [DecidableEq α] (ℋ : Finset (Finset α)) (V : Finset α)
    (𝒞 : Finset (Finset α)) :
    ℋ.IsFamilyCover V 𝒞 ↔ 𝒞 ⊆ ℋ ∧ V ⊆ 𝒞.biUnion id := by
  simp [IsFamilyCover, subset_iff, mem_biUnion]

/-- A finite set `V` is covered by `ℋ` if every element of `V` belongs to some member of `ℋ`. -/
def IsCoveredBy (ℋ : Finset (Finset α)) (V : Finset α) : Prop :=
  ∀ v ∈ V, ∃ Q ∈ ℋ, v ∈ Q

lemma isCoveredBy_def (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.IsCoveredBy V ↔ ∀ v ∈ V, ∃ Q ∈ ℋ, v ∈ Q := Iff.rfl

lemma isCoveredBy_iff_biUnion [DecidableEq α] (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.IsCoveredBy V ↔ V ⊆ ℋ.biUnion id := by simp [IsCoveredBy, subset_iff, mem_biUnion]

@[simp] lemma isFamilyCover_empty_right (ℋ : Finset (Finset α)) (𝒞 : Finset (Finset α)) :
    ℋ.IsFamilyCover ∅ 𝒞 ↔ 𝒞 ⊆ ℋ := by simp [IsFamilyCover]

@[simp] lemma isCoveredBy_empty_right (ℋ : Finset (Finset α)) : ℋ.IsCoveredBy ∅ := by
  simp [IsCoveredBy]

lemma isCoveredBy_iff_exists_isFamilyCover (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.IsCoveredBy V ↔ ∃ 𝒞, ℋ.IsFamilyCover V 𝒞 :=
  ⟨fun h ↦ ⟨ℋ, Subset.rfl, h⟩, fun ⟨_, hsub, hcov⟩ v hv ↦ by
    obtain ⟨Q, hQ, hvQ⟩ := hcov v hv; exact ⟨Q, hsub hQ, hvQ⟩⟩

lemma IsFamilyCover.mono_left {ℋ₁ ℋ₂ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (hsub : ℋ₁ ⊆ ℋ₂) (h : ℋ₁.IsFamilyCover V 𝒞) :
    ℋ₂.IsFamilyCover V 𝒞 := ⟨h.1.trans hsub, h.2⟩

lemma IsFamilyCover.mono_right {ℋ : Finset (Finset α)} {V₁ V₂ : Finset α}
    {𝒞 : Finset (Finset α)} (hsub : V₁ ⊆ V₂) (h : ℋ.IsFamilyCover V₂ 𝒞) :
    ℋ.IsFamilyCover V₁ 𝒞 := ⟨h.1, fun v hv ↦ h.2 v (hsub hv)⟩

lemma IsFamilyCover.isCoveredBy {ℋ : Finset (Finset α)} {V : Finset α}
    {𝒞 : Finset (Finset α)} (h : ℋ.IsFamilyCover V 𝒞) : ℋ.IsCoveredBy V :=
  (isCoveredBy_iff_exists_isFamilyCover ℋ V).mpr ⟨𝒞, h⟩

/-- The covering number `κ(ℋ, V)`: minimum size of a sub-family `𝒞 ⊆ ℋ` covering `V`,
defaulting to `0` when `¬ ℋ.IsCoveredBy V`. -/
noncomputable def coveringNum (ℋ : Finset (Finset α)) (V : Finset α) : ℕ :=
  sInf {k : ℕ | ∃ 𝒞, ℋ.IsFamilyCover V 𝒞 ∧ 𝒞.card = k}

lemma coveringNum_def (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.coveringNum V = sInf {k : ℕ | ∃ 𝒞, ℋ.IsFamilyCover V 𝒞 ∧ 𝒞.card = k} := rfl

lemma coveringNum_le_card {ℋ : Finset (Finset α)} {V : Finset α} {𝒞 : Finset (Finset α)}
    (h : ℋ.IsFamilyCover V 𝒞) :
    ℋ.coveringNum V ≤ 𝒞.card := Nat.sInf_le ⟨𝒞, h, rfl⟩

/-- When `ℋ` covers `V`, there exists a cover `𝒞 ⊆ ℋ` of `V` attaining `coveringNum`. -/
theorem exists_isFamilyCover_card_eq_coveringNum {ℋ : Finset (Finset α)} {V : Finset α}
    (h : ℋ.IsCoveredBy V) :
    ∃ 𝒞, ℋ.IsFamilyCover V 𝒞 ∧ 𝒞.card = ℋ.coveringNum V :=
  Nat.sInf_mem (s := {k : ℕ | ∃ 𝒞, ℋ.IsFamilyCover V 𝒞 ∧ 𝒞.card = k})
    ⟨ℋ.card, ℋ, ⟨Subset.rfl, h⟩, rfl⟩

lemma le_coveringNum_iff {ℋ : Finset (Finset α)} {V : Finset α} {k : ℕ}
    (h : ℋ.IsCoveredBy V) :
    k ≤ ℋ.coveringNum V ↔ ∀ 𝒞, ℋ.IsFamilyCover V 𝒞 → k ≤ 𝒞.card :=
  ⟨fun hk _ h𝒞 ↦ hk.trans (coveringNum_le_card h𝒞), fun hle ↦ by
    obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum h
    exact hcard ▸ hle 𝒞 h𝒞⟩

@[simp] lemma coveringNum_empty_right (ℋ : Finset (Finset α)) : ℋ.coveringNum ∅ = 0 :=
  Nat.eq_zero_of_le_zero (coveringNum_le_card (𝒞 := ∅) ⟨empty_subset ℋ, by simp⟩)

lemma coveringNum_eq_zero_iff {ℋ : Finset (Finset α)} {V : Finset α} (h : ℋ.IsCoveredBy V) :
    ℋ.coveringNum V = 0 ↔ V = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hV ↦ hV ▸ coveringNum_empty_right ℋ⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum h
  rw [h0, card_eq_zero] at hcard; subst hcard
  exact eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    obtain ⟨Q, hQ, _⟩ := h𝒞.2 v hv; exact notMem_empty Q hQ

lemma coveringNum_pos_of_nonempty {ℋ : Finset (Finset α)} {V : Finset α}
    (h : ℋ.IsCoveredBy V) (hne : V.Nonempty) : 0 < ℋ.coveringNum V :=
  Nat.pos_of_ne_zero fun h0 ↦ hne.ne_empty ((coveringNum_eq_zero_iff h).mp h0)

lemma coveringNum_mono_left {ℋ₁ ℋ₂ : Finset (Finset α)} {V : Finset α}
    (hsub : ℋ₁ ⊆ ℋ₂) (hcov : ℋ₁.IsCoveredBy V) :
    ℋ₂.coveringNum V ≤ ℋ₁.coveringNum V := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov
  exact hcard ▸ coveringNum_le_card (h𝒞.mono_left hsub)

lemma coveringNum_mono_right {ℋ : Finset (Finset α)} {V₁ V₂ : Finset α}
    (hsub : V₁ ⊆ V₂) (hcov : ℋ.IsCoveredBy V₂) :
    ℋ.coveringNum V₁ ≤ ℋ.coveringNum V₂ := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov
  exact hcard ▸ coveringNum_le_card (h𝒞.mono_right hsub)

/-- The sub-family of `ℋ` consisting of all sets contained in `U`. -/
noncomputable def inducedFamily (ℋ : Finset (Finset α)) (U : Finset α) :
    Finset (Finset α) := by
  classical exact ℋ.filter (· ⊆ U)

@[simp]
lemma mem_inducedFamily {ℋ : Finset (Finset α)} {U Q : Finset α} :
    Q ∈ ℋ.inducedFamily U ↔ Q ∈ ℋ ∧ Q ⊆ U := by classical simp [inducedFamily]

lemma inducedFamily_def (ℋ : Finset (Finset α)) (U : Finset α) :
    ℋ.inducedFamily U = @Finset.filter (Finset α) (· ⊆ U) (Classical.decPred _) ℋ := by
  ext Q; simp

lemma inducedFamily_subset (ℋ : Finset (Finset α)) (U : Finset α) :
    ℋ.inducedFamily U ⊆ ℋ := fun _ h ↦ (mem_inducedFamily.mp h).1

lemma inducedFamily_inducedFamily (ℋ : Finset (Finset α)) {U₁ U₂ : Finset α}
    (h : U₁ ⊆ U₂) :
    (ℋ.inducedFamily U₂).inducedFamily U₁ = ℋ.inducedFamily U₁ := by
  ext Q; simp only [mem_inducedFamily]
  exact ⟨fun ⟨⟨hQ, _⟩, h1⟩ ↦ ⟨hQ, h1⟩,
    fun ⟨hQ, h1⟩ ↦ ⟨⟨hQ, h1.trans h⟩, h1⟩⟩

lemma isLowerSet_inducedFamily {ℋ : Finset (Finset α)} {U : Finset α}
    (hlow : IsLowerSet (ℋ : Set (Finset α))) :
    IsLowerSet (ℋ.inducedFamily U : Set (Finset α)) := fun _ _ hBA hA ↦ by
  rw [mem_coe, mem_inducedFamily] at hA ⊢; exact ⟨hlow hBA hA.1, hBA.trans hA.2⟩

lemma isCoveredBy_inducedFamily_of_isLowerSet {ℋ : Finset (Finset α)} {U : Finset α}
    (hlow : IsLowerSet (ℋ : Set (Finset α))) (hcov : ℋ.IsCoveredBy U) :
    (ℋ.inducedFamily U).IsCoveredBy U := fun v hv ↦ by
  obtain ⟨Q, hQ, hvQ⟩ := hcov v hv
  exact ⟨{v}, mem_inducedFamily.mpr ⟨hlow (singleton_subset_iff.mpr hvQ) hQ,
    singleton_subset_iff.mpr hv⟩, mem_singleton_self v⟩

lemma coveringNum_inducedFamily_eq_of_isLowerSet {ℋ : Finset (Finset α)} {U : Finset α}
    (hlow : IsLowerSet (ℋ : Set (Finset α))) (hcov : ℋ.IsCoveredBy U) :
    (ℋ.inducedFamily U).coveringNum U = ℋ.coveringNum U := by
  classical
  refine le_antisymm ?_ (coveringNum_mono_left (inducedFamily_subset ℋ U)
    (isCoveredBy_inducedFamily_of_isLowerSet hlow hcov))
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov
  have hcov' : (ℋ.inducedFamily U).IsFamilyCover U (𝒞.image (· ∩ U)) :=
    ⟨fun P hP ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
      exact mem_inducedFamily.mpr ⟨hlow inter_subset_left (h𝒞.1 hQ), inter_subset_right⟩,
    fun v hv ↦ by
      obtain ⟨Q, hQ, hvQ⟩ := h𝒞.2 v hv
      exact ⟨Q ∩ U, mem_image_of_mem _ hQ, mem_inter.mpr ⟨hvQ, hv⟩⟩⟩
  exact (coveringNum_le_card hcov').trans (card_image_le.trans_eq hcard)

/-- The downward closure of a finite set family `𝒢`: all subsets of members of `𝒢`. -/
noncomputable def downwardClosure (𝒢 : Finset (Finset α)) : Finset (Finset α) := by
  classical exact 𝒢.biUnion Finset.powerset

@[simp]
lemma mem_downwardClosure {𝒢 : Finset (Finset α)} {Q : Finset α} :
    Q ∈ 𝒢.downwardClosure ↔ ∃ A ∈ 𝒢, Q ⊆ A := by classical simp [downwardClosure]

lemma downwardClosure_def (𝒢 : Finset (Finset α)) :
    𝒢.downwardClosure =
      @Finset.biUnion (Finset α) (Finset α) (Classical.decEq _) 𝒢 powerset := by
  ext Q; simp

lemma subset_downwardClosure (𝒢 : Finset (Finset α)) : 𝒢 ⊆ 𝒢.downwardClosure :=
  fun A hA ↦ mem_downwardClosure.mpr ⟨A, hA, Subset.rfl⟩

lemma isLowerSet_downwardClosure (𝒢 : Finset (Finset α)) :
    IsLowerSet (𝒢.downwardClosure : Set (Finset α)) := fun _ _ hBA hA ↦ by
  rw [mem_coe, mem_downwardClosure] at hA ⊢
  obtain ⟨C, hC, hAC⟩ := hA; exact ⟨C, hC, hBA.trans hAC⟩

/-- Taking the downward closure does not change the covering number of a covered set `V`. -/
theorem coveringNum_downwardClosure {𝒢 : Finset (Finset α)} {V : Finset α}
    (hcov : 𝒢.IsCoveredBy V) : 𝒢.downwardClosure.coveringNum V = 𝒢.coveringNum V := by
  classical
  refine le_antisymm (coveringNum_mono_left (subset_downwardClosure 𝒢) hcov) ?_
  have hcov' : 𝒢.downwardClosure.IsCoveredBy V := fun v hv ↦ by
    obtain ⟨A, hA, hvA⟩ := hcov v hv; exact ⟨A, subset_downwardClosure 𝒢 hA, hvA⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov'
  let f : Finset α → Finset α := fun Q ↦ if h : ∃ A ∈ 𝒢, Q ⊆ A then h.choose else Q
  have hf_spec : ∀ Q ∈ 𝒞, f Q ∈ 𝒢 ∧ Q ⊆ f Q := fun Q hQ ↦ by
    have hex : ∃ A ∈ 𝒢, Q ⊆ A := mem_downwardClosure.mp (h𝒞.1 hQ)
    simpa [f, hex] using hex.choose_spec
  have hcovG : 𝒢.IsFamilyCover V (𝒞.image f) :=
    ⟨fun P hP ↦ by obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP; exact (hf_spec Q hQ).1,
     fun v hv ↦ by
      obtain ⟨Q, hQ, hvQ⟩ := h𝒞.2 v hv
      exact ⟨f Q, mem_image_of_mem f hQ, (hf_spec Q hQ).2 hvQ⟩⟩
  exact (coveringNum_le_card hcovG).trans (card_image_le.trans_eq hcard)

/-- The pair graph `G(ℋ)` on `α`: distinct vertices `u, v` are adjacent iff `{u, v} ∈ ℋ`. -/
def pairGraph (ℋ : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ Q ∈ ℋ, ∀ x, x ∈ Q ↔ x = u ∨ x = v
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.imp fun _ ⟨hQ, hiff⟩ ↦ ⟨hQ, fun x ↦ (hiff x).trans or_comm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma pairGraph_adj_def (ℋ : Finset (Finset α)) (u v : α) :
    ℋ.pairGraph.Adj u v ↔
      u ≠ v ∧ ∃ Q ∈ ℋ, ∀ x, x ∈ Q ↔ x = u ∨ x = v := Iff.rfl

@[simp]
lemma pairGraph_adj [DecidableEq α] (ℋ : Finset (Finset α)) (u v : α) :
    ℋ.pairGraph.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset α) ∈ ℋ := by
  refine ⟨fun ⟨hne, Q, hQ, hiff⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨hne, {u, v}, hmem, fun x ↦ by simp⟩⟩
  have hEq : ({u, v} : Finset α) = Q := by ext x; simp [hiff]
  exact hEq ▸ hQ

/-- The pair graph of `ℋ` induced on a finite vertex subset `V : Finset α`. -/
def pairGraphOn (ℋ : Finset (Finset α)) (V : Finset α) : SimpleGraph V :=
  ℋ.pairGraph.induce (V : Set α)

lemma pairGraphOn_def (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.pairGraphOn V = ℋ.pairGraph.induce (V : Set α) := rfl

@[simp]
lemma pairGraphOn_adj [DecidableEq α] (ℋ : Finset (Finset α)) (V : Finset α) (u v : V) :
    (ℋ.pairGraphOn V).Adj u v ↔ u.val ≠ v.val ∧ ({u.val, v.val} : Finset α) ∈ ℋ := by
  simp [pairGraphOn]

lemma pairGraphOn_inducedFamily (ℋ : Finset (Finset α)) (U : Finset α) :
    (ℋ.inducedFamily U).pairGraphOn U = ℋ.pairGraphOn U := by
  classical
  ext u v
  simp only [pairGraphOn_adj, mem_inducedFamily, and_congr_right_iff]
  intro _
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hx ↦ ?_⟩⟩
  rcases mem_insert.mp hx with rfl | hx'
  · exact u.property
  · exact (mem_singleton.mp hx') ▸ v.property

/-- A finite set family `ℋ` is a critical cover of `V` if `ℋ` is downward-closed, every
member of `ℋ` is contained in `V`, `ℋ` covers `V`, and deleting any single element `v ∈ V`
strictly lowers the covering number by `1`. -/
def IsCriticalCover (ℋ : Finset (Finset α)) (V : Finset α) : Prop :=
  IsLowerSet (ℋ : Set (Finset α)) ∧
  (∀ Q ∈ ℋ, Q ⊆ V) ∧
  ℋ.IsCoveredBy V ∧
  by classical exact ∀ v ∈ V,
    (ℋ.inducedFamily (V.erase v)).coveringNum (V.erase v) + 1 = ℋ.coveringNum V

lemma isCriticalCover_iff [DecidableEq α] (ℋ : Finset (Finset α)) (V : Finset α) :
    ℋ.IsCriticalCover V ↔
      IsLowerSet (ℋ : Set (Finset α)) ∧
      (∀ Q ∈ ℋ, Q ⊆ V) ∧
      ℋ.IsCoveredBy V ∧
      ∀ v ∈ V,
        (ℋ.inducedFamily (V.erase v)).coveringNum (V.erase v) + 1 = ℋ.coveringNum V := by
  have herase : ∀ v : α, @Finset.erase α (Classical.decEq α) V v = V.erase v :=
    fun v ↦ by ext x; simp
  simp only [IsCriticalCover, herase]

lemma IsCriticalCover.singleton_mem {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) {v : α} (hv : v ∈ V) : ({v} : Finset α) ∈ ℋ := by
  obtain ⟨Q, hQ, hvQ⟩ := hcrit.2.2.1 v hv
  exact hcrit.1 (singleton_subset_iff.mpr hvQ) hQ

lemma IsCriticalCover.pairGraph_adj_of_mem {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) {Q : Finset α} (hQ : Q ∈ ℋ) {u v : α}
    (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) : ℋ.pairGraph.Adj u v := by
  classical
  rw [pairGraph_adj]
  refine ⟨hne, hcrit.1 (fun x hx ↦ ?_) hQ⟩
  rcases mem_insert.mp hx with rfl | hx'
  · exact hu
  · exact (mem_singleton.mp hx') ▸ hv

end BasicDefs

/-! ### Partitions and Critical Sub-Families -/

section PartitionsAndCritical

variable {α : Type*}

/-- Any finite cover `𝒞` of `V` can be refined to a pairwise-disjoint family `P` of nonempty
subsets of members of `𝒞` whose union is `V` and whose cardinality is at most `𝒞.card`. -/
private lemma exists_disjoint_refinement [DecidableEq α] (𝒞 : Finset (Finset α)) :
    ∀ V : Finset α, (∀ v ∈ V, ∃ Q ∈ 𝒞, v ∈ Q) →
      ∃ P : Finset (Finset α),
        (∀ A ∈ P, ∃ Q ∈ 𝒞, A ⊆ Q) ∧
        (∀ A ∈ P, A.Nonempty) ∧
        (P : Set (Finset α)).PairwiseDisjoint id ∧
        P.biUnion id = V ∧
        P.card ≤ 𝒞.card := by
  induction 𝒞 using Finset.induction_on with
  | empty =>
    intro V hcov
    have hV : V = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      obtain ⟨Q, hQ, _⟩ := hcov v hv; exact notMem_empty Q hQ
    exact ⟨∅, by simp, by simp, by simp, by simp [hV], le_rfl⟩
  | @insert Q 𝒞 hQnot ih =>
    intro V hcov
    have hcov' : ∀ v ∈ V \ Q, ∃ R ∈ 𝒞, v ∈ R := fun v hv ↦ by
      obtain ⟨hvV, hvQ⟩ := mem_sdiff.mp hv
      obtain ⟨R, hR, hvR⟩ := hcov v hvV
      rcases mem_insert.mp hR with rfl | hR𝒞
      · exact (hvQ hvR).elim
      · exact ⟨R, hR𝒞, hvR⟩
    obtain ⟨P', hsub', hne', hdisj', hunion', hcard'⟩ := ih (V \ Q) hcov'
    by_cases hVQ : (V ∩ Q).Nonempty
    · have hdisj_VQ : ∀ A ∈ P', Disjoint (V ∩ Q) A := fun A hA ↦
        Finset.disjoint_left.mpr fun x hxVQ hxA ↦ by
          have hx' : x ∈ V \ Q := hunion' ▸ mem_biUnion.mpr ⟨A, hA, hxA⟩
          exact (mem_sdiff.mp hx').2 (mem_inter.mp hxVQ).2
      have hnotmem : V ∩ Q ∉ P' := fun hmem ↦ by
        obtain ⟨x, hx⟩ := hVQ; exact Finset.disjoint_left.mp (hdisj_VQ _ hmem) hx hx
      refine ⟨insert (V ∩ Q) P', fun A hA ↦ ?_, fun A hA ↦ ?_,
        fun A₁ hA₁ A₂ hA₂ hne ↦ ?_,
        by rw [biUnion_insert, id_eq, hunion', union_comm, sdiff_union_inter],
        by rw [card_insert_of_notMem hnotmem, card_insert_of_notMem hQnot]; omega⟩
      · rcases mem_insert.mp hA with rfl | hA'
        · exact ⟨Q, mem_insert_self Q 𝒞, inter_subset_right⟩
        · obtain ⟨R, hR, hAR⟩ := hsub' A hA'; exact ⟨R, mem_insert_of_mem hR, hAR⟩
      · rcases mem_insert.mp hA with rfl | hA'
        · exact hVQ
        · exact hne' A hA'
      · rcases mem_insert.mp hA₁ with rfl | hA₁' <;>
          rcases mem_insert.mp hA₂ with rfl | hA₂'
        · exact (hne rfl).elim
        · exact hdisj_VQ A₂ hA₂'
        · exact (hdisj_VQ A₁ hA₁').symm
        · exact hdisj' hA₁' hA₂' hne
    · rw [not_nonempty_iff_eq_empty] at hVQ
      have hsdiff : V \ Q = V := by simpa [hVQ] using sdiff_union_inter V Q
      refine ⟨P', fun A hA ↦ ?_, hne', hdisj', hsdiff ▸ hunion',
        hcard'.trans (card_le_card (subset_insert Q 𝒞))⟩
      obtain ⟨R, hR, hAR⟩ := hsub' A hA; exact ⟨R, mem_insert_of_mem hR, hAR⟩

/-- Every downward-closed family covering `V` admits a pairwise-disjoint nonempty cover
of `V` of cardinality `ℋ.coveringNum V` whose union is `V`. -/
theorem exists_partition_card_eq_coveringNum [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} (hlow : IsLowerSet (ℋ : Set (Finset α))) (hcov : ℋ.IsCoveredBy V) :
    ∃ P : Finset (Finset α),
      P ⊆ ℋ ∧ P.card = ℋ.coveringNum V ∧ (∀ A ∈ P, A.Nonempty) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = V := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov
  obtain ⟨P, hsub, hne, hdisj, hunion, hle⟩ := exists_disjoint_refinement 𝒞 V h𝒞.2
  have hPsub : P ⊆ ℋ := fun A hA ↦ by
    obtain ⟨Q, hQ, hAQ⟩ := hsub A hA; exact hlow hAQ (h𝒞.1 hQ)
  have hge : ℋ.coveringNum V ≤ P.card :=
    coveringNum_le_card ((isFamilyCover_iff_biUnion ℋ V P).mpr ⟨hPsub, hunion ▸ Subset.rfl⟩)
  exact ⟨P, hPsub, le_antisymm (hle.trans_eq hcard) hge, hne, hdisj, hunion⟩

/-- Deleting a vertex from `V` does not increase the covering number of a downward-closed
covering family. -/
lemma coveringNum_inducedFamily_erase_le [DecidableEq α] {ℋ : Finset (Finset α)} {V : Finset α}
    (hlow : IsLowerSet (ℋ : Set (Finset α))) (hcov : ℋ.IsCoveredBy V) (v : α) :
    (ℋ.inducedFamily (V.erase v)).coveringNum (V.erase v) ≤ ℋ.coveringNum V := by
  have hcov' : ℋ.IsCoveredBy (V.erase v) := fun x hx ↦ hcov x (mem_of_mem_erase hx)
  rw [coveringNum_inducedFamily_eq_of_isLowerSet hlow hcov']
  exact coveringNum_mono_right (erase_subset v V) hcov

/-- Adding a singleton `{v} ∈ ℋ` increases the covering number by at most `1`. -/
lemma coveringNum_le_inducedFamily_erase_add_one [DecidableEq α] {ℋ : Finset (Finset α)}
    {V : Finset α} (hsingle : ∀ x ∈ V, ({x} : Finset α) ∈ ℋ) {v : α} (hv : v ∈ V) :
    ℋ.coveringNum V ≤ (ℋ.inducedFamily (V.erase v)).coveringNum (V.erase v) + 1 := by
  have hcov' : (ℋ.inducedFamily (V.erase v)).IsCoveredBy (V.erase v) := fun x hx ↦
    ⟨{x}, mem_inducedFamily.mpr
      ⟨hsingle x (mem_of_mem_erase hx), singleton_subset_iff.mpr hx⟩,
      mem_singleton_self x⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isFamilyCover_card_eq_coveringNum hcov'
  have hcovV : ℋ.IsFamilyCover V (insert {v} 𝒞) :=
    ⟨insert_subset (hsingle v hv) (h𝒞.1.trans (inducedFamily_subset ℋ _)), fun x hx ↦ by
      by_cases hxv : x = v
      · exact ⟨{v}, mem_insert_self _ _, hxv ▸ mem_singleton_self v⟩
      · obtain ⟨Q, hQ, hxQ⟩ := h𝒞.2 x (mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨Q, mem_insert_of_mem hQ, hxQ⟩⟩
  exact (coveringNum_le_card hcovV).trans ((card_insert_le _ _).trans (by omega))

/-- For any downward-closed family `ℋ` containing all singletons of `A` with
`r + 1 ≤ ℋ.coveringNum A`, there exists a subset `V ⊆ A` whose induced family is a critical
cover of `V` with covering number exactly `r + 1`. -/
theorem exists_subset_isCriticalCover {ℋ : Finset (Finset α)} {A : Finset α}
    {r : ℕ} (hlow : IsLowerSet (ℋ : Set (Finset α)))
    (hsingle : ∀ v ∈ A, ({v} : Finset α) ∈ ℋ)
    (hr : r + 1 ≤ ℋ.coveringNum A) :
    ∃ V ⊆ A, (ℋ.inducedFamily V).IsCriticalCover V ∧
      (ℋ.inducedFamily V).coveringNum V = r + 1 := by
  classical
  let 𝒮 : Finset (Finset α) :=
    A.powerset.filter fun U ↦ r + 1 ≤ (ℋ.inducedFamily U).coveringNum U
  have hcovA : ℋ.IsCoveredBy A := fun v hv ↦ ⟨{v}, hsingle v hv, mem_singleton_self v⟩
  have hA_in : A ∈ 𝒮 := by
    simp only [𝒮, mem_filter, mem_powerset]
    exact ⟨Subset.rfl, by rw [coveringNum_inducedFamily_eq_of_isLowerSet hlow hcovA]; exact hr⟩
  obtain ⟨V, hV𝒮, hVmin⟩ := exists_min_image 𝒮 card ⟨A, hA_in⟩
  obtain ⟨hVA, hVge⟩ := mem_filter.mp hV𝒮
  rw [mem_powerset] at hVA
  have hVne : V.Nonempty := by
    by_contra hVe; rw [not_nonempty_iff_eq_empty] at hVe
    rw [hVe, coveringNum_empty_right] at hVge; omega
  have hsingleV : ∀ v ∈ V, ({v} : Finset α) ∈ ℋ.inducedFamily V := fun v hv ↦
    mem_inducedFamily.mpr ⟨hsingle v (hVA hv), singleton_subset_iff.mpr hv⟩
  have herase_le : ∀ v ∈ V,
      ((ℋ.inducedFamily V).inducedFamily (V.erase v)).coveringNum (V.erase v) ≤ r := by
    intro v hv; rw [inducedFamily_inducedFamily ℋ (erase_subset v V)]
    by_contra hgt; push Not at hgt
    have hle := hVmin (V.erase v)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v V).trans hVA), hgt⟩)
    have hlt := card_erase_lt_of_mem hv; omega
  have hVeq : (ℋ.inducedFamily V).coveringNum V = r + 1 := by
    obtain ⟨v₀, hv₀⟩ := hVne
    have := coveringNum_le_inducedFamily_erase_add_one hsingleV hv₀
    have := herase_le v₀ hv₀; omega
  refine ⟨V, hVA, (isCriticalCover_iff _ _).mpr ⟨isLowerSet_inducedFamily hlow,
    fun Q hQ ↦ (mem_inducedFamily.mp hQ).2,
    fun v hv ↦ ⟨{v}, hsingleV v hv, mem_singleton_self v⟩, fun v hv ↦ ?_⟩, hVeq⟩
  have := coveringNum_le_inducedFamily_erase_add_one hsingleV hv
  have := herase_le v hv; omega

end PartitionsAndCritical

/-! ### Connected-Component Decomposition of Critical Covers -/

section Components

open SimpleGraph

variable {α : Type*}

/-- Every critical downward-closed covering family `ℋ` on `V` decomposes along the connected
components `comps` of its pair graph `ℋ.pairGraphOn V`: each nonempty member of `ℋ` lies in
a unique component, the covering number is additive across components, each component induces a
critical cover with a connected pair graph, and no pair-graph edge crosses distinct components. -/
theorem isCriticalCover_components [DecidableEq α] {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) :
    ∃ comps : Finset (Finset α),
      (∀ C ∈ comps, C.Nonempty ∧ C ⊆ V) ∧
      (comps : Set (Finset α)).PairwiseDisjoint id ∧
      comps.biUnion id = V ∧
      (∀ Q ∈ ℋ, Q.Nonempty → ∃! C, C ∈ comps ∧ Q ⊆ C) ∧
      ℋ.coveringNum V = ∑ C ∈ comps, (ℋ.inducedFamily C).coveringNum C ∧
      (∀ C ∈ comps, (ℋ.inducedFamily C).IsCriticalCover C ∧
        ((ℋ.inducedFamily C).pairGraphOn C).Connected) ∧
      (∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
        ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ ℋ.pairGraph.Adj u v) := by
  classical
  have hcrit_iff := (isCriticalCover_iff ℋ V).mp hcrit
  let reach (u v : α) : Prop :=
    ∃ (hu : u ∈ V) (hv : v ∈ V), (ℋ.pairGraphOn V).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let compOf (u : α) : Finset α := V.filter fun v ↦ reach u v
  let comps : Finset (Finset α) := V.image compOf
  have hmem_compOf : ∀ {u v : α}, v ∈ compOf u ↔ v ∈ V ∧ reach u v :=
    fun {u v} ↦ by simp [compOf]
  have hcomp_eq : ∀ {u v : α}, v ∈ compOf u → compOf v = compOf u := fun hv ↦ by
    obtain ⟨_, huV, hvV, huv⟩ := hmem_compOf.mp hv
    ext w; simp only [hmem_compOf]
    exact ⟨fun ⟨hwV, _, _, hvw⟩ ↦ ⟨hwV, huV, hwV, huv.trans hvw⟩,
      fun ⟨hwV, _, _, huw⟩ ↦ ⟨hwV, hvV, hwV, huv.symm.trans huw⟩⟩
  have hbasic : ∀ C ∈ comps, C.Nonempty ∧ C ⊆ V ∧ (ℋ.pairGraphOn C).Connected := by
    intro C hC; obtain ⟨u, huV, rfl⟩ := mem_image.mp hC
    have huC : u ∈ compOf u := hmem_compOf.mpr ⟨huV, huV, huV, Reachable.refl _⟩
    have : Nonempty (compOf u : Set α) := ⟨⟨u, huC⟩⟩
    refine ⟨⟨u, huC⟩, fun v hv ↦ (hmem_compOf.mp hv).1, Connected.mk fun x y ↦ ?_⟩
    obtain ⟨_, huV', _, hux⟩ := hmem_compOf.mp x.property
    obtain ⟨_, _, _, huy⟩ := hmem_compOf.mp y.property
    obtain ⟨p⟩ := hux.symm.trans huy
    have hlift : ∀ {a b : (V : Set α)} (q : (ℋ.pairGraphOn V).Walk a b)
        (ha : a.val ∈ compOf u) (hb : b.val ∈ compOf u),
        (ℋ.pairGraphOn (compOf u)).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
      intro a b q; induction q with
      | nil => intro ha _; exact Reachable.refl _
      | @cons a b c hab q ih =>
        intro ha hc
        have hb : b.val ∈ compOf u := by
          obtain ⟨_, _, _, hua⟩ := hmem_compOf.mp ha
          exact hmem_compOf.mpr ⟨b.property, huV', b.property, hua.trans (Adj.reachable hab)⟩
        exact (Adj.reachable (show (ℋ.pairGraphOn (compOf u)).Adj
          ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)).trans (ih hb hc)
    exact hlift p x.property y.property
  have hclosed : ∀ C ∈ comps, ∀ u ∈ C, ∀ v ∈ V, ℋ.pairGraph.Adj u v → v ∈ C := by
    intro C hC u hu v hv hadj; obtain ⟨r, hrV, rfl⟩ := mem_image.mp hC
    obtain ⟨_, _, _, hru⟩ := hmem_compOf.mp hu
    exact hmem_compOf.mpr ⟨hv, hrV, hv, hru.trans (Adj.reachable hadj)⟩
  have hdisj : (comps : Set (Finset α)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨u₁, _, rfl⟩ := mem_image.mp hC₁; obtain ⟨u₂, _, rfl⟩ := mem_image.mp hC₂
    rw [← hcomp_eq hx₁, hcomp_eq hx₂]
  have hunion : comps.biUnion id = V := by
    ext v; simp only [mem_biUnion, id_eq, comps, mem_image]
    exact ⟨fun ⟨_, ⟨_, _, hEq⟩, hvC⟩ ↦ (hmem_compOf.mp (hEq ▸ hvC)).1,
      fun hvV ↦ ⟨compOf v, ⟨v, hvV, rfl⟩,
        hmem_compOf.mpr ⟨hvV, hvV, hvV, Reachable.refl _⟩⟩⟩
  have hQ_uniq : ∀ Q ∈ ℋ, Q.Nonempty → ∃! C, C ∈ comps ∧ Q ⊆ C := by
    intro Q hQ ⟨u, huQ⟩; have huV : u ∈ V := hcrit_iff.2.1 Q hQ huQ
    have hu_in : u ∈ compOf u := hmem_compOf.mpr ⟨huV, huV, huV, Reachable.refl _⟩
    refine ⟨compOf u, ⟨mem_image_of_mem compOf huV, fun v hvQ ↦ ?_⟩,
      fun C' ⟨hC', hQC'⟩ ↦ ?_⟩
    · by_cases hvu : v = u
      · exact hvu ▸ hu_in
      · exact hclosed (compOf u) (mem_image_of_mem compOf huV) u hu_in
          v (hcrit_iff.2.1 Q hQ hvQ) (hcrit.pairGraph_adj_of_mem hQ huQ hvQ (Ne.symm hvu))
    · by_contra hne
      exact Finset.disjoint_left.mp (hdisj hC' (mem_image_of_mem compOf huV) hne) (hQC' huQ) hu_in
  have hcovC : ∀ C ∈ comps, (ℋ.inducedFamily C).IsCoveredBy C := fun C hC v hv ↦
    ⟨{v}, mem_inducedFamily.mpr ⟨hcrit.singleton_mem ((hbasic C hC).2.1 hv),
      singleton_subset_iff.mpr hv⟩, mem_singleton_self v⟩
  have hsum_eq : ℋ.coveringNum V = ∑ C ∈ comps, (ℋ.inducedFamily C).coveringNum C := by
    refine le_antisymm ?_ ?_
    · choose f hf using fun C : Finset α ↦
        (by
          by_cases hC : C ∈ comps
          · obtain ⟨𝒞, h𝒞, hcard⟩ :=
              exists_isFamilyCover_card_eq_coveringNum (hcovC C hC)
            exact ⟨𝒞, fun _ ↦ ⟨h𝒞, hcard⟩⟩
          · exact ⟨∅, fun h ↦ (hC h).elim⟩ :
          ∃ 𝒞 : Finset (Finset α),
            C ∈ comps → (ℋ.inducedFamily C).IsFamilyCover C 𝒞 ∧
              𝒞.card = (ℋ.inducedFamily C).coveringNum C)
      have hcovV : ℋ.IsFamilyCover V (comps.biUnion f) :=
        ⟨biUnion_subset.mpr fun C hC ↦ (hf C hC).1.1.trans (inducedFamily_subset ℋ C),
        fun v hv ↦ by
          obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp (hunion.symm ▸ hv)
          obtain ⟨Q, hQ, hvQ⟩ := (hf C hC).1.2 v hvC
          exact ⟨Q, mem_biUnion.mpr ⟨C, hC, hQ⟩, hvQ⟩⟩
      exact (coveringNum_le_card hcovV).trans
        (card_biUnion_le.trans_eq (sum_congr rfl fun C hC ↦ (hf C hC).2))
    · obtain ⟨P, hPsub, hPcard, hPne, _, hPun⟩ :=
        exists_partition_card_eq_coveringNum hcrit_iff.1 hcrit_iff.2.2.1
      let PC (C : Finset α) := P.filter (· ⊆ C)
      have hleC : ∀ C ∈ comps, (ℋ.inducedFamily C).coveringNum C ≤ (PC C).card := by
        intro C hC
        refine coveringNum_le_card ⟨fun Q hQ ↦
            mem_inducedFamily.mpr ⟨hPsub (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩,
          fun v hvC ↦ ?_⟩
        obtain ⟨Q, hQP, hvQ⟩ := mem_biUnion.mp (hPun.symm ▸ (hbasic C hC).2.1 hvC)
        obtain ⟨C', ⟨hC', hQC'⟩, _⟩ := hQ_uniq Q (hPsub hQP) (hPne Q hQP)
        have hCC' : C = C' := by_contra fun hne ↦
          Finset.disjoint_left.mp (hdisj hC hC' hne) hvC (hQC' hvQ)
        exact ⟨Q, mem_filter.mpr ⟨hQP, hCC' ▸ hQC'⟩, hvQ⟩
      have hPC_disj : (comps : Set (Finset α)).PairwiseDisjoint PC := by
        intro C₁ hC₁ C₂ hC₂ hne
        refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
        obtain ⟨x, hxQ⟩ := hPne Q (mem_filter.mp hQ₁).1
        exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne)
          ((mem_filter.mp hQ₁).2 hxQ) ((mem_filter.mp hQ₂).2 hxQ)
      calc
        ∑ C ∈ comps, (ℋ.inducedFamily C).coveringNum C
            ≤ ∑ C ∈ comps, (PC C).card := sum_le_sum hleC
        _ = (comps.biUnion PC).card :=
          (card_biUnion fun C₁ hC₁ C₂ hC₂ hne ↦ hPC_disj hC₁ hC₂ hne).symm
        _ ≤ P.card := card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
        _ = ℋ.coveringNum V := hPcard
  have hC_crit : ∀ C ∈ comps, (ℋ.inducedFamily C).IsCriticalCover C ∧
      ((ℋ.inducedFamily C).pairGraphOn C).Connected := by
    intro C hC
    refine ⟨(isCriticalCover_iff _ _).mpr ⟨isLowerSet_inducedFamily hcrit_iff.1,
      fun Q hQ ↦ (mem_inducedFamily.mp hQ).2, hcovC C hC, fun v hvC ↦ ?_⟩,
      by rw [pairGraphOn_inducedFamily]; exact (hbasic C hC).2.2⟩
    have hvV : v ∈ V := (hbasic C hC).2.1 hvC
    have hsingleC : ∀ x ∈ C, ({x} : Finset α) ∈ ℋ.inducedFamily C := fun x hx ↦
      mem_inducedFamily.mpr ⟨hcrit.singleton_mem ((hbasic C hC).2.1 hx),
        singleton_subset_iff.mpr hx⟩
    have hup := coveringNum_le_inducedFamily_erase_add_one hsingleC hvC
    have hcov_er : (ℋ.inducedFamily (V.erase v)).IsCoveredBy (V.erase v) := fun x hx ↦
      ⟨{x}, mem_inducedFamily.mpr ⟨hcrit.singleton_mem (mem_of_mem_erase hx),
        singleton_subset_iff.mpr hx⟩, mem_singleton_self x⟩
    obtain ⟨𝒬, h𝒬sub, h𝒬card, h𝒬ne, _, h𝒬un⟩ :=
      exists_partition_card_eq_coveringNum (isLowerSet_inducedFamily hcrit_iff.1) hcov_er
    have h𝒬subℋ : 𝒬 ⊆ ℋ := h𝒬sub.trans (inducedFamily_subset ℋ _)
    let 𝒬C (C' : Finset α) := 𝒬.filter (· ⊆ C')
    have h𝒬C_disj : (comps : Set (Finset α)).PairwiseDisjoint 𝒬C := by
      intro C₁ hC₁ C₂ hC₂ hne
      refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
      obtain ⟨x, hxQ⟩ := h𝒬ne Q (mem_filter.mp hQ₁).1
      exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne)
        ((mem_filter.mp hQ₁).2 hxQ) ((mem_filter.mp hQ₂).2 hxQ)
    have hle_other : ∀ C' ∈ comps.erase C,
        (ℋ.inducedFamily C').coveringNum C' ≤ (𝒬C C').card := by
      intro C' hC'; have hC'm := mem_of_mem_erase hC'
      have hv_not : v ∉ C' := fun hv' ↦
        Finset.disjoint_left.mp (hdisj hC hC'm (mem_erase.mp hC').1.symm) hvC hv'
      refine coveringNum_le_card ⟨fun Q hQ ↦
          mem_inducedFamily.mpr ⟨h𝒬subℋ (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩,
        fun x hxC' ↦ ?_⟩
      have hx_er : x ∈ V.erase v :=
        mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hxC'), (hbasic C' hC'm).2.1 hxC'⟩
      obtain ⟨Q, hQ𝒬, hxQ⟩ := mem_biUnion.mp (h𝒬un.symm ▸ hx_er)
      obtain ⟨C'', ⟨hC'', hQC''⟩, _⟩ := hQ_uniq Q (h𝒬subℋ hQ𝒬) (h𝒬ne Q hQ𝒬)
      have hEq : C' = C'' := by_contra fun hne ↦
        Finset.disjoint_left.mp (hdisj hC'm hC'' hne) hxC' (hQC'' hxQ)
      exact ⟨Q, mem_filter.mpr ⟨hQ𝒬, hEq ▸ hQC''⟩, hxQ⟩
    have hle_C : ((ℋ.inducedFamily C).inducedFamily (C.erase v)).coveringNum (C.erase v) ≤
        (𝒬C C).card := by
      rw [inducedFamily_inducedFamily ℋ (erase_subset v C)]
      refine coveringNum_le_card ⟨fun Q hQ ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨hQ𝒬, hQC⟩ := mem_filter.mp hQ
        have hQer : Q ⊆ V.erase v := (mem_inducedFamily.mp (h𝒬sub hQ𝒬)).2
        exact mem_inducedFamily.mpr ⟨h𝒬subℋ hQ𝒬, fun y hy ↦
          mem_erase.mpr ⟨(mem_erase.mp (hQer hy)).1, hQC hy⟩⟩
      · have hx_er : x ∈ V.erase v :=
          mem_erase.mpr ⟨(mem_erase.mp hx).1, (hbasic C hC).2.1 (mem_of_mem_erase hx)⟩
        obtain ⟨Q, hQ𝒬, hxQ⟩ := mem_biUnion.mp (h𝒬un.symm ▸ hx_er)
        obtain ⟨C'', ⟨hC'', hQC''⟩, _⟩ := hQ_uniq Q (h𝒬subℋ hQ𝒬) (h𝒬ne Q hQ𝒬)
        have hEq : C = C'' := by_contra fun hne ↦
          Finset.disjoint_left.mp (hdisj hC hC'' hne) (mem_of_mem_erase hx) (hQC'' hxQ)
        exact ⟨Q, mem_filter.mpr ⟨hQ𝒬, hEq ▸ hQC''⟩, hxQ⟩
    have hsum_𝒬 : ∑ C' ∈ comps, (𝒬C C').card ≤ 𝒬.card := by
      rw [← card_biUnion fun C₁ hC₁ C₂ hC₂ hne ↦ h𝒬C_disj hC₁ hC₂ hne]
      exact card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
    have := add_sum_erase comps (fun C' ↦ (𝒬C C').card) hC
    have := add_sum_erase comps (fun C' ↦ (ℋ.inducedFamily C').coveringNum C') hC
    have := sum_le_sum hle_other
    have := hcrit_iff.2.2.2 v hvV; omega
  exact ⟨comps, fun C hC ↦ ⟨(hbasic C hC).1, (hbasic C hC).2.1⟩, hdisj, hunion, hQ_uniq,
    hsum_eq, hC_crit, fun C₁ hC₁ C₂ hC₂ hne u hu v hv hadj ↦
      Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne)
        (hclosed C₁ hC₁ u hu v ((hbasic C₂ hC₂).2.1 hv) hadj) hv⟩

end Components

/-! ### Nontrivial Witnesses -/

section BasicWitnesses

/-- The downward-closed family of singletons and `∅` on `Fin 2`. -/
def singletonCoverFamilyFin2 : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

lemma singletonCoverFamilyFin2_def : singletonCoverFamilyFin2 = {∅, {0}, {1}} := rfl

/-- Non-vacuity witness on `Fin 2`: `singletonCoverFamilyFin2` is a critical cover of
`Finset.univ` with covering number `2`. -/
theorem isCriticalCover_singletonCoverFamilyFin2 :
    singletonCoverFamilyFin2.IsCriticalCover Finset.univ ∧
      singletonCoverFamilyFin2.coveringNum Finset.univ = 2 := by
  have hcard_le1 : ∀ Q ∈ singletonCoverFamilyFin2, Q.card ≤ 1 := by decide
  have hcov_eq_card : ∀ U : Finset (Fin 2),
      (singletonCoverFamilyFin2.inducedFamily U).coveringNum U = U.card := fun U ↦ by
    refine le_antisymm ?_ ((le_coveringNum_iff (fun v hv ↦ ⟨{v}, mem_inducedFamily.mpr
        ⟨by fin_cases v <;> decide, singleton_subset_iff.mpr hv⟩, mem_singleton_self v⟩)).mpr
      fun 𝒞 h𝒞 ↦ by
        calc U.card ≤ (𝒞.biUnion id).card :=
            card_le_card ((isFamilyCover_iff_biUnion _ _ _).mp h𝒞).2
          _ ≤ ∑ Q ∈ 𝒞, Q.card := card_biUnion_le
          _ ≤ ∑ _Q ∈ 𝒞, 1 := sum_le_sum fun Q hQ ↦
            hcard_le1 Q ((inducedFamily_subset _ _) (h𝒞.1 hQ))
          _ = 𝒞.card := by simp)
    exact (coveringNum_le_card (𝒞 := U.image singleton)
      ⟨fun P hP ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hP
        exact mem_inducedFamily.mpr ⟨by fin_cases v <;> decide, singleton_subset_iff.mpr hv⟩,
       fun v hv ↦ ⟨{v}, mem_image_of_mem _ hv, mem_singleton_self v⟩⟩).trans card_image_le
  have hcov2 : singletonCoverFamilyFin2.coveringNum Finset.univ = 2 := by
    rw [show singletonCoverFamilyFin2 = singletonCoverFamilyFin2.inducedFamily Finset.univ by
      ext Q; simp, hcov_eq_card, card_univ, Fintype.card_fin]
  refine ⟨(isCriticalCover_iff _ _).mpr ⟨fun A B hBA hA ↦ ?_, fun _ _ ↦ subset_univ _,
      fun v _ ↦ ⟨{v}, by fin_cases v <;> decide, mem_singleton_self v⟩, fun v _ ↦ by
        rw [hcov_eq_card, hcov2, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]⟩,
    hcov2⟩
  rw [mem_coe] at hA ⊢
  exact (show ∀ Q ∈ singletonCoverFamilyFin2,
    ∀ R ∈ Q.powerset, R ∈ singletonCoverFamilyFin2 by decide) A hA B (mem_powerset.mpr hBA)

/-- Non-tautology witness on `Fin 2`: the empty family is not a critical cover of `Finset.univ`. -/
theorem not_isCriticalCover_empty_fin2 :
    ¬ (∅ : Finset (Finset (Fin 2))).IsCriticalCover Finset.univ := by
  intro hcrit
  obtain ⟨Q, hQ, _⟩ := ((isCriticalCover_iff _ _).mp hcrit).2.2.1 0 (mem_univ 0)
  exact notMem_empty Q hQ

end BasicWitnesses

end Finset
