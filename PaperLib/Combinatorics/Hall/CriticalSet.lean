module

public import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Critical Sets, Submodularity, and Complementary Slackness for Hall Deficiency

For an indexed family of finite sets `t : ι → Finset α`, the neighborhood cardinality operator
`S ↦ #(S.biUnion t)` is submodular on `Finset ι`. When `t` satisfies Hall's marriage condition,
this submodularity endows the collection of *Hall-tight* index sets (`Finset.IsHallTight`, where
`#(S.biUnion t) = #S`) with a finite-lattice structure closed under binary union and intersection,
and every full injective transversal saturates `S.biUnion t` on tight sets.

On a finite index type `[Fintype ι]`, replacing Hall's condition by `Finset.hallDeficiency` from
`TauCeti.Combinatorics.Hall.Deficiency` yields the general theory of *deficiency-critical* sets
(`Finset.IsHallCritical`, where `#S = #(S.biUnion t) + hallDeficiency t`). Every finite family
admits at least one critical set, critical sets are closed under binary union and intersection, and
their intersection (`Finset.hallCore`) and union (`Finset.hallHull`) form the unique minimum and
maximum critical sets in the inclusion order. Complementary slackness links every maximum-size
partial injective transversal `(D, f)` of size `Fintype.card ι - hallDeficiency t` to every
critical set `S`: all unmatched indices `i ∉ D` belong to `S` (hence to `hallCore t`), and `f`
bijectively maps `D ∩ S` onto `S.biUnion t` while sending `D \ S` outside `S.biUnion t`.

## Main declarations

* `Finset.biUnion_inter_subset`, `Finset.card_biUnion_union_add_card_biUnion_inter_le`:
  intersection inclusion and submodularity of `S ↦ #(S.biUnion t)`.
* `Finset.IsHallTight`, `Finset.IsHallTight.union`, `Finset.IsHallTight.inter`,
  `Finset.IsHallTight.biUnion_inter_eq`: Hall-tight index sets and their closure under union and
  intersection under Hall's condition.
* `Finset.isHallTight_iff_map_eq_biUnion`, `Finset.isHallTight_iff_image_eq_biUnion`,
  `Finset.IsHallTight.notMem_biUnion_of_notMem`: transversal saturation on Hall-tight sets.
* `Finset.hallDeficiency_anti`, `Finset.hallDeficiency_comp_equiv`, `Finset.hallDeficiency_map`,
  `Finset.hallDeficiency_map_comp_equiv`, `Finset.hallDeficiency_empty_family`: monotonicity and
  functoriality of `Finset.hallDeficiency`.
* `Finset.IsHallCritical`, `Finset.exists_isHallCritical`, `Finset.hallCore`, `Finset.hallHull`:
  deficiency-critical sets, the critical core, and the critical hull.
* `Finset.IsHallCritical.union`, `Finset.IsHallCritical.inter`,
  `Finset.IsHallCritical.biUnion_inter_eq`, `Finset.isHallCritical_hallCore`,
  `Finset.isLeast_hallCore`, `Finset.isHallCritical_hallHull`, `Finset.isGreatest_hallHull`:
  lattice closure of critical sets and extremality of `hallCore` and `hallHull`.
* `Finset.IsHallCritical.card_add_card_eq`, `Finset.IsHallCritical.mem_of_notMem`,
  `Finset.mem_hallCore_of_notMem_max_partial`, `Finset.IsHallCritical.map_filter_eq_biUnion`,
  `Finset.IsHallCritical.notMem_biUnion_of_notMem`: complementary slackness between maximum partial
  injective transversals and critical sets.
* `Finset.hallCriticalExample`, `Finset.isHallCritical_hallCriticalExample_iff`,
  `Finset.hallCore_ssubset_hallHull_hallCriticalExample`: explicit three-element witness family with
  `hallCore ⊂ hallHull`.
-/

@[expose] public section

open Function

namespace Finset

section Submodularity

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The indexed union over `A ∩ B` is contained in the intersection of the indexed unions over `A`
and `B`. -/
theorem biUnion_inter_subset (t : ι → Finset α) (A B : Finset ι) :
    (A ∩ B).biUnion t ⊆ A.biUnion t ∩ B.biUnion t :=
  subset_inter (biUnion_subset_biUnion_of_subset_left t inter_subset_left)
    (biUnion_subset_biUnion_of_subset_left t inter_subset_right)

/-- Submodularity of the neighborhood cardinality function `S ↦ #(S.biUnion t)` on `Finset ι`. -/
theorem card_biUnion_union_add_card_biUnion_inter_le (t : ι → Finset α) (A B : Finset ι) :
    #((A ∪ B).biUnion t) + #((A ∩ B).biUnion t) ≤ #(A.biUnion t) + #(B.biUnion t) := by
  calc
    #((A ∪ B).biUnion t) + #((A ∩ B).biUnion t)
      = #(A.biUnion t ∪ B.biUnion t) + #((A ∩ B).biUnion t) := by rw [union_biUnion]
    _ ≤ #(A.biUnion t ∪ B.biUnion t) + #(A.biUnion t ∩ B.biUnion t) :=
        Nat.add_le_add_left (card_le_card (biUnion_inter_subset t A B)) _
    _ = #(A.biUnion t) + #(B.biUnion t) := card_union_add_card_inter _ _

end Submodularity

section HallTight

variable {ι α : Type*} [DecidableEq α]

/-- A finite index set `S : Finset ι` is *Hall-tight* for `t : ι → Finset α` if the union of
available choices over `S` has cardinality `#S`. -/
def IsHallTight (t : ι → Finset α) (S : Finset ι) : Prop :=
  #(S.biUnion t) = #S

/-- Definitional equality for `Finset.IsHallTight`. -/
theorem isHallTight_def (t : ι → Finset α) (S : Finset ι) :
    IsHallTight t S = (#(S.biUnion t) = #S) :=
  rfl

/-- Logical characterization of `Finset.IsHallTight` as `#(S.biUnion t) = #S`. -/
@[simp, grind =]
theorem isHallTight_iff (t : ι → Finset α) (S : Finset ι) :
    IsHallTight t S ↔ #(S.biUnion t) = #S :=
  Iff.rfl

/-- The empty index set is Hall-tight for every family `t : ι → Finset α` (and `simp` discharges
`IsHallTight t ∅` directly via `isHallTight_iff`). -/
theorem isHallTight_empty (t : ι → Finset α) : IsHallTight t ∅ := by
  simp

end HallTight

section HallTightLattice

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] {t : ι → Finset α} {A B : Finset ι}

private lemma isHallTight_union_inter_aux (hHall : ∀ U : Finset ι, #U ≤ #(U.biUnion t))
    (hA : IsHallTight t A) (hB : IsHallTight t B) :
    IsHallTight t (A ∪ B) ∧ IsHallTight t (A ∩ B) ∧
      #(A.biUnion t ∩ B.biUnion t) ≤ #((A ∩ B).biUnion t) := by
  have hU : #(A ∪ B) ≤ #((A ∪ B).biUnion t) := hHall (A ∪ B)
  have hI : #(A ∩ B) ≤ #((A ∩ B).biUnion t) := hHall (A ∩ B)
  have hA' : #(A.biUnion t) = #A := hA
  have hB' : #(B.biUnion t) = #B := hB
  have hidx : #(A ∪ B) + #(A ∩ B) = #A + #B := card_union_add_card_inter A B
  have hinter : #((A ∩ B).biUnion t) ≤ #(A.biUnion t ∩ B.biUnion t) :=
    card_le_card (biUnion_inter_subset t A B)
  have hval : #((A ∪ B).biUnion t) + #(A.biUnion t ∩ B.biUnion t) =
      #(A.biUnion t) + #(B.biUnion t) := by
    rw [union_biUnion]
    exact card_union_add_card_inter _ _
  rw [isHallTight_iff, isHallTight_iff]
  omega

/-- Under Hall's marriage condition, the union of two Hall-tight sets is Hall-tight. -/
theorem IsHallTight.union (hHall : ∀ U : Finset ι, #U ≤ #(U.biUnion t))
    (hA : IsHallTight t A) (hB : IsHallTight t B) :
    IsHallTight t (A ∪ B) :=
  (isHallTight_union_inter_aux hHall hA hB).1

/-- Under Hall's marriage condition, the intersection of two Hall-tight sets is Hall-tight. -/
theorem IsHallTight.inter (hHall : ∀ U : Finset ι, #U ≤ #(U.biUnion t))
    (hA : IsHallTight t A) (hB : IsHallTight t B) :
    IsHallTight t (A ∩ B) :=
  (isHallTight_union_inter_aux hHall hA hB).2.1

/-- Under Hall's marriage condition, indexed union commutes with binary intersection on Hall-tight
sets. -/
theorem IsHallTight.biUnion_inter_eq (hHall : ∀ U : Finset ι, #U ≤ #(U.biUnion t))
    (hA : IsHallTight t A) (hB : IsHallTight t B) :
    (A ∩ B).biUnion t = A.biUnion t ∩ B.biUnion t :=
  eq_of_subset_of_card_le (biUnion_inter_subset t A B)
    (isHallTight_union_inter_aux hHall hA hB).2.2

end HallTightLattice

section HallTightSaturation

variable {ι α : Type*} [DecidableEq α] {t : ι → Finset α} {f : ι → α}

/-- Given an injective transversal `f` of `t`, a finite set `S : Finset ι` is Hall-tight if and
only if `S.map ⟨f, hf⟩` saturates `S.biUnion t`. -/
theorem isHallTight_iff_map_eq_biUnion (hf : Injective f) (hft : ∀ i, f i ∈ t i)
    (S : Finset ι) :
    IsHallTight t S ↔ S.map ⟨f, hf⟩ = S.biUnion t := by
  have hsub : S.map ⟨f, hf⟩ ⊆ S.biUnion t := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    exact mem_biUnion.mpr ⟨i, hi, hft i⟩
  refine ⟨fun hS ↦ eq_of_subset_of_card_le hsub ?_, fun heq ↦ ?_⟩
  · rw [card_map, hS]
  · rw [isHallTight_iff, ← heq, card_map]

/-- Given an injective transversal `f` of `t`, a finite set `S : Finset ι` is Hall-tight if and
only if `S.image f` equals `S.biUnion t`. -/
theorem isHallTight_iff_image_eq_biUnion (hf : Injective f) (hft : ∀ i, f i ∈ t i)
    (S : Finset ι) :
    IsHallTight t S ↔ S.image f = S.biUnion t := by
  have hmap : S.map ⟨f, hf⟩ = S.image f := map_eq_image ⟨f, hf⟩ S
  rw [← hmap, isHallTight_iff_map_eq_biUnion hf hft S]

/-- Given an injective transversal `f` of `t` and a Hall-tight set `S`, no index `j ∉ S` can have
its representative `f j` inside `S.biUnion t`. -/
theorem IsHallTight.notMem_biUnion_of_notMem {S : Finset ι} {j : ι}
    (hf : Injective f) (hft : ∀ i, f i ∈ t i) (hS : IsHallTight t S) (hj : j ∉ S) :
    f j ∉ S.biUnion t := by
  rw [← (isHallTight_iff_map_eq_biUnion hf hft S).mp hS]
  intro hmem
  obtain ⟨i, hi, hij⟩ := mem_map.mp hmem
  exact hj (hf hij ▸ hi)

end HallTightSaturation

section DeficiencyFunctoriality

/-- Pointwise enlarging available choice sets can only decrease or preserve the Hall deficiency. -/
theorem hallDeficiency_anti {ι α : Type*} [Fintype ι] [DecidableEq α]
    {t₁ t₂ : ι → Finset α} (h : ∀ i, t₁ i ⊆ t₂ i) :
    hallDeficiency t₂ ≤ hallDeficiency t₁ := by
  rw [hallDeficiency_le_iff]
  intro S
  have hsub : S.biUnion t₁ ⊆ S.biUnion t₂ := biUnion_mono fun i _ ↦ h i
  have hcard : #(S.biUnion t₁) ≤ #(S.biUnion t₂) := card_le_card hsub
  have hle : #S ≤ #(S.biUnion t₁) + hallDeficiency t₁ :=
    (hallDeficiency_le_iff t₁ (hallDeficiency t₁)).mp le_rfl S
  omega

private lemma hallDeficiency_comp_equiv_le {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq α] (e : ι₁ ≃ ι₂) (t : ι₂ → Finset α) :
    hallDeficiency (t ∘ e) ≤ hallDeficiency t := by
  rw [hallDeficiency_le_iff]
  intro S
  have hbi : (S.map e.toEmbedding).biUnion t = S.biUnion (t ∘ e) := by
    ext a
    simp only [mem_biUnion, mem_map_equiv, Function.comp_apply]
    exact ⟨fun ⟨j, hj, ha⟩ ↦ ⟨e.symm j, hj, by simpa using ha⟩,
      fun ⟨i, hi, ha⟩ ↦ ⟨e i, by simpa using hi, ha⟩⟩
  have hle := (hallDeficiency_le_iff t (hallDeficiency t)).mp le_rfl (S.map e.toEmbedding)
  rwa [card_map, hbi] at hle

/-- Reindexing a finite family along an equivalence of index types preserves `hallDeficiency`. -/
theorem hallDeficiency_comp_equiv {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq α] (e : ι₁ ≃ ι₂) (t : ι₂ → Finset α) :
    hallDeficiency (t ∘ e) = hallDeficiency t := by
  refine le_antisymm (hallDeficiency_comp_equiv_le e t) ?_
  have hcomp : (t ∘ e) ∘ e.symm = t := funext fun i ↦ congrArg t (e.apply_symm_apply i)
  simpa [hcomp] using hallDeficiency_comp_equiv_le e.symm (t ∘ e)

/-- Mapping every choice set along an embedding of value types preserves `hallDeficiency`. -/
theorem hallDeficiency_map {ι α₁ α₂ : Type*} [Fintype ι] [DecidableEq α₁] [DecidableEq α₂]
    (e : α₁ ↪ α₂) (t : ι → Finset α₁) :
    hallDeficiency (fun i ↦ (t i).map e) = hallDeficiency t := by
  have hbi (S : Finset ι) : S.biUnion (fun i ↦ (t i).map e) = (S.biUnion t).map e := by
    ext b
    simp only [mem_biUnion, mem_map]
    exact ⟨fun ⟨i, hi, a, ha, hab⟩ ↦ ⟨a, ⟨i, hi, ha⟩, hab⟩,
      fun ⟨a, ⟨i, hi, ha⟩, hab⟩ ↦ ⟨i, hi, a, ha, hab⟩⟩
  refine le_antisymm ?_ ?_
  · rw [hallDeficiency_le_iff]
    intro S
    rw [hbi S, card_map]
    exact (hallDeficiency_le_iff t (hallDeficiency t)).mp le_rfl S
  · rw [hallDeficiency_le_iff]
    intro S
    have hle := (hallDeficiency_le_iff (fun i ↦ (t i).map e)
      (hallDeficiency fun i ↦ (t i).map e)).mp le_rfl S
    rwa [hbi S, card_map] at hle

/-- Hall deficiency is invariant under simultaneous index equivalence and element embedding. -/
theorem hallDeficiency_map_comp_equiv {ι₁ : Type*} {ι₂ : Type*} {α₁ : Type*} {α₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq α₁] [DecidableEq α₂] (σ : ι₁ ≃ ι₂) (φ : α₁ ↪ α₂)
    (t : ι₂ → Finset α₁) :
    hallDeficiency (fun i ↦ (t (σ i)).map φ) = hallDeficiency t :=
  (hallDeficiency_map φ (t ∘ σ)).trans (hallDeficiency_comp_equiv σ t)

/-- The family of empty choice sets on a finite index type `ι` has Hall deficiency `Fintype.card ι`.
-/
@[simp]
theorem hallDeficiency_empty_family {ι α : Type*} [Fintype ι] [DecidableEq α] :
    hallDeficiency (fun _ : ι ↦ (∅ : Finset α)) = Fintype.card ι := by
  refine le_antisymm (hallDeficiency_le_card _) ?_
  have hbi : (univ : Finset ι).biUnion (fun _ ↦ (∅ : Finset α)) = ∅ := by
    ext a
    simp
  have hle := card_sub_card_biUnion_le_hallDeficiency (fun _ : ι ↦ (∅ : Finset α)) univ
  rwa [hbi, card_empty, Nat.sub_zero, card_univ] at hle

end DeficiencyFunctoriality

section DeficiencyCritical

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A set of indices `S : Finset ι` is *Hall-critical* (deficiency-critical) for `t : ι → Finset α`
if `#S = #(S.biUnion t) + hallDeficiency t`. -/
def IsHallCritical (t : ι → Finset α) (S : Finset ι) : Prop :=
  #S = #(S.biUnion t) + hallDeficiency t

/-- Definitional equality for `Finset.IsHallCritical`. -/
theorem isHallCritical_def (t : ι → Finset α) (S : Finset ι) :
    IsHallCritical t S = (#S = #(S.biUnion t) + hallDeficiency t) :=
  rfl

/-- Logical characterization of `Finset.IsHallCritical` by `#S = #(S.biUnion t) + hallDeficiency t`.
-/
@[grind =]
theorem isHallCritical_iff (t : ι → Finset α) (S : Finset ι) :
    IsHallCritical t S ↔ #S = #(S.biUnion t) + hallDeficiency t :=
  Iff.rfl

/-- When `hallDeficiency t = 0`, `IsHallCritical t S` coincides with `IsHallTight t S`. -/
theorem isHallCritical_iff_isHallTight_of_eq_zero {t : ι → Finset α} {S : Finset ι}
    (hd : hallDeficiency t = 0) :
    IsHallCritical t S ↔ IsHallTight t S := by
  simp [isHallCritical_iff, isHallTight_iff, hd, eq_comm]

/-- The empty index set is Hall-critical if and only if `hallDeficiency t = 0`. -/
@[simp]
theorem isHallCritical_empty_iff (t : ι → Finset α) :
    IsHallCritical t ∅ ↔ hallDeficiency t = 0 := by
  simp [isHallCritical_iff, eq_comm]

/-- When `0 < hallDeficiency t`, `IsHallCritical t S` is equivalent to the truncated-subtraction
identity `#S - #(S.biUnion t) = hallDeficiency t`. -/
theorem isHallCritical_iff_sub_eq_of_pos {t : ι → Finset α} {S : Finset ι}
    (hd : 0 < hallDeficiency t) :
    IsHallCritical t S ↔ #S - #(S.biUnion t) = hallDeficiency t := by
  rw [isHallCritical_iff]
  omega

/-- Every finite family `t : ι → Finset α` possesses at least one Hall-critical index set. -/
theorem exists_isHallCritical (t : ι → Finset α) : ∃ S : Finset ι, IsHallCritical t S := by
  by_cases hd : hallDeficiency t = 0
  · exact ⟨∅, (isHallCritical_empty_iff t).mpr hd⟩
  · obtain ⟨S, hS⟩ := exists_card_sub_card_biUnion_eq_hallDeficiency t
    exact ⟨S, (isHallCritical_iff_sub_eq_of_pos (Nat.pos_of_ne_zero hd)).mpr hS⟩

/-- The *Hall core* of `t : ι → Finset α` is the set of indices belonging to every Hall-critical
subset of `ι`. -/
noncomputable def hallCore (t : ι → Finset α) : Finset ι := by
  classical
  exact univ.filter fun i ↦ ∀ S : Finset ι, IsHallCritical t S → i ∈ S

/-- Definitional characterization of `Finset.hallCore` as a filtered universe. -/
theorem hallCore_def (t : ι → Finset α)
    [DecidablePred fun i ↦ ∀ S : Finset ι, IsHallCritical t S → i ∈ S] :
    hallCore t = univ.filter fun i ↦ ∀ S : Finset ι, IsHallCritical t S → i ∈ S := by
  dsimp only [hallCore]
  exact filter_congr_decidable _ _ _

/-- An index belongs to `hallCore t` if and only if it belongs to every Hall-critical set of `t`. -/
@[simp, grind =]
theorem mem_hallCore_iff {t : ι → Finset α} {i : ι} :
    i ∈ hallCore t ↔ ∀ S : Finset ι, IsHallCritical t S → i ∈ S := by
  classical
  simp [hallCore_def]

/-- The *Hall hull* of `t : ι → Finset α` is the set of indices belonging to at least one
Hall-critical subset of `ι`. -/
noncomputable def hallHull (t : ι → Finset α) : Finset ι := by
  classical
  exact univ.filter fun i ↦ ∃ S : Finset ι, IsHallCritical t S ∧ i ∈ S

/-- Definitional characterization of `Finset.hallHull` as a filtered universe. -/
theorem hallHull_def (t : ι → Finset α)
    [DecidablePred fun i ↦ ∃ S : Finset ι, IsHallCritical t S ∧ i ∈ S] :
    hallHull t = univ.filter fun i ↦ ∃ S : Finset ι, IsHallCritical t S ∧ i ∈ S := by
  dsimp only [hallHull]
  exact filter_congr_decidable _ _ _

/-- An index belongs to `hallHull t` if and only if it belongs to some Hall-critical set of `t`. -/
@[simp, grind =]
theorem mem_hallHull_iff {t : ι → Finset α} {i : ι} :
    i ∈ hallHull t ↔ ∃ S : Finset ι, IsHallCritical t S ∧ i ∈ S := by
  classical
  simp [hallHull_def]

end DeficiencyCritical

section CriticalLattice

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

private lemma isHallCritical_union_inter_aux [DecidableEq ι] {t : ι → Finset α} {A B : Finset ι}
    (hA : IsHallCritical t A) (hB : IsHallCritical t B) :
    IsHallCritical t (A ∪ B) ∧ IsHallCritical t (A ∩ B) ∧
      #(A.biUnion t ∩ B.biUnion t) ≤ #((A ∩ B).biUnion t) := by
  have hU : #(A ∪ B) ≤ #((A ∪ B).biUnion t) + hallDeficiency t :=
    (hallDeficiency_le_iff t (hallDeficiency t)).mp le_rfl (A ∪ B)
  have hI : #(A ∩ B) ≤ #((A ∩ B).biUnion t) + hallDeficiency t :=
    (hallDeficiency_le_iff t (hallDeficiency t)).mp le_rfl (A ∩ B)
  have hA' : #A = #(A.biUnion t) + hallDeficiency t := hA
  have hB' : #B = #(B.biUnion t) + hallDeficiency t := hB
  have hidx : #(A ∪ B) + #(A ∩ B) = #A + #B := card_union_add_card_inter A B
  have hinter : #((A ∩ B).biUnion t) ≤ #(A.biUnion t ∩ B.biUnion t) :=
    card_le_card (biUnion_inter_subset t A B)
  have hval : #((A ∪ B).biUnion t) + #(A.biUnion t ∩ B.biUnion t) =
      #(A.biUnion t) + #(B.biUnion t) := by
    rw [union_biUnion]
    exact card_union_add_card_inter _ _
  rw [isHallCritical_iff, isHallCritical_iff]
  omega

/-- Hall-critical index sets are closed under binary union. -/
theorem IsHallCritical.union [DecidableEq ι] {t : ι → Finset α} {A B : Finset ι}
    (hA : IsHallCritical t A) (hB : IsHallCritical t B) :
    IsHallCritical t (A ∪ B) :=
  (isHallCritical_union_inter_aux hA hB).1

/-- Hall-critical index sets are closed under binary intersection. -/
theorem IsHallCritical.inter [DecidableEq ι] {t : ι → Finset α} {A B : Finset ι}
    (hA : IsHallCritical t A) (hB : IsHallCritical t B) :
    IsHallCritical t (A ∩ B) :=
  (isHallCritical_union_inter_aux hA hB).2.1

/-- Indexed union commutes with binary intersection on Hall-critical sets. -/
theorem IsHallCritical.biUnion_inter_eq [DecidableEq ι] {t : ι → Finset α} {A B : Finset ι}
    (hA : IsHallCritical t A) (hB : IsHallCritical t B) :
    (A ∩ B).biUnion t = A.biUnion t ∩ B.biUnion t :=
  eq_of_subset_of_card_le (biUnion_inter_subset t A B)
    (isHallCritical_union_inter_aux hA hB).2.2

/-- The Hall core `hallCore t` is itself Hall-critical. -/
theorem isHallCritical_hallCore (t : ι → Finset α) : IsHallCritical t (hallCore t) := by
  classical
  let 𝒞 : Finset (Finset ι) := univ.filter (IsHallCritical t)
  obtain ⟨S₀, hS₀⟩ := exists_isHallCritical t
  have h𝒞 : 𝒞.Nonempty := ⟨S₀, mem_filter.mpr ⟨mem_univ S₀, hS₀⟩⟩
  have haux : ∀ 𝒜 : Finset (Finset ι), 𝒜.Nonempty → (∀ S ∈ 𝒜, IsHallCritical t S) →
      IsHallCritical t (univ.filter fun i ↦ ∀ S ∈ 𝒜, i ∈ S) := by
    intro 𝒜
    induction 𝒜 using Finset.induction_on with
    | empty =>
      intro hne
      exact (not_nonempty_empty hne).elim
    | insert S 𝒜 hSnotMem ih =>
      intro _ hmem
      have hS : IsHallCritical t S := hmem S (mem_insert_self S 𝒜)
      by_cases h𝒜 : 𝒜.Nonempty
      · have hfilter : (univ.filter fun i ↦ ∀ T ∈ insert S 𝒜, i ∈ T) =
            S ∩ univ.filter fun i ↦ ∀ T ∈ 𝒜, i ∈ T := by
          ext i
          simp
        rw [hfilter]
        exact hS.inter (ih h𝒜 fun T hT ↦ hmem T (mem_insert_of_mem hT))
      · rw [not_nonempty_iff_eq_empty.mp h𝒜]
        have hfilter : (univ.filter fun i ↦ ∀ T ∈ ({S} : Finset (Finset ι)), i ∈ T) = S := by
          ext i
          simp
        simpa [hfilter] using hS
  have heq : hallCore t = univ.filter fun i ↦ ∀ S ∈ 𝒞, i ∈ S := by
    ext i
    simp [𝒞]
  rw [heq]
  exact haux 𝒞 h𝒞 fun S hS ↦ (mem_filter.mp hS).2

/-- Every Hall-critical set contains `hallCore t`. -/
theorem hallCore_subset_of_isHallCritical {t : ι → Finset α} {S : Finset ι}
    (hS : IsHallCritical t S) :
    hallCore t ⊆ S :=
  fun _ hi ↦ mem_hallCore_iff.mp hi S hS

/-- `hallCore t` is the least element of `{S : Finset ι | IsHallCritical t S}` under inclusion. -/
theorem isLeast_hallCore (t : ι → Finset α) :
    IsLeast {S : Finset ι | IsHallCritical t S} (hallCore t) :=
  ⟨isHallCritical_hallCore t, fun _ hS ↦ hallCore_subset_of_isHallCritical hS⟩

/-- `hallCore t` is empty if and only if `hallDeficiency t = 0`. -/
@[simp]
theorem hallCore_eq_empty_iff (t : ι → Finset α) :
    hallCore t = ∅ ↔ hallDeficiency t = 0 := by
  refine ⟨fun h ↦ ?_, fun hd ↦ subset_empty.mp ?_⟩
  · have hcrit := isHallCritical_hallCore t
    rwa [h, isHallCritical_empty_iff] at hcrit
  · exact hallCore_subset_of_isHallCritical ((isHallCritical_empty_iff t).mpr hd)

/-- The Hall hull `hallHull t` is itself Hall-critical. -/
theorem isHallCritical_hallHull (t : ι → Finset α) : IsHallCritical t (hallHull t) := by
  classical
  let 𝒞 : Finset (Finset ι) := univ.filter (IsHallCritical t)
  obtain ⟨S₀, hS₀⟩ := exists_isHallCritical t
  have h𝒞 : 𝒞.Nonempty := ⟨S₀, mem_filter.mpr ⟨mem_univ S₀, hS₀⟩⟩
  have haux : ∀ 𝒜 : Finset (Finset ι), 𝒜.Nonempty → (∀ S ∈ 𝒜, IsHallCritical t S) →
      IsHallCritical t (𝒜.biUnion id) := by
    intro 𝒜
    induction 𝒜 using Finset.induction_on with
    | empty =>
      intro hne
      exact (not_nonempty_empty hne).elim
    | insert S 𝒜 hSnotMem ih =>
      intro _ hmem
      have hS : IsHallCritical t S := hmem S (mem_insert_self S 𝒜)
      by_cases h𝒜 : 𝒜.Nonempty
      · rw [biUnion_insert]
        exact hS.union (ih h𝒜 fun T hT ↦ hmem T (mem_insert_of_mem hT))
      · rw [not_nonempty_iff_eq_empty.mp h𝒜]
        simpa using hS
  have heq : hallHull t = 𝒞.biUnion id := by
    ext i
    simp [𝒞]
  rw [heq]
  exact haux 𝒞 h𝒞 fun S hS ↦ (mem_filter.mp hS).2

/-- Every Hall-critical set is contained in `hallHull t`. -/
theorem subset_hallHull_of_isHallCritical {t : ι → Finset α} {S : Finset ι}
    (hS : IsHallCritical t S) :
    S ⊆ hallHull t :=
  fun _ hi ↦ mem_hallHull_iff.mpr ⟨S, hS, hi⟩

/-- `hallHull t` is the greatest element of `{S : Finset ι | IsHallCritical t S}` under inclusion.
-/
theorem isGreatest_hallHull (t : ι → Finset α) :
    IsGreatest {S : Finset ι | IsHallCritical t S} (hallHull t) :=
  ⟨isHallCritical_hallHull t, fun _ hS ↦ subset_hallHull_of_isHallCritical hS⟩

/-- The Hall core is contained in the Hall hull for every finite family `t`. -/
theorem hallCore_subset_hallHull (t : ι → Finset α) : hallCore t ⊆ hallHull t :=
  hallCore_subset_of_isHallCritical (isHallCritical_hallHull t)

end CriticalLattice

section ComplementarySlackness

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Any maximum-size partial injective transversal `(D, f)` and any Hall-critical set `S` achieve
equality in the weak duality bound `#D + #S = Fintype.card ι + #(S.biUnion t)`. -/
theorem IsHallCritical.card_add_card_eq {t : ι → Finset α} {D S : Finset ι} {f : D → α}
    (hS : IsHallCritical t S) (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) :
    #D + #S = Fintype.card ι + #(S.biUnion t) := by
  refine Nat.le_antisymm
    (card_add_card_le_card_add_card_biUnion_of_partialInjective t D S f hf hft) ?_
  have hS' : #S = #(S.biUnion t) + hallDeficiency t := hS
  omega

private lemma slackness_eq_aux [DecidableEq ι] {t : ι → Finset α} {D S : Finset ι} {f : D → α}
    (hS : IsHallCritical t S) (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) :
    ((univ : Finset D).filter fun i : D ↦ (i : ι) ∈ S).map ⟨f, hf⟩ = S.biUnion t ∧
      ((univ : Finset D).filter fun i : D ↦ (i : ι) ∉ S).map
        ⟨Subtype.val, Subtype.val_injective⟩ = univ \ S := by
  let A : Finset D := univ.filter fun i ↦ (i : ι) ∈ S
  let B : Finset D := univ.filter fun i ↦ (i : ι) ∉ S
  let e : D ↪ α := ⟨f, hf⟩
  let incl : D ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hA_sub : A.map e ⊆ S.biUnion t := by
    intro a ha
    obtain ⟨i, hiA, rfl⟩ := mem_map.mp ha
    exact mem_biUnion.mpr ⟨i, (mem_filter.mp hiA).2, hft i⟩
  have hB_sub : B.map incl ⊆ univ \ S := by
    intro i hi
    obtain ⟨j, hjB, rfl⟩ := mem_map.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hjB).2⟩
  have hA_le : #A ≤ #(S.biUnion t) := by
    rw [← card_map e]
    exact card_le_card hA_sub
  have hB_le : #B ≤ #(univ \ S) := by
    rw [← card_map incl]
    exact card_le_card hB_sub
  have hAB : #A + #B = #D := by
    simpa [A, B] using card_filter_add_card_filter_not
      (s := (univ : Finset D)) (p := fun i ↦ (i : ι) ∈ S)
  have hι : #(univ \ S) + #S = Fintype.card ι := by
    simpa [inter_eq_right.mpr (subset_univ S)] using card_sdiff_add_card_inter univ S
  have htot : #D + #S = Fintype.card ι + #(S.biUnion t) := hS.card_add_card_eq hf hft hD
  have hA_eq : #(S.biUnion t) ≤ #A := by omega
  have hB_eq : #(univ \ S) ≤ #B := by omega
  refine ⟨eq_of_subset_of_card_le hA_sub ?_, eq_of_subset_of_card_le hB_sub ?_⟩
  · rwa [card_map]
  · rwa [card_map]

/-- Complementary slackness on indices: every index `i ∉ D` omitted by a maximum-size partial
injective transversal `(D, f)` belongs to every Hall-critical set `S`. -/
theorem IsHallCritical.mem_of_notMem {t : ι → Finset α} {D S : Finset ι} {f : D → α}
    (hS : IsHallCritical t S) (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) {i : ι} (hi : i ∉ D) :
    i ∈ S := by
  classical
  have hB := (slackness_eq_aux hS hf hft hD).2
  by_contra hiS
  have himem : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ i, hiS⟩
  rw [← hB, mem_map] at himem
  obtain ⟨j, _, rfl⟩ := himem
  exact hi j.property

/-- Every index `i ∉ D` omitted by a maximum-size partial injective transversal `(D, f)` lies in
`hallCore t`. -/
theorem mem_hallCore_of_notMem_max_partial {t : ι → Finset α} {D : Finset ι} {f : D → α}
    (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) {i : ι} (hi : i ∉ D) :
    i ∈ hallCore t :=
  mem_hallCore_iff.mpr fun _ hS ↦ hS.mem_of_notMem hf hft hD hi

/-- Complementary slackness on values: a maximum-size partial injective transversal `(D, f)` maps
the subtype indices lying in a Hall-critical set `S` onto `S.biUnion t`. -/
theorem IsHallCritical.map_filter_eq_biUnion [DecidableEq ι] {t : ι → Finset α} {D S : Finset ι}
    {f : D → α} (hS : IsHallCritical t S) (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) :
    ((univ : Finset D).filter fun i : D ↦ (i : ι) ∈ S).map ⟨f, hf⟩ = S.biUnion t :=
  (slackness_eq_aux hS hf hft hD).1

/-- Complementary slackness exclusion: for a maximum-size partial injective transversal `(D, f)` and
a Hall-critical set `S`, every matched index `i : D` outside `S` takes its value `f i` outside
`S.biUnion t`. -/
theorem IsHallCritical.notMem_biUnion_of_notMem {t : ι → Finset α} {D S : Finset ι} {f : D → α}
    (hS : IsHallCritical t S) (hf : Injective f) (hft : ∀ i : D, f i ∈ t i)
    (hD : #D = Fintype.card ι - hallDeficiency t) {i : D} (hi : (i : ι) ∉ S) :
    f i ∉ S.biUnion t := by
  classical
  rw [← hS.map_filter_eq_biUnion hf hft hD]
  intro hmem
  obtain ⟨j, hj, hfj⟩ := mem_map.mp hmem
  have hji : j = i := hf hfj
  exact hi (hji ▸ (mem_filter.mp hj).2)

end ComplementarySlackness

section CriticalWitnesses

/-- Concrete three-element family on `Fin 3` sending `0 ↦ {0}`, `1 ↦ {0}`, and `2 ↦ {1}`, whose
Hall core `{0, 1}` is strictly contained in its Hall hull `univ`. -/
def hallCriticalExample : Fin 3 → Finset (Fin 3) :=
  fun i ↦ if i = 0 then {0} else if i = 1 then {0} else {1}

/-- Definitional equality for `Finset.hallCriticalExample`. -/
theorem hallCriticalExample_def :
    hallCriticalExample = fun i : Fin 3 ↦ if i = 0 then {0} else if i = 1 then {0} else {1} :=
  rfl

/-- Value of `hallCriticalExample` at `0`. -/
@[simp, grind =]
theorem hallCriticalExample_zero : hallCriticalExample 0 = {0} :=
  rfl

/-- Value of `hallCriticalExample` at `1`. -/
@[simp, grind =]
theorem hallCriticalExample_one : hallCriticalExample 1 = {0} :=
  rfl

/-- Value of `hallCriticalExample` at `2`. -/
@[simp, grind =]
theorem hallCriticalExample_two : hallCriticalExample 2 = {1} :=
  rfl

/-- `hallCriticalExample` has Hall deficiency `1`. -/
theorem hallDeficiency_hallCriticalExample : hallDeficiency hallCriticalExample = 1 := by
  refine le_antisymm ?_ ?_
  · rw [hallDeficiency_le_iff]
    decide
  · have hle := card_sub_card_biUnion_le_hallDeficiency hallCriticalExample {0, 1}
    have hval :
        #({0, 1} : Finset (Fin 3)) -
          #(({0, 1} : Finset (Fin 3)).biUnion hallCriticalExample) = 1 := by
      decide
    omega

/-- The pair `{0, 1}` is Hall-critical for `hallCriticalExample`. -/
theorem isHallCritical_pair_hallCriticalExample :
    IsHallCritical hallCriticalExample {0, 1} := by
  rw [isHallCritical_iff, hallDeficiency_hallCriticalExample]
  decide

/-- The full index set `univ` is Hall-critical for `hallCriticalExample`. -/
theorem isHallCritical_univ_hallCriticalExample :
    IsHallCritical hallCriticalExample univ := by
  rw [isHallCritical_iff, hallDeficiency_hallCriticalExample]
  decide

/-- The singleton `{0}` is not Hall-critical for `hallCriticalExample`. -/
theorem not_isHallCritical_singleton_zero_hallCriticalExample :
    ¬ IsHallCritical hallCriticalExample {0} := by
  rw [isHallCritical_iff, hallDeficiency_hallCriticalExample]
  decide

/-- On `hallCriticalExample`, a subset of `Fin 3` is deficiency-critical if and only if it is
`{0, 1}` or `univ` (`{0, 1, 2}`). -/
theorem isHallCritical_hallCriticalExample_iff (S : Finset (Fin 3)) :
    IsHallCritical hallCriticalExample S ↔ S = {0, 1} ∨ S = univ := by
  rw [isHallCritical_iff, hallDeficiency_hallCriticalExample]
  revert S
  decide

/-- The Hall core of `hallCriticalExample` equals `{0, 1}`. -/
theorem hallCore_hallCriticalExample : hallCore hallCriticalExample = {0, 1} := by
  refine subset_antisymm
    (hallCore_subset_of_isHallCritical isHallCritical_pair_hallCriticalExample) ?_
  intro i hi
  rw [mem_hallCore_iff]
  intro S hS
  rw [isHallCritical_iff, hallDeficiency_hallCriticalExample] at hS
  revert i S
  decide

/-- The Hall hull of `hallCriticalExample` equals `univ`. -/
theorem hallHull_hallCriticalExample : hallHull hallCriticalExample = univ :=
  subset_antisymm (subset_univ _)
    (subset_hallHull_of_isHallCritical isHallCritical_univ_hallCriticalExample)

/-- For `hallCriticalExample`, the Hall core `{0, 1}` is a strict subset of the Hall hull `univ`. -/
theorem hallCore_ssubset_hallHull_hallCriticalExample :
    hallCore hallCriticalExample ⊂ hallHull hallCriticalExample := by
  rw [hallCore_hallCriticalExample, hallHull_hallCriticalExample]
  decide

/-- On any nontrivial index and value types, there exist a family `t` and a nonempty Hall-tight
index set `S`. -/
theorem exists_isHallTight_of_nontrivial (ι α : Type*) [Nontrivial ι] [Nontrivial α]
    [DecidableEq α] :
    ∃ (t : ι → Finset α) (S : Finset ι), S.Nonempty ∧ IsHallTight t S := by
  obtain ⟨i, _, _⟩ := exists_pair_ne ι
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨fun _ ↦ {a}, {i}, singleton_nonempty i, by simp⟩

/-- On any nontrivial index and value types, there exist a family `t` and a nonempty index set `S`
that is not Hall-tight. -/
theorem exists_not_isHallTight_of_nontrivial (ι α : Type*) [Nontrivial ι] [Nontrivial α]
    [DecidableEq α] :
    ∃ (t : ι → Finset α) (S : Finset ι), S.Nonempty ∧ ¬ IsHallTight t S := by
  obtain ⟨i, _, _⟩ := exists_pair_ne ι
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ {a, b}, {i}, singleton_nonempty i, ?_⟩
  rw [isHallTight_iff, singleton_biUnion, card_singleton, card_pair hab]
  omega

/-- On any nontrivial finite index type and any value type, there exist a family `t` and a
nonempty Hall-critical index set `S`. -/
theorem exists_isHallCritical_of_nontrivial (ι α : Type*) [Fintype ι] [Nontrivial ι]
    [DecidableEq α] :
    ∃ (t : ι → Finset α) (S : Finset ι), S.Nonempty ∧ IsHallCritical t S := by
  refine ⟨fun _ ↦ ∅, univ, univ_nonempty, ?_⟩
  have hbi : (univ : Finset ι).biUnion (fun _ ↦ (∅ : Finset α)) = ∅ := by
    ext a
    simp
  simp [isHallCritical_iff, hbi]

/-- On any nontrivial finite index type and any value type, there exist a family `t` and an index
set `S` that is not Hall-critical. -/
theorem exists_not_isHallCritical_of_nontrivial (ι α : Type*) [Fintype ι] [Nontrivial ι]
    [DecidableEq α] :
    ∃ (t : ι → Finset α) (S : Finset ι), ¬ IsHallCritical t S := by
  refine ⟨fun _ ↦ ∅, ∅, ?_⟩
  rw [isHallCritical_empty_iff, hallDeficiency_empty_family]
  exact Fintype.card_ne_zero

/-- Non-vacuity witness on `Fin 3`: there exist a Hall-satisfying family and a nonempty proper
Hall-tight subset. -/
theorem exists_isHallTight_fin3 :
    ∃ (t : Fin 3 → Finset (Fin 3)) (S : Finset (Fin 3)),
      (∀ U, #U ≤ #(U.biUnion t)) ∧ S.Nonempty ∧ IsHallTight t S := by
  refine ⟨fun i ↦ {i}, {0, 1}, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [isHallTight_iff]
    decide

/-- Non-tautology witness on `Fin 3`: there exist a Hall-satisfying family and a nonempty subset
that is not Hall-tight. -/
theorem exists_not_isHallTight_fin3 :
    ∃ (t : Fin 3 → Finset (Fin 3)) (S : Finset (Fin 3)),
      (∀ U, #U ≤ #(U.biUnion t)) ∧ S.Nonempty ∧ ¬ IsHallTight t S := by
  refine ⟨fun _ ↦ univ, {0}, ?_, singleton_nonempty 0, ?_⟩
  · decide
  · rw [isHallTight_iff]
    decide

/-- Non-vacuity witness on `Fin 3`: there exist a family with positive deficiency and a nonempty
Hall-critical subset. -/
theorem exists_isHallCritical_fin3 :
    ∃ (t : Fin 3 → Finset (Fin 3)) (S : Finset (Fin 3)),
      0 < hallDeficiency t ∧ S.Nonempty ∧ IsHallCritical t S :=
  ⟨hallCriticalExample, {0, 1}, by simp [hallDeficiency_hallCriticalExample], by decide,
    isHallCritical_pair_hallCriticalExample⟩

/-- Non-tautology witness on `Fin 3`: there exist a family with positive deficiency and a nonempty
subset that is not Hall-critical. -/
theorem exists_not_isHallCritical_fin3 :
    ∃ (t : Fin 3 → Finset (Fin 3)) (S : Finset (Fin 3)),
      0 < hallDeficiency t ∧ S.Nonempty ∧ ¬ IsHallCritical t S :=
  ⟨hallCriticalExample, {0}, by simp [hallDeficiency_hallCriticalExample], singleton_nonempty 0,
    not_isHallCritical_singleton_zero_hallCriticalExample⟩

end CriticalWitnesses

end Finset
