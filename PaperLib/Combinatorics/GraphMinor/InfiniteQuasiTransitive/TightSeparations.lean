module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

/-!
# Separation Poset, Submodularity, and Tight Separation Finiteness

Under standard Lean axioms, infrastructure for the oriented separation poset, exact submodularity
of separator
cardinalities, crossing-count submodularity, Thomassen--Woess finiteness of tight bounded-order
separations in connected locally finite graphs, and the finite-crossing theorem.

## Main declarations

* `SimpleGraph.TSepLe`, `SimpleGraph.TSepNested`, `SimpleGraph.sepSup`, `SimpleGraph.sepInf`,
  `SimpleGraph.sepMap`
* `SimpleGraph.IsSeparation.sepSup`, `SimpleGraph.IsSeparation.sepInf`,
  `SimpleGraph.IsSeparation.encard_sepSup_add_encard_sepInf`,
  `SimpleGraph.ncard_crossing_sepInf_add_sepSup_lt`
* `SimpleGraph.finite_componentCompl_of_finite`,
  `SimpleGraph.finite_isTightSeparation_of_mem_inter`,
  `SimpleGraph.finite_isTightSeparation_of_mem_sides`,
  `SimpleGraph.finite_isTightSeparation_crossing`
-/

@[expose] public section

namespace SimpleGraph

section SeparationOrder

variable {V : Type*}

/-- Partial order on oriented separations: `(A, B) ≤ (C, D)` iff `A ⊆ C` and `D ⊆ B`. -/
def TSepLe (s t : Set V × Set V) : Prop := s.1 ⊆ t.1 ∧ t.2 ⊆ s.2

@[simp, grind =]
lemma tsepLe_iff {s t : Set V × Set V} : TSepLe s t ↔ s.1 ⊆ t.1 ∧ t.2 ⊆ s.2 := Iff.rfl

/-- Two separations are nested if they are comparable in `TSepLe` up to orientation swaps. -/
def TSepNested (s t : Set V × Set V) : Prop :=
  TSepLe s t ∨ TSepLe s t.swap ∨ TSepLe s.swap t ∨ TSepLe s.swap t.swap

@[simp, grind =]
lemma tsepNested_iff {s t : Set V × Set V} :
    TSepNested s t ↔ TSepLe s t ∨ TSepLe s t.swap ∨ TSepLe s.swap t ∨ TSepLe s.swap t.swap :=
  Iff.rfl

/-- Join (upper corner) `(A ∪ C, B ∩ D)` of two oriented separations. -/
def sepSup (s t : Set V × Set V) : Set V × Set V := (s.1 ∪ t.1, s.2 ∩ t.2)

@[simp, grind =]
lemma sepSup_fst (s t : Set V × Set V) : (sepSup s t).1 = s.1 ∪ t.1 := rfl

@[simp, grind =]
lemma sepSup_snd (s t : Set V × Set V) : (sepSup s t).2 = s.2 ∩ t.2 := rfl

/-- Meet (lower corner) `(A ∩ C, B ∪ D)` of two oriented separations. -/
def sepInf (s t : Set V × Set V) : Set V × Set V := (s.1 ∩ t.1, s.2 ∪ t.2)

@[simp, grind =]
lemma sepInf_fst (s t : Set V × Set V) : (sepInf s t).1 = s.1 ∩ t.1 := rfl

@[simp, grind =]
lemma sepInf_snd (s t : Set V × Set V) : (sepInf s t).2 = s.2 ∪ t.2 := rfl

/-- Image of a separation under a graph isomorphism. -/
def sepMap {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : Set V × Set V) : Set W × Set W := (e '' s.1, e '' s.2)

@[simp, grind =]
lemma sepMap_fst {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : Set V × Set V) : (sepMap e s).1 = e '' s.1 := rfl

@[simp, grind =]
lemma sepMap_snd {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : Set V × Set V) : (sepMap e s).2 = e '' s.2 := rfl

theorem IsSeparation.mem_left_or_right {G : SimpleGraph V} {A B : Set V}
    (h : G.IsSeparation A B) (x : V) : x ∈ A ∨ x ∈ B := by
  have hx : x ∈ A ∪ B := h.1.symm ▸ Set.mem_univ x
  exact hx

@[refl]
theorem TSepLe.refl (s : Set V × Set V) : TSepLe s s := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

@[trans]
theorem TSepLe.trans {r s t : Set V × Set V} (h₁ : TSepLe r s) (h₂ : TSepLe s t) : TSepLe r t :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem TSepLe.antisymm {s t : Set V × Set V} (h₁ : TSepLe s t) (h₂ : TSepLe t s) : s = t :=
  Prod.ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₂.2 h₁.2)

theorem TSepLe.swap {s t : Set V × Set V} (h : TSepLe s t) : TSepLe t.swap s.swap :=
  ⟨h.2, h.1⟩

theorem sepLe_swap_iff {s t : Set V × Set V} : TSepLe s.swap t.swap ↔ TSepLe t s :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

theorem sepLe_swap_left_iff {s t : Set V × Set V} : TSepLe s.swap t ↔ TSepLe t.swap s :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

theorem sepLe_swap_right_iff {s t : Set V × Set V} : TSepLe s t.swap ↔ TSepLe t s.swap :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

theorem sepInf_le_left (s t : Set V × Set V) : TSepLe (sepInf s t) s :=
  ⟨Set.inter_subset_left, Set.subset_union_left⟩

theorem sepInf_le_right (s t : Set V × Set V) : TSepLe (sepInf s t) t :=
  ⟨Set.inter_subset_right, Set.subset_union_right⟩

theorem le_sepSup_left (s t : Set V × Set V) : TSepLe s (sepSup s t) :=
  ⟨Set.subset_union_left, Set.inter_subset_left⟩

theorem le_sepSup_right (s t : Set V × Set V) : TSepLe t (sepSup s t) :=
  ⟨Set.subset_union_right, Set.inter_subset_right⟩

theorem sepSup_le {r s t : Set V × Set V} (h₁ : TSepLe r t) (h₂ : TSepLe s t) :
    TSepLe (sepSup r s) t :=
  ⟨Set.union_subset h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩

theorem le_sepInf {r s t : Set V × Set V} (h₁ : TSepLe r s) (h₂ : TSepLe r t) :
    TSepLe r (sepInf s t) :=
  ⟨Set.subset_inter h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩

@[simp]
theorem sepSup_swap (s t : Set V × Set V) : (sepSup s t).swap = sepInf s.swap t.swap :=
  Prod.ext rfl rfl

@[simp]
theorem sepInf_swap (s t : Set V × Set V) : (sepInf s t).swap = sepSup s.swap t.swap :=
  Prod.ext rfl rfl

theorem TSepNested.refl (s : Set V × Set V) : TSepNested s s := .inl (.refl s)

theorem TSepNested.symm {s t : Set V × Set V} (h : TSepNested s t) : TSepNested t s := by
  rcases h with h | h | h | h
  · exact .inr (.inr (.inr h.swap))
  · exact .inr (.inl (sepLe_swap_right_iff.mp h))
  · exact .inr (.inr (.inl (sepLe_swap_left_iff.mp h)))
  · exact .inl (sepLe_swap_iff.mp h)

theorem sepNested_swap_left {s t : Set V × Set V} : TSepNested s.swap t ↔ TSepNested s t := by
  simp only [tsepNested_iff, Prod.swap_swap]; tauto

theorem sepNested_swap_right {s t : Set V × Set V} : TSepNested s t.swap ↔ TSepNested s t := by
  simp only [tsepNested_iff, Prod.swap_swap]; tauto

theorem TSepNested.sepInf_or_sepSup {r s t : Set V × Set V} (h : TSepNested r s) :
    TSepNested r (sepInf s t) ∨ TSepNested r (sepSup s t) := by
  rcases h with h | h | h | h
  · exact .inr (.inl (h.trans (le_sepSup_left s t)))
  · exact .inl (.inr (.inl (h.trans (sepInf_le_left s t).swap)))
  · exact .inr (.inr (.inr (.inl (h.trans (le_sepSup_left s t)))))
  · exact .inl (.inr (.inr (.inr (h.trans (sepInf_le_left s t).swap))))

theorem TSepNested.sepSup_of_not_nested {r s t : Set V × Set V}
    (hrs : TSepNested r s) (hrt : TSepNested r t) (hst : ¬ TSepNested s t) :
    TSepNested r (sepSup s t) := by
  by_cases h1 : TSepLe r s ∨ TSepLe r t
  · exact .inl (h1.elim (fun h ↦ h.trans (le_sepSup_left s t))
      (fun h ↦ h.trans (le_sepSup_right s t)))
  by_cases h2 : TSepLe r.swap s ∨ TSepLe r.swap t
  · exact .inr (.inr (.inl (h2.elim (fun h ↦ h.trans (le_sepSup_left s t))
      (fun h ↦ h.trans (le_sepSup_right s t)))))
  push Not at h1 h2
  have hs : TSepLe s r ∨ TSepLe s r.swap := by
    rcases hrs with h | h | h | h
    · exact (h1.1 h).elim
    · exact .inr (sepLe_swap_right_iff.mp h)
    · exact (h2.1 h).elim
    · exact .inl (sepLe_swap_iff.mp h)
  have ht : TSepLe t r ∨ TSepLe t r.swap := by
    rcases hrt with h | h | h | h
    · exact (h1.2 h).elim
    · exact .inr (sepLe_swap_right_iff.mp h)
    · exact (h2.2 h).elim
    · exact .inl (sepLe_swap_iff.mp h)
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact .inr (.inr (.inr (sepSup_le hs ht).swap))
  · exact (hst (.inr (.inl (hs.trans (sepLe_swap_right_iff.mp ht))))).elim
  · exact (hst (.inr (.inl (sepLe_swap_right_iff.mpr
      (ht.trans (sepLe_swap_right_iff.mp hs)))))).elim
  · exact .inr (.inl (sepLe_swap_right_iff.mpr (sepSup_le hs ht)))

theorem TSepNested.sepInf_of_not_nested {r s t : Set V × Set V}
    (hrs : TSepNested r s) (hrt : TSepNested r t) (hst : ¬ TSepNested s t) :
    TSepNested r (sepInf s t) := by
  have h := TSepNested.sepSup_of_not_nested (sepNested_swap_right.mpr hrs)
    (sepNested_swap_right.mpr hrt)
    (fun hn ↦ hst (sepNested_swap_left.mp (sepNested_swap_right.mp hn)))
  rw [← sepInf_swap] at h
  exact sepNested_swap_right.mp h

/-- Submodularity of crossing counts for opposite corners `sepInf s t` and `sepSup s t`. -/
theorem ncard_crossing_sepInf_add_sepSup_lt {S : Set (Set V × Set V)}
    {s t : Set V × Set V} (hs : s ∈ S) (hst : ¬ TSepNested s t)
    (hfs : {r ∈ S | ¬ TSepNested r s}.Finite) (hft : {r ∈ S | ¬ TSepNested r t}.Finite) :
    {r ∈ S | ¬ TSepNested r (sepInf s t)}.ncard +
      {r ∈ S | ¬ TSepNested r (sepSup s t)}.ncard <
      {r ∈ S | ¬ TSepNested r s}.ncard + {r ∈ S | ¬ TSepNested r t}.ncard := by
  classical
  let A : Set (Set V × Set V) := {r ∈ S | ¬ TSepNested r s}
  let B : Set (Set V × Set V) := {r ∈ S | ¬ TSepNested r t}
  let C : Set (Set V × Set V) := {r ∈ S | ¬ TSepNested r (sepInf s t)}
  let D : Set (Set V × Set V) := {r ∈ S | ¬ TSepNested r (sepSup s t)}
  have hCD_sub : C ∪ D ⊆ A ∪ B := by
    rintro r (⟨hrS, hrC⟩ | ⟨hrS, hrD⟩)
    · by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not, A, B] at hnot
      exact hrC (TSepNested.sepInf_of_not_nested (hnot.1 hrS) (hnot.2 hrS) hst)
    · by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not, A, B] at hnot
      exact hrD (TSepNested.sepSup_of_not_nested (hnot.1 hrS) (hnot.2 hrS) hst)
  have hCD_inter_sub : C ∩ D ⊆ A ∩ B := by
    rintro r ⟨⟨hrS, hrC⟩, ⟨-, hrD⟩⟩
    refine ⟨⟨hrS, fun hrs ↦ ?_⟩, ⟨hrS, fun hrt ↦ ?_⟩⟩
    · exact (TSepNested.sepInf_or_sepSup hrs).elim hrC hrD
    · have h1 := TSepNested.sepInf_or_sepSup (t := s) hrt
      have hinf : sepInf t s = sepInf s t := Prod.ext (Set.inter_comm _ _) (Set.union_comm _ _)
      have hsup : sepSup t s = sepSup s t := Prod.ext (Set.union_comm _ _) (Set.inter_comm _ _)
      rw [hinf, hsup] at h1; exact h1.elim hrC hrD
  have hfinAB : (A ∪ B).Finite := hfs.union hft
  have hfinC : C.Finite := hfinAB.subset (Set.subset_union_left.trans hCD_sub)
  have hfinD : D.Finite := hfinAB.subset (Set.subset_union_right.trans hCD_sub)
  have hs_in : s ∈ A ∪ B := .inr ⟨hs, hst⟩
  have hs_not : s ∉ C ∪ D := by
    rintro (⟨-, hns⟩ | ⟨-, hns⟩)
    · exact hns (.inr (.inr (.inr (sepInf_le_left s t).swap)))
    · exact hns (.inl (le_sepSup_left s t))
  have hssub : C ∪ D ⊂ A ∪ B :=
    Set.ssubset_iff_subset_ne.mpr ⟨hCD_sub, fun heq ↦ hs_not (heq ▸ hs_in)⟩
  have hlt1 : (C ∪ D).ncard < (A ∪ B).ncard := Set.ncard_lt_ncard hssub hfinAB
  have hle2 : (C ∩ D).ncard ≤ (A ∩ B).ncard :=
    Set.ncard_le_ncard hCD_inter_sub (hfs.subset Set.inter_subset_left)
  have hsum1 := Set.ncard_union_add_ncard_inter C D hfinC hfinD
  have hsum2 := Set.ncard_union_add_ncard_inter A B hfs hft
  change C.ncard + D.ncard < A.ncard + B.ncard
  omega

/-- The join corner `sepSup` of two separations is a separation. -/
theorem IsSeparation.sepSup {G : SimpleGraph V} {s t : Set V × Set V}
    (hs : G.IsSeparation s.1 s.2) (ht : G.IsSeparation t.1 t.2) :
    G.IsSeparation (SimpleGraph.sepSup s t).1 (SimpleGraph.sepSup s t).2 := by
  refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
  · ext x
    simp only [sepSup_fst, sepSup_snd, Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hxs := hs.mem_left_or_right x
    have hxt := ht.mem_left_or_right x
    tauto
  · simp only [sepSup_fst, sepSup_snd, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_and,
      not_or] at hu hv
    by_cases hus2 : u ∈ s.2
    · have hut2 : u ∉ t.2 := fun h ↦ hu.2 hus2 h
      have hut1 : u ∈ t.1 := (ht.mem_left_or_right u).resolve_right hut2
      exact ht.2 ⟨hut1, hut2⟩ ⟨hv.1.2, hv.2.2⟩ hadj
    · have hus1 : u ∈ s.1 := (hs.mem_left_or_right u).resolve_right hus2
      exact hs.2 ⟨hus1, hus2⟩ ⟨hv.1.1, hv.2.1⟩ hadj

/-- The meet corner `sepInf` of two separations is a separation. -/
theorem IsSeparation.sepInf {G : SimpleGraph V} {s t : Set V × Set V}
    (hs : G.IsSeparation s.1 s.2) (ht : G.IsSeparation t.1 t.2) :
    G.IsSeparation (SimpleGraph.sepInf s t).1 (SimpleGraph.sepInf s t).2 :=
  (IsSeparation.sepSup (s := s.swap) (t := t.swap) hs.symm ht.symm).symm

/-- Exact submodular equality for the separator cardinalities of `sepSup` and `sepInf`. -/
theorem IsSeparation.encard_sepSup_add_encard_sepInf {G : SimpleGraph V} {s t : Set V × Set V}
    (hs : G.IsSeparation s.1 s.2) (ht : G.IsSeparation t.1 t.2) :
    ((SimpleGraph.sepSup s t).1 ∩ (SimpleGraph.sepSup s t).2).encard +
      ((SimpleGraph.sepInf s t).1 ∩ (SimpleGraph.sepInf s t).2).encard =
      (s.1 ∩ s.2).encard + (t.1 ∩ t.2).encard := by
  have hunion : ((SimpleGraph.sepSup s t).1 ∩ (SimpleGraph.sepSup s t).2) ∪
      ((SimpleGraph.sepInf s t).1 ∩ (SimpleGraph.sepInf s t).2) =
      (s.1 ∩ s.2) ∪ (t.1 ∩ t.2) := by
    ext x
    have hxs := hs.mem_left_or_right x
    have hxt := ht.mem_left_or_right x
    simp only [sepSup_fst, sepSup_snd, sepInf_fst, sepInf_snd, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hinter : ((SimpleGraph.sepSup s t).1 ∩ (SimpleGraph.sepSup s t).2) ∩
      ((SimpleGraph.sepInf s t).1 ∩ (SimpleGraph.sepInf s t).2) =
      (s.1 ∩ s.2) ∩ (t.1 ∩ t.2) := by
    ext x
    simp only [sepSup_fst, sepSup_snd, sepInf_fst, sepInf_snd, Set.mem_union, Set.mem_inter_iff]
    tauto
  rw [← Set.encard_union_add_encard_inter, hunion, hinter, Set.encard_union_add_encard_inter]

theorem IsTightSeparation.left_nonempty {G : SimpleGraph V} {A B : Set V}
    (h : G.IsTightSeparation A B) : (A \ B).Nonempty := by
  obtain ⟨-, C₁, -, hC₁, -⟩ := h
  obtain ⟨x, hx⟩ := C₁.nonempty
  exact ⟨x, hC₁ hx⟩

theorem IsTightSeparation.right_nonempty {G : SimpleGraph V} {A B : Set V}
    (h : G.IsTightSeparation A B) : (B \ A).Nonempty := h.symm.left_nonempty

theorem IsTightSeparation.not_le_swap {G : SimpleGraph V} {s : Set V × Set V}
    (h : G.IsTightSeparation s.1 s.2) : ¬ TSepLe s s.swap := fun hle ↦ by
  obtain ⟨x, hx1, hx2⟩ := h.left_nonempty
  exact hx2 (hle.1 hx1)

theorem IsTightSeparation.ne_swap {G : SimpleGraph V} {s : Set V × Set V}
    (h : G.IsTightSeparation s.1 s.2) : s ≠ s.swap := fun heq ↦
  h.not_le_swap (heq ▸ TSepLe.refl s)

section SepMap

variable {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

@[simp]
theorem sepMap_swap (e : G ≃g H) (s : Set V × Set V) :
    sepMap e s.swap = (sepMap e s).swap := rfl

@[simp]
theorem sepMap_refl (s : Set V × Set V) : sepMap (RelIso.refl G.Adj) s = s :=
  Prod.ext (Set.image_id _) (Set.image_id _)

theorem sepMap_trans {U : Type*} {K : SimpleGraph U} (e₁ : G ≃g H) (e₂ : H ≃g K)
    (s : Set V × Set V) : sepMap (e₁.trans e₂) s = sepMap e₂ (sepMap e₁ s) := by
  refine Prod.ext ?_ ?_ <;> (ext x; simp [sepMap])

@[simp]
theorem sepMap_symm_apply (e : G ≃g H) (s : Set V × Set V) :
    sepMap e.symm (sepMap e s) = s := by
  rw [← sepMap_trans]; exact Prod.ext (by simp) (by simp)

@[simp]
theorem sepMap_apply_symm (e : G ≃g H) (s : Set W × Set W) :
    sepMap e (sepMap e.symm s) = s := by
  rw [← sepMap_trans]; exact Prod.ext (by simp) (by simp)

theorem sepMap_injective (e : G ≃g H) : Function.Injective (sepMap e) := fun _ _ h ↦ by
  have := congrArg (sepMap e.symm) h; simpa using this

theorem sepMap_le_iff (e : G ≃g H) {s t : Set V × Set V} :
    TSepLe (sepMap e s) (sepMap e t) ↔ TSepLe s t := by
  simp only [tsepLe_iff, sepMap_fst, sepMap_snd, Set.image_subset_image_iff e.injective]

theorem sepMap_nested_iff (e : G ≃g H) {s t : Set V × Set V} :
    TSepNested (sepMap e s) (sepMap e t) ↔ TSepNested s t := by
  simp only [tsepNested_iff, ← sepMap_swap, sepMap_le_iff]

theorem sepMap_inter (e : G ≃g H) (s : Set V × Set V) :
    (sepMap e s).1 ∩ (sepMap e s).2 = e '' (s.1 ∩ s.2) :=
  (Set.image_inter e.injective).symm

theorem sepMap_encard_inter (e : G ≃g H) (s : Set V × Set V) :
    ((sepMap e s).1 ∩ (sepMap e s).2).encard = (s.1 ∩ s.2).encard := by
  rw [sepMap_inter, e.injective.encard_image]

theorem IsSeparation.sepMap (e : G ≃g H) {s : Set V × Set V}
    (hs : G.IsSeparation s.1 s.2) :
    H.IsSeparation (SimpleGraph.sepMap e s).1 (SimpleGraph.sepMap e s).2 := by
  refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
  · rw [sepMap_fst, sepMap_snd, ← Set.image_union, hs.1,
      Set.image_univ_of_surjective e.surjective]
  · obtain ⟨⟨u₀, hu₀, rfl⟩, huB⟩ := hu
    obtain ⟨⟨v₀, hv₀, rfl⟩, hvA⟩ := hv
    exact hs.2 ⟨hu₀, fun h ↦ huB ⟨u₀, h, rfl⟩⟩ ⟨hv₀, fun h ↦ hvA ⟨v₀, h, rfl⟩⟩
      (e.map_rel_iff.mp hadj)

end SepMap

end SeparationOrder

/-! ### 2. Thomassen--Woess Tight Separation Finiteness and Finite Crossing -/

section TightFiniteness

variable {V : Type*}

/-- In a connected locally finite graph, removing any finite vertex set leaves finitely many
connected components. -/
theorem finite_componentCompl_of_finite {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {S : Set V} (hS : S.Finite) : Finite (G.ComponentCompl S) := by
  let _ : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have heq : (hS.toFinset : Set V) = S := hS.coe_toFinset
  rw [← heq]
  exact G.componentCompl_finite hS.toFinset

/-- Every connected component of `G - (A ∩ B)` lies wholly inside `A \ B` or wholly inside `B \ A`.
-/
theorem IsSeparation.componentCompl_subset_left_or_right {G : SimpleGraph V} {A B : Set V}
    (hsep : G.IsSeparation A B) (C : G.ComponentCompl (A ∩ B)) :
    (C : Set V) ⊆ A \ B ∨ (C : Set V) ⊆ B \ A := by
  obtain ⟨v, hv⟩ := C.nonempty
  have hv_not : v ∉ A ∩ B := C.notMem_of_mem hv
  have hv_side : v ∈ A \ B ∨ v ∈ B \ A := by
    rcases hsep.mem_left_or_right v with hA | hB
    · exact .inl ⟨hA, fun hB ↦ hv_not ⟨hA, hB⟩⟩
    · exact .inr ⟨hB, fun hA ↦ hv_not ⟨hA, hB⟩⟩
  have hwalk_side : ∀ {a b : ((A ∩ B)ᶜ : Set V)},
      (G.induce (A ∩ B)ᶜ).Walk a b → (a.val ∈ A \ B → b.val ∈ A \ B) ∧
        (a.val ∈ B \ A → b.val ∈ B \ A) := by
    intro a b p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b c hab q ih =>
      refine ⟨fun ha ↦ ih.1 ?_, fun ha ↦ ih.2 ?_⟩
      · rcases hsep.mem_left_or_right b.val with hA | hB
        · exact ⟨hA, fun hB ↦ b.property ⟨hA, hB⟩⟩
        · exact (hsep.2 ha ⟨hB, fun hA ↦ b.property ⟨hA, hB⟩⟩ hab).elim
      · rcases hsep.mem_left_or_right b.val with hA | hB
        · exact (hsep.2 ⟨hA, fun hB ↦ b.property ⟨hA, hB⟩⟩ ha hab.symm).elim
        · exact ⟨hB, fun hA ↦ b.property ⟨hA, hB⟩⟩
  rcases hv_side with hvL | hvR
  · refine .inl fun w hw ↦ ?_
    obtain ⟨w_not, hw_eq⟩ := hw
    obtain ⟨v_not, hv_eq⟩ := hv
    obtain ⟨p⟩ := ConnectedComponent.exact (hv_eq.trans hw_eq.symm)
    exact (hwalk_side p).1 hvL
  · refine .inr fun w hw ↦ ?_
    obtain ⟨w_not, hw_eq⟩ := hw
    obtain ⟨v_not, hv_eq⟩ := hv
    obtain ⟨p⟩ := ConnectedComponent.exact (hv_eq.trans hw_eq.symm)
    exact (hwalk_side p).2 hvR

private lemma finite_seps_with_fixed_inter {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {S : Set V} (hS : S.Finite) :
    {s : Set V × Set V | G.IsSeparation s.1 s.2 ∧ s.1 ∩ s.2 = S}.Finite := by
  classical
  have _ : Finite (G.ComponentCompl S) := finite_componentCompl_of_finite hconn hS
  let φ : {s : Set V × Set V | G.IsSeparation s.1 s.2 ∧ s.1 ∩ s.2 = S} →
      Set (G.ComponentCompl S) := fun s ↦ {C | (C : Set V) ⊆ s.val.1 \ s.val.2}
  have hinj : Function.Injective φ := by
    rintro ⟨⟨A₁, B₁⟩, hsep₁, hS₁⟩ ⟨⟨A₂, B₂⟩, hsep₂, hS₂⟩ hφ
    have hside : ∀ {A B : Set V}, G.IsSeparation A B → A ∩ B = S →
        ∀ x : V, x ∈ A \ B ↔ ∃ (hx : x ∉ S), G.componentComplMk hx ∈
          {C : G.ComponentCompl S | (C : Set V) ⊆ A \ B} := fun {A B} hsep hEq x ↦ by
      refine ⟨fun hx ↦ ⟨hEq ▸ fun h ↦ hx.2 h.2, ?_⟩, fun ⟨hx, hC⟩ ↦ hC (G.componentComplMk_mem hx)⟩
      rcases (hEq ▸ hsep.componentCompl_subset_left_or_right) (G.componentComplMk _) with hL | hR
      · exact hL
      · exact (hx.2 (hR (G.componentComplMk_mem _)).1).elim
    have hA_diff : A₁ \ B₁ = A₂ \ B₂ := by
      ext x; rw [hside hsep₁ hS₁, hside hsep₂ hS₂]
      exact exists_congr fun hx ↦ by
        have := congrArg (G.componentComplMk hx ∈ ·) hφ; simpa [φ] using this
    have hA_eq : A₁ = A₂ := by
      rw [← Set.sdiff_union_inter A₁ B₁, ← Set.sdiff_union_inter A₂ B₂, hA_diff, hS₁, hS₂]
    have hB_diff : B₁ \ A₁ = B₂ \ A₂ := by
      ext x
      have h1 := hsep₁.mem_left_or_right x
      have h2 := hsep₂.mem_left_or_right x
      have hA_iff : x ∈ A₁ ↔ x ∈ A₂ := by rw [hA_eq]
      have hS_iff : x ∈ A₁ ∩ B₁ ↔ x ∈ A₂ ∩ B₂ := by rw [hS₁, hS₂]
      simp only [Set.mem_sdiff, Set.mem_inter_iff] at hS_iff ⊢
      tauto
    have hB_eq : B₁ = B₂ := by
      rw [← Set.sdiff_union_inter B₁ A₁, ← Set.sdiff_union_inter B₂ A₂,
        Set.inter_comm B₁ A₁, Set.inter_comm B₂ A₂, hB_diff, hS₁, hS₂]
    exact Subtype.ext (Prod.ext hA_eq hB_eq)
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

private lemma tight_induce_componentCompl {G : SimpleGraph V} {A B : Set V}
    (ht : G.IsTightSeparation A B) {x y : V} (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) (hne : x ≠ y) :
    let H₀ : G.ComponentCompl ({y} : Set V) :=
      G.componentComplMk (Set.mem_singleton_iff.not.mpr hne)
    (A ∩ B) \ {y} ⊆ (H₀ : Set V) ∧
      (G.induce (H₀ : Set V)).IsTightSeparation
        {v : (H₀ : Set V) | v.val ∈ A} {v : (H₀ : Set V) | v.val ∈ B} := by
  classical
  obtain ⟨hsep, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := ht
  have hxnot : x ∉ ({y} : Set V) := Set.mem_singleton_iff.not.mpr hne
  let H₀ : G.ComponentCompl ({y} : Set V) := G.componentComplMk hxnot
  have hy_sub : ({y} : Set V) ⊆ A ∩ B := Set.singleton_subset_iff.mpr hy
  have hC₁_sub : (C₁ : Set V) ⊆ (H₀ : Set V) := by
    obtain ⟨u₁, hu₁, hxu₁⟩ := hn₁ x hx
    have hhom : C₁.hom hy_sub = H₀ := by
      have hu₁_hom : u₁ ∈ (C₁.hom hy_sub : Set V) := C₁.subset_hom hy_sub hu₁
      exact (hu₁_hom.choose_spec.symm).trans (G.componentComplMk_eq_of_adj _ hxnot hxu₁.symm)
    exact hhom ▸ C₁.subset_hom hy_sub
  have hC₂_sub : (C₂ : Set V) ⊆ (H₀ : Set V) := by
    obtain ⟨u₂, hu₂, hxu₂⟩ := hn₂ x hx
    have hhom : C₂.hom hy_sub = H₀ := by
      have hu₂_hom : u₂ ∈ (C₂.hom hy_sub : Set V) := C₂.subset_hom hy_sub hu₂
      exact (hu₂_hom.choose_spec.symm).trans (G.componentComplMk_eq_of_adj _ hxnot hxu₂.symm)
    exact hhom ▸ C₂.subset_hom hy_sub
  have hS_sub : (A ∩ B) \ {y} ⊆ (H₀ : Set V) := by
    intro s ⟨hs, hsny⟩
    obtain ⟨u, hu, hsu⟩ := hn₁ s hs
    exact H₀.mem_of_adj u s (hC₁_sub hu) hsny hsu.symm
  refine ⟨hS_sub, ⟨⟨?_, fun u hu v hv hadj ↦ hsep.2 hu hv hadj⟩, ?_⟩⟩
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hsep.mem_left_or_right v.val
  · let AH : Set (H₀ : Set V) := {v | v.val ∈ A}
    let BH : Set (H₀ : Set V) := {v | v.val ∈ B}
    have hcomp_lift : ∀ (C : G.ComponentCompl (A ∩ B)), (C : Set V) ⊆ (H₀ : Set V) →
        ∃ (CH : (G.induce (H₀ : Set V)).ComponentCompl (AH ∩ BH)),
          ∀ v : (H₀ : Set V), v ∈ CH ↔ v.val ∈ C := by
      intro C hCsub
      obtain ⟨w, hw⟩ := C.nonempty
      have hwH : w ∈ (H₀ : Set V) := hCsub hw
      have hwNot : (⟨w, hwH⟩ : (H₀ : Set V)) ∉ AH ∩ BH := fun h ↦ C.notMem_of_mem hw h
      refine ⟨(G.induce (H₀ : Set V)).componentComplMk hwNot, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
      · obtain ⟨hvNot, hveq⟩ := hv
        obtain ⟨p⟩ := ConnectedComponent.exact hveq
        have hv_not_AB : v.val ∉ A ∩ B := hvNot
        let ι : (G.induce (H₀ : Set V)).induce (AH ∩ BH)ᶜ →g G.induce (A ∩ B)ᶜ :=
          { toFun := fun z ↦ ⟨z.val.val, z.property⟩, map_rel' := id }
        have hr : (G.induce (A ∩ B)ᶜ).Reachable ⟨v.val, hv_not_AB⟩ ⟨w, C.notMem_of_mem hw⟩ :=
          ⟨p.map ι⟩
        exact ⟨hv_not_AB, (ConnectedComponent.eq.mpr hr).trans hw.choose_spec⟩
      · have hvNot : v ∉ AH ∩ BH := fun h ↦ C.notMem_of_mem hv h
        refine ⟨hvNot, ConnectedComponent.eq.mpr ?_⟩
        obtain ⟨p⟩ := ConnectedComponent.exact (hv.choose_spec.trans hw.choose_spec.symm)
        have hp_in_C : ∀ z ∈ p.support, z.val ∈ C := fun z hz ↦ by
          have hr : (G.induce (A ∩ B)ᶜ).Reachable z ⟨w, C.notMem_of_mem hw⟩ := ⟨p.dropUntil z hz⟩
          exact ⟨z.property, (ConnectedComponent.eq.mpr hr).trans hw.choose_spec⟩
        have hgen : ∀ {a b : ((A ∩ B)ᶜ : Set V)} (q : (G.induce (A ∩ B)ᶜ).Walk a b)
            (ha : a.val ∈ (H₀ : Set V)) (hb : b.val ∈ (H₀ : Set V))
            (hall : ∀ z ∈ q.support, z.val ∈ (H₀ : Set V)),
            ((G.induce (H₀ : Set V)).induce (AH ∩ BH)ᶜ).Reachable
              ⟨⟨a.val, ha⟩, a.property⟩ ⟨⟨b.val, hb⟩, b.property⟩ := by
          intro a b q
          induction q with
          | nil => intro ha _ _; exact .refl _
          | @cons a₁ a₂ a₃ hadj r ih =>
            intro ha₁ ha₃ hall
            have ha₂ : a₂.val ∈ (H₀ : Set V) :=
              hall a₂ (List.mem_cons_of_mem _ (Walk.start_mem_support r))
            exact (Adj.reachable (show ((G.induce (H₀ : Set V)).induce (AH ∩ BH)ᶜ).Adj
              ⟨⟨a₁.val, ha₁⟩, a₁.property⟩ ⟨⟨a₂.val, ha₂⟩, a₂.property⟩ from hadj)).trans
              (ih ha₂ ha₃ fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
        exact hgen p v.property hwH fun z hz ↦ hCsub (hp_in_C z hz)
    obtain ⟨CH₁, hCH₁⟩ := hcomp_lift C₁ hC₁_sub
    obtain ⟨CH₂, hCH₂⟩ := hcomp_lift C₂ hC₂_sub
    refine ⟨CH₁, CH₂, fun v hv ↦ hC₁ ((hCH₁ v).mp hv), fun v hv ↦ hC₂ ((hCH₂ v).mp hv),
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨u, hu, hsu⟩ := hn₁ s.val hs
      exact ⟨⟨u, hC₁_sub hu⟩, (hCH₁ _).mpr hu, hsu⟩
    · obtain ⟨u, hu, hsu⟩ := hn₂ s.val hs
      exact ⟨⟨u, hC₂_sub hu⟩, (hCH₂ _).mpr hu, hsu⟩

private lemma component_subset_side_of_disjoint {G : SimpleGraph V} {A B S : Set V}
    (hsep : G.IsSeparation A B) {C : G.ComponentCompl S} (hdisj : Disjoint (C : Set V) (A ∩ B)) :
    (C : Set V) ⊆ A \ B ∨ (C : Set V) ⊆ B \ A := by
  classical
  obtain ⟨v, hvC⟩ := C.nonempty
  have hv_not : v ∉ A ∩ B := Set.disjoint_left.mp hdisj hvC
  have hwalk : ∀ {a b : (Sᶜ : Set V)} (q : (G.induce Sᶜ).Walk a b),
      (∀ z ∈ q.support, z.val ∈ C) →
      (a.val ∈ A \ B → b.val ∈ A \ B) ∧ (a.val ∈ B \ A → b.val ∈ B \ A) := by
    intro a b q
    induction q with
    | nil => intro _; exact ⟨id, id⟩
    | @cons a₁ a₂ a₃ hadj r ih =>
      intro hall
      have ha₂C : a₂.val ∈ C := hall a₂ (List.mem_cons_of_mem _ (Walk.start_mem_support r))
      have ha₂not : a₂.val ∉ A ∩ B := Set.disjoint_left.mp hdisj ha₂C
      have ihr := ih fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
      refine ⟨fun h1 ↦ ihr.1 ?_, fun h1 ↦ ihr.2 ?_⟩
      · rcases hsep.mem_left_or_right a₂.val with hA | hB
        · exact ⟨hA, fun hB ↦ ha₂not ⟨hA, hB⟩⟩
        · exact (hsep.2 h1 ⟨hB, fun hA ↦ ha₂not ⟨hA, hB⟩⟩ hadj).elim
      · rcases hsep.mem_left_or_right a₂.val with hA | hB
        · exact (hsep.2 ⟨hA, fun hB ↦ ha₂not ⟨hA, hB⟩⟩ h1 hadj.symm).elim
        · exact ⟨hB, fun hA ↦ ha₂not ⟨hA, hB⟩⟩
  have hreach_in_C : ∀ {w : V} (_ : w ∈ C),
      (v ∈ A \ B → w ∈ A \ B) ∧ (v ∈ B \ A → w ∈ B \ A) := fun {w} hw ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact (hvC.choose_spec.trans hw.choose_spec.symm)
    refine hwalk p fun z hz ↦ ?_
    have hr : (G.induce Sᶜ).Reachable z ⟨w, hw.choose⟩ := ⟨p.dropUntil z hz⟩
    exact ⟨z.property, (ConnectedComponent.eq.mpr hr).trans hw.choose_spec⟩
  rcases hsep.mem_left_or_right v with hA | hB
  · exact .inl fun w hw ↦ (hreach_in_C hw).1 ⟨hA, fun hB ↦ hv_not ⟨hA, hB⟩⟩
  · exact .inr fun w hw ↦ (hreach_in_C hw).2 ⟨hB, fun hA ↦ hv_not ⟨hA, hB⟩⟩

/-- **Thomassen--Woess Tight Separation Finiteness**: in any connected locally finite simple graph
`G`, for every `ℓ : ℕ` and every vertex `x : V`, only finitely many tight separations of order `ℓ`
contain `x` in their separator. -/
theorem finite_isTightSeparation_of_mem_inter :
    ∀ (ℓ : ℕ) {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (_ : G.Connected) (x : V),
      {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard = ℓ ∧ x ∈ s.1 ∩ s.2}.Finite
  | 0, V, G, _, _, x => by
    have hemp : {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard = (0 : ℕ) ∧ x ∈ s.1 ∩ s.2} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h0 hx
      rw [Nat.cast_zero, Set.encard_eq_zero] at h0
      exact Set.notMem_empty x (h0 ▸ hx)
    rw [hemp]; exact Set.finite_empty
  | 1, V, G, _, hconn, x => by
    refine (finite_seps_with_fixed_inter hconn (Set.finite_singleton x)).subset ?_
    rintro ⟨A, B⟩ ⟨ht, hcard, hx⟩
    refine ⟨ht.1, ?_⟩
    have hfin : (A ∩ B).Finite :=
      Set.encard_ne_top_iff.mp (by rw [hcard]; exact ENat.natCast_ne_top 1)
    have hnc : (A ∩ B).ncard = 1 := Nat.cast_injective (hfin.cast_ncard_eq.trans hcard)
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hx)
      (by rw [hnc]; simp) hfin).symm
  | ℓ + 2, V, G, hLF, hconn, x => by
    classical
    let N : Set V := G.neighborSet x
    have hNfin : N.Finite := Set.toFinite _
    have _ : Finite ↥N := hNfin.to_subtype
    let pairs : Set (↥N × ↥N) :=
      {p | (G.induce ({x} : Set V)ᶜ).Reachable
        ⟨p.1.val, fun h ↦ G.ne_of_adj p.1.property (Set.mem_singleton_iff.mp h).symm⟩
        ⟨p.2.val, fun h ↦ G.ne_of_adj p.2.property (Set.mem_singleton_iff.mp h).symm⟩}
    let pathOf (p : pairs) : (G.induce ({x} : Set V)ᶜ).Walk
        ⟨p.val.1.val, fun h ↦ G.ne_of_adj p.val.1.property (Set.mem_singleton_iff.mp h).symm⟩
        ⟨p.val.2.val, fun h ↦ G.ne_of_adj p.val.2.property (Set.mem_singleton_iff.mp h).symm⟩ :=
            p.property.some
    let Y : Set V := ⋃ p : pairs, {y : V | ∃ hy : y ∉ ({x} : Set V), ⟨y, hy⟩ ∈ (pathOf p).support}
    have hYfin : Y.Finite := by
      refine Set.finite_iUnion fun p ↦ ?_
      refine ((List.finite_toSet (pathOf p).support).image Subtype.val).subset ?_
      rintro y ⟨hy, hmem⟩; exact ⟨⟨y, hy⟩, hmem, rfl⟩
    let Fy (y : V) : Set (Set V × Set V) :=
      {s | G.IsTightSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = ((ℓ + 2 : ℕ) : ℕ∞) ∧
        x ∈ s.1 ∩ s.2 ∧ y ∈ s.1 ∩ s.2}
    have hsub : {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard = ((ℓ + 2 : ℕ) : ℕ∞) ∧ x ∈ s.1 ∩ s.2} ⊆ ⋃ y ∈ Y, Fy y := by
      rintro ⟨A, B⟩ ⟨ht, hcard, hx⟩
      have ⟨hsep, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := ht
      obtain ⟨u₁, hu₁, hxu₁⟩ := hn₁ x hx
      obtain ⟨u₂, hu₂, hxu₂⟩ := hn₂ x hx
      have hfin : (A ∩ B).Finite :=
        Set.encard_ne_top_iff.mp (by rw [hcard]; exact ENat.natCast_ne_top _)
      have hnc : (A ∩ B).ncard = ℓ + 2 := Nat.cast_injective (hfin.cast_ncard_eq.trans hcard)
      have hne_sing : A ∩ B ≠ {x} := fun heq ↦ by rw [heq, Set.ncard_singleton] at hnc; omega
      obtain ⟨z, hzAB, hzx⟩ : ∃ z ∈ A ∩ B, z ≠ x := by
        by_contra hall; push Not at hall
        exact hne_sing (Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz))
          (Set.singleton_subset_iff.mpr hx))
      obtain ⟨w₁, hw₁, hzw₁⟩ := hn₁ z hzAB
      obtain ⟨w₂, hw₂, hzw₂⟩ := hn₂ z hzAB
      have hreach_C : ∀ {C : G.ComponentCompl (A ∩ B)} {a b : V} (ha : a ∈ C) (hb : b ∈ C),
          (G.induce ({x} : Set V)ᶜ).Reachable ⟨a, fun h ↦ C.notMem_of_mem ha (h ▸ hx)⟩
            ⟨b, fun h ↦ C.notMem_of_mem hb (h ▸ hx)⟩ := fun {C a b} ha hb ↦ by
        obtain ⟨q⟩ := ConnectedComponent.exact (ha.choose_spec.trans hb.choose_spec.symm)
        let ι : G.induce (A ∩ B)ᶜ →g G.induce ({x} : Set V)ᶜ :=
          { toFun := fun v ↦ ⟨v.val, fun h ↦ v.property (h ▸ hx)⟩, map_rel' := id }
        exact ⟨q.map ι⟩
      have hreach : (G.induce ({x} : Set V)ᶜ).Reachable
          ⟨u₁, fun h ↦ G.loopless.irrefl x (h ▸ hxu₁)⟩
          ⟨u₂, fun h ↦ G.loopless.irrefl x (h ▸ hxu₂)⟩ := by
        have r1 := hreach_C hu₁ hw₁
        have r2 : (G.induce ({x} : Set V)ᶜ).Reachable
            ⟨w₁, fun h ↦ C₁.notMem_of_mem hw₁ (h ▸ hx)⟩
            ⟨z, Set.mem_singleton_iff.not.mpr hzx⟩ := Adj.reachable hzw₁.symm
        have r3 : (G.induce ({x} : Set V)ᶜ).Reachable ⟨z, Set.mem_singleton_iff.not.mpr hzx⟩
            ⟨w₂, fun h ↦ C₂.notMem_of_mem hw₂ (h ▸ hx)⟩ := Adj.reachable hzw₂
        have r4 := hreach_C hw₂ hu₂
        exact (r1.trans r2).trans (r3.trans r4)
      let p : pairs := ⟨(⟨u₁, hxu₁⟩, ⟨u₂, hxu₂⟩), hreach⟩
      let ι : G.induce ({x} : Set V)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      obtain ⟨y, hy_supp, hyAB⟩ := hsep.exists_mem_inter_of_walk (hC₁ hu₁).1 (hC₂ hu₂).1
        ((pathOf p).map ι)
      rw [Walk.support_map] at hy_supp
      obtain ⟨⟨y₀, hy₀⟩, hy_in, rfl⟩ := List.mem_map.mp hy_supp
      exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨p, hy₀, hy_in⟩) ⟨ht, hcard, hx, hyAB⟩
    refine (hYfin.biUnion fun y hy ↦ ?_).subset hsub
    have hxy : x ≠ y := by
      obtain ⟨p, hynot, -⟩ := Set.mem_iUnion.mp hy
      exact fun h ↦ hynot (Set.mem_singleton_iff.mpr h.symm)
    let H₀ : G.ComponentCompl ({y} : Set V) :=
      G.componentComplMk (Set.mem_singleton_iff.not.mpr hxy)
    have hH₀_conn : (G.induce (H₀ : Set V)).Connected := by
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x, G.componentComplMk_mem _⟩⟩⟩
      obtain ⟨p⟩ := ConnectedComponent.exact
          (a.property.choose_spec.trans b.property.choose_spec.symm)
      have hgen : ∀ {u v : (({y} : Set V)ᶜ : Set V)} (q : (G.induce ({y} : Set V)ᶜ).Walk u v)
          (hu : u.val ∈ (H₀ : Set V)) (hv : v.val ∈ (H₀ : Set V)),
          (G.induce (H₀ : Set V)).Reachable ⟨u.val, hu⟩ ⟨v.val, hv⟩ := fun q ↦ by
        induction q with
        | nil => intro hu _; exact .refl _
        | @cons u₁ u₂ u₃ hadj r ih =>
          intro hu₁ hu₃
          have hu₂ : u₂.val ∈ (H₀ : Set V) := H₀.mem_of_adj u₁.val u₂.val hu₁ u₂.property hadj
          exact (Adj.reachable (show (G.induce (H₀ : Set V)).Adj ⟨u₁.val, hu₁⟩ ⟨u₂.val, hu₂⟩
            from hadj)).trans (ih hu₂ hu₃)
      exact hgen p a.property b.property
    let _ : (G.induce (H₀ : Set V)).LocallyFinite := fun v ↦
      ((Set.toFinite (G.neighborSet v.val)).preimage Subtype.val_injective.injOn).subset
        (fun w hw ↦ hw) |>.fintype
    have hIH := finite_isTightSeparation_of_mem_inter (ℓ + 1) (G.induce (H₀ : Set V)) hH₀_conn
      ⟨x, G.componentComplMk_mem _⟩
    have _ : Finite (G.ComponentCompl ({y} : Set V)) :=
      finite_componentCompl_of_finite hconn (Set.finite_singleton y)
    let restrict (s : Set V × Set V) : Set (H₀ : Set V) × Set (H₀ : Set V) :=
      ({v | v.val ∈ s.1}, {v | v.val ∈ s.2})
    let otherA (s : Set V × Set V) : Set (G.ComponentCompl ({y} : Set V)) :=
      {C | (C : Set V) ⊆ s.1 \ s.2}
    let φ : Fy y →
        {t : Set (H₀ : Set V) × Set (H₀ : Set V) |
          (G.induce (H₀ : Set V)).IsTightSeparation t.1 t.2 ∧
          (t.1 ∩ t.2).encard = ((ℓ + 1 : ℕ) : ℕ∞) ∧
          (⟨x, G.componentComplMk_mem _⟩ : (H₀ : Set V)) ∈ t.1 ∩ t.2} ×
        Set (G.ComponentCompl ({y} : Set V)) := fun s ↦ by
      have hres := tight_induce_componentCompl s.property.1 s.property.2.2.1 s.property.2.2.2 hxy
      refine ⟨⟨restrict s.val, hres.2, ?_, s.property.2.2.1⟩, otherA s.val⟩
      have himg : Subtype.val '' ((restrict s.val).1 ∩ (restrict s.val).2) =
          (s.val.1 ∩ s.val.2) \ {y} := by
        ext v; constructor
        · rintro ⟨⟨w, hwH⟩, ⟨hw1, hw2⟩, rfl⟩
          exact ⟨⟨hw1, hw2⟩, fun h ↦ H₀.notMem_of_mem hwH h⟩
        · rintro ⟨⟨hv1, hv2⟩, hvy⟩
          exact ⟨⟨v, hres.1 ⟨⟨hv1, hv2⟩, hvy⟩⟩, ⟨hv1, hv2⟩, rfl⟩
      rw [← Subtype.val_injective.encard_image, himg]
      have hfin : (s.val.1 ∩ s.val.2).Finite :=
        Set.encard_ne_top_iff.mp (by rw [s.property.2.1]; exact ENat.natCast_ne_top _)
      have hadd := Set.encard_sdiff_add_encard_of_subset
          (Set.singleton_subset_iff.mpr s.property.2.2.2)
      rw [s.property.2.1, Set.encard_singleton] at hadd
      have hfin' : ((s.val.1 ∩ s.val.2) \ {y}).Finite := hfin.subset Set.sdiff_subset
      rw [← hfin'.cast_ncard_eq] at hadd ⊢
      norm_cast at hadd ⊢; omega
    have hinj : Function.Injective φ := by
      rintro ⟨⟨A₁, B₁⟩, ht₁, hc₁, hx₁, hy₁⟩ ⟨⟨A₂, B₂⟩, ht₂, hc₂, hx₂, hy₂⟩ hφ
      have hres₁ := (tight_induce_componentCompl ht₁ hx₁ hy₁ hxy).1
      have hres₂ := (tight_induce_componentCompl ht₂ hx₂ hy₂ hxy).1
      have h1 : restrict (A₁, B₁) = restrict (A₂, B₂) := congrArg (fun p ↦ p.1.val) hφ
      have h2 : otherA (A₁, B₁) = otherA (A₂, B₂) := congrArg Prod.snd hφ
      have hmem_outside : ∀ {A B : Set V} (hsep : G.IsSeparation A B)
          (hsubH : (A ∩ B) \ {y} ⊆ (H₀ : Set V)) {v : V} (hvy : v ≠ y) (hvH : v ∉ (H₀ : Set V)),
          let C : G.ComponentCompl ({y} : Set V) :=
            G.componentComplMk (Set.mem_singleton_iff.not.mpr hvy)
          (v ∈ A ↔ C ∈ otherA (A, B)) ∧ (v ∈ B ↔ C ∉ otherA (A, B)) := by
        intro A B hsep hsubH v hvy hvH C
        have hCne : C ≠ H₀ := fun h ↦ hvH (h ▸ G.componentComplMk_mem _)
        have hdisj : Disjoint (C : Set V) (A ∩ B) := Set.disjoint_left.mpr fun w hwC hwAB ↦ by
          by_cases hwy : w = y
          · exact C.notMem_of_mem hwC (Set.mem_singleton_iff.mpr hwy)
          · exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hCne) hwC
              (hsubH ⟨hwAB, Set.mem_singleton_iff.not.mpr hwy⟩)
        have hvC : v ∈ C := G.componentComplMk_mem _
        rcases component_subset_side_of_disjoint hsep hdisj with hL | hR
        · have hvL : v ∈ A \ B := hL hvC
          exact ⟨⟨fun _ ↦ hL, fun _ ↦ hvL.1⟩,
            ⟨fun hvB ↦ (hvL.2 hvB).elim, fun hnot ↦ (hnot hL).elim⟩⟩
        · have hvR : v ∈ B \ A := hR hvC
          have hnot : C ∉ otherA (A, B) := fun hL ↦ hvR.2 (hL hvC).1
          exact ⟨⟨fun hvA ↦ (hvR.2 hvA).elim, fun hL ↦ (hnot hL).elim⟩,
            ⟨fun _ ↦ hnot, fun _ ↦ hvR.1⟩⟩
      have hAeq : A₁ = A₂ := by
        ext v
        by_cases hvy : v = y
        · subst hvy; exact iff_of_true hy₁.1 hy₂.1
        · by_cases hvH : v ∈ (H₀ : Set V)
          · have := congrArg (fun p ↦ (⟨v, hvH⟩ : (H₀ : Set V)) ∈ p.1) h1
            simpa [restrict] using this
          · rw [(hmem_outside ht₁.1 hres₁ hvy hvH).1, (hmem_outside ht₂.1 hres₂ hvy hvH).1, h2]
      have hBeq : B₁ = B₂ := by
        ext v
        by_cases hvy : v = y
        · subst hvy; exact iff_of_true hy₁.2 hy₂.2
        · by_cases hvH : v ∈ (H₀ : Set V)
          · have := congrArg (fun p ↦ (⟨v, hvH⟩ : (H₀ : Set V)) ∈ p.2) h1
            simpa [restrict] using this
          · rw [(hmem_outside ht₁.1 hres₁ hvy hvH).2, (hmem_outside ht₂.1 hres₂ hvy hvH).2, h2]
      exact Subtype.ext (Prod.ext hAeq hBeq)
    have _ : Finite {t : Set (H₀ : Set V) × Set (H₀ : Set V) |
        (G.induce (H₀ : Set V)).IsTightSeparation t.1 t.2 ∧
        (t.1 ∩ t.2).encard = ((ℓ + 1 : ℕ) : ℕ∞) ∧
        (⟨x, G.componentComplMk_mem _⟩ : (H₀ : Set V)) ∈ t.1 ∩ t.2} := hIH.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

/-- In a connected locally finite graph, only finitely many tight separations of order `< k`
contain a given vertex in their separator. -/
theorem finite_isTightSeparation_lt_of_mem_inter {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) (x : V) :
    {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ x ∈ s.1 ∩ s.2}.Finite := by
  have hsub : {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ x ∈ s.1 ∩ s.2} ⊆
      ⋃ ℓ : Fin k, {s | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard = (ℓ.val : ℕ∞) ∧ x ∈ s.1 ∩ s.2} := by
    rintro s ⟨ht, hlt, hx⟩
    cases hcard : (s.1 ∩ s.2).encard with
    | top => simp [hcard] at hlt
    | coe n =>
      rw [hcard] at hlt
      exact Set.mem_iUnion.mpr ⟨⟨n, Nat.cast_lt.mp hlt⟩, ht, hcard, hx⟩
  exact (Set.finite_iUnion fun ℓ : Fin k ↦
    finite_isTightSeparation_of_mem_inter ℓ.val G hconn x).subset hsub

/-- In a connected locally finite graph, only finitely many tight separations of order `< k`
separate two fixed vertices `u` and `v` (`u ∈ s.1 ∧ v ∈ s.2`). -/
theorem finite_isTightSeparation_of_mem_sides {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) (u v : V) :
    {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ u ∈ s.1 ∧ v ∈ s.2}.Finite := by
  obtain ⟨p⟩ := hconn.preconnected u v
  have hsub : {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ u ∈ s.1 ∧ v ∈ s.2} ⊆
      ⋃ x ∈ ({z | z ∈ p.support} : Set V), {s | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard < k ∧ x ∈ s.1 ∩ s.2} := by
    rintro ⟨A, B⟩ ⟨ht, hlt, hu, hv⟩
    obtain ⟨x, hxp, hxAB⟩ := ht.1.exists_mem_inter_of_walk hu hv p
    exact Set.mem_biUnion hxp ⟨ht, hlt, hxAB⟩
  exact ((List.finite_toSet p.support).biUnion fun x _ ↦
    finite_isTightSeparation_lt_of_mem_inter hconn k x).subset hsub

/-- **Finite Crossing Theorem**: in a connected locally finite graph, any finite-order separation
is crossed by only finitely many tight separations of order `< k`. -/
theorem finite_isTightSeparation_crossing {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) {A B : Set V} (hsep : G.IsSeparation A B)
    (hfin : (A ∩ B).Finite) :
    {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ ¬ TSepNested s (A, B)}.Finite := by
  classical
  have _ : Finite (G.ComponentCompl (A ∩ B)) := finite_componentCompl_of_finite hconn hfin
  let pick (C : G.ComponentCompl (A ∩ B)) : V := C.nonempty.some
  let F : Set V := (A ∩ B) ∪ Set.range pick
  have hFfin : F.Finite := hfin.union (Set.finite_range pick)
  have hnested_of_F_sub : ∀ {C D : Set V}, G.IsTightSeparation C D → F ⊆ C \ D →
      TSepNested (C, D) (A, B) := by
    intro C D htCD hFsub
    obtain ⟨hsepCD, -, K₂, -, hK₂, -, hnK₂⟩ := htCD
    have hAB_disj_D : Disjoint (A ∩ B) D := Set.disjoint_left.mpr fun x hxAB hxD ↦
      (hFsub (.inl hxAB)).2 hxD
    obtain ⟨w₀, hw₀⟩ := K₂.nonempty
    have hw₀_not : w₀ ∉ A ∩ B := fun h ↦ Set.disjoint_left.mp hAB_disj_D h (hK₂ hw₀).1
    let M₀ : G.ComponentCompl (A ∩ B) := G.componentComplMk hw₀_not
    have hK₂_sub : (K₂ : Set V) ⊆ (M₀ : Set V) := by
      intro w hw
      obtain ⟨p⟩ := ConnectedComponent.exact (hw.choose_spec.trans hw₀.choose_spec.symm)
      have hgen : ∀ {a b : ((C ∩ D)ᶜ : Set V)} (q : (G.induce (C ∩ D)ᶜ).Walk a b),
          (∀ z ∈ q.support, z.val ∈ K₂) → b.val ∈ M₀ → a.val ∈ M₀ := fun q ↦ by
        induction q with
        | nil => intro _ hb; exact hb
        | @cons a₁ a₂ a₃ hadj r ih =>
          intro hall hb
          have ha₂M : a₂.val ∈ M₀ := ih (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) hb
          have ha₁K : a₁.val ∈ K₂ := hall a₁ (Walk.start_mem_support _)
          have ha₁not : a₁.val ∉ A ∩ B := fun h ↦ Set.disjoint_left.mp hAB_disj_D h (hK₂ ha₁K).1
          exact M₀.mem_of_adj a₂.val a₁.val ha₂M ha₁not hadj.symm
      exact hgen p (fun z hz ↦ ⟨z.property, (ConnectedComponent.eq.mpr ⟨p.dropUntil z hz⟩).trans
        hw₀.choose_spec⟩) (G.componentComplMk_mem hw₀_not)
    have hCD_sub : C ∩ D ⊆ (M₀ : Set V) := by
      intro s hs
      obtain ⟨u, huK₂, hsu⟩ := hnK₂ s hs
      have hsnot : s ∉ A ∩ B := fun h ↦ Set.disjoint_left.mp hAB_disj_D h hs.2
      exact M₀.mem_of_adj u s (hK₂_sub huK₂) hsnot hsu.symm
    have hD_sub : D ⊆ (M₀ : Set V) := by
      intro v hvD
      have hvnot : v ∉ A ∩ B := fun h ↦ Set.disjoint_left.mp hAB_disj_D h hvD
      let M : G.ComponentCompl (A ∩ B) := G.componentComplMk hvnot
      by_cases hM : M = M₀
      · exact hM ▸ G.componentComplMk_mem hvnot
      · have hdisj_M : Disjoint (M : Set V) (C ∩ D) := Set.disjoint_left.mpr fun z hzM hzCD ↦
          Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hM) hzM (hCD_sub hzCD)
        rcases component_subset_side_of_disjoint hsepCD hdisj_M with hL | hR
        · exact ((hL (G.componentComplMk_mem hvnot)).2 hvD).elim
        · have hpick_in : pick M ∈ M := M.nonempty.some_mem
          have hpick_L : pick M ∈ C \ D := hFsub (.inr ⟨M, rfl⟩)
          exact (hpick_L.2 (hR hpick_in).1).elim
    rcases hsep.componentCompl_subset_left_or_right M₀ with hMA | hMB
    · have hDA : D ⊆ A := hD_sub.trans (hMA.trans Set.sdiff_subset)
      have hBC : B ⊆ C := fun v hvB ↦ by
        rcases hsepCD.mem_left_or_right v with hC | hD
        · exact hC
        · exact ((hMA (hD_sub hD)).2 hvB).elim
      exact .inr (.inr (.inl ⟨hDA, hBC⟩))
    · have hDB : D ⊆ B := hD_sub.trans (hMB.trans Set.sdiff_subset)
      have hAC : A ⊆ C := fun v hvA ↦ by
        rcases hsepCD.mem_left_or_right v with hC | hD
        · exact hC
        · exact ((hMB (hD_sub hD)).2 hvA).elim
      exact .inr (.inr (.inr ⟨hDB, hAC⟩))
  have hsub : {s : Set V × Set V | G.IsTightSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard < k ∧ ¬ TSepNested s (A, B)} ⊆
      (⋃ x ∈ F, {s | G.IsTightSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard < k ∧ x ∈ s.1 ∩ s.2}) ∪
      (⋃ p ∈ F ×ˢ F, {s | G.IsTightSeparation s.1 s.2 ∧
        (s.1 ∩ s.2).encard < k ∧ p.1 ∈ s.1 ∧ p.2 ∈ s.2}) := by
    rintro ⟨C, D⟩ ⟨ht, hlt, hnc⟩
    by_cases hhit : ∃ x ∈ F, x ∈ C ∩ D
    · obtain ⟨x, hxF, hxCD⟩ := hhit
      exact .inl (Set.mem_biUnion hxF ⟨ht, hlt, hxCD⟩)
    · push Not at hhit
      have hnotL : ¬ F ⊆ C \ D := fun h ↦ hnc (hnested_of_F_sub ht h)
      have hnotR : ¬ F ⊆ D \ C := fun h ↦
        hnc (sepNested_swap_left.mp (hnested_of_F_sub ht.symm h))
      rw [Set.not_subset] at hnotL hnotR
      obtain ⟨y, hyF, hyNotL⟩ := hnotL
      obtain ⟨x, hxF, hxNotR⟩ := hnotR
      have hxC : x ∈ C := by
        rcases ht.1.mem_left_or_right x with hC | hD
        · exact hC
        · by_contra hxnotC; exact hxNotR ⟨hD, hxnotC⟩
      have hyD : y ∈ D := by
        rcases ht.1.mem_left_or_right y with hC | hD
        · by_contra hynotD; exact hyNotL ⟨hC, hynotD⟩
        · exact hD
      exact .inr (Set.mem_biUnion (Set.mk_mem_prod hxF hyF) ⟨ht, hlt, hxC, hyD⟩)
  exact ((hFfin.biUnion fun x _ ↦ finite_isTightSeparation_lt_of_mem_inter hconn k x).union
    ((hFfin.prod hFfin).biUnion fun p _ ↦
      finite_isTightSeparation_of_mem_sides hconn k p.1 p.2)).subset hsub

end TightFiniteness

end SimpleGraph
