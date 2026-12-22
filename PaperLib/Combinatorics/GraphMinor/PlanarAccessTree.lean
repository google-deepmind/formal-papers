module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessDecomp

/-!
# Nested Cut Sets and Dunwoody Structure Trees

This module develops crossing cuts, Dunwoody's opposite-corner crossing inequality
(`SimpleGraph.ncard_cross_opposite_corners_lt`), discrete nested cut sets
(`SimpleGraph.NestedCuts`), their Dunwoody structure trees (`SimpleGraph.NestedCuts.cutTree`), the
canonical bijection between tree edges and unoriented cuts
(`SimpleGraph.NestedCuts.cutTreeEdgeEquiv`), and the empty-vertex minimal-cut partition theorem
(`SimpleGraph.NestedCuts.emptyVertex_minimal_partition`).

## Main declarations

* `SimpleGraph.PaCutCross`, `SimpleGraph.not_cutCrosses_inter_of_not_cross`,
  `SimpleGraph.cutCrosses_of_cutCrosses_inter_of_nested`,
  `SimpleGraph.ncard_cross_opposite_corners_lt`: crossing cuts and opposite-corner minimization.
* `SimpleGraph.NestedCuts`, `SimpleGraph.NestedCuts.UnorientedCut`,
  `SimpleGraph.NestedCuts.TreeVertex`, `SimpleGraph.NestedCuts.principalVertex`,
  `SimpleGraph.NestedCuts.edgeVertex`, `SimpleGraph.NestedCuts.cutTree`,
  `SimpleGraph.NestedCuts.cutTree_isTree`, `SimpleGraph.NestedCuts.cutTreeEdgeEquiv`,
  `SimpleGraph.NestedCuts.mem_treeSide_edgeVertex_iff`, `SimpleGraph.NestedCuts.minimalCuts`,
  `SimpleGraph.NestedCuts.emptyVertex_minimal_partition`: structure trees of nested cut sets.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Crossing Cuts and Opposite-Corner Minimization -/

section CutCrossing

variable {U : Type*}

/-- Two subsets `A B : Set U` *cross* when all four Boolean corners are nonempty. -/
def PaCutCross (A B : Set U) : Prop :=
  (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty

lemma cutCrosses_iff {A B : Set U} :
    PaCutCross A B ↔
      (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty := Iff.rfl

lemma PaCutCross.symm {A B : Set U} (h : PaCutCross A B) : PaCutCross B A :=
  ⟨by rw [Set.inter_comm]; exact h.1, by rw [Set.inter_comm]; exact h.2.2.1,
   by rw [Set.inter_comm]; exact h.2.1, by rw [Set.inter_comm]; exact h.2.2.2⟩

@[simp]
lemma paCutCross_compl_l (A B : Set U) : PaCutCross Aᶜ B ↔ PaCutCross A B := by
  simp only [cutCrosses_iff, compl_compl]
  tauto

@[simp]
lemma cutCrosses_compl_right (A B : Set U) : PaCutCross A Bᶜ ↔ PaCutCross A B := by
  simp only [cutCrosses_iff, compl_compl]
  tauto

lemma not_cutCrosses_self (A : Set U) : ¬ PaCutCross A A := fun h ↦ by
  obtain ⟨x, hx1, hx2⟩ := h.2.1; exact hx2 hx1

lemma not_cutCrosses_compl_self (A : Set U) : ¬ PaCutCross A Aᶜ := by
  rw [cutCrosses_compl_right]; exact not_cutCrosses_self A

lemma not_cutCrosses_of_subset {A B : Set U} (h : A ⊆ B) : ¬ PaCutCross A B := fun hc ↦ by
  obtain ⟨x, hxA, hxB⟩ := hc.2.1; exact hxB (h hxA)

lemma not_cutCrosses_iff_subset {A B : Set U} :
    ¬ PaCutCross A B ↔ A ⊆ Bᶜ ∨ A ⊆ B ∨ B ⊆ A ∨ Aᶜ ⊆ B := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [Set.not_subset] at h1 h2 h3 h4
    obtain ⟨x1, hx1A, hx1B⟩ := h1
    obtain ⟨x2, hx2A, hx2B⟩ := h2
    obtain ⟨x3, hx3B, hx3A⟩ := h3
    obtain ⟨x4, hx4A, hx4B⟩ := h4
    exact h ⟨⟨x1, hx1A, Classical.not_not.mp hx1B⟩, ⟨x2, hx2A, hx2B⟩,
      ⟨x3, hx3A, hx3B⟩, ⟨x4, hx4A, hx4B⟩⟩
  · rintro (h | h | h | h) hc
    · obtain ⟨x, hxA, hxB⟩ := hc.1; exact h hxA hxB
    · obtain ⟨x, hxA, hxB⟩ := hc.2.1; exact hxB (h hxA)
    · obtain ⟨x, hxA, hxB⟩ := hc.2.2.1; exact hxA (h hxB)
    · obtain ⟨x, hxA, hxB⟩ := hc.2.2.2; exact hxB (h hxA)

lemma image_smul_compl {Γ : Type*} [Group Γ] [MulAction Γ U] (g : Γ) (S : Set U) :
    ((g • ·) '' S)ᶜ = (g • ·) '' Sᶜ := by
  ext x
  constructor
  · intro hx
    exact ⟨g⁻¹ • x, fun hmem ↦ hx ⟨g⁻¹ • x, hmem, smul_inv_smul g x⟩, smul_inv_smul g x⟩
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
    exact hy ((MulAction.injective g hEq).symm ▸ hz)

lemma cutCrosses_image_iff {Γ : Type*} [Group Γ] [MulAction Γ U] (g : Γ) (A B : Set U) :
    PaCutCross ((g • ·) '' A) ((g • ·) '' B) ↔ PaCutCross A B := by
  have himg_inter : ∀ S T : Set U,
      (((g • ·) '' S) ∩ ((g • ·) '' T)).Nonempty ↔ (S ∩ T).Nonempty := fun S T ↦ by
    rw [← Set.image_inter (MulAction.injective g), Set.image_nonempty]
  simp only [cutCrosses_iff, image_smul_compl, himg_inter]

/-- If `E` crosses neither `A` nor `B`, and `A` crosses `B`, then `E` crosses neither `A ∩ B` nor
`Aᶜ ∩ Bᶜ`. -/
lemma not_cutCrosses_inter_of_not_cross {A B E : Set U} (hAB : PaCutCross A B)
    (hAE : ¬ PaCutCross A E) (hBE : ¬ PaCutCross B E) :
    ¬ PaCutCross (A ∩ B) E ∧ ¬ PaCutCross (Aᶜ ∩ Bᶜ) E := by
  have aux : ∀ X Y : Set U, PaCutCross X Y → ¬ PaCutCross X E → ¬ PaCutCross Y E →
      ¬ PaCutCross (X ∩ Y) E := by
    intro X Y hXY hXE hYE hcr
    rcases not_cutCrosses_iff_subset.mp hXE with h1 | h1 | h1 | h1
    · obtain ⟨x, ⟨hxX, _⟩, hxE⟩ := hcr.1; exact h1 hxX hxE
    · obtain ⟨x, ⟨hxX, _⟩, hxE⟩ := hcr.2.1; exact hxE (h1 hxX)
    · rcases not_cutCrosses_iff_subset.mp hYE with h2 | h2 | h2 | h2
      · obtain ⟨x, ⟨_, hxY⟩, hxE⟩ := hcr.1; exact h2 hxY hxE
      · obtain ⟨x, ⟨_, hxY⟩, hxE⟩ := hcr.2.1; exact hxE (h2 hxY)
      · obtain ⟨x, hxXY, hxE⟩ := hcr.2.2.1; exact hxXY ⟨h1 hxE, h2 hxE⟩
      · obtain ⟨x, hxX, hxY⟩ := hXY.2.2.2
        exact hxX (h1 (h2 hxY))
    · rcases not_cutCrosses_iff_subset.mp hYE with h2 | h2 | h2 | h2
      · obtain ⟨x, ⟨_, hxY⟩, hxE⟩ := hcr.1; exact h2 hxY hxE
      · obtain ⟨x, ⟨_, hxY⟩, hxE⟩ := hcr.2.1; exact hxE (h2 hxY)
      · obtain ⟨x, hxX, hxY⟩ := hXY.2.2.2
        exact hxY (h2 (h1 hxX))
      · obtain ⟨x, hxXY, hxE⟩ := hcr.2.2.2
        exact hxXY ⟨by_contra fun hxX ↦ hxE (h1 hxX), by_contra fun hxY ↦ hxE (h2 hxY)⟩
  exact ⟨aux A B hAB hAE hBE, aux Aᶜ Bᶜ
    ((paCutCross_compl_l A Bᶜ).mpr ((cutCrosses_compl_right A B).mpr hAB))
    (fun h ↦ hAE ((paCutCross_compl_l A E).mp h))
    (fun h ↦ hBE ((paCutCross_compl_l B E).mp h))⟩

/-- Stage-1 crossing monotonicity: if `A` crosses `B`, `C` does not cross `B`, and `C` crosses
`A ∩ B`, then `C` already crosses `A`. -/
lemma cutCrosses_of_cutCrosses_inter_of_nested {A B C : Set U} (hAB : PaCutCross A B)
    (hCB : ¬ PaCutCross C B) (hI : PaCutCross (A ∩ B) C) : PaCutCross A C := by
  have hBC : ¬ PaCutCross B C := fun h ↦ hCB h.symm
  rcases not_cutCrosses_iff_subset.mp hBC with h | h | h | h
  · obtain ⟨x, ⟨_, hxB⟩, hxC⟩ := hI.1; exact (h hxB hxC).elim
  · obtain ⟨x, ⟨_, hxB⟩, hxC⟩ := hI.2.1; exact (hxC (h hxB)).elim
  · refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hI.1; exact ⟨x, hxA, hxC⟩
    · obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hI.2.1; exact ⟨x, hxA, hxC⟩
    · obtain ⟨x, hxAB, hxC⟩ := hI.2.2.1
      exact ⟨x, fun hxA ↦ hxAB ⟨hxA, h hxC⟩, hxC⟩
    · obtain ⟨x, hxA, hxB⟩ := hAB.2.2.2
      exact ⟨x, hxA, fun hxC ↦ hxB (h hxC)⟩
  · have hI' : PaCutCross (A ∩ B) Cᶜ := (cutCrosses_compl_right _ _).mpr hI
    refine (cutCrosses_compl_right A C).mp ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hI'.1; exact ⟨x, hxA, hxC⟩
    · obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hI'.2.1; exact ⟨x, hxA, hxC⟩
    · obtain ⟨x, hxAB, hxC⟩ := hI'.2.2.1
      have hCsub : Cᶜ ⊆ B := fun z hz ↦ by_contra fun hzB ↦ hz (h hzB)
      exact ⟨x, fun hxA ↦ hxAB ⟨hxA, hCsub hxC⟩, hxC⟩
    · obtain ⟨x, hxA, hxB⟩ := hAB.2.2.2
      exact ⟨x, hxA, fun hxCc ↦ hxCc (h hxB)⟩

/-- Dunwoody's strict opposite-corner crossing count drop: for any complement-closed family `ℱ`
with finite crossing sets, if `A, B ∈ ℱ` cross then
`μ(A ∩ B) + μ(Aᶜ ∩ Bᶜ) + 4 ≤ μ(A) + μ(B)`. -/
theorem ncard_cross_opposite_corners_lt {ℱ : Set (Set U)}
    (hcompl : ∀ C ∈ ℱ, Cᶜ ∈ ℱ) {A B : Set U} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (hAB : PaCutCross A B)
    (hfinA : {C ∈ ℱ | PaCutCross A C}.Finite) (hfinB : {C ∈ ℱ | PaCutCross B C}.Finite)
    (hfin1 : {C ∈ ℱ | PaCutCross (A ∩ B) C}.Finite)
    (hfin2 : {C ∈ ℱ | PaCutCross (Aᶜ ∩ Bᶜ) C}.Finite) :
    {C ∈ ℱ | PaCutCross (A ∩ B) C}.ncard + {C ∈ ℱ | PaCutCross (Aᶜ ∩ Bᶜ) C}.ncard + 4 ≤
      {C ∈ ℱ | PaCutCross A C}.ncard + {C ∈ ℱ | PaCutCross B C}.ncard := by
  classical
  let sA := hfinA.toFinset
  let sB := hfinB.toFinset
  let s1 := hfin1.toFinset
  let s2 := hfin2.toFinset
  let Uf : Finset (Set U) := sA ∪ sB ∪ s1 ∪ s2
  have hcard : ∀ (s : Set (Set U)) (hf : s.Finite) (hsub : hf.toFinset ⊆ Uf),
      s.ncard = ∑ C ∈ Uf, if C ∈ hf.toFinset then (1 : ℕ) else 0 := by
    intro s hf hsub
    rw [Set.ncard_eq_toFinset_card s hf, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub, Nat.cast_id]
  have hs1_sub : s1 ⊆ Uf := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hs2_sub : s2 ⊆ Uf := fun x hx ↦ Finset.mem_union_right _ hx
  have hsA_sub : sA ⊆ Uf := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hsB_sub : sB ⊆ Uf := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  rw [hcard _ hfin1 hs1_sub, hcard _ hfin2 hs2_sub, hcard _ hfinA hsA_sub, hcard _ hfinB hsB_sub]
  let lhs : Set U → ℕ := fun C ↦
    (if C ∈ s1 then 1 else 0) + (if C ∈ s2 then 1 else 0)
  let rhs : Set U → ℕ := fun C ↦
    (if C ∈ sA then 1 else 0) + (if C ∈ sB then 1 else 0)
  have hle_pt : ∀ C ∈ Uf, lhs C ≤ rhs C := by
    intro C hC
    have hCF : C ∈ ℱ := by
      rcases Finset.mem_union.mp hC with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (hfinA.mem_toFinset.mp h1).1
          · exact (hfinB.mem_toFinset.mp h2).1
        · exact (hfin1.mem_toFinset.mp h3).1
      · exact (hfin2.mem_toFinset.mp h4).1
    have hmem_sA : C ∈ sA ↔ PaCutCross A C := by simp [sA, hCF]
    have hmem_sB : C ∈ sB ↔ PaCutCross B C := by simp [sB, hCF]
    have hmem_s1 : C ∈ s1 ↔ PaCutCross (A ∩ B) C := by simp [s1, hCF]
    have hmem_s2 : C ∈ s2 ↔ PaCutCross (Aᶜ ∩ Bᶜ) C := by simp [s2, hCF]
    dsimp only [lhs, rhs]
    simp only [hmem_sA, hmem_sB, hmem_s1, hmem_s2]
    by_cases hAC : PaCutCross A C <;> by_cases hBC : PaCutCross B C
    · simp only [hAC, hBC, ↓reduceIte]; split_ifs <;> omega
    · simp only [hAC, hBC, ↓reduceIte, add_zero]
      rcases not_cutCrosses_iff_subset.mp hBC with h | h | h | h
      · have h1 : ¬ PaCutCross (A ∩ B) C := fun hc ↦ by
          obtain ⟨x, ⟨_, hxB⟩, hxC⟩ := hc.1; exact h hxB hxC
        simp only [h1, ↓reduceIte, zero_add]; split_ifs <;> omega
      · have h1 : ¬ PaCutCross (A ∩ B) C := fun hc ↦ by
          obtain ⟨x, ⟨_, hxB⟩, hxC⟩ := hc.2.1; exact hxC (h hxB)
        simp only [h1, ↓reduceIte, zero_add]; split_ifs <;> omega
      · have h2 : ¬ PaCutCross (Aᶜ ∩ Bᶜ) C := fun hc ↦ by
          obtain ⟨x, ⟨_, hxBc⟩, hxC⟩ := hc.1; exact hxBc (h hxC)
        simp only [h2, ↓reduceIte, add_zero]; split_ifs <;> omega
      · have h2 : ¬ PaCutCross (Aᶜ ∩ Bᶜ) C := fun hc ↦ by
          obtain ⟨x, ⟨_, hxBc⟩, hxCc⟩ := hc.2.1; exact hxCc (h hxBc)
        simp only [h2, ↓reduceIte, add_zero]; split_ifs <;> omega
    · simp only [hAC, hBC, ↓reduceIte, zero_add]
      rcases not_cutCrosses_iff_subset.mp hAC with h | h | h | h
      · have h1 : ¬ PaCutCross (A ∩ B) C := fun hc ↦ by
          obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hc.1; exact h hxA hxC
        simp only [h1, ↓reduceIte, zero_add]; split_ifs <;> omega
      · have h1 : ¬ PaCutCross (A ∩ B) C := fun hc ↦ by
          obtain ⟨x, ⟨hxA, _⟩, hxC⟩ := hc.2.1; exact hxC (h hxA)
        simp only [h1, ↓reduceIte, zero_add]; split_ifs <;> omega
      · have h2 : ¬ PaCutCross (Aᶜ ∩ Bᶜ) C := fun hc ↦ by
          obtain ⟨x, ⟨hxAc, _⟩, hxC⟩ := hc.1; exact hxAc (h hxC)
        simp only [h2, ↓reduceIte, add_zero]; split_ifs <;> omega
      · have h2 : ¬ PaCutCross (Aᶜ ∩ Bᶜ) C := fun hc ↦ by
          obtain ⟨x, ⟨hxAc, _⟩, hxCc⟩ := hc.2.1; exact hxCc (h hxAc)
        simp only [h2, ↓reduceIte, add_zero]; split_ifs <;> omega
    · have ⟨h1, h2⟩ := not_cutCrosses_inter_of_not_cross hAB hAC hBC
      simp only [hAC, hBC, h1, h2, ↓reduceIte]; omega
  have hA_ne_Ac : A ≠ Aᶜ := fun h ↦ by
    obtain ⟨x, hxA, _⟩ := hAB.1; exact (h ▸ hxA : x ∈ Aᶜ) hxA
  have hB_ne_Bc : B ≠ Bᶜ := fun h ↦ by
    obtain ⟨x, _, hxB⟩ := hAB.1; exact (h ▸ hxB : x ∈ Bᶜ) hxB
  have hA_ne_B : A ≠ B := fun h ↦ not_cutCrosses_self A (h ▸ hAB)
  have hA_ne_Bc : A ≠ Bᶜ := fun h ↦ not_cutCrosses_compl_self B (h ▸ hAB).symm
  have hAc_ne_B : Aᶜ ≠ B := fun h ↦ hA_ne_Bc (by rw [← h, compl_compl])
  have hAc_ne_Bc : Aᶜ ≠ Bᶜ := fun h ↦ hA_ne_B (compl_injective h)
  let Q : Finset (Set U) := {A, Aᶜ, B, Bᶜ}
  have hQ_card : Q.card = 4 := by
    have h1 : A ∉ ({Aᶜ, B, Bᶜ} : Finset (Set U)) := by
      simp [hA_ne_Ac, hA_ne_B, hA_ne_Bc]
    have h2 : Aᶜ ∉ ({B, Bᶜ} : Finset (Set U)) := by simp [hAc_ne_B, hAc_ne_Bc]
    have h3 : B ∉ ({Bᶜ} : Finset (Set U)) := by simp [hB_ne_Bc]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hQ_sub : Q ⊆ Uf := by
    intro C hC
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hC | hC | hC | hC <;> rw [hC]
    · exact hsB_sub (hfinB.mem_toFinset.mpr ⟨hA, hAB.symm⟩)
    · exact hsB_sub (hfinB.mem_toFinset.mpr
        ⟨hcompl A hA, (cutCrosses_compl_right B A).mpr hAB.symm⟩)
    · exact hsA_sub (hfinA.mem_toFinset.mpr ⟨hB, hAB⟩)
    · exact hsA_sub (hfinA.mem_toFinset.mpr ⟨hcompl B hB, (cutCrosses_compl_right A B).mpr hAB⟩)
  have hQ_drop : ∀ C ∈ Q, lhs C + 1 ≤ rhs C := by
    intro C hC
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hC | hC | hC | hC <;> rw [hC]
    · have h1 : A ∉ s1 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_left (hfin1.mem_toFinset.mp hm).2
      have h2 : A ∉ s2 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_left
          ((cutCrosses_compl_right (Aᶜ ∩ Bᶜ) A).mpr (hfin2.mem_toFinset.mp hm).2)
      have h3 : A ∈ sB := hfinB.mem_toFinset.mpr ⟨hA, hAB.symm⟩
      simp only [lhs, rhs, h1, h2, h3, ↓reduceIte]; omega
    · have h1 : Aᶜ ∉ s1 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_left
          ((cutCrosses_compl_right (A ∩ B) A).mp (hfin1.mem_toFinset.mp hm).2)
      have h2 : Aᶜ ∉ s2 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_left (hfin2.mem_toFinset.mp hm).2
      have h3 : Aᶜ ∈ sB :=
        hfinB.mem_toFinset.mpr ⟨hcompl A hA, (cutCrosses_compl_right B A).mpr hAB.symm⟩
      simp only [lhs, rhs, h1, h2, h3, ↓reduceIte]; omega
    · have h1 : B ∉ s1 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_right (hfin1.mem_toFinset.mp hm).2
      have h2 : B ∉ s2 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_right
          ((cutCrosses_compl_right (Aᶜ ∩ Bᶜ) B).mpr (hfin2.mem_toFinset.mp hm).2)
      have h3 : B ∈ sA := hfinA.mem_toFinset.mpr ⟨hB, hAB⟩
      simp only [lhs, rhs, h1, h2, h3, ↓reduceIte]; omega
    · have h1 : Bᶜ ∉ s1 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_right
          ((cutCrosses_compl_right (A ∩ B) B).mp (hfin1.mem_toFinset.mp hm).2)
      have h2 : Bᶜ ∉ s2 := fun hm ↦
        not_cutCrosses_of_subset Set.inter_subset_right (hfin2.mem_toFinset.mp hm).2
      have h3 : Bᶜ ∈ sA :=
        hfinA.mem_toFinset.mpr ⟨hcompl B hB, (cutCrosses_compl_right A B).mpr hAB⟩
      simp only [lhs, rhs, h1, h2, h3, ↓reduceIte]; omega
  have hsum_lhs : ∑ C ∈ Uf, lhs C =
      (∑ C ∈ Uf, if C ∈ s1 then 1 else 0) + ∑ C ∈ Uf, if C ∈ s2 then 1 else 0 :=
    Finset.sum_add_distrib
  have hsum_rhs : ∑ C ∈ Uf, rhs C =
      (∑ C ∈ Uf, if C ∈ sA then 1 else 0) + ∑ C ∈ Uf, if C ∈ sB then 1 else 0 :=
    Finset.sum_add_distrib
  rw [← hsum_lhs, ← hsum_rhs, ← Finset.sum_sdiff hQ_sub, ← Finset.sum_sdiff hQ_sub]
  have h1 : ∑ C ∈ Uf \ Q, lhs C ≤ ∑ C ∈ Uf \ Q, rhs C :=
    Finset.sum_le_sum fun C hC ↦ hle_pt C (Finset.sdiff_subset hC)
  have h2 : (∑ C ∈ Q, lhs C) + 4 ≤ ∑ C ∈ Q, rhs C := by
    have := Finset.sum_le_sum hQ_drop
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hQ_card] at this
    exact this
  omega

end CutCrossing

/-! ### 2. Discrete Nested Cut Sets and Their Structure Trees -/

section StructureTree

/-- A discrete nested cut set on `U`: proper, complement-closed, pairwise non-crossing cuts such
that only finitely many cuts separate any two elements of `U`. -/
structure NestedCuts (U : Type u) where
  /-- The set of oriented cuts. -/
  cuts : Set (Set U)
  /-- Every cut and its complement are nonempty. -/
  proper : ∀ A ∈ cuts, A.Nonempty ∧ Aᶜ.Nonempty
  /-- Closed under complementation. -/
  compl_mem : ∀ A ∈ cuts, Aᶜ ∈ cuts
  /-- Pairwise nested (non-crossing). -/
  nested : ∀ A ∈ cuts, ∀ B ∈ cuts, ¬ PaCutCross A B
  /-- Only finitely many cuts separate any two points of `U`. -/
  sep_finite : ∀ u v : U, {A ∈ cuts | u ∈ A ∧ v ∉ A}.Finite

namespace NestedCuts

variable {U : Type u} (S : NestedCuts U)

lemma ne_compl_of_mem {A : Set U} (hA : A ∈ S.cuts) : A ≠ Aᶜ := fun h ↦ by
  obtain ⟨x, hx⟩ := (S.proper A hA).1
  exact (h ▸ hx : x ∈ Aᶜ) hx

/-- Setoid identifying each cut `A ∈ S.cuts` with its complement `Aᶜ`. -/
def unorientedSetoid : Setoid S.cuts where
  r A B := A.val = B.val ∨ A.val = B.valᶜ
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, compl_compl]))
      trans := fun h1 h2 ↦ by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (h1.trans (congrArg compl h2))
        · exact Or.inl (h1.trans (by rw [h2, compl_compl])) }

/-- The type of unoriented cuts `{A, Aᶜ}` of `S`. -/
def UnorientedCut : Type u := Quotient S.unorientedSetoid

/-- Quotient projection of an oriented cut to its unoriented cut. -/
def toUnoriented (A : S.cuts) : S.UnorientedCut := Quotient.mk S.unorientedSetoid A

@[simp]
lemma toUnoriented_eq_iff {A B : S.cuts} :
    S.toUnoriented A = S.toUnoriented B ↔ A.val = B.val ∨ A.val = B.valᶜ :=
  Quotient.eq (r := S.unorientedSetoid)

/-- A vertex of the Dunwoody structure tree `T(S)`: a consistent orientation of `S` at finite
symmetric difference from every principal orientation. -/
@[ext]
structure TreeVertex (S : NestedCuts U) where
  /-- The chosen orientation (one side of each unoriented cut). -/
  orient : Set (Set U)
  /-- All chosen sides lie in `S.cuts`. -/
  sub : orient ⊆ S.cuts
  /-- Exactly one of `A` and `Aᶜ` is chosen for every `A ∈ S.cuts`. -/
  dichot : ∀ A ∈ S.cuts, A ∈ orient ↔ Aᶜ ∉ orient
  /-- Upward closure under set inclusion inside `S.cuts`. -/
  upward : ∀ A ∈ orient, ∀ B ∈ S.cuts, A ⊆ B → B ∈ orient
  /-- Only finitely many chosen cuts omit any given `u : U`. -/
  finDiff : ∀ u : U, {A ∈ orient | u ∉ A}.Finite

lemma TreeVertex.not_mem_compl {S : NestedCuts U} (O : S.TreeVertex) {A : Set U}
    (hA : A ∈ O.orient) : Aᶜ ∉ O.orient :=
  (O.dichot A (O.sub hA)).mp hA

/-- The principal vertex of `T(S)` associated to `u : U`. -/
def principalVertex (u : U) : S.TreeVertex where
  orient := {A ∈ S.cuts | u ∈ A}
  sub := fun _ h ↦ h.1
  dichot := fun A hA ↦ by simp [S.compl_mem A hA, hA]
  upward := fun _ hA B hB hsub ↦ ⟨hB, hsub hA.2⟩
  finDiff := fun v ↦ by
    convert S.sep_finite u v using 1
    ext A; simp [and_assoc]

@[simp]
lemma mem_principalVertex_orient (u : U) {A : Set U} :
    A ∈ (S.principalVertex u).orient ↔ A ∈ S.cuts ∧ u ∈ A := Iff.rfl

/-- Difference set `O₁.orient \ O₂.orient` between two tree vertices is finite. -/
lemma diff_orient_finite [Nonempty U] (O₁ O₂ : S.TreeVertex) :
    (O₁.orient \ O₂.orient).Finite := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hsub : O₁.orient \ O₂.orient ⊆
      {A ∈ O₁.orient | u ∉ A} ∪ compl '' {B ∈ O₂.orient | u ∉ B} := by
    intro A ⟨hA1, hA2⟩
    by_cases hu : u ∈ A
    · right
      refine ⟨Aᶜ, ⟨Classical.not_not.mp ((O₂.dichot A (O₁.sub hA1)).not.mp hA2),
        fun hc ↦ hc hu⟩, compl_compl A⟩
    · exact Or.inl ⟨hA1, hu⟩
  exact ((O₁.finDiff u).union ((O₂.finDiff u).image compl)).subset hsub

lemma compl_bijOn_diff (O₁ O₂ : S.TreeVertex) :
    Set.BijOn compl (O₁.orient \ O₂.orient) (O₂.orient \ O₁.orient) := by
  refine ⟨?_, fun _ _ _ _ h ↦ compl_injective h, ?_⟩
  · intro A ⟨hA1, hA2⟩
    have hAs := O₁.sub hA1
    exact ⟨Classical.not_not.mp ((O₂.dichot A hAs).not.mp hA2), O₁.not_mem_compl hA1⟩
  · intro B ⟨hB2, hB1⟩
    have hBs := O₂.sub hB2
    refine ⟨Bᶜ, ⟨Classical.not_not.mp ((O₁.dichot B hBs).not.mp hB1), O₂.not_mem_compl hB2⟩,
      compl_compl B⟩

lemma ncard_diff_symm (O₁ O₂ : S.TreeVertex) :
    (O₁.orient \ O₂.orient).ncard = (O₂.orient \ O₁.orient).ncard :=
  Set.ncard_congr (fun A _ ↦ Aᶜ)
    (fun _ h ↦ (S.compl_bijOn_diff O₁ O₂).mapsTo h)
    (fun _ _ _ _ h ↦ compl_injective h)
    (fun B hB ↦ by obtain ⟨A, hA, rfl⟩ := (S.compl_bijOn_diff O₁ O₂).surjOn hB; exact ⟨A, hA, rfl⟩)

lemma diff_eq_empty_iff (O₁ O₂ : S.TreeVertex) :
    O₁.orient \ O₂.orient = ∅ ↔ O₁ = O₂ := by
  constructor
  · intro h
    ext A
    constructor
    · intro h1; by_contra h2; exact Set.eq_empty_iff_forall_notMem.mp h A ⟨h1, h2⟩
    · intro h2
      by_contra h1
      have ⟨B, hB, _⟩ := (S.compl_bijOn_diff O₁ O₂).surjOn ⟨h2, h1⟩
      exact Set.eq_empty_iff_forall_notMem.mp h B hB
  · rintro rfl; simp

/-- The structure tree `T(S)` on `S.TreeVertex`: two orientations are adjacent iff they differ
on exactly one cut (equivalently, one unoriented cut). -/
def cutTree : SimpleGraph S.TreeVertex where
  Adj O₁ O₂ := (O₁.orient \ O₂.orient).ncard = 1
  symm := ⟨fun O₁ O₂ h ↦ by rwa [S.ncard_diff_symm O₂ O₁]⟩
  loopless := ⟨fun O h ↦ by simp at h⟩

@[simp]
lemma cutTree_adj_iff (O₁ O₂ : S.TreeVertex) :
    S.cutTree.Adj O₁ O₂ ↔ (O₁.orient \ O₂.orient).ncard = 1 := Iff.rfl

/-- Canonical endpoint vertex `O_A` of the tree edge corresponding to `A ∈ S.cuts`. -/
def edgeVertex (A : Set U) (hA : A ∈ S.cuts) : S.TreeVertex where
  orient := {B ∈ S.cuts | A ⊆ B ∨ Aᶜ ⊂ B}
  sub := fun _ h ↦ h.1
  dichot := fun B hB ↦ by
    constructor
    · rintro ⟨_, h | h⟩ ⟨_, h' | h'⟩
      · obtain ⟨x, hxA⟩ := (S.proper A hA).1; exact h' hxA (h hxA)
      · exact h'.2 (Set.compl_subset_compl.mpr h)
      · exact h.2 (by simpa using Set.compl_subset_compl.mpr h')
      · obtain ⟨x, hxAc⟩ := (S.proper A hA).2; exact h'.1 hxAc (h.1 hxAc)
    · intro hnot
      refine ⟨hB, ?_⟩
      rcases not_cutCrosses_iff_subset.mp (S.nested A hA B hB) with h1 | h1 | h1 | h1
      · exact (hnot ⟨S.compl_mem B hB, Or.inl h1⟩).elim
      · exact Or.inl h1
      · by_cases hEq : A = B
        · exact Or.inl hEq.le
        · have hss : Aᶜ ⊂ Bᶜ := ⟨Set.compl_subset_compl.mpr h1,
            fun h2 ↦ hEq (Set.Subset.antisymm (Set.compl_subset_compl.mp h2) h1)⟩
          exact (hnot ⟨S.compl_mem B hB, Or.inr hss⟩).elim
      · by_cases hEq : Aᶜ = B
        · exact (hnot ⟨S.compl_mem B hB, Or.inl (by rw [← hEq, compl_compl])⟩).elim
        · exact Or.inr ⟨h1, fun h2 ↦ hEq (Set.Subset.antisymm h1 h2)⟩
  upward := fun B ⟨_, hB⟩ C hC hBC ↦
    ⟨hC, hB.elim (fun h ↦ Or.inl (h.trans hBC)) (fun h ↦ Or.inr (lt_of_lt_of_le h hBC))⟩
  finDiff := fun u ↦ by
    obtain ⟨w, hw⟩ := (S.proper A hA).1
    obtain ⟨v, hv⟩ := (S.proper A hA).2
    refine ((S.sep_finite w u).union (S.sep_finite v u)).subset ?_
    rintro B ⟨⟨hBs, hAsub | hAcsub⟩, huB⟩
    · exact Or.inl ⟨hBs, hAsub hw, huB⟩
    · exact Or.inr ⟨hBs, hAcsub.1 hv, huB⟩

@[simp]
lemma mem_edgeVertex_orient {A B : Set U} (hA : A ∈ S.cuts) :
    B ∈ (S.edgeVertex A hA).orient ↔ B ∈ S.cuts ∧ (A ⊆ B ∨ Aᶜ ⊂ B) := Iff.rfl

lemma self_mem_edgeVertex_orient {A : Set U} (hA : A ∈ S.cuts) :
    A ∈ (S.edgeVertex A hA).orient := ⟨hA, Or.inl le_rfl⟩

lemma diff_edgeVertex_compl {A : Set U} (hA : A ∈ S.cuts) :
    (S.edgeVertex A hA).orient \ (S.edgeVertex Aᶜ (S.compl_mem A hA)).orient = {A} := by
  ext B
  simp only [Set.mem_sdiff, mem_edgeVertex_orient, compl_compl, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hAsub | hAcsub⟩, hnot⟩
    · by_contra hne
      exact hnot ⟨hB, Or.inr ⟨hAsub, fun h ↦ hne (Set.Subset.antisymm h hAsub)⟩⟩
    · exact (hnot ⟨hB, Or.inl hAcsub.1⟩).elim
  · intro hBA
    rw [hBA]
    refine ⟨⟨hA, Or.inl le_rfl⟩, ?_⟩
    rintro ⟨_, h1 | h2⟩
    · obtain ⟨x, hx⟩ := (S.proper A hA).2; exact hx (h1 hx)
    · exact h2.ne rfl

lemma cutTree_adj_edgeVertex {A : Set U} (hA : A ∈ S.cuts) :
    S.cutTree.Adj (S.edgeVertex A hA) (S.edgeVertex Aᶜ (S.compl_mem A hA)) := by
  rw [cutTree_adj_iff, S.diff_edgeVertex_compl hA, Set.ncard_singleton]

/-- If two tree vertices satisfy `O₁.orient \ O₂.orient = {A}`, then they are canonically
`edgeVertex A` and `edgeVertex Aᶜ`. -/
lemma eq_edgeVertex_of_diff_eq_singleton {O₁ O₂ : S.TreeVertex} {A : Set U}
    (hdiff : O₁.orient \ O₂.orient = {A}) :
    ∃ (hA : A ∈ S.cuts),
      O₁ = S.edgeVertex A hA ∧ O₂ = S.edgeVertex Aᶜ (S.compl_mem A hA) := by
  have hA1 : A ∈ O₁.orient \ O₂.orient := hdiff.symm ▸ Set.mem_singleton A
  have hA : A ∈ S.cuts := O₁.sub hA1.1
  have hdiff2 : O₂.orient \ O₁.orient = {Aᶜ} := by
    ext B
    constructor
    · intro hB
      obtain ⟨C, hC, rfl⟩ := (S.compl_bijOn_diff O₁ O₂).surjOn hB
      have hCA : C = A := Set.mem_singleton_iff.mp (hdiff ▸ hC)
      exact hCA ▸ Set.mem_singleton Aᶜ
    · intro hB; rw [Set.mem_singleton_iff.mp hB]
      exact (S.compl_bijOn_diff O₁ O₂).mapsTo hA1
  have hAc2 : Aᶜ ∈ O₂.orient := (hdiff2.symm ▸ Set.mem_singleton Aᶜ).1
  have hle1 : (S.edgeVertex A hA).orient ⊆ O₁.orient := by
    rintro B ⟨hBs, hAsub | hAcsub⟩
    · exact O₁.upward A hA1.1 B hBs hAsub
    · have hB2 : B ∈ O₂.orient := O₂.upward Aᶜ hAc2 B hBs hAcsub.1
      by_contra hB1
      have : B = Aᶜ := Set.mem_singleton_iff.mp (hdiff2 ▸ ⟨hB2, hB1⟩)
      exact hAcsub.ne this.symm
  have hO1 : O₁ = S.edgeVertex A hA := by
    ext B
    refine ⟨fun hB1 ↦ ?_, fun hB ↦ hle1 hB⟩
    by_contra hnot
    have hBc : Bᶜ ∈ (S.edgeVertex A hA).orient :=
      Classical.not_not.mp (((S.edgeVertex A hA).dichot B (O₁.sub hB1)).not.mp hnot)
    exact O₁.not_mem_compl hB1 (hle1 hBc)
  have hO2 : O₂ = S.edgeVertex Aᶜ (S.compl_mem A hA) := by
    have hle2 : (S.edgeVertex Aᶜ (S.compl_mem A hA)).orient ⊆ O₂.orient := by
      rintro B ⟨hBs, hAcsub | hAsub⟩
      · exact O₂.upward Aᶜ hAc2 B hBs hAcsub
      · rw [compl_compl] at hAsub
        have hB1 : B ∈ O₁.orient := O₁.upward A hA1.1 B hBs hAsub.1
        by_contra hB2
        have : B = A := Set.mem_singleton_iff.mp (hdiff ▸ ⟨hB1, hB2⟩)
        exact hAsub.ne this.symm
    ext B
    refine ⟨fun hB2 ↦ ?_, fun hB ↦ hle2 hB⟩
    by_contra hnot
    have hBc : Bᶜ ∈ (S.edgeVertex Aᶜ (S.compl_mem A hA)).orient :=
      Classical.not_not.mp
        (((S.edgeVertex Aᶜ (S.compl_mem A hA)).dichot B (O₂.sub hB2)).not.mp hnot)
    exact O₂.not_mem_compl hB2 (hle2 hBc)
  exact ⟨hA, hO1, hO2⟩

/-- In `S.cutTree`, traversing any edge other than `s(O_A, O_{Aᶜ})` preserves membership of `A`. -/
lemma mem_orient_iff_of_adj_ne {O₁ O₂ : S.TreeVertex} {A : Set U} (hA : A ∈ S.cuts)
    (hadj : S.cutTree.Adj O₁ O₂)
    (hne : s(O₁, O₂) ≠ s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA))) :
    A ∈ O₁.orient ↔ A ∈ O₂.orient := by
  obtain ⟨B, hdiff⟩ := Set.ncard_eq_one.mp ((S.cutTree_adj_iff O₁ O₂).mp hadj)
  obtain ⟨hB, rfl, rfl⟩ := S.eq_edgeVertex_of_diff_eq_singleton hdiff
  have hBA : B ≠ A := by rintro rfl; exact hne rfl
  have hBAc : B ≠ Aᶜ := by
    rintro rfl
    apply hne
    have hcc : S.edgeVertex Aᶜᶜ (S.compl_mem Aᶜ hB) = S.edgeVertex A hA := by
      ext C; simp [compl_compl]
    rw [hcc, Sym2.eq_swap]
  constructor <;> intro hmem
  · by_contra hnot
    exact hBA (Set.mem_singleton_iff.mp (hdiff ▸ ⟨hmem, hnot⟩)).symm
  · by_contra hnot
    have hAc : Aᶜ ∈ (S.edgeVertex B hB).orient \ (S.edgeVertex Bᶜ (S.compl_mem B hB)).orient :=
      (S.compl_bijOn_diff _ _).mapsTo ⟨hmem, hnot⟩
    exact hBAc (Set.mem_singleton_iff.mp (hdiff ▸ hAc)).symm

lemma mem_orient_iff_of_walk_avoid {O₁ O₂ : S.TreeVertex} {A : Set U} (hA : A ∈ S.cuts)
    (w : S.cutTree.Walk O₁ O₂)
    (havoid : s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) ∉ w.edges) :
    A ∈ O₁.orient ↔ A ∈ O₂.orient := by
  induction w with
  | nil => rfl
  | @cons X Y Z hXY q ih =>
    have hne : s(X, Y) ≠ s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) :=
      fun h ↦ havoid (List.mem_cons.mpr (Or.inl h.symm))
    have hav : s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) ∉ q.edges :=
      fun h ↦ havoid (List.mem_cons.mpr (Or.inr h))
    exact (S.mem_orient_iff_of_adj_ne hA hXY hne).trans (ih hav)

/-- Flipping a minimal element `A` of `O.orient` yields an adjacent vertex in `S.cutTree`. -/
def flipMinimal (O : S.TreeVertex) {A : Set U} (hA : A ∈ O.orient)
    (hmin : ∀ B ∈ O.orient, B ⊆ A → B = A) : S.TreeVertex where
  orient := (O.orient \ {A}) ∪ {Aᶜ}
  sub := by
    rintro B (⟨hBO, _⟩ | rfl)
    · exact O.sub hBO
    · exact S.compl_mem A (O.sub hA)
  dichot := fun B hB ↦ by
    have hAs := O.sub hA
    constructor
    · rintro (⟨hBO, hBA⟩ | rfl)
      · rintro (⟨hBcO, _⟩ | hBcAc)
        · exact O.not_mem_compl hBO hBcO
        · exact hBA (compl_injective hBcAc)
      · rw [compl_compl]
        rintro (⟨_, hAA⟩ | hAAc)
        · exact hAA rfl
        · exact S.ne_compl_of_mem hAs hAAc
    · intro hnot
      by_cases hBAc : B = Aᶜ
      · exact Or.inr hBAc
      · by_cases hBA : B = A
        · exfalso; exact hnot (Or.inr (hBA ▸ rfl))
        · left
          refine ⟨by_contra fun hBO ↦ hnot (Or.inl ⟨?_,
            fun h ↦ hBAc (compl_injective (by simpa using h))⟩), hBA⟩
          exact Classical.not_not.mp ((O.dichot B hB).not.mp hBO)
  upward := fun B hB C hC hBC ↦ by
    have hAs := O.sub hA
    rcases hB with ⟨hBO, hBA⟩ | rfl
    · have hCO : C ∈ O.orient := O.upward B hBO C hC hBC
      by_cases hCA : C = A
      · exact (hBA (hmin B hBO (hCA ▸ hBC))).elim
      · exact Or.inl ⟨hCO, hCA⟩
    · by_cases hCAc : C = Aᶜ
      · exact Or.inr hCAc
      · left
        have hCc_sub : Cᶜ ⊆ A := by
          have := Set.compl_subset_compl.mpr hBC
          rwa [compl_compl] at this
        have hCc_ss : Cᶜ ⊂ A := ⟨hCc_sub, fun h ↦
          hCAc (compl_injective (by
            have hEq := Set.Subset.antisymm hCc_sub h
            simpa [compl_compl] using hEq))⟩
        have hCc_not : Cᶜ ∉ O.orient := fun hCcO ↦ hCc_ss.ne (hmin Cᶜ hCcO hCc_ss.1)
        refine ⟨(O.dichot C hC).mpr hCc_not, fun hCA ↦ ?_⟩
        obtain ⟨x, hx⟩ := (S.proper A hAs).2
        exact hx (hCA ▸ hBC hx)
  finDiff := fun u ↦ by
    refine ((O.finDiff u).union (Set.finite_singleton Aᶜ)).subset ?_
    rintro B ⟨⟨hBO, _⟩ | rfl, huB⟩
    · exact Or.inl ⟨hBO, huB⟩
    · exact Or.inr rfl

lemma diff_flipMinimal (O : S.TreeVertex) {A : Set U} (hA : A ∈ O.orient)
    (hmin : ∀ B ∈ O.orient, B ⊆ A → B = A) :
    O.orient \ (S.flipMinimal O hA hmin).orient = {A} := by
  ext B
  simp only [flipMinimal, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or,
    not_and, Classical.not_not]
  constructor
  · rintro ⟨hBO, h1, _⟩; exact h1 hBO
  · intro hBA; rw [hBA]; exact ⟨hA, fun _ ↦ rfl, S.ne_compl_of_mem (O.sub hA)⟩

/-- The structure graph `S.cutTree` is a tree whenever `U` is nonempty. -/
theorem cutTree_isTree [Nonempty U] : S.cutTree.IsTree := by
  have hneV : Nonempty S.TreeVertex := ⟨S.principalVertex (Classical.arbitrary U)⟩
  refine ⟨⟨fun O₁ O₂ ↦ ?_⟩, ?_⟩
  · suffices ∀ (n : ℕ) (X Y : S.TreeVertex), (X.orient \ Y.orient).ncard = n →
        S.cutTree.Reachable X Y from this _ O₁ O₂ rfl
    intro n
    induction n with
    | zero =>
      intro X Y h0
      have hemp : X.orient \ Y.orient = ∅ :=
        (Set.ncard_eq_zero (hs := S.diff_orient_finite X Y)).mp h0
      rw [(S.diff_eq_empty_iff X Y).mp hemp]
    | succ k ih =>
      intro X Y hcard
      have hfin : (X.orient \ Y.orient).Finite := S.diff_orient_finite X Y
      have hne : (X.orient \ Y.orient).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨A, hAD, hAmin⟩ := exists_maximal_of_strictOrder hfin hne (fun B C ↦ C ⊂ B)
        (fun _ _ h ↦ h.ne rfl) (fun _ _ _ _ _ _ h1 h2 ↦ lt_trans h2 h1)
      have hAminX : ∀ B ∈ X.orient, B ⊆ A → B = A := by
        intro B hBX hBA
        by_contra hneBA
        have hB_notY : B ∉ Y.orient := fun hBY ↦ hAD.2 (Y.upward B hBY A (X.sub hAD.1) hBA)
        exact hAmin B ⟨hBX, hB_notY⟩ ⟨hBA, fun h ↦ hneBA (Set.Subset.antisymm hBA h)⟩
      let X' : S.TreeVertex := S.flipMinimal X hAD.1 hAminX
      have hadj : S.cutTree.Adj X X' := by
        rw [cutTree_adj_iff, S.diff_flipMinimal X hAD.1 hAminX, Set.ncard_singleton]
      have hdiffX'Y : X'.orient \ Y.orient = (X.orient \ Y.orient) \ {A} := by
        ext B
        simp only [X', flipMinimal, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hBX, hBA⟩ | rfl, hBY⟩
          · exact ⟨⟨hBX, hBY⟩, hBA⟩
          · exact (hBY (Classical.not_not.mp ((Y.dichot A (X.sub hAD.1)).not.mp hAD.2))).elim
        · rintro ⟨⟨hBX, hBY⟩, hBA⟩
          exact ⟨Or.inl ⟨hBX, hBA⟩, hBY⟩
      have hcard' : (X'.orient \ Y.orient).ncard = k := by
        rw [hdiffX'Y, Set.ncard_sdiff_singleton_of_mem hAD, hcard]; simp
      exact hadj.reachable.trans (ih X' Y hcard')
  · intro O p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ O' _ hadj q =>
      obtain ⟨A, hdiff⟩ := Set.ncard_eq_one.mp ((S.cutTree_adj_iff O O').mp hadj)
      obtain ⟨hA, hO, hO'⟩ := S.eq_edgeVertex_of_diff_eq_singleton hdiff
      have hnd := hp.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      have havoid : s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) ∉ q.edges := by
        rw [← hO, ← hO']; exact hnd.1
      have hiff := S.mem_orient_iff_of_walk_avoid hA q havoid
      have hA_in : A ∈ O.orient := hO ▸ S.self_mem_edgeVertex_orient hA
      have hA_out : A ∉ O'.orient := (hdiff.symm ▸ Set.mem_singleton A : A ∈ O.orient \ O'.orient).2
      exact hA_out (hiff.mpr hA_in)

/-- Canonical map sending an unoriented cut `{A, Aᶜ}` to its edge in `S.cutTree`. -/
def unorientedToEdge : S.UnorientedCut → S.cutTree.edgeSet :=
  Quotient.lift (fun A : S.cuts ↦
      ⟨s(S.edgeVertex A.val A.property, S.edgeVertex A.valᶜ (S.compl_mem A.val A.property)),
        S.cutTree_adj_edgeVertex A.property⟩) (fun A B hAB ↦ by
    apply Subtype.ext
    change s(S.edgeVertex A.val A.property, S.edgeVertex A.valᶜ (S.compl_mem A.val A.property)) =
      s(S.edgeVertex B.val B.property, S.edgeVertex B.valᶜ (S.compl_mem B.val B.property))
    rcases hAB with h | h
    · have hEq : A = B := Subtype.ext h; subst hEq; rfl
    · have h1 : S.edgeVertex A.val A.property =
        S.edgeVertex B.valᶜ (S.compl_mem B.val B.property) := by
        ext C; simp [h]
      have h2 : S.edgeVertex A.valᶜ (S.compl_mem A.val A.property) =
          S.edgeVertex B.val B.property := by
        ext C; simp [h, compl_compl]
      rw [h1, h2, Sym2.eq_swap])

@[simp]
lemma unorientedToEdge_toUnoriented (A : S.cuts) :
    (S.unorientedToEdge (S.toUnoriented A)).val =
      s(S.edgeVertex A.val A.property, S.edgeVertex A.valᶜ (S.compl_mem A.val A.property)) := rfl

/-- `S.unorientedToEdge` is a bijection between unoriented cuts of `S` and edges of `S.cutTree`. -/
theorem unorientedToEdge_bijective : Function.Bijective S.unorientedToEdge := by
  constructor
  · intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn with | _ A =>
    induction q₂ using Quotient.inductionOn with | _ B =>
    have hval : s(S.edgeVertex A.val A.property, S.edgeVertex A.valᶜ
        (S.compl_mem A.val A.property)) =
        s(S.edgeVertex B.val B.property, S.edgeVertex B.valᶜ (S.compl_mem B.val B.property)) :=
      congrArg Subtype.val hEq
    apply Quotient.sound
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hset : ({A.val} : Set (Set U)) = {B.val} := by
        rw [← S.diff_edgeVertex_compl A.property, ← S.diff_edgeVertex_compl B.property, h1, h2]
      exact Set.singleton_eq_singleton_iff.mp hset
    · right
      have hB2 : S.edgeVertex B.valᶜᶜ (S.compl_mem B.valᶜ (S.compl_mem B.val B.property)) =
          S.edgeVertex B.val B.property := by ext C; simp [compl_compl]
      have hset : ({A.val} : Set (Set U)) = {B.valᶜ} := by
        rw [← S.diff_edgeVertex_compl A.property, ← S.diff_edgeVertex_compl
            (S.compl_mem B.val B.property),
          hB2, h1, h2]
      exact Set.singleton_eq_singleton_iff.mp hset
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ O₁ O₂ =>
    have hadj : S.cutTree.Adj O₁ O₂ := he
    obtain ⟨A, hdiff⟩ := Set.ncard_eq_one.mp ((S.cutTree_adj_iff O₁ O₂).mp hadj)
    obtain ⟨hA, hO1, hO2⟩ := S.eq_edgeVertex_of_diff_eq_singleton hdiff
    refine ⟨S.toUnoriented ⟨A, hA⟩, Subtype.ext ?_⟩
    change s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) = s(O₁, O₂)
    rw [← hO1, ← hO2]

/-- Canonical equivalence between unoriented cuts of `S` and edges of `S.cutTree`. -/
noncomputable def cutTreeEdgeEquiv : S.UnorientedCut ≃ S.cutTree.edgeSet :=
  Equiv.ofBijective S.unorientedToEdge S.unorientedToEdge_bijective

/-- A tree vertex `O` lies on the `O_A`-side of the edge `s(O_A, O_{Aᶜ})` iff `A ∈ O.orient`. -/
lemma mem_treeSide_edgeVertex_iff [Nonempty U] {A : Set U} (hA : A ∈ S.cuts) (O : S.TreeVertex) :
    O ∈ treeSide S.cutTree (S.edgeVertex A hA) (S.edgeVertex Aᶜ (S.compl_mem A hA)) ↔
      A ∈ O.orient := by
  have hT := S.cutTree_isTree
  have hadj := S.cutTree_adj_edgeVertex hA
  constructor
  · intro hmem
    obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp hmem
    exact (S.mem_orient_iff_of_walk_avoid hA w hw).mp (S.self_mem_edgeVertex_orient hA)
  · intro hAO
    by_contra hnot
    have hun : O ∈ treeSide S.cutTree (S.edgeVertex A hA) (S.edgeVertex Aᶜ (S.compl_mem A hA)) ∪
        treeSide S.cutTree (S.edgeVertex Aᶜ (S.compl_mem A hA)) (S.edgeVertex A hA) := by
      rw [hT.treeSide_union_eq_univ hadj]; trivial
    have hother := hun.resolve_left hnot
    obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp hother
    have hw' : s(S.edgeVertex A hA, S.edgeVertex Aᶜ (S.compl_mem A hA)) ∉ w.edges := by
      rwa [Sym2.eq_swap]
    have hiff := S.mem_orient_iff_of_walk_avoid hA w hw'
    have hnotA : A ∉ (S.edgeVertex Aᶜ (S.compl_mem A hA)).orient :=
      (S.diff_edgeVertex_compl hA ▸ Set.mem_singleton A :
        A ∈ (S.edgeVertex A hA).orient \ (S.edgeVertex Aᶜ (S.compl_mem A hA)).orient).2
    exact hnotA (hiff.mpr hAO)

/-- The minimal cuts in an orientation `O : S.TreeVertex`. -/
def minimalCuts (O : S.TreeVertex) : Set (Set U) :=
  {A ∈ O.orient | ∀ B ∈ O.orient, B ⊆ A → B = A}

@[simp]
lemma mem_minimalCuts_iff {O : S.TreeVertex} {A : Set U} :
    A ∈ S.minimalCuts O ↔ A ∈ O.orient ∧ ∀ B ∈ O.orient, B ⊆ A → B = A := Iff.rfl

lemma edgeVertex_eq_of_mem_minimalCuts {O : S.TreeVertex} {A : Set U} (hA : A ∈ S.minimalCuts O) :
    O = S.edgeVertex A (O.sub hA.1) := by
  have hdiff := S.diff_flipMinimal O hA.1 hA.2
  exact (S.eq_edgeVertex_of_diff_eq_singleton hdiff).2.1

lemma disjoint_compl_of_mem_minimalCuts {O : S.TreeVertex} {A₁ A₂ : Set U}
    (h1 : A₁ ∈ S.minimalCuts O) (h2 : A₂ ∈ S.minimalCuts O) (hne : A₁ ≠ A₂) :
    Disjoint A₁ᶜ A₂ᶜ := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  rcases not_cutCrosses_iff_subset.mp (S.nested A₁ (O.sub h1.1) A₂ (O.sub h2.1)) with
      h | h | h | h
  · exact O.not_mem_compl h2.1 (O.upward A₁ h1.1 A₂ᶜ (S.compl_mem A₂ (O.sub h2.1)) h)
  · exact hne (h2.2 A₁ h1.1 h)
  · exact hne (h1.2 A₂ h2.1 h).symm
  · exact hu2 (h hu1)

/-- At every empty vertex `O` of `S.cutTree`, the complements `{Aᶜ | A ∈ S.minimalCuts O}` form a
partition of `U` into at least 3 nonempty pairwise disjoint cuts. -/
theorem emptyVertex_minimal_partition [Nonempty U] {O : S.TreeVertex}
    (hempty : ∀ u : U, O ≠ S.principalVertex u) :
    (∀ u : U, ∃! A, A ∈ S.minimalCuts O ∧ u ∈ Aᶜ) ∧
      ∃ A₁ A₂ A₃ : Set U, A₁ ∈ S.minimalCuts O ∧ A₂ ∈ S.minimalCuts O ∧ A₃ ∈ S.minimalCuts O ∧
        A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ := by
  have hpart : ∀ u : U, ∃! A, A ∈ S.minimalCuts O ∧ u ∈ Aᶜ := by
    intro u
    have hdiff_ne : (O.orient \ (S.principalVertex u).orient).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hempty u ((S.diff_eq_empty_iff O (S.principalVertex u)).mp hemp)
    obtain ⟨A, hAD, hAmin⟩ := exists_maximal_of_strictOrder
      (S.diff_orient_finite O (S.principalVertex u)) hdiff_ne (fun B C ↦ C ⊂ B)
      (fun _ _ h ↦ h.ne rfl) (fun _ _ _ _ _ _ h1 h2 ↦ lt_trans h2 h1)
    have huA : u ∉ A := fun hu ↦ hAD.2 ⟨O.sub hAD.1, hu⟩
    have hAminO : A ∈ S.minimalCuts O := by
      refine ⟨hAD.1, fun B hBO hBA ↦ ?_⟩
      by_contra hne
      have huB : u ∉ B := fun hu ↦ huA (hBA hu)
      exact hAmin B ⟨hBO, fun h ↦ huB h.2⟩ ⟨hBA, fun h ↦ hne (Set.Subset.antisymm hBA h)⟩
    refine ⟨A, ⟨hAminO, huA⟩, fun B ⟨hBmin, huB⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (S.disjoint_compl_of_mem_minimalCuts hBmin hAminO hne) huB huA
  refine ⟨hpart, ?_⟩
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨A₁, ⟨h1, _⟩, _⟩ := hpart u₀
  obtain ⟨u₁, hu₁⟩ := (S.proper A₁ (O.sub h1.1)).1
  obtain ⟨A₂, ⟨h2, hu₁2⟩, _⟩ := hpart u₁
  have h12 : A₁ ≠ A₂ := fun h ↦ hu₁2 (h ▸ hu₁)
  have hex3 : ∃ u₂ : U, u₂ ∉ A₁ᶜ ∧ u₂ ∉ A₂ᶜ := by
    by_contra hall
    push Not at hall
    have hsub : A₁ ⊆ A₂ᶜ := fun x hx ↦ hall x (fun h ↦ h hx)
    have hdisj : Disjoint A₁ᶜ A₂ᶜ := S.disjoint_compl_of_mem_minimalCuts h1 h2 h12
    have hEq : A₁ = A₂ᶜ := Set.Subset.antisymm hsub fun x hx ↦
      by_contra fun hx1 ↦ Set.disjoint_left.mp hdisj hx1 hx
    exact O.not_mem_compl h2.1 (hEq ▸ h1.1)
  obtain ⟨u₂, hu₂1, hu₂2⟩ := hex3
  obtain ⟨A₃, ⟨h3, hu₂3⟩, _⟩ := hpart u₂
  exact ⟨A₁, A₂, A₃, h1, h2, h3, h12, fun h ↦ hu₂1 (h ▸ hu₂3), fun h ↦ hu₂2 (h ▸ hu₂3)⟩

end NestedCuts

end StructureTree

end SimpleGraph
