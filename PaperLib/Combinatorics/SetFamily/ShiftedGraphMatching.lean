module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Matching Structure of Shifted Graphs

This module develops the extremal matching structure theory for left-compressed (shifted)
`2`-uniform set families (`2`-graphs) on `Fin n`:

1. **Vertex deletion and offset reindexing**: `Finset.deleteVertices`, monotonicity, uniformity,
   matching-number bounds under vertex deletion and subset packing, and order-preserving initial
   segment deletion `Finset.finDropInitial` via `Finset.finShiftEmbed`.
2. **Extremal shifted `2`-graphs**: the canonical extremal graph
   `Finset.shiftedMatchingGraph n m r` (`A^r_{n, m}`), its pair characterization, `2`-uniformity,
   left-compression, and matching-number bounds.
3. **Canonical nested matchings**: `Finset.finNestedMatching` and `Finset.finOffsetNestedMatching`,
   showing that any left-compressed `2`-graph (or initial-segment deletion thereof) with matching
   number at least `m` contains the canonical nested matching of size `m`.
4. **Gallai–Edmonds-type shifted subgraph structure theorem**: the critical deletion parameter
   `Finset.shiftedCriticalParam`, the universal containment
   `𝒢 ⊆ shiftedMatchingGraph n (setMatchingNum 𝒢) (shiftedCriticalParam 𝒢)`, and the
   perfect-matching positivity bound `1 ≤ shiftedCriticalParam 𝒢` when `n = 2 * setMatchingNum 𝒢`.
5. **Concrete witnesses**: nontrivial separation witnesses on `Fin 6` and `Fin 5`.

## Main declarations

- `Finset.deleteVertices`, `Finset.deleteVertices_def`, `Finset.mem_deleteVertices`,
  `Finset.deleteVertices_empty`, `Finset.empty_deleteVertices`, `Finset.deleteVertices_subset`,
  `Finset.deleteVertices_mono_left`, `Finset.deleteVertices_anti_right`,
  `Set.Sized.deleteVertices`, `Finset.setMatchingNum_deleteVertices_le`,
  `Finset.le_setMatchingNum_deleteVertices_add_card`, `Finset.mul_setMatchingNum_le_card_of_subset`.
- `Finset.finShiftEmbed`, `Finset.finShiftEmbed_apply`, `Finset.val_finShiftEmbed`,
  `Finset.finDropInitial`, `Finset.finDropInitial_def`, `Finset.mem_finDropInitial`,
  `Finset.finDropInitial_empty`, `Finset.card_finDropInitial`, `Set.Sized.finDropInitial`,
  `Finset.setMatchingNum_finDropInitial`, `Finset.IsLeftCompressed.finDropInitial`.
- `Finset.shiftedMatchingGraph`, `Finset.shiftedMatchingGraph_def`,
  `Finset.mem_shiftedMatchingGraph`, `Finset.mem_shiftedMatchingGraph_pair_iff`,
  `Finset.sized_shiftedMatchingGraph`, `Finset.isLeftCompressed_shiftedMatchingGraph`,
  `Finset.setMatchingNum_deleteVertices_shiftedMatchingGraph_le`,
  `Finset.setMatchingNum_shiftedMatchingGraph_le`.
- `Finset.finNestedMatching`, `Finset.finNestedMatching_def`, `Finset.mem_finNestedMatching`,
  `Finset.card_finNestedMatching`, `Finset.pairwiseDisjoint_finNestedMatching`,
  `Finset.sized_finNestedMatching`, `Finset.two_mul_setMatchingNum_le_of_sized_two`,
  `Finset.finNestedMatching_subset_of_isLeftCompressed`,
  `Finset.isSetMatching_finNestedMatching_of_isLeftCompressed`,
  `Finset.finOffsetNestedMatching`, `Finset.finOffsetNestedMatching_def`,
  `Finset.mem_finOffsetNestedMatching`, `Finset.card_finOffsetNestedMatching`,
  `Finset.pairwiseDisjoint_finOffsetNestedMatching`, `Finset.sized_finOffsetNestedMatching`,
  `Finset.add_two_mul_setMatchingNum_deleteVertices_le`,
  `Finset.add_two_mul_le_of_one_le_setMatchingNum_deleteVertices`,
  `Finset.finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed`,
  `Finset.isSetMatching_finOffsetNestedMatching_deleteVertices_of_isLeftCompressed`.
- `Finset.shiftedCriticalParam`, `Finset.shiftedCriticalParam_def`,
  `Finset.shiftedCriticalParam_le`, `Finset.setMatchingNum_deleteVertices_shiftedCriticalParam`,
  `Finset.le_shiftedCriticalParam`, `Finset.shiftedCriticalParam_eq_iff`,
  `Finset.subset_shiftedMatchingGraph_of_isLeftCompressed`,
  `Finset.one_le_shiftedCriticalParam_of_eq_two_mul`.
- `Finset.setMatchingNum_shiftedMatchingGraph_six_two_one`,
  `Finset.shiftedCriticalParam_shiftedMatchingGraph_six_two_one`,
  `Finset.setMatchingNum_powersetCard_two_fin_five`,
  `Finset.shiftedCriticalParam_powersetCard_two_fin_five`,
  `Finset.exists_shiftedGraphMatching_witnesses`.

## References

* Hongliang Lu, Xuechun Zhang, *A proof of Frankl-Kupavskii's conjecture on edge-union
  condition*, arXiv:2206.06218 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Vertex deletion and offset reindexing -/

section VertexDeletion

/-- Delete a vertex set `T` from a finite set family `ℱ`, keeping all members disjoint from `T`. -/
def deleteVertices {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (T : Finset α) :
    Finset (Finset α) :=
  ℱ.filter fun e ↦ Disjoint e T

/-- Definitional unfolding of `Finset.deleteVertices`. -/
theorem deleteVertices_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (T : Finset α) :
    deleteVertices ℱ T = ℱ.filter (fun e ↦ Disjoint e T) := rfl

@[simp, grind =]
theorem mem_deleteVertices {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {T e : Finset α} :
    e ∈ deleteVertices ℱ T ↔ e ∈ ℱ ∧ Disjoint e T := by
  simp [deleteVertices_def]

/-- Deleting no vertices leaves `ℱ` unchanged. -/
@[simp]
theorem deleteVertices_empty {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    deleteVertices ℱ ∅ = ℱ := by
  ext e
  simp

/-- Deleting any vertex set from the empty family gives the empty family. -/
@[simp]
theorem empty_deleteVertices {α : Type*} [DecidableEq α] (T : Finset α) :
    deleteVertices (∅ : Finset (Finset α)) T = ∅ := by
  ext e
  simp

/-- Vertex deletion produces a subfamily of `ℱ`. -/
theorem deleteVertices_subset {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (T : Finset α) :
    deleteVertices ℱ T ⊆ ℱ := by
  rw [deleteVertices_def]
  exact Finset.filter_subset _ _

/-- Monotonicity of `Finset.deleteVertices` in the family argument. -/
theorem deleteVertices_mono_left {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)}
    (h : ℱ ⊆ 𝒢) (T : Finset α) : deleteVertices ℱ T ⊆ deleteVertices 𝒢 T := fun _ he ↦
  mem_deleteVertices.mpr ⟨h (mem_deleteVertices.mp he).1, (mem_deleteVertices.mp he).2⟩

/-- Antitonicity of `Finset.deleteVertices` in the deleted vertex set. -/
theorem deleteVertices_anti_right {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α))
    {T₁ T₂ : Finset α} (h : T₁ ⊆ T₂) : deleteVertices ℱ T₂ ⊆ deleteVertices ℱ T₁ := fun _ he ↦
  mem_deleteVertices.mpr
    ⟨(mem_deleteVertices.mp he).1, (mem_deleteVertices.mp he).2.mono_right h⟩

/-- Vertex deletion preserves `Set.Sized k`. -/
theorem _root_.Set.Sized.deleteVertices {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (T : Finset α) :
    (Finset.deleteVertices ℱ T : Set (Finset α)).Sized k :=
  fun _ he ↦ hsz (Finset.deleteVertices_subset ℱ T he)

/-- Deleting vertices cannot increase the matching number `setMatchingNum`. -/
theorem setMatchingNum_deleteVertices_le {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α))
    (T : Finset α) : setMatchingNum (deleteVertices ℱ T) ≤ setMatchingNum ℱ :=
  setMatchingNum_mono (deleteVertices_subset ℱ T)

/-- Deleting a vertex set `T` reduces the matching number by at most `#T`. -/
theorem le_setMatchingNum_deleteVertices_add_card {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (T : Finset α) :
    setMatchingNum ℱ ≤ setMatchingNum (deleteVertices ℱ T) + #T := by
  obtain ⟨M, hM, hMcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  let M₀ := M.filter fun e ↦ Disjoint e T
  let M₁ := M.filter fun e ↦ ¬ Disjoint e T
  have hM₀ : IsSetMatching M₀ (deleteVertices ℱ T) := by
    rw [isSetMatching_def]
    refine ⟨fun e he ↦ ?_, hM.2.subset (Finset.filter_subset _ _)⟩
    obtain ⟨heM, hdisj⟩ := Finset.mem_filter.mp he
    exact mem_deleteVertices.mpr ⟨hM.1 heM, hdisj⟩
  have hle₀ : #M₀ ≤ setMatchingNum (deleteVertices ℱ T) :=
    le_setMatchingNum_of_isSetMatching hM₀
  have hle₁ : #M₁ ≤ #T := by
    have hdisj_inter : (M₁ : Set (Finset α)).PairwiseDisjoint fun e ↦ e ∩ T := fun A hA B hB hne ↦
      (hM.2 (Finset.filter_subset _ _ hA) (Finset.filter_subset _ _ hB) hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    calc #M₁
      _ = ∑ _e ∈ M₁, 1 := by simp
      _ ≤ ∑ e ∈ M₁, #(e ∩ T) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have hndisj : ¬ Disjoint e T := (Finset.mem_filter.mp he).2
          obtain ⟨x, hxe, hxT⟩ := Finset.not_disjoint_iff.mp hndisj
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxe, hxT⟩⟩
      _ = #(M₁.biUnion fun e ↦ e ∩ T) := (Finset.card_biUnion hdisj_inter).symm
      _ ≤ #T := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
  have hsplit : #M₀ + #M₁ = #M := Finset.card_filter_add_card_filter_not _
  omega

/-- If every member of `ℱ` is contained in `S` and has cardinality at least `k`, then
`k * setMatchingNum ℱ ≤ #S`. -/
theorem mul_setMatchingNum_le_card_of_subset {α : Type*} {ℱ : Finset (Finset α)} {S : Finset α}
    {k : ℕ} (hsub : ∀ e ∈ ℱ, e ⊆ S ∧ k ≤ #e) : k * setMatchingNum ℱ ≤ #S := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  calc k * setMatchingNum ℱ
    _ = #M * k := by rw [hMcard, Nat.mul_comm]
    _ = ∑ _e ∈ M, k := by simp
    _ ≤ ∑ e ∈ M, #e := Finset.sum_le_sum fun e he ↦ (hsub e (hM.1 he)).2
    _ = #(M.biUnion id) := (Finset.card_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun e he ↦ (hsub e (hM.1 he)).1)

end VertexDeletion

section OffsetDrop

/-- Order-preserving shift embedding `Fin (n - t) ↪o Fin n` sending `k ↦ t + k` when `t ≤ n`. -/
def finShiftEmbed (n t : ℕ) (_ht : t ≤ n) : Fin (n - t) ↪o Fin n where
  toFun k := ⟨t + k.val, by omega⟩
  inj' a b hab := by
    ext
    have hval : t + a.val = t + b.val := congrArg Fin.val hab
    omega
  map_rel_iff' {a b} := by
    change t + a.val ≤ t + b.val ↔ a ≤ b
    rw [Fin.le_def]
    omega

/-- Evaluation of `finShiftEmbed`. -/
theorem finShiftEmbed_apply (n t : ℕ) (ht : t ≤ n) (k : Fin (n - t)) :
    finShiftEmbed n t ht k = ⟨t + k.val, by omega⟩ := rfl

/-- Value of `finShiftEmbed n t ht k` in `ℕ`. -/
@[simp]
theorem val_finShiftEmbed (n t : ℕ) (ht : t ≤ n) (k : Fin (n - t)) :
    (finShiftEmbed n t ht k).val = t + k.val := rfl

/-- Offset deletion of the first `t` vertices on `Fin n`: reindex every member of
`deleteVertices ℱ (finInitialSegment n t)` to `Fin (n - t)` by subtracting `t`. -/
def finDropInitial (n t : ℕ) (_ht : t ≤ n) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n - t))) :=
  (deleteVertices ℱ (finInitialSegment n t)).attach.image fun e ↦
    e.val.attach.image fun x ↦
      ⟨x.val.val - t, by
        have hnot : x.val ∉ finInitialSegment n t :=
          Finset.disjoint_left.mp (mem_deleteVertices.mp e.property).2 x.property
        rw [mem_finInitialSegment] at hnot
        omega⟩

/-- Definitional unfolding of `Finset.finDropInitial`. -/
theorem finDropInitial_def (n t : ℕ) (ht : t ≤ n) (ℱ : Finset (Finset (Fin n))) :
    finDropInitial n t ht ℱ =
      (deleteVertices ℱ (finInitialSegment n t)).attach.image fun e ↦
        e.val.attach.image fun x ↦
          ⟨x.val.val - t, by
            have hnot : x.val ∉ finInitialSegment n t :=
              Finset.disjoint_left.mp (mem_deleteVertices.mp e.property).2 x.property
            rw [mem_finInitialSegment] at hnot
            omega⟩ := rfl

private lemma disjoint_map_finShiftEmbed_finInitialSegment (n t : ℕ) (ht : t ≤ n)
    (A : Finset (Fin (n - t))) :
    Disjoint (A.map (finShiftEmbed n t ht).toEmbedding) (finInitialSegment n t) := by
  rw [Finset.disjoint_left]
  intro y hy hyseg
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hy
  rw [mem_finInitialSegment] at hyseg
  change (finShiftEmbed n t ht k).val < t at hyseg
  rw [val_finShiftEmbed] at hyseg
  omega

private lemma map_finShiftEmbed_dropEdge {n t : ℕ} (ht : t ≤ n) {e : Finset (Fin n)}
    (he : Disjoint e (finInitialSegment n t)) :
    (e.attach.image fun x ↦
      (⟨x.val.val - t, by
        have hnot : x.val ∉ finInitialSegment n t := Finset.disjoint_left.mp he x.property
        rw [mem_finInitialSegment] at hnot
        omega⟩ : Fin (n - t))).map (finShiftEmbed n t ht).toEmbedding = e := by
  ext y
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    RelEmbedding.coe_toEmbedding]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hnot : x ∉ finInitialSegment n t := Finset.disjoint_left.mp he hx
    rw [mem_finInitialSegment] at hnot
    have heq : finShiftEmbed n t ht ⟨x.val - t, by omega⟩ = x := by
      ext
      rw [val_finShiftEmbed]
      dsimp
      omega
    rwa [heq]
  · have hnot : y ∉ finInitialSegment n t := Finset.disjoint_left.mp he hy
    rw [mem_finInitialSegment] at hnot
    refine ⟨⟨y.val - t, by omega⟩, ⟨y, hy, rfl⟩, ?_⟩
    ext
    rw [val_finShiftEmbed]
    dsimp
    omega

private lemma dropEdge_map_finShiftEmbed {n t : ℕ} (ht : t ≤ n) (A : Finset (Fin (n - t))) :
    ((A.map (finShiftEmbed n t ht).toEmbedding).attach.image fun x ↦
      (⟨x.val.val - t, by
        have hnot : x.val ∉ finInitialSegment n t :=
          Finset.disjoint_left.mp (disjoint_map_finShiftEmbed_finInitialSegment n t ht A) x.property
        rw [mem_finInitialSegment] at hnot
        omega⟩ : Fin (n - t))) = A := by
  ext k
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_map,
    RelEmbedding.coe_toEmbedding]
  refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨_, ⟨k', hk', rfl⟩, hkk'⟩
    have hval : k' = k := by
      ext
      have h := congrArg Fin.val hkk'
      dsimp at h
      omega
    rwa [← hval]
  · refine ⟨finShiftEmbed n t ht k, ⟨k, hk, rfl⟩, ?_⟩
    ext
    dsimp
    omega

@[simp, grind =]
theorem mem_finDropInitial {n t : ℕ} {ht : t ≤ n} {ℱ : Finset (Finset (Fin n))}
    {A : Finset (Fin (n - t))} :
    A ∈ finDropInitial n t ht ℱ ↔ A.map (finShiftEmbed n t ht).toEmbedding ∈ ℱ := by
  rw [finDropInitial_def, Finset.mem_image]
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨e, _, rfl⟩
    rw [map_finShiftEmbed_dropEdge ht (mem_deleteVertices.mp e.property).2]
    exact (mem_deleteVertices.mp e.property).1
  · refine ⟨⟨A.map (finShiftEmbed n t ht).toEmbedding,
      mem_deleteVertices.mpr ⟨hA, disjoint_map_finShiftEmbed_finInitialSegment n t ht A⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    exact dropEdge_map_finShiftEmbed ht A

/-- Offset deletion of the empty family is empty. -/
@[simp]
theorem finDropInitial_empty (n t : ℕ) (ht : t ≤ n) :
    finDropInitial n t ht (∅ : Finset (Finset (Fin n))) = ∅ := by
  ext A
  simp

/-- `finDropInitial n t ht ℱ` has the same cardinality as
`deleteVertices ℱ (finInitialSegment n t)`. -/
theorem card_finDropInitial {n t : ℕ} (ht : t ≤ n) (ℱ : Finset (Finset (Fin n))) :
    #(finDropInitial n t ht ℱ) = #(deleteVertices ℱ (finInitialSegment n t)) := by
  rw [finDropInitial_def, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro e₁ e₂ heq
    apply Subtype.ext
    have h1 := map_finShiftEmbed_dropEdge ht (mem_deleteVertices.mp e₁.property).2
    have h2 := map_finShiftEmbed_dropEdge ht (mem_deleteVertices.mp e₂.property).2
    dsimp only at heq
    rw [← h1, ← h2, heq]

/-- Offset deletion preserves `Set.Sized k`. -/
theorem _root_.Set.Sized.finDropInitial {n t k : ℕ} {ht : t ≤ n} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) :
    (Finset.finDropInitial n t ht ℱ : Set (Finset (Fin (n - t)))).Sized k := by
  intro A hA
  rw [Finset.mem_coe, mem_finDropInitial] at hA
  simpa only [Finset.card_map] using hsz hA

/-- Offset deletion preserves the matching number of `deleteVertices ℱ (finInitialSegment n t)`. -/
theorem setMatchingNum_finDropInitial {n t : ℕ} (ht : t ≤ n) (ℱ : Finset (Finset (Fin n))) :
    setMatchingNum (finDropInitial n t ht ℱ) =
      setMatchingNum (deleteVertices ℱ (finInitialSegment n t)) := by
  refine le_antisymm ?_ ?_
  · rw [setMatchingNum_le_iff]
    intro M hM
    let N : Finset (Finset (Fin n)) := M.image (Finset.map (finShiftEmbed n t ht).toEmbedding)
    have hN : IsSetMatching N (deleteVertices ℱ (finInitialSegment n t)) := by
      rw [isSetMatching_iff]
      refine ⟨fun e he ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
      · obtain ⟨A, hAM, rfl⟩ := Finset.mem_image.mp he
        exact mem_deleteVertices.mpr ⟨mem_finDropInitial.mp (hM.1 hAM),
          disjoint_map_finShiftEmbed_finInitialSegment n t ht A⟩
      · obtain ⟨A', hA'M, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB'M, rfl⟩ := Finset.mem_image.mp hB
        have hne : A' ≠ B' := fun h ↦ hAB (congrArg _ h)
        exact (Finset.disjoint_map _).mpr (hM.2 hA'M hB'M hne)
    calc #M
      _ = #N := (Finset.card_image_of_injective _
          (Finset.map_injective (finShiftEmbed n t ht).toEmbedding)).symm
      _ ≤ setMatchingNum (deleteVertices ℱ (finInitialSegment n t)) :=
          le_setMatchingNum_of_isSetMatching hN
  · rw [setMatchingNum_le_iff]
    intro N hN
    let M : Finset (Finset (Fin (n - t))) := finDropInitial n t ht N
    have hdel : deleteVertices N (finInitialSegment n t) = N := by
      ext e
      rw [mem_deleteVertices]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, (mem_deleteVertices.mp (hN.1 he)).2⟩⟩
    have hM : IsSetMatching M (finDropInitial n t ht ℱ) := by
      rw [isSetMatching_iff]
      refine ⟨fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
      · rw [mem_finDropInitial] at hA ⊢
        exact (mem_deleteVertices.mp (hN.1 hA)).1
      · rw [mem_finDropInitial] at hA hB
        have hne : A.map (finShiftEmbed n t ht).toEmbedding ≠
            B.map (finShiftEmbed n t ht).toEmbedding := fun h ↦
          hAB (Finset.map_injective (finShiftEmbed n t ht).toEmbedding h)
        exact (Finset.disjoint_map _).mp (hN.2 hA hB hne)
    calc #N
      _ = #(deleteVertices N (finInitialSegment n t)) := by rw [hdel]
      _ = #M := (card_finDropInitial ht N).symm
      _ ≤ setMatchingNum (finDropInitial n t ht ℱ) := le_setMatchingNum_of_isSetMatching hM

/-- Offset deletion preserves left-compression. -/
theorem IsLeftCompressed.finDropInitial {n t : ℕ} {ht : t ≤ n} {ℱ : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed ℱ) : IsLeftCompressed (finDropInitial n t ht ℱ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hj hi
  rw [mem_finDropInitial] at hA ⊢
  rw [Finset.map_insert, Finset.map_erase]
  refine hlc.insert_erase_mem ((finShiftEmbed n t ht).lt_iff_lt.mpr hij) hA
    (Finset.mem_map_of_mem _ hj) ?_
  intro hmem
  rw [Finset.mem_map] at hmem
  obtain ⟨k, hkA, hki⟩ := hmem
  exact hi ((finShiftEmbed n t ht).injective hki ▸ hkA)

end OffsetDrop

/-! ### 2. The canonical extremal `2`-graph `A^r_{n, m}` -/

section ShiftedMatchingGraph

/-- The canonical extremal left-compressed `2`-graph `A^r_{n, m}` on `Fin n`: all `2`-element
subsets `{u, v}` (`u < v`) such that either `u.val < r` or `v.val < 2 * m - r + 1`. -/
def shiftedMatchingGraph (n m r : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun e ↦
    (∃ x ∈ e, x.val < r) ∨ (∀ x ∈ e, x.val < 2 * m - r + 1)

/-- Definitional unfolding of `Finset.shiftedMatchingGraph`. -/
theorem shiftedMatchingGraph_def (n m r : ℕ) :
    shiftedMatchingGraph n m r =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun e ↦
        (∃ x ∈ e, x.val < r) ∨ (∀ x ∈ e, x.val < 2 * m - r + 1) := rfl

@[simp, grind =]
theorem mem_shiftedMatchingGraph {n m r : ℕ} {e : Finset (Fin n)} :
    e ∈ shiftedMatchingGraph n m r ↔
      #e = 2 ∧ ((∃ x ∈ e, x.val < r) ∨ (∀ x ∈ e, x.val < 2 * m - r + 1)) := by
  simp [shiftedMatchingGraph_def]

/-- Pair characterization of membership in `shiftedMatchingGraph n m r` when `u < v`. -/
theorem mem_shiftedMatchingGraph_pair_iff {n m r : ℕ} {u v : Fin n} (huv : u < v) :
    ({u, v} : Finset (Fin n)) ∈ shiftedMatchingGraph n m r ↔
      u.val < r ∨ v.val < 2 * m - r + 1 := by
  rw [mem_shiftedMatchingGraph, Finset.card_pair huv.ne]
  have hlt : u.val < v.val := huv
  simp only [true_and, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, forall_eq_or_imp, forall_eq]
  omega

/-- `shiftedMatchingGraph n m r` is `2`-uniform. -/
theorem sized_shiftedMatchingGraph (n m r : ℕ) :
    (shiftedMatchingGraph n m r : Set (Finset (Fin n))).Sized 2 :=
  fun _ he ↦ (mem_shiftedMatchingGraph.mp he).1

/-- `shiftedMatchingGraph n m r` is left-compressed. -/
theorem isLeftCompressed_shiftedMatchingGraph (n m r : ℕ) :
    IsLeftCompressed (shiftedMatchingGraph n m r) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij e he hj hi
  obtain ⟨hcard, hcond⟩ := mem_shiftedMatchingGraph.mp he
  refine mem_shiftedMatchingGraph.mpr ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hi), Finset.card_erase_of_mem hj,
      hcard]
  · rcases hcond with ⟨x, hxe, hxr⟩ | hall
    · refine Or.inl ?_
      by_cases hxj : x = j
      · refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
        have hlt : i.val < j.val := hij
        omega
      · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxe⟩), hxr⟩
    · refine Or.inr fun y hy ↦ ?_
      have hlt : i.val < j.val := hij
      rcases Finset.mem_insert.mp hy with rfl | hyer
      · exact lt_trans hlt (hall j hj)
      · exact hall y (Finset.mem_of_mem_erase hyer)

/-- After deleting the initial segment `finInitialSegment n r`, the matching number of
`shiftedMatchingGraph n m r` is at most `m - r` whenever `r ≤ m`. -/
theorem setMatchingNum_deleteVertices_shiftedMatchingGraph_le {n m r : ℕ} (hr : r ≤ m) :
    setMatchingNum (deleteVertices (shiftedMatchingGraph n m r) (finInitialSegment n r)) ≤
      m - r := by
  let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ r ≤ x.val ∧ x.val < 2 * m - r + 1
  have hsub : ∀ e ∈ deleteVertices (shiftedMatchingGraph n m r) (finInitialSegment n r),
      e ⊆ S ∧ 2 ≤ #e := by
    intro e he
    obtain ⟨hmem, hdisj⟩ := mem_deleteVertices.mp he
    obtain ⟨hcard, hcond⟩ := mem_shiftedMatchingGraph.mp hmem
    have hge : ∀ x ∈ e, r ≤ x.val := fun x hx ↦ by
      have hnot : x ∉ finInitialSegment n r := Finset.disjoint_left.mp hdisj hx
      rw [mem_finInitialSegment] at hnot
      omega
    have hlt : ∀ x ∈ e, x.val < 2 * m - r + 1 := by
      rcases hcond with ⟨x, hxe, hxr⟩ | hall
      · exfalso
        have := hge x hxe
        omega
      · exact hall
    exact ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge x hx, hlt x hx⟩, hcard.ge⟩
  have hcardS : #S ≤ 2 * (m - r) + 1 := by
    have him : S.image Fin.val ⊆ Finset.Ico r (2 * m - r + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
    calc #S
      _ = #(S.image Fin.val) := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ #(Finset.Ico r (2 * m - r + 1)) := Finset.card_le_card him
      _ = (2 * m - r + 1) - r := Nat.card_Ico r (2 * m - r + 1)
      _ = 2 * (m - r) + 1 := by omega
  have hmul := (mul_setMatchingNum_le_card_of_subset hsub).trans hcardS
  omega

/-- Whenever `r ≤ m`, the matching number of `shiftedMatchingGraph n m r` is at most `m`. -/
theorem setMatchingNum_shiftedMatchingGraph_le {n m r : ℕ} (hr : r ≤ m) :
    setMatchingNum (shiftedMatchingGraph n m r) ≤ m := by
  have hdel := le_setMatchingNum_deleteVertices_add_card
    (shiftedMatchingGraph n m r) (finInitialSegment n r)
  have hm := setMatchingNum_deleteVertices_shiftedMatchingGraph_le (n := n) hr
  have hseg : #(finInitialSegment n r) ≤ r := by
    rw [card_finInitialSegment]
    exact min_le_right _ _
  omega

end ShiftedMatchingGraph

/-! ### 3. Canonical nested matching in a shifted `2`-graph -/

section NestedMatching

/-- The canonical nested matching `{{i, 2m - 1 - i} | i < m}` on `Fin n` for `2 * m ≤ n`. -/
def finNestedMatching (n m : ℕ) (_h : 2 * m ≤ n) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin m)).image fun i ↦
    {⟨i.val, by omega⟩, ⟨2 * m - 1 - i.val, by omega⟩}

/-- Definitional unfolding of `Finset.finNestedMatching`. -/
theorem finNestedMatching_def (n m : ℕ) (h : 2 * m ≤ n) :
    finNestedMatching n m h =
      (Finset.univ : Finset (Fin m)).image fun i ↦
        {⟨i.val, by omega⟩, ⟨2 * m - 1 - i.val, by omega⟩} := rfl

@[simp, grind =]
theorem mem_finNestedMatching {n m : ℕ} {h : 2 * m ≤ n} {e : Finset (Fin n)} :
    e ∈ finNestedMatching n m h ↔
      ∃ i : Fin m, e = {⟨i.val, by omega⟩, ⟨2 * m - 1 - i.val, by omega⟩} := by
  simp only [finNestedMatching_def, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Exact cardinality of `finNestedMatching n m h`: `m`. -/
@[simp]
theorem card_finNestedMatching (n m : ℕ) (h : 2 * m ≤ n) :
    #(finNestedMatching n m h) = m := by
  rw [finNestedMatching_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp only at hij
    have hi_mem : (⟨i.val, by omega⟩ : Fin n) ∈
        ({⟨j.val, by omega⟩, ⟨2 * m - 1 - j.val, by omega⟩} : Finset (Fin n)) := by
      rw [← hij]
      exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi_mem
    ext
    omega

/-- The edges of `finNestedMatching n m h` are pairwise disjoint. -/
theorem pairwiseDisjoint_finNestedMatching (n m : ℕ) (h : 2 * m ≤ n) :
    (finNestedMatching n m h : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨i, rfl⟩ := mem_finNestedMatching.mp (Finset.mem_coe.mp he₁)
  obtain ⟨j, rfl⟩ := mem_finNestedMatching.mp (Finset.mem_coe.mp he₂)
  have hij : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
  change Disjoint ({⟨i.val, _⟩, ⟨2 * m - 1 - i.val, _⟩} : Finset (Fin n))
    ({⟨j.val, _⟩, ⟨2 * m - 1 - j.val, _⟩} : Finset (Fin n))
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  have hx₁' : x.val = i.val ∨ x.val = 2 * m - 1 - i.val := by
    rcases hx₁ with rfl | rfl <;> simp
  have hx₂' : x.val = j.val ∨ x.val = 2 * m - 1 - j.val := by
    rcases hx₂ with rfl | rfl <;> simp
  have hij' : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
  omega

/-- Every edge in `finNestedMatching n m h` has cardinality `2`. -/
theorem sized_finNestedMatching (n m : ℕ) (h : 2 * m ≤ n) :
    (finNestedMatching n m h : Set (Finset (Fin n))).Sized 2 := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_finNestedMatching.mp (Finset.mem_coe.mp he)
  refine Finset.card_pair ?_
  intro heq
  have := congrArg Fin.val heq
  dsimp at this
  omega

/-- Any `2`-uniform family on `Fin n` has `2 * setMatchingNum 𝒢 ≤ n`. -/
theorem two_mul_setMatchingNum_le_of_sized_two {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) : 2 * setMatchingNum 𝒢 ≤ n := by
  have hle := mul_setMatchingNum_le_card_of_subset (S := (Finset.univ : Finset (Fin n))) (k := 2)
    (fun e he ↦ ⟨Finset.subset_univ e, (hsz he).ge⟩)
  simpa using hle

private lemma pair_mem_of_isLeftCompressed_of_le {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed 𝒢) {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hbd : b ≤ d) (hmem : ({c, d} : Finset (Fin n)) ∈ 𝒢) :
    ({a, b} : Finset (Fin n)) ∈ 𝒢 := by
  have had : ({a, d} : Finset (Fin n)) ∈ 𝒢 := by
    rcases eq_or_lt_of_le hac with rfl | hac_lt
    · exact hmem
    · have ha_not : a ∉ ({c, d} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hac_lt.ne, (hac_lt.trans hcd).ne⟩
      have heq : insert a (({c, d} : Finset (Fin n)).erase c) = {a, d} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun hx ↦ hx.elim Or.inl fun h ↦ Or.inr (h.2.resolve_left h.1),
          fun hx ↦ hx.elim Or.inl fun h ↦ Or.inr ⟨h ▸ hcd.ne', Or.inr h⟩⟩
      rw [← heq]
      exact hlc.insert_erase_mem hac_lt hmem (Finset.mem_insert_self _ _) ha_not
  rcases eq_or_lt_of_le hbd with rfl | hbd_lt
  · exact had
  · have hb_not : b ∉ ({a, d} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab.ne', hbd_lt.ne⟩
    have heq : insert b (({a, d} : Finset (Fin n)).erase d) = {a, b} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hxd, rfl | rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact (hxd rfl).elim
      · rintro (rfl | rfl)
        · exact Or.inr ⟨(hab.trans hbd_lt).ne, Or.inl rfl⟩
        · exact Or.inl rfl
    rw [← heq]
    exact hlc.insert_erase_mem hbd_lt had (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      hb_not

private lemma orderEmbOfFin_val_ge {n k : ℕ} {S : Finset (Fin n)} (hS : #S = k) (r : Fin k) :
    r.val ≤ (S.orderEmbOfFin hS r).val := by
  induction hr : r.val generalizing r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let r' : Fin k := ⟨m, by omega⟩
    have hr'lt : r' < r := by simp [Fin.lt_def, r', hr]
    have hval := ih r' rfl
    have hlt : S.orderEmbOfFin hS r' < S.orderEmbOfFin hS r :=
      (S.orderEmbOfFin hS).lt_iff_lt.mpr hr'lt
    have hlt' : (S.orderEmbOfFin hS r').val < (S.orderEmbOfFin hS r).val := hlt
    omega

private lemma map_preimage_emb_eq {α β : Type*} (f : α ↪ β) (s : Finset β)
    (hs : (s : Set β) ⊆ Set.range f) :
    (s.preimage f f.injective.injOn).map f = s := by
  ext y
  simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs hy
  exact ⟨a, hy, rfl⟩

/-- **Canonical Nested Matching Lemma**: every left-compressed `2`-uniform family `𝒢` on `Fin n`
with `m ≤ setMatchingNum 𝒢` contains `finNestedMatching n m h`. -/
theorem finNestedMatching_subset_of_isLeftCompressed {n m : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) (hlc : IsLeftCompressed 𝒢)
    (hm : m ≤ setMatchingNum 𝒢) (h : 2 * m ≤ n) :
    finNestedMatching n m h ⊆ 𝒢 := by
  classical
  intro e he
  obtain ⟨i, rfl⟩ := mem_finNestedMatching.mp he
  obtain ⟨M', hM', hM'card⟩ := exists_isSetMatching_card_eq_setMatchingNum 𝒢
  obtain ⟨M, hMM', hMcard⟩ := Finset.exists_subset_card_eq (hM'card.symm ▸ hm)
  have hM : IsSetMatching M 𝒢 := hM'.subset hMM'
  let S : Finset (Fin n) := M.biUnion id
  have hS : #S = 2 * m := by
    rw [Finset.card_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne]
    calc ∑ A ∈ M, #A
      _ = ∑ _A ∈ M, 2 := Finset.sum_congr rfl fun A hA ↦ hsz (hM.1 hA)
      _ = #M * 2 := by simp
      _ = 2 * m := by rw [hMcard, Nat.mul_comm]
  let s : Fin (2 * m) ↪o Fin n := S.orderEmbOfFin hS
  have hs_sub : ∀ f ∈ M, (f : Set (Fin n)) ⊆ Set.range s.toEmbedding := fun f hfM x hx ↦ by
    rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    exact Finset.mem_biUnion.mpr ⟨f, hfM, hx⟩
  let M₀ : Finset (Finset (Fin (2 * m))) :=
    M.image fun f ↦ f.preimage s.toEmbedding s.toEmbedding.injective.injOn
  have hM₀_mem : ∀ f₀ ∈ M₀, f₀.map s.toEmbedding ∈ M := by
    intro f₀ hf₀
    obtain ⟨f, hfM, rfl⟩ := Finset.mem_image.mp hf₀
    rwa [map_preimage_emb_eq s.toEmbedding f (hs_sub f hfM)]
  have hM₀_card : #M₀ = m := by
    rw [Finset.card_image_of_injOn, hMcard]
    intro f₁ hf₁ f₂ hf₂ heq
    dsimp only at heq
    have hmap := congrArg (Finset.map s.toEmbedding) heq
    rwa [map_preimage_emb_eq s.toEmbedding f₁ (hs_sub f₁ hf₁),
      map_preimage_emb_eq s.toEmbedding f₂ (hs_sub f₂ hf₂)] at hmap
  have hM₀_sz : (M₀ : Set (Finset (Fin (2 * m)))).Sized 2 := by
    intro f₀ hf₀
    have hfM := hM₀_mem f₀ hf₀
    simpa only [Finset.card_map] using hsz (hM.1 hfM)
  have hM₀_disj : (M₀ : Set (Finset (Fin (2 * m)))).PairwiseDisjoint id := by
    intro f₁ hf₁ f₂ hf₂ hne
    have hne' : f₁.map s.toEmbedding ≠ f₂.map s.toEmbedding :=
      fun heq ↦ hne (Finset.map_injective s.toEmbedding heq)
    exact (Finset.disjoint_map _).mp (hM.2 (hM₀_mem f₁ hf₁) (hM₀_mem f₂ hf₂) hne')
  have hM₀_cover : M₀.biUnion id = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion hM₀_disj]
    calc ∑ f₀ ∈ M₀, #f₀
      _ = ∑ _f₀ ∈ M₀, 2 := Finset.sum_congr rfl fun f₀ hf₀ ↦ hM₀_sz hf₀
      _ = #M₀ * 2 := by simp
      _ = 2 * m := by rw [hM₀_card, Nat.mul_comm]
      _ = Fintype.card (Fin (2 * m)) := (Fintype.card_fin _).symm
  let L : Finset (Fin (2 * m)) := finInitialSegment (2 * m) i.val
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun x : Fin (2 * m) ↦ 2 * m - 1 - i.val ≤ x.val
  have hL_card : #L = i.val := card_finInitialSegment_of_le (by omega)
  have hU_card : #U = i.val + 1 := by
    have him : U.image Fin.val = Finset.Ico (2 * m - 1 - i.val) (2 * m) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        U]
      exact ⟨fun ⟨x, hx, hxk⟩ ↦ ⟨hxk ▸ hx, hxk ▸ x.isLt⟩, fun ⟨hk1, hk2⟩ ↦ ⟨⟨k, hk2⟩, hk1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
    omega
  have hLU_disj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro x hxL hxU
    rw [mem_finInitialSegment] at hxL
    have hxU' := (Finset.mem_filter.mp hxU).2
    omega
  have hex : ∃ f₀ ∈ M₀, Disjoint f₀ L ∧ ¬ Disjoint f₀ U := by
    by_contra hnone
    push Not at hnone
    have hhit_L : ∀ f₀ ∈ M₀, ¬ Disjoint f₀ U → ¬ Disjoint f₀ L :=
      fun f₀ hf₀ hU hL ↦ hU (hnone f₀ hf₀ hL)
    let Mhit := M₀.filter fun f₀ ↦ ¬ Disjoint f₀ U
    have hU_sub : U ⊆ Mhit.biUnion fun f₀ ↦ f₀ ∩ U := by
      intro x hxU
      have hx_cov : x ∈ M₀.biUnion id := hM₀_cover ▸ Finset.mem_univ x
      obtain ⟨f₀, hf₀M₀, hxf₀⟩ := Finset.mem_biUnion.mp hx_cov
      have hhit : ¬ Disjoint f₀ U := Finset.not_disjoint_iff.mpr ⟨x, hxf₀, hxU⟩
      exact Finset.mem_biUnion.mpr ⟨f₀, Finset.mem_filter.mpr ⟨hf₀M₀, hhit⟩,
        Finset.mem_inter.mpr ⟨hxf₀, hxU⟩⟩
    have hMhit_disj_L : (Mhit : Set (Finset (Fin (2 * m)))).PairwiseDisjoint fun f₀ ↦ f₀ ∩ L :=
      fun A hA B hB hne ↦
        (hM₀_disj (Finset.filter_subset _ _ hA) (Finset.filter_subset _ _ hB) hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
    have hU_le : #U ≤ #Mhit := by
      calc #U
        _ ≤ #(Mhit.biUnion fun f₀ ↦ f₀ ∩ U) := Finset.card_le_card hU_sub
        _ ≤ ∑ f₀ ∈ Mhit, #(f₀ ∩ U) := Finset.card_biUnion_le
        _ ≤ ∑ _f₀ ∈ Mhit, 1 := by
            refine Finset.sum_le_sum fun f₀ hf₀ ↦ ?_
            obtain ⟨hf₀M₀, hhitU⟩ := Finset.mem_filter.mp hf₀
            obtain ⟨x, hxf₀, hxL⟩ := Finset.not_disjoint_iff.mp (hhit_L f₀ hf₀M₀ hhitU)
            have hx_notU : x ∉ f₀ ∩ U := fun hx ↦
              Finset.disjoint_left.mp hLU_disj hxL (Finset.mem_inter.mp hx).2
            have hsub : f₀ ∩ U ⊆ f₀.erase x := fun y hy ↦
              Finset.mem_erase.mpr ⟨fun hyx ↦ hx_notU (hyx ▸ hy), (Finset.mem_inter.mp hy).1⟩
            calc #(f₀ ∩ U)
              _ ≤ #(f₀.erase x) := Finset.card_le_card hsub
              _ = #f₀ - 1 := Finset.card_erase_of_mem hxf₀
              _ = 1 := by rw [hM₀_sz hf₀M₀]
        _ = #Mhit := by simp
    have hMhit_le : #Mhit ≤ #L := by
      calc #Mhit
        _ = ∑ _f₀ ∈ Mhit, 1 := by simp
        _ ≤ ∑ f₀ ∈ Mhit, #(f₀ ∩ L) := by
            refine Finset.sum_le_sum fun f₀ hf₀ ↦ ?_
            obtain ⟨hf₀M₀, hhitU⟩ := Finset.mem_filter.mp hf₀
            obtain ⟨x, hxf₀, hxL⟩ := Finset.not_disjoint_iff.mp (hhit_L f₀ hf₀M₀ hhitU)
            exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxf₀, hxL⟩⟩
        _ = #(Mhit.biUnion fun f₀ ↦ f₀ ∩ L) := (Finset.card_biUnion hMhit_disj_L).symm
        _ ≤ #L := Finset.card_le_card
            (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    omega
  obtain ⟨f₀, hf₀M₀, hf₀L, hf₀U⟩ := hex
  obtain ⟨a₀, b₀, ha₀b₀, rfl⟩ : ∃ a₀ b₀ : Fin (2 * m), a₀ < b₀ ∧ f₀ = {a₀, b₀} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hM₀_sz hf₀M₀)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, hlt, rfl⟩
    · exact ⟨y, x, hlt, Finset.pair_comm x y⟩
  have ha₀ : i.val ≤ a₀.val := by
    have ha₀_not : a₀ ∉ L := Finset.disjoint_left.mp hf₀L (Finset.mem_insert_self _ _)
    rw [mem_finInitialSegment] at ha₀_not
    omega
  have hb₀ : 2 * m - 1 - i.val ≤ b₀.val := by
    obtain ⟨x, hxf₀, hxU⟩ := Finset.not_disjoint_iff.mp hf₀U
    have hxU' := (Finset.mem_filter.mp hxU).2
    have hxb : x.val ≤ b₀.val := by
      rcases Finset.mem_insert.mp hxf₀ with rfl | hx
      · exact ha₀b₀.le
      · rw [Finset.mem_singleton.mp hx]
    omega
  have hmap_mem : ({s a₀, s b₀} : Finset (Fin n)) ∈ 𝒢 := by
    have heq : ({a₀, b₀} : Finset (Fin (2 * m))).map s.toEmbedding = {s a₀, s b₀} := by
      ext z
      simp
    rw [← heq]
    exact hM.1 (hM₀_mem _ hf₀M₀)
  refine pair_mem_of_isLeftCompressed_of_le hlc ?_ (s.lt_iff_lt.mpr ha₀b₀) ?_ ?_ hmap_mem
  · simp only [Fin.lt_def]
    omega
  · simp only [Fin.le_def]
    exact ha₀.trans (orderEmbOfFin_val_ge hS a₀)
  · simp only [Fin.le_def]
    exact hb₀.trans (orderEmbOfFin_val_ge hS b₀)

/-- `finNestedMatching n m h` is a valid set matching in any `2`-uniform left-compressed family `𝒢`
with `m ≤ setMatchingNum 𝒢`. -/
theorem isSetMatching_finNestedMatching_of_isLeftCompressed {n m : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2)
    (hlc : IsLeftCompressed 𝒢) (hm : m ≤ setMatchingNum 𝒢) (h : 2 * m ≤ n) :
    IsSetMatching (finNestedMatching n m h) 𝒢 :=
  (isSetMatching_def _ _).mpr
    ⟨finNestedMatching_subset_of_isLeftCompressed hsz hlc hm h,
      pairwiseDisjoint_finNestedMatching n m h⟩

/-- The offset nested matching `{{t + i, t + 2m - 1 - i} | i < m}` on `Fin n` for
`t + 2 * m ≤ n`. -/
def finOffsetNestedMatching (n t m : ℕ) (_h : t + 2 * m ≤ n) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin m)).image fun i ↦
    {⟨t + i.val, by omega⟩, ⟨t + 2 * m - 1 - i.val, by omega⟩}

/-- Definitional unfolding of `Finset.finOffsetNestedMatching`. -/
theorem finOffsetNestedMatching_def (n t m : ℕ) (h : t + 2 * m ≤ n) :
    finOffsetNestedMatching n t m h =
      (Finset.univ : Finset (Fin m)).image fun i ↦
        {⟨t + i.val, by omega⟩, ⟨t + 2 * m - 1 - i.val, by omega⟩} := rfl

@[simp, grind =]
theorem mem_finOffsetNestedMatching {n t m : ℕ} {h : t + 2 * m ≤ n} {e : Finset (Fin n)} :
    e ∈ finOffsetNestedMatching n t m h ↔
      ∃ i : Fin m, e = {⟨t + i.val, by omega⟩, ⟨t + 2 * m - 1 - i.val, by omega⟩} := by
  simp only [finOffsetNestedMatching_def, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private lemma map_finShiftEmbed_nestedPair (n t m : ℕ) (h : t + 2 * m ≤ n) (i : Fin m) :
    ({⟨i.val, by omega⟩, ⟨2 * m - 1 - i.val, by omega⟩} : Finset (Fin (n - t))).map
        (finShiftEmbed n t (by omega)).toEmbedding =
      ({⟨t + i.val, by omega⟩, ⟨t + 2 * m - 1 - i.val, by omega⟩} : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y.val = i.val ∨ y.val = 2 * m - 1 - i.val := by
      rcases hy with rfl | rfl <;> simp
    rcases hy' with h1 | h2
    · exact Or.inl (Fin.ext (by rw [val_finShiftEmbed, h1]))
    · exact Or.inr (Fin.ext (by rw [val_finShiftEmbed, h2]; dsimp; omega))
  · rintro (rfl | rfl)
    · exact ⟨⟨i.val, by omega⟩, Or.inl rfl, Fin.ext (by simp)⟩
    · exact ⟨⟨2 * m - 1 - i.val, by omega⟩, Or.inr rfl, Fin.ext (by dsimp; omega)⟩

private lemma finOffsetNestedMatching_eq_image_map (n t m : ℕ) (h : t + 2 * m ≤ n) :
    finOffsetNestedMatching n t m h =
      (finNestedMatching (n - t) m (by omega)).image
        (Finset.map (finShiftEmbed n t (by omega)).toEmbedding) := by
  ext e
  simp only [mem_finOffsetNestedMatching, Finset.mem_image, mem_finNestedMatching]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, map_finShiftEmbed_nestedPair n t m h i⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, map_finShiftEmbed_nestedPair n t m h i⟩

/-- Exact cardinality of `finOffsetNestedMatching n t m h`: `m`. -/
@[simp]
theorem card_finOffsetNestedMatching (n t m : ℕ) (h : t + 2 * m ≤ n) :
    #(finOffsetNestedMatching n t m h) = m := by
  rw [finOffsetNestedMatching_eq_image_map,
    Finset.card_image_of_injective _
      (Finset.map_injective (finShiftEmbed n t (by omega)).toEmbedding),
    card_finNestedMatching]

/-- The edges of `finOffsetNestedMatching n t m h` are pairwise disjoint. -/
theorem pairwiseDisjoint_finOffsetNestedMatching (n t m : ℕ) (h : t + 2 * m ≤ n) :
    (finOffsetNestedMatching n t m h : Set (Finset (Fin n))).PairwiseDisjoint id := by
  rw [finOffsetNestedMatching_eq_image_map]
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
  obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
  have hne' : A₁ ≠ A₂ := fun heq ↦ hne (congrArg _ heq)
  exact (Finset.disjoint_map _).mpr
    (pairwiseDisjoint_finNestedMatching (n - t) m (by omega) hA₁ hA₂ hne')

/-- Every edge in `finOffsetNestedMatching n t m h` has cardinality `2`. -/
theorem sized_finOffsetNestedMatching (n t m : ℕ) (h : t + 2 * m ≤ n) :
    (finOffsetNestedMatching n t m h : Set (Finset (Fin n))).Sized 2 := by
  rw [finOffsetNestedMatching_eq_image_map]
  intro e he
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  rw [Finset.card_map]
  exact sized_finNestedMatching (n - t) m (by omega) hA

/-- For `t ≤ n` and any `2`-uniform family `𝒢` on `Fin n`,
`t + 2 * setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t)) ≤ n`. -/
theorem add_two_mul_setMatchingNum_deleteVertices_le {n t : ℕ} (ht : t ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) :
    t + 2 * setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t)) ≤ n := by
  have hle := two_mul_setMatchingNum_le_of_sized_two (hsz.finDropInitial (ht := ht))
  rw [setMatchingNum_finDropInitial ht 𝒢] at hle
  omega

/-- If `1 ≤ m` and `m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))` for a
`2`-uniform family `𝒢` on `Fin n`, then `t + 2 * m ≤ n`. -/
theorem add_two_mul_le_of_one_le_setMatchingNum_deleteVertices {n t m : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2)
    (hm1 : 1 ≤ m) (hm : m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))) :
    t + 2 * m ≤ n := by
  have hpos : 0 < setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t)) := lt_of_lt_of_le hm1 hm
  have hne : (deleteVertices 𝒢 (finInitialSegment n t)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, setMatchingNum_empty] at hpos
    omega
  obtain ⟨e, he⟩ := hne
  obtain ⟨he𝒢, hdisj⟩ := mem_deleteVertices.mp he
  obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [hsz he𝒢]; decide)
  have hnot : x ∉ finInitialSegment n t := Finset.disjoint_left.mp hdisj hxe
  rw [mem_finInitialSegment] at hnot
  have ht : t ≤ n := by omega
  have hdel := add_two_mul_setMatchingNum_deleteVertices_le ht hsz
  omega

/-- Offset nested matching lemma: in any `2`-uniform left-compressed family `𝒢` on `Fin n`, if
`m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))` and `t + 2 * m ≤ n`, then
`finOffsetNestedMatching n t m h ⊆ deleteVertices 𝒢 (finInitialSegment n t)`. -/
theorem finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed {n t m : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2)
    (hlc : IsLeftCompressed 𝒢)
    (hm : m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))) (h : t + 2 * m ≤ n) :
    finOffsetNestedMatching n t m h ⊆ deleteVertices 𝒢 (finInitialSegment n t) := by
  have ht : t ≤ n := by omega
  have hm_drop : m ≤ setMatchingNum (finDropInitial n t ht 𝒢) := by
    rw [setMatchingNum_finDropInitial ht 𝒢]
    exact hm
  have hsub := finNestedMatching_subset_of_isLeftCompressed (m := m)
    (hsz.finDropInitial (ht := ht)) hlc.finDropInitial hm_drop (by omega)
  rw [finOffsetNestedMatching_eq_image_map]
  intro e he
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp he
  have hA_drop : A ∈ finDropInitial n t ht 𝒢 := hsub hA
  exact mem_deleteVertices.mpr
    ⟨mem_finDropInitial.mp hA_drop, disjoint_map_finShiftEmbed_finInitialSegment n t ht A⟩

/-- `finOffsetNestedMatching n t m h` is a valid set matching in
`deleteVertices 𝒢 (finInitialSegment n t)` whenever `𝒢` is `2`-uniform and left-compressed and
`m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))`. -/
theorem isSetMatching_finOffsetNestedMatching_deleteVertices_of_isLeftCompressed {n t m : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2)
    (hlc : IsLeftCompressed 𝒢)
    (hm : m ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n t))) (h : t + 2 * m ≤ n) :
    IsSetMatching (finOffsetNestedMatching n t m h) (deleteVertices 𝒢 (finInitialSegment n t)) :=
  (isSetMatching_def _ _).mpr
    ⟨finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed hsz hlc hm h,
      pairwiseDisjoint_finOffsetNestedMatching n t m h⟩

end NestedMatching

/-! ### 4. Gallai–Edmonds-type shifted subgraph structure theorem -/

section ShiftedStructure

/-- The critical initial-segment deletion parameter `r(𝒢)` of a finite family `𝒢` on `Fin n`: the
largest `i ≤ setMatchingNum 𝒢` satisfying
`setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢`. -/
noncomputable def shiftedCriticalParam {n : ℕ} (𝒢 : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.range (setMatchingNum 𝒢 + 1)).filter fun i ↦
    setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

/-- Definitional unfolding of `Finset.shiftedCriticalParam`. -/
theorem shiftedCriticalParam_def {n : ℕ} (𝒢 : Finset (Finset (Fin n)))
    [DecidablePred fun i ↦
      setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢] :
    shiftedCriticalParam 𝒢 =
      ((Finset.range (setMatchingNum 𝒢 + 1)).filter fun i ↦
        setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩ := by
  classical
  unfold shiftedCriticalParam
  congr

/-- The critical deletion parameter never exceeds the matching number:
`shiftedCriticalParam 𝒢 ≤ setMatchingNum 𝒢`. -/
theorem shiftedCriticalParam_le {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    shiftedCriticalParam 𝒢 ≤ setMatchingNum 𝒢 := by
  classical
  have hmem : shiftedCriticalParam 𝒢 ∈ (Finset.range (setMatchingNum 𝒢 + 1)).filter fun i ↦
      setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢 := by
    rw [shiftedCriticalParam_def]
    exact Finset.max'_mem _ _
  have hrange := (Finset.mem_filter.mp hmem).1
  rw [Finset.mem_range] at hrange
  omega

/-- Exact matching-number identity at the critical deletion parameter:
`setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (shiftedCriticalParam 𝒢))) +
shiftedCriticalParam 𝒢 = setMatchingNum 𝒢`. -/
theorem setMatchingNum_deleteVertices_shiftedCriticalParam {n : ℕ} (𝒢 : Finset (Finset (Fin n))) :
    setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (shiftedCriticalParam 𝒢))) +
      shiftedCriticalParam 𝒢 = setMatchingNum 𝒢 := by
  classical
  have hmem : shiftedCriticalParam 𝒢 ∈ (Finset.range (setMatchingNum 𝒢 + 1)).filter fun i ↦
      setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢 := by
    rw [shiftedCriticalParam_def]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Maximality of `shiftedCriticalParam 𝒢`: any `i` with
`setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢` satisfies
`i ≤ shiftedCriticalParam 𝒢`. -/
theorem le_shiftedCriticalParam {n : ℕ} {𝒢 : Finset (Finset (Fin n))} {i : ℕ}
    (h : setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢) :
    i ≤ shiftedCriticalParam 𝒢 := by
  classical
  rw [shiftedCriticalParam_def]
  refine Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩)
  omega

/-- Characterization of `shiftedCriticalParam 𝒢 = r`. -/
theorem shiftedCriticalParam_eq_iff {n : ℕ} {𝒢 : Finset (Finset (Fin n))} {r : ℕ} :
    shiftedCriticalParam 𝒢 = r ↔
      setMatchingNum (deleteVertices 𝒢 (finInitialSegment n r)) + r = setMatchingNum 𝒢 ∧
        ∀ i, setMatchingNum (deleteVertices 𝒢 (finInitialSegment n i)) + i = setMatchingNum 𝒢 →
          i ≤ r := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨setMatchingNum_deleteVertices_shiftedCriticalParam 𝒢,
      fun i hi ↦ le_shiftedCriticalParam hi⟩
  · rintro ⟨hr, hmax⟩
    exact le_antisymm
      (hmax _ (setMatchingNum_deleteVertices_shiftedCriticalParam 𝒢))
      (le_shiftedCriticalParam hr)

/-- **Shifted `2`-Graph Structure Theorem**: every `2`-uniform left-compressed family `𝒢` on
`Fin n` is contained in `shiftedMatchingGraph n (setMatchingNum 𝒢) (shiftedCriticalParam 𝒢)`. -/
theorem subset_shiftedMatchingGraph_of_isLeftCompressed {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) (hlc : IsLeftCompressed 𝒢) :
    𝒢 ⊆ shiftedMatchingGraph n (setMatchingNum 𝒢) (shiftedCriticalParam 𝒢) := by
  intro e he
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v : Fin n, u < v ∧ e = {u, v} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hsz he)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hlt, Finset.pair_comm a b⟩
  rw [mem_shiftedMatchingGraph_pair_iff huv]
  by_contra hnot
  push Not at hnot
  obtain ⟨hru, hmv⟩ := hnot
  set m := setMatchingNum 𝒢
  set r := shiftedCriticalParam 𝒢
  set m' := m - r
  have hrm : r ≤ m := shiftedCriticalParam_le 𝒢
  have hcrit : setMatchingNum (deleteVertices 𝒢 (finInitialSegment n r)) = m' := by
    have hsum := setMatchingNum_deleteVertices_shiftedCriticalParam 𝒢
    change setMatchingNum (deleteVertices 𝒢 (finInitialSegment n r)) + r = m at hsum
    omega
  have huv_del : ({u, v} : Finset (Fin n)) ∈ deleteVertices 𝒢 (finInitialSegment n r) := by
    refine mem_deleteVertices.mpr ⟨he, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩
    rw [mem_finInitialSegment] at hxseg
    have hlt : u.val < v.val := huv
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · omega
    · rw [Finset.mem_singleton.mp hx'] at hxseg
      omega
  have hm'_pos : 1 ≤ m' := by
    have h1 := le_setMatchingNum_of_isSetMatching
      ((isSetMatching_singleton_iff).mpr huv_del)
    rw [Finset.card_singleton] at h1
    omega
  have hv_lt : v.val < n := v.isLt
  have hbound : (r + 1) + 2 * m' ≤ n := by
    have h2 : 2 * m - r + 1 = r + 2 * m' + 1 := by omega
    omega
  have hrn : r < n := by omega
  have hdel_succ : deleteVertices (deleteVertices 𝒢 (finInitialSegment n r)) {⟨r, hrn⟩} =
      deleteVertices 𝒢 (finInitialSegment n (r + 1)) := by
    ext f
    simp only [mem_deleteVertices, Finset.disjoint_left, mem_finInitialSegment]
    constructor
    · rintro ⟨⟨hf𝒢, hdisj⟩, hrnot⟩
      refine ⟨hf𝒢, fun x hxf hxr1 ↦ ?_⟩
      by_cases hxr : x.val = r
      · have hxeq : x = ⟨r, hrn⟩ := Fin.ext hxr
        exact hrnot (hxeq ▸ hxf) (Finset.mem_singleton_self _)
      · exact hdisj hxf (by omega)
    · rintro ⟨hf𝒢, hdisj⟩
      refine ⟨⟨hf𝒢, fun x hxf hxr ↦ hdisj hxf (by omega)⟩, fun x hxf hx_sing ↦ ?_⟩
      rw [Finset.mem_singleton.mp hx_sing] at hxf
      exact hdisj hxf (by dsimp; omega)
  have hm'_succ : m' ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (r + 1))) := by
    have hle1 : setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (r + 1))) ≤ m' := by
      rw [← hcrit]
      exact setMatchingNum_mono
        (deleteVertices_anti_right 𝒢 (finInitialSegment_mono (Nat.le_succ r)))
    have hle2 : m' ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (r + 1))) + 1 := by
      have hcard := le_setMatchingNum_deleteVertices_add_card
        (deleteVertices 𝒢 (finInitialSegment n r)) ({⟨r, hrn⟩} : Finset (Fin n))
      rw [hdel_succ, hcrit, Finset.card_singleton] at hcard
      exact hcard
    by_contra hlt
    have heq_pred :
        setMatchingNum (deleteVertices 𝒢 (finInitialSegment n (r + 1))) + (r + 1) = m := by
      omega
    have := le_shiftedCriticalParam heq_pred
    omega
  let M := finOffsetNestedMatching n (r + 1) m' hbound
  have hM_sub : M ⊆ deleteVertices 𝒢 (finInitialSegment n r) :=
    (finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed hsz hlc hm'_succ
      hbound).trans (deleteVertices_anti_right 𝒢 (finInitialSegment_mono (Nat.le_succ r)))
  let e₀ : Finset (Fin n) := {⟨r, hrn⟩, v}
  have he₀_mem : e₀ ∈ 𝒢 := by
    rcases eq_or_lt_of_le hru with hru_eq | hru_lt
    · have hru_fin : (⟨r, hrn⟩ : Fin n) = u := by ext; exact hru_eq
      rwa [show e₀ = {u, v} by rw [← hru_fin]]
    · have hlt_ru : (⟨r, hrn⟩ : Fin n) < u := hru_lt
      have hr_not : (⟨r, hrn⟩ : Fin n) ∉ ({u, v} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hlt_ru.ne, (hlt_ru.trans huv).ne⟩
      have heq : insert (⟨r, hrn⟩ : Fin n) (({u, v} : Finset (Fin n)).erase u) = e₀ := by
        ext x
        simp only [e₀, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun hx ↦ hx.elim Or.inl fun h ↦ Or.inr (h.2.resolve_left h.1),
          fun hx ↦ hx.elim Or.inl fun h ↦ Or.inr ⟨h ▸ huv.ne', Or.inr h⟩⟩
      rw [← heq]
      exact hlc.insert_erase_mem hlt_ru he (Finset.mem_insert_self _ _) hr_not
  have he₀_del : e₀ ∈ deleteVertices 𝒢 (finInitialSegment n r) := by
    refine mem_deleteVertices.mpr ⟨he₀_mem, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩
    rw [mem_finInitialSegment] at hxseg
    have hlt_rv : r < v.val := lt_of_le_of_lt hru huv
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · dsimp at hxseg
      omega
    · rw [Finset.mem_singleton.mp hx'] at hxseg
      omega
  have he₀_disj : ∀ f ∈ M, Disjoint e₀ f := by
    intro f hf
    obtain ⟨k, rfl⟩ := mem_finOffsetNestedMatching.mp hf
    rw [Finset.disjoint_left]
    intro x hxe hxf
    have hx_bounds : x.val = r ∨ x.val = v.val := by
      rcases Finset.mem_insert.mp hxe with rfl | hxv
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hxv]
        exact Or.inr rfl
    have hxf_bounds : r + 1 ≤ x.val ∧ x.val < (r + 1) + 2 * m' := by
      rcases Finset.mem_insert.mp hxf with rfl | hxk
      · dsimp
        omega
      · rw [Finset.mem_singleton.mp hxk]
        dsimp
        omega
    omega
  have he₀_notMem : e₀ ∉ M := fun hmem ↦ by
    have hself := _root_.disjoint_self.mp (he₀_disj e₀ hmem)
    have hne : e₀.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
    exact hne.ne_empty hself
  have hins : IsSetMatching (insert e₀ M) (deleteVertices 𝒢 (finInitialSegment n r)) := by
    rw [isSetMatching_def]
    refine ⟨Finset.insert_subset he₀_del hM_sub, ?_⟩
    rw [Finset.coe_insert]
    exact (pairwiseDisjoint_finOffsetNestedMatching n (r + 1) m' hbound).insert
      fun f hf _ ↦ he₀_disj f hf
  have hle_m' := le_setMatchingNum_of_isSetMatching hins
  rw [Finset.card_insert_of_notMem he₀_notMem, card_finOffsetNestedMatching, hcrit] at hle_m'
  omega

/-- If `𝒢` is a `2`-uniform family on `Fin n` with `1 ≤ setMatchingNum 𝒢` and
`n = 2 * setMatchingNum 𝒢` (perfect matching), then `1 ≤ shiftedCriticalParam 𝒢`. -/
theorem one_le_shiftedCriticalParam_of_eq_two_mul {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized 2) (hm : 1 ≤ setMatchingNum 𝒢)
    (hn : n = 2 * setMatchingNum 𝒢) : 1 ≤ shiftedCriticalParam 𝒢 := by
  have hn_pos : 0 < n := by omega
  let S : Finset (Fin n) := Finset.univ.erase ⟨0, hn_pos⟩
  have hS_card : #S = 2 * setMatchingNum 𝒢 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hsub : ∀ e ∈ deleteVertices 𝒢 (finInitialSegment n 1), e ⊆ S ∧ 2 ≤ #e := by
    intro e he
    obtain ⟨he𝒢, hdisj⟩ := mem_deleteVertices.mp he
    refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxeq ↦ ?_, Finset.mem_univ x⟩, (hsz he𝒢).ge⟩
    have hnot : x ∉ finInitialSegment n 1 := Finset.disjoint_left.mp hdisj hx
    rw [mem_finInitialSegment] at hnot
    have := congrArg Fin.val hxeq
    dsimp at this
    omega
  have hle1 : setMatchingNum (deleteVertices 𝒢 (finInitialSegment n 1)) ≤ setMatchingNum 𝒢 - 1 := by
    have hmul := (mul_setMatchingNum_le_card_of_subset hsub).trans_eq hS_card
    omega
  have hle2 : setMatchingNum 𝒢 ≤ setMatchingNum (deleteVertices 𝒢 (finInitialSegment n 1)) + 1 := by
    have hcard := le_setMatchingNum_deleteVertices_add_card 𝒢 (finInitialSegment n 1)
    have hseg : #(finInitialSegment n 1) ≤ 1 := by
      rw [card_finInitialSegment]
      exact min_le_right _ _
    omega
  exact le_shiftedCriticalParam (by omega)

end ShiftedStructure

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

/-- On `Fin 6`, `shiftedMatchingGraph 6 2 1` has matching number `2`. -/
theorem setMatchingNum_shiftedMatchingGraph_six_two_one :
    setMatchingNum (shiftedMatchingGraph 6 2 1) = 2 := by
  refine le_antisymm (setMatchingNum_shiftedMatchingGraph_le (by decide)) ?_
  let M : Finset (Finset (Fin 6)) := {{0, 5}, {1, 2}}
  have hM : IsSetMatching M (shiftedMatchingGraph 6 2 1) := by
    rw [isSetMatching_iff]
    refine ⟨?_, by decide⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact (mem_shiftedMatchingGraph_pair_iff (u := (0 : Fin 6)) (v := 5) (by decide)).mpr
        (Or.inl (by decide))
    · rw [Finset.mem_singleton.mp he']
      exact (mem_shiftedMatchingGraph_pair_iff (u := (1 : Fin 6)) (v := 2) (by decide)).mpr
        (Or.inr (by decide))
  calc 2
    _ = #M := by decide
    _ ≤ setMatchingNum (shiftedMatchingGraph 6 2 1) := le_setMatchingNum_of_isSetMatching hM

/-- On `Fin 6`, `shiftedMatchingGraph 6 2 1` has critical deletion parameter `1`. -/
theorem shiftedCriticalParam_shiftedMatchingGraph_six_two_one :
    shiftedCriticalParam (shiftedMatchingGraph 6 2 1) = 1 := by
  have hm : setMatchingNum (shiftedMatchingGraph 6 2 1) = 2 :=
    setMatchingNum_shiftedMatchingGraph_six_two_one
  have hdel1 :
      setMatchingNum (deleteVertices (shiftedMatchingGraph 6 2 1) (finInitialSegment 6 1)) = 1 := by
    refine le_antisymm
      (setMatchingNum_deleteVertices_shiftedMatchingGraph_le (n := 6) (m := 2) (r := 1) (by decide))
      ?_
    have hdisj1 : ∀ x ∈ ({1, 2} : Finset (Fin 6)), ¬ x.val < 1 := by decide
    have he : ({1, 2} : Finset (Fin 6)) ∈
        deleteVertices (shiftedMatchingGraph 6 2 1) (finInitialSegment 6 1) := by
      refine mem_deleteVertices.mpr ⟨?_, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩
      · exact (mem_shiftedMatchingGraph_pair_iff (u := (1 : Fin 6)) (v := 2) (by decide)).mpr
          (Or.inr (by decide))
      · rw [mem_finInitialSegment] at hxseg
        exact hdisj1 x hx hxseg
    have h1 := le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr he)
    simpa using h1
  have h1_le : 1 ≤ shiftedCriticalParam (shiftedMatchingGraph 6 2 1) :=
    le_shiftedCriticalParam (by rw [hm, hdel1])
  have hle2 : shiftedCriticalParam (shiftedMatchingGraph 6 2 1) ≤ 2 :=
    (shiftedCriticalParam_le _).trans_eq hm
  have hne2 : shiftedCriticalParam (shiftedMatchingGraph 6 2 1) ≠ 2 := by
    intro heq
    have hcrit := setMatchingNum_deleteVertices_shiftedCriticalParam (shiftedMatchingGraph 6 2 1)
    rw [heq, hm] at hcrit
    have hdisj2 : ∀ x ∈ ({2, 3} : Finset (Fin 6)), ¬ x.val < 2 := by decide
    have he2 : ({2, 3} : Finset (Fin 6)) ∈
        deleteVertices (shiftedMatchingGraph 6 2 1) (finInitialSegment 6 2) := by
      refine mem_deleteVertices.mpr ⟨?_, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩
      · exact (mem_shiftedMatchingGraph_pair_iff (u := (2 : Fin 6)) (v := 3) (by decide)).mpr
          (Or.inr (by decide))
      · rw [mem_finInitialSegment] at hxseg
        exact hdisj2 x hx hxseg
    have hge1 := le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr he2)
    rw [Finset.card_singleton] at hge1
    omega
  omega

/-- The complete graph on `Fin 5` has matching number `2`. -/
theorem setMatchingNum_powersetCard_two_fin_five :
    setMatchingNum ((Finset.univ : Finset (Fin 5)).powersetCard 2) = 2 := by
  have hsz : (((Finset.univ : Finset (Fin 5)).powersetCard 2 : Finset (Finset (Fin 5))) :
      Set (Finset (Fin 5))).Sized 2 :=
    Set.sized_powersetCard Finset.univ 2
  have hle : setMatchingNum ((Finset.univ : Finset (Fin 5)).powersetCard 2) ≤ 2 := by
    have := two_mul_setMatchingNum_le_of_sized_two hsz
    omega
  refine le_antisymm hle ?_
  let M : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}
  have hM : IsSetMatching M ((Finset.univ : Finset (Fin 5)).powersetCard 2) := by
    rw [isSetMatching_iff]
    exact ⟨by decide, by decide⟩
  calc 2
    _ = #M := by decide
    _ ≤ setMatchingNum ((Finset.univ : Finset (Fin 5)).powersetCard 2) :=
        le_setMatchingNum_of_isSetMatching hM

/-- The complete graph on `Fin 5` has critical deletion parameter `0`. -/
theorem shiftedCriticalParam_powersetCard_two_fin_five :
    shiftedCriticalParam ((Finset.univ : Finset (Fin 5)).powersetCard 2) = 0 := by
  let K5 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 2
  change shiftedCriticalParam K5 = 0
  have hm : setMatchingNum K5 = 2 := setMatchingNum_powersetCard_two_fin_five
  have hle2 : shiftedCriticalParam K5 ≤ 2 := (shiftedCriticalParam_le K5).trans_eq hm
  have hne1 : shiftedCriticalParam K5 ≠ 1 := by
    intro heq
    have hcrit := setMatchingNum_deleteVertices_shiftedCriticalParam K5
    rw [heq, hm] at hcrit
    let M₁ : Finset (Finset (Fin 5)) := {{1, 2}, {3, 4}}
    have hsub1 : M₁ ⊆ K5 := by decide
    have hdisj1 : ∀ e ∈ M₁, ∀ x ∈ e, ¬ x.val < 1 := by decide
    have hM₁ : IsSetMatching M₁ (deleteVertices K5 (finInitialSegment 5 1)) := by
      rw [isSetMatching_iff]
      refine ⟨fun e he ↦ mem_deleteVertices.mpr
        ⟨hsub1 he, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩, by decide⟩
      rw [mem_finInitialSegment] at hxseg
      exact hdisj1 e he x hx hxseg
    have hge2 := le_setMatchingNum_of_isSetMatching hM₁
    have hM₁_card : #M₁ = 2 := by decide
    omega
  have hne2 : shiftedCriticalParam K5 ≠ 2 := by
    intro heq
    have hcrit := setMatchingNum_deleteVertices_shiftedCriticalParam K5
    rw [heq, hm] at hcrit
    have hmem2 : ({2, 3} : Finset (Fin 5)) ∈ K5 := by decide
    have hdisj2 : ∀ x ∈ ({2, 3} : Finset (Fin 5)), ¬ x.val < 2 := by decide
    have he₂ : ({2, 3} : Finset (Fin 5)) ∈ deleteVertices K5 (finInitialSegment 5 2) := by
      refine mem_deleteVertices.mpr ⟨hmem2, Finset.disjoint_left.mpr fun x hx hxseg ↦ ?_⟩
      rw [mem_finInitialSegment] at hxseg
      exact hdisj2 x hx hxseg
    have hge1 := le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr he₂)
    rw [Finset.card_singleton] at hge1
    omega
  omega

/-- Combined nontrivial separation witnesses on `Fin 6` (`shiftedCriticalParam = 1`) and
`Fin 5` (`shiftedCriticalParam = 0`), witnessing both `2`-uniform left-compressed families and
exact containment in `shiftedMatchingGraph`. -/
theorem exists_shiftedGraphMatching_witnesses :
    Nontrivial (Fin 6) ∧ Nontrivial (Fin 5) ∧
      (let 𝒢₁ := shiftedMatchingGraph 6 2 1
       (𝒢₁ : Set (Finset (Fin 6))).Sized 2 ∧ IsLeftCompressed 𝒢₁ ∧
         setMatchingNum 𝒢₁ = 2 ∧ shiftedCriticalParam 𝒢₁ = 1 ∧
         𝒢₁ ⊆ shiftedMatchingGraph 6 (setMatchingNum 𝒢₁) (shiftedCriticalParam 𝒢₁)) ∧
      (let 𝒢₂ := (Finset.univ : Finset (Fin 5)).powersetCard 2
       (𝒢₂ : Set (Finset (Fin 5))).Sized 2 ∧ IsLeftCompressed 𝒢₂ ∧
         setMatchingNum 𝒢₂ = 2 ∧ shiftedCriticalParam 𝒢₂ = 0 ∧
         𝒢₂ ⊆ shiftedMatchingGraph 5 (setMatchingNum 𝒢₂) (shiftedCriticalParam 𝒢₂)) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨sized_shiftedMatchingGraph 6 2 1, isLeftCompressed_shiftedMatchingGraph 6 2 1,
      setMatchingNum_shiftedMatchingGraph_six_two_one,
      shiftedCriticalParam_shiftedMatchingGraph_six_two_one, ?_⟩
    exact subset_shiftedMatchingGraph_of_isLeftCompressed
      (sized_shiftedMatchingGraph 6 2 1) (isLeftCompressed_shiftedMatchingGraph 6 2 1)
  · have hK5_eq : (Finset.univ : Finset (Fin 5)).powersetCard 2 = shiftedMatchingGraph 5 2 0 := by
      ext e
      rw [mem_shiftedMatchingGraph, Finset.mem_powersetCard_univ]
      exact ⟨fun hc ↦ ⟨hc, Or.inr fun x _ ↦ by omega⟩, fun h ↦ h.1⟩
    have hsz : (((Finset.univ : Finset (Fin 5)).powersetCard 2 : Finset (Finset (Fin 5))) :
        Set (Finset (Fin 5))).Sized 2 :=
      Set.sized_powersetCard Finset.univ 2
    have hlc : IsLeftCompressed ((Finset.univ : Finset (Fin 5)).powersetCard 2) := by
      rw [hK5_eq]
      exact isLeftCompressed_shiftedMatchingGraph 5 2 0
    exact ⟨hsz, hlc, setMatchingNum_powersetCard_two_fin_five,
      shiftedCriticalParam_powersetCard_two_fin_five,
      subset_shiftedMatchingGraph_of_isLeftCompressed hsz hlc⟩

end Witnesses

end Finset
