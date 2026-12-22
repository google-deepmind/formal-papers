module

public import PaperLib.Probability.GroupTesting.Basic

/-!
# Nested Group Testing Algorithms and the Yao--Hwang Pairwise Testing Algorithm

This module develops nested adaptive group testing algorithms and Yao--Hwang's Pairwise Testing
Algorithm (PTA) on top of `PaperLib.Probability.GroupTesting.Basic`:
1. Three-set nested state invariant `ProbabilityTheory.IsNestedState`, nested group testing
   algorithms `ProbabilityTheory.IsNestedAlgorithm`, relabeling invariance
   `ProbabilityTheory.isNestedAlgorithm_mapItems_iff`, soundness
   `ProbabilityTheory.IsNestedAlgorithm.resolvesOn`, and individual testing
   `ProbabilityTheory.indivTree` (`ProbabilityTheory.binomExpectedCost_indivTree`).
2. Yao--Hwang's Pairwise Testing Algorithm specification `ProbabilityTheory.IsPTAAt` and
   `ProbabilityTheory.IsPTA`, nesting and soundness (`ProbabilityTheory.IsPTAAt.isNestedState`,
   `ProbabilityTheory.IsPTA.resolvesOn`), canonical tree `ProbabilityTheory.ptaTree`, and exact
   expected cost recurrence `ProbabilityTheory.ptaExpectedCost`
   (`ProbabilityTheory.binomExpectedCost_of_isPTAAt`,
   `ProbabilityTheory.binomExpectedCost_of_isPTA`).
3. Concrete witnesses and separation on `Fin 3` (`ProbabilityTheory.ptaTree_fin_three_isPTA`,
   `ProbabilityTheory.binomExpectedCost_ptaTree_fin_three_lt_indiv`,
   `ProbabilityTheory.binomExpectedCost_ptaTree_fin_three_gt_indiv`,
   `ProbabilityTheory.indivTree_fin_three_not_isPTA`, `ProbabilityTheory.nonNestedFin3`,
   `ProbabilityTheory.not_isNestedAlgorithm_nonSubset`).

## Main declarations

- `ProbabilityTheory.IsNestedState`, `ProbabilityTheory.IsNestedAlgorithm`,
  `ProbabilityTheory.IsNestedAlgorithm.resolvesOn`, `ProbabilityTheory.indivTree`
- `ProbabilityTheory.IsPTAAt`, `ProbabilityTheory.IsPTA`, `ProbabilityTheory.ptaTree`,
  `ProbabilityTheory.ptaExpectedCost`, `ProbabilityTheory.binomExpectedCost_of_isPTAAt`,
  `ProbabilityTheory.binomExpectedCost_of_isPTA`
- `ProbabilityTheory.nonNestedFin3`, `ProbabilityTheory.not_isNestedAlgorithm_nonSubset`

## References

* Viktor Skorniakov, Ugnė Čižikovienė, *On the Optimal Pairwise Group Testing Algorithm*,
  arXiv:2207.10331 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Nested Group Testing Algorithms and Soundness -/

section NestedAlgorithms

/-- Three-set nested state predicate on `(D, B, C)` (`D` confirmed defective, `B` untested
binomial set, `C` active contaminated set with at least one defective item when nonempty). -/
def IsNestedState {α : Type*} [DecidableEq α] (D B C : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) → Prop
  | .leaf S => B = ∅ ∧ C = ∅ ∧ S = D
  | .node Q k =>
      Disjoint D B ∧ Disjoint D C ∧ Disjoint B C ∧ (C.Nonempty → 2 ≤ C.card) ∧
      if C = ∅ then
        Q.Nonempty ∧ Q ⊆ B ∧ IsNestedState D (B \ Q) ∅ (k false) ∧
        (if Q.card = 1 then IsNestedState (D ∪ Q) (B \ Q) ∅ (k true)
         else IsNestedState D (B \ Q) Q (k true))
      else
        Q.Nonempty ∧ Q ⊂ C ∧
        (if Q.card = 1 then IsNestedState (D ∪ Q) (B ∪ (C \ Q)) ∅ (k true)
         else IsNestedState D (B ∪ (C \ Q)) Q (k true)) ∧
        (if (C \ Q).card = 1 then IsNestedState (D ∪ (C \ Q)) B ∅ (k false)
         else IsNestedState D B (C \ Q) (k false))

@[simp, grind =] lemma isNestedState_leaf {α : Type*} [DecidableEq α] (D B C S : Finset α) :
    IsNestedState D B C (.leaf S) ↔ B = ∅ ∧ C = ∅ ∧ S = D := Iff.rfl

lemma isNestedState_node_empty {α : Type*} [DecidableEq α] (D B Q : Finset α)
    (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedState D B ∅ (.node Q k) ↔
      Disjoint D B ∧ Q.Nonempty ∧ Q ⊆ B ∧ IsNestedState D (B \ Q) ∅ (k false) ∧
      (if Q.card = 1 then IsNestedState (D ∪ Q) (B \ Q) ∅ (k true)
       else IsNestedState D (B \ Q) Q (k true)) := by simp [IsNestedState]

lemma isNestedState_node_nonempty {α : Type*} [DecidableEq α] (D B C Q : Finset α)
    (hC : C.Nonempty) (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedState D B C (.node Q k) ↔
      Disjoint D B ∧ Disjoint D C ∧ Disjoint B C ∧ 2 ≤ C.card ∧ Q.Nonempty ∧ Q ⊂ C ∧
      (if Q.card = 1 then IsNestedState (D ∪ Q) (B ∪ (C \ Q)) ∅ (k true)
       else IsNestedState D (B ∪ (C \ Q)) Q (k true)) ∧
      (if (C \ Q).card = 1 then IsNestedState (D ∪ (C \ Q)) B ∅ (k false)
       else IsNestedState D B (C \ Q) (k false)) := by simp [IsNestedState, hC.ne_empty, hC]

lemma isNestedState_empty_empty_iff {α : Type*} [DecidableEq α] (D : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedState D ∅ ∅ T ↔ T = .leaf D := by
  cases T with
  | leaf _ => simp [eq_comm]
  | node Q k =>
      rw [isNestedState_node_empty]; simp only [Finset.subset_empty]
      exact ⟨fun ⟨_, hQne, hQemp, _⟩ ↦ absurd hQemp hQne.ne_empty, fun h ↦ by cases h⟩

lemma IsNestedState.disjoint_BC {α : Type*} [DecidableEq α] {D B C : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsNestedState D B C T) :
    Disjoint B C := by
  cases T with
  | leaf S => obtain ⟨_, rfl, _⟩ := (isNestedState_leaf D B C S).mp h; simp
  | node Q k =>
      by_cases hC : C = ∅
      · subst hC; simp
      · exact ((isNestedState_node_nonempty D B C Q
          (Finset.ne_empty_iff_nonempty.mp hC) k).mp h).2.2.1

/-- Every nested state tree at `(D, B, C)` only queries pools contained in `B ∪ C`. -/
lemma IsNestedState.queriesSubset {α : Type*} [DecidableEq α] {D B C : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsNestedState D B C T) :
    QueriesSubset (B ∪ C) T := by
  induction T generalizing D B C with
  | leaf _ => simp
  | node Q k ih =>
      refine (queriesSubset_node (B ∪ C) Q k).mpr ?_
      by_cases hC : C = ∅
      · subst hC
        obtain ⟨_, _, hQB, hkf, hkt⟩ := (isNestedState_node_empty D B Q k).mp h
        refine ⟨hQB.trans Finset.subset_union_left, fun b ↦ ?_⟩
        cases b
        · exact (ih false hkf).mono (by simp only [Finset.union_empty]; exact Finset.sdiff_subset)
        · by_cases hQ1 : Q.card = 1
          · simp only [hQ1, ↓reduceIte] at hkt
            exact (ih true hkt).mono (by simp only [Finset.union_empty]; exact Finset.sdiff_subset)
          · simp only [hQ1, ↓reduceIte] at hkt
            exact (ih true hkt).mono (by
              rw [Finset.sdiff_union_of_subset hQB]; exact Finset.subset_union_left)
      · obtain ⟨_, _, _, _, _, hQC, hkt, hkf⟩ :=
          (isNestedState_node_nonempty D B C Q (Finset.ne_empty_iff_nonempty.mp hC) k).mp h
        refine ⟨hQC.subset.trans Finset.subset_union_right, fun b ↦ ?_⟩
        cases b
        · by_cases hCQ1 : (C \ Q).card = 1
          · simp only [hCQ1, ↓reduceIte] at hkf; exact (ih false hkf).mono (by simp)
          · simp only [hCQ1, ↓reduceIte] at hkf
            exact (ih false hkf).mono (Finset.union_subset Finset.subset_union_left
              (Finset.sdiff_subset.trans Finset.subset_union_right))
        · by_cases hQ1 : Q.card = 1
          · simp only [hQ1, ↓reduceIte] at hkt
            exact (ih true hkt).mono (Finset.union_subset
              (Finset.union_subset Finset.subset_union_left
                (Finset.sdiff_subset.trans Finset.subset_union_right)) (by simp))
          · simp only [hQ1, ↓reduceIte] at hkt
            exact (ih true hkt).mono (Finset.union_subset (Finset.union_subset
              Finset.subset_union_left (Finset.sdiff_subset.trans Finset.subset_union_right))
              (hQC.subset.trans Finset.subset_union_right))

private lemma forall_true_of_card_one {α : Type*} {S : Finset α} {w : α → Bool}
    (hcard : S.card = 1) {x₀ : α} (hx₀ : x₀ ∈ S) (hwx₀ : w x₀ = true) :
    ∀ x ∈ S, w x = true := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard; intro x hx
  have hx₀' : x₀ = y := by simpa [hy] using hx₀
  have hx' : x = y := by simpa [hy] using hx
  simpa [hx', ← hx₀'] using hwx₀

private lemma union_filter_eq_of_forall_true {α : Type*} [DecidableEq α] {D S R : Finset α}
    {w : α → Bool} (hS : S ⊆ R) (hw : ∀ x ∈ S, w x = true) :
    (D ∪ S) ∪ (R \ S).filter (fun x ↦ w x = true) = D ∪ R.filter (fun x ↦ w x = true) := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ((hx | hx) | ⟨⟨hxR, _⟩, hwx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨hS hx, hw x hx⟩
    · exact Or.inr ⟨hxR, hwx⟩
  · rintro (hx | ⟨hxR, hwx⟩)
    · exact Or.inl (Or.inl hx)
    · by_cases hxS : x ∈ S <;> [exact Or.inl (Or.inr hxS); exact Or.inr ⟨⟨hxR, hxS⟩, hwx⟩]

/-- Soundness invariant for nested state trees: whenever `w` matches `D` defective and `C`
contains a defective item (if `C.Nonempty`), `T.eval (groupOracle w)` recovers
`D ∪ (B ∪ C).filter (fun x ↦ w x = true)`. -/
lemma IsNestedState.eval_eq {α : Type*} [DecidableEq α] {D B C : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsNestedState D B C T)
    {w : α → Bool} (hD : ∀ x ∈ D, w x = true)
    (hC : C.Nonempty → ∃ x ∈ C, w x = true) :
    T.eval (groupOracle w) = D ∪ (B ∪ C).filter (fun x ↦ w x = true) := by
  induction T generalizing D B C with
  | leaf S => obtain ⟨rfl, rfl, rfl⟩ := (isNestedState_leaf D B C S).mp h; simp
  | node Q k ih =>
      by_cases hCE : C = ∅
      · subst hCE
        obtain ⟨_, _, hQB, hkf, hkt⟩ := (isNestedState_node_empty D B Q k).mp h
        rw [QueryComplexity.DTree.eval_node]
        cases hq : groupOracle w Q with
        | false =>
            have hwf := (groupOracle_eq_false_iff w Q).mp hq
            rw [ih false hkf hD (by simp)]
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
              Finset.notMem_empty, or_false]
            exact ⟨fun h ↦ h.imp_right fun ⟨⟨hxB, _⟩, hwx⟩ ↦ ⟨hxB, hwx⟩,
              fun h ↦ h.imp_right fun ⟨hxB, hwx⟩ ↦
                ⟨⟨hxB, fun hxQ ↦ by have := hwf x hxQ; simp_all⟩, hwx⟩⟩
        | true =>
            obtain ⟨x₀, hx₀Q, hwx₀⟩ := (groupOracle_eq_true_iff w Q).mp hq
            by_cases hQ1 : Q.card = 1
            · simp only [hQ1, ↓reduceIte] at hkt
              have hwQ := forall_true_of_card_one hQ1 hx₀Q hwx₀
              rw [ih true hkt (fun x hx ↦ (Finset.mem_union.mp hx).elim (hD x) (hwQ x)) (by simp),
                Finset.union_empty]
              simpa [Finset.union_empty] using union_filter_eq_of_forall_true hQB hwQ
            · simp only [hQ1, ↓reduceIte] at hkt
              rw [ih true hkt hD (fun _ ↦ ⟨x₀, hx₀Q, hwx₀⟩)]
              simp [Finset.sdiff_union_of_subset hQB]
      · have hCne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp hCE
        obtain ⟨_, _, _, _, _, hQC, hkt, hkf⟩ :=
          (isNestedState_node_nonempty D B C Q hCne k).mp h
        obtain ⟨xC, hxCC, hwxC⟩ := hC hCne
        rw [QueryComplexity.DTree.eval_node]
        cases hq : groupOracle w Q with
        | true =>
            obtain ⟨x₀, hx₀Q, hwx₀⟩ := (groupOracle_eq_true_iff w Q).mp hq
            by_cases hQ1 : Q.card = 1
            · simp only [hQ1, ↓reduceIte] at hkt
              have hwQ := forall_true_of_card_one hQ1 hx₀Q hwx₀
              rw [ih true hkt (fun x hx ↦ (Finset.mem_union.mp hx).elim (hD x) (hwQ x)) (by simp),
                Finset.union_empty]
              have hrew : (B ∪ C) \ Q = B ∪ (C \ Q) := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.imp_right fun hxC ↦ ⟨hxC, hxQ⟩,
                  fun hx ↦ hx.elim (fun hxB ↦ ⟨Or.inl hxB, fun hxQ ↦
                    Finset.disjoint_left.mp h.disjoint_BC hxB (hQC.subset hxQ)⟩)
                    fun ⟨hxC, hxQ⟩ ↦ ⟨Or.inr hxC, hxQ⟩⟩
              rw [← hrew]
              exact union_filter_eq_of_forall_true (hQC.subset.trans Finset.subset_union_right) hwQ
            · simp only [hQ1, ↓reduceIte] at hkt
              rw [ih true hkt hD (fun _ ↦ ⟨x₀, hx₀Q, hwx₀⟩), Finset.union_assoc,
                Finset.sdiff_union_of_subset hQC.subset]
        | false =>
            have hwf := (groupOracle_eq_false_iff w Q).mp hq
            have hxCQ : xC ∈ C \ Q :=
              Finset.mem_sdiff.mpr ⟨hxCC, fun hxQ ↦ by have := hwf xC hxQ; simp_all⟩
            by_cases hCQ1 : (C \ Q).card = 1
            · simp only [hCQ1, ↓reduceIte] at hkf
              have hwCQ := forall_true_of_card_one hCQ1 hxCQ hwxC
              rw [ih false hkf (fun x hx ↦ (Finset.mem_union.mp hx).elim (hD x) (hwCQ x)) (by simp),
                Finset.union_empty]
              ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro ((hxD | ⟨hxC, _⟩) | ⟨hxB, hwx⟩)
                · exact Or.inl hxD
                · exact Or.inr ⟨Or.inr hxC, hwCQ x (by simp_all)⟩
                · exact Or.inr ⟨Or.inl hxB, hwx⟩
              · rintro (hxD | ⟨(hxB | hxC), hwx⟩)
                · exact Or.inl (Or.inl hxD)
                · exact Or.inr ⟨hxB, hwx⟩
                · exact Or.inl (Or.inr ⟨hxC, fun hxQ ↦ by have := hwf x hxQ; simp_all⟩)
            · simp only [hCQ1, ↓reduceIte] at hkf
              rw [ih false hkf hD (fun _ ↦ ⟨xC, hxCQ, hwxC⟩)]
              ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨fun h ↦ h.imp_right fun ⟨hx, hwx⟩ ↦ ⟨hx.imp_right fun ⟨hxC, _⟩ ↦ hxC, hwx⟩,
                fun h ↦ h.imp_right fun ⟨hx, hwx⟩ ↦
                  ⟨hx.imp_right fun hxC ↦ ⟨hxC, fun hxQ ↦ by have := hwf x hxQ; simp_all⟩, hwx⟩⟩

private lemma isNestedState_mapItems {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (D B C : Finset α) (T : QueryComplexity.DTree (Finset α) Bool (Finset α))
    (h : IsNestedState D B C T) :
    IsNestedState (D.map e.toEmbedding) (B.map e.toEmbedding) (C.map e.toEmbedding)
      (T.mapItems e) := by
  induction T generalizing D B C with
  | leaf S => obtain ⟨rfl, rfl, rfl⟩ := (isNestedState_leaf D B C S).mp h; simp
  | node Q k ih =>
      by_cases hC : C = ∅
      · subst hC
        obtain ⟨hDB, hQne, hQB, hkf, hkt⟩ := (isNestedState_node_empty D B Q k).mp h
        rw [QueryComplexity.DTree.mapItems_node, Finset.map_empty, isNestedState_node_empty]
        refine ⟨(Finset.disjoint_map e.toEmbedding).mpr hDB, Finset.map_nonempty.mpr hQne,
          Finset.map_subset_map.mpr hQB, by simpa [Finset.map_sdiff] using ih false _ _ _ hkf, ?_⟩
        by_cases hQ1 : Q.card = 1
        · simp only [Finset.card_map, hQ1, ↓reduceIte] at hkt ⊢
          simpa [Finset.map_union, Finset.map_sdiff] using ih true _ _ _ hkt
        · simp only [Finset.card_map, hQ1, ↓reduceIte] at hkt ⊢
          simpa [Finset.map_sdiff] using ih true _ _ _ hkt
      · have hCne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp hC
        obtain ⟨hDB, hDC, hBC, hC2, hQne, hQC, hkt, hkf⟩ :=
          (isNestedState_node_nonempty D B C Q hCne k).mp h
        rw [QueryComplexity.DTree.mapItems_node,
          isNestedState_node_nonempty _ _ _ _ (Finset.map_nonempty.mpr hCne)]
        refine ⟨(Finset.disjoint_map e.toEmbedding).mpr hDB,
          (Finset.disjoint_map e.toEmbedding).mpr hDC,
          (Finset.disjoint_map e.toEmbedding).mpr hBC,
          by simpa using hC2, Finset.map_nonempty.mpr hQne, Finset.map_ssubset_map.mpr hQC, ?_, ?_⟩
        · by_cases hQ1 : Q.card = 1
          · simp only [Finset.card_map, hQ1, ↓reduceIte] at hkt ⊢
            simpa [Finset.map_union, Finset.map_sdiff] using ih true _ _ _ hkt
          · simp only [Finset.card_map, hQ1, ↓reduceIte] at hkt ⊢
            simpa [Finset.map_union, Finset.map_sdiff] using ih true _ _ _ hkt
        · by_cases hCQ1 : (C \ Q).card = 1
          · simp only [← Finset.map_sdiff, Finset.card_map, hCQ1, ↓reduceIte] at hkf ⊢
            simpa [Finset.map_union, Finset.map_sdiff] using ih false _ _ _ hkf
          · simp only [← Finset.map_sdiff, Finset.card_map, hCQ1, ↓reduceIte] at hkf ⊢
            simpa [Finset.map_sdiff] using ih false _ _ _ hkf

lemma isNestedState_mapItems_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (D B C : Finset α) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedState (D.map e.toEmbedding) (B.map e.toEmbedding) (C.map e.toEmbedding)
        (T.mapItems e) ↔
      IsNestedState D B C T :=
  ⟨fun h ↦ by simpa [Finset.map_map] using isNestedState_mapItems e.symm _ _ _ _ h,
    isNestedState_mapItems e D B C T⟩

/-- A decision tree `T` is a nested group testing algorithm on `U` if `IsNestedState ∅ U ∅ T`. -/
def IsNestedAlgorithm {α : Type*} [DecidableEq α] (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) : Prop := IsNestedState ∅ U ∅ T

lemma isNestedAlgorithm_def {α : Type*} [DecidableEq α] (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedAlgorithm U T = IsNestedState ∅ U ∅ T := rfl

lemma isNestedAlgorithm_iff {α : Type*} [DecidableEq α] (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedAlgorithm U T ↔ IsNestedState ∅ U ∅ T := Iff.rfl

/-- Every nested group testing algorithm on `U` resolves `U`. -/
theorem IsNestedAlgorithm.resolvesOn {α : Type*} [DecidableEq α] {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsNestedAlgorithm U T) :
    ResolvesOn T U :=
  ⟨by simpa using (isNestedAlgorithm_iff U T |>.mp hT).queriesSubset, fun w ↦ by
    simpa using (isNestedAlgorithm_iff U T |>.mp hT).eval_eq (fun _ hx ↦ by simp at hx)
      (fun h ↦ by simp at h)⟩

/-- Relabeling invariance of `IsNestedAlgorithm` along an item equivalence `e : α ≃ β`. -/
@[simp, grind =] lemma isNestedAlgorithm_mapItems_iff {α β : Type*} [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsNestedAlgorithm (U.map e.toEmbedding) (T.mapItems e) ↔ IsNestedAlgorithm U T := by
  rw [isNestedAlgorithm_iff, isNestedAlgorithm_iff]
  simpa using isNestedState_mapItems_iff e ∅ U ∅ T

/-- Individual one-by-one testing tree starting at `(D, B)` over a linearly ordered type `α`. -/
def indivTreeAt {α : Type*} [LinearOrder α] (D B : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) :=
  if hB : B.Nonempty then
    let a := B.min' hB
    .node {a} fun ans ↦
      if ans then indivTreeAt (insert a D) (B.erase a) else indivTreeAt D (B.erase a)
  else .leaf D
termination_by B.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem (Finset.min'_mem B hB)

/-- Canonical individual one-by-one testing tree on `U`. -/
def indivTree {α : Type*} [LinearOrder α] (U : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) := indivTreeAt ∅ U

lemma indivTree_def {α : Type*} [LinearOrder α] (U : Finset α) :
    indivTree U = indivTreeAt ∅ U := rfl

lemma indivTreeAt_empty {α : Type*} [LinearOrder α] (D : Finset α) :
    indivTreeAt D ∅ = .leaf D := by rw [indivTreeAt]; simp

lemma indivTreeAt_nonempty {α : Type*} [LinearOrder α] (D : Finset α) {B : Finset α}
    (hB : B.Nonempty) :
    indivTreeAt D B = .node {B.min' hB} fun ans ↦
      if ans then indivTreeAt (insert (B.min' hB) D) (B.erase (B.min' hB))
      else indivTreeAt D (B.erase (B.min' hB)) := by rw [indivTreeAt]; simp [hB]

lemma indivTreeAt_isNestedState {α : Type*} [LinearOrder α] {D B : Finset α}
    (hDB : Disjoint D B) : IsNestedState D B ∅ (indivTreeAt D B) := by
  fun_induction indivTreeAt D B with
  | case1 D B hB a ih_t ih_f =>
      have hDisj : Disjoint (insert a D) (B.erase a) :=
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a B,
          Finset.disjoint_of_subset_right (Finset.erase_subset a B) hDB⟩
      rw [isNestedState_node_empty]
      refine ⟨hDB, Finset.singleton_nonempty a,
        Finset.singleton_subset_iff.mpr (Finset.min'_mem B hB), ?_, ?_⟩
      · simpa [Finset.sdiff_singleton_eq_erase] using
          ih_f (Finset.disjoint_of_subset_right (Finset.erase_subset a B) hDB)
      · simp only [Finset.card_singleton, ↓reduceIte]
        simpa [Finset.sdiff_singleton_eq_erase, Finset.union_singleton] using ih_t hDisj
  | case2 D B hB => rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp

/-- Individual testing `indivTree U` is a nested group testing algorithm on `U`. -/
theorem indivTree_isNestedAlgorithm {α : Type*} [LinearOrder α] (U : Finset α) :
    IsNestedAlgorithm U (indivTree U) := indivTreeAt_isNestedState (Finset.disjoint_empty_left U)

/-- Individual testing `indivTree U` resolves `U`. -/
theorem indivTree_resolvesOn {α : Type*} [LinearOrder α] (U : Finset α) :
    ResolvesOn (indivTree U) U := (indivTree_isNestedAlgorithm U).resolvesOn

lemma indivTreeAt_cost {α : Type*} [LinearOrder α] (D B : Finset α) (y : Finset α → Bool) :
    (indivTreeAt D B).cost y = B.card := by
  fun_induction indivTreeAt D B with
  | case1 D B hB a ih_t ih_f =>
      rw [QueryComplexity.DTree.cost_node]
      have hcard : (B.erase a).card + 1 = B.card :=
        Finset.card_erase_add_one (Finset.min'_mem B hB)
      cases hy : y {a}
      · simp only [Bool.false_eq_true, ↓reduceIte, ih_f]; omega
      · simp only [↓reduceIte, ih_t]; omega
  | case2 D B hB => simp [Finset.not_nonempty_iff_eq_empty.mp hB]

/-- Every path through `indivTree U` performs `U.card` individual tests. -/
lemma indivTree_cost {α : Type*} [LinearOrder α] (U : Finset α) (y : Finset α → Bool) :
    (indivTree U).cost y = U.card := indivTreeAt_cost ∅ U y

/-- The binomial expected cost of individual testing on `U` is `U.card`. -/
theorem binomExpectedCost_indivTree {α : Type*} [LinearOrder α] (U : Finset α) (p : ℝ) :
    binomExpectedCost U p (indivTree U) = (U.card : ℝ) := by
  rw [binomExpectedCost_def]
  simp_rw [indivTree_cost, ← Finset.sum_mul, sum_binomCostWeight, one_mul]

lemma binomCostProb_indivTree {α : Type*} [LinearOrder α] (U : Finset α) (p : ℝ) (k : ℕ) :
    binomCostProb U p (indivTree U) k = if k = U.card then 1 else 0 := by
  rw [binomCostProb_def]
  by_cases hk : k = U.card
  · subst hk; simp [indivTree_cost, sum_binomCostWeight]
  · simp [indivTree_cost, hk, Ne.symm hk]

end NestedAlgorithms

/-! ### Pairwise Testing Algorithm (PTA) and Yao--Hwang Cost Recurrence -/

section PairwiseTesting

/-- Yao--Hwang Pairwise Testing Algorithm (PTA) state specification at `(D, B)`, up to
substitution of equivalent items in each binomial state. -/
inductive IsPTAAt {α : Type*} [DecidableEq α] :
    Finset α → Finset α → QueryComplexity.DTree (Finset α) Bool (Finset α) → Prop
  | leaf (D : Finset α) : IsPTAAt D ∅ (.leaf D)
  | singleton {D B : Finset α} (hDB : Disjoint D B) (hB : B.card = 1) :
      IsPTAAt D B (.node B fun ans ↦ if ans then .leaf (D ∪ B) else .leaf D)
  | pair {D B : Finset α} (hDB : Disjoint D B) (a b : α) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
      (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α))
      (hkf : IsPTAAt D (B \ {a, b}) (k false))
      (x y : α) (l : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α))
      (hpair : ({x, y} : Finset α) = {a, b}) (hxy : x ≠ y) (hkt : k true = .node {x} l)
      (hlt : IsPTAAt (D ∪ {x}) ((B \ {a, b}) ∪ {y}) (l true))
      (hlf : IsPTAAt (D ∪ {y}) (B \ {a, b}) (l false)) :
      IsPTAAt D B (.node {a, b} k)

/-- A decision tree `T` satisfies the Yao--Hwang PTA specification on `U` if `IsPTAAt ∅ U T`. -/
def IsPTA {α : Type*} [DecidableEq α] (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) : Prop := IsPTAAt ∅ U T

lemma isPTA_def {α : Type*} [DecidableEq α] (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) : IsPTA U T = IsPTAAt ∅ U T := rfl

lemma isPTAAt_empty_iff {α : Type*} [DecidableEq α] (D : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsPTAAt D ∅ T ↔ T = .leaf D := by
  constructor
  · intro h; cases h with
    | leaf => rfl
    | singleton _ hB => simp at hB
    | pair _ _ _ ha => simp at ha
  · rintro rfl; exact .leaf D

lemma isPTAAt_card_one_iff {α : Type*} [DecidableEq α] (D : Finset α) {B : Finset α}
    (hB : B.card = 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsPTAAt D B T ↔
      Disjoint D B ∧ T = .node B (fun ans ↦ if ans then .leaf (D ∪ B) else .leaf D) := by
  constructor
  · intro h; cases h with
    | leaf => simp at hB
    | singleton hDB _ => exact ⟨hDB, rfl⟩
    | pair _ _ _ ha hb hab => have := Finset.one_lt_card.mpr ⟨_, ha, _, hb, hab⟩; omega
  · rintro ⟨hDB, rfl⟩; exact .singleton hDB hB

lemma isPTAAt_two_le_iff {α : Type*} [DecidableEq α] (D : Finset α) {B : Finset α}
    (hB : 2 ≤ B.card) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsPTAAt D B T ↔
      Disjoint D B ∧
      ∃ (a b : α) (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)),
        a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ T = .node {a, b} k ∧ IsPTAAt D (B \ {a, b}) (k false) ∧
        ∃ (x y : α) (l : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)),
          ({x, y} : Finset α) = {a, b} ∧ x ≠ y ∧ k true = .node {x} l ∧
          IsPTAAt (D ∪ {x}) ((B \ {a, b}) ∪ {y}) (l true) ∧
          IsPTAAt (D ∪ {y}) (B \ {a, b}) (l false) := by
  constructor
  · intro h; cases h with
    | leaf => simp at hB
    | singleton _ h1 => omega
    | pair hDB a b ha hb hab k hkf x y l hpair hxy hkt hlt hlf =>
        exact ⟨hDB, a, b, k, ha, hb, hab, rfl, hkf, x, y, l, hpair, hxy, hkt, hlt, hlf⟩
  · rintro ⟨hDB, a, b, k, ha, hb, hab, rfl, hkf, x, y, l, hpair, hxy, hkt, hlt, hlf⟩
    exact .pair hDB a b ha hb hab k hkf x y l hpair hxy hkt hlt hlf

private lemma pair_sdiff_singleton_eq {α : Type*} [DecidableEq α] {a b x y : α}
    (hpair : ({x, y} : Finset α) = {a, b}) (hxy : x ≠ y) : ({a, b} : Finset α) \ {x} = {y} := by
  rw [← hpair]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun hzx ↦ absurd hzx hne) id,
    by rintro rfl; exact ⟨Or.inr rfl, hxy.symm⟩⟩

private lemma sdiff_pair_union_eq_sdiff_singleton {α : Type*} [DecidableEq α] {B : Finset α}
    {a b x y : α} (ha : a ∈ B) (hb : b ∈ B) (hpair : ({x, y} : Finset α) = {a, b})
    (hxy : x ≠ y) : (B \ {a, b}) ∪ {y} = B \ {x} := by
  have hyB : y ∈ B := (hpair ▸ Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  ext z; have hz_mem : z ∈ ({a, b} : Finset α) ↔ z = x ∨ z = y := by rw [← hpair]; simp
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, hz_mem]
  exact ⟨fun h ↦ h.elim (fun ⟨hzB, hnz⟩ ↦ ⟨hzB, fun hzx ↦ hnz (Or.inl hzx)⟩)
      fun hzy ↦ hzy ▸ ⟨hyB, hxy.symm⟩,
    fun ⟨hzB, hzx⟩ ↦ by
      by_cases hzy : z = y <;> [exact Or.inr hzy; exact Or.inl ⟨hzB, fun h ↦ h.elim hzx hzy⟩]⟩

/-- Every tree satisfying `IsPTAAt D B T` is a nested state tree at `(D, B, ∅)`. -/
theorem IsPTAAt.isNestedState {α : Type*} [DecidableEq α] {D B : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsPTAAt D B T) :
    IsNestedState D B ∅ T := by
  induction h with
  | leaf D => simp
  | @singleton D B hDB hB =>
      rw [isNestedState_node_empty]
      exact ⟨hDB, Finset.card_pos.mp (by omega), Finset.Subset.rfl, by simp, by simp [hB]⟩
  | @pair D B hDB a b haB hbB hab k _ x y l hpair hxy hkt _ _ ih_kf ih_lt ih_lf =>
      have hpair_card : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
      have hpair_ne : ({a, b} : Finset α).Nonempty := ⟨a, Finset.mem_insert_self a {b}⟩
      have hpair_sub : ({a, b} : Finset α) ⊆ B :=
        Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hbB)
      rw [isNestedState_node_empty]
      refine ⟨hDB, hpair_ne, hpair_sub, ih_kf, ?_⟩
      simp only [hpair_card, OfNat.ofNat_ne_one, ↓reduceIte, hkt]
      rw [isNestedState_node_nonempty D (B \ {a, b}) {a, b} {x} hpair_ne]
      have hsdiff_eq := pair_sdiff_singleton_eq hpair hxy
      have hx_in : x ∈ ({a, b} : Finset α) := hpair ▸ Finset.mem_insert_self x {y}
      have hy_in : y ∈ ({a, b} : Finset α) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      refine ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hDB,
        Finset.disjoint_of_subset_right hpair_sub hDB, Finset.sdiff_disjoint,
        by omega, Finset.singleton_nonempty x, ?_, ?_, ?_⟩
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr hx_in, fun heq ↦
          hxy (Finset.mem_singleton.mp (heq ▸ hy_in)).symm⟩
      · simp only [Finset.card_singleton, ↓reduceIte, hsdiff_eq]; exact ih_lt
      · simp only [hsdiff_eq, Finset.card_singleton, ↓reduceIte]; exact ih_lf

/-- Every PTA tree on `U` is a nested group testing algorithm on `U`. -/
theorem IsPTA.isNestedAlgorithm {α : Type*} [DecidableEq α] {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsPTA U T) :
    IsNestedAlgorithm U T := (isPTA_def U T ▸ h).isNestedState

/-- Every PTA tree on `U` resolves `U`. -/
theorem IsPTA.resolvesOn {α : Type*} [DecidableEq α] {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (h : IsPTA U T) :
    ResolvesOn T U := h.isNestedAlgorithm.resolvesOn

private lemma isPTAAt_mapItems {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (D B : Finset α) (T : QueryComplexity.DTree (Finset α) Bool (Finset α))
    (h : IsPTAAt D B T) :
    IsPTAAt (D.map e.toEmbedding) (B.map e.toEmbedding) (T.mapItems e) := by
  induction h with
  | leaf D => simp [IsPTAAt.leaf]
  | @singleton D B hDB hB =>
      have hsub : (QueryComplexity.DTree.node B
          fun ans ↦ if ans then .leaf (D ∪ B) else .leaf D).mapItems e =
          .node (B.map e.toEmbedding) fun ans ↦
            if ans then .leaf (D.map e.toEmbedding ∪ B.map e.toEmbedding)
            else .leaf (D.map e.toEmbedding) := by
        simp only [QueryComplexity.DTree.mapItems_node, QueryComplexity.DTree.node.injEq, true_and]
        ext1 ans; cases ans <;> simp [Finset.map_union]
      rw [hsub]
      exact .singleton ((Finset.disjoint_map e.toEmbedding).mpr hDB) (by simpa using hB)
  | @pair D B hDB a b ha hb hab k hkf x y l hpair hxy hkt hlt hlf ih_kf ih_lt ih_lf =>
      simp only [QueryComplexity.DTree.mapItems_node, Finset.map_insert, Finset.map_singleton]
      refine .pair ((Finset.disjoint_map e.toEmbedding).mpr hDB) (e a) (e b)
        (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb) (fun h ↦ hab (e.injective h))
        _ (by simpa [Finset.map_sdiff, Finset.map_insert, Finset.map_singleton] using ih_kf)
        (e x) (e y) (fun ans ↦ (l ans).mapItems e)
        (by simpa [Finset.map_insert, Finset.map_singleton] using
          congrArg (Finset.map e.toEmbedding) hpair)
        (fun h ↦ hxy (e.injective h)) (by simp [hkt, Finset.map_singleton])
        (by simpa [Finset.map_union, Finset.map_sdiff, Finset.map_insert, Finset.map_singleton]
          using ih_lt)
        (by simpa [Finset.map_union, Finset.map_sdiff, Finset.map_insert, Finset.map_singleton]
          using ih_lf)

lemma isPTAAt_mapItems_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (D B : Finset α) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsPTAAt (D.map e.toEmbedding) (B.map e.toEmbedding) (T.mapItems e) ↔ IsPTAAt D B T :=
  ⟨fun h ↦ by simpa [Finset.map_map] using isPTAAt_mapItems e.symm _ _ _ h,
    isPTAAt_mapItems e D B T⟩

@[simp, grind =] lemma isPTA_mapItems_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (U : Finset α) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    IsPTA (U.map e.toEmbedding) (T.mapItems e) ↔ IsPTA U T := by
  rw [isPTA_def, isPTA_def]; simpa using isPTAAt_mapItems_iff e ∅ U T

/-- Canonical Pairwise Testing Algorithm tree starting at `(D, B)` over a linearly ordered type
`α`, testing the two smallest elements of `B` whenever `2 ≤ B.card`. -/
def ptaTreeAt {α : Type*} [LinearOrder α] (D B : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) :=
  if hB1 : B.card ≤ 1 then
    if B.Nonempty then .node B (fun ans ↦ if ans then .leaf (D ∪ B) else .leaf D) else .leaf D
  else
    let hB : B.Nonempty := Finset.card_pos.mp (by omega)
    let a := B.min' hB
    let B1 := B.erase a
    let hB1' : B1.Nonempty := Finset.card_pos.mp (by
      have h1 := Finset.card_erase_add_one (Finset.min'_mem B hB)
      dsimp only [B1, a]; omega)
    let b := B1.min' hB1'
    let B2 := B1.erase b
    .node {a, b} fun ans ↦
      if ans then
        .node {a} fun ansA ↦
          if ansA then ptaTreeAt (insert a D) (insert b B2) else ptaTreeAt (insert b D) B2
      else ptaTreeAt D B2
termination_by B.card
decreasing_by
  · rw [Finset.insert_erase (Finset.min'_mem _ _)]
    exact Finset.card_erase_lt_of_mem (Finset.min'_mem B _)
  · exact (Finset.card_erase_lt_of_mem (Finset.min'_mem _ _)).trans
      (Finset.card_erase_lt_of_mem (Finset.min'_mem B _))
  · exact (Finset.card_erase_lt_of_mem (Finset.min'_mem _ _)).trans
      (Finset.card_erase_lt_of_mem (Finset.min'_mem B _))

/-- Canonical Yao--Hwang Pairwise Testing Algorithm tree on `U`. -/
def ptaTree {α : Type*} [LinearOrder α] (U : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) := ptaTreeAt ∅ U

lemma ptaTree_def {α : Type*} [LinearOrder α] (U : Finset α) :
    ptaTree U = ptaTreeAt ∅ U := rfl

lemma ptaTreeAt_empty {α : Type*} [LinearOrder α] (D : Finset α) :
    ptaTreeAt D ∅ = .leaf D := by rw [ptaTreeAt]; simp

lemma ptaTreeAt_card_one {α : Type*} [LinearOrder α] (D : Finset α) {B : Finset α}
    (hB : B.card = 1) :
    ptaTreeAt D B = .node B (fun ans ↦ if ans then .leaf (D ∪ B) else .leaf D) := by
  have hne : B.Nonempty := Finset.card_pos.mp (by omega); rw [ptaTreeAt]; simp [hB, hne]

lemma ptaTreeAt_two_le {α : Type*} [LinearOrder α] (D : Finset α) {B : Finset α}
    (hB : 2 ≤ B.card) :
    let hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let a := B.min' hBne
    let B1 := B.erase a
    let hB1' : B1.Nonempty := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one (Finset.min'_mem B hBne)
      dsimp only [B1, a]; omega)
    let b := B1.min' hB1'
    let B2 := B1.erase b
    ptaTreeAt D B = .node {a, b} fun ans ↦
      if ans then .node {a} fun ansA ↦
        if ansA then ptaTreeAt (insert a D) (insert b B2) else ptaTreeAt (insert b D) B2
      else ptaTreeAt D B2 := by rw [ptaTreeAt]; simp [Nat.not_le.mpr hB]

/-- Whenever `D` and `B` are disjoint, `ptaTreeAt D B` satisfies `IsPTAAt D B`. -/
theorem ptaTreeAt_isPTAAt {α : Type*} [LinearOrder α] {D B : Finset α} (hDB : Disjoint D B) :
    IsPTAAt D B (ptaTreeAt D B) := by
  fun_induction ptaTreeAt D B with
  | case1 D B hB1 hB => exact .singleton hDB (le_antisymm hB1 (Finset.card_pos.mpr hB))
  | case2 D B hB1 hB => rw [Finset.not_nonempty_iff_eq_empty.mp hB]; exact .leaf D
  | case3 D B hB1 hB a B1 hB1' b B2 ih_tt ih_tf ih_f =>
      have haB : a ∈ B := Finset.min'_mem B hB
      have hbB1 : b ∈ B1 := Finset.min'_mem B1 hB1'
      have hbB : b ∈ B := Finset.mem_of_mem_erase hbB1
      have hab : a ≠ b := (Finset.ne_of_mem_erase hbB1).symm
      have hB2_eq : B2 = B \ {a, b} := by
        ext z; simp only [B2, B1, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]; tauto
      have hB2_disj : Disjoint D B2 := Finset.disjoint_of_subset_right
        (hB2_eq ▸ Finset.sdiff_subset) hDB
      have haB2 : a ∉ insert b B2 := by
        simp [hab, B2, show a ∉ B1 from Finset.notMem_erase a B]
      have hDa_disj : Disjoint (insert a D) (insert b B2) := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        exact ⟨haB2, fun hx ↦ Finset.disjoint_left.mp hDB hx hbB, hB2_disj⟩
      have hDb_disj : Disjoint (insert b D) B2 :=
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase b B1, hB2_disj⟩
      refine .pair hDB a b haB hbB hab _ (by simpa [hB2_eq] using ih_f hB2_disj) a b _ rfl hab rfl
        (by simpa [Finset.union_singleton, hB2_eq] using ih_tt hDa_disj)
        (by simpa [Finset.union_singleton, hB2_eq] using ih_tf hDb_disj)

/-- The canonical PTA tree `ptaTree U` satisfies `IsPTA U`. -/
theorem ptaTree_isPTA {α : Type*} [LinearOrder α] (U : Finset α) : IsPTA U (ptaTree U) :=
  ptaTreeAt_isPTAAt (Finset.disjoint_empty_left U)

/-- The canonical PTA tree `ptaTree U` is a nested group testing algorithm on `U`. -/
theorem ptaTree_isNestedAlgorithm {α : Type*} [LinearOrder α] (U : Finset α) :
    IsNestedAlgorithm U (ptaTree U) := (ptaTree_isPTA U).isNestedAlgorithm

/-- The canonical PTA tree `ptaTree U` resolves `U`. -/
theorem ptaTree_resolvesOn {α : Type*} [LinearOrder α] (U : Finset α) :
    ResolvesOn (ptaTree U) U := (ptaTree_isPTA U).resolvesOn

/-- Exact Yao--Hwang recurrence for the binomial expected cost of PTA on `n` items. -/
def ptaExpectedCost (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => let q := 1 - p
      2 - q ^ 2 + q * ptaExpectedCost p n + (1 - q) * ptaExpectedCost p (n + 1)

@[simp, grind =] lemma ptaExpectedCost_zero (p : ℝ) : ptaExpectedCost p 0 = 0 := rfl

@[simp, grind =] lemma ptaExpectedCost_one (p : ℝ) : ptaExpectedCost p 1 = 1 := rfl

@[simp, grind =] lemma ptaExpectedCost_succ_succ (p : ℝ) (n : ℕ) :
    ptaExpectedCost p (n + 2) =
      2 - (1 - p) ^ 2 + (1 - p) * ptaExpectedCost p n + p * ptaExpectedCost p (n + 1) := by
  dsimp [ptaExpectedCost]; ring

/-- Closed-form polynomial `ptaExpectedCost p 2 = 3 - (1 - p) - (1 - p) ^ 2` for two items. -/
lemma ptaExpectedCost_two (p : ℝ) : ptaExpectedCost p 2 = 3 - (1 - p) - (1 - p) ^ 2 := by
  rw [ptaExpectedCost_succ_succ, ptaExpectedCost_zero, ptaExpectedCost_one]; ring

/-- Closed-form polynomial `ptaExpectedCost p 3 = 5 - 3 * (1 - p) - (1 - p) ^ 2 + (1 - p) ^ 3`
for three items. -/
lemma ptaExpectedCost_three (p : ℝ) :
    ptaExpectedCost p 3 = 5 - 3 * (1 - p) - (1 - p) ^ 2 + (1 - p) ^ 3 := by
  rw [ptaExpectedCost_succ_succ, ptaExpectedCost_one, ptaExpectedCost_two]; ring

private lemma sum_binomCostWeight_cost_add {α : Type*} [DecidableEq α] (V : Finset α) (p c : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (f : (V → Bool) → ℝ)
    (hf : ∀ wR : V → Bool, f wR =
      c + (T.cost (groupOracle fun z ↦ if hz : z ∈ V then wR ⟨z, hz⟩ else false) : ℝ)) :
    ∑ wR : V → Bool, binomCostWeight V p wR * f wR = c + binomExpectedCost V p T := by
  simp_rw [hf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_binomCostWeight, one_mul,
    ← binomExpectedCost_def]

/-- Every tree satisfying `IsPTAAt D B T` has binomial expected cost on `B` equal to
`ptaExpectedCost p B.card`. -/
theorem binomExpectedCost_of_isPTAAt {α : Type*} [DecidableEq α] {D B : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsPTAAt D B T) (p : ℝ) :
    binomExpectedCost B p T = ptaExpectedCost p B.card := by
  induction hT with
  | leaf D => simp
  | @singleton D B hDB hB =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hB
      rw [binomExpectedCost_singleton, Finset.card_singleton, ptaExpectedCost_one]
      simp only [QueryComplexity.DTree.cost_node, groupOracle_singleton, decide_true,
        Bool.false_eq_true, ↓reduceIte, QueryComplexity.DTree.cost_leaf, Nat.cast_one, add_zero]
      ring
  | @pair D B hDB a b haB hbB hab k hkf x y l hpair hxy hkt hlt hlf ih_kf ih_lt ih_lf =>
      have hsub_eq := sdiff_pair_union_eq_sdiff_singleton haB hbB hpair hxy
      have hx_in : x ∈ ({a, b} : Finset α) := hpair ▸ Finset.mem_insert_self x {y}
      have hy_in : y ∈ ({a, b} : Finset α) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hmemB : ∀ z ∈ ({a, b} : Finset α), z ∈ B := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact haB
        · rw [Finset.mem_singleton.mp hz']; exact hbB
      have hxB : x ∈ B := hmemB x hx_in
      have hy_sdiff : y ∈ B \ {x} :=
        Finset.mem_sdiff.mpr ⟨hmemB y hy_in, Finset.mem_singleton.not.mpr hxy.symm⟩
      have hBab_eq : (B \ {x}) \ {y} = B \ {a, b} := by
        ext z; have hz : z ∈ ({a, b} : Finset α) ↔ z = x ∨ z = y := by rw [← hpair]; simp
        simp only [Finset.mem_sdiff, Finset.mem_singleton, hz]
        exact ⟨fun ⟨⟨hzB, hzx⟩, hzy⟩ ↦ ⟨hzB, fun h ↦ h.elim hzx hzy⟩,
          fun ⟨hzB, hnz⟩ ↦ ⟨⟨hzB, fun hzx ↦ hnz (Or.inl hzx)⟩, fun hzy ↦ hnz (Or.inr hzy)⟩⟩
      have hcard1 : (B \ {x}).card = (B \ {a, b}).card + 1 := by
        rw [← hBab_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy_sdiff),
          Finset.card_singleton]
        have hpos : 1 ≤ (B \ {x}).card := Finset.card_pos.mpr ⟨y, hy_sdiff⟩; omega
      have hcard2 : B.card = (B \ {a, b}).card + 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hxB)
        rw [Finset.card_singleton, hcard1] at this; omega
      have hih_lt : binomExpectedCost (B \ {x}) p (l true) =
          ptaExpectedCost p ((B \ {a, b}).card + 1) := by
        rw [← hsub_eq, ih_lt, hsub_eq, hcard1]
      have hqs_lt : QueriesSubset (B \ {x}) (l true) := by
        simpa [hsub_eq] using hlt.isNestedState.queriesSubset
      have hqs_lf : QueriesSubset (B \ {a, b}) (l false) := by
        simpa using hlf.isNestedState.queriesSubset
      rw [binomExpectedCost_def, sum_binomCostWeight_split_mem hxB p
        (fun g ↦ ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle g) : ℝ))]
      have h_t := sum_binomCostWeight_cost_add (B \ {x}) p 2 (l true)
        (fun wR ↦ ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle fun z ↦
          if z = x then true else if hzR : z ∈ B \ {x} then wR ⟨z, hzR⟩ else false) : ℝ))
        fun wR ↦ by
          have hor_ab : groupOracle (fun z ↦ if z = x then true else
              if hzR : z ∈ B \ {x} then wR ⟨z, hzR⟩ else false) {a, b} = true :=
            (groupOracle_eq_true_iff _ _).mpr ⟨x, hx_in, by simp⟩
          rw [QueryComplexity.DTree.cost_node, hor_ab, hkt, QueryComplexity.DTree.cost_node,
            groupOracle_singleton]
          simp only [↓reduceIte]
          rw [hqs_lt.cost_eq_of_eqOn (w₂ := fun z ↦
            if hz : z ∈ B \ {x} then wR ⟨z, hz⟩ else false) (fun z hz ↦ by
            have hzx : z ≠ x := (Finset.mem_sdiff.mp hz).2 ∘ Finset.mem_singleton.mpr
            simp [hzx, hz])]
          push_cast; ring
      have h_f :
          ∑ wR : ↥(B \ {x}) → Bool, binomCostWeight (B \ {x}) p wR *
              ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle fun z ↦
                if hzR : z ∈ B \ {x} then wR ⟨z, hzR⟩ else false) : ℝ) =
            p * (2 + binomExpectedCost (B \ {a, b}) p (l false)) +
              (1 - p) * (1 + binomExpectedCost (B \ {a, b}) p (k false)) := by
        rw [sum_binomCostWeight_split_mem hy_sdiff p
          (fun g ↦ ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle g) : ℝ)), hBab_eq]
        have h_ft := sum_binomCostWeight_cost_add (B \ {a, b}) p 2 (l false)
          (fun wR ↦ ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle fun z ↦
            if z = y then true
            else if hzR : z ∈ B \ {a, b} then wR ⟨z, hzR⟩ else false) : ℝ))
          fun wR ↦ by
            have hor_ab : groupOracle (fun z ↦ if z = y then true else
                if hzR : z ∈ B \ {a, b} then wR ⟨z, hzR⟩ else false) {a, b} = true :=
              (groupOracle_eq_true_iff _ _).mpr ⟨y, hy_in, by simp⟩
            have hx_not : x ∉ B \ {a, b} := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hx_in
            rw [QueryComplexity.DTree.cost_node, hor_ab, hkt, QueryComplexity.DTree.cost_node,
              groupOracle_singleton]
            simp only [hxy, ↓reduceIte, hx_not, ↓reduceDIte]
            rw [hqs_lf.cost_eq_of_eqOn (w₂ := fun z ↦
              if hz : z ∈ B \ {a, b} then wR ⟨z, hz⟩ else false) (fun z hz ↦ by
              have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hy_in)
              simp [hzy, hz])]
            push_cast; ring
        have h_ff := sum_binomCostWeight_cost_add (B \ {a, b}) p 1 (k false)
          (fun wR ↦ ((QueryComplexity.DTree.node {a, b} k).cost (groupOracle fun z ↦
            if hzR : z ∈ B \ {a, b} then wR ⟨z, hzR⟩ else false) : ℝ))
          fun wR ↦ by
            have hor_ab : groupOracle (fun z ↦
                if hzR : z ∈ B \ {a, b} then wR ⟨z, hzR⟩ else false) {a, b} = false :=
              (groupOracle_eq_false_iff _ _).mpr fun z hz ↦ by simp [hz]
            rw [QueryComplexity.DTree.cost_node, hor_ab]; push_cast; ring
        rw [h_ft, h_ff]
      rw [h_t, h_f, hih_lt, ih_lf, ih_kf, hcard2, ptaExpectedCost_succ_succ]; ring

/-- Every PTA tree `T` on `U` has binomial expected cost equal to `ptaExpectedCost p U.card`. -/
theorem binomExpectedCost_of_isPTA {α : Type*} [DecidableEq α] {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : IsPTA U T) (p : ℝ) :
    binomExpectedCost U p T = ptaExpectedCost p U.card :=
  binomExpectedCost_of_isPTAAt (isPTA_def U T ▸ hT) p

end PairwiseTesting

/-! ### Concrete Witnesses and Separation on `Fin 3` -/

section SeparationWitnesses

/-- Positive witness: `ptaTree` on `Fin 3` satisfies `IsPTA`. -/
theorem ptaTree_fin_three_isPTA :
    IsPTA (Finset.univ : Finset (Fin 3)) (ptaTree Finset.univ) := ptaTree_isPTA Finset.univ

/-- Exact expected cost polynomial of `ptaTree` on `Fin 3`. -/
theorem binomExpectedCost_ptaTree_fin_three (p : ℝ) :
    binomExpectedCost (Finset.univ : Finset (Fin 3)) p (ptaTree Finset.univ) =
      5 - 3 * (1 - p) - (1 - p) ^ 2 + (1 - p) ^ 3 := by
  rw [binomExpectedCost_of_isPTA ptaTree_fin_three_isPTA, Finset.card_univ, Fintype.card_fin,
    ptaExpectedCost_three]

/-- At `p = 1 / 5`, `ptaTree` on `Fin 3` achieves expected cost `309 / 125 < 3`. -/
theorem binomExpectedCost_ptaTree_fin_three_lt_indiv :
    binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 5) (ptaTree Finset.univ) = 309 / 125 ∧
      binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 5) (ptaTree Finset.univ) <
        binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 5) (indivTree Finset.univ) := by
  rw [binomExpectedCost_ptaTree_fin_three, binomExpectedCost_indivTree, Finset.card_univ,
    Fintype.card_fin]; norm_num

/-- At `p = 1 / 2`, individual testing strictly outperforms `ptaTree` on `Fin 3` (`27 / 8 > 3`). -/
theorem binomExpectedCost_ptaTree_fin_three_gt_indiv :
    binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 2) (ptaTree Finset.univ) = 27 / 8 ∧
      binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 2) (indivTree Finset.univ) <
        binomExpectedCost (Finset.univ : Finset (Fin 3)) (1 / 2) (ptaTree Finset.univ) := by
  rw [binomExpectedCost_ptaTree_fin_three, binomExpectedCost_indivTree, Finset.card_univ,
    Fintype.card_fin]; norm_num

private lemma one_le_cost_ptaTreeAt_of_nonempty {α : Type*} [LinearOrder α] (D : Finset α)
    {B : Finset α} (hB : B.Nonempty) (y : Finset α → Bool) : 1 ≤ (ptaTreeAt D B).cost y := by
  by_cases hB1 : B.card ≤ 1
  · rw [ptaTreeAt_card_one D (le_antisymm hB1 (Finset.card_pos.mpr hB)),
      QueryComplexity.DTree.cost_node]; omega
  · rw [ptaTreeAt_two_le D (Nat.lt_of_not_ge hB1), QueryComplexity.DTree.cost_node]; omega

/-- Probability that `ptaTree` on `Fin 3` terminates in `2` tests equals `(1 - p)^2`. -/
theorem binomCostProb_ptaTree_fin_three_two (p : ℝ) :
    binomCostProb (Finset.univ : Finset (Fin 3)) p (ptaTree Finset.univ) 2 = (1 - p) ^ 2 := by
  rw [binomCostProb_def]
  let U : Finset (Fin 3) := Finset.univ
  let w0 : U → Bool := fun i ↦ decide (i.val = 2)
  have hmin0 : U.min' Finset.univ_nonempty = 0 := by decide
  have hmin1 : (U.erase 0).min' (by decide) = 1 := by decide
  have herase : (U.erase 0).erase 1 = ({2} : Finset (Fin 3)) := by decide
  have hcost_iff : ∀ w : U → Bool,
      ((ptaTree U).cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) = 2) ↔
        w = w0 ∨ w = fun _ ↦ false := by
    intro w
    have htree : ptaTree U = .node {0, 1} fun ans ↦
        if ans then .node {0} fun ansA ↦
          if ansA then ptaTreeAt {0} {1, 2} else ptaTreeAt {1} {2}
        else ptaTreeAt ∅ {2} := by
      rw [ptaTree_def, ptaTreeAt_two_le ∅ (by decide)]
      simp only [hmin0, hmin1, herase, insert_empty_eq]
    have hg01 : groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {0, 1} =
        (w ⟨0, Finset.mem_univ 0⟩ || w ⟨1, Finset.mem_univ 1⟩) := by
      cases h0 : w ⟨0, Finset.mem_univ 0⟩ <;> cases h1 : w ⟨1, Finset.mem_univ 1⟩ <;>
        simp [U, groupOracle_def, h0, h1]
    rw [htree, QueryComplexity.DTree.cost_node]
    cases h0 : w ⟨0, Finset.mem_univ 0⟩ <;> cases h1 : w ⟨1, Finset.mem_univ 1⟩
    · have hg_f : groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {0, 1} =
          false := by simp [hg01, h0, h1]
      rw [ptaTreeAt_card_one ∅ (by decide)]
      simp only [hg_f, Bool.false_eq_true, ↓reduceIte, QueryComplexity.DTree.cost_node,
        Finset.empty_union]
      have hleaf : ((if groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {2}
          then QueryComplexity.DTree.leaf ({2} : Finset (Fin 3)) else .leaf ∅).cost
          (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false)) = 0 := by
        cases groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {2} <;> simp
      rw [hleaf]
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      cases h2 : w ⟨2, Finset.mem_univ 2⟩
      · right; ext ⟨j, _⟩; fin_cases j <;> simp [h0, h1, h2]
      · left; ext ⟨j, _⟩; fin_cases j <;> simp [w0, h0, h1, h2]
    all_goals
      have hg_t : groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {0, 1} =
          true := by simp [hg01, h0, h1]
      simp only [hg_t, ↓reduceIte, QueryComplexity.DTree.cost_node]
      have hge1 : 1 ≤ (if groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {0}
          then ptaTreeAt {0} {1, 2} else ptaTreeAt {1} {2}).cost
          (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) := by
        cases groupOracle (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) {0}
        · exact one_le_cost_ptaTreeAt_of_nonempty {1} (by decide) _
        · exact one_le_cost_ptaTreeAt_of_nonempty {0} (by decide) _
      exact ⟨fun h2 ↦ by omega, by rintro (rfl | rfl) <;> simp_all [w0]⟩
  have hfilter :
      Finset.univ.filter (fun w : U → Bool ↦
          (ptaTree U).cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) = 2) =
        {w0, fun _ ↦ false} := by ext w; simp [hcost_iff]
  rw [hfilter, Finset.sum_pair (fun h ↦ by
    have := congrFun h ⟨2, Finset.mem_univ 2⟩; simp [w0] at this)]
  have hw0 : binomCostWeight U p w0 = (1 - p) ^ 2 * p := by
    rw [binomCostWeight_def]
    let e : Fin 3 ≃ U := ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun j ↦ j.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.prod_equiv e (fun i : Fin 3 ↦ if decide (i = 2) then p else 1 - p) _
      (fun _ ↦ rfl), Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.reduceEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hw0, binomCostWeight_false, Finset.card_univ, Fintype.card_fin]; ring

/-- Negative witness: `indivTree` on `Fin 3` is a nested algorithm yet not a PTA tree. -/
theorem indivTree_fin_three_not_isPTA :
    IsNestedAlgorithm (Finset.univ : Finset (Fin 3)) (indivTree Finset.univ) ∧
      ¬ IsPTA (Finset.univ : Finset (Fin 3)) (indivTree Finset.univ) := by
  refine ⟨indivTree_isNestedAlgorithm _, fun hpta ↦ ?_⟩
  rw [isPTA_def, isPTAAt_two_le_iff ∅ (by simp)] at hpta
  obtain ⟨_, a, b, k, _, _, hab, heq, _⟩ := hpta
  rw [indivTree_def, indivTreeAt_nonempty ∅ Finset.univ_nonempty] at heq
  injection heq with hpool _
  have hcard := congrArg Finset.card hpool
  rw [Finset.card_singleton, Finset.card_pair hab] at hcard; omega

/-- Probability that `indivTree` on `Fin 3` terminates in `2` tests is `0`. -/
theorem binomCostProb_indivTree_fin_three_two (p : ℝ) :
    binomCostProb (Finset.univ : Finset (Fin 3)) p (indivTree Finset.univ) 2 = 0 := by
  rw [binomCostProb_indivTree]; simp

/-- Explicit resolving tree on `Fin 3` testing `{2}` immediately after `{0, 1}` tests positive,
stepping outside the contaminated set `{0, 1}`. -/
def nonNestedFin3 : QueryComplexity.DTree (Finset (Fin 3)) Bool (Finset (Fin 3)) :=
  .node {0, 1} fun ans01 ↦
    if ans01 then
      .node {2} fun ans2 ↦
        .node {0} fun ans0 ↦
          if ans0 then
            .node {1} fun ans1 ↦
              .leaf ((if ans1 then {0, 1} else {0}) ∪ (if ans2 then {2} else ∅))
          else .leaf ({1} ∪ (if ans2 then {2} else ∅))
    else .node {2} fun ans2 ↦ .leaf (if ans2 then {2} else ∅)

lemma nonNestedFin3_def :
    nonNestedFin3 =
      QueryComplexity.DTree.node ({0, 1} : Finset (Fin 3)) fun ans01 ↦
        if ans01 then
          .node {2} fun ans2 ↦
            .node {0} fun ans0 ↦
              if ans0 then
                .node {1} fun ans1 ↦
                  .leaf ((if ans1 then {0, 1} else {0}) ∪ (if ans2 then {2} else ∅))
              else .leaf ({1} ∪ (if ans2 then {2} else ∅))
        else .node {2} fun ans2 ↦ .leaf (if ans2 then {2} else ∅) := rfl

/-- `nonNestedFin3` is a valid resolving group testing decision tree on `Fin 3`. -/
theorem nonNestedFin3_resolvesOn : ResolvesOn nonNestedFin3 (Finset.univ : Finset (Fin 3)) := by
  refine ⟨by simp [nonNestedFin3], fun w ↦ ?_⟩
  cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2
  all_goals ext x; fin_cases x <;> simp [nonNestedFin3, h0, h1, h2]

/-- Negative witness: `nonNestedFin3` resolves `Fin 3` yet fails to be a nested algorithm. -/
theorem not_isNestedAlgorithm_nonSubset :
    ¬ IsNestedAlgorithm (Finset.univ : Finset (Fin 3)) nonNestedFin3 := by
  intro hnest
  rw [isNestedAlgorithm_iff, nonNestedFin3_def, isNestedState_node_empty] at hnest
  obtain ⟨_, _, _, _, hkt⟩ := hnest
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  simp only [hcard, OfNat.ofNat_ne_one, ↓reduceIte] at hkt
  rw [isNestedState_node_nonempty _ _ _ _ (by simp)] at hkt
  obtain ⟨_, _, _, _, _, hsub, _⟩ := hkt
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hsub.subset (Finset.mem_singleton_self 2)
  simp at h2

end SeparationWitnesses

end ProbabilityTheory
