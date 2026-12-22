module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskArcSplit

/-!
# Vertical-Path-Join Arc Splitting and Oriented Sperner Lemmas

This module combines `ArcDecomp.split_distinct_bags` with BFS vertical paths (`split_vPath_join`)
and proves the positively oriented 3-, 4-, and 5-arc Sperner lemmas on triangulated planar disks.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open SimpleGraph Equiv Equiv.Perm

universe u

section VerticalPathSplit

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Optional singleton bag list: `[Y]` if `Y.Nonempty`, else `[]`. -/
def optBagList {α : Type*} (Y : Finset α) : List (Finset α) := by
  classical
  exact if Y.Nonempty then [Y] else []

theorem optBagList_length_le {α : Type*} (Y : Finset α) : (optBagList Y).length ≤ 1 := by
  classical
  unfold optBagList; split_ifs <;> simp

theorem mem_optBagList_iff {α : Type*} (Y B : Finset α) :
    B ∈ optBagList Y ↔ Y.Nonempty ∧ B = Y := by
  classical
  unfold optBagList
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Vertical-Path-Join Arc Split**: given `AD : ArcDecomp D`, an interior dart `e ∈ intDarts M
D.faces` with `hitBdy e.fst ∈ AD.bags[0]` and `hitBdy e.snd ∈ AD.bags[iv]` (`0 < iv < m`), splits
`D` along `P := (vPathToBdy e.fst).reverse.map symm ++ [e] ++ vPathToBdy e.snd` and constructs
`AD₁, AD₂` whose new bags are `optBagList Y_u ++ optBagList Y_v` and
`optBagList Y_v ++ optBagList Y_u`. -/
theorem ArcDecomp.split_vPath_join {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (hconn : T.Connected) (root : V) {D : Disk M} (hroot : root ∉ intVerts M D.faces)
    (AD : ArcDecomp D) {e : T.Dart} (he : e ∈ intDarts M D.faces)
    {iv : ℕ} (hiv0 : 0 < iv) (hiv : iv < AD.arcs.length)
    (hu_bag : hitBdy hconn root D hroot e.fst ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (hv_bag : hitBdy hconn root D hroot e.snd ∈ AD.bags[iv]'(AD.len_eq ▸ hiv)) :
    let Y_u := vPathIntVerts hconn root D hroot e.fst
    let Y_v := vPathIntVerts hconn root D hroot e.snd
    ∃ (D₁ D₂ : Disk M) (AD₁ : ArcDecomp D₁) (AD₂ : ArcDecomp D₂),
      _root_.Disjoint D₁.faces D₂.faces ∧
      (∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces) ∧
      D₁.faces.card < D.faces.card ∧
      D₂.faces.card < D.faces.card ∧
      e ∈ bdyDarts M D₁.faces ∧
      e.symm ∈ bdyDarts M D₂.faces ∧
      faceOf M e ∈ D₁.faces ∧
      faceOf M e.symm ∈ D₂.faces ∧
      (∀ d ∈ bdyDarts M D₁.faces, d ∈ bdyDarts M D.faces ∨
        d ∈ (vPathToBdy hconn root D hroot e.fst).reverse.map Dart.symm ++ [e] ++
          vPathToBdy hconn root D hroot e.snd) ∧
      AD₁.bags =
        [AD.bags[iv]'(AD.len_eq ▸ hiv)] ++ AD.bags.drop (iv + 1) ++
          [AD.bags[0]'(AD.len_eq ▸ AD.size_pos)] ++ optBagList Y_u ++ optBagList Y_v ∧
      AD₂.bags =
        [AD.bags[0]'(AD.len_eq ▸ AD.size_pos)] ++ ((AD.bags.drop 1).take (iv - 1)) ++
          [AD.bags[iv]'(AD.len_eq ▸ hiv)] ++ optBagList Y_v ++ optBagList Y_u ∧
      intVerts M D₁.faces ⊆ intVerts M D.faces ∧
      intVerts M D₂.faces ⊆ intVerts M D.faces ∧
      _root_.Disjoint (intVerts M D₁.faces) (intVerts M D₂.faces) ∧
      (∀ v ∈ intVerts M D.faces,
        v ∈ intVerts M D₁.faces ∨ v ∈ intVerts M D₂.faces ∨ v ∈ Y_u ∨ v ∈ Y_v) ∧
      (∀ v ∈ Y_u, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces) ∧
      (∀ v ∈ Y_v, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces) := by
  classical
  set Q_u := vPathToBdy hconn root D hroot e.fst with hQu_def
  set Q_v := vPathToBdy hconn root D hroot e.snd with hQv_def
  set R_u := Q_u.reverse.map Dart.symm
  set R_v := Q_v.reverse.map Dart.symm
  set Y_u := vPathIntVerts hconn root D hroot e.fst
  set Y_v := vPathIntVerts hconn root D hroot e.snd
  set P := R_u ++ [e] ++ Q_v
  have hne_hit : hitBdy hconn root D hroot e.fst ≠ hitBdy hconn root D hroot e.snd := by
    intro heq
    have h0b : 0 < AD.bags.length := AD.len_eq ▸ AD.size_pos
    have hdisj := AD.bags_disjoint_of_ne h0b (AD.len_eq ▸ hiv) (by omega)
    exact Finset.disjoint_left.mp hdisj hu_bag (heq ▸ hv_bag)
  obtain ⟨hSP, hP_start, hP_end, hP_int⟩ :=
    isSplitPath_join_vPaths hconn root D hroot he hne_hit
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hSP.ne_nil
  obtain ⟨D₁, D₂, B₁, B₂, hdisjF, hunionF, hc₁, hc₂, hdisjB, hunionB, hbdy₁, hbdy₂, hfacesP⟩ :=
    Disk.splitAlongPath h2 D hSP
  obtain ⟨hint₁, hint₂, hdisj_int, hpart, hint_not⟩ :=
    splitAlongPath_intVerts_partition hSP hdisjF hunionF hunionB hbdy₁ hbdy₂
  have hspec_u := vPathToBdy_spec hconn root D hroot e.fst
  have hspec_v := vPathToBdy_spec hconn root D hroot e.snd
  simp only [← hQu_def] at hspec_u
  simp only [← hQv_def] at hspec_v
  have hdisj_uv : _root_.Disjoint Y_u Y_v := vPathIntVerts_disjoint hconn root D hroot hne_hit
  have hYu_ne_iff : Y_u.Nonempty ↔ Q_u ≠ [] := by
    constructor
    · rintro ⟨x, hx⟩ h0
      obtain ⟨d, hd, _⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.fst x).mp hx
      rw [← hQu_def, h0] at hd; simp at hd
    · intro hne
      have hpos : 0 < Q_u.length := List.length_pos_of_ne_nil hne
      exact ⟨Q_u[0].fst, (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
        ⟨Q_u[0], List.getElem_mem hpos, rfl⟩⟩
  have hYv_ne_iff : Y_v.Nonempty ↔ Q_v ≠ [] := by
    constructor
    · rintro ⟨x, hx⟩ h0
      obtain ⟨d, hd, _⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.snd x).mp hx
      rw [← hQv_def, h0] at hd; simp at hd
    · intro hne
      have hpos : 0 < Q_v.length := List.length_pos_of_ne_nil hne
      exact ⟨Q_v[0].fst, (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
        ⟨Q_v[0], List.getElem_mem hpos, rfl⟩⟩
  -- Every vertex of `Y_u` or `Y_v` is an internal vertex of `P`, hence `∉ intVerts D₁, D₂`.
  have hYu_in_P : ∀ v ∈ Y_u, ∃ (i : ℕ) (_ : 0 < i) (hi : i < P.length), P[i].fst = v := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.fst v).mp hv
    rw [← hQu_def] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hRlen : R_u.length = Q_u.length := by simp [R_u]
    refine ⟨Q_u.length - j, by omega, by simp [P, hRlen]; omega, ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.sub_zero]
      have g : P[Q_u.length]'(by simp [P, hRlen]) = e := by
        simp only [P]
        rw [List.getElem_append_left (by simp [hRlen]),
          List.getElem_append_right (by omega)]
        simp [hRlen]
      rw [g]; exact (hspec_u.2.2.2.1 (List.ne_nil_of_length_pos hj)).symm
    · have g : P[Q_u.length - j]'(by simp [P, hRlen]; omega) =
          R_u[Q_u.length - j]'(by simp [hRlen]; omega) := by
        simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      rw [g]; simp only [R_u, List.getElem_map, List.getElem_reverse]
      change (Q_u[Q_u.length - 1 - (Q_u.length - j)]'(by omega)).snd = Q_u[j].fst
      have hch := hspec_u.2.2.1 (Q_u.length - 1 - (Q_u.length - j)) (by omega)
      have hidx : Q_u.length - 1 - (Q_u.length - j) + 1 = j := by omega
      simpa only [hidx] using hch
  have hYv_in_P : ∀ v ∈ Y_v, ∃ (i : ℕ) (_ : 0 < i) (hi : i < P.length), P[i].fst = v := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.snd v).mp hv
    rw [← hQv_def] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hRlen : R_u.length = Q_u.length := by simp [R_u]
    refine ⟨Q_u.length + 1 + j, by omega, by simp [P, hRlen]; omega, ?_⟩
    have g : P[Q_u.length + 1 + j]'(by simp [P, hRlen]; omega) = Q_v[j] := by
      simp only [P]; rw [List.getElem_append_right (by simp [hRlen])]
      congr 1; simp [hRlen]
    rw [g]
  have hYu_not_int : ∀ v ∈ Y_u, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces := by
    intro v hv; obtain ⟨i, hi0, hi, rfl⟩ := hYu_in_P v hv; exact hint_not i hi0 hi
  have hYv_not_int : ∀ v ∈ Y_v, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces := by
    intro v hv; obtain ⟨i, hi0, hi, rfl⟩ := hYv_in_P v hv; exact hint_not i hi0 hi
  have hYu_disj_old : ∀ B ∈ AD.bags, _root_.Disjoint B Y_u := by
    intro B hB; rw [Finset.disjoint_left]; intro x hxB hxY
    exact AD.bags_disj_int B hB x hxB
      (vPathIntVerts_subset_intVerts hconn root D hroot e.fst x hxY).1
  have hYv_disj_old : ∀ B ∈ AD.bags, _root_.Disjoint B Y_v := by
    intro B hB; rw [Finset.disjoint_left]; intro x hxB hxY
    exact AD.bags_disj_int B hB x hxB
      (vPathIntVerts_subset_intVerts hconn root D hroot e.snd x hxY).1
  -- Helper: `.fst` of any dart in `R_u.tail ++ [e]` (when `Q_u ≠ []`) lies in `Y_u`.
  have hRu_tail_fst : Q_u ≠ [] → ∀ d ∈ R_u.tail ++ [e], d.fst ∈ Y_u := by
    intro hne d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hj' : j < Q_u.length - 1 := by simpa [R_u] using hj
      simp only [List.getElem_tail, R_u, List.getElem_map, List.getElem_reverse]
      change (Q_u[Q_u.length - 1 - (j + 1)]'(by omega)).snd ∈ Y_u
      have hch := hspec_u.2.2.1 (Q_u.length - 1 - (j + 1)) (by omega)
      rw [hch]
      have hlt : Q_u.length - 1 - (j + 1) + 1 < Q_u.length := by omega
      exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
        ⟨Q_u[Q_u.length - 1 - (j + 1) + 1]'hlt, List.getElem_mem hlt, rfl⟩
    · rw [List.mem_singleton.mp h2]
      have hpos := List.length_pos_of_ne_nil hne
      exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
        ⟨Q_u[0]'hpos, List.getElem_mem hpos, hspec_u.2.2.2.1 hne⟩
  have hRv_tail_fst : Q_v ≠ [] → ∀ d ∈ R_v.tail ++ [e.symm], d.fst ∈ Y_v := by
    intro hne d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hj' : j < Q_v.length - 1 := by simpa [R_v] using hj
      simp only [List.getElem_tail, R_v, List.getElem_map, List.getElem_reverse]
      change (Q_v[Q_v.length - 1 - (j + 1)]'(by omega)).snd ∈ Y_v
      have hch := hspec_v.2.2.1 (Q_v.length - 1 - (j + 1)) (by omega)
      rw [hch]
      have hlt : Q_v.length - 1 - (j + 1) + 1 < Q_v.length := by omega
      exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
        ⟨Q_v[Q_v.length - 1 - (j + 1) + 1]'hlt, List.getElem_mem hlt, rfl⟩
    · rw [List.mem_singleton.mp h2]
      have hpos := List.length_pos_of_ne_nil hne
      exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
        ⟨Q_v[0]'hpos, List.getElem_mem hpos, hspec_v.2.2.2.1 hne⟩
  -- Build `(newArcs₁, newBags₁)` for `P.tail` and `(newArcs₂, newBags₂)` for
  -- `(P.reverse.map symm).tail`.
  let newArcs₁ : List (List T.Dart) :=
    (if Y_u.Nonempty then [R_u.tail ++ [e]] else []) ++ (if Y_v.Nonempty then [Q_v] else [])
  let newBags₁ : List (Finset V) := optBagList Y_u ++ optBagList Y_v
  let newArcs₂ : List (List T.Dart) :=
    (if Y_v.Nonempty then [R_v.tail ++ [e.symm]] else []) ++ (if Y_u.Nonempty then [Q_u] else [])
  let newBags₂ : List (Finset V) := optBagList Y_v ++ optBagList Y_u
  have hQrev_eq : P.reverse.map Dart.symm = R_v ++ [e.symm] ++ Q_u := by
    simp only [P, R_u, R_v, List.reverse_append, List.map_append, List.reverse_singleton,
      List.map_singleton, List.map_reverse, List.reverse_reverse, List.map_map,
      Function.comp_def, Dart.symm_symm, List.map_id', List.append_assoc]
  have hflat₁ : newArcs₁.flatten = P.tail := by
    simp only [newArcs₁, P]
    by_cases hu : Y_u.Nonempty <;> by_cases hv : Y_v.Nonempty
    · have hRu_ne : R_u ≠ [] := by simp [R_u, hYu_ne_iff.mp hu]
      simp only [hu, hv, ↓reduceIte, List.flatten_append, List.flatten_singleton, List.append_assoc]
      cases hR : R_u with
      | nil => exact (hRu_ne hR).elim
      | cons r rs => simp
    · have hRu_ne : R_u ≠ [] := by simp [R_u, hYu_ne_iff.mp hu]
      have hQv0 : Q_v = [] := by by_contra h; exact hv (hYv_ne_iff.mpr h)
      simp only [hu, hv, ↓reduceIte, hQv0, List.append_nil, List.flatten_singleton]
      cases hR : R_u with
      | nil => exact (hRu_ne hR).elim
      | cons r rs => simp
    · have hQu0 : Q_u = [] := by by_contra h; exact hu (hYu_ne_iff.mpr h)
      have hRu0 : R_u = [] := by simp [R_u, hQu0]
      simp [hu, hv, hRu0]
    · have hQu0 : Q_u = [] := by by_contra h; exact hu (hYu_ne_iff.mpr h)
      have hQv0 : Q_v = [] := by by_contra h; exact hv (hYv_ne_iff.mpr h)
      have hRu0 : R_u = [] := by simp [R_u, hQu0]
      simp [hu, hv, hRu0, hQv0]
  have hflat₂ : newArcs₂.flatten = (P.reverse.map Dart.symm).tail := by
    rw [hQrev_eq]
    simp only [newArcs₂]
    by_cases hv : Y_v.Nonempty <;> by_cases hu : Y_u.Nonempty
    · have hRv_ne : R_v ≠ [] := by simp [R_v, hYv_ne_iff.mp hv]
      simp only [hu, hv, ↓reduceIte, List.flatten_append, List.flatten_singleton, List.append_assoc]
      cases hR : R_v with
      | nil => exact (hRv_ne hR).elim
      | cons r rs => simp
    · have hRv_ne : R_v ≠ [] := by simp [R_v, hYv_ne_iff.mp hv]
      have hQu0 : Q_u = [] := by by_contra h; exact hu (hYu_ne_iff.mpr h)
      simp only [hu, hv, ↓reduceIte, hQu0, List.append_nil, List.flatten_singleton]
      cases hR : R_v with
      | nil => exact (hRv_ne hR).elim
      | cons r rs => simp
    · have hQv0 : Q_v = [] := by by_contra h; exact hv (hYv_ne_iff.mpr h)
      have hRv0 : R_v = [] := by simp [R_v, hQv0]
      simp [hu, hv, hRv0]
    · have hQu0 : Q_u = [] := by by_contra h; exact hu (hYu_ne_iff.mpr h)
      have hQv0 : Q_v = [] := by by_contra h; exact hv (hYv_ne_iff.mpr h)
      have hRv0 : R_v = [] := by simp [R_v, hQv0]
      simp [hu, hv, hRv0, hQu0]
  have hnew₁_len : newArcs₁.length = newBags₁.length := by
    simp only [newArcs₁, newBags₁, optBagList]; split_ifs <;> simp
  have hnew₂_len : newArcs₂.length = newBags₂.length := by
    simp only [newArcs₂, newBags₂, optBagList]; split_ifs <;> simp
  have hPend : P.length - 1 < P.length := by omega
  obtain ⟨AD₁, AD₂, hAD₁_bags, hAD₂_bags⟩ := AD.split_distinct_bags hSP hdisjF hunionF hdisjB
    hunionB hbdy₁ hbdy₂ hiv0 hiv (by rw [hP_start hPpos]; exact hu_bag)
    (by rw [hP_end hPend]; exact hv_bag)
    newArcs₁ newBags₁ hnew₁_len
    (by
      intro a ha
      simp only [newArcs₁] at ha
      by_cases hu : Y_u.Nonempty <;> by_cases hv : Y_v.Nonempty
      · simp only [hu, hv, ↓reduceIte, List.mem_append, List.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp
        · exact hYv_ne_iff.mp hv
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.mem_singleton] at ha
        subst ha; simp
      · simp only [hu, hv, ↓reduceIte, List.nil_append, List.mem_singleton] at ha
        subst ha; exact hYv_ne_iff.mp hv
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.not_mem_nil] at ha)
    hflat₁
    (by
      simp only [newBags₁, optBagList]
      by_cases hu : Y_u.Nonempty <;> by_cases hv : Y_v.Nonempty
      · have hne : Y_u ≠ Y_v := fun h ↦ by
          obtain ⟨x, hx⟩ := hu; exact Finset.disjoint_left.mp hdisj_uv hx (h ▸ hx)
        simp [hu, hv, hne]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv])
    (by
      simp only [newBags₁, optBagList]
      by_cases hu : Y_u.Nonempty <;> by_cases hv : Y_v.Nonempty <;> simp [hu, hv, hdisj_uv])
    (by
      intro B hB
      simp only [newBags₁, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact hu
      · exact hv)
    (by
      intro B hB B' hB'
      simp only [newBags₁, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hYu_disj_old B' hB'
      · exact hYv_disj_old B' hB')
    (by
      intro B hB v hv
      simp only [newBags₁, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hYu_not_int v hv).1
      · exact (hYv_not_int v hv).1)
    (by
      intro i hi d hd
      simp only [newArcs₁, newBags₁, optBagList] at hi hd ⊢
      by_cases hu : Y_u.Nonempty <;> by_cases hv : Y_v.Nonempty
      · simp only [hu, hv, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil] at hi hd ⊢
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [List.getElem_cons_zero] at hd ⊢
          exact hRu_tail_fst (hYu_ne_iff.mp hu) d hd
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hd ⊢
          exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr ⟨d, hd, rfl⟩
      · simp only [hu, hv, ↓reduceIte, List.append_nil,
          List.length_singleton] at hi hd ⊢
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_cons_zero] at hd ⊢
        exact hRu_tail_fst (hYu_ne_iff.mp hu) d hd
      · simp only [hu, hv, ↓reduceIte, List.nil_append,
          List.length_singleton] at hi hd ⊢
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_cons_zero] at hd ⊢
        exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr ⟨d, hd, rfl⟩
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.length_nil] at hi; omega)
    newArcs₂ newBags₂ hnew₂_len
    (by
      intro a ha
      simp only [newArcs₂] at ha
      by_cases hv : Y_v.Nonempty <;> by_cases hu : Y_u.Nonempty
      · simp only [hu, hv, ↓reduceIte, List.mem_append, List.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp
        · exact hYu_ne_iff.mp hu
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.mem_singleton] at ha
        subst ha; simp
      · simp only [hu, hv, ↓reduceIte, List.nil_append, List.mem_singleton] at ha
        subst ha; exact hYu_ne_iff.mp hu
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.not_mem_nil] at ha)
    hflat₂
    (by
      simp only [newBags₂, optBagList]
      by_cases hv : Y_v.Nonempty <;> by_cases hu : Y_u.Nonempty
      · have hne : Y_v ≠ Y_u := fun h ↦ by
          obtain ⟨x, hx⟩ := hu; exact Finset.disjoint_left.mp hdisj_uv hx (h.symm ▸ hx)
        simp [hu, hv, hne]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv])
    (by
      simp only [newBags₂, optBagList]
      by_cases hv : Y_v.Nonempty <;> by_cases hu : Y_u.Nonempty <;> simp [hu, hv, hdisj_uv.symm])
    (by
      intro B hB
      simp only [newBags₂, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨hv, rfl⟩ | ⟨hu, rfl⟩
      · exact hv
      · exact hu)
    (by
      intro B hB B' hB'
      simp only [newBags₂, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hYv_disj_old B' hB'
      · exact hYu_disj_old B' hB')
    (by
      intro B hB v hv
      simp only [newBags₂, List.mem_append, mem_optBagList_iff] at hB
      rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hYv_not_int v hv).2
      · exact (hYu_not_int v hv).2)
    (by
      intro i hi d hd
      simp only [newArcs₂, newBags₂, optBagList] at hi hd ⊢
      by_cases hv : Y_v.Nonempty <;> by_cases hu : Y_u.Nonempty
      · simp only [hu, hv, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil] at hi hd ⊢
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [List.getElem_cons_zero] at hd ⊢
          exact hRv_tail_fst (hYv_ne_iff.mp hv) d hd
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hd ⊢
          exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr ⟨d, hd, rfl⟩
      · simp only [hu, hv, ↓reduceIte, List.append_nil,
          List.length_singleton] at hi hd ⊢
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_cons_zero] at hd ⊢
        exact hRv_tail_fst (hYv_ne_iff.mp hv) d hd
      · simp only [hu, hv, ↓reduceIte, List.nil_append,
          List.length_singleton] at hi hd ⊢
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_cons_zero] at hd ⊢
        exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr ⟨d, hd, rfl⟩
      · simp only [hu, hv, ↓reduceIte, List.append_nil, List.length_nil] at hi; omega)
  have heP : e ∈ P := by simp [P]
  refine ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂,
    (hbdy₁ e).mpr (Or.inr heP),
    (hbdy₂ e.symm).mpr (Or.inr (by simp)),
    (hfacesP e heP).1, (hfacesP e heP).2,
    fun d hd ↦ by
      rcases (hbdy₁ d).mp hd with hB₁ | hdP
      · exact Or.inl ((hunionB d).mp (Or.inl hB₁))
      · exact Or.inr hdP,
    by simpa [newBags₁, List.append_assoc] using hAD₁_bags,
    by simpa [newBags₂, List.append_assoc] using hAD₂_bags,
    hint₁, hint₂, hdisj_int, fun v hv ↦ ?_, hYu_not_int, hYv_not_int⟩
  rcases hpart v hv with h1 | h2 | ⟨i, hi0, hi, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rcases hP_int i hi0 hi with h3 | h4
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- **Single-Bag Vertical-Path Split**: when `AD.arcs.length = 1` (`AD.bags = [B₀]`) and an
interior dart `e` connects `e.fst ∈ bdyVerts M D.faces` to `e.snd ∈ intVerts M D.faces` with
`e.fst ≠ hitBdy e.snd`, splitting along `[e] ++ vPathToBdy e.snd` yields two strictly smaller
disks `D₁, D₂` each equipped with a 2-bag decomposition `[B₀, Y]` where `Y = vPathIntVerts e.snd`.
-/
theorem ArcDecomp.split_single_bag_vPath {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (hconn : T.Connected) (root : V) {D : Disk M} (hroot : root ∉ intVerts M D.faces)
    (AD : ArcDecomp D) (hm1 : AD.arcs.length = 1) {e : T.Dart} (he : e ∈ intDarts M D.faces)
    (hu_bdy : e.fst ∈ bdyVerts M D.faces) (hv_int : e.snd ∈ intVerts M D.faces)
    (hne_hit : e.fst ≠ hitBdy hconn root D hroot e.snd) :
    let Y := vPathIntVerts hconn root D hroot e.snd
    ∃ (D₁ D₂ : Disk M) (AD₁ : ArcDecomp D₁) (AD₂ : ArcDecomp D₂),
      _root_.Disjoint D₁.faces D₂.faces ∧
      (∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces) ∧
      D₁.faces.card < D.faces.card ∧
      D₂.faces.card < D.faces.card ∧
      Y.Nonempty ∧
      (∀ v ∈ Y, v ∈ intVerts M D.faces) ∧
      AD₁.bags = [AD.bags[0]'(AD.len_eq ▸ AD.size_pos), Y] ∧
      AD₂.bags = [AD.bags[0]'(AD.len_eq ▸ AD.size_pos), Y] ∧
      intVerts M D₁.faces ⊆ intVerts M D.faces ∧
      intVerts M D₂.faces ⊆ intVerts M D.faces ∧
      _root_.Disjoint (intVerts M D₁.faces) (intVerts M D₂.faces) ∧
      (∀ v ∈ intVerts M D.faces, v ∈ intVerts M D₁.faces ∨ v ∈ intVerts M D₂.faces ∨ v ∈ Y) ∧
      (∀ v ∈ Y, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces) := by
  classical
  have hu_not_int : e.fst ∉ intVerts M D.faces :=
    fun h ↦ ((mem_intVerts_iff M D.faces _).mp h).2 hu_bdy
  have hhit_u : hitBdy hconn root D hroot e.fst = e.fst :=
    hitBdy_of_not_int hconn root D hroot hu_not_int
  have hQu_nil : vPathToBdy hconn root D hroot e.fst = [] :=
    vPathToBdy_of_not_int hconn root D hroot hu_not_int
  have hYu_empty : vPathIntVerts hconn root D hroot e.fst = ∅ :=
    vPathIntVerts_eq_empty_of_not_int hconn root D hroot hu_not_int
  set Q_v := vPathToBdy hconn root D hroot e.snd with hQv_def
  set R_v := Q_v.reverse.map Dart.symm
  set Y := vPathIntVerts hconn root D hroot e.snd
  set P := [e] ++ Q_v
  have hjoin := isSplitPath_join_vPaths hconn root D hroot he (by rwa [hhit_u])
  simp only [hQu_nil, List.reverse_nil, List.map_nil, List.nil_append, ← hQv_def, hhit_u,
    hYu_empty, Finset.notMem_empty, false_or] at hjoin
  obtain ⟨hSP, hP_start, hP_end, hP_int⟩ := hjoin
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hSP.ne_nil
  have hY_ne : Y.Nonempty := ⟨e.snd, self_mem_vPathIntVerts_of_int hconn root D hroot hv_int⟩
  have hQv_ne : Q_v ≠ [] := by
    intro h0
    obtain ⟨d, hd, _⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.snd e.snd).mp
      (self_mem_vPathIntVerts_of_int hconn root D hroot hv_int)
    rw [← hQv_def, h0] at hd; simp at hd
  have hRv_ne : R_v ≠ [] := by simp [R_v, hQv_ne]
  have hRv_pos : 0 < R_v.length := List.length_pos_of_ne_nil hRv_ne
  have hspec_v := vPathToBdy_spec hconn root D hroot e.snd
  simp only [← hQv_def] at hspec_v
  set a₀ := AD.arcs[0]'AD.size_pos
  set B₀ := AD.bags[0]'(AD.len_eq ▸ AD.size_pos)
  have hflat0 : AD.arcs.flatten = a₀ := by
    have h1 : AD.arcs = [a₀] := by
      have hlen := hm1
      cases h : AD.arcs with
      | nil => exact (AD.arcs_ne_nil h).elim
      | cons x xs =>
        rw [h] at hlen
        have hxs : xs = [] := by simpa using hlen
        subst hxs; simp [a₀, h]
    rw [h1]; simp
  have hPend : P.length - 1 < P.length := by omega
  have hv_bdy : hitBdy hconn root D hroot e.snd ∈ bdyVerts M D.faces :=
    (hP_end hPend) ▸ hSP.end_bdy
  have hmem_B0 : ∀ x ∈ bdyVerts M D.faces, x ∈ B₀ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := AD.exists_bag_of_mem_bdyVerts hx
    have hi0 : i = 0 := by omega
    subst hi0; exact hxi
  obtain ⟨pu, hpu, hpu_eq⟩ := AD.exists_arc_idx_of_mem_bag AD.size_pos hu_bdy (hmem_B0 _ hu_bdy)
  obtain ⟨pv, hpv, hpv_eq⟩ := AD.exists_arc_idx_of_mem_bag AD.size_pos hv_bdy (hmem_B0 _ hv_bdy)
  have hpu' : pu < a₀.length := hpu
  have hpv' : pv < a₀.length := hpv
  have hpu_ne : pu ≠ pv := fun h ↦ hne_hit (hpu_eq.symm.trans (h ▸ hpv_eq))
  -- Split the single boundary cycle `a₀` into arcs `S_uv` (from `e.fst` to `hitBdy e.snd`)
  -- and `S_vu` (from `hitBdy e.snd` to `e.fst`).
  have hsplit_a0 : ∃ (S_uv S_vu : List T.Dart), S_uv ≠ [] ∧ S_vu ≠ [] ∧
      IsBdyCycle D (S_uv ++ S_vu) ∧
      (∀ d ∈ S_uv, d ∈ a₀) ∧ (∀ d ∈ S_vu, d ∈ a₀) ∧
      ∀ (h1 : 0 < S_uv.length) (h2 : 0 < S_vu.length),
        (S_uv[0]'h1).fst = e.fst ∧ (S_vu[0]'h2).fst = hitBdy hconn root D hroot e.snd := by
    rcases lt_or_gt_of_ne hpu_ne with hlt | hgt
    · set pre := a₀.take pu
      set mid := (a₀.drop pu).take (pv - pu)
      set suf := a₀.drop pv
      have hmid_ne : mid ≠ [] := by
        intro h; have := congrArg List.length h; simp [mid] at this; omega
      have hsuf_ne : suf ≠ [] := by
        intro h; have := congrArg List.length h; simp [suf] at this; omega
      have ha0_eq : pre ++ (mid ++ suf) = a₀ := by
        have h1 : a₀.drop pu = mid ++ suf := by
          conv_lhs => rw [← List.take_append_drop (pv - pu) (a₀.drop pu)]
          rw [List.drop_drop, show pu + (pv - pu) = pv by omega]
        rw [← h1, List.take_append_drop]
      have hrot : IsBdyCycle D (mid ++ (suf ++ pre)) := by
        have h1 := IsBdyCycle.rotate_append ((hflat0.trans ha0_eq.symm).symm ▸ AD.bdy_cycle)
        simpa [List.append_assoc] using h1
      refine ⟨mid, suf ++ pre, hmid_ne,
        fun h ↦ hsuf_ne (List.append_eq_nil_iff.mp h).1, hrot,
        fun d hd ↦ List.mem_of_mem_drop (List.mem_of_mem_take hd),
        fun d hd ↦ by
          rcases List.mem_append.mp hd with h1 | h2
          · exact List.mem_of_mem_drop h1
          · exact List.mem_of_mem_take h2,
        fun h1 h2 ↦ ⟨?_, ?_⟩⟩
      · simp only [mid, List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hpu_eq
      · rw [List.getElem_append_left (List.length_pos_of_ne_nil hsuf_ne)]
        simp only [suf, List.getElem_drop, Nat.add_zero]; exact hpv_eq
    · set pre := a₀.take pv
      set mid := (a₀.drop pv).take (pu - pv)
      set suf := a₀.drop pu
      have hmid_ne : mid ≠ [] := by
        intro h; have := congrArg List.length h; simp [mid] at this; omega
      have hsuf_ne : suf ≠ [] := by
        intro h; have := congrArg List.length h; simp [suf] at this; omega
      have ha0_eq : (pre ++ mid) ++ suf = a₀ := by
        have h1 : a₀.drop pv = mid ++ suf := by
          conv_lhs => rw [← List.take_append_drop (pu - pv) (a₀.drop pv)]
          rw [List.drop_drop, show pv + (pu - pv) = pu by omega]
        rw [List.append_assoc, ← h1, List.take_append_drop]
      have hrot : IsBdyCycle D ((suf ++ pre) ++ mid) := by
        have h1 := IsBdyCycle.rotate_append ((hflat0.trans ha0_eq.symm).symm ▸ AD.bdy_cycle)
        simpa [List.append_assoc] using h1
      refine ⟨suf ++ pre, mid, fun h ↦ hsuf_ne (List.append_eq_nil_iff.mp h).1,
        hmid_ne, hrot,
        fun d hd ↦ by
          rcases List.mem_append.mp hd with h1 | h2
          · exact List.mem_of_mem_drop h1
          · exact List.mem_of_mem_take h2,
        fun d hd ↦ List.mem_of_mem_drop (List.mem_of_mem_take hd),
        fun h1 h2 ↦ ⟨?_, ?_⟩⟩
      · rw [List.getElem_append_left (List.length_pos_of_ne_nil hsuf_ne)]
        simp only [suf, List.getElem_drop, Nat.add_zero]; exact hpu_eq
      · simp only [mid, List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hpv_eq
  obtain ⟨S_uv, S_vu, huv_ne, hvu_ne, hrot, hsub_uv, hsub_vu, hfst⟩ := hsplit_a0
  obtain ⟨huv_fst, hvu_fst⟩ :=
    hfst (List.length_pos_of_ne_nil huv_ne) (List.length_pos_of_ne_nil hvu_ne)
  obtain ⟨D₁, D₂, B₁, B₂, hdisjF, hunionF, hc₁, hc₂, hdisjB, hunionB, hbdy₁, hbdy₂, _⟩ :=
    Disk.splitAlongPath h2 D hSP
  obtain ⟨_, _, hcyc₁, hcyc₂⟩ := bdyCycle_split_sides hSP hdisjB hunionB hbdy₁ hbdy₂ hrot
    huv_ne hvu_ne (by rw [hP_start hPpos]; exact huv_fst) (by rw [hP_end hPend]; exact hvu_fst)
  obtain ⟨hint₁, hint₂, hdisj_int, hpart, hint_not⟩ :=
    splitAlongPath_intVerts_partition hSP hdisjF hunionF hunionB hbdy₁ hbdy₂
  have hY_in_P : ∀ v ∈ Y, ∃ (i : ℕ) (_ : 0 < i) (hi : i < P.length), P[i].fst = v := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot e.snd v).mp hv
    rw [← hQv_def] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    refine ⟨1 + j, by omega, by simp [P]; omega, ?_⟩
    simp only [P]; rw [List.getElem_append_right (by simp)]; simp
  have hY_not_int : ∀ v ∈ Y, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces := by
    intro v hv; obtain ⟨i, hi0, hi, rfl⟩ := hY_in_P v hv; exact hint_not i hi0 hi
  have hY_sub_int : ∀ v ∈ Y, v ∈ intVerts M D.faces := fun v hv ↦
    (vPathIntVerts_subset_intVerts hconn root D hroot e.snd v hv).1
  have hB0_disj_Y : _root_.Disjoint B₀ Y := by
    rw [Finset.disjoint_left]; intro x hxB hxY
    exact AD.bags_disj_int B₀ (List.getElem_mem _) x hxB (hY_sub_int x hxY)
  have hB0_ne_Y : B₀ ≠ Y := fun h ↦ by
    obtain ⟨x, hx⟩ := hY_ne; exact Finset.disjoint_left.mp hB0_disj_Y (h ▸ hx) hx
  have hRv_tail_fst : ∀ d ∈ R_v.tail ++ [e.symm], d.fst ∈ Y := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hj' : j < Q_v.length - 1 := by simpa [R_v] using hj
      simp only [List.getElem_tail, R_v, List.getElem_map, List.getElem_reverse]
      change (Q_v[Q_v.length - 1 - (j + 1)]'(by omega)).snd ∈ Y
      have hch := hspec_v.2.2.1 (Q_v.length - 1 - (j + 1)) (by omega)
      rw [hch]
      have hlt : Q_v.length - 1 - (j + 1) + 1 < Q_v.length := by omega
      exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
        ⟨Q_v[Q_v.length - 1 - (j + 1) + 1]'hlt, List.getElem_mem hlt, rfl⟩
    · rw [List.mem_singleton.mp h2]
      have hpos := List.length_pos_of_ne_nil hQv_ne
      exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
        ⟨Q_v[0]'hpos, List.getElem_mem hpos, hspec_v.2.2.2.1 hQv_ne⟩
  have hQrev_eq : P.reverse.map Dart.symm = R_v ++ [e.symm] := by
    simp only [P, R_v, List.reverse_append, List.map_append, List.reverse_singleton,
      List.map_singleton, List.map_reverse]
  have hRv_cons : R_v = (R_v[0]'hRv_pos) :: R_v.tail := by
    conv_lhs => rw [← List.cons_head_tail hRv_ne]
    simp [List.head_eq_getElem_zero]
  let AD₁ : ArcDecomp D₁ :=
    { arcs := [S_vu ++ [e], Q_v]
      bags := [B₀, Y]
      len_eq := rfl
      arcs_ne_nil := by simp
      each_ne_nil := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · simp
        · exact hQv_ne
      bdy_cycle := by simpa [P, List.append_assoc] using hcyc₁
      bags_nodup := by simp [hB0_ne_Y]
      bags_disj := by simp [hB0_disj_Y]
      bags_nonempty := by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact AD.bags_nonempty _ (List.getElem_mem _)
        · exact hY_ne
      bags_disj_int := by
        intro B hB v hv hint
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact AD.bags_disj_int _ (List.getElem_mem _) v hv (hint₁ hint)
        · exact (hY_not_int v hv).1 hint
      arc_fst_mem := by
        intro i hi d hd
        have hi2 : i < 2 := by simpa using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hd ⊢
          rcases hd with h1 | rfl
          · exact AD.arc_fst_mem 0 AD.size_pos d (hsub_vu d h1)
          · exact hmem_B0 _ hu_bdy
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hd ⊢
          exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr ⟨d, hd, rfl⟩ }
  let AD₂ : ArcDecomp D₂ :=
    { arcs := [S_uv ++ [R_v[0]'hRv_pos], R_v.tail ++ [e.symm]]
      bags := [B₀, Y]
      len_eq := rfl
      arcs_ne_nil := by simp
      each_ne_nil := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp
      bdy_cycle := by
        have hfl : ([S_uv ++ [R_v[0]'hRv_pos], R_v.tail ++ [e.symm]]).flatten =
            S_uv ++ P.reverse.map Dart.symm := by
          rw [hQrev_eq]
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          congr 1
          rw [← List.append_assoc]
          congr 1
          simpa [List.cons_append] using hRv_cons.symm
        exact hfl.symm ▸ hcyc₂
      bags_nodup := by simp [hB0_ne_Y]
      bags_disj := by simp [hB0_disj_Y]
      bags_nonempty := by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact AD.bags_nonempty _ (List.getElem_mem _)
        · exact hY_ne
      bags_disj_int := by
        intro B hB v hv hint
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact AD.bags_disj_int _ (List.getElem_mem _) v hv (hint₂ hint)
        · exact (hY_not_int v hv).2 hint
      arc_fst_mem := by
        intro i hi d hd
        have hi2 : i < 2 := by simpa using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hd ⊢
          rcases hd with h1 | rfl
          · exact AD.arc_fst_mem 0 AD.size_pos d (hsub_uv d h1)
          · have hrf : (R_v[0]'hRv_pos).fst = hitBdy hconn root D hroot e.snd := by
              simp only [R_v, List.getElem_map, List.getElem_reverse]
              exact hspec_v.2.2.2.2.1 hQv_ne
            rw [hrf]; exact hmem_B0 _ hv_bdy
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hd ⊢
          exact hRv_tail_fst d hd }
  refine ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂, hY_ne, hY_sub_int, rfl, rfl,
    hint₁, hint₂, hdisj_int, fun v hv ↦ ?_, hY_not_int⟩
  rcases hpart v hv with h1 | h2 | ⟨i, hi0, hi, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (hP_int i hi0 hi))

end VerticalPathSplit

/-! ### 3. Oriented Sperner Lemmas for `m = 3, 4, 5` -/

section OrientedSperner

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Every boundary dart of an `ArcDecomp` either stays within the same arc color or advances by
`+1 (mod m)`. Consequently, any dart in `dartsOf M D.faces` whose endpoints have non-consecutive
boundary colors lies in `intDarts M D.faces`. -/
theorem ArcDecomp.bdyDart_color_step {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    {d : T.Dart} (hd : d ∈ bdyDarts M D.faces) :
    (AD.bdyColor d.snd).val = (AD.bdyColor d.fst).val ∨
    (AD.bdyColor d.snd).val = ((AD.bdyColor d.fst).val + 1) % AD.arcs.length := by
  set L := AD.arcs.flatten
  have hL_ch : ∀ (t : ℕ) (ht : t < L.length),
      L[t].snd = (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst := AD.bdy_cycle.2.2.2
  obtain ⟨a, ha, hda⟩ := List.mem_flatten.mp ((AD.bdy_cycle.2.2.1 d).mpr hd)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hfst : (AD.bdyColor d.fst).val = i := congrArg Fin.val (AD.bdyColor_fst_of_mem_arc hi hda)
  rw [hfst]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hda
  set off := (AD.arcs.take i).flatten.length
  have hsplit : AD.arcs = AD.arcs.take i ++ AD.arcs[i] :: AD.arcs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i AD.arcs]
    rw [List.drop_eq_getElem_cons hi]
  have hL_split : L = (AD.arcs.take i).flatten ++ AD.arcs[i] ++
      (AD.arcs.drop (i + 1)).flatten := by
    calc L = (AD.arcs.take i ++ AD.arcs[i] :: AD.arcs.drop (i + 1)).flatten := by
          exact congrArg List.flatten hsplit
      _ = (AD.arcs.take i).flatten ++ AD.arcs[i] ++ (AD.arcs.drop (i + 1)).flatten := by
          simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  have hoff_le : off + AD.arcs[i].length ≤ L.length := by rw [hL_split]; simp [off]
  have hL_get : ∀ (k : ℕ) (hk : k < AD.arcs[i].length), L[off + k]'(by omega) = AD.arcs[i][k] := by
    intro k hk; simp only [hL_split, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [off]; omega)]
    simp [off]
  have hch := hL_ch (off + j) (by omega)
  rw [hL_get j hj] at hch
  rw [hch]
  by_cases hj1 : j + 1 < AD.arcs[i].length
  · left
    have hm : (off + j + 1) % L.length = off + (j + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, hL_get (j + 1) hj1]
    exact congrArg Fin.val (AD.bdyColor_fst_of_mem_arc hi (List.getElem_mem hj1))
  · right
    have hjlast : j + 1 = AD.arcs[i].length := by omega
    by_cases hi1 : i + 1 < AD.arcs.length
    · have hnxt_pos : 0 < AD.arcs[i + 1].length :=
        List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem hi1))
      have hdrop : AD.arcs.drop (i + 1) = AD.arcs[i + 1] :: AD.arcs.drop (i + 2) :=
        List.drop_eq_getElem_cons hi1
      have hlt : off + AD.arcs[i].length < L.length := by
        rw [hL_split, hdrop]; simp only [List.length_append, List.flatten_cons, off]; omega
      have hm : (off + j + 1) % L.length = off + AD.arcs[i].length := by
        rw [show off + j + 1 = off + AD.arcs[i].length by omega, Nat.mod_eq_of_lt hlt]
      simp only [hm]
      have hget : L[off + AD.arcs[i].length]'hlt = AD.arcs[i + 1][0]'hnxt_pos := by
        simp only [hL_split, hdrop, List.flatten_cons, List.append_assoc]
        rw [List.getElem_append_right (by simp [off]),
          List.getElem_append_right (by simp [off]),
          List.getElem_append_left (by simp [off]; omega)]
        simp [off]
      rw [hget, Nat.mod_eq_of_lt hi1]
      exact congrArg Fin.val (AD.bdyColor_fst_of_mem_arc hi1 (List.getElem_mem hnxt_pos))
    · have hilast : i + 1 = AD.arcs.length := by omega
      have hdrop : AD.arcs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hlen_eq : off + AD.arcs[i].length = L.length := by rw [hL_split, hdrop]; simp [off]
      have hm : (off + j + 1) % L.length = 0 := by
        rw [show off + j + 1 = L.length by omega, Nat.mod_self]
      simp only [hm]
      have h0_pos : 0 < (AD.arcs[0]'AD.size_pos).length :=
        List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem AD.size_pos))
      have hL0 : L = (AD.arcs[0]'AD.size_pos) ++ AD.arcs.tail.flatten := by
        simp only [L]; conv_lhs => rw [← List.cons_head_tail AD.arcs_ne_nil]
        simp [List.head_eq_getElem_zero]; rfl
      have hget0 : L[0]'(by omega) = (AD.arcs[0]'AD.size_pos)[0]'h0_pos := by
        simp only [hL0]; rw [List.getElem_append_left h0_pos]
      rw [hget0, hilast, Nat.mod_self]
      exact congrArg Fin.val (AD.bdyColor_fst_of_mem_arc AD.size_pos (List.getElem_mem h0_pos))

/-- If `faceOf M d ∈ D.faces` and the landing colors of `d.fst, d.snd` are neither equal nor
consecutively advancing (`c(snd) ≠ c(fst)` and `c(snd) ≠ (c(fst) + 1) % m`), then
`d ∈ intDarts M D.faces`. -/
theorem ArcDecomp.mem_intDarts_of_nonconsec_bdyColor {M : PlanarMap T} (hconn : T.Connected)
    (root : V) {D : Disk M} (hroot : root ∉ intVerts M D.faces) (AD : ArcDecomp D)
    {d : T.Dart} (hd : faceOf M d ∈ D.faces)
    (hne0 : (AD.bdyColor (hitBdy hconn root D hroot d.snd)).val ≠
      (AD.bdyColor (hitBdy hconn root D hroot d.fst)).val)
    (hne1 : (AD.bdyColor (hitBdy hconn root D hroot d.snd)).val ≠
      ((AD.bdyColor (hitBdy hconn root D hroot d.fst)).val + 1) % AD.arcs.length) :
    d ∈ intDarts M D.faces := by
  by_contra hni
  have hdb : d ∈ bdyDarts M D.faces := by
    rw [mem_bdyDarts_iff]; refine ⟨hd, fun hs ↦ hni ((mem_intDarts_iff M D.faces d).mpr ⟨hd, hs⟩)⟩
  have hf_not : d.fst ∉ intVerts M D.faces := fun h ↦
    ((mem_intVerts_iff M D.faces _).mp h).2 ((mem_bdyVerts_iff M D.faces _).mpr ⟨d, hdb, rfl⟩)
  have hs_not : d.snd ∉ intVerts M D.faces := by
    intro h
    have hint := mem_intDarts_of_fst_intVerts (d := d.symm) h
    exact hni (intDarts_symm hint)
  rw [hitBdy_of_not_int hconn root D hroot hf_not,
    hitBdy_of_not_int hconn root D hroot hs_not] at hne0 hne1
  rcases AD.bdyDart_color_step hdb with h0 | h1
  · exact hne0 h0
  · exact hne1 h1

private def f3 (a b : Fin 3) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private theorem f3_symm (a b : Fin 3) : f3 b a = -f3 a b := by
  fin_cases a <;> fin_cases b <;> decide

private def proj4 (x : Fin 4) : Fin 3 :=
  if x = 0 then 0 else if x = 1 then 1 else 2

private def f4 (a b : Fin 4) : ℤ := f3 (proj4 a) (proj4 b)

private def d5 (a b : Fin 5) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1
  else if b = a + 2 then 2 else if a = b + 2 then -2 else 0

private theorem d5_symm (a b : Fin 5) : d5 b a = -d5 a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem sum_f3_cycle :
    (∑ i : Fin 3, f3 i ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) = 1 := by decide

private theorem sum_f4_cycle :
    (∑ i : Fin 4, f4 i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) = 1 := by decide

private theorem sum_d5_cycle :
    (∑ i : Fin 5, d5 i ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) = 5 := by decide

private lemma hitBdy_cast_color_bag {M : PlanarMap T} (hconn : T.Connected) (root : V)
    {D : Disk M} (hroot : root ∉ intVerts M D.faces) (AD : ArcDecomp D) {k : ℕ}
    (hm : AD.arcs.length = k) :
    ∀ (i : ℕ) (hi : i < k) (v : V), v ∈ bdyVerts M D.faces →
      v ∈ AD.bags[i]'(AD.len_eq ▸ hm.symm ▸ hi) →
      Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v)) = ⟨i, hi⟩ := by
  intro i hi v hvb hmem
  have hv_not : v ∉ intVerts M D.faces := fun h ↦ ((mem_intVerts_iff M D.faces v).mp h).2 hvb
  have hcol := AD.bdyColor_eq_of_mem_bag hvb (hm.symm ▸ hi) hmem
  apply Fin.ext
  simp only [Fin.val_cast, hitBdy_of_not_int hconn root D hroot hv_not]
  exact congrArg Fin.val hcol

private lemma exists_pos_face_color_triple {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (D : Disk M) {k : ℕ}
    (c : V → Fin k) (f : Fin k → Fin k → ℤ) (hsymm : ∀ a b, f b a = -f a b)
    (hbdy : (0 : ℤ) < ∑ d ∈ bdyDarts M D.faces, f (c d.fst) (c d.snd)) :
    ∃ d : T.Dart, faceOf M d ∈ D.faces ∧
      (0 : ℤ) < f (c d.fst) (c (M.facePerm d).fst) +
        (f (c (M.facePerm d).fst) (c ((M.facePerm ^ 2) d).fst) +
         f (c ((M.facePerm ^ 2) d).fst) (c d.fst)) := by
  classical
  let w : T.Dart → ℤ := fun d ↦ f (c d.fst) (c d.snd)
  have hw : ∀ d : T.Dart, w d.symm = -w d := fun d ↦ hsymm (c d.fst) (c d.snd)
  have hsum := (sum_dartsOf_eq_sum_bdyDarts D.faces w hw).symm.trans
    (sum_dartsOf_eq_sum_faces D.faces w)
  have hpos : (0 : ℤ) < ∑ fc ∈ D.faces, ∑ d ∈ faceDarts M fc, w d := by rw [← hsum]; exact hbdy
  have hex : ∃ fc ∈ D.faces, (0 : ℤ) < ∑ d ∈ faceDarts M fc, w d := by
    by_contra hall
    push Not at hall
    have hle : ∑ fc ∈ D.faces, ∑ d ∈ faceDarts M fc, w d ≤ 0 := Finset.sum_nonpos hall
    omega
  obtain ⟨fc, hfD, hfpos⟩ := hex
  induction fc using Quotient.inductionOn with | _ d =>
  rw [show Quotient.mk (SameCycle.setoid M.facePerm) d = faceOf M d from rfl] at hfD hfpos
  rw [faceDarts_eq_triple htri d] at hfpos
  obtain ⟨h01, h12, h02⟩ := face_darts_pairwise_ne h2 htri d
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
    Finset.sum_pair h12] at hfpos
  have hs0 : d.snd = (M.facePerm d).fst := (M.facePerm_fst d).symm
  have hs1 : (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : ((M.facePerm ^ 2) d).snd = d.fst := by
    have hper : M.facePerm ((M.facePerm ^ 2) d) = d := by
      change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
    rw [← M.facePerm_fst ((M.facePerm ^ 2) d), hper]
  exact ⟨d, hfD, by simpa only [w, hs0, hs1, hs2] using hfpos⟩

private lemma exists_rot_face_dart {M : PlanarMap T}
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) {D : Disk M} {α : Type*} (c : V → α)
    (P : α → α → α → Prop) {d : T.Dart} (hfD : faceOf M d ∈ D.faces)
    (hcyc : P (c d.fst) (c (M.facePerm d).fst) (c ((M.facePerm ^ 2) d).fst) ∨
      P (c (M.facePerm d).fst) (c ((M.facePerm ^ 2) d).fst) (c d.fst) ∨
      P (c ((M.facePerm ^ 2) d).fst) (c d.fst) (c (M.facePerm d).fst)) :
    ∃ d₀ : T.Dart, faceOf M d₀ ∈ D.faces ∧
      P (c d₀.fst) (c (M.facePerm d₀).fst) (c ((M.facePerm ^ 2) d₀).fst) := by
  have hfp1 : M.facePerm (M.facePerm d) = (M.facePerm ^ 2) d := by
    change (M.facePerm * M.facePerm) d = (M.facePerm ^ 2) d; rw [pow_two]
  have hfp2 : (M.facePerm ^ 2) (M.facePerm d) = d := by
    change (M.facePerm ^ 2 * M.facePerm) d = d; rw [← pow_succ, htri]
  have hfp3 : M.facePerm ((M.facePerm ^ 2) d) = d := by
    change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
  have hfp4 : (M.facePerm ^ 2) ((M.facePerm ^ 2) d) = M.facePerm d := by
    change (M.facePerm ^ 2 * M.facePerm ^ 2) d = M.facePerm d
    rw [← pow_add, show (2 : ℕ) + 2 = 1 + 3 by rfl, pow_add, Perm.mul_apply, htri, pow_one]
  rcases hcyc with h | h | h
  · exact ⟨d, hfD, h⟩
  · exact ⟨M.facePerm d, by rw [faceOf_facePerm]; exact hfD, by rwa [hfp1, hfp2]⟩
  · exact ⟨(M.facePerm ^ 2) d, by rw [faceOf_facePerm_pow]; exact hfD, by rwa [hfp3, hfp4]⟩

/-- **Positively Oriented 3-Color Sperner Lemma**: any 3-arc decomposition `AD` of a triangulated
disk `D` has a positively oriented rainbow face `(d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀)` with
landing colors `(0, 1, 2)`. -/
theorem exists_pos_rainbow_face_three {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V)
    {D : Disk M} (hroot : root ∉ intVerts M D.faces) (AD : ArcDecomp D)
    (hm : AD.arcs.length = 3) :
    let c : V → Fin 3 := fun v ↦
      Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
    ∃ d₀ : T.Dart, faceOf M d₀ ∈ D.faces ∧
      c d₀.fst = 0 ∧ c (M.facePerm d₀).fst = 1 ∧ c ((M.facePerm ^ 2) d₀).fst = 2 := by
  let c : V → Fin 3 := fun v ↦ Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
  have hbdy_sum : ∑ d ∈ bdyDarts M D.faces, f3 (c d.fst) (c d.snd) = 1 :=
    (AD.sum_bdyDarts_eq hm c (hitBdy_cast_color_bag hconn root hroot AD hm)
      f3 (fun i ↦ by fin_cases i <;> decide)).trans sum_f3_cycle
  obtain ⟨d, hfD, hval⟩ := exists_pos_face_color_triple h2 htri D c f3 f3_symm (by omega)
  have hcheck : ∀ (a b e : Fin 3), (0 : ℤ) < f3 a b + (f3 b e + f3 e a) →
      (a = 0 ∧ b = 1 ∧ e = 2) ∨ (b = 0 ∧ e = 1 ∧ a = 2) ∨ (e = 0 ∧ a = 1 ∧ b = 2) := by
    intro a b e; fin_cases a <;> fin_cases b <;> fin_cases e <;> decide
  exact exists_rot_face_dart htri c (fun a b e ↦ a = 0 ∧ b = 1 ∧ e = 2) hfD (hcheck _ _ _ hval)

/-- **4-Arc Opposite-Color Interior Dart Lemma**: any 4-arc decomposition `AD` of a triangulated
disk `D` has an interior dart `e ∈ intDarts M D.faces` whose endpoints land in opposite boundary
arcs `r` and `r + 2` (in `Fin 4`). -/
theorem exists_opp_intDart_four {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V)
    {D : Disk M} (hroot : root ∉ intVerts M D.faces) (AD : ArcDecomp D)
    (hm : AD.arcs.length = 4) :
    let c4 : V → Fin 4 := fun v ↦
      Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
    ∃ (r : Fin 4) (e : T.Dart), e ∈ intDarts M D.faces ∧
      c4 e.fst = r ∧ c4 e.snd = r + 2 := by
  let c4 : V → Fin 4 := fun v ↦ Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
  have hbdy_sum : ∑ d ∈ bdyDarts M D.faces, f4 (c4 d.fst) (c4 d.snd) = 1 :=
    (AD.sum_bdyDarts_eq hm c4 (hitBdy_cast_color_bag hconn root hroot AD hm)
      f4 (fun i ↦ by fin_cases i <;> decide)).trans sum_f4_cycle
  have hf4_symm : ∀ a b : Fin 4, f4 b a = -f4 a b := fun a b ↦ f3_symm (proj4 a) (proj4 b)
  obtain ⟨d, hfD, hval⟩ := exists_pos_face_color_triple h2 htri D c4 f4 hf4_symm (by omega)
  have hcheck4 : ∀ (a b e : Fin 4), (0 : ℤ) < f4 a b + (f4 b e + f4 e a) →
      b = a + 2 ∨ e = b + 2 ∨ a = e + 2 := by
    intro a b e; fin_cases a <;> fin_cases b <;> fin_cases e <;> decide
  obtain ⟨e, heD, he_opp⟩ := exists_rot_face_dart htri c4 (fun a b _ ↦ b = a + 2) hfD
    (hcheck4 _ _ _ hval)
  have hadd : c4 e.snd = c4 e.fst + 2 := by rwa [← M.facePerm_fst e]
  refine ⟨c4 e.fst, e, AD.mem_intDarts_of_nonconsec_bdyColor hconn root hroot heD ?_ ?_, rfl, hadd⟩
  · intro heq
    have hc : c4 e.snd = c4 e.fst := Fin.ext heq
    rw [hadd] at hc
    generalize c4 e.fst = x at hc; fin_cases x <;> contradiction
  · intro heq
    have h1 : (c4 e.snd).val = ((c4 e.fst).val + 1) % 4 := by simpa [c4, hm] using heq
    rw [hadd] at h1
    generalize c4 e.fst = x at h1; fin_cases x <;> contradiction

/-- **Positively Oriented 5-Color Pentagram Sperner Lemma**: any 5-arc decomposition `AD` of a
triangulated disk `D` has a positively oriented face `(d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀)`
with landing colors `(r, r + 1, r + 3)` for some `r : Fin 5`. -/
theorem exists_pos_nonconsec_rainbow_face_five {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V)
    {D : Disk M} (hroot : root ∉ intVerts M D.faces) (AD : ArcDecomp D)
    (hm : AD.arcs.length = 5) :
    let c : V → Fin 5 := fun v ↦
      Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
    ∃ (r : Fin 5) (d₀ : T.Dart), faceOf M d₀ ∈ D.faces ∧
      c d₀.fst = r ∧ c (M.facePerm d₀).fst = r + 1 ∧ c ((M.facePerm ^ 2) d₀).fst = r + 3 := by
  let c : V → Fin 5 := fun v ↦ Fin.cast hm (AD.bdyColor (hitBdy hconn root D hroot v))
  have hbdy_sum : ∑ d ∈ bdyDarts M D.faces, d5 (c d.fst) (c d.snd) = 5 :=
    (AD.sum_bdyDarts_eq hm c (hitBdy_cast_color_bag hconn root hroot AD hm)
      d5 (fun i ↦ by fin_cases i <;> decide)).trans sum_d5_cycle
  obtain ⟨d, hfD, hval⟩ := exists_pos_face_color_triple h2 htri D c d5 d5_symm (by omega)
  have hcheck : ∀ (a b e : Fin 5), (0 : ℤ) < d5 a b + (d5 b e + d5 e a) →
      ∃ r : Fin 5,
        (a = r ∧ b = r + 1 ∧ e = r + 3) ∨
        (b = r ∧ e = r + 1 ∧ a = r + 3) ∨
        (e = r ∧ a = r + 1 ∧ b = r + 3) := by
    intro a b e; fin_cases a <;> fin_cases b <;> fin_cases e <;> decide
  obtain ⟨r, hr⟩ := hcheck _ _ _ hval
  exact ⟨r, exists_rot_face_dart htri c (fun a b e ↦ a = r ∧ b = r + 1 ∧ e = r + 3) hfD hr⟩

end OrientedSperner

end PaperLib.ProductStructure
