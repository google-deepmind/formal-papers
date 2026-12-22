/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
Part 2 of the 5 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2e`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v
variable {α : Type u} {β : Type v}

/-- In a society `S' = (G', ofNodupList L hnd hne)`, any cross yields a reduced cross with
ordered indices `0 ≤ i₁ < i₂ < j₁ < j₂ < L.length`. -/
theorem exists_ordered_reduced_cross_of_ofNodupList {G' : Graph α β} {L : List α}
    (hnd : L.Nodup) (hne : L ≠ [])
    {S' : Society α β} (hG' : S'.G = G') (hΩ' : S'.Ω = CyclicPerm.ofNodupList L hnd hne)
    {Q₁ Q₂ : Graph α β} (hcross : S'.IsCross Q₁ Q₂) :
    ∃ P₁ P₂ : Graph α β, ∃ i₁ j₁ i₂ j₂ : ℕ,
      ∃ (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
        (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length),
        i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂ ∧
        Disjoint V(P₁) V(P₂) ∧
        IsGraphPathWithEnds G' P₁ (L[i₁]'hi₁) (L[j₁]'hj₁) ∧
        IsGraphPathWithEnds G' P₂ (L[i₂]'hi₂) (L[j₂]'hj₂) ∧
        V(P₁) ∩ {x | x ∈ L} = {L[i₁]'hi₁, L[j₁]'hj₁} ∧
        V(P₂) ∩ {x | x ∈ L} = {L[i₂]'hi₂, L[j₂]'hj₂} := by
  obtain ⟨P₁, P₂, s₁, t₁, s₂, t₂, hdisj, hP₁, hP₂, hP₁_bar, hP₂_bar, hc⟩ :=
    S'.exists_reduced_cross_of_isCross hcross
  rw [hG'] at hP₁ hP₂
  have hbar_eq : S'.Ω.bar = {x | x ∈ L} := by rw [hΩ', CyclicPerm.ofNodupList_bar]
  rw [hbar_eq] at hP₁_bar hP₂_bar
  have hs₁L : s₁ ∈ L := by
    have : s₁ ∈ V(P₁) ∩ {x | x ∈ L} := by rw [hP₁_bar]; simp
    exact this.2
  have ht₁L : t₁ ∈ L := by
    have : t₁ ∈ V(P₁) ∩ {x | x ∈ L} := by rw [hP₁_bar]; simp
    exact this.2
  have hs₂L : s₂ ∈ L := by
    have : s₂ ∈ V(P₂) ∩ {x | x ∈ L} := by rw [hP₂_bar]; simp
    exact this.2
  have ht₂L : t₂ ∈ L := by
    have : t₂ ∈ V(P₂) ∩ {x | x ∈ L} := by rw [hP₂_bar]; simp
    exact this.2
  obtain ⟨a₁, ha₁, rfl⟩ := List.mem_iff_getElem.mp hs₁L
  obtain ⟨b₁, hb₁, rfl⟩ := List.mem_iff_getElem.mp ht₁L
  obtain ⟨a₂, ha₂, rfl⟩ := List.mem_iff_getElem.mp hs₂L
  obtain ⟨b₂, hb₂, rfl⟩ := List.mem_iff_getElem.mp ht₂L
  have hab₁_ne : a₁ ≠ b₁ := fun h => by subst h; exact hc.ne_ends.1 rfl
  have hab₂_ne : a₂ ≠ b₂ := fun h => by subst h; exact hc.ne_ends.2 rfl
  -- First orient `P₁` so `i₁ < j₁`, and `P₂` so `i₂ < j₂`.
  have horient₁ : ∃ i₁ j₁ : ℕ, ∃ (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length),
      i₁ < j₁ ∧
      IsGraphPathWithEnds G' P₁ (L[i₁]'hi₁) (L[j₁]'hj₁) ∧
      V(P₁) ∩ {x | x ∈ L} = {L[i₁]'hi₁, L[j₁]'hj₁} ∧
      S'.Ω.Crosses (L[i₁]'hi₁) (L[j₁]'hj₁) (L[a₂]'ha₂) (L[b₂]'hb₂) := by
    rcases lt_or_gt_of_ne hab₁_ne with hlt | hgt
    · exact ⟨a₁, b₁, ha₁, hb₁, hlt, hP₁, hP₁_bar, hc⟩
    · exact ⟨b₁, a₁, hb₁, ha₁, hgt, hP₁.symm, by rw [pair_comm]; exact hP₁_bar, hc.swap_left⟩
  obtain ⟨i₁, j₁, hi₁, hj₁, hij₁, hP₁', hP₁_bar', hc'⟩ := horient₁
  have horient₂ : ∃ i₂ j₂ : ℕ, ∃ (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length),
      i₂ < j₂ ∧
      IsGraphPathWithEnds G' P₂ (L[i₂]'hi₂) (L[j₂]'hj₂) ∧
      V(P₂) ∩ {x | x ∈ L} = {L[i₂]'hi₂, L[j₂]'hj₂} ∧
      S'.Ω.Crosses (L[i₁]'hi₁) (L[j₁]'hj₁) (L[i₂]'hi₂) (L[j₂]'hj₂) := by
    rcases lt_or_gt_of_ne hab₂_ne with hlt | hgt
    · exact ⟨a₂, b₂, ha₂, hb₂, hlt, hP₂, hP₂_bar, hc'⟩
    · exact ⟨b₂, a₂, hb₂, ha₂, hgt, hP₂.symm, by rw [pair_comm]; exact hP₂_bar, hc'.swap_right⟩
  obtain ⟨i₂, j₂, hi₂, hj₂, hij₂, hP₂', hP₂_bar', hc''⟩ := horient₂
  rw [hΩ', CyclicPerm.ofNodupList_crosses_iff L hnd hne hij₁ hj₁ hij₂ hj₂] at hc''
  rcases hc'' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨P₁, P₂, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂,
      h1, h2, h3, hdisj, hP₁', hP₂', hP₁_bar', hP₂_bar'⟩
  · exact ⟨P₂, P₁, i₂, j₂, i₁, j₁, hi₂, hj₂, hi₁, hj₁,
      h1, h2, h3, hdisj.symm, hP₂', hP₁', hP₂_bar', hP₁_bar'⟩

theorem two_le_length_support_pathWalkTS {G P : Graph α β} {s t : α}
    (hst : s ≠ t) (hP : IsGraphPathWithEnds G P s t) :
    2 ≤ (pathWalkTS hP).support.length := by
  rcases hW : pathWalkTS hP with _ | ⟨hlink, W'⟩
  · exact (hst.symm (by rfl)).elim
  · cases W' <;> simp

theorem length_splitList (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t) :
    (splitList S hs ht hP).length =
      (pathWalkTS hP).support.length + (S.Ω.intervalList hs ht).length := by
  simp [splitList]

theorem getElem_splitList_of_lt (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t)
    {i : ℕ} (hi : i < (pathWalkTS hP).support.length) :
    (splitList S hs ht hP)[i]'(by rw [length_splitList]; omega) =
      (pathWalkTS hP).support[i]'hi := by
  simp [splitList, List.getElem_append_left hi]

theorem getElem_splitList_of_le (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t)
    {i : ℕ} (hmi : (pathWalkTS hP).support.length ≤ i)
    (hi : i < (splitList S hs ht hP).length) :
    (splitList S hs ht hP)[i]'hi =
      (S.Ω.intervalList hs ht)[i - (pathWalkTS hP).support.length]'(by
        rw [length_splitList] at hi; omega) := by
  simp [splitList, List.getElem_append_right hmi]

theorem getElem_splitList_zero (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t) :
    (splitList S hs ht hP)[0]'(by
      rw [length_splitList]
      have : 0 < (pathWalkTS hP).support.length := by cases pathWalkTS hP <;> simp
      omega) = t := by
  have hpos : 0 < (pathWalkTS hP).support.length := by cases pathWalkTS hP <;> simp
  rw [getElem_splitList_of_lt S hs ht hP hpos, support_getElem_zero]

theorem getElem_splitList_pred (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t) :
    (splitList S hs ht hP)[(pathWalkTS hP).support.length - 1]'(by
      rw [length_splitList]
      have : 0 < (pathWalkTS hP).support.length := by cases pathWalkTS hP <;> simp
      omega) = s := by
  have hpos : 0 < (pathWalkTS hP).support.length := by cases pathWalkTS hP <;> simp
  have hlt : (pathWalkTS hP).support.length - 1 < (pathWalkTS hP).support.length := by omega
  rw [getElem_splitList_of_lt S hs ht hP hlt, support_getElem_last]

theorem getElem_splitList_mem_P_iff (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {i : ℕ} (hi : i < (splitList S hs ht hP).length) :
    (splitList S hs ht hP)[i]'hi ∈ V(P) ↔ i < (pathWalkTS hP).support.length := by
  constructor
  · intro hxP
    rw [vertexSet_eq_support_pathWalkTS hP, mem_ofPred_eq, List.mem_iff_getElem] at hxP
    obtain ⟨k, hk, heq⟩ := hxP
    have hkl : k < (splitList S hs ht hP).length := by rw [length_splitList]; omega
    have heq' : (splitList S hs ht hP)[k]'hkl = (splitList S hs ht hP)[i]'hi := by
      rw [getElem_splitList_of_lt S hs ht hP hk, heq]
    have hik := nodup_getElem_inj (nodup_splitList S hs ht hst hP hP_bar) hkl hi heq'
    omega
  · intro hlt
    rw [getElem_splitList_of_lt S hs ht hP hlt, vertexSet_eq_support_pathWalkTS hP]
    exact List.getElem_mem hlt

theorem getElem_splitList_mem_W1_iff (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {i : ℕ} (hi : i < (splitList S hs ht hP).length) :
    (splitList S hs ht hP)[i]'hi ∈ S.Ω.interval s t ↔
      (pathWalkTS hP).support.length ≤ i := by
  constructor
  · intro hxW
    have hxL := (S.Ω.mem_intervalList_iff hs ht hst _).mpr hxW
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hxL
    have hkl : (pathWalkTS hP).support.length + k < (splitList S hs ht hP).length := by
      rw [length_splitList]; omega
    have heq' : (splitList S hs ht hP)[(pathWalkTS hP).support.length + k]'hkl =
        (splitList S hs ht hP)[i]'hi := by
      rw [getElem_splitList_of_le S hs ht hP (by omega) hkl]
      simpa using heq
    have hik := nodup_getElem_inj (nodup_splitList S hs ht hst hP hP_bar) hkl hi heq'
    omega
  · intro hmi
    rw [getElem_splitList_of_le S hs ht hP hmi hi]
    exact (S.Ω.mem_intervalList_iff hs ht hst _).mp (List.getElem_mem _)

theorem exists_subpath_P_of_splitList_indices (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar)
    (hP : IsGraphPathWithEnds S.G P s t)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (pathWalkTS hP).support.length) :
    ∃ Q ≤ P,
      IsGraphPathWithEnds S.G Q
        ((splitList S hs ht hP)[i]'(by rw [length_splitList]; omega))
        ((splitList S hs ht hP)[j]'(by rw [length_splitList]; omega)) ∧
      V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
        i ≤ k ∧ k ≤ j ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)} := by
  obtain ⟨Q, hQW, hQ, hVQ⟩ :=
    exists_subpath_of_support_indices (isSimple_pathWalkTS hP) hij hj
  rw [walkSubgraph_pathWalkTS hP] at hQW
  refine ⟨Q, hQW, ?_, ?_⟩
  · rw [getElem_splitList_of_lt S hs ht hP (by omega), getElem_splitList_of_lt S hs ht hP hj]
    exact hQ.mono hP.le
  · ext x
    rw [hVQ]
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨k, hk, hik, hkj, hxk⟩ => ⟨k, hk, hik, hkj, ?_⟩,
      fun ⟨k, hk, hik, hkj, hxk⟩ => ⟨k, hk, hik, hkj, ?_⟩⟩
    · rw [getElem_splitList_of_lt S hs ht hP hk, hxk]
    · rw [← getElem_splitList_of_lt S hs ht hP hk, hxk]

/-- Because `P` is an induced subgraph of `S.G` and `splitGraph` deletes `E(P)`, no edge of
`splitGraph S P s t` has both endpoints in `V(P)`. -/
theorem not_isLink_splitGraph_of_mem_P (S : Society α β) {P : Graph α β} (s t : α)
    (hP_ind : P ≤i S.G) {e : β} {x y : α}
    (hlink : (splitGraph S P s t).IsLink e x y) (hx : x ∈ V(P)) (hy : y ∈ V(P)) :
    False := by
  rw [splitGraph_isLink_iff] at hlink
  exact hlink.2.1 (hP_ind.isLink_of_mem_mem hlink.1 hx hy).edge_mem

/-- Every path `Q` in `splitGraph S P s t` between distinct vertices `u ≠ v` contains a vertex
in `V(splitSide S.G P (S.Ω.interval s t))` (outside `V(P)`). -/
theorem exists_vertex_in_splitSide_of_path_in_splitGraph (S : Society α β) {P : Graph α β}
    {s t : α} (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hP_ind : P ≤i S.G)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    {Q : Graph α β} {u v : α} (hQ : IsGraphPathWithEnds (splitGraph S P s t) Q u v)
    (huv : u ≠ v) :
    ∃ x ∈ V(Q), x ∈ V(splitSide S.G P (S.Ω.interval s t)) := by
  by_contra! hsub
  have hVQ_P : V(Q) ⊆ V(P) := by
    intro x hxQ
    have hxG₁ : x ∈ V(splitGraph S P s t) := hQ.1.vertexSet_mono hxQ
    rw [vertexSet_splitGraph_eq_union S hs ht hst hP hcatch hnocross] at hxG₁
    exact hxG₁.resolve_right (hsub x hxQ)
  obtain ⟨W, _, _, _⟩ := hQ.2
  cases W with
  | nil _ => exact huv rfl
  | @cons u w v e hlink W' =>
    have huP : u ∈ V(P) := hVQ_P hlink.left_mem
    have hwP : w ∈ V(P) := hVQ_P hlink.right_mem
    exact not_isLink_splitGraph_of_mem_P S s t hP_ind (hlink.mono hQ.1) huP hwP

/-- Given a set `X` containing a vertex `u₀ ∈ V(splitSide S.G P (S.Ω.interval s t))`, there is
an `X → W₁` path `P₃` in `splitSide S.G P (S.Ω.interval s t)` ending at `(splitList S hs ht hP)[k]`
with `m ≤ k`, disjoint from `V(P)` and meeting `S.Ω.bar` and `splitList` only at `L[k]`. -/
theorem exists_fromToPath_in_splitSide (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    {X : Set α} {u₀ : α} (hu₀X : u₀ ∈ X)
    (hu₀H₁ : u₀ ∈ V(splitSide S.G P (S.Ω.interval s t))) :
    ∃ u ∈ X, ∃ k : ℕ, ∃ hk : k < (splitList S hs ht hP).length,
      ∃ P₃ ≤ splitSide S.G P (S.Ω.interval s t),
        (pathWalkTS hP).support.length ≤ k ∧
        Disjoint V(P₃) V(P) ∧
        IsFromToPathWithEnds (splitGraph S P s t) P₃ X (S.Ω.interval s t) u
          ((splitList S hs ht hP)[k]'hk) ∧
        V(P₃) ∩ {x | x ∈ splitList S hs ht hP} = {(splitList S hs ht hP)[k]'hk} ∧
        V(P₃) ∩ S.Ω.bar = {(splitList S hs ht hP)[k]'hk} := by
  let H₁ := splitSide S.G P (S.Ω.interval s t)
  obtain ⟨w₀, ⟨hw₀W₁, _⟩, ⟨W⟩⟩ := exists_walk_in_splitSide_to_W hu₀H₁
  obtain ⟨u, huX, w, hwW₁, P₃, hP₃W, _, hP₃_ft⟩ :=
    exists_isFromToPathWithEnds_of_walk W hu₀X hw₀W₁
  have hP₃H₁ : P₃ ≤ H₁ := hP₃W.trans (walkSubgraph_le W)
  have hdisj_P : Disjoint V(P₃) V(P) := by
    rw [disjoint_left]
    intro x hxP₃
    exact (hP₃H₁.vertexSet_mono hxP₃).1.2
  have hH₁_le_G₁ : H₁ ≤ splitGraph S P s t := by
    have hdisj_H₁_H₂ := (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1
    refine (Compatible.of_le_le (splitSide_le S.G P (S.Ω.interval s t))
      (splitGraph_le S P s t)).le_iff.mpr ⟨?_, ?_⟩
    · intro x hxH₁
      exact ⟨hxH₁.1.1, disjoint_left.mp hdisj_H₁_H₂ hxH₁⟩
    · intro e heH₁
      obtain ⟨x, y, hxy⟩ := H₁.exists_isLink_of_mem_edgeSet heH₁
      have hxH₁ := hxy.left_mem
      have hyH₁ := hxy.right_mem
      have hxyG : S.G.IsLink e x y := hxy.mono (splitSide_le S.G P (S.Ω.interval s t))
      have he_not_P : e ∉ E(P) := by
        intro heP
        obtain ⟨a, b, habP⟩ := P.exists_isLink_of_mem_edgeSet heP
        have habG : S.G.IsLink e a b := habP.mono hP.1
        rcases hxyG.eq_and_eq_or_eq_and_eq habG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxH₁.1.2 habP.left_mem
        · exact hxH₁.1.2 habP.right_mem
      have hxyG₁ : (splitGraph S P s t).IsLink e x y := by
        rw [splitGraph_isLink_iff]
        exact ⟨hxyG, he_not_P, disjoint_left.mp hdisj_H₁_H₂ hxH₁,
          disjoint_left.mp hdisj_H₁_H₂ hyH₁⟩
      exact hxyG₁.edge_mem
  have hwL : w ∈ S.Ω.intervalList hs ht := (S.Ω.mem_intervalList_iff hs ht hst w).mpr hwW₁
  obtain ⟨idx, hidx, hwk⟩ := List.mem_iff_getElem.mp hwL
  let k := (pathWalkTS hP).support.length + idx
  have hk : k < (splitList S hs ht hP).length := by
    rw [length_splitList]; omega
  have hmk : (pathWalkTS hP).support.length ≤ k := by omega
  have hLk : (splitList S hs ht hP)[k]'hk = w := by
    rw [getElem_splitList_of_le S hs ht hP hmk hk]
    simpa [k] using hwk
  have hP₃_G₁ : IsFromToPathWithEnds (splitGraph S P s t) P₃ X (S.Ω.interval s t) u w :=
    ⟨hP₃_ft.1.mono hH₁_le_G₁, hP₃_ft.2⟩
  have hP₃_L : V(P₃) ∩ {x | x ∈ splitList S hs ht hP} = {w} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hxP₃, hxL⟩
      rw [splitList, List.mem_append, S.Ω.mem_intervalList_iff hs ht hst] at hxL
      rcases hxL with hxP | hxW₁
      · have hxP' : x ∈ V(P) := by rw [vertexSet_eq_support_pathWalkTS hP]; exact hxP
        exact (disjoint_left.mp hdisj_P hxP₃ hxP').elim
      · have hx_in : x ∈ V(P₃) ∩ S.Ω.interval s t := ⟨hxP₃, hxW₁⟩
        rwa [hP₃_ft.2.2, mem_singleton_iff] at hx_in
    · rintro rfl
      exact ⟨hP₃_ft.1.right_mem, List.mem_append_right _ hwL⟩
  have hP₃_bar : V(P₃) ∩ S.Ω.bar = {w} := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxP₃, hx_bar⟩
      have hxH₁ : x ∈ V(H₁) := hP₃H₁.vertexSet_mono hxP₃
      have hxs : x ≠ s := fun h => hxH₁.1.2 (h ▸ hP.left_mem)
      have hxt : x ≠ t := fun h => hxH₁.1.2 (h ▸ hP.right_mem)
      rcases S.Ω.mem_interval_or_interval_swap hs ht hx_bar hst hxs hxt with hxW₁ | hxW₂
      · have hx_in : x ∈ V(P₃) ∩ S.Ω.interval s t := ⟨hxP₃, hxW₁⟩
        rwa [hP₃_ft.2.2, mem_singleton_iff] at hx_in
      · have hxH₂ : x ∈ V(splitSide S.G P (S.Ω.interval t s)) :=
          mem_vertexSet_splitSide_of_mem_W (S.bar_subset hx_bar) hxH₁.1.2 hxW₂
        exact (disjoint_left.mp (lemma_2_4_H1_disjoint_H2 S hs ht hst hP hnocross).1
          hxH₁ hxH₂).elim
    · rintro rfl
      exact ⟨hP₃_ft.1.right_mem, hwW₁.1.1⟩
  refine ⟨u, huX, k, hk, P₃, hP₃H₁, hmk, hdisj_P, ?_, ?_, ?_⟩
  · rwa [hLk]
  · rwa [hLk]
  · rwa [hLk]

theorem subpath_P_subset_splitList (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hP : IsGraphPathWithEnds S.G P s t)
    {a b : ℕ}
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    V(Q) ⊆ {x | x ∈ splitList S hs ht hP} := by
  intro x hx
  rw [hVQ, mem_ofPred_eq] at hx
  obtain ⟨k, hk, _, _, rfl⟩ := hx
  exact List.getElem_mem _

theorem mem_subpath_P_iff (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b : ℕ} (hb : b < (pathWalkTS hP).support.length)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    {idx : ℕ} (hidx : idx < (splitList S hs ht hP).length) :
    (splitList S hs ht hP)[idx]'hidx ∈ V(Q) ↔ a ≤ idx ∧ idx ≤ b := by
  rw [hVQ, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hak, hkb, heq⟩
    have hkl : k < (splitList S hs ht hP).length := by rw [length_splitList]; omega
    have hik := nodup_getElem_inj (nodup_splitList S hs ht hst hP hP_bar) hidx hkl heq
    omega
  · rintro ⟨ha, hb'⟩
    exact ⟨idx, by omega, ha, hb', rfl⟩

theorem disjoint_subpath_P_of_inter_pair (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b i j : ℕ} (hb : b < (pathWalkTS hP).support.length)
    (hi : i < (splitList S hs ht hP).length) (hj : j < (splitList S hs ht hP).length)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    {A : Set α}
    (hA : A ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i]'hi, (splitList S hs ht hP)[j]'hj})
    (hni : ¬ (a ≤ i ∧ i ≤ b)) (hnj : ¬ (a ≤ j ∧ j ≤ b)) :
    Disjoint A V(Q) := by
  rw [disjoint_left]
  intro x hxA hxQ
  have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
    subpath_P_subset_splitList S hs ht hP hVQ hxQ
  have hx_pair : x ∈ A ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxA, hxL⟩
  rw [hA, mem_insert_iff, mem_singleton_iff] at hx_pair
  rcases hx_pair with rfl | rfl
  · exact hni ((mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hi).mp hxQ)
  · exact hnj ((mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hj).mp hxQ)

theorem inter_subpath_P_eq_left_of_inter_pair (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b i j : ℕ} (hb : b < (pathWalkTS hP).support.length)
    (hi : i < (splitList S hs ht hP).length) (hj : j < (splitList S hs ht hP).length)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    {A : Set α}
    (hA : A ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i]'hi, (splitList S hs ht hP)[j]'hj})
    (hi_in : a ≤ i ∧ i ≤ b) (hnj : ¬ (a ≤ j ∧ j ≤ b)) :
    V(Q) ∩ A = {(splitList S hs ht hP)[i]'hi} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxQ, hxA⟩
    have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
      subpath_P_subset_splitList S hs ht hP hVQ hxQ
    have hx_pair : x ∈ A ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxA, hxL⟩
    rw [hA, mem_insert_iff, mem_singleton_iff] at hx_pair
    rcases hx_pair with rfl | rfl
    · rfl
    · exact (hnj ((mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hj).mp hxQ)).elim
  · rintro rfl
    have hiA : (splitList S hs ht hP)[i]'hi ∈ A ∩ {y | y ∈ splitList S hs ht hP} := by
      rw [hA]; simp
    exact ⟨(mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hi).mpr hi_in, hiA.1⟩

theorem disjoint_subpath_P_subpath_P (S : Society α β) {P Q₁ Q₂ : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a₁ b₁ a₂ b₂ : ℕ}
    (hb₂ : b₂ < (pathWalkTS hP).support.length) (hlt : b₁ < a₂)
    (hVQ₁ : V(Q₁) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a₁ ≤ k ∧ k ≤ b₁ ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    (hVQ₂ : V(Q₂) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a₂ ≤ k ∧ k ≤ b₂ ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    Disjoint V(Q₁) V(Q₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [hVQ₁, mem_ofPred_eq] at hx₁
  obtain ⟨k, hk, _, hkb₁, rfl⟩ := hx₁
  have hkl : k < (splitList S hs ht hP).length := by rw [length_splitList]; omega
  have hk₂ := (mem_subpath_P_iff S hs ht hst hP hP_bar hb₂ hVQ₂ hkl).mp hx₂
  omega

/-- Case `r ≥ 2` of `(2.4)` (`lemma_2_4_no_cross`): no reduced cross `(P₁, P₂)` in `(G₁, Ω₁)`
with indices `0 ≤ i₁ < i₂ < j₁ < j₂ < L.length` can have `m ≤ j₁` (at least two endpoints
in `W₁`). -/
theorem no_reduced_cross_of_two_in_W1 (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    {P₁ P₂ : Graph α β} {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < (splitList S hs ht hP).length)
    (hj₁ : j₁ < (splitList S hs ht hP).length)
    (hi₂ : i₂ < (splitList S hs ht hP).length)
    (hj₂ : j₂ < (splitList S hs ht hP).length)
    (h12 : i₁ < i₂) (h21 : i₂ < j₁) (h12' : j₁ < j₂)
    (hdisj : Disjoint V(P₁) V(P₂))
    (hP₁ : IsGraphPathWithEnds (splitGraph S P s t) P₁
      ((splitList S hs ht hP)[i₁]'hi₁) ((splitList S hs ht hP)[j₁]'hj₁))
    (hP₂ : IsGraphPathWithEnds (splitGraph S P s t) P₂
      ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂))
    (hP₁_L : V(P₁) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₁]'hi₁, (splitList S hs ht hP)[j₁]'hj₁})
    (hP₂_L : V(P₂) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₂]'hi₂, (splitList S hs ht hP)[j₂]'hj₂})
    (hmj₁ : (pathWalkTS hP).support.length ≤ j₁) :
    False := by
  let m := (pathWalkTS hP).support.length
  have hm2 : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  have hP₁G : IsGraphPathWithEnds S.G P₁
      ((splitList S hs ht hP)[i₁]'hi₁) ((splitList S hs ht hP)[j₁]'hj₁) :=
    hP₁.mono (splitGraph_le S P s t)
  have hP₂G : IsGraphPathWithEnds S.G P₂
      ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂) :=
    hP₂.mono (splitGraph_le S P s t)
  by_cases hmi₁ : m ≤ i₁
  · -- Subcase 1a: all 4 endpoints in `W₁`.
    have hc : S.Ω.Crosses
        ((splitList S hs ht hP)[i₁]'hi₁) ((splitList S hs ht hP)[j₁]'hj₁)
        ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂) := by
      rw [getElem_splitList_of_le S hs ht hP hmi₁ hi₁,
        getElem_splitList_of_le S hs ht hP hmj₁ hj₁,
        getElem_splitList_of_le S hs ht hP (by omega) hi₂,
        getElem_splitList_of_le S hs ht hP (by omega) hj₂]
      exact S.Ω.crosses_intervalList_of_lt hs ht hst (by omega) (by omega) (by omega)
        (by rw [length_splitList] at hj₂; omega)
    have hbar₁ : (splitList S hs ht hP)[i₁]'hi₁ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hi₁).mpr hmi₁).1.1
    have hbar₁' : (splitList S hs ht hP)[j₁]'hj₁ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hj₁).mpr hmj₁).1.1
    have hbar₂ : (splitList S hs ht hP)[i₂]'hi₂ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hi₂).mpr (by omega)).1.1
    have hbar₂' : (splitList S hs ht hP)[j₂]'hj₂ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hj₂).mpr (by omega)).1.1
    exact hnocross ⟨P₁, P₂, hdisj, _, _, _, _,
      ⟨hP₁G, hc.ne_ends.1, hbar₁, hbar₁'⟩, ⟨hP₂G, hc.ne_ends.2, hbar₂, hbar₂'⟩, hc⟩
  · have hmi₁' : i₁ < m := Nat.lt_of_not_ge hmi₁
    obtain ⟨Q₀, _, hQ₀, hVQ₀⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (Nat.zero_le i₁) hmi₁'
    have hQ₀_P₁ : V(Q₀) ∩ V(P₁) = {(splitList S hs ht hP)[i₁]'hi₁} :=
      inter_subpath_P_eq_left_of_inter_pair S hs ht hst hP hP_bar hmi₁' hi₁ hj₁ hVQ₀ hP₁_L
        ⟨Nat.zero_le i₁, le_rfl⟩ (by omega)
    have hR₁_path : IsGraphPathWithEnds S.G (subgraphUnion S.G Q₀ P₁) t
        ((splitList S hs ht hP)[j₁]'hj₁) := by
      have h := hQ₀.subgraphUnion hP₁G hQ₀_P₁
      rwa [getElem_splitList_zero S hs ht hP] at h
    have hdisj_P₂_Q₀ : Disjoint V(P₂) V(Q₀) :=
      disjoint_subpath_P_of_inter_pair S hs ht hst hP hP_bar hmi₁' hi₂ hj₂ hVQ₀ hP₂_L
        (by omega) (by omega)
    have hbar₁' : (splitList S hs ht hP)[j₁]'hj₁ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hj₁).mpr hmj₁).1.1
    have hbar₂' : (splitList S hs ht hP)[j₂]'hj₂ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hj₂).mpr (by omega)).1.1
    by_cases hmi₂ : m ≤ i₂
    · -- Subcase 1b: `i₁ < m ≤ i₂ < j₁ < j₂`.
      have hdisj_R₁_P₂ : Disjoint V(subgraphUnion S.G Q₀ P₁) V(P₂) := by
        rw [vertexSet_subgraphUnion]
        exact Disjoint.union_left hdisj_P₂_Q₀.symm hdisj
      have hc : S.Ω.Crosses t ((splitList S hs ht hP)[j₁]'hj₁)
          ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂) := by
        rw [getElem_splitList_of_le S hs ht hP hmj₁ hj₁,
          getElem_splitList_of_le S hs ht hP hmi₂ hi₂,
          getElem_splitList_of_le S hs ht hP (by omega) hj₂]
        exact S.Ω.crosses_t_intervalList_of_lt hs ht hst (by omega) (by omega)
          (by rw [length_splitList] at hj₂; omega)
      have hbar₂ : (splitList S hs ht hP)[i₂]'hi₂ ∈ S.Ω.bar :=
        ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hi₂).mpr hmi₂).1.1
      exact hnocross ⟨subgraphUnion S.G Q₀ P₁, P₂, hdisj_R₁_P₂, _, _, _, _,
        ⟨hR₁_path, hc.ne_ends.1, ht, hbar₁'⟩, ⟨hP₂G, hc.ne_ends.2, hbar₂, hbar₂'⟩, hc⟩
    · -- Subcase 1c: `i₁ < i₂ < m ≤ j₁ < j₂`.
      have hmi₂' : i₂ < m := Nat.lt_of_not_ge hmi₂
      have hm_pred : m - 1 < m := by omega
      obtain ⟨Q₁, _, hQ₁, hVQ₁⟩ :=
        exists_subpath_P_of_splitList_indices S hs ht hP (by omega : i₂ ≤ m - 1) hm_pred
      have hQ₁_P₂ : V(Q₁) ∩ V(P₂) = {(splitList S hs ht hP)[i₂]'hi₂} :=
        inter_subpath_P_eq_left_of_inter_pair S hs ht hst hP hP_bar hm_pred hi₂ hj₂ hVQ₁ hP₂_L
          ⟨le_rfl, by omega⟩ (by omega)
      have hR₂_path : IsGraphPathWithEnds S.G (subgraphUnion S.G Q₁ P₂) s
          ((splitList S hs ht hP)[j₂]'hj₂) := by
        have h := (hQ₁.symm).subgraphUnion hP₂G hQ₁_P₂
        rwa [getElem_splitList_pred S hs ht hP] at h
      have hdisj_P₁_Q₁ : Disjoint V(P₁) V(Q₁) :=
        disjoint_subpath_P_of_inter_pair S hs ht hst hP hP_bar hm_pred hi₁ hj₁ hVQ₁ hP₁_L
          (by omega) (by omega)
      have hdisj_Q₀_Q₁ : Disjoint V(Q₀) V(Q₁) :=
        disjoint_subpath_P_subpath_P S hs ht hst hP hP_bar hm_pred h12 hVQ₀ hVQ₁
      have hdisj_R₁_R₂ : Disjoint V(subgraphUnion S.G Q₀ P₁) V(subgraphUnion S.G Q₁ P₂) := by
        rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
        exact Disjoint.union_left (Disjoint.union_right hdisj_Q₀_Q₁ hdisj_P₂_Q₀.symm)
          (Disjoint.union_right hdisj_P₁_Q₁ hdisj)
      have hc : S.Ω.Crosses t ((splitList S hs ht hP)[j₁]'hj₁)
          s ((splitList S hs ht hP)[j₂]'hj₂) := by
        rw [getElem_splitList_of_le S hs ht hP hmj₁ hj₁,
          getElem_splitList_of_le S hs ht hP (by omega) hj₂]
        exact S.Ω.crosses_t_s_intervalList_of_lt hs ht hst (by omega)
          (by rw [length_splitList] at hj₂; omega)
      exact hnocross ⟨subgraphUnion S.G Q₀ P₁, subgraphUnion S.G Q₁ P₂, hdisj_R₁_R₂, _, _, _, _,
        ⟨hR₁_path, hc.ne_ends.1, ht, hbar₁'⟩, ⟨hR₂_path, hc.ne_ends.2, hs, hbar₂'⟩, hc⟩

theorem inter_left_of_split {P P_a P_b : Graph α β} {A : Set α} {a b u : α}
    (hPa : P_a ≤ P) (hinter : V(P_a) ∩ V(P_b) = {u})
    (ha : a ∈ V(P_a)) (hb : b ∈ V(P_b)) (hub : u ≠ b)
    (hPA : V(P) ∩ A = {a, b}) :
    V(P_a) ∩ A = {a} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxPa, hxA⟩
    have hx_in : x ∈ V(P) ∩ A := ⟨hPa.vertexSet_mono hxPa, hxA⟩
    rw [hPA, mem_insert_iff, mem_singleton_iff] at hx_in
    rcases hx_in with hxa | hxb
    · exact hxa
    · subst hxb
      have hb_in : x ∈ V(P_a) ∩ V(P_b) := ⟨hxPa, hb⟩
      rw [hinter, mem_singleton_iff] at hb_in
      exact (hub hb_in.symm).elim
  · rintro rfl
    have ha_in : x ∈ V(P) ∩ A := by rw [hPA]; simp
    exact ⟨ha, ha_in.2⟩

theorem inter_right_of_split {P P_a P_b : Graph α β} {A : Set α} {a b u : α}
    (hPb : P_b ≤ P) (hinter : V(P_a) ∩ V(P_b) = {u})
    (ha : a ∈ V(P_a)) (hb : b ∈ V(P_b)) (hua : u ≠ a)
    (hPA : V(P) ∩ A = {a, b}) :
    V(P_b) ∩ A = {b} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxPb, hxA⟩
    have hx_in : x ∈ V(P) ∩ A := ⟨hPb.vertexSet_mono hxPb, hxA⟩
    rw [hPA, mem_insert_iff, mem_singleton_iff] at hx_in
    rcases hx_in with hxa | hxb
    · subst hxa
      have ha_in : x ∈ V(P_a) ∩ V(P_b) := ⟨ha, hxPb⟩
      rw [hinter, mem_singleton_iff] at ha_in
      exact (hua ha_in.symm).elim
    · exact hxb
  · rintro rfl
    have hb_in : x ∈ V(P) ∩ A := by rw [hPA]; simp
    exact ⟨hb, hb_in.2⟩

/-- Three pairwise vertex-disjoint `X → Y` paths `R₁, R₂, R₃` in `G` from distinct `s₁, s₂, s₃ ∈ X`
to `t₁, t₂, t₃ ∈ Y` witness `RedirectsTo G X Y {s₁, s₂, s₃} {t₁, t₂, t₃}`. -/
theorem redirectsTo_of_three_disjoint_paths {α : Type u} {β : Type v}
    {G R₁ R₂ R₃ : Graph α β} {X Y : Set α}
    {s₁ s₂ s₃ t₁ t₂ t₃ : α}
    (hs₁ : s₁ ∈ X) (hs₂ : s₂ ∈ X) (hs₃ : s₃ ∈ X)
    (ht₁ : t₁ ∈ Y) (ht₂ : t₂ ∈ Y) (ht₃ : t₃ ∈ Y)
    (hs12 : s₁ ≠ s₂) (hs13 : s₁ ≠ s₃) (hs23 : s₂ ≠ s₃)
    (hR₁ : IsFromToPathWithEnds G R₁ X Y s₁ t₁)
    (hR₂ : IsFromToPathWithEnds G R₂ X Y s₂ t₂)
    (hR₃ : IsFromToPathWithEnds G R₃ X Y s₃ t₃)
    (hd12 : Disjoint V(R₁) V(R₂))
    (hd13 : Disjoint V(R₁) V(R₃))
    (hd23 : Disjoint V(R₂) V(R₃)) :
    RedirectsTo G X Y {s₁, s₂, s₃} {t₁, t₂, t₃} := by
  classical
  have ht12 : t₁ ≠ t₂ := fun h => disjoint_left.mp hd12 hR₁.1.right_mem (h ▸ hR₂.1.right_mem)
  have ht13 : t₁ ≠ t₃ := fun h => disjoint_left.mp hd13 hR₁.1.right_mem (h ▸ hR₃.1.right_mem)
  have ht23 : t₂ ≠ t₃ := fun h => disjoint_left.mp hd23 hR₂.1.right_mem (h ▸ hR₃.1.right_mem)
  have hX'_sub : ({s₁, s₂, s₃} : Set α) ⊆ X := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hY'_sub : ({t₁, t₂, t₃} : Set α) ⊆ Y := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard_s : ({s₁, s₂, s₃} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hs12, hs13]) ((finite_singleton s₃).insert s₂),
      ncard_insert_of_notMem (by simp [hs23]) (finite_singleton s₃), ncard_singleton]
  have hcard_t : ({t₁, t₂, t₃} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [ht12, ht13]) ((finite_singleton t₃).insert t₂),
      ncard_insert_of_notMem (by simp [ht23]) (finite_singleton t₃), ncard_singleton]
  refine ⟨hX'_sub, hY'_sub, hcard_s.trans hcard_t.symm, ?_⟩
  let P_fam : Fin ({s₁, s₂, s₃} : Set α).ncard → Graph α β :=
    fun i => if i.val = 0 then R₁ else if i.val = 1 then R₂ else R₃
  refine ⟨P_fam, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < 3 := hcard_s ▸ i.isLt
    have hj : j.val < 3 := hcard_s ▸ j.isLt
    have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rcases ( by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ) with hi0 | hi1 | hi2 <;>
      rcases ( by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ) with hj0 | hj1 | hj2 <;>
      try omega
    · simp [P_fam, hi0, hj1, hd12]
    · simp [P_fam, hi0, hj2, hd13]
    · simp [P_fam, hi1, hj0, hd12.symm]
    · simp [P_fam, hi1, hj2, hd23]
    · simp [P_fam, hi2, hj0, hd13.symm]
    · simp [P_fam, hi2, hj1, hd23.symm]
  · intro i
    have hi : i.val < 3 := hcard_s ▸ i.isLt
    rcases ( by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ) with hi0 | hi1 | hi2
    · exact ⟨s₁, by simp, t₁, by simp, by simp [P_fam, hi0, hR₁]⟩
    · exact ⟨s₂, by simp, t₂, by simp, by simp [P_fam, hi1, hR₂]⟩
    · exact ⟨s₃, by simp, t₃, by simp, by simp [P_fam, hi2, hR₃]⟩

theorem disjoint_subpath_P_of_inter_singleton (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b i : ℕ} (hb : b < (pathWalkTS hP).support.length)
    (hi : i < (splitList S hs ht hP).length)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    {A : Set α}
    (hA : A ∩ {x | x ∈ splitList S hs ht hP} = {(splitList S hs ht hP)[i]'hi})
    (hni : ¬ (a ≤ i ∧ i ≤ b)) :
    Disjoint A V(Q) := by
  rw [disjoint_left]
  intro x hxA hxQ
  have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
    subpath_P_subset_splitList S hs ht hP hVQ hxQ
  have hx_in : x ∈ A ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxA, hxL⟩
  rw [hA, mem_singleton_iff] at hx_in
  subst hx_in
  exact hni ((mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hi).mp hxQ)

theorem inter_subpath_P_eq_of_inter_singleton (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b i : ℕ} (hb : b < (pathWalkTS hP).support.length)
    (hi : i < (splitList S hs ht hP).length)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    {A : Set α}
    (hA : A ∩ {x | x ∈ splitList S hs ht hP} = {(splitList S hs ht hP)[i]'hi})
    (hi_in : a ≤ i ∧ i ≤ b) :
    V(Q) ∩ A = {(splitList S hs ht hP)[i]'hi} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxQ, hxA⟩
    have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
      subpath_P_subset_splitList S hs ht hP hVQ hxQ
    have hx_in : x ∈ A ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxA, hxL⟩
    rwa [hA, mem_singleton_iff] at hx_in
  · rintro rfl
    have hiA : (splitList S hs ht hP)[i]'hi ∈ A ∩ {y | y ∈ splitList S hs ht hP} := by
      rw [hA]; simp
    exact ⟨(mem_subpath_P_iff S hs ht hst hP hP_bar hb hVQ hi).mpr hi_in, hiA.1⟩

theorem inter_subpath_P_subpath_P_eq_singleton (S : Society α β) {P Q₁ Q₂ : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < (pathWalkTS hP).support.length)
    (hVQ₁ : V(Q₁) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      a ≤ k ∧ k ≤ b ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)})
    (hVQ₂ : V(Q₂) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      b ≤ k ∧ k ≤ c ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    V(Q₁) ∩ V(Q₂) =
      {(splitList S hs ht hP)[b]'(by rw [length_splitList]; omega)} := by
  have hbL : b < (splitList S hs ht hP).length := by rw [length_splitList]; omega
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    rw [hVQ₁, mem_ofPred_eq] at hx₁
    obtain ⟨k, hk, hak, hkb, rfl⟩ := hx₁
    have hkL : k < (splitList S hs ht hP).length := by rw [length_splitList]; omega
    have hk₂ := (mem_subpath_P_iff S hs ht hst hP hP_bar hc hVQ₂ hkL).mp hx₂
    have hkeq : k = b := by omega
    subst hkeq
    rfl
  · rintro rfl
    exact ⟨(mem_subpath_P_iff S hs ht hst hP hP_bar (by omega) hVQ₁ hbL).mpr ⟨hab, le_rfl⟩,
      (mem_subpath_P_iff S hs ht hst hP hP_bar hc hVQ₂ hbL).mpr ⟨le_rfl, hbc⟩⟩

theorem subpath_P_inter_bar_eq_t (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {i : ℕ} (hi : i < (pathWalkTS hP).support.length - 1)
    (hQ_le : Q ≤ P)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      0 ≤ k ∧ k ≤ i ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    V(Q) ∩ S.Ω.bar = {t} := by
  have hm2 : 2 ≤ (pathWalkTS hP).support.length := two_le_length_support_pathWalkTS hst hP
  have hi' : i < (pathWalkTS hP).support.length := by omega
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxQ, hx_bar⟩
    have hxP : x ∈ V(P) := hQ_le.vertexSet_mono hxQ
    by_cases hxt : x = t
    · exact hxt
    · by_cases hxs : x = s
      · subst hxs
        have hs_eq := (getElem_splitList_pred S hs ht hP).symm
        have hpredL : (pathWalkTS hP).support.length - 1 < (splitList S hs ht hP).length := by
          rw [length_splitList]; omega
        rw [hs_eq] at hxQ
        have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hi' hVQ hpredL).mp hxQ
        omega
      · exact (disjoint_left.mp hP_bar ⟨hxP, by simp [hxs, hxt]⟩ hx_bar).elim
  · rintro rfl
    have h0L : 0 < (splitList S hs ht hP).length := by rw [length_splitList]; omega
    have htQ : x ∈ V(Q) := by
      rw [← getElem_splitList_zero S hs ht hP]
      exact (mem_subpath_P_iff S hs ht hst hP hP_bar hi' hVQ h0L).mpr ⟨le_rfl, Nat.zero_le i⟩
    exact ⟨htQ, ht⟩

theorem subpath_P_inter_bar_eq_s (S : Society α β) {P Q : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {j : ℕ} (hj0 : 0 < j) (hj : j ≤ (pathWalkTS hP).support.length - 1)
    (hQ_le : Q ≤ P)
    (hVQ : V(Q) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      j ≤ k ∧ k ≤ (pathWalkTS hP).support.length - 1 ∧
      x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    V(Q) ∩ S.Ω.bar = {s} := by
  have hm2 : 2 ≤ (pathWalkTS hP).support.length := two_le_length_support_pathWalkTS hst hP
  have hpred : (pathWalkTS hP).support.length - 1 < (pathWalkTS hP).support.length := by omega
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxQ, hx_bar⟩
    have hxP : x ∈ V(P) := hQ_le.vertexSet_mono hxQ
    by_cases hxs : x = s
    · exact hxs
    · by_cases hxt : x = t
      · subst hxt
        have ht_eq := (getElem_splitList_zero S hs ht hP).symm
        have h0L : 0 < (splitList S hs ht hP).length := by rw [length_splitList]; omega
        rw [ht_eq] at hxQ
        have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hpred hVQ h0L).mp hxQ
        omega
      · exact (disjoint_left.mp hP_bar ⟨hxP, by simp [hxs, hxt]⟩ hx_bar).elim
  · rintro rfl
    have hpredL : (pathWalkTS hP).support.length - 1 < (splitList S hs ht hP).length := by
      rw [length_splitList]; omega
    have hsQ : x ∈ V(Q) := by
      rw [← getElem_splitList_pred S hs ht hP]
      exact (mem_subpath_P_iff S hs ht hst hP hP_bar hpred hVQ hpredL).mpr ⟨hj, le_rfl⟩
    exact ⟨hsQ, hs⟩

theorem vertexSet_splitGraph_inter_bar_subset_splitList (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) :
    V(splitGraph S P s t) ∩ S.Ω.bar ⊆ {x | x ∈ splitList S hs ht hP} := by
  rintro x ⟨hxG₁, hx_bar⟩
  rw [vertexSet_splitGraph, mem_sdiff] at hxG₁
  rw [mem_ofPred_eq, splitList, List.mem_append, S.Ω.mem_intervalList_iff hs ht hst]
  by_cases hxP : x ∈ V(P)
  · left
    rwa [vertexSet_eq_support_pathWalkTS hP, mem_ofPred_eq] at hxP
  · have hxs : x ≠ s := fun h => hxP (h ▸ hP.left_mem)
    have hxt : x ≠ t := fun h => hxP (h ▸ hP.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap hs ht hx_bar hst hxs hxt with hxW₁ | hxW₂
    · exact Or.inr hxW₁
    · exact (hxG₁.2 (mem_vertexSet_splitSide_of_mem_W hxG₁.1 hxP hxW₂)).elim

/-- Case `r = 1` of `(2.4)` (`lemma_2_4_no_cross`): no reduced cross `(P₁, P₂)` in `(G₁, Ω₁)`
with indices `0 ≤ i₁ < i₂ < j₁ < j₂ < L.length` can have `j₁ < m ≤ j₂`. -/
theorem no_reduced_cross_of_one_in_W1 (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hP_ind : P ≤i S.G)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃)
    {P₁ P₂ : Graph α β} {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < (splitList S hs ht hP).length)
    (hj₁ : j₁ < (splitList S hs ht hP).length)
    (hi₂ : i₂ < (splitList S hs ht hP).length)
    (hj₂ : j₂ < (splitList S hs ht hP).length)
    (h12 : i₁ < i₂) (h21 : i₂ < j₁)
    (hdisj : Disjoint V(P₁) V(P₂))
    (hP₁ : IsGraphPathWithEnds (splitGraph S P s t) P₁
      ((splitList S hs ht hP)[i₁]'hi₁) ((splitList S hs ht hP)[j₁]'hj₁))
    (hP₂ : IsGraphPathWithEnds (splitGraph S P s t) P₂
      ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂))
    (hP₁_L : V(P₁) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₁]'hi₁, (splitList S hs ht hP)[j₁]'hj₁})
    (hP₂_L : V(P₂) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₂]'hi₂, (splitList S hs ht hP)[j₂]'hj₂})
    (hj₁m : j₁ < (pathWalkTS hP).support.length)
    (hmj₂ : (pathWalkTS hP).support.length ≤ j₂) :
    False := by
  let m := (pathWalkTS hP).support.length
  let L := splitList S hs ht hP
  have hnd := nodup_splitList S hs ht hst hP hP_bar
  have hij₁_ne : L[i₁]'hi₁ ≠ L[j₁]'hj₁ := fun h => by
    have := nodup_getElem_inj hnd hi₁ hj₁ h; omega
  obtain ⟨u₀, hu₀P₁, hu₀H₁⟩ :=
    exists_vertex_in_splitSide_of_path_in_splitGraph S hs ht hst hP hP_ind hcatch hnocross
      hP₁ hij₁_ne
  obtain ⟨u, huP₁, k, hk, P₃, hP₃H₁, hmk, hdisj_P₃_P, hP₃_ft, hP₃_L, _⟩ :=
    exists_fromToPath_in_splitSide S hs ht hst hP hnocross hu₀P₁ hu₀H₁
  have hu_not_P : u ∉ V(P) := disjoint_left.mp hdisj_P₃_P hP₃_ft.1.left_mem
  have hi₁P : L[i₁]'hi₁ ∈ V(P) :=
    (getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hi₁).mpr (by omega)
  have hj₁P : L[j₁]'hj₁ ∈ V(P) :=
    (getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hj₁).mpr hj₁m
  have hi₂P : L[i₂]'hi₂ ∈ V(P) :=
    (getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hi₂).mpr (by omega)
  have hu_ne_i₁ : u ≠ L[i₁]'hi₁ := fun h => hu_not_P (h ▸ hi₁P)
  have hu_ne_j₁ : u ≠ L[j₁]'hj₁ := fun h => hu_not_P (h ▸ hj₁P)
  obtain ⟨P₁_a, P₁_b, hP₁a_le, hP₁b_le, hP₁a_path, hP₁b_path, hunion_P₁, hinter_P₁, _⟩ :=
    hP₁.exists_split_at huP₁
  have hP₁a_V : V(P₁_a) ∪ V(P₁_b) = V(P₁) := by
    rw [← vertexSet_subgraphUnion P₁ P₁_a P₁_b, hunion_P₁]
  have hP₁a_L : V(P₁_a) ∩ {x | x ∈ L} = {L[i₁]'hi₁} :=
    inter_left_of_split hP₁a_le hinter_P₁ hP₁a_path.left_mem hP₁b_path.right_mem hu_ne_j₁ hP₁_L
  have hP₁b_L : V(P₁_b) ∩ {x | x ∈ L} = {L[j₁]'hj₁} :=
    inter_right_of_split hP₁b_le hinter_P₁ hP₁a_path.left_mem hP₁b_path.right_mem hu_ne_i₁ hP₁_L
  by_cases hdisj_P₃_P₂ : Disjoint V(P₃) V(P₂)
  · -- Subcase 2a: `P₃` is disjoint from `P₂`; reduce to `no_reduced_cross_of_two_in_W1`.
    have hkj₂_ne : k ≠ j₂ := by
      intro h
      subst h
      exact disjoint_left.mp hdisj_P₃_P₂ hP₃_ft.1.right_mem hP₂.right_mem
    have hP₁a_P₃ : V(P₁_a) ∩ V(P₃) = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPa, hxP₃⟩ => ?_, fun h => h ▸ ⟨hP₁a_path.right_mem, hP₃_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃) ∩ V(P₁) := ⟨hxP₃, hP₁a_le.vertexSet_mono hxPa⟩
      rwa [hP₃_ft.2.1, mem_singleton_iff] at hx_in
    have hP₁b_P₃ : V(P₁_b) ∩ V(P₃) = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPb, hxP₃⟩ => ?_, fun h => h ▸ ⟨hP₁b_path.left_mem, hP₃_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃) ∩ V(P₁) := ⟨hxP₃, hP₁b_le.vertexSet_mono hxPb⟩
      rwa [hP₃_ft.2.1, mem_singleton_iff] at hx_in
    rcases lt_or_gt_of_ne hkj₂_ne with hkj₂ | hj₂k
    · let P₁' := subgraphUnion (splitGraph S P s t) P₁_a P₃
      have hP₁'_path : IsGraphPathWithEnds (splitGraph S P s t) P₁' (L[i₁]'hi₁) (L[k]'hk) :=
        (hP₁a_path.mono hP₁.le).subgraphUnion hP₃_ft.1 hP₁a_P₃
      have hdisj' : Disjoint V(P₁') V(P₂) := by
        rw [vertexSet_subgraphUnion]
        exact Disjoint.union_left (hdisj.mono_left hP₁a_le.vertexSet_mono) hdisj_P₃_P₂
      have hP₁'_L : V(P₁') ∩ {x | x ∈ L} = {L[i₁]'hi₁, L[k]'hk} := by
        rw [vertexSet_subgraphUnion, union_inter_distrib_right, hP₁a_L, hP₃_L]
        ext x
        simp [L, or_comm]
      exact no_reduced_cross_of_two_in_W1 S hs ht hst hP hP_bar hnocross
        hi₁ hk hi₂ hj₂ h12 (by omega) hkj₂ hdisj' hP₁'_path hP₂ hP₁'_L hP₂_L hmk
    · let P₁'' := subgraphUnion (splitGraph S P s t) P₁_b P₃
      have hP₁''_path : IsGraphPathWithEnds (splitGraph S P s t) P₁'' (L[j₁]'hj₁) (L[k]'hk) :=
        (hP₁b_path.mono hP₁.le).symm.subgraphUnion hP₃_ft.1 hP₁b_P₃
      have hdisj'' : Disjoint V(P₂) V(P₁'') := by
        rw [vertexSet_subgraphUnion]
        exact Disjoint.union_right (hdisj.symm.mono_right hP₁b_le.vertexSet_mono) hdisj_P₃_P₂.symm
      have hP₁''_L : V(P₁'') ∩ {x | x ∈ L} = {L[j₁]'hj₁, L[k]'hk} := by
        rw [vertexSet_subgraphUnion, union_inter_distrib_right, hP₁b_L, hP₃_L]
        ext x
        simp [L, or_comm]
      exact no_reduced_cross_of_two_in_W1 S hs ht hst hP hP_bar hnocross
        hi₂ hj₂ hj₁ hk h21 (by omega) hj₂k hdisj'' hP₂ hP₁''_path hP₂_L hP₁''_L hmj₂
  · -- Subcase 2b: `P₃` meets `P₂`; construct a tripod in `(G, Ω)`.
    rw [not_disjoint_iff] at hdisj_P₃_P₂
    obtain ⟨z₀, hz₀P₃, hz₀P₂⟩ := hdisj_P₃_P₂
    obtain ⟨P₃_a, _, hP₃a_le, _, hP₃a_path, _, _, _, _⟩ := hP₃_ft.1.exists_split_at hz₀P₃
    obtain ⟨u', hu'P₁, v, hvP₂, P₃', hP₃'_le_a, hP₃'_ft⟩ :=
      (hP₃a_path.mono (hP₃_ft.1.le.trans (splitGraph_le S P s t))).exists_isFromToPathWithEnds
        huP₁ hz₀P₂
    have hP₃'_le : P₃' ≤ P₃ := hP₃'_le_a.trans hP₃a_le
    have hu'_eq : u = u' := by
      have : u' ∈ V(P₃) ∩ V(P₁) := ⟨hP₃'_le.vertexSet_mono hP₃'_ft.1.left_mem, hu'P₁⟩
      rw [hP₃_ft.2.1, mem_singleton_iff] at this
      exact this.symm
    subst hu'_eq
    have hdisj_P₃'_P : Disjoint V(P₃') V(P) :=
      hdisj_P₃_P.mono_left hP₃'_le.vertexSet_mono
    have hv_not_P : v ∉ V(P) := disjoint_left.mp hdisj_P₃'_P hP₃'_ft.1.right_mem
    have hv_ne_i₂ : v ≠ L[i₂]'hi₂ := fun h => hv_not_P (h ▸ hi₂P)
    have hP₁G : IsGraphPathWithEnds S.G P₁ (L[i₁]'hi₁) (L[j₁]'hj₁) :=
      hP₁.mono (splitGraph_le S P s t)
    have hP₂G : IsGraphPathWithEnds S.G P₂ (L[i₂]'hi₂) (L[j₂]'hj₂) :=
      hP₂.mono (splitGraph_le S P s t)
    obtain ⟨P₂', P₂'', hP₂'_le, hP₂''_le, hP₂'_path, hP₂''_path, hunion_P₂, hinter_P₂, _⟩ :=
      hP₂G.exists_split_at hvP₂
    have hP₂_V : V(P₂') ∪ V(P₂'') = V(P₂) := by
      rw [← vertexSet_subgraphUnion P₂ P₂' P₂'', hunion_P₂]
    have hP₂''_L : V(P₂'') ∩ {x | x ∈ L} = {L[j₂]'hj₂} :=
      inter_right_of_split hP₂''_le hinter_P₂ hP₂'_path.left_mem hP₂''_path.right_mem hv_ne_i₂ hP₂_L
    -- Four subpaths of `P` along `[0, i₁]`, `[i₁, i₂]`, `[i₂, j₁]`, `[j₁, m - 1]`.
    have hm2 : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
    have hm_pred : m - 1 < m := by omega
    obtain ⟨Q_0_i₁, hQ0_le, hQ0_path, hVQ0⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (Nat.zero_le i₁) (by omega)
    obtain ⟨Q_i₁_i₂, hQ12_le, hQ12_path, hVQ12⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (by omega : i₁ ≤ i₂) (by omega)
    obtain ⟨Q_i₂_j₁, hQ21_le, hQ21_path, hVQ21⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (by omega : i₂ ≤ j₁) hj₁m
    obtain ⟨Q_j₁_m, hQjm_le, hQjm_path, hVQjm⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (by omega : j₁ ≤ m - 1) hm_pred
    -- Build the three theta paths `T₁, T₂, T₃` between `u` and `L[i₂]`.
    let T₁ := subgraphUnion S.G P₁_a Q_i₁_i₂
    let T₂ := subgraphUnion S.G P₁_b Q_i₂_j₁
    let T₃ := subgraphUnion S.G P₃' P₂'
    have hP₁a_Q12 : V(P₁_a) ∩ V(Q_i₁_i₂) = {L[i₁]'hi₁} := by
      rw [inter_comm]
      exact inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar (by omega) hi₁ hVQ12
        hP₁a_L ⟨le_rfl, by omega⟩
    have hP₁b_Q21 : V(P₁_b) ∩ V(Q_i₂_j₁) = {L[j₁]'hj₁} := by
      rw [inter_comm]
      exact inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar hj₁m hj₁ hVQ21
        hP₁b_L ⟨by omega, le_rfl⟩
    have hP₃'_P₂' : V(P₃') ∩ V(P₂') = {v} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxP₃', hxP₂'⟩ => ?_, fun h => h ▸ ⟨hP₃'_ft.1.right_mem, hP₂'_path.right_mem⟩⟩
      have hx_in : x ∈ V(P₃') ∩ V(P₂) := ⟨hxP₃', hP₂'_le.vertexSet_mono hxP₂'⟩
      rwa [hP₃'_ft.2.2, mem_singleton_iff] at hx_in
    have hT₁_path : IsGraphPathWithEnds S.G T₁ u (L[i₂]'hi₂) :=
      (hP₁a_path.mono hP₁G.le).symm.subgraphUnion hQ12_path hP₁a_Q12
    have hT₂_path : IsGraphPathWithEnds S.G T₂ u (L[i₂]'hi₂) :=
      (hP₁b_path.mono hP₁G.le).subgraphUnion hQ21_path.symm hP₁b_Q21
    have hT₃_path : IsGraphPathWithEnds S.G T₃ u (L[i₂]'hi₂) :=
      hP₃'_ft.1.subgraphUnion (hP₂'_path.mono hP₂G.le).symm hP₃'_P₂'
    have hu_ne_i₂ : u ≠ L[i₂]'hi₂ := fun h => hu_not_P (h ▸ hi₂P)
    -- Disjointness facts for the components of `T₁, T₂, T₃`.
    have hdisj_P₁a_Q21 : Disjoint V(P₁_a) V(Q_i₂_j₁) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hj₁m hi₁ hVQ21 hP₁a_L (by omega)
    have hdisj_P₁b_Q12 : Disjoint V(P₁_b) V(Q_i₁_i₂) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar (by omega) hj₁ hVQ12 hP₁b_L
        (by omega)
    have hQ12_Q21 : V(Q_i₁_i₂) ∩ V(Q_i₂_j₁) = {L[i₂]'hi₂} :=
      inter_subpath_P_subpath_P_eq_singleton S hs ht hst hP hP_bar (by omega) (by omega) hj₁m
        hVQ12 hVQ21
    have hP₁a_P₃' : V(P₁_a) ∩ V(P₃') = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPa, hxP₃'⟩ => ?_, fun h => h ▸ ⟨hP₁a_path.right_mem, hP₃'_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃') ∩ V(P₁) := ⟨hxP₃', hP₁a_le.vertexSet_mono hxPa⟩
      rwa [hP₃'_ft.2.1, mem_singleton_iff] at hx_in
    have hP₁b_P₃' : V(P₁_b) ∩ V(P₃') = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPb, hxP₃'⟩ => ?_, fun h => h ▸ ⟨hP₁b_path.left_mem, hP₃'_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃') ∩ V(P₁) := ⟨hxP₃', hP₁b_le.vertexSet_mono hxPb⟩
      rwa [hP₃'_ft.2.1, mem_singleton_iff] at hx_in
    have hQ12_P₂' : V(Q_i₁_i₂) ∩ V(P₂') = {L[i₂]'hi₂} := by
      have hQ12_P₂ : V(Q_i₁_i₂) ∩ V(P₂) = {L[i₂]'hi₂} :=
        inter_subpath_P_eq_left_of_inter_pair S hs ht hst hP hP_bar (by omega) hi₂ hj₂ hVQ12 hP₂_L
          ⟨by omega, le_rfl⟩ (by omega)
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxQ, hxP₂'⟩ => ?_, fun h => h ▸ ⟨hQ12_path.right_mem, hP₂'_path.left_mem⟩⟩
      have hx_in : x ∈ V(Q_i₁_i₂) ∩ V(P₂) := ⟨hxQ, hP₂'_le.vertexSet_mono hxP₂'⟩
      rwa [hQ12_P₂, mem_singleton_iff] at hx_in
    have hQ21_P₂' : V(Q_i₂_j₁) ∩ V(P₂') = {L[i₂]'hi₂} := by
      have hQ21_P₂ : V(Q_i₂_j₁) ∩ V(P₂) = {L[i₂]'hi₂} :=
        inter_subpath_P_eq_left_of_inter_pair S hs ht hst hP hP_bar hj₁m hi₂ hj₂ hVQ21 hP₂_L
          ⟨le_rfl, by omega⟩ (by omega)
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxQ, hxP₂'⟩ => ?_, fun h => h ▸ ⟨hQ21_path.left_mem, hP₂'_path.left_mem⟩⟩
      have hx_in : x ∈ V(Q_i₂_j₁) ∩ V(P₂) := ⟨hxQ, hP₂'_le.vertexSet_mono hxP₂'⟩
      rwa [hQ21_P₂, mem_singleton_iff] at hx_in
    have hinter_T12 : V(T₁) ∩ V(T₂) = {u, L[i₂]'hi₂} := by
      ext x
      simp only [T₁, T₂, vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxPa | hxQ12, hxPb | hxQ21⟩
        · have hx_in : x ∈ V(P₁_a) ∩ V(P₁_b) := ⟨hxPa, hxPb⟩
          rw [hinter_P₁, mem_singleton_iff] at hx_in
          exact Or.inl hx_in
        · exact (disjoint_left.mp hdisj_P₁a_Q21 hxPa hxQ21).elim
        · exact (disjoint_left.mp hdisj_P₁b_Q12 hxPb hxQ12).elim
        · have hx_in : x ∈ V(Q_i₁_i₂) ∩ V(Q_i₂_j₁) := ⟨hxQ12, hxQ21⟩
          rw [hQ12_Q21, mem_singleton_iff] at hx_in
          exact Or.inr hx_in
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hP₁a_path.right_mem, Or.inl hP₁b_path.left_mem⟩
        · exact ⟨Or.inr hQ12_path.right_mem, Or.inr hQ21_path.left_mem⟩
    have hinter_T13 : V(T₁) ∩ V(T₃) = {u, L[i₂]'hi₂} := by
      ext x
      simp only [T₁, T₃, vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxPa | hxQ12, hxP₃' | hxP₂'⟩
        · have hx_in : x ∈ V(P₁_a) ∩ V(P₃') := ⟨hxPa, hxP₃'⟩
          rw [hP₁a_P₃', mem_singleton_iff] at hx_in
          exact Or.inl hx_in
        · exact (disjoint_left.mp hdisj (hP₁a_le.vertexSet_mono hxPa)
            (hP₂'_le.vertexSet_mono hxP₂')).elim
        · exact (disjoint_left.mp hdisj_P₃'_P hxP₃' (hQ12_le.vertexSet_mono hxQ12)).elim
        · have hx_in : x ∈ V(Q_i₁_i₂) ∩ V(P₂') := ⟨hxQ12, hxP₂'⟩
          rw [hQ12_P₂', mem_singleton_iff] at hx_in
          exact Or.inr hx_in
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hP₁a_path.right_mem, Or.inl hP₃'_ft.1.left_mem⟩
        · exact ⟨Or.inr hQ12_path.right_mem, Or.inr hP₂'_path.left_mem⟩
    have hinter_T23 : V(T₂) ∩ V(T₃) = {u, L[i₂]'hi₂} := by
      ext x
      simp only [T₂, T₃, vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxPb | hxQ21, hxP₃' | hxP₂'⟩
        · have hx_in : x ∈ V(P₁_b) ∩ V(P₃') := ⟨hxPb, hxP₃'⟩
          rw [hP₁b_P₃', mem_singleton_iff] at hx_in
          exact Or.inl hx_in
        · exact (disjoint_left.mp hdisj (hP₁b_le.vertexSet_mono hxPb)
            (hP₂'_le.vertexSet_mono hxP₂')).elim
        · exact (disjoint_left.mp hdisj_P₃'_P hxP₃' (hQ21_le.vertexSet_mono hxQ21)).elim
        · have hx_in : x ∈ V(Q_i₂_j₁) ∩ V(P₂') := ⟨hxQ21, hxP₂'⟩
          rw [hQ21_P₂', mem_singleton_iff] at hx_in
          exact Or.inr hx_in
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hP₁b_path.left_mem, Or.inl hP₃'_ft.1.left_mem⟩
        · exact ⟨Or.inr hQ21_path.left_mem, Or.inr hP₂'_path.left_mem⟩
    -- Internal vertices `L[i₁] ∈ V(T₁) \ {u, L[i₂]}`, `L[j₁] ∈ V(T₂) \ {u, L[i₂]}`,
    -- `v ∈ V(T₃) \ {u, L[i₂]}`.
    have hs₁_int : L[i₁]'hi₁ ∈ V(T₁) \ {u, L[i₂]'hi₂} := by
      refine ⟨Or.inl hP₁a_path.left_mem, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hu_ne_i₁.symm, fun h => by have := nodup_getElem_inj hnd hi₁ hi₂ h; omega⟩
    have hs₂_int : L[j₁]'hj₁ ∈ V(T₂) \ {u, L[i₂]'hi₂} := by
      refine ⟨Or.inl hP₁b_path.right_mem, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hu_ne_j₁.symm, fun h => by have := nodup_getElem_inj hnd hj₁ hi₂ h; omega⟩
    have hs₃_int : v ∈ V(T₃) \ {u, L[i₂]'hi₂} := by
      refine ⟨Or.inl hP₃'_ft.1.right_mem, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => disjoint_left.mp hdisj huP₁ (h ▸ hvP₂), hv_ne_i₂⟩
    -- Three legs `Q_0_i₁` (`L[i₁] → t`), `Q_j₁_m` (`L[j₁] → s`), `P₂''` (`v → L[j₂]`).
    let X_T := V(T₁) ∪ V(T₂) ∪ V(T₃)
    have hR₁_path : IsGraphPathWithEnds S.G Q_0_i₁ (L[i₁]'hi₁) t := by
      have h := hQ0_path.symm
      rwa [getElem_splitList_zero S hs ht hP] at h
    have hR₂_path : IsGraphPathWithEnds S.G Q_j₁_m (L[j₁]'hj₁) s := by
      have h := hQjm_path
      rwa [getElem_splitList_pred S hs ht hP] at h
    have hR₃_path : IsGraphPathWithEnds S.G P₂'' v (L[j₂]'hj₂) :=
      hP₂''_path.mono hP₂G.le
    have hQ0_bar : V(Q_0_i₁) ∩ S.Ω.bar = {t} :=
      subpath_P_inter_bar_eq_t S hs ht hst hP hP_bar (by omega) hQ0_le hVQ0
    have hQjm_bar : V(Q_j₁_m) ∩ S.Ω.bar = {s} :=
      subpath_P_inter_bar_eq_s S hs ht hst hP hP_bar (by omega) (by omega) hQjm_le hVQjm
    have hj₂_bar : L[j₂]'hj₂ ∈ S.Ω.bar :=
      ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hj₂).mpr hmj₂).1.1
    have hP₂''_bar : V(P₂'') ∩ S.Ω.bar = {L[j₂]'hj₂} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxP₂'', hx_bar⟩ => ?_, fun h => h ▸ ⟨hP₂''_path.right_mem, hj₂_bar⟩⟩
      have hxG₁ : x ∈ V(splitGraph S P s t) :=
        hP₂.le.vertexSet_mono (hP₂''_le.vertexSet_mono hxP₂'')
      have hxL : x ∈ {y | y ∈ L} :=
        vertexSet_splitGraph_inter_bar_subset_splitList S hs ht hst hP ⟨hxG₁, hx_bar⟩
      have hx_in : x ∈ V(P₂'') ∩ {y | y ∈ L} := ⟨hxP₂'', hxL⟩
      rwa [hP₂''_L, mem_singleton_iff] at hx_in
    -- Intersections of `Q_0_i₁`, `Q_j₁_m`, `P₂''` with `X_T`.
    have hQ0_P₁a : V(Q_0_i₁) ∩ V(P₁_a) = {L[i₁]'hi₁} :=
      inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar (by omega) hi₁ hVQ0
        hP₁a_L ⟨Nat.zero_le i₁, le_rfl⟩
    have hQ0_Q12 : V(Q_0_i₁) ∩ V(Q_i₁_i₂) = {L[i₁]'hi₁} :=
      inter_subpath_P_subpath_P_eq_singleton S hs ht hst hP hP_bar (Nat.zero_le i₁)
        (by omega) (by omega) hVQ0 hVQ12
    have hdisj_Q0_P₁b : Disjoint V(P₁_b) V(Q_0_i₁) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar (by omega) hj₁ hVQ0 hP₁b_L
        (by omega)
    have hdisj_Q0_Q21 : Disjoint V(Q_0_i₁) V(Q_i₂_j₁) :=
      disjoint_subpath_P_subpath_P S hs ht hst hP hP_bar hj₁m h12 hVQ0 hVQ21
    have hdisj_Q0_P₂ : Disjoint V(P₂) V(Q_0_i₁) :=
      disjoint_subpath_P_of_inter_pair S hs ht hst hP hP_bar (by omega) hi₂ hj₂ hVQ0 hP₂_L
        (by omega) (by omega)
    have hQ0_XT : V(Q_0_i₁) ∩ X_T = {L[i₁]'hi₁} := by
      ext x
      simp only [X_T, T₁, T₂, T₃, vertexSet_subgraphUnion, mem_inter_iff, mem_union,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxQ0, ((hxPa | hxQ12) | (hxPb | hxQ21)) | (hxP₃' | hxP₂')⟩
        · have hx_in : x ∈ V(Q_0_i₁) ∩ V(P₁_a) := ⟨hxQ0, hxPa⟩
          rwa [hQ0_P₁a, mem_singleton_iff] at hx_in
        · have hx_in : x ∈ V(Q_0_i₁) ∩ V(Q_i₁_i₂) := ⟨hxQ0, hxQ12⟩
          rwa [hQ0_Q12, mem_singleton_iff] at hx_in
        · exact (disjoint_left.mp hdisj_Q0_P₁b hxPb hxQ0).elim
        · exact (disjoint_left.mp hdisj_Q0_Q21 hxQ0 hxQ21).elim
        · exact (disjoint_left.mp hdisj_P₃'_P hxP₃' (hQ0_le.vertexSet_mono hxQ0)).elim
        · exact (disjoint_left.mp hdisj_Q0_P₂ (hP₂'_le.vertexSet_mono hxP₂') hxQ0).elim
      · rintro rfl
        exact ⟨hR₁_path.left_mem, Or.inl (Or.inl (Or.inl hP₁a_path.left_mem))⟩
    have hdisj_Qjm_P₁a : Disjoint V(P₁_a) V(Q_j₁_m) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hm_pred hi₁ hVQjm hP₁a_L
        (by omega)
    have hdisj_Qjm_Q12 : Disjoint V(Q_i₁_i₂) V(Q_j₁_m) :=
      disjoint_subpath_P_subpath_P S hs ht hst hP hP_bar hm_pred h21 hVQ12 hVQjm
    have hQjm_P₁b : V(Q_j₁_m) ∩ V(P₁_b) = {L[j₁]'hj₁} :=
      inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar hm_pred hj₁ hVQjm hP₁b_L
        ⟨le_rfl, by omega⟩
    have hQ21_Qjm : V(Q_i₂_j₁) ∩ V(Q_j₁_m) = {L[j₁]'hj₁} :=
      inter_subpath_P_subpath_P_eq_singleton S hs ht hst hP hP_bar (by omega) (by omega) hm_pred
        hVQ21 hVQjm
    have hdisj_Qjm_P₂ : Disjoint V(P₂) V(Q_j₁_m) :=
      disjoint_subpath_P_of_inter_pair S hs ht hst hP hP_bar hm_pred hi₂ hj₂ hVQjm hP₂_L
        (by omega) (by omega)
    have hQjm_XT : V(Q_j₁_m) ∩ X_T = {L[j₁]'hj₁} := by
      ext x
      simp only [X_T, T₁, T₂, T₃, vertexSet_subgraphUnion, mem_inter_iff, mem_union,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxQjm, ((hxPa | hxQ12) | (hxPb | hxQ21)) | (hxP₃' | hxP₂')⟩
        · exact (disjoint_left.mp hdisj_Qjm_P₁a hxPa hxQjm).elim
        · exact (disjoint_left.mp hdisj_Qjm_Q12 hxQ12 hxQjm).elim
        · have hx_in : x ∈ V(Q_j₁_m) ∩ V(P₁_b) := ⟨hxQjm, hxPb⟩
          rwa [hQjm_P₁b, mem_singleton_iff] at hx_in
        · have hx_in : x ∈ V(Q_i₂_j₁) ∩ V(Q_j₁_m) := ⟨hxQ21, hxQjm⟩
          rwa [hQ21_Qjm, mem_singleton_iff] at hx_in
        · exact (disjoint_left.mp hdisj_P₃'_P hxP₃' (hQjm_le.vertexSet_mono hxQjm)).elim
        · exact (disjoint_left.mp hdisj_Qjm_P₂ (hP₂'_le.vertexSet_mono hxP₂') hxQjm).elim
      · rintro rfl
        exact ⟨hR₂_path.left_mem, Or.inl (Or.inr (Or.inl hP₁b_path.right_mem))⟩
    have hdisj_P₂''_Q12 : Disjoint V(P₂'') V(Q_i₁_i₂) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar (by omega) hj₂ hVQ12 hP₂''_L
        (by omega)
    have hdisj_P₂''_Q21 : Disjoint V(P₂'') V(Q_i₂_j₁) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hj₁m hj₂ hVQ21 hP₂''_L
        (by omega)
    have hP₂''_XT : V(P₂'') ∩ X_T = {v} := by
      ext x
      simp only [X_T, T₁, T₂, T₃, vertexSet_subgraphUnion, mem_inter_iff, mem_union,
        mem_singleton_iff]
      constructor
      · rintro ⟨hxP₂'', ((hxPa | hxQ12) | (hxPb | hxQ21)) | (hxP₃' | hxP₂')⟩
        · exact (disjoint_left.mp hdisj (hP₁a_le.vertexSet_mono hxPa)
            (hP₂''_le.vertexSet_mono hxP₂'')).elim
        · exact (disjoint_left.mp hdisj_P₂''_Q12 hxP₂'' hxQ12).elim
        · exact (disjoint_left.mp hdisj (hP₁b_le.vertexSet_mono hxPb)
            (hP₂''_le.vertexSet_mono hxP₂'')).elim
        · exact (disjoint_left.mp hdisj_P₂''_Q21 hxP₂'' hxQ21).elim
        · have hx_in : x ∈ V(P₃') ∩ V(P₂) := ⟨hxP₃', hP₂''_le.vertexSet_mono hxP₂''⟩
          rwa [hP₃'_ft.2.2, mem_singleton_iff] at hx_in
        · have hx_in : x ∈ V(P₂') ∩ V(P₂'') := ⟨hxP₂', hxP₂''⟩
          rwa [hinter_P₂, mem_singleton_iff] at hx_in
      · rintro rfl
        exact ⟨hR₃_path.left_mem, Or.inr (Or.inl hP₃'_ft.1.right_mem)⟩
    have hd_R12 : Disjoint V(Q_0_i₁) V(Q_j₁_m) :=
      disjoint_subpath_P_subpath_P S hs ht hst hP hP_bar hm_pred (by omega) hVQ0 hVQjm
    have hd_R13 : Disjoint V(Q_0_i₁) V(P₂'') :=
      hdisj_Q0_P₂.symm.mono_right hP₂''_le.vertexSet_mono
    have hd_R23 : Disjoint V(Q_j₁_m) V(P₂'') :=
      hdisj_Qjm_P₂.symm.mono_right hP₂''_le.vertexSet_mono
    have hs12_ne : L[i₁]'hi₁ ≠ L[j₁]'hj₁ := hij₁_ne
    have hs13_ne : L[i₁]'hi₁ ≠ v := fun h => hv_not_P (h ▸ hi₁P)
    have hs23_ne : L[j₁]'hj₁ ≠ v := fun h => hv_not_P (h ▸ hj₁P)
    have hred : RedirectsTo S.G X_T S.Ω.bar {L[i₁]'hi₁, L[j₁]'hj₁, v} {t, s, L[j₂]'hj₂} :=
      redirectsTo_of_three_disjoint_paths
        (Or.inl (Or.inl hs₁_int.1)) (Or.inl (Or.inr hs₂_int.1)) (Or.inr hs₃_int.1)
        ht hs hj₂_bar hs12_ne hs13_ne hs23_ne
        ⟨hR₁_path, hQ0_XT, hQ0_bar⟩ ⟨hR₂_path, hQjm_XT, hQjm_bar⟩ ⟨hR₃_path, hP₂''_XT, hP₂''_bar⟩
        hd_R12 hd_R13 hd_R23
    exact hnotripod ⟨T₁, T₂, T₃, u, L[i₂]'hi₂, hu_ne_i₂, hT₁_path, hT₂_path, hT₃_path,
      hinter_T12, hinter_T13, hinter_T23,
      L[i₁]'hi₁, hs₁_int, L[j₁]'hj₁, hs₂_int, v, hs₃_int,
      t, ht, s, hs, L[j₂]'hj₂, hj₂_bar, hred⟩

/-- Case `r = 0` of `(2.4)` (`lemma_2_4_no_cross`): no reduced cross `(P₁, P₂)` in `(G₁, Ω₁)`
with indices `0 ≤ i₁ < i₂ < j₁ < j₂ < L.length` can have `j₂ < m`. -/
theorem no_reduced_cross_of_zero_in_W1 (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hP_ind : P ≤i S.G)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃)
    {P₁ P₂ : Graph α β} {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < (splitList S hs ht hP).length)
    (hj₁ : j₁ < (splitList S hs ht hP).length)
    (hi₂ : i₂ < (splitList S hs ht hP).length)
    (hj₂ : j₂ < (splitList S hs ht hP).length)
    (h12 : i₁ < i₂) (h21 : i₂ < j₁) (h12' : j₁ < j₂)
    (hdisj : Disjoint V(P₁) V(P₂))
    (hP₁ : IsGraphPathWithEnds (splitGraph S P s t) P₁
      ((splitList S hs ht hP)[i₁]'hi₁) ((splitList S hs ht hP)[j₁]'hj₁))
    (hP₂ : IsGraphPathWithEnds (splitGraph S P s t) P₂
      ((splitList S hs ht hP)[i₂]'hi₂) ((splitList S hs ht hP)[j₂]'hj₂))
    (hP₁_L : V(P₁) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₁]'hi₁, (splitList S hs ht hP)[j₁]'hj₁})
    (hP₂_L : V(P₂) ∩ {x | x ∈ splitList S hs ht hP} =
      {(splitList S hs ht hP)[i₂]'hi₂, (splitList S hs ht hP)[j₂]'hj₂})
    (hj₂m : j₂ < (pathWalkTS hP).support.length) :
    False := by
  let L := splitList S hs ht hP
  have hnd := nodup_splitList S hs ht hst hP hP_bar
  have hij₁_ne : L[i₁]'hi₁ ≠ L[j₁]'hj₁ := fun h => by
    have := nodup_getElem_inj hnd hi₁ hj₁ h; omega
  obtain ⟨u₀, hu₀P₁, hu₀H₁⟩ :=
    exists_vertex_in_splitSide_of_path_in_splitGraph S hs ht hst hP hP_ind hcatch hnocross
      hP₁ hij₁_ne
  obtain ⟨u, hu_union, k, hk, P₃, _, hmk, hdisj_P₃_P, hP₃_ft, hP₃_L, _⟩ :=
    exists_fromToPath_in_splitSide S hs ht hst hP hnocross
      (X := V(P₁) ∪ V(P₂)) (Or.inl hu₀P₁) hu₀H₁
  have hu_not_P : u ∉ V(P) := disjoint_left.mp hdisj_P₃_P hP₃_ft.1.left_mem
  rcases hu_union with huP₁ | huP₂
  -- `u ∈ V(P₁)`: replace `L[i₁]` by `L[k]` (using `P₁_b ∪ P₃`) and contradict
  -- `no_reduced_cross_of_one_in_W1`.
  · have hi₁P : L[i₁]'hi₁ ∈ V(P) :=
      (getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hi₁).mpr (by omega)
    have hu_ne_i₁ : u ≠ L[i₁]'hi₁ := fun h => hu_not_P (h ▸ hi₁P)
    obtain ⟨P₁_a, P₁_b, _, hP₁b_le, hP₁a_path, hP₁b_path, _, hinter_P₁, _⟩ :=
      hP₁.exists_split_at huP₁
    have hP₁b_L : V(P₁_b) ∩ {x | x ∈ L} = {L[j₁]'hj₁} :=
      inter_right_of_split hP₁b_le hinter_P₁ hP₁a_path.left_mem hP₁b_path.right_mem hu_ne_i₁ hP₁_L
    have hP₁b_P₃ : V(P₁_b) ∩ V(P₃) = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPb, hxP₃⟩ => ?_, fun h => h ▸ ⟨hP₁b_path.left_mem, hP₃_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃) ∩ (V(P₁) ∪ V(P₂)) := ⟨hxP₃, Or.inl (hP₁b_le.vertexSet_mono hxPb)⟩
      rwa [hP₃_ft.2.1, mem_singleton_iff] at hx_in
    have hdisj_P₃_P₂ : Disjoint V(P₃) V(P₂) := by
      rw [disjoint_left]
      intro x hxP₃ hxP₂
      have hx_in : x ∈ V(P₃) ∩ (V(P₁) ∪ V(P₂)) := ⟨hxP₃, Or.inr hxP₂⟩
      rw [hP₃_ft.2.1, mem_singleton_iff] at hx_in
      subst hx_in
      exact disjoint_left.mp hdisj huP₁ hxP₂
    let P₁' := subgraphUnion (splitGraph S P s t) P₁_b P₃
    have hP₁'_path : IsGraphPathWithEnds (splitGraph S P s t) P₁' (L[j₁]'hj₁) (L[k]'hk) :=
      (hP₁b_path.mono hP₁.le).symm.subgraphUnion hP₃_ft.1 hP₁b_P₃
    have hdisj' : Disjoint V(P₂) V(P₁') := by
      rw [vertexSet_subgraphUnion]
      exact Disjoint.union_right (hdisj.symm.mono_right hP₁b_le.vertexSet_mono) hdisj_P₃_P₂.symm
    have hP₁'_L : V(P₁') ∩ {x | x ∈ L} = {L[j₁]'hj₁, L[k]'hk} := by
      rw [vertexSet_subgraphUnion, union_inter_distrib_right, hP₁b_L, hP₃_L]
      ext x
      simp [L, or_comm]
    exact no_reduced_cross_of_one_in_W1 S hs ht hst hP hP_ind hP_bar hcatch hnocross hnotripod
      hi₂ hj₂ hj₁ hk h21 h12' hdisj' hP₂ hP₁'_path hP₂_L hP₁'_L hj₂m hmk
  · -- `u ∈ V(P₂)`: replace `L[j₂]` by `L[k]` and contradict `no_reduced_cross_of_one_in_W1`.
    have hj₂P : L[j₂]'hj₂ ∈ V(P) :=
      (getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hj₂).mpr hj₂m
    have hu_ne_j₂ : u ≠ L[j₂]'hj₂ := fun h => hu_not_P (h ▸ hj₂P)
    obtain ⟨P₂_a, P₂_b, hP₂a_le, _, hP₂a_path, hP₂b_path, _, hinter_P₂, _⟩ :=
      hP₂.exists_split_at huP₂
    have hP₂a_L : V(P₂_a) ∩ {x | x ∈ L} = {L[i₂]'hi₂} :=
      inter_left_of_split hP₂a_le hinter_P₂ hP₂a_path.left_mem hP₂b_path.right_mem hu_ne_j₂ hP₂_L
    have hP₂a_P₃ : V(P₂_a) ∩ V(P₃) = {u} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxPa, hxP₃⟩ => ?_, fun h => h ▸ ⟨hP₂a_path.right_mem, hP₃_ft.1.left_mem⟩⟩
      have hx_in : x ∈ V(P₃) ∩ (V(P₁) ∪ V(P₂)) := ⟨hxP₃, Or.inr (hP₂a_le.vertexSet_mono hxPa)⟩
      rwa [hP₃_ft.2.1, mem_singleton_iff] at hx_in
    have hdisj_P₁_P₃ : Disjoint V(P₁) V(P₃) := by
      rw [disjoint_left]
      intro x hxP₁ hxP₃
      have hx_in : x ∈ V(P₃) ∩ (V(P₁) ∪ V(P₂)) := ⟨hxP₃, Or.inl hxP₁⟩
      rw [hP₃_ft.2.1, mem_singleton_iff] at hx_in
      subst hx_in
      exact disjoint_left.mp hdisj hxP₁ huP₂
    let P₂' := subgraphUnion (splitGraph S P s t) P₂_a P₃
    have hP₂'_path : IsGraphPathWithEnds (splitGraph S P s t) P₂' (L[i₂]'hi₂) (L[k]'hk) :=
      (hP₂a_path.mono hP₂.le).subgraphUnion hP₃_ft.1 hP₂a_P₃
    have hdisj' : Disjoint V(P₁) V(P₂') := by
      rw [vertexSet_subgraphUnion]
      exact Disjoint.union_right (hdisj.mono_right hP₂a_le.vertexSet_mono) hdisj_P₁_P₃
    have hP₂'_L : V(P₂') ∩ {x | x ∈ L} = {L[i₂]'hi₂, L[k]'hk} := by
      rw [vertexSet_subgraphUnion, union_inter_distrib_right, hP₂a_L, hP₃_L]
      ext x
      simp [L, or_comm]
    exact no_reduced_cross_of_one_in_W1 S hs ht hst hP hP_ind hP_bar hcatch hnocross hnotripod
      hi₁ hj₁ hi₂ hk h12 h21 hdisj' hP₁ hP₂'_path hP₁_L hP₂'_L (by omega) hmk

/-- **Graph Minors IX, (2.4)** (page 46):
"We claim also that $(G_1, \Omega_1)$ has no cross." -/
theorem lemma_2_4_no_cross (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hP_ind : P ≤i S.G)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    ¬ ∃ Q₁ Q₂ : Graph α β, (splitSociety S hs ht hst hP hP_bar hnocross).IsCross Q₁ Q₂ := by
  rintro ⟨Q₁, Q₂, hcross⟩
  obtain ⟨P₁, P₂, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂,
      h12, h21, h12', hdisj, hP₁, hP₂, hP₁_L, hP₂_L⟩ :=
    exists_ordered_reduced_cross_of_ofNodupList
      (nodup_splitList S hs ht hst hP hP_bar) (splitList_ne_nil S hs ht hP)
      rfl rfl hcross
  let m := (pathWalkTS hP).support.length
  by_cases hmj₁ : m ≤ j₁
  · exact no_reduced_cross_of_two_in_W1 S hs ht hst hP hP_bar hnocross
      hi₁ hj₁ hi₂ hj₂ h12 h21 h12' hdisj hP₁ hP₂ hP₁_L hP₂_L hmj₁
  · by_cases hmj₂ : m ≤ j₂
    · exact no_reduced_cross_of_one_in_W1 S hs ht hst hP hP_ind hP_bar hcatch hnocross hnotripod
        hi₁ hj₁ hi₂ hj₂ h12 h21 hdisj hP₁ hP₂ hP₁_L hP₂_L (Nat.lt_of_not_ge hmj₁) hmj₂
    · exact no_reduced_cross_of_zero_in_W1 S hs ht hst hP hP_ind hP_bar hcatch hnocross hnotripod
        hi₁ hj₁ hi₂ hj₂ h12 h21 h12' hdisj hP₁ hP₂ hP₁_L hP₂_L (Nat.lt_of_not_ge hmj₂)

/-! ## Showing `(G₁, Ω₁)` Has No Tripod (`lemma_2_4_no_tripod`) -/

/-- Every walk `W` in `G` from `a ∈ V(A₁)` to `b ∈ V(A₂)` across a separation `(A₁, A₂)` of `G`
contains a vertex of `V(A₁) ∩ V(A₂)`. -/
theorem exists_mem_inter_of_isGraphSeparation_of_walk {G A₁ A₂ : Graph α β}
    (hsep : IsGraphSeparation G A₁ A₂) {a b : α} (W : GraphWalk G a b)
    (ha : a ∈ V(A₁)) (hb : b ∈ V(A₂)) :
    ∃ v ∈ W.support, v ∈ V(A₁) ∩ V(A₂) := by
  induction W with
  | @nil a _ => exact ⟨a, by simp, ha, hb⟩
  | @cons a w b e hlink W' ih =>
    have he : e ∈ E(A₁) ∪ E(A₂) := hsep.2.2.2.1 ▸ hlink.edge_mem
    rcases he with he₁ | he₂
    · have hw : w ∈ V(A₁) := ((hsep.1.isLink_iff he₁).mpr hlink).right_mem
      obtain ⟨v, hvW', hv⟩ := ih hw hb
      exact ⟨v, List.mem_cons_of_mem a hvW', hv⟩
    · have ha₂ : a ∈ V(A₂) := ((hsep.2.1.isLink_iff he₂).mpr hlink).left_mem
      exact ⟨a, by simp, ha, ha₂⟩

theorem exists_mem_inter_of_isGraphSeparation_of_path {G A₁ A₂ Q : Graph α β}
    (hsep : IsGraphSeparation G A₁ A₂) {a b : α} (hQ : IsGraphPathWithEnds G Q a b)
    (ha : a ∈ V(A₁)) (hb : b ∈ V(A₂)) :
    ∃ v ∈ V(Q), v ∈ V(A₁) ∩ V(A₂) := by
  obtain ⟨W, _, hV, _⟩ := hQ.2
  obtain ⟨W', hsupp, _⟩ := exists_walk_up_of_le hQ.1 W
  obtain ⟨v, hvW', hv⟩ := exists_mem_inter_of_isGraphSeparation_of_walk hsep W' ha hb
  refine ⟨v, ?_, hv⟩
  rw [hV, mem_ofPred_eq, ← hsupp]
  exact hvW'

/-- Given a separation `(A₁, A₂)` of `G` with `X ⊆ V(A₁)`, `Y ⊆ V(A₂)`, `V(A₂).Finite`, and
`(V(A₁) ∩ V(A₂)).ncard ≤ 3`, and three pairwise disjoint `X → Y` paths `Q₁, Q₂, Q₃` in `G` from
`s₁, s₂, s₃ ∈ X` to `t₁, t₂, t₃ ∈ Y`, every vertex of `V(A₁) ∩ V(A₂)` lies in
`V(Q₁) ∪ V(Q₂) ∪ V(Q₃)`, and every vertex of `X ∩ Y` lies in `{t₁, t₂, t₃}`. -/
theorem sep_subset_and_inter_subset_of_three_legs {α : Type u} {β : Type v}
    {G A₁ A₂ Q₁ Q₂ Q₃ : Graph α β} {X Y : Set α} {s₁ s₂ s₃ t₁ t₂ t₃ : α}
    (hsep : IsGraphSeparation G A₁ A₂) (hfin : V(A₂).Finite)
    (hX_A₁ : X ⊆ V(A₁)) (hY_A₂ : Y ⊆ V(A₂))
    (hcard_le : (V(A₁) ∩ V(A₂)).ncard ≤ 3)
    (hQ₁ : IsFromToPathWithEnds G Q₁ X Y s₁ t₁)
    (hQ₂ : IsFromToPathWithEnds G Q₂ X Y s₂ t₂)
    (hQ₃ : IsFromToPathWithEnds G Q₃ X Y s₃ t₃)
    (hd12 : Disjoint V(Q₁) V(Q₂))
    (hd13 : Disjoint V(Q₁) V(Q₃))
    (hd23 : Disjoint V(Q₂) V(Q₃)) :
    V(A₁) ∩ V(A₂) ⊆ V(Q₁) ∪ V(Q₂) ∪ V(Q₃) ∧
    X ∩ Y ⊆ {t₁, t₂, t₃} := by
  obtain ⟨v₁, hv₁Q, hv₁S⟩ := exists_mem_inter_of_isGraphSeparation_of_path hsep hQ₁.1
    (hX_A₁ hQ₁.left_mem_X) (hY_A₂ hQ₁.right_mem_Y)
  obtain ⟨v₂, hv₂Q, hv₂S⟩ := exists_mem_inter_of_isGraphSeparation_of_path hsep hQ₂.1
    (hX_A₁ hQ₂.left_mem_X) (hY_A₂ hQ₂.right_mem_Y)
  obtain ⟨v₃, hv₃Q, hv₃S⟩ := exists_mem_inter_of_isGraphSeparation_of_path hsep hQ₃.1
    (hX_A₁ hQ₃.left_mem_X) (hY_A₂ hQ₃.right_mem_Y)
  have hv12 : v₁ ≠ v₂ := fun h => disjoint_left.mp hd12 hv₁Q (h ▸ hv₂Q)
  have hv13 : v₁ ≠ v₃ := fun h => disjoint_left.mp hd13 hv₁Q (h ▸ hv₃Q)
  have hv23 : v₂ ≠ v₃ := fun h => disjoint_left.mp hd23 hv₂Q (h ▸ hv₃Q)
  have hsub : ({v₁, v₂, v₃} : Set α) ⊆ V(A₁) ∩ V(A₂) := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({v₁, v₂, v₃} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hv12, hv13]) ((finite_singleton v₃).insert v₂),
      ncard_insert_of_notMem (by simp [hv23]) (finite_singleton v₃), ncard_singleton]
  have hfin_inter : (V(A₁) ∩ V(A₂)).Finite := hfin.subset inter_subset_right
  have heq : ({v₁, v₂, v₃} : Set α) = V(A₁) ∩ V(A₂) :=
    eq_of_subset_of_ncard_le hsub (by omega) hfin_inter
  have hS_sub : V(A₁) ∩ V(A₂) ⊆ V(Q₁) ∪ V(Q₂) ∪ V(Q₃) := by
    rw [← heq]
    rintro x (rfl | rfl | rfl)
    · exact Or.inl (Or.inl hv₁Q)
    · exact Or.inl (Or.inr hv₂Q)
    · exact Or.inr hv₃Q
  refine ⟨hS_sub, fun x ⟨hxX, hxY⟩ => ?_⟩
  have hxS : x ∈ V(A₁) ∩ V(A₂) := ⟨hX_A₁ hxX, hY_A₂ hxY⟩
  rcases hS_sub hxS with (hx₁ | hx₂) | hx₃
  · have hx_t₁ : x ∈ V(Q₁) ∩ Y := ⟨hx₁, hxY⟩
    rw [hQ₁.2.2, mem_singleton_iff] at hx_t₁
    simp [hx_t₁]
  · have hx_t₂ : x ∈ V(Q₂) ∩ Y := ⟨hx₂, hxY⟩
    rw [hQ₂.2.2, mem_singleton_iff] at hx_t₂
    simp [hx_t₂]
  · have hx_t₃ : x ∈ V(Q₃) ∩ Y := ⟨hx₃, hxY⟩
    rw [hQ₃.2.2, mem_singleton_iff] at hx_t₃
    simp [hx_t₃]

end PaperLib.GraphMinor.GM09
end
