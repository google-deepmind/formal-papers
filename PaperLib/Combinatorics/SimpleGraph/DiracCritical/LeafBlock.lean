module

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Vertex-Critical Order Bounds and Leaf Blocks

This module establishes vertex-critical subgraph extraction, the order bound `r + 2 ≤ |V|` for
non-complete `r`-vertex-critical finite simple graphs (`3 ≤ r`), and the existence of a leaf block
containing at most one cut vertex in any finite connected simple graph.

## Main declarations

- `SimpleGraph.exists_induce_isVertexCritical_of_le_chromaticNumber`: every finite graph of
  chromatic number at least `k` contains a `k`-vertex-critical induced subgraph.
- `SimpleGraph.IsVertexCritical.add_two_le_card_of_ne_top`: every non-complete finite
  `r`-vertex-critical graph with `r ≥ 3` has at least `r + 2` vertices.
- `SimpleGraph.exists_isBlock_forall_isCutVertex_eq`: every finite connected graph possesses a block
  containing at most one cut vertex (a leaf block of the block--cut tree).

## References

* Leyou Xu, Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
  eigenvalue*, arXiv:2608.03271 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Extracting Vertex-Critical Subgraphs and Order Bounds -/

section OrderBounds

variable {V : Type*}

private def isoInduceEraseOfComplSingleton' [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
  invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
    (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every finite simple graph `G` with `(k : ℕ∞) ≤ G.chromaticNumber` contains a
`k`-vertex-critical induced subgraph. -/
theorem exists_induce_isVertexCritical_of_le_chromaticNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Set V, (G.induce S).IsVertexCritical k := by
  classical
  have := Fintype.ofFinite V
  cases k with
  | zero =>
    refine ⟨∅, isVertexCritical_zero_iff.mpr inferInstance⟩
  | succ m =>
    have hnot_univ : ¬ (G.induce (Finset.univ : Finset V)).Colorable m := fun hc ↦ by
      have hGcol : G.Colorable m := by
        rw [Finset.coe_univ] at hc
        exact (colorable_congr (induceUnivIso G)).mp hc
      have hle : G.chromaticNumber ≤ m := hGcol.chromaticNumber_le
      have hlt : (m : ℕ∞) < (m + 1 : ℕ) := by norm_cast; omega
      exact (lt_of_le_of_lt hk (lt_of_le_of_lt hle hlt)).false
    have hP : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧
        ¬ (G.induce (S : Set V)).Colorable m :=
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, hnot_univ⟩
    obtain ⟨S, hScard, hSnc⟩ := Nat.find_spec hP
    refine ⟨(S : Set V), isVertexCritical_succ_iff_colorable.mpr ⟨hSnc, fun v ↦ ?_⟩⟩
    rw [colorable_congr (isoInduceEraseOfComplSingleton' S v)]
    by_contra hnc_erase
    have hlt : (S.erase v.val).card < Nat.find hP := by
      rw [Finset.card_erase_of_mem v.property, hScard]
      have := Finset.card_pos.mpr ⟨v.val, v.property⟩
      omega
    exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, hnc_erase⟩

private lemma exists_ne_not_adj_of_ne_top {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  exact hne (eq_top_iff.mpr fun u v huv ↦ h u v huv)

private lemma colorable_merge_pair [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (hcard : Fintype.card V = r + 1) :
    G.Colorable r := by
  classical
  have hcard_compl : Fintype.card ({v}ᶜ : Set V) = r := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
      Finset.card_singleton, hcard, Nat.add_sub_cancel]
  let e : ({v}ᶜ : Set V) ≃ Fin r := Fintype.equivFinOfCardEq hcard_compl
  refine ⟨Coloring.mk (fun x ↦ if hx : x = v then e ⟨u, huv⟩ else e ⟨x, hx⟩) ?_⟩
  intro x y hxy heq
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact hxy.ne (hx.trans hy.symm)
  · simp only [hx, hy, ↓reduceDIte] at heq
    have hu_eq : u = y := congrArg Subtype.val (e.injective heq)
    subst hx; subst hu_eq; exact hnadj hxy.symm
  · simp only [hx, hy, ↓reduceDIte] at heq
    have hx_eq : x = u := congrArg Subtype.val (e.injective heq)
    subst hy; subst hx_eq; exact hnadj hxy
  · simp only [hx, hy, ↓reduceDIte] at heq
    exact hxy.ne (congrArg Subtype.val (e.injective heq))

private lemma colorable_merge_two_pairs [Fintype V] {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    {u v w z : V} (huv : u ≠ v) (hnadj_uv : ¬ G.Adj u v)
    (hwz : w ≠ z) (hnadj_wz : ¬ G.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hcard : Fintype.card V = r + 2) :
    G.Colorable r := by
  classical
  let P : Finset V := {u, v, w, z}
  have hPcard : P.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
      Finset.card_insert_of_notMem (by simp [hvw, hvz]),
      Finset.card_pair hwz]
  have hcompl_card : Fintype.card (Pᶜ : Finset V) = r - 2 := by
    rw [Fintype.card_coe, Finset.card_compl, hcard, hPcard]; omega
  let e : (Pᶜ : Finset V) ≃ Fin (r - 2) := Fintype.equivFinOfCardEq hcompl_card
  let c0 : Fin r := ⟨0, by omega⟩
  let c1 : Fin r := ⟨1, by omega⟩
  let f : V → Fin r := fun x ↦
    if x = u ∨ x = v then c0
    else if x = w ∨ x = z then c1
    else if hx : x ∈ Pᶜ then ⟨(e ⟨x, hx⟩).val + 2, by have := (e ⟨x, hx⟩).isLt; omega⟩
    else c0
  have hf_mem_compl : ∀ x, ¬ (x = u ∨ x = v) → ¬ (x = w ∨ x = z) → x ∈ Pᶜ := by
    intro x h1 h2
    rw [Finset.mem_compl]
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy heq
  have hval := congrArg Fin.val heq
  by_cases hx1 : x = u ∨ x = v <;> by_cases hy1 : y = u ∨ y = v
  · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
    · exact hxy.ne rfl
    · exact hnadj_uv hxy
    · exact hnadj_uv hxy.symm
    · exact hxy.ne rfl
  · by_cases hy2 : y = w ∨ y = z
    · simp only [f, hx1, ↓reduceIte, hy1, hy2, c0, c1] at hval; omega
    · have hyc := hf_mem_compl y hy1 hy2
      simp only [f, hx1, ↓reduceIte, hy1, hy2, hyc, ↓reduceDIte, c0] at hval; omega
  · by_cases hx2 : x = w ∨ x = z
    · simp only [f, hx1, ↓reduceIte, hx2, hy1, c0, c1] at hval; omega
    · have hxc := hf_mem_compl x hx1 hx2
      simp only [f, hx1, ↓reduceIte, hx2, hxc, ↓reduceDIte, hy1, c0] at hval; omega
  · by_cases hx2 : x = w ∨ x = z <;> by_cases hy2 : y = w ∨ y = z
    · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
      · exact hxy.ne rfl
      · exact hnadj_wz hxy
      · exact hnadj_wz hxy.symm
      · exact hxy.ne rfl
    · have hyc := hf_mem_compl y hy1 hy2
      simp only [f, hx1, ↓reduceIte, hx2, hy1, hy2, hyc, ↓reduceDIte, c1] at hval; omega
    · have hxc := hf_mem_compl x hx1 hx2
      simp only [f, hx1, ↓reduceIte, hx2, hxc, ↓reduceDIte, hy1, hy2, c1] at hval; omega
    · have hxc := hf_mem_compl x hx1 hx2
      have hyc := hf_mem_compl y hy1 hy2
      simp only [f, hx1, ↓reduceIte, hx2, hxc, ↓reduceDIte, hy1, hy2, hyc] at hval
      have heq' : (⟨x, hxc⟩ : (Pᶜ : Finset V)) = ⟨y, hyc⟩ :=
        e.injective (Fin.ext (by omega))
      exact hxy.ne (congrArg Subtype.val heq')

/-- Every non-complete finite `r`-vertex-critical graph with `3 ≤ r` has at least `r + 2`
vertices. -/
theorem IsVertexCritical.add_two_le_card_of_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hG : G.IsVertexCritical r) (hr : 3 ≤ r)
    (hne : G ≠ ⊤) : r + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hnc, hdel⟩ := isVertexCritical_succ_iff_colorable.mp hG
  have hle_card : m + 1 ≤ Fintype.card V := by
    have h := G.chromaticNumber_le_card
    rw [hG.chromaticNumber_eq] at h
    exact Nat.cast_le.mp h
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hne
  by_contra hlt
  push Not at hlt
  obtain hle1 | hcard2 : Fintype.card V ≤ m + 1 ∨ Fintype.card V = m + 2 := by omega
  · have hcard1 : Fintype.card V = m + 1 := by omega
    exact hnc (colorable_merge_pair huv hnadj hcard1)
  · have hadj_all : ∀ x : V, x ≠ u → x ≠ v → G.Adj u x ∧ G.Adj v x := by
      have hadj_of_deg : ∀ a b : V, a ≠ b → ¬ G.Adj a b → m ≤ G.degree a →
          ∀ x : V, x ≠ a → x ≠ b → G.Adj a x := by
        intro a b hab hnab hdeg x hxa hxb
        have hsub : G.neighborFinset a ⊆ (Finset.univ.erase a).erase b := fun y hy ↦ by
          have hay : G.Adj a y := (mem_neighborFinset G a y).mp hy
          refine Finset.mem_erase.mpr ⟨fun hyb ↦ hnab (hyb ▸ hay),
            Finset.mem_erase.mpr ⟨hay.ne', Finset.mem_univ y⟩⟩
        have hcard_er : ((Finset.univ.erase a).erase b).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard2]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [card_neighborFinset_eq_degree, hcard_er]; exact hdeg)
        exact (mem_neighborFinset G a x).mp
          (heq.symm ▸ Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩)
      intro x hxu hxv
      exact ⟨hadj_of_deg u v huv hnadj (by simpa using hG.sub_one_le_degree u) x hxu hxv,
        hadj_of_deg v u huv.symm (fun h ↦ hnadj h.symm)
          (by simpa using hG.sub_one_le_degree v) x hxv hxu⟩
    let S : Set V := ({u, v}ᶜ : Set V)
    by_cases hcl : G.IsClique S
    · have htop : G.induce ({v}ᶜ : Set V) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hxv⟩ ⟨y, hyv⟩ hxy
        have hxy' : x ≠ y := fun h ↦ hxy (Subtype.ext h)
        change G.Adj x y
        by_cases hxu : x = u
        · subst hxu; exact (hadj_all y hxy'.symm hyv).1
        · by_cases hyu : y = u
          · subst hyu; exact (hadj_all x hxu hxv).1.symm
          · exact hcl (fun h ↦ h.elim hxu hxv) (fun h ↦ h.elim hyu hyv) hxy'
      have hcard_v : Fintype.card ({v}ᶜ : Set V) = m + 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
          Finset.card_singleton, hcard2]
        omega
      obtain ⟨C⟩ := hdel v
      have hcol_top : (⊤ : SimpleGraph ({v}ᶜ : Set V)).Colorable m := htop ▸ ⟨C⟩
      have hle := hcol_top.chromaticNumber_le
      rw [chromaticNumber_top, hcard_v] at hle
      have hlt_m : (m + 1 : ℕ∞) ≤ m := hle
      norm_cast at hlt_m
      omega
    · simp only [IsClique, Set.Pairwise, S, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hcl
      push Not at hcl
      obtain ⟨w, ⟨hwu, hwv⟩, z, ⟨hzu, hzv⟩, hwz, hnadj_wz⟩ := hcl
      have hm2 : 2 ≤ m := by omega
      exact hnc (colorable_merge_two_pairs hm2 huv hnadj hwz hnadj_wz
        (Ne.symm hwu) (Ne.symm hzu) (Ne.symm hwv) (Ne.symm hzv) hcard2)

end OrderBounds

/-! ### 2. Leaf Blocks of Finite Connected Graphs -/

section LeafBlock

/-- Every finite connected simple graph has a block containing at most one cut vertex (a leaf of
the block--cut tree). -/
theorem exists_isBlock_forall_isCutVertex_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ B : Set V, G.IsBlock B ∧ ∃ c : V, ∀ v ∈ B, G.IsCutVertex v → v = c := by
  classical
  have := Fintype.ofFinite V
  by_cases hcut : IsEmpty G.CutVertex
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨B, hB, _⟩ := G.exists_isBlock_mem v₀
    exact ⟨B, hB, v₀, fun v _ hv ↦ IsEmpty.elim hcut ⟨v, hv⟩⟩
  · rw [not_isEmpty_iff] at hcut
    obtain ⟨c₀⟩ := hcut
    have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
    have hnontriv : Nontrivial G.BlockCutVertex := by
      obtain ⟨B₁, B₂, hB₁, hB₂, hne, _, _⟩ := c₀.property.exists_isBlock_ne
      exact ⟨⟨.inl ⟨B₁, hB₁⟩, .inl ⟨B₂, hB₂⟩, fun h ↦ hne (congrArg Subtype.val (Sum.inl.inj h))⟩⟩
    obtain ⟨x, hxdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hcut_deg : ∀ c : G.CutVertex, 2 ≤ G.blockCutGraph.degree (.inr c) := fun c ↦ by
      obtain ⟨B₁, B₂, hB₁, hB₂, hne, hc₁, hc₂⟩ := c.property.exists_isBlock_ne
      let v₁ : G.BlockCutVertex := .inl ⟨B₁, hB₁⟩
      let v₂ : G.BlockCutVertex := .inl ⟨B₂, hB₂⟩
      have hv12 : v₁ ≠ v₂ := fun h ↦ hne (congrArg Subtype.val (Sum.inl.inj h))
      have hsub :
          ({v₁, v₂} : Finset G.BlockCutVertex) ⊆ G.blockCutGraph.neighborFinset (.inr c) :=
        fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (mem_neighborFinset _ _ _).mpr
              ((G.blockCutGraph_adj_cutVertex_block c ⟨B₁, hB₁⟩).2 hc₁)
          · rw [Finset.mem_singleton.mp hz']
            exact (mem_neighborFinset _ _ _).mpr
              ((G.blockCutGraph_adj_cutVertex_block c ⟨B₂, hB₂⟩).2 hc₂)
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_pair hv12, card_neighborFinset_eq_degree] at hcard
    rcases x with B | c
    · obtain ⟨y, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hxdeg
      rcases y with B' | c₀
      · simp at hadj
      · refine ⟨B.val, B.property, c₀.val, fun v hvB hvcut ↦ ?_⟩
        have hadj_v : G.blockCutGraph.Adj (.inl B) (.inr ⟨v, hvcut⟩) :=
          (G.blockCutGraph_adj_block_cutVertex B ⟨v, hvcut⟩).2 hvB
        exact congrArg Subtype.val (Sum.inr.inj (huniq (.inr ⟨v, hvcut⟩) hadj_v))
    · have := hcut_deg c
      omega

end LeafBlock


end SimpleGraph
