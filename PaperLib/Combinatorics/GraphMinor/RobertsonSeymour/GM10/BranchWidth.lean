/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.BranchWidthPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.Submodular

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.BranchWidth`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.BranchWidthPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι : Type*}

private theorem maxEdgeSize_completeGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    maxEdgeSize (completeGraph n) = 2 := by
  have hle : maxEdgeSize (completeGraph n) ≤ 2 := by
    rw [maxEdgeSize_le_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by simpa [completeGraph, Sym2.mk_isDiag_iff] using he
      rw [edgeSize_completeGraph_pair hne]
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨1, by omega⟩
  have hne01 : u₀ ≠ v₀ := by simp [u₀, v₀, Fin.ext_iff]
  have he01 : s(u₀, v₀) ∈ (completeGraph n).edgeSet := by
    simp [completeGraph, Sym2.mk_isDiag_iff, hne01]
  have hge : 2 ≤ maxEdgeSize (completeGraph n) := by
    rw [← edgeSize_completeGraph_pair hne01]
    exact edgeSize_le_maxEdgeSize he01
  omega

private def completeLeftOf {n : ℕ} (W : Set (Fin n)) : Hypergraph (Fin n) (Sym2 (Fin n)) where
  vertexSet := W
  edgeSet := {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ W}
  incSet := Hypergraph.incOf fun e v ↦ (¬ e.IsDiag ∧ ∀ u ∈ e, u ∈ W) ∧ v ∈ e
  vertex_mem_of_inc _ _ h := h.1.2 _ h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Set.toFinite _
  edgeSet_finite := Set.toFinite _

private def completeRightOf {n : ℕ} (W : Set (Fin n)) : Hypergraph (Fin n) (Sym2 (Fin n)) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ¬ ∀ v ∈ e, v ∈ W}
  incSet := Hypergraph.incOf fun e v ↦ (¬ e.IsDiag ∧ ¬ ∀ u ∈ e, u ∈ W) ∧ v ∈ e
  vertex_mem_of_inc _ _ _ := Set.mem_univ _
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.toFinite _

/-- Upper bound in `(4.4)`: for `n ≥ 2`, `θ(K_n) ≤ ⌈(2/3)n⌉ = (2 * n + 2) / 3`. -/
private theorem tangleNumber_completeGraph_le {n : ℕ} (hn : 2 ≤ n) :
    tangleNumber (completeGraph n) ≤ (2 * n + 2) / 3 := by
  let θ := (2 * n + 2) / 3
  have hθ_pos : 2 ≤ θ := by omega
  by_contra! hgt
  obtain ⟨𝒯, h𝒯⟩ := exists_isTangle_of_le_tangleNumber (by omega) hgt
  have hmem_of_ncard_le : ∀ W : Set (Fin n), W.ncard ≤ θ →
      (completeLeftOf W, completeRightOf W) ∈ 𝒯 := by
    intro W hW
    have hL : completeLeftOf W ≤ completeGraph n :=
      { vertexSet_subset := Set.subset_univ _
        edgeSet_subset := fun _ h ↦ h.1
        ends_eq := fun e he ↦ by
          ext v; exact ⟨fun h ↦ ⟨he, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩ }
    have hR : completeRightOf W ≤ completeGraph n :=
      { vertexSet_subset := subset_rfl
        edgeSet_subset := fun _ h ↦ h.1
        ends_eq := fun e he ↦ by
          ext v; exact ⟨fun h ↦ ⟨he, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩ }
    have hsep : (completeGraph n).IsSeparation (completeLeftOf W) (completeRightOf W) := by
      rw [isSeparation_iff_of_le hL hR]
      refine ⟨Set.union_univ W, ?_, ?_⟩
      · ext e
        simp only [completeLeftOf, completeRightOf, completeGraph, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      · ext e
        change (¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ W) ∧ (¬ e.IsDiag ∧ ¬ ∀ v ∈ e, v ∈ W) ↔ False
        tauto
    have hord : separationOrder (completeLeftOf W) (completeRightOf W) < θ + 1 := by
      have : ((completeLeftOf W) ∩ (completeRightOf W)).vertexSet = W := by
        simp [inter_vertexSet, completeLeftOf, completeRightOf]
      rw [separationOrder, this]
      omega
    exact (h𝒯.axiom1 hsep hord).resolve_right fun hR_mem ↦ h𝒯.axiom3 hR_mem rfl
  let a := n / 3
  let W₁ : Set (Fin n) := {i : Fin n | a ≤ i.val}
  let W₂ : Set (Fin n) := {i : Fin n | i.val < a ∨ 2 * a ≤ i.val}
  let W₃ : Set (Fin n) := {i : Fin n | i.val < 2 * a}
  have hW₁ : W₁.ncard ≤ θ := by
    let f₁ (i : Fin n) : Fin θ :=
      ⟨if i.val - a < θ then i.val - a else 0, by split_ifs with h <;> omega⟩
    refine ncard_le_of_injOn_fin (f := f₁) ?_
    intro i hi j hj heq
    have hi' : i.val - a < θ := by have := hi; have := i.isLt; omega
    have hj' : j.val - a < θ := by have := hj; have := j.isLt; omega
    have hval : (f₁ i).val = (f₁ j).val := congrArg Fin.val heq
    simp only [f₁, hi', hj', ↓reduceIte] at hval
    have : a ≤ i.val := hi
    have : a ≤ j.val := hj
    exact Fin.ext (by omega)
  have hW₂ : W₂.ncard ≤ θ := by
    let g₂ (i : Fin n) : ℕ := if i.val < a then i.val else i.val - a
    let f₂ (i : Fin n) : Fin θ :=
      ⟨if g₂ i < θ then g₂ i else 0, by split_ifs with h <;> omega⟩
    refine ncard_le_of_injOn_fin (f := f₂) ?_
    intro i hi j hj heq
    have hi' : g₂ i < θ := by
      dsimp [g₂]
      rcases hi with h | h <;> have := i.isLt <;> split_ifs <;> omega
    have hj' : g₂ j < θ := by
      dsimp [g₂]
      rcases hj with h | h <;> have := j.isLt <;> split_ifs <;> omega
    have hval : (f₂ i).val = (f₂ j).val := congrArg Fin.val heq
    simp only [f₂, hi', hj', ↓reduceIte] at hval
    dsimp [g₂] at hval
    rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2 <;>
      split_ifs at hval <;> exact Fin.ext (by omega)
  have hW₃ : W₃.ncard ≤ θ := by
    let f₃ (i : Fin n) : Fin θ :=
      ⟨if i.val < θ then i.val else 0, by split_ifs with h <;> omega⟩
    refine ncard_le_of_injOn_fin (f := f₃) ?_
    intro i hi j hj heq
    have hi' : i.val < θ := by have : i.val < 2 * a := hi; omega
    have hj' : j.val < θ := by have : j.val < 2 * a := hj; omega
    have hval : (f₃ i).val = (f₃ j).val := congrArg Fin.val heq
    simp only [f₃, hi', hj', ↓reduceIte] at hval
    exact Fin.ext hval
  have hm₁ := hmem_of_ncard_le W₁ hW₁
  have hm₂ := hmem_of_ncard_le W₂ hW₂
  have hm₃ := hmem_of_ncard_le W₃ hW₃
  apply theorem_2_3_proof h𝒯 (by omega) hm₁ hm₂ hm₃
  ext e
  simp only [union_edgeSet, completeLeftOf, completeGraph, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      have hcov : (u ∈ W₁ ∧ v ∈ W₁) ∨ (u ∈ W₂ ∧ v ∈ W₂) ∨ (u ∈ W₃ ∧ v ∈ W₃) := by
        simp only [W₁, W₂, W₃, Set.mem_ofPred_eq]
        omega
      rcases hcov with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr ⟨he, h3⟩

/-- Lower bound in `(4.4)`: for `n ≥ 4`, `K_n` has a tangle of order `⌈(2/3)n⌉ = (2 * n + 2) / 3`
(Graph Minors X, Section 4, proof of (4.4), page 166). -/
private theorem le_tangleNumber_completeGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (2 * n + 2) / 3 ≤ tangleNumber (completeGraph n) := by
  let G := completeGraph n
  let θ := (2 * n + 2) / 3
  have hθ_ge3 : 3 ≤ θ := by omega
  have hθ_lt_n : θ < n := by omega
  let 𝒯 : Set (Hypergraph (Fin n) (Sym2 (Fin n)) × Hypergraph (Fin n) (Sym2 (Fin n))) :=
    {p | G.IsSeparation p.1 p.2 ∧ p.1.vertexSet.ncard < θ}
  have h𝒯 : IsTangle G θ 𝒯 := by
    refine ⟨by omega, fun _ _ h ↦ h.1, ?_, ?_, ?_, ?_⟩
    · intro A B ⟨hsep, hlt⟩
      have hsub : (A ∩ B).vertexSet ⊆ A.vertexSet := Set.inter_subset_left
      exact (Set.ncard_le_ncard hsub A.vertexSet_finite).trans_lt hlt
    · intro A B hsep hord
      by_cases hVA : A.vertexSet = Set.univ
      · right
        refine ⟨hsep.symm, ?_⟩
        have : (A ∩ B).vertexSet = B.vertexSet := by
          simp [inter_vertexSet, hVA]
        rwa [separationOrder, this] at hord
      by_cases hVB : B.vertexSet = Set.univ
      · left
        refine ⟨hsep, ?_⟩
        have : (A ∩ B).vertexSet = A.vertexSet := by
          simp [inter_vertexSet, hVB]
        rwa [separationOrder, this] at hord
      · exfalso
        obtain ⟨u, _, hu_notA⟩ := Set.exists_of_ssubset
          (ssubset_of_subset_of_ne (Set.subset_univ _) hVA)
        obtain ⟨v, _, hv_notB⟩ := Set.exists_of_ssubset
          (ssubset_of_subset_of_ne (Set.subset_univ _) hVB)
        have huG : u ∈ G.vertexSet := Set.mem_univ u
        have hvG : v ∈ G.vertexSet := Set.mem_univ v
        have huB : u ∈ B.vertexSet :=
          (hsep.vertexSet_union.symm ▸ huG).resolve_left hu_notA
        have hvA : v ∈ A.vertexSet :=
          (hsep.vertexSet_union.symm ▸ hvG).resolve_right hv_notB
        have hne : u ≠ v := fun h ↦ hu_notA (h ▸ hvA)
        have heG : s(u, v) ∈ G.edgeSet := by
          simp [G, completeGraph, Sym2.mk_isDiag_iff, hne]
        rcases hsep.edgeSet_union.symm ▸ heG with heA | heB
        · have hincA : A.Inc s(u, v) u :=
            (inc_iff_of_le hsep.left_le heA).2 ⟨heG, Sym2.mem_mk_left u v⟩
          exact hu_notA (A.vertex_mem_of_inc hincA)
        · have hincB : B.Inc s(u, v) v :=
            (inc_iff_of_le hsep.right_le heB).2 ⟨heG, Sym2.mem_mk_right u v⟩
          exact hv_notB (B.vertex_mem_of_inc hincB)
    · intro A₁ B₁ A₂ B₂ A₃ B₃ ⟨hs₁, hlt₁⟩ ⟨hs₂, hlt₂⟩ ⟨hs₃, hlt₃⟩ hU
      let V₁ := A₁.vertexSet
      let V₂ := A₂.vertexSet
      let V₃ := A₃.vertexSet
      change V₁.ncard < θ at hlt₁
      change V₂.ncard < θ at hlt₂
      change V₃.ncard < θ at hlt₃
      have hV_union : V₁ ∪ V₂ ∪ V₃ = Set.univ := congrArg Hypergraph.vertexSet hU
      have hex_v : ∃ v : Fin n, v ∉ (V₁ ∩ V₂) ∪ ((V₁ ∪ V₂) ∩ V₃) := by
        by_contra! hall
        have huniv : (V₁ ∩ V₂) ∪ ((V₁ ∪ V₂) ∩ V₃) = Set.univ :=
          Set.eq_univ_of_forall hall
        have heq1 := Set.ncard_union_add_ncard_inter V₁ V₂
          (Set.toFinite V₁) (Set.toFinite V₂)
        have heq2 := Set.ncard_union_add_ncard_inter (V₁ ∪ V₂) V₃
          (Set.toFinite (V₁ ∪ V₂)) (Set.toFinite V₃)
        have hle3 := Set.ncard_union_le (V₁ ∩ V₂) ((V₁ ∪ V₂) ∩ V₃)
        rw [hV_union, ncard_univ_fin] at heq2
        rw [huniv, ncard_univ_fin] at hle3
        omega
      obtain ⟨v, hv_not⟩ := hex_v
      have hv_in : v ∈ V₁ ∪ V₂ ∪ V₃ := hV_union.symm ▸ Set.mem_univ v
      have hnot_12 : v ∉ V₁ ∩ V₂ := fun h ↦ hv_not (Or.inl h)
      have hnot_123 : v ∉ (V₁ ∪ V₂) ∩ V₃ := fun h ↦ hv_not (Or.inr h)
      have hcases : (v ∉ V₁ ∧ v ∉ V₂ ∧ v ∈ V₃) ∨
          (v ∉ V₁ ∧ v ∉ V₃ ∧ v ∈ V₂) ∨
          (v ∉ V₂ ∧ v ∉ V₃ ∧ v ∈ V₁) := by
        simp only [Set.mem_union, Set.mem_inter_iff] at hv_in hnot_12 hnot_123
        tauto
      have hno_pair : ∀ {X Y Z : Hypergraph (Fin n) (Sym2 (Fin n))},
          X ≤ G → Y ≤ G → Z ≤ G →
          X.edgeSet ∪ Y.edgeSet ∪ Z.edgeSet = G.edgeSet →
          Z.vertexSet.ncard < θ →
          v ∉ X.vertexSet → v ∉ Y.vertexSet → v ∈ Z.vertexSet → False := by
        intro X Y Z hX hY hZ hE_u hZ_lt hvX hvY hvZ
        have hZ_ne : Z.vertexSet ≠ Set.univ := by
          intro heq
          rw [heq, ncard_univ_fin] at hZ_lt
          omega
        obtain ⟨u, _, hu_notZ⟩ := Set.exists_of_ssubset
          (ssubset_of_subset_of_ne (Set.subset_univ _) hZ_ne)
        have hne : u ≠ v := fun h ↦ hu_notZ (h ▸ hvZ)
        have heG : s(u, v) ∈ G.edgeSet := by
          simp [G, completeGraph, Sym2.mk_isDiag_iff, hne]
        rcases hE_u.symm ▸ heG with (heX | heY) | heZ
        · have hinc : X.Inc s(u, v) v :=
            (inc_iff_of_le hX heX).2 ⟨heG, Sym2.mem_mk_right u v⟩
          exact hvX (X.vertex_mem_of_inc hinc)
        · have hinc : Y.Inc s(u, v) v :=
            (inc_iff_of_le hY heY).2 ⟨heG, Sym2.mem_mk_right u v⟩
          exact hvY (Y.vertex_mem_of_inc hinc)
        · have hinc : Z.Inc s(u, v) u :=
            (inc_iff_of_le hZ heZ).2 ⟨heG, Sym2.mem_mk_left u v⟩
          exact hu_notZ (Z.vertex_mem_of_inc hinc)
      have hE_union : A₁.edgeSet ∪ A₂.edgeSet ∪ A₃.edgeSet = G.edgeSet :=
        congrArg Hypergraph.edgeSet hU
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h2, h3, h1⟩
      · exact hno_pair hs₁.left_le hs₂.left_le hs₃.left_le hE_union hlt₃ h1 h2 h3
      · exact hno_pair hs₁.left_le hs₃.left_le hs₂.left_le
          (by rw [Set.union_assoc, Set.union_comm A₃.edgeSet, ← Set.union_assoc, hE_union])
          hlt₂ h1 h3 h2
      · exact hno_pair hs₂.left_le hs₃.left_le hs₁.left_le
          (by rw [Set.union_comm (A₂.edgeSet ∪ A₃.edgeSet), ← Set.union_assoc, hE_union])
          hlt₁ h2 h3 h1
    · intro A B ⟨_, hlt⟩ hVA
      rw [hVA] at hlt
      change (Set.univ : Set (Fin n)).ncard < θ at hlt
      rw [ncard_univ_fin] at hlt
      omega
  exact h𝒯.le_tangleNumber

/-- For `n ≥ 3`, `branchWidth (completeGraph n) ≥ 2`. -/
private theorem two_le_branchWidth_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ branchWidth (completeGraph n) := by
  let G := completeGraph n
  have hγ : 1 ≤ maxEdgeSize G := by
    rw [maxEdgeSize_completeGraph_of_two_le (by omega)]
    omega
  have hcard : 2 ≤ G.edgeSet.ncard := by
    let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨1, by omega⟩
    let u₂ : Fin n := ⟨2, by omega⟩
    have h01 : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
    have h02 : u₀ ≠ u₂ := by simp [u₀, u₂, Fin.ext_iff]
    have h12 : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
    have hne_e : (s(u₀, u₁) : Sym2 (Fin n)) ≠ s(u₀, u₂) :=
      sym2_mk_eq_left_iff.not.2 h12
    have hsub : ({s(u₀, u₁), s(u₀, u₂)} : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      rintro e (rfl | rfl) <;> simp [G, completeGraph, Sym2.mk_isDiag_iff, h01, h02]
    have hpair : ({s(u₀, u₁), s(u₀, u₂)} : Set (Sym2 (Fin n))).ncard = 2 :=
      Set.ncard_pair hne_e
    have hle := Set.ncard_le_ncard hsub G.edgeSet_finite
    omega
  obtain ⟨ι, _, T, τ, hbd, hw_eq⟩ := exists_branchDecomposition_eq_branchWidth hγ hcard
  rw [← hw_eq]
  have hT := hbd.isTernaryTree
  obtain ⟨u₀⟩ := hT.isTree.connected.nonempty
  obtain ⟨w₀, hadj₀⟩ : ∃ w₀, T.Adj u₀ w₀ := by
    by_cases hleaf₀ : IsLeaf T u₀
    · obtain ⟨w₀, hw₀, _⟩ := hT.exists_adj_of_isLeaf hleaf₀
      exact ⟨w₀, hw₀⟩
    · obtain ⟨w₀, _, _, _, _, _, hiff⟩ := hT.exists_three_adj_of_not_isLeaf hleaf₀
      exact ⟨w₀, (hiff w₀).2 (Or.inl rfl)⟩
  obtain ⟨t₀, ht₀_leaf, _⟩ := exists_leaf_in_treeComponent hT hadj₀
  obtain ⟨w, hadj_t₀⟩ := hT.exists_adj_of_isLeaf ht₀_leaf
  have hcomp_t₀ : treeComponent T t₀ s(t₀, w) = {t₀} :=
    treeComponent_eq_singleton_of_isLeaf hT hadj_t₀.1 ht₀_leaf
  have he₀_G : τ t₀ ∈ G.edgeSet := hbd.bijOn.mapsTo ht₀_leaf
  obtain ⟨u, v, huv_ne, hτ_t₀⟩ : ∃ u v : Fin n, u ≠ v ∧ τ t₀ = s(u, v) := by
    rcases Sym2.exists.1 ⟨τ t₀, rfl⟩ with ⟨u, v, heq⟩
    rw [heq] at he₀_G
    exact ⟨u, v, by simpa [G, completeGraph, Sym2.mk_isDiag_iff] using he₀_G, heq⟩
  have hex_z : ∃ z : Fin n, z ≠ u ∧ z ≠ v := by
    have hne_univ : ({u, v} : Set (Fin n)) ≠ Set.univ := by
      intro heq
      have h1 : ({u, v} : Set (Fin n)).ncard = 2 := Set.ncard_pair huv_ne
      rw [heq, ncard_univ_fin] at h1
      omega
    obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset
      (ssubset_of_subset_of_ne (Set.subset_univ _) hne_univ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact ⟨z, hz⟩
  obtain ⟨z, hzu, hzv⟩ := hex_z
  have hsub_uv : ({u, v} : Set (Fin n)) ⊆
      {x ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
        ¬ (T.deleteEdges {s(t₀, w)}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) x ∧ G.Inc (τ t₂) x} := by
    have hmem_of : ∀ x y : Fin n, x ≠ y → z ≠ x → z ≠ y → τ t₀ = s(x, y) →
        x ∈ {x ∈ G.vertexSet | ∃ t₁ ∈ leafSet T, ∃ t₂ ∈ leafSet T,
          ¬ (T.deleteEdges {s(t₀, w)}).Reachable t₁ t₂ ∧ G.Inc (τ t₁) x ∧ G.Inc (τ t₂) x} := by
      intro x y hxy hzx hzy hτ_xy
      have he_xz : s(x, z) ∈ G.edgeSet := by
        simp [G, completeGraph, Sym2.mk_isDiag_iff, hzx.symm]
      obtain ⟨t₁, ht₁_leaf, hτ_t₁⟩ := hbd.bijOn.surjOn he_xz
      have ht₁_ne : t₁ ≠ t₀ := by
        intro hteq
        have heq_e : (s(x, z) : Sym2 (Fin n)) = s(x, y) := by
          rw [← hτ_t₁, hteq, hτ_xy]
        exact hzy (sym2_mk_eq_left_iff.1 heq_e)
      have ht₁_w : t₁ ∈ treeComponent T w s(w, t₀) := by
        apply (notMem_treeComponent_iff hT.isTree hadj_t₀.1).1
        rw [hcomp_t₀, Set.mem_singleton_iff]
        exact ht₁_ne
      refine ⟨Set.mem_univ x, t₀, ht₀_leaf, t₁, ht₁_leaf, ?_, ?_, ?_⟩
      · rw [not_reachable_deleteEdges_iff_treeComponent hT.isTree hadj_t₀.1]
        exact Or.inl ⟨Reachable.rfl, ht₁_w⟩
      · rw [hτ_xy]
        exact ⟨by simp [Sym2.mk_isDiag_iff, hxy], Sym2.mem_mk_left x y⟩
      · rw [hτ_t₁]
        exact ⟨he_xz, Sym2.mem_mk_left x z⟩
    rintro x (rfl | rfl)
    · exact hmem_of x v huv_ne hzu hzv hτ_t₀
    · exact hmem_of x u huv_ne.symm hzv hzu (hτ_t₀.trans Sym2.eq_swap)
  have hle1 : 2 ≤ branchEdgeOrder G T τ s(t₀, w) := by
    rw [← Set.ncard_pair huv_ne]
    exact Set.ncard_le_ncard hsub_uv (Set.toFinite _)
  exact hle1.trans (branchEdgeOrder_le_branchDecompWidth (T.mem_edgeSet.2 hadj_t₀.1))

/-- **Graph Minors X, (4.4)** (page 166):
"For $n \ge 0$, $K_n$ has tangle number $\lceil(2/3) n\rceil$, and for $n \ge 3$, it has
branch-width $\lceil(2/3) n\rceil$." -/
theorem theorem_4_4_proof (n : ℕ) :
    tangleNumber (completeGraph n) = (2 * n + 2) / 3 ∧
      (3 ≤ n → branchWidth (completeGraph n) = (2 * n + 2) / 3) := by
  have hθ : tangleNumber (completeGraph n) = (2 * n + 2) / 3 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : (completeGraph 0).vertexSet = ∅ := Set.eq_empty_of_isEmpty _
      rw [tangleNumber_eq_zero_iff.2 hemp]
    by_cases hn1 : n = 1
    · subst hn1
      have hne : (completeGraph 1).vertexSet.Nonempty := ⟨⟨0, by omega⟩, Set.mem_univ _⟩
      rw [tangleNumber_eq_one_of_maxEdgeSize_eq_zero
        (maxEdgeSize_completeGraph_of_le_one le_rfl) hne]
    by_cases hn3 : n ≤ 3
    · have hn2 : 2 ≤ n := by omega
      have hle := tangleNumber_completeGraph_le hn2
      have hge : 2 ≤ tangleNumber (completeGraph n) := by
        rw [← maxEdgeSize_completeGraph_of_two_le hn2]
        exact maxEdgeSize_le_tangleNumber (completeGraph n)
      omega
    · have hn4 : 4 ≤ n := by omega
      exact le_antisymm (tangleNumber_completeGraph_le (by omega))
        (le_tangleNumber_completeGraph_of_four_le hn4)
  refine ⟨hθ, fun hn3 ↦ ?_⟩
  have hγ2 : maxEdgeSize (completeGraph n) = 2 :=
    maxEdgeSize_completeGraph_of_two_le (by omega)
  have h43 := theorem_4_3_proof (completeGraph n) (by simp [hγ2])
  have hbw2 : 2 ≤ branchWidth (completeGraph n) :=
    two_le_branchWidth_completeGraph hn3
  rw [hγ2, hθ, max_eq_left hbw2] at h43
  exact h43

end PaperLib.GraphMinor.GM10
