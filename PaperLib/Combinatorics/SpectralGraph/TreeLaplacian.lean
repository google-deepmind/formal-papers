/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum

/-!
# Tree Laplacian Eigenspaces, Path-Support Concentration, and Grone–Merris–Sunder Bound

This module develops the structural and spectral theory of combinatorial Laplacians on finite trees,
building on `PaperLib.Combinatorics.SpectralGraph.LaplacianSpectrum` and
`PaperLib.Combinatorics.SimpleGraph.TreeGluing`. We introduce the major vertex finset
`SimpleGraph.majorVertices` (vertices of degree at least `3`), construct the canonical induced-path
isomorphism `SimpleGraph.IsTree.uniquePathGraphIso` from any geodesic path in a tree onto
`SimpleGraph.pathGraph`, characterize path graphs among finite trees by the absence of major
vertices, establish path-support concentration for tree Laplacian eigenvectors vanishing on almost
all leaves, prove the Grone–Merris–Sunder pendant multiplicity bound
`T.laplacianMultiplicity μ ≤ T.leaves.card - 1` together with its equality characterization, and
provide star-tree sharpness witnesses alongside the connected cyclic counterexample on `K₃`.

## Main declarations

- **Major vertices**: `SimpleGraph.majorVertices`, `SimpleGraph.majorVertices_def`,
  `SimpleGraph.mem_majorVertices_iff`, `SimpleGraph.disjoint_leaves_majorVertices`,
  `SimpleGraph.Iso.mem_majorVertices_iff`, `SimpleGraph.Iso.card_majorVertices_eq`,
  `SimpleGraph.majorVertices_pathGraph`, `SimpleGraph.IsFinitePathGraph.majorVertices_eq_empty`.
- **Geodesic path isomorphism and major-vertex tree characterizations**:
  `SimpleGraph.IsTree.dist_left_getVert_uniquePath`,
  `SimpleGraph.IsTree.dist_right_getVert_uniquePath`,
  `SimpleGraph.IsTree.mem_uniquePath_iff_dist_add_dist_eq`,
  `SimpleGraph.IsTree.getVert_dist_uniquePath`, `SimpleGraph.IsTree.uniquePathGraphIso`,
  `SimpleGraph.IsTree.uniquePathGraphIso_apply_coe`,
  `SimpleGraph.IsTree.uniquePathGraphIso_symm_apply_coe`,
  `SimpleGraph.IsTree.uniquePathGraphIso_left`, `SimpleGraph.IsTree.uniquePathGraphIso_right`,
  `SimpleGraph.IsTree.card_leaves_eq_zero_iff_subsingleton`,
  `SimpleGraph.IsTree.two_le_card_leaves_iff_nontrivial`, `SimpleGraph.IsTree.card_leaves_ne_one`,
  `SimpleGraph.IsTree.card_leaves_eq_two_add_sum_majorVertices`,
  `SimpleGraph.IsTree.isFinitePathGraph_iff_majorVertices_eq_empty`,
  `SimpleGraph.IsTree.not_isFinitePathGraph_iff_majorVertices_nonempty`,
  `SimpleGraph.IsTree.three_le_card_leaves_of_majorVertices_nonempty`,
  `SimpleGraph.IsTree.exists_majorVertex_mem_uniquePath_of_leaves`.
- **Path-support concentration of tree Laplacian eigenvectors**:
  `SimpleGraph.IsTree.eq_zero_outside_uniquePath_of_leaves_eq_zero`,
  `SimpleGraph.IsTree.eq_zero_of_adj_outside_uniquePath_of_leaves_eq_zero`,
  `SimpleGraph.IsTree.eq_zero_majorVertices_of_leaves_eq_zero`,
  `SimpleGraph.IsTree.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero`,
  `SimpleGraph.IsTree.induce_uniquePath_ne_zero_of_leaves_eq_zero`,
  `SimpleGraph.IsTree.endpoints_ne_zero_of_leaves_eq_zero`.
- **Grone–Merris–Sunder pendant multiplicity bound**:
  `SimpleGraph.IsTree.laplacianMultiplicity_le_card_leaves_sub_one`,
  `SimpleGraph.IsTree.laplacianMultiplicity_coe_le_card_leaves_sub_one`,
  `SimpleGraph.IsTree.nontrivial_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one`,
  `SimpleGraph.IsTree.mem_laplacianSpectrum_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one`,
  `SimpleGraph.IsTree.laplacianMultiplicity_coe_eq_card_leaves_sub_one_iff`.
- **Star sharpness witnesses and cyclic counterexample**:
  `SimpleGraph.card_leaves_starGraph`, `SimpleGraph.laplacianMultiplicity_starGraph_one`,
  `SimpleGraph.laplacianMultiplicity_clawGraph_one`,
  `SimpleGraph.grone_merris_sunder_counterexample_top_fin_three`.

## References

* Vinayak Gupta, Gargi Lather, R. Balaji, *Trees with extremal Laplacian eigenvalue
  multiplicity*, arXiv:2507.15472 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Major Vertices -/

section MajorVertices

/-- The finset of major (branch) vertices of a finite simple graph `G`, consisting of all vertices
of degree at least `3`. -/
@[expose] def majorVertices {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun v ↦ 3 ≤ G.degree v

section FiniteGraph

variable {V : Type*} [Fintype V]

/-- Definitional unfolding of `SimpleGraph.majorVertices`. -/
theorem majorVertices_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.majorVertices = Finset.univ.filter fun v ↦ 3 ≤ G.degree v := rfl

/-- A vertex belongs to `G.majorVertices` if and only if its degree in `G` is at least `3`. -/
@[simp, grind =]
theorem mem_majorVertices_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ G.majorVertices ↔ 3 ≤ G.degree v := by
  simp [majorVertices]

/-- The leaf set `G.leaves` and major vertex set `G.majorVertices` of a finite simple graph are
disjoint. -/
theorem disjoint_leaves_majorVertices (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint G.leaves G.majorVertices := by
  refine Finset.disjoint_left.mpr fun v hl hm ↦ ?_
  have h1 : G.degree v = 1 := mem_leaves_iff.mp hl
  have h3 : 3 ≤ G.degree v := mem_majorVertices_iff.mp hm
  omega

/-- Graph isomorphisms preserve membership in `SimpleGraph.majorVertices`. -/
theorem Iso.mem_majorVertices_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) {v : V} :
    e v ∈ H.majorVertices ↔ v ∈ G.majorVertices := by
  simp [e.degree_eq]

/-- Isomorphic finite simple graphs have the same number of major vertices. -/
theorem Iso.card_majorVertices_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    G.majorVertices.card = H.majorVertices.card :=
  Finset.card_bij (fun v _ ↦ e v) (fun _ hv ↦ e.mem_majorVertices_iff.mpr hv)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, e.mem_majorVertices_iff.mp (by simpa using hw), e.apply_symm_apply w⟩)

end FiniteGraph

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) :
    (pathGraph n).degree i ≤ 2 := by
  let f : {j : Fin n // j ∈ (pathGraph n).neighborFinset i} → Fin 2 :=
    fun j ↦ if j.val < i then 0 else 1
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    have h₁ : (pathGraph n).Adj i j₁.val :=
        ((pathGraph n).mem_neighborFinset i j₁.val).mp j₁.property
    have h₂ : (pathGraph n).Adj i j₂.val :=
        ((pathGraph n).mem_neighborFinset i j₂.val).mp j₂.property
    rw [pathGraph_adj] at h₁ h₂
    by_cases hc₁ : j₁.val < i <;> by_cases hc₂ : j₂.val < i
    · rw [Fin.lt_def] at hc₁ hc₂
      exact Subtype.ext (Fin.ext (by omega))
    · simp only [f, hc₁, hc₂, ↓reduceIte] at h
      exact absurd h (by decide)
    · simp only [f, hc₁, hc₂, ↓reduceIte] at h
      exact absurd h (by decide)
    · rw [Fin.lt_def] at hc₁ hc₂
      exact Subtype.ext (Fin.ext (by omega))
  have hdeg : (pathGraph n).degree i =
      Fintype.card {j : Fin n // j ∈ (pathGraph n).neighborFinset i} := by
    rw [← card_neighborFinset_eq_degree, Fintype.card_coe]
  rw [hdeg, ← Fintype.card_fin 2]
  exact Fintype.card_le_of_injective f hinj

/-- Every canonical path graph `SimpleGraph.pathGraph n` has no major vertices. -/
@[simp]
theorem majorVertices_pathGraph (n : ℕ) : (pathGraph n).majorVertices = ∅ := by
  ext i
  simp only [mem_majorVertices_iff, Finset.notMem_empty, iff_false, not_le]
  exact Nat.lt_succ_of_le (degree_pathGraph_le_two n i)

/-- Every finite path graph has empty major vertex set. -/
theorem IsFinitePathGraph.majorVertices_eq_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsFinitePathGraph) : G.majorVertices = ∅ := by
  obtain ⟨n, ⟨e⟩⟩ := (isFinitePathGraph_def G).mp hG
  rw [← Finset.card_eq_zero, e.card_majorVertices_eq, majorVertices_pathGraph, Finset.card_empty]

end MajorVertices

/-! ### 2. Geodesic Path Subgraphs and Major-Vertex Characterization of Trees -/

section UniquePathIso

variable {V : Type*} {T : SimpleGraph V}

private lemma walk_dist_getVert_le_sub (hT : T.IsTree) {u v : V} (p : T.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    T.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have hadj : T.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ (by omega)
      have h1 := ih hab' (by omega)
      have h2 : T.dist (p.getVert b) (p.getVert (b + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist (p.getVert a) (p.getVert (b + 1)) ≤
          T.dist (p.getVert a) (p.getVert b) + T.dist (p.getVert b) (p.getVert (b + 1)) :=
        hT.connected.dist_triangle
      omega

private lemma dist_getVert_uniquePath (hT : T.IsTree) (u v : V) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ T.dist u v) :
    T.dist ((hT.uniquePath u v).getVert i) ((hT.uniquePath u v).getVert j) = j - i := by
  have hlen : (hT.uniquePath u v).length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hj' : j ≤ (hT.uniquePath u v).length := hlen.symm ▸ hj
  have h1 : T.dist u ((hT.uniquePath u v).getVert i) ≤ i := by
    simpa using walk_dist_getVert_le_sub hT (hT.uniquePath u v) (Nat.zero_le i) (hij.trans hj')
  have h2 : T.dist ((hT.uniquePath u v).getVert i) ((hT.uniquePath u v).getVert j) ≤ j - i :=
    walk_dist_getVert_le_sub hT (hT.uniquePath u v) hij hj'
  have h3 : T.dist ((hT.uniquePath u v).getVert j) v ≤ T.dist u v - j := by
    have h := walk_dist_getVert_le_sub hT (hT.uniquePath u v) hj' le_rfl
    rwa [Walk.getVert_length, hlen] at h
  have htri₁ : T.dist u v ≤
      T.dist u ((hT.uniquePath u v).getVert j) + T.dist ((hT.uniquePath u v).getVert j) v :=
    hT.connected.dist_triangle
  have htri₂ : T.dist u ((hT.uniquePath u v).getVert j) ≤
      T.dist u ((hT.uniquePath u v).getVert i) +
        T.dist ((hT.uniquePath u v).getVert i) ((hT.uniquePath u v).getVert j) :=
    hT.connected.dist_triangle
  omega

private lemma walk_exists_le_length_getVert_eq {a b z : V} (p : T.Walk a b) (hz : z ∈ p.support) :
    ∃ k ≤ p.length, p.getVert k = z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, hz.symm⟩
  | cons _ q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := ih hzq
      exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩

/-- Along the unique path `hT.uniquePath u v` in a tree `T`, the `k`-th vertex (`k ≤ T.dist u v`)
lies at graph distance `k` from the starting vertex `u`. -/
theorem IsTree.dist_left_getVert_uniquePath (hT : T.IsTree) (u v : V) {k : ℕ}
    (hk : k ≤ T.dist u v) :
    T.dist u ((hT.uniquePath u v).getVert k) = k := by
  simpa using dist_getVert_uniquePath hT u v (Nat.zero_le k) hk

/-- Along the unique path `hT.uniquePath u v` in a tree `T`, the `k`-th vertex (`k ≤ T.dist u v`)
lies at graph distance `T.dist u v - k` from the ending vertex `v`. -/
theorem IsTree.dist_right_getVert_uniquePath (hT : T.IsTree) (u v : V) {k : ℕ}
    (hk : k ≤ T.dist u v) :
    T.dist ((hT.uniquePath u v).getVert k) v = T.dist u v - k := by
  have hlen : (hT.uniquePath u v).length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have h := dist_getVert_uniquePath hT u v hk le_rfl
  rwa [← hlen, Walk.getVert_length, hlen] at h

/-- A vertex `w` lies on the support of `hT.uniquePath u v` in a tree `T` if and only if
`T.dist u w + T.dist w v = T.dist u v`. -/
theorem IsTree.mem_uniquePath_iff_dist_add_dist_eq (hT : T.IsTree) (u v w : V) :
    w ∈ (hT.uniquePath u v).support ↔ T.dist u w + T.dist w v = T.dist u v :=
  (hT.isAncestor_def u w v).symm.trans hT.isAncestor_iff_dist_add_dist_eq

/-- Every vertex `w` on the support of `hT.uniquePath u v` occurs at index `T.dist u w` along the
unique path. -/
theorem IsTree.getVert_dist_uniquePath (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.uniquePath u v).support) :
    (hT.uniquePath u v).getVert (T.dist u w) = w := by
  obtain ⟨k, hk_len, hk_eq⟩ := walk_exists_le_length_getVert_eq (hT.uniquePath u v) hw
  rw [hT.uniquePath_length_eq_dist] at hk_len
  have hdist : T.dist u w = k := hk_eq ▸ hT.dist_left_getVert_uniquePath u v hk_len
  exact hdist.symm ▸ hk_eq

/-- Canonical graph isomorphism from the subgraph induced by the support of `hT.uniquePath u v`
onto `SimpleGraph.pathGraph (T.dist u v + 1)`, sending `w` to `T.dist u w.1` and inverse-mapping
`k` to `(hT.uniquePath u v).getVert k.val`. -/
@[expose] noncomputable def IsTree.uniquePathGraphIso (hT : T.IsTree) (u v : V) :
    T.induce {w : V | w ∈ (hT.uniquePath u v).support} ≃g pathGraph (T.dist u v + 1) where
  toFun w := ⟨T.dist u w.val,
    Nat.lt_succ_of_le (by have :=
        (hT.mem_uniquePath_iff_dist_add_dist_eq u v w.val).mp w.property; omega)⟩
  invFun k := ⟨(hT.uniquePath u v).getVert k.val, (hT.uniquePath u v).getVert_mem_support k.val⟩
  left_inv w := Subtype.ext (hT.getVert_dist_uniquePath w.property)
  right_inv k := Fin.ext (hT.dist_left_getVert_uniquePath u v (Nat.le_of_lt_succ k.isLt))
  map_rel_iff' := by
    intro a b
    change (pathGraph (T.dist u v + 1)).Adj ⟨T.dist u a.val, _⟩ ⟨T.dist u b.val, _⟩ ↔
        T.Adj a.val b.val
    rw [pathGraph_adj, ← dist_eq_one_iff_adj]
    dsimp only
    have ha_le : T.dist u a.val ≤ T.dist u v := by
      have := (hT.mem_uniquePath_iff_dist_add_dist_eq u v a.val).mp a.property; omega
    have hb_le : T.dist u b.val ≤ T.dist u v := by
      have := (hT.mem_uniquePath_iff_dist_add_dist_eq u v b.val).mp b.property; omega
    have ha_eq := (hT.getVert_dist_uniquePath a.property).symm
    have hb_eq := (hT.getVert_dist_uniquePath b.property).symm
    rcases le_total (T.dist u a.val) (T.dist u b.val) with hle | hle
    · have hd := dist_getVert_uniquePath hT u v hle hb_le
      rw [← ha_eq, ← hb_eq] at hd
      rw [hd]; omega
    · have hd := dist_getVert_uniquePath hT u v hle ha_le
      rw [← ha_eq, ← hb_eq, dist_comm] at hd
      rw [hd]; omega

/-- Coordinate value of `SimpleGraph.IsTree.uniquePathGraphIso` in `ℕ`. -/
@[simp, grind =]
theorem IsTree.uniquePathGraphIso_apply_coe (hT : T.IsTree) (u v : V)
    (w : {w : V // w ∈ (hT.uniquePath u v).support}) :
    (@DFunLike.coe _ {x : V // x ∈ (hT.uniquePath u v).support}
      (fun _ ↦ Fin (T.dist u v + 1))
      (@RelIso.instFunLike {x : V // x ∈ (hT.uniquePath u v).support} _ _ _)
      (hT.uniquePathGraphIso u v) w : ℕ) = T.dist u w.val := rfl

/-- Underlying vertex of the inverse of `SimpleGraph.IsTree.uniquePathGraphIso`. -/
@[simp, grind =]
theorem IsTree.uniquePathGraphIso_symm_apply_coe (hT : T.IsTree) (u v : V)
    (k : Fin (T.dist u v + 1)) :
    @Subtype.val V (fun x ↦ x ∈ (hT.uniquePath u v).support)
      (@DFunLike.coe _ (Fin (T.dist u v + 1))
        (fun _ ↦ {x : V // x ∈ (hT.uniquePath u v).support})
        (@RelIso.instFunLike _ {x : V // x ∈ (hT.uniquePath u v).support} _ _)
        (@RelIso.symm {x : V // x ∈ (hT.uniquePath u v).support} _ _ _
          (hT.uniquePathGraphIso u v)) k) =
      (hT.uniquePath u v).getVert k.val := rfl

/-- `SimpleGraph.IsTree.uniquePathGraphIso` sends the start vertex `u` to `0`. -/
@[simp]
theorem IsTree.uniquePathGraphIso_left (hT : T.IsTree) (u v : V) :
    @DFunLike.coe _ {x : V // x ∈ (hT.uniquePath u v).support}
      (fun _ ↦ Fin (T.dist u v + 1))
      (@RelIso.instFunLike {x : V // x ∈ (hT.uniquePath u v).support} _ _ _)
      (hT.uniquePathGraphIso u v) ⟨u, (hT.uniquePath u v).start_mem_support⟩ =
      ⟨0, Nat.succ_pos _⟩ :=
  Fin.ext ((hT.uniquePathGraphIso_apply_coe u v _).trans T.dist_self)

/-- `SimpleGraph.IsTree.uniquePathGraphIso` sends the end vertex `v` to `T.dist u v`. -/
@[simp]
theorem IsTree.uniquePathGraphIso_right (hT : T.IsTree) (u v : V) :
    @DFunLike.coe _ {x : V // x ∈ (hT.uniquePath u v).support}
      (fun _ ↦ Fin (T.dist u v + 1))
      (@RelIso.instFunLike {x : V // x ∈ (hT.uniquePath u v).support} _ _ _)
      (hT.uniquePathGraphIso u v) ⟨v, (hT.uniquePath u v).end_mem_support⟩ =
      ⟨T.dist u v, Nat.lt_succ_self _⟩ :=
  Fin.ext (hT.uniquePathGraphIso_apply_coe u v _)

end UniquePathIso

section FiniteTreeMajorVertices

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- A finite tree has zero leaves if and only if its vertex type is a subsingleton. -/
theorem IsTree.card_leaves_eq_zero_iff_subsingleton (hT : T.IsTree) :
    T.leaves.card = 0 ↔ Subsingleton V := by
  constructor
  · intro h0
    by_contra hnot
    have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hnot
    have h2 : 2 ≤ T.leaves.card := hT.two_le_card_leaves Fintype.one_lt_card
    omega
  · intro hsub
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨w, hvw, -⟩ := mem_leaves_iff_isTerminalVertex.mp hv
    exact hvw.ne (Subsingleton.elim v w)

/-- A finite tree has at least two leaves if and only if its vertex type is nontrivial. -/
theorem IsTree.two_le_card_leaves_iff_nontrivial (hT : T.IsTree) :
    2 ≤ T.leaves.card ↔ Nontrivial V := by
  constructor
  · intro h2
    have hne : T.leaves.card ≠ 0 := by omega
    exact not_subsingleton_iff_nontrivial.mp (mt hT.card_leaves_eq_zero_iff_subsingleton.mpr hne)
  · intro _
    exact hT.two_le_card_leaves Fintype.one_lt_card

/-- No finite tree has exactly one leaf. -/
theorem IsTree.card_leaves_ne_one (hT : T.IsTree) : T.leaves.card ≠ 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have h0 := hT.card_leaves_eq_zero_iff_subsingleton.mpr hsub
    omega
  · have h2 := hT.two_le_card_leaves_iff_nontrivial.mpr hnt
    omega

/-- Degree-balance formula on a nontrivial finite tree: the number of leaves equals `2` plus the
sum of `T.degree v - 2` over all major vertices `v ∈ T.majorVertices`. -/
theorem IsTree.card_leaves_eq_two_add_sum_majorVertices [Nontrivial V] (hT : T.IsTree) :
    T.leaves.card = 2 + ∑ v ∈ T.majorVertices, (T.degree v - 2) := by
  classical
  have hpt : ∀ v : V, ((T.degree v : ℤ) - 2) =
      (if v ∈ T.majorVertices then ((T.degree v - 2 : ℕ) : ℤ) else 0) -
        (if v ∈ T.leaves then 1 else 0) := by
    intro v
    have h1 : 1 ≤ T.degree v := hT.one_le_degree Fintype.one_lt_card v
    by_cases hm : v ∈ T.majorVertices
    · have h3 : 3 ≤ T.degree v := mem_majorVertices_iff.mp hm
      have hnl : v ∉ T.leaves := fun hl ↦ by have := mem_leaves_iff.mp hl; omega
      simp only [hm, hnl, ↓reduceIte]
      omega
    · have hle2 : T.degree v ≤ 2 := by rw [mem_majorVertices_iff] at hm; omega
      by_cases hl : v ∈ T.leaves
      · have hdeg1 : T.degree v = 1 := mem_leaves_iff.mp hl
        simp only [hm, hl, ↓reduceIte, hdeg1]
        omega
      · have hne1 : T.degree v ≠ 1 := fun hd ↦ hl (mem_leaves_iff.mpr hd)
        have hdeg2 : T.degree v = 2 := by omega
        simp only [hm, hl, ↓reduceIte, hdeg2]
        omega
  have hsum : ∑ v : V, ((T.degree v : ℤ) - 2) =
      ∑ v : V, ((if v ∈ T.majorVertices then ((T.degree v - 2 : ℕ) : ℤ) else 0) -
        (if v ∈ T.leaves then 1 else 0)) :=
    Finset.sum_congr rfl fun v _ ↦ hpt v
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hmaj : (∑ v : V, if v ∈ T.majorVertices then ((T.degree v - 2 : ℕ) : ℤ) else 0) =
      ((∑ v ∈ T.majorVertices, (T.degree v - 2) : ℕ) : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ T.majorVertices) fun _ _ hv ↦ by simp [hv],
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ hv ↦ by simp [hv]
  have hleaf : (∑ v : V, if v ∈ T.leaves then (1 : ℤ) else 0) = (T.leaves.card : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ T.leaves) fun _ _ hv ↦ by simp [hv]]
    have h1 : (∑ v ∈ T.leaves, if v ∈ T.leaves then (1 : ℤ) else 0) = ∑ _v ∈ T.leaves, (1 : ℤ) :=
      Finset.sum_congr rfl fun _ hv ↦ by simp [hv]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdeg : (∑ v : V, (T.degree v : ℤ)) = 2 * ((Fintype.card V : ℤ) - 1) := by
    rw [← Nat.cast_sum, T.sum_degrees_eq_twice_card_edges]
    have hedge := hT.card_edgeFinset
    have hpos : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega
  rw [hmaj, hleaf, hdeg] at hsum
  omega

private lemma mem_uniquePath_of_leaves_of_notMem_majorVertices (hT : T.IsTree) {u w : V}
    (hu : u ∈ T.leaves) (hw : w ∈ T.leaves) (huw : u ≠ w)
    (hno : ∀ θ ∈ (hT.uniquePath u w).support, θ ∉ T.majorVertices) (x : V) :
    x ∈ (hT.uniquePath u w).support := by
  classical
  have hlen : (hT.uniquePath u w).length = T.dist u w := hT.uniquePath_length_eq_dist u w
  have hpos : 1 ≤ T.dist u w := hT.connected.pos_dist_of_ne huw
  have hstep : ∀ z ∈ (hT.uniquePath u w).support, ∀ y : V, T.Adj z y →
      y ∈ (hT.uniquePath u w).support := by
    intro z hz y hzy
    have hk_le : T.dist u z ≤ T.dist u w := by
      have := (hT.mem_uniquePath_iff_dist_add_dist_eq u w z).mp hz
      omega
    have hzk : (hT.uniquePath u w).getVert (T.dist u z) = z := hT.getVert_dist_uniquePath hz
    by_cases hk0 : T.dist u z = 0
    · have hzu : z = u := by simpa [hk0] using hzk.symm
      rw [hzu] at hzy
      obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp hu
      have hadj₁ : T.Adj u ((hT.uniquePath u w).getVert 1) := by
        simpa using (hT.uniquePath u w).adj_getVert_succ (i := 0) (by omega)
      have hy : y = (hT.uniquePath u w).getVert 1 := (huniq y hzy).trans (huniq _ hadj₁).symm
      rw [hy]
      exact (hT.uniquePath u w).getVert_mem_support 1
    · by_cases hk_end : T.dist u z = T.dist u w
      · have hzw : z = w := by
          have := hzk.symm
          rwa [hk_end, ← hlen, Walk.getVert_length] at this
        rw [hzw] at hzy
        obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp hw
        have hadj_prev : T.Adj ((hT.uniquePath u w).getVert (T.dist u w - 1)) w := by
          have hsucc : T.dist u w - 1 + 1 = (hT.uniquePath u w).length := by omega
          have h := (hT.uniquePath u w).adj_getVert_succ (i := T.dist u w - 1) (by omega)
          rwa [hsucc, Walk.getVert_length] at h
        have hy : y = (hT.uniquePath u w).getVert (T.dist u w - 1) :=
          (huniq y hzy).trans (huniq _ hadj_prev.symm).symm
        rw [hy]
        exact (hT.uniquePath u w).getVert_mem_support (T.dist u w - 1)
      · have hprev_adj : T.Adj z ((hT.uniquePath u w).getVert (T.dist u z - 1)) := by
          have hsucc : T.dist u z - 1 + 1 = T.dist u z := by omega
          have h := (hT.uniquePath u w).adj_getVert_succ (i := T.dist u z - 1) (by omega)
          rw [hsucc, hzk] at h
          exact h.symm
        have hnext_adj : T.Adj z ((hT.uniquePath u w).getVert (T.dist u z + 1)) := by
          have h := (hT.uniquePath u w).adj_getVert_succ (i := T.dist u z) (by omega)
          rwa [hzk] at h
        have hne_nb : (hT.uniquePath u w).getVert (T.dist u z - 1) ≠
            (hT.uniquePath u w).getVert (T.dist u z + 1) := by
          intro heq
          have hd1 := hT.dist_left_getVert_uniquePath u w (k := T.dist u z - 1) (by omega)
          have hd2 := hT.dist_left_getVert_uniquePath u w (k := T.dist u z + 1) (by omega)
          rw [heq] at hd1
          omega
        have hdeg_le : T.degree z ≤ 2 := by
          have hnm := hno z hz
          rw [mem_majorVertices_iff] at hnm
          omega
        have hpair : T.neighborFinset z =
            {(hT.uniquePath u w).getVert (T.dist u z - 1),
              (hT.uniquePath u w).getVert (T.dist u z + 1)} := by
          refine (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_).symm
          · rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact (T.mem_neighborFinset z _).mpr hprev_adj
            · rw [Finset.mem_singleton.mp ha']
              exact (T.mem_neighborFinset z _).mpr hnext_adj
          · rw [T.card_neighborFinset_eq_degree z, Finset.card_pair hne_nb]
            exact hdeg_le
        have hy_mem : y ∈ ({(hT.uniquePath u w).getVert (T.dist u z - 1),
            (hT.uniquePath u w).getVert (T.dist u z + 1)} : Finset V) := by
          rw [← hpair]
          exact (T.mem_neighborFinset z y).mpr hzy
        rcases Finset.mem_insert.mp hy_mem with rfl | hy'
        · exact (hT.uniquePath u w).getVert_mem_support (T.dist u z - 1)
        · rw [Finset.mem_singleton.mp hy']
          exact (hT.uniquePath u w).getVert_mem_support (T.dist u z + 1)
  have hwalk : ∀ {a b : V}, T.Walk a b → a ∈ (hT.uniquePath u w).support →
      b ∈ (hT.uniquePath u w).support := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hstep _ ha _ hadj)
  obtain ⟨q⟩ := hT.connected u x
  exact hwalk q (hT.uniquePath u w).start_mem_support

/-- A finite tree is a finite path graph if and only if it has no major vertices. -/
theorem IsTree.isFinitePathGraph_iff_majorVertices_eq_empty (hT : T.IsTree) :
    T.IsFinitePathGraph ↔ T.majorVertices = ∅ := by
  classical
  refine ⟨IsFinitePathGraph.majorVertices_eq_empty, fun hm ↦ ?_⟩
  have hfull_iso : ∀ {u w : V}, (∀ x : V, x ∈ (hT.uniquePath u w).support) →
      T.IsFinitePathGraph := by
    intro u w hall
    let eSub : T ≃g T.induce {x : V | x ∈ (hT.uniquePath u w).support} :=
      { toFun := fun x ↦ ⟨x, hall x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (isFinitePathGraph_def T).mpr ⟨T.dist u w + 1, ⟨eSub.trans (hT.uniquePathGraphIso u w)⟩⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨u₀⟩ := hT.connected.nonempty
    refine hfull_iso (u := u₀) (w := u₀) fun x ↦ ?_
    rw [Subsingleton.elim x u₀]
    exact (hT.uniquePath u₀ u₀).start_mem_support
  · have h2 : 1 < T.leaves.card := by
      have := hT.two_le_card_leaves_iff_nontrivial.mpr hnt
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h2
    refine hfull_iso (u := u) (w := w)
      (mem_uniquePath_of_leaves_of_notMem_majorVertices hT hu hw huw fun θ _ ↦ ?_)
    simp [hm]

/-- A finite tree is not a finite path graph if and only if it has at least one major vertex. -/
theorem IsTree.not_isFinitePathGraph_iff_majorVertices_nonempty (hT : T.IsTree) :
    ¬ T.IsFinitePathGraph ↔ T.majorVertices.Nonempty := by
  rw [hT.isFinitePathGraph_iff_majorVertices_eq_empty, ← Finset.ne_empty_iff_nonempty]

/-- Every finite tree with at least one major vertex has at least three leaves. -/
theorem IsTree.three_le_card_leaves_of_majorVertices_nonempty (hT : T.IsTree)
    (hm : T.majorVertices.Nonempty) :
    3 ≤ T.leaves.card := by
  obtain ⟨m, hm_mem⟩ := hm
  have hm_deg : 3 ≤ T.degree m := mem_majorVertices_iff.mp hm_mem
  have hnb_ne : (T.neighborFinset m).Nonempty := by
    rw [← Finset.card_pos, T.card_neighborFinset_eq_degree m]
    omega
  obtain ⟨y, hy⟩ := hnb_ne
  have : Nontrivial V := ⟨⟨m, y, ((T.mem_neighborFinset m y).mp hy).ne⟩⟩
  rw [hT.card_leaves_eq_two_add_sum_majorVertices]
  have hle : T.degree m - 2 ≤ ∑ v ∈ T.majorVertices, (T.degree v - 2) :=
    Finset.single_le_sum (f := fun v ↦ T.degree v - 2) (fun _ _ ↦ Nat.zero_le _) hm_mem
  omega

/-- In a finite tree with at least one major vertex, the unique path between any two distinct
leaves contains at least one major vertex. -/
theorem IsTree.exists_majorVertex_mem_uniquePath_of_leaves (hT : T.IsTree)
    (hm : T.majorVertices.Nonempty) {u w : V} (hu : u ∈ T.leaves) (hw : w ∈ T.leaves)
    (huw : u ≠ w) :
    ∃ θ ∈ T.majorVertices, θ ∈ (hT.uniquePath u w).support := by
  by_contra hno
  push Not at hno
  obtain ⟨m, hm_mem⟩ := hm
  have hm_supp := mem_uniquePath_of_leaves_of_notMem_majorVertices hT hu hw huw
    (fun θ hθ hθm ↦ hno θ hθm hθ) m
  exact hno m hm_mem hm_supp

end FiniteTreeMajorVertices

/-! ### 3. Path-Support Concentration of Tree Laplacian Eigenvectors -/

section PathSupportConcentration

private lemma notMem_uniquePath_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₁ u₂ w z : V} (hw : w ∉ (hT.uniquePath u₁ u₂).support) (hc : hT.IsChild u₁ w z) :
    z ∉ (hT.uniquePath u₁ u₂).support := by
  intro hz
  have hanc_z : hT.IsAncestor u₁ z u₂ := (hT.isAncestor_def u₁ z u₂).mpr hz
  have hanc_w : hT.IsAncestor u₁ w u₂ := hT.isAncestor_trans hc.isAncestor hanc_z
  exact hw ((hT.isAncestor_def u₁ w u₂).mp hanc_w)

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

private lemma eq_zero_treeParent_of_eq_zero_children (hT : T.IsTree) {u₁ z : V}
    (hz : z ≠ u₁) {μ : ℝ} {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ) (hxz : x z = 0)
    (hch : ∀ q : V, hT.IsChild u₁ z q → x q = 0) :
    x (hT.treeParent u₁ z) = 0 := by
  let πz := hT.treeParent u₁ z
  have hadj_π : T.Adj z πz := (hT.adj_treeParent hz).symm
  have hmem_π : πz ∈ T.neighborFinset z := (T.mem_neighborFinset z πz).mpr hadj_π
  have herase_zero : ∑ q ∈ (T.neighborFinset z).erase πz, x q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hq_ne, hq_nb⟩ := Finset.mem_erase.mp hq
    have hadj_q : T.Adj z q := (T.mem_neighborFinset z q).mp hq_nb
    rcases (hT.adj_iff_isChild_or_isChild (o := u₁)).mp hadj_q with hchild | hpar
    · exact hch q hchild
    · exact (hq_ne (hT.isAncestor_treeParent_of_isChild hpar).symm).elim
  have heq := (mem_laplacianEigenspace_iff_forall.mp hx) z
  rw [← Finset.add_sum_erase (T.neighborFinset z) x hmem_π, herase_zero, add_zero, hxz,
    mul_zero, zero_sub, mul_zero, neg_eq_zero] at heq
  exact heq

/-- If a Laplacian `μ`-eigenvector `x` of a finite tree `T` vanishes at every leaf outside
`{u₁, u₂}`, then `x` vanishes at every vertex outside `(hT.uniquePath u₁ u₂).support`. -/
theorem IsTree.eq_zero_outside_uniquePath_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V}
    {μ : ℝ} {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) {w : V}
    (hw : w ∉ (hT.uniquePath u₁ u₂).support) :
    x w = 0 := by
  have hdist_lt : ∀ v : V, T.dist u₁ v < Fintype.card V := by
    intro v
    have hlen : (hT.uniquePath u₁ v).support.length ≤ Fintype.card V :=
      (hT.uniquePath_isPath u₁ v).support_nodup.length_le_card
    rw [Walk.length_support, hT.uniquePath_length_eq_dist] at hlen
    omega
  suffices hmain : ∀ n : ℕ, ∀ v : V, Fintype.card V - T.dist u₁ v = n →
      v ∉ (hT.uniquePath u₁ u₂).support → x v = 0 from
    hmain (Fintype.card V - T.dist u₁ w) w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn hv_not
    have hv_ne₁ : v ≠ u₁ := fun h ↦ hv_not (h ▸ (hT.uniquePath u₁ u₂).start_mem_support)
    have hv_ne₂ : v ≠ u₂ := fun h ↦ hv_not (h ▸ (hT.uniquePath u₁ u₂).end_mem_support)
    by_cases hex : ∃ z : V, hT.IsChild u₁ v z
    · obtain ⟨z, hcz⟩ := hex
      have hz_not : z ∉ (hT.uniquePath u₁ u₂).support :=
        notMem_uniquePath_of_isChild hT hv_not hcz
      have hz_dist : T.dist u₁ z = T.dist u₁ v + 1 :=
        (hT.isChild_iff_adj_and_dist_eq.mp hcz).2
      have hz_lt := hdist_lt z
      have hxz : x z = 0 := ih (Fintype.card V - T.dist u₁ z) (by omega) z rfl hz_not
      have hch_z : ∀ q : V, hT.IsChild u₁ z q → x q = 0 := by
        intro q hcq
        have hq_not : q ∉ (hT.uniquePath u₁ u₂).support :=
          notMem_uniquePath_of_isChild hT hz_not hcq
        have hq_dist : T.dist u₁ q = T.dist u₁ z + 1 :=
          (hT.isChild_iff_adj_and_dist_eq.mp hcq).2
        have hq_lt := hdist_lt q
        exact ih (Fintype.card V - T.dist u₁ q) (by omega) q rfl hq_not
      have hpar_eq : hT.treeParent u₁ z = v := hT.isAncestor_treeParent_of_isChild hcz
      rw [← hpar_eq]
      exact eq_zero_treeParent_of_eq_zero_children hT hcz.ne_root hx hxz hch_z
    · push Not at hex
      have hv_leaf : v ∈ T.leaves := by
        refine mem_leaves_iff_isTerminalVertex.mpr ⟨hT.treeParent u₁ v,
          (hT.adj_treeParent hv_ne₁).symm, fun y hvy ↦ ?_⟩
        rcases (hT.adj_iff_isChild_or_isChild (o := u₁)).mp hvy with hchild | hpar
        · exact (hex y hchild).elim
        · exact (hT.isAncestor_treeParent_of_isChild hpar).symm
      exact hleaves v hv_leaf hv_ne₁ hv_ne₂

/-- If a Laplacian `μ`-eigenvector `x` of a finite tree `T` vanishes at every leaf outside
`{u₁, u₂}`, then `x` vanishes at every vertex `p` on `hT.uniquePath u₁ u₂` that has a neighbor `z`
outside `(hT.uniquePath u₁ u₂).support`. -/
theorem IsTree.eq_zero_of_adj_outside_uniquePath_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V}
    {μ : ℝ} {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) {p z : V}
    (hp : p ∈ (hT.uniquePath u₁ u₂).support) (hz : z ∉ (hT.uniquePath u₁ u₂).support)
    (hadj : T.Adj p z) :
    x p = 0 := by
  rcases (hT.adj_iff_isChild_or_isChild (o := u₁)).mp hadj with hcz | hcp
  · have hpar_eq : hT.treeParent u₁ z = p := hT.isAncestor_treeParent_of_isChild hcz
    rw [← hpar_eq]
    refine eq_zero_treeParent_of_eq_zero_children hT hcz.ne_root hx
      (hT.eq_zero_outside_uniquePath_of_leaves_eq_zero hx hleaves hz) fun q hcq ↦ ?_
    exact hT.eq_zero_outside_uniquePath_of_leaves_eq_zero hx hleaves
      (notMem_uniquePath_of_isChild hT hz hcq)
  · exact (notMem_uniquePath_of_isChild hT hz hcp hp).elim

/-- If a Laplacian `μ`-eigenvector `x` of a finite tree `T` vanishes at every leaf outside
`{u₁, u₂}`, then `x` vanishes at every major vertex of `T`. -/
theorem IsTree.eq_zero_majorVertices_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V} {μ : ℝ}
    {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) {m : V}
    (hm : m ∈ T.majorVertices) :
    x m = 0 := by
  by_cases hmP : m ∈ (hT.uniquePath u₁ u₂).support
  · let S : Set V := {w : V | w ∈ (hT.uniquePath u₁ u₂).support}
    let H := T.induce S
    let m' : S := ⟨m, hmP⟩
    have hdeg_le : H.degree m' ≤ 2 := by
      rw [← (hT.uniquePathGraphIso u₁ u₂).degree_eq m']
      exact degree_pathGraph_le_two _ _
    have hm_deg : 3 ≤ T.degree m := mem_majorVertices_iff.mp hm
    let emb : S ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
    have hlt : ((H.neighborFinset m').map emb).card < (T.neighborFinset m).card := by
      rw [Finset.card_map, H.card_neighborFinset_eq_degree, T.card_neighborFinset_eq_degree]
      omega
    obtain ⟨z, hz_nb, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hadj : T.Adj m z := (T.mem_neighborFinset m z).mp hz_nb
    have hzP : z ∉ (hT.uniquePath u₁ u₂).support := by
      intro hzS
      exact hz_not (Finset.mem_map.mpr ⟨⟨z, hzS⟩, (H.mem_neighborFinset m' ⟨z, hzS⟩).mpr hadj, rfl⟩)
    exact hT.eq_zero_of_adj_outside_uniquePath_of_leaves_eq_zero hx hleaves hmP hzP hadj
  · exact hT.eq_zero_outside_uniquePath_of_leaves_eq_zero hx hleaves hmP

/-- Restricting a Laplacian `μ`-eigenvector `x` of `T` that vanishes on all leaves outside
`{u₁, u₂}` to the induced geodesic path `T.induce {w : V | w ∈ (hT.uniquePath u₁ u₂).support}`
produces a Laplacian `μ`-eigenvector of the induced path subgraph. -/
theorem IsTree.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero (hT : T.IsTree)
    {u₁ u₂ : V} {μ : ℝ} {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) :
    (fun w : {w : V // w ∈ (hT.uniquePath u₁ u₂).support} ↦ x w.val) ∈
      (T.induce {w : V | w ∈ (hT.uniquePath u₁ u₂).support}).laplacianEigenspace μ := by
  let S : Set V := {w : V | w ∈ (hT.uniquePath u₁ u₂).support}
  let H := T.induce S
  let y : S → ℝ := fun w ↦ x w.val
  rw [mem_laplacianEigenspace_iff]
  ext w
  rw [H.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  have hbij : ∑ q ∈ H.neighborFinset w, (y w - y q) =
      ∑ z ∈ (T.neighborFinset w.val).filter (· ∈ (hT.uniquePath u₁ u₂).support), (x w.val -
          x z) := by
    refine Finset.sum_bij (fun q _ ↦ q.val) ?_ ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨(T.mem_neighborFinset w.val q.val).mpr
        ((H.mem_neighborFinset w q).mp hq), q.property⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro z hz
      obtain ⟨hz_nb, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨z, hzS⟩, (H.mem_neighborFinset w ⟨z, hzS⟩).mpr
        ((T.mem_neighborFinset w.val z).mp hz_nb), rfl⟩
    · intro _ _
      rfl
  have hsub : ∑ z ∈ (T.neighborFinset w.val).filter (· ∈ (hT.uniquePath u₁ u₂).support),
        (x w.val - x z) =
      ∑ z ∈ T.neighborFinset w.val, (x w.val - x z) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz_nb hz_not ↦ ?_
    have hzP : z ∉ (hT.uniquePath u₁ u₂).support := fun h ↦
      hz_not (Finset.mem_filter.mpr ⟨hz_nb, h⟩)
    have hadj : T.Adj w.val z := (T.mem_neighborFinset w.val z).mp hz_nb
    have hxw : x w.val = 0 :=
      hT.eq_zero_of_adj_outside_uniquePath_of_leaves_eq_zero hx hleaves w.property hzP hadj
    have hxz : x z = 0 :=
      hT.eq_zero_outside_uniquePath_of_leaves_eq_zero hx hleaves hzP
    rw [hxw, hxz, sub_self]
  rw [hbij, hsub, ← T.lapMatrix_mulVec_apply', mem_laplacianEigenspace_iff.mp hx, Pi.smul_apply,
    smul_eq_mul]

/-- If a nonzero Laplacian `μ`-eigenvector `x` of `T` vanishes on all leaves outside `{u₁, u₂}`,
its restriction to `(hT.uniquePath u₁ u₂).support` is nonzero. -/
theorem IsTree.induce_uniquePath_ne_zero_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V} {μ : ℝ}
    {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) (hx_ne : x ≠ 0) :
    (fun w : {w : V // w ∈ (hT.uniquePath u₁ u₂).support} ↦ x w.val) ≠ 0 := by
  intro hy0
  refine hx_ne (funext fun v ↦ ?_)
  by_cases hv : v ∈ (hT.uniquePath u₁ u₂).support
  · exact congrFun hy0 ⟨v, hv⟩
  · exact hT.eq_zero_outside_uniquePath_of_leaves_eq_zero hx hleaves hv

private lemma left_endpoint_ne_zero_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V} {μ : ℝ}
    {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) (hx_ne : x ≠ 0) :
    x u₁ ≠ 0 := by
  let n := T.dist u₁ u₂ + 1
  let e := hT.uniquePathGraphIso u₁ u₂
  let xP : {w : V | w ∈ (hT.uniquePath u₁ u₂).support} → ℝ := fun w ↦ x w.val
  have hxP_mem := hT.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero hx hleaves
  have hxP_ne := hT.induce_uniquePath_ne_zero_of_leaves_eq_zero hx hleaves hx_ne
  let y : Fin n → ℝ := xP ∘ e.symm
  have hy_mem : y ∈ (pathGraph n).laplacianEigenspace μ :=
    e.symm.mem_laplacianEigenspace_comp_iff.mpr hxP_mem
  have hy_ne : y ≠ 0 := fun hy0 ↦ hxP_ne (funext fun w ↦ by
    simpa [y, Function.comp_apply] using congrFun hy0 (e w))
  have hμ : μ ∈ (pathGraph n).laplacianSpectrum :=
    mem_laplacianSpectrum_iff_exists_eigenvector.mpr ⟨y, hy_ne, hy_mem⟩
  obtain ⟨j, rfl⟩ := mem_laplacianSpectrum_pathGraph_iff.mp hμ
  obtain ⟨c, hc⟩ := (mem_laplacianEigenspace_pathGraph_iff_exists_smul n j y).mp hy_mem
  have hc_ne : c ≠ 0 := fun hc0 ↦ hy_ne (by simp [hc, hc0])
  have hy0_eq : y ⟨0, Nat.succ_pos _⟩ = x u₁ := by
    change x ((e.symm ⟨0, Nat.succ_pos _⟩).val) = x u₁
    rw [hT.uniquePathGraphIso_symm_apply_coe, Walk.getVert_zero]
  rw [← hy0_eq, hc, Pi.smul_apply, smul_eq_mul]
  refine mul_ne_zero hc_ne ?_
  rw [pathLaplacianCosVec_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set θ : ℝ := (Real.pi * (j : ℝ) / (n : ℝ)) * (((⟨0, Nat.succ_pos _⟩ : Fin n) : ℝ) + 1 / 2)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    simp only [Nat.cast_zero, zero_add]
    have hj_lt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
      nlinarith [Real.pi_pos]
    linarith
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'

/-- If a nonzero Laplacian `μ`-eigenvector `x` of a finite tree `T` vanishes at every leaf outside
`{u₁, u₂}`, then `x` is nonzero at both endpoints `u₁` and `u₂`. -/
theorem IsTree.endpoints_ne_zero_of_leaves_eq_zero (hT : T.IsTree) {u₁ u₂ : V} {μ : ℝ}
    {x : V → ℝ} (hx : x ∈ T.laplacianEigenspace μ)
    (hleaves : ∀ u ∈ T.leaves, u ≠ u₁ → u ≠ u₂ → x u = 0) (hx_ne : x ≠ 0) :
    x u₁ ≠ 0 ∧ x u₂ ≠ 0 :=
  ⟨left_endpoint_ne_zero_of_leaves_eq_zero hT hx hleaves hx_ne,
    left_endpoint_ne_zero_of_leaves_eq_zero hT hx (fun u hu h₂ h₁ ↦ hleaves u hu h₁ h₂) hx_ne⟩

end PathSupportConcentration

/-! ### 4. Grone–Merris–Sunder Pendant Multiplicity Bound -/

section GroneMerrisSunder

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- **Grone–Merris–Sunder Pendant Multiplicity Bound**: for every nontrivial finite tree `T` and
every `μ : ℝ`, the Laplacian multiplicity of `μ` is at most `T.leaves.card - 1`. -/
theorem IsTree.laplacianMultiplicity_le_card_leaves_sub_one [Nontrivial V] (hT : T.IsTree) (μ : ℝ) :
    T.laplacianMultiplicity μ ≤ T.leaves.card - 1 := by
  have h2 : 2 ≤ T.leaves.card := hT.two_le_card_leaves_iff_nontrivial.mpr ‹_›
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < T.leaves.card)
  obtain ⟨v₀, huv₀, -⟩ := mem_leaves_iff_isTerminalVertex.mp hu₀
  by_contra hgt
  push Not at hgt
  let Ω : Finset V := T.leaves.erase u₀
  have hcard : Ω.card < T.laplacianMultiplicity μ := by
    rw [Finset.card_erase_of_mem hu₀]
    exact hgt
  obtain ⟨x, hx, hx_ne, hvan⟩ := exists_mem_laplacianEigenspace_ne_zero_vanishing Ω hcard
  have hleaves : ∀ u ∈ T.leaves, u ≠ u₀ → u ≠ u₀ → x u = 0 := fun u hu hne _ ↦
    hvan u (Finset.mem_erase.mpr ⟨hne, hu⟩)
  have hxu₀_ne : x u₀ ≠ 0 :=
    (hT.endpoints_ne_zero_of_leaves_eq_zero hx hleaves hx_ne).1
  have hu₀_mem : u₀ ∈ (hT.uniquePath u₀ u₀).support :=
    (hT.uniquePath u₀ u₀).start_mem_support
  have hv₀_not : v₀ ∉ (hT.uniquePath u₀ u₀).support := by
    rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton]
    exact huv₀.ne.symm
  exact hxu₀_ne
    (hT.eq_zero_of_adj_outside_uniquePath_of_leaves_eq_zero hx hleaves hu₀_mem hv₀_not huv₀)

/-- Integer-cast formulation of the Grone–Merris–Sunder bound on a nontrivial finite tree. -/
theorem IsTree.laplacianMultiplicity_coe_le_card_leaves_sub_one [Nontrivial V] (hT : T.IsTree)
    (μ : ℝ) :
    (T.laplacianMultiplicity μ : ℤ) ≤ (T.leaves.card : ℤ) - 1 := by
  have := hT.two_le_card_leaves_iff_nontrivial.mpr ‹_›
  have := hT.laplacianMultiplicity_le_card_leaves_sub_one μ; omega

/-- If a finite tree `T` satisfies the integer identity
`(T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1`, then `V` is nontrivial. -/
theorem IsTree.nontrivial_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one (hT : T.IsTree)
    {μ : ℝ} (h : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) : Nontrivial V := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have := hT.card_leaves_eq_zero_iff_subsingleton.mpr hsub; omega
  · exact hnt

/-- If a finite tree `T` satisfies `(T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1`,
then `μ` belongs to the Laplacian spectrum `T.laplacianSpectrum`. -/
theorem IsTree.mem_laplacianSpectrum_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one
    (hT : T.IsTree) {μ : ℝ} (h : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) :
    μ ∈ T.laplacianSpectrum := by
  have : Nontrivial V := hT.nontrivial_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one h
  have := hT.two_le_card_leaves_iff_nontrivial.mpr this
  rw [mem_laplacianSpectrum_iff_pos_laplacianMultiplicity]; omega

/-- On any finite tree `T` (including single-vertex trees), the integer identity
`(T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1` holds if and only if
`μ ∈ T.laplacianSpectrum` and `T.laplacianMultiplicity μ = T.leaves.card - 1`. -/
theorem IsTree.laplacianMultiplicity_coe_eq_card_leaves_sub_one_iff (hT : T.IsTree) (μ : ℝ) :
    (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1 ↔
      μ ∈ T.laplacianSpectrum ∧ T.laplacianMultiplicity μ = T.leaves.card - 1 :=
  ⟨fun h ↦
      ⟨hT.mem_laplacianSpectrum_of_laplacianMultiplicity_coe_eq_card_leaves_sub_one h, by omega⟩,
    fun ⟨hμ, _⟩ ↦ by have := mem_laplacianSpectrum_iff_pos_laplacianMultiplicity.mp hμ; omega⟩

end GroneMerrisSunder

/-! ### 5. Sharpness on Star Trees and Cyclic Counterexample -/

section Witnesses

/-- On a finite vertex type `V` with `3 ≤ Fintype.card V`, the star graph `SimpleGraph.starGraph r`
centered at `r` has `Fintype.card V - 1` leaves. -/
theorem card_leaves_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    (starGraph r).leaves.card = Fintype.card V - 1 := by
  have hleaves : (starGraph r).leaves = Finset.univ.erase r := by
    ext v; simp only [mem_leaves_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hvr : v = r
    · subst hvr; rw [degree_starGraph_center]
      simp only [ne_eq, not_true_eq_false, iff_false]; omega
    · simp [hvr, degree_starGraph_of_ne_center hvr]
  rw [hleaves, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- On a finite vertex type `V` with `3 ≤ Fintype.card V`, the Laplacian eigenvalue `1` of
`SimpleGraph.starGraph r` attains the Grone–Merris–Sunder bound with multiplicity
`Fintype.card V - 2`. -/
theorem laplacianMultiplicity_starGraph_one {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    (starGraph r).laplacianMultiplicity 1 = Fintype.card V - 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (starGraph r).laplacianMultiplicity 1 ≤ Fintype.card V - 2 := by
    have hgms := (isTree_starGraph r).laplacianMultiplicity_le_card_leaves_sub_one 1
    rw [card_leaves_starGraph r hcard] at hgms; omega
  obtain ⟨u₀, -, hu₀r⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset V).card) r
  let f : (V → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (x r, ∑ w : V, x w)
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hsub : LinearMap.ker f ≤ (starGraph r).laplacianEigenspace 1 := by
    intro x hx
    obtain ⟨hxr, hsum⟩ : x r = 0 ∧ ∑ w : V, x w = 0 := Prod.mk.inj (LinearMap.mem_ker.mp hx)
    rw [mem_laplacianEigenspace_iff_forall]; intro v
    by_cases hvr : v = r
    · subst hvr
      have hnb : (starGraph v).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [starGraph_adj, eq_comm]
      rw [hnb, Finset.sum_erase_eq_sub (Finset.mem_univ v), hsum, hxr]; ring
    · have hnb : (starGraph r).neighborFinset v = {r} := by
        ext w; simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hvr, fun hwr ↦ ⟨hwr ▸ hvr, Or.inr hwr⟩⟩
      rw [degree_starGraph_of_ne_center hvr, hnb, Finset.sum_singleton, hxr]; ring
  have hsurj : Function.Surjective f := fun ⟨a, b⟩ ↦ by
    refine ⟨fun w ↦ if w = r then a else if w = u₀ then b - a else 0, Prod.ext (by simp [f]) ?_⟩
    dsimp [f]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hu₀_mem : u₀ ∈ (Finset.univ : Finset V).erase r :=
      Finset.mem_erase.mpr ⟨hu₀r, Finset.mem_univ u₀⟩
    rw [← Finset.add_sum_erase _ _ hu₀_mem]
    have hrest : ∑ w ∈ ((Finset.univ : Finset V).erase r).erase u₀,
        (if w = r then a else if w = u₀ then b - a else 0) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        obtain ⟨hwu₀, hwr⟩ := Finset.mem_erase.mp hw
        simp [(Finset.mem_erase.mp hwr).1, hwu₀]
    simp [hu₀r, hrest]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi] at hrn
  have hge : Fintype.card V - 2 ≤ (starGraph r).laplacianMultiplicity 1 := by
    rw [← (starGraph r).finrank_laplacianEigenspace_eq_laplacianMultiplicity 1]
    have := Submodule.finrank_mono hsub; omega
  omega

/-- Family-level sharpness of the Grone–Merris–Sunder bound on `SimpleGraph.clawGraph p` for every
`2 ≤ p`: the Laplacian eigenvalue `1` satisfies
`((clawGraph p).laplacianMultiplicity 1 : ℤ) = ((clawGraph p).leaves.card : ℤ) - 1`. -/
theorem laplacianMultiplicity_clawGraph_one {p : ℕ} (hp : 2 ≤ p) :
    ((clawGraph p).laplacianMultiplicity 1 : ℤ) = ((clawGraph p).leaves.card : ℤ) - 1 := by
  have hcard : 3 ≤ Fintype.card (Option (Fin p)) := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  let e : clawGraph p ≃g starGraph (none : Option (Fin p)) :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by simp [starGraph_adj] }
  have hm : (clawGraph p).laplacianMultiplicity 1 = p - 1 := by
    rw [e.laplacianMultiplicity_eq, laplacianMultiplicity_starGraph_one none hcard,
      Fintype.card_option, Fintype.card_fin]
    omega
  have hl : (clawGraph p).leaves.card = p := by
    rw [card_leaves_clawGraph]; simp [show p ≠ 1 by omega]
  omega

/-- Hypothesis-sharpness counterexample on `Fin 3`: the 3-cycle `⊤ : SimpleGraph (Fin 3)` is
connected but not a tree, has `0` leaves, and has Laplacian eigenvalue `3` of multiplicity `2`,
violating the Grone–Merris–Sunder bound once acyclicity is dropped. -/
theorem grone_merris_sunder_counterexample_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsTree ∧
      (⊤ : SimpleGraph (Fin 3)).leaves.card = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).laplacianMultiplicity 3 = 2 := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun hT ↦ ?_, by decide, laplacianMultiplicity_top_fin_three⟩
  · by_cases huv : u = v
    · subst huv; exact .rfl
    · exact Adj.reachable huv
  · exact hT.isAcyclic.cliqueFree_three ({0, 1, 2} : Finset (Fin 3))
      (is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩)

end Witnesses

end SimpleGraph
