module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

/-!
# Subtree Geodesic Projection, Helly's Theorem, Longest Paths, and Leaf-Hull Structure

This module develops geodesic projection onto subtrees, the tree Helly property, intersection and
degree properties of longest paths in finite trees, and the leaf characterization of subtree hulls
on canonical `SimpleGraph V` with `hT : T.IsTree`:

1. **Subtree distances and geodesic projection (`SimpleGraph.IsTree.subtreeProj`)**:
   - Paths and graph distances in any subtree `H : T.Subgraph` (`hH : H.IsSubtree`) agree with
     those in the ambient tree `T` (`IsTree.uniquePath_coe_map`, `IsTree.dist_coe_eq`).
   - For any tree `T` (finite or infinite), any subtree `H`, and any vertex `x : V`, there is a
     unique vertex `p = hT.subtreeProj hH x ∈ H.verts` lying on `hT.uniquePath x w` for every
     `w ∈ H.verts`, equivalently minimizing `T.dist x w` and satisfying the exact additivity
     identity `T.dist x p + T.dist p w = T.dist x w`.
2. **Helly's theorem for finite families of subtrees** (Gyárfás–Lehel 1970; Horn 1972):
   - Every finite family of pairwise-intersecting subtrees of a (possibly infinite) tree has a
     common vertex, formulated both for `Finset T.Subgraph`
     (`IsTree.exists_mem_verts_of_pairwise_inter`) and for `Fin s`-indexed families
     (`IsTree.exists_mem_verts_fin_of_pairwise_inter`).
3. **Longest paths in finite trees**:
   - Any two diameter-realizing paths in a tree share a vertex
     (`IsTree.exists_mem_support_of_max_dist`), so by Helly's theorem all diameter-realizing paths
     in a finite tree share a common vertex (`IsTree.exists_vertex_mem_all_max_dist_paths`), which
     has degree at least `2` whenever the diameter is at least `2`
     (`IsTree.exists_nonleaf_mem_all_max_dist_paths`).
   - Every endpoint of a positive-length diameter-realizing path has degree `1`
     (`IsTree.degree_eq_one_of_max_dist`).
4. **Subtree hull of leaves in a finite tree**:
   - Passing to any subgraph never increases vertex degrees (`Subgraph.degree_coe_le`).
   - In a finite tree, a vertex of degree at most `1` outside a nonempty set `S` never enters
     `T.subtreeHull S` (`IsTree.notMem_verts_subtreeHull_of_degree_le_one`), and when `S` consists
     of at least two leaves of `T`, the leaves of `(T.subtreeHull S).coe` are precisely `S`
     (`IsTree.degree_coe_subtreeHull_eq_one_iff`).
5. **Concrete positive and sharpness witnesses**:
   - Positive Helly witness on `pathGraph 4` (`SimpleGraph.pathGraph_four_helly_witness`).
   - Sharpness witness on `cycleGraph 3` (`SimpleGraph.cycleGraph_three_not_helly`) showing that
     acyclicity cannot be omitted from Helly's theorem.

## Main declarations

- `SimpleGraph.IsTree.uniquePath_coe_map`, `SimpleGraph.IsTree.dist_coe_eq`,
  `SimpleGraph.IsTree.existsUnique_subtreeProj`, `SimpleGraph.IsTree.subtreeProj`,
  `SimpleGraph.IsTree.subtreeProj_mem_verts`,
  `SimpleGraph.IsTree.subtreeProj_mem_uniquePath_support`,
  `SimpleGraph.IsTree.dist_add_dist_subtreeProj`, `SimpleGraph.IsTree.dist_subtreeProj_le`,
  `SimpleGraph.IsTree.subtreeProj_eq_self_of_mem`, `SimpleGraph.IsTree.subtreeProj_unique`
- `SimpleGraph.IsTree.exists_mem_verts_of_pairwise_inter`,
  `SimpleGraph.IsTree.exists_mem_verts_fin_of_pairwise_inter`
- `SimpleGraph.IsTree.exists_mem_support_of_max_dist`,
  `SimpleGraph.IsTree.exists_vertex_mem_all_max_dist_paths`,
  `SimpleGraph.IsTree.exists_nonleaf_mem_all_max_dist_paths`,
  `SimpleGraph.IsTree.degree_eq_one_of_max_dist`
- `SimpleGraph.Subgraph.degree_coe_le`,
  `SimpleGraph.IsTree.notMem_verts_subtreeHull_of_degree_le_one`,
  `SimpleGraph.IsTree.degree_coe_subtreeHull_eq_one_iff`
- `SimpleGraph.pathGraph_four_helly_witness`, `SimpleGraph.cycleGraph_three_not_helly`

## References

* Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
  *Leaf-to-leaf paths and cycles in degree-critical graphs*, arXiv:2504.11656 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Subtree Distances and Geodesic Projection -/

section SubtreeProj

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path between two vertices of a subtree `H`, mapped along `H.hom`, coincides
with their unique simple path in the ambient tree `T`. -/
theorem IsTree.uniquePath_coe_map (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) :
    (hH.isTree.uniquePath u v).map H.hom = hT.uniquePath u.val v.val :=
  hT.uniquePath_eq_of_isPath ((hH.isTree.uniquePath_isPath u v).map H.hom_injective)

/-- Graph distance in any subtree `H` of a tree `T` agrees with graph distance in `T`. -/
theorem IsTree.dist_coe_eq (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) :
    H.coe.dist u v = T.dist u.val v.val := by
  calc
    H.coe.dist u v = (hH.isTree.uniquePath u v).length :=
      (hH.isTree.uniquePath_length_eq_dist u v).symm
    _ = ((hH.isTree.uniquePath u v).map H.hom).length := (Walk.length_map _ _).symm
    _ = (hT.uniquePath u.val v.val).length := congrArg Walk.length (hT.uniquePath_coe_map hH u v)
    _ = T.dist u.val v.val := hT.uniquePath_length_eq_dist u.val v.val

private lemma IsTree.exists_first_mem_uniquePath (hT : T.IsTree) {S : Set V} {x y : V}
    (hy : y ∈ S) :
    ∃ p ∈ S, p ∈ (hT.uniquePath x y).support ∧
      ∀ z ∈ (hT.uniquePath x p).support, z ∈ S → z = p := by
  classical
  have hne : ∃ n : ℕ, n ≤ (hT.uniquePath x y).length ∧ (hT.uniquePath x y).getVert n ∈ S :=
    ⟨(hT.uniquePath x y).length, le_rfl, by simpa [Walk.getVert_length] using hy⟩
  let k : ℕ := Nat.find hne
  have hk_le : k ≤ (hT.uniquePath x y).length := (Nat.find_spec hne).1
  have hk_mem : (hT.uniquePath x y).getVert k ∈ S := (Nat.find_spec hne).2
  have hk_min : ∀ m < k, ¬(m ≤ (hT.uniquePath x y).length ∧ (hT.uniquePath x y).getVert m ∈ S) :=
    fun m hm ↦ Nat.find_min hne hm
  let p : V := (hT.uniquePath x y).getVert k
  have hp_supp : p ∈ (hT.uniquePath x y).support := (hT.uniquePath x y).getVert_mem_support k
  refine ⟨p, hk_mem, hp_supp, fun z hz_xp hzS ↦ ?_⟩
  have hlen_xp : (hT.uniquePath x p).length = k := by
    have h1 : (hT.uniquePath x p).length ≤ (hT.uniquePath x y).length := by
      rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hp_supp
      omega
    have hget : (hT.uniquePath x y).getVert (hT.uniquePath x p).length = p := by
      rw [← hT.uniquePath_append_of_mem_support hp_supp, Walk.getVert_append]
      simp
    exact (hT.uniquePath_isPath x y).getVert_injOn h1 hk_le hget
  obtain ⟨m, hmz, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_xp
  have hm_eq_y : (hT.uniquePath x y).getVert m = z := by
    rw [← hT.uniquePath_append_of_mem_support hp_supp, Walk.getVert_append]
    by_cases hlt : m < (hT.uniquePath x p).length
    · simp [hlt, hmz]
    · have hmeq : m = (hT.uniquePath x p).length := by omega
      rw [ite_eq_right hlt, hmeq, Nat.sub_self, Walk.getVert_zero, ← hmz, hmeq,
        Walk.getVert_length]
  have hm_ge_k : k ≤ m := by
    by_contra hlt
    exact hk_min m (Nat.lt_of_not_ge hlt) ⟨by omega, hm_eq_y.symm ▸ hzS⟩
  have hmk : m = k := by omega
  rw [← hmz, hmk, ← hlen_xp, Walk.getVert_length]

private lemma IsTree.exists_median (hT : T.IsTree) (x p q : V) :
    ∃ r : V, r ∈ (hT.uniquePath x p).support ∧ r ∈ (hT.uniquePath x q).support ∧
      r ∈ (hT.uniquePath p q).support := by
  obtain ⟨r, hr_xq, hr_px, hr_first⟩ :=
    hT.exists_first_mem_uniquePath (S := (hT.pathSubgraph x q).verts) (x := p) (y := x)
      (hT.left_mem_verts_pathSubgraph x q)
  have hr_xq' : r ∈ (hT.uniquePath x q).support := (hT.mem_verts_pathSubgraph_iff).mp hr_xq
  have hr_xp : r ∈ (hT.uniquePath x p).support := by
    rw [← hT.uniquePath_reverse p x, Walk.support_reverse, List.mem_reverse]
    exact hr_px
  refine ⟨r, hr_xp, hr_xq', ?_⟩
  let w : T.Walk p q := (hT.uniquePath p r).append (hT.uniquePath r q)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨(hT.uniquePath_isPath p r).support_nodup,
      (hT.uniquePath_isPath r q).support_nodup.tail, fun z hz1 hz2 ↦ ?_⟩
    have hz_rq : z ∈ (hT.uniquePath r q).support := List.mem_of_mem_tail hz2
    have hle : hT.pathSubgraph r q ≤ hT.pathSubgraph x q :=
      hT.pathSubgraph_le_right_of_mem_verts hr_xq
    have hz_xq : z ∈ (hT.pathSubgraph x q).verts :=
      hle.1 ((hT.mem_verts_pathSubgraph_iff).mpr hz_rq)
    have hzr : z = r := hr_first z hz1 hz_xq
    rw [hzr] at hz2
    have hnodup := (hT.uniquePath_isPath r q).support_nodup
    cases h : hT.uniquePath r q with
    | nil =>
      rw [h] at hz2
      simp at hz2
    | cons hadj tail =>
      rw [h, Walk.support_cons, List.nodup_cons] at hnodup
      rw [h, Walk.support_cons, List.tail_cons] at hz2
      exact hnodup.1 hz2
  rw [← hT.uniquePath_eq_of_isPath hw_path]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath p r).end_mem_support)

/-- In any tree `T` (finite or infinite), for every subtree `H` and every vertex `x`, there exists
a unique vertex `p ∈ H.verts` lying on the unique path from `x` to every vertex `w ∈ H.verts`. -/
theorem IsTree.existsUnique_subtreeProj (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (x : V) :
    ∃! p : V, p ∈ H.verts ∧ ∀ w ∈ H.verts, p ∈ (hT.uniquePath x w).support := by
  obtain ⟨y, hy⟩ := hH.nonempty_verts
  obtain ⟨p, hpH, -, hp_first⟩ := hT.exists_first_mem_uniquePath (S := H.verts) (x := x) hy
  have hp_on : ∀ w ∈ H.verts, p ∈ (hT.uniquePath x w).support := by
    intro w hw
    obtain ⟨q, hqH, hq_xw, hq_first⟩ := hT.exists_first_mem_uniquePath (S := H.verts) (x := x) hw
    obtain ⟨r, hr_xp, hr_xq, hr_pq⟩ := hT.exists_median x p q
    have hrH : r ∈ H.verts :=
      (hT.pathSubgraph_le_of_isSubtree hH hpH hqH).1 ((hT.mem_verts_pathSubgraph_iff).mpr hr_pq)
    have hrp : r = p := hp_first r hr_xp hrH
    have hrq : r = q := hq_first r hr_xq hrH
    exact hrp ▸ hrq ▸ hq_xw
  refine ⟨p, ⟨hpH, hp_on⟩, fun p' ⟨hp'H, hp'_on⟩ ↦ ?_⟩
  exact hT.isAncestor_antisymm (hp'_on p hpH) (hp_on p' hp'H)

/-- The geodesic projection of a vertex `x` onto a subtree `H` of a tree `T`: the unique vertex of
`H` lying on the unique path from `x` to every vertex of `H`. -/
noncomputable def IsTree.subtreeProj (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (x : V) : V :=
  Classical.choose (hT.existsUnique_subtreeProj hH x)

/-- The geodesic projection `hT.subtreeProj hH x` belongs to `H.verts`. -/
theorem IsTree.subtreeProj_mem_verts (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (x : V) :
    hT.subtreeProj hH x ∈ H.verts :=
  (Classical.choose_spec (hT.existsUnique_subtreeProj hH x)).1.1

/-- For every `w ∈ H.verts`, the geodesic projection `hT.subtreeProj hH x` lies on the unique path
from `x` to `w`. -/
theorem IsTree.subtreeProj_mem_uniquePath_support (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) (x : V) {w : V} (hw : w ∈ H.verts) :
    hT.subtreeProj hH x ∈ (hT.uniquePath x w).support :=
  (Classical.choose_spec (hT.existsUnique_subtreeProj hH x)).1.2 w hw

/-- Distance additivity through the geodesic projection: for every `w ∈ H.verts`,
`T.dist x (hT.subtreeProj hH x) + T.dist (hT.subtreeProj hH x) w = T.dist x w`. -/
theorem IsTree.dist_add_dist_subtreeProj (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (x : V) {w : V} (hw : w ∈ H.verts) :
    T.dist x (hT.subtreeProj hH x) + T.dist (hT.subtreeProj hH x) w = T.dist x w :=
  hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.subtreeProj_mem_uniquePath_support hH x hw)

/-- The geodesic projection `hT.subtreeProj hH x` minimizes graph distance from `x` over
`H.verts`. -/
theorem IsTree.dist_subtreeProj_le (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (x : V) {w : V} (hw : w ∈ H.verts) :
    T.dist x (hT.subtreeProj hH x) ≤ T.dist x w := by
  have h := hT.dist_add_dist_subtreeProj hH x hw
  omega

/-- If `x ∈ H.verts`, then its geodesic projection onto `H` is `x` itself. -/
@[simp]
theorem IsTree.subtreeProj_eq_self_of_mem (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {x : V} (hx : x ∈ H.verts) :
    hT.subtreeProj hH x = x := by
  have h := hT.subtreeProj_mem_uniquePath_support hH x hx
  simpa [IsTree.uniquePath_self] using h

/-- Uniqueness characterization of `hT.subtreeProj hH x`: any `p ∈ H.verts` lying on every path
`hT.uniquePath x w` (`w ∈ H.verts`) equals `hT.subtreeProj hH x`. -/
theorem IsTree.subtreeProj_unique (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {x p : V} (hpH : p ∈ H.verts) (hp : ∀ w ∈ H.verts, p ∈ (hT.uniquePath x w).support) :
    p = hT.subtreeProj hH x :=
  (Classical.choose_spec (hT.existsUnique_subtreeProj hH x)).2 p ⟨hpH, hp⟩

end SubtreeProj

/-! ### 2. Helly's Theorem for Finite Families of Subtrees -/

section TreeHelly

variable {V : Type*} {T : SimpleGraph V}

/-- **Helly's theorem for subtrees (Finset form)** (Gyárfás–Lehel 1970; Horn 1972): in any tree
`T` (finite or infinite), any finite family of pairwise-intersecting subtrees has a common
vertex. -/
theorem IsTree.exists_mem_verts_of_pairwise_inter (hT : T.IsTree) (ℱ : Finset T.Subgraph)
    (hsub : ∀ H ∈ ℱ, H.IsSubtree)
    (hinter : ∀ H₁ ∈ ℱ, ∀ H₂ ∈ ℱ, (H₁.verts ∩ H₂.verts).Nonempty) :
    ∃ v : V, ∀ H ∈ ℱ, v ∈ H.verts := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · exact ⟨r, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · let distProj : T.Subgraph → ℕ := fun H ↦
      if hH : H ∈ ℱ then T.dist r (hT.subtreeProj (hsub H hH) r) else 0
    obtain ⟨H₀, hH₀, hmax⟩ := Finset.exists_max_image ℱ distProj hℱne
    let v : V := hT.subtreeProj (hsub H₀ hH₀) r
    refine ⟨v, fun H hH ↦ ?_⟩
    obtain ⟨w, hw₀, hw⟩ := hinter H₀ hH₀ H hH
    let pH : V := hT.subtreeProj (hsub H hH) r
    have hv_on : v ∈ (hT.uniquePath r w).support :=
      hT.subtreeProj_mem_uniquePath_support (hsub H₀ hH₀) r hw₀
    have hpH_on : pH ∈ (hT.uniquePath r w).support :=
      hT.subtreeProj_mem_uniquePath_support (hsub H hH) r hw
    have hdist_le : T.dist r pH ≤ T.dist r v := by
      simpa only [distProj, hH, hH₀, ↓reduceDIte] using hmax H hH
    have hv_on_pHw : v ∈ (hT.uniquePath pH w).support := by
      have happ := hT.uniquePath_append_of_mem_support hpH_on
      have hlen_pH : (hT.uniquePath r pH).length = T.dist r pH :=
        hT.uniquePath_length_eq_dist r pH
      have hlen_v : (hT.uniquePath r v).length = T.dist r v :=
        hT.uniquePath_length_eq_dist r v
      obtain ⟨k, hkv, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_on
      have hk_eq : k = T.dist r v := by
        have hlen_le : (hT.uniquePath r v).length ≤ (hT.uniquePath r w).length := by
          rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
          have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_on
          omega
        have hget : (hT.uniquePath r w).getVert (hT.uniquePath r v).length = v := by
          rw [← hT.uniquePath_append_of_mem_support hv_on, Walk.getVert_append]
          simp
        exact ((hT.uniquePath_isPath r w).getVert_injOn hk_le hlen_le (hkv.trans hget.symm)).trans
          hlen_v
      rw [← hkv, ← happ, Walk.getVert_append, ite_eq_right (by omega)]
      exact (hT.uniquePath pH w).getVert_mem_support (k - (hT.uniquePath r pH).length)
    have hleH : hT.pathSubgraph pH w ≤ H :=
      hT.pathSubgraph_le_of_isSubtree (hsub H hH)
        (hT.subtreeProj_mem_verts (hsub H hH) r) hw
    exact hleH.1 ((hT.mem_verts_pathSubgraph_iff).mpr hv_on_pHw)

/-- **Helly's theorem for subtrees (`Fin`-indexed form)**: any finite `Fin s`-indexed family of
pairwise-intersecting subtrees of a (possibly infinite) tree `T` has a common vertex. -/
theorem IsTree.exists_mem_verts_fin_of_pairwise_inter (hT : T.IsTree) {s : ℕ}
    (F : Fin s → T.Subgraph) (hsub : ∀ i : Fin s, (F i).IsSubtree)
    (hinter : ∀ i j : Fin s, i < j → ((F i).verts ∩ (F j).verts).Nonempty) :
    ∃ v : V, ∀ i : Fin s, v ∈ (F i).verts := by
  classical
  let ℱ : Finset T.Subgraph := Finset.univ.image F
  have hℱ_sub : ∀ H ∈ ℱ, H.IsSubtree := by
    intro H hH
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH
    exact hsub i
  have hℱ_inter : ∀ H₁ ∈ ℱ, ∀ H₂ ∈ ℱ, (H₁.verts ∩ H₂.verts).Nonempty := by
    intro H₁ hH₁ H₂ hH₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH₁
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hH₂
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hinter i j hij
    · rw [Set.inter_self]
      exact (hsub i).nonempty_verts
    · rw [Set.inter_comm]
      exact hinter j i hji
  obtain ⟨v, hv⟩ := hT.exists_mem_verts_of_pairwise_inter ℱ hℱ_sub hℱ_inter
  exact ⟨v, fun i ↦ hv (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i))⟩

end TreeHelly

/-! ### 3. Longest Paths in Finite Trees -/

section LongestPaths

variable {V : Type*} {T : SimpleGraph V}

/-- Any two paths realizing the maximum distance `m` in a tree `T` must share a vertex. -/
theorem IsTree.exists_mem_support_of_max_dist (hT : T.IsTree) {m : ℕ}
    (hmax : ∀ a b : V, T.dist a b ≤ m) {u₁ v₁ u₂ v₂ : V}
    (h₁ : T.dist u₁ v₁ = m) (h₂ : T.dist u₂ v₂ = m) :
    ∃ w : V, w ∈ (hT.uniquePath u₁ v₁).support ∧ w ∈ (hT.uniquePath u₂ v₂).support := by
  by_contra hdisj
  push Not at hdisj
  let H₁ : T.Subgraph := hT.pathSubgraph u₁ v₁
  let H₂ : T.Subgraph := hT.pathSubgraph u₂ v₂
  have hH₁ : H₁.IsSubtree := hT.isSubtree_pathSubgraph u₁ v₁
  have hH₂ : H₂.IsSubtree := hT.isSubtree_pathSubgraph u₂ v₂
  let x : V := hT.subtreeProj hH₁ u₂
  have hxH₁ : x ∈ H₁.verts := hT.subtreeProj_mem_verts hH₁ u₂
  let y : V := hT.subtreeProj hH₂ x
  have hyH₂ : y ∈ H₂.verts := hT.subtreeProj_mem_verts hH₂ x
  have hxy_ne : x ≠ y := fun heq ↦
    hdisj x ((hT.mem_verts_pathSubgraph_iff).mp hxH₁)
      ((hT.mem_verts_pathSubgraph_iff).mp (heq ▸ hyH₂))
  have hxy_pos : 1 ≤ T.dist x y := hT.connected.pos_dist_of_ne hxy_ne
  have hyxa : ∀ a ∈ H₁.verts, T.dist y x + T.dist x a = T.dist y a := by
    intro a ha
    have h1 : T.dist x y + T.dist y u₂ = T.dist x u₂ :=
      hT.dist_add_dist_subtreeProj hH₂ x (hT.left_mem_verts_pathSubgraph u₂ v₂)
    have h2 : T.dist u₂ x + T.dist x a = T.dist u₂ a :=
      hT.dist_add_dist_subtreeProj hH₁ u₂ ha
    have h3 : T.dist u₂ a ≤ T.dist u₂ y + T.dist y a := hT.connected.dist_triangle
    have h4 : T.dist y a ≤ T.dist y x + T.dist x a := hT.connected.dist_triangle
    rw [T.dist_comm (u := x) (v := u₂), T.dist_comm (u := y) (v := u₂)] at h1
    rw [T.dist_comm (u := y) (v := x)] at h4 ⊢
    omega
  have hbridge : ∀ a ∈ H₁.verts, ∀ b ∈ H₂.verts,
      T.dist a b = T.dist a x + T.dist x y + T.dist y b := by
    intro a ha b hb
    have hy_on_xb : y ∈ (hT.uniquePath x b).support :=
      hT.subtreeProj_mem_uniquePath_support hH₂ x hb
    have hproj_b : hT.subtreeProj hH₁ b = x := by
      refine (hT.subtreeProj_unique hH₁ hxH₁ fun c hc ↦ ?_).symm
      let pb : V := hT.subtreeProj hH₁ b
      have hpbH₁ : pb ∈ H₁.verts := hT.subtreeProj_mem_verts hH₁ b
      have hpb_on_xb : pb ∈ (hT.uniquePath x b).support := by
        rw [← hT.uniquePath_reverse b x, Walk.support_reverse, List.mem_reverse]
        exact hT.subtreeProj_mem_uniquePath_support hH₁ b hxH₁
      have hpb_cases : pb ∈ (hT.uniquePath x y).support ∨ pb ∈ (hT.uniquePath y b).support := by
        rw [← hT.uniquePath_append_of_mem_support hy_on_xb] at hpb_on_xb
        exact (Walk.mem_support_append_iff _ _).mp hpb_on_xb
      have hpb_eq_x : pb = x := by
        rcases hpb_cases with hpb_xy | hpb_yb
        · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hpb_xy
          have h2 := hyxa pb hpbH₁
          rw [T.dist_comm (u := y) (v := x), T.dist_comm (u := y) (v := pb)] at h2
          have h0 : T.dist x pb = 0 := by omega
          exact (hT.connected.dist_eq_zero_iff.mp h0).symm
        · exfalso
          have hpbH₂ : pb ∈ H₂.verts :=
            (hT.pathSubgraph_le_of_isSubtree hH₂ hyH₂ hb).1
              ((hT.mem_verts_pathSubgraph_iff).mpr hpb_yb)
          exact hdisj pb ((hT.mem_verts_pathSubgraph_iff).mp hpbH₁)
            ((hT.mem_verts_pathSubgraph_iff).mp hpbH₂)
      rw [← hpb_eq_x]
      exact hT.subtreeProj_mem_uniquePath_support hH₁ b hc
    have hbx : T.dist b x + T.dist x a = T.dist b a := by
      have := hT.dist_add_dist_subtreeProj hH₁ b ha
      rwa [hproj_b] at this
    have hxyb : T.dist x y + T.dist y b = T.dist x b :=
      hT.dist_add_dist_subtreeProj hH₂ x hb
    rw [T.dist_comm (u := a) (v := b), T.dist_comm (u := a) (v := x)]
    rw [T.dist_comm (u := b) (v := x)] at hbx
    omega
  have hx_split : T.dist u₁ x + T.dist x v₁ = m := by
    rw [← h₁]
    exact hT.dist_add_dist_eq_of_mem_uniquePath_support ((hT.mem_verts_pathSubgraph_iff).mp hxH₁)
  have hy_split : T.dist u₂ y + T.dist y v₂ = m := by
    rw [← h₂]
    exact hT.dist_add_dist_eq_of_mem_uniquePath_support ((hT.mem_verts_pathSubgraph_iff).mp hyH₂)
  have hb11 := hbridge u₁ (hT.left_mem_verts_pathSubgraph u₁ v₁)
    u₂ (hT.left_mem_verts_pathSubgraph u₂ v₂)
  have hb12 := hbridge u₁ (hT.left_mem_verts_pathSubgraph u₁ v₁)
    v₂ (hT.right_mem_verts_pathSubgraph u₂ v₂)
  have hb21 := hbridge v₁ (hT.right_mem_verts_pathSubgraph u₁ v₁)
    u₂ (hT.left_mem_verts_pathSubgraph u₂ v₂)
  have hb22 := hbridge v₁ (hT.right_mem_verts_pathSubgraph u₁ v₁)
    v₂ (hT.right_mem_verts_pathSubgraph u₂ v₂)
  have hm11 := hmax u₁ u₂
  have hm12 := hmax u₁ v₂
  have hm21 := hmax v₁ u₂
  have hm22 := hmax v₁ v₂
  rw [T.dist_comm (u := v₁) (v := x)] at hb21 hb22
  rw [T.dist_comm (u := y) (v := u₂)] at hb11 hb21
  omega

/-- In a finite tree `T`, all paths realizing the maximum distance `m` pass through a single
common vertex. -/
theorem IsTree.exists_vertex_mem_all_max_dist_paths [Finite V] (hT : T.IsTree) {m : ℕ}
    (hmax : ∀ a b : V, T.dist a b ≤ m) :
    ∃ v : V, ∀ u w : V, T.dist u w = m → v ∈ (hT.uniquePath u w).support := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let pairs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ T.dist p.1 p.2 = m
  let ℱ : Finset T.Subgraph := pairs.image fun p ↦ hT.pathSubgraph p.1 p.2
  have hsub : ∀ H ∈ ℱ, H.IsSubtree := by
    intro H hH
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hH
    exact hT.isSubtree_pathSubgraph p.1 p.2
  have hinter : ∀ H₁ ∈ ℱ, ∀ H₂ ∈ ℱ, (H₁.verts ∩ H₂.verts).Nonempty := by
    intro H₁ hH₁ H₂ hH₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hH₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hH₂
    obtain ⟨w, hw1, hw2⟩ := hT.exists_mem_support_of_max_dist hmax
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
    exact ⟨w, (hT.mem_verts_pathSubgraph_iff).mpr hw1, (hT.mem_verts_pathSubgraph_iff).mpr hw2⟩
  obtain ⟨v, hv⟩ := hT.exists_mem_verts_of_pairwise_inter ℱ hsub hinter
  refine ⟨v, fun u w huw ↦ ?_⟩
  have hpair : (u, w) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ w⟩, huw⟩
  exact (hT.mem_verts_pathSubgraph_iff).mp (hv _ (Finset.mem_image_of_mem _ hpair))

/-- Every endpoint of a positive-length maximum-distance path in a finite tree has degree `1`. -/
theorem IsTree.degree_eq_one_of_max_dist [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {m : ℕ}
    (hm : 1 ≤ m) (hmax : ∀ a b : V, T.dist a b ≤ m) {u w : V} (huw : T.dist u w = m) :
    T.degree u = 1 ∧ T.degree w = 1 := by
  have hside : ∀ a b : V, T.dist a b = m → T.degree a = 1 := by
    intro a b hab
    have hne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab
      omega
    let p : T.Walk a b := hT.uniquePath a b
    have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne hne
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.snd, p.adj_snd hp_not_nil, fun z haz ↦ ?_⟩
    by_contra hzsnd
    have hz_not_supp : z ∉ p.support := fun hz ↦
      hzsnd (hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath a b) haz hz)
    let q : T.Walk z b := Walk.cons haz.symm p
    have hq_path : q.IsPath := (hT.uniquePath_isPath a b).cons hz_not_supp
    have hdist_zb : T.dist z b = m + 1 := by
      rw [← hT.uniquePath_length_eq_dist z b, ← hT.uniquePath_eq_of_isPath hq_path,
        Walk.length_cons, hT.uniquePath_length_eq_dist a b, hab]
    have hle := hmax z b
    omega
  exact ⟨hside u w huw, hside w u (T.dist_comm.trans huw)⟩

/-- In a finite tree whose diameter `m` satisfies `2 ≤ m`, there exists a non-leaf vertex
(`2 ≤ T.degree v`) lying on every path realizing distance `m`. -/
theorem IsTree.exists_nonleaf_mem_all_max_dist_paths [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ a b : V, T.dist a b ≤ m)
    (hex : ∃ u w : V, T.dist u w = m) :
    ∃ v : V, 2 ≤ T.degree v ∧ ∀ u w : V, T.dist u w = m → v ∈ (hT.uniquePath u w).support := by
  classical
  obtain ⟨v, hv⟩ := hT.exists_vertex_mem_all_max_dist_paths hmax
  obtain ⟨u₀, w₀, huw₀⟩ := hex
  by_cases hdeg : 2 ≤ T.degree v
  · exact ⟨v, hdeg, hv⟩
  · have hne₀ : u₀ ≠ w₀ := by
      rintro rfl
      rw [dist_self] at huw₀
      omega
    have hpos : 0 < T.degree v := by
      have : Nontrivial V := ⟨⟨u₀, w₀, hne₀⟩⟩
      exact lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial
        (T.minDegree_le_degree v)
    obtain ⟨x, hvx, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (by omega : T.degree v = 1)
    have hx_on_all : ∀ u w : V, T.dist u w = m → x ∈ (hT.uniquePath u w).support := by
      intro u w huw
      have hvm : v ∈ (hT.uniquePath u w).support := hv u w huw
      have hne : u ≠ w := by
        rintro rfl
        rw [dist_self] at huw
        omega
      by_cases hvu : v = u
      · subst hvu
        have hadj := (hT.uniquePath v w).adj_snd (Walk.not_nil_of_ne hne)
        rw [← huniq _ hadj]
        exact (hT.uniquePath v w).getVert_mem_support 1
      · have hadj := (hT.uniquePath v u).adj_snd (Walk.not_nil_of_ne hvu)
        have hmem_vu : x ∈ (hT.uniquePath v u).support := by
          rw [← huniq _ hadj]
          exact (hT.uniquePath v u).getVert_mem_support 1
        have hle := hT.pathSubgraph_le_left_of_mem_verts (u := u) (v := w) (w := v)
          ((hT.mem_verts_pathSubgraph_iff).mpr hvm)
        rw [hT.pathSubgraph_symm u v] at hle
        exact (hT.mem_verts_pathSubgraph_iff).mp
          (hle.1 ((hT.mem_verts_pathSubgraph_iff).mpr hmem_vu))
    have hx_deg : 2 ≤ T.degree x := by
      by_contra hlt
      have hx_pos : 0 < T.degree x := hvx.symm.degree_pos_left
      obtain ⟨y, -, huniq_x⟩ := degree_eq_one_iff_existsUnique_adj.mp (by omega : T.degree x = 1)
      have hyv : v = y := huniq_x v hvx.symm
      have hall : ∀ z : V, z = v ∨ z = x := by
        intro z
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hzx : z = x
          · exact Or.inr hzx
          · exfalso
            have hp_ne : ¬(hT.uniquePath v z).Nil := Walk.not_nil_of_ne (Ne.symm hzv)
            have hsnd : (hT.uniquePath v z).snd = x :=
              huniq _ ((hT.uniquePath v z).adj_snd hp_ne)
            have htail_ne : ¬(hT.uniquePath v z).tail.Nil :=
              Walk.not_nil_of_ne (hsnd.symm ▸ Ne.symm hzx)
            let w : V := (hT.uniquePath v z).tail.snd
            have hadj2 : T.Adj x w := hsnd ▸ (hT.uniquePath v z).tail.adj_snd htail_ne
            have hwv : w = v := (huniq_x w hadj2).trans hyv.symm
            have hnodup := (hT.uniquePath_isPath v z).support_nodup
            rw [← Walk.cons_tail_eq _ hp_ne, Walk.support_cons, List.nodup_cons] at hnodup
            have hmem : w ∈ (hT.uniquePath v z).tail.support :=
              (hT.uniquePath v z).tail.getVert_mem_support 1
            exact hnodup.1 (hwv ▸ hmem)
      have hdist_le1 : T.dist u₀ w₀ ≤ 1 := by
        rcases hall u₀ with rfl | rfl <;> rcases hall w₀ with rfl | rfl
        · simp
        · simp [dist_eq_one_iff_adj.mpr hvx]
        · simp [dist_eq_one_iff_adj.mpr hvx.symm]
        · simp
      omega
    exact ⟨x, hx_deg, hx_on_all⟩

end LongestPaths

/-! ### 4. Subtree Hull of Leaves in a Finite Tree -/

section SubtreeHullLeaves

variable {V : Type*} {G T : SimpleGraph V}

/-- The degree of a vertex `u` in the coerced graph `H.coe` of any subgraph `H : G.Subgraph` is
at most its degree in `G`. -/
theorem Subgraph.degree_coe_le [Fintype V] [DecidableRel G.Adj] (H : G.Subgraph)
    [Fintype H.verts] [DecidableRel H.coe.Adj] (u : H.verts) :
    H.coe.degree u ≤ G.degree u.val := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective
    (fun w : H.coe.neighborSet u ↦
        (⟨w.val.val, H.coe_adj_sub u w.val w.property⟩ : G.neighborSet u.val)) ?_
  intro w₁ w₂ heq
  exact Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet u.val ↦ x.val) heq))

private lemma notMem_support_of_degree_le_one [Fintype V] [DecidableRel G.Adj] {a b v : V}
    {p : G.Walk a b} (hp : p.IsPath) (hav : a ≠ v) (hbv : b ≠ v) (hdeg : G.degree v ≤ 1) :
    v ∉ p.support := by
  intro hv
  obtain ⟨p₁, p₂, -, -, happ⟩ := hp.mem_support_iff_exists_append.mp hv
  have hp₁ : ¬p₁.Nil := Walk.not_nil_of_ne hav
  have hp₂ : ¬p₂.Nil := Walk.not_nil_of_ne hbv.symm
  have hadj₁ : G.Adj v p₁.penultimate := (p₁.adj_penultimate hp₁).symm
  have hadj₂ : G.Adj v p₂.snd := p₂.adj_snd hp₂
  have hdeg1 : G.degree v = 1 := by
    have := hadj₁.degree_pos_left
    omega
  obtain ⟨y, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
  have h1 : p₁.penultimate = y := huniq _ hadj₁
  have h2 : p₂.snd = y := huniq _ hadj₂
  have hpm₁ : y ∈ p₁.support := h1 ▸ p₁.getVert_mem_support (p₁.length - 1)
  have hpm₂ : y ∈ p₂.support := h2 ▸ p₂.getVert_mem_support 1
  exact (happ ▸ hp).ne_of_mem_support_of_append (h1 ▸ hadj₁.ne') hpm₁ hpm₂ rfl

/-- In a finite tree `T`, a vertex `x ∉ S` of degree at most `1` cannot belong to the subtree hull
of any nonempty subset `S`. -/
theorem IsTree.notMem_verts_subtreeHull_of_degree_le_one [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {S : Set V} (hS : S.Nonempty) {x : V} (hxS : x ∉ S) (hdeg : T.degree x ≤ 1) :
    x ∉ (T.subtreeHull S).verts := by
  let H : T.Subgraph := (⊤ : T.Subgraph).deleteVerts {x}
  have hSH : S ⊆ H.verts := fun y hy ↦ ⟨Set.mem_univ y, fun heq ↦ hxS (heq ▸ hy)⟩
  have hH_sub : H.IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic,
      Subgraph.connected_iff_forall_exists_walk_subgraph]
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨⟨s₀, hSH hs₀⟩, fun {u v} hu hv ↦ ?_⟩
    have hx_not : x ∉ (hT.uniquePath u v).support :=
      notMem_support_of_degree_le_one (hT.uniquePath_isPath u v) hu.2 hv.2 hdeg
    refine ⟨hT.uniquePath u v,
      fun w hw ↦ ⟨Set.mem_univ w, fun hwx ↦
        hx_not (hwx ▸ (hT.uniquePath u v).mem_verts_toSubgraph.mp hw)⟩,
      fun {a b} hab ↦ Subgraph.deleteVerts_adj.mpr
        ⟨Set.mem_univ a,
         fun h ↦ hx_not (h ▸ (hT.uniquePath u v).mem_verts_toSubgraph.mp hab.fst_mem),
         Set.mem_univ b,
         fun h ↦ hx_not (h ▸ (hT.uniquePath u v).mem_verts_toSubgraph.mp hab.snd_mem),
         hab.adj_sub⟩⟩
  have hle : T.subtreeHull S ≤ H := subtreeHull_le_of_isSubtree hH_sub hSH
  exact fun hx_hull ↦ (hle.1 hx_hull).2 rfl

/-- In a finite tree `T`, if `S` is a set of at least two leaves (`∀ x ∈ S, T.degree x = 1`),
then the leaves of `(T.subtreeHull S).coe` are precisely the vertices of `S`. -/
theorem IsTree.degree_coe_subtreeHull_eq_one_iff [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    {S : Set V} (hScard : 2 ≤ S.ncard) (hSleaf : ∀ x ∈ S, T.degree x = 1)
    [Fintype (T.subtreeHull S).verts] [DecidableRel (T.subtreeHull S).coe.Adj]
    (u : (T.subtreeHull S).verts) :
    (T.subtreeHull S).coe.degree u = 1 ↔ u.val ∈ S := by
  have hS_nt : S.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  have hS_ne : S.Nonempty := hS_nt.nonempty
  have hH_sub : (T.subtreeHull S).IsSubtree := hT.isSubtree_subtreeHull hS_ne
  constructor
  · intro hdeg1
    by_contra huS
    let H' : T.Subgraph := (T.subtreeHull S).deleteVerts {u.val}
    have hSH' : S ⊆ H'.verts := fun y hy ↦
      ⟨T.subset_verts_subtreeHull S hy, fun heq ↦ huS (heq ▸ hy)⟩
    have hH'_sub : H'.IsSubtree := by
      rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic,
        Subgraph.connected_iff_forall_exists_walk_subgraph]
      obtain ⟨s₀, hs₀⟩ := hS_ne
      refine ⟨⟨s₀, hSH' hs₀⟩, fun {a b} ha hb ↦ ?_⟩
      have hab_path_le : hT.pathSubgraph a b ≤ T.subtreeHull S :=
        hT.pathSubgraph_le_of_isSubtree hH_sub ha.1 hb.1
      have hu_not_ab : u.val ∉ (hT.uniquePath a b).support := by
        intro hu_mem
        have ha' : a ∈ (T.subtreeHull S).verts := ha.1
        have hb' : b ∈ (T.subtreeHull S).verts := hb.1
        have hcoe_supp : (hT.uniquePath a b).support =
            (hH_sub.isTree.uniquePath ⟨a, ha'⟩ ⟨b, hb'⟩).support.map Subtype.val := by
          rw [← hT.uniquePath_coe_map hH_sub ⟨a, ha'⟩ ⟨b, hb'⟩]
          exact Walk.support_map (T.subtreeHull S).hom _
        rw [hcoe_supp, List.mem_map] at hu_mem
        obtain ⟨z, hz, hzu⟩ := hu_mem
        have hu_mem_coe : u ∈ (hH_sub.isTree.uniquePath ⟨a, ha'⟩ ⟨b, hb'⟩).support :=
          Subtype.ext hzu ▸ hz
        exact notMem_support_of_degree_le_one
          (hH_sub.isTree.uniquePath_isPath ⟨a, ha'⟩ ⟨b, hb'⟩)
          (fun h ↦ ha.2 (congrArg Subtype.val h))
          (fun h ↦ hb.2 (congrArg Subtype.val h))
          (by omega) hu_mem_coe
      refine ⟨hT.uniquePath a b,
        fun w hw ↦ ⟨hab_path_le.1 hw, fun hwu ↦
          hu_not_ab (hwu ▸ (hT.uniquePath a b).mem_verts_toSubgraph.mp hw)⟩,
        fun {c d} hcd ↦ Subgraph.deleteVerts_adj.mpr
          ⟨hab_path_le.1 hcd.fst_mem,
           fun h ↦ hu_not_ab (h ▸ (hT.uniquePath a b).mem_verts_toSubgraph.mp hcd.fst_mem),
           hab_path_le.1 hcd.snd_mem,
           fun h ↦ hu_not_ab (h ▸ (hT.uniquePath a b).mem_verts_toSubgraph.mp hcd.snd_mem),
           hab_path_le.2 hcd⟩⟩
    have hle : T.subtreeHull S ≤ H' := subtreeHull_le_of_isSubtree hH'_sub hSH'
    exact (hle.1 u.property).2 rfl
  · intro huS
    have hle : (T.subtreeHull S).coe.degree u ≤ 1 := by
      have h1 := Subgraph.degree_coe_le (T.subtreeHull S) u
      rw [hSleaf u.val huS] at h1
      exact h1
    have hpos : 0 < (T.subtreeHull S).coe.degree u := by
      obtain ⟨v, hvS, hvu⟩ := hS_nt.exists_ne u.val
      have : Nontrivial (T.subtreeHull S).verts :=
        ⟨⟨u, ⟨v, T.subset_verts_subtreeHull S hvS⟩, fun h ↦ hvu (congrArg Subtype.val h).symm⟩⟩
      exact lt_of_lt_of_le hH_sub.isTree.connected.preconnected.minDegree_pos_of_nontrivial
        ((T.subtreeHull S).coe.minDegree_le_degree u)
    omega

end SubtreeHullLeaves

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for Helly's theorem on `pathGraph 4`: the three pairwise-intersecting
subpaths `[0, 2]`, `[1, 3]`, and `[1, 2]` of `pathGraph 4` have a common vertex (`1` or `2`). -/
theorem pathGraph_four_helly_witness :
    let hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
    let F : Fin 3 → (pathGraph 4).Subgraph := fun
      | 0 => hT.pathSubgraph 0 2
      | 1 => hT.pathSubgraph 1 3
      | 2 => hT.pathSubgraph 1 2
    (∀ i : Fin 3, (F i).IsSubtree) ∧
      (∀ i j : Fin 3, i < j → ((F i).verts ∩ (F j).verts).Nonempty) ∧
      (∃ v : Fin 4, ∀ i : Fin 3, v ∈ (F i).verts) := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  have hv0 : (hT.pathSubgraph 0 2).verts = {0, 1, 2} :=
    hT.verts_pathSubgraph_of_adj_common_neighbor h01.symm h12 (by decide)
  have hv1 : (hT.pathSubgraph 1 3).verts = {1, 2, 3} :=
    hT.verts_pathSubgraph_of_adj_common_neighbor h12.symm h23 (by decide)
  have hv2 : (hT.pathSubgraph 1 2).verts = {1, 2} :=
    hT.verts_pathSubgraph_of_adj h12
  let F : Fin 3 → (pathGraph 4).Subgraph := fun
    | 0 => hT.pathSubgraph 0 2
    | 1 => hT.pathSubgraph 1 3
    | 2 => hT.pathSubgraph 1 2
  have hsub : ∀ i : Fin 3, (F i).IsSubtree := by
    intro i
    fin_cases i
    · exact hT.isSubtree_pathSubgraph 0 2
    · exact hT.isSubtree_pathSubgraph 1 3
    · exact hT.isSubtree_pathSubgraph 1 2
  have hinter : ∀ i j : Fin 3, i < j → ((F i).verts ∩ (F j).verts).Nonempty := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · exact ⟨1, by simp [F, hv0, hv1]⟩
    · exact ⟨1, by simp [F, hv0, hv2]⟩
    · exact ⟨1, by simp [F, hv1, hv2]⟩
  exact ⟨hsub, hinter, hT.exists_mem_verts_fin_of_pairwise_inter F hsub hinter⟩

private lemma isSubtree_subgraphOfAdj {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.subgraphOfAdj huv).IsSubtree := by
  have hconn : (G.subgraphOfAdj huv).Connected := by
    rw [← Adj.toSubgraph_toWalk huv]
    exact huv.toWalk.toSubgraph_connected
  rw [Subgraph.isSubtree_iff]
  refine ⟨hconn, isAcyclic_iff_forall_not_isCycle.mpr fun a c hc ↦ ?_⟩
  have hlen := hc.three_le_length
  have hfin : (G.subgraphOfAdj huv).verts.Finite := by
    rw [subgraphOfAdj_verts]
    exact Set.toFinite _
  have : Fintype (G.subgraphOfAdj huv).verts := hfin.fintype
  have hle : c.support.tail.length ≤ Fintype.card (G.subgraphOfAdj huv).verts :=
    hc.support_nodup.length_le_card
  have hcard : Fintype.card (G.subgraphOfAdj huv).verts ≤ 2 := by
    have hnc : (G.subgraphOfAdj huv).verts.ncard ≤ 2 := by
      rw [subgraphOfAdj_verts]
      exact (Set.ncard_pair huv.ne).le
    rwa [Set.ncard_eq_toFinset_card' _, Set.toFinset_card] at hnc
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]
    omega
  omega

/-- Sharpness witness for acyclicity in Helly's theorem: in `cycleGraph 3`, the three 2-vertex
edge subtrees are pairwise-intersecting subtrees with empty triple intersection. -/
theorem cycleGraph_three_not_helly :
    ∃ F : Fin 3 → (cycleGraph 3).Subgraph,
      (∀ i : Fin 3, (F i).IsSubtree) ∧
      (∀ i j : Fin 3, i < j → ((F i).verts ∩ (F j).verts).Nonempty) ∧
      ¬∃ v : Fin 3, ∀ i : Fin 3, v ∈ (F i).verts := by
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have h12 : (cycleGraph 3).Adj 1 2 := by decide
  have h20 : (cycleGraph 3).Adj 2 0 := by decide
  let F : Fin 3 → (cycleGraph 3).Subgraph := fun
    | 0 => (cycleGraph 3).subgraphOfAdj h01
    | 1 => (cycleGraph 3).subgraphOfAdj h12
    | 2 => (cycleGraph 3).subgraphOfAdj h20
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isSubtree_subgraphOfAdj h01
    · exact isSubtree_subgraphOfAdj h12
    · exact isSubtree_subgraphOfAdj h20
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · exact ⟨1, by simp [F, subgraphOfAdj_verts]⟩
    · exact ⟨0, by simp [F, subgraphOfAdj_verts]⟩
    · exact ⟨2, by simp [F, subgraphOfAdj_verts]⟩
  · rintro ⟨v, hv⟩
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp only [F, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
    fin_cases v <;> simp at h0 h1 h2

end Witnesses

end SimpleGraph
