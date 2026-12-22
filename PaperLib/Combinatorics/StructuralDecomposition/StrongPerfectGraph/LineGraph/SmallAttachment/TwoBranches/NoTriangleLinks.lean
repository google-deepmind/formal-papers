/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.CycleTriangleConfig
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.HoleCutLink
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# No link onto the triangle

This file rules out two kinds of neighbours of `p₁` in the two-branch case. If `p₁` has a unique
neighbour inside the rung, that neighbour can be linked onto a triangle. If `p₁` has two nonadjacent
neighbours, then `p₁` itself can be linked onto a triangle. Both contradict the fact that a vertex
of a Berge graph that can be linked onto a triangle has at least two neighbours in it.

## Main results

* `interior_singleton_absurd`: `p₁` has no unique neighbour inside a rung
* `nonadjacent_neighbors_absurd`: `p₁` has no two nonadjacent neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
variable {H : SimpleGraph (Fin n)} {K : Set V}
variable {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
variable {F : Set V} {P : List V} {p₁ p₂ : V}

private theorem absurd_of_link (hG : IsBerge G) {v α β t : V}
    (hlink : VertexCanBeLinkedOntoTriangle G v α β t)
    (h1 : ¬ (G.Adj v α ∧ G.Adj v β)) (h2 : ¬ (G.Adj v α ∧ G.Adj v t))
    (h3 : ¬ (G.Adj v β ∧ G.Adj v t)) : False := by
  classical
  rcases adj_two_of_linked_onto_triangle G hG v α β t hlink with hh | hh | hh
  · exact h1 hh
  · exact h2 hh
  · exact h3 hh

/-- The image under `φ` of the edge read off a vertex of the appearance. -/
private theorem symm_val {y : V} (hy : y ∈ K) : (↑(φ (φ.symm ⟨y, hy⟩)) : V) = y :=
  congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)

/-- Distinct vertices of the appearance read off distinct edges. -/
private theorem symm_edge_ne {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    (φ.symm ⟨x, hx⟩).val ≠ (φ.symm ⟨y, hy⟩).val := by
  classical
  intro hh
  exact hxy (((symm_val (φ := φ) hx).symm.trans
    (congrArg (fun d : H.edgeSet => (↑(φ d) : V)) (Subtype.ext hh))).trans (symm_val (φ := φ) hy))

/-- Every neighbour of the first end lies on the first branch. -/
private theorem edge_mem_trackEdges_of_adj (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ : List (Fin n)} (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    {y : V} (hy : y ∈ K) (hpy : G.Adj p₁ y) : (φ.symm ⟨y, hy⟩).val ∈ trackEdges q₁ := by
  have hpF : p₁ ∈ F := by
    rw [← h.vertexSet_eq]
    exact List.mem_of_mem_head? h.isPathFrom.head?_eq
  have hval := symm_val (φ := φ) hy
  exact hX₁ ⟨(φ.symm ⟨y, hy⟩).property, hval.symm ▸ hy, p₁, ⟨hpF,
      IsNonlocalAttachmentPath.ends_ne h⟩,
      hval.symm ▸ hpy.symm⟩

/-- The star of `c` is contained in the appearance. -/
private theorem star_subset_K (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂) (c : Fin n) :
    N c ⊆ K := by
  intro y hy
  rw [h.star_eq c] at hy
  obtain ⟨e, he, _, rfl⟩ := hy
  exact (φ ⟨e, he⟩).property

/-- A vertex of the star of `c` reads off an edge incident with `c`. -/
private theorem star_edge (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂) {c : Fin n}
    {x : V}
    (hx : x ∈ N c) (hxK : x ∈ K) : c ∈ (φ.symm ⟨x, hxK⟩).val := by
  rw [h.star_eq c] at hx
  obtain ⟨e, he, ⟨-, hce⟩, hxe⟩ := hx
  have h1 : (⟨x, hxK⟩ : ↥K) = φ ⟨e, he⟩ := Subtype.ext hxe
  rw [h1]
  simpa using hce

/-- If the edge of `H` read off from `r` does not contain `u`, then `r` has at most one neighbour in
the star of `u`. -/
private theorem not_adj_two_of_star (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {r : V} (hrK : r ∈ K) {u : Fin n} (hune : u ∉ (φ.symm ⟨r, hrK⟩).val) {x y : V} (hx : x ∈ N u)
    (hy : y ∈ N u) (hxy : x ≠ y) : ¬ (G.Adj r x ∧ G.Adj r y) := by
  have hval := symm_val (φ := φ) hrK
  rintro ⟨h1, h2⟩
  refine no_two_star_neighbors h.isBipartite h.star_eq hx hy hxy
    (φ.symm ⟨r, hrK⟩).property hune ?_ ?_
  · rwa [show (↑(φ ⟨(φ.symm ⟨r, hrK⟩).val, (φ.symm ⟨r, hrK⟩).property⟩) : V) = r from hval]
  · rwa [show (↑(φ ⟨(φ.symm ⟨r, hrK⟩).val, (φ.symm ⟨r, hrK⟩).property⟩) : V) = r from hval]

/-- If the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`, then `p₁` does not have a unique neighbour `r` in the appearance whose edge of `H` has
no branch-vertex end. Otherwise `r` could be linked onto a triangle while missing two of its
vertices. -/
theorem interior_singleton_absurd
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    {r : V} (hrK : r ∈ K) (hpr : G.Adj p₁ r)
    (hunique : ∀ y ∈ K, G.Adj p₁ y → y = r)
    (hinternal : ∀ c ∈ branchVertices H, c ∉ (φ.symm ⟨r, hrK⟩).val) : False := by
  classical
  have hrq : (φ.symm ⟨r, hrK⟩).val ∈ trackEdges q₁ := edge_mem_trackEdges_of_adj h hX₁ hrK hpr
  obtain ⟨Z, R, j, α, β, t, u, cfg, hZ0⟩ :=
    cycle_config_at_interior_edge h hq₁ hq₂ hX₁ hX₂ hrK hrq hinternal
  obtain ⟨h4, hnd, hZadj⟩ := cfg.hole
  have hinj : ∀ (a b : ℕ) (x : V), Z[a]? = some x → Z[b]? = some x → a = b := by
    intro a b x hx hy
    obtain ⟨ha, hxa⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, hxb⟩ := List.getElem?_eq_some_iff.mp hy
    exact hnd.getElem_inj_iff.mp (hxa.trans hxb.symm)
  have hp₁F : p₁ ∈ F := by
    rw [← h.vertexSet_eq]
    exact List.mem_of_mem_head? h.isPathFrom.head?_eq
  have hp₁K : p₁ ∉ K := h.subset_compl hp₁F
  have hp₁Z : p₁ ∉ Z := fun hh => hp₁K (cfg.subset_K p₁ hh)
  have htK : t ∈ K := star_subset_K h u cfg.t_mem_N
  have hp₁t : p₁ ≠ t := fun hh => hp₁K (hh ▸ htK)
  -- the third path, extended by `p₁`
  obtain ⟨z, hzlast, hzadj⟩ := cfg.plast
  have hzR : z ∈ R := List.mem_of_mem_getLast? hzlast
  have hRfrom : IsPathFrom G R t z := ⟨cfg.rpath, cfg.rhead, hzlast⟩
  have hsingle : IsPathFrom G [p₁] p₁ p₁ := ⟨isPathList_singleton G p₁, rfl, rfl⟩
  have hR' : IsPathFrom G (R ++ [p₁]) t p₁ := by
    refine glue_path hRfrom hsingle ?_ ?_
    · intro x hx hx'
      rw [List.mem_singleton] at hx'
      exact cfg.pnot (hx' ▸ hx)
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [SimpleGraph.adj_comm, hzadj x hx]
      constructor
      · intro hh; exact ⟨hh, rfl⟩
      · rintro ⟨hh, -⟩; exact hh
  -- the deleted vertex of the hole is `r`
  have hrnot : r ∉ Z.drop 1 := by
    intro hh
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hh
    rw [List.getElem?_drop] at hi
    have := hinj 0 (1 + i) r hZ0 hi
    omega
  have hjpos := cfg.jpos
  have hjlt := cfg.jlt
  have hr0 : Z[0]'(by omega) = r := by
    obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.mp hZ0
    exact hh
  -- the link
  have hlink : VertexCanBeLinkedOntoTriangle G r α β t := by
    refine link_of_hole_cut ⟨h4, hnd, hZadj⟩ cfg.jpos cfg.jlt
      cfg.Z_getElem?_j cfg.Z_getElem?_j_add_one hR'.isPathList hR'.head?_eq ?_ ?_ ?_ ?_
      ⟨p₁, by simp, hpr.symm⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact cfg.rdisj x hx'
      · rw [List.mem_singleton] at hx'
        exact hx' ▸ hp₁Z
    · intro x hx zz hzz
      have hzzZ : zz ∈ Z := List.mem_of_mem_drop hzz
      rcases List.mem_append.mp hx with hx' | hx'
      · exact cfg.rcross x hx' zz hzzZ
      · rw [List.mem_singleton] at hx'
        subst hx'
        constructor
        · intro hadj
          exact absurd (hunique zz (cfg.subset_K zz hzzZ) hadj ▸ hzz) hrnot
        · rintro ⟨hh, -⟩
          exact absurd hh hp₁t
    · refine ⟨1, le_refl 1, cfg.jpos, Z[1]'(by omega), List.getElem?_eq_getElem (by omega), ?_⟩
      have hmod : (0 + 1) % Z.length = 1 := Nat.mod_eq_of_lt (by omega)
      have := (hZadj 0 1 (by omega) (by omega)).mpr (Or.inl hmod.symm)
      rwa [hr0] at this
    · refine ⟨Z.length - 1, by omega, by omega, Z[Z.length - 1]'(by omega),
        List.getElem?_eq_getElem (by omega), ?_⟩
      have hmod : ((Z.length - 1) + 1) % Z.length = 0 := by
        have hh : (Z.length - 1) + 1 = Z.length := by omega
        rw [hh, Nat.mod_self]
      have := (hZadj 0 (Z.length - 1) (by omega) (by omega)).mpr (Or.inr hmod.symm)
      rwa [hr0] at this
  -- `r` sees at most one vertex of the triangle
  have hαK : α ∈ K := star_subset_K h u cfg.α_mem_N
  have hβK : β ∈ K := star_subset_K h u cfg.β_mem_N
  have hαZ : α ∈ Z := by
    obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.mp cfg.Z_getElem?_j
    exact hh ▸ List.getElem_mem hlt
  have hβZ : β ∈ Z := by
    obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.mp cfg.Z_getElem?_j_add_one
    exact hh ▸ List.getElem_mem hlt
  have htZ : t ∉ Z := cfg.rdisj t (List.mem_of_mem_head? cfg.rhead)
  have hαβ : α ≠ β := by
    intro hh
    have := hinj j (j + 1) α cfg.Z_getElem?_j (hh ▸ cfg.Z_getElem?_j_add_one)
    omega
  have hαt : α ≠ t := fun hh => htZ (hh ▸ hαZ)
  have hβt : β ≠ t := fun hh => htZ (hh ▸ hβZ)
  have hune : u ∉ (φ.symm ⟨r, hrK⟩).val := hinternal u cfg.ubranch
  exact absurd_of_link h.isBerge hlink (not_adj_two_of_star h hrK hune cfg.α_mem_N cfg.β_mem_N hαβ)
    (not_adj_two_of_star h hrK hune cfg.α_mem_N cfg.t_mem_N hαt)
    (not_adj_two_of_star h hrK hune cfg.β_mem_N cfg.t_mem_N hβt)

/-- If the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`, then `p₁` does not have two distinct nonadjacent neighbours in the appearance.
Otherwise `p₁` could be linked onto a triangle while missing two of its vertices. -/
theorem nonadjacent_neighbors_absurd
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    {a b : V} (haK : a ∈ K) (hbK : b ∈ K)
    (hpa : G.Adj p₁ a) (hpb : G.Adj p₁ b) (hab : a ≠ b) (hnadj : ¬ G.Adj a b) : False := by
  classical
  have haq := edge_mem_trackEdges_of_adj h hX₁ haK hpa
  have hbq := edge_mem_trackEdges_of_adj h hX₁ hbK hpb
  obtain ⟨Z, R, j, α, β, t, u, cfg, i, k, hi1, hi2, hk1, hk2, hik⟩ :=
    cycle_config_separating h hq₁ hq₂ hX₁ hX₂ haK hbK haq hbq hab hnadj
  obtain ⟨h4, hnd, hZadj⟩ := cfg.hole
  have hinj : ∀ (c d : ℕ) (x : V), Z[c]? = some x → Z[d]? = some x → c = d := by
    intro c d x hx hy
    obtain ⟨hc, hxc⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hd, hxd⟩ := List.getElem?_eq_some_iff.mp hy
    exact hnd.getElem_inj_iff.mp (hxc.trans hxd.symm)
  obtain ⟨z, hzlast, hzadj⟩ := cfg.plast
  have hzR : z ∈ R := List.mem_of_mem_getLast? hzlast
  have hlink : VertexCanBeLinkedOntoTriangle G p₁ α β t := by
    refine link_of_hole_cut ⟨h4, hnd, hZadj⟩ cfg.jpos cfg.jlt
      cfg.Z_getElem?_j cfg.Z_getElem?_j_add_one cfg.rpath cfg.rhead cfg.rdisj ?_ ?_ ?_
      ⟨z, hzR, (hzadj z hzR).mpr rfl⟩
    · intro x hx zz hzz
      exact cfg.rcross x hx zz (List.mem_of_mem_drop hzz)
    · rcases hik with ⟨hA, -⟩ | ⟨hA, -⟩
      · exact ⟨i, hi1, hi2, a, hA, hpa⟩
      · exact ⟨i, hi1, hi2, b, hA, hpb⟩
    · rcases hik with ⟨-, hB⟩ | ⟨-, hB⟩
      · exact ⟨k, hk1, hk2, b, hB, hpb⟩
      · exact ⟨k, hk1, hk2, a, hB, hpa⟩
  have hαZ : α ∈ Z := by
    obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.mp cfg.Z_getElem?_j
    exact hh ▸ List.getElem_mem hlt
  have hβZ : β ∈ Z := by
    obtain ⟨hlt, hh⟩ := List.getElem?_eq_some_iff.mp cfg.Z_getElem?_j_add_one
    exact hh ▸ List.getElem_mem hlt
  have htZ : t ∉ Z := cfg.rdisj t (List.mem_of_mem_head? cfg.rhead)
  have hαβ : α ≠ β := by
    intro hh
    have := hinj j (j + 1) α cfg.Z_getElem?_j (hh ▸ cfg.Z_getElem?_j_add_one)
    omega
  have hαt : α ≠ t := fun hh => htZ (hh ▸ hαZ)
  have hβt : β ≠ t := fun hh => htZ (hh ▸ hβZ)
  have hpair : ∀ x y : V, x ∈ N u → y ∈ N u → x ≠ y → ¬ (G.Adj p₁ x ∧ G.Adj p₁ y) := by
    rintro x y hx hy hxy ⟨h1, h2⟩
    have hxK := star_subset_K h u hx
    have hyK := star_subset_K h u hy
    exact no_two_star_edges_on_branch hq₁ cfg.ubranch
      (edge_mem_trackEdges_of_adj h hX₁ hxK h1) (edge_mem_trackEdges_of_adj h hX₁ hyK h2)
      (symm_edge_ne hxK hyK hxy) (star_edge h hx hxK) (star_edge h hy hyK)
  exact absurd_of_link h.1 hlink (hpair α β cfg.α_mem_N cfg.β_mem_N hαβ)
    (hpair α t cfg.α_mem_N cfg.t_mem_N hαt) (hpair β t cfg.β_mem_N cfg.t_mem_N hβt)

end PaperLib.PerfectGraph
