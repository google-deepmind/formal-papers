module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Gallai's Identity, Empty Bisector Graphs, Equidistant Dimension, and Corona Distances

Reusable foundations on canonical `Mathlib` `SimpleGraph` carriers for vertex bisectors, the
empty bisector graph $\widehat{G}$, distance-equalizer sets, total distance-equalizer sets, the
equidistant dimension $\xi(G)$ and total equidistant dimension $\xi_t(G)$, Gallai's identity
linking vertex cover number and independence number, shortest-path distances in Frucht--Harary
corona products, and concrete separation witnesses.

## Main declarations

- **Gallai's identity**: `toNat_vertexCoverNum_add_indepNum_eq_card`,
  `exists_finset_isVertexCover_card_eq`, `IsVertexCover.toNat_vertexCoverNum_le`.
- **Bisectors & empty bisector graph**: `bisector`, `emptyBisectorGraph`,
  `Iso.emptyBisectorGraphCongr`, `emptyBisectorGraph_top_of_three_le_card`,
  `emptyBisectorGraph_join_eq_bot`, `emptyBisectorGraph_completeBipartite_of_isBipartiteWith`,
  `emptyBisectorGraph_cycleGraph_odd_eq_bot`, `emptyBisectorGraph_completeMultipartite_eq_bot`.
- **Equidistant dimensions & corona metric**: `IsDistanceEqualizerSet`,
  `IsTotalDistanceEqualizerSet`, `equidistantDim`, `totalEquidistantDim`,
  `IsUniversal.equidistantDim_eq_one`, `totalEquidistantDim_lt_top_iff_emptyBisectorGraph_eq_bot`,
  `edist_corona_inl_inl`, `edist_corona_inr_inr_same`.

## References

* Sandor E. Tuñón-Andrés, Alejandro Estrada-Moreno, Juan A. Rodríguez-Velázquez, *The
  Equidistant Dimension of Corona Product Graphs*, arXiv:2602.23884 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Gallai's Identity for Independent Sets and Vertex Covers -/

section GallaiIdentity

variable {V : Type*}

/-- Every finite simple graph admits a finite vertex cover achieving `G.vertexCoverNum.toNat`. -/
theorem exists_finset_isVertexCover_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.vertexCoverNum.toNat := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
  refine ⟨s.toFinset, by simpa using hs_vc, ?_⟩
  have hcoe : (s.toFinset.card : ℕ∞) = G.vertexCoverNum := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hs_card]
  simpa using congrArg ENat.toNat hcoe

/-- Any finite vertex cover `C` of `G` satisfies `G.vertexCoverNum.toNat ≤ C.card`. -/
theorem IsVertexCover.toNat_vertexCoverNum_le {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) : G.vertexCoverNum.toNat ≤ C.card :=
  ENat.toNat_le_of_le_natCast (by simpa using hC.vertexCoverNum_le)

/-- **Gallai's identity** in `ℕ`: for any simple graph `G` on a finite vertex type,
`G.vertexCoverNum.toNat + G.indepNum = Nat.card V`. -/
theorem toNat_vertexCoverNum_add_indepNum_eq_card [Finite V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat + G.indepNum = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hle : G.vertexCoverNum.toNat + G.indepNum ≤ Fintype.card V := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hvc : G.IsVertexCover ((Iᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl]; exact isVertexCover_compl.mpr hI.isIndepSet
    have := hvc.toNat_vertexCoverNum_le; have := Finset.card_compl I; have := I.card_le_univ
    rw [hI.card_eq] at *; omega
  have hge : Fintype.card V ≤ G.vertexCoverNum.toNat + G.indepNum := by
    obtain ⟨C, hC_vc, hC_card⟩ := G.exists_finset_isVertexCover_card_eq
    have hind : G.IsIndepSet ((Cᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl]; exact isIndepSet_compl_iff_isVertexCover.mpr hC_vc
    have := hind.card_le_indepNum; have := Finset.card_compl C; have := C.card_le_univ; omega
  exact le_antisymm hle hge

end GallaiIdentity

/-! ### 2. Vertex Bisectors and the Empty Bisector Graph -/

section BisectorAndEmptyBisectorGraph

variable {V W : Type*}

/-- The **bisector** `G.bisector u v` of two vertices `u` and `v` in `G`: the set of vertices
`w` equidistant from `u` and `v` with respect to `G.edist`. -/
def bisector (G : SimpleGraph V) (u v : V) : Set V := {w : V | G.edist w u = G.edist w v}

/-- Definitional expansion of `SimpleGraph.bisector`. -/
lemma bisector_def (G : SimpleGraph V) (u v : V) :
    G.bisector u v = {w : V | G.edist w u = G.edist w v} := rfl

@[simp, grind =] lemma mem_bisector_iff {G : SimpleGraph V} {u v w : V} :
    w ∈ G.bisector u v ↔ G.edist w u = G.edist w v := Iff.rfl

/-- Symmetry of the vertex bisector in its two endpoints. -/
lemma bisector_comm (G : SimpleGraph V) (u v : V) : G.bisector u v = G.bisector v u := by
  ext w; simp [eq_comm]

@[simp] lemma bisector_self (G : SimpleGraph V) (u : V) : G.bisector u u = Set.univ := by
  ext w; simp

/-- On a connected graph, bisector membership reduces to equality of `ℕ`-valued distances. -/
theorem Connected.mem_bisector_iff_dist {G : SimpleGraph V} (hG : G.Connected) {u v w : V} :
    w ∈ G.bisector u v ↔ G.dist w u = G.dist w v := by
  rw [mem_bisector_iff, ← (hG w u).coe_dist_eq_edist, ← (hG w v).coe_dist_eq_edist, Nat.cast_inj]

/-- Graph isomorphisms send bisectors to bisectors. -/
theorem Iso.image_bisector {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    e '' G.bisector u v = H.bisector (e u) (e v) := by
  ext w
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ by simpa using hx, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  have h1 := e.edist_eq (e.symm w) u; have h2 := e.edist_eq (e.symm w) v
  rw [e.apply_symm_apply] at h1 h2; simpa [mem_bisector_iff, h1, h2] using hw

/-- The **empty bisector graph** `G.emptyBisectorGraph` on vertex set `V`: two vertices `u, v` are
adjacent iff `u ≠ v` and `G.bisector u v = ∅`. -/
def emptyBisectorGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.bisector u v = ∅
  symm := ⟨fun _ _ ⟨hne, hbis⟩ ↦ ⟨hne.symm, by rwa [bisector_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.emptyBisectorGraph`. -/
lemma emptyBisectorGraph_def (G : SimpleGraph V) (u v : V) :
    G.emptyBisectorGraph.Adj u v = (u ≠ v ∧ G.bisector u v = ∅) := rfl

@[simp, grind =] lemma emptyBisectorGraph_adj {G : SimpleGraph V} {u v : V} :
    G.emptyBisectorGraph.Adj u v ↔ u ≠ v ∧ G.bisector u v = ∅ := Iff.rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between the empty bisector graphs
`G.emptyBisectorGraph ≃g H.emptyBisectorGraph`. -/
def Iso.emptyBisectorGraphCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.emptyBisectorGraph ≃g H.emptyBisectorGraph where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by simp only [RelIso.coe_fn_toEquiv, emptyBisectorGraph_adj,
    ← e.image_bisector u v, Set.image_eq_empty, e.injective.ne_iff]

@[simp] lemma Iso.emptyBisectorGraphCongr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : Iso.emptyBisectorGraphCongr e u = e u := rfl

@[simp] lemma Iso.emptyBisectorGraphCongr_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (Iso.emptyBisectorGraphCongr e).symm = Iso.emptyBisectorGraphCongr e.symm := rfl

private lemma Connected.dist_getVert_eq_of_length_eq_dist {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {m : ℕ} (hm : m ≤ p.length) :
    G.dist (p.getVert m) u = m ∧ G.dist (p.getVert m) v = p.length - m := by
  have h1 : G.dist (p.getVert m) u ≤ m := by
    rw [dist_comm]; exact (dist_le (p.take m)).trans (by simp [hm])
  have h2 : G.dist (p.getVert m) v ≤ p.length - m := (dist_le (p.drop m)).trans (by simp)
  have htri : p.length ≤ G.dist (p.getVert m) u + G.dist (p.getVert m) v := by
    calc p.length = G.dist u v := hp
      _ ≤ G.dist u (p.getVert m) + G.dist (p.getVert m) v := hG.dist_triangle
      _ = G.dist (p.getVert m) u + G.dist (p.getVert m) v := by rw [dist_comm]
  omega

/-- In a connected graph, any pair of vertices at even distance `2 * k` has a nonempty bisector
(realized by the midpoint of a shortest walk). -/
theorem Connected.bisector_nonempty_of_even_dist {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {k : ℕ} (hdist : G.dist u v = 2 * k) : (G.bisector u v).Nonempty := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨hdu, hdv⟩ := hG.dist_getVert_eq_of_length_eq_dist hp (by rw [hp, hdist]; omega : k ≤ _)
  refine ⟨p.getVert k, hG.mem_bisector_iff_dist.mpr ?_⟩
  rw [hdu, hdv, hp, hdist]; omega

/-- In a connected graph, adjacent vertices in `G.emptyBisectorGraph` lie at odd distance in
`G`. -/
theorem Connected.odd_dist_of_emptyBisectorGraph_adj {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hadj : G.emptyBisectorGraph.Adj u v) : Odd (G.dist u v) := by
  by_contra hnot
  obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp (Nat.not_odd_iff_even.mp hnot)
  exact (hG.bisector_nonempty_of_even_dist hk).ne_empty (emptyBisectorGraph_adj.mp hadj).2

/-- In a connected graph, if `u` and `v` are adjacent in `G.emptyBisectorGraph`, then some vertex
`w` satisfies `G.dist w u = G.dist w v + 1`. -/
theorem Connected.exists_dist_eq_add_one_of_emptyBisectorGraph_adj {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.emptyBisectorGraph.Adj u v) :
    ∃ w : V, G.dist w u = G.dist w v + 1 := by
  obtain ⟨k, hk⟩ := hG.odd_dist_of_emptyBisectorGraph_adj hadj
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨hdu, hdv⟩ := hG.dist_getVert_eq_of_length_eq_dist hp (by rw [hp, hk]; omega : k + 1 ≤ _)
  exact ⟨p.getVert (k + 1), by rw [hdu, hdv, hp, hk]; omega⟩

/-- On at least `3` vertices, the empty bisector graph of the complete graph `⊤` is edgeless. -/
theorem emptyBisectorGraph_top_of_three_le_card [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).emptyBisectorGraph = ⊥ := by
  classical
  rw [eq_bot_iff_forall_not_adj]
  rintro u v ⟨_, hbis⟩
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card :=
    (Finset.card_le_two).trans_lt
      (Finset.card_univ (α := V) ▸ Nat.lt_of_lt_of_le (by decide : 2 < 3) hV)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have hmem : w ∈ (⊤ : SimpleGraph V).bisector u v := by
    simp [mem_bisector_iff, edist_top_of_ne hw.1, edist_top_of_ne hw.2]
  rw [hbis] at hmem; exact Set.notMem_empty w hmem

/-- For nonempty vertex sets, if at least one of `G` or `H` has no isolated vertices, then the
empty bisector graph of the complete join `G.join H` is edgeless. -/
theorem emptyBisectorGraph_join_eq_bot [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : (∀ v : V, ¬ G.IsIsolated v) ∨ (∀ w : W, ¬ H.IsIsolated w)) :
    (G.join H).emptyBisectorGraph = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  rintro x y ⟨_, hbis⟩
  have hadj_pair : ∀ u : V, ∀ w : W, ((G.join H).bisector (Sum.inl u) (Sum.inr w)).Nonempty :=
    fun u w ↦ h.elim
      (fun hG ↦ let ⟨u', hu'⟩ := exists_adj_iff_not_isIsolated.mpr (hG u)
        ⟨Sum.inl u', by rw [mem_bisector_iff,
          edist_eq_one_iff_adj.mpr (join_adj_inl.mpr hu'.symm),
          edist_eq_one_iff_adj.mpr (join_adj_inl_inr u' w)]⟩)
      (fun hH ↦ let ⟨w', hw'⟩ := exists_adj_iff_not_isIsolated.mpr (hH w)
        ⟨Sum.inr w', by rw [mem_bisector_iff,
          edist_eq_one_iff_adj.mpr (join_adj_inr_inl w' u),
          edist_eq_one_iff_adj.mpr (join_adj_inr.mpr hw'.symm)]⟩)
  have hnonempty : ((G.join H).bisector x y).Nonempty := by
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · obtain ⟨w⟩ := ‹Nonempty W›
      exact ⟨Sum.inr w, by rw [mem_bisector_iff,
        edist_eq_one_iff_adj.mpr (join_adj_inr_inl w u₁),
        edist_eq_one_iff_adj.mpr (join_adj_inr_inl w u₂)]⟩
    · exact hadj_pair u₁ w₂
    · rw [bisector_comm]; exact hadj_pair u₂ w₁
    · obtain ⟨u⟩ := ‹Nonempty V›
      exact ⟨Sum.inl u, by rw [mem_bisector_iff,
        edist_eq_one_iff_adj.mpr (join_adj_inl_inr u w₁),
        edist_eq_one_iff_adj.mpr (join_adj_inl_inr u w₂)]⟩
  exact hnonempty.ne_empty hbis

private lemma walk_even_length_iff_of_isBipartiteWith {G : SimpleGraph V} {A B : Set V}
    (hB : G.IsBipartiteWith A B) {u v : V} (p : G.Walk u v) :
    Even p.length ↔ (u ∈ A ↔ v ∈ A) := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hx_xor : (x ∈ A) ↔ (y ∉ A) := by
      rcases hB.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact iff_of_true hx (Set.disjoint_right.mp hB.disjoint hy)
      · exact iff_of_false (Set.disjoint_right.mp hB.disjoint hx) (not_not.mpr hy)
    rw [Walk.length_cons, Nat.even_add_one, ih]; tauto

/-- For a connected bipartite graph `G` with full bipartition `A ∪ B = Set.univ`, the empty
bisector graph `G.emptyBisectorGraph` is the complete bipartite graph between `A` and `B`. -/
theorem emptyBisectorGraph_completeBipartite_of_isBipartiteWith {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hB : G.IsBipartiteWith A B) (hAB : A ∪ B = Set.univ) :
    ∀ u v : V, G.emptyBisectorGraph.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
  have hmem_or : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦
    (Set.mem_union _ _ _).mp (hAB.symm ▸ Set.mem_univ x)
  intro u v
  refine ⟨fun hadj ↦ ?_, fun hparts ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have hnot : ¬ (u ∈ A ↔ v ∈ A) := by
      rw [← walk_even_length_iff_of_isBipartiteWith hB p, hp]
      exact Nat.not_even_iff_odd.mpr (hG.odd_dist_of_emptyBisectorGraph_adj hadj)
    rcases hmem_or u with hu | hu <;> rcases hmem_or v with hv | hv
    · exact absurd (iff_of_true hu hv) hnot
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
    · exact absurd (iff_of_false (Set.disjoint_right.mp hB.disjoint hu)
        (Set.disjoint_right.mp hB.disjoint hv)) hnot
  · have hne : u ≠ v := by
      rintro rfl
      rcases hparts with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact Set.disjoint_left.mp hB.disjoint hu hv
    refine emptyBisectorGraph_adj.mpr ⟨hne, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    have hdist : G.dist u w = G.dist w v := by rw [dist_comm]; exact hG.mem_bisector_iff_dist.mp hw
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist w v
    have heven : Even (p.append q).length := by
      rw [Walk.length_append, hp, hq, hdist, ← two_mul]; exact even_two_mul _
    have hiff := (walk_even_length_iff_of_isBipartiteWith hB (p.append q)).mp heven
    rcases hparts with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Set.disjoint_left.mp hB.disjoint (hiff.mp hu) hv
    · exact Set.disjoint_left.mp hB.disjoint (hiff.mpr hv) hu

private lemma fin_sub_add_sub_val {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (a - b).val + (b - a).val = n := by
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite a b
  have h2 := Fin.intCast_val_sub_eq_sub_add_ite b a
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · simp only [Fin.not_le.mpr hlt, Fin.le_of_lt hlt, ↓reduceIte, CharP.cast_eq_zero] at h1 h2; omega
  · simp only [Fin.le_of_lt hlt, Fin.not_le.mpr hlt, ↓reduceIte, CharP.cast_eq_zero] at h1 h2; omega

private def symDist {n : ℕ} (d : Fin n) : ℕ := min d.val (-d).val

private lemma symDist_neg {n : ℕ} (d : Fin n) : symDist (-d) = symDist d := by
  simp [symDist, min_comm]

private lemma symDist_add_one_le {n : ℕ} [NeZero n] (d : Fin n) :
    symDist (d + 1) ≤ symDist d + 1 := by
  by_cases hle : d.val ≤ (-d).val
  · have hadd1 : (d + 1).val ≤ d.val + 1 := by
      rw [Fin.val_add]; refine (Nat.mod_le _ _).trans ?_
      rw [Fin.val_one']; exact Nat.add_le_add_left (Nat.mod_le _ _) _
    calc symDist (d + 1) ≤ (d + 1).val := min_le_left _ _
      _ ≤ d.val + 1 := hadd1
      _ = symDist d + 1 := by simp [symDist, min_eq_left hle]
  · have hlt : (-d).val < d.val := Nat.lt_of_not_le hle
    have hnd : -d ≠ 0 := fun h ↦ by simp [neg_eq_zero.mp h] at hlt
    have hsub1 : (-d - 1).val + 1 = (-d).val := by
      rw [Fin.val_sub_one_of_ne_zero hnd]; have := Fin.pos_iff_ne_zero.mpr hnd; omega
    calc symDist (d + 1) ≤ (-(d + 1)).val := min_le_right _ _
      _ ≤ (-d).val + 1 := by rw [show -(d + 1) = -d - 1 by abel]; omega
      _ = symDist d + 1 := by simp [symDist, min_eq_right hlt.le]

private lemma symDist_sub_one_le {n : ℕ} [NeZero n] (d : Fin n) :
    symDist (d - 1) ≤ symDist d + 1 := by
  rw [← symDist_neg (d - 1), show -(d - 1) = (-d) + 1 by abel]
  exact (symDist_add_one_le (-d)).trans_eq (by rw [symDist_neg])

private lemma min_sub_val_le_walk_length {n : ℕ} {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    symDist (v - u) ≤ p.length := by
  induction p with
  | nil => have : NeZero n := u.neZero; simp [symDist]
  | @cons x y z hxy q ih =>
    have : NeZero n := x.neZero
    have hstep : symDist (z - x) ≤ symDist (z - y) + 1 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with hyx | hxy'
      · rw [show z - x = (z - y) + 1 by rw [hyx]; abel]; exact symDist_add_one_le (z - y)
      · rw [show z - x = (z - y) - 1 by rw [hxy']; abel]; exact symDist_sub_one_le (z - y)
    rw [Walk.length_cons]
    exact hstep.trans (Nat.add_le_add_right ih 1)

private lemma min_sub_val_le_dist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    min (v - u).val (u - v).val ≤ (cycleGraph n).dist u v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, hp⟩ := (connected_cycleGraph_add_one (n := m)).exists_walk_length_eq_dist u v
  have h := hp ▸ min_sub_val_le_walk_length p
  simpa [symDist, neg_sub] using h

open Fin.NatCast in
private lemma dist_cycleGraph_add_nat_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) (m : ℕ) :
    (cycleGraph n).dist u (u + (m : Fin n)) ≤ m := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    have hconn : (cycleGraph n).Connected := by
      obtain ⟨r, hr⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
      subst hr; exact connected_cycleGraph_add_one
    have h1 : (cycleGraph n).dist u (u + 1) = 1 :=
      dist_eq_one_iff_adj.mpr (TauCeti.cycleGraph_adj_add_one hn u)
    have htri := hconn.dist_triangle (u := u) (v := u + 1) (w := (u + 1) + (m : Fin n))
    rw [show u + ((m + 1 : ℕ) : Fin n) = (u + 1) + (m : Fin n) by push_cast; abel]
    have ihu := ih (u + 1); omega

open Fin.NatCast in
private lemma cycleGraph_bisector_nonempty_of_even_sub {k : ℕ} (hk : 1 ≤ k)
    {i j : Fin (2 * k + 1)} (hne : i ≠ j) (heven : Even (i - j).val) :
    ((cycleGraph (2 * k + 1)).bisector i j).Nonempty := by
  have hn : 3 ≤ 2 * k + 1 := by omega
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
  have hm_pos : 1 ≤ m := by
    have hne0 : (i - j).val ≠ 0 := Fin.val_ne_of_ne (sub_ne_zero.mpr hne)
    omega
  have hm_le : m ≤ k := by have := (i - j).isLt; omega
  let mf : Fin (2 * k + 1) := (m : Fin (2 * k + 1))
  let w : Fin (2 * k + 1) := j + mf
  have hcast : mf.val = m := by dsimp [mf]; exact Nat.mod_eq_of_lt (by omega)
  have hw_j : (w - j).val = m := by rw [show w - j = mf by dsimp [w]; abel, hcast]
  have hwne : w ≠ j := fun h ↦ by rw [h, sub_self, Fin.val_zero] at hw_j; omega
  have hj_w : (j - w).val = 2 * k + 1 - m := by have := fin_sub_add_sub_val hwne; omega
  have hi_w_eq : i - w = mf := by
    have hij : i - j = ((2 * m : ℕ) : Fin (2 * k + 1)) :=
      Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega), hm])
    calc i - w = (i - j) - mf := by dsimp [w]; abel
      _ = ((m + m : ℕ) : Fin (2 * k + 1)) - mf := by rw [hij, show 2 * m = m + m by omega]
      _ = mf := by dsimp [mf]; rw [Nat.cast_add]; abel
  have hi_w : (i - w).val = m := by rw [hi_w_eq, hcast]
  have hine : i ≠ w := fun h ↦ by
    have h0 : mf.val = 0 := by rw [← hi_w_eq, h, sub_self]; rfl
    rw [hcast] at h0; omega
  have hw_i : (w - i).val = 2 * k + 1 - m := by have := fin_sub_add_sub_val hine; omega
  have hdwj : (cycleGraph (2 * k + 1)).dist w j = m := le_antisymm
    (by rw [dist_comm]; exact dist_cycleGraph_add_nat_le hn j m)
    (by
      have h := min_sub_val_le_dist_cycleGraph hn w j
      rwa [hj_w, hw_j, min_eq_right (by omega)] at h)
  have hdwi : (cycleGraph (2 * k + 1)).dist w i = m := le_antisymm
    (by rw [show i = w + mf by rw [← hi_w_eq]; abel]; exact dist_cycleGraph_add_nat_le hn w m)
    (by
      have h := min_sub_val_le_dist_cycleGraph hn w i
      rwa [hi_w, hw_i, min_eq_left (by omega)] at h)
  exact ⟨w,
    (connected_cycleGraph_add_one (n := 2 * k)).mem_bisector_iff_dist.mpr (by rw [hdwi, hdwj])⟩

/-- Every odd cycle `cycleGraph (2 * k + 1)` has edgeless empty bisector graph. -/
theorem emptyBisectorGraph_cycleGraph_odd_eq_bot (k : ℕ) :
    (cycleGraph (2 * k + 1)).emptyBisectorGraph = ⊥ := by
  cases k with
  | zero => ext u v; fin_cases u; fin_cases v; simp
  | succ k =>
    rw [eq_bot_iff_forall_not_adj]
    rintro i j ⟨hij, hbis⟩
    have hsum := fin_sub_add_sub_val hij
    have hnonempty : ((cycleGraph (2 * (k + 1) + 1)).bisector i j).Nonempty := by
      by_cases heven : Even (i - j).val
      · exact cycleGraph_bisector_nonempty_of_even_sub (by omega) hij heven
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
        rw [bisector_comm]
        exact cycleGraph_bisector_nonempty_of_even_sub (by omega) hij.symm
          (by rw [Nat.even_iff]; omega)
    exact hnonempty.ne_empty hbis

/-- Every complete multipartite graph with at least `3` nonempty parts has edgeless empty bisector
graph. -/
theorem emptyBisectorGraph_completeMultipartite_eq_bot {ι : Type*} {Parts : ι → Type*}
    [Fintype ι] (hp : 3 ≤ Fintype.card ι) (hne : ∀ i, Nonempty (Parts i)) :
    (completeMultipartiteGraph Parts).emptyBisectorGraph = ⊥ := by
  classical
  rw [eq_bot_iff_forall_not_adj]
  rintro u v ⟨_, hbis⟩
  have hlt : ({u.1, v.1} : Finset ι).card < (Finset.univ : Finset ι).card :=
    (Finset.card_le_two).trans_lt
      (Finset.card_univ (α := ι) ▸ Nat.lt_of_lt_of_le (by decide : 2 < 3) hp)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨z⟩ := hne k
  have hadj : (completeMultipartiteGraph Parts).Adj ⟨k, z⟩ u := hk.1
  have hadj' : (completeMultipartiteGraph Parts).Adj ⟨k, z⟩ v := hk.2
  have hmem : (⟨k, z⟩ : Σ i, Parts i) ∈ (completeMultipartiteGraph Parts).bisector u v := by
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr hadj, edist_eq_one_iff_adj.mpr hadj']
  rw [hbis] at hmem; exact Set.notMem_empty _ hmem

end BisectorAndEmptyBisectorGraph

/-! ### 3. Distance-Equalizer Sets and Equidistant Dimensions -/

section EquidistantDimensions

variable {V W : Type*}

/-- A subset `S : Set V` is a **distance-equalizer set** of `G` if every pair of distinct
vertices `u, v ∉ S` outside `S` has a witness `w ∈ S` equidistant from `u` and `v`. -/
def IsDistanceEqualizerSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → (S ∩ G.bisector u v).Nonempty

/-- Definitional expansion of `SimpleGraph.IsDistanceEqualizerSet`. -/
lemma isDistanceEqualizerSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsDistanceEqualizerSet S =
      (∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → (S ∩ G.bisector u v).Nonempty) := rfl

@[grind =] lemma isDistanceEqualizerSet_iff {G : SimpleGraph V} {S : Set V} :
    G.IsDistanceEqualizerSet S ↔
      ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → (S ∩ G.bisector u v).Nonempty := Iff.rfl

/-- Any superset of a distance-equalizer set is a distance-equalizer set. -/
theorem IsDistanceEqualizerSet.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsDistanceEqualizerSet S) : G.IsDistanceEqualizerSet T := fun _ _ hu hv huv ↦
  let ⟨w, hwS, hwbis⟩ := hS (fun h ↦ hu (hST h)) (fun h ↦ hv (hST h)) huv; ⟨w, hST hwS, hwbis⟩

/-- The full vertex set `Set.univ` is always a distance-equalizer set. -/
@[simp] theorem isDistanceEqualizerSet_univ (G : SimpleGraph V) :
    G.IsDistanceEqualizerSet Set.univ := fun _ _ hu _ _ ↦ (hu (Set.mem_univ _)).elim

private lemma Iso.inter_bisector_nonempty_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (u v : V) :
    (e '' S ∩ H.bisector (e u) (e v)).Nonempty ↔ (S ∩ G.bisector u v).Nonempty := by
  rw [← e.image_bisector u v, ← Set.image_inter e.injective]; exact Set.image_nonempty

/-- Graph isomorphisms preserve distance-equalizer sets. -/
theorem Iso.isDistanceEqualizerSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsDistanceEqualizerSet (e '' S) ↔ G.IsDistanceEqualizerSet S := by
  refine ⟨fun hS u v hu hv huv ↦ (e.inter_bisector_nonempty_iff S u v).mp
      (hS (fun h ↦ hu (e.injective.mem_set_image.mp h))
        (fun h ↦ hv (e.injective.mem_set_image.mp h)) (e.injective.ne huv)),
    fun hS x y hx hy hxy ↦ ?_⟩
  have h := hS (fun h ↦ hx ⟨e.symm x, h, e.apply_symm_apply x⟩)
    (fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩) (e.symm.injective.ne hxy)
  simpa only [e.apply_symm_apply] using
    (e.inter_bisector_nonempty_iff S (e.symm x) (e.symm y)).mpr h

/-- On a connected graph, `IsDistanceEqualizerSet` can be checked with `ℕ`-valued distances. -/
theorem Connected.isDistanceEqualizerSet_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    (S : Set V) : G.IsDistanceEqualizerSet S ↔
      ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → ∃ w ∈ S, G.dist w u = G.dist w v :=
  forall₅_congr fun _ _ _ _ _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ hG.mem_bisector_iff_dist

/-- A subset `T : Set V` is a **total distance-equalizer set** of `G` if every pair of distinct
vertices `u, v ∈ V` has a witness `w ∈ T` equidistant from `u` and `v`. -/
def IsTotalDistanceEqualizerSet (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → (T ∩ G.bisector u v).Nonempty

/-- Definitional expansion of `SimpleGraph.IsTotalDistanceEqualizerSet`. -/
lemma isTotalDistanceEqualizerSet_def (G : SimpleGraph V) (T : Set V) :
    G.IsTotalDistanceEqualizerSet T = (∀ ⦃u v : V⦄, u ≠ v → (T ∩ G.bisector u v).Nonempty) := rfl

@[simp, grind =] lemma isTotalDistanceEqualizerSet_iff {G : SimpleGraph V} {T : Set V} :
    G.IsTotalDistanceEqualizerSet T ↔ ∀ ⦃u v : V⦄, u ≠ v → (T ∩ G.bisector u v).Nonempty := Iff.rfl

/-- Every total distance-equalizer set of `G` is a distance-equalizer set of `G`. -/
theorem IsTotalDistanceEqualizerSet.isDistanceEqualizerSet {G : SimpleGraph V} {T : Set V}
    (hT : G.IsTotalDistanceEqualizerSet T) : G.IsDistanceEqualizerSet T := fun _ _ _ _ huv ↦ hT huv

/-- Any superset of a total distance-equalizer set is a total distance-equalizer set. -/
theorem IsTotalDistanceEqualizerSet.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsTotalDistanceEqualizerSet S) : G.IsTotalDistanceEqualizerSet T := fun _ _ huv ↦
  let ⟨w, hwS, hwbis⟩ := hS huv; ⟨w, hST hwS, hwbis⟩

/-- Graph isomorphisms preserve total distance-equalizer sets. -/
theorem Iso.isTotalDistanceEqualizerSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : Set V) : H.IsTotalDistanceEqualizerSet (e '' T) ↔ G.IsTotalDistanceEqualizerSet T := by
  refine ⟨fun hT u v huv ↦ (e.inter_bisector_nonempty_iff T u v).mp (hT (e.injective.ne huv)),
    fun hT x y hxy ↦ ?_⟩
  simpa only [e.apply_symm_apply] using
    (e.inter_bisector_nonempty_iff T (e.symm x) (e.symm y)).mpr (hT (e.symm.injective.ne hxy))

/-- The **equidistant dimension** `G.equidistantDim` ($\xi(G)$) of `G`, defined as the infimum in
`ℕ∞` of `S.encard` over all distance-equalizer sets `S` of `G`. -/
noncomputable def equidistantDim (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsDistanceEqualizerSet S), S.encard

/-- Definitional expansion of `SimpleGraph.equidistantDim`. -/
lemma equidistantDim_def (G : SimpleGraph V) :
    G.equidistantDim = ⨅ (S : Set V) (_ : G.IsDistanceEqualizerSet S), S.encard := rfl

/-- Upper-bound characterization of `SimpleGraph.equidistantDim`. -/
theorem equidistantDim_le_iff {G : SimpleGraph V} {n : ℕ∞} : G.equidistantDim ≤ n ↔
    ∀ (m : ℕ∞), (∀ S, G.IsDistanceEqualizerSet S → m ≤ S.encard) → m ≤ n := by
  simp [equidistantDim, iInf_le_iff]

/-- Any distance-equalizer set `S` yields the upper bound `G.equidistantDim ≤ S.encard`. -/
theorem IsDistanceEqualizerSet.equidistantDim_le {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDistanceEqualizerSet S) : G.equidistantDim ≤ S.encard :=
  equidistantDim_le_iff.mpr fun _ hm ↦ hm S hS

/-- Every simple graph admits a distance-equalizer set achieving `G.equidistantDim`. -/
theorem equidistantDim_exists (G : SimpleGraph V) :
    ∃ S : Set V, S.encard = G.equidistantDim ∧ G.IsDistanceEqualizerSet S := by
  have : Nonempty {S : Set V // G.IsDistanceEqualizerSet S} :=
    nonempty_subtype.mpr ⟨Set.univ, isDistanceEqualizerSet_univ G⟩
  obtain ⟨S, hS⟩ := @ENat.exists_eq_iInf _ this (·.val.encard)
  exact ⟨S.val, hS ▸ iInf_subtype, S.property⟩

/-- Every finite simple graph admits a finite distance-equalizer set `S` with
`S.card = G.equidistantDim`. -/
theorem exists_finset_isDistanceEqualizerSet_card_eq_equidistantDim [Finite V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsDistanceEqualizerSet (S : Set V) ∧ (S.card : ℕ∞) = G.equidistantDim := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs_card, hs_deq⟩ := G.equidistantDim_exists
  refine ⟨s.toFinset, by simpa using hs_deq, ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hs_card]

/-- The equidistant dimension of a finite simple graph is at most `Fintype.card V`. -/
theorem equidistantDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.equidistantDim ≤ Fintype.card V :=
  (G.isDistanceEqualizerSet_univ).equidistantDim_le.trans_eq (by simp)

/-- The equidistant dimension of a finite simple graph is finite (`≠ ⊤`). -/
theorem equidistantDim_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.equidistantDim ≠ ⊤ := by
  have : Fintype V := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.equidistantDim_le_card

/-- Graph isomorphisms preserve equidistant dimension. -/
theorem Iso.equidistantDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.equidistantDim = H.equidistantDim := le_antisymm
  (le_iInf₂ fun S hS ↦ ((e.symm.isDistanceEqualizerSet_iff S).mpr hS).equidistantDim_le.trans_eq
    (e.symm.injective.encard_image S))
  (le_iInf₂ fun S hS ↦ ((e.isDistanceEqualizerSet_iff S).mpr hS).equidistantDim_le.trans_eq
    (e.injective.encard_image S))

/-- Every graph on a subsingleton vertex type has equidistant dimension `0`. -/
@[simp] theorem equidistantDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.equidistantDim = 0 := nonpos_iff_eq_zero.mp <| (show G.IsDistanceEqualizerSet ∅ from
  fun _ _ _ _ huv ↦ (huv (Subsingleton.elim _ _)).elim).equidistantDim_le.trans_eq Set.encard_empty

/-- Every graph on a nontrivial vertex type has equidistant dimension at least `1`. -/
theorem one_le_equidistantDim_of_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.equidistantDim := by
  refine le_iInf₂ fun S hS ↦ ?_; by_contra hlt
  have hemp : S = ∅ := Set.encard_eq_zero.mp (Order.lt_one_iff.mp (lt_of_not_ge hlt)); subst hemp
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact Set.notMem_empty _ (hS (Set.notMem_empty u) (Set.notMem_empty v) huv).choose_spec.1

/-- Every nontrivial graph possessing a universal vertex has equidistant dimension `1`. -/
theorem IsUniversal.equidistantDim_eq_one [Nontrivial V] {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : G.equidistantDim = 1 := by
  refine le_antisymm ?_ G.one_le_equidistantDim_of_nontrivial
  have hsing : G.IsDistanceEqualizerSet {u} := fun x y hx hy _ ↦ ⟨u, Set.mem_singleton u, by
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr (hu (fun h ↦ hx (h ▸ rfl))),
      edist_eq_one_iff_adj.mpr (hu (fun h ↦ hy (h ▸ rfl)))]⟩
  exact hsing.equidistantDim_le.trans_eq (Set.encard_singleton u)

/-- The **total equidistant dimension** `G.totalEquidistantDim` ($\xi_t(G)$) of `G`, defined as
the infimum in `ℕ∞` of `T.encard` over all total distance-equalizer sets `T` of `G`. -/
noncomputable def totalEquidistantDim (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (T : Set V) (_ : G.IsTotalDistanceEqualizerSet T), T.encard

/-- Definitional expansion of `SimpleGraph.totalEquidistantDim`. -/
lemma totalEquidistantDim_def (G : SimpleGraph V) :
    G.totalEquidistantDim = ⨅ (T : Set V) (_ : G.IsTotalDistanceEqualizerSet T), T.encard := rfl

/-- Any total distance-equalizer set `T` yields the upper bound
`G.totalEquidistantDim ≤ T.encard`. -/
theorem IsTotalDistanceEqualizerSet.totalEquidistantDim_le {G : SimpleGraph V} {T : Set V}
    (hT : G.IsTotalDistanceEqualizerSet T) : G.totalEquidistantDim ≤ T.encard := iInf₂_le T hT

/-- The equidistant dimension is always at most the total equidistant dimension. -/
theorem equidistantDim_le_totalEquidistantDim (G : SimpleGraph V) :
    G.equidistantDim ≤ G.totalEquidistantDim :=
  le_iInf₂ fun _ hT ↦ hT.isDistanceEqualizerSet.equidistantDim_le

/-- Graph isomorphisms preserve total equidistant dimension. -/
theorem Iso.totalEquidistantDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.totalEquidistantDim = H.totalEquidistantDim := le_antisymm
  (le_iInf₂ fun T hT ↦ ((e.symm.isTotalDistanceEqualizerSet_iff T).mpr hT).totalEquidistantDim_le
    |>.trans_eq (e.symm.injective.encard_image T))
  (le_iInf₂ fun T hT ↦ ((e.isTotalDistanceEqualizerSet_iff T).mpr hT).totalEquidistantDim_le
    |>.trans_eq (e.injective.encard_image T))

/-- A graph admits a total distance-equalizer set if and only if its empty bisector graph is
edgeless. -/
theorem exists_isTotalDistanceEqualizerSet_iff_emptyBisectorGraph_eq_bot (G : SimpleGraph V) :
    (∃ T : Set V, G.IsTotalDistanceEqualizerSet T) ↔ G.emptyBisectorGraph = ⊥ := by
  refine ⟨fun ⟨T, hT⟩ ↦ eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_, fun hbot ↦ ?_⟩
  · obtain ⟨huv, hbis⟩ := emptyBisectorGraph_adj.mp hadj
    obtain ⟨w, _, hwbis⟩ := hT huv; rw [hbis] at hwbis; exact Set.notMem_empty w hwbis
  · refine ⟨Set.univ, fun u v huv ↦ ?_⟩
    have hnadj : ¬ G.emptyBisectorGraph.Adj u v := by simp [hbot]
    rw [emptyBisectorGraph_adj, not_and] at hnadj
    simpa [Set.univ_inter] using Set.ne_empty_iff_nonempty.mp (hnadj huv)

/-- On a finite vertex set, `G.totalEquidistantDim < ⊤` if and only if
`G.emptyBisectorGraph = ⊥`. -/
theorem totalEquidistantDim_lt_top_iff_emptyBisectorGraph_eq_bot [Finite V] (G : SimpleGraph V) :
    G.totalEquidistantDim < ⊤ ↔ G.emptyBisectorGraph = ⊥ := by
  rw [← exists_isTotalDistanceEqualizerSet_iff_emptyBisectorGraph_eq_bot]
  refine ⟨fun hlt ↦ ?_, fun ⟨T, hT⟩ ↦
    hT.totalEquidistantDim_le.trans_lt (Set.toFinite T).encard_lt_top⟩
  by_contra hno; exact hlt.ne (top_le_iff.mp (le_iInf₂ fun T hT ↦ (hno ⟨T, hT⟩).elim))

/-- On a finite vertex set, `G.totalEquidistantDim < ⊤` if and only if
`G.emptyBisectorGraph.vertexCoverNum = 0`. -/
theorem totalEquidistantDim_lt_top_iff_vertexCoverNum_emptyBisectorGraph_eq_zero [Finite V]
    (G : SimpleGraph V) : G.totalEquidistantDim < ⊤ ↔ G.emptyBisectorGraph.vertexCoverNum = 0 := by
  rw [totalEquidistantDim_lt_top_iff_emptyBisectorGraph_eq_bot, vertexCoverNum_eq_zero]

end EquidistantDimensions

/-! ### 4. Shortest-Path Metric of the Frucht--Harary Corona -/

section CoronaMetric

variable {V W : Type*}

private lemma le_add_edist_of_adj_le_add_one {α : Type*} {K : SimpleGraph α} (f : α → ℕ∞)
    (hf : ∀ ⦃a b : α⦄, K.Adj a b → f b ≤ f a + 1) {x y : α} :
    f y ≤ f x + K.edist x y := by
  by_cases htop : K.edist x y = ⊤
  · rw [htop, add_top]; exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    rw [← hp]; clear hp htop
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      calc f c ≤ f b + q.length := ih
        _ ≤ (f a + 1) + q.length := add_le_add (hf hab) le_rfl
        _ = f a + ((Walk.cons hab q).length : ℕ∞) := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℕ∞) q.length]

private noncomputable def coronaBasePot (G : SimpleGraph V) (W : Type*) (u : V) :
    V ⊕ (V × W) → ℕ∞
  | .inl a => G.edist u a
  | .inr p => G.edist u p.1 + 1

private lemma coronaBasePot_adj_le {G : SimpleGraph V} {H : SimpleGraph W} {u : V}
    {x y : V ⊕ (V × W)} (hxy : (G.corona H).Adj x y) :
    coronaBasePot G W u y ≤ coronaBasePot G W u x + 1 := by
  rcases x with a | ⟨a, wa⟩ <;> rcases y with b | ⟨b, wb⟩
  · calc G.edist u b ≤ G.edist u a + G.edist a b := G.edist_triangle
      _ = G.edist u a + 1 := by rw [edist_eq_one_iff_adj.mpr (corona_adj_inl_inl.mp hxy)]
  · obtain rfl := corona_adj_inl_inr.mp hxy; rfl
  · obtain rfl := corona_adj_inr_inl.mp hxy; exact le_trans le_self_add le_self_add
  · obtain rfl := (corona_adj_inr_inr.mp hxy).1; exact le_self_add

/-- Base-to-base extended distance in the corona `G.corona H` coincides with `G.edist`. -/
theorem edist_corona_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G.corona H).edist (Sum.inl u) (Sum.inl v) = G.edist u v := by
  refine le_antisymm ((Embedding.coronaInl G H).toHom.edist_le u v) ?_
  simpa [coronaBasePot] using le_add_edist_of_adj_le_add_one (coronaBasePot G W u)
    (fun _ _ hadj ↦ coronaBasePot_adj_le (H := H) hadj) (x := Sum.inl u) (y := Sum.inl v)

/-- Base-to-fiber extended distance in the corona `G.corona H` equals `G.edist u v + 1`. -/
theorem edist_corona_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) (w : W) :
    (G.corona H).edist (Sum.inl u) (Sum.inr (v, w)) = G.edist u v + 1 := by
  refine le_antisymm ?_ ?_
  · have hadj : (G.corona H).Adj (Sum.inl v) (Sum.inr (v, w)) := corona_adj_inl_inr.mpr rfl
    calc (G.corona H).edist (Sum.inl u) (Sum.inr (v, w))
        ≤ (G.corona H).edist (Sum.inl u) (Sum.inl v) +
            (G.corona H).edist (Sum.inl v) (Sum.inr (v, w)) := (G.corona H).edist_triangle
      _ = G.edist u v + 1 := by rw [edist_corona_inl_inl, edist_eq_one_iff_adj.mpr hadj]
  · simpa [coronaBasePot] using le_add_edist_of_adj_le_add_one (coronaBasePot G W u)
      (fun _ _ hadj ↦ coronaBasePot_adj_le (H := H) hadj) (x := Sum.inl u) (y := Sum.inr (v, w))

/-- Fiber-to-base extended distance in the corona `G.corona H` equals `G.edist u v + 1`. -/
theorem edist_corona_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) (w : W) :
    (G.corona H).edist (Sum.inr (u, w)) (Sum.inl v) = G.edist u v + 1 := by
  rw [edist_comm, edist_corona_inl_inr, edist_comm]

/-- Extended distance between fiber vertices over distinct base vertices `u ≠ v` in `G.corona H`
equals `G.edist u v + 2`. -/
theorem edist_corona_inr_inr_of_ne (G : SimpleGraph V) (H : SimpleGraph W) {u v : V}
    (huv : u ≠ v) (w₁ w₂ : W) :
    (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inr (v, w₂)) = G.edist u v + 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have hadj : (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
    calc (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inr (v, w₂))
        ≤ (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inl u) +
            (G.corona H).edist (Sum.inl u) (Sum.inr (v, w₂)) := (G.corona H).edist_triangle
      _ = 1 + (G.edist u v + 1) := by
        rw [edist_eq_one_iff_adj.mpr hadj, edist_corona_inl_inr]
      _ = G.edist u v + 2 := by rw [add_comm 1 (G.edist u v + 1), add_assoc, one_add_one_eq_two]
  · let pot : V ⊕ (V × W) → ℕ∞
      | .inl a => G.edist u a + 1
      | .inr p => if p.1 = u then 0 else G.edist u p.1 + 2
    have hpot : ∀ ⦃x y : V ⊕ (V × W)⦄, (G.corona H).Adj x y → pot y ≤ pot x + 1 := by
      rintro (a | ⟨a, wa⟩) (b | ⟨b, wb⟩) hxy
      · dsimp [pot]
        calc G.edist u b + 1 ≤ (G.edist u a + G.edist a b) + 1 := add_le_add G.edist_triangle le_rfl
          _ = (G.edist u a + 1) + 1 := by
            rw [edist_eq_one_iff_adj.mpr (corona_adj_inl_inl.mp hxy), add_assoc, add_comm 1 1]
      · obtain rfl := corona_adj_inl_inr.mp hxy; dsimp [pot]
        split_ifs
        · exact zero_le
        · rw [add_assoc, one_add_one_eq_two]
      · obtain rfl := corona_adj_inr_inl.mp hxy; dsimp [pot]
        split_ifs with hbu
        · rw [hbu, edist_self]
        · rw [← one_add_one_eq_two, ← add_assoc]; exact le_trans le_self_add le_self_add
      · obtain rfl := (corona_adj_inr_inr.mp hxy).1; dsimp [pot]; exact le_self_add
    simpa [pot, huv.symm] using le_add_edist_of_adj_le_add_one pot hpot
      (x := Sum.inr (u, w₁)) (y := Sum.inr (v, w₂))

/-- Extended distance between fiber vertices over the same base vertex `u` in `G.corona H` equals
`min (H.edist w₁ w₂) 2`. -/
theorem edist_corona_inr_inr_same (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w₁ w₂ : W) :
    (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inr (u, w₂)) = min (H.edist w₁ w₂) 2 := by
  refine le_antisymm (le_min ((Embedding.coronaFiber G H u).toHom.edist_le w₁ w₂) ?_) ?_
  · have hadj1 : (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
    have hadj2 : (G.corona H).Adj (Sum.inl u) (Sum.inr (u, w₂)) := corona_adj_inl_inr.mpr rfl
    calc (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inr (u, w₂))
        ≤ (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inl u) +
            (G.corona H).edist (Sum.inl u) (Sum.inr (u, w₂)) := (G.corona H).edist_triangle
      _ = 2 := by
        rw [edist_eq_one_iff_adj.mpr hadj1, edist_eq_one_iff_adj.mpr hadj2, one_add_one_eq_two]
  · set d := (G.corona H).edist (Sum.inr (u, w₁)) (Sum.inr (u, w₂))
    by_cases h0 : d = 0
    · obtain rfl := (Prod.mk.inj (Sum.inr.inj (edist_eq_zero_iff.mp h0))).2; simp [h0]
    · by_cases h1 : d = 1
      · have hadj : H.Adj w₁ w₂ := (corona_adj_inr_inr.mp (edist_eq_one_iff_adj.mp h1)).2
        rw [edist_eq_one_iff_adj.mpr hadj, h1]; exact min_le_left _ _
      · have hgt1 : (1 : ℕ∞) < d :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)) (Ne.symm h1)
        exact (min_le_right _ _).trans ((Order.add_one_le_of_lt hgt1).trans_eq' one_add_one_eq_two)

/-- When `G` is connected, base-to-base `dist` in `G.corona H` coincides with `G.dist`. -/
theorem Connected.dist_corona_inl_inl {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) (u v : V) : (G.corona H).dist (Sum.inl u) (Sum.inl v) = G.dist u v := by
  rw [← ENat.natCast_inj, ((hG.corona H) (Sum.inl u) (Sum.inl v)).coe_dist_eq_edist,
    (hG u v).coe_dist_eq_edist, edist_corona_inl_inl]

/-- When `G` is connected, base-to-fiber `dist` in `G.corona H` equals `G.dist u v + 1`. -/
theorem Connected.dist_corona_inl_inr {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) (u v : V) (w : W) :
    (G.corona H).dist (Sum.inl u) (Sum.inr (v, w)) = G.dist u v + 1 := by
  rw [← ENat.natCast_inj, ((hG.corona H) (Sum.inl u) (Sum.inr (v, w))).coe_dist_eq_edist,
    Nat.cast_add, Nat.cast_one, (hG u v).coe_dist_eq_edist, edist_corona_inl_inr]

/-- When `G` is connected, fiber-to-base `dist` in `G.corona H` equals `G.dist u v + 1`. -/
theorem Connected.dist_corona_inr_inl {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) (u v : V) (w : W) :
    (G.corona H).dist (Sum.inr (u, w)) (Sum.inl v) = G.dist u v + 1 := by
  rw [dist_comm, hG.dist_corona_inl_inr, dist_comm]

/-- When `G` is connected, fiber-to-fiber `dist` over distinct base vertices `u ≠ v` in
`G.corona H` equals `G.dist u v + 2`. -/
theorem Connected.dist_corona_inr_inr_of_ne {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) {u v : V} (huv : u ≠ v) (w₁ w₂ : W) :
    (G.corona H).dist (Sum.inr (u, w₁)) (Sum.inr (v, w₂)) = G.dist u v + 2 := by
  rw [← ENat.natCast_inj, ((hG.corona H) (Sum.inr (u, w₁)) (Sum.inr (v, w₂))).coe_dist_eq_edist,
    Nat.cast_add, Nat.cast_ofNat, (hG u v).coe_dist_eq_edist, edist_corona_inr_inr_of_ne G H huv]

/-- For arbitrary graphs `G` and `H` (with `H` possibly disconnected), same-fiber `dist` in
`G.corona H` equals `(min (H.edist w₁ w₂) 2).toNat`. -/
theorem dist_corona_inr_inr_same (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w₁ w₂ : W) :
    (G.corona H).dist (Sum.inr (u, w₁)) (Sum.inr (u, w₂)) = (min (H.edist w₁ w₂) 2).toNat :=
  congrArg ENat.toNat (edist_corona_inr_inr_same G H u w₁ w₂)

end CoronaMetric

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- In `pathGraph 3`, vertices `0` and `1` have empty bisector and are adjacent in
`(pathGraph 3).emptyBisectorGraph`. -/
theorem emptyBisectorGraph_pathGraph_three_adj_zero_one :
    (pathGraph 3).emptyBisectorGraph.Adj 0 1 := by
  refine emptyBisectorGraph_adj.mpr ⟨by decide, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
  rw [(connected_pathGraph_add_one 2).mem_bisector_iff_dist] at hw
  fin_cases w
  · simp [dist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 0 1)] at hw
  · simp [dist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 0)] at hw
  · have h20 : (pathGraph 3).dist 2 0 ≠ 1 := mt dist_eq_one_iff_adj.mp (by decide)
    have h21 : (pathGraph 3).dist 2 1 = 1 :=
      dist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 2 1)
    exact h20 (hw.trans h21)

/-- In `pathGraph 3`, vertices `0` and `2` share equidistant vertex `1` and are not adjacent in
`(pathGraph 3).emptyBisectorGraph`. -/
theorem not_emptyBisectorGraph_pathGraph_three_adj_zero_two :
    ¬ (pathGraph 3).emptyBisectorGraph.Adj 0 2 := by
  intro hadj
  have hmem : (1 : Fin 3) ∈ (pathGraph 3).bisector 0 2 := by
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 0),
      edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 2)]
  rw [(emptyBisectorGraph_adj.mp hadj).2] at hmem; exact Set.notMem_empty 1 hmem

/-- The empty bisector graph of `pathGraph 3` has vertex cover number `1`. -/
theorem vertexCoverNum_emptyBisectorGraph_pathGraph_three :
    (pathGraph 3).emptyBisectorGraph.vertexCoverNum = 1 := by
  refine le_antisymm ?_ ?_
  · have hvc : (pathGraph 3).emptyBisectorGraph.IsVertexCover {(1 : Fin 3)} := by
      intro u v hadj; by_contra hnot
      simp only [Set.mem_singleton_iff, not_or] at hnot
      rcases (by fin_cases u <;> simp_all : u = 0 ∨ u = 2) with rfl | rfl <;>
        rcases (by fin_cases v <;> simp_all : v = 0 ∨ v = 2) with rfl | rfl
      · exact (pathGraph 3).emptyBisectorGraph.loopless.irrefl 0 hadj
      · exact not_emptyBisectorGraph_pathGraph_three_adj_zero_two hadj
      · exact not_emptyBisectorGraph_pathGraph_three_adj_zero_two hadj.symm
      · exact (pathGraph 3).emptyBisectorGraph.loopless.irrefl 2 hadj
    exact hvc.vertexCoverNum_le.trans_eq (Set.encard_singleton 1)
  · have hne : (pathGraph 3).emptyBisectorGraph ≠ ⊥ := fun hbot ↦ by
      have := emptyBisectorGraph_pathGraph_three_adj_zero_one; simp [hbot] at this
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (vertexCoverNum_eq_zero.not.mpr hne))

/-- Since vertex `1` is universal in `pathGraph 3`, its equidistant dimension is `1`. -/
theorem equidistantDim_pathGraph_three : (pathGraph 3).equidistantDim = 1 :=
  IsUniversal.equidistantDim_eq_one (u := (1 : Fin 3)) fun w hw ↦ by
    fin_cases w <;> first | decide | exact (hw rfl).elim

/-- Since `(pathGraph 3).emptyBisectorGraph` has an edge, `pathGraph 3` has total equidistant
dimension `⊤`. -/
theorem totalEquidistantDim_pathGraph_three : (pathGraph 3).totalEquidistantDim = ⊤ := by
  by_contra hne
  have hbot := (totalEquidistantDim_lt_top_iff_emptyBisectorGraph_eq_bot (pathGraph 3)).mp
    (lt_top_iff_ne_top.mpr hne)
  have hadj := emptyBisectorGraph_pathGraph_three_adj_zero_one; simp [hbot] at hadj

/-- The complete graph on `Fin 3` has equidistant dimension `1`. -/
theorem equidistantDim_top_fin_three : (⊤ : SimpleGraph (Fin 3)).equidistantDim = 1 :=
  (IsUniversal.top (v := (0 : Fin 3))).equidistantDim_eq_one

/-- The complete graph on `Fin 3` has total equidistant dimension `3`. -/
theorem totalEquidistantDim_top_fin_three : (⊤ : SimpleGraph (Fin 3)).totalEquidistantDim = 3 := by
  refine le_antisymm ?_ (le_iInf₂ fun T hT ↦ ?_)
  · have htot : (⊤ : SimpleGraph (Fin 3)).IsTotalDistanceEqualizerSet Set.univ := fun u v huv ↦ by
      have hnadj : ¬ (⊤ : SimpleGraph (Fin 3)).emptyBisectorGraph.Adj u v := by
        simp [emptyBisectorGraph_top_of_three_le_card (V := Fin 3) (by decide)]
      rw [emptyBisectorGraph_adj, not_and] at hnadj
      simpa [Set.univ_inter] using Set.ne_empty_iff_nonempty.mp (hnadj huv)
    exact htot.totalEquidistantDim_le.trans_eq (by simp)
  · have hmem : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → c ∈ T := by
      intro a b c hab _ _; obtain ⟨w, hwT, hwbis⟩ := hT hab
      have hwa : w ≠ a := by rintro rfl; simp [mem_bisector_iff, edist_top_of_ne hab] at hwbis
      have hwb : w ≠ b := by
        rintro rfl; simp [mem_bisector_iff, edist_top_of_ne hab.symm] at hwbis
      have hwc : w = c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases w <;> simp_all
      exact hwc ▸ hwT
    have huniv : T = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      fin_cases x
      · exact hmem 1 2 0 (by decide) (by decide) (by decide)
      · exact hmem 0 2 1 (by decide) (by decide) (by decide)
      · exact hmem 0 1 2 (by decide) (by decide) (by decide)
    simp [huniv]

/-- The complete graph on `Fin 3` has finite total equidistant dimension (`< ⊤`). -/
theorem totalEquidistantDim_top_fin_three_lt_top :
    (⊤ : SimpleGraph (Fin 3)).totalEquidistantDim < ⊤ := by
  rw [totalEquidistantDim_top_fin_three]; decide

private lemma emptyBisectorGraph_cycleGraph_four_adj {u v : Fin 4} :
    (cycleGraph 4).emptyBisectorGraph.Adj u v ↔
      (u ∈ ({0, 2} : Set (Fin 4)) ∧ v ∈ ({1, 3} : Set (Fin 4))) ∨
      (v ∈ ({0, 2} : Set (Fin 4)) ∧ u ∈ ({1, 3} : Set (Fin 4))) := by
  have hB : (cycleGraph 4).IsBipartiteWith ({0, 2} : Set (Fin 4)) {1, 3} := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun a b hadj ↦ ?_⟩
    · revert hxA hxB; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases x <;> decide
    · revert hadj; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases a <;> fin_cases b <;> decide
  exact emptyBisectorGraph_completeBipartite_of_isBipartiteWith
    (connected_cycleGraph_add_one (n := 3)) hB (by ext x; fin_cases x <;> simp) u v

/-- The `4`-cycle `cycleGraph 4` has equidistant dimension `2`. -/
theorem equidistantDim_cycleGraph_four : (cycleGraph 4).equidistantDim = 2 := by
  refine le_antisymm ?_ (le_iInf₂ fun S hS ↦ ?_)
  · have hdeq : (cycleGraph 4).IsDistanceEqualizerSet ({0, 2} : Set (Fin 4)) := by
      intro u v hu hv _
      have hadj0u : (cycleGraph 4).Adj 0 u := by
        revert hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases u <;> decide
      have hadj0v : (cycleGraph 4).Adj 0 v := by
        revert hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases v <;> decide
      refine ⟨0, by simp, ?_⟩
      rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr hadj0u, edist_eq_one_iff_adj.mpr hadj0v]
    exact hdeq.equidistantDim_le.trans_eq (by
      rw [Set.encard_insert_of_notMem (by decide), Set.encard_singleton, one_add_one_eq_two])
  · have hcov : ∀ {u v : Fin 4}, (cycleGraph 4).emptyBisectorGraph.Adj u v → u ∈ S ∨ v ∈ S := by
      intro u v hadj; by_contra hnot; push Not at hnot
      obtain ⟨w, _, hw⟩ := hS hnot.1 hnot.2 (emptyBisectorGraph_adj.mp hadj).1
      rw [(emptyBisectorGraph_adj.mp hadj).2] at hw; exact Set.notMem_empty w hw
    have h01 : (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S :=
      hcov (emptyBisectorGraph_cycleGraph_four_adj.mpr (Or.inl ⟨by simp, by simp⟩))
    have h23 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S :=
      hcov (emptyBisectorGraph_cycleGraph_four_adj.mpr (Or.inl ⟨by simp, by simp⟩))
    obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, a = 0 ∨ a = 1 :=
      h01.elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨1, h, Or.inr rfl⟩)
    obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S, b = 2 ∨ b = 3 :=
      h23.elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
    have hab : a ≠ b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hpair : ({a, b} : Set (Fin 4)).encard = 2 := by
      rw [Set.encard_insert_of_notMem (Set.notMem_singleton_iff.mpr hab),
        Set.encard_singleton, one_add_one_eq_two]
    exact hpair ▸ Set.encard_le_encard (Set.pair_subset haS hbS)

/-- The `5`-cycle `cycleGraph 5` has finite total equidistant dimension (`< ⊤`). -/
theorem totalEquidistantDim_cycleGraph_five_lt_top : (cycleGraph 5).totalEquidistantDim < ⊤ :=
  (totalEquidistantDim_lt_top_iff_emptyBisectorGraph_eq_bot (cycleGraph 5)).mpr
    (emptyBisectorGraph_cycleGraph_odd_eq_bot 2)

end ConcreteWitnesses

end SimpleGraph
