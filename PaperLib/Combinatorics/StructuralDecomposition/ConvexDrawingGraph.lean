module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexFacePartition
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarContraction
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Convex Straight-Line Drawings and Geometric Fan Lemmas

This module defines `SimpleGraph.ConvexDrawing` (a straight-line planar drawing of a graph whose
outer face and bounded faces are strictly convex polygons satisfying the directed edge-incidence
conditions), constructs the base convex drawing of $K_4$, and proves the rotation, block-flattening,
ray-injectivity, corner-cone, and chord-separator lemmas used to build vertex-star face cycles.

## Main declarations

* `SimpleGraph.polyClosed_rotate`, `SimpleGraph.polyOpen_rotate`,
  `SimpleGraph.isCycleList_rotate_iff`, `SimpleGraph.blockOffset`,
  `SimpleGraph.isCycleList_flatten_ofFn`: cyclic rotation and block-flattening utilities.
* `SimpleGraph.ConvexDrawing`, `SimpleGraph.ConvexDrawing.ofIso`,
  `SimpleGraph.ConvexDrawing.partition`, `SimpleGraph.ConvexDrawing.k4Base`: convex straight-line
  drawings, isomorphism transfer, face partition, and explicit $K_4$ base drawing.
* `SimpleGraph.three_le_degree_of_isVertexConnected_three`,
  `SimpleGraph.nonempty_iso_completeGraph_fin4_of_card_four`: degree bound and $4$-vertex
  characterization of `3`-connected graphs.
* `SimpleGraph.arg_inj_on_neighbors`, `SimpleGraph.no_neighbor_in_face_cone`,
  `SimpleGraph.tail_disjoint_of_ne_face`, `SimpleGraph.outer_q_mid_disjoint_face`: geometric
  lemmas for interior and outer vertex-star fans.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function

/-! ### 1. Cyclic Rotation and Block-Flattening Utilities -/

section RotationAndBlocks

variable {V : Type*}

private lemma sub_add_mod_cancel {n m k : ℕ} (hm : m < n) :
    ((m + (n - k % n)) % n + k) % n = m := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  have hkn : k % n < n := Nat.mod_lt k hpos
  have h2 : (n - k % n + k) % n = 0 := by
    rw [Nat.add_mod, Nat.mod_add_mod, Nat.sub_add_cancel hkn.le, Nat.mod_self]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, h2, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hm]

private lemma forall_cyclic_edge_rotate_iff (L : List V) (k : ℕ) (P : V → V → Prop) :
    (∀ i : Fin (L.rotate k).length,
      P (L.rotate k)[i.val]
        ((L.rotate k)[(i.val + 1) % (L.rotate k).length]'(
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) ↔
    (∀ i : Fin L.length,
      P L[i.val]
        (L[(i.val + 1) % L.length]'(
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) := by
  by_cases hL0 : L.length = 0
  · constructor <;> intro _ i <;> exact (by have := i.isLt; simp [hL0] at this)
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero hL0
    constructor
    · intro h i
      let j : Fin (L.rotate k).length :=
        ⟨(i.val + (L.length - k % L.length)) % L.length, by
          rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
      have hj : (j.val + k) % L.length = i.val := sub_add_mod_cancel i.isLt
      have hj1 : ((j.val + 1) % L.length + k) % L.length = (i.val + 1) % L.length := by
        rw [Nat.mod_add_mod]
        calc (j.val + 1 + k) % L.length = (j.val + k + 1) % L.length := by congr 1; omega
          _ = ((j.val + k) % L.length + 1) % L.length := (Nat.mod_add_mod _ _ _).symm
          _ = (i.val + 1) % L.length := by rw [hj]
      have hres := h j
      simp only [List.getElem_rotate, List.length_rotate, hj, hj1] at hres
      exact hres
    · intro h i
      let j : Fin L.length := ⟨(i.val + k) % L.length, Nat.mod_lt _ hpos⟩
      have hmod : ((i.val + 1) % (L.rotate k).length + k) % L.length =
          (j.val + 1) % L.length := by
        calc ((i.val + 1) % (L.rotate k).length + k) % L.length
            = ((i.val + 1) % L.length + k) % L.length := by simp only [List.length_rotate]
          _ = (i.val + 1 + k) % L.length := Nat.mod_add_mod _ _ _
          _ = (i.val + k + 1) % L.length := by congr 1; omega
          _ = ((i.val + k) % L.length + 1) % L.length := (Nat.mod_add_mod _ _ _).symm
      have hres := h j
      simp only [List.getElem_rotate, hmod]
      exact hres

/-- Cyclic rotation preserves `polyClosed`. -/
@[simp]
lemma polyClosed_rotate {ν : V → ℂ} {L : List V} (k : ℕ) :
    polyClosed ν (L.rotate k) = polyClosed ν L := by
  ext p
  simp only [mem_polyClosed_iff]
  exact forall_cyclic_edge_rotate_iff L k (fun u v ↦ 0 ≤ cross2D (ν v - ν u) (p - ν u))

/-- Cyclic rotation preserves `polyOpen`. -/
@[simp]
lemma polyOpen_rotate {ν : V → ℂ} {L : List V} (k : ℕ) :
    polyOpen ν (L.rotate k) = polyOpen ν L := by
  ext p
  simp only [mem_polyOpen_iff]
  exact forall_cyclic_edge_rotate_iff L k (fun u v ↦ 0 < cross2D (ν v - ν u) (p - ν u))

/-- Cyclic rotation preserves `SimpleGraph.IsCycleList`. -/
lemma isCycleList_rotate_iff {G : SimpleGraph V} {L : List V} (k : ℕ) :
    G.IsCycleList (L.rotate k) ↔ G.IsCycleList L := by
  simp only [isCycleList_iff]
  exact and_congr (by rw [List.length_rotate])
    (and_congr List.nodup_rotate (forall_cyclic_edge_rotate_iff L k G.Adj))

/-- A list of length at least `3` containing `z` rotates to `z :: w₁ :: (mid ++ [w₂])`. -/
lemma rotate_to_head_mem {L : List V} (hlen : 3 ≤ L.length) {z : V} (hz : z ∈ L) :
    ∃ (k : ℕ) (w₁ : V) (mid : List V) (w₂ : V), L.rotate k = z :: w₁ :: (mid ++ [w₂]) := by
  obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz
  have hrot_len : 3 ≤ (L.rotate k).length := by rw [List.length_rotate]; exact hlen
  have h0 : (L.rotate k)[0]'(by omega) = z := by
    simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]; exact hkz
  match hrot : L.rotate k with
  | [] => simp [hrot] at hrot_len
  | [_] => simp [hrot] at hrot_len
  | [_, _] => simp [hrot] at hrot_len
  | a :: b :: c :: rest =>
    have ha : a = z := by simpa [hrot] using h0
    have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
    refine ⟨k, b, (c :: rest).dropLast, (c :: rest).getLast hne, ?_⟩
    rw [hrot, ha, List.dropLast_append_getLast hne]

/-- A list of length at least `3` with directed edge `z → w₁` rotates to
`z :: w₁ :: (mid ++ [w₂])`. -/
lemma rotate_to_head_dirEdge {L : List V} (hlen : 3 ≤ L.length) {z w₁ : V}
    (hdir : hasDirEdge L z w₁) :
    ∃ (k : ℕ) (mid : List V) (w₂ : V), L.rotate k = z :: w₁ :: (mid ++ [w₂]) := by
  rcases hdir with ⟨k, hk, h1, h2⟩
  have hrot_len : 3 ≤ (L.rotate k).length := by rw [List.length_rotate]; exact hlen
  have h0 : (L.rotate k)[0]'(by omega) = z := by
    simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]; exact h1
  have h1' : (L.rotate k)[1]'(by omega) = w₁ := by
    have hcomm : (1 + k) % L.length = (k + 1) % L.length := by congr 1; omega
    simp only [List.getElem_rotate, hcomm]; exact h2
  match hrot : L.rotate k with
  | [] => simp [hrot] at hrot_len
  | [_] => simp [hrot] at hrot_len
  | [_, _] => simp [hrot] at hrot_len
  | a :: b :: c :: rest =>
    have ha : a = z := by simpa [hrot] using h0
    have hb : b = w₁ := by simpa [hrot] using h1'
    have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
    refine ⟨k, (c :: rest).dropLast, (c :: rest).getLast hne, ?_⟩
    rw [hrot, ha, hb, List.dropLast_append_getLast hne]

/-- Directed cyclic edges incident to the head of `z :: w₁ :: (mid ++ [w₂])`. -/
lemma hasDirEdge_head_succ (z w₁ w₂ : V) (mid : List V) :
    hasDirEdge (z :: w₁ :: (mid ++ [w₂])) z w₁ :=
  ⟨0, by simp, rfl, by simp⟩

/-- Directed cyclic edge returning to the head of `z :: w₁ :: (mid ++ [w₂])`. -/
lemma hasDirEdge_last_head (z w₁ w₂ : V) (mid : List V) :
    hasDirEdge (z :: w₁ :: (mid ++ [w₂])) w₂ z := by
  let L := z :: w₁ :: (mid ++ [w₂])
  have hlen : L.length = mid.length + 3 := by simp [L]
  change hasDirEdge L w₂ z
  refine ⟨mid.length + 2, by omega, ?_, ?_⟩
  · simp [L, List.getElem_append_right]
  · have hmod : (mid.length + 2 + 1) % L.length = 0 := by
      rw [show mid.length + 2 + 1 = L.length by omega, Nat.mod_self]
    simp only [hmod]; rfl

/-- In a `Nodup` list, each vertex has at most one cyclic successor. -/
lemma hasDirEdge_unique_succ {L : List V} (hnd : L.Nodup) {u v₁ v₂ : V}
    (h1 : hasDirEdge L u v₁) (h2 : hasDirEdge L u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨i, hi, hi1, hi2⟩
  rcases h2 with ⟨j, hj, hj1, hj2⟩
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj1.symm)
  subst hij
  exact hi2.symm.trans hj2

/-- In a `Nodup` list, each vertex has at most one cyclic predecessor. -/
lemma hasDirEdge_unique_pred {L : List V} (hnd : L.Nodup) {u₁ u₂ v : V}
    (h1 : hasDirEdge L u₁ v) (h2 : hasDirEdge L u₂ v) : u₁ = u₂ := by
  rcases h1 with ⟨i, hi, hi1, hi2⟩
  rcases h2 with ⟨j, hj, hj1, hj2⟩
  have hmod : (i + 1) % L.length = (j + 1) % L.length :=
    (List.Nodup.getElem_inj_iff hnd).mp (hi2.trans hj2.symm)
  have hij : i = j := by
    have h1' : (i + 1) % L.length = if i + 1 < L.length then i + 1 else 0 := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show i + 1 = L.length by omega, Nat.mod_self]
    have h2' : (j + 1) % L.length = if j + 1 < L.length then j + 1 else 0 := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show j + 1 = L.length by omega, Nat.mod_self]
    rw [h1', h2'] at hmod
    split_ifs at hmod <;> omega
  subst hij
  exact hi1.symm.trans hj1

/-- Every directed edge of a cycle list is an adjacency in `G`. -/
lemma IsCycleList.adj_of_hasDirEdge {G : SimpleGraph V} {L : List V} (hL : G.IsCycleList L)
    {u v : V} (hdir : hasDirEdge L u v) : G.Adj u v := by
  rcases hdir with ⟨i, hi, rfl, rfl⟩
  exact hL.2.2 ⟨i, hi⟩

/-- Starting index of the `k`-th block inside `(List.ofFn blocks).flatten`. -/
def blockOffset {m : ℕ} (blocks : Fin m → List V) (k : ℕ) : ℕ :=
  ((List.ofFn blocks).take k).flatten.length

@[simp]
lemma blockOffset_zero {m : ℕ} (blocks : Fin m → List V) : blockOffset blocks 0 = 0 := by
  simp [blockOffset]

lemma blockOffset_succ {m : ℕ} (blocks : Fin m → List V) {k : ℕ} (hk : k < m) :
    blockOffset blocks (k + 1) = blockOffset blocks k + (blocks ⟨k, hk⟩).length := by
  simp only [blockOffset]
  have htake : (List.ofFn blocks).take (k + 1) =
      (List.ofFn blocks).take k ++ [blocks ⟨k, hk⟩] := by
    rw [List.take_add_one]
    have hget : (List.ofFn blocks)[k]? = some (blocks ⟨k, hk⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn]
    simp [hget]
  rw [htake, List.flatten_append, List.flatten_singleton, List.length_append]

@[simp]
lemma blockOffset_eq_length {m : ℕ} (blocks : Fin m → List V) :
    blockOffset blocks m = (List.ofFn blocks).flatten.length := by
  simp [blockOffset, List.take_of_length_le]

lemma blockOffset_strictMono {m : ℕ} {blocks : Fin m → List V}
    (hne : ∀ i : Fin m, 0 < (blocks i).length) :
    StrictMono (fun i : Fin m ↦ blockOffset blocks i.val) := by
  have hstep : ∀ k (hk : k < m), blockOffset blocks k < blockOffset blocks (k + 1) := by
    intro k hk; rw [blockOffset_succ blocks hk]; exact Nat.lt_add_of_pos_right (hne ⟨k, hk⟩)
  intro i j hij
  have hstep_add : ∀ d : ℕ, i.val + d < m → d ≠ 0 →
      blockOffset blocks i.val < blockOffset blocks (i.val + d) := by
    intro d
    induction d with
    | zero => intro _ h; exact (h rfl).elim
    | succ d ih =>
      intro hlt _
      rcases eq_or_ne d 0 with rfl | hd0
      · exact hstep i.val (by omega)
      · exact lt_trans (ih (by omega) hd0) (hstep (i.val + d) (by omega))
  have hd : j.val = i.val + (j.val - i.val) := by omega
  have hres := hstep_add (j.val - i.val) (by omega) (by omega)
  rwa [← hd] at hres

lemma getElem_flatten_ofFn {m : ℕ} (blocks : Fin m → List V) (i : Fin m) {r : ℕ}
    (hr : r < (blocks i).length) :
    ∃ hlt : blockOffset blocks i.val + r < (List.ofFn blocks).flatten.length,
      (List.ofFn blocks).flatten[blockOffset blocks i.val + r]'hlt = (blocks i)[r]'hr := by
  have hsplit : List.ofFn blocks =
      (List.ofFn blocks).take i.val ++
        blocks i :: (List.ofFn blocks).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn blocks)]
    congr 1
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]
  have hflat : (List.ofFn blocks).flatten =
      ((List.ofFn blocks).take i.val).flatten ++
        (blocks i ++ ((List.ofFn blocks).drop (i.val + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    simp [List.flatten_append]
  have hlen : blockOffset blocks i.val + r < (List.ofFn blocks).flatten.length := by
    rw [hflat, List.length_append, List.length_append]
    dsimp only [blockOffset]; omega
  refine ⟨hlen, ?_⟩
  have hget : (List.ofFn blocks).flatten[blockOffset blocks i.val + r]'hlen =
      (((List.ofFn blocks).take i.val).flatten ++
        (blocks i ++ ((List.ofFn blocks).drop (i.val + 1)).flatten))[
          blockOffset blocks i.val + r]'(by rwa [← hflat]) := by simp only [hflat]
  rw [hget, List.getElem_append_right (by dsimp only [blockOffset]; omega)]
  have hsub : blockOffset blocks i.val + r -
      ((List.ofFn blocks).take i.val).flatten.length = r := by
    dsimp only [blockOffset]; omega
  simp only [hsub]
  rw [List.getElem_append_left hr]

lemma exists_block_index {m : ℕ} (blocks : Fin m → List V)
    {t : ℕ} (ht : t < (List.ofFn blocks).flatten.length) :
    ∃ (i : Fin m) (r : ℕ), r < (blocks i).length ∧
      t = blockOffset blocks i.val + r := by
  have hbound : ∀ k ≤ m, t < blockOffset blocks k →
      ∃ (i : Fin m) (r : ℕ), r < (blocks i).length ∧
        t = blockOffset blocks i.val + r := by
    intro k
    induction k with
    | zero => intro _ h; rw [blockOffset_zero] at h; omega
    | succ k ih =>
      intro hkm hlt
      by_cases hprev : t < blockOffset blocks k
      · exact ih (by omega) hprev
      · rw [blockOffset_succ blocks (by omega)] at hlt
        exact ⟨⟨k, by omega⟩, t - blockOffset blocks k, by omega, by dsimp; omega⟩
  exact hbound m le_rfl (by rwa [blockOffset_eq_length])

lemma isCycleList_flatten_ofFn {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (blocks : Fin m → List V) (hne : ∀ i : Fin m, 0 < (blocks i).length)
    (hnd : ∀ i : Fin m, (blocks i).Nodup)
    (hdisj : ∀ i j : Fin m, i ≠ j → List.Disjoint (blocks i) (blocks j))
    (hinner : ∀ (i : Fin m) (r : ℕ) (hr : r + 1 < (blocks i).length),
      G.Adj ((blocks i)[r]'(by omega)) ((blocks i)[r + 1]'hr))
    (hbridge : ∀ i : Fin m,
      G.Adj ((blocks i)[(blocks i).length - 1]'(by have := hne i; omega))
        ((blocks ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)[0]'(hne _))) :
    G.IsCycleList (List.ofFn blocks).flatten := by
  have hm0 : 0 < m := by omega
  have hlen3 : 3 ≤ (List.ofFn blocks).flatten.length := by
    have hge : ∀ k ≤ m, k ≤ blockOffset blocks k := by
      intro k
      induction k with
      | zero => intro _; simp [blockOffset_zero]
      | succ k ih =>
        intro hk; rw [blockOffset_succ blocks (by omega)]
        have := hne ⟨k, by omega⟩; have := ih (by omega); omega
    rw [← blockOffset_eq_length]; exact le_trans hm (hge m le_rfl)
  have hflat_nd : (List.ofFn blocks).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl; rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩; exact hnd i
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [List.length_ofFn] at ha hb
      simp only [List.getElem_ofFn]
      exact hdisj ⟨a, ha⟩ ⟨b, hb⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  refine ⟨hlen3, hflat_nd, fun t ↦ ?_⟩
  obtain ⟨i, r, hr, ht_eq⟩ := exists_block_index blocks t.isLt
  obtain ⟨hlt1, hget1⟩ := getElem_flatten_ofFn blocks i hr
  have heq_t : (List.ofFn blocks).flatten[t.val] = (blocks i)[r] := by
    simpa only [ht_eq] using hget1
  rw [heq_t]
  by_cases hr1 : r + 1 < (blocks i).length
  · obtain ⟨hlt2, hget2⟩ := getElem_flatten_ofFn blocks i hr1
    have hmod : (t.val + 1) % (List.ofFn blocks).flatten.length =
        blockOffset blocks i.val + (r + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq_t1 : (List.ofFn blocks).flatten[(t.val + 1) % (List.ofFn blocks).flatten.length]'(
        Nat.mod_lt _ (by omega)) = (blocks i)[r + 1] := by
      simpa only [hmod] using hget2
    rw [heq_t1]
    exact hinner i r hr1
  · have hrlast : r = (blocks i).length - 1 := by omega
    let i' : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩
    obtain ⟨hlt2, hget2⟩ := getElem_flatten_ofFn blocks i' (hne i')
    have hmod : (t.val + 1) % (List.ofFn blocks).flatten.length =
        blockOffset blocks i'.val + 0 := by
      rw [add_zero]
      have hblen : (blocks ⟨i.val, i.isLt⟩).length = (blocks i).length := rfl
      by_cases hi_last : i.val + 1 < m
      · have hi' : i'.val = i.val + 1 := Nat.mod_eq_of_lt hi_last
        have hstep : t.val + 1 = blockOffset blocks (i.val + 1) := by
          rw [blockOffset_succ blocks i.isLt]; omega
        rw [hi', hstep, Nat.mod_eq_of_lt (by simpa [hi'] using hlt2)]
      · have hi_eq : i.val + 1 = m := by omega
        have hi' : i'.val = 0 := by dsimp only [i']; rw [hi_eq, Nat.mod_self]
        have hstep : t.val + 1 = (List.ofFn blocks).flatten.length := by
          have hbl := blockOffset_eq_length blocks
          have hsc := blockOffset_succ blocks i.isLt
          rw [hi_eq] at hsc; omega
        rw [hi', blockOffset_zero, hstep, Nat.mod_self]
    have heq_t1 : (List.ofFn blocks).flatten[(t.val + 1) % (List.ofFn blocks).flatten.length]'(
        Nat.mod_lt _ (by omega)) = (blocks i')[0]'(hne i') := by
      simpa only [hmod] using hget2
    rw [heq_t1]
    simpa only [hrlast] using hbridge i

end RotationAndBlocks

/-! ### 2. `ConvexDrawing`, Transfer, Partition, and $K_4$ Base Case -/

section ConvexDrawingDef

variable {V W : Type*}

/-- A convex straight-line planar drawing of `G` in `ℂ`: a straight-line planar drawing with a
strictly convex outer cycle containing all vertices and a finite family of strictly convex
bounded faces satisfying the directed edge-incidence conditions. -/
structure ConvexDrawing (G : SimpleGraph V) where
  /-- Vertex positions in `ℂ`. -/
  ν : V → ℂ
  planar : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
  /-- Counterclockwise cyclic vertex list of the outer face boundary. -/
  outer : List V
  outer_cycle : G.IsCycleList outer
  outer_convex : IsStrictConvexPoly ν outer
  verts_in_outer : ∀ v : V, ν v ∈ polyClosed ν outer
  /-- Finite set of counterclockwise cyclic vertex lists of the bounded faces. -/
  faces : Finset (List V)
  faces_cycle : ∀ F ∈ faces, G.IsCycleList F
  faces_convex : ∀ F ∈ faces, IsStrictConvexPoly ν F
  inc_outer : ∀ u v : V, hasDirEdge outer u v →
    (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∀ F ∈ faces, ¬ hasDirEdge F v u)
  inc_inner : ∀ u v : V, G.Adj u v → ¬ hasDirEdge outer u v → ¬ hasDirEdge outer v u →
    (∃! F, F ∈ faces ∧ hasDirEdge F u v) ∧ (∃! F, F ∈ faces ∧ hasDirEdge F v u)

/-- Pull back a `ConvexDrawing` along a graph isomorphism. -/
noncomputable def ConvexDrawing.ofIso {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) (D : ConvexDrawing G) : ConvexDrawing H := by
  classical
  have hmap_dir : ∀ (L : List V) (u v : W),
      hasDirEdge (L.map e.symm) u v ↔ hasDirEdge L (e u) (e v) := by
    intro L u v
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      rw [List.length_map] at hi
      refine ⟨i, hi, ?_, ?_⟩
      · simp only [List.getElem_map] at h1; exact (e.symm_apply_eq).mp h1
      · simp only [List.length_map, List.getElem_map] at h2; exact (e.symm_apply_eq).mp h2
    · rintro ⟨i, hi, h1, h2⟩
      refine ⟨i, by simpa using hi, ?_, ?_⟩
      · simp only [List.getElem_map, h1, e.symm_apply_apply]
      · simp only [List.length_map, List.getElem_map, h2, e.symm_apply_apply]
  have hmap_cycle : ∀ L : List V, G.IsCycleList L → H.IsCycleList (L.map e.symm) := by
    intro L hL
    refine ⟨by simpa using hL.1, hL.2.1.map e.symm.injective, fun i ↦ ?_⟩
    have hi : i.val < L.length := by simpa using i.isLt
    simp only [List.length_map, List.getElem_map]
    exact e.symm.map_rel_iff.mpr (hL.2.2 ⟨i.val, hi⟩)
  have hmap_poly : ∀ L : List V, IsStrictConvexPoly D.ν L →
      IsStrictConvexPoly (D.ν ∘ e) (L.map e.symm) := by
    intro L hL
    refine ⟨by simpa using hL.1, hL.2.1.map e.symm.injective, fun i j hji hjn ↦ ?_⟩
    have hi : i.val < L.length := by simpa using i.isLt
    have hj : j.val < L.length := by simpa using j.isLt
    simp only [List.length_map, List.getElem_map, Function.comp_apply, e.apply_symm_apply]
    exact hL.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h))) (by simpa using hjn)
  have hmap_cl : ∀ (L : List V) (p : ℂ),
      p ∈ polyClosed (D.ν ∘ e) (L.map e.symm) ↔ p ∈ polyClosed D.ν L := by
    intro L p
    simp only [mem_polyClosed_iff, List.length_map]
    constructor
    · intro h i
      have hres := h (i.cast (List.length_map (f := e.symm)).symm)
      simp only [Fin.val_cast, List.getElem_map, Function.comp_apply, e.apply_symm_apply] at hres
      exact hres
    · intro h i
      simp only [List.getElem_map, Function.comp_apply, e.apply_symm_apply]
      exact h (i.cast (List.length_map (f := e.symm)))
  refine
    { ν := D.ν ∘ e
      planar := D.planar.comap_copy e.toCopy
      outer := D.outer.map e.symm
      outer_cycle := hmap_cycle D.outer D.outer_cycle
      outer_convex := hmap_poly D.outer D.outer_convex
      verts_in_outer := fun w ↦ (hmap_cl D.outer (D.ν (e w))).mpr (D.verts_in_outer (e w))
      faces := D.faces.image (List.map e.symm)
      faces_cycle := by
        intro F hF; rcases Finset.mem_image.mp hF with ⟨F₀, hF₀, rfl⟩
        exact hmap_cycle F₀ (D.faces_cycle F₀ hF₀)
      faces_convex := by
        intro F hF; rcases Finset.mem_image.mp hF with ⟨F₀, hF₀, rfl⟩
        exact hmap_poly F₀ (D.faces_convex F₀ hF₀)
      inc_outer := fun u v huv ↦ by
        rw [hmap_dir] at huv
        obtain ⟨⟨F₀, ⟨hF₀, hdir₀⟩, huniq⟩, hno⟩ := D.inc_outer (e u) (e v) huv
        refine ⟨⟨F₀.map e.symm, ⟨Finset.mem_image_of_mem _ hF₀, (hmap_dir F₀ u v).mpr hdir₀⟩,
          ?_⟩, ?_⟩
        · rintro F ⟨hF, hdir⟩
          rcases Finset.mem_image.mp hF with ⟨F₁, hF₁, rfl⟩
          rw [huniq F₁ ⟨hF₁, (hmap_dir F₁ u v).mp hdir⟩]
        · intro F hF hrev
          rcases Finset.mem_image.mp hF with ⟨F₁, hF₁, rfl⟩
          exact hno F₁ hF₁ ((hmap_dir F₁ v u).mp hrev)
      inc_inner := fun u v huv hno1 hno2 ↦ by
        have h1 : ¬ hasDirEdge D.outer (e u) (e v) := fun h ↦ hno1 ((hmap_dir D.outer u v).mpr h)
        have h2 : ¬ hasDirEdge D.outer (e v) (e u) := fun h ↦ hno2 ((hmap_dir D.outer v u).mpr h)
        obtain ⟨⟨F₁, ⟨hF₁, hd₁⟩, hu₁⟩, ⟨F₂, ⟨hF₂, hd₂⟩, hu₂⟩⟩ :=
          D.inc_inner (e u) (e v) (e.map_rel_iff.mpr huv) h1 h2
        refine ⟨⟨F₁.map e.symm, ⟨Finset.mem_image_of_mem _ hF₁, (hmap_dir F₁ u v).mpr hd₁⟩,
          fun F ⟨hF, hd⟩ ↦ by
            rcases Finset.mem_image.mp hF with ⟨F', hF', rfl⟩
            rw [hu₁ F' ⟨hF', (hmap_dir F' u v).mp hd⟩]⟩,
          ⟨F₂.map e.symm, ⟨Finset.mem_image_of_mem _ hF₂, (hmap_dir F₂ v u).mpr hd₂⟩,
          fun F ⟨hF, hd⟩ ↦ by
            rcases Finset.mem_image.mp hF with ⟨F', hF', rfl⟩
            rw [hu₂ F' ⟨hF', (hmap_dir F' v u).mp hd⟩]⟩⟩ }

/-- Apply `convexFacePartition_of_edgeIncidence` to a `ConvexDrawing`. -/
lemma ConvexDrawing.partition [Finite V] {G : SimpleGraph V} (D : ConvexDrawing G)
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w) :
    (∀ F ∈ D.faces, polyClosed D.ν F ⊆ polyClosed D.ν D.outer) ∧
    (∀ F₁ ∈ D.faces, ∀ F₂ ∈ D.faces, F₁ ≠ F₂ →
      Disjoint (polyOpen D.ν F₁) (polyOpen D.ν F₂)) ∧
    (∀ F ∈ D.faces, ∀ v : V, D.ν v ∉ polyOpen D.ν F) ∧
    (∀ F ∈ D.faces, ∀ u v : V, G.Adj u v →
      Disjoint (_root_.Path.segment (D.ν u) (D.ν v) '' Set.Ioo (0 : unitInterval) 1)
        (polyOpen D.ν F)) ∧
    (⋃ F ∈ D.faces, polyClosed D.ν F) = polyClosed D.ν D.outer :=
  convexFacePartition_of_edgeIncidence D.planar hdeg D.outer_cycle D.outer_convex
    D.faces_cycle D.faces_convex D.verts_in_outer D.inc_outer D.inc_inner

lemma segment_image_Ioo_eq_openSegment (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hr2_lt : r2 < 1 := by linarith
    refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hr1_eq : 1 - r2 = r1 := by linarith
    simp only [hr1_eq]

lemma ConvexDrawing.edge_openSegment_disjoint_polyOpen [Finite V] {G : SimpleGraph V}
    (D : ConvexDrawing G) (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    {F : List V} (hF : F ∈ D.faces) {u v : V} (huv : G.Adj u v) :
    Disjoint (openSegment ℝ (D.ν u) (D.ν v)) (polyOpen D.ν F) := by
  rw [← segment_image_Ioo_eq_openSegment]
  exact (D.partition hdeg).2.2.2.1 F hF u v huv

/-- Explicit convex straight-line planar drawing of $K_4$ (`completeGraph (Fin 4)`). -/
noncomputable def ConvexDrawing.k4Base : ConvexDrawing (completeGraph (Fin 4)) := by
  let outer : List (Fin 4) := [0, 1, 2]
  let f0 : List (Fin 4) := [0, 1, 3]
  let f1 : List (Fin 4) := [1, 2, 3]
  let f2 : List (Fin 4) := [2, 0, 3]
  have houter_c : (completeGraph (Fin 4)).IsCycleList outer := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hf0_c : (completeGraph (Fin 4)).IsCycleList f0 := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hf1_c : (completeGraph (Fin 4)).IsCycleList f1 := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hf2_c : (completeGraph (Fin 4)).IsCycleList f2 := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have houter_p : IsStrictConvexPoly k4PlanarVertex outer :=
    isStrictConvexPoly_triangle (by decide) (by decide) (by decide) (by
      rw [cross2D_def]; norm_num)
  have hf0_p : IsStrictConvexPoly k4PlanarVertex f0 :=
    isStrictConvexPoly_triangle (by decide) (by decide) (by decide) (by
      rw [cross2D_def]; norm_num)
  have hf1_p : IsStrictConvexPoly k4PlanarVertex f1 :=
    isStrictConvexPoly_triangle (by decide) (by decide) (by decide) (by
      rw [cross2D_def]; norm_num)
  have hf2_p : IsStrictConvexPoly k4PlanarVertex f2 :=
    isStrictConvexPoly_triangle (by decide) (by decide) (by decide) (by
      rw [cross2D_def]; norm_num)
  have hdir_tri : ∀ (a b c u v : Fin 4),
      hasDirEdge [a, b, c] u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) := by
    intro a b c u v
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi' with rfl | rfl | rfl
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · simp only [List.length_cons, List.length_nil] at h2
        exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by simp, rfl, rfl⟩
      · exact ⟨1, by simp, rfl, rfl⟩
      · exact ⟨2, by simp, rfl, by simp⟩
  refine
    { ν := k4PlanarVertex
      planar := isPlanarDrawing_completeGraph_fin4
      outer := outer
      outer_cycle := houter_c
      outer_convex := houter_p
      verts_in_outer := fun v ↦ by
        intro i
        fin_cases v <;> fin_cases i <;> (rw [cross2D_def]; norm_num [outer])
      faces := {f0, f1, f2}
      faces_cycle := by
        intro F hF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl | rfl <;> assumption
      faces_convex := by
        intro F hF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl | rfl <;> assumption
      inc_outer := fun u v huv ↦ by
        rw [hdir_tri] at huv
        constructor
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨f0, ⟨by simp, (hdir_tri 0 1 3 0 1).mpr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
            rintro F ⟨hF, hd⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl | rfl
            · rfl
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
          · refine ⟨f1, ⟨by simp, (hdir_tri 1 2 3 1 2).mpr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
            rintro F ⟨hF, hd⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl | rfl
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
            · rfl
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
          · refine ⟨f2, ⟨by simp, (hdir_tri 2 0 3 2 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
            rintro F ⟨hF, hd⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl | rfl
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
            · exfalso; rw [hdir_tri] at hd; revert hd; decide
            · rfl
        · intro F hF hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (rcases hF with rfl | rfl | rfl <;> (rw [hdir_tri] at hd; revert hd; decide))
      inc_inner := fun u v huv hno1 hno2 ↦ by
        rw [hdir_tri] at hno1 hno2
        have hcase : ∀ a b : Fin 4, a ≠ b →
            ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) →
            ¬ ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 0)) →
            ∃! F, F ∈ ({f0, f1, f2} : Finset (List (Fin 4))) ∧ hasDirEdge F a b := by
          intro a b hab hn1 hn2
          fin_cases a <;> fin_cases b
          all_goals first
            | exact (hab rfl).elim
            | exact (hn1 (by decide)).elim
            | exact (hn2 (by decide)).elim
            | (refine ⟨f0, ⟨by simp, (hdir_tri _ _ _ _ _).mpr (by decide)⟩, ?_⟩;
               rintro F ⟨hF, hd⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hF;
               rcases hF with rfl | rfl | rfl <;>
                 first | rfl | (exfalso; rw [hdir_tri] at hd; revert hd; decide))
            | (refine ⟨f1, ⟨by simp, (hdir_tri _ _ _ _ _).mpr (by decide)⟩, ?_⟩;
               rintro F ⟨hF, hd⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hF;
               rcases hF with rfl | rfl | rfl <;>
                 first | rfl | (exfalso; rw [hdir_tri] at hd; revert hd; decide))
            | (refine ⟨f2, ⟨by simp, (hdir_tri _ _ _ _ _).mpr (by decide)⟩, ?_⟩;
               rintro F ⟨hF, hd⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hF;
               rcases hF with rfl | rfl | rfl <;>
                 first | rfl | (exfalso; rw [hdir_tri] at hd; revert hd; decide))
        exact ⟨hcase u v huv hno1 hno2, hcase v u huv.symm hno2 hno1⟩ }

/-- Every vertex in a finite `3`-connected graph has degree at least `3`. -/
theorem three_le_degree_of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hlt
  push Not at hlt
  have hcardV : 4 ≤ Nat.card V := by
    have h := (isVertexConnected_iff.mp h3).1
    rw [ENat.card_eq_coe_natCard] at h
    have : 3 < Nat.card V := by exact_mod_cast h
    omega
  have hS_enc : (G.neighborSet v).encard < 3 := by
    rw [← (Set.toFinite (G.neighborSet v)).cast_ncard_eq]
    exact_mod_cast hlt
  have hpre : (G.induce (G.neighborSet v)ᶜ).Preconnected :=
    (isVertexConnected_iff.mp h3).2 hS_enc
  have hnot_univ : G.neighborSet v ∪ {v} ≠ Set.univ := by
    intro heq
    have hc : (G.neighborSet v ∪ {v}).ncard ≤ (G.neighborSet v).ncard + 1 :=
      le_trans (Set.ncard_union_le _ _) (by rw [Set.ncard_singleton])
    rw [heq, Set.ncard_univ] at hc
    omega
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ G.neighborSet v ∪ {v} := by
    by_contra hall; push Not at hall
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
  have huv_ne : u ≠ v := fun h ↦ hu (Or.inr h)
  have hu_in : u ∈ (G.neighborSet v)ᶜ := fun h ↦ hu (Or.inl h)
  have hv_in : v ∈ (G.neighborSet v)ᶜ := fun h ↦ G.ne_of_adj h rfl
  obtain ⟨p⟩ := hpre ⟨v, hv_in⟩ ⟨u, hu_in⟩
  cases p with
  | nil => exact huv_ne rfl
  | cons hadj _ => exact (by rename_i w _; exact w.property hadj)

/-- Every vertex in a finite `3`-connected graph has at least one neighbor. -/
lemma exists_adj_of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (v : V) : ∃ w : V, G.Adj v w := by
  have hpos : 0 < (G.neighborSet v).ncard := by
    have := three_le_degree_of_isVertexConnected_three h3 v; omega
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

/-- Any `3`-connected graph on `4` vertices is isomorphic to $K_4$ (`completeGraph (Fin 4)`). -/
theorem nonempty_iso_completeGraph_fin4_of_card_four [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hcard : Nat.card V = 4) :
    Nonempty (G ≃g completeGraph (Fin 4)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hall_adj : ∀ u v : V, G.Adj u v ↔ u ≠ v := by
    intro u v
    refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
    have hsub : G.neighborSet u ⊆ ({u}ᶜ : Set V) := fun w hw hwu ↦ G.ne_of_adj hw hwu.symm
    have hcard_c : ({u}ᶜ : Set V).ncard = 3 := by
      have h1 : ({u}ᶜ : Set V).ncard + ({u} : Set V).ncard = Nat.card V := by
        rw [← Set.ncard_union_eq (disjoint_compl_left) (Set.toFinite _) (Set.toFinite _),
          Set.compl_union_self, Set.ncard_univ]
      rw [Set.ncard_singleton] at h1; omega
    have heq : G.neighborSet u = ({u}ᶜ : Set V) :=
      Set.eq_of_subset_of_ncard_le hsub (by
        have := three_le_degree_of_isVertexConnected_three h3 u; omega) (Set.toFinite _)
    have hv_in : v ∈ G.neighborSet u := by rw [heq]; exact huv.symm
    exact hv_in
  let e : V ≃ Fin 4 := Finite.equivFinOfCardEq hcard
  exact ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro a b
      simp only [completeGraph_eq_top, top_adj, hall_adj, e.injective.ne_iff] }⟩

end ConvexDrawingDef

/-! ### 3. Geometric Ray, Cone, and Chord-Separator Lemmas -/

section GeometricFanLemmas

variable {V : Type*}

private lemma cross2D_mul_scale (c a b : ℂ) :
    cross2D (c * a) (c * b) = (c.re ^ 2 + c.im ^ 2) * cross2D a b := by
  simp only [cross2D_def, Complex.mul_re, Complex.mul_im]
  ring

lemma cross2D_div_scale {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    cross2D a b = (c.re ^ 2 + c.im ^ 2) * cross2D (a / c) (b / c) := by
  have h1 := cross2D_mul_scale c (a / c) (b / c)
  rw [mul_div_cancel₀ a hc, mul_div_cancel₀ b hc] at h1
  exact h1

lemma re_sq_add_im_sq_pos {c : ℂ} (hc : c ≠ 0) : 0 < c.re ^ 2 + c.im ^ 2 := by
  have hne : c.re ≠ 0 ∨ c.im ≠ 0 := by
    by_contra h; push Not at h
    exact hc (Complex.ext h.1 h.2)
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

private lemma im_eq_norm_mul_sin_arg (z : ℂ) : z.im = ‖z‖ * Real.sin z.arg := by
  have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  simp only [Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
  exact h.symm

lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (him : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h ↦ by rw [h] at him; simp at him
  have hsin : 0 < Real.sin z.arg := by
    have h := im_eq_norm_mul_sin_arg z
    rw [h] at him
    exact pos_of_mul_pos_right him (norm_nonneg z)
  have hlo : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hhi : z.arg ≤ Real.pi := Complex.arg_le_pi z
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
    · have hp : 0 < Real.sin (-z.arg) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hp; linarith
  · refine lt_of_le_of_ne hhi fun hpi ↦ ?_
    rw [hpi, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

lemma cross2D_eq_norm_mul_sin_arg {a b : ℂ} :
    cross2D a b = ‖a‖ * ‖b‖ * Real.sin (b.arg - a.arg) := by
  have ha : a = ‖a‖ • Complex.exp (a.arg * I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hb : b = ‖b‖ • Complex.exp (b.arg * I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [ha, hb]
  rw [cross2D_smul_left, cross2D_smul_right, cross2D_exp_I]
  ring

lemma cross2D_pos_iff_sin_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < cross2D a b ↔ 0 < Real.sin (b.arg - a.arg) := by
  rw [cross2D_eq_norm_mul_sin_arg]
  have hpos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  exact ⟨fun h ↦ pos_of_mul_pos_right h hpos.le, fun h ↦ mul_pos hpos h⟩

/-- Cyclic counterclockwise angular gap in `(0, 2π]` from `α` to `β`. -/
noncomputable def cyclicGap (α β : ℝ) : ℝ :=
  if α < β then β - α else β - α + 2 * Real.pi

@[simp]
lemma cyclicGap_of_lt {α β : ℝ} (h : α < β) : cyclicGap α β = β - α := by
  unfold cyclicGap
  split_ifs
  rfl

@[simp]
lemma cyclicGap_of_le {α β : ℝ} (h : β ≤ α) : cyclicGap α β = β - α + 2 * Real.pi := by
  unfold cyclicGap
  split_ifs with h'
  · linarith
  · rfl

lemma sin_cyclicGap (α β : ℝ) : Real.sin (cyclicGap α β) = Real.sin (β - α) := by
  unfold cyclicGap
  split_ifs
  · rfl
  · exact Real.sin_add_two_pi (β - α)

lemma cyclicGap_pos_and_lt_two_pi {α β : ℝ} (hα : -Real.pi < α) (hα' : α ≤ Real.pi)
    (hβ : -Real.pi < β) (hβ' : β ≤ Real.pi) (hne : α ≠ β) :
    0 < cyclicGap α β ∧ cyclicGap α β < 2 * Real.pi := by
  unfold cyclicGap
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · have hlt : β < α := lt_of_le_of_ne (not_lt.mp h) hne.symm
    exact ⟨by linarith, by linarith⟩

lemma sin_pos_iff_cyclicGap_lt_pi {α β : ℝ} (hα : -Real.pi < α) (hα' : α ≤ Real.pi)
    (hβ : -Real.pi < β) (hβ' : β ≤ Real.pi) (hne : α ≠ β) :
    0 < Real.sin (β - α) ↔ cyclicGap α β < Real.pi := by
  rw [← sin_cyclicGap]
  obtain ⟨hpos, hlt2⟩ := cyclicGap_pos_and_lt_two_pi hα hα' hβ hβ' hne
  constructor
  · intro hsin
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hpi | hgt
    · rw [← hpi, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
    · have hp : 0 < Real.sin (cyclicGap α β - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hp; linarith
  · intro hlt; exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

lemma cyclicGap_add {α β γ : ℝ} (_hα : -Real.pi < α) (_hα' : α ≤ Real.pi)
    (hβ : -Real.pi < β) (_hβ' : β ≤ Real.pi) (_hγ : -Real.pi < γ) (hγ' : γ ≤ Real.pi)
    (_h1 : α ≠ β) (_h2 : β ≠ γ) (_h3 : α ≠ γ)
    (hgap : cyclicGap α β < cyclicGap α γ) :
    cyclicGap α β + cyclicGap β γ = cyclicGap α γ := by
  unfold cyclicGap at hgap ⊢
  split_ifs at hgap ⊢ <;> linarith

/-- Two neighbors of `z` in a straight-line planar drawing cannot lie on the same open ray from
`ν z`. -/
lemma arg_inj_on_neighbors {G : SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {z u v : V} (hzu : G.Adj z u) (hzv : G.Adj z v)
    (harg : (ν u - ν z).arg = (ν v - ν z).arg) : u = v := by
  have hu0 : ν u - ν z ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hzu.ne.symm)
  have hv0 : ν v - ν z ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hzv.ne.symm)
  have hnu : 0 < ‖ν u - ν z‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖ν v - ν z‖ := norm_pos_iff.mpr hv0
  have hray : (‖ν v - ν z‖ : ℝ) • (ν u - ν z) = (‖ν u - ν z‖ : ℝ) • (ν v - ν z) := by
    have ha : ν u - ν z = ‖ν u - ν z‖ • Complex.exp ((ν u - ν z).arg * I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hb : ν v - ν z = ‖ν v - ν z‖ • Complex.exp ((ν v - ν z).arg * I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [ha]
    conv_rhs => rw [hb]
    rw [harg, smul_smul, smul_smul, mul_comm]
  rcases lt_trichotomy ‖ν u - ν z‖ ‖ν v - ν z‖ with hlt | heq | hgt
  · exfalso
    let t : ℝ := ‖ν u - ν z‖ / ‖ν v - ν z‖
    have ht0 : 0 < t := div_pos hnu hnv
    have ht1 : t < 1 := (div_lt_one hnv).mpr hlt
    have hu_eq : ν u = (1 - t) • ν z + t • ν v := by
      have h1 : ν u - ν z = t • (ν v - ν z) := by
        dsimp only [t]
        rw [div_eq_inv_mul, mul_smul, ← hray, smul_smul, inv_mul_cancel₀ hnv.ne', one_smul]
      rw [sub_smul, one_smul, smul_sub] at *
      have := congrArg (· + ν z) h1
      simp only [sub_add_cancel] at this
      rw [this]; abel
    have hmem : ν u ∈ openSegment ℝ (ν z) (ν v) :=
      ⟨1 - t, t, by linarith, ht0, by ring, hu_eq.symm⟩
    rw [← segment_image_Ioo_eq_openSegment] at hmem
    exact hD.vertex_notMem_image_Ioo hzv u hmem
  · rw [heq] at hray
    have hdiff : ν u - ν z = ν v - ν z := by
      have := congrArg ((‖ν v - ν z‖⁻¹ : ℝ) • ·) hray
      simpa only [smul_smul, inv_mul_cancel₀ hnv.ne', one_smul] using this
    exact hD.injective_vertex (sub_left_inj.mp hdiff)
  · exfalso
    let t : ℝ := ‖ν v - ν z‖ / ‖ν u - ν z‖
    have ht0 : 0 < t := div_pos hnv hnu
    have ht1 : t < 1 := (div_lt_one hnu).mpr hgt
    have hv_eq : ν v = (1 - t) • ν z + t • ν u := by
      have h1 : ν v - ν z = t • (ν u - ν z) := by
        dsimp only [t]
        rw [div_eq_inv_mul, mul_smul, hray, smul_smul, inv_mul_cancel₀ hnu.ne', one_smul]
      rw [sub_smul, one_smul, smul_sub] at *
      have := congrArg (· + ν z) h1
      simp only [sub_add_cancel] at this
      rw [this]; abel
    have hmem : ν v ∈ openSegment ℝ (ν z) (ν u) :=
      ⟨1 - t, t, by linarith, ht0, by ring, hv_eq.symm⟩
    rw [← segment_image_Ioo_eq_openSegment] at hmem
    exact hD.vertex_notMem_image_Ioo hzu v hmem

/-- Relative-angle version of `arg_inj_on_neighbors`. -/
lemma rel_arg_inj_on_neighbors {G : SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {e₀ : ℂ} (he₀ : e₀ ≠ 0) {z u v : V} (hzu : G.Adj z u) (hzv : G.Adj z v)
    (harg : ((ν u - ν z) / e₀).arg = ((ν v - ν z) / e₀).arg) : u = v := by
  have h1 : ((ν u - ν z) / e₀) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hD.injective_vertex.ne hzu.ne.symm)) he₀
  have h2 : ((ν v - ν z) / e₀) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hD.injective_vertex.ne hzv.ne.symm)) he₀
  have hrat : (‖(ν v - ν z) / e₀‖ : ℝ) • ((ν u - ν z) / e₀) =
      (‖(ν u - ν z) / e₀‖ : ℝ) • ((ν v - ν z) / e₀) := by
    have ha : (ν u - ν z) / e₀ =
        ‖(ν u - ν z) / e₀‖ • Complex.exp (((ν u - ν z) / e₀).arg * I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hb : (ν v - ν z) / e₀ =
        ‖(ν v - ν z) / e₀‖ • Complex.exp (((ν v - ν z) / e₀).arg * I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [ha]
    conv_rhs => rw [hb]
    rw [harg, smul_smul, smul_smul, mul_comm]
  have hmul : (‖(ν v - ν z) / e₀‖ : ℝ) • (ν u - ν z) =
      (‖(ν u - ν z) / e₀‖ : ℝ) • (ν v - ν z) := by
    have := congrArg (· * e₀) hrat
    simpa only [Complex.real_smul, mul_assoc, div_mul_cancel₀ _ he₀] using this
  have hpos1 : 0 < ‖(ν u - ν z) / e₀‖ := norm_pos_iff.mpr h1
  have hpos2 : 0 < ‖(ν v - ν z) / e₀‖ := norm_pos_iff.mpr h2
  have harg' : (ν u - ν z).arg = (ν v - ν z).arg := by
    have hsm : ν u - ν z = (‖(ν u - ν z) / e₀‖ / ‖(ν v - ν z) / e₀‖) • (ν v - ν z) := by
      rw [div_eq_inv_mul, mul_smul, ← hmul, smul_smul, inv_mul_cancel₀ hpos2.ne', one_smul]
    rw [hsm, Complex.real_smul, Complex.arg_ofReal_mul (div_pos hpos1 hpos2)]
  exact arg_inj_on_neighbors hD hzu hzv harg'

/-- No edge `z ~ v` of `G` can enter the strictly convex open corner cone of a face
`F ∈ D.faces` incident to `z`. -/
lemma no_neighbor_in_face_cone [Finite V] {G : SimpleGraph V}
    (D : ConvexDrawing G) (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    {F : List V} (hF : F ∈ D.faces) {k : ℕ} {z w₁ w₂ : V} {mid : List V}
    (hrot : F.rotate k = z :: w₁ :: (mid ++ [w₂])) {v : V} (hzv : G.Adj z v)
    (h1 : 0 < cross2D (D.ν w₁ - D.ν z) (D.ν v - D.ν z))
    (h2 : 0 < cross2D (D.ν v - D.ν z) (D.ν w₂ - D.ν z)) : False := by
  classical
  let F' := z :: w₁ :: (mid ++ [w₂])
  have hF'_conv : IsStrictConvexPoly D.ν F' := by
    dsimp only [F']; rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr (D.faces_convex F hF)
  have hF'_open : polyOpen D.ν F' = polyOpen D.ν F := by
    dsimp only [F']; rw [← hrot]; exact polyOpen_rotate k
  have hlen : F'.length = mid.length + 3 := by simp [F']
  let q : ℝ → ℂ := fun t ↦ D.ν z + t • (D.ν v - D.ν z)
  have hq_cont : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hstep : ∀ i : Fin F'.length, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      0 < cross2D
        (D.ν (F'[(i.val + 1) % F'.length]'(Nat.mod_lt _ (by omega))) - D.ν F'[i.val])
        (q t - D.ν F'[i.val]) := by
    intro i
    by_cases hi0 : i.val = 0
    · refine ⟨1, zero_lt_one, fun t ht0 _ ↦ ?_⟩
      have he0 : F'[i.val] = z := by simp [F', hi0]
      have he1 : F'[(i.val + 1) % F'.length]'(Nat.mod_lt _ (by omega)) = w₁ := by
        have hmod : (i.val + 1) % F'.length = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]; rfl
      rw [he0, he1]
      have hsub : q t - D.ν z = t • (D.ν v - D.ν z) := by dsimp only [q]; abel
      rw [hsub, cross2D_smul_right]
      exact mul_pos ht0 h1
    · by_cases hilast : i.val = mid.length + 2
      · refine ⟨1, zero_lt_one, fun t ht0 _ ↦ ?_⟩
        have helast : F'[i.val] = w₂ := by
          simp [F', hilast, List.getElem_append_right]
        have he0 : F'[(i.val + 1) % F'.length]'(Nat.mod_lt _ (by omega)) = z := by
          have hmod : (i.val + 1) % F'.length = 0 := by
            rw [show i.val + 1 = F'.length by omega, Nat.mod_self]
          simp only [hmod]; rfl
        rw [helast, he0]
        have hsub : q t - D.ν w₂ = (D.ν z - D.ν w₂) + t • (D.ν v - D.ν z) := by
          dsimp only [q]; abel
        rw [hsub, cross2D_add_right, cross2D_self, zero_add, cross2D_smul_right]
        have hswap : cross2D (D.ν z - D.ν w₂) (D.ν v - D.ν z) =
            cross2D (D.ν v - D.ν z) (D.ν w₂ - D.ν z) := by
          rw [show D.ν z - D.ν w₂ = -(D.ν w₂ - D.ν z) by abel, cross2D_neg_left,
            cross2D_skew, neg_neg]
        rw [hswap]
        exact mul_pos ht0 h2
      · let f : ℝ → ℝ := fun t ↦ cross2D
          (D.ν (F'[(i.val + 1) % F'.length]'(Nat.mod_lt _ (by omega))) - D.ν F'[i.val])
          (q t - D.ν F'[i.val])
        have hf_cont : Continuous f :=
          continuous_cross2D.comp (continuous_const.prodMk (hq_cont.sub continuous_const))
        have h0_ne : (⟨0, by omega⟩ : Fin F'.length) ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
        have h0_ne1 : (0 : ℕ) ≠ (i.val + 1) % F'.length := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hf0 : 0 < f 0 := by
          dsimp only [f, q]
          rw [zero_smul, add_zero]
          have hF0 : F'[0]'(by omega) = z := rfl
          rw [← hF0]
          exact hF'_conv.2.2 i ⟨0, by omega⟩ h0_ne h0_ne1
        obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
          ((isOpen_Ioi.preimage hf_cont).mem_nhds hf0)
        refine ⟨δ, hδpos, fun t ht0 htδ ↦ hball ?_⟩
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using htδ
  choose δ hδpos hδprop using hstep
  have huniv_ne : (Finset.univ : Finset (Fin F'.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δmin : ℝ := Finset.univ.inf' huniv_ne δ
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδpos i
  let t : ℝ := min (1 / 2) (δmin / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδmin_pos)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_in_open : q t ∈ openSegment ℝ (D.ν z) (D.ν v) := by
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    dsimp only [q]; rw [sub_smul, one_smul, smul_sub]; abel
  have ht_in_poly : q t ∈ polyOpen D.ν F := by
    rw [← hF'_open]
    intro i
    have hltδ : t < δ i :=
      lt_of_le_of_lt (min_le_right _ _)
        (lt_of_lt_of_le (half_lt_self hδmin_pos) (Finset.inf'_le _ (Finset.mem_univ i)))
    exact hδprop i t ht0 hltδ
  exact Set.disjoint_left.mp
    (D.edge_openSegment_disjoint_polyOpen hdeg hF hzv) ht_in_open ht_in_poly

/-- If `v` lies in the interior middle `mid` of a rotated face `z :: w₁ :: (mid ++ [w₂])`, then
the open chord `openSegment ℝ (D.ν z) (D.ν v)` lies inside `polyOpen D.ν F`. -/
lemma openSegment_subset_polyOpen_of_mem_mid {G : SimpleGraph V} (D : ConvexDrawing G)
    {F : List V} (hF : F ∈ D.faces) {k : ℕ} {z w₁ w₂ v : V} {mid : List V}
    (hrot : F.rotate k = z :: w₁ :: (mid ++ [w₂])) (hv : v ∈ mid) :
    openSegment ℝ (D.ν z) (D.ν v) ⊆ polyOpen D.ν F := by
  let F' := z :: w₁ :: (mid ++ [w₂])
  have hF'_conv : IsStrictConvexPoly D.ν F' := by
    dsimp only [F']; rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr (D.faces_convex F hF)
  have hF'_open : polyOpen D.ν F' = polyOpen D.ν F := by
    dsimp only [F']; rw [← hrot]; exact polyOpen_rotate k
  obtain ⟨r, hr, hrv⟩ := List.getElem_of_mem hv
  have hlen : F'.length = mid.length + 3 := by simp [F']
  let a : Fin F'.length := ⟨0, by omega⟩
  let b : Fin F'.length := ⟨r + 2, by omega⟩
  have hFa : F'[a.val] = z := rfl
  have hFb : F'[b.val] = v := by
    dsimp only [F', b]
    simp only [List.getElem_cons_succ, List.getElem_append_left hr, hrv]
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  have hn1 : b.val ≠ (a.val + 1) % F'.length := by
    dsimp only [a, b]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hn2 : a.val ≠ (b.val + 1) % F'.length := by
    dsimp only [a, b]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  intro p hp
  rw [← hF'_open]
  exact hF'_conv.mem_polyOpen_of_mem_openSegment_nonadj hab hn1 hn2 (by rwa [hFa, hFb])

/-- Disjointness of `w₁ :: mid` across distinct faces incident to `z`. -/
lemma tail_disjoint_of_ne_face [Finite V] {G : SimpleGraph V}
    (D : ConvexDrawing G) (hdeg : ∀ v : V, ∃ w : V, G.Adj v w)
    {F₁ F₂ : List V} (hF₁ : F₁ ∈ D.faces) (hF₂ : F₂ ∈ D.faces) (hne : F₁ ≠ F₂)
    {k₁ k₂ : ℕ} {z w₁ u₁ w₂ u₂ : V} {mid₁ mid₂ : List V}
    (hrot₁ : F₁.rotate k₁ = z :: w₁ :: (mid₁ ++ [u₁]))
    (hrot₂ : F₂.rotate k₂ = z :: w₂ :: (mid₂ ++ [u₂]))
    (hwne : w₁ ≠ w₂) :
    List.Disjoint (w₁ :: mid₁) (w₂ :: mid₂) := by
  intro v hv₁ hv₂
  have hmid_ne : (1 / 2 : ℝ) • D.ν z + (1 / 2 : ℝ) • D.ν v ∈ openSegment ℝ (D.ν z) (D.ν v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hzw₁ : G.Adj z w₁ :=
    ((isCycleList_rotate_iff k₁).mpr (D.faces_cycle F₁ hF₁)).adj_of_hasDirEdge
      (by rw [hrot₁]; exact hasDirEdge_head_succ z w₁ u₁ mid₁)
  have hzw₂ : G.Adj z w₂ :=
    ((isCycleList_rotate_iff k₂).mpr (D.faces_cycle F₂ hF₂)).adj_of_hasDirEdge
      (by rw [hrot₂]; exact hasDirEdge_head_succ z w₂ u₂ mid₂)
  rcases List.mem_cons.mp hv₁ with rfl | hvm₁ <;> rcases List.mem_cons.mp hv₂ with hveq | hvm₂
  · exact hwne hveq
  · have hm_in := openSegment_subset_polyOpen_of_mem_mid D hF₂ hrot₂ hvm₂ hmid_ne
    exact Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg hF₂ hzw₁) hmid_ne hm_in
  · subst hveq
    have hm_in := openSegment_subset_polyOpen_of_mem_mid D hF₁ hrot₁ hvm₁ hmid_ne
    exact Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg hF₁ hzw₂) hmid_ne hm_in
  · have hm₁ := openSegment_subset_polyOpen_of_mem_mid D hF₁ hrot₁ hvm₁ hmid_ne
    have hm₂ := openSegment_subset_polyOpen_of_mem_mid D hF₂ hrot₂ hvm₂ hmid_ne
    exact Set.disjoint_left.mp ((D.partition hdeg).2.1 F₁ hF₁ F₂ hF₂ hne) hm₁ hm₂

/-- Discrete intermediate-value lemma along a graph walk. -/
private lemma walk_exists_sign_change {G : SimpleGraph V} (g : V → ℝ) {u v : V}
    (p : G.Walk u v) (hu : g u < 0) (hv : 0 < g v) :
    ∃ a b : V, G.Adj a b ∧ g a ≤ 0 ∧ 0 ≤ g b := by
  induction p with
  | nil => linarith
  | @cons x y z hxy q ih =>
    by_cases hy : 0 ≤ g y
    · exact ⟨x, y, hxy, hu.le, hy⟩
    · exact ih (lt_of_not_ge hy) hv

/-- **Chord-Separator Lemma for Outer Vertices**: in a `3`-connected graph with convex drawing `D`
and outer cycle rotated to `z :: w_first :: (q_mid ++ [w_last])`, no vertex `q ∈ q_mid` can be
adjacent to `z` or lie in `mid` of any face `F ∈ D.faces` rotated to `z :: w₁ :: (mid ++ [w₂])`. -/
lemma outer_q_mid_disjoint_face [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (D : ConvexDrawing G)
    {k_out : ℕ} {z w_first w_last : V} {q_mid : List V}
    (hout : D.outer.rotate k_out = z :: w_first :: (q_mid ++ [w_last]))
    {q : V} (hq : q ∈ q_mid) :
    ¬ G.Adj z q ∧
    ∀ {F : List V}, F ∈ D.faces → ∀ {k : ℕ} {w₁ w₂ : V} {mid : List V},
      F.rotate k = z :: w₁ :: (mid ++ [w₂]) → q ∉ mid := by
  have hdeg : ∀ v : V, ∃ w : V, G.Adj v w := exists_adj_of_isVertexConnected_three h3
  let O' := z :: w_first :: (q_mid ++ [w_last])
  have hO'_conv : IsStrictConvexPoly D.ν O' := by
    dsimp only [O']; rw [← hout]; exact (isStrictConvexPoly_rotate_iff k_out).mpr D.outer_convex
  have hO'_cl : polyClosed D.ν O' = polyClosed D.ν D.outer := by
    dsimp only [O']; rw [← hout]; exact polyClosed_rotate k_out
  have hO'_nd : O'.Nodup := hO'_conv.2.1
  have hlen : O'.length = q_mid.length + 3 := by simp [O']
  obtain ⟨rq, hrq, hrq_eq⟩ := List.getElem_of_mem hq
  let iz : Fin O'.length := ⟨0, by omega⟩
  let iq : Fin O'.length := ⟨rq + 2, by omega⟩
  have hOz : O'[iz.val] = z := rfl
  have hOq : O'[iq.val] = q := by
    dsimp only [O', iq]; simp only [List.getElem_cons_succ, List.getElem_append_left hrq, hrq_eq]
  have hzq_ne : z ≠ q := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hO'_nd).mp (hOz.trans (h.trans hOq.symm))
    dsimp only [iz, iq] at this; omega
  have hwf_ne_z : w_first ≠ z := fun h ↦ by
    have hmem : z ∈ w_first :: (q_mid ++ [w_last]) := by rw [← h]; exact List.mem_cons_self
    exact (List.nodup_cons.mp hO'_nd).1 hmem
  have hwf_ne_q : w_first ≠ q := fun h ↦ by
    have hnd1 := (List.nodup_cons.mp hO'_nd).2
    have hmem : q ∈ q_mid ++ [w_last] := List.mem_append_left _ hq
    exact (List.nodup_cons.mp hnd1).1 (h ▸ hmem)
  have hwl_ne_z : w_last ≠ z := fun h ↦ by
    have hmem : z ∈ w_first :: (q_mid ++ [w_last]) := by
      rw [← h]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact (List.nodup_cons.mp hO'_nd).1 hmem
  have hwl_ne_q : w_last ≠ q := fun h ↦ by
    have hnd2 := (List.nodup_cons.mp (List.nodup_cons.mp hO'_nd).2).2
    rw [List.nodup_append] at hnd2
    exact hnd2.2.2 q hq w_last (List.mem_singleton_self _) h.symm
  -- Walk in G - {z, q} from w_first to w_last!
  have hS_enc : ({z, q} : Set V).encard < 3 := by
    calc ({z, q} : Set V).encard ≤ ({z} : Set V).encard + ({q} : Set V).encard :=
          Set.encard_union_le {z} {q}
      _ = 1 + 1 := by rw [Set.encard_singleton, Set.encard_singleton]
      _ < 3 := by decide
  have hpre : (G.induce ({z, q} : Set V)ᶜ).Preconnected :=
    (isVertexConnected_iff.mp h3).2 hS_enc
  have hwf_in : w_first ∈ ({z, q} : Set V)ᶜ := by simp [hwf_ne_z, hwf_ne_q]
  have hwl_in : w_last ∈ ({z, q} : Set V)ᶜ := by simp [hwl_ne_z, hwl_ne_q]
  obtain ⟨p⟩ := hpre ⟨w_first, hwf_in⟩ ⟨w_last, hwl_in⟩
  let g : ↥(({z, q} : Set V)ᶜ) → ℝ := fun u ↦ cross2D (D.ν q - D.ν z) (D.ν u.val - D.ν z)
  have hgw_first : g ⟨w_first, hwf_in⟩ < 0 := by
    have hpos := hO'_conv.2.2 iz iq
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [iz, iq] at this; omega)
      (by dsimp only [iz, iq]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hO1 : O'[(iz.val + 1) % O'.length]'(Nat.mod_lt _ (by omega)) = w_first := by
      have hmod : (iz.val + 1) % O'.length = 1 := by
        dsimp only [iz]; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]; rfl
    rw [hOz, hOq, hO1] at hpos
    dsimp only [g]
    rw [cross2D_skew]
    linarith
  have hgw_last : 0 < g ⟨w_last, hwl_in⟩ := by
    let ilast : Fin O'.length := ⟨q_mid.length + 2, by omega⟩
    have hOlast : O'[ilast.val] = w_last := by
      simp [O', ilast, List.getElem_append_right]
    have hOlast1 : O'[(ilast.val + 1) % O'.length]'(Nat.mod_lt _ (by omega)) = z := by
      have hmod : (ilast.val + 1) % O'.length = 0 := by
        dsimp only [ilast]; rw [show q_mid.length + 2 + 1 = O'.length by omega, Nat.mod_self]
      simp only [hmod]; rfl
    have hpos := hO'_conv.2.2 ilast iq
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [ilast, iq] at this; omega)
      (by
        dsimp only [ilast, iq]
        rw [show q_mid.length + 2 + 1 = O'.length by omega, Nat.mod_self]; omega)
    rw [hOlast, hOlast1, hOq] at hpos
    have hrew : cross2D (D.ν z - D.ν w_last) (D.ν q - D.ν w_last) =
        cross2D (D.ν q - D.ν z) (D.ν w_last - D.ν z) := by
      have hsub : D.ν q - D.ν w_last = (D.ν z - D.ν w_last) + (D.ν q - D.ν z) := by abel
      rw [hsub, cross2D_add_right, cross2D_self, zero_add,
        show D.ν z - D.ν w_last = -(D.ν w_last - D.ν z) by abel,
        cross2D_neg_left, cross2D_skew, neg_neg]
    dsimp only [g]; linarith
  obtain ⟨a, b, hab, hga, hgb⟩ := walk_exists_sign_change g p hgw_first hgw_last
  have habG : G.Adj a.val b.val := hab
  have ha_ne_z : a.val ≠ z := fun h ↦ a.property (Or.inl h)
  have ha_ne_q : a.val ≠ q := fun h ↦ a.property (Or.inr h)
  have hb_ne_z : b.val ≠ z := fun h ↦ b.property (Or.inl h)
  have hb_ne_q : b.val ≠ q := fun h ↦ b.property (Or.inr h)
  -- Find r ∈ segment ℝ (D.ν a.1) (D.ν b.1) on the chord line ℓ(ν z, ν q)
  have hex_r : ∃ r ∈ segment ℝ (D.ν a.val) (D.ν b.val),
      cross2D (D.ν q - D.ν z) (r - D.ν z) = 0 := by
    by_cases h0 : g b - g a = 0
    · refine ⟨D.ν a.val, left_mem_segment ℝ _ _, ?_⟩
      dsimp only [g] at hga hgb h0 ⊢; linarith
    · have hpos : 0 < g b - g a := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      let s1 : ℝ := g b / (g b - g a)
      let s2 : ℝ := (-g a) / (g b - g a)
      have hs1 : 0 ≤ s1 := div_nonneg hgb hpos.le
      have hs2 : 0 ≤ s2 := div_nonneg (by linarith) hpos.le
      have hs12 : s1 + s2 = 1 := by
        dsimp only [s1, s2]; field_simp [hpos.ne']; ring
      refine ⟨s1 • D.ν a.val + s2 • D.ν b.val, ⟨s1, s2, hs1, hs2, hs12, rfl⟩, ?_⟩
      have hsub : (s1 • D.ν a.val + s2 • D.ν b.val) - D.ν z =
          s1 • (D.ν a.val - D.ν z) + s2 • (D.ν b.val - D.ν z) := by
        have h1 : D.ν z = (s1 + s2) • D.ν z := by rw [hs12, one_smul]
        rw [add_smul] at h1
        calc s1 • D.ν a.val + s2 • D.ν b.val - D.ν z
            = s1 • D.ν a.val + s2 • D.ν b.val - (s1 • D.ν z + s2 • D.ν z) := by rw [← h1]
          _ = s1 • (D.ν a.val - D.ν z) + s2 • (D.ν b.val - D.ν z) := by simp only [smul_sub]; abel
      rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
      dsimp only [s1, s2, g]
      field_simp [hpos.ne']; ring
  obtain ⟨r, hr_seg, hr_line⟩ := hex_r
  have hr_cl : r ∈ polyClosed D.ν O' := by
    rw [hO'_cl]
    exact (convex_polyClosed D.ν D.outer).segment_subset
      (D.verts_in_outer a.val) (D.verts_in_outer b.val) hr_seg
  have hr_zq_seg : r ∈ segment ℝ (D.ν z) (D.ν q) := by
    have hseg := hO'_conv.mem_segment_of_mem_polyClosed_chord_line (a := iz) (b := iq)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [iz, iq] at this; omega)
      (by dsimp only [iz, iq]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by dsimp only [iz, iq]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      hr_cl (by rwa [hOz, hOq])
    rwa [hOz, hOq] at hseg
  have hr_ne_z : r ≠ D.ν z := by
    rintro rfl
    rcases hr_seg with ⟨s1, s2, hs1, hs2, hs12, hreq⟩
    by_cases hs10 : s1 = 0
    · have hs21 : s2 = 1 := by linarith
      rw [hs10, hs21, zero_smul, one_smul, zero_add] at hreq
      exact hb_ne_z (D.planar.injective_vertex hreq)
    · by_cases hs20 : s2 = 0
      · have hs11 : s1 = 1 := by linarith
        rw [hs11, hs20, one_smul, zero_smul, add_zero] at hreq
        exact ha_ne_z (D.planar.injective_vertex hreq)
      · exact D.planar.vertex_notMem_image_Ioo habG z (by
          rw [segment_image_Ioo_eq_openSegment]
          exact ⟨s1, s2, lt_of_le_of_ne hs1 (Ne.symm hs10),
            lt_of_le_of_ne hs2 (Ne.symm hs20), hs12, hreq⟩)
  have hr_ne_q : r ≠ D.ν q := by
    rintro rfl
    rcases hr_seg with ⟨s1, s2, hs1, hs2, hs12, hreq⟩
    by_cases hs10 : s1 = 0
    · have hs21 : s2 = 1 := by linarith
      rw [hs10, hs21, zero_smul, one_smul, zero_add] at hreq
      exact hb_ne_q (D.planar.injective_vertex hreq)
    · by_cases hs20 : s2 = 0
      · have hs11 : s1 = 1 := by linarith
        rw [hs11, hs20, one_smul, zero_smul, add_zero] at hreq
        exact ha_ne_q (D.planar.injective_vertex hreq)
      · exact D.planar.vertex_notMem_image_Ioo habG q (by
          rw [segment_image_Ioo_eq_openSegment]
          exact ⟨s1, s2, lt_of_le_of_ne hs1 (Ne.symm hs10),
            lt_of_le_of_ne hs2 (Ne.symm hs20), hs12, hreq⟩)
  have hr_open_zq : r ∈ openSegment ℝ (D.ν z) (D.ν q) := by
    rcases hr_zq_seg with ⟨s1, s2, hs1, hs2, hs12, hreq⟩
    refine ⟨s1, s2, lt_of_le_of_ne hs1 fun h0 ↦ hr_ne_q ?_,
      lt_of_le_of_ne hs2 fun h0 ↦ hr_ne_z ?_, hs12, hreq⟩
    · have hs21 : s2 = 1 := by linarith
      rw [← h0, hs21, zero_smul, one_smul, zero_add] at hreq; exact hreq.symm
    · have hs11 : s1 = 1 := by linarith
      rw [← h0, hs11, zero_smul, one_smul, add_zero] at hreq; exact hreq.symm
  have hr_ab_cases : r = D.ν a.val ∨ r = D.ν b.val ∨ r ∈ openSegment ℝ (D.ν a.val) (D.ν b.val) := by
    rcases hr_seg with ⟨s1, s2, hs1, hs2, hs12, hreq⟩
    by_cases hs10 : s1 = 0
    · have hs21 : s2 = 1 := by linarith
      rw [hs10, hs21, zero_smul, one_smul, zero_add] at hreq
      exact Or.inr (Or.inl hreq.symm)
    · by_cases hs20 : s2 = 0
      · have hs11 : s1 = 1 := by linarith
        rw [hs11, hs20, one_smul, zero_smul, add_zero] at hreq
        exact Or.inl hreq.symm
      · exact Or.inr (Or.inr ⟨s1, s2, lt_of_le_of_ne hs1 (Ne.symm hs10),
          lt_of_le_of_ne hs2 (Ne.symm hs20), hs12, hreq⟩)
  refine ⟨fun hzq ↦ ?_, fun {F} hF {k w₁ w₂ mid} hrot hqmid ↦ ?_⟩
  · rcases hr_ab_cases with rfl | rfl | hr_open_ab
    · exact D.planar.vertex_notMem_image_Ioo hzq a.val
        (by rw [segment_image_Ioo_eq_openSegment]; exact hr_open_zq)
    · exact D.planar.vertex_notMem_image_Ioo hzq b.val
        (by rw [segment_image_Ioo_eq_openSegment]; exact hr_open_zq)
    · have hne_e : s(a.val, b.val) ≠ s(z, q) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun h' ↦ ha_ne_z h'.1) (fun h' ↦ ha_ne_q h'.1)
      exact Set.disjoint_left.mp (D.planar.disjoint_image_Ioo habG hzq hne_e)
        (by rw [segment_image_Ioo_eq_openSegment]; exact hr_open_ab)
        (by rw [segment_image_Ioo_eq_openSegment]; exact hr_open_zq)
  · have hr_in_F : r ∈ polyOpen D.ν F :=
      openSegment_subset_polyOpen_of_mem_mid D hF hrot hqmid hr_open_zq
    rcases hr_ab_cases with rfl | rfl | hr_open_ab
    · exact (D.partition hdeg).2.2.1 F hF a.val hr_in_F
    · exact (D.partition hdeg).2.2.1 F hF b.val hr_in_F
    · exact Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg hF habG)
        hr_open_ab hr_in_F

end GeometricFanLemmas


end SimpleGraph
