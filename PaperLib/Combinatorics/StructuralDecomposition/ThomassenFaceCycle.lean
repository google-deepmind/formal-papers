module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph

/-!
# Interior and Outer Vertex-Star Face Cycles (Thomassen)

Constructs the cyclic fan of faces and surrounding simple cycle around every interior vertex
(`SimpleGraph.InteriorVertexFan`) and every outer vertex (`SimpleGraph.OuterVertexFan`) in a
convex straight-line planar drawing of a `3`-connected graph.

## Main declarations

* `SimpleGraph.InteriorVertexFan`, `SimpleGraph.exists_interior_vertex_fan`: cyclic face fan
  and surrounding simple cycle around an interior vertex `z ∉ D.outer`.
* `SimpleGraph.OuterVertexFan`, `SimpleGraph.exists_outer_vertex_fan`: cyclic face fan and
  surrounding simple cycle around an outer vertex `z ∈ D.outer`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function


section InteriorFan

variable {V : Type*}

/-- Cyclic fan of faces and surrounding simple cycle around an interior vertex `z ∉ D.outer`. -/
structure InteriorVertexFan {G : SimpleGraph V} (D : ConvexDrawing G) (z : V) where
  /-- Degree of `z` in `G`. -/
  d : ℕ
  hd : 3 ≤ d
  /-- Neighbors of `z` ordered counterclockwise by angle around `D.ν z`. -/
  w : Fin d → V
  w_inj : Injective w
  adj_z_iff : ∀ v : V, G.Adj z v ↔ ∃ i : Fin d, w i = v
  θ_strictMono : StrictMono (fun i : Fin d ↦ (D.ν (w i) - D.ν z).arg)
  /-- The `i`-th bounded face incident to `z`, lying between `w i` and `w (i + 1 mod d)`. -/
  face : Fin d → List V
  /-- Rotation index putting `z` at the head of `face i`. -/
  rot : Fin d → ℕ
  /-- Remaining vertices on `face i` strictly between `w i` and `w (i + 1 mod d)`. -/
  mid : Fin d → List V
  face_mem : ∀ i : Fin d, face i ∈ D.faces
  face_rot : ∀ i : Fin d,
    (face i).rotate (rot i) =
      z :: w i :: (mid i ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩])
  face_inj : Injective face
  mem_faces_z_iff : ∀ F ∈ D.faces, z ∈ F ↔ ∃ i : Fin d, F = face i
  /-- Simple cycle around `z` formed by concatenating the outer arcs of the incident faces. -/
  cycle : List V
  cycle_isCycle : G.IsCycleList cycle
  z_notMem_cycle : z ∉ cycle
  /-- Strictly increasing indices of the neighbors `w i` along `cycle`. -/
  idx : Fin d → Fin cycle.length
  idx_strictMono : StrictMono idx
  cycle_get_idx : ∀ i : Fin d, cycle[(idx i).val] = w i

/-- Existence of an `InteriorVertexFan` around every interior vertex `z ∉ D.outer` of a
`3`-connected graph with convex drawing `D`. -/
theorem exists_interior_vertex_fan [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (D : ConvexDrawing G) {z : V} (hz_not : z ∉ D.outer) :
    Nonempty (InteriorVertexFan D z) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, ∃ w : V, G.Adj v w := exists_adj_of_isVertexConnected_three h3
  let N : Finset V := Finset.univ.filter (G.Adj z)
  have hN_card : 3 ≤ N.card := by
    have h := three_le_degree_of_isVertexConnected_three h3 z
    have heq : (N : Set V) = G.neighborSet z := by ext v; simp [N]
    rwa [← heq, Set.ncard_coe_finset] at h
  let ang : V → ℝ := fun v ↦ (D.ν v - D.ν z).arg
  have hang_inj : Set.InjOn ang (N : Set V) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact arg_inj_on_neighbors D.planar hu hv huv
  let S : Finset ℝ := N.image ang
  have hS_card : S.card = N.card := Finset.card_image_of_injOn hang_inj
  let d : ℕ := S.card
  have hd : 3 ≤ d := by dsimp only [d]; omega
  let emb : Fin d ↪o ℝ := S.orderEmbOfFin rfl
  have hex_w : ∀ i : Fin d, ∃ v ∈ N, ang v = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl i)
  choose w hwN hwang using hex_w
  have hw_adj : ∀ i : Fin d, G.Adj z (w i) := fun i ↦ (Finset.mem_filter.mp (hwN i)).2
  have hw_mono : StrictMono (fun i : Fin d ↦ (D.ν (w i) - D.ν z).arg) := fun i j hij ↦ by
    change ang (w i) < ang (w j); rw [hwang i, hwang j]; exact emb.strictMono hij
  have hw_inj : Injective w := fun i j hij ↦ by
    have h1 : ang (w i) = ang (w j) := congrArg ang hij
    rw [hwang i, hwang j] at h1
    exact emb.injective h1
  have hadj_iff : ∀ v : V, G.Adj z v ↔ ∃ i : Fin d, w i = v := by
    intro v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hang_mem : ang v ∈ S := Finset.mem_image_of_mem ang hvN
      obtain ⟨i, hi⟩ : ∃ i : Fin d, emb i = ang v := by
        have hmem : ang v ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hang_mem
        exact hmem
      exact ⟨i, hang_inj (hwN i) hvN ((hwang i).trans hi)⟩
    · rintro ⟨i, rfl⟩; exact hw_adj i
  have hno_outer : ∀ v : V, ¬ hasDirEdge D.outer z v ∧ ¬ hasDirEdge D.outer v z := by
    intro v
    refine ⟨fun ⟨i, hi, h1, _⟩ ↦ hz_not (h1 ▸ List.getElem_mem hi),
      fun ⟨i, hi, _, h2⟩ ↦ hz_not (h2 ▸ List.getElem_mem _)⟩
  -- For each i : Fin d, extract the unique face with directed edge z → w i
  have hex_face : ∀ i : Fin d, ∃ (F : List V) (k : ℕ) (mid : List V),
      F ∈ D.faces ∧
      F.rotate k = z :: w i :: (mid ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩]) := by
    intro i
    obtain ⟨⟨F, ⟨hF, hdir⟩, _⟩, _⟩ :=
      D.inc_inner z (w i) (hw_adj i) (hno_outer (w i)).1 (hno_outer (w i)).2
    obtain ⟨k, mid, u, hrot⟩ := rotate_to_head_dirEdge (D.faces_cycle F hF).1 hdir
    have hzu : G.Adj z u :=
      (((isCycleList_rotate_iff k).mpr (D.faces_cycle F hF)).adj_of_hasDirEdge
        (by rw [hrot]; exact hasDirEdge_last_head z (w i) u mid)).symm
    obtain ⟨j, rfl⟩ := (hadj_iff u).mp hzu
    let i' : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hj_eq : j = i' := by
      have hF'_conv : IsStrictConvexPoly D.ν (z :: w i :: (mid ++ [w j])) := by
        rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr (D.faces_convex F hF)
      have hlen : (z :: w i :: (mid ++ [w j])).length = mid.length + 3 := by simp
      have hji : j ≠ i := fun h ↦ by
        subst h
        have hnd1 := (List.nodup_cons.mp hF'_conv.2.1).2
        exact (List.nodup_cons.mp hnd1).1 (List.mem_append_right _ (List.mem_singleton_self _))
      have hcr_ij : 0 < cross2D (D.ν (w i) - D.ν z) (D.ν (w j) - D.ν z) := by
        have hpos := hF'_conv.2.2 ⟨0, by omega⟩ ⟨mid.length + 2, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have hmod1 : (0 + 1) % (z :: w i :: (mid ++ [w j])).length = 1 :=
          Nat.mod_eq_of_lt (by omega)
        have he1 : (z :: w i :: (mid ++ [w j]))[(0 + 1) % (z :: w i :: (mid ++ [w j])).length]'(
            Nat.mod_lt _ (by omega)) = w i := by
          simp only [hmod1]; rfl
        have he2 : (z :: w i :: (mid ++ [w j]))[mid.length + 2]'(by omega) = w j := by
          simp [List.getElem_append_right]
        simpa only [List.getElem_cons_zero, he1, he2] using hpos
      have hne_i : D.ν (w i) - D.ν z ≠ 0 :=
        sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_adj i).ne.symm)
      have hne_j : D.ν (w j) - D.ν z ≠ 0 :=
        sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_adj j).ne.symm)
      have hne_i' : D.ν (w i') - D.ν z ≠ 0 :=
        sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_adj i').ne.symm)
      have hgap_ij_lt : cyclicGap (ang (w i)) (ang (w j)) < Real.pi :=
        (sin_pos_iff_cyclicGap_lt_pi (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          (fun h ↦ hji (hw_mono.injective h.symm))).mp
          ((cross2D_pos_iff_sin_pos hne_i hne_j).mp hcr_ij)
      by_contra hj_ne
      have hi'_ne_i : i' ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [i'] at hv
        by_cases hlt : i.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = d by omega, Nat.mod_self] at hv; omega
      have hgap_lt : cyclicGap (ang (w i)) (ang (w i')) < cyclicGap (ang (w i)) (ang (w j)) := by
        by_cases hlt : i.val + 1 < d
        · have hi'_eq : i'.val = i.val + 1 := Nat.mod_eq_of_lt hlt
          have h1 : ang (w i) < ang (w i') := hw_mono (show i < i' by change i.val < i'.val; omega)
          by_cases hij : i < j
          · have h2 : ang (w i') < ang (w j) :=
              hw_mono (show i' < j by
                change i'.val < j.val
                have : i'.val ≠ j.val := fun h ↦ hj_ne (Fin.ext h.symm)
                have : i.val < j.val := hij; omega)
            have h3 : ang (w i) < ang (w j) := lt_trans h1 h2
            rw [cyclicGap_of_lt h1, cyclicGap_of_lt h3]; linarith
          · have hji_lt : j < i := lt_of_le_of_ne (not_lt.mp hij) hji
            have h2 : ang (w j) < ang (w i) := hw_mono hji_lt
            rw [cyclicGap_of_lt h1, cyclicGap_of_le h2.le]
            linarith [Complex.neg_pi_lt_arg (D.ν (w j) - D.ν z),
              Complex.arg_le_pi (D.ν (w i') - D.ν z)]
        · have hi_eq : i.val + 1 = d := by omega
          have hi'_eq : i'.val = 0 := by dsimp only [i']; rw [hi_eq, Nat.mod_self]
          have h1 : ang (w i') < ang (w i) := hw_mono (show i' < i by change i'.val < i.val; omega)
          have h2 : ang (w j) < ang (w i) :=
            hw_mono (show j < i by
              change j.val < i.val
              have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega)
          have h3 : ang (w i') < ang (w j) :=
            hw_mono (show i' < j by
              change i'.val < j.val
              have : j.val ≠ 0 := fun h ↦ hj_ne (Fin.ext (by omega)); omega)
          rw [cyclicGap_of_le h1.le, cyclicGap_of_le h2.le]
          linarith
      have hadd := cyclicGap_add (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        (fun h ↦ hi'_ne_i (hw_mono.injective h.symm))
        (fun h ↦ hj_ne (hw_mono.injective h.symm))
        (fun h ↦ hji (hw_mono.injective h.symm)) hgap_lt
      have hpos1 : 0 < cyclicGap (ang (w i)) (ang (w i')) :=
        (cyclicGap_pos_and_lt_two_pi (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          (fun h ↦ hi'_ne_i (hw_mono.injective h.symm))).1
      have hcr1 : 0 < cross2D (D.ν (w i) - D.ν z) (D.ν (w i') - D.ν z) :=
        (cross2D_pos_iff_sin_pos hne_i hne_i').mpr
          ((sin_pos_iff_cyclicGap_lt_pi (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
            (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
            (fun h ↦ hi'_ne_i (hw_mono.injective h.symm))).mpr (lt_trans hgap_lt hgap_ij_lt))
      have hcr2 : 0 < cross2D (D.ν (w i') - D.ν z) (D.ν (w j) - D.ν z) :=
        (cross2D_pos_iff_sin_pos hne_i' hne_j).mpr
          ((sin_pos_iff_cyclicGap_lt_pi (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
            (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
            (fun h ↦ hj_ne (hw_mono.injective h.symm))).mpr (by linarith))
      exact no_neighbor_in_face_cone D hdeg hF hrot (hw_adj i') hcr1 hcr2
    exact ⟨F, k, mid, hF, by rwa [hj_eq] at hrot⟩
  choose face rot mid hface_mem hface_rot using hex_face
  have hface_dir : ∀ i : Fin d, hasDirEdge (face i) z (w i) := fun i ↦
    (hasDirEdge_rotate (rot i) z (w i)).mp
      (by rw [hface_rot i]; exact hasDirEdge_head_succ _ _ _ _)
  have hface_inj : Injective face := fun i j hij ↦ by
    have hdir1 := hface_dir i
    have hdir2 := hij ▸ hface_dir j
    exact hw_inj (hasDirEdge_unique_succ (D.faces_cycle (face i) (hface_mem i)).2.1 hdir1 hdir2)
  have hmem_z : ∀ F ∈ D.faces, z ∈ F ↔ ∃ i : Fin d, F = face i := by
    intro F hF
    refine ⟨fun hzF ↦ ?_, ?_⟩
    · obtain ⟨k, a, rest, b, hrot⟩ := rotate_to_head_mem (D.faces_cycle F hF).1 hzF
      have hdir : hasDirEdge F z a :=
        (hasDirEdge_rotate k z a).mp (by rw [hrot]; exact hasDirEdge_head_succ _ _ _ _)
      have hza : G.Adj z a := (D.faces_cycle F hF).adj_of_hasDirEdge hdir
      obtain ⟨i, rfl⟩ := (hadj_iff a).mp hza
      obtain ⟨⟨_, _, huniq⟩, _⟩ :=
        D.inc_inner z (w i) (hw_adj i) (hno_outer (w i)).1 (hno_outer (w i)).2
      exact ⟨i, (huniq F ⟨hF, hdir⟩).trans (huniq (face i) ⟨hface_mem i, hface_dir i⟩).symm⟩
    · rintro ⟨i, rfl⟩
      rw [← List.mem_rotate (n := rot i), hface_rot i]
      exact List.mem_cons_self
  let blocks : Fin d → List V := fun i ↦ w i :: mid i
  let cycle : List V := (List.ofFn blocks).flatten
  have hblock_nd : ∀ i : Fin d, (blocks i).Nodup := fun i ↦ by
    have hnd : ((face i).rotate (rot i)).Nodup :=
      List.nodup_rotate.mpr (D.faces_cycle (face i) (hface_mem i)).2.1
    rw [hface_rot i] at hnd
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hnd2 := List.nodup_cons.mp hnd1
    exact List.nodup_cons.mpr ⟨fun hm ↦ hnd2.1 (List.mem_append_left _ hm),
      (List.nodup_append.mp hnd2.2).1⟩
  have hblock_disj : ∀ i j : Fin d, i ≠ j → List.Disjoint (blocks i) (blocks j) := fun i j hij ↦
    tail_disjoint_of_ne_face D hdeg (hface_mem i) (hface_mem j) (hface_inj.ne hij)
      (hface_rot i) (hface_rot j) (hw_inj.ne hij)
  have hcycle_isCycle : G.IsCycleList cycle := by
    refine isCycleList_flatten_ofFn hd blocks (fun i ↦ by simp [blocks]) hblock_nd hblock_disj
      (fun i r hr ↦ ?_) (fun i ↦ ?_)
    · have hF' := (isCycleList_rotate_iff (rot i)).mpr (D.faces_cycle (face i) (hface_mem i))
      rw [hface_rot i] at hF'
      have hlen' : (z :: w i :: (mid i ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩])).length =
          (mid i).length + 3 := by simp
      have hblk_len : (blocks i).length = (mid i).length + 1 := by simp [blocks]
      have hadj := hF'.2.2 ⟨r + 1, by omega⟩
      have hmod : (r + 1 + 1) % (z :: w i :: (mid i ++
          [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩])).length = r + 2 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hmod] at hadj
      cases r with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj
        have h0 : 0 < (mid i).length := by omega
        simp only [List.getElem_append_left h0] at hadj
        simpa [blocks] using hadj
      | succ r' =>
        simp only [List.getElem_cons_succ] at hadj
        have hr'1 : r' < (mid i).length := by omega
        have hr'2 : r' + 1 < (mid i).length := by omega
        simp only [List.getElem_append_left hr'1, List.getElem_append_left hr'2] at hadj
        simpa [blocks] using hadj
    · have hF' := (isCycleList_rotate_iff (rot i)).mpr (D.faces_cycle (face i) (hface_mem i))
      rw [hface_rot i] at hF'
      have hlen' : (z :: w i :: (mid i ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩])).length =
          (mid i).length + 3 := by simp
      have hblk_len : (blocks i).length = (mid i).length + 1 := by simp [blocks]
      have hadj := hF'.2.2 ⟨(mid i).length + 1, by omega⟩
      have hmod : ((mid i).length + 1 + 1) % (z :: w i :: (mid i ++
          [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩])).length = (mid i).length + 2 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hmod] at hadj
      have hrhs : (z :: w i :: (mid i ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩]))[
          (mid i).length + 2]'(by omega) = w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
        simp [List.getElem_append_right]
      rw [hrhs] at hadj
      cases hmid : mid i with
      | nil =>
        simp only [hmid, List.length_nil, zero_add, List.getElem_cons_succ,
          List.getElem_cons_zero] at hadj
        simpa [blocks, hmid] using hadj
      | cons a rest =>
        simp only [hmid, List.length_cons] at hadj ⊢
        simp only [List.getElem_cons_succ] at hadj
        have hlt : rest.length < (a :: rest).length := by simp
        simp only [List.getElem_append_left hlt] at hadj
        simpa [blocks, hmid] using hadj
  have hz_not_cycle : z ∉ cycle := by
    intro hz
    rw [List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨i, rfl⟩
    have hnd : ((face i).rotate (rot i)).Nodup :=
      List.nodup_rotate.mpr (D.faces_cycle (face i) (hface_mem i)).2.1
    rw [hface_rot i] at hnd
    have hz_in : z ∈ w i :: (mid i ++ [w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩]) := by
      rcases List.mem_cons.mp hzl with hzw | hm
      · exact List.mem_cons.mpr (Or.inl hzw)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
    exact (List.nodup_cons.mp hnd).1 hz_in
  have hidx_get : ∀ i : Fin d, ∃ hlt : blockOffset blocks i.val < cycle.length,
      cycle[blockOffset blocks i.val]'hlt = w i := fun i ↦ by
    obtain ⟨hlt, hget⟩ := getElem_flatten_ofFn blocks i (r := 0) (by simp [blocks])
    exact ⟨hlt, by simpa [blocks] using hget⟩
  let idx : Fin d → Fin cycle.length := fun i ↦ ⟨blockOffset blocks i.val, (hidx_get i).1⟩
  exact ⟨{
    d := d
    hd := hd
    w := w
    w_inj := hw_inj
    adj_z_iff := hadj_iff
    θ_strictMono := hw_mono
    face := face
    rot := rot
    mid := mid
    face_mem := hface_mem
    face_rot := hface_rot
    face_inj := hface_inj
    mem_faces_z_iff := hmem_z
    cycle := cycle
    cycle_isCycle := hcycle_isCycle
    z_notMem_cycle := hz_not_cycle
    idx := idx
    idx_strictMono := fun i j hij ↦
      blockOffset_strictMono (fun k ↦ by simp [blocks]) hij
    cycle_get_idx := fun i ↦ (hidx_get i).2 }⟩

end InteriorFan

/-! ### 5. Cyclic Face Fan Around an Outer Vertex -/

section OuterFan

variable {V : Type*}

/-- Cyclic fan of faces and surrounding simple cycle around an outer vertex `z ∈ D.outer`. -/
structure OuterVertexFan {G : SimpleGraph V} (D : ConvexDrawing G) (z : V) where
  /-- Degree of `z` in `G`. -/
  d : ℕ
  hd : 3 ≤ d
  /-- Neighbors of `z` ordered counterclockwise from `w 0` to `w (d - 1)` inside the outer wedge. -/
  w : Fin d → V
  w_inj : Injective w
  adj_z_iff : ∀ v : V, G.Adj z v ↔ ∃ i : Fin d, w i = v
  /-- Rotation index putting `z` at the head of `D.outer`. -/
  outerRot : ℕ
  /-- Outer-boundary vertices strictly between `w 0` and `w (d - 1)` along `D.outer`. -/
  qMid : List V
  outer_eq : D.outer.rotate outerRot =
    z :: w ⟨0, by omega⟩ :: (qMid ++ [w ⟨d - 1, by omega⟩])
  φ_strictMono : StrictMono
    (fun i : Fin d ↦ ((D.ν (w i) - D.ν z) / (D.ν (w ⟨0, by omega⟩) - D.ν z)).arg)
  φ_zero : ((D.ν (w ⟨0, by omega⟩) - D.ν z) / (D.ν (w ⟨0, by omega⟩) - D.ν z)).arg = 0
  φ_last_lt_pi :
    ((D.ν (w ⟨d - 1, by omega⟩) - D.ν z) / (D.ν (w ⟨0, by omega⟩) - D.ν z)).arg < Real.pi
  /-- The `d - 1` bounded faces incident to `z`, ordered counterclockwise. -/
  face : Fin (d - 1) → List V
  /-- Rotation index putting `z` at the head of `face i`. -/
  rot : Fin (d - 1) → ℕ
  /-- Remaining vertices on `face i` strictly between `w i` and `w (i + 1)`. -/
  mid : Fin (d - 1) → List V
  face_mem : ∀ i : Fin (d - 1), face i ∈ D.faces
  face_rot : ∀ i : Fin (d - 1),
    (face i).rotate (rot i) =
      z :: w ⟨i.val, by omega⟩ :: (mid i ++ [w ⟨i.val + 1, by omega⟩])
  face_inj : Injective face
  mem_faces_z_iff : ∀ F ∈ D.faces, z ∈ F ↔ ∃ i : Fin (d - 1), F = face i
  /-- Simple cycle surrounding `z` combining the incident face arcs and reversed outer arc. -/
  cycle : List V
  cycle_isCycle : G.IsCycleList cycle
  z_notMem_cycle : z ∉ cycle
  /-- Strictly increasing indices of the neighbors `w i` along `cycle`. -/
  idx : Fin d → Fin cycle.length
  idx_strictMono : StrictMono idx
  cycle_get_idx : ∀ i : Fin d, cycle[(idx i).val] = w i

/-- Existence of an `OuterVertexFan` around every outer vertex `z ∈ D.outer` of a `3`-connected
graph with convex drawing `D`. -/
theorem exists_outer_vertex_fan [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (D : ConvexDrawing G) {z : V} (hz_mem : z ∈ D.outer) :
    Nonempty (OuterVertexFan D z) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, ∃ w : V, G.Adj v w := exists_adj_of_isVertexConnected_three h3
  obtain ⟨k_out, w_first, q_mid, w_last, hout⟩ :=
    rotate_to_head_mem D.outer_cycle.1 hz_mem
  have hO'_conv : IsStrictConvexPoly D.ν (z :: w_first :: (q_mid ++ [w_last])) := by
    rw [← hout]; exact (isStrictConvexPoly_rotate_iff k_out).mpr D.outer_convex
  have hO'_cyc : G.IsCycleList (z :: w_first :: (q_mid ++ [w_last])) := by
    rw [← hout]; exact (isCycleList_rotate_iff k_out).mpr D.outer_cycle
  have hO'_cl : polyClosed D.ν (z :: w_first :: (q_mid ++ [w_last])) = polyClosed D.ν D.outer := by
    rw [← hout]; exact polyClosed_rotate k_out
  have hdir_first : hasDirEdge D.outer z w_first :=
    (hasDirEdge_rotate k_out z w_first).mp (by rw [hout]; exact hasDirEdge_head_succ _ _ _ _)
  have hdir_last : hasDirEdge D.outer w_last z :=
    (hasDirEdge_rotate k_out w_last z).mp (by rw [hout]; exact hasDirEdge_last_head _ _ _ _)
  have hzw_first : G.Adj z w_first := D.outer_cycle.adj_of_hasDirEdge hdir_first
  have hzw_last : G.Adj z w_last := (D.outer_cycle.adj_of_hasDirEdge hdir_last).symm
  have hfl_ne : w_first ≠ w_last := fun h ↦ by
    have hnd1 := (List.nodup_cons.mp hO'_conv.2.1).2
    exact (List.nodup_cons.mp hnd1).1 (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
  let e₀ : ℂ := D.ν w_first - D.ν z
  have he₀ : e₀ ≠ 0 := sub_ne_zero.mpr (D.planar.injective_vertex.ne hzw_first.ne.symm)
  let φ : V → ℝ := fun v ↦ ((D.ν v - D.ν z) / e₀).arg
  have hφ_first : φ w_first = 0 := by dsimp only [φ, e₀]; rw [div_self he₀, Complex.arg_one]
  have hcr_fl : 0 < cross2D e₀ (D.ν w_last - D.ν z) := by
    have hlen : (z :: w_first :: (q_mid ++ [w_last])).length = q_mid.length + 3 := by simp
    have hpos := hO'_conv.2.2 ⟨0, by omega⟩ ⟨q_mid.length + 2, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hmod1 : (0 + 1) % (z :: w_first :: (q_mid ++ [w_last])).length = 1 :=
      Nat.mod_eq_of_lt (by omega)
    have h1 : (z :: w_first :: (q_mid ++ [w_last]))[(0 + 1) %
        (z :: w_first :: (q_mid ++ [w_last])).length]'(Nat.mod_lt _ (by omega)) = w_first := by
      simp only [hmod1]; rfl
    have h2 : (z :: w_first :: (q_mid ++ [w_last]))[q_mid.length + 2]'(by omega) = w_last := by
      simp [List.getElem_append_right]
    simpa only [List.getElem_cons_zero, h1, h2] using hpos
  have hcr_im : ∀ v : V, cross2D e₀ (D.ν v - D.ν z) =
      (e₀.re ^ 2 + e₀.im ^ 2) * ((D.ν v - D.ν z) / e₀).im := by
    intro v
    rw [cross2D_div_scale he₀ e₀ (D.ν v - D.ν z), div_self he₀]
    congr 1; simp [cross2D_def]
  have hβ_bounds : 0 < φ w_last ∧ φ w_last < Real.pi := by
    apply arg_pos_and_lt_pi_of_im_pos
    have h1 := hcr_im w_last
    rw [h1] at hcr_fl
    exact pos_of_mul_pos_right hcr_fl (re_sq_add_im_sq_pos he₀).le
  have hφ_in_bounds : ∀ v : V, G.Adj z v → v ≠ w_first → v ≠ w_last →
      0 < φ v ∧ φ v < φ w_last := by
    intro v hzv hvf hvl
    have hv_cl : D.ν v ∈ polyClosed D.ν (z :: w_first :: (q_mid ++ [w_last])) := by
      rw [hO'_cl]; exact D.verts_in_outer v
    have hlen : (z :: w_first :: (q_mid ++ [w_last])).length = q_mid.length + 3 := by simp
    have hge1 : 0 ≤ cross2D e₀ (D.ν v - D.ν z) := by
      have h0 := hv_cl ⟨0, by omega⟩
      have hmod1 : (0 + 1) % (z :: w_first :: (q_mid ++ [w_last])).length = 1 :=
        Nat.mod_eq_of_lt (by omega)
      have h1 : (z :: w_first :: (q_mid ++ [w_last]))[(0 + 1) %
          (z :: w_first :: (q_mid ++ [w_last])).length]'(Nat.mod_lt _ (by omega)) = w_first := by
        simp only [hmod1]; rfl
      simpa only [List.getElem_cons_zero, h1] using h0
    have hge2 : 0 ≤ cross2D (D.ν v - D.ν z) (D.ν w_last - D.ν z) := by
      have hl := hv_cl ⟨q_mid.length + 2, by omega⟩
      have h1 : (z :: w_first :: (q_mid ++ [w_last]))[q_mid.length + 2]'(by omega) = w_last := by
        simp [List.getElem_append_right]
      have hmod0 : (q_mid.length + 2 + 1) % (z :: w_first :: (q_mid ++ [w_last])).length = 0 := by
        rw [show q_mid.length + 2 + 1 = (z :: w_first :: (q_mid ++ [w_last])).length by omega,
          Nat.mod_self]
      have h2 : (z :: w_first :: (q_mid ++ [w_last]))[(q_mid.length + 2 + 1) %
          (z :: w_first :: (q_mid ++ [w_last])).length]'(Nat.mod_lt _ (by omega)) = z := by
        simp only [hmod0]; rfl
      rw [h1, h2] at hl
      have hrew : cross2D (D.ν z - D.ν w_last) (D.ν v - D.ν w_last) =
          cross2D (D.ν v - D.ν z) (D.ν w_last - D.ν z) := by
        have hsub : D.ν v - D.ν w_last = (D.ν z - D.ν w_last) + (D.ν v - D.ν z) := by abel
        rw [hsub, cross2D_add_right, cross2D_self, zero_add,
          show D.ν z - D.ν w_last = -(D.ν w_last - D.ν z) by abel,
          cross2D_neg_left, cross2D_skew, neg_neg]
      linarith
    have hgt1 : 0 < cross2D e₀ (D.ν v - D.ν z) := by
      refine lt_of_le_of_ne hge1 (Ne.symm fun h0 ↦ ?_)
      obtain ⟨c, hc⟩ := (cross2D_eq_zero_iff_exists_smul he₀).mp h0
      have hc0 : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_smul] at hc
        exact sub_ne_zero.mpr (D.planar.injective_vertex.ne hzv.ne.symm) hc
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · rw [hc, cross2D_smul_left] at hge2
        have : c * cross2D e₀ (D.ν w_last - D.ν z) < 0 := mul_neg_of_neg_of_pos hneg hcr_fl
        linarith
      · have harg_eq : (D.ν v - D.ν z).arg = e₀.arg := by
          rw [hc, Complex.real_smul, Complex.arg_ofReal_mul hpos]
        exact hvf (arg_inj_on_neighbors D.planar hzv hzw_first harg_eq)
    have hgt2 : 0 < cross2D (D.ν v - D.ν z) (D.ν w_last - D.ν z) := by
      refine lt_of_le_of_ne hge2 (Ne.symm fun h0 ↦ ?_)
      have hwl0 : D.ν w_last - D.ν z ≠ 0 :=
        sub_ne_zero.mpr (D.planar.injective_vertex.ne hzw_last.ne.symm)
      have h0' : cross2D (D.ν w_last - D.ν z) (D.ν v - D.ν z) = 0 := by
        rw [cross2D_skew, h0, neg_zero]
      obtain ⟨c, hc⟩ := (cross2D_eq_zero_iff_exists_smul hwl0).mp h0'
      have hc0 : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_smul] at hc
        exact sub_ne_zero.mpr (D.planar.injective_vertex.ne hzv.ne.symm) hc
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · rw [hc, cross2D_smul_right] at hgt1
        have : c * cross2D e₀ (D.ν w_last - D.ν z) < 0 := mul_neg_of_neg_of_pos hneg hcr_fl
        linarith
      · have harg_eq : (D.ν v - D.ν z).arg = (D.ν w_last - D.ν z).arg := by
          rw [hc, Complex.real_smul, Complex.arg_ofReal_mul hpos]
        exact hvl (arg_inj_on_neighbors D.planar hzv hzw_last harg_eq)
    have hφv : 0 < φ v ∧ φ v < Real.pi := by
      apply arg_pos_and_lt_pi_of_im_pos
      rw [hcr_im v] at hgt1
      exact pos_of_mul_pos_right hgt1 (re_sq_add_im_sq_pos he₀).le
    have hcr_div : 0 < cross2D ((D.ν v - D.ν z) / e₀) ((D.ν w_last - D.ν z) / e₀) := by
      rw [cross2D_div_scale he₀] at hgt2
      exact pos_of_mul_pos_right hgt2 (re_sq_add_im_sq_pos he₀).le
    have hsin : 0 < Real.sin (φ w_last - φ v) :=
      (cross2D_pos_iff_sin_pos
        (div_ne_zero (sub_ne_zero.mpr (D.planar.injective_vertex.ne hzv.ne.symm)) he₀)
        (div_ne_zero (sub_ne_zero.mpr (D.planar.injective_vertex.ne hzw_last.ne.symm)) he₀)).mp
        hcr_div
    refine ⟨hφv.1, ?_⟩
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, sub_self, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
    · have hp : 0 < Real.sin (φ v - φ w_last) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφv.2, hβ_bounds.1])
      rw [show φ v - φ w_last = -(φ w_last - φ v) by ring, Real.sin_neg] at hp
      linarith
  -- Sort N_G(z) by φ!
  let N : Finset V := Finset.univ.filter (G.Adj z)
  have hN_card : 3 ≤ N.card := by
    have h := three_le_degree_of_isVertexConnected_three h3 z
    have heq : (N : Set V) = G.neighborSet z := by ext v; simp [N]
    rwa [← heq, Set.ncard_coe_finset] at h
  have hφ_inj : Set.InjOn φ (N : Set V) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact rel_arg_inj_on_neighbors D.planar he₀ hu hv huv
  let S : Finset ℝ := N.image φ
  have hS_card : S.card = N.card := Finset.card_image_of_injOn hφ_inj
  let d : ℕ := S.card
  have hd : 3 ≤ d := by dsimp only [d]; omega
  let emb : Fin d ↪o ℝ := S.orderEmbOfFin rfl
  have hex_w : ∀ i : Fin d, ∃ v ∈ N, φ v = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl i)
  choose w hwN hwφ using hex_w
  have hw_adj : ∀ i : Fin d, G.Adj z (w i) := fun i ↦ (Finset.mem_filter.mp (hwN i)).2
  have hw_mono : StrictMono (fun i : Fin d ↦ φ (w i)) := fun i j hij ↦ by
    dsimp only; rw [hwφ i, hwφ j]; exact emb.strictMono hij
  have hw_inj : Injective w := fun i j hij ↦ by
    have h1 : φ (w i) = φ (w j) := congrArg φ hij
    rw [hwφ i, hwφ j] at h1
    exact emb.injective h1
  have hadj_iff : ∀ v : V, G.Adj z v ↔ ∃ i : Fin d, w i = v := by
    intro v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin d, emb i = φ v := by
        have hmem : φ v ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem φ hvN
        exact hmem
      exact ⟨i, hφ_inj (hwN i) hvN ((hwφ i).trans hi)⟩
    · rintro ⟨i, rfl⟩; exact hw_adj i
  have hw0_eq : w ⟨0, by omega⟩ = w_first := by
    obtain ⟨i₀, hi₀⟩ := (hadj_iff w_first).mp hzw_first
    by_cases h0 : i₀ = ⟨0, by omega⟩
    · rwa [← h0]
    · exfalso
      have hlt : (⟨0, by omega⟩ : Fin d) < i₀ :=
        lt_of_le_of_ne (show (⟨0, by omega⟩ : Fin d) ≤ i₀ from Nat.zero_le _) (Ne.symm h0)
      have hφ_lt : φ (w ⟨0, by omega⟩) < 0 := by
        have := hw_mono hlt; dsimp only at this; rwa [hi₀, hφ_first] at this
      have hne_f : w ⟨0, by omega⟩ ≠ w_first := fun h ↦ h0 (hw_inj (hi₀.trans h.symm))
      by_cases hne_l : w ⟨0, by omega⟩ = w_last
      · rw [hne_l] at hφ_lt; linarith [hβ_bounds.1]
      · linarith [(hφ_in_bounds _ (hw_adj _) hne_f hne_l).1]
  have hwlast_eq : w ⟨d - 1, by omega⟩ = w_last := by
    obtain ⟨i₁, hi₁⟩ := (hadj_iff w_last).mp hzw_last
    by_cases hl : i₁ = ⟨d - 1, by omega⟩
    · rwa [← hl]
    · exfalso
      have hlt : i₁ < ⟨d - 1, by omega⟩ :=
        lt_of_le_of_ne (show i₁.val ≤ d - 1 by omega) hl
      have hφ_gt : φ w_last < φ (w ⟨d - 1, by omega⟩) := by
        have := hw_mono hlt; dsimp only at this; rwa [hi₁] at this
      have hne_l : w ⟨d - 1, by omega⟩ ≠ w_last := fun h ↦ hl (hw_inj (hi₁.trans h.symm))
      by_cases hne_f : w ⟨d - 1, by omega⟩ = w_first
      · rw [hne_f, hφ_first] at hφ_gt; linarith [hβ_bounds.1]
      · linarith [(hφ_in_bounds _ (hw_adj _) hne_f hne_l).2]
  have hφ_range : ∀ i : Fin d, 0 ≤ φ (w i) ∧ φ (w i) < Real.pi := fun i ↦ by
    have hge : φ (w ⟨0, by omega⟩) ≤ φ (w i) :=
      hw_mono.monotone (show (⟨0, by omega⟩ : Fin d) ≤ i from Nat.zero_le _)
    have hle : φ (w i) ≤ φ (w ⟨d - 1, by omega⟩) := hw_mono.monotone (show i.val ≤ d - 1 by omega)
    rw [hw0_eq, hφ_first] at hge
    rw [hwlast_eq] at hle
    exact ⟨hge, lt_of_le_of_lt hle hβ_bounds.2⟩
  -- For each i : Fin (d - 1), extract the unique face with directed edge z → w i
  have hface_unique_dir : ∀ i : Fin (d - 1),
      ∃! F, F ∈ D.faces ∧ hasDirEdge F z (w ⟨i.val, by omega⟩) := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have hweq : w ⟨i.val, by omega⟩ = w_first := by
        simpa only [hi0] using hw0_eq
      rw [hweq]
      exact (D.inc_outer z w_first hdir_first).1
    · have hne_f : w ⟨i.val, by omega⟩ ≠ w_first := fun h ↦ by
        have h' : w ⟨i.val, by omega⟩ = w ⟨0, by omega⟩ := h.trans hw0_eq.symm
        have := congrArg Fin.val (hw_inj h'); dsimp at this; exact hi0 this
      have hne_l : w ⟨i.val, by omega⟩ ≠ w_last := fun h ↦ by
        have h' : w ⟨i.val, by omega⟩ = w ⟨d - 1, by omega⟩ := h.trans hwlast_eq.symm
        have := congrArg Fin.val (hw_inj h'); dsimp at this; omega
      have hno1 : ¬ hasDirEdge D.outer z (w ⟨i.val, by omega⟩) := fun h ↦
        hne_f (hasDirEdge_unique_succ D.outer_cycle.2.1 h hdir_first)
      have hno2 : ¬ hasDirEdge D.outer (w ⟨i.val, by omega⟩) z := fun h ↦
        hne_l (hasDirEdge_unique_pred D.outer_cycle.2.1 h hdir_last)
      exact (D.inc_inner z (w ⟨i.val, by omega⟩) (hw_adj _) hno1 hno2).1
  have hex_face : ∀ i : Fin (d - 1), ∃ (F : List V) (k : ℕ) (mid : List V),
      F ∈ D.faces ∧
      F.rotate k = z :: w ⟨i.val, by omega⟩ :: (mid ++ [w ⟨i.val + 1, by omega⟩]) := by
    intro i
    obtain ⟨F, ⟨hF, hdir⟩, _⟩ := hface_unique_dir i
    obtain ⟨k, mid, u, hrot⟩ := rotate_to_head_dirEdge (D.faces_cycle F hF).1 hdir
    have hzu : G.Adj z u :=
      (((isCycleList_rotate_iff k).mpr (D.faces_cycle F hF)).adj_of_hasDirEdge
        (by rw [hrot]; exact hasDirEdge_last_head z _ u mid)).symm
    obtain ⟨j, rfl⟩ := (hadj_iff u).mp hzu
    have hF'_conv : IsStrictConvexPoly D.ν (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j])) := by
      rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr (D.faces_convex F hF)
    have hlen : (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j])).length = mid.length + 3 := by simp
    have hcr_ij : 0 < cross2D (D.ν (w ⟨i.val, by omega⟩) - D.ν z) (D.ν (w j) - D.ν z) := by
      have hpos := hF'_conv.2.2 ⟨0, by omega⟩ ⟨mid.length + 2, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hmod1 : (0 + 1) % (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j])).length = 1 :=
        Nat.mod_eq_of_lt (by omega)
      have he1 : (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j]))[(0 + 1) %
          (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j])).length]'(Nat.mod_lt _ (by omega)) =
          w ⟨i.val, by omega⟩ := by simp only [hmod1]; rfl
      have he2 : (z :: w ⟨i.val, by omega⟩ :: (mid ++ [w j]))[mid.length + 2]'(by omega) = w j := by
        simp [List.getElem_append_right]
      simpa only [List.getElem_cons_zero, he1, he2] using hpos
    have hdiv_pos : ∀ a b : Fin d, 0 < cross2D (D.ν (w a) - D.ν z) (D.ν (w b) - D.ν z) ↔ a < b := by
      intro a b
      rw [cross2D_div_scale he₀]
      have hscale := re_sq_add_im_sq_pos he₀
      have hne_a : (D.ν (w a) - D.ν z) / e₀ ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_adj a).ne.symm)) he₀
      have hne_b : (D.ν (w b) - D.ν z) / e₀ ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_adj b).ne.symm)) he₀
      constructor
      · intro hpos
        have hsin := (cross2D_pos_iff_sin_pos hne_a hne_b).mp (pos_of_mul_pos_right hpos hscale.le)
        by_contra hnot
        have hba : b ≤ a := not_lt.mp hnot
        rcases eq_or_lt_of_le hba with rfl | hlt
        · rw [sub_self, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
        · have hφlt : φ (w b) < φ (w a) := hw_mono hlt
          have hlo := (hφ_range b).1
          have hhi := (hφ_range a).2
          have hp : 0 < Real.sin (φ (w a) - φ (w b)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [show φ (w a) - φ (w b) = -(φ (w b) - φ (w a)) by ring, Real.sin_neg] at hp
          change 0 < Real.sin (φ (w b) - φ (w a)) at hsin
          linarith
      · intro hab
        refine mul_pos hscale ((cross2D_pos_iff_sin_pos hne_a hne_b).mpr ?_)
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw_mono hab])
          (by linarith [(hφ_range a).1, (hφ_range b).2])
    have hi_lt_j : (⟨i.val, by omega⟩ : Fin d) < j := (hdiv_pos _ _).mp hcr_ij
    have hj_eq : j = ⟨i.val + 1, by omega⟩ := by
      by_contra hne
      have h1 : (⟨i.val, by omega⟩ : Fin d) < ⟨i.val + 1, by omega⟩ := by
        change i.val < i.val + 1; omega
      have h2 : (⟨i.val + 1, by omega⟩ : Fin d) < j := by
        change i.val + 1 < j.val
        have : i.val < j.val := hi_lt_j
        have : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h); omega
      exact no_neighbor_in_face_cone D hdeg hF hrot (hw_adj ⟨i.val + 1, by omega⟩)
        ((hdiv_pos _ _).mpr h1) ((hdiv_pos _ _).mpr h2)
    exact ⟨F, k, mid, hF, hj_eq ▸ hrot⟩
  choose face rot mid hface_mem hface_rot using hex_face
  have hface_dir : ∀ i : Fin (d - 1), hasDirEdge (face i) z (w ⟨i.val, by omega⟩) := fun i ↦
    (hasDirEdge_rotate (rot i) z _).mp
      (by rw [hface_rot i]; exact hasDirEdge_head_succ _ _ _ _)
  have hface_inj : Injective face := fun i j hij ↦ by
    have hdir1 := hface_dir i
    have hdir2 := hij ▸ hface_dir j
    have hw_eq := hasDirEdge_unique_succ (D.faces_cycle (face i) (hface_mem i)).2.1 hdir1 hdir2
    have hval := congrArg Fin.val (hw_inj hw_eq)
    dsimp at hval
    exact Fin.ext hval
  have hmem_z : ∀ F ∈ D.faces, z ∈ F ↔ ∃ i : Fin (d - 1), F = face i := by
    intro F hF
    refine ⟨fun hzF ↦ ?_, ?_⟩
    · obtain ⟨k, a, rest, b, hrot⟩ := rotate_to_head_mem (D.faces_cycle F hF).1 hzF
      have hdir : hasDirEdge F z a :=
        (hasDirEdge_rotate k z a).mp (by rw [hrot]; exact hasDirEdge_head_succ _ _ _ _)
      have hza : G.Adj z a := (D.faces_cycle F hF).adj_of_hasDirEdge hdir
      obtain ⟨j, rfl⟩ := (hadj_iff a).mp hza
      have hj_lt : j.val < d - 1 := by
        by_contra hge
        have hj_eq : j = ⟨d - 1, by omega⟩ := Fin.ext (by change j.val = d - 1; omega)
        rw [hj_eq, hwlast_eq] at hdir
        exact (D.inc_outer w_last z hdir_last).2 F hF hdir
      let j' : Fin (d - 1) := ⟨j.val, hj_lt⟩
      obtain ⟨_, _, huniq⟩ := hface_unique_dir j'
      exact ⟨j', (huniq F ⟨hF, hdir⟩).trans (huniq (face j') ⟨hface_mem j', hface_dir j'⟩).symm⟩
    · rintro ⟨i, rfl⟩
      rw [← List.mem_rotate (n := rot i), hface_rot i]
      exact List.mem_cons_self
  -- Build blocks : Fin d → List V: i < d - 1 gets w i :: mid i; d - 1 gets w_last :: q_mid.reverse
  let blocks : Fin d → List V := fun i ↦
    if hi : i.val < d - 1 then w i :: mid ⟨i.val, hi⟩ else w i :: q_mid.reverse
  let cycle : List V := (List.ofFn blocks).flatten
  have hblocks_ne : ∀ i : Fin d, 0 < (blocks i).length := fun i ↦ by
    dsimp only [blocks]; split_ifs <;> simp
  have hblocks_head : ∀ i : Fin d, (blocks i)[0]'(hblocks_ne i) = w i := fun i ↦ by
    dsimp only [blocks]; split_ifs <;> rfl
  have hblock_nd : ∀ i : Fin d, (blocks i).Nodup := fun i ↦ by
    dsimp only [blocks]
    split_ifs with hi
    · have hnd : ((face ⟨i.val, hi⟩).rotate (rot ⟨i.val, hi⟩)).Nodup :=
        List.nodup_rotate.mpr (D.faces_cycle (face ⟨i.val, hi⟩) (hface_mem _)).2.1
      rw [hface_rot ⟨i.val, hi⟩] at hnd
      have hnd2 := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
      exact List.nodup_cons.mpr ⟨fun hm ↦ hnd2.1 (List.mem_append_left _ hm),
        (List.nodup_append.mp hnd2.2).1⟩
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by change i.val = d - 1; omega)
      rw [hi_eq, hwlast_eq]
      have hnd := (List.nodup_cons.mp (List.nodup_cons.mp hO'_conv.2.1).2).2
      rw [List.nodup_append] at hnd
      refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, List.nodup_reverse.mpr hnd.1⟩
      rw [List.mem_reverse] at hm
      exact hnd.2.2 w_last hm w_last (List.mem_singleton_self _) rfl
  have hdisj_face_outer : ∀ (i : Fin (d - 1)),
      List.Disjoint (w ⟨i.val, by omega⟩ :: mid i) (w ⟨d - 1, by omega⟩ :: q_mid.reverse) := by
    intro i v hv1 hv2
    rw [hwlast_eq] at hv2
    rcases List.mem_cons.mp hv2 with hv_eq | hqrev
    · rcases List.mem_cons.mp hv1 with hweq | hvm
      · have h' : w ⟨i.val, by omega⟩ = w ⟨d - 1, by omega⟩ :=
          hweq.symm.trans (hv_eq.trans hwlast_eq.symm)
        have hval := congrArg Fin.val (hw_inj h'); dsimp at hval; omega
      · rw [hv_eq] at hvm
        have hmid_ne : (1 / 2 : ℝ) • D.ν z + (1 / 2 : ℝ) • D.ν w_last ∈
            openSegment ℝ (D.ν z) (D.ν w_last) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        have hm_in := openSegment_subset_polyOpen_of_mem_mid D (hface_mem i) (hface_rot i) hvm
          hmid_ne
        exact Set.disjoint_left.mp
          (D.edge_openSegment_disjoint_polyOpen hdeg (hface_mem i) hzw_last) hmid_ne hm_in
    · rw [List.mem_reverse] at hqrev
      have hsep := outer_q_mid_disjoint_face h3 D hout hqrev
      rcases List.mem_cons.mp hv1 with rfl | hvm
      · exact hsep.1 (hw_adj _)
      · exact hsep.2 (hface_mem i) (hface_rot i) hvm
  have hblock_disj : ∀ i j : Fin d, i ≠ j → List.Disjoint (blocks i) (blocks j) := by
    intro i j hij
    dsimp only [blocks]
    split_ifs with hi hj hj
    · exact tail_disjoint_of_ne_face D hdeg (hface_mem ⟨i.val, hi⟩) (hface_mem ⟨j.val, hj⟩)
        (hface_inj.ne (fun h ↦
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))))
        (hface_rot ⟨i.val, hi⟩) (hface_rot ⟨j.val, hj⟩) (hw_inj.ne hij)
    · have hj_eq : j = ⟨d - 1, by omega⟩ := Fin.ext (by change j.val = d - 1; omega)
      rw [hj_eq]; exact hdisj_face_outer ⟨i.val, hi⟩
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by change i.val = d - 1; omega)
      rw [hi_eq]; exact (hdisj_face_outer ⟨j.val, hj⟩).symm
    · exact (hij (Fin.ext (by omega))).elim
  have hcycle_isCycle : G.IsCycleList cycle := by
    refine isCycleList_flatten_ofFn hd blocks hblocks_ne hblock_nd hblock_disj
      (fun i r hr ↦ ?_) (fun i ↦ ?_)
    · dsimp only [blocks] at hr ⊢
      split_ifs at hr ⊢ with hi
      · have hF' := (isCycleList_rotate_iff (rot ⟨i.val, hi⟩)).mpr
          (D.faces_cycle (face ⟨i.val, hi⟩) (hface_mem _))
        rw [hface_rot ⟨i.val, hi⟩] at hF'
        have hblk_len : (w i :: mid ⟨i.val, hi⟩).length = (mid ⟨i.val, hi⟩).length + 1 := by simp
        have hadj := hF'.2.2 ⟨r + 1, by simp; omega⟩
        have hmod : (r + 1 + 1) % (z :: w ⟨i.val, by omega⟩ :: (mid ⟨i.val, hi⟩ ++
            [w ⟨i.val + 1, by omega⟩])).length = r + 2 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod] at hadj
        cases r with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj
          have h0 : 0 < (mid ⟨i.val, hi⟩).length := by omega
          simp only [List.getElem_append_left h0] at hadj
          simpa using hadj
        | succ r' =>
          simp only [List.getElem_cons_succ] at hadj
          have hr'1 : r' < (mid ⟨i.val, hi⟩).length := by omega
          have hr'2 : r' + 1 < (mid ⟨i.val, hi⟩).length := by omega
          simp only [List.getElem_append_left hr'1, List.getElem_append_left hr'2] at hadj
          simpa using hadj
      · -- Consecutive edge inside w_last :: q_mid.reverse (reverse of outer cycle arc!)
        have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by change i.val = d - 1; omega)
        have hwi : w i = w_last := by rw [hi_eq, hwlast_eq]
        simp only [hwi] at hr ⊢
        have hlen_O : (z :: w_first :: (q_mid ++ [w_last])).length = q_mid.length + 3 := by simp
        have hblk_len : (w_last :: q_mid.reverse).length = q_mid.length + 1 := by simp
        cases r with
        | zero =>
          have hqpos : 0 < q_mid.length := by simp at hr; omega
          have hadj := hO'_cyc.2.2 ⟨q_mid.length + 1, by omega⟩
          have hmod : (q_mid.length + 1 + 1) % (z :: w_first :: (q_mid ++ [w_last])).length =
              q_mid.length + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod] at hadj
          have hlhs : (z :: w_first :: (q_mid ++ [w_last]))[q_mid.length + 1]'(by omega) =
              q_mid[q_mid.length - 1]'(by omega) := by
            have h1 : q_mid.length + 1 = (q_mid.length - 1) + 2 := by omega
            simp only [h1, List.getElem_cons_succ, List.getElem_append_left (show q_mid.length - 1 <
              q_mid.length by omega)]
          have hrhs : (z :: w_first :: (q_mid ++ [w_last]))[q_mid.length + 2]'(by omega) =
              w_last := by
            simp [List.getElem_append_right]
          rw [hlhs, hrhs] at hadj
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse]
          simpa using hadj.symm
        | succ r' =>
          have hr'lt : r' + 1 < q_mid.length := by simp at hr; omega
          let idxO : ℕ := q_mid.length - r'
          have hadj := hO'_cyc.2.2 ⟨idxO, by dsimp only [idxO]; omega⟩
          have hmod : (idxO + 1) % (z :: w_first :: (q_mid ++ [w_last])).length = idxO + 1 :=
            Nat.mod_eq_of_lt (by dsimp only [idxO]; omega)
          simp only [hmod] at hadj
          have hlhs : (z :: w_first :: (q_mid ++ [w_last]))[idxO]'(by dsimp only [idxO]; omega) =
              q_mid[q_mid.length - 1 - (r' + 1)]'(by omega) := by
            have h1 : idxO = (q_mid.length - 1 - (r' + 1)) + 2 := by dsimp only [idxO]; omega
            simp only [h1, List.getElem_cons_succ,
              List.getElem_append_left (show q_mid.length - 1 - (r' + 1) < q_mid.length by omega)]
          have hrhs :
              (z :: w_first :: (q_mid ++ [w_last]))[idxO + 1]'(by dsimp only [idxO]; omega) =
              q_mid[q_mid.length - 1 - r']'(by omega) := by
            have h1 : idxO + 1 = (q_mid.length - 1 - r') + 2 := by dsimp only [idxO]; omega
            simp only [h1, List.getElem_cons_succ,
              List.getElem_append_left (show q_mid.length - 1 - r' < q_mid.length by omega)]
          rw [hlhs, hrhs] at hadj
          simp only [List.getElem_cons_succ, List.getElem_reverse]
          exact hadj.symm
    · rw [hblocks_head]
      dsimp only [blocks]
      split_ifs with hi
      · have hF' := (isCycleList_rotate_iff (rot ⟨i.val, hi⟩)).mpr
          (D.faces_cycle (face ⟨i.val, hi⟩) (hface_mem _))
        rw [hface_rot ⟨i.val, hi⟩] at hF'
        have hadj := hF'.2.2 ⟨(mid ⟨i.val, hi⟩).length + 1, by simp⟩
        have hmod : ((mid ⟨i.val, hi⟩).length + 1 + 1) % (z :: w ⟨i.val, by omega⟩ ::
            (mid ⟨i.val, hi⟩ ++ [w ⟨i.val + 1, by omega⟩])).length =
            (mid ⟨i.val, hi⟩).length + 2 := Nat.mod_eq_of_lt (by simp)
        simp only [hmod] at hadj
        have hrhs : (z :: w ⟨i.val, by omega⟩ :: (mid ⟨i.val, hi⟩ ++
            [w ⟨i.val + 1, by omega⟩]))[(mid ⟨i.val, hi⟩).length + 2]'(by simp) =
            w ⟨i.val + 1, by omega⟩ := by simp [List.getElem_append_right]
        rw [hrhs] at hadj
        have hnext : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
            ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hnext]
        have hlast_eq : (w i :: mid ⟨i.val, hi⟩)[(w i :: mid ⟨i.val, hi⟩).length - 1]'(by simp) =
            (z :: w ⟨i.val, by omega⟩ :: (mid ⟨i.val, hi⟩ ++
              [w ⟨i.val + 1, by omega⟩]))[(mid ⟨i.val, hi⟩).length + 1]'(by simp) := by
          cases hmid : mid ⟨i.val, hi⟩ with
          | nil => rfl
          | cons a rest =>
            simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
              List.getElem_append_left (show rest.length < (a :: rest).length by simp)]
        exact hlast_eq.symm ▸ hadj
      · -- Last of w_last :: q_mid.reverse is adjacent to w 0 = w_first!
        have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by change i.val = d - 1; omega)
        have hwi : w i = w_last := by rw [hi_eq, hwlast_eq]
        have hnext : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
            ⟨0, by omega⟩ := Fin.ext (by
              change (i.val + 1) % d = 0
              rw [show i.val + 1 = d by omega, Nat.mod_self])
        simp only [hnext, hw0_eq, hwi]
        have hlen_O : (z :: w_first :: (q_mid ++ [w_last])).length = q_mid.length + 3 := by simp
        have hadj := hO'_cyc.2.2 ⟨1, by omega⟩
        have hmod : (1 + 1) % (z :: w_first :: (q_mid ++ [w_last])).length = 2 :=
          Nat.mod_eq_of_lt (by omega)
        simp only [hmod, List.getElem_cons_succ, List.getElem_cons_zero] at hadj
        have hlast_eq : (w_last :: q_mid.reverse)[(w_last :: q_mid.reverse).length - 1]'(by simp) =
            (q_mid ++ [w_last])[0]'(by simp) := by
          cases q_mid with
          | nil => rfl
          | cons a rest =>
            simp only [List.length_cons, List.length_reverse, Nat.add_sub_cancel,
              List.getElem_cons_succ, List.getElem_reverse, Nat.sub_self, List.getElem_cons_zero,
              List.cons_append]
        exact hlast_eq.symm ▸ hadj.symm
  have hz_not_cycle : z ∉ cycle := by
    intro hz
    rw [List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨i, rfl⟩
    dsimp only [blocks] at hzl
    split_ifs at hzl with hi
    · have hnd : ((face ⟨i.val, hi⟩).rotate (rot ⟨i.val, hi⟩)).Nodup :=
        List.nodup_rotate.mpr (D.faces_cycle (face ⟨i.val, hi⟩) (hface_mem _)).2.1
      rw [hface_rot ⟨i.val, hi⟩] at hnd
      have hz_in : z ∈ w ⟨i.val, by omega⟩ :: (mid ⟨i.val, hi⟩ ++ [w ⟨i.val + 1, by omega⟩]) := by
        rcases List.mem_cons.mp hzl with hzw | hm
        · exact List.mem_cons.mpr (Or.inl hzw)
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
      exact (List.nodup_cons.mp hnd).1 hz_in
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by change i.val = d - 1; omega)
      rw [hi_eq, hwlast_eq] at hzl
      have hz_in : z ∈ w_first :: (q_mid ++ [w_last]) := by
        rcases List.mem_cons.mp hzl with hzw | hqr
        · rw [hzw]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp hqr))
      exact (List.nodup_cons.mp hO'_conv.2.1).1 hz_in
  have hidx_get : ∀ i : Fin d, ∃ hlt : blockOffset blocks i.val < cycle.length,
      cycle[blockOffset blocks i.val]'hlt = w i := fun i ↦ by
    obtain ⟨hlt, hget⟩ := getElem_flatten_ofFn blocks i (r := 0) (hblocks_ne i)
    exact ⟨hlt, by simpa [hblocks_head i] using hget⟩
  let idx : Fin d → Fin cycle.length := fun i ↦ ⟨blockOffset blocks i.val, (hidx_get i).1⟩
  exact ⟨{
    d := d
    hd := hd
    w := w
    w_inj := hw_inj
    adj_z_iff := hadj_iff
    outerRot := k_out
    qMid := q_mid
    outer_eq := by rw [hw0_eq, hwlast_eq]; exact hout
    φ_strictMono := by simpa only [hw0_eq] using hw_mono
    φ_zero := by simpa only [hw0_eq] using hφ_first
    φ_last_lt_pi := by simpa only [hw0_eq, hwlast_eq] using hβ_bounds.2
    face := face
    rot := rot
    mid := mid
    face_mem := hface_mem
    face_rot := hface_rot
    face_inj := hface_inj
    mem_faces_z_iff := hmem_z
    cycle := cycle
    cycle_isCycle := hcycle_isCycle
    z_notMem_cycle := hz_not_cycle
    idx := idx
    idx_strictMono := fun i j hij ↦ blockOffset_strictMono hblocks_ne hij
    cycle_get_idx := fun i ↦ (hidx_get i).2 }⟩

end OuterFan

end SimpleGraph
