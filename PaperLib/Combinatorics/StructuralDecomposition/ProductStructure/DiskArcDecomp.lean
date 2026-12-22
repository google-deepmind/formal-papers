module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskSplit
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskCycle
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskOperations
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskPathSplit

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# BFS Vertical Paths and Boundary Arc Decompositions for Planar Disks

This module builds two geometric layers on top of `DiskSplit`, `DiskCycle`, `DiskOperations`, and
`DiskPathSplit`:

1. **BFS vertical paths (`bfsParent`, `vPathToBdy`, `hitBdy`, `vPathIntVerts`,
   `isSplitPath_join_vPaths`)**: strictly distance-decreasing vertical paths to the disk boundary,
   layered width `≤ 1`, disjointness across distinct landing vertices, and unified `IsSplitPath`
   construction along any interior dart whose endpoints land at distinct boundary vertices.
2. **Boundary arc decompositions (`IsBdyCycle`, `bdyCycle_split_sides`, `ArcDecomp`,
   `ArcDecomp.rotate`, `ArcDecomp.sum_bdyDarts_eq`)**: cyclic arc-bag partitions of a disk
   boundary, exact boundary side identification under `Disk.splitAlongPath`, and unified boundary
   Sperner sum evaluation.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open SimpleGraph Equiv Equiv.Perm

universe u

/-! ### 3. BFS Vertical Paths and Unified Split-Path Construction -/

section VerticalPaths

variable {V : Type u} [Finite V] {T : SimpleGraph V}

omit [Finite V] in
private lemma exists_bfs_pred (hconn : T.Connected) {r v : V} (hne : v ≠ r) :
    ∃ u : V, T.Adj v u ∧ T.dist r u + 1 = T.dist r v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
  let q : T.Walk v r := p.reverse
  have hq : q.length = T.dist r v := by rw [Walk.length_reverse, hp]
  cases hq_eq : q with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hvu rest =>
    refine ⟨u, hvu, ?_⟩
    have hrest_ge : T.dist r u ≤ rest.length := by
      rw [← T.dist_comm]; exact T.dist_le rest
    have hstep : T.dist r v ≤ T.dist r u + 1 := by
      obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r u
      have := T.dist_le (w.concat hvu.symm)
      rw [Walk.length_concat, hw] at this
      exact this
    have hlen : rest.length + 1 = T.dist r v := by
      rw [← hq, hq_eq, Walk.length_cons]
    omega

/-- Chosen BFS parent of `v` towards `root` in a connected graph `T` (maps `root` to `root`). -/
noncomputable def bfsParent (hconn : T.Connected) (root v : V) : V := by
  classical
  exact if h : v = root then root else Classical.choose (exists_bfs_pred hconn h)

omit [Finite V] in
theorem bfsParent_adj (hconn : T.Connected) (root : V) {v : V} (hne : v ≠ root) :
    T.Adj v (bfsParent hconn root v) := by
  classical
  unfold bfsParent
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bfs_pred hconn hne)).1

omit [Finite V] in
theorem bfsParent_dist (hconn : T.Connected) (root : V) {v : V} (hne : v ≠ root) :
    T.dist root (bfsParent hconn root v) + 1 = T.dist root v := by
  classical
  unfold bfsParent
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bfs_pred hconn hne)).2

/-- `intVerts` is monotone under inclusion of face sets. -/
theorem intVerts_mono {M : PlanarMap T} {K₁ K₂ : Finset (Face M)} (hsub : K₁ ⊆ K₂) :
    intVerts M K₁ ⊆ intVerts M K₂ := by
  intro v hv
  rw [mem_intVerts_iff]
  have hvV : v ∈ vertsOf M K₁ := ((mem_intVerts_iff M K₁ v).mp hv).1
  obtain ⟨d, hd, hfst⟩ := (mem_vertsOf_iff M K₁ v).mp hvV
  refine ⟨(mem_vertsOf_iff M K₂ v).mpr ⟨d, hsub hd, hfst⟩, fun hb ↦ ?_⟩
  obtain ⟨db, hdb, hdbfst⟩ := (mem_bdyVerts_iff M K₂ v).mp hb
  have hint := mem_intDarts_of_fst_intVerts (K := K₁) (hdbfst.symm ▸ hv)
  have hsymm : faceOf M db.symm ∈ K₁ := ((mem_intDarts_iff M K₁ db).mp hint).2
  exact ((mem_bdyDarts_iff M K₂ db).mp hdb).2 (hsub hsymm)

/-- Disjoint face sets have disjoint interior vertex sets. -/
theorem intVerts_disjoint_of_faces_disjoint {M : PlanarMap T} {K₁ K₂ : Finset (Face M)}
    (hdisj : _root_.Disjoint K₁ K₂) : _root_.Disjoint (intVerts M K₁) (intVerts M K₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨d, hd₁, hfst⟩ :=
    (mem_vertsOf_iff M K₁ v).mp ((mem_intVerts_iff M K₁ v).mp hv₁).1
  have hint₂ := mem_intDarts_of_fst_intVerts (K := K₂) (hfst.symm ▸ hv₂)
  exact Finset.disjoint_left.mp hdisj hd₁ ((mem_intDarts_iff M K₂ d).mp hint₂).1

/-- Vertical BFS dart path from `v` downwards until hitting `bdyVerts M D.faces`
(empty whenever `v ∉ intVerts M D.faces`). -/
noncomputable def vPathToBdy {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) : List T.Dart := by
  classical
  exact if hv : v ∈ intVerts M D.faces then
    have hne : v ≠ root := fun h ↦ hroot (h ▸ hv)
    let p := bfsParent hconn root v
    have hlt : T.dist root p < T.dist root v := by
      have : T.dist root p + 1 = T.dist root v := bfsParent_dist hconn root hne
      omega
    ⟨(v, p), bfsParent_adj hconn root hne⟩ :: vPathToBdy hconn root D hroot p
  else []
termination_by T.dist root v

/-- The boundary landing vertex of the vertical BFS path from `v` in `D`
(equals `v` whenever `v ∉ intVerts M D.faces`). -/
noncomputable def hitBdy {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) : V := by
  classical
  exact if hv : v ∈ intVerts M D.faces then
    have hne : v ≠ root := fun h ↦ hroot (h ▸ hv)
    let p := bfsParent hconn root v
    have hlt : T.dist root p < T.dist root v := by
      have : T.dist root p + 1 = T.dist root v := bfsParent_dist hconn root hne
      omega
    hitBdy hconn root D hroot p
  else v
termination_by T.dist root v

/-- The finite set of interior vertices traversed by `vPathToBdy` starting from `v`
(empty whenever `v ∉ intVerts M D.faces`). -/
noncomputable def vPathIntVerts {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) : Finset V := by
  classical
  exact ((vPathToBdy hconn root D hroot v).map (fun d ↦ d.fst)).toFinset

theorem vPathToBdy_of_not_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∉ intVerts M D.faces) :
    vPathToBdy hconn root D hroot v = [] := by
  classical
  rw [vPathToBdy]
  simp only [hv, ↓reduceDIte]

theorem vPathToBdy_of_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∈ intVerts M D.faces) :
    vPathToBdy hconn root D hroot v =
      ⟨(v, bfsParent hconn root v), bfsParent_adj hconn root (fun h ↦ hroot (h ▸ hv))⟩ ::
        vPathToBdy hconn root D hroot (bfsParent hconn root v) := by
  classical
  rw [vPathToBdy]
  simp only [hv, ↓reduceDIte]

theorem hitBdy_of_not_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∉ intVerts M D.faces) :
    hitBdy hconn root D hroot v = v := by
  classical
  rw [hitBdy]
  simp only [hv, ↓reduceDIte]

theorem hitBdy_of_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∈ intVerts M D.faces) :
    hitBdy hconn root D hroot v = hitBdy hconn root D hroot (bfsParent hconn root v) := by
  classical
  rw [hitBdy]
  simp only [hv, ↓reduceDIte]

theorem mem_vPathIntVerts_iff {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v x : V) :
    x ∈ vPathIntVerts hconn root D hroot v ↔
      ∃ d ∈ vPathToBdy hconn root D hroot v, d.fst = x := by
  classical
  simp [vPathIntVerts]

theorem vPathIntVerts_eq_empty_of_not_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∉ intVerts M D.faces) :
    vPathIntVerts hconn root D hroot v = ∅ := by
  ext x
  rw [mem_vPathIntVerts_iff, vPathToBdy_of_not_int hconn root D hroot hv]
  simp

theorem self_mem_vPathIntVerts_of_int {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {v : V} (hv : v ∈ intVerts M D.faces) :
    v ∈ vPathIntVerts hconn root D hroot v := by
  rw [mem_vPathIntVerts_iff, vPathToBdy_of_int hconn root D hroot hv]
  exact ⟨_, List.mem_cons_self, rfl⟩

/-- Combined structural properties of `vPathToBdy`, `hitBdy`, and `vPathIntVerts`. -/
theorem vPathToBdy_spec {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) :
    (v ∈ vertsOf M D.faces → hitBdy hconn root D hroot v ∈ bdyVerts M D.faces) ∧
    (∀ d ∈ vPathToBdy hconn root D hroot v,
      d ∈ intDarts M D.faces ∧ d.fst ∈ intVerts M D.faces ∧
      T.dist root d.snd + 1 = T.dist root d.fst ∧
      T.dist root d.fst ≤ T.dist root v ∧
      hitBdy hconn root D hroot d.fst = hitBdy hconn root D hroot v ∧
      hitBdy hconn root D hroot d.snd = hitBdy hconn root D hroot v) ∧
    (∀ (i : ℕ) (hi : i + 1 < (vPathToBdy hconn root D hroot v).length),
      (vPathToBdy hconn root D hroot v)[i].snd =
        (vPathToBdy hconn root D hroot v)[i + 1].fst) ∧
    (∀ (h : (vPathToBdy hconn root D hroot v) ≠ []),
      ((vPathToBdy hconn root D hroot v)[0]'(List.length_pos_of_ne_nil h)).fst = v) ∧
    (∀ (h : (vPathToBdy hconn root D hroot v) ≠ []),
      ((vPathToBdy hconn root D hroot v)[(vPathToBdy hconn root D hroot v).length - 1]'(by
        have := List.length_pos_of_ne_nil h; omega)).snd = hitBdy hconn root D hroot v) ∧
    (∀ (i j : ℕ) (hi : i < (vPathToBdy hconn root D hroot v).length)
      (hj : j < (vPathToBdy hconn root D hroot v).length),
      i < j →
      T.dist root (vPathToBdy hconn root D hroot v)[j].fst <
        T.dist root (vPathToBdy hconn root D hroot v)[i].fst) := by
  suffices h : ∀ n (v : V), T.dist root v = n →
      (v ∈ vertsOf M D.faces → hitBdy hconn root D hroot v ∈ bdyVerts M D.faces) ∧
      (∀ d ∈ vPathToBdy hconn root D hroot v,
        d ∈ intDarts M D.faces ∧ d.fst ∈ intVerts M D.faces ∧
        T.dist root d.snd + 1 = T.dist root d.fst ∧
        T.dist root d.fst ≤ T.dist root v ∧
        hitBdy hconn root D hroot d.fst = hitBdy hconn root D hroot v ∧
        hitBdy hconn root D hroot d.snd = hitBdy hconn root D hroot v) ∧
      (∀ (i : ℕ) (hi : i + 1 < (vPathToBdy hconn root D hroot v).length),
        (vPathToBdy hconn root D hroot v)[i].snd =
          (vPathToBdy hconn root D hroot v)[i + 1].fst) ∧
      (∀ (h : (vPathToBdy hconn root D hroot v) ≠ []),
        ((vPathToBdy hconn root D hroot v)[0]'(List.length_pos_of_ne_nil h)).fst = v) ∧
      (∀ (h : (vPathToBdy hconn root D hroot v) ≠ []),
        ((vPathToBdy hconn root D hroot v)[(vPathToBdy hconn root D hroot v).length - 1]'(by
          have := List.length_pos_of_ne_nil h; omega)).snd = hitBdy hconn root D hroot v) ∧
      (∀ (i j : ℕ) (hi : i < (vPathToBdy hconn root D hroot v).length)
        (hj : j < (vPathToBdy hconn root D hroot v).length),
        i < j →
        T.dist root (vPathToBdy hconn root D hroot v)[j].fst <
          T.dist root (vPathToBdy hconn root D hroot v)[i].fst) from
    h (T.dist root v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hnv
    by_cases hv : v ∈ intVerts M D.faces
    · have hne : v ≠ root := fun h ↦ hroot (h ▸ hv)
      set p := bfsParent hconn root v
      have hp_dist : T.dist root p + 1 = T.dist root v := bfsParent_dist hconn root hne
      have hp_lt : T.dist root p < n := by omega
      have hp_adj : T.Adj v p := bfsParent_adj hconn root hne
      have hp_verts : p ∈ vertsOf M D.faces := mem_vertsOf_of_adj_intVerts hv hp_adj
      obtain ⟨ih_bdy, ih_mem, ih_chain, ih_head, ih_last, ih_dec⟩ :=
        ih (T.dist root p) hp_lt p rfl
      set d₀ : T.Dart := ⟨(v, p), hp_adj⟩
      have hpath_eq : vPathToBdy hconn root D hroot v = d₀ :: vPathToBdy hconn root D hroot p :=
        vPathToBdy_of_int hconn root D hroot hv
      have hhit_eq : hitBdy hconn root D hroot v = hitBdy hconn root D hroot p :=
        hitBdy_of_int hconn root D hroot hv
      refine ⟨fun _ ↦ hhit_eq ▸ ih_bdy hp_verts, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd
        rw [hpath_eq, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact ⟨mem_intDarts_of_fst_intVerts hv, hv, hp_dist, le_rfl, rfl, hhit_eq.symm⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih_mem d hd'
          exact ⟨h1, h2, h3, h4.trans (by omega), h5.trans hhit_eq.symm, h6.trans hhit_eq.symm⟩
      · intro i hi
        simp only [hpath_eq] at hi ⊢
        cases i with
        | zero =>
          have hne_p : vPathToBdy hconn root D hroot p ≠ [] := by
            intro he; simp [he] at hi
          exact (ih_head hne_p).symm
        | succ i' =>
          exact ih_chain i' (by simpa using hi)
      · intro _
        simp only [hpath_eq, List.getElem_cons_zero]
        rfl
      · intro _
        simp only [hpath_eq, hhit_eq]
        by_cases hne_p : vPathToBdy hconn root D hroot p = []
        · have hp_not_int : p ∉ intVerts M D.faces := by
            intro hp_int
            rw [vPathToBdy_of_int hconn root D hroot hp_int] at hne_p
            exact List.cons_ne_nil _ _ hne_p
          simp [hne_p, d₀, hitBdy_of_not_int hconn root D hroot hp_not_int]
        · have hpos : 0 < (vPathToBdy hconn root D hroot p).length :=
            List.length_pos_of_ne_nil hne_p
          have hidx : (d₀ :: vPathToBdy hconn root D hroot p).length - 1 =
              (vPathToBdy hconn root D hroot p).length := by simp
          have hget : (d₀ :: vPathToBdy hconn root D hroot p)[
              (d₀ :: vPathToBdy hconn root D hroot p).length - 1]'(by simp) =
              (vPathToBdy hconn root D hroot p)[(vPathToBdy hconn root D hroot p).length - 1]'(by
                omega) := by
            have : (d₀ :: vPathToBdy hconn root D hroot p).length - 1 =
                ((vPathToBdy hconn root D hroot p).length - 1) + 1 := by simp; omega
            simp only [this, List.getElem_cons_succ]
          rw [hget]
          exact ih_last hne_p
      · intro i j hi hj hij
        simp only [hpath_eq] at hi hj ⊢
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hmemj : (vPathToBdy hconn root D hroot p)[j']'(by simpa using hj) ∈
                vPathToBdy hconn root D hroot p := List.getElem_mem _
            have hle := (ih_mem _ hmemj).2.2.2.1
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            change T.dist root _ < T.dist root v
            omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact ih_dec i' j' (by simpa using hi) (by simpa using hj) (by omega)
    · have hpath_eq : vPathToBdy hconn root D hroot v = [] :=
        vPathToBdy_of_not_int hconn root D hroot hv
      have hhit_eq : hitBdy hconn root D hroot v = v :=
        hitBdy_of_not_int hconn root D hroot hv
      refine ⟨fun hvV ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hhit_eq]
        by_contra hnb
        exact hv ((mem_intVerts_iff M D.faces v).mpr ⟨hvV, hnb⟩)
      · intro d hd; rw [hpath_eq] at hd; simp at hd
      · intro i hi; rw [hpath_eq] at hi; simp at hi
      · intro h; exact (h hpath_eq).elim
      · intro h; exact (h hpath_eq).elim
      · intro i j hi; rw [hpath_eq] at hi; simp at hi

/-- Every vertical path bag `vPathIntVerts` has layered width at most `1` from `root`. -/
theorem vPathIntVerts_layeredWidth_one {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) (d : ℕ) :
    ((vPathIntVerts hconn root D hroot v).filter (fun x ↦ T.dist root x = d)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  rw [Finset.mem_filter, mem_vPathIntVerts_iff] at hx hy
  obtain ⟨⟨dx, hdx, rfl⟩, hdx_d⟩ := hx
  obtain ⟨⟨dy, hdy, rfl⟩, hdy_d⟩ := hy
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hdx
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hdy
  have hdec := (vPathToBdy_spec hconn root D hroot v).2.2.2.2.2
  rcases lt_trichotomy ix iy with hlt | heq | hgt
  · have := hdec ix iy hix hiy hlt; omega
  · subst heq; rfl
  · have := hdec iy ix hiy hix hgt; omega

/-- Vertical paths with distinct boundary landing points have disjoint interior vertex sets. -/
theorem vPathIntVerts_disjoint {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {u v : V}
    (hne : hitBdy hconn root D hroot u ≠ hitBdy hconn root D hroot v) :
    Disjoint (vPathIntVerts hconn root D hroot u) (vPathIntVerts hconn root D hroot v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨du, hdu, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot u x).mp hxu
  obtain ⟨dv, hdv, heq⟩ := (mem_vPathIntVerts_iff hconn root D hroot v du.fst).mp hxv
  have hu := (vPathToBdy_spec hconn root D hroot u).2.1 du hdu
  have hv := (vPathToBdy_spec hconn root D hroot v).2.1 dv hdv
  exact hne (hu.2.2.2.2.1.symm.trans ((congrArg _ heq.symm).trans hv.2.2.2.2.1))

/-- Every vertex in `vPathIntVerts` lies in `intVerts M D.faces` and has the same `hitBdy`. -/
theorem vPathIntVerts_subset_intVerts {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) (v : V) :
    ∀ x ∈ vPathIntVerts hconn root D hroot v,
      x ∈ intVerts M D.faces ∧ hitBdy hconn root D hroot x = hitBdy hconn root D hroot v := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot v x).mp hx
  have hspec := (vPathToBdy_spec hconn root D hroot v).2.1 d hd
  exact ⟨hspec.2.1, hspec.2.2.2.2.1⟩

/-- **Unified Vertical Split-Path Theorem**: for any interior dart `e ∈ intDarts M D.faces` whose
endpoints land at distinct boundary vertices `hitBdy e.fst ≠ hitBdy e.snd`, the concatenation
`P := (vPathToBdy e.fst).reverse.map Dart.symm ++ [e] ++ vPathToBdy e.snd` is a valid
`IsSplitPath D P` with start `hitBdy e.fst`, end `hitBdy e.snd`, and internal vertices contained
in `vPathIntVerts e.fst ∪ vPathIntVerts e.snd`. -/
theorem isSplitPath_join_vPaths {M : PlanarMap T} (hconn : T.Connected) (root : V)
    (D : Disk M) (hroot : root ∉ intVerts M D.faces) {e : T.Dart}
    (he : e ∈ intDarts M D.faces)
    (hne : hitBdy hconn root D hroot e.fst ≠ hitBdy hconn root D hroot e.snd) :
    let P := (vPathToBdy hconn root D hroot e.fst).reverse.map Dart.symm ++ [e] ++
      vPathToBdy hconn root D hroot e.snd
    IsSplitPath D P ∧
    (∀ (h : 0 < P.length), P[0].fst = hitBdy hconn root D hroot e.fst) ∧
    (∀ (h : P.length - 1 < P.length), P[P.length - 1].snd = hitBdy hconn root D hroot e.snd) ∧
    (∀ (i : ℕ), 0 < i → ∀ (hi : i < P.length),
      P[i].fst ∈ vPathIntVerts hconn root D hroot e.fst ∨
      P[i].fst ∈ vPathIntVerts hconn root D hroot e.snd) := by
  classical
  set Q₁ := vPathToBdy hconn root D hroot e.fst with hQ₁_def
  set Q₂ := vPathToBdy hconn root D hroot e.snd with hQ₂_def
  set R₁ := Q₁.reverse.map Dart.symm
  set P := R₁ ++ [e] ++ Q₂
  have hR₁_len : R₁.length = Q₁.length := by simp [R₁]
  have hP_len : P.length = Q₁.length + 1 + Q₂.length := by simp [P, hR₁_len]; omega
  have hspec₁ := vPathToBdy_spec hconn root D hroot e.fst
  have hspec₂ := vPathToBdy_spec hconn root D hroot e.snd
  simp only [← hQ₁_def] at hspec₁
  simp only [← hQ₂_def] at hspec₂
  have he_fst_V : e.fst ∈ vertsOf M D.faces :=
    (mem_vertsOf_iff M D.faces e.fst).mpr ⟨e, ((mem_intDarts_iff M D.faces e).mp he).1, rfl⟩
  have he_snd_V : e.snd ∈ vertsOf M D.faces :=
    (mem_vertsOf_iff M D.faces e.snd).mpr
      ⟨e.symm, ((mem_intDarts_iff M D.faces e).mp he).2, rfl⟩
  have hR₁_get : ∀ (i : ℕ) (hi : i < Q₁.length),
      R₁[i]'(hR₁_len ▸ hi) = (Q₁[Q₁.length - 1 - i]'(by omega)).symm := by
    intro i hi
    simp only [R₁, List.getElem_map, List.getElem_reverse]
  have hP_start : (P[0]'(by omega)).fst = hitBdy hconn root D hroot e.fst := by
    by_cases hQ₁ : Q₁ = []
    · have hR₁0 : R₁ = [] := by simp [R₁, hQ₁]
      have hf_not_int : e.fst ∉ intVerts M D.faces := by
        intro hint
        rw [hQ₁_def, vPathToBdy_of_int hconn root D hroot hint] at hQ₁
        exact List.cons_ne_nil _ _ hQ₁
      simp [P, hR₁0, hitBdy_of_not_int hconn root D hroot hf_not_int]
    · have hpos : 0 < Q₁.length := List.length_pos_of_ne_nil hQ₁
      have hget : P[0]'(by omega) = R₁[0]'(hR₁_len ▸ hpos) := by
        simp only [P, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      rw [hget, hR₁_get 0 hpos]
      simpa using hspec₁.2.2.2.2.1 hQ₁
  have hP_end : (P[P.length - 1]'(by omega)).snd = hitBdy hconn root D hroot e.snd := by
    by_cases hQ₂ : Q₂ = []
    · have hs_not_int : e.snd ∉ intVerts M D.faces := by
        intro hint
        rw [hQ₂_def, vPathToBdy_of_int hconn root D hroot hint] at hQ₂
        exact List.cons_ne_nil _ _ hQ₂
      have hget : P[P.length - 1]'(by omega) = e := by
        simp only [P, hQ₂, List.append_nil]
        have hidx : (R₁ ++ [e]).length - 1 = R₁.length := by simp
        simp only [hidx]
        rw [List.getElem_append_right le_rfl]
        simp
      rw [hget, hitBdy_of_not_int hconn root D hroot hs_not_int]
    · have hpos : 0 < Q₂.length := List.length_pos_of_ne_nil hQ₂
      have hget : P[P.length - 1]'(by omega) = Q₂[Q₂.length - 1]'(by omega) := by
        simp only [P]
        rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
        congr 1; simp [hR₁_len]; omega
      rw [hget]
      exact hspec₂.2.2.2.2.1 hQ₂
  have hP_chain : ∀ (i : ℕ) (hi : i + 1 < P.length),
      (P[i]'(by omega)).snd = P[i + 1].fst := by
    intro i hi
    by_cases h1 : i + 1 < Q₁.length
    · have g1 : P[i]'(by omega) = R₁[i]'(by omega) := by
        simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      have g2 : P[i + 1] = R₁[i + 1]'(by omega) := by
        simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      rw [g1, g2, hR₁_get i (by omega), hR₁_get (i + 1) h1]
      change (Q₁[Q₁.length - 1 - i]'(by omega)).fst =
        (Q₁[Q₁.length - 1 - (i + 1)]'(by omega)).snd
      have hch := hspec₁.2.2.1 (Q₁.length - 1 - (i + 1)) (by omega)
      have heq : Q₁.length - 1 - (i + 1) + 1 = Q₁.length - 1 - i := by omega
      simpa only [heq] using hch.symm
    · by_cases h2 : i + 1 = Q₁.length
      · have hpos : 0 < Q₁.length := by omega
        have hne₁ : Q₁ ≠ [] := List.ne_nil_of_length_pos hpos
        have g1 : P[i]'(by omega) = R₁[i]'(by omega) := by
          simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
        have g2 : P[i + 1] = e := by
          simp only [P]; rw [List.getElem_append_left (by simp [hR₁_len]; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [hR₁_len, h2]
        rw [g1, g2, hR₁_get i (by omega)]
        have hzero : Q₁.length - 1 - i = 0 := by omega
        change (Q₁[Q₁.length - 1 - i]'(by omega)).fst = e.fst
        simp only [hzero]
        exact hspec₁.2.2.2.1 hne₁
      · by_cases h3 : i = Q₁.length
        · have hpos₂ : 0 < Q₂.length := by omega
          have hne₂ : Q₂ ≠ [] := List.ne_nil_of_length_pos hpos₂
          have g1 : P[i]'(by omega) = e := by
            simp only [P]; rw [List.getElem_append_left (by simp [hR₁_len]; omega)]
            rw [List.getElem_append_right (by omega)]
            simp [hR₁_len, h3]
          have g2 : P[i + 1] = Q₂[0]'hpos₂ := by
            simp only [P]; rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
            congr 1; simp [hR₁_len, h3]
          rw [g1, g2]
          exact (hspec₂.2.2.2.1 hne₂).symm
        · have g1 : P[i]'(by omega) = Q₂[i - (Q₁.length + 1)]'(by omega) := by
            simp only [P]; rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
            congr 1; simp [hR₁_len]
          have g2 : P[i + 1] = Q₂[i - (Q₁.length + 1) + 1]'(by omega) := by
            simp only [P]; rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
            congr 1; simp [hR₁_len]; omega
          rw [g1, g2]
          exact hspec₂.2.2.1 (i - (Q₁.length + 1)) (by omega)
  have hP_int_mem : ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < P.length),
      P[i].fst ∈ vPathIntVerts hconn root D hroot e.fst ∨
      P[i].fst ∈ vPathIntVerts hconn root D hroot e.snd := by
    intro i hi0 hi
    by_cases h1 : i < Q₁.length
    · left
      have g : P[i] = R₁[i]'(hR₁_len ▸ h1) := by
        simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      rw [g, hR₁_get i h1]
      change (Q₁[Q₁.length - 1 - i]'(by omega)).snd ∈ vPathIntVerts hconn root D hroot e.fst
      have hch := hspec₁.2.2.1 (Q₁.length - 1 - i) (by omega)
      rw [hch]
      exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
        ⟨_, List.getElem_mem (by rw [← hQ₁_def]; omega), rfl⟩
    · by_cases h2 : i = Q₁.length
      · left
        have g : P[i] = e := by
          simp only [P]; rw [List.getElem_append_left (by simp [hR₁_len]; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [hR₁_len, h2]
        rw [g]
        have hne₁ : Q₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hhd := hspec₁.2.2.2.1 hne₁
        exact (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
          ⟨Q₁[0]'(List.length_pos_of_ne_nil hne₁), List.getElem_mem _, hhd⟩
      · right
        have g : P[i] = Q₂[i - (Q₁.length + 1)]'(by omega) := by
          simp only [P]; rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
          congr 1; simp [hR₁_len]
        rw [g]
        exact (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
          ⟨_, List.getElem_mem (by rw [← hQ₂_def]; omega), rfl⟩
  -- For `internal_nodup`, track which leg each internal index belongs to.
  have hleg₁ : ∀ (i : ℕ) (hi0 : 0 < i) (hi : i ≤ Q₁.length),
      ∃ j : ℕ, ∃ (hj : j < Q₁.length), j = Q₁.length - i ∧
        (P[i]'(by omega)).fst = Q₁[j].fst := by
    intro i hi0 hi
    refine ⟨Q₁.length - i, by omega, rfl, ?_⟩
    by_cases hlt : i < Q₁.length
    · have g : P[i]'(by omega) = R₁[i]'(hR₁_len ▸ hlt) := by
        simp only [P, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      rw [g, hR₁_get i hlt]
      change (Q₁[Q₁.length - 1 - i]'(by omega)).snd = (Q₁[Q₁.length - i]'(by omega)).fst
      have hch := hspec₁.2.2.1 (Q₁.length - 1 - i) (by omega)
      have heq : Q₁.length - 1 - i + 1 = Q₁.length - i := by omega
      simpa only [heq] using hch
    · have heq : i = Q₁.length := by omega
      have g : P[i]'(by omega) = e := by
        simp only [P]; rw [List.getElem_append_left (by simp [hR₁_len]; omega)]
        rw [List.getElem_append_right (by omega)]
        simp [hR₁_len, heq]
      rw [g]
      have hzero : Q₁.length - i = 0 := by omega
      simp only [hzero]
      exact (hspec₁.2.2.2.1 (List.ne_nil_of_length_pos (by omega))).symm
  have hleg₂ : ∀ (i : ℕ) (hgt : Q₁.length < i) (hi : i < P.length),
      P[i].fst = (Q₂[i - (Q₁.length + 1)]'(by omega)).fst := by
    intro i hgt hi
    have g : P[i] = Q₂[i - (Q₁.length + 1)]'(by omega) := by
      simp only [P]; rw [List.getElem_append_right (by simp [hR₁_len]; omega)]
      congr 1; simp [hR₁_len]
    rw [g]
  have hdisj : Disjoint (vPathIntVerts hconn root D hroot e.fst)
      (vPathIntVerts hconn root D hroot e.snd) :=
    vPathIntVerts_disjoint hconn root D hroot hne
  have hSP : IsSplitPath D P :=
    { ne_nil := by intro h; have := congrArg List.length h; simp [hP_len] at this
      mem_int := by
        intro d hd
        simp only [P, R₁, List.mem_append, List.mem_map, List.mem_reverse,
          List.mem_singleton] at hd
        rcases hd with (⟨d', hd', rfl⟩ | rfl) | hd'
        · exact intDarts_symm (hspec₁.2.1 d' hd').1
        · exact he
        · exact (hspec₂.2.1 d hd').1
      chain := hP_chain
      start_bdy := by
        rw [hP_start]; exact hspec₁.1 he_fst_V
      end_bdy := by
        rw [hP_end]; exact hspec₂.1 he_snd_V
      endpoints_ne := by
        rw [hP_start, hP_end]; exact hne
      internal_int := by
        intro i hi0 hi
        rcases hP_int_mem i hi0 hi with h1 | h2
        · exact (vPathIntVerts_subset_intVerts hconn root D hroot e.fst _ h1).1
        · exact (vPathIntVerts_subset_intVerts hconn root D hroot e.snd _ h2).1
      internal_nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        simp only [List.getElem_map, List.getElem_tail] at hab
        set i := a.val + 1
        set j := b.val + 1
        have hi0 : 0 < i := Nat.succ_pos a.val
        have hj0 : 0 < j := Nat.succ_pos b.val
        have hi : i < P.length := by have := a.isLt; simp at this; omega
        have hj : j < P.length := by have := b.isLt; simp at this; omega
        have hij : P[i].fst = P[j].fst := hab
        apply Fin.ext
        by_cases h1i : i ≤ Q₁.length <;> by_cases h1j : j ≤ Q₁.length
        · obtain ⟨ki, hki, hki_eq, hpi⟩ := hleg₁ i hi0 h1i
          obtain ⟨kj, hkj, hkj_eq, hpj⟩ := hleg₁ j hj0 h1j
          rw [hpi, hpj] at hij
          rcases lt_trichotomy ki kj with hlt | heq | hgt
          · have := hspec₁.2.2.2.2.2 ki kj hki hkj hlt; rw [hij] at this; omega
          · omega
          · have := hspec₁.2.2.2.2.2 kj ki hkj hki hgt; rw [hij] at this; omega
        · obtain ⟨ki, hki, _, hpi⟩ := hleg₁ i hi0 h1i
          have hpj := hleg₂ j (by omega) hj
          have hm1 : P[i].fst ∈ vPathIntVerts hconn root D hroot e.fst :=
            (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
              ⟨_, List.getElem_mem hki, hpi.symm⟩
          have hm2 : P[j].fst ∈ vPathIntVerts hconn root D hroot e.snd :=
            (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
              ⟨_, List.getElem_mem (by rw [← hQ₂_def]; omega), hpj.symm⟩
          exact (Finset.disjoint_left.mp hdisj hm1 (hij ▸ hm2)).elim
        · obtain ⟨kj, hkj, _, hpj⟩ := hleg₁ j hj0 h1j
          have hpi := hleg₂ i (by omega) hi
          have hm1 : P[j].fst ∈ vPathIntVerts hconn root D hroot e.fst :=
            (mem_vPathIntVerts_iff hconn root D hroot e.fst _).mpr
              ⟨_, List.getElem_mem hkj, hpj.symm⟩
          have hm2 : P[i].fst ∈ vPathIntVerts hconn root D hroot e.snd :=
            (mem_vPathIntVerts_iff hconn root D hroot e.snd _).mpr
              ⟨_, List.getElem_mem (by rw [← hQ₂_def]; omega), hpi.symm⟩
          exact (Finset.disjoint_left.mp hdisj hm1 (hij.symm ▸ hm2)).elim
        · have hpi := hleg₂ i (by omega) hi
          have hpj := hleg₂ j (by omega) hj
          rw [hpi, hpj] at hij
          rcases lt_trichotomy (i - (Q₁.length + 1)) (j - (Q₁.length + 1)) with hlt | heq | hgt
          · have := hspec₂.2.2.2.2.2 (i - (Q₁.length + 1)) (j - (Q₁.length + 1))
              (by omega) (by omega) hlt
            rw [hij] at this; omega
          · omega
          · have := hspec₂.2.2.2.2.2 (j - (Q₁.length + 1)) (i - (Q₁.length + 1))
              (by omega) (by omega) hgt
            rw [hij] at this; omega }
  exact ⟨hSP, fun _ ↦ hP_start, fun _ ↦ hP_end, hP_int_mem⟩

end VerticalPaths

/-! ### 4. Boundary Arc Decompositions, Cycle Splits, and Sperner Sums -/

section ArcDecompositions

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Cyclic chain condition for a nonempty duplicate-free list of darts. -/
@[expose] def IsBdyCycle {M : PlanarMap T} (D : Disk M) (L : List T.Dart) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ d, d ∈ L ↔ d ∈ bdyDarts M D.faces) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      L[i].snd = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst

theorem IsBdyCycle.rotate_append {M : PlanarMap T} {D : Disk M} {L₁ L₂ : List T.Dart}
    (h : IsBdyCycle D (L₁ ++ L₂)) : IsBdyCycle D (L₂ ++ L₁) := by
  obtain ⟨hne, hnod, hmem, hch⟩ := h
  have hlen : (L₂ ++ L₁).length = (L₁ ++ L₂).length := by simp [Nat.add_comm]
  refine ⟨by intro h0; apply hne; simp only [List.append_eq_nil_iff] at h0 ⊢; exact h0.symm,
    List.nodup_append_comm.mp hnod,
    fun d ↦ by rw [List.mem_append, or_comm, ← List.mem_append]; exact hmem d, ?_⟩
  intro i hi
  have hpos : 0 < (L₁ ++ L₂).length := by omega
  have hget : ∀ (j : ℕ) (hj : j < (L₂ ++ L₁).length),
      (L₂ ++ L₁)[j] =
        (L₁ ++ L₂)[(j + L₁.length) % (L₁ ++ L₂).length]'(Nat.mod_lt _ hpos) := by
    intro j hj
    by_cases hj2 : j < L₂.length
    · rw [List.getElem_append_left hj2]
      have hmod : (j + L₁.length) % (L₁ ++ L₂).length = L₁.length + j := by
        rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
      simp only [hmod]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · rw [List.getElem_append_right (by omega)]
      have hmod : (j + L₁.length) % (L₁ ++ L₂).length = j - L₂.length := by
        have hsub : j + L₁.length = (j - L₂.length) + (L₁ ++ L₂).length := by simp; omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at hj; omega)]
      simp only [hmod]
      rw [List.getElem_append_left (by simp at hj; omega)]
  rw [hget i hi, hget ((i + 1) % (L₂ ++ L₁).length) (Nat.mod_lt _ (by omega))]
  have hstep := hch ((i + L₁.length) % (L₁ ++ L₂).length) (Nat.mod_lt _ hpos)
  rw [hstep]
  have hidx : ((i + L₁.length) % (L₁ ++ L₂).length + 1) % (L₁ ++ L₂).length =
      ((i + 1) % (L₂ ++ L₁).length + L₁.length) % (L₁ ++ L₂).length := by
    rw [hlen, Nat.mod_add_mod, Nat.add_comm ((i + 1) % _), Nat.add_mod_mod]
    congr 1; omega
  simp only [hidx]

/-- **Exact Boundary-Cycle Split Theorem**: given a disk `D`, a split path `P`, the two child
disks `(D₁, D₂, B₁, B₂)` from `Disk.splitAlongPath`, and a split of `D`'s boundary cycle into
two nonempty cyclic arcs `S_uv` (starting at `P[0].fst`) and `S_vu` (starting at `P[k-1].snd`),
we have `B₁ = S_vu`, `B₂ = S_uv`, `IsBdyCycle D₁ (S_vu ++ P)`, and
`IsBdyCycle D₂ (S_uv ++ P.reverse.map Dart.symm)`. -/
theorem bdyCycle_split_sides {M : PlanarMap T} {D D₁ D₂ : Disk M}
    {P S_uv S_vu : List T.Dart} {B₁ B₂ : Finset T.Dart}
    (hP : IsSplitPath D P)
    (hdisjB : Disjoint B₁ B₂)
    (hunionB : ∀ d, d ∈ B₁ ∨ d ∈ B₂ ↔ d ∈ bdyDarts M D.faces)
    (hbdy₁ : ∀ d, d ∈ bdyDarts M D₁.faces ↔ d ∈ B₁ ∨ d ∈ P)
    (hbdy₂ : ∀ d, d ∈ bdyDarts M D₂.faces ↔ d ∈ B₂ ∨ d.symm ∈ P)
    (hcyc : IsBdyCycle D (S_uv ++ S_vu))
    (huv_ne : S_uv ≠ []) (hvu_ne : S_vu ≠ [])
    (huv_fst : (S_uv[0]'(List.length_pos_of_ne_nil huv_ne)).fst =
      (P[0]'(List.length_pos_of_ne_nil hP.ne_nil)).fst)
    (hvu_fst : (S_vu[0]'(List.length_pos_of_ne_nil hvu_ne)).fst =
      (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP.ne_nil; omega)).snd) :
    (∀ d, d ∈ B₁ ↔ d ∈ S_vu) ∧
    (∀ d, d ∈ B₂ ↔ d ∈ S_uv) ∧
    IsBdyCycle D₁ (S_vu ++ P) ∧
    IsBdyCycle D₂ (S_uv ++ P.reverse.map Dart.symm) := by
  have hk : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
  have hlen_uv : 0 < S_uv.length := List.length_pos_of_ne_nil huv_ne
  have hlen_vu : 0 < S_vu.length := List.length_pos_of_ne_nil hvu_ne
  set u := P[0].fst
  set v := P[P.length - 1].snd
  have huv_ne_v : u ≠ v := hP.endpoints_ne
  -- Helper: no dart in `P` has `.fst = v` or `.fst ∈ bdyVerts \ {u}`.
  have hP_fst_not_bdy_ne_u : ∀ d ∈ P, d.fst ∈ bdyVerts M D.faces → d.fst = u := by
    intro d hd hbdy
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd
    cases r with
    | zero => rfl
    | succ r' =>
      exact (((mem_intVerts_iff M D.faces _).mp
        (hP.internal_int (r' + 1) (Nat.succ_pos r') hr)).2 hbdy).elim
  have hPrev_fst_not_bdy_ne_v :
      ∀ d ∈ P, d.symm.fst ∈ bdyVerts M D.faces → d.symm.fst = v := by
    intro d hd hbdy
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd
    by_cases hlast : r = P.length - 1
    · subst hlast; rfl
    · have hch := hP.chain r (by omega)
      have hint := hP.internal_int (r + 1) (Nat.succ_pos r) (by omega)
      have : P[r].symm.fst = P[r + 1].fst := hch
      exact (((mem_intVerts_iff M D.faces _).mp hint).2 (this ▸ hbdy)).elim
  -- Step 1: every dart of `S_vu` lies in `B₁` by walking along `D₁`'s boundary cycle.
  obtain ⟨L₁, hL₁_ne, _, hL₁_mem, hL₁_ch⟩ := D₁.exists_bdyCycleList
  have hSvu_B₁ : ∀ (i : ℕ) (hi : i < S_vu.length), S_vu[i] ∈ B₁ := by
    intro i
    induction i with
    | zero =>
      intro _
      have hlast_L₁ : P[P.length - 1] ∈ L₁ :=
        (hL₁_mem _).mpr ((hbdy₁ _).mpr (Or.inr (List.getElem_mem (by omega))))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hlast_L₁
      set nxt := L₁[(idx + 1) % L₁.length]'(Nat.mod_lt _ (by omega))
      have hnxt_fst : nxt.fst = v := by rw [← hL₁_ch idx hidx, hidx_eq]
      have hnxt_bdy₁ : nxt ∈ bdyDarts M D₁.faces := (hL₁_mem nxt).mp (List.getElem_mem _)
      rcases (hbdy₁ nxt).mp hnxt_bdy₁ with hnxt_B₁ | hnxt_P
      · have hnxt_D : nxt ∈ bdyDarts M D.faces := (hunionB nxt).mp (Or.inl hnxt_B₁)
        have hvu0_D : S_vu[0] ∈ bdyDarts M D.faces :=
          (hcyc.2.2.1 _).mp (List.mem_append_right _ (List.getElem_mem hlen_vu))
        have heq : S_vu[0] = nxt :=
          D.bdy_fst_inj S_vu[0] nxt hvu0_D hnxt_D (hvu_fst.trans hnxt_fst.symm)
        exact heq ▸ hnxt_B₁
      · exact (huv_ne_v (hP_fst_not_bdy_ne_u nxt hnxt_P (hnxt_fst ▸ hP.end_bdy)
          |>.symm.trans hnxt_fst)).elim
    | succ i ih =>
      intro hi
      have hprev_B₁ : S_vu[i] ∈ B₁ := ih (by omega)
      have hprev_L₁ : S_vu[i] ∈ L₁ := (hL₁_mem _).mpr ((hbdy₁ _).mpr (Or.inl hprev_B₁))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hprev_L₁
      set nxt := L₁[(idx + 1) % L₁.length]'(Nat.mod_lt _ (by omega))
      have hch_vu : S_vu[i].snd = S_vu[i + 1].fst := by
        have h1 := hcyc.2.2.2 (S_uv.length + i) (by simp; omega)
        have hm : (S_uv.length + i + 1) % (S_uv ++ S_vu).length = S_uv.length + (i + 1) := by
          rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
        simp only [hm] at h1
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h1
        simpa using h1
      have hnxt_fst : nxt.fst = S_vu[i + 1].fst := by rw [← hL₁_ch idx hidx, hidx_eq, hch_vu]
      have hsui_D : S_vu[i + 1] ∈ bdyDarts M D.faces :=
        (hcyc.2.2.1 _).mp (List.mem_append_right _ (List.getElem_mem hi))
      have hnxt_bdy₁ : nxt ∈ bdyDarts M D₁.faces := (hL₁_mem nxt).mp (List.getElem_mem _)
      rcases (hbdy₁ nxt).mp hnxt_bdy₁ with hnxt_B₁ | hnxt_P
      · have hnxt_D : nxt ∈ bdyDarts M D.faces := (hunionB nxt).mp (Or.inl hnxt_B₁)
        have heq : S_vu[i + 1] = nxt :=
          D.bdy_fst_inj S_vu[i + 1] nxt hsui_D hnxt_D hnxt_fst.symm
        exact heq ▸ hnxt_B₁
      · exfalso
        have hfst_u : nxt.fst = u :=
          hP_fst_not_bdy_ne_u nxt hnxt_P
            (hnxt_fst ▸ (mem_bdyVerts_iff M D.faces _).mpr ⟨S_vu[i + 1], hsui_D, rfl⟩)
        have huv0_D : S_uv[0] ∈ bdyDarts M D.faces :=
          (hcyc.2.2.1 _).mp (List.mem_append_left _ (List.getElem_mem hlen_uv))
        have heq : S_vu[i + 1] = S_uv[0] :=
          D.bdy_fst_inj S_vu[i + 1] S_uv[0] hsui_D huv0_D
            (hnxt_fst.symm.trans (hfst_u.trans huv_fst.symm))
        exact List.disjoint_of_nodup_append hcyc.2.1 (List.getElem_mem hlen_uv)
          (heq ▸ List.getElem_mem hi)
  -- Step 2: symmetrically, every dart of `S_uv` lies in `B₂`.
  obtain ⟨L₂, hL₂_ne, _, hL₂_mem, hL₂_ch⟩ := D₂.exists_bdyCycleList
  have hSuv_B₂ : ∀ (i : ℕ) (hi : i < S_uv.length), S_uv[i] ∈ B₂ := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0_L₂ : P[0].symm ∈ L₂ :=
        (hL₂_mem _).mpr ((hbdy₂ _).mpr (Or.inr (by simp)))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem h0_L₂
      set nxt := L₂[(idx + 1) % L₂.length]'(Nat.mod_lt _ (by omega))
      have hnxt_fst : nxt.fst = u := by rw [← hL₂_ch idx hidx, hidx_eq]; rfl
      have hnxt_bdy₂ : nxt ∈ bdyDarts M D₂.faces := (hL₂_mem nxt).mp (List.getElem_mem _)
      rcases (hbdy₂ nxt).mp hnxt_bdy₂ with hnxt_B₂ | hnxt_P
      · have hnxt_D : nxt ∈ bdyDarts M D.faces := (hunionB nxt).mp (Or.inr hnxt_B₂)
        have huv0_D : S_uv[0] ∈ bdyDarts M D.faces :=
          (hcyc.2.2.1 _).mp (List.mem_append_left _ (List.getElem_mem hlen_uv))
        have heq : S_uv[0] = nxt :=
          D.bdy_fst_inj S_uv[0] nxt huv0_D hnxt_D (huv_fst.trans hnxt_fst.symm)
        exact heq ▸ hnxt_B₂
      · have hfst_v : nxt.fst = v := by
          have := hPrev_fst_not_bdy_ne_v nxt.symm hnxt_P (by simpa [hnxt_fst] using hP.start_bdy)
          simpa using this
        exact (huv_ne_v (hnxt_fst.symm.trans hfst_v)).elim
    | succ i ih =>
      intro hi
      have hprev_B₂ : S_uv[i] ∈ B₂ := ih (by omega)
      have hprev_L₂ : S_uv[i] ∈ L₂ := (hL₂_mem _).mpr ((hbdy₂ _).mpr (Or.inl hprev_B₂))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hprev_L₂
      set nxt := L₂[(idx + 1) % L₂.length]'(Nat.mod_lt _ (by omega))
      have hch_uv : S_uv[i].snd = S_uv[i + 1].fst := by
        have h1 := hcyc.2.2.2 i (by simp; omega)
        have hm : (i + 1) % (S_uv ++ S_vu).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hm] at h1
        rw [List.getElem_append_left (by omega), List.getElem_append_left hi] at h1
        exact h1
      have hnxt_fst : nxt.fst = S_uv[i + 1].fst := by rw [← hL₂_ch idx hidx, hidx_eq, hch_uv]
      have hsui_D : S_uv[i + 1] ∈ bdyDarts M D.faces :=
        (hcyc.2.2.1 _).mp (List.mem_append_left _ (List.getElem_mem hi))
      have hnxt_bdy₂ : nxt ∈ bdyDarts M D₂.faces := (hL₂_mem nxt).mp (List.getElem_mem _)
      rcases (hbdy₂ nxt).mp hnxt_bdy₂ with hnxt_B₂ | hnxt_P
      · have hnxt_D : nxt ∈ bdyDarts M D.faces := (hunionB nxt).mp (Or.inr hnxt_B₂)
        have heq : S_uv[i + 1] = nxt :=
          D.bdy_fst_inj S_uv[i + 1] nxt hsui_D hnxt_D hnxt_fst.symm
        exact heq ▸ hnxt_B₂
      · exfalso
        have hfst_v : nxt.fst = v := by
          have := hPrev_fst_not_bdy_ne_v nxt.symm hnxt_P
            (by simpa [hnxt_fst] using
              (mem_bdyVerts_iff M D.faces _).mpr ⟨S_uv[i + 1], hsui_D, rfl⟩)
          simpa using this
        have hvu0_D : S_vu[0] ∈ bdyDarts M D.faces :=
          (hcyc.2.2.1 _).mp (List.mem_append_right _ (List.getElem_mem hlen_vu))
        have heq : S_uv[i + 1] = S_vu[0] :=
          D.bdy_fst_inj S_uv[i + 1] S_vu[0] hsui_D hvu0_D
            (hnxt_fst.symm.trans (hfst_v.trans hvu_fst.symm))
        exact List.disjoint_of_nodup_append hcyc.2.1 (List.getElem_mem hi)
          (heq ▸ List.getElem_mem hlen_vu)
  -- Step 3: conclude exact set equalities `B₁ = S_vu`, `B₂ = S_uv`.
  have hB₁_iff : ∀ d, d ∈ B₁ ↔ d ∈ S_vu := by
    intro d
    constructor
    · intro hd
      rcases List.mem_append.mp ((hcyc.2.2.1 d).mpr ((hunionB d).mp (Or.inl hd))) with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
        exact (Finset.disjoint_left.mp hdisjB hd (hSuv_B₂ i hi)).elim
      · exact h2
    · intro hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      exact hSvu_B₁ i hi
  have hB₂_iff : ∀ d, d ∈ B₂ ↔ d ∈ S_uv := by
    intro d
    constructor
    · intro hd
      rcases List.mem_append.mp ((hcyc.2.2.1 d).mpr ((hunionB d).mp (Or.inr hd))) with h1 | h2
      · exact h1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
        exact (Finset.disjoint_right.mp hdisjB hd (hSvu_B₁ i hi)).elim
    · intro hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      exact hSuv_B₂ i hi
  -- Step 4: verify `IsBdyCycle D₁ (S_vu ++ P)` and `IsBdyCycle D₂ (S_uv ++ P.reverse.map symm)`.
  have hP_nodup : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    exact Fin.ext (hP.dart_injective i.isLt j.isLt hij)
  have hP_disj_bdy : ∀ d ∈ P, d ∉ bdyDarts M D.faces := fun d hd hb ↦
    ((mem_bdyDarts_iff M D.faces d).mp hb).2 ((mem_intDarts_iff M D.faces d).mp (hP.mem_int d hd)).2
  have hPrev_disj_bdy : ∀ d ∈ P.reverse.map Dart.symm, d ∉ bdyDarts M D.faces := by
    intro d hd hb
    rw [List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    rw [List.mem_reverse] at hd'
    exact ((mem_bdyDarts_iff M D.faces d'.symm).mp hb).2
      (by simpa using ((mem_intDarts_iff M D.faces d').mp (hP.mem_int d' hd')).1)
  have hSvu_last_snd : (S_vu[S_vu.length - 1]'(by omega)).snd = u := by
    have h1 := hcyc.2.2.2 (S_uv.length + (S_vu.length - 1)) (by simp; omega)
    have hm : (S_uv.length + (S_vu.length - 1) + 1) % (S_uv ++ S_vu).length = 0 := by
      have : S_uv.length + (S_vu.length - 1) + 1 = (S_uv ++ S_vu).length := by simp; omega
      rw [this, Nat.mod_self]
    simp only [hm] at h1
    rw [List.getElem_append_right (by omega), List.getElem_append_left hlen_uv] at h1
    simpa [huv_fst] using h1
  have hSuv_last_snd : (S_uv[S_uv.length - 1]'(by omega)).snd = v := by
    have h1 := hcyc.2.2.2 (S_uv.length - 1) (by simp; omega)
    have hm : (S_uv.length - 1 + 1) % (S_uv ++ S_vu).length = S_uv.length := by
      have : S_uv.length - 1 + 1 = S_uv.length := by omega
      rw [this, Nat.mod_eq_of_lt (by simp; omega)]
    simp only [hm] at h1
    rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at h1
    simpa [hvu_fst] using h1
  refine ⟨hB₁_iff, hB₂_iff, ?_, ?_⟩
  · refine ⟨by intro h; simp [hvu_ne] at h, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨(List.nodup_append.mp hcyc.2.1).2.1, hP_nodup, fun a ha b hb heq ↦
        hP_disj_bdy b hb (heq ▸ (hcyc.2.2.1 a).mp (List.mem_append_right _ ha))⟩
    · intro d
      rw [hbdy₁ d, hB₁_iff d, List.mem_append]
    · intro i hi
      by_cases h1 : i + 1 < S_vu.length
      · rw [List.getElem_append_left (by omega)]
        have hm : (i + 1) % (S_vu ++ P).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hm]; rw [List.getElem_append_left h1]
        have hc' := hcyc.2.2.2 (S_uv.length + i) (by simp; omega)
        have hm' : (S_uv.length + i + 1) % (S_uv ++ S_vu).length = S_uv.length + (i + 1) := by
          rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
        simp only [hm'] at hc'
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hc'
        simpa using hc'
      · by_cases h2 : i + 1 = S_vu.length
        · have heq : i = S_vu.length - 1 := by omega
          rw [List.getElem_append_left (by omega)]
          have hm : (i + 1) % (S_vu ++ P).length = S_vu.length := by
            rw [h2, Nat.mod_eq_of_lt (by simp; omega)]
          simp only [hm]; rw [List.getElem_append_right le_rfl]
          simpa [heq] using hSvu_last_snd
        · by_cases h3 : i + 1 < (S_vu ++ P).length
          · rw [List.getElem_append_right (by omega)]
            have hm : (i + 1) % (S_vu ++ P).length = i + 1 := Nat.mod_eq_of_lt h3
            simp only [hm]; rw [List.getElem_append_right (by omega)]
            have hch := hP.chain (i - S_vu.length) (by simp at h3; omega)
            have hidx : i - S_vu.length + 1 = i + 1 - S_vu.length := by omega
            simpa only [hidx] using hch
          · have heq : i - S_vu.length = P.length - 1 := by simp at hi h3; omega
            rw [List.getElem_append_right (by omega)]
            have hm : (i + 1) % (S_vu ++ P).length = 0 := by
              have : i + 1 = (S_vu ++ P).length := by omega
              rw [this, Nat.mod_self]
            simp only [hm]; rw [List.getElem_append_left hlen_vu]
            simpa [heq] using hvu_fst.symm
  · set Q := P.reverse.map Dart.symm
    have hQ_len : Q.length = P.length := by simp [Q]
    have hQ_get : ∀ (j : ℕ) (hj : j < P.length),
        Q[j]'(hQ_len ▸ hj) = (P[P.length - 1 - j]'(by omega)).symm := by
      intro j hj; simp only [Q, List.getElem_map, List.getElem_reverse]
    refine ⟨by intro h; simp [huv_ne] at h, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(List.nodup_append.mp hcyc.2.1).1,
        (List.nodup_reverse.mpr hP_nodup).map fun a b h ↦ by
          rw [← Dart.symm_symm a, ← Dart.symm_symm b, h],
        fun a ha b hb heq ↦
          hPrev_disj_bdy b hb (heq ▸ (hcyc.2.2.1 a).mp (List.mem_append_left _ ha))⟩
    · intro d
      rw [hbdy₂ d, hB₂_iff d, List.mem_append]
      have : d ∈ Q ↔ d.symm ∈ P := by
        simp only [Q, List.mem_map, List.mem_reverse]
        exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ by simpa using hx,
          fun hd ↦ ⟨d.symm, hd, Dart.symm_symm d⟩⟩
      rw [this]
    · intro i hi
      by_cases h1 : i + 1 < S_uv.length
      · rw [List.getElem_append_left (by omega)]
        have hm : (i + 1) % (S_uv ++ Q).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hm]; rw [List.getElem_append_left h1]
        have hc' := hcyc.2.2.2 i (by simp; omega)
        have hm' : (i + 1) % (S_uv ++ S_vu).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hm'] at hc'
        rw [List.getElem_append_left (by omega), List.getElem_append_left h1] at hc'
        exact hc'
      · by_cases h2 : i + 1 = S_uv.length
        · have heq : i = S_uv.length - 1 := by omega
          rw [List.getElem_append_left (by omega)]
          have hm : (i + 1) % (S_uv ++ Q).length = S_uv.length := by
            rw [h2, Nat.mod_eq_of_lt (by simp [hQ_len]; omega)]
          simp only [hm]; rw [List.getElem_append_right le_rfl]
          have h0 : S_uv.length - S_uv.length = 0 := Nat.sub_self _
          simp only [h0, hQ_get 0 hk]
          simpa [heq] using hSuv_last_snd
        · by_cases h3 : i + 1 < (S_uv ++ Q).length
          · rw [List.getElem_append_right (by omega)]
            have hm : (i + 1) % (S_uv ++ Q).length = i + 1 := Nat.mod_eq_of_lt h3
            simp only [hm]; rw [List.getElem_append_right (by omega)]
            rw [hQ_get (i - S_uv.length) (by simp [hQ_len] at h3; omega),
              hQ_get (i + 1 - S_uv.length) (by simp [hQ_len] at h3; omega)]
            have hch := hP.chain (P.length - 1 - (i + 1 - S_uv.length))
              (by simp [hQ_len] at h3; omega)
            have heq : P.length - 1 - (i + 1 - S_uv.length) + 1 =
                P.length - 1 - (i - S_uv.length) := by simp [hQ_len] at h3; omega
            change (P[P.length - 1 - (i - S_uv.length)]'(by omega)).fst =
              (P[P.length - 1 - (i + 1 - S_uv.length)]'(by omega)).snd
            simpa only [heq] using hch.symm
          · rw [List.getElem_append_right (by omega)]
            have hm : (i + 1) % (S_uv ++ Q).length = 0 := by
              have : i + 1 = (S_uv ++ Q).length := by omega
              rw [this, Nat.mod_self]
            simp only [hm]; rw [List.getElem_append_left hlen_uv]
            have hlast : i - S_uv.length = P.length - 1 := by simp [hQ_len] at hi h3; omega
            rw [hQ_get (i - S_uv.length) (by omega)]
            have hzero : P.length - 1 - (i - S_uv.length) = 0 := by omega
            change (P[P.length - 1 - (i - S_uv.length)]'(by omega)).fst = S_uv[0].fst
            simp only [hzero]
            exact huv_fst.symm

/-- A cyclic decomposition of a disk boundary into `m ≥ 1` nonempty contiguous dart arcs paired
with `m` pairwise-disjoint nonempty boundary bags disjoint from `intVerts M D.faces`. -/
structure ArcDecomp {M : PlanarMap T} (D : Disk M) where
  /-- Contiguous boundary dart arcs partitioning the boundary cycle of `D`. -/
  arcs : List (List T.Dart)
  /-- Pairwise-disjoint nonempty boundary vertex bags corresponding to `arcs`. -/
  bags : List (Finset V)
  len_eq : arcs.length = bags.length
  arcs_ne_nil : arcs ≠ []
  each_ne_nil : ∀ a ∈ arcs, a ≠ []
  bdy_cycle : IsBdyCycle D arcs.flatten
  bags_nodup : bags.Nodup
  bags_disj : bags.Pairwise _root_.Disjoint
  bags_nonempty : ∀ B ∈ bags, B.Nonempty
  bags_disj_int : ∀ B ∈ bags, ∀ v ∈ B, v ∉ intVerts M D.faces
  arc_fst_mem : ∀ (i : ℕ) (hi : i < arcs.length) (d : T.Dart),
    d ∈ arcs[i] → d.fst ∈ bags[i]'(len_eq ▸ hi)

namespace ArcDecomp

variable {M : PlanarMap T} {D : Disk M}

/-- Number of boundary arcs/bags in `AD`. -/
@[expose] def size (AD : ArcDecomp D) : ℕ := AD.arcs.length

theorem size_pos (AD : ArcDecomp D) : 0 < AD.size :=
  List.length_pos_of_ne_nil AD.arcs_ne_nil

/-- Every boundary vertex of `D` belongs to some boundary bag `AD.bags[i]`. -/
theorem exists_bag_of_mem_bdyVerts (AD : ArcDecomp D) {v : V} (hv : v ∈ bdyVerts M D.faces) :
    ∃ (i : ℕ) (hi : i < AD.arcs.length), v ∈ AD.bags[i]'(AD.len_eq ▸ hi) := by
  obtain ⟨d, hd, rfl⟩ := (mem_bdyVerts_iff M D.faces v).mp hv
  obtain ⟨a, ha, hda⟩ := List.mem_flatten.mp ((AD.bdy_cycle.2.2.1 d).mpr hd)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨i, hi, AD.arc_fst_mem i hi d hda⟩

/-- Two boundary bags at distinct indices are disjoint. -/
theorem bags_disjoint_of_ne (AD : ArcDecomp D) {i j : ℕ}
    (hi : i < AD.bags.length) (hj : j < AD.bags.length) (hne : i ≠ j) :
    Disjoint AD.bags[i] AD.bags[j] := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp AD.bags_disj i j hi hj hlt
  · exact (List.pairwise_iff_getElem.mp AD.bags_disj j i hj hi hgt).symm

/-- Canonical boundary color `Fin AD.arcs.length` of any vertex (unique arc index on `bdyVerts`). -/
noncomputable def bdyColor (AD : ArcDecomp D) (v : V) : Fin AD.arcs.length := by
  classical
  exact if hv : v ∈ bdyVerts M D.faces then
    ⟨Classical.choose (AD.exists_bag_of_mem_bdyVerts hv),
      (Classical.choose_spec (AD.exists_bag_of_mem_bdyVerts hv)).1⟩
  else ⟨0, AD.size_pos⟩

theorem bdyColor_eq_of_mem_bag (AD : ArcDecomp D) {v : V} (hv : v ∈ bdyVerts M D.faces)
    {i : ℕ} (hi : i < AD.arcs.length) (hmem : v ∈ AD.bags[i]'(AD.len_eq ▸ hi)) :
    AD.bdyColor v = ⟨i, hi⟩ := by
  classical
  unfold bdyColor
  simp only [hv, ↓reduceDIte]
  have hspec := Classical.choose_spec (AD.exists_bag_of_mem_bdyVerts hv)
  by_contra hne
  have hval : Classical.choose (AD.exists_bag_of_mem_bdyVerts hv) ≠ i :=
    fun h ↦ hne (Fin.ext h)
  have hlen := AD.len_eq
  have hdisj := AD.bags_disjoint_of_ne (by have := hspec.1; omega) (by omega) hval
  exact Finset.disjoint_left.mp hdisj hspec.2 hmem

theorem bdyColor_fst_of_mem_arc (AD : ArcDecomp D) {i : ℕ} (hi : i < AD.arcs.length)
    {d : T.Dart} (hd : d ∈ AD.arcs[i]) : AD.bdyColor d.fst = ⟨i, hi⟩ := by
  have hdb : d ∈ bdyDarts M D.faces :=
    (AD.bdy_cycle.2.2.1 d).mp (List.mem_flatten.mpr ⟨AD.arcs[i], List.getElem_mem hi, hd⟩)
  exact AD.bdyColor_eq_of_mem_bag ((mem_bdyVerts_iff M D.faces _).mpr ⟨d, hdb, rfl⟩)
    hi (AD.arc_fst_mem i hi d hd)

/-- Cyclic rotation of an `ArcDecomp` by `k` positions. -/
def rotate (AD : ArcDecomp D) (k : ℕ) : ArcDecomp D := by
  let r := k % AD.arcs.length
  have hr_lt : r < AD.arcs.length := Nat.mod_lt k AD.size_pos
  have hr_bags : r < AD.bags.length := AD.len_eq ▸ hr_lt
  refine
    { arcs := AD.arcs.drop r ++ AD.arcs.take r
      bags := AD.bags.drop r ++ AD.bags.take r
      len_eq := by simp [AD.len_eq]
      arcs_ne_nil := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
        omega
      each_ne_nil := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact AD.each_ne_nil a (List.mem_of_mem_drop h1)
        · exact AD.each_ne_nil a (List.mem_of_mem_take h2)
      bdy_cycle := by
        rw [List.flatten_append]
        have horig : (AD.arcs.take r).flatten ++ (AD.arcs.drop r).flatten = AD.arcs.flatten := by
          rw [← List.flatten_append, List.take_append_drop]
        exact IsBdyCycle.rotate_append (horig.symm ▸ AD.bdy_cycle)
      bags_nodup := by
        rw [List.nodup_append_comm, List.take_append_drop]
        exact AD.bags_nodup
      bags_disj := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hlen : (AD.bags.drop r ++ AD.bags.take r).length = AD.bags.length := by
          simp; omega
        have hget : ∀ (t : ℕ) (ht : t < (AD.bags.drop r ++ AD.bags.take r).length),
            (AD.bags.drop r ++ AD.bags.take r)[t] =
              AD.bags[(t + r) % AD.bags.length]'(Nat.mod_lt _ (by omega)) := by
          intro t ht
          by_cases h1 : t < (AD.bags.drop r).length
          · rw [List.getElem_append_left h1, List.getElem_drop]
            have hm : (t + r) % AD.bags.length = r + t := by
              rw [Nat.mod_eq_of_lt (by simp at h1; omega)]; omega
            simp only [hm]
          · rw [List.getElem_append_right (by omega), List.getElem_take]
            have hm : (t + r) % AD.bags.length = t - (AD.bags.drop r).length := by
              have hsub : t + r = (t - (AD.bags.drop r).length) + AD.bags.length := by
                simp at h1 ⊢; omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at ht h1 ⊢; omega)]
            simp only [hm]
        rw [hget i hi, hget j hj]
        have hne : (i + r) % AD.bags.length ≠ (j + r) % AD.bags.length := by
          intro heq
          have h1 : (i + r) % AD.bags.length =
              if i + r < AD.bags.length then i + r else i + r - AD.bags.length := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs =>
                rw [show i + r = (i + r - AD.bags.length) + AD.bags.length by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (j + r) % AD.bags.length =
              if j + r < AD.bags.length then j + r else j + r - AD.bags.length := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs =>
                rw [show j + r = (j + r - AD.bags.length) + AD.bags.length by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at heq
          split_ifs at heq <;> omega
        exact AD.bags_disjoint_of_ne _ _ hne
      bags_nonempty := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_nonempty B (List.mem_of_mem_drop h1)
        · exact AD.bags_nonempty B (List.mem_of_mem_take h2)
      bags_disj_int := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_disj_int B (List.mem_of_mem_drop h1)
        · exact AD.bags_disj_int B (List.mem_of_mem_take h2)
      arc_fst_mem := by
        intro i hi d hd
        have hlen_d : (AD.arcs.drop r).length = (AD.bags.drop r).length := by simp [AD.len_eq]
        by_cases h1 : i < (AD.arcs.drop r).length
        · rw [List.getElem_append_left h1, List.getElem_drop] at hd
          rw [List.getElem_append_left (hlen_d ▸ h1), List.getElem_drop]
          exact AD.arc_fst_mem (r + i) (by simp at h1; omega) d hd
        · rw [List.getElem_append_right (by omega), List.getElem_take] at hd
          rw [List.getElem_append_right (by omega), List.getElem_take]
          have hidx : i - (AD.bags.drop r).length = i - (AD.arcs.drop r).length := by rw [hlen_d]
          simp only [hidx]
          exact AD.arc_fst_mem (i - (AD.arcs.drop r).length) (by simp at hi h1 ⊢; omega) d hd }

@[simp]
theorem rotate_size (AD : ArcDecomp D) (k : ℕ) : (AD.rotate k).arcs.length = AD.arcs.length := by
  have hr_le : k % AD.arcs.length ≤ AD.arcs.length := le_of_lt (Nat.mod_lt k AD.size_pos)
  simp only [rotate, List.length_append, List.length_drop, List.length_take]
  omega

theorem rotate_mem_bags_iff (AD : ArcDecomp D) (k : ℕ) (B : Finset V) :
    B ∈ (AD.rotate k).bags ↔ B ∈ AD.bags := by
  simp only [rotate, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop (k % AD.arcs.length) AD.bags, List.mem_append] at h
    exact h.symm

theorem rotate_bags (AD : ArcDecomp D) (k : ℕ) :
    (AD.rotate k).bags =
      AD.bags.drop (k % AD.arcs.length) ++ AD.bags.take (k % AD.arcs.length) := by
  rfl

theorem rotate_bags_getElem (AD : ArcDecomp D) (k i : ℕ)
    (hi : i < (AD.rotate k).bags.length) :
    (AD.rotate k).bags[i] =
      AD.bags[(i + k) % AD.bags.length]'(Nat.mod_lt _
        (by rw [← AD.len_eq]; exact AD.size_pos)) := by
  set r := k % AD.arcs.length
  have hposB : 0 < AD.bags.length := by rw [← AD.len_eq]; exact AD.size_pos
  have hr_lt : r < AD.bags.length := AD.len_eq ▸ Nat.mod_lt k AD.size_pos
  have hlen : (AD.rotate k).bags.length = AD.bags.length := by
    rw [← (AD.rotate k).len_eq, AD.rotate_size, AD.len_eq]
  have hmod : (i + k) % AD.bags.length = (i + r) % AD.bags.length := by
    have hrB : r = k % AD.bags.length := by simp [r, AD.len_eq]
    rw [hrB, Nat.add_mod_mod]
  simp only [hmod]
  change (AD.bags.drop r ++ AD.bags.take r)[i]'(by simpa [rotate] using hi) = _
  by_cases h1 : i < (AD.bags.drop r).length
  · rw [List.getElem_append_left h1, List.getElem_drop]
    have hm : (i + r) % AD.bags.length = r + i := by
      rw [Nat.mod_eq_of_lt (by simp at h1; omega)]; omega
    simp only [hm]
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hm : (i + r) % AD.bags.length = i - (AD.bags.drop r).length := by
      have hsub : i + r = (i - (AD.bags.drop r).length) + AD.bags.length := by
        simp at h1 ⊢; omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at h1 ⊢; omega)]
    simp only [hm]

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℤ) :
    (l.map g).sum = ∑ i : Fin l.length, g l[i.val] := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    change ∑ i : Fin (tl.length + 1), g (a :: tl)[i.val] = g a + ∑ i : Fin tl.length, g tl[i.val]
    rw [Fin.sum_univ_succ]
    rfl

/-- **Unified Boundary Sperner Sum Formula**: for any `m`-arc decomposition `AD` and any vertex
coloring `c : V → Fin m` agreeing with `AD.bdyColor` on `bdyVerts M D.faces`, and any edge weight
`f : Fin m → Fin m → ℤ` vanishing on the diagonal (`∀ i, f i i = 0`), the sum of
`f (c d.fst) (c d.snd)` over `bdyDarts M D.faces` equals the cyclic transition sum
`∑ i : Fin m, f i ⟨(i.1 + 1) % m, _⟩`. -/
theorem sum_bdyDarts_eq (AD : ArcDecomp D) {m : ℕ} (hm : AD.arcs.length = m)
    (c : V → Fin m)
    (hc : ∀ (i : ℕ) (hi : i < m) (v : V), v ∈ bdyVerts M D.faces →
      v ∈ AD.bags[i]'(AD.len_eq ▸ hm.symm ▸ hi) → c v = ⟨i, hi⟩)
    (f : Fin m → Fin m → ℤ) (hdiag : ∀ i, f i i = 0) :
    ∑ d ∈ bdyDarts M D.faces, f (c d.fst) (c d.snd) =
      ∑ i : Fin m, f i ⟨(i.val + 1) % m, Nat.mod_lt _ (by rw [← hm]; exact AD.size_pos)⟩ := by
  classical
  have hm_pos : 0 < m := hm ▸ AD.size_pos
  set L := AD.arcs.flatten
  have hL_ch : ∀ (t : ℕ) (ht : t < L.length),
      L[t].snd = (L[(t + 1) % L.length]'(Nat.mod_lt _ (by omega))).fst := AD.bdy_cycle.2.2.2
  have hL_eq : L.toFinset = bdyDarts M D.faces := by
    ext d; simp [L, AD.bdy_cycle.2.2.1 d]
  rw [← hL_eq, List.sum_toFinset _ AD.bdy_cycle.2.1]
  -- Evaluate `(L.map w).sum` by indexing over `0 ≤ t < L.length` via `Fin L.length`,
  -- grouping darts by their arc index `i : Fin m`.
  let w : T.Dart → ℤ := fun d ↦ f (c d.fst) (c d.snd)
  have hsum_flat : (AD.arcs.flatten.map w).sum = (AD.arcs.map (fun a ↦ (a.map w).sum)).sum := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
  rw [hsum_flat, list_sum_map_eq_fin_sum]
  have harc_bdy : ∀ (k : ℕ) (hk : k < AD.arcs.length) (d : T.Dart),
      d ∈ AD.arcs[k] → d.fst ∈ bdyVerts M D.faces := fun k hk d hd ↦
    (mem_bdyVerts_iff M D.faces _).mpr
      ⟨d, (AD.bdy_cycle.2.2.1 d).mp (List.mem_flatten.mpr ⟨AD.arcs[k], List.getElem_mem hk, hd⟩),
        rfl⟩
  -- Simplify each arc's contribution: every non-last dart gives `0`, and the last dart gives
  -- `f i ((i + 1) % m)`.
  have harc_sum : ∀ i : Fin AD.arcs.length,
      (AD.arcs[i.val].map w).sum =
        f ⟨i.val, hm ▸ i.isLt⟩ ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro ⟨i, hi⟩
    set a := AD.arcs[i]
    have ha_ne : a ≠ [] := AD.each_ne_nil a (List.getElem_mem hi)
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
    -- Prefix length of `AD.arcs.take i` in `L = AD.arcs.flatten`.
    set off := (AD.arcs.take i).flatten.length
    have hsplit_arcs : AD.arcs = AD.arcs.take i ++ a :: AD.arcs.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i AD.arcs]
      rw [List.drop_eq_getElem_cons hi]
    have hL_split : L = (AD.arcs.take i).flatten ++ a ++ (AD.arcs.drop (i + 1)).flatten := by
      simp only [L]
      conv_lhs => rw [hsplit_arcs]
      simp [List.flatten_append, List.append_assoc]
    have hoff_le : off + a.length ≤ L.length := by
      rw [hL_split]; simp [off]
    have hL_get_a : ∀ (j : ℕ) (hj : j < a.length),
        L[off + j]'(by omega) = a[j] := by
      intro j hj
      simp only [hL_split, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [off]; omega)]
      simp [off]
    have ha_fst_c : ∀ (j : ℕ) (hj : j < a.length), c a[j].fst = ⟨i, hm ▸ hi⟩ := fun j hj ↦
      hc i (hm ▸ hi) _ (harc_bdy i hi a[j] (List.getElem_mem hj))
        (AD.arc_fst_mem i hi a[j] (List.getElem_mem hj))
    -- Non-last darts in `a`: `a[j].snd = a[j + 1].fst`, so `w a[j] = 0`.
    have hnonlast : ∀ (j : ℕ) (hj : j + 1 < a.length), w a[j] = 0 := by
      intro j hj
      have hsnd : a[j].snd = a[j + 1].fst := by
        have hch := hL_ch (off + j) (by omega)
        have hmod : (off + j + 1) % L.length = off + (j + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod] at hch
        rw [hL_get_a j (by omega), hL_get_a (j + 1) hj] at hch
        exact hch
      simp only [w, hsnd, ha_fst_c j (by omega), ha_fst_c (j + 1) hj, hdiag]
    -- Last dart in `a`: its `.snd` is the `.fst` of the first dart of `AD.arcs[(i + 1) % m]`.
    have hlast_snd :
        c (a[a.length - 1]'(by omega)).snd = ⟨(i + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      have hch := hL_ch (off + (a.length - 1)) (by omega)
      rw [hL_get_a (a.length - 1) (by omega)] at hch
      rw [hch]
      by_cases hi1 : i + 1 < AD.arcs.length
      · have hnxt_pos : 0 < AD.arcs[i + 1].length :=
          List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem hi1))
        have hdrop : AD.arcs.drop (i + 1) = AD.arcs[i + 1] :: AD.arcs.drop (i + 2) :=
          List.drop_eq_getElem_cons hi1
        have hlt : off + a.length < L.length := by
          rw [hL_split, hdrop]
          simp only [List.length_append, List.flatten_cons, off]
          omega
        have hmod : (off + (a.length - 1) + 1) % L.length = off + a.length := by
          rw [show off + (a.length - 1) + 1 = off + a.length by omega, Nat.mod_eq_of_lt hlt]
        simp only [hmod]
        have hget : L[off + a.length]'hlt = AD.arcs[i + 1][0]'hnxt_pos := by
          simp only [hL_split, hdrop, List.flatten_cons, List.append_assoc]
          rw [List.getElem_append_right (by simp [off]),
            List.getElem_append_right (by simp [off]),
            List.getElem_append_left (by simp [off]; omega)]
          simp [off]
        rw [hget]
        have hmi : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hmem := AD.arc_fst_mem (i + 1) hi1 _ (List.getElem_mem hnxt_pos)
        simpa [hmi] using hc (i + 1) (by omega) _
          (harc_bdy (i + 1) hi1 _ (List.getElem_mem hnxt_pos)) hmem
      · have hilast : i + 1 = AD.arcs.length := by omega
        have hdrop : AD.arcs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hlen_eq : off + a.length = L.length := by rw [hL_split, hdrop]; simp [off]
        have hmod : (off + (a.length - 1) + 1) % L.length = 0 := by
          rw [show off + (a.length - 1) + 1 = L.length by omega, Nat.mod_self]
        simp only [hmod]
        have h0_pos : 0 < (AD.arcs[0]'AD.size_pos).length :=
          List.length_pos_of_ne_nil (AD.each_ne_nil _ (List.getElem_mem AD.size_pos))
        have hL0 : L = (AD.arcs[0]'AD.size_pos) ++ AD.arcs.tail.flatten := by
          simp only [L]
          conv_lhs => rw [← List.cons_head_tail AD.arcs_ne_nil]
          simp [List.head_eq_getElem_zero]
          rfl
        have hget0 : L[0]'(by omega) = (AD.arcs[0]'AD.size_pos)[0]'h0_pos := by
          simp only [hL0]
          rw [List.getElem_append_left h0_pos]
        rw [hget0]
        have hmi : (i + 1) % m = 0 := by rw [hilast, hm, Nat.mod_self]
        have hmem := AD.arc_fst_mem 0 AD.size_pos _ (List.getElem_mem h0_pos)
        simpa [hmi] using hc 0 hm_pos _
          (harc_bdy 0 AD.size_pos _ (List.getElem_mem h0_pos)) hmem
    -- Sum over `j ∈ Fin a.length`: only `j = a.length - 1` survives!
    rw [list_sum_map_eq_fin_sum]
    rw [Finset.sum_eq_single ⟨a.length - 1, by omega⟩]
    · simp only [w, ha_fst_c (a.length - 1) (by omega), hlast_snd]
    · intro ⟨j, hj⟩ _ hne
      have hlt : j + 1 < a.length := by
        have : j ≠ a.length - 1 := fun h ↦ hne (Fin.ext h)
        omega
      exact hnonlast j hlt
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  subst hm
  exact Finset.sum_congr rfl fun i _ ↦ harc_sum i

end ArcDecomp

end ArcDecompositions

end PaperLib.ProductStructure
