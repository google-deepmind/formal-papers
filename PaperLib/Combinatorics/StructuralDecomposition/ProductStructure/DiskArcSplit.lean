module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskArcDecomp

/-!
# Disk Partition and Arc-Decomposition Splitting

This module provides disk partition/stability lemmas and general boundary arc-decomposition
splitting on top of `DiskArcDecomp`:

1. **Disk partition and subdisk stability (`splitAlongPath_intVerts_partition`,
   `vPathToBdy_eq_of_subdisk`)**.
2. **Initial arc decomposition, bag operations, and arc splitting (`ArcDecomp.init`,
   `ArcDecomp.enlargeLastBag`, `ArcDecomp.mergeLastTwo`, `ArcDecomp.split_same_bag_chord`,
   `ArcDecomp.split_distinct_bags`)**.

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open SimpleGraph Equiv Equiv.Perm

universe u

/-! ### 1. Disk Partition and Subdisk Vertical-Path Stability -/

section DiskStability

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Interior-vertex partition under `Disk.splitAlongPath`: every interior vertex of `D` belongs to
`intVerts M D₁.faces`, `intVerts M D₂.faces`, or the internal vertices of `P`; the two child
interior sets are disjoint from each other and from the internal vertices of `P`. -/
theorem splitAlongPath_intVerts_partition {M : PlanarMap T} {D D₁ D₂ : Disk M}
    {P : List T.Dart} {B₁ B₂ : Finset T.Dart}
    (hP : IsSplitPath D P)
    (hdisjF : _root_.Disjoint D₁.faces D₂.faces)
    (hunionF : ∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces)
    (hunionB : ∀ d, d ∈ B₁ ∨ d ∈ B₂ ↔ d ∈ bdyDarts M D.faces)
    (hbdy₁ : ∀ d, d ∈ bdyDarts M D₁.faces ↔ d ∈ B₁ ∨ d ∈ P)
    (hbdy₂ : ∀ d, d ∈ bdyDarts M D₂.faces ↔ d ∈ B₂ ∨ d.symm ∈ P) :
    intVerts M D₁.faces ⊆ intVerts M D.faces ∧
    intVerts M D₂.faces ⊆ intVerts M D.faces ∧
    _root_.Disjoint (intVerts M D₁.faces) (intVerts M D₂.faces) ∧
    (∀ v ∈ intVerts M D.faces,
      v ∈ intVerts M D₁.faces ∨ v ∈ intVerts M D₂.faces ∨
        ∃ (i : ℕ) (_ : 0 < i) (hi : i < P.length), P[i].fst = v) ∧
    (∀ (i : ℕ) (_ : 0 < i) (hi : i < P.length),
      P[i].fst ∉ intVerts M D₁.faces ∧ P[i].fst ∉ intVerts M D₂.faces) := by
  have hsub₁ : D₁.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inl hf)
  have hsub₂ : D₂.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inr hf)
  refine ⟨intVerts_mono hsub₁, intVerts_mono hsub₂,
    intVerts_disjoint_of_faces_disjoint hdisjF, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvV, hvnb⟩ := (mem_intVerts_iff M D.faces v).mp hv
    obtain ⟨d, hd, rfl⟩ := (mem_vertsOf_iff M D.faces v).mp hvV
    rcases (hunionF (faceOf M d)).mpr hd with hd₁ | hd₂
    · by_cases hi₁ : d.fst ∈ intVerts M D₁.faces
      · exact Or.inl hi₁
      · right; right
        have hb₁ : d.fst ∈ bdyVerts M D₁.faces := by
          by_contra hnb
          exact hi₁ ((mem_intVerts_iff M D₁.faces _).mpr
            ⟨(mem_vertsOf_iff M D₁.faces _).mpr ⟨d, hd₁, rfl⟩, hnb⟩)
        obtain ⟨db, hdb, hdb_fst⟩ := (mem_bdyVerts_iff M D₁.faces _).mp hb₁
        rcases (hbdy₁ db).mp hdb with hB₁ | hdbP
        · exact (hvnb ((mem_bdyVerts_iff M D.faces _).mpr
            ⟨db, (hunionB db).mp (Or.inl hB₁), hdb_fst⟩)).elim
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdbP
          have hi0 : 0 < i := by
            by_contra h0
            have hz : i = 0 := by omega
            subst hz
            exact hvnb (hdb_fst ▸ hP.start_bdy)
          exact ⟨i, hi0, hi, hdb_fst⟩
    · by_cases hi₂ : d.fst ∈ intVerts M D₂.faces
      · exact Or.inr (Or.inl hi₂)
      · right; right
        have hb₂ : d.fst ∈ bdyVerts M D₂.faces := by
          by_contra hnb
          exact hi₂ ((mem_intVerts_iff M D₂.faces _).mpr
            ⟨(mem_vertsOf_iff M D₂.faces _).mpr ⟨d, hd₂, rfl⟩, hnb⟩)
        obtain ⟨db, hdb, hdb_fst⟩ := (mem_bdyVerts_iff M D₂.faces _).mp hb₂
        rcases (hbdy₂ db).mp hdb with hB₂ | hdbP
        · exact (hvnb ((mem_bdyVerts_iff M D.faces _).mpr
            ⟨db, (hunionB db).mp (Or.inr hB₂), hdb_fst⟩)).elim
        · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hdbP
          have hsnd : P[i].snd = d.fst := by rw [hi_eq]; exact hdb_fst
          have hilt : i + 1 < P.length := by
            by_contra hge
            have hlast : i = P.length - 1 := by omega
            subst hlast
            exact hvnb (hsnd ▸ hP.end_bdy)
          exact ⟨i + 1, Nat.succ_pos i, hilt, (hP.chain i hilt).symm.trans hsnd⟩
  · intro i hi0 hi
    constructor
    · intro hint₁
      have hb₁ : P[i].fst ∈ bdyVerts M D₁.faces :=
        (mem_bdyVerts_iff M D₁.faces _).mpr
          ⟨P[i], (hbdy₁ _).mpr (Or.inr (List.getElem_mem hi)), rfl⟩
      exact ((mem_intVerts_iff M D₁.faces _).mp hint₁).2 hb₁
    · intro hint₂
      have hch : (P[i - 1]'(by omega)).snd = P[i].fst := by
        have h := hP.chain (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        simpa only [hidx] using h
      have hb₂ : P[i].fst ∈ bdyVerts M D₂.faces :=
        (mem_bdyVerts_iff M D₂.faces _).mpr
          ⟨(P[i - 1]'(by omega)).symm,
            (hbdy₂ _).mpr (Or.inr (by rw [Dart.symm_symm]; exact List.getElem_mem (by omega))),
            hch⟩
      exact ((mem_intVerts_iff M D₂.faces _).mp hint₂).2 hb₂

/-- **Subdisk Vertical-Path Stability**: if `D'.faces ⊆ D.faces`, `v ∈ vertsOf M D'.faces`, and
none of the interior vertices on `v`'s vertical path in `D` lie on `bdyVerts M D'.faces`, then
`v`'s vertical path and boundary landing vertex are identical in `D'` and `D`. -/
theorem vPathToBdy_eq_of_subdisk {M : PlanarMap T} (hconn : T.Connected) (root : V)
    {D D' : Disk M} (hsub : D'.faces ⊆ D.faces)
    (hroot : root ∉ intVerts M D.faces)
    (hroot' : root ∉ intVerts M D'.faces)
    {v : V} (hvV : v ∈ vertsOf M D'.faces)
    (hdisj : ∀ x ∈ vPathIntVerts hconn root D hroot v, x ∉ bdyVerts M D'.faces) :
    vPathToBdy hconn root D' hroot' v = vPathToBdy hconn root D hroot v ∧
    hitBdy hconn root D' hroot' v = hitBdy hconn root D hroot v ∧
    vPathIntVerts hconn root D' hroot' v = vPathIntVerts hconn root D hroot v ∧
    ∀ x ∈ vPathIntVerts hconn root D hroot v, x ∈ intVerts M D'.faces := by
  suffices h : ∀ n (v : V), T.dist root v = n → v ∈ vertsOf M D'.faces →
      (∀ x ∈ vPathIntVerts hconn root D hroot v, x ∉ bdyVerts M D'.faces) →
      vPathToBdy hconn root D' hroot' v = vPathToBdy hconn root D hroot v ∧
      hitBdy hconn root D' hroot' v = hitBdy hconn root D hroot v ∧
      vPathIntVerts hconn root D' hroot' v = vPathIntVerts hconn root D hroot v ∧
      ∀ x ∈ vPathIntVerts hconn root D hroot v, x ∈ intVerts M D'.faces from
    h (T.dist root v) v rfl hvV hdisj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hnv hvV hdisj
    by_cases hv : v ∈ intVerts M D.faces
    · have hv_nb : v ∉ bdyVerts M D'.faces :=
        hdisj v (self_mem_vPathIntVerts_of_int hconn root D hroot hv)
      have hv' : v ∈ intVerts M D'.faces := (mem_intVerts_iff M D'.faces v).mpr ⟨hvV, hv_nb⟩
      have hne : v ≠ root := fun h ↦ hroot (h ▸ hv)
      set p := bfsParent hconn root v
      have hp_dist : T.dist root p + 1 = T.dist root v := bfsParent_dist hconn root hne
      have hp_adj : T.Adj v p := bfsParent_adj hconn root hne
      have hpV : p ∈ vertsOf M D'.faces := mem_vertsOf_of_adj_intVerts hv' hp_adj
      have hp_sub : ∀ x ∈ vPathIntVerts hconn root D hroot p,
          x ∈ vPathIntVerts hconn root D hroot v := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot p x).mp hx
        exact (mem_vPathIntVerts_iff hconn root D hroot v _).mpr
          ⟨d, by rw [vPathToBdy_of_int hconn root D hroot hv]; exact List.mem_cons_of_mem _ hd, rfl⟩
      obtain ⟨ih_p, ih_hit, _, ih_int⟩ :=
        ih (T.dist root p) (by omega) p rfl hpV (fun x hx ↦ hdisj x (hp_sub x hx))
      have hpath : vPathToBdy hconn root D' hroot' v = vPathToBdy hconn root D hroot v := by
        rw [vPathToBdy_of_int hconn root D' hroot' hv', vPathToBdy_of_int hconn root D hroot hv,
          ih_p]
      have hhit : hitBdy hconn root D' hroot' v = hitBdy hconn root D hroot v := by
        rw [hitBdy_of_int hconn root D' hroot' hv', hitBdy_of_int hconn root D hroot hv, ih_hit]
      refine ⟨hpath, hhit, ?_, ?_⟩
      · ext x
        simp only [mem_vPathIntVerts_iff, hpath]
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := (mem_vPathIntVerts_iff hconn root D hroot v x).mp hx
        rw [vPathToBdy_of_int hconn root D hroot hv, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hv'
        · exact ih_int _ ((mem_vPathIntVerts_iff hconn root D hroot p _).mpr ⟨d, hd', rfl⟩)
    · have hv' : v ∉ intVerts M D'.faces := fun h ↦ hv (intVerts_mono hsub h)
      have hpath : vPathToBdy hconn root D' hroot' v = vPathToBdy hconn root D hroot v := by
        rw [vPathToBdy_of_not_int hconn root D' hroot' hv',
          vPathToBdy_of_not_int hconn root D hroot hv]
      have hhit : hitBdy hconn root D' hroot' v = hitBdy hconn root D hroot v := by
        rw [hitBdy_of_not_int hconn root D' hroot' hv', hitBdy_of_not_int hconn root D hroot hv]
      refine ⟨hpath, hhit, ?_, ?_⟩
      · ext x; simp only [mem_vPathIntVerts_iff, hpath]
      · intro x hx
        rw [vPathIntVerts_eq_empty_of_not_int hconn root D hroot hv] at hx
        exact (Finset.notMem_empty x hx).elim

end DiskStability

/-! ### 2. Initial Arc Decomposition, Bag Operations, and Arc Splitting -/

section ArcSplitting

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Initial 3-arc decomposition of `Disk.init h2 htri d₀`, with singleton bags
`[{d₀.snd}, {d₀.fst}, {(M.facePerm d₀).snd}]`. -/
noncomputable def ArcDecomp.init {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    ArcDecomp (Disk.init h2 htri d₀) := by
  classical
  set D := Disk.init h2 htri d₀
  set d₁ := M.facePerm d₀
  set d₂ := (M.facePerm ^ 2) d₀
  have hs0 : d₀.snd = d₁.fst := (M.facePerm_fst d₀).symm
  have hs1 : d₁.snd = d₂.fst := by
    change (M.facePerm d₀).snd = ((M.facePerm ^ 2) d₀).fst
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : d₂.snd = d₀.fst := by
    have hper : M.facePerm d₂ = d₀ := by
      change (M.facePerm * M.facePerm ^ 2) d₀ = d₀
      rw [← pow_succ', htri]
    rw [← M.facePerm_fst d₂, hper]
  have hbdy : bdyDarts M D.faces = {d₀.symm, d₁.symm, d₂.symm} := Disk.init_bdyDarts h2 htri d₀
  have h0b : d₀.symm ∈ bdyDarts M D.faces := by rw [hbdy]; simp
  have h1b : d₁.symm ∈ bdyDarts M D.faces := by rw [hbdy]; simp
  have h2b : d₂.symm ∈ bdyDarts M D.faces := by rw [hbdy]; simp
  obtain ⟨h01, h12, h02⟩ := face_darts_pairwise_ne h2 htri d₀
  have h01s : d₀.symm ≠ d₁.symm := fun h ↦
    h01 (by have := congrArg Dart.symm h; simpa only [Dart.symm_symm] using this)
  have h12s : d₁.symm ≠ d₂.symm := fun h ↦
    h12 (by have := congrArg Dart.symm h; simpa only [Dart.symm_symm] using this)
  have h02s : d₀.symm ≠ d₂.symm := fun h ↦
    h02 (by have := congrArg Dart.symm h; simpa only [Dart.symm_symm] using this)
  have hv02 : d₀.symm.fst ≠ d₂.symm.fst := fun h ↦ h02s (D.bdy_fst_inj _ _ h0b h2b h)
  have hv01 : d₀.symm.fst ≠ d₁.symm.fst := fun h ↦ h01s (D.bdy_fst_inj _ _ h0b h1b h)
  have hv21 : d₂.symm.fst ≠ d₁.symm.fst := fun h ↦ h12s.symm (D.bdy_fst_inj _ _ h2b h1b h)
  refine
    { arcs := [[d₀.symm], [d₂.symm], [d₁.symm]]
      bags := [{d₀.symm.fst}, {d₂.symm.fst}, {d₁.symm.fst}]
      len_eq := rfl
      arcs_ne_nil := by simp
      each_ne_nil := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp
      bdy_cycle := by
        refine ⟨by simp, by simp [h02s, h01s, h12s.symm], ?_, ?_⟩
        · intro d
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false, hbdy, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        · intro i hi
          have hi3 : i < 3 := by simpa using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simpa using hs2.symm
          · simpa using hs1.symm
          · simpa using hs0.symm
      bags_nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true, not_or, not_false_eq_true, Finset.singleton_inj]
        exact ⟨⟨hv02, hv01⟩, hv21⟩
      bags_disj := by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact Finset.disjoint_singleton.mpr hv02
          · exact Finset.disjoint_singleton.mpr hv01
        · intro b hb
          simp only [List.mem_singleton] at hb; subst hb
          exact Finset.disjoint_singleton.mpr hv21
      bags_nonempty := by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl <;> exact Finset.singleton_nonempty _
      bags_disj_int := by
        intro B hB v hv hint
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · rw [Finset.mem_singleton] at hv; subst hv
          exact ((mem_intVerts_iff M D.faces _).mp hint).2
            ((mem_bdyVerts_iff M D.faces _).mpr ⟨d₀.symm, h0b, rfl⟩)
        · rw [Finset.mem_singleton] at hv; subst hv
          exact ((mem_intVerts_iff M D.faces _).mp hint).2
            ((mem_bdyVerts_iff M D.faces _).mpr ⟨d₂.symm, h2b, rfl⟩)
        · rw [Finset.mem_singleton] at hv; subst hv
          exact ((mem_intVerts_iff M D.faces _).mp hint).2
            ((mem_bdyVerts_iff M D.faces _).mpr ⟨d₁.symm, h1b, rfl⟩)
      arc_fst_mem := by
        intro i hi d hd
        have hi3 : i < 3 := by simpa using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.mem_singleton] at hd
            subst hd; simp }

@[simp]
theorem ArcDecomp.init_bags {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    (ArcDecomp.init h2 htri d₀).bags =
      [{d₀.symm.fst}, {((M.facePerm ^ 2) d₀).symm.fst}, {(M.facePerm d₀).symm.fst}] := by
  rfl

/-- Replace the last bag of an `ArcDecomp` by a superset `Y` disjoint from earlier bags and
from `intVerts M D.faces`. -/
def ArcDecomp.enlargeLastBag {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (Y : Finset V)
    (hsub : AD.bags[AD.bags.length - 1]'(by
      rw [← AD.len_eq]; have := List.length_pos_of_ne_nil AD.arcs_ne_nil; omega) ⊆ Y)
    (hdisj_prev : ∀ (i : ℕ) (hi : i < AD.bags.length - 1),
      _root_.Disjoint (AD.bags[i]'(by omega)) Y)
    (hdisj_int : ∀ v ∈ Y, v ∉ intVerts M D.faces) : ArcDecomp D := by
  have hpos : 0 < AD.bags.length := AD.len_eq ▸ AD.size_pos
  have hY_ne : Y.Nonempty := (AD.bags_nonempty _ (List.getElem_mem (by omega))).mono hsub
  let pref := AD.bags.take (AD.bags.length - 1)
  have hpref_len : pref.length = AD.bags.length - 1 := by simp [pref]
  refine
    { arcs := AD.arcs
      bags := pref ++ [Y]
      len_eq := by simp [pref, AD.len_eq]; omega
      arcs_ne_nil := AD.arcs_ne_nil
      each_ne_nil := AD.each_ne_nil
      bdy_cycle := AD.bdy_cycle
      bags_nodup := by
        rw [List.nodup_append]
        refine ⟨AD.bags_nodup.take, List.nodup_singleton Y, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ha
        have hi' : i < AD.bags.length - 1 := by omega
        have hget : pref[i] = AD.bags[i]'(by omega) := List.getElem_take
        have hda : _root_.Disjoint a a := by
          have := hdisj_prev i hi'
          rwa [← hget, hi_eq] at this
        obtain ⟨v, hv⟩ := hY_ne
        exact Finset.disjoint_left.mp hda hv hv
      bags_disj := by
        rw [List.pairwise_append]
        refine ⟨AD.bags_disj.take, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ha
        have hi' : i < AD.bags.length - 1 := by omega
        have hget : pref[i] = AD.bags[i]'(by omega) := List.getElem_take
        rw [← hi_eq, hget]
        exact hdisj_prev i hi'
      bags_nonempty := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_nonempty B (List.mem_of_mem_take h1)
        · simp only [List.mem_singleton] at h2; subst h2; exact hY_ne
      bags_disj_int := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_disj_int B (List.mem_of_mem_take h1)
        · simp only [List.mem_singleton] at h2; subst h2; exact hdisj_int
      arc_fst_mem := by
        intro i hi d hd
        have hmem := AD.arc_fst_mem i hi d hd
        by_cases hlt : i < AD.bags.length - 1
        · rw [List.getElem_append_left (by omega)]
          simpa [pref] using hmem
        · have heq : i = AD.bags.length - 1 := by have := AD.len_eq; omega
          rw [List.getElem_append_right (by omega)]
          have hidx : i - pref.length = 0 := by omega
          simp only [hidx, List.getElem_singleton]
          exact hsub (by convert hmem using 2; exact heq.symm) }

theorem ArcDecomp.enlargeLastBag_bags {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (Y : Finset V) (hsub : AD.bags[AD.bags.length - 1]'(by
      rw [← AD.len_eq]; have := List.length_pos_of_ne_nil AD.arcs_ne_nil; omega) ⊆ Y)
    (hdisj_prev : ∀ (i : ℕ) (hi : i < AD.bags.length - 1),
      _root_.Disjoint (AD.bags[i]'(by omega)) Y)
    (hdisj_int : ∀ v ∈ Y, v ∉ intVerts M D.faces) :
    (AD.enlargeLastBag Y hsub hdisj_prev hdisj_int).bags =
      AD.bags.take (AD.bags.length - 1) ++ [Y] := by
  rfl

/-- Merge the last two adjacent arcs of an `ArcDecomp` (with `arcs.length ≥ 2`) into a single arc
carrying a superset bag `Y` disjoint from earlier bags and from `intVerts M D.faces`. -/
def ArcDecomp.mergeLastTwo {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (hge : 2 ≤ AD.arcs.length) (Y : Finset V)
    (hsub₁ : AD.bags[AD.bags.length - 2]'(by rw [← AD.len_eq]; omega) ⊆ Y)
    (hsub₂ : AD.bags[AD.bags.length - 1]'(by rw [← AD.len_eq]; omega) ⊆ Y)
    (hdisj_prev : ∀ (i : ℕ) (hi : i < AD.bags.length - 2),
      _root_.Disjoint (AD.bags[i]'(by omega)) Y)
    (hdisj_int : ∀ v ∈ Y, v ∉ intVerts M D.faces) : ArcDecomp D := by
  have hgeB : 2 ≤ AD.bags.length := AD.len_eq ▸ hge
  have hY_ne : Y.Nonempty := (AD.bags_nonempty _ (List.getElem_mem (by omega))).mono hsub₂
  let apref := AD.arcs.take (AD.arcs.length - 2)
  let bpref := AD.bags.take (AD.bags.length - 2)
  let a₁ := AD.arcs[AD.arcs.length - 2]'(by omega)
  let a₂ := AD.arcs[AD.arcs.length - 1]'(by omega)
  have hapref_len : apref.length = AD.arcs.length - 2 := by simp [apref]
  have hbpref_len : bpref.length = AD.bags.length - 2 := by simp [bpref]
  have hsplit_arcs : AD.arcs = apref ++ [a₁, a₂] := by
    have hdrop : AD.arcs.drop (AD.arcs.length - 2) = [a₁, a₂] := by
      rw [List.drop_eq_getElem_cons (by omega),
        show AD.arcs.length - 2 + 1 = AD.arcs.length - 1 by omega,
        List.drop_eq_getElem_cons (by omega),
        List.drop_eq_nil_of_le (by omega)]
    rw [← List.take_append_drop (AD.arcs.length - 2) AD.arcs, hdrop]
  have hflat : (apref ++ [a₁ ++ a₂]).flatten = AD.arcs.flatten := by
    conv_rhs => rw [hsplit_arcs]
    simp [List.flatten_append]
  refine
    { arcs := apref ++ [a₁ ++ a₂]
      bags := bpref ++ [Y]
      len_eq := by simp [hapref_len, hbpref_len, AD.len_eq]
      arcs_ne_nil := by simp
      each_ne_nil := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact AD.each_ne_nil a (List.mem_of_mem_take h1)
        · simp only [List.mem_singleton] at h2; subst h2
          intro h0
          exact AD.each_ne_nil a₁ (List.getElem_mem (by omega)) (List.append_eq_nil_iff.mp h0).1
      bdy_cycle := hflat.symm ▸ AD.bdy_cycle
      bags_nodup := by
        rw [List.nodup_append]
        refine ⟨AD.bags_nodup.take, List.nodup_singleton Y, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ha
        have hi' : i < AD.bags.length - 2 := by omega
        have hget : bpref[i] = AD.bags[i]'(by omega) := List.getElem_take
        have hda : _root_.Disjoint a a := by
          have := hdisj_prev i hi'
          rwa [← hget, hi_eq] at this
        obtain ⟨v, hv⟩ := hY_ne
        exact Finset.disjoint_left.mp hda hv hv
      bags_disj := by
        rw [List.pairwise_append]
        refine ⟨AD.bags_disj.take, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ha
        have hi' : i < AD.bags.length - 2 := by omega
        have hget : bpref[i] = AD.bags[i]'(by omega) := List.getElem_take
        rw [← hi_eq, hget]
        exact hdisj_prev i hi'
      bags_nonempty := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_nonempty B (List.mem_of_mem_take h1)
        · simp only [List.mem_singleton] at h2; subst h2; exact hY_ne
      bags_disj_int := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_disj_int B (List.mem_of_mem_take h1)
        · simp only [List.mem_singleton] at h2; subst h2; exact hdisj_int
      arc_fst_mem := by
        intro i hi d hd
        have hlen := AD.len_eq
        by_cases hlt : i < apref.length
        · rw [List.getElem_append_left hlt] at hd
          rw [List.getElem_append_left (by omega)]
          have hmem := AD.arc_fst_mem i (by omega) d (by simpa [apref] using hd)
          simpa [bpref] using hmem
        · have heq : i = apref.length := by simp at hi; omega
          rw [List.getElem_append_right (by omega)] at hd
          have hidx : i - apref.length = 0 := by omega
          simp only [hidx, List.getElem_singleton, List.mem_append] at hd
          rw [List.getElem_append_right (by omega)]
          have hidxB : i - bpref.length = 0 := by omega
          simp only [hidxB, List.getElem_singleton]
          rcases hd with h1 | h2
          · exact hsub₁ (by
              simpa [hlen] using AD.arc_fst_mem (AD.arcs.length - 2) (by omega) d h1)
          · exact hsub₂ (by
              simpa [hlen] using AD.arc_fst_mem (AD.arcs.length - 1) (by omega) d h2) }

theorem ArcDecomp.mergeLastTwo_bags {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    (hge : 2 ≤ AD.arcs.length) (Y : Finset V)
    (hsub₁ : AD.bags[AD.bags.length - 2]'(by rw [← AD.len_eq]; omega) ⊆ Y)
    (hsub₂ : AD.bags[AD.bags.length - 1]'(by rw [← AD.len_eq]; omega) ⊆ Y)
    (hdisj_prev : ∀ (i : ℕ) (hi : i < AD.bags.length - 2),
      _root_.Disjoint (AD.bags[i]'(by omega)) Y)
    (hdisj_int : ∀ v ∈ Y, v ∉ intVerts M D.faces) :
    (AD.mergeLastTwo hge Y hsub₁ hsub₂ hdisj_prev hdisj_int).bags =
      AD.bags.take (AD.bags.length - 2) ++ [Y] := by
  rfl

/-- Helper: given `v ∈ bdyVerts M D.faces` with `v ∈ AD.bags[idx]`, find the unique index `p` in
`AD.arcs[idx]` with `AD.arcs[idx][p].fst = v`. -/
theorem ArcDecomp.exists_arc_idx_of_mem_bag {M : PlanarMap T} {D : Disk M} (AD : ArcDecomp D)
    {idx : ℕ} (hidx : idx < AD.arcs.length) {v : V} (hv : v ∈ bdyVerts M D.faces)
    (hmem : v ∈ AD.bags[idx]'(AD.len_eq ▸ hidx)) :
    ∃ (p : ℕ) (hp : p < AD.arcs[idx].length), AD.arcs[idx][p].fst = v := by
  obtain ⟨d, hd, rfl⟩ := (mem_bdyVerts_iff M D.faces v).mp hv
  obtain ⟨a, ha, hda⟩ := List.mem_flatten.mp ((AD.bdy_cycle.2.2.1 d).mpr hd)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hcol1 := AD.bdyColor_eq_of_mem_bag hv hidx hmem
  have hcol2 := AD.bdyColor_fst_of_mem_arc hj hda
  have hjeq : j = idx := congrArg Fin.val (hcol2.symm.trans hcol1)
  subst hjeq
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hda
  exact ⟨p, hp, rfl⟩

/-- **Same-Bag 1-Dart Chord Split**: splitting `D` along a single interior dart `e` whose endpoints
are distinct boundary vertices in the same bag `AD.bags[0]` produces two strictly smaller disks
`D₁, D₂` with arc decompositions `AD₁, AD₂` whose bag lists are subsets of `AD.bags` (one has just
`[AD.bags[0]]`, the other has `AD.bags`), and `intVerts M D.faces = intVerts M D₁.faces ∪
intVerts M D₂.faces`. -/
theorem ArcDecomp.split_same_bag_chord {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    {D : Disk M} (AD : ArcDecomp D) {e : T.Dart}
    (he : e ∈ intDarts M D.faces)
    (hu_bdy : e.fst ∈ bdyVerts M D.faces) (hv_bdy : e.snd ∈ bdyVerts M D.faces)
    (hu_bag : e.fst ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (hv_bag : e.snd ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos)) :
    ∃ (D₁ D₂ : Disk M) (AD₁ : ArcDecomp D₁) (AD₂ : ArcDecomp D₂),
      _root_.Disjoint D₁.faces D₂.faces ∧
      (∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces) ∧
      D₁.faces.card < D.faces.card ∧
      D₂.faces.card < D.faces.card ∧
      AD₁.arcs.length ≤ AD.arcs.length ∧
      AD₂.arcs.length ≤ AD.arcs.length ∧
      (∀ B ∈ AD₁.bags, B ∈ AD.bags) ∧
      (∀ B ∈ AD₂.bags, B ∈ AD.bags) ∧
      intVerts M D₁.faces ⊆ intVerts M D.faces ∧
      intVerts M D₂.faces ⊆ intVerts M D.faces ∧
      _root_.Disjoint (intVerts M D₁.faces) (intVerts M D₂.faces) ∧
      (∀ v ∈ intVerts M D.faces, v ∈ intVerts M D₁.faces ∨ v ∈ intVerts M D₂.faces) := by
  classical
  have hne : e.fst ≠ e.snd := T.ne_of_adj e.adj
  obtain ⟨pu, hpu, hpu_eq⟩ := AD.exists_arc_idx_of_mem_bag AD.size_pos hu_bdy hu_bag
  obtain ⟨pv, hpv, hpv_eq⟩ := AD.exists_arc_idx_of_mem_bag AD.size_pos hv_bdy hv_bag
  have hpu_ne_pv : pu ≠ pv := fun h ↦ hne (hpu_eq.symm.trans (h ▸ hpv_eq))
  -- WLOG orient the chord as `e'` with `p₁ < p₂` in `AD.arcs[0]`.
  suffices h : ∀ (e' : T.Dart),
      e' ∈ intDarts M D.faces →
      e'.fst ∈ bdyVerts M D.faces → e'.snd ∈ bdyVerts M D.faces →
      ∀ (p₁ p₂ : ℕ) (hp₁ : p₁ < (AD.arcs[0]'AD.size_pos).length)
        (hp₂ : p₂ < (AD.arcs[0]'AD.size_pos).length),
        p₁ < p₂ →
        (AD.arcs[0]'AD.size_pos)[p₁].fst = e'.fst →
        (AD.arcs[0]'AD.size_pos)[p₂].fst = e'.snd →
        ∃ (D₁ D₂ : Disk M) (AD₁ : ArcDecomp D₁) (AD₂ : ArcDecomp D₂),
          _root_.Disjoint D₁.faces D₂.faces ∧
          (∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces) ∧
          D₁.faces.card < D.faces.card ∧
          D₂.faces.card < D.faces.card ∧
          AD₁.arcs.length ≤ AD.arcs.length ∧
          AD₂.arcs.length ≤ AD.arcs.length ∧
          (∀ B ∈ AD₁.bags, B ∈ AD.bags) ∧
          (∀ B ∈ AD₂.bags, B ∈ AD.bags) ∧
          intVerts M D₁.faces ⊆ intVerts M D.faces ∧
          intVerts M D₂.faces ⊆ intVerts M D.faces ∧
          _root_.Disjoint (intVerts M D₁.faces) (intVerts M D₂.faces) ∧
          (∀ v ∈ intVerts M D.faces, v ∈ intVerts M D₁.faces ∨ v ∈ intVerts M D₂.faces) by
    rcases lt_or_gt_of_ne hpu_ne_pv with hlt | hgt
    · exact h e he hu_bdy hv_bdy pu pv hpu hpv hlt hpu_eq hpv_eq
    · exact h e.symm (intDarts_symm he) hv_bdy hu_bdy pv pu hpv hpu hgt hpv_eq hpu_eq
  intro e' he' h1b h2b p₁ p₂ hp₁ hp₂ hlt hp1_eq hp2_eq
  have hSP : IsSplitPath D [e'] :=
    { ne_nil := by simp
      mem_int := by intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact he'
      chain := by intro i hi; simp at hi
      start_bdy := h1b
      end_bdy := h2b
      endpoints_ne := T.ne_of_adj e'.adj
      internal_int := by intro i hi0 hi; simp at hi; omega
      internal_nodup := by simp }
  obtain ⟨D₁, D₂, B₁, B₂, hdisjF, hunionF, hc₁, hc₂, hdisjB, hunionB, hbdy₁, hbdy₂, _⟩ :=
    Disk.splitAlongPath h2 D hSP
  set a₀ := AD.arcs[0]'AD.size_pos
  set pre := a₀.take p₁
  set mid := (a₀.drop p₁).take (p₂ - p₁)
  set suf := a₀.drop p₂
  set rest := (AD.arcs.drop 1).flatten
  have ha0_split : a₀ = pre ++ mid ++ suf := by
    have h1 : a₀.drop p₁ = mid ++ suf := by
      conv_lhs => rw [← List.take_append_drop (p₂ - p₁) (a₀.drop p₁)]
      rw [List.drop_drop, show p₁ + (p₂ - p₁) = p₂ by omega]
    rw [List.append_assoc, ← h1, List.take_append_drop]
  have hflat0 : AD.arcs.flatten = a₀ ++ rest := by
    have h1 : AD.arcs = a₀ :: AD.arcs.drop 1 := by
      simpa using List.drop_eq_getElem_cons AD.size_pos
    conv_lhs => rw [h1]
    rfl
  have hmid_ne : mid ≠ [] := by
    intro h; have := congrArg List.length h; simp [mid] at this; omega
  have hsuf_ne : suf ≠ [] := by
    intro h; have := congrArg List.length h; simp [suf] at this; omega
  set S_uv := mid
  set S_vu := suf ++ rest ++ pre
  have hvu_ne : S_vu ≠ [] := by
    intro h; exact hsuf_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have hrot : IsBdyCycle D (S_uv ++ S_vu) := by
    have heq : pre ++ (S_uv ++ suf ++ rest) = AD.arcs.flatten := by
      rw [hflat0, ha0_split]; simp [S_uv, List.append_assoc]
    have h1 := IsBdyCycle.rotate_append (heq.symm ▸ AD.bdy_cycle)
    simpa [S_uv, S_vu, List.append_assoc] using h1
  have huv_fst : (S_uv[0]'(List.length_pos_of_ne_nil hmid_ne)).fst = e'.fst := by
    simp only [S_uv, mid, List.getElem_take, List.getElem_drop, Nat.add_zero]
    exact hp1_eq
  have hvu_fst : (S_vu[0]'(List.length_pos_of_ne_nil hvu_ne)).fst = e'.snd := by
    simp only [S_vu, List.append_assoc]
    rw [List.getElem_append_left (List.length_pos_of_ne_nil hsuf_ne)]
    simp only [suf, List.getElem_drop, Nat.add_zero]
    exact hp2_eq
  obtain ⟨_, _, hcyc₁, hcyc₂⟩ := bdyCycle_split_sides hSP hdisjB hunionB hbdy₁ hbdy₂ hrot
    hmid_ne hvu_ne huv_fst hvu_fst
  obtain ⟨hint₁, hint₂, hdisj_int, hpart, _⟩ :=
    splitAlongPath_intVerts_partition hSP hdisjF hunionF hunionB hbdy₁ hbdy₂
  -- `AD₁` has bags `AD.bags` with `arcs = (pre ++ [e'] ++ suf) :: AD.arcs.drop 1`.
  have hAD₁_cyc : IsBdyCycle D₁ (((pre ++ [e'] ++ suf) :: AD.arcs.drop 1).flatten) := by
    have h1 : (suf ++ rest) ++ (pre ++ [e']) = S_vu ++ [e'] := by
      simp [S_vu, List.append_assoc]
    have h2 := IsBdyCycle.rotate_append (h1.symm ▸ hcyc₁)
    simpa [rest, List.append_assoc] using h2
  have hAD₁_len : ((pre ++ [e'] ++ suf) :: AD.arcs.drop 1).length = AD.arcs.length := by
    simp; have := List.length_pos_of_ne_nil AD.arcs_ne_nil; omega
  let AD₁ : ArcDecomp D₁ :=
    { arcs := (pre ++ [e'] ++ suf) :: AD.arcs.drop 1
      bags := AD.bags
      len_eq := hAD₁_len.trans AD.len_eq
      arcs_ne_nil := by simp
      each_ne_nil := by
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha'
        · intro h; simp at h
        · exact AD.each_ne_nil a (List.mem_of_mem_drop ha')
      bdy_cycle := hAD₁_cyc
      bags_nodup := AD.bags_nodup
      bags_disj := AD.bags_disj
      bags_nonempty := AD.bags_nonempty
      bags_disj_int := fun B hB v hv hint ↦ AD.bags_disj_int B hB v hv (hint₁ hint)
      arc_fst_mem := by
        intro i hi d hd
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hd
          rcases hd with (h1 | rfl) | h3
          · exact AD.arc_fst_mem 0 AD.size_pos d (List.mem_of_mem_take h1)
          · exact hp1_eq ▸ AD.arc_fst_mem 0 AD.size_pos _ (List.getElem_mem hp₁)
          · exact AD.arc_fst_mem 0 AD.size_pos d (List.mem_of_mem_drop h3)
        | succ i' =>
          simp only [List.getElem_cons_succ, List.getElem_drop] at hd
          have h1 : 1 + i' = i' + 1 := Nat.add_comm 1 i'
          have hlt' : i' + 1 < AD.arcs.length := hAD₁_len ▸ hi
          exact AD.arc_fst_mem (i' + 1) hlt' d (by simpa [h1] using hd) }
  -- `AD₂` has a single arc `[mid ++ [e'.symm]]` and single bag `[AD.bags[0]]`.
  let AD₂ : ArcDecomp D₂ :=
    { arcs := [mid ++ [e'.symm]]
      bags := [AD.bags[0]'(AD.len_eq ▸ AD.size_pos)]
      len_eq := rfl
      arcs_ne_nil := by simp
      each_ne_nil := by intro a ha; simp only [List.mem_singleton] at ha; subst ha; simp
      bdy_cycle := by simpa [S_uv] using hcyc₂
      bags_nodup := List.nodup_singleton _
      bags_disj := List.pairwise_singleton _ _
      bags_nonempty := by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB
        exact AD.bags_nonempty _ (List.getElem_mem _)
      bags_disj_int := by
        intro B hB v hv hint; simp only [List.mem_singleton] at hB; subst hB
        exact AD.bags_disj_int _ (List.getElem_mem _) v hv (hint₂ hint)
      arc_fst_mem := by
        intro i hi d hd
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.getElem_singleton, List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | rfl
        · exact AD.arc_fst_mem 0 AD.size_pos d (List.mem_of_mem_drop (List.mem_of_mem_take h1))
        · change e'.snd ∈ AD.bags[0]'(AD.len_eq ▸ AD.size_pos)
          rw [← hp2_eq]
          exact AD.arc_fst_mem 0 AD.size_pos _ (List.getElem_mem hp₂) }
  refine ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂,
    le_of_eq hAD₁_len, AD.size_pos,
    fun B hB ↦ hB,
    fun B hB ↦ by simp only [AD₂, List.mem_singleton] at hB; subst hB; exact List.getElem_mem _,
    hint₁, hint₂, hdisj_int, fun v hv ↦ ?_⟩
  rcases hpart v hv with h1 | h2 | ⟨i, hi0, hi, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hi; omega

/-- **General Distinct-Bag Split**: splitting `D` along any split path `P` from `AD.bags[0]` to
`AD.bags[iv]` (`0 < iv < AD.arcs.length`), given arc-bag partitions `(newArcs₁, newBags₁)` for
`P.tail` and `(newArcs₂, newBags₂)` for `(P.reverse.map Dart.symm).tail`, constructs `AD₁` and
`AD₂` on the two child disks `D₁, D₂` returned by `Disk.splitAlongPath`. -/
theorem ArcDecomp.split_distinct_bags {M : PlanarMap T} {D D₁ D₂ : Disk M}
    (AD : ArcDecomp D) {P : List T.Dart} {B₁ B₂ : Finset T.Dart}
    (hP : IsSplitPath D P)
    (hdisjF : _root_.Disjoint D₁.faces D₂.faces)
    (hunionF : ∀ f, f ∈ D₁.faces ∨ f ∈ D₂.faces ↔ f ∈ D.faces)
    (hdisjB : _root_.Disjoint B₁ B₂)
    (hunionB : ∀ d, d ∈ B₁ ∨ d ∈ B₂ ↔ d ∈ bdyDarts M D.faces)
    (hbdy₁ : ∀ d, d ∈ bdyDarts M D₁.faces ↔ d ∈ B₁ ∨ d ∈ P)
    (hbdy₂ : ∀ d, d ∈ bdyDarts M D₂.faces ↔ d ∈ B₂ ∨ d.symm ∈ P)
    {iv : ℕ} (hiv0 : 0 < iv) (hiv : iv < AD.arcs.length)
    (hu_bag : (P[0]'(List.length_pos_of_ne_nil hP.ne_nil)).fst ∈
      AD.bags[0]'(AD.len_eq ▸ AD.size_pos))
    (hv_bag : (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP.ne_nil; omega)).snd ∈
      AD.bags[iv]'(AD.len_eq ▸ hiv))
    (newArcs₁ : List (List T.Dart)) (newBags₁ : List (Finset V))
    (hnew₁_len : newArcs₁.length = newBags₁.length)
    (hnew₁_ne : ∀ a ∈ newArcs₁, a ≠ [])
    (hnew₁_flat : newArcs₁.flatten = P.tail)
    (hnew₁_nodup : newBags₁.Nodup)
    (hnew₁_disj : newBags₁.Pairwise _root_.Disjoint)
    (hnew₁_nonempty : ∀ B ∈ newBags₁, B.Nonempty)
    (hnew₁_disj_old : ∀ B ∈ newBags₁, ∀ B' ∈ AD.bags, _root_.Disjoint B' B)
    (hnew₁_disj_int : ∀ B ∈ newBags₁, ∀ v ∈ B, v ∉ intVerts M D₁.faces)
    (hnew₁_fst : ∀ (i : ℕ) (hi : i < newArcs₁.length) (d : T.Dart),
      d ∈ newArcs₁[i] → d.fst ∈ newBags₁[i]'(hnew₁_len ▸ hi))
    (newArcs₂ : List (List T.Dart)) (newBags₂ : List (Finset V))
    (hnew₂_len : newArcs₂.length = newBags₂.length)
    (hnew₂_ne : ∀ a ∈ newArcs₂, a ≠ [])
    (hnew₂_flat : newArcs₂.flatten = (P.reverse.map Dart.symm).tail)
    (hnew₂_nodup : newBags₂.Nodup)
    (hnew₂_disj : newBags₂.Pairwise _root_.Disjoint)
    (hnew₂_nonempty : ∀ B ∈ newBags₂, B.Nonempty)
    (hnew₂_disj_old : ∀ B ∈ newBags₂, ∀ B' ∈ AD.bags, _root_.Disjoint B' B)
    (hnew₂_disj_int : ∀ B ∈ newBags₂, ∀ v ∈ B, v ∉ intVerts M D₂.faces)
    (hnew₂_fst : ∀ (i : ℕ) (hi : i < newArcs₂.length) (d : T.Dart),
      d ∈ newArcs₂[i] → d.fst ∈ newBags₂[i]'(hnew₂_len ▸ hi)) :
    ∃ (AD₁ : ArcDecomp D₁) (AD₂ : ArcDecomp D₂),
      AD₁.bags =
        [AD.bags[iv]'(AD.len_eq ▸ hiv)] ++ AD.bags.drop (iv + 1) ++
          [AD.bags[0]'(AD.len_eq ▸ AD.size_pos)] ++ newBags₁ ∧
      AD₂.bags =
        [AD.bags[0]'(AD.len_eq ▸ AD.size_pos)] ++ ((AD.bags.drop 1).take (iv - 1)) ++
          [AD.bags[iv]'(AD.len_eq ▸ hiv)] ++ newBags₂ := by
  classical
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
  obtain ⟨pu, hpu, hpu_eq⟩ := AD.exists_arc_idx_of_mem_bag AD.size_pos hP.start_bdy hu_bag
  obtain ⟨pv, hpv, hpv_eq⟩ := AD.exists_arc_idx_of_mem_bag hiv hP.end_bdy hv_bag
  set a₀ := AD.arcs[0]'AD.size_pos
  set av := AD.arcs[iv]'hiv
  set a0_pre := a₀.take pu
  set a0_suf := a₀.drop pu
  set av_pre := av.take pv
  set av_suf := av.drop pv
  set midArcs := (AD.arcs.drop 1).take (iv - 1)
  set tailArcs := AD.arcs.drop (iv + 1)
  have ha0_suf_ne : a0_suf ≠ [] := by
    intro h; have := congrArg List.length h; simp [a0_suf] at this; omega
  have hav_suf_ne : av_suf ≠ [] := by
    intro h; have := congrArg List.length h; simp [av_suf] at this; omega
  have harcs_split : AD.arcs = [a₀] ++ midArcs ++ [av] ++ tailArcs := by
    have h1 : AD.arcs = a₀ :: AD.arcs.drop 1 := by
      simpa [a₀] using List.drop_eq_getElem_cons AD.size_pos
    have h2 : AD.arcs.drop 1 = midArcs ++ AD.arcs.drop iv := by
      conv_lhs => rw [← List.take_append_drop (iv - 1) (AD.arcs.drop 1)]
      rw [List.drop_drop, show 1 + (iv - 1) = iv by omega]
    have h3 : AD.arcs.drop iv = av :: tailArcs := List.drop_eq_getElem_cons hiv
    rw [h1, h2, h3]; simp [List.append_assoc]
  set S_uv := a0_suf ++ midArcs.flatten ++ av_pre
  set S_vu := av_suf ++ tailArcs.flatten ++ a0_pre
  have huv_ne : S_uv ≠ [] := by
    intro h; exact ha0_suf_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have hvu_ne : S_vu ≠ [] := by
    intro h; exact hav_suf_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have hrot : IsBdyCycle D (S_uv ++ S_vu) := by
    have heq : a0_pre ++ (S_uv ++ av_suf ++ tailArcs.flatten) = AD.arcs.flatten := by
      conv_rhs => rw [harcs_split]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      have ha0 : a0_pre ++ a0_suf = a₀ := List.take_append_drop pu a₀
      have hav : av_pre ++ av_suf = av := List.take_append_drop pv av
      simp only [S_uv, List.append_assoc]
      rw [← List.append_assoc a0_pre a0_suf, ha0]
      congr 1; congr 1
      rw [← List.append_assoc av_pre av_suf, hav]
    have h1 := IsBdyCycle.rotate_append (heq.symm ▸ AD.bdy_cycle)
    simpa [S_uv, S_vu, List.append_assoc] using h1
  have huv_fst : (S_uv[0]'(List.length_pos_of_ne_nil huv_ne)).fst = (P[0]'hPpos).fst := by
    simp only [S_uv, List.append_assoc]
    rw [List.getElem_append_left (List.length_pos_of_ne_nil ha0_suf_ne)]
    simp only [a0_suf, List.getElem_drop, Nat.add_zero]
    exact hpu_eq
  have hvu_fst : (S_vu[0]'(List.length_pos_of_ne_nil hvu_ne)).fst =
      (P[P.length - 1]'(by omega)).snd := by
    simp only [S_vu, List.append_assoc]
    rw [List.getElem_append_left (List.length_pos_of_ne_nil hav_suf_ne)]
    simp only [av_suf, List.getElem_drop, Nat.add_zero]
    exact hpv_eq
  obtain ⟨_, _, hcyc₁, hcyc₂⟩ := bdyCycle_split_sides hP hdisjB hunionB hbdy₁ hbdy₂ hrot
    huv_ne hvu_ne huv_fst hvu_fst
  obtain ⟨hint₁, hint₂, _, _, _⟩ :=
    splitAlongPath_intVerts_partition hP hdisjF hunionF hunionB hbdy₁ hbdy₂
  -- Helper: split `AD.bags` the same way as `AD.arcs`.
  set B₀ := AD.bags[0]'(AD.len_eq ▸ AD.size_pos)
  set Bv := AD.bags[iv]'(AD.len_eq ▸ hiv)
  set midBags := (AD.bags.drop 1).take (iv - 1)
  set tailBags := AD.bags.drop (iv + 1)
  have hbags_split : AD.bags = [B₀] ++ midBags ++ [Bv] ++ tailBags := by
    have h0B : 0 < AD.bags.length := AD.len_eq ▸ AD.size_pos
    have hivB : iv < AD.bags.length := AD.len_eq ▸ hiv
    have h1 : AD.bags = B₀ :: AD.bags.drop 1 := by
      simpa [B₀] using List.drop_eq_getElem_cons h0B
    have h2 : AD.bags.drop 1 = midBags ++ AD.bags.drop iv := by
      conv_lhs => rw [← List.take_append_drop (iv - 1) (AD.bags.drop 1)]
      rw [List.drop_drop, show 1 + (iv - 1) = iv by omega]
    have h3 : AD.bags.drop iv = Bv :: tailBags := List.drop_eq_getElem_cons hivB
    rw [h1, h2, h3]; simp [List.append_assoc]
  have hold₁_nodup : ([Bv] ++ tailBags ++ [B₀]).Nodup := by
    have hnd : ([B₀] ++ midBags ++ ([Bv] ++ tailBags)).Nodup := by
      have h := AD.bags_nodup
      rw [hbags_split] at h
      simpa [List.append_assoc] using h
    have hrot_nd := List.nodup_append_comm.mp hnd
    have hsub : ([Bv] ++ tailBags ++ [B₀]).Sublist ([Bv] ++ tailBags ++ ([B₀] ++ midBags)) := by
      simp only [List.singleton_append]
      exact List.Sublist.cons_cons Bv ((List.Sublist.refl tailBags).append
        (List.Sublist.cons_cons B₀ (List.nil_sublist midBags)))
    exact hrot_nd.sublist hsub
  have hold₁_disj : ([Bv] ++ tailBags ++ [B₀]).Pairwise _root_.Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hget : ∀ (k : ℕ) (hk : k < ([Bv] ++ tailBags ++ [B₀]).length),
        ∃ m : ℕ, ∃ (hm : m < AD.bags.length),
          ([Bv] ++ tailBags ++ [B₀])[k] = AD.bags[m] ∧
          (k < 1 + tailBags.length → m = iv + k) ∧
          (k = 1 + tailBags.length → m = 0) := by
      intro k hk
      by_cases h1 : k = 0
      · subst h1; exact ⟨iv, AD.len_eq ▸ hiv, by simp [Bv], fun _ ↦ by omega, fun h ↦ by omega⟩
      · by_cases h2 : k < 1 + tailBags.length
        · refine ⟨iv + k, by simp [tailBags] at h2; omega, ?_, fun _ ↦ rfl, fun h ↦ by omega⟩
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton, tailBags, List.getElem_drop]
          congr 1; omega
        · have hk_eq : k = 1 + tailBags.length := by simp at hk; omega
          refine ⟨0, AD.len_eq ▸ AD.size_pos, ?_, fun h ↦ by omega, fun _ ↦ rfl⟩
          rw [List.getElem_append_right (by simp; omega)]
          simp [B₀]
    obtain ⟨mi, hmi, hgi, hi1, hi2⟩ := hget i hi
    obtain ⟨mj, hmj, hgj, hj1, hj2⟩ := hget j hj
    rw [hgi, hgj]
    have hne : mi ≠ mj := by
      by_cases h1 : j < 1 + tailBags.length
      · rw [hi1 (by omega), hj1 h1]; omega
      · have hj_eq : j = 1 + tailBags.length := by simp at hj; omega
        rw [hi1 (by omega), hj2 hj_eq]; omega
    exact AD.bags_disjoint_of_ne hmi hmj hne
  have hold₁_mem : ∀ B ∈ [Bv] ++ tailBags ++ [B₀], B ∈ AD.bags := by
    intro B hB
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with (rfl | h2) | rfl
    · exact List.getElem_mem _
    · exact List.mem_of_mem_drop h2
    · exact List.getElem_mem _
  have hold₂_nodup : ([B₀] ++ midBags ++ [Bv]).Nodup := by
    have hsub : ([B₀] ++ midBags ++ [Bv]).Sublist AD.bags := by
      rw [hbags_split]; exact List.sublist_append_left _ _
    exact AD.bags_nodup.sublist hsub
  have hold₂_disj : ([B₀] ++ midBags ++ [Bv]).Pairwise _root_.Disjoint := by
    have hsub : ([B₀] ++ midBags ++ [Bv]).Sublist AD.bags := by
      rw [hbags_split]; exact List.sublist_append_left _ _
    exact AD.bags_disj.sublist hsub
  have hold₂_mem : ∀ B ∈ [B₀] ++ midBags ++ [Bv], B ∈ AD.bags := by
    intro B hB
    have hsub : ([B₀] ++ midBags ++ [Bv]).Sublist AD.bags := by
      rw [hbags_split]; exact List.sublist_append_left _ _
    exact hsub.subset hB
  -- Construct `AD₁` on `D₁`.
  set P₀ := P[0]'hPpos
  have hP_cons : P = P₀ :: P.tail := by
    conv_lhs => rw [← List.cons_head_tail hP.ne_nil]
    simp [P₀, List.head_eq_getElem_zero]
  set arcs₁ := [av_suf] ++ tailArcs ++ [a0_pre ++ [P₀]] ++ newArcs₁
  set bags₁ := [Bv] ++ tailBags ++ [B₀] ++ newBags₁
  have hflat₁ : arcs₁.flatten = S_vu ++ P := by
    simp only [arcs₁, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      hnew₁_flat, S_vu, List.append_assoc]
    congr 1; congr 1; congr 1
    simpa [List.cons_append] using hP_cons.symm
  have htail_len : tailArcs.length = tailBags.length := by simp [tailArcs, tailBags, AD.len_eq]
  have hlen₁ : arcs₁.length = bags₁.length := by
    simp [arcs₁, bags₁, htail_len, hnew₁_len]
  let AD₁ : ArcDecomp D₁ :=
    { arcs := arcs₁
      bags := bags₁
      len_eq := hlen₁
      arcs_ne_nil := by simp [arcs₁]
      each_ne_nil := by
        intro a ha
        simp only [arcs₁, List.mem_append, List.mem_singleton] at ha
        rcases ha with ((rfl | h2) | rfl) | h4
        · exact hav_suf_ne
        · exact AD.each_ne_nil a (List.mem_of_mem_drop h2)
        · simp
        · exact hnew₁_ne a h4
      bdy_cycle := hflat₁.symm ▸ hcyc₁
      bags_nodup := by
        rw [List.nodup_append]
        refine ⟨hold₁_nodup, hnew₁_nodup, fun a ha b hb heq ↦ ?_⟩
        subst heq
        obtain ⟨v, hv⟩ := hnew₁_nonempty a hb
        exact Finset.disjoint_left.mp (hnew₁_disj_old a hb a (hold₁_mem a ha)) hv hv
      bags_disj := by
        rw [List.pairwise_append]
        exact ⟨hold₁_disj, hnew₁_disj, fun a ha b hb ↦ hnew₁_disj_old b hb a (hold₁_mem a ha)⟩
      bags_nonempty := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_nonempty B (hold₁_mem B h1)
        · exact hnew₁_nonempty B h2
      bags_disj_int := by
        intro B hB v hv hint
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_disj_int B (hold₁_mem B h1) v hv (hint₁ hint)
        · exact hnew₁_disj_int B h2 v hv hint
      arc_fst_mem := by
        intro i hi d hd
        by_cases h1 : i = 0
        · subst h1
          simp only [arcs₁, bags₁, List.append_assoc, List.cons_append, List.nil_append,
            List.getElem_cons_zero] at hd ⊢
          exact AD.arc_fst_mem iv hiv d (List.mem_of_mem_drop hd)
        · by_cases h2 : i < 1 + tailArcs.length
          · have hgi : arcs₁[i] = tailArcs[i - 1]'(by omega) := by
              simp only [arcs₁]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            have hgb : bags₁[i]'(hlen₁ ▸ hi) = tailBags[i - 1]'(by omega) := by
              simp only [bags₁]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            rw [hgi] at hd; rw [hgb]
            simp only [tailArcs, tailBags, List.getElem_drop] at hd ⊢
            exact AD.arc_fst_mem (iv + 1 + (i - 1)) (by simp [tailArcs] at h2; omega) d hd
          · by_cases h3 : i = 1 + tailArcs.length
            · have hgi : arcs₁[i] = a0_pre ++ [P₀] := by
                simp only [arcs₁]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              have hgb : bags₁[i]'(hlen₁ ▸ hi) = B₀ := by
                simp only [bags₁]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              rw [hgi] at hd; rw [hgb]
              rcases List.mem_append.mp hd with hpre | hp0
              · exact AD.arc_fst_mem 0 AD.size_pos d (List.mem_of_mem_take hpre)
              · simp only [List.mem_singleton] at hp0; subst hp0; exact hu_bag
            · have hgi : arcs₁[i] = newArcs₁[i - (2 + tailArcs.length)]'(by
                  simp [arcs₁] at hi; omega) := by
                simp only [arcs₁]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              have hgb : bags₁[i]'(hlen₁ ▸ hi) = newBags₁[i - (2 + tailArcs.length)]'(by
                  simp [arcs₁] at hi; omega) := by
                simp only [bags₁]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp [htail_len]; omega
              rw [hgi] at hd; rw [hgb]
              exact hnew₁_fst (i - (2 + tailArcs.length)) (by simp [arcs₁] at hi; omega) d hd }
  -- Construct `AD₂` on `D₂`.
  set Q := P.reverse.map Dart.symm
  have hQ_ne : Q ≠ [] := by intro h; exact hP.ne_nil (by simpa [Q] using h)
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ_ne
  set Q₀ := Q[0]'hQpos
  have hQ_cons : Q = Q₀ :: Q.tail := by
    conv_lhs => rw [← List.cons_head_tail hQ_ne]
    simp [Q₀, List.head_eq_getElem_zero]
  have hQ0_fst : Q₀.fst = (P[P.length - 1]'(by omega)).snd := by
    simp only [Q₀, Q, List.getElem_map, List.getElem_reverse]
    rfl
  set arcs₂ := [a0_suf] ++ midArcs ++ [av_pre ++ [Q₀]] ++ newArcs₂
  set bags₂ := [B₀] ++ midBags ++ [Bv] ++ newBags₂
  have hflat₂ : arcs₂.flatten = S_uv ++ Q := by
    simp only [arcs₂, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      hnew₂_flat, S_uv, List.append_assoc]
    congr 1; congr 1; congr 1
    simpa [List.cons_append] using hQ_cons.symm
  have hmid_len : midArcs.length = midBags.length := by simp [midArcs, midBags, AD.len_eq]
  have hlen₂ : arcs₂.length = bags₂.length := by
    simp [arcs₂, bags₂, hmid_len, hnew₂_len]
  let AD₂ : ArcDecomp D₂ :=
    { arcs := arcs₂
      bags := bags₂
      len_eq := hlen₂
      arcs_ne_nil := by simp [arcs₂]
      each_ne_nil := by
        intro a ha
        simp only [arcs₂, List.mem_append, List.mem_singleton] at ha
        rcases ha with ((rfl | h2) | rfl) | h4
        · exact ha0_suf_ne
        · exact AD.each_ne_nil a (List.mem_of_mem_drop (List.mem_of_mem_take h2))
        · simp
        · exact hnew₂_ne a h4
      bdy_cycle := hflat₂.symm ▸ hcyc₂
      bags_nodup := by
        rw [List.nodup_append]
        refine ⟨hold₂_nodup, hnew₂_nodup, fun a ha b hb heq ↦ ?_⟩
        subst heq
        obtain ⟨v, hv⟩ := hnew₂_nonempty a hb
        exact Finset.disjoint_left.mp (hnew₂_disj_old a hb a (hold₂_mem a ha)) hv hv
      bags_disj := by
        rw [List.pairwise_append]
        exact ⟨hold₂_disj, hnew₂_disj, fun a ha b hb ↦ hnew₂_disj_old b hb a (hold₂_mem a ha)⟩
      bags_nonempty := by
        intro B hB
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_nonempty B (hold₂_mem B h1)
        · exact hnew₂_nonempty B h2
      bags_disj_int := by
        intro B hB v hv hint
        rcases List.mem_append.mp hB with h1 | h2
        · exact AD.bags_disj_int B (hold₂_mem B h1) v hv (hint₂ hint)
        · exact hnew₂_disj_int B h2 v hv hint
      arc_fst_mem := by
        intro i hi d hd
        by_cases h1 : i = 0
        · subst h1
          simp only [arcs₂, bags₂, List.append_assoc, List.cons_append, List.nil_append,
            List.getElem_cons_zero] at hd ⊢
          exact AD.arc_fst_mem 0 AD.size_pos d (List.mem_of_mem_drop hd)
        · by_cases h2 : i < 1 + midArcs.length
          · have hgi : arcs₂[i] = midArcs[i - 1]'(by omega) := by
              simp only [arcs₂]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            have hgb : bags₂[i]'(hlen₂ ▸ hi) = midBags[i - 1]'(by omega) := by
              simp only [bags₂]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            rw [hgi] at hd; rw [hgb]
            simp only [midArcs, midBags, List.getElem_take, List.getElem_drop] at hd ⊢
            exact AD.arc_fst_mem (1 + (i - 1)) (by simp [midArcs] at h2; omega) d hd
          · by_cases h3 : i = 1 + midArcs.length
            · have hgi : arcs₂[i] = av_pre ++ [Q₀] := by
                simp only [arcs₂]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              have hgb : bags₂[i]'(hlen₂ ▸ hi) = Bv := by
                simp only [bags₂]
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp
              rw [hgi] at hd; rw [hgb]
              rcases List.mem_append.mp hd with hpre | hq0
              · exact AD.arc_fst_mem iv hiv d (List.mem_of_mem_take hpre)
              · simp only [List.mem_singleton] at hq0; subst hq0; rw [hQ0_fst]; exact hv_bag
            · have hgi : arcs₂[i] = newArcs₂[i - (2 + midArcs.length)]'(by
                  simp [arcs₂] at hi; omega) := by
                simp only [arcs₂]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              have hgb : bags₂[i]'(hlen₂ ▸ hi) = newBags₂[i - (2 + midArcs.length)]'(by
                  simp [arcs₂] at hi; omega) := by
                simp only [bags₂]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp [hmid_len]; omega
              rw [hgi] at hd; rw [hgb]
              exact hnew₂_fst (i - (2 + midArcs.length)) (by simp [arcs₂] at hi; omega) d hd }
  exact ⟨AD₁, AD₂, rfl, rfl⟩

end ArcSplitting

end PaperLib.ProductStructure
