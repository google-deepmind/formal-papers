module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexSepEvent

/-!
# Third-Arm Characterization of Separation Difference Events

This file proves the deterministic third-arm characterization for the separation difference event
`E_A(hexNeighbor z j) \ E_A(z)` at every interior hexagonal vertex `z` of a hexagonal Jordan
domain `D` with three convex arc corners `IsThreeArcCorners D e₀ k₁ k₂`.

## Main Results
1. `dualCutPotential_const_on_disjoint_walk`: any dual-cut potential is constant on all vertices
   of faces along any primal walk disjoint from the cutting path.
2. `sepEvent_sdiff_face_false`: on `E_A(w_j) \ E_A(z)`, the third incident face
   `hexFace z (j + 1)` must be `false`.
3. `not_mem_sepEvent_of_false_walk_to_arcA` and `exists_false_walk_to_arcA_of_sep_sdiff`:
   existence of a `false` primal walk in `D` from `hexFace z (j + 1)` to `arcA` characterizes
   the non-occurrence of `E_A(z)` on `E_A(w_j)`.
-/

@[expose] public section

namespace ProbabilityTheory

open scoped Topology

/-! ### Section 1: Interior Hexagonal Vertices, Potential Constancy, and Third-Face Color -/

section InteriorAndThirdFace

/-- A hexagonal vertex `z` is interior to `D` if all three incident triangular faces belong to
`D`. -/
def IsInteriorHexVertex (D : Finset (ℤ × ℤ)) (z : HexVertex) : Prop :=
  ∀ j : Fin 3, hexFace z j ∈ D

@[simp] theorem isInteriorHexVertex_iff {D : Finset (ℤ × ℤ)} {z : HexVertex} :
    IsInteriorHexVertex D z ↔ ∀ j : Fin 3, hexFace z j ∈ D := Iff.rfl

theorem IsInteriorHexVertex.mem_domVerts {D : Finset (ℤ × ℤ)} {z : HexVertex}
    (hz : IsInteriorHexVertex D z) : z ∈ domVerts D :=
  mem_domVerts_iff.mpr ⟨0, hz 0⟩

theorem IsInteriorHexVertex.edge_mem_inDomEdges {D : Finset (ℤ × ℤ)} {z : HexVertex}
    (hz : IsInteriorHexVertex D z) (j : Fin 3) : (z, j) ∈ inDomEdges D :=
  mem_inDomEdges_iff.mpr (Or.inl (by rw [hexLeft_def]; exact hz j))

theorem IsInteriorHexVertex.neighbor_mem_domVerts {D : Finset (ℤ × ℤ)} {z : HexVertex}
    (hz : IsInteriorHexVertex D z) (j : Fin 3) : hexNeighbor z j ∈ domVerts D :=
  (mem_domVerts_of_inDomEdges (hz.edge_mem_inDomEdges j)).2

theorem IsInteriorHexVertex.not_mem_bdryEdges {D : Finset (ℤ × ℤ)} {z : HexVertex}
    (hz : IsInteriorHexVertex D z) (j : Fin 3) : (z, j) ∉ bdryEdges D := by
  intro h
  exact (mem_bdryEdges_iff.mp h).2 (by rw [hexRight_def]; exact hz (j + 2))

theorem IsInteriorHexVertex.rev_not_mem_bdryEdges {D : Finset (ℤ × ℤ)} {z : HexVertex}
    (hz : IsInteriorHexVertex D z) (j : Fin 3) : hexRev (z, j) ∉ bdryEdges D := by
  intro h
  exact (mem_bdryEdges_iff.mp h).2 (by rw [hexRight_hexRev, hexLeft_def]; exact hz j)

/-- Concatenating two simple walks with disjoint supports across a connecting edge produces a
simple path. -/
theorem isPath_append_cons_of_disjoint {a b c d : ℤ × ℤ}
    {w₁ : SimpleGraph.triangularLatticeGraph.Walk a b}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj b c)
    {w₂ : SimpleGraph.triangularLatticeGraph.Walk c d}
    (h₁ : w₁.IsPath) (h₂ : w₂.IsPath)
    (hdisj : ∀ x ∈ w₁.support, x ∉ w₂.support) :
    (w₁.append (SimpleGraph.Walk.cons hadj w₂)).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
  exact ⟨h₁.support_nodup, h₂.support_nodup, fun x hx₁ y hy₂ hxy ↦ hdisj x hx₁ (hxy ▸ hy₂)⟩

/-- If `w = w₁.append (cons hadj w₂)` is a simple path, then `w₁` and `w₂` are simple paths with
disjoint supports. -/
theorem isPath_split_append_cons {a b c d : ℤ × ℤ}
    {w₁ : SimpleGraph.triangularLatticeGraph.Walk a b}
    {hadj : SimpleGraph.triangularLatticeGraph.Adj b c}
    {w₂ : SimpleGraph.triangularLatticeGraph.Walk c d}
    (hw : (w₁.append (SimpleGraph.Walk.cons hadj w₂)).IsPath) :
    w₁.IsPath ∧ w₂.IsPath ∧ ∀ x ∈ w₁.support, x ∉ w₂.support := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append] at hw
  exact ⟨(SimpleGraph.Walk.isPath_def _).mpr hw.1, (SimpleGraph.Walk.isPath_def _).mpr hw.2.1,
    fun x hx₁ hx₂ ↦ hw.2.2 x hx₁ x hx₂ rfl⟩

/-- Any dual-cut potential `ψ` is constant across all 6 vertices of any face `f ∈ D` disjoint from
the cutting walk `w`. -/
theorem dualCutPotential_const_on_face {D : Finset (ℤ × ℤ)} {ea eb : HexDirEdge}
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    {ψ : HexVertex → ZMod 2}
    (hψ : ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = dualCutPred w ea eb e)
    {f : ℤ × ℤ} (hfD : f ∈ D) (hfw : f ∉ w.support) (i₁ i₂ : Fin 6) :
    ψ (faceEdge f i₁).1 = ψ (faceEdge f i₂).1 := by
  have hstep : ∀ i : Fin 6, ψ (faceEdge f (i + 1)).1 = ψ (faceEdge f i).1 := by
    intro i
    have hin : faceEdge f i ∈ inDomEdges D := faceEdge_mem_inDomEdges hfD i
    have hcut : dualCutPred w ea eb (faceEdge f i) = 0 := by
      rw [dualCutPred_eq_zero_iff]
      rintro (h | h | h | h | h)
      · have hL := congrArg hexLeft h
        rw [hexLeft_faceEdge] at hL
        exact hfw (hL ▸ SimpleGraph.Walk.start_mem_support w)
      · have hR := congrArg hexRight h
        rw [hexRight_hexRev, hexLeft_faceEdge] at hR
        exact (mem_bdryEdges_iff.mp hea).2 (hR ▸ hfD)
      · have hL := congrArg hexLeft h
        rw [hexLeft_faceEdge] at hL
        exact hfw (hL ▸ SimpleGraph.Walk.end_mem_support w)
      · have hR := congrArg hexRight h
        rw [hexRight_hexRev, hexLeft_faceEdge] at hR
        exact (mem_bdryEdges_iff.mp heb).2 (hR ▸ hfD)
      · rw [hexLeft_faceEdge] at h
        exact hfw (SimpleGraph.Walk.fst_mem_support_of_mem_edges w h)
    have hψe := hψ (faceEdge f i) hin
    rw [hcut, hexTarget_faceEdge] at hψe
    have hadd := congrArg (· + ψ (faceEdge f i).1) hψe
    simpa [add_assoc, CharTwo.add_self_eq_zero] using hadd
  have hzero : ∀ i : Fin 6, ψ (faceEdge f i).1 = ψ (faceEdge f 0).1 := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk : k < 6 := by omega
      have hsucc : (⟨k + 1, hn⟩ : Fin 6) = ⟨k, hk⟩ + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hn]
      rw [hsucc, hstep, ih hk]
  rw [hzero i₁, hzero i₂]

/-- A dual-cut potential `ψ` is constant across all vertices of all faces visited by any primal
walk `w_disj` in `D` whose support is disjoint from `w`. -/
theorem dualCutPotential_const_on_disjoint_walk {D : Finset (ℤ × ℤ)} {ea eb : HexDirEdge}
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    {ψ : HexVertex → ZMod 2}
    (hψ : ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = dualCutPred w ea eb e)
    {u v : ℤ × ℤ} (w_disj : SimpleGraph.triangularLatticeGraph.Walk u v)
    (hwD : ∀ f ∈ w_disj.support, f ∈ D)
    (hdisj : ∀ f ∈ w_disj.support, f ∉ w.support) (iu iv : Fin 6) :
    ψ (faceEdge u iu).1 = ψ (faceEdge v iv).1 := by
  induction w_disj generalizing iu iv with
  | @nil a =>
    exact dualCutPotential_const_on_face hea heb hψ
      (hwD a (SimpleGraph.Walk.start_mem_support _))
      (hdisj a (SimpleGraph.Walk.start_mem_support _)) iu iv
  | @cons a b c hadj w' ih =>
    have haD : a ∈ D := hwD a (SimpleGraph.Walk.start_mem_support _)
    have haw : a ∉ w.support := hdisj a (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨ia, hia⟩ := exists_faceEdge_of_adj hadj
    have hrevL : hexLeft (hexRev (faceEdge a ia)) = b := by rw [hexLeft_hexRev, hia]
    obtain ⟨ib, hib⟩ := exists_faceEdge_of_hexLeft hrevL
    have hv_eq : (faceEdge a (ia + 1)).1 = (faceEdge b ib).1 := by
      rw [← hexTarget_faceEdge, hib]; rfl
    have h1 := dualCutPotential_const_on_face hea heb hψ haD haw iu (ia + 1)
    have h2 := ih (fun f hf ↦ hwD f (List.mem_cons_of_mem _ hf))
      (fun f hf ↦ hdisj f (List.mem_cons_of_mem _ hf)) ib iv
    rw [h1, hv_eq, h2]

private lemma exists_dualCutPotential_of_arc_indices {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ p q : ℕ}
    (hp2 : p < k₂) (hq1 : k₂ ≤ q) (hq2 : q < bdryOrbitLen D e₀)
    {w : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))}
    (hw : w.IsPath) (hwD : ∀ f ∈ w.support, f ∈ D) :
    p < q ∧ (bdryNext D)^[p] e₀ ∈ bdryEdges D ∧ (bdryNext D)^[q] e₀ ∈ bdryEdges D ∧
      (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ ∧
      ∃ ψ : HexVertex → ZMod 2, ψ e₀.1 = 0 ∧
        ∀ e ∈ inDomEdges D,
          ψ (hexTarget e) + ψ e.1 =
            dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e := by
  have hpq : p < q := lt_of_lt_of_le hp2 hq1
  have hea_m := bdryNext_iterate_mem he₀ p
  have heb_m := bdryNext_iterate_mem he₀ q
  have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
    have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
  exact ⟨hpq, hea_m, heb_m, hne, exists_dualCutPotential hD he₀ hea_m heb_m hne hw hwD⟩

/-- If there is a `false` primal walk in `D` from a face `f` incident to `z` to `arcA`, then
`σ ∉ sepEvent D e₀ k₁ k₂ z`. -/
theorem not_mem_sepEvent_of_false_walk_to_arcA {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} {j : Fin 3}
    {σ : (ℤ × ℤ) → Bool}
    (hfalse : HasPrimalWalk D σ false {hexFace z j} (edgeFaces (bdryArc D e₀ 0 k₁))) :
    σ ∉ sepEvent D e₀ k₁ k₂ z := by
  rintro ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩
  obtain ⟨u, hu, v, hv, wf, hwf⟩ := hfalse
  rw [Finset.mem_singleton] at hu; subst hu
  obtain ⟨ec, hec, hvec⟩ := mem_edgeFaces.mp hv
  rw [mem_bdryArc_iff] at hea heb hec
  obtain ⟨p, hp1, hp2, rfl⟩ := hea
  obtain ⟨q, hq1, hq2, rfl⟩ := heb
  obtain ⟨r, hr0, hr1, rfl⟩ := hec
  have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
  obtain ⟨hpq, hea_m, heb_m, hne, ψ, hψ0, hψ⟩ :=
    exists_dualCutPotential_of_arc_indices hD he₀ hp2 hq1 hq2 hw hwD
  have hzD : hexFace z j ∈ D := (hwf _ (SimpleGraph.Walk.start_mem_support wf)).1
  have hz_dom : z ∈ domVerts D := mem_domVerts_iff.mpr ⟨j, hzD⟩
  have hψ1 := (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ hz_dom).mp hsep
  have hdisj : ∀ f ∈ wf.support, f ∉ w.support := fun f hff hfw ↦
    Bool.noConfusion ((hwf f hff).2.symm.trans (hwσ f hfw).2)
  obtain ⟨iz, hiz⟩ := exists_faceEdge_of_hexLeft (e := (z, j)) (by rw [hexLeft_def])
  obtain ⟨ir, hir⟩ := exists_faceEdge_of_hexLeft (e := (bdryNext D)^[r] e₀) hvec
  have hconst := dualCutPotential_const_on_disjoint_walk hea_m heb_m hψ wf
    (fun f hf ↦ (hwf f hf).1) hdisj iz ir
  have hz_eq : (faceEdge (hexFace z j) iz).1 = z := by rw [hiz]
  have hr_eq : (faceEdge v ir).1 = ((bdryNext D)^[r] e₀).1 := by rw [hir]
  rw [hz_eq, hr_eq] at hconst
  have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwD hψ0 hψ r
    (by have := hc.k1_lt_k2; have := hc.k2_lt_N; omega)
  have hnot : ¬ (p < r ∧ r ≤ q) := by omega
  simp only [hnot, ↓reduceIte] at hbdry
  rw [hconst, hbdry] at hψ1
  exact zero_ne_one hψ1

/-- On the difference event `E_A(hexNeighbor z j) \ E_A(z)` at an interior hexagonal vertex `z`,
the third incident face `hexFace z (j + 1)` must be `false`. -/
theorem sepEvent_sdiff_face_false {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3) {σ : (ℤ × ℤ) → Bool}
    (hmem : σ ∈ sepEvent D e₀ k₁ k₂ (hexNeighbor z j))
    (hnot : σ ∉ sepEvent D e₀ k₁ k₂ z) :
    σ (hexFace z (j + 1)) = false := by
  by_contra hne_false
  have hσ1 : σ (hexFace z (j + 1)) = true := Bool.eq_true_of_not_eq_false hne_false
  obtain ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩ := hmem
  rw [mem_bdryArc_iff] at hea heb
  obtain ⟨p, hp1, hp2, rfl⟩ := hea
  obtain ⟨q, hq1, hq2, rfl⟩ := heb
  have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
  obtain ⟨hpq, hea_m, heb_m, hne, ψ, hψ0, hψ⟩ :=
    exists_dualCutPotential_of_arc_indices hD he₀ hp2 hq1 hq2 hw hwD
  have hψw : ψ (hexNeighbor z j) = 1 :=
    (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
      (hz.neighbor_mem_domVerts j)).mp hsep
  have hψz : ψ z = 0 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ψ z) with h0 | h1
    · exact h0
    · exfalso
      exact hnot ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
        _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, w, hw, hwσ,
        (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
          hz.mem_domVerts).mpr h1⟩
  have hL : hexLeft (z, j) ∈ D := by rw [hexLeft_def]; exact hz j
  have hR : hexRight (z, j) ∈ D := by rw [hexRight_def]; exact hz (j + 2)
  obtain ⟨w₁, hadj, w₂, hw_eq⟩ := walk_splits_at_oriented_cut he₀ hpq hq2 hw hwD hψ0 hψ hL hR
    hψz (by simpa [hexTarget_def] using hψw)
  rw [hw_eq] at hw
  obtain ⟨hw₁, hw₂, hdisj⟩ := isPath_split_append_cons hw
  have hw₁σ : ∀ f ∈ w₁.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
    apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ hf
  have hw₂σ : ∀ f ∈ w₂.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
    apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      List.tail_cons]
    exact List.mem_append_right _ hf
  let f₀ := hexLeft (z, j)
  let f₁ := hexFace z (j + 1)
  let f₂ := hexRight (z, j)
  have hj10 : j + 1 ≠ j := by fin_cases j <;> decide
  have hj21 : j + 2 ≠ j + 1 := by fin_cases j <;> decide
  have hadj₁₀ : SimpleGraph.triangularLatticeGraph.Adj f₁ f₀ :=
    by change SimpleGraph.triangularLatticeGraph.Adj (hexFace z (j + 1)) (hexLeft (z, j))
       rw [hexLeft_def]; exact hexFace_adj_hexFace z hj10
  have hadj₂₁ : SimpleGraph.triangularLatticeGraph.Adj f₂ f₁ :=
    by change SimpleGraph.triangularLatticeGraph.Adj (hexRight (z, j)) (hexFace z (j + 1))
       rw [hexRight_def]; exact hexFace_adj_hexFace z hj21
  have hgoal : ∀ (w' : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))),
      w'.IsPath → (∀ f ∈ w'.support, f ∈ D ∧ σ f = true) →
      (∃ (u v : ℤ × ℤ)
        (wa : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀)) u)
        (hadj' : SimpleGraph.triangularLatticeGraph.Adj u v)
        (wb : SimpleGraph.triangularLatticeGraph.Walk v (hexLeft ((bdryNext D)^[q] e₀)))
        (e' : HexDirEdge),
        w' = wa.append (SimpleGraph.Walk.cons hadj' wb) ∧
        hexRight e' = u ∧ hexLeft e' = v ∧ hexTarget e' = z) → False := by
    intro w' hw' hw'σ ⟨u, v, wa, hadj', wb, e', hweq, hRe', hLe', hTe'⟩
    have hw'D : ∀ f ∈ w'.support, f ∈ D := fun f hf ↦ (hw'σ f hf).1
    obtain ⟨ψ', hψ'0, hψ'⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw' hw'D
    have hor := oriented_crossing_of_append he₀ hpq hq2 hw' hw'D hψ'0 hψ' wa hadj' wb hweq hRe' hLe'
    rw [hTe'] at hor
    exact hnot ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, w', hw', hw'σ,
      (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw' hw'D hψ'0 hψ'
        hz.mem_domVerts).mpr hor.2⟩
  by_cases hf1_w2 : f₁ ∈ w₂.support
  · set w₂' := w₂.dropUntil f₁ hf1_w2
    have hw₂' : w₂'.IsPath := hw₂.dropUntil hf1_w2
    have hw₂'_sub : ∀ x ∈ w₂'.support, x ∈ w₂.support :=
      fun x hx ↦ SimpleGraph.Walk.support_dropUntil_subset_support w₂ hf1_w2 hx
    set w' := w₁.append (SimpleGraph.Walk.cons hadj₂₁ w₂')
    have hw' : w'.IsPath := isPath_append_cons_of_disjoint hadj₂₁ hw₁ hw₂'
      (fun x hx₁ hx₂ ↦ hdisj x hx₁ (hw₂'_sub x hx₂))
    have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := by
      intro f hf
      dsimp only [w'] at hf
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.mem_append] at hf
      rcases hf with h1 | h2
      · exact hw₁σ f h1
      · exact hw₂σ f (hw₂'_sub f h2)
    refine hgoal w' hw' hw'σ ⟨f₂, f₁, w₁, hadj₂₁, w₂', hexRev (z, j + 2), rfl, ?_, ?_, ?_⟩
    · rw [hexRight_hexRev, hexLeft_def]; exact (hexRight_def (z, j)).symm
    · rw [hexLeft_hexRev, hexRight_def]
      have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
      rw [this]
    · exact hexTarget_hexRev (z, j + 2)
  · by_cases hf1_w1 : f₁ ∈ w₁.support
    · set w₁' := w₁.takeUntil f₁ hf1_w1
      have hw₁' : w₁'.IsPath := hw₁.takeUntil hf1_w1
      have hw₁'_sub : ∀ x ∈ w₁'.support, x ∈ w₁.support :=
        fun x hx ↦ SimpleGraph.Walk.support_takeUntil_subset_support w₁ hf1_w1 hx
      set w' := w₁'.append (SimpleGraph.Walk.cons hadj₁₀ w₂)
      have hw' : w'.IsPath := isPath_append_cons_of_disjoint hadj₁₀ hw₁' hw₂
        (fun x hx₁ hx₂ ↦ hdisj x (hw₁'_sub x hx₁) hx₂)
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := by
        intro f hf
        dsimp only [w'] at hf
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          List.mem_append] at hf
        rcases hf with h1 | h2
        · exact hw₁σ f (hw₁'_sub f h1)
        · exact hw₂σ f h2
      refine hgoal w' hw' hw'σ ⟨f₁, f₀, w₁', hadj₁₀, w₂, hexRev (z, j + 1), rfl, ?_, ?_, ?_⟩
      · rw [hexRight_hexRev, hexLeft_def]
      · rw [hexLeft_hexRev, hexRight_def]
        have : j + 1 + 2 = j := by fin_cases j <;> decide
        rw [this]; exact (hexLeft_def (z, j)).symm
      · exact hexTarget_hexRev (z, j + 1)
    · set w₁' := w₁.append (SimpleGraph.Walk.cons hadj₂₁ SimpleGraph.Walk.nil)
      have hw₁' : w₁'.IsPath :=
        isPath_append_cons_of_disjoint hadj₂₁ hw₁ SimpleGraph.Walk.IsPath.nil
        (fun x hx₁ hx₂ ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx₂
          exact hf1_w1 (hx₂ ▸ hx₁))
      have hw₁'_sub : ∀ x ∈ w₁'.support, x ∈ w₁.support ∨ x = f₁ := by
        intro x hx
        dsimp only [w₁'] at hx
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hx
        exact hx
      set w' := w₁'.append (SimpleGraph.Walk.cons hadj₁₀ w₂)
      have hw' : w'.IsPath := isPath_append_cons_of_disjoint hadj₁₀ hw₁' hw₂
        (fun x hx₁ hx₂ ↦ by
          rcases hw₁'_sub x hx₁ with h1 | rfl
          · exact hdisj x h1 hx₂
          · exact hf1_w2 hx₂)
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := by
        intro f hf
        dsimp only [w'] at hf
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          List.mem_append] at hf
        rcases hf with h1 | h2
        · rcases hw₁'_sub f h1 with h1' | rfl
          · exact hw₁σ f h1'
          · exact ⟨hz (j + 1), hσ1⟩
        · exact hw₂σ f h2
      refine hgoal w' hw' hw'σ ⟨f₁, f₀, w₁', hadj₁₀, w₂, hexRev (z, j + 1), rfl, ?_, ?_, ?_⟩
      · rw [hexRight_hexRev, hexLeft_def]
      · rw [hexLeft_hexRev, hexRight_def]
        have : j + 1 + 2 = j := by fin_cases j <;> decide
        rw [this]; exact (hexLeft_def (z, j)).symm
      · exact hexTarget_hexRev (z, j + 1)

end InteriorAndThirdFace

/-! ### Section 2: Existence of the Third `false` Arm to `arcA` -/

section ThirdArmToArcA

private lemma fin3_add2_add2 (r : Fin 3) : r + 2 + 2 = r + 1 := by fin_cases r <;> decide

private lemma fin3_add1_add2 (r : Fin 3) : r + 1 + 2 = r := by fin_cases r <;> decide

private theorem bdryNext_eq_of_subset_mem {F D : Finset (ℤ × ℤ)} (hFD : F ⊆ D) {e : HexDirEdge}
    (heD : bdryNext F e ∈ bdryEdges D) :
    bdryNext F e = bdryNext D e := by
  have hRnot : hexRight (bdryNext F e) ∉ D := (mem_bdryEdges_iff.mp heD).2
  rw [bdryNext_def, bdryNext_def]
  by_cases hF : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ F
  · simp only [hF, hFD hF, ↓reduceIte]
  · by_cases hD1 : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D
    · exfalso
      rw [bdryNext_def] at hRnot
      simp only [hF, ↓reduceIte, hexRight_def, fin3_add2_add2] at hRnot
      exact hRnot hD1
    · simp only [hF, hD1, ↓reduceIte]

private theorem hexRight_bdryNext_of_mem_bdryEdges {F D : Finset (ℤ × ℤ)} {e : HexDirEdge}
    (heD : e ∈ bdryEdges D) (hR : hexRight (bdryNext F e) ∈ D) :
    hexRight (bdryNext F e) = hexLeft (bdryNext D e) := by
  have heR : hexRight e ∉ D := (mem_bdryEdges_iff.mp heD).2
  have hlr := hexFace_rev_left_right e.1 e.2
  rw [bdryNext_def] at hR ⊢
  split_ifs at hR ⊢ with hF
  · exfalso
    rw [hexRight_def, fin3_add1_add2, hexTarget_def, hlr.1, ← hexRight_def] at hR
    exact heR hR
  · rw [hexRight_def, fin3_add2_add2] at hR ⊢
    rw [bdryNext_def]
    simp only [hR, ↓reduceIte, hexLeft_def]

private theorem hexRight_bdryPrev_of_mem_bdryEdges {F D : Finset (ℤ × ℤ)} {e : HexDirEdge}
    (heD : e ∈ bdryEdges D) (hR : hexRight (bdryPrev F e) ∈ D) :
    hexRight (bdryPrev F e) = hexLeft (bdryPrev D e) := by
  have heR : hexRight e ∉ D := (mem_bdryEdges_iff.mp heD).2
  rw [bdryPrev_def] at hR ⊢
  split_ifs at hR ⊢ with hF
  · exfalso
    rw [hexRight_hexRev, hexLeft_def] at hR
    exact heR (by simpa [hexRight_def] using hR)
  · rw [hexRight_hexRev, hexLeft_def] at hR ⊢
    rw [bdryPrev_def]
    simp only [hR, ↓reduceIte, hexLeft_hexRev, hexRight_def, fin3_add2_add2]

private theorem hexRight_bdryNext_step (F : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexRight (bdryNext F e) = hexRight e ∨
      (SimpleGraph.triangularLatticeGraph.Adj (hexRight (bdryNext F e)) (hexRight e) ∧
        ∃ e_turn : HexDirEdge, hexRight e_turn = hexRight (bdryNext F e) ∧
          hexLeft e_turn = hexRight e ∧ hexTarget e_turn = hexTarget e) := by
  have hlr := hexFace_rev_left_right e.1 e.2
  rw [bdryNext_def]
  split_ifs with hF
  · left
    rw [hexRight_def, fin3_add1_add2, hexTarget_def, hlr.1, ← hexRight_def]
  · right
    set v := hexTarget e
    set r := hexRevIdx e.1 e.2
    set e_turn : HexDirEdge := hexRev (v, r + 1)
    have hR : hexRight e_turn = hexRight (v, r + 2) := by
      rw [hexRight_hexRev, hexLeft_def, hexRight_def, fin3_add2_add2]
    have hL : hexLeft e_turn = hexRight e := by
      rw [hexLeft_hexRev, hexRight_def, fin3_add1_add2]
      exact hlr.1.trans (hexRight_def e).symm
    have hT : hexTarget e_turn = v := hexTarget_hexRev (v, r + 1)
    have hadj : SimpleGraph.triangularLatticeGraph.Adj (hexRight (v, r + 2)) (hexRight e) := by
      rw [← hR, ← hL]
      exact (hexLeft_adj_hexRight e_turn).symm
    exact ⟨hadj, e_turn, hR, hL, hT⟩

private theorem exists_rev_walk_along_bdryRight {F D : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {e_in : HexDirEdge} {a b : ℕ} (hab : a ≤ b)
    (hR : ∀ t, a ≤ t → t ≤ b → hexRight ((bdryNext F)^[t] e_in) ∈ D ∧
      σ (hexRight ((bdryNext F)^[t] e_in)) = true) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk
        (hexRight ((bdryNext F)^[b] e_in)) (hexRight ((bdryNext F)^[a] e_in)),
      (∀ f ∈ w.support, ∃ t, a ≤ t ∧ t ≤ b ∧ f = hexRight ((bdryNext F)^[t] e_in)) ∧
      (∀ f ∈ w.support, f ∈ D ∧ σ f = true) ∧
      (∀ d ∈ w.darts, ∃ t, a ≤ t ∧ t < b ∧
        d.fst = hexRight ((bdryNext F)^[t + 1] e_in) ∧
        d.snd = hexRight ((bdryNext F)^[t] e_in)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, ?_, ?_, ?_⟩
    · intro f hf
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hf
      exact ⟨a, le_rfl, le_rfl, hf⟩
    · intro f hf
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hf
      exact hf ▸ hR a le_rfl le_rfl
    · intro d hd; simp at hd
  | succ k ih =>
    obtain ⟨w', hw'_idx, hw'σ, hw'_darts⟩ := ih (Nat.le_add_right a k)
      (fun t ht1 ht2 ↦ hR t ht1 (by omega))
    have hstep := hexRight_bdryNext_step F ((bdryNext F)^[a + k] e_in)
    rw [← Function.iterate_succ_apply' (bdryNext F) (a + k) e_in] at hstep
    rcases hstep with heq | ⟨hadj, -⟩
    · refine ⟨w'.copy heq.symm rfl, ?_, ?_, ?_⟩
      · intro f hf
        rw [SimpleGraph.Walk.support_copy] at hf
        obtain ⟨t, ht1, ht2, rfl⟩ := hw'_idx f hf
        exact ⟨t, ht1, by omega, rfl⟩
      · intro f hf
        rw [SimpleGraph.Walk.support_copy] at hf
        exact hw'σ f hf
      · intro d hd
        rw [SimpleGraph.Walk.darts_copy] at hd
        obtain ⟨t, ht1, ht2, h1, h2⟩ := hw'_darts d hd
        exact ⟨t, ht1, by omega, h1, h2⟩
    · refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_, ?_⟩
      · intro f hf
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact ⟨a + k + 1, by omega, le_rfl, rfl⟩
        · obtain ⟨t, ht1, ht2, rfl⟩ := hw'_idx f hf'
          exact ⟨t, ht1, by omega, rfl⟩
      · intro f hf
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact hR (a + k + 1) (by omega) le_rfl
        · exact hw'σ f hf'
      · intro d hd
        simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact ⟨a + k, by omega, by omega, rfl, rfl⟩
        · obtain ⟨t, ht1, ht2, h1, h2⟩ := hw'_darts d hd'
          exact ⟨t, ht1, by omega, h1, h2⟩

/-- **Third-Arm Characterization**: on `E_A(hexNeighbor z j) \ E_A(z)` at an interior vertex `z`,
there exists a `false` primal walk in `D` from `hexFace z (j + 1)` to `edgeFaces arcA`. -/
theorem exists_false_walk_to_arcA_of_sep_sdiff {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {σ : (ℤ × ℤ) → Bool}
    (hmem : σ ∈ sepEvent D e₀ k₁ k₂ (hexNeighbor z j))
    (hnot : σ ∉ sepEvent D e₀ k₁ k₂ z) :
    HasPrimalWalk D σ false {hexFace z (j + 1)} (edgeFaces (bdryArc D e₀ 0 k₁)) := by
  classical
  have hσ1 : σ (hexFace z (j + 1)) = false := sepEvent_sdiff_face_false hD he₀ hz j hmem hnot
  by_contra hno_arm
  obtain ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩ := hmem
  rw [mem_bdryArc_iff] at hea heb
  obtain ⟨p, hp1, hp2, rfl⟩ := hea
  obtain ⟨q, hq1, hq2, rfl⟩ := heb
  set N := bdryOrbitLen D e₀
  have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
  obtain ⟨hpq, hea_m, heb_m, hne, ψ, hψ0, hψ⟩ :=
    exists_dualCutPotential_of_arc_indices hD he₀ hp2 hq1 hq2 hw hwD
  have hψw : ψ (hexNeighbor z j) = 1 :=
    (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
      (hz.neighbor_mem_domVerts j)).mp hsep
  have hψz : ψ z = 0 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ψ z) with h0 | h1
    · exact h0
    · exfalso
      exact hnot ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
        _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, w, hw, hwσ,
        (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
          hz.mem_domVerts).mpr h1⟩
  have hL : hexLeft (z, j) ∈ D := by rw [hexLeft_def]; exact hz j
  have hR : hexRight (z, j) ∈ D := by rw [hexRight_def]; exact hz (j + 2)
  obtain ⟨w₁, hadj, w₂, hw_eq⟩ := walk_splits_at_oriented_cut he₀ hpq hq2 hw hwD hψ0 hψ hL hR
    hψz (by simpa [hexTarget_def] using hψw)
  rw [hw_eq] at hw
  obtain ⟨hw₁, hw₂, hdisj_w⟩ := isPath_split_append_cons hw
  have hw₁σ : ∀ f ∈ w₁.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
    apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ hf
  have hw₂σ : ∀ f ∈ w₂.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
    apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      List.tail_cons]
    exact List.mem_append_right _ hf
  set f₀ := hexFace z j
  set f₁ := hexFace z (j + 1)
  set f₂ := hexFace z (j + 2)
  have hσ0 : σ f₀ = true := (hw₂σ f₀ (SimpleGraph.Walk.start_mem_support w₂)).2
  have hσ2 : σ f₂ = true := (hw₁σ f₂ (SimpleGraph.Walk.end_mem_support w₁)).2
  let F : Finset (ℤ × ℤ) := D.filter (fun u ↦ HasPrimalWalk D σ false {f₁} {u})
  have hFD : F ⊆ D := Finset.filter_subset _ D
  have hf1_F : f₁ ∈ F := by
    rw [Finset.mem_filter]
    refine ⟨hz (j + 1), f₁, Finset.mem_singleton_self _, f₁, Finset.mem_singleton_self _,
      SimpleGraph.Walk.nil, fun f hf ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hf
    exact hf ▸ ⟨hz (j + 1), hσ1⟩
  have hF_false : ∀ u ∈ F, σ u = false := by
    intro u hu
    obtain ⟨-, a, ha, b, hb, wf, hwf⟩ := Finset.mem_filter.mp hu
    have hbu : b = u := Finset.mem_singleton.mp hb
    subst hbu
    exact (hwf b (SimpleGraph.Walk.end_mem_support wf)).2
  have hF_walk : ∀ u ∈ F, ∃ wf : SimpleGraph.triangularLatticeGraph.Walk f₁ u,
      ∀ f ∈ wf.support, f ∈ D ∧ σ f = false := by
    intro u hu
    obtain ⟨-, a, ha, b, hb, wf, hwf⟩ := Finset.mem_filter.mp hu
    have haf : a = f₁ := Finset.mem_singleton.mp ha
    have hbu : b = u := Finset.mem_singleton.mp hb
    subst haf; subst hbu
    exact ⟨wf, hwf⟩
  have hF_no_arcA : ∀ u ∈ F, u ∉ edgeFaces (bdryArc D e₀ 0 k₁) := by
    intro u hu huA
    obtain ⟨wf, hwf⟩ := hF_walk u hu
    exact hno_arm ⟨f₁, Finset.mem_singleton_self _, u, huA, wf, hwf⟩
  have hF_bdry_true : ∀ u ∈ F, ∀ v ∈ D, SimpleGraph.triangularLatticeGraph.Adj u v → v ∉ F →
      σ v = true := by
    intro u hu v hvD huv hvnot
    by_contra hv_ne
    have hv_false : σ v = false := Bool.eq_false_iff.mpr hv_ne
    obtain ⟨wf, hwf⟩ := hF_walk u hu
    refine hvnot (Finset.mem_filter.mpr ⟨hvD, f₁, Finset.mem_singleton_self _,
      v, Finset.mem_singleton_self _, wf.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil),
      fun f hf ↦ ?_⟩)
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hf
    rcases hf with h1 | rfl
    · exact hwf f h1
    · exact ⟨hvD, hv_false⟩
  set e_in : HexDirEdge := hexRev (z, j + 2)
  have he_in_L : hexLeft e_in = f₁ := by
    rw [hexLeft_hexRev, hexRight_def]
    have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
    rw [this]
  have he_in_R : hexRight e_in = f₂ := by rw [hexRight_hexRev, hexLeft_def]
  have he_in_F : e_in ∈ bdryEdges F := by
    rw [mem_bdryEdges_iff, he_in_L, he_in_R]
    exact ⟨hf1_F, fun h ↦ Bool.noConfusion ((hF_false f₂ h).symm.trans hσ2)⟩
  have he_out_eq : bdryNext F e_in = (z, j + 1) := by
    have hrev_idx : hexRevIdx e_in.1 e_in.2 = j + 2 := congrArg Prod.snd (hexRev_hexRev (z, j + 2))
    have ht : hexTarget e_in = z := hexTarget_hexRev (z, j + 2)
    have h1 : j + 2 + 1 = j := by fin_cases j <;> decide
    have h2 : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
    rw [bdryNext_def, ht, hrev_idx, h1, h2]
    have hf0_not : f₀ ∉ F := fun h ↦ Bool.noConfusion ((hF_false f₀ h).symm.trans hσ0)
    simp only [f₀] at hf0_not
    simp only [hf0_not, ↓reduceIte]
  set m := bdryOrbitLen F e_in
  have hm_pos : 0 < m := (bdryOrbitLen_spec he_in_F).1
  have hm_ge3 : 3 ≤ m := bdryOrbitLen_ge_three he_in_F
  let L : ℕ → HexDirEdge := fun t ↦ (bdryNext F)^[t] e_in
  have hL_mem : ∀ t, L t ∈ bdryEdges F := fun t ↦ bdryNext_iterate_mem he_in_F t
  have hL_mod : ∀ t, L (t % m) = L t := fun t ↦ bdryNext_iterate_mod he_in_F t
  have hL0 : L 0 = e_in := rfl
  have hLm : L m = e_in := (bdryOrbitLen_spec he_in_F).2.1
  have hL1 : L 1 = (z, j + 1) := by simpa [L] using he_out_eq
  have hL0_R : hexRight (L 0) = f₂ := he_in_R
  have hLm_R : hexRight (L m) = f₂ := by rw [hLm]; exact he_in_R
  have hL1_R : hexRight (L 1) = f₀ := by
    rw [hL1, hexRight_def]
    have : j + 1 + 2 = j := by fin_cases j <;> decide
    rw [this]
  have hL_right_true : ∀ t, hexRight (L t) ∈ D → σ (hexRight (L t)) = true := by
    intro t htD
    have hmemF := mem_bdryEdges_iff.mp (hL_mem t)
    exact hF_bdry_true (hexLeft (L t)) hmemF.1 (hexRight (L t)) htD
      (hexLeft_adj_hexRight (L t)) hmemF.2
  have hL_bdry_iff : ∀ t, L t ∈ bdryEdges D ↔ hexRight (L t) ∉ D := fun t ↦ by
    rw [mem_bdryEdges_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hFD (mem_bdryEdges_iff.mp (hL_mem t)).1, h⟩⟩
  have hL_bdry_arc : ∀ t, L t ∈ bdryEdges D →
      ∃ r, k₁ < r ∧ r < N - 1 ∧ L t = (bdryNext D)^[r] e₀ := by
    intro t htD
    obtain ⟨r, hrN, hreq⟩ := (bdryEdges_single_cycle hD he₀).1 (L t) htD
    have hLt_F : hexLeft (L t) ∈ F := (mem_bdryEdges_iff.mp (hL_mem t)).1
    have hnoA := hF_no_arcA _ hLt_F
    have hr_gt : k₁ < r := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | hrk1
      · exact hnoA (mem_edgeFaces.mpr ⟨L t,
          mem_bdryArc_iff.mpr ⟨r, Nat.zero_le _, hlt, hreq⟩, rfl⟩)
      · have hcor := hc.corner1
        refine hnoA (mem_edgeFaces.mpr ⟨(bdryNext D)^[k₁ - 1] e₀,
          mem_bdryArc_iff.mpr ⟨k₁ - 1, Nat.zero_le _, by have := hc.k1_pos; omega, rfl⟩, ?_⟩)
        rw [hcor, ← hrk1, hreq]
    have hr_lt : r < N - 1 := by
      by_contra hge
      have hreqN : r = bdryOrbitLen D e₀ - 1 := by
        change r = N - 1; omega
      have hcor := hc.corner0
      refine hnoA (mem_edgeFaces.mpr ⟨e₀,
        mem_bdryArc_iff.mpr ⟨0, le_rfl, hc.k1_pos, rfl⟩, ?_⟩)
      rw [← hcor, ← hreqN, hreq]
    exact ⟨r, hr_gt, hr_lt, hreq.symm⟩
  -- Key helper: any `true` simple path `w'` from `ea' ∈ arcB` to `eb' ∈ arcC` whose potential `ψ'`
  -- takes value `1` at `(L t).1` yields `σ ∈ sepEvent D e₀ k₁ k₂ z`, contradicting `hnot`.
  have hcontra_at_L : ∀ {p' q' : ℕ}, k₁ ≤ p' → p' < k₂ → k₂ ≤ q' → q' < N →
      ∀ (w' : SimpleGraph.triangularLatticeGraph.Walk
        (hexLeft ((bdryNext D)^[p'] e₀)) (hexLeft ((bdryNext D)^[q'] e₀))),
      w'.IsPath → (∀ f ∈ w'.support, f ∈ D ∧ σ f = true) →
      (∀ {ψ' : HexVertex → ZMod 2}, ψ' e₀.1 = 0 →
        (∀ e ∈ inDomEdges D,
          ψ' (hexTarget e) + ψ' e.1 =
            dualCutPred w' ((bdryNext D)^[p'] e₀) ((bdryNext D)^[q'] e₀) e) →
        ∃ t, ψ' (L t).1 = 1) → False := by
    intro p' q' hp1' hp2' hq1' hq2' w' hw' hw'σ hψ_hit
    have hpq' : p' < q' := lt_of_lt_of_le hp2' hq1'
    have hea' := bdryNext_iterate_mem he₀ p'
    have heb' := bdryNext_iterate_mem he₀ q'
    have hne' : (bdryNext D)^[p'] e₀ ≠ (bdryNext D)^[q'] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq' hq2') hq2' h; omega
    have hw'D : ∀ f ∈ w'.support, f ∈ D := fun f hf ↦ (hw'σ f hf).1
    obtain ⟨ψ', hψ'0, hψ'⟩ := exists_dualCutPotential hD he₀ hea' heb' hne' hw' hw'D
    obtain ⟨t, ht1⟩ := hψ_hit hψ'0 hψ'
    obtain ⟨wf, hwf⟩ := hF_walk (hexLeft (L t)) (mem_bdryEdges_iff.mp (hL_mem t)).1
    have hdisj_f : ∀ f ∈ wf.support, f ∉ w'.support := fun f hff hfw' ↦
      Bool.noConfusion ((hwf f hff).2.symm.trans (hw'σ f hfw').2)
    obtain ⟨iz, hiz⟩ := exists_faceEdge_of_hexLeft (e := (z, j + 1)) (by rw [hexLeft_def])
    obtain ⟨it, hit⟩ := exists_faceEdge_of_hexLeft (e := L t) rfl
    have hconst := dualCutPotential_const_on_disjoint_walk hea' heb' hψ' wf
      (fun f hf ↦ (hwf f hf).1) hdisj_f iz it
    have hz_eq : (faceEdge f₁ iz).1 = z := by rw [hiz]
    have ht_eq : (faceEdge (hexLeft (L t)) it).1 = (L t).1 := by rw [hit]
    rw [hz_eq, ht_eq, ht1] at hconst
    exact hnot ⟨_, mem_bdryArc_iff.mpr ⟨p', hp1', hp2', rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q', hq1', hq2', rfl⟩, w', hw', hw'σ,
      (dualSep_iff_potential_eq_one hD he₀ hea' heb' hne' hw' hw'D hψ'0 hψ'
        hz.mem_domVerts).mpr hconst⟩
  -- Split into 4 cases according to whether `L` hits `arcB` and/or `arcC`.
  by_cases hhitB : ∃ t < m, L t ∈ bdryArc D e₀ k₁ k₂
  · by_cases hhitC : ∃ t < m, L t ∈ bdryArc D e₀ k₂ N
    · -- Case 4: `L` hits both `arcB` and `arcC`. Find a cyclic gap from `arcC` to `arcB`.
      obtain ⟨tC0, htC0_lt, htC0⟩ := hhitC
      let P : ℕ → Prop := fun d ↦ 0 < d ∧ L ((tC0 + d) % m) ∈ bdryArc D e₀ k₁ k₂
      have hexP : ∃ d, P d := by
        obtain ⟨tB0, htB0_lt, htB0⟩ := hhitB
        have hne_idx : tB0 ≠ tC0 := by
          rintro rfl
          rw [mem_bdryArc_iff] at htB0 htC0
          obtain ⟨r₁, _, hr1, heq1⟩ := htB0
          obtain ⟨r₂, hr2, hr2N, heq2⟩ := htC0
          have := bdryOrbit_injOn he₀ (lt_trans hr1 hc.k2_lt_N) hr2N (heq1.trans heq2.symm)
          omega
        refine ⟨(tB0 + m - tC0) % m, ?_, ?_⟩
        · have : 0 < (tB0 + m - tC0) % m := by
            by_contra h0
            have hmod0 : (tB0 + m - tC0) % m = 0 := by omega
            obtain ⟨c, hc_eq⟩ := Nat.dvd_of_mod_eq_zero hmod0
            rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
            · omega
            · omega
            · have : 2 * m ≤ m * c := by nlinarith
              omega
          exact this
        · have hmod : (tC0 + (tB0 + m - tC0) % m) % m = tB0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show tC0 + (tB0 + m - tC0) = tB0 + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt htB0_lt]
          rw [hmod]; exact htB0
      set d_min := Nat.find hexP
      have hd_min : P d_min := Nat.find_spec hexP
      -- Let `s_last` be the largest `s < d_min` with `L ((tC0 + s) % m) ∈ bdryArc D e₀ k₂ N`.
      let S_C : Finset ℕ := (Finset.range d_min).filter
        (fun s ↦ L ((tC0 + s) % m) ∈ bdryArc D e₀ k₂ N)
      have h0_mem : 0 ∈ S_C := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hd_min.1, by rw [add_zero, Nat.mod_eq_of_lt htC0_lt]; exact htC0⟩
      obtain ⟨s_last, hs_mem, hs_max⟩ := Finset.exists_max_image S_C id ⟨0, h0_mem⟩
      rw [Finset.mem_filter, Finset.mem_range] at hs_mem
      set a := tC0 + s_last
      set b := tC0 + d_min
      have hab : a < b := by omega
      have hLa_C : L a ∈ bdryArc D e₀ k₂ N := by rw [← hL_mod a]; exact hs_mem.2
      have hLb_B : L b ∈ bdryArc D e₀ k₁ k₂ := by rw [← hL_mod b]; exact hd_min.2
      have hLa_bdry : L a ∈ bdryEdges D := by
        rw [mem_bdryArc_iff] at hLa_C
        obtain ⟨r, _, _, hreq⟩ := hLa_C; rw [← hreq]; exact bdryNext_iterate_mem he₀ r
      have hLb_bdry : L b ∈ bdryEdges D := by
        rw [mem_bdryArc_iff] at hLb_B
        obtain ⟨r, _, _, hreq⟩ := hLb_B; rw [← hreq]; exact bdryNext_iterate_mem he₀ r
      have hmid_not_bdry : ∀ t, a < t → t < b → L t ∉ bdryEdges D := by
        intro t hat htb htD
        obtain ⟨r, hr1, hrN, hreq⟩ := hL_bdry_arc t htD
        by_cases hr2 : r < k₂
        · have hB : L ((tC0 + (t - tC0)) % m) ∈ bdryArc D e₀ k₁ k₂ := by
            rw [hL_mod, show tC0 + (t - tC0) = t by omega, mem_bdryArc_iff]
            exact ⟨r, le_of_lt hr1, hr2, hreq.symm⟩
          exact Nat.find_min hexP (by omega : t - tC0 < d_min) ⟨by omega, hB⟩
        · have hC : t - tC0 ∈ S_C := by
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rw [hL_mod, show tC0 + (t - tC0) = t by omega, mem_bdryArc_iff]
            exact ⟨r, not_lt.mp hr2, by omega, hreq.symm⟩
          have hle := hs_max (t - tC0) hC
          change t - tC0 ≤ s_last at hle
          omega
      obtain ⟨r₁, hr1_gt, hr1_lt, hr1_eq⟩ := hL_bdry_arc a hLa_bdry
      obtain ⟨r₂, hr2_gt, hr2_lt, hr2_eq⟩ := hL_bdry_arc b hLb_bdry
      have hN_eq : bdryOrbitLen D e₀ = N := rfl
      have hr1_ge : k₂ ≤ r₁ := by
        rw [mem_bdryArc_iff] at hLa_C
        obtain ⟨r, hrk, hrN, hreq⟩ := hLa_C
        have h1N : r₁ < bdryOrbitLen D e₀ := by rw [hN_eq]; omega
        have := bdryOrbit_injOn he₀ h1N (hN_eq ▸ hrN) (hr1_eq.symm.trans hreq.symm)
        omega
      have hr2_lt2 : r₂ < k₂ := by
        rw [mem_bdryArc_iff] at hLb_B
        obtain ⟨r, _, hrk, hreq⟩ := hLb_B
        have h2N : r₂ < bdryOrbitLen D e₀ := by rw [hN_eq]; omega
        have := bdryOrbit_injOn he₀ h2N (lt_trans hrk hc.k2_lt_N) (hr2_eq.symm.trans hreq.symm)
        omega
      have ha1_lt_b : a + 1 < b := by
        by_contra hge
        have hba : b = a + 1 := by omega
        have hstep_eq : L b = bdryNext F (L a) := by
          rw [hba]; exact Function.iterate_succ_apply' (bdryNext F) a e_in
        have heqD := bdryNext_eq_of_subset_mem hFD (hstep_eq ▸ hLb_bdry)
        rw [← hstep_eq, hr2_eq, hr1_eq, ← Function.iterate_succ_apply' (bdryNext D) r₁ e₀] at heqD
        have h2N : r₂ < bdryOrbitLen D e₀ := by rw [hN_eq]; omega
        have h1N : r₁ + 1 < bdryOrbitLen D e₀ := by rw [hN_eq]; omega
        have := bdryOrbit_injOn he₀ h2N h1N heqD
        omega
      have hmid_R : ∀ t, a + 1 ≤ t → t ≤ b - 1 →
          hexRight (L t) ∈ D ∧ σ (hexRight (L t)) = true := fun t ht1 ht2 ↦ by
        have hD_t : hexRight (L t) ∈ D := by
          by_contra hnotD
          exact hmid_not_bdry t (by omega) (by omega) ((hL_bdry_iff t).mpr hnotD)
        exact ⟨hD_t, hL_right_true t hD_t⟩
      obtain ⟨w_raw, -, hw_rawσ, -⟩ := exists_rev_walk_along_bdryRight (by omega : a + 1 ≤ b - 1)
        hmid_R
      have hstart_eq : hexRight (L (b - 1)) = hexLeft ((bdryNext D)^[r₂ - 1] e₀) := by
        have hprev : L (b - 1) = bdryPrev F (L b) := by
          have hb_eq : b = (b - 1) + 1 := by omega
          conv_rhs => rw [hb_eq]
          exact (bdryPrev_bdryNext_iterate he_in_F (b - 1)).symm
        rw [hprev]
        have hR_in : hexRight (bdryPrev F (L b)) ∈ D := hprev ▸ (hmid_R (b - 1) (by omega) le_rfl).1
        rw [hexRight_bdryPrev_of_mem_bdryEdges hLb_bdry hR_in, hr2_eq]
        conv_lhs => rw [show r₂ = (r₂ - 1) + 1 by omega]
        rw [bdryPrev_bdryNext_iterate he₀ (r₂ - 1)]
      have hend_eq : hexRight (L (a + 1)) = hexLeft ((bdryNext D)^[r₁ + 1] e₀) := by
        have hnext : L (a + 1) = bdryNext F (L a) :=
          Function.iterate_succ_apply' (bdryNext F) a e_in
        rw [hnext]
        have hR_in : hexRight (bdryNext F (L a)) ∈ D := hnext ▸ (hmid_R (a + 1) le_rfl (by omega)).1
        rw [hexRight_bdryNext_of_mem_bdryEdges hLa_bdry hR_in, hr1_eq,
          ← Function.iterate_succ_apply' (bdryNext D) r₁ e₀]
      set w' := (w_raw.copy hstart_eq hend_eq).toPath.val
      have hw' : w'.IsPath := (w_raw.copy hstart_eq hend_eq).toPath.property
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
        have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
        rw [SimpleGraph.Walk.support_copy] at h1
        exact hw_rawσ f h1
      refine hcontra_at_L (p' := r₂ - 1) (q' := r₁ + 1) (by omega) (by omega) (by omega) (by omega)
        w' hw' hw'σ fun hψ'0 hψ' ↦ ⟨b, ?_⟩
      rw [hr2_eq]
      have hbdry := dualCutPotential_bdry he₀ (by omega) (by omega) (fun f hf ↦ (hw'σ f hf).1)
        hψ'0 hψ' r₂ (by omega)
      have hcond : r₂ - 1 < r₂ ∧ r₂ ≤ r₁ + 1 := by omega
      simpa [hcond] using hbdry
    · -- Case 3: `L` hits `arcB`, never hits `arcC`.
      let S_B : Finset ℕ := (Finset.range m).filter (fun t ↦ L t ∈ bdryEdges D)
      have hS_ne : S_B.Nonempty := by
        obtain ⟨t, ht, hB⟩ := hhitB
        rw [mem_bdryArc_iff] at hB
        obtain ⟨r, _, _, hreq⟩ := hB
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,
          hreq ▸ bdryNext_iterate_mem he₀ r⟩⟩
      obtain ⟨t₂, ht₂_mem, ht₂_min⟩ := Finset.exists_min_image S_B id hS_ne
      rw [Finset.mem_filter, Finset.mem_range] at ht₂_mem
      have ht₂_ge2 : 2 ≤ t₂ := by
        by_contra hlt
        rcases (show t₂ = 0 ∨ t₂ = 1 by omega) with rfl | rfl
        · exact (hL_bdry_iff 0).mp ht₂_mem.2 (hL0_R ▸ hz (j + 2))
        · exact (hL_bdry_iff 1).mp ht₂_mem.2 (hL1_R ▸ hz j)
      obtain ⟨r₂, hr2_gt, hr2_lt, hr2_eq⟩ := hL_bdry_arc t₂ ht₂_mem.2
      have hr2_lt2 : r₂ < k₂ := by
        by_contra hge
        exact hhitC ⟨t₂, ht₂_mem.1, mem_bdryArc_iff.mpr ⟨r₂, not_lt.mp hge, by omega, hr2_eq.symm⟩⟩
      have hmid_R : ∀ t, 1 ≤ t → t ≤ t₂ - 1 →
          hexRight (L t) ∈ D ∧ σ (hexRight (L t)) = true := fun t ht1 ht2 ↦ by
        have hD_t : hexRight (L t) ∈ D := by
          by_contra hnotD
          have hmemS : t ∈ S_B := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), (hL_bdry_iff t).mpr hnotD⟩
          have hle := ht₂_min t hmemS
          change t₂ ≤ t at hle
          omega
        exact ⟨hD_t, hL_right_true t hD_t⟩
      obtain ⟨w_head, -, hw_headσ, -⟩ := exists_rev_walk_along_bdryRight (by omega : 1 ≤ t₂ - 1)
        hmid_R
      have hstart_eq : hexRight (L (t₂ - 1)) = hexLeft ((bdryNext D)^[r₂ - 1] e₀) := by
        have hprev : L (t₂ - 1) = bdryPrev F (L t₂) := by
          have ht_eq : t₂ = (t₂ - 1) + 1 := by omega
          conv_rhs => rw [ht_eq]
          exact (bdryPrev_bdryNext_iterate he_in_F (t₂ - 1)).symm
        rw [hprev]
        have hR_in : hexRight (bdryPrev F (L t₂)) ∈ D :=
          hprev ▸ (hmid_R (t₂ - 1) (by omega) le_rfl).1
        rw [hexRight_bdryPrev_of_mem_bdryEdges ht₂_mem.2 hR_in, hr2_eq]
        conv_lhs => rw [show r₂ = (r₂ - 1) + 1 by omega]
        rw [bdryPrev_bdryNext_iterate he₀ (r₂ - 1)]
      have hL1_R' : hexRight (L 1) = hexLeft (z, j) := hL1_R.trans (hexLeft_def (z, j)).symm
      set w_raw := (w_head.copy hstart_eq hL1_R').append w₂
      set w' := w_raw.toPath.val
      have hw' : w'.IsPath := w_raw.toPath.property
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
        have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
        dsimp only [w_raw] at h1
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_copy] at h1
        rcases List.mem_append.mp h1 with ha | hb
        · exact hw_headσ f ha
        · exact hw₂σ f (List.mem_of_mem_tail hb)
      refine hcontra_at_L (p' := r₂ - 1) (q' := q) (by omega) (by omega) hq1 hq2
        w' hw' hw'σ fun hψ'0 hψ' ↦ ⟨t₂, ?_⟩
      rw [hr2_eq]
      have hbdry := dualCutPotential_bdry he₀ (by omega) hq2 (fun f hf ↦ (hw'σ f hf).1)
        hψ'0 hψ' r₂ (by omega)
      have hcond : r₂ - 1 < r₂ ∧ r₂ ≤ q := by omega
      simpa [hcond] using hbdry
  · by_cases hhitC : ∃ t < m, L t ∈ bdryArc D e₀ k₂ N
    · -- Case 2: `L` hits `arcC`, never hits `arcB`.
      let S_C : Finset ℕ := (Finset.range m).filter (fun t ↦ L t ∈ bdryEdges D)
      have hS_ne : S_C.Nonempty := by
        obtain ⟨t, ht, hC⟩ := hhitC
        rw [mem_bdryArc_iff] at hC
        obtain ⟨r, _, _, hreq⟩ := hC
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,
          hreq ▸ bdryNext_iterate_mem he₀ r⟩⟩
      obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := Finset.exists_max_image S_C id hS_ne
      rw [Finset.mem_filter, Finset.mem_range] at ht₁_mem
      have ht₁_ge2 : 2 ≤ t₁ := by
        by_contra hlt
        rcases (show t₁ = 0 ∨ t₁ = 1 by omega) with rfl | rfl
        · exact (hL_bdry_iff 0).mp ht₁_mem.2 (hL0_R ▸ hz (j + 2))
        · exact (hL_bdry_iff 1).mp ht₁_mem.2 (hL1_R ▸ hz j)
      obtain ⟨r₁, hr1_gt, hr1_lt, hr1_eq⟩ := hL_bdry_arc t₁ ht₁_mem.2
      have hr1_ge : k₂ ≤ r₁ := by
        by_contra hlt
        exact hhitB ⟨t₁, ht₁_mem.1,
          mem_bdryArc_iff.mpr ⟨r₁, le_of_lt hr1_gt, not_le.mp hlt, hr1_eq.symm⟩⟩
      have hmid_R : ∀ t, t₁ + 1 ≤ t → t ≤ m →
          hexRight (L t) ∈ D ∧ σ (hexRight (L t)) = true := fun t ht1 ht2 ↦ by
        have hD_t : hexRight (L t) ∈ D := by
          rcases lt_or_eq_of_le ht2 with hlt | rfl
          · by_contra hnotD
            have hmemS : t ∈ S_C := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hlt, (hL_bdry_iff t).mpr hnotD⟩
            have hle := ht₁_max t hmemS
            change t ≤ t₁ at hle
            omega
          · exact hLm_R ▸ hz (j + 2)
        exact ⟨hD_t, hL_right_true t hD_t⟩
      obtain ⟨w_tail, -, hw_tailσ, -⟩ := exists_rev_walk_along_bdryRight (by omega : t₁ + 1 ≤ m)
        hmid_R
      have hend_eq : hexRight (L (t₁ + 1)) = hexLeft ((bdryNext D)^[r₁ + 1] e₀) := by
        have hnext : L (t₁ + 1) = bdryNext F (L t₁) :=
          Function.iterate_succ_apply' (bdryNext F) t₁ e_in
        rw [hnext]
        have hR_in : hexRight (bdryNext F (L t₁)) ∈ D :=
          hnext ▸ (hmid_R (t₁ + 1) le_rfl (by omega)).1
        rw [hexRight_bdryNext_of_mem_bdryEdges ht₁_mem.2 hR_in, hr1_eq,
          ← Function.iterate_succ_apply' (bdryNext D) r₁ e₀]
      have hLm_R' : hexRight (L m) = hexRight (z, j) := hLm_R.trans (hexRight_def (z, j)).symm
      set w_raw := w₁.append (w_tail.copy hLm_R' hend_eq)
      set w' := w_raw.toPath.val
      have hw' : w'.IsPath := w_raw.toPath.property
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
        have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
        dsimp only [w_raw] at h1
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_copy] at h1
        rcases List.mem_append.mp h1 with ha | hb
        · exact hw₁σ f ha
        · exact hw_tailσ f (List.mem_of_mem_tail hb)
      refine hcontra_at_L (p' := p) (q' := r₁ + 1) hp1 hp2 (by omega) (by omega)
        w' hw' hw'σ fun hψ'0 hψ' ↦ ⟨t₁ + 1, ?_⟩
      have hsrc : (L (t₁ + 1)).1 = ((bdryNext D)^[r₁ + 1] e₀).1 := by
        rw [show L (t₁ + 1) = bdryNext F (L t₁) from Function.iterate_succ_apply' _ _ _,
          bdryNext_source, hr1_eq, bdryNext_target_eq_source_succ]
      rw [hsrc]
      have hbdry := dualCutPotential_bdry he₀ (by omega) (by omega) (fun f hf ↦ (hw'σ f hf).1)
        hψ'0 hψ' (r₁ + 1) (by omega)
      have hcond : p < r₁ + 1 ∧ r₁ + 1 ≤ r₁ + 1 := by omega
      simpa [hcond] using hbdry
    · -- Case 1: `L` never hits `bdryEdges D`, so `hexRight (L t) ∈ D` with `σ = true` for all `t`.
      have hL_all_R : ∀ t, hexRight (L t) ∈ D ∧ σ (hexRight (L t)) = true := fun t ↦ by
        have hD_t : hexRight (L t) ∈ D := by
          by_contra hnotD
          have hbdry_mod : L (t % m) ∈ bdryEdges D := by
            rw [hL_mod]; exact (hL_bdry_iff t).mpr hnotD
          obtain ⟨r, hr1, hrN, hreq⟩ := hL_bdry_arc (t % m) hbdry_mod
          by_cases hr2 : r < k₂
          · exact hhitB ⟨t % m, Nat.mod_lt t hm_pos,
              mem_bdryArc_iff.mpr ⟨r, le_of_lt hr1, hr2, hreq.symm⟩⟩
          · exact hhitC ⟨t % m, Nat.mod_lt t hm_pos,
              mem_bdryArc_iff.mpr ⟨r, not_lt.mp hr2, by omega, hreq.symm⟩⟩
        exact ⟨hD_t, hL_right_true t hD_t⟩
      let S₂ : Finset ℕ := (Finset.Icc 1 m).filter (fun t ↦ hexRight (L t) ∈ w₂.support)
      have h1_S2 : 1 ∈ S₂ := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hL1_R ▸ SimpleGraph.Walk.start_mem_support w₂⟩
      obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := Finset.exists_max_image S₂ id ⟨1, h1_S2⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht₂_mem
      have ht₂_lt_m : t₂ < m := by
        rcases lt_or_eq_of_le ht₂_mem.1.2 with hlt | rfl
        · exact hlt
        · exact absurd (hLm_R ▸ ht₂_mem.2) (hdisj_w f₂ (SimpleGraph.Walk.end_mem_support w₁))
      let S₁ : Finset ℕ := (Finset.Icc (t₂ + 1) m).filter (fun t ↦ hexRight (L t) ∈ w₁.support)
      have hm_S1 : m ∈ S₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hLm_R ▸ SimpleGraph.Walk.end_mem_support w₁⟩
      obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := Finset.exists_min_image S₁ id ⟨m, hm_S1⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht₁_mem
      have hmid_not_w1 : ∀ t, t₂ < t → t < t₁ → hexRight (L t) ∉ w₁.support := fun t h1 h2 hw1 ↦ by
        have hmemS : t ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw1⟩
        have hle := ht₁_min t hmemS; change t₁ ≤ t at hle; omega
      have hmid_not_w2 : ∀ t, t₂ < t → t ≤ t₁ → hexRight (L t) ∉ w₂.support := fun t h1 h2 hw2 ↦ by
        have hmemS : t ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw2⟩
        have hle := ht₂_max t hmemS; change t ≤ t₂ at hle; omega
      obtain ⟨r_raw, hr_idx, hrσ, hr_darts⟩ := exists_rev_walk_along_bdryRight
        (by omega : t₂ ≤ t₁) (fun t _ _ ↦ hL_all_R t)
      set r := r_raw.toPath.val
      have hr_path : r.IsPath := r_raw.toPath.property
      have hr_sub : ∀ f ∈ r.support, f ∈ r_raw.support :=
        fun f hf ↦ SimpleGraph.Walk.support_toPath_subset_support r_raw hf
      have hr_ne : hexRight (L t₁) ≠ hexRight (L t₂) :=
        fun heq ↦ hdisj_w _ ht₁_mem.2 (heq ▸ ht₂_mem.2)
      -- Since `hexRight (L t₁) ≠ hexRight (L t₂)`, `r` starts with a directed step `u → v'`.
      have hwalk_cons : ∀ {a' b' : ℤ × ℤ} (p' : SimpleGraph.triangularLatticeGraph.Walk a' b'),
          a' ≠ b' → ∃ (v' : ℤ × ℤ) (hadj_r : SimpleGraph.triangularLatticeGraph.Adj a' v')
            (r_tail : SimpleGraph.triangularLatticeGraph.Walk v' b'),
            p' = SimpleGraph.Walk.cons hadj_r r_tail := by
        intro a' b' p' hne'
        cases p' with
        | nil => exact absurd rfl hne'
        | cons hadj_r r_tail => exact ⟨_, hadj_r, r_tail, rfl⟩
      obtain ⟨v', hadj_r, r_tail, hr_cases⟩ := hwalk_cons r hr_ne
      have hdart_mem :
          (⟨(hexRight (L t₁), v'), hadj_r⟩ : SimpleGraph.triangularLatticeGraph.Dart) ∈
          r_raw.darts := by
        have hsub := SimpleGraph.Walk.darts_toPath_subset_darts r_raw
        apply hsub
        change (⟨(hexRight (L t₁), v'), hadj_r⟩ : SimpleGraph.triangularLatticeGraph.Dart) ∈
          r.darts
        rw [hr_cases]
        exact List.mem_cons_self
      obtain ⟨s, hs1, hs2, hsu, hsv⟩ := hr_darts _ hdart_mem
      have hstep := hexRight_bdryNext_step F (L s)
      rw [← Function.iterate_succ_apply' (bdryNext F) s e_in] at hstep
      have hne_s : hexRight (L (s + 1)) ≠ hexRight (L s) := by
        rw [← hsu, ← hsv]; exact hadj_r.ne
      obtain ⟨-, e_turn, hRe, hLe, hTe⟩ := hstep.resolve_left hne_s
      set wa := w₁.takeUntil (hexRight (L t₁)) ht₁_mem.2
      set wb := w₂.dropUntil (hexRight (L t₂)) ht₂_mem.2
      have hwa_path : wa.IsPath := hw₁.takeUntil ht₁_mem.2
      have hwb_path : wb.IsPath := hw₂.dropUntil ht₂_mem.2
      have hr_tail_path : r_tail.IsPath := by
        rw [hr_cases] at hr_path; exact hr_path.of_cons
      have hu_not_tail : hexRight (L t₁) ∉ r_tail.support := by
        rw [hr_cases] at hr_path; exact (List.nodup_cons.mp hr_path.support_nodup).1
      have hr_tail_sub : ∀ f ∈ r_tail.support, f ∈ r.support := fun f hf ↦ by
        rw [hr_cases]; exact List.mem_cons_of_mem _ hf
      have hrt_not_w1 : ∀ f ∈ r_tail.support, f ∉ w₁.support := fun f hf hfw1 ↦ by
        obtain ⟨t, ht1, ht2, rfl⟩ := hr_idx f (hr_sub f (hr_tail_sub f hf))
        rcases lt_or_eq_of_le ht2 with hlt | rfl
        · rcases lt_or_eq_of_le ht1 with hgt | rfl
          · exact hmid_not_w1 t hgt hlt hfw1
          · exact hdisj_w _ hfw1 ht₂_mem.2
        · exact hu_not_tail hf
      have hrt_disj_wb : ∀ f ∈ r_tail.support, f ∈ wb.support → f = hexRight (L t₂) := by
        intro f hf hfwb
        have hfw2 := SimpleGraph.Walk.support_dropUntil_subset_support w₂ ht₂_mem.2 hfwb
        obtain ⟨t, ht1, ht2, rfl⟩ := hr_idx f (hr_sub f (hr_tail_sub f hf))
        rcases lt_or_eq_of_le ht1 with hgt | rfl
        · exact absurd hfw2 (hmid_not_w2 t hgt ht2)
        · rfl
      have hrt_wb_path : (r_tail.append wb).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        have hrt_nodup := hr_tail_path.support_nodup
        have hwb_nodup := hwb_path.support_nodup
        have hwb_tail_nodup : wb.support.tail.Nodup :=
          List.Nodup.sublist (List.tail_sublist _) hwb_nodup
        rw [List.nodup_append]
        refine ⟨hrt_nodup, hwb_tail_nodup, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        have hx_wb : x ∈ wb.support := List.mem_of_mem_tail hy
        have hxeq : x = hexRight (L t₂) := hrt_disj_wb x hx hx_wb
        have hhead : wb.support = hexRight (L t₂) :: wb.support.tail := by
          cases hwb_s : wb.support with
          | nil => exact absurd (SimpleGraph.Walk.start_mem_support wb) (by simp [hwb_s])
          | cons hd tl =>
            have h0 : hd = hexRight (L t₂) := by
              simpa [hwb_s] using SimpleGraph.Walk.head_support wb
            simp [h0]
        rw [hhead, List.nodup_cons] at hwb_nodup
        exact hwb_nodup.1 (hxeq ▸ hy)
      have hwa_disj_rt_wb : ∀ f ∈ wa.support, f ∉ (r_tail.append wb).support := by
        intro f hfwa hfrw
        have hfw1 := SimpleGraph.Walk.support_takeUntil_subset_support w₁ ht₁_mem.2 hfwa
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hfrw
        rcases hfrw with h1 | h2
        · exact hrt_not_w1 f h1 hfw1
        · exact hdisj_w f hfw1 (SimpleGraph.Walk.support_dropUntil_subset_support w₂ ht₂_mem.2
            (List.mem_of_mem_tail h2))
      set w' := wa.append (SimpleGraph.Walk.cons hadj_r (r_tail.append wb))
      have hw' : w'.IsPath := isPath_append_cons_of_disjoint hadj_r hwa_path hrt_wb_path
        hwa_disj_rt_wb
      have hw'σ : ∀ f ∈ w'.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
        dsimp only [w'] at hf
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.support_append, List.mem_append, List.mem_append] at hf
        rcases hf with h1 | h2 | h3
        · exact hw₁σ f (SimpleGraph.Walk.support_takeUntil_subset_support w₁ ht₁_mem.2 h1)
        · exact hrσ f (hr_sub f (hr_tail_sub f h2))
        · exact hw₂σ f (SimpleGraph.Walk.support_dropUntil_subset_support w₂ ht₂_mem.2
            (List.mem_of_mem_tail h3))
      refine hcontra_at_L (p' := p) (q' := q) hp1 hp2 hq1 hq2 w' hw' hw'σ fun hψ'0 hψ' ↦
        ⟨s + 1, ?_⟩
      have hor := oriented_crossing_of_append he₀ hpq hq2 hw' (fun f hf ↦ (hw'σ f hf).1)
        hψ'0 hψ' wa hadj_r (r_tail.append wb) rfl (hRe.trans hsu.symm) (hLe.trans hsv.symm)
      have hsrc : (L (s + 1)).1 = hexTarget (L s) := by
        rw [show L (s + 1) = bdryNext F (L s) from Function.iterate_succ_apply' _ _ _,
          bdryNext_source]
      rw [hsrc, ← hTe]
      exact hor.2

end ThirdArmToArcA

end ProbabilityTheory
