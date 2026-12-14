/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.PrismLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# When the appearance of `K₄` is nondegenerate

The appearance of `K₄` built from a prism and an attached path is nondegenerate, unless the two
paths of the prism that carry the attachments both have length one. This is a length computation on
the branch extension.

## Main results

* `nondegenerate_or_short_rungs_of_thetaBranchExtension`: nondegenerate unless both rungs have
  length one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem mem_of_mem_trackEdges {W : Type*} {q : List W} {e : Sym2 W}
    (he : e ∈ trackEdges q) {w : W} (hw : w ∈ e) : w ∈ q := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> exact List.getElem_mem _

/-- An edge of a theta graph incident with an internal vertex of one constituent track lies
on that same track. -/
private theorem theta_edge_on_internal_track {m : ℕ} {Theta : SimpleGraph (Fin m)}
    {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hTheta : IsThetaDatum Theta x y Q) {i : Fin 3} {w v : Fin m}
    (hw : w ∈ trackInterior (Q i)) (hvw : Theta.Adj v w) :
    s(v, w) ∈ trackEdges (Q i) := by
  obtain ⟨-, -, -, hQdisj, -, -, hΘedges⟩ := hTheta
  have he : s(v, w) ∈ Theta.edgeSet := hvw
  rw [hΘedges] at he
  simp only [Set.mem_iUnion] at he
  obtain ⟨j, hj⟩ := he
  by_cases hij : i = j
  · simpa only [hij] using hj
  · exact (hQdisj i j hij w hw (mem_of_mem_trackEdges hj (Sym2.mem_mk_right v w))).elim

/-- The only track edge incident with its first vertex is its first edge. -/
private theorem head_edge_unique {W : Type*} {D : SimpleGraph W} {q : List W}
    (hq : IsTrackList D q) (h2 : 2 ≤ q.length) {e : Sym2 W}
    (he : e ∈ trackEdges q) (hmem : q[0]'(by omega) ∈ e) :
    e = s(q[0]'(by omega), q[1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have h' : (0 : ℕ) = i := hq.2.1.getElem_inj_iff.mp h
    subst h'
    rfl
  · have h' : (0 : ℕ) = i + 1 := hq.2.1.getElem_inj_iff.mp h
    omega

/-- The only track edge incident with its last vertex is its last edge. -/
private theorem last_edge_unique {W : Type*} {D : SimpleGraph W} {q : List W}
    (hq : IsTrackList D q) (h2 : 2 ≤ q.length) {e : Sym2 W}
    (he : e ∈ trackEdges q) (hmem : q[q.length - 1]'(by omega) ∈ e) :
    e = s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have h' : q.length - 1 = i := hq.2.1.getElem_inj_iff.mp h
    omega
  · have h' : q.length - 1 = i + 1 := hq.2.1.getElem_inj_iff.mp h
    have hi0 : i = q.length - 2 := by omega
    subst hi0
    (congr 2; omega)

/-- In a theta datum, if an internal vertex of one track is adjacent to both common ends,
that track has exactly three vertices. -/
private theorem theta_track_len_three_of_adj_ends {m : ℕ}
    {Theta : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hTheta : IsThetaDatum Theta x y Q) {i : Fin 3} {w : Fin m}
    (hw : w ∈ trackInterior (Q i)) (hxw : Theta.Adj x w) (hwy : Theta.Adj w y) :
    (Q i).length = 3 := by
  have ⟨_, hQtrack, hQlen, _, hQends, _, _⟩ := hTheta
  have htrack : IsTrackFrom Theta (Q i) x y := hQtrack i
  have ⟨⟨_, hnd, _⟩, _, hlast?⟩ := htrack
  have h2 : 2 ≤ (Q i).length := hQlen i
  obtain ⟨j, hj, -⟩ := (mem_trackInterior_iff (Q i) w).mp hw
  have h3 : 3 ≤ (Q i).length := by omega
  have hxedge : s(x, w) ∈ trackEdges (Q i) :=
    theta_edge_on_internal_track hTheta (w := w) (v := x) hw hxw
  have hwedge : s(w, y) ∈ trackEdges (Q i) := by
    simpa only [Sym2.eq_swap] using
      theta_edge_on_internal_track hTheta (w := w) (v := y) hw hwy.symm
  have hhead : (Q i)[0]'(by omega) = x := track_head htrack (by omega)
  have hfirst := head_edge_unique htrack.1 h2 hxedge (hhead.symm ▸ Sym2.mem_mk_left x w)
  have hsecond : (Q i)[1]'(by omega) = w := by
    rcases Sym2.eq_iff.mp hfirst with ⟨-, h2'⟩ | ⟨-, h2'⟩
    · exact h2'.symm
    · exact ((hQends i w hw).1 (h2'.trans hhead)).elim
  have hlast : (Q i)[(Q i).length - 1]'(by omega) = y :=
    getElem_last_of_getLast? hlast? (by omega)
  have hfinal := last_edge_unique htrack.1 h2 hwedge (hlast.symm ▸ Sym2.mem_mk_right w y)
  have hpenult : (Q i)[(Q i).length - 2]'(by omega) = w := by
    rcases Sym2.eq_iff.mp hfinal with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.symm
    · exact ((hQends i w hw).2 (h1.trans hlast)).elim
  have hpos : (1 : ℕ) = (Q i).length - 2 := hnd.getElem_inj_iff.mp (hsecond.trans hpenult.symm)
  omega

/-- Special case of `four_cycle_cross_adjacencies` when `u = a`. -/
private theorem four_cycle_cross_adjacencies_head {W : Type*} {D : SimpleGraph W}
    {v r s a b c d : W}
    (hav : a ≠ v) (har : a ≠ r) (has : a ≠ s) (hvr : v ≠ r) (hvs : v ≠ s) (hrs : r ≠ s)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a)
    (hv : v = a ∨ v = b ∨ v = c ∨ v = d)
    (hr : r = a ∨ r = b ∨ r = c ∨ r = d)
    (hs : s = a ∨ s = b ∨ s = c ∨ s = d)
    (hnav : ¬ D.Adj a v) :
    D.Adj a r ∧ D.Adj r v ∧ D.Adj v s ∧ D.Adj s a := by
  have hvc : v = c := by
    rcases hv with rfl | rfl | rfl | rfl
    · exact (hav rfl).elim
    · exact (hnav hab).elim
    · rfl
    · exact (hnav hda.symm).elim
  subst hvc
  have hr' : r = b ∨ r = d := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact (har rfl).elim
    · exact Or.inl rfl
    · exact (hvr rfl).elim
    · exact Or.inr rfl
  have hs' : s = b ∨ s = d := by
    rcases hs with rfl | rfl | rfl | rfl
    · exact (has rfl).elim
    · exact Or.inl rfl
    · exact (hvs rfl).elim
    · exact Or.inr rfl
  rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
  · exact (hrs rfl).elim
  · exact ⟨hab, hbc, hcd, hda⟩
  · exact ⟨hda.symm, hcd.symm, hbc.symm, hab.symm⟩
  · exact (hrs rfl).elim

/-- Four distinct named vertices contained in a four-cycle exhaust it. If the first two are
not adjacent, they are opposite on the cycle, so the other two occur between them. -/
private theorem four_cycle_cross_adjacencies {W : Type*} {D : SimpleGraph W}
    {u v r s a b c d : W}
    (hnamed : [u, v, r, s].Nodup)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a)
    (hsub : ({u, v, r, s} : Set W) ⊆ ({a, b, c, d} : Set W))
    (hnuv : ¬ D.Adj u v) :
    D.Adj u r ∧ D.Adj r v ∧ D.Adj v s ∧ D.Adj s u := by
  have hu : u = a ∨ u = b ∨ u = c ∨ u = d := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hsub (Set.mem_insert u _)
  have hv : v = a ∨ v = b ∨ v = c ∨ v = d := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hsub (Set.mem_insert_of_mem u (Set.mem_insert v _))
  have hr : r = a ∨ r = b ∨ r = c ∨ r = d := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hsub (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v (Set.mem_insert r _)))
  have hs : s = a ∨ s = b ∨ s = c ∨ s = d := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hsub (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v
        (Set.mem_insert_of_mem r (Set.mem_singleton s))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnamed
  obtain ⟨⟨huv, hur, hus⟩, ⟨hvr, hvs⟩, hrs⟩ := hnamed
  have rot : ∀ {w : W} {p q t z : W}, (w = p ∨ w = q ∨ w = t ∨ w = z) →
      (w = q ∨ w = t ∨ w = z ∨ w = p) := fun h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  rcases hu with rfl | rfl | rfl | rfl
  · exact four_cycle_cross_adjacencies_head huv hur hus hvr hvs hrs hab hbc hcd hda hv hr hs hnuv
  · exact four_cycle_cross_adjacencies_head huv hur hus hvr hvs hrs hbc hcd hda hab
      (rot hv) (rot hr) (rot hs) hnuv
  · exact four_cycle_cross_adjacencies_head huv hur hus hvr hvs hrs hcd hda hab hbc
      (rot (rot hv)) (rot (rot hr)) (rot (rot hs)) hnuv
  · exact four_cycle_cross_adjacencies_head huv hur hus hvr hvs hrs hda hab hbc hcd
      (rot (rot (rot hv))) (rot (rot (rot hr))) (rot (rot (rot hs))) hnuv

/-- In a theta graph whose three tracks each have at least three vertices, the two ends are
nonadjacent. -/
private theorem theta_not_adj_ends_of_three_le_len {m : ℕ}
    {Θ : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hΘ : IsThetaDatum Θ x y Q) (h3 : ∀ i : Fin 3, 3 ≤ (Q i).length) :
    ¬ Θ.Adj x y := by
  obtain ⟨-, -, -, -, hQends, -, hΘedges⟩ := hΘ
  intro hxy
  have he : s(x, y) ∈ Θ.edgeSet := hxy
  rw [hΘedges] at he
  simp only [Set.mem_iUnion] at he
  obtain ⟨i, k, hk, heq⟩ := he
  have hnot_of_mem : ∀ {w : Fin m}, w ∈ s(x, y) → w ∉ trackInterior (Q i) := by
    intro w hw hint
    rcases Sym2.mem_iff.mp hw with h | h
    · exact (hQends i w hint).1 h
    · exact (hQends i w hint).2 h
  have hnotk : (Q i)[k]'(by omega) ∉ trackInterior (Q i) :=
    hnot_of_mem (heq.symm ▸ Sym2.mem_mk_left _ _)
  have hnotks : (Q i)[k + 1]'hk ∉ trackInterior (Q i) :=
    hnot_of_mem (heq.symm ▸ Sym2.mem_mk_right _ _)
  have hlen2 : (Q i).length = 2 := track_edge_len_two (Q i) k hk hnotk hnotks
  have := h3 i
  omega

/-- An edge of a branch extension between embedded vertices `ρ c` and `ρ d`, where `c` is neither
attachment vertex, comes from an edge of the base theta graph. -/
private theorem theta_adj_of_branchExtension_adj {m m' : ℕ}
    {Θ : SimpleGraph (Fin m)} {z z' : Fin m}
    {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}
    (hext : IsBranchExtension Θ z z' H ρ p) {c d : Fin m}
    (hcz : c ≠ z) (hcz' : c ≠ z') (hcd : H.Adj (ρ c) (ρ d)) :
    Θ.Adj c d := by
  obtain ⟨hρ, -, hpTrack, -, hpNew, -, hHedges⟩ := hext
  have hedge : s(ρ c, ρ d) ∈ H.edgeSet := hcd
  rw [hHedges] at hedge
  rcases hedge with ⟨e, he, hemap⟩ | hp
  · have heq : e = s(c, d) := Sym2.map.injective hρ (hemap.trans (Sym2.map_mk ρ c d).symm)
    exact (SimpleGraph.mem_edgeSet Θ).mp (heq ▸ he)
  · have hcp : ρ c ∈ p := mem_of_mem_trackEdges hp (Sym2.mem_mk_left (ρ c) (ρ d))
    have hcnot : ρ c ∉ trackInterior p := fun hcint => hpNew (ρ c) hcint ⟨c, rfl⟩
    rcases mem_ends_of_mem hpTrack.2.1 hpTrack.2.2 hcp hcnot with hc | hc
    · exact (hcz (hρ hc)).elim
    · exact (hcz' (hρ hc)).elim

/-- Let `H` be a branch extension of the theta graph of a prism, between internal vertices of the
first two tracks, with the four expected branch-vertices. Then the appearance of `K₄` given by `H`
is nondegenerate, or the first two paths of the prism both have length one. -/
theorem nondegenerate_or_short_rungs_of_thetaBranchExtension {V : Type*} (R : Fin 3 → List V)
    (hR : ∀ i : Fin 3, 2 ≤ (R i).length)
    (m m' : ℕ) (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (hQR : ∀ i : Fin 3, (Q i).length = (R i).length + 1)
    (z z' : Fin m) (hz : z ∈ trackInterior (Q 0)) (hz' : z' ∈ trackInterior (Q 1))
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p)
    (hbranch : branchVertices H = ({ρ x, ρ y, ρ z, ρ z'} : Set (Fin m'))) :
    NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∨
      (pathLength (R 0) = 1 ∧ pathLength (R 1) = 1) := by
  classical
  have ⟨hxney, _, _, hQdisj, hQends, _, _⟩ := hΘ
  have hρ : Function.Injective ρ := hext.inj
  have hz_ne_x : z ≠ x := (hQends 0 z hz).1
  have hz_ne_y : z ≠ y := (hQends 0 z hz).2
  have hz'_ne_x : z' ≠ x := (hQends 1 z' hz').1
  have hz'_ne_y : z' ≠ y := (hQends 1 z' hz').2
  have hz_ne_z' : z ≠ z' := fun hzz' =>
    hQdisj 0 1 (by decide) z hz (hzz' ▸ mem_track_of_mem_trackInterior hz')
  have hxyTheta : ¬ Θ.Adj x y := theta_not_adj_ends_of_three_le_len hΘ (fun i => by
    have := hQR i; have := hR i; omega)
  have hnxy : ¬ H.Adj (ρ x) (ρ y) := fun hxy =>
    hxyTheta (theta_adj_of_branchExtension_adj hext hz_ne_x.symm hz'_ne_x.symm hxy)
  by_cases hdeg : DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
  · right
    have hdk4 : DegenerateK4Appearance H := by
      rcases hdeg with h | h
      · exact h.2
      · exact (h.1 ⟨SimpleGraph.Iso.refl⟩).elim
    obtain ⟨a, b, c, d, -, hab, hbc, hcd, hda, hcover⟩ := hdk4
    have hnamed0 : [x, y, z, z'].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hxney, hz_ne_x.symm, hz'_ne_x.symm⟩, ⟨hz_ne_y.symm, hz'_ne_y.symm⟩, hz_ne_z'⟩
    have hnamed : [ρ x, ρ y, ρ z, ρ z'].Nodup := by
      simpa only [List.map_cons, List.map_nil] using hnamed0.map hρ
    have hsub : ({ρ x, ρ y, ρ z, ρ z'} : Set (Fin m')) ⊆ ({a, b, c, d} : Set (Fin m')) :=
      hbranch ▸ hcover
    obtain ⟨hxzH, hzyH, hz'yH, hxz'H⟩ :=
      four_cycle_cross_adjacencies hnamed hab hbc hcd hda hsub hnxy
    have hxz : Θ.Adj x z :=
      theta_adj_of_branchExtension_adj hext hz_ne_x.symm hz'_ne_x.symm hxzH
    have hzy : Θ.Adj z y :=
      (theta_adj_of_branchExtension_adj hext hz_ne_y.symm hz'_ne_y.symm hzyH.symm).symm
    have hxz' : Θ.Adj x z' :=
      theta_adj_of_branchExtension_adj hext hz_ne_x.symm hz'_ne_x.symm hxz'H.symm
    have hz'y : Θ.Adj z' y :=
      (theta_adj_of_branchExtension_adj hext hz_ne_y.symm hz'_ne_y.symm hz'yH).symm
    have hQ0 : (Q 0).length = 3 := theta_track_len_three_of_adj_ends hΘ hz hxz hzy
    have hQ1 : (Q 1).length = 3 := theta_track_len_three_of_adj_ends hΘ hz' hxz' hz'y
    have hR0 : (R 0).length = 2 := by have := hQR 0; omega
    have hR1 : (R 1).length = 2 := by have := hQR 1; omega
    exact ⟨by simp only [pathLength, hR0], by simp only [pathLength, hR1]⟩
  · exact Or.inl hdeg

end PaperLib.PerfectGraph
