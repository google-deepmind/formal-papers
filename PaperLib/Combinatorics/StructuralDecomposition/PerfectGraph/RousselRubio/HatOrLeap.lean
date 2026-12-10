/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.RestrictTo
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# A hat or a leap for a hole

Let `C` be a hole of length more than four off an anticonnected set `X`, and let `uv` be an edge of
`C` whose ends are the only `X`-complete vertices of `C`. Then `X` contains a hat or a leap for `C`
at `uv`.

## Main results

* `hat_or_leap_of_complete_edge`: a hat or a leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.10)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Aux

variable {V : Type*}

private def bW (c : List V) (X : Set V) : Set V := {w | w ∈ c} ∪ X

/-- `G₁ = G|(V(C) ∪ X)`, realised by isolating rather than deleting. -/
private def bG1 (G : SimpleGraph V) (c : List V) (X : Set V) : SimpleGraph V :=
  restrictTo G (bW c X)

/-- `G₂ = G₁ \ e`. -/
private def bG2 (G : SimpleGraph V) (c : List V) (X : Set V) (u v : V) : SimpleGraph V :=
  (bG1 G c X).deleteEdges {s(u, v)}

private theorem mem_bW {c : List V} {X : Set V} {a : V} : a ∈ bW c X ↔ (a ∈ c ∨ a ∈ X) := Iff.rfl

private theorem bG1_adj {G : SimpleGraph V} {c : List V} {X : Set V} (x y : V) :
    (bG1 G c X).Adj x y ↔ (G.Adj x y ∧ (x ∈ c ∨ x ∈ X) ∧ (y ∈ c ∨ y ∈ X)) := Iff.rfl

private theorem bG2_adj {G : SimpleGraph V} {c : List V} {X : Set V} {u v : V} (x y : V) :
    (bG2 G c X u v).Adj x y ↔
      ((G.Adj x y ∧ (x ∈ c ∨ x ∈ X) ∧ (y ∈ c ∨ y ∈ X)) ∧ s(x, y) ≠ s(u, v)) := by
  rw [bG2, SimpleGraph.deleteEdges_adj, bG1_adj, Set.mem_singleton_iff]

/-- Inside `V(C) ∪ X`, `G₂` has exactly the edges of `G \ e`. -/
private theorem bG2_adj_of_mem {G : SimpleGraph V} {c : List V} {X : Set V} {u v : V} {x y : V}
    (hx : x ∈ c ∨ x ∈ X) (hy : y ∈ c ∨ y ∈ X) :
    (bG2 G c X u v).Adj x y ↔ (G.deleteEdges {s(u, v)}).Adj x y := by
  rw [bG2_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, -, -⟩, hne⟩
    exact ⟨h, hne⟩
  · rintro ⟨h, hne⟩
    exact ⟨⟨h, hx, hy⟩, hne⟩

/-- Every vertex of a hole of `G₂` lies in `V(C) ∪ X`. -/
private theorem mem_bW_of_mem_hole {G : SimpleGraph V} {c : List V} {X : Set V} {u v : V}
    {D : List V} (hD : IsHoleList (bG2 G c X u v) D) : ∀ z ∈ D, (z ∈ c ∨ z ∈ X) := by
  obtain ⟨h4, hnd, hadj⟩ := hD
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hpos : 0 < D.length := by omega
  have hj : (i + 1) % D.length < D.length := Nat.mod_lt _ hpos
  exact (((hadj i ((i + 1) % D.length) hi hj).mpr (Or.inl rfl))).1.2.1

/-- A vertex outside `V(C) ∪ X` is isolated in `G₂`. -/
private theorem bG2_isolated {G : SimpleGraph V} {c : List V} {X : Set V} {u v : V} {z : V}
    (hz : ¬ (z ∈ c ∨ z ∈ X)) : ∀ w, ¬ (bG2 G c X u v).Adj z w := by
  intro w hadj
  exact hz (bG2_adj z w |>.mp hadj).1.2.1

private theorem getElem_congr_idx' {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by subst h; rfl

/-- `IsHatForHole` is symmetric in the two ends of the deleted edge. -/
private theorem hat_symm {G : SimpleGraph V} {c : List V} {u v h : V}
    (hh : IsHatForHole G c u v h) : IsHatForHole G c v u h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hh
  exact ⟨h1, h3, h2, h4.symm, h6, h5, fun x hx a b => h7 x hx b a⟩

end Aux

section Branch1

variable {V : Type*}

/-- If `bG2` is Berge, the Roussel-Rubio lemma on `C \ e` yields a leap in `X`. -/
private theorem branch_berge [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {c : List V} (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u)
    (hBerge : IsBerge (bG2 G c X u v)) :
    ∃ a ∈ X, ∃ b ∈ X, IsLeapForPath (G.deleteEdges {s(u, v)}) (c.rotate l) a b := by
  classical
  have := Fintype.ofFinite V
  have hPmem : ∀ z, z ∈ c.rotate l ↔ z ∈ c := fun _ => List.mem_rotate
  have hPlen : (c.rotate l).length = c.length := List.length_rotate ..
  have hPW : ∀ z ∈ c.rotate l, (z ∈ c ∨ z ∈ X) := fun z hz => Or.inl ((hPmem z).mp hz)
  have hPdel : IsPathFrom (G.deleteEdges {s(u, v)}) (c.rotate l) v u :=
    isPathFrom_hole_deleteEdges hc hhead hlast
  have hP2l : IsPathList (bG2 G c X u v) (c.rotate l) := by
    obtain ⟨hne, hnd, hadj⟩ := hPdel.isPathList
    refine ⟨hne, hnd, fun i j hi hj => ?_⟩
    rw [bG2_adj_of_mem (hPW _ (List.getElem_mem hi)) (hPW _ (List.getElem_mem hj))]
    exact hadj i j hi hj
  have hP2 : IsPathFrom (bG2 G c X u v) (c.rotate l) v u := ⟨hP2l, hhead, hlast⟩
  have hPX : ∀ w ∈ c.rotate l, w ∉ X := fun w hw => hcX w ((hPmem w).mp hw)
  have hceven : c.length % 2 = 0 := by
    have := hG.even_of_isHoleList hc; rw [Nat.even_iff] at this; simpa only [holeLength] using this
  have hodd : Odd (pathLength (c.rotate l)) := by
    rw [Nat.odd_iff]; simp only [pathLength, hPlen]; omega
  have hcomp2 : ∀ z ∈ c, VertexComplete G z X → VertexComplete (bG2 G c X u v) z X := by
    intro z hz hzc x hx
    rw [bG2_adj_of_mem (Or.inl hz) (Or.inr hx), SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hzc x hx, fun hs => ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hcX v hv (h2 ▸ hx)
    · exact hcX u hu (h2 ▸ hx)
  have hXanti2 : AnticonnectedSet (bG2 G c X u v) X := by
    have hEq : (bG2 G c X u v)ᶜ.induce X = Gᶜ.induce X := by
      ext a b; constructor
      · rintro ⟨hne, hnadj⟩
        refine ⟨hne, fun hg => hnadj ((bG2_adj _ _).mpr
          ⟨⟨hg, Or.inr a.2, Or.inr b.2⟩, fun hs => ?_⟩)⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hcX u hu (h1 ▸ a.2)
        · exact hcX v hv (h1 ▸ a.2)
      · rintro ⟨hne, hnadj⟩; exact ⟨hne, fun hg => hnadj ((bG2_adj _ _).mp hg).1.1⟩
    unfold AnticonnectedSet ConnectedSet
    rw [hEq]
    exact hX
  rcases completeEdge_or_leap_or_short_antipath (bG2 G c X u v) hBerge X hXanti2 (c.rotate l) v u
      hP2 hPX hodd (hcomp2 v hv hcv) (hcomp2 u hu hcu) with
    h1 | ⟨-, a, ha, b, hb, hleap⟩ | ⟨h3, -⟩
  · exfalso
    obtain ⟨w, hw, w', hw', hadj, hwc, hw'c⟩ := h1
    have hends : ∀ z ∈ c.rotate l, VertexComplete (bG2 G c X u v) z X → z = u ∨ z = v :=
      fun z hz hzc => honly z ((hPmem z).mp hz) fun x hx =>
        ((bG2_adj_of_mem (Or.inl ((hPmem z).mp hz)) (Or.inr hx)).mp (hzc x hx)).1
    have hne := ((bG2_adj w w').mp hadj).2
    rcases hends w hw hwc with hwu | hwv <;> rcases hends w' hw' hw'c with hw'u | hw'v
    · exact (bG2 G c X u v).irrefl (hwu ▸ hw'u ▸ hadj)
    · exact hne (by rw [hwu, hw'v])
    · exact hne (by rw [hwv, hw'u]; exact Sym2.eq_swap)
    · exact (bG2 G c X u v).irrefl (hwv ▸ hw'v ▸ hadj)
  · obtain ⟨-, hlen2, hab, hnab, hAd, hBd⟩ := hleap
    have htr : ∀ x ∈ X, ∀ (i : ℕ) (hi : i < (c.rotate l).length),
        (bG2 G c X u v).Adj x ((c.rotate l)[i]'hi) ↔
          (G.deleteEdges {s(u, v)}).Adj x ((c.rotate l)[i]'hi) :=
      fun x hx i hi => bG2_adj_of_mem (Or.inr hx) (hPW _ (List.getElem_mem hi))
    refine ⟨a, ha, b, hb, hPdel.isPathList, hlen2, hab, ?_,
      fun i hi => by rw [← htr a ha i hi]; exact hAd i hi,
      fun i hi => by rw [← htr b hb i hi]; exact hBd i hi⟩
    rwa [← bG2_adj_of_mem (G := G) (c := c) (X := X) (u := u) (v := v) (Or.inr ha) (Or.inr hb)]
  · exfalso; simp only [pathLength, hPlen] at h3; omega

end Branch1

section Branch2

variable {V : Type*}

/-- On a hole of length `≥ 6`: if `st` is an edge, `z` a neighbour of `s` other than `t`, and
`z'` a neighbour of `t` other than `s`, then `z` and `z'` are at cyclic distance `3`, hence
nonadjacent.  This is the arithmetic behind the case `n ≥ 6`. -/
private theorem hole_no_short_chord {n a b e f : ℕ} (hn6 : 6 ≤ n) (ha : a < n) (hb : b < n)
    (he : e < n) (hf : f < n)
    (hst : b = (a + 1) % n ∨ a = (b + 1) % n)
    (hsz : e = (a + 1) % n ∨ a = (e + 1) % n) (heb : e ≠ b)
    (htz : f = (b + 1) % n ∨ b = (f + 1) % n) (hfa : f ≠ a) :
    ¬ (f = (e + 1) % n ∨ e = (f + 1) % n) := by
  simp only [succ_mod_eq ha, succ_mod_eq hb, succ_mod_eq he,
    succ_mod_eq hf] at hst hsz htz ⊢
  split_ifs at hst hsz htz ⊢ <;> omega

/-- `(m - 1 + b) % m = a` when `b` is the cyclic successor of `a`. -/
private theorem rot_last {m a b : ℕ} (ha : a < m) (h : b = (a + 1) % m) : (m - 1 + b) % m = a := by
  rcases (by omega : a + 1 < m ∨ a + 1 = m) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; subst h
    have heq : m - 1 + (a + 1) = m + a := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.mod_self] at h; subst h
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega

/-- A complement hole of length at least five in `bG2` with adjacent `X`-complete vertices
`s, t ∈ c` at positions `0` and `last` creates a chord on `c`, impossible when `c.length ≥ 6`. -/
private theorem false_of_rotated_antihole_bG2 {G : SimpleGraph V} {X : Set V}
    {c E : List V} (hc : IsHoleList G c) (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length)
    {u v s t : V} (hu : u ∈ c) (hv : v ∈ c) (hsc : s ∈ c) (htc : t ∈ c) (hst : G.Adj s t)
    (hsX : VertexComplete G s X) (htX : VertexComplete G t X)
    (hE : IsHoleList (bG2 G c X u v)ᶜ E) (hE5 : 5 ≤ E.length)
    (hEW : ∀ z ∈ E, z ∈ c ∨ z ∈ X)
    (h0 : E[0]'(by omega) = s) (hl : E[E.length - 1]'(by omega) = t) : False := by
  have hnotX : ∀ (k : ℕ) (hk : k < E.length) (w : V), w ∈ c → VertexComplete G w X →
      (bG2 G c X u v)ᶜ.Adj w (E[k]'hk) → E[k]'hk ∉ X := by
    intro k hk w hwc hwX hadj hxX
    refine hadj.2 ((bG2_adj w _).mpr ⟨⟨hwX _ hxX, Or.inl hwc, Or.inr hxX⟩, fun hs2 => ?_⟩)
    rcases Sym2.eq_iff.mp hs2 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hcX v hv (h2 ▸ hxX)
    · exact hcX u hu (h2 ▸ hxX)
  have hE0lt : 0 < E.length := by omega
  have hE1lt : 1 < E.length := by omega
  have hEl2lt : E.length - 2 < E.length := by omega
  have hEl1lt : E.length - 1 < E.length := by omega
  have hadj01 : (bG2 G c X u v)ᶜ.Adj (E[0]'hE0lt) (E[1]'hE1lt) :=
    (hE.adj_iff 0 1 hE0lt hE1lt).mpr (Or.inl (by rw [succ_mod_eq hE0lt, ite_eq_right (by omega)]))
  have hadjl2 : (bG2 G c X u v)ᶜ.Adj (E[E.length - 1]'hEl1lt) (E[E.length - 2]'hEl2lt) :=
    (hE.adj_iff (E.length - 1) (E.length - 2) hEl1lt hEl2lt).mpr
      (Or.inr (by rw [succ_mod_eq hEl2lt, ite_eq_right (by omega)]; omega))
  have h1c : E[1]'hE1lt ∈ c :=
    (hEW _ (List.getElem_mem hE1lt)).resolve_right (hnotX 1 hE1lt s hsc hsX (h0 ▸ hadj01))
  have h2c : E[E.length - 2]'hEl2lt ∈ c :=
    (hEW _ (List.getElem_mem hEl2lt)).resolve_right (hnotX _ hEl2lt t htc htX (hl ▸ hadjl2))
  have hGedge : ∀ (i j : ℕ) (hi : i < E.length) (hj : j < E.length),
      ¬ (j = (i + 1) % E.length ∨ i = (j + 1) % E.length) → i ≠ j → G.Adj (E[i]'hi) (E[j]'hj) := by
    intro i j hi hj hnc hij
    have hnadj : ¬ (bG2 G c X u v)ᶜ.Adj (E[i]'hi) (E[j]'hj) :=
      fun h => hnc ((hE.adj_iff i j hi hj).mp h)
    have hne : E[i]'hi ≠ E[j]'hj := fun h => hij (hE.nodup.getElem_inj_iff.mp h)
    by_contra hg; exact hnadj ⟨hne, fun hb => hg ((bG2_adj _ _).mp hb).1.1⟩
  have hsz : G.Adj s (E[E.length - 2]'hEl2lt) := h0 ▸ hGedge 0 (E.length - 2) hE0lt hEl2lt (by
    rw [succ_mod_eq hE0lt, succ_mod_eq hEl2lt, ite_eq_right (by omega),
      ite_eq_right (by omega)]; omega) (by omega)
  have htz : G.Adj t (E[1]'hE1lt) := hl ▸ hGedge (E.length - 1) 1 hEl1lt hE1lt (by
    rw [succ_mod_eq hEl1lt, succ_mod_eq hE1lt, ite_eq_left (by omega),
      ite_eq_right (by omega)]; omega) (by omega)
  have hzz : G.Adj (E[E.length - 2]'hEl2lt) (E[1]'hE1lt) := hGedge (E.length - 2) 1 hEl2lt hE1lt (by
    rw [succ_mod_eq hEl2lt, succ_mod_eq hE1lt, ite_eq_right (by omega),
      ite_eq_right (by omega)]; omega) (by omega)
  have hznet : E[E.length - 2]'hEl2lt ≠ t := fun h => by
    have := hE.nodup.getElem_inj_iff.mp (h.trans hl.symm); omega
  have hz'nes : E[1]'hE1lt ≠ s := fun h => by
    have := hE.nodup.getElem_inj_iff.mp (h.trans h0.symm); omega
  obtain ⟨ia, hia, hiaeq⟩ := List.getElem_of_mem hsc
  obtain ⟨ib, hib, hibeq⟩ := List.getElem_of_mem htc
  obtain ⟨ie, hie, hieeq⟩ := List.getElem_of_mem h2c
  obtain ⟨ifx, hif, hifeq⟩ := List.getElem_of_mem h1c
  exact hole_no_short_chord hn6 hia hib hie hif
    ((hc.adj_iff ia ib hia hib).mp (by rw [hiaeq, hibeq]; exact hst))
    ((hc.adj_iff ia ie hia hie).mp (by rw [hiaeq, hieeq]; exact hsz))
    (fun h => hznet (by rw [← hieeq, ← hibeq]; exact hc.nodup.getElem_inj_iff.mpr h))
    ((hc.adj_iff ib ifx hib hif).mp (by rw [hibeq, hifeq]; exact htz))
    (fun h => hz'nes (by rw [← hifeq, ← hiaeq]; exact hc.nodup.getElem_inj_iff.mpr h))
    ((hc.adj_iff ie ifx hie hif).mp (by rw [hieeq, hifeq]; exact hzz))

/-- An antihole of `G₂` would be impossible since `n ≥ 6`. So `G₂` has no odd antihole. -/
private theorem no_odd_antihole {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    {c : List V} (hc : IsHoleList G c) (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (D : List V) (hD : IsHoleList ((bG2 G c X u v)ᶜ) D) : Even (holeLength D) := by
  classical
  by_contra hnev
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hnev
  simp only [holeLength] at hnev
  have h4 : 4 ≤ D.length := hD.four_le_length
  have h5 : 5 ≤ D.length := by omega
  have hDW : ∀ z ∈ D, z ∈ c ∨ z ∈ X := fun z hz =>
    by_contra fun hzz => notMem_compl_hole_of_isolated hD (bG2_isolated hzz) hz
  have hmiss : (∀ x ∈ D, ∀ y ∈ D, s(x, y) ≠ s(u, v)) → False := by
    intro hsne
    have h1 : IsHoleList (bG1 G c X)ᶜ D := by
      obtain ⟨ha, hnd, hadj⟩ := hD
      refine ⟨ha, hnd, fun i j hi hj => ?_⟩
      have hs := hsne _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      rw [← hadj i j hi hj]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hg => h2 ((bG1_adj _ _).mpr ((bG2_adj _ _).mp hg).1)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hg => h2 ((bG2_adj _ _).mpr ⟨(bG1_adj _ _).mp hg, hs⟩)⟩⟩
    have h2 := hG.even_of_isHoleList_compl (isHoleList_compl_of_restrict h1)
    rw [Nat.even_iff] at h2; simp only [holeLength] at h2; omega
  have huD : u ∈ D := by_contra fun huD => hmiss fun x hx y hy hs =>
    (Sym2.eq_iff.mp hs).elim (fun ⟨he, _⟩ => huD (he ▸ hx)) (fun ⟨_, he⟩ => huD (he ▸ hy))
  have hvD : v ∈ D := by_contra fun hvD => hmiss fun x hx y hy hs =>
    (Sym2.eq_iff.mp hs).elim (fun ⟨_, he⟩ => hvD (he ▸ hy)) (fun ⟨he, _⟩ => hvD (he ▸ hx))
  have huvc : (bG2 G c X u v)ᶜ.Adj u v := ⟨G.ne_of_adj huv, fun h => ((bG2_adj u v).mp h).2 rfl⟩
  obtain ⟨ia, hia, hiaeq⟩ := List.getElem_of_mem huD
  obtain ⟨ib, hib, hibeq⟩ := List.getElem_of_mem hvD
  have hcyc : ib = (ia + 1) % D.length ∨ ia = (ib + 1) % D.length :=
    (hD.adj_iff ia ib hia hib).mp (by rw [hiaeq, hibeq]; exact huvc)
  have hrot : ∀ (p q : ℕ) (hp : p < D.length) (hq : q < D.length), q = (p + 1) % D.length →
      (D.rotate q)[0]'(by rw [List.length_rotate]; omega) = D[q]'hq ∧
      (D.rotate q)[(D.rotate q).length - 1]'(by rw [List.length_rotate]; omega) = D[p]'hp := by
    intro p q hp hq hpq
    refine ⟨?_, ?_⟩
    · rw [List.getElem_rotate]
      exact getElem_congr_idx' D (Nat.mod_lt _ (by omega)) hq
        (by rw [Nat.zero_add, Nat.mod_eq_of_lt hq])
    · simp only [List.length_rotate, List.getElem_rotate]
      exact getElem_congr_idx' D (Nat.mod_lt _ (by omega)) hp (rot_last hp hpq)
  rcases hcyc with hcyc | hcyc
  · obtain ⟨e1, e2⟩ := hrot ia ib hia hib hcyc
    exact false_of_rotated_antihole_bG2 hc hcX hn6 hu hv hv hu huv.symm hcv hcu
      (isHoleList_rotate hD ib) (by rw [List.length_rotate]; omega)
      (fun z hz => hDW z (List.mem_rotate.mp hz)) (e1.trans hibeq) (e2.trans hiaeq)
  · obtain ⟨e1, e2⟩ := hrot ib ia hib hia hcyc
    exact false_of_rotated_antihole_bG2 hc hcX hn6 hu hv hu hv huv hcu hcv
      (isHoleList_rotate hD ia) (by rw [List.length_rotate]; omega)
      (fun z hz => hDW z (List.mem_rotate.mp hz)) (e1.trans hiaeq) (e2.trans hibeq)

end Branch2

section Branch3

variable {V : Type*}

/-- Every vertex of `X` is adjacent to both `p₁` and `pₙ`, so at most one vertex of `X` is in
`D`. Two common neighbours of two distinct non-adjacent hole vertices
force the hole to have length `4`. -/
private theorem two_common_nbrs {m a b e f : ℕ} (h5 : 5 ≤ m) (ha : a < m) (hb : b < m)
    (he : e < m) (hf : f < m) (hab : a ≠ b) (hef : e ≠ f)
    (h1 : e = (a + 1) % m ∨ a = (e + 1) % m) (h2 : e = (b + 1) % m ∨ b = (e + 1) % m)
    (h3 : f = (a + 1) % m ∨ a = (f + 1) % m) (h4 : f = (b + 1) % m ∨ b = (f + 1) % m) :
    False := by
  simp only [succ_mod_eq ha, succ_mod_eq hb, succ_mod_eq he,
    succ_mod_eq hf] at h1 h2 h3 h4
  split_ifs at h1 h2 h3 h4 <;> omega

/-- An odd hole `D` of `bG2` contains both `u` and `v`, and meets `X` in a unique vertex `x`. -/
private theorem exists_unique_X_in_odd_hole_bG2 {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    {c D : List V} (hcX : ∀ w ∈ c, w ∉ X)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    {l : ℕ} (hP2l : IsPathList (bG2 G c X u v) (c.rotate l))
    (hD : IsHoleList (bG2 G c X u v) D) (hDodd : D.length % 2 = 1) (h5 : 5 ≤ D.length) :
    u ∈ D ∧ v ∈ D ∧ ∃ x ∈ X, x ∈ D ∧ ∀ x' ∈ X, x' ∈ D → x' = x := by
  have hDW := mem_bW_of_mem_hole hD
  have hXadj : ∀ w ∈ c, VertexComplete G w X → ∀ x ∈ X, (bG2 G c X u v).Adj w x := by
    intro w hw hwc x hx
    rw [bG2_adj_of_mem (Or.inl hw) (Or.inr hx), SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hwc x hx, fun hs => ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hcX v hv (h2 ▸ hx)
    · exact hcX u hu (h2 ▸ hx)
  have hmiss : (∀ x ∈ D, ∀ y ∈ D, s(x, y) ≠ s(u, v)) → False := by
    intro hsne
    have h1 : IsHoleList (bG1 G c X) D := by
      obtain ⟨ha, hnd, hadj⟩ := hD
      refine ⟨ha, hnd, fun i j hi hj => ?_⟩
      have hs := hsne _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      rw [← hadj i j hi hj, bG2_adj, bG1_adj]
      exact ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
    have h2 := hG.even_of_isHoleList (isHoleList_of_restrict h1)
    rw [Nat.even_iff] at h2; simp only [holeLength] at h2; omega
  have huD : u ∈ D := by_contra fun huD => hmiss fun x hx y hy hs =>
    (Sym2.eq_iff.mp hs).elim (fun ⟨he, _⟩ => huD (he ▸ hx)) (fun ⟨_, he⟩ => huD (he ▸ hy))
  have hvD : v ∈ D := by_contra fun hvD => hmiss fun x hx y hy hs =>
    (Sym2.eq_iff.mp hs).elim (fun ⟨_, he⟩ => hvD (he ▸ hy)) (fun ⟨he, _⟩ => hvD (he ▸ hx))
  obtain ⟨ia, hia, hiaeq⟩ := List.getElem_of_mem huD
  obtain ⟨ib, hib, hibeq⟩ := List.getElem_of_mem hvD
  have hiab : ia ≠ ib := fun h =>
    G.ne_of_adj huv (by rw [← hiaeq, ← hibeq]; exact hD.nodup.getElem_inj_iff.mpr h)
  have hXuniqD : ∀ x ∈ X, ∀ x' ∈ X, x ∈ D → x' ∈ D → x = x' := by
    intro x hx x' hx' hxD hx'D; by_contra hne
    obtain ⟨ie, hie, hieeq⟩ := List.getElem_of_mem hxD
    obtain ⟨ifx, hif, hifeq⟩ := List.getElem_of_mem hx'D
    exact two_common_nbrs h5 hia hib hie hif hiab
      (fun h => hne (by rw [← hieeq, ← hifeq]; exact hD.nodup.getElem_inj_iff.mpr h))
      ((hD.adj_iff ia ie hia hie).mp (by rw [hiaeq, hieeq]; exact hXadj u hu hcu x hx))
      ((hD.adj_iff ib ie hib hie).mp (by rw [hibeq, hieeq]; exact hXadj v hv hcv x hx))
      ((hD.adj_iff ia ifx hia hif).mp (by rw [hiaeq, hifeq]; exact hXadj u hu hcu x' hx'))
      ((hD.adj_iff ib ifx hib hif).mp (by rw [hibeq, hifeq]; exact hXadj v hv hcv x' hx'))
  have hXex : ∃ x ∈ X, x ∈ D := by
    by_contra hcon; push Not at hcon
    exact no_hole_in_path hD hP2l fun z hz =>
      List.mem_rotate.mpr ((hDW z hz).resolve_right fun h => hcon z h hz)
  obtain ⟨x, hxX, hxD⟩ := hXex
  exact ⟨huD, hvD, x, hxX, hxD, fun x' hx' hx'D => hXuniqD x' hx' x hxX hx'D hxD⟩

/-- The unique vertex `x ∈ X` on an odd hole `D` of `bG2` sees no vertex of `c` besides `u` and `v`.
-/
private theorem not_adj_hole_other_of_odd_hole_bG2 [Finite V] {G : SimpleGraph V} {X : Set V}
    {c D : List V} (hcX : ∀ w ∈ c, w ∉ X)
    {u v x : V} (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X) (hxX : x ∈ X)
    {l : ℕ} (hP2l : IsPathList (bG2 G c X u v) (c.rotate l))
    (hP0 : (c.rotate l)[0]'(by have := path_length_pos hP2l; omega) = v)
    (hPl : (c.rotate l)[c.length - 1]'(by
      have := path_length_pos hP2l; rw [List.length_rotate] at this ⊢; omega) = u)
    (hD : IsHoleList (bG2 G c X u v) D) (h5 : 5 ≤ D.length)
    (hDW : ∀ z ∈ D, z ∈ c ∨ z ∈ X) (huD : u ∈ D) (hvD : v ∈ D) (hxD : x ∈ D)
    (hXuniq : ∀ x' ∈ X, x' ∈ D → x' = x) :
    ∀ z ∈ c, z ≠ u → z ≠ v → ¬ G.Adj x z := by
  have := Fintype.ofFinite V
  classical
  have hPlen : (c.rotate l).length = c.length := List.length_rotate ..
  have hXadj : ∀ w ∈ c, VertexComplete G w X → (bG2 G c X u v).Adj w x := fun w hw hwc => by
    rw [bG2_adj_of_mem (Or.inl hw) (Or.inr hxX), SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hwc x hxX, fun hs => ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hcX v hv (h2 ▸ hxX)
    · exact hcX u hu (h2 ▸ hxX)
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxD
  set E := D.rotate j
  have hE : IsHoleList (bG2 G c X u v) E := isHoleList_rotate hD j
  have hElen : E.length = D.length := List.length_rotate ..
  have hE5 : 5 ≤ E.length := by omega
  have hEx : E[0]'(by omega) = x := by
    rw [List.getElem_rotate]
    exact (getElem_congr_idx' D (Nat.mod_lt _ (by omega)) hj
      (by rw [Nat.zero_add, Nat.mod_eq_of_lt hj])).trans hjx
  have hEnbr : ∀ z ∈ E, (bG2 G c X u v).Adj x z →
      z = E[1]'(by omega) ∨ z = E[E.length - 1]'(by omega) := by
    intro z hz hadj; obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hz
    rcases (hole_adj_head_iff hE hE5 hk).mp (by rw [hEx, hkeq]; exact hadj) with h | h
    · exact Or.inl (hkeq.symm.trans (getElem_congr_idx' E hk (by omega) h))
    · exact Or.inr (hkeq.symm.trans (getElem_congr_idx' E hk (by omega) h))
  have hQ := isPathFrom_tail_of_isHoleList hE hE5
  have hQlen : E.tail.length = E.length - 1 := List.length_tail
  have hQsub : ∀ z ∈ E.tail, z ∈ c.rotate l := by
    intro z hz; rw [hole_mem_tail_iff hE hE5] at hz
    have hzD : z ∈ D := List.mem_rotate.mp hz.1
    exact List.mem_rotate.mpr ((hDW z hzD).resolve_right
      fun h => hz.2 ((hXuniq z h hzD).trans hEx.symm))
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_pos_of_subpath hP2l hQ.isPathList hQsub
  have hQ0 : E.tail[0]'(by omega) = E[1]'(by omega) := getElem_zero_of_head? hQ.head?_eq (by omega)
  have hQl : E.tail[E.tail.length - 1]'(by omega) = E[E.length - 1]'(by omega) :=
    getElem_last_of_getLast? hQ.getLast?_eq (by omega)
  have huE : u ∈ E := List.mem_rotate.mpr huD
  have hvE : v ∈ E := List.mem_rotate.mpr hvD
  have hQ0uv : E.tail[0]'(by omega) = u ∨ E.tail[0]'(by omega) = v := by
    rcases hEnbr u huE (hXadj u hu hcu).symm with h | h
    · exact Or.inl (hQ0.trans h.symm)
    · rcases hEnbr v hvE (hXadj v hv hcv).symm with h' | h'
      · exact Or.inr (hQ0.trans h'.symm)
      · exact absurd (h.trans h'.symm) (G.ne_of_adj huv)
  have hQluv : E.tail[E.tail.length - 1]'(by omega) = u ∨
      E.tail[E.tail.length - 1]'(by omega) = v := by
    rcases hEnbr u huE (hXadj u hu hcu).symm with h | h
    · rcases hEnbr v hvE (hXadj v hv hcv).symm with h' | h'
      · exact absurd (h.trans h'.symm) (G.ne_of_adj huv)
      · exact Or.inr (hQl.trans h'.symm)
    · exact Or.inl (hQl.trans h.symm)
  have hends : ∀ (t : ℕ) (ht : t < E.tail.length), E.tail[t]'ht = u ∨ E.tail[t]'ht = v →
      f t = c.length - 1 ∨ f t = 0 := fun t ht hor => by
    have heq := hf2 t ht (hf1 t ht)
    exact hor.elim
      (fun h => Or.inl (hP2l.nodup.getElem_inj_iff.mp (heq.trans (h.trans hPl.symm))))
      (fun h => Or.inr (hP2l.nodup.getElem_inj_iff.mp (heq.trans (h.trans hP0.symm))))
  have hf0 := hends 0 (by omega) hQ0uv
  have hfL := hends _ (by omega) hQluv
  have hfne : f 0 ≠ f (E.tail.length - 1) := fun h => by
    have := hf3 0 (E.tail.length - 1) (by omega) (by omega) h; omega
  have hlow : c.length ≤ E.tail.length := by
    obtain ⟨_, hb⟩ := hf4 0 (E.tail.length - 1) (by omega) (by omega); omega
  intro z hzc hzu hzv hadjz
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((List.mem_rotate (l := c) (n := l)).mpr hzc)
  obtain ⟨a, ha, hae⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range E.tail.length)
    (t := Finset.range c.length) (fun a _ => f a)
    (fun a ha => Finset.mem_range.mpr (by have := hf1 a (Finset.mem_range.mp ha); omega))
    (fun a₁ a₂ ha₁ ha₂ h => hf3 a₁ a₂ (Finset.mem_range.mp ha₁) (Finset.mem_range.mp ha₂) h)
    (by simp only [Finset.card_range]; omega) k (Finset.mem_range.mpr (by omega))
  have halt : a < E.tail.length := Finset.mem_range.mp ha
  have hzD : z ∈ E := List.mem_of_mem_tail (by
    rw [← hkeq, getElem_congr_idx' (c.rotate l) hk (hf1 a halt) hae, hf2 a halt (hf1 a halt)]
    exact List.getElem_mem halt)
  have hb2 : (bG2 G c X u v).Adj x z := by
    rw [bG2_adj_of_mem (Or.inr hxX) (Or.inl hzc), SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    refine ⟨hadjz, fun hs => ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hcX u hu (h1 ▸ hxX)
    · exact hcX v hv (h1 ▸ hxX)
  rcases hEnbr z hzD hb2 with h | h
  · exact hQ0uv.elim (fun h' => hzu (by rw [h, ← hQ0, h'])) (fun h' => hzv (by rw [h, ← hQ0, h']))
  · exact hQluv.elim (fun h' => hzu (by rw [h, ← hQl, h'])) (fun h' => hzv (by rw [h, ← hQl, h']))

/-- An odd hole `D` of `bG2` gives a hat. -/
private theorem hole_gives_hat [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    {c : List V} (hc : IsHoleList G c) (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u)
    (D : List V) (hD : IsHoleList (bG2 G c X u v) D) (hDodd : ¬ Even (holeLength D)) :
    ∃ h ∈ X, IsHatForHole G c u v h := by
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hDodd; simp only [holeLength] at hDodd
  have h4 : 4 ≤ D.length := hD.four_le_length
  have h5 : 5 ≤ D.length := by omega
  have hDW := mem_bW_of_mem_hole hD
  have hPlen : (c.rotate l).length = c.length := List.length_rotate ..
  have hPdel := isPathFrom_hole_deleteEdges hc hhead hlast
  have hP2l : IsPathList (bG2 G c X u v) (c.rotate l) := by
    obtain ⟨hne, hnd, hadj⟩ := hPdel.isPathList
    refine ⟨hne, hnd, fun i j hi hj => ?_⟩
    rw [bG2_adj_of_mem (Or.inl (List.mem_rotate.mp (List.getElem_mem hi)))
      (Or.inl (List.mem_rotate.mp (List.getElem_mem hj)))]
    exact hadj i j hi hj
  have hP0 : (c.rotate l)[0]'(by omega) = v := getElem_zero_of_head? hhead (by omega)
  have hPl : (c.rotate l)[c.length - 1]'(by omega) = u :=
    (getElem_congr_idx' (c.rotate l) (by omega) (by omega) (by omega)).trans
      (getElem_last_of_getLast? hlast (by omega))
  obtain ⟨huD, hvD, x, hxX, hxD, hXuniq⟩ :=
    exists_unique_X_in_odd_hole_bG2 hG hcX hu hv huv hcu hcv hP2l hD hDodd h5
  exact ⟨x, hxX, hc, hu, hv, huv, (hcu x hxX).symm, (hcv x hxX).symm,
    not_adj_hole_other_of_odd_hole_bG2 hcX hu hv huv hcu hcv hxX hP2l hP0 hPl
      hD h5 hDW huD hvD hxD hXuniq⟩

end Branch3

section Main

variable {V : Type*}

/-- Rotating `L` to the cyclic successor `b` of `a` puts `L[b]` at the head and `L[a]` at the
end. -/
private theorem rot_head_last {α : Type*} (L : List α) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) (h : b = (a + 1) % L.length) :
    (L.rotate b).head? = some ((L)[b]'hb) ∧ (L.rotate b).getLast? = some ((L)[a]'ha) := by
  have hlen : (L.rotate b).length = L.length := List.length_rotate ..
  have hpos : 0 < (L.rotate b).length := by omega
  have hlastlt : (L.rotate b).length - 1 < (L.rotate b).length := by omega
  constructor
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    congr 1; rw [List.getElem_rotate]
    exact getElem_congr_idx' L (Nat.mod_lt _ (by omega)) hb
      (by rw [Nat.zero_add, Nat.mod_eq_of_lt hb])
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlastlt]
    congr 1; simp only [List.getElem_rotate, List.length_rotate]
    exact getElem_congr_idx' L (Nat.mod_lt _ (by omega)) ha (rot_last ha h)

/-- The whole argument for one orientation of the edge `uv`. -/
private theorem core [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {c : List V} (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hn6 : 6 ≤ c.length)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v)
    {l : ℕ} (hhead : (c.rotate l).head? = some v) (hlast : (c.rotate l).getLast? = some u) :
    (∃ h ∈ X, IsHatForHole G c u v h) ∨
    (∃ a ∈ X, ∃ b ∈ X, IsLeapForHole G c u v a b) := by
  classical
  have := Fintype.ofFinite V
  by_cases hB : IsBerge (bG2 G c X u v)
  · obtain ⟨a, ha, b, hb, hlp⟩ :=
      branch_berge hG hX hc hcX hn6 hu hv hcu hcv honly hhead hlast hB
    exact Or.inr ⟨a, ha, b, hb, hc, l, hhead, hlast, hlp⟩
  · have hanti : ∀ dd, IsHoleList ((bG2 G c X u v)ᶜ) dd → Even (holeLength dd) :=
      fun dd hdd => no_odd_antihole hG hc hcX hn6 hu hv huv hcu hcv dd hdd
    have hA : ¬ (∀ dd, IsHoleList (bG2 G c X u v) dd → Even (holeLength dd)) :=
      fun h => hB (.of_forall_isHoleList h hanti)
    push Not at hA
    obtain ⟨D, hD, hDodd⟩ := hA
    exact Or.inl (hole_gives_hat hG hc hcX hn6 hu hv huv hcu hcv hhead hlast D hD
      (Nat.not_even_iff_odd.mpr hDodd))

/-- Let `G` be Berge, let `X` be anticonnected, and let `C` be a hole off `X` with length more than
four. Let `uv` be an edge of `C` such that `u` and `v` are the only `X`-complete vertices of `C`.
Then `X` contains a hat for `C` at `uv`, or `X` contains a leap for `C` at `uv`. This is statement
2.10 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem hat_or_leap_of_complete_edge [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : AnticonnectedSet G X) (c : List V) (hc : IsHoleList G c)
    (hcX : ∀ w ∈ c, w ∉ X) (hlen : 4 < holeLength c)
    (u v : V) (hu : u ∈ c) (hv : v ∈ c) (huv : G.Adj u v)
    (hcu : VertexComplete G u X) (hcv : VertexComplete G v X)
    (honly : ∀ w ∈ c, VertexComplete G w X → w = u ∨ w = v) :
    (∃ h ∈ X, IsHatForHole G c u v h) ∨
    (∃ a ∈ X, ∃ b ∈ X, IsLeapForHole G c u v a b ∨ IsLeapForHole G c v u a b) := by
  classical
  have := Fintype.ofFinite V
  have hceven : c.length % 2 = 0 := by
    have := hG.even_of_isHoleList hc
    rw [Nat.even_iff] at this
    simpa only [holeLength] using this
  have hn6 : 6 ≤ c.length := by
    simp only [holeLength] at hlen
    omega
  obtain ⟨a, ha, haeq⟩ := List.getElem_of_mem hu
  obtain ⟨b, hb, hbeq⟩ := List.getElem_of_mem hv
  have hcyc : b = (a + 1) % c.length ∨ a = (b + 1) % c.length :=
    (hole_adj_iff hc ha hb).mp (by rw [haeq, hbeq]; exact huv)
  rcases hcyc with hcyc | hcyc
  · obtain ⟨e1, e2⟩ := rot_head_last c ha hb hcyc
    rw [hbeq] at e1
    rw [haeq] at e2
    rcases core hG hX hc hcX hn6 hu hv huv hcu hcv honly e1 e2 with h | ⟨p, hp, q, hq, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, q, hq, Or.inl hl⟩
  · obtain ⟨e1, e2⟩ := rot_head_last c hb ha hcyc
    rw [haeq] at e1
    rw [hbeq] at e2
    rcases core hG hX hc hcX hn6 hv hu huv.symm hcv hcu
      (fun w hw hwc => (honly w hw hwc).symm) e1 e2 with h | ⟨p, hp, q, hq, hl⟩
    · obtain ⟨hh, hhX, hhat⟩ := h
      exact Or.inl ⟨hh, hhX, hat_symm hhat⟩
    · exact Or.inr ⟨p, hp, q, hq, Or.inr hl⟩

end Main

end PaperLib.PerfectGraph
