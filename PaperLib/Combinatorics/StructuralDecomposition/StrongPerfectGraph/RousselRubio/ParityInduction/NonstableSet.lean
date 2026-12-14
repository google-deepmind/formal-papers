/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.BaseCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The case of a set that is not stable

Let `G` be Berge, let `T` be an anticonnected set, and let `P` be a path disjoint from `T` whose two
ends are `T`-complete. The parity form of the Roussel–Rubio lemma says that the number of
`T`-complete edges of `P` has the same parity as the length of `P`, unless `P` has odd length at
least three and a leap in `T`, or `P` has length three and its two interior vertices are joined by
an odd antipath with interior in `T`. A leap is a pair of nonadjacent vertices `a, b` of `T` such
that `a` sees exactly the first two and the last vertex of `P`, and `b` sees exactly the first and
the last two. This file handles the main inductive case: `T` is not stable, no interior vertex of
`P` is `T`-complete, and `P` has no leap in `T`. Assuming the parity form for every proper
anticonnected subset of `T`, it shows that the parity statement holds for `T`, or `P` has length
three and its interior vertices are joined by an odd antipath with interior in `T`. The proof
removes ends of a longest antipath inside `T` and compares the counts for the smaller sets.

## Main results

* `completeEdge_parity_or_antipath_of_not_stable`: the inductive case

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

/-- **First exit from a deleted vertex.**  If `a` and `b` are reachable inside `S` and both
differ from `u`, then either they are reachable inside `S \ {u}`, or `a` reaches (inside
`S \ {u}`) a vertex `w` adjacent to `u`. -/
private theorem exists_exit {K : SimpleGraph V} {S : Set V} {u : V} :
    ∀ (a b : ↥S) (_W : (K.induce S).Walk a b) (hau : (a : V) ≠ u) (hbu : (b : V) ≠ u),
      (K.induce (S \ {u})).Reachable ⟨(a : V), ⟨a.2, hau⟩⟩ ⟨(b : V), ⟨b.2, hbu⟩⟩ ∨
      ∃ w : V, ∃ hw : w ∈ S \ {u}, K.Adj w u ∧
        (K.induce (S \ {u})).Reachable ⟨(a : V), ⟨a.2, hau⟩⟩ ⟨w, hw⟩ := by
  intro a b W
  induction W with
  | nil =>
      intro hau hbu
      left
      exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
      intro hau hbu
      by_cases hyu : (y : V) = u
      · right
        refine ⟨(x : V), ⟨x.2, hau⟩, ?_, SimpleGraph.Reachable.refl _⟩
        have : K.Adj (x : V) (y : V) := hxy
        rw [hyu] at this
        exact this
      · have hxy' : K.Adj x y := hxy
        rcases ih hyu hbu with h | ⟨w, hw, hwu, hreach⟩
        · left
          exact SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy')) h
        · right
          exact ⟨w, hw, hwu, SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy')) hreach⟩

/-! ### Reachability inside a vertex set, packaged without subtype proofs -/

/-- `x` reaches `y` inside `S`. -/
private def ReachIn (K : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ (hx : x ∈ S) (hy : y ∈ S), (K.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩

private theorem reachIn_refl {K : SimpleGraph V} {S : Set V} {x : V} (hx : x ∈ S) :
    ReachIn K S x x := ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

private theorem reachIn_trans {K : SimpleGraph V} {S : Set V} {x y z : V}
    (h₁ : ReachIn K S x y) (h₂ : ReachIn K S y z) : ReachIn K S x z := by
  obtain ⟨hx, hy, h₁⟩ := h₁
  obtain ⟨hy', hz, h₂⟩ := h₂
  exact ⟨hx, hz, h₁.trans h₂⟩

private theorem reachIn_symm {K : SimpleGraph V} {S : Set V} {x y : V}
    (h : ReachIn K S x y) : ReachIn K S y x := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hy, hx, h.symm⟩

private theorem reachIn_of_adj {K : SimpleGraph V} {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (h : K.Adj x y) : ReachIn K S x y :=
  ⟨hx, hy, SimpleGraph.Adj.reachable h⟩

private theorem reachIn_of_preconnected {K : SimpleGraph V} {S : Set V}
    (h : (K.induce S).Preconnected) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ReachIn K S x y := ⟨hx, hy, h ⟨x, hx⟩ ⟨y, hy⟩⟩

private theorem preconnected_of_reachIn {K : SimpleGraph V} {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, ReachIn K S x y) : (K.induce S).Preconnected := by
  intro a b
  obtain ⟨ha, hb, hr⟩ := h (a : V) a.2 (b : V) b.2
  exact hr

private theorem exists_exit' {K : SimpleGraph V} {S : Set V} {u : V} {a b : V}
    (hau : a ≠ u) (hbu : b ≠ u) (h : ReachIn K S a b) :
    ReachIn K (S \ {u}) a b ∨
      ∃ w : V, w ∈ S ∧ w ≠ u ∧ K.Adj w u ∧ ReachIn K (S \ {u}) a w := by
  obtain ⟨ha, hb, hr⟩ := h
  rcases exists_exit ⟨a, ha⟩ ⟨b, hb⟩ hr.some hau hbu with h | ⟨w, hw, hwu, hreach⟩
  · exact Or.inl ⟨⟨ha, hau⟩, ⟨hb, hbu⟩, h⟩
  · exact Or.inr ⟨w, hw.1, hw.2, hwu, ⟨⟨ha, hau⟩, hw, hreach⟩⟩

/-! ### Longest antipaths inside `T` -/

/-- `Q` is an antipath from `u` to `v` inside `T`, and no antipath inside `T` is longer. -/
private def LongestAntipathIn (G : SimpleGraph V) (T : Set V) (Q : List V) (u v : V) : Prop :=
  IsAntipathFrom G Q u v ∧ (∀ x ∈ Q, x ∈ T) ∧
    ∀ (R : List V) (c d : V), IsAntipathFrom G R c d → (∀ x ∈ R, x ∈ T) →
      pathLength R ≤ pathLength Q

private theorem exists_longest_antipath [Finite V] (G : SimpleGraph V) (T : Set V)
    (hT : T.Nonempty) : ∃ (Q : List V) (u v : V), LongestAntipathIn G T Q u v := by
  have := Fintype.ofFinite V
  classical
  set Lset : Set ℕ :=
    {n | ∃ (R : List V) (c d : V), IsAntipathFrom G R c d ∧ (∀ x ∈ R, x ∈ T) ∧
      pathLength R = n} with hLdef
  obtain ⟨t, ht⟩ := hT
  have hne : Lset.Nonempty := by
    refine ⟨0, [t], t, t, ?_, ?_, rfl⟩
    · exact ⟨isPathList_singleton Gᶜ t, rfl, rfl⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact hx ▸ ht
  have hbdd : BddAbove Lset := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨R, c, d, hR, hRT, rfl⟩
    have hnd : R.Nodup := hR.1.nodup
    have := hnd.length_le_card
    simp only [pathLength]
    omega
  obtain ⟨Q, u, v, hQ, hQT, hQlen⟩ := Nat.sSup_mem hne hbdd
  refine ⟨Q, u, v, hQ, hQT, ?_⟩
  intro R c d hR hRT
  rw [hQlen]
  exact le_csSup hbdd ⟨R, c, d, hR, hRT, rfl⟩

/-- A walk inside `S` starting in a set `C` that is closed under `S`-neighbours stays in `C`. -/
private theorem reach_closed {K : SimpleGraph V} {S C : Set V}
    (hclosed : ∀ x ∈ C, ∀ y ∈ S, K.Adj x y → y ∈ C) :
    ∀ (a b : ↥S) (_W : (K.induce S).Walk a b) (ha : (a : V) ∈ C),
      ∃ hb : (b : V) ∈ C, (K.induce C).Reachable ⟨(a : V), ha⟩ ⟨(b : V), hb⟩ := by
  intro a b W
  induction W with
  | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons x y z hxy p ih =>
      intro ha
      have hyC : (y : V) ∈ C := hclosed _ ha _ y.2 hxy
      obtain ⟨hb, hr⟩ := ih hyC
      have hxy' : K.Adj x y := hxy
      exact ⟨hb, SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy')) hr⟩

private theorem reachIn_closed {K : SimpleGraph V} {S C : Set V}
    (hclosed : ∀ x ∈ C, ∀ y ∈ S, K.Adj x y → y ∈ C) {x y : V} (hx : x ∈ C)
    (h : ReachIn K S x y) : ReachIn K C x y := by
  obtain ⟨hxS, hyS, hr⟩ := h
  obtain ⟨hyC, hrC⟩ := reach_closed hclosed ⟨x, hxS⟩ ⟨y, hyS⟩ hr.some hx
  exact ⟨hx, hyC, hrC⟩

/-! ### Deleting the first end of a longest antipath -/

private theorem endpoint_deletion_anticonnected {G : SimpleGraph V} {T : Set V}
    (hT : AnticonnectedSet G T) {Q : List V} {u v : V}
    (hQ : LongestAntipathIn G T Q u v) (hk : 2 ≤ pathLength Q) :
    AnticonnectedSet G (T \ {u}) := by
  classical
  obtain ⟨hQp, hQT, hQmax⟩ := hQ
  have hnd : Q.Nodup := hQp.nodup
  have hpos : 0 < Q.length := path_length_pos hQp.isAntipathList.isPathList
  have hlen : 3 ≤ Q.length := by
    have := pathLength.eq_1 Q
    omega
  have hu0 : Q[0]'(by omega) = u := getElem_zero_of_head? hQp.head?_eq hpos
  have hmemT : ∀ (i : ℕ) (hi : i < Q.length), (Q[i]'hi) ∈ T := fun i hi =>
    hQT _ (List.getElem_mem hi)
  have hneu : ∀ (i : ℕ) (hi : i < Q.length), i ≠ 0 → (Q[i]'hi) ≠ u := by
    intro i hi hi0 he
    exact hi0 (hnd.getElem_inj_iff.mp (he.trans hu0.symm))
  set q1 : V := Q[1]'(by omega) with hq1def
  have hq1T : q1 ∈ T := hmemT 1 (by omega)
  have hq1u : q1 ≠ u := hneu 1 (by omega) (by omega)
  have hq1mem : q1 ∈ T \ {u} := ⟨hq1T, hq1u⟩
  -- reachability along `Q` from `q1` forwards, avoiding `u`
  have chain : ∀ (i : ℕ) (hi : i + 1 < Q.length),
      ReachIn Gᶜ (T \ {u}) q1 (Q[i + 1]'hi) := by
    intro i
    induction i with
    | zero => intro hi; exact reachIn_refl hq1mem
    | succ n ih =>
        intro hi
        have hn : n + 1 < Q.length := by omega
        refine reachIn_trans (ih hn) (reachIn_of_adj ?_ ?_ ?_)
        · exact ⟨hmemT _ hn, hneu _ hn (by omega)⟩
        · exact ⟨hmemT _ hi, hneu _ hi (by omega)⟩
        · exact path_adj_succ hQp.1 hi
  -- every vertex of `T` other than `u` reaches `q1` avoiding `u`
  have main : ∀ a ∈ T, a ≠ u → ReachIn Gᶜ (T \ {u}) a q1 := by
    intro a haT hau
    by_contra hcon
    have hreachT : ReachIn Gᶜ T a q1 := reachIn_of_preconnected hT haT hq1T
    rcases exists_exit' hau hq1u hreachT with h | ⟨w, hwT, hwu, hwadj, hwreach⟩
    · exact hcon h
    have hwmem : w ∈ T \ {u} := ⟨hwT, hwu⟩
    have hforbid : ∀ (i : ℕ) (hi : i < Q.length), i ≠ 0 → ¬ Gᶜ.Adj w (Q[i]'hi) := by
      intro i hi hi0 hadj
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      have hx : ReachIn Gᶜ (T \ {u}) w (Q[n + 1]'hi) :=
        reachIn_of_adj hwmem ⟨hmemT _ hi, hneu _ hi (by omega)⟩ hadj
      exact hcon (reachIn_trans hwreach (reachIn_trans hx (reachIn_symm (chain n hi))))
    have hwnotQ : w ∉ Q := by
      intro hmem
      obtain ⟨i, hi, hie⟩ : ∃ (i : ℕ) (hi : i < Q.length), Q[i]'hi = w := by
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, hie⟩
      by_cases hi0 : i = 0
      · subst hi0
        exact hwu (hie ▸ hu0)
      · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
        exact hcon (reachIn_trans hwreach (reachIn_symm (hie ▸ chain n hi)))
    have hother : ∀ x ∈ Q, x ≠ u → ¬ Gᶜ.Adj w x := by
      intro x hx hxu
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hx
      subst hie
      exact hforbid i hi (by
        intro h0
        subst h0
        exact hxu hu0)
    have hnew : IsPathFrom Gᶜ (w :: Q) w v :=
      isPathFrom_cons hQp hwadj hwnotQ hother
    have hnewT : ∀ x ∈ (w :: Q), x ∈ T := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hwT
      · exact hQT x h
    have hle := hQmax (w :: Q) w v hnew hnewT
    rw [pathLength_cons] at hle
    have := pathLength.eq_1 Q
    omega
  refine preconnected_of_reachIn ?_
  intro x hx y hy
  exact reachIn_trans (main x hx.1 hx.2) (reachIn_symm (main y hy.1 hy.2))

/-! ### Deleting both ends of a longest odd antipath -/

private theorem reverse_longest {G : SimpleGraph V} {T : Set V} {Q : List V}
    {u v : V} (hQ : LongestAntipathIn G T Q u v) :
    LongestAntipathIn G T Q.reverse v u := by
  obtain ⟨hQp, hQT, hQmax⟩ := hQ
  refine ⟨isAntipathFrom_reverse hQp, ?_, ?_⟩
  · intro x hx
    exact hQT x (List.mem_reverse.mp hx)
  · intro R c d hR hRT
    rw [pathLength_reverse]
    exact hQmax R c d hR hRT

/-- A vertex `a` separated from `q1` in `T \ {u, v}` reaches a `Gᶜ`-neighbour of `u` inside its
component of `T \ {u, v}`, provided `T \ {v}` is anticonnected. -/
private theorem exists_antipath_exit_nbr {G : SimpleGraph V} {T : Set V} {u v a q1 : V}
    (hTv : AnticonnectedSet G (T \ {v}))
    (haW : a ∈ T \ {u, v}) (hq1W : q1 ∈ T \ {u, v})
    (hane : ¬ ReachIn Gᶜ (T \ {u, v}) a q1) :
    ∃ f, (f ∈ T \ {u, v} ∧ ReachIn Gᶜ (T \ {u, v}) f a) ∧ Gᶜ.Adj u f := by
  have hWeq : (T \ {v}) \ {u} = T \ {u, v} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have haTv : a ∈ T \ {v} := ⟨haW.1, fun h => haW.2 (Or.inr h)⟩
  have hq1Tv : q1 ∈ T \ {v} := ⟨hq1W.1, fun h => hq1W.2 (Or.inr h)⟩
  have hreach : ReachIn Gᶜ (T \ {v}) a q1 := reachIn_of_preconnected hTv haTv hq1Tv
  rcases exists_exit' (u := u) (fun h => haW.2 (Or.inl h)) (fun h => hq1W.2 (Or.inl h)) hreach
      with h | ⟨w, _, _, hwadj, hwreach⟩
  · rw [hWeq] at h; exact absurd h hane
  · rw [hWeq] at hwreach
    have hwreach' := hwreach
    obtain ⟨_, hwW, _⟩ := hwreach'
    exact ⟨w, ⟨hwW, reachIn_symm hwreach⟩, hwadj.symm⟩

/-- A second `Gᶜ`-path between the ends of a longest odd antipath `Q`, with interior in a
component `C` of `T \ {u, v}` disjoint from `interior Q`, yields a contradiction in a Berge
graph. -/
private theorem false_of_second_antipath_interior {G : SimpleGraph V} (hG : IsBerge G)
    {T C : Set V} {Q : List V} {u v : V}
    (hQ : LongestAntipathIn G T Q u v) (hodd : Odd (pathLength Q)) (hk3 : 3 ≤ pathLength Q)
    (hCW : C ⊆ T \ {u, v}) (hCconn : ConnectedSet Gᶜ C)
    (hCclosed : ∀ x ∈ C, ∀ y ∈ T \ {u, v}, Gᶜ.Adj x y → y ∈ C)
    (hintMemW : ∀ x ∈ interior Q, x ∈ T \ {u, v})
    (hintQnotC : ∀ x ∈ interior Q, x ∉ C)
    (hu_nbr : ∃ f ∈ C, Gᶜ.Adj u f) (hv_nbr : ∃ f ∈ C, Gᶜ.Adj v f) : False := by
  obtain ⟨hQp, hQT, hQmax⟩ := hQ
  have hpos : 0 < Q.length := path_length_pos hQp.isAntipathList.isPathList
  have hQlen : Q.length = pathLength Q + 1 :=
    length_eq_pathLength_add_one hQp.isAntipathList.isPathList
  have hu0 : Q[0]'(by omega) = u := getElem_zero_of_head? hQp.head?_eq hpos
  have hvl : Q[Q.length - 1]'(by omega) = v := getElem_last_of_getLast? hQp.getLast?_eq hpos
  have huv : u ≠ v := isPathFrom_ends_ne hQp (by omega)
  have huvnadj : ¬ Gᶜ.Adj u v := by
    have := path_ends_not_adj hQp.isAntipathList.isPathList (by omega)
    rwa [hu0, hvl] at this
  obtain ⟨R, hR, hRint⟩ := exists_path_interior_in (G := Gᶜ) hCconn hu_nbr hv_nbr
  have hR3 : 3 ≤ R.length := three_le_length_of_not_adj hR huv huvnadj
  have hdisj : ∀ x ∈ interior Q, x ∉ interior R := fun x hx hxR => hintQnotC x hx (hRint x hxR)
  have hanti : ∀ x ∈ interior Q, ∀ y ∈ interior R, ¬ Gᶜ.Adj x y := fun x hx y hy hadj =>
    hintQnotC x hx (hCclosed y (hRint y hy) x (hintMemW x hx) hadj.symm)
  obtain ⟨hhole, hholelen⟩ :=
    odd_hole_of_two_paths (G := Gᶜ) hQp hR (by omega) hR3 hdisj hanti
  set c : List V := Q ++ (interior R).reverse
  have hclen : c.length = pathLength Q + pathLength R := hholelen
  have hRge : 2 ≤ pathLength R := by simp only [pathLength]; omega
  have hcT : ∀ x ∈ c, x ∈ T := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hQT x h
    · exact (hCW (hRint x (List.mem_reverse.mp h))).1
  rcases Nat.even_or_odd (pathLength Q + pathLength R) with hev | hoddsum
  · have hRodd : Odd (pathLength R) := by
      rcases hodd with ⟨t, ht⟩
      rcases Nat.even_or_odd (pathLength R) with ⟨t2, ht2⟩ | h
      · obtain ⟨t3, ht3⟩ := hev; omega
      · exact h
    have hR3' : 3 ≤ pathLength R := by obtain ⟨t, ht⟩ := hRodd; omega
    have htail := isPathFrom_tail_of_isHoleList hhole (by omega)
    have htaillen := pathLength_tail c
    have hle := hQmax c.tail _ _ htail (fun x hx => hcT x (List.mem_of_mem_tail hx))
    omega
  · refine (Nat.not_even_iff_odd.mpr ?_) (hG.even_of_isHoleList_compl hhole)
    rw [hholelen]
    exact hoddsum

private theorem both_ends_deletion_anticonnected {G : SimpleGraph V}
    (hG : IsBerge G) {T : Set V} (hT : AnticonnectedSet G T) {Q : List V} {u v : V}
    (hQ : LongestAntipathIn G T Q u v) (hodd : Odd (pathLength Q))
    (hk3 : 3 ≤ pathLength Q) :
    AnticonnectedSet G (T \ {u, v}) := by
  classical
  have hQ' := hQ
  obtain ⟨hQp, hQT, _⟩ := hQ
  have hnd : Q.Nodup := hQp.nodup
  have hpos : 0 < Q.length := path_length_pos hQp.isAntipathList.isPathList
  have hQlen : Q.length = pathLength Q + 1 :=
    length_eq_pathLength_add_one hQp.isAntipathList.isPathList
  have hu0 : Q[0]'(by omega) = u := getElem_zero_of_head? hQp.head?_eq hpos
  have hvl : Q[Q.length - 1]'(by omega) = v := getElem_last_of_getLast? hQp.getLast?_eq hpos
  have hmemT : ∀ (i : ℕ) (hi : i < Q.length), (Q[i]'hi) ∈ T := fun i hi =>
    hQT _ (List.getElem_mem hi)
  have hneu : ∀ (i : ℕ) (hi : i < Q.length), i ≠ 0 → (Q[i]'hi) ≠ u := fun i hi hi0 he =>
    hi0 (hnd.getElem_inj_iff.mp (he.trans hu0.symm))
  have hnev : ∀ (i : ℕ) (hi : i < Q.length), i ≠ Q.length - 1 → (Q[i]'hi) ≠ v :=
    fun i hi hi0 he => hi0 (hnd.getElem_inj_iff.mp (he.trans hvl.symm))
  set W : Set V := T \ {u, v} with hWdef
  have hintW : ∀ (i : ℕ) (hi : i < Q.length), 1 ≤ i → i + 1 < Q.length →
      (Q[i]'hi) ∈ W := by
    intro i hi h1 h2
    exact ⟨hmemT i hi, by
      rintro (h | h)
      · exact hneu i hi (by omega) h
      · exact hnev i hi (by omega) h⟩
  set q1 : V := Q[1]'(by omega)
  have hq1W : q1 ∈ W := hintW 1 (by omega) le_rfl (by omega)
  have chainW : ∀ (n : ℕ) (hn : n + 1 + 1 < Q.length),
      ReachIn Gᶜ W q1 (Q[n + 1]'(by omega)) := by
    intro n
    induction n with
    | zero => intro _; exact reachIn_refl hq1W
    | succ m ih =>
        intro hn
        refine reachIn_trans (ih (by omega)) (reachIn_of_adj ?_ ?_ ?_)
        · exact hintW (m + 1) (by omega) (by omega) (by omega)
        · exact hintW (m + 2) (by omega) (by omega) (by omega)
        · exact path_adj_succ hQp.isAntipathList.isPathList (by omega)
  have hintReach : ∀ x ∈ interior Q, ReachIn Gᶜ W q1 x := by
    intro x hx
    obtain ⟨n, hn, h1, h2, he⟩ := exists_getElem_of_mem_interior hQp.isAntipathList.isPathList hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := chainW m (by omega)
    rwa [he] at this
  have hintMemW : ∀ x ∈ interior Q, x ∈ W := by
    intro x hx
    obtain ⟨n, hn, h1, h2, he⟩ := exists_getElem_of_mem_interior hQp.isAntipathList.isPathList hx
    exact he ▸ hintW n hn h1 (by omega)
  have hTu : AnticonnectedSet G (T \ {u}) := endpoint_deletion_anticonnected hT hQ' (by omega)
  have hTv : AnticonnectedSet G (T \ {v}) :=
    endpoint_deletion_anticonnected hT (reverse_longest hQ')
      (by rw [pathLength_reverse]; omega)
  by_contra hcon
  have hex : ∃ a ∈ W, ¬ ReachIn Gᶜ W a q1 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hcon (preconnected_of_reachIn (fun x hx y hy =>
      reachIn_trans (hall x hx) (reachIn_symm (hall y hy))))
  obtain ⟨a, haW, hane⟩ := hex
  set C : Set V := {x | x ∈ W ∧ ReachIn Gᶜ W x a}
  have hCW : C ⊆ W := fun _ hx => hx.1
  have hCclosed : ∀ x ∈ C, ∀ y ∈ W, Gᶜ.Adj x y → y ∈ C := fun _ hx _ hy hadj =>
    ⟨hy, reachIn_trans (reachIn_of_adj hy hx.1 hadj.symm) hx.2⟩
  have hCconn : ConnectedSet Gᶜ C := preconnected_of_reachIn fun _ hx _ hy =>
    reachIn_closed hCclosed hx (reachIn_trans hx.2 (reachIn_symm hy.2))
  have hintQnotC : ∀ x ∈ interior Q, x ∉ C := fun x hx hxC =>
    hane (reachIn_symm (reachIn_trans (hintReach x hx) hxC.2))
  have hu_nbr : ∃ f ∈ C, Gᶜ.Adj u f :=
    exists_antipath_exit_nbr hTv haW hq1W hane
  have hv_nbr : ∃ f ∈ C, Gᶜ.Adj v f := by
    have hcomm : T \ {v, u} = T \ {u, v} := by rw [Set.pair_comm]
    have haW' : a ∈ T \ {v, u} := by rwa [hcomm]
    have hq1W' : q1 ∈ T \ {v, u} := by rwa [hcomm]
    obtain ⟨f, ⟨hfW, hfReach⟩, hfAdj⟩ :=
      exists_antipath_exit_nbr (u := v) (v := u) hTu haW' hq1W' (by rwa [hcomm])
    rw [hcomm] at hfW hfReach
    exact ⟨f, ⟨hfW, hfReach⟩, hfAdj⟩
  exact false_of_second_antipath_interior hG hQ' hodd hk3 hCW hCconn hCclosed
    hintMemW hintQnotC hu_nbr hv_nbr

/-! ### The positional complete-edge index set -/

/-- The set `I(G,S,P)` of indices `i` such that the edge `P[i]P[i+1]` is `S`-complete. -/
private def edgeCompleteIndices (G : SimpleGraph V) (S : Set V) (P : List V) : Set ℕ :=
  {i | i + 1 < P.length ∧ ∃ a b : V, P[i]? = some a ∧ P[i + 1]? = some b ∧
    EdgeComplete G S a b}

private theorem edgeCompleteIndices_lt {G : SimpleGraph V} {S : Set V} {P : List V} {i : ℕ}
    (h : i ∈ edgeCompleteIndices G S P) : i + 1 < P.length := h.1

private theorem mem_edgeCompleteIndices_iff {G : SimpleGraph V} {S : Set V} {P : List V} {i : ℕ}
    (hP : IsPathList G P) (hi : i + 1 < P.length) :
    i ∈ edgeCompleteIndices G S P ↔
      (VertexComplete G (P[i]'(by omega)) S ∧ VertexComplete G (P[i + 1]'hi) S) := by
  constructor
  · rintro ⟨-, a, b, ha, hb, _, h1, h2⟩
    rw [List.getElem?_eq_getElem (by omega)] at ha
    rw [List.getElem?_eq_getElem hi] at hb
    cases Option.some.inj ha
    cases Option.some.inj hb
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hi, _, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi,
      path_adj_succ hP hi, h1, h2⟩

private theorem edgeCompleteIndices_mono {G : SimpleGraph V} {S S' : Set V} {P : List V}
    (h : S ⊆ S') : edgeCompleteIndices G S' P ⊆ edgeCompleteIndices G S P := by
  rintro i ⟨hi, a, b, ha, hb, hadj, h1, h2⟩
  exact ⟨hi, a, b, ha, hb, hadj, fun x hx => h1 x (h hx), fun x hx => h2 x (h hx)⟩

private theorem edgeCompleteIndices_finite {G : SimpleGraph V} {S : Set V} {P : List V} :
    (edgeCompleteIndices G S P).Finite :=
  Set.Finite.subset (Set.finite_Iio P.length) (fun i hi => by
    have := edgeCompleteIndices_lt hi; simp only [Set.mem_Iio]; omega)

/-! ### Four ambient-complement cycles -/

section Cycles

variable {G : SimpleGraph V} {T : Set V} {Q : List V} {u v : V}

private theorem ends_mem (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T) :
    u ∈ T ∧ v ∈ T := by
  obtain ⟨hu, hv⟩ := isPathFrom_ends_mem hQp
  exact ⟨hQT u hu, hQT v hv⟩

private theorem interior_mem (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    {x : V} (hx : x ∈ interior Q) : x ∈ T ∧ x ≠ u ∧ x ≠ v := by
  obtain ⟨h1, h2, h3⟩ := (mem_interior_iff_of_pathFrom hQp).mp hx
  exact ⟨hQT x h1, h2, h3⟩

/-- The cycle `a-u-q₁-⋯-q_{k-1}-v-b-a` of the ambient complement, of length `k+3`. -/
private theorem hole_aQb {a b : V}
    (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T) (hk : 1 ≤ pathLength Q)
    (haT : a ∉ T) (hbT : b ∉ T)
    (hau : ¬ G.Adj a u) (hbv : ¬ G.Adj b v)
    (haC : ∀ t ∈ T, t ≠ u → G.Adj a t) (hbC : ∀ t ∈ T, t ≠ v → G.Adj b t)
    (hab : ¬ G.Adj a b) (hne : a ≠ b) :
    IsHoleList Gᶜ (b :: a :: Q) ∧ holeLength (b :: a :: Q) = pathLength Q + 3 := by
  obtain ⟨huT, hvT⟩ := ends_mem hQp hQT
  have huv : u ≠ v := isPathFrom_ends_ne hQp hk
  have hanu : a ≠ u := fun h => haT (h ▸ huT)
  have hbnv : b ≠ v := fun h => hbT (h ▸ hvT)
  have hQlen : Q.length = pathLength Q + 1 :=
    length_eq_pathLength_add_one hQp.1
  refine ⟨isHoleList_of_path_add_two_vertices hQp hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · exact ⟨hanu, hau⟩
  · exact ⟨hbnv, hbv⟩
  · exact ⟨hne, hab⟩
  · exact fun h => haT (hQT a h)
  · exact fun h => hbT (hQT b h)
  · intro hcon
    exact hcon.2 (haC v hvT huv.symm)
  · intro hcon
    exact hcon.2 (hbC u huT huv)
  · intro x hx hcon
    obtain ⟨hxT, hxu, hxv⟩ := interior_mem hQp hQT hx
    exact hcon.2 (haC x hxT hxu)
  · intro x hx hcon
    obtain ⟨hxT, hxu, hxv⟩ := interior_mem hQp hQT hx
    exact hcon.2 (hbC x hxT hxv)
  · simp only [holeLength, List.length_cons]
    omega

/-- The antipath `a-u-q₁-⋯-q_{k-1}-v-b`, of length `k+2`. -/
private theorem path_aQb {a b : V}
    (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T) (hk : 1 ≤ pathLength Q)
    (haT : a ∉ T) (hbT : b ∉ T)
    (hau : ¬ G.Adj a u) (hbv : ¬ G.Adj b v)
    (haC : ∀ t ∈ T, t ≠ u → G.Adj a t) (hbC : ∀ t ∈ T, t ≠ v → G.Adj b t)
    (hab : G.Adj a b) :
    IsAntipathFrom G (a :: (Q ++ [b])) a b ∧
      interior (a :: (Q ++ [b])) = Q ∧
      pathLength (a :: (Q ++ [b])) = pathLength Q + 2 := by
  obtain ⟨huT, hvT⟩ := ends_mem hQp hQT
  have huv : u ≠ v := isPathFrom_ends_ne hQp hk
  have hanu : a ≠ u := fun h => haT (h ▸ huT)
  have hbnv : b ≠ v := fun h => hbT (h ▸ hvT)
  have hQlen : Q.length = pathLength Q + 1 :=
    length_eq_pathLength_add_one hQp.1
  have hmain : IsPathFrom Gᶜ (a :: (Q ++ [b])) a b := by
    refine isPathFrom_cons_concat hQp ⟨hanu, hau⟩ ⟨hbnv, hbv⟩ ?_ hab.ne
      (fun h => haT (hQT a h)) (fun h => hbT (hQT b h)) ?_ ?_
    · intro hcon
      exact hcon.2 hab
    · intro x hx hxu hcon
      exact hcon.2 (haC x (hQT x hx) hxu)
    · intro x hx hxv hcon
      exact hcon.2 (hbC x (hQT x hx) hxv)
  refine ⟨hmain, ?_, ?_⟩
  · simp [interior]
  · simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
    omega

/-- The cycle `w-u-q₁-⋯-q_{k-1}-v-w`, of length `k+2`. -/
private theorem hole_wQ {w : V}
    (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T) (hk : 2 ≤ pathLength Q)
    (hwT : w ∉ T) (hwu : ¬ G.Adj w u) (hwv : ¬ G.Adj w v)
    (hwC : ∀ t ∈ T, t ≠ u → t ≠ v → G.Adj w t) :
    IsHoleList Gᶜ (w :: Q) ∧ holeLength (w :: Q) = pathLength Q + 2 := by
  obtain ⟨huT, hvT⟩ := ends_mem hQp hQT
  have hQlen : Q.length = pathLength Q + 1 :=
    length_eq_pathLength_add_one hQp.1
  refine ⟨isHoleList_of_path_add_vertex hQp hk ?_ ?_ ?_ ?_, ?_⟩
  · exact ⟨fun h => hwT (h ▸ huT), hwu⟩
  · exact ⟨fun h => hwT (h ▸ hvT), hwv⟩
  · exact fun h => hwT (hQT w h)
  · intro x hx hcon
    obtain ⟨hxT, hxu, hxv⟩ := interior_mem hQp hQT hx
    exact hcon.2 (hwC x hxT hxu hxv)
  · simp only [holeLength, List.length_cons]
    omega

/-- The cycle `w-a-u-q₁-⋯-q_{k-1}-v-b-w`, of length `k+4`. -/
private theorem hole_w_aQb {a b w : V}
    (hpath : IsAntipathFrom G (a :: (Q ++ [b])) a b)
    (hint : interior (a :: (Q ++ [b])) = Q)
    (hplen : pathLength (a :: (Q ++ [b])) = pathLength Q + 2)
    (hk : 0 < pathLength Q) (hQT : ∀ x ∈ Q, x ∈ T)
    (hwa : ¬ G.Adj w a) (hwb : ¬ G.Adj w b) (hwnea : w ≠ a) (hwneb : w ≠ b)
    (hwQ : w ∉ Q) (hwC : VertexComplete G w T) :
    IsHoleList Gᶜ (w :: (a :: (Q ++ [b]))) ∧
      holeLength (w :: (a :: (Q ++ [b]))) = pathLength Q + 4 := by
  have hQlen : Q.length = pathLength Q + 1 := by
    have := length_eq_pathLength_add_one hpath.1
    simp only [List.length_cons, List.length_append, List.length_nil] at this
    omega
  refine ⟨isHoleList_of_path_add_vertex hpath (by omega) ?_ ?_ ?_ ?_, ?_⟩
  · exact ⟨hwnea, hwa⟩
  · exact ⟨hwneb, hwb⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · exact hwnea h
    · rcases List.mem_append.mp h with h' | h'
      · exact hwQ h'
      · exact hwneb (List.mem_singleton.mp h')
  · intro x hx hcon
    rw [hint] at hx
    exact hcon.2 (hwC x (hQT x hx))
  · simp only [holeLength, List.length_cons, List.length_append, List.length_nil]
    omega

/-- The cycle `w-a-u-q₁-⋯-q_{k-1}-v-b-z-w`, of length `k+5`. -/
private theorem hole_two_aQb {a b w z : V}
    (hpath : IsAntipathFrom G (a :: (Q ++ [b])) a b)
    (hint : interior (a :: (Q ++ [b])) = Q)
    (hk : 0 < pathLength Q) (hQT : ∀ x ∈ Q, x ∈ T)
    (hwa : ¬ G.Adj w a) (hwnea : w ≠ a)
    (hzb : ¬ G.Adj z b) (hzneb : z ≠ b)
    (hwz : ¬ G.Adj w z) (hwnez : w ≠ z)
    (hwb : G.Adj w b) (hza : G.Adj z a)
    (hwQ : w ∉ Q) (hzQ : z ∉ Q)
    (hwC : VertexComplete G w T) (hzC : VertexComplete G z T) :
    IsHoleList Gᶜ (z :: w :: (a :: (Q ++ [b]))) ∧
      holeLength (z :: w :: (a :: (Q ++ [b]))) = pathLength Q + 5 := by
  have hQlen : Q.length = pathLength Q + 1 := by
    simp only [pathLength] at hk ⊢; omega
  have hcount : (a :: (Q ++ [b])).length = Q.length + 2 := by simp
  have hplen1 : 1 ≤ pathLength (a :: (Q ++ [b])) := by
    simp only [pathLength, hcount]; omega
  refine ⟨isHoleList_of_path_add_two_vertices hpath hplen1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · exact ⟨hwnea, hwa⟩
  · exact ⟨hzneb, hzb⟩
  · exact ⟨hwnez, hwz⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · exact hwnea h
    · rcases List.mem_append.mp h with h' | h'
      · exact hwQ h'
      · exact hwb.ne (List.mem_singleton.mp h')
  · intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · exact hza.ne h
    · rcases List.mem_append.mp h with h' | h'
      · exact hzQ h'
      · exact hzneb (List.mem_singleton.mp h')
  · intro hcon; exact hcon.2 hwb
  · intro hcon; exact hcon.2 hza
  · intro x hx hcon
    rw [hint] at hx
    exact hcon.2 (hwC x (hQT x hx))
  · intro x hx hcon
    rw [hint] at hx
    exact hcon.2 (hzC x (hQT x hx))
  · simp only [holeLength, List.length_cons, List.length_append, List.length_nil]
    omega

end Cycles

/-! ### Completeness bookkeeping -/

private theorem complete_of_adj {G : SimpleGraph V} {T : Set V} {w t : V}
    (hcomp : VertexComplete G w (T \ {t})) (hadj : G.Adj w t) : VertexComplete G w T := by
  intro x hx
  by_cases hxt : x = t
  · exact hxt ▸ hadj
  · exact hcomp x ⟨hx, hxt⟩

private theorem misses_of_not_complete {G : SimpleGraph V} {T : Set V} {w t : V}
    (hcomp : VertexComplete G w (T \ {t})) (hnot : ¬ VertexComplete G w T) : ¬ G.Adj w t :=
  fun h => hnot (complete_of_adj hcomp h)

private theorem complete_sdiff {G : SimpleGraph V} {T : Set V} {w t : V}
    (hcomp : VertexComplete G w (T \ {t})) : ∀ x ∈ T, x ≠ t → G.Adj w x :=
  fun x hx hxt => hcomp x ⟨hx, hxt⟩

private theorem complete_pair_sdiff {G : SimpleGraph V} {T : Set V} {w t₁ t₂ : V}
    (hcomp : VertexComplete G w (T \ {t₁, t₂})) :
    ∀ x ∈ T, x ≠ t₁ → x ≠ t₂ → G.Adj w x :=
  fun x hx h1 h2 => hcomp x ⟨hx, by simp [h1, h2]⟩

private theorem complete_of_pair {G : SimpleGraph V} {T : Set V} {w t₁ t₂ : V}
    (hcomp : VertexComplete G w (T \ {t₁, t₂})) (h : G.Adj w t₂) :
    ∀ x ∈ T, x ≠ t₁ → G.Adj w x := by
  intro x hx hx1
  by_cases hx2 : x = t₂
  · exact hx2 ▸ h
  · exact hcomp x ⟨hx, by simp [hx1, hx2]⟩

private theorem complete_of_pair' {G : SimpleGraph V} {T : Set V} {w t₁ t₂ : V}
    (hcomp : VertexComplete G w (T \ {t₁, t₂})) (h : G.Adj w t₁) :
    ∀ x ∈ T, x ≠ t₂ → G.Adj w x := by
  intro x hx hx2
  by_cases hx1 : x = t₁
  · exact hx1 ▸ h
  · exact hcomp x ⟨hx, by simp [hx1, hx2]⟩

private theorem vc_sdiff_of {G : SimpleGraph V} {T : Set V} {w t : V}
    (h : ∀ x ∈ T, x ≠ t → G.Adj w x) : VertexComplete G w (T \ {t}) :=
  fun x hx => h x hx.1 hx.2

/-- A vertex off `T` complete to `T \ {u, v}` cannot miss both ends of an odd antipath in `T`. -/
private theorem false_of_odd_antipath_missing_ends {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    {Q : List V} {u v : V}
    (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk2 : 2 ≤ pathLength Q) (hkodd : Odd (pathLength Q))
    {w : V} (hwT : w ∉ T) (hwS : VertexComplete G w (T \ {u, v}))
    (hwu : ¬ G.Adj w u) (hwv : ¬ G.Adj w v) : False := by
  obtain ⟨hhole, hlen⟩ :=
    hole_wQ hQp hQT hk2 hwT hwu hwv (complete_pair_sdiff hwS)
  have heven := hG.even_of_isHoleList_compl hhole
  rw [hlen] at heven
  obtain ⟨t1, ht1⟩ := hkodd
  obtain ⟨t2, ht2⟩ := heven
  omega

/-! ### The longest antipath has odd length -/

/-- A nonadjacent pair outside `T` missing opposite ends of an even antipath `Q` in `T` while
seeing the rest of `T` contradicts `IsBerge G`. -/
private theorem false_of_even_antipath_pair {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    {Q : List V} {u v a b : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk2 : 2 ≤ pathLength Q) (hkeven : Even (pathLength Q))
    (haT : a ∉ T) (hbT : b ∉ T) (hau : ¬ G.Adj a u) (hbv : ¬ G.Adj b v)
    (haC : ∀ t ∈ T, t ≠ u → G.Adj a t) (hbC : ∀ t ∈ T, t ≠ v → G.Adj b t)
    (hab : ¬ G.Adj a b) (hne : a ≠ b) : False := by
  obtain ⟨hhole, hlen⟩ := hole_aQb hQp hQT (by omega) haT hbT hau hbv haC hbC hab hne
  have heven := hG.even_of_isHoleList_compl hhole
  rw [hlen] at heven
  obtain ⟨t1, ht1⟩ := hkeven
  obtain ⟨t2, ht2⟩ := heven
  omega

/-- A length-three path whose interior vertices form `(T \ {u})`-complete and `(T \ {v})`-complete
edges cannot coexist with an even antipath `Q` in `T` in a Berge graph. -/
private theorem false_of_even_antipath_len4 {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hlen4 : P.length = 4)
    {Q : List V} {u v : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk2 : 2 ≤ pathLength Q) (hkeven : Even (pathLength Q))
    (hca1 : VertexComplete G (P[1]'(by omega)) (T \ {u}))
    (hcb0 : VertexComplete G (P[2]'(by omega)) (T \ {v}))
    (hmissA1 : ¬ G.Adj (P[1]'(by omega)) u) (hmissB0 : ¬ G.Adj (P[2]'(by omega)) v) : False := by
  have hPnot : ∀ (l : ℕ) (hl : l < P.length), (P[l]'hl) ∉ T := fun _ hl =>
    hPT _ (List.getElem_mem hl)
  have hgap : ∀ (l l' : ℕ) (hl : l < P.length) (hl' : l' < P.length),
      l + 1 ≠ l' → l' + 1 ≠ l → ¬ G.Adj (P[l]'hl) (P[l']'hl') := fun _ _ hl hl' h1 h2 =>
    path_not_adj_of_gap hP.isPathList hl hl' h1 h2
  have hPne : ∀ (l l' : ℕ) (hl : l < P.length) (hl' : l' < P.length), l ≠ l' →
      (P[l]'hl) ≠ (P[l']'hl') := fun _ _ hl hl' h =>
    path_ne_of_ne_index hP.isPathList hl hl' h
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hs3 : (P[3]'(by omega)) = s := by
    have := getElem_last_of_getLast? hP.getLast?_eq (by omega)
    rw [← this]; congr 1; omega
  have hQrev : IsAntipathFrom G Q.reverse v u := isAntipathFrom_reverse hQp
  have hQrevT : ∀ x ∈ Q.reverse, x ∈ T := fun x hx => hQT x (List.mem_reverse.mp hx)
  have hrevlen : pathLength Q.reverse = pathLength Q := pathLength_reverse Q
  have hadj21 : G.Adj (P[2]'(by omega)) (P[1]'(by omega)) :=
    (path_adj_succ hP.isPathList (by omega)).symm
  obtain ⟨hpath, hint, _⟩ :=
    path_aQb hQrev hQrevT (by omega) (hPnot 2 (by omega)) (hPnot 1 (by omega)) hmissB0 hmissA1
      (complete_sdiff hcb0) (complete_sdiff hca1) hadj21
  obtain ⟨hhole, hlen⟩ :=
    hole_two_aQb (T := T) hpath hint (by omega) hQrevT
      (hgap 0 2 (by omega) (by omega) (by omega) (by omega))
      (hPne 0 2 (by omega) (by omega) (by omega))
      (hgap 3 1 (by omega) (by omega) (by omega) (by omega))
      (hPne 3 1 (by omega) (by omega) (by omega))
      (hgap 0 3 (by omega) (by omega) (by omega) (by omega))
      (hPne 0 3 (by omega) (by omega) (by omega))
      (path_adj_succ hP.isPathList (by omega))
      ((path_adj_succ hP.isPathList (by omega)).symm)
      (fun h => hPnot 0 (by omega) (hQrevT _ h))
      (fun h => hPnot 3 (by omega) (hQrevT _ h))
      (by rw [hr0]; exact hr) (by rw [hs3]; exact hs)
  have heven := hG.even_of_isHoleList_compl hhole
  rw [hlen, hrevlen] at heven
  obtain ⟨t1, ht1⟩ := hkeven
  obtain ⟨t2, ht2⟩ := heven
  omega

/-- An even antipath `Q` in `T` cannot sit opposite separated `(T \ {u})`- and `(T \ {v})`-complete
edges along `P`. -/
private theorem false_of_even_antipath_separated_edges {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V}
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoInt : ∀ z ∈ interior P, ¬ VertexComplete G z T)
    {Q : List V} {u v : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk2 : 2 ≤ pathLength Q) (hkeven : Even (pathLength Q))
    {i j : ℕ} (hiA : i ∈ edgeCompleteIndices G (T \ {u}) P) (hjB : j ∈ edgeCompleteIndices G (T \
        {v}) P)
    (horder : i + 1 < j) : False := by
  have hilt : i + 1 < P.length := edgeCompleteIndices_lt hiA
  have hjlt : j + 1 < P.length := edgeCompleteIndices_lt hjB
  obtain ⟨hca0, hca1⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hilt).mp hiA
  obtain ⟨hcb0, hcb1⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hjlt).mp hjB
  have hb0 : i < P.length := by omega
  have hb2 : j < P.length := by omega
  have hPnot : ∀ (l : ℕ) (hl : l < P.length), (P[l]'hl) ∉ T := fun _ hl =>
    hPT _ (List.getElem_mem hl)
  have hPint : ∀ (l : ℕ) (hl : l < P.length), 1 ≤ l → l + 2 ≤ P.length →
      ¬ VertexComplete G (P[l]'hl) T := fun _ hl h1 h2 =>
    hnoInt _ (getElem_mem_interior hP.isPathList hl h1 h2)
  have hgap : ∀ (l l' : ℕ) (hl : l < P.length) (hl' : l' < P.length),
      l + 1 ≠ l' → l' + 1 ≠ l → ¬ G.Adj (P[l]'hl) (P[l']'hl') := fun _ _ hl hl' h1 h2 =>
    path_not_adj_of_gap hP.isPathList hl hl' h1 h2
  have hPne : ∀ (l l' : ℕ) (hl : l < P.length) (hl' : l' < P.length), l ≠ l' →
      (P[l]'hl) ≠ (P[l']'hl') := fun _ _ hl hl' h =>
    path_ne_of_ne_index hP.isPathList hl hl' h
  have hmissA1 : ¬ G.Adj (P[i + 1]'hilt) u :=
    misses_of_not_complete hca1 (hPint (i + 1) hilt (by omega) (by omega))
  have hmissB0 : ¬ G.Adj (P[j]'hb2) v :=
    misses_of_not_complete hcb0 (hPint j hb2 (by omega) (by omega))
  by_cases hadj : G.Adj (P[i + 1]'hilt) (P[j]'hb2)
  · have hji : j = i + 2 := by
      have := (hP.isPathList.adj_iff hilt hb2).mp hadj
      omega
    subst hji
    have hi0 : i = 0 := by
      by_contra hi0
      have hmissA0 : ¬ G.Adj (P[i]'hb0) u :=
        misses_of_not_complete hca0 (hPint i hb0 (by omega) (by omega))
      exact false_of_even_antipath_pair hG hQp hQT hk2 hkeven (hPnot _ hb0) (hPnot _ hb2)
        hmissA0 hmissB0 (complete_sdiff hca0) (complete_sdiff hcb0)
        (hgap i (i + 2) hb0 hb2 (by omega) (by omega)) (hPne i (i + 2) hb0 hb2 (by omega))
    subst hi0
    have hjm : (2 : ℕ) + 1 + 1 = P.length := by
      by_contra hjm
      have hmissB1 : ¬ G.Adj (P[2 + 1]'hjlt) v :=
        misses_of_not_complete hcb1 (hPint (2 + 1) hjlt (by omega) (by omega))
      exact false_of_even_antipath_pair hG hQp hQT hk2 hkeven (hPnot _ hilt) (hPnot _ hjlt)
        hmissA1 hmissB1 (complete_sdiff hca1) (complete_sdiff hcb1)
        (hgap (0 + 1) (2 + 1) hilt hjlt (by omega) (by omega))
        (hPne (0 + 1) (2 + 1) hilt hjlt (by omega))
    exact false_of_even_antipath_len4 hG hP hPT hr hs (by omega) hQp hQT hk2 hkeven
      hca1 hcb0 hmissA1 hmissB0
  · exact false_of_even_antipath_pair hG hQp hQT hk2 hkeven (hPnot _ hilt) (hPnot _ hb2)
      hmissA1 hmissB0 (complete_sdiff hca1) (complete_sdiff hcb0) hadj
      (hPne (i + 1) j hilt hb2 (by omega))

/-! ### The third edge, its location, and the antipath -/

/-- A `T \ {u, v}`-complete edge `P[l]P[l+1]` whose ends miss `u` and `v` respectively must lie
at `l = 1` in a path of length four. -/
private theorem third_edge_position {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    {Q : List V} {u v : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk3 : 3 ≤ pathLength Q) (hkodd : Odd (pathLength Q))
    {l : ℕ} (hllt : l + 1 < P.length)
    (hmissU : ¬ G.Adj (P[l]'(by omega)) u) (hmissV : ¬ G.Adj (P[l + 1]'hllt) v)
    (hcompA : ∀ t ∈ T, t ≠ u → G.Adj (P[l]'(by omega)) t)
    (hcompB : ∀ t ∈ T, t ≠ v → G.Adj (P[l + 1]'hllt) t) :
    l = 1 ∧ P.length = 4 := by
  have hbl : l < P.length := by omega
  have huT : u ∈ T := (ends_mem hQp hQT).1
  have hvT : v ∈ T := (ends_mem hQp hQT).2
  have hPnot : ∀ (n : ℕ) (hn : n < P.length), (P[n]'hn) ∉ T := fun _ hn =>
    hPT _ (List.getElem_mem hn)
  have hgap : ∀ (n n' : ℕ) (hn : n < P.length) (hn' : n' < P.length),
      n + 1 ≠ n' → n' + 1 ≠ n → ¬ G.Adj (P[n]'hn) (P[n']'hn') := fun _ _ hn hn' h1 h2 =>
    path_not_adj_of_gap hP.isPathList hn hn' h1 h2
  have hPne : ∀ (n n' : ℕ) (hn : n < P.length) (hn' : n' < P.length), n ≠ n' →
      (P[n]'hn) ≠ (P[n']'hn') := fun _ _ hn hn' h =>
    path_ne_of_ne_index hP.isPathList hn hn' h
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hsl : (P[P.length - 1]'(by omega)) = s := getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have hadjAB : G.Adj (P[l]'hbl) (P[l + 1]'hllt) := path_adj_succ hP.isPathList hllt
  have hl1 : l = 1 := by
    by_contra hl1
    rcases Nat.lt_or_ge l 1 with hlt | hge
    · have : l = 0 := by omega
      subst this
      exact hmissU (by rw [hr0]; exact hr u huT)
    · obtain ⟨hpathF, hintF, hplenF⟩ :=
        path_aQb hQp hQT (by omega) (hPnot _ hbl) (hPnot _ hllt) hmissU hmissV
          hcompA hcompB hadjAB
      obtain ⟨hhole, hlen⟩ :=
        hole_w_aQb (T := T) hpathF hintF hplenF (by omega) hQT
          (hgap 0 l (by omega) hbl (by omega) (by omega))
          (hgap 0 (l + 1) (by omega) hllt (by omega) (by omega))
          (hPne 0 l (by omega) hbl (by omega)) (hPne 0 (l + 1) (by omega) hllt (by omega))
          (fun h => hPnot 0 (by omega) (hQT _ h)) (by rw [hr0]; exact hr)
      have heven := hG.even_of_isHoleList_compl hhole
      rw [hlen] at heven
      obtain ⟨t1, ht1⟩ := hkodd; obtain ⟨t2, ht2⟩ := heven; omega
  have hlm : l + 1 + 1 = P.length - 1 := by
    by_contra hlm
    rcases Nat.lt_or_ge (l + 1 + 1) (P.length - 1) with hlt | hge
    · have hQrev : IsAntipathFrom G Q.reverse v u := isAntipathFrom_reverse hQp
      have hQrevT : ∀ x ∈ Q.reverse, x ∈ T := fun x hx => hQT x (List.mem_reverse.mp hx)
      have hrevlen : pathLength Q.reverse = pathLength Q := pathLength_reverse Q
      obtain ⟨hpathB, hintB, hplenB⟩ :=
        path_aQb hQrev hQrevT (by omega) (hPnot _ hllt) (hPnot _ hbl) hmissV hmissU
          hcompB hcompA hadjAB.symm
      obtain ⟨hhole, hlen⟩ :=
        hole_w_aQb (T := T) hpathB hintB hplenB (by omega) hQrevT
          (hgap (P.length - 1) (l + 1) (by omega) hllt (by omega) (by omega))
          (hgap (P.length - 1) l (by omega) hbl (by omega) (by omega))
          (hPne (P.length - 1) (l + 1) (by omega) hllt (by omega))
          (hPne (P.length - 1) l (by omega) hbl (by omega))
          (fun h => hPnot (P.length - 1) (by omega) (hQrevT _ h))
          (by rw [hsl]; exact hs)
      have heven := hG.even_of_isHoleList_compl hhole
      rw [hlen, hrevlen] at heven
      obtain ⟨t1, ht1⟩ := hkodd; obtain ⟨t2, ht2⟩ := heven; omega
    · have : l + 1 = P.length - 1 := by omega
      refine hmissV ?_
      have hval : (P[l + 1]'hllt) = s := by rw [← hsl]; congr 1
      rw [hval]; exact hs v hvT
  exact ⟨hl1, by omega⟩

/-- An odd antipath `Q` of length at least three in `T` with a `(T \ {u, v})`-complete edge on `P`
missing opposite ends forces `pathLength P = 3` and an odd `T`-interior antipath between the
interior vertices of `P`. -/
private theorem pathLength_three_of_odd_antipath_double_edge {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V}
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    {Q : List V} {u v : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk3 : 3 ≤ pathLength Q) (hkodd : Odd (pathLength Q))
    {l : ℕ} (hl : l ∈ edgeCompleteIndices G (T \ {u, v}) P)
    (hmissU : ¬ G.Adj (P[l]'(by have := edgeCompleteIndices_lt hl; omega)) u)
    (hmissV : ¬ G.Adj (P[l + 1]'(edgeCompleteIndices_lt hl)) v) :
    pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
          ∀ w ∈ interior R, w ∈ T := by
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hllt : l + 1 < P.length := edgeCompleteIndices_lt hl
  have hbl : l < P.length := by omega
  obtain ⟨hcA, hcB⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hllt).mp hl
  have hPnot : ∀ (n : ℕ) (hn : n < P.length), (P[n]'hn) ∉ T := fun _ hn =>
    hPT _ (List.getElem_mem hn)
  have hseeV : G.Adj (P[l]'hbl) v := by
    by_contra h
    exact false_of_odd_antipath_missing_ends hG hQp hQT (by omega) hkodd (hPnot _ hbl) hcA hmissU h
  have hseeU : G.Adj (P[l + 1]'hllt) u := by
    by_contra h
    exact false_of_odd_antipath_missing_ends hG hQp hQT (by omega) hkodd (hPnot _ hllt) hcB h hmissV
  have hcompA : ∀ t ∈ T, t ≠ u → G.Adj (P[l]'hbl) t := complete_of_pair hcA hseeV
  have hcompB : ∀ t ∈ T, t ≠ v → G.Adj (P[l + 1]'hllt) t := complete_of_pair' hcB hseeU
  have hadjAB : G.Adj (P[l]'hbl) (P[l + 1]'hllt) := path_adj_succ hP.isPathList hllt
  obtain ⟨hpathF, hintF, hplenF⟩ :=
    path_aQb hQp hQT (by omega) (hPnot _ hbl) (hPnot _ hllt) hmissU hmissV
      hcompA hcompB hadjAB
  obtain ⟨hl1, hlen4⟩ :=
    third_edge_position hG hP hPT hr hs hQp hQT hk3 hkodd hllt hmissU hmissV hcompA hcompB
  subst hl1
  have hint2 : interior P = [P[1]'(by omega), P[2]'(by omega)] := by
    have hlen : (interior P).length = 2 := by rw [length_interior]; omega
    refine List.ext_getElem (by simp [hlen]) ?_
    intro n hn _
    rw [hlen] at hn
    have hstep : ∀ (t : ℕ) (ht : t < (interior P).length),
        (interior P)[t]'ht = P[t + 1]'(by rw [length_interior] at ht; omega) := fun _ _ => by
      simp only [interior, List.getElem_dropLast, List.getElem_tail]
    interval_cases n
    · rw [hstep 0 (by omega)]; simp
    · rw [hstep 1 (by omega)]; simp
  refine ⟨by omega, P[1]'(by omega), P[2]'(by omega), hint2,
    P[1]'(by omega) :: (Q ++ [P[1 + 1]'hllt]), hpathF, ?_, ?_⟩
  · rw [hplenF]; obtain ⟨t1, ht1⟩ := hkodd; exact ⟨t1 + 1, by omega⟩
  · rw [hintF]; exact hQT

/-! ### Assembly of the nonstable case -/

/-- In an anticonnected nonstable set `T`, a longest antipath has length at least two. -/
private theorem two_le_longest_antipath_of_not_stable {G : SimpleGraph V} {T : Set V}
    (hTanti : AnticonnectedSet G T)
    (hTnonstable : ¬ Set.Pairwise T (fun x y ↦ ¬ G.Adj x y))
    {Q : List V} {u v : V} (hQlong : LongestAntipathIn G T Q u v) :
    2 ≤ pathLength Q := by
  obtain ⟨x, hx, y, hy, hxy, hadj⟩ : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ G.Adj x y := by
    by_contra hcon
    exact hTnonstable fun a ha b hb hab hadj => hcon ⟨a, ha, b, hb, hab, hadj⟩
  obtain ⟨p, hp, hpmem⟩ := exists_isPathFrom_of_connected (G := Gᶜ) hTanti hx hy
  have h3 : 3 ≤ p.length := three_le_length_of_not_adj hp hxy (fun h => h.2 hadj)
  have hle := hQlong.2.2 p x y hp hpmem
  have hpl := length_eq_pathLength_add_one hp.isPathList
  omega

/-- If no interior vertex of `P` is `T`-complete and `u ≠ v`, then `(T \ {u})`-complete edges and
`(T \ {v})`-complete edges of `P` are vertex-disjoint. -/
private theorem sep_of_no_internal_complete {G : SimpleGraph V} {T : Set V} {P : List V}
    {r s u v : V} (hP : IsPathFrom G P r s) (hPlen : 3 ≤ P.length) (huv : u ≠ v)
    (hnoInt : ∀ z ∈ interior P, ¬ VertexComplete G z T) :
    ∀ i ∈ edgeCompleteIndices G (T \ {u}) P, ∀ j ∈ edgeCompleteIndices G (T \ {v}) P, i + 1 < j ∨ j
        + 1 < i := by
  have hunion : ∀ w : V, VertexComplete G w (T \ {u}) → VertexComplete G w (T \ {v}) →
      VertexComplete G w T := by
    intro w h1 h2 t ht
    by_cases htu : t = u
    · exact h2 t ⟨ht, by simp only [Set.mem_singleton_iff, htu]; exact huv⟩
    · exact h1 t ⟨ht, htu⟩
  have hnotBoth : ∀ (n : ℕ) (hn : n < P.length), 1 ≤ n → n + 2 ≤ P.length →
      VertexComplete G (P[n]'hn) (T \ {u}) → VertexComplete G (P[n]'hn) (T \ {v}) → False :=
    fun _ hn h1 h2 hc1 hc2 =>
      hnoInt _ (getElem_mem_interior hP.isPathList hn h1 h2) (hunion _ hc1 hc2)
  have vcc : ∀ (n n' : ℕ) (hn : n < P.length) (hn' : n' < P.length) (S : Set V),
      n = n' → VertexComplete G (P[n]'hn) S → VertexComplete G (P[n']'hn') S := by
    intro _ _ _ _ _ h hc; subst h; exact hc
  intro i hi j hj
  have hilt : i + 1 < P.length := edgeCompleteIndices_lt hi
  have hjlt : j + 1 < P.length := edgeCompleteIndices_lt hj
  obtain ⟨hia, hib⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hilt).mp hi
  obtain ⟨hja, hjb⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hjlt).mp hj
  have hne1 : i ≠ j := by
    intro heq
    by_cases hi0 : i = 0
    · exact hnotBoth 1 (by omega) (by omega) (by omega)
        (vcc (i + 1) 1 hilt (by omega) _ (by omega) hib)
        (vcc (j + 1) 1 hjlt (by omega) _ (by omega) hjb)
    · exact hnotBoth i (by omega) (by omega) (by omega) hia
        (vcc j i (by omega) (by omega) _ (by omega) hja)
  have hne2 : i ≠ j + 1 := fun heq =>
    hnotBoth (j + 1) (by omega) (by omega) (by omega)
      (vcc i (j + 1) (by omega) (by omega) _ heq hia) hjb
  have hne3 : i + 1 ≠ j := fun heq =>
    hnotBoth j (by omega) (by omega) (by omega)
      (vcc (i + 1) j hilt (by omega) _ heq hib) hja
  omega

/-- A `(T \ {u, v})`-complete edge of `P` that is neither `(T \ {u})`-complete nor
`(T \ {v})`-complete forces `P` to have length three with an odd antipath between its interior
vertices. -/
private theorem antipath_of_third_edge {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    {Q : List V} {u v : V} (hQp : IsAntipathFrom G Q u v) (hQT : ∀ x ∈ Q, x ∈ T)
    (hk3 : 3 ≤ pathLength Q) (hkodd : Odd (pathLength Q))
    {l : ℕ} (hlS : l ∈ edgeCompleteIndices G (T \ {u, v}) P)
    (hlA : l ∉ edgeCompleteIndices G (T \ {u}) P) (hlB : l ∉ edgeCompleteIndices G (T \ {v}) P) :
    pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
          ∀ w ∈ interior R, w ∈ T := by
  have hllt : l + 1 < P.length := edgeCompleteIndices_lt hlS
  have hbl : l < P.length := by omega
  obtain ⟨hcA, hcB⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hllt).mp hlS
  have hPnotT : ∀ (n : ℕ) (hn : n < P.length), (P[n]'hn) ∉ T := fun _ hn =>
    hPT _ (List.getElem_mem hn)
  by_cases hαu : G.Adj (P[l]'hbl) u
  · have hβu : ¬ G.Adj (P[l + 1]'hllt) u := fun h =>
      hlB ((mem_edgeCompleteIndices_iff hP.isPathList hllt).mpr
        ⟨vc_sdiff_of (complete_of_pair' hcA hαu), vc_sdiff_of (complete_of_pair' hcB h)⟩)
    have hβv : G.Adj (P[l + 1]'hllt) v := by
      by_contra h
      exact false_of_odd_antipath_missing_ends hG hQp hQT (by omega) hkodd (hPnotT _ hllt) hcB hβu h
    have hαv : ¬ G.Adj (P[l]'hbl) v := fun h =>
      hlA ((mem_edgeCompleteIndices_iff hP.isPathList hllt).mpr
        ⟨vc_sdiff_of (complete_of_pair hcA h), vc_sdiff_of (complete_of_pair hcB hβv)⟩)
    have hlS' : l ∈ edgeCompleteIndices G (T \ {v, u}) P := by rw [Set.pair_comm v u]; exact hlS
    exact pathLength_three_of_odd_antipath_double_edge hG hP hPT hr hs (isAntipathFrom_reverse hQp)
      (fun x hx => hQT x (List.mem_reverse.mp hx))
      (by rw [pathLength_reverse]; exact hk3)
      (by rw [pathLength_reverse]; exact hkodd) hlS' hαv hβu
  · have hαv : G.Adj (P[l]'hbl) v := by
      by_contra h
      exact false_of_odd_antipath_missing_ends hG hQp hQT (by omega) hkodd (hPnotT _ hbl) hcA hαu h
    have hβv : ¬ G.Adj (P[l + 1]'hllt) v := fun h =>
      hlA ((mem_edgeCompleteIndices_iff hP.isPathList hllt).mpr
        ⟨vc_sdiff_of (complete_of_pair hcA hαv), vc_sdiff_of (complete_of_pair hcB h)⟩)
    exact pathLength_three_of_odd_antipath_double_edge hG hP hPT hr hs hQp hQT hk3 hkodd hlS hαu hβv

/-- Given a longest antipath `Q` in `T` between `u` and `v` where both `T \ {u}` and `T \ {v}`
satisfy the parity condition, either `T` does too or `P` has length three with an odd antipath
joining its interior vertices through `T`. -/
private theorem parity_or_antipath_of_endpoint_parities {G : SimpleGraph V}
    (hG : IsBerge G) {T : Set V} (hTanti : AnticonnectedSet G T) {P Q : List V} {r s u v : V}
    (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T) (hm : 3 ≤ pathLength P)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoInternalComplete : ∀ z ∈ interior P, ¬ VertexComplete G z T)
    (hQlong : LongestAntipathIn G T Q u v) (hk2 : 2 ≤ pathLength Q)
    (hAp : (edgeCompleteIndices G (T \ {u}) P).ncard % 2 = pathLength P % 2)
    (hBp : (edgeCompleteIndices G (T \ {v}) P).ncard % 2 = pathLength P % 2)
    (hS : AnticonnectedSet G (T \ {u, v}) →
      ((edgeCompleteIndices G (T \ {u, v}) P).ncard % 2 = pathLength P % 2) ∨
      (pathLength P = 3 ∧
        ∃ c d : V, interior P = [c, d] ∧
          ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
            ∀ w ∈ interior R, w ∈ T)) :
    ((edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2) ∨
    (pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
          ∀ w ∈ interior R, w ∈ T) := by
  have hQp : IsAntipathFrom G Q u v := hQlong.1
  have hQT : ∀ x ∈ Q, x ∈ T := hQlong.2.1
  have huv : u ≠ v := isPathFrom_ends_ne hQp (by omega)
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hsep := sep_of_no_internal_complete hP (by omega) huv hnoInternalComplete
  have hdisj : Disjoint (edgeCompleteIndices G (T \ {u}) P) (edgeCompleteIndices G (T \ {v}) P) :=
    Set.disjoint_left.mpr fun i hiA hiB => by rcases hsep i hiA i hiB with h | h <;> omega
  have hTsub : edgeCompleteIndices G T P ⊆ ∅ := fun i hi => by
    rcases hsep i (edgeCompleteIndices_mono Set.sdiff_subset hi) i (edgeCompleteIndices_mono
        Set.sdiff_subset hi)
      with h | h <;> omega
  have hTempty : (edgeCompleteIndices G T P).ncard = 0 :=
    (Set.ncard_eq_zero edgeCompleteIndices_finite).mpr (Set.subset_empty_iff.mp hTsub)
  by_cases hmeven : pathLength P % 2 = 0
  · left; rw [hTempty]; omega
  have hAodd : (edgeCompleteIndices G (T \ {u}) P).ncard % 2 = 1 := by rw [hAp]; omega
  have hBodd : (edgeCompleteIndices G (T \ {v}) P).ncard % 2 = 1 := by rw [hBp]; omega
  obtain ⟨i0, hi0⟩ : (edgeCompleteIndices G (T \ {u}) P).Nonempty := by
    rcases Set.eq_empty_or_nonempty (edgeCompleteIndices G (T \ {u}) P) with h | h
    · rw [h] at hAodd; simp at hAodd
    · exact h
  obtain ⟨j0, hj0⟩ : (edgeCompleteIndices G (T \ {v}) P).Nonempty := by
    rcases Set.eq_empty_or_nonempty (edgeCompleteIndices G (T \ {v}) P) with h | h
    · rw [h] at hBodd; simp at hBodd
    · exact h
  have hkodd : Odd (pathLength Q) := by
    rcases Nat.even_or_odd (pathLength Q) with hev | hod
    · exfalso
      rcases hsep i0 hi0 j0 hj0 with hord | hord
      · exact false_of_even_antipath_separated_edges hG hP hPT hr hs hnoInternalComplete hQp hQT hk2
          hev hi0 hj0 hord
      · exact false_of_even_antipath_separated_edges hG hP hPT hr hs hnoInternalComplete
          (isAntipathFrom_reverse hQp) (fun x hx => hQT x (List.mem_reverse.mp hx))
          (by rw [pathLength_reverse]; exact hk2)
          (by rw [pathLength_reverse]; exact hev) hj0 hi0 hord
    · exact hod
  have hk3 : 3 ≤ pathLength Q := by obtain ⟨t, ht⟩ := hkodd; omega
  rcases hS (both_ends_deletion_anticonnected hG hTanti hQlong hkodd hk3) with hSp | hright
  · have hsub1 : T \ {u, v} ⊆ T \ {u} := fun _ hx =>
      ⟨hx.1, fun h => hx.2 (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp h)))⟩
    have hsub2 : T \ {u, v} ⊆ T \ {v} := fun _ hx =>
      ⟨hx.1, fun h => hx.2 (Set.mem_insert_iff.mpr (Or.inr h))⟩
    have hnotsub : ¬ (edgeCompleteIndices G (T \ {u, v}) P ⊆ edgeCompleteIndices G (T \ {u}) P ∪
        edgeCompleteIndices G (T \ {v}) P) := by
      intro hsub
      have heq : edgeCompleteIndices G (T \ {u, v}) P = edgeCompleteIndices G (T \ {u}) P ∪
          edgeCompleteIndices G (T \ {v}) P :=
        Set.Subset.antisymm hsub (Set.union_subset (edgeCompleteIndices_mono hsub1)
            (edgeCompleteIndices_mono hsub2))
      rw [heq, Set.ncard_union_eq hdisj edgeCompleteIndices_finite edgeCompleteIndices_finite]
          at hSp
      omega
    obtain ⟨l, hlS, hlAB⟩ := Set.not_subset.mp hnotsub
    exact Or.inr (antipath_of_third_edge hG hP hPT hr hs hQp hQT hk3 hkodd hlS
      (fun h => hlAB (Or.inl h)) (fun h => hlAB (Or.inr h)))
  · exact Or.inr hright

/-- Helper carrying out the nonstable-set parity induction step. -/
private theorem mainAux [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (T : Set V) (hTne : T.Nonempty) (hTanti : AnticonnectedSet G T)
    (hTnonstable : ¬ Set.Pairwise T (fun x y ↦ ¬ G.Adj x y))
    (P : List V) (r s : V) (hP : IsPathFrom G P r s)
    (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoInternalComplete : ∀ z ∈ interior P, ¬ VertexComplete G z T)
    (hnoLeap : ¬ (
      Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b))
    (hproper : ∀ S : Set V, S ⊂ T → AnticonnectedSet G S →
      ((edgeCompleteIndices G S P).ncard % 2 = pathLength P % 2) ∨
      (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ S, ∃ b ∈ S, IsLeapForPath G P a b) ∨
      (pathLength P = 3 ∧
        ∃ c d : V, interior P = [c, d] ∧
          ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
            ∀ w ∈ interior R, w ∈ S)) :
    ((edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2) ∨
    (pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
          ∀ w ∈ interior R, w ∈ T) := by
  classical
  by_cases hsmall : pathLength P ≤ 2
  · exact Or.inl (completeEdge_parity_base G T P r s hP hr hs (Or.inr hsmall))
  obtain ⟨Q, u, v, hQlong⟩ := exists_longest_antipath G T hTne
  have huT : u ∈ T := (ends_mem hQlong.1 hQlong.2.1).1
  have hvT : v ∈ T := (ends_mem hQlong.1 hQlong.2.1).2
  have hk2 : 2 ≤ pathLength Q := two_le_longest_antipath_of_not_stable hTanti hTnonstable hQlong
  have hTu_ss : T \ {u} ⊂ T := ⟨Set.sdiff_subset, fun hcon => (hcon huT).2 rfl⟩
  have hTv_ss : T \ {v} ⊂ T := ⟨Set.sdiff_subset, fun hcon => (hcon hvT).2 rfl⟩
  have hTu_anti : AnticonnectedSet G (T \ {u}) :=
    endpoint_deletion_anticonnected hTanti hQlong hk2
  have hTv_anti : AnticonnectedSet G (T \ {v}) :=
    endpoint_deletion_anticonnected hTanti (reverse_longest hQlong)
      (by rw [pathLength_reverse]; exact hk2)
  have lift : ∀ S : Set V, S ⊆ T → S ⊂ T → AnticonnectedSet G S →
      ((edgeCompleteIndices G S P).ncard % 2 = pathLength P % 2) ∨
      (pathLength P = 3 ∧
        ∃ c d : V, interior P = [c, d] ∧
          ∃ R : List V, IsAntipathFrom G R c d ∧ Odd (pathLength R) ∧
            ∀ w ∈ interior R, w ∈ T) := by
    intro S hsub hss hanti
    rcases hproper S hss hanti with h | ⟨h1, h2, a, ha, b, hb, hlp⟩ |
        ⟨h1, c, d, hcd, R, hR, hRodd, hRint⟩
    · exact Or.inl h
    · exact absurd ⟨h1, h2, a, hsub ha, b, hsub hb, hlp⟩ hnoLeap
    · exact Or.inr ⟨h1, c, d, hcd, R, hR, hRodd, fun w hw => hsub (hRint w hw)⟩
  rcases lift (T \ {u}) Set.sdiff_subset hTu_ss hTu_anti with hAp | hright
  · rcases lift (T \ {v}) Set.sdiff_subset hTv_ss hTv_anti with hBp | hright
    · exact parity_or_antipath_of_endpoint_parities hG hTanti hP hPT (by omega) hr hs
        hnoInternalComplete hQlong hk2 hAp hBp fun hSanti =>
          lift (T \ {u, v}) Set.sdiff_subset
            ⟨Set.sdiff_subset, fun hcon => (hcon huT).2 (Set.mem_insert u {v})⟩ hSanti
    · exact Or.inr hright
  · exact Or.inr hright

/-- Let `G` be Berge and `T` a nonempty anticonnected set that is not stable. Let `P` be a path from
`r` to `s`, disjoint from `T`, with `r, s` both `T`-complete, no `T`-complete interior vertex, and
no leap in `T`. If the parity form holds for every proper anticonnected subset of `T`, then the
number of `T`-complete edges of `P` has the parity of its length, or `P` has length three and its
two interior vertices are joined by an odd antipath with interior in `T`. -/
theorem completeEdge_parity_or_antipath_of_not_stable
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (T : Set V) (hTne : T.Nonempty) (hTanti : AnticonnectedSet G T)
    (hTnonstable :
      ¬ Set.Pairwise T (fun x y ↦ ¬ G.Adj x y))
    (P : List V) (r s : V) (hP : IsPathFrom G P r s)
    (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoInternalComplete :
      ∀ z ∈ interior P, ¬ VertexComplete G z T)
    (hnoLeap : ¬ (
      Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b))
    (hproper : ∀ S : Set V, S ⊂ T → AnticonnectedSet G S →
      (({i : ℕ | i + 1 < P.length ∧
          ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
            EdgeComplete G S u v} : Set ℕ).ncard % 2 =
        pathLength P % 2) ∨
      (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ S, ∃ b ∈ S, IsLeapForPath G P a b) ∨
      (pathLength P = 3 ∧
        ∃ c d : V, interior P = [c, d] ∧
          ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
            ∀ w ∈ interior Q, w ∈ S)) :
    (({i : ℕ | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
          EdgeComplete G T u v} : Set ℕ).ncard % 2 =
      pathLength P % 2) ∨
    (pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
          ∀ w ∈ interior Q, w ∈ T) := by
  classical
  exact mainAux G hG T hTne hTanti hTnonstable P r s hP hPT hr hs hnoInternalComplete
    hnoLeap hproper

end PaperLib.PerfectGraph
