/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import Mathlib.Tactic.TypeStar

/-!
# A part with one vertex

If some component of `A` or some anticomponent of `B` in a skew partition `(A, B)` of a Berge graph
has only one vertex, then the graph admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_singleton_part`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper facts -/

section Helpers

variable {V : Type*}

/-- **The "easy check".**  `Nw` is the neighbourhood of `w`.  An odd path whose two ends
are nonadjacent neighbours of `w` and whose interior avoids the neighbourhood of `w`
closes up through `w` into an odd hole. -/
private theorem no_odd_path_star {H : SimpleGraph V}
    (hHberge : ∀ c : List V, IsHoleList H c → Even c.length)
    (w : V) (Nw : Set V) (hNw : ∀ x : V, x ∈ Nw ↔ H.Adj w x)
    (u v : V) (p : List V) (hu : u ∈ Nw) (hv : v ∈ Nw) (hnadj : ¬ H.Adj u v)
    (hp : IsPathFrom H p u v)
    (hint : ∀ x ∈ interior p, x ∉ Nw) :
    ¬ Odd (pathLength p) := by
  intro hodd
  rw [Nat.odd_iff] at hodd
  have hne1 : pathLength p ≠ 1 := fun h =>
    hnadj (isPathFrom_ends_adj_of_length_one hp h)
  have hplen : 4 ≤ p.length := by
    have h := length_eq_pathLength_add_one hp.isPathList
    omega
  -- a vertex of the path lying in `Nw` must be one of the two ends
  have hend : ∀ (i : ℕ) (hi : i < p.length), (p[i]'hi) ∈ Nw → (i = 0 ∨ i = p.length - 1) := by
    intro i hi hmem
    by_contra hcon
    push Not at hcon
    exact hint _ (getElem_mem_interior hp.isPathList hi (by omega) (by omega)) hmem
  have hwu : w ≠ u := by rintro rfl; exact ((hNw w).mp hu).ne rfl
  have hwv : w ≠ v := by rintro rfl; exact ((hNw w).mp hv).ne rfl
  -- `w` is not a vertex of the path
  have hwp : w ∉ p := by
    intro hmem
    have hwint : w ∈ interior p := (mem_interior_iff_of_pathFrom hp).mpr ⟨hmem, hwu, hwv⟩
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hp.isPathList hwint
    have hm1 : (p[k - 1]'(by omega)) ∈ Nw := by
      refine (hNw _).mpr ?_
      rw [← hkw]
      exact (hp.isPathList.adj_iff hk (by omega)).mpr (Or.inr (by omega))
    have hm2 : (p[k + 1]'(by omega)) ∈ Nw := by
      refine (hNw _).mpr ?_
      rw [← hkw]
      exact (hp.isPathList.adj_iff hk (by omega)).mpr (Or.inl rfl)
    have h1 := hend (k - 1) (by omega) hm1
    have h2 := hend (k + 1) (by omega) hm2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  -- `w` is adjacent to exactly the two ends
  have hadjw : ∀ x ∈ p, (H.Adj x w ↔ (x = v ∨ x = u)) := by
    intro x hx
    constructor
    · intro hxw
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
      have hiN : (p[i]'hi) ∈ Nw := by rw [hix]; exact (hNw x).mpr hxw.symm
      have hpos : 0 < p.length := by omega
      rcases hend i hi hiN with h | h
      · subst h; right; rw [← hix]; exact getElem_zero_of_head? hp.head?_eq hpos
      · subst h; left; rw [← hix]; exact getElem_last_of_getLast? hp.getLast?_eq hpos
    · rintro (rfl | rfl)
      · exact ((hNw x).mp hv).symm
      · exact ((hNw x).mp hu).symm
  have hsing : IsPathFrom H [w] w w :=
    ⟨isPathList_singleton H w, by simp, by simp⟩
  have hhole : IsHoleList H (p ++ [w]) := by
    refine glue_hole hp hsing ?_ ?_ ?_
    · intro x hx hx'
      rw [List.mem_singleton] at hx'
      subst hx'
      exact hwp hx
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [hadjw x hx]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
    · simp only [List.length_singleton]; omega
  have hev : Even ((p ++ [w]).length) := hHberge _ hhole
  simp only [List.length_append, List.length_singleton] at hev
  rw [Nat.even_iff] at hev
  rw [pathLength.eq_1] at hodd
  omega

/-! #### Connectivity bookkeeping -/

/-- An isolated vertex reaches only itself. -/
private theorem eq_of_reachable_isolated {W : Type*} {H : SimpleGraph W} {a b : W}
    (hiso : ∀ z, ¬ H.Adj a z) (h : H.Reachable a b) : a = b := by
  obtain ⟨wk⟩ := h
  cases wk with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

/-- A set containing two distinct vertices one of which has no neighbour inside it is
not connected. -/
private theorem not_connectedSet_of_isolated {G : SimpleGraph V} {X : Set V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hiso : ∀ z ∈ X, ¬ G.Adj x z) :
    ¬ ConnectedSet G X := by
  intro h
  have h' : (⟨x, hx⟩ : ↥X) = ⟨y, hy⟩ :=
    eq_of_reachable_isolated (fun z hz => hiso z.val z.property hz) (h ⟨x, hx⟩ ⟨y, hy⟩)
  exact hxy (congrArg Subtype.val h')

/-- Two adjacent vertices form a connected set. -/
private theorem connectedSet_pair {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    ConnectedSet G ({a, b} : Set V) := by
  have hkey : ∀ (z : V) (hz : z ∈ ({a, b} : Set V)),
      (G.induce ({a, b} : Set V)).Reachable ⟨z, hz⟩ ⟨a, by simp⟩ := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact SimpleGraph.Reachable.refl _
    · have hzb : z = b := Set.mem_singleton_iff.mp hz'
      subst hzb
      exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hab.symm)
  intro u v
  exact (hkey u.val u.property).trans (hkey v.val v.property).symm

/-- Inclusion graph homomorphism between induced subgraphs. -/
private def inclHom (G : SimpleGraph V) {X Y : Set V} (hXY : X ⊆ Y) :
    G.induce X →g G.induce Y where
  toFun u := ⟨u.val, hXY u.property⟩
  map_rel' := fun hab => hab

/-- Reachability in an induced subgraph transfers to any larger induced subgraph. -/
private theorem reachable_of_subset (G : SimpleGraph V) {X Y : Set V} (hXY : X ⊆ Y)
    {a b : ↥X} (hab : (G.induce X).Reachable a b) :
    (G.induce Y).Reachable ⟨a.val, hXY a.property⟩ ⟨b.val, hXY b.property⟩ :=
  hab.map (inclHom G hXY)

/-- A set `B` containing a nonempty anticonnected subset `N` is anticonnected if every vertex in
`B \ N` has a nonneighbour in `N`. -/
private theorem anticonnected_of_attached {G : SimpleGraph V} {N B : Set V}
    (hN : AnticonnectedSet G N) (n₀ : V) (hn₀ : n₀ ∈ N) (hNB : N ⊆ B)
    (hatt : ∀ b ∈ B, b ∉ N → ∃ n ∈ N, Gᶜ.Adj b n) : AnticonnectedSet G B := by
  have hreach : ∀ (z : V) (hz : z ∈ B),
      (Gᶜ.induce B).Reachable ⟨z, hz⟩ ⟨n₀, hNB hn₀⟩ := by
    intro z hz
    by_cases hzN : z ∈ N
    · exact reachable_of_subset Gᶜ hNB (a := ⟨z, hzN⟩) (b := ⟨n₀, hn₀⟩) (hN _ _)
    · obtain ⟨n, hn, hadj⟩ := hatt z hz hzN
      have h1 : (Gᶜ.induce B).Adj ⟨z, hz⟩ ⟨n, hNB hn⟩ := hadj
      exact h1.reachable.trans
        (reachable_of_subset Gᶜ hNB (a := ⟨n, hn⟩) (b := ⟨n₀, hn₀⟩) (hN _ _))
  intro u v
  exact (hreach u.val u.property).trans (hreach v.val v.property).symm

/-! #### The two balanced pairs that are checked directly -/

/-- `(V(G) \ {x,y}, {x,y})` is balanced whenever `x` and `y` are adjacent.  (Used only
for the degenerate case `N = ∅`.) -/
private theorem balanced_of_edge {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    Balanced G (({x, y} : Set V)ᶜ) ({x, y} : Set V) := by
  constructor
  · intro u v p hu hv hnadj hp _ hodd
    have hu' : u = x ∨ u = y := hu
    have hv' : v = x ∨ v = y := hv
    have huv : u = v := by
      rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
      · rw [h1, h2]
      · exact absurd (by rw [h1, h2]; exact hxy) hnadj
      · exact absurd (by rw [h1, h2]; exact hxy.symm) hnadj
      · rw [h1, h2]
    subst huv
    rw [Nat.odd_iff] at hodd
    exact isPathFrom_ends_ne hp (by omega) rfl
  · intro u v p _ _ hadj hp hint hodd
    rw [Nat.odd_iff] at hodd
    have hne1 : pathLength p ≠ 1 := by
      intro h
      exact ((SimpleGraph.compl_adj G u v).mp
        (isPathFrom_ends_adj_of_length_one hp h)).2
            hadj
    have hplen : 4 ≤ p.length := by
      have h := length_eq_pathLength_add_one hp.isAntipathList.isPathList
      omega
    have h1 : (p[1]'(by omega)) ∈ interior p :=
      getElem_mem_interior hp.isAntipathList.isPathList (by omega) (by omega) (by omega)
    have h2 : (p[2]'(by omega)) ∈ interior p :=
      getElem_mem_interior hp.isAntipathList.isPathList (by omega) (by omega) (by omega)
    have hadj12 : Gᶜ.Adj (p[1]'(by omega)) (p[2]'(by omega)) :=
      (hp.isAntipathList.isPathList.adj_iff (by omega) (by omega)).mpr (Or.inl rfl)
    have hne12 : (p[1]'(by omega)) ≠ (p[2]'(by omega)) := hadj12.ne
    have hb1 := hint _ h1
    have hb2 := hint _ h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb1 hb2
    rcases hb1 with e1 | e1 <;> rcases hb2 with e2 | e2
    · exact hne12 (e1.trans e2.symm)
    · exact ((SimpleGraph.compl_adj G _ _).mp hadj12).2 (e1 ▸ e2 ▸ hxy)
    · exact ((SimpleGraph.compl_adj G _ _).mp hadj12).2 (e1 ▸ e2 ▸ hxy.symm)
    · exact hne12 (e1.trans e2.symm)

/-- The pair `(B'ᶜ, B')` is balanced when `B'` consists of the neighbourhood `N` of `a₁` plus at
most one `N`-complete vertex. -/
private theorem balanced_star {G : SimpleGraph V} (hG : IsBerge G) (a₁ : V) (N B' : Set V)
    (hN : ∀ x : V, x ∈ N ↔ G.Adj a₁ x) (hNB' : N ⊆ B') (ha₁ : a₁ ∉ B')
    (hB : ∀ w ∈ B', w ∉ N → (VertexComplete G w N ∧ ∀ z ∈ B', z ≠ w → z ∈ N)) :
    Balanced G (B'ᶜ) B' := by
  constructor
  · -- no odd path between nonadjacent vertices of `B'` with interior outside `B'`
    intro u v p hu hv hnadj hp hint hodd
    have hodd' : Odd (pathLength p) := hodd
    rw [Nat.odd_iff] at hodd
    have huv : u ≠ v :=
      isPathFrom_ends_ne hp (by omega)
    have huN : u ∈ N := by
      by_contra hcon
      obtain ⟨hcomp, hall⟩ := hB u hu hcon
      exact hnadj (hcomp v (hall v hv (Ne.symm huv)))
    have hvN : v ∈ N := by
      by_contra hcon
      obtain ⟨hcomp, hall⟩ := hB v hv hcon
      exact hnadj (hcomp u (hall u hu huv)).symm
    exact no_odd_path_star (fun _ hc => hG.even_of_isHoleList hc) a₁ N hN u v p huN hvN hnadj hp
      (fun x hx hxN => hint x hx (hNB' hxN)) hodd'
  · -- no odd antipath between adjacent vertices outside `B'` with interior in `B'`
    intro u v p hu hv hadj hp hint hodd
    have hodd' : Odd (pathLength p) := hodd
    rw [Nat.odd_iff] at hodd
    have hp' : IsPathFrom Gᶜ p u v := hp
    have hnadjc : ¬ Gᶜ.Adj u v := fun h => ((SimpleGraph.compl_adj G u v).mp h).2 hadj
    have hune : u ≠ a₁ := by
      intro h; subst h; exact hv (hNB' ((hN v).mpr hadj))
    have hvne : v ≠ a₁ := by
      intro h; subst h; exact hu (hNB' ((hN u).mpr hadj.symm))
    have huNc : Gᶜ.Adj a₁ u :=
      (SimpleGraph.compl_adj G a₁ u).mpr ⟨Ne.symm hune, fun h => hu (hNB' ((hN u).mpr h))⟩
    have hvNc : Gᶜ.Adj a₁ v :=
      (SimpleGraph.compl_adj G a₁ v).mpr ⟨Ne.symm hvne, fun h => hv (hNB' ((hN v).mpr h))⟩
    by_cases hcase : ∀ x ∈ interior p, x ∈ N
    · refine no_odd_path_star (H := Gᶜ)
        (fun _ hc => hG.even_of_isHoleList_compl hc) a₁ {z : V | Gᶜ.Adj a₁ z}
        (fun _ => Iff.rfl) u v p huNc hvNc hnadjc hp' ?_ hodd'
      intro x hx hxc
      exact ((SimpleGraph.compl_adj G a₁ x).mp hxc).2 ((hN x).mp (hcase x hx))
    · push Not at hcase
      obtain ⟨w, hwint, hwN⟩ := hcase
      obtain ⟨hcomp, hall⟩ := hB w (hint w hwint) hwN
      have hne1 : pathLength p ≠ 1 := fun h =>
        hnadjc (isPathFrom_ends_adj_of_length_one hp'
            h)
      have hplen : 4 ≤ p.length := by
        have h := length_eq_pathLength_add_one hp'.isPathList
        omega
      obtain ⟨k, hk, hk1, hk2, hkw⟩ :=
        exists_getElem_of_mem_interior hp'.isPathList hwint
      have hnotint : ∀ (i : ℕ) (hi : i < p.length), Gᶜ.Adj w (p[i]'hi) →
          (i = 0 ∨ i = p.length - 1) := by
        intro i hi hadji
        by_contra hcon
        push Not at hcon
        have hmem : (p[i]'hi) ∈ interior p :=
          getElem_mem_interior hp'.isPathList hi (by omega) (by omega)
        have hzN : (p[i]'hi) ∈ N := hall _ (hint _ hmem) hadji.ne'
        exact ((SimpleGraph.compl_adj G w _).mp hadji).2 (hcomp _ hzN)
      have hadj1 : Gᶜ.Adj w (p[k - 1]'(by omega)) := by
        rw [← hkw]
        exact (hp'.isPathList.adj_iff hk (by omega)).mpr (Or.inr (by omega))
      have hadj2 : Gᶜ.Adj w (p[k + 1]'(by omega)) := by
        rw [← hkw]
        exact (hp'.isPathList.adj_iff hk (by omega)).mpr (Or.inl rfl)
      have h1 := hnotint (k - 1) (by omega) hadj1
      have h2 := hnotint (k + 1) (by omega) hadj2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-! #### Assembling the skew partition -/

/-- When `B' ⊆ B` is not anticonnected and consists of the neighbourhood `N` of `a₁` plus at most
one `N`-complete vertex, `(B'ᶜ, B')` is a balanced skew partition. -/
private theorem finish_star {G : SimpleGraph V} (hG : IsBerge G) (A B : Set V)
    (hdisj : Disjoint A B) (a₁ a' : V) (ha₁ : a₁ ∈ A) (ha' : a' ∈ A) (hne : a' ≠ a₁)
    (N B' : Set V) (hN : ∀ x : V, x ∈ N ↔ G.Adj a₁ x) (hNB' : N ⊆ B') (hB'B : B' ⊆ B)
    (hB : ∀ w ∈ B', w ∉ N → (VertexComplete G w N ∧ ∀ z ∈ B', z ≠ w → z ∈ N))
    (hnac : ¬ AnticonnectedSet G B') :
    AdmitsBalancedSkewPartition G := by
  have ha₁B' : a₁ ∉ B' := fun h => (Set.disjoint_left.mp hdisj ha₁) (hB'B h)
  have ha'B' : a' ∉ B' := fun h => (Set.disjoint_left.mp hdisj ha') (hB'B h)
  refine ⟨B'ᶜ, B', ⟨⟨?_, ?_, ?_, hnac⟩, balanced_star hG a₁ N B' hN hNB' ha₁B' hB⟩⟩
  · exact Set.compl_union_self B'
  · exact disjoint_compl_left
  · refine not_connectedSet_of_isolated (X := B'ᶜ) ha₁B' ha'B' (Ne.symm hne) ?_
    intro z hz hadjz
    exact hz (hNB' ((hN z).mpr hadjz))

/-- When `a₁` is isolated in `G` and `x, y ∈ B` are adjacent, `({x, y}ᶜ, {x, y})` is a balanced
skew partition. -/
private theorem finish_edge {G : SimpleGraph V} (A B : Set V) (hdisj : Disjoint A B)
    (a₁ a' : V) (ha₁ : a₁ ∈ A) (ha' : a' ∈ A) (hne : a' ≠ a₁)
    (hiso : ∀ z : V, ¬ G.Adj a₁ z) (x y : V) (hx : x ∈ B) (hy : y ∈ B) (hxy : G.Adj x y) :
    AdmitsBalancedSkewPartition G := by
  have hmem : ∀ c : V, c ∈ A → c ∉ ({x, y} : Set V) := by
    intro c hc hcm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcm
    rcases hcm with rfl | rfl
    · exact (Set.disjoint_left.mp hdisj hc) hx
    · exact (Set.disjoint_left.mp hdisj hc) hy
  refine ⟨({x, y} : Set V)ᶜ, ({x, y} : Set V), ⟨⟨?_, ?_, ?_, ?_⟩, balanced_of_edge hxy⟩⟩
  · exact Set.compl_union_self _
  · exact disjoint_compl_left
  · exact not_connectedSet_of_isolated (X := ({x, y} : Set V)ᶜ) (hmem a₁ ha₁) (hmem a' ha')
      (Ne.symm hne) (fun z _ => hiso z)
  · refine not_connectedSet_of_isolated (G := Gᶜ) (X := ({x, y} : Set V))
      (Or.inl rfl) (Or.inr rfl) hxy.ne ?_
    intro z hz hadjz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hadjz.ne rfl
    · exact ((SimpleGraph.compl_adj G x z).mp hadjz).2 hxy

/-! #### The half of the statement that is proved directly (the other half is its complement) -/

/-- If `A` has a singleton component `{a₁}` in a skew partition `(A, B)` of a Berge graph, then
the graph admits a balanced skew partition. -/
private theorem balancedSkewPartition_of_anticomplete_component {G : SimpleGraph V}
    (hG : IsBerge G) (A B : Set V)
    (hAB : IsSkewPartition G A B) (a₁ : V) (hcomp : IsComponent G A ({a₁} : Set V)) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨hunion, hdisj, hAnc, hBnac⟩ := hAB
  have ha₁A : a₁ ∈ A := hcomp.1 rfl
  have hN : ∀ x : V, x ∈ {z : V | G.Adj a₁ z} ↔ G.Adj a₁ x := fun _ => Iff.rfl
  have hNB : {z : V | G.Adj a₁ z} ⊆ B := by
    intro z hz
    have hadjz : G.Adj a₁ z := hz
    have hzA : z ∉ A := by
      intro hzA
      have heq : ({a₁, z} : Set V) = ({a₁} : Set V) :=
        hcomp.2.2 ({a₁, z} : Set V) (fun _ hc => Or.inl hc)
          (fun _ hc => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
            rcases hc with rfl | rfl
            · exact ha₁A
            · exact hzA)
          (connectedSet_pair hadjz)
      have hzin : z ∈ ({a₁, z} : Set V) := Or.inr rfl
      rw [heq] at hzin
      exact hadjz.ne' hzin
    have hmem : z ∈ A ∪ B := by rw [hunion]; trivial
    rcases hmem with h | h
    · exact absurd h hzA
    · exact h
  obtain ⟨a', ha'A, ha'ne⟩ : ∃ a' : V, a' ∈ A ∧ a' ≠ a₁ := by
    by_contra hcon
    push Not at hcon
    refine hAnc ?_
    intro u v
    have : u = v := Subtype.ext ((hcon u.val u.property).trans (hcon v.val v.property).symm)
    rw [this]
  by_cases hNempty : ∀ z : V, ¬ G.Adj a₁ z
  · rw [AnticonnectedSet, ConnectedSet, SimpleGraph.Preconnected] at hBnac
    push Not at hBnac
    obtain ⟨u₀, v₀, huv⟩ := hBnac
    have hsub : u₀ ≠ v₀ := fun h => huv (h ▸ SimpleGraph.Reachable.refl _)
    have hne : (u₀ : V) ≠ (v₀ : V) := fun h => hsub (Subtype.ext h)
    have hadj : G.Adj (u₀ : V) (v₀ : V) := by
      by_contra hcon
      exact huv (SimpleGraph.Adj.reachable
        (SimpleGraph.induce_adj.mpr ((SimpleGraph.compl_adj G _ _).mpr ⟨hne, hcon⟩)))
    exact finish_edge A B hdisj a₁ a' ha₁A ha'A ha'ne hNempty (u₀ : V) (v₀ : V) u₀.property
        v₀.property hadj
  · push Not at hNempty
    obtain ⟨n₀, hn₀⟩ := hNempty
    have hn₀N : n₀ ∈ {z : V | G.Adj a₁ z} := hn₀
    by_cases hNanti : AnticonnectedSet G {z : V | G.Adj a₁ z}
    · obtain ⟨b₂, hb₂B, hb₂N, hb₂comp⟩ :
          ∃ b₂ : V, b₂ ∈ B ∧ b₂ ∉ {z : V | G.Adj a₁ z} ∧
            ∀ n ∈ {z : V | G.Adj a₁ z}, G.Adj b₂ n := by
        by_contra hcon
        push Not at hcon
        refine hBnac (anticonnected_of_attached hNanti n₀ hn₀N hNB ?_)
        intro b hb hbN
        obtain ⟨n, hn, hnadj⟩ := hcon b hb hbN
        exact ⟨n, hn, (SimpleGraph.compl_adj G b n).mpr ⟨by rintro rfl; exact hbN hn, hnadj⟩⟩
      refine finish_star hG A B hdisj a₁ a' ha₁A ha'A ha'ne
        {z : V | G.Adj a₁ z} ({z : V | G.Adj a₁ z} ∪ {b₂}) hN Set.subset_union_left ?_ ?_ ?_
      · intro z hz
        rcases hz with h | h
        · exact hNB h
        · rw [Set.mem_singleton_iff.mp h]; exact hb₂B
      · intro w hw hwN
        have hwb : w = b₂ := by
          rcases hw with h | h
          · exact absurd h hwN
          · exact h
        subst hwb
        refine ⟨hb₂comp, fun z hz hzw => ?_⟩
        rcases hz with h | h
        · exact h
        · exact absurd (Set.mem_singleton_iff.mp h) hzw
      · refine not_connectedSet_of_isolated (G := Gᶜ)
          (X := ({z : V | G.Adj a₁ z} ∪ {b₂})) (Or.inr rfl) (Or.inl hn₀N) ?_ ?_
        · intro h; exact hb₂N (h ▸ hn₀N)
        · intro z hz hadjz
          rcases hz with h | h
          · exact ((SimpleGraph.compl_adj G b₂ z).mp hadjz).2 (hb₂comp z h)
          · exact hadjz.ne (Set.mem_singleton_iff.mp h).symm
    · exact finish_star hG A B hdisj a₁ a' ha₁A ha'A ha'ne
        {z : V | G.Adj a₁ z} {z : V | G.Adj a₁ z} hN (subset_refl _) hNB
        (fun w hw hwN => absurd hw hwN) hNanti

end Helpers

variable {V : Type*}
/-- Let `G` be Berge with a skew partition `(A, B)`. If some component of `A` or some anticomponent
of `B` has only one vertex, then `G` admits a balanced skew partition. This is statement 4.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_singleton_part (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (hAB : IsSkewPartition G A B)
    (hone : (∃ A' : Set V, IsComponent G A A' ∧ ∃ a : V, A' = {a}) ∨
            (∃ B' : Set V, IsAnticomponent G B B' ∧ ∃ b : V, B' = {b})) :
    AdmitsBalancedSkewPartition G := by
  rcases hone with ⟨A', hA', a, rfl⟩ | ⟨B', hB', b, rfl⟩
  · exact balancedSkewPartition_of_anticomplete_component hG A B hAB a hA'
  · -- after taking complements, this is the first case for `Gᶜ`
    refine admitsBalancedSkewPartition_compl.mp
      (balancedSkewPartition_of_anticomplete_component hG.compl B A ?_ b hB')
    exact isSkewPartition_compl.mpr hAB

end PaperLib.PerfectGraph
