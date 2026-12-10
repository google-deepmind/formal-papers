/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import Mathlib.Tactic.TypeStar

/-!
# Two antipaths from the Roussel–Rubio lemma

Applying the Roussel–Rubio lemma in the complement gives one of two antipaths. One closes `p_s-q`
through two vertices before `p_s`, and the other closes `q-p_{s+1}` through two vertices after
`p_{s+1}`.

## Main results

* `leap_antipath_cases`: one of the two antipaths exists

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

/-- An element of `p.take k` occurs at some index `< k` in `p`. -/
private theorem mem_take_index {p : List V} {k : ℕ} {z : V} (hz : z ∈ p.take k) :
    ∃ i : ℕ, ∃ hi : i < p.length, i < k ∧ p[i]'hi = z := by
  obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hz
  have hip : i < p.length := lt_of_lt_of_le hi (by
    simp only [List.length_take]
    exact Nat.min_le_right _ _)
  have hik : i < k := by
    have : i < (p.take k).length := hi
    rw [List.length_take] at this
    omega
  refine ⟨i, hip, hik, ?_⟩
  rw [← hieq]
  exact (List.getElem_take ..).symm

/-- An element of `p.drop k` occurs at some index `≥ k` in `p`. -/
private theorem mem_drop_index {p : List V} {k : ℕ} {z : V} (hz : z ∈ p.drop k) :
    ∃ i : ℕ, ∃ hi : i < p.length, k ≤ i ∧ p[i]'hi = z := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hz
  have hjlen : j < p.length - k := by simpa only [List.length_drop] using hj
  refine ⟨k + j, by omega, by omega, ?_⟩
  rw [← hjeq]
  simp only [List.getElem_drop]

/-- The prefix before `p[s - 1]` and suffix after `p[s]` are disjoint, anticonnected in `Gᶜ`,
and anticomplete in `G` (hence complete in `Gᶜ`). -/
private theorem sides_complete_and_anticonnected {G : SimpleGraph V} {p : List V} {s : ℕ}
    (hp : IsPathList G p) (hs1 : 2 ≤ s) (hs2 : s ≤ p.length - 2) :
    let L : Set V := {z : V | z ∈ p.take (s - 1)}
    let R : Set V := {z : V | z ∈ p.drop (s + 1)}
    Disjoint R L ∧ G.IsAntiCompleteBetween R L ∧ Gᶜ.IsCompleteBetween R L ∧
      AnticonnectedSet Gᶜ L ∧ AnticonnectedSet Gᶜ R := by
  intro L R
  have hRL : Disjoint R L := by
    rw [Set.disjoint_left]
    intro z hzR hzL
    obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzR
    obtain ⟨j, hj, hjs, hjz⟩ := mem_take_index hzL
    have hij : i = j := hp.nodup.getElem_inj_iff.mp (hiz.trans hjz.symm)
    omega
  have hanti : G.IsAntiCompleteBetween R L := by
    intro x hxR y hyL hadj
    obtain ⟨i, hi, his, hix⟩ := mem_drop_index hxR
    obtain ⟨j, hj, hjs, hjy⟩ := mem_take_index hyL
    rw [← hix, ← hjy] at hadj
    rcases (path_adj_iff hp hi hj).mp hadj with h | h <;> omega
  have hRLcomp : Gᶜ.IsCompleteBetween R L := by
    intro x hx y hy
    refine (G.compl_adj x y).2 ⟨?_, hanti hx hy⟩
    intro he
    subst y
    exact Set.disjoint_left.mp hRL hx hy
  have hLa : AnticonnectedSet Gᶜ L := by
    unfold AnticonnectedSet
    simpa only [compl_compl] using
      connectedSet_setOf_mem_of_isPathList (isPathList_take hp (by omega))
  have hRa : AnticonnectedSet Gᶜ R := by
    unfold AnticonnectedSet
    simpa only [compl_compl] using
      connectedSet_setOf_mem_of_isPathList (isPathList_drop hp (by omega))
  exact ⟨hRL, hanti, hRLcomp, hLa, hRa⟩

/-- On the antipath `P = p[s - 1] :: (q ++ [p[s]])`, every vertex lies outside `R ∪ L`,
`p[s - 1]` is the unique vertex complete to `R` in `Gᶜ`, and `p[s]` is the unique vertex
complete to `L` in `Gᶜ`. -/
private theorem leap_ends_complete_iff {G : SimpleGraph V} {p q : List V} {s : ℕ}
    (hp : IsPathList G p) (hs1 : 2 ≤ s) (hs2 : s ≤ p.length - 2)
    (hanti : G.IsAntiCompleteBetween {z : V | z ∈ p.drop (s + 1)} {z : V | z ∈ p.take (s - 1)})
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y) :
    let L : Set V := {z : V | z ∈ p.take (s - 1)}
    let R : Set V := {z : V | z ∈ p.drop (s + 1)}
    let P : List V := p[s - 1]'(by omega) :: (q ++ [p[s]'(by omega)])
    (∀ z ∈ P, z ∉ R ∪ L) ∧
      (∀ z ∈ P, VertexComplete Gᶜ z R ↔ z = p[s - 1]'(by omega)) ∧
      (∀ z ∈ P, VertexComplete Gᶜ z L ↔ z = p[s]'(by omega)) := by
  intro L R P
  have hslt : s < p.length := by omega
  have hsm1lt : s - 1 < p.length := by omega
  have hnotL : ∀ (k : ℕ) (hk : k < p.length), s - 1 ≤ k → p[k]'hk ∉ L := by
    intro k hk hks hz
    obtain ⟨j, hj, hjs, he⟩ := mem_take_index hz
    have := hp.nodup.getElem_inj_iff.mp he
    omega
  have hnotR : ∀ (k : ℕ) (hk : k < p.length), k < s + 1 → p[k]'hk ∉ R := by
    intro k hk hks hz
    obtain ⟨i, hi, his, he⟩ := mem_drop_index hz
    have := hp.nodup.getElem_inj_iff.mp he
    omega
  have hPout : ∀ z ∈ P, z ∉ R ∪ L := by
    intro z hz hside
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz | hz
    · subst z
      exact hside.elim (hnotR (s - 1) hsm1lt (by omega)) (hnotL (s - 1) hsm1lt (by omega))
    · rcases hside with hzR | hzL
      · obtain ⟨y, hyL, hzy⟩ := hqleft z hz
        exact hanti hzR hyL hzy
      · obtain ⟨y, hyR, hzy⟩ := hqright z hz
        exact hanti hyR hzL hzy.symm
    · subst z
      exact hside.elim (hnotR s hslt (by omega)) (hnotL s hslt (by omega))
  have hpsRcomp : VertexComplete Gᶜ (p[s - 1]'hsm1lt) R := by
    intro z hzR
    obtain ⟨i, hi, his, hiz⟩ := mem_drop_index hzR
    refine (G.compl_adj _ _).2 ⟨fun he => by
      have := hp.nodup.getElem_inj_iff.mp (he.trans hiz.symm); omega, ?_⟩
    rw [← hiz]
    exact path_not_adj_of_gap hp hsm1lt hi (by omega) (by omega)
  have hptLcomp : VertexComplete Gᶜ (p[s]'hslt) L := by
    intro z hzL
    obtain ⟨j, hj, hjs, hjz⟩ := mem_take_index hzL
    refine (G.compl_adj _ _).2 ⟨fun he => by
      have := hp.nodup.getElem_inj_iff.mp (he.trans hjz.symm); omega, ?_⟩
    rw [← hjz]
    exact path_not_adj_of_gap hp hslt hj (by omega) (by omega)
  have hRuniq : ∀ z ∈ P, (VertexComplete Gᶜ z R ↔ z = p[s - 1]'hsm1lt) := by
    intro z hz
    constructor
    · intro hc
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz | hz
      · exact hz
      · obtain ⟨y, hyR, hzy⟩ := hqright z hz
        exact False.elim ((hc y hyR).2 hzy)
      · subst z
        have hadj := path_adj_succ hp (i := s) (by omega)
        have hmem : p[s + 1]'(by omega) ∈ R :=
          List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega,
            by simp only [List.getElem_drop, Nat.add_zero]⟩
        exact False.elim ((hc (p[s + 1]'(by omega)) hmem).2 hadj)
    · rintro rfl; exact hpsRcomp
  have hLuniq : ∀ z ∈ P, (VertexComplete Gᶜ z L ↔ z = p[s]'hslt) := by
    intro z hz
    constructor
    · intro hc
      simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz | hz
      · subst z
        have hadj := path_adj_succ hp (i := s - 2) (by omega)
        have hmem : p[s - 2]'(by omega) ∈ L :=
          List.mem_take_iff_getElem.mpr ⟨s - 2, by omega, rfl⟩
        have heq : s - 2 + 1 = s - 1 := by omega
        exact False.elim ((hc (p[s - 2]'(by omega)) hmem).2 (by simpa only [heq] using hadj.symm))
      · obtain ⟨y, hyL, hzy⟩ := hqleft z hz
        exact False.elim ((hc y hyL).2 hzy)
      · exact hz
    · rintro rfl; exact hptLcomp
  exact ⟨hPout, hRuniq, hLuniq⟩

/-- Let `p` be an induced path in a Berge graph and let `p[s - 1] :: q ++ [p[s]]` be an antipath
with `q` of odd length at least two, whose internal vertices have neighbours on both sides of `p`.
Then there are two nonadjacent vertices in the complement before `p[s - 1]` that extend `p[s - 1] ::
q` to a path of the complement, or two such vertices after `p[s]` that extend `q ++ [p[s]]`. -/
theorem leap_antipath_cases [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (m n s : ℕ) (p q : List V)
    (hp : IsPathList G p) (hpm : p.length = m)
    (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    (hqn : q.length = n) (hn2 : 2 ≤ n) (hnodd : Odd n)
    (hQ : IsAntipathFrom G (p[s - 1] :: (q ++ [p[s]])) p[s - 1] p[s])
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y) :
    (∃ u ∈ p.take (s - 1), ∃ v ∈ p.take (s - 1),
        ¬ Gᶜ.Adj u v ∧
          IsPathList Gᶜ (u :: ((p[s - 1] :: q) ++ [v]))) ∨
      (∃ w ∈ p.drop (s + 1), ∃ x ∈ p.drop (s + 1),
        ¬ Gᶜ.Adj w x ∧
          IsPathList Gᶜ (w :: ((q ++ [p[s]]) ++ [x]))) := by
  have := Fintype.ofFinite V
  classical
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hnodd; omega
  let L : Set V := {z : V | z ∈ p.take (s - 1)}
  let R : Set V := {z : V | z ∈ p.drop (s + 1)}
  let P : List V := p[s - 1] :: (q ++ [p[s]])
  obtain ⟨hRL, hanti, hRLcomp, hLa, hRa⟩ :=
    sides_complete_and_anticonnected hp hs1 (by omega)
  obtain ⟨hPout, hRuniq, hLuniq⟩ :=
    leap_ends_complete_iff hp hs1 (by omega) hanti hqleft hqright
  have hPeven : Even (pathLength P) := by
    obtain ⟨k, hk⟩ := hnodd
    refine ⟨k + 1, ?_⟩
    simp only [pathLength, List.length_cons, List.length_append, hqn, List.length_nil, zero_add,
      add_tsub_cancel_right, P]
    omega
  have hPpos : 0 < pathLength P := by simp [P, pathLength, hqn]
  have h29 := paths_or_antipaths_of_complete_pair Gᶜ hG.compl R L hRL hRa hLa hRLcomp
    P p[s - 1] p[s] hQ.isAntipathList hPout hPeven hPpos hQ.head?_eq hQ.getLast?_eq hRuniq hLuniq
  rcases h29.1 with hright | hleft | hshort
  · obtain ⟨-, w, hwR, x, hxR, hwx, hpath⟩ := hright
    exact Or.inr ⟨w, hwR, x, hxR, hwx, by simpa [P, List.append_assoc] using hpath⟩
  · obtain ⟨-, u, huL, v, hvL, huv, hpath⟩ := hleft
    have hdrop : P.dropLast = p[s - 1] :: q := by
      simp only [P, ← List.cons_append]
      exact List.dropLast_concat
    rw [hdrop] at hpath
    exact Or.inl ⟨u, huL, v, hvL, huv, by simpa [List.append_assoc] using hpath⟩
  · have : pathLength P = n + 1 := by simp [P, pathLength, hqn]
    omega

end PaperLib.PerfectGraph
