/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import Mathlib.Tactic.Bound
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Paths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# The opposite triangle and a shortest antipath

This file studies a shortest antipath through major vertices of a prism, with ends in one triangle.
It shows that some vertex of the other triangle is complete to the interior of the antipath, and
that the antipath is even with length at least four. It is a step toward showing that such an
antipath cannot exist.

## Main results

* `exists_complete_opposite_and_even_of_shortest_antipath`: the complete vertex and the parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `y` has at least two neighbours among `c 0, c 1, c 2`, then `y` is adjacent to at least one
of any two of them. -/
theorem saturation_forbids_two_misses
    {V : Type*}
    (G : SimpleGraph V) (c : Fin 3 → V) (y : V)
    (hsat : 2 ≤ (({c 0, c 1, c 2} : Set V) ∩ G.neighborSet y).ncard)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : ¬ G.Adj (c i) y) (hj : ¬ G.Adj (c j) y) : False := by
  classical
  have hthird : ∃ k : Fin 3, ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  obtain ⟨k, hk⟩ := hthird
  have hsub : (({c 0, c 1, c 2} : Set V) ∩ G.neighborSet y) ⊆ {c k} := by
    rintro x ⟨hx, hxy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    have hidx : ∃ m : Fin 3, x = c m := by
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨m, rfl⟩ := hidx
    rcases hk m with rfl | rfl | rfl
    · exact (hi hxy.symm).elim
    · exact (hj hxy.symm).elim
    · rfl
  have hsmall := Set.ncard_le_ncard hsub (Set.finite_singleton (c k))
  rw [Set.ncard_singleton] at hsmall
  omega

/-- An antipath between two triangle vertices with interior in major vertices has at least two
interior vertices. -/
private theorem two_le_length_interior_of_major_antipath
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {alpha beta : Fin 3 → V} {R : Fin 3 → List V} {q Q : List V}
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y) : 2 ≤ q.length := by
  by_contra hn
  have hle : q.length ≤ 1 := by omega
  rcases q with _ | ⟨x, t⟩
  · have hlenQ : pathLength Q = 1 := by
      simp only [hQ, pathLength, List.nil_append, List.length_cons, List.length_nil]
    have hc := isPathFrom_ends_adj_of_length_one hQantipath hlenQ
    exact ((G.compl_adj _ _).mp hc).2 (hprism.1 0 1 (by decide))
  · rcases t with _ | ⟨z, t⟩
    · have hxY : x ∈ Y := hqY x List.mem_cons_self
      have hlenQ : Q.length = 3 := by
        simp only [hQ, List.length_cons, List.length_append, List.length_nil]
      have h0 : Q[0]'(by omega) = alpha 0 := by simp only [hQ, List.getElem_cons_zero]
      have h1 : Q[1]'(by omega) = x := by
        simp only [hQ, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
      have h2 : Q[2]'(by omega) = alpha 1 := by
        simp only [hQ, List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_cons_zero]
      have hqx0 : ¬ G.Adj (alpha 0) x := by
        have hc : Gᶜ.Adj (alpha 0) x := by
          rw [← h0, ← h1]
          exact (hQantipath.1.adj_iff (by omega) (by omega)).mpr (by omega)
        exact ((G.compl_adj _ _).mp hc).2
      have hqx1 : ¬ G.Adj (alpha 1) x := by
        have hc : Gᶜ.Adj (alpha 1) x := by
          rw [← h2, ← h1]
          exact (hQantipath.1.adj_iff (by omega) (by omega)).mpr (by omega)
        exact ((G.compl_adj _ _).mp hc).2
      exact saturation_forbids_two_misses G alpha x (hYmajor x hxY).1 0 1 (by decide) hqx0 hqx1
    · simp only [List.length_cons] at hle
      omega

/-- If `beta 0` and `beta 1` each miss a vertex of `q ⊆ Y`, there is a closest pair of misses on
`q` by two distinct vertices of `beta`, with no vertex of `beta` missing any entry between them. -/
theorem exists_closest_opposite_misses_of_two
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {alpha beta : Fin 3 → V} {q : List V}
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hqY : ∀ x ∈ q, x ∈ Y)
    (hb0notq : ¬ VertexComplete G (beta 0) {x : V | x ∈ q})
    (hb1notq : ¬ VertexComplete G (beta 1) {x : V | x ∈ q}) :
    ∃ (i j : Fin 3) (r s : ℕ) (hr : r < q.length) (hs : s < q.length),
      i ≠ j ∧ r < s ∧ ¬ G.Adj (beta i) (q[r]'hr) ∧ ¬ G.Adj (beta j) (q[s]'hs) ∧
      ∀ (k : Fin 3) (t : ℕ) (ht : t < q.length),
        r < t → t < s → G.Adj (beta k) (q[t]'ht) := by
  classical
  let Bad : Fin 3 → ℕ → Prop := fun k t => ∃ ht : t < q.length, ¬ G.Adj (beta k) (q[t]'ht)
  have hbad_of : ∀ k : Fin 3, ¬ VertexComplete G (beta k) {x : V | x ∈ q} → ∃ t, Bad k t := by
    intro k hk
    simp only [VertexComplete, Set.mem_ofPred_eq] at hk
    push Not at hk
    obtain ⟨x, hxq, hxadj⟩ := hk
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hxq
    exact ⟨t, ht, by rwa [htx]⟩
  have hbad_unique : ∀ (i j : Fin 3) (t : ℕ), i ≠ j → Bad i t → Bad j t → False := by
    intro i j t hij ⟨ht, hni⟩ ⟨_, hnj⟩
    exact saturation_forbids_two_misses G beta (q[t]'ht)
      (hYmajor _ (hqY _ (List.getElem_mem ht))).2 i j hij hni hnj
  let Pair : ℕ → Prop := fun e =>
    ∃ (i j : Fin 3) (r s : ℕ), i ≠ j ∧ r < s ∧ s - r = e ∧ Bad i r ∧ Bad j s
  have hpair_exists : ∃ e : ℕ, Pair e := by
    obtain ⟨r0, hr0⟩ := hbad_of 0 hb0notq
    obtain ⟨r1, hr1⟩ := hbad_of 1 hb1notq
    have h01 : r0 ≠ r1 := fun he => hbad_unique 0 1 r0 (by decide) hr0 (he ▸ hr1)
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · exact ⟨r1 - r0, 0, 1, r0, r1, by decide, hlt, rfl, hr0, hr1⟩
    · exact ⟨r0 - r1, 1, 0, r1, r0, by decide, hgt, rfl, hr1, hr0⟩
  let d : ℕ := Nat.find hpair_exists
  obtain ⟨i, j, r, s, hij, hrs, hdist, ⟨hrlt, hnibr⟩, ⟨hslt, hnibs⟩⟩ := Nat.find_spec hpair_exists
  have hbr : Bad i r := ⟨hrlt, hnibr⟩
  have hbs : Bad j s := ⟨hslt, hnibs⟩
  refine ⟨i, j, r, s, hrlt, hslt, hij, hrs, hnibr, hnibs, ?_⟩
  intro k t ht hrt hts
  by_contra hni
  have hbt : Bad k t := ⟨ht, hni⟩
  by_cases hki : k = i
  · subst k
    have hle := Nat.find_min' hpair_exists ⟨i, j, t, s, hij, hts, rfl, hbt, hbs⟩
    omega
  · have hle := Nat.find_min' hpair_exists
      ⟨i, k, r, t, fun he => hki he.symm, hrt, rfl, hbr, hbt⟩
    omega

/-- If no vertex of the opposite triangle is complete to `q`, there is a closest pair of misses
on `q` by two distinct vertices of that triangle, and it cannot span all of `q`. -/
private theorem exists_closest_opposite_misses
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {alpha beta : Fin 3 → V} {q : List V}
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hqY : ∀ x ∈ q, x ∈ Y)
    (hnone : ∀ k : Fin 3, ¬ VertexComplete G (beta k) {x : V | x ∈ q}) :
    ∃ (i j : Fin 3) (r s : ℕ) (hr : r < q.length) (hs : s < q.length),
      i ≠ j ∧ r < s ∧ ¬ G.Adj (beta i) (q[r]'hr) ∧ ¬ G.Adj (beta j) (q[s]'hs) ∧
      (∀ (k : Fin 3) (t : ℕ) (ht : t < q.length),
        r < t → t < s → G.Adj (beta k) (q[t]'ht)) ∧
      ¬ (r = 0 ∧ s = q.length - 1) := by
  classical
  obtain ⟨i, j, r, s, hr, hs, hij, hrs, hnir, hnjs, hbetween⟩ :=
    exists_closest_opposite_misses_of_two hYmajor hqY (hnone 0) (hnone 1)
  refine ⟨i, j, r, s, hr, hs, hij, hrs, hnir, hnjs, hbetween, ?_⟩
  rintro ⟨hr0, hsend⟩
  -- the third vertex of the triangle misses some `q[t]`, and `t` lies strictly between `r` and `s`
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  obtain ⟨t, ht, hkt⟩ : ∃ t, ∃ ht : t < q.length, ¬ G.Adj (beta k) (q[t]'ht) := by
    by_contra hcon
    push Not at hcon
    refine hnone k fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hcon t ht
  have hsat := saturation_forbids_two_misses G beta (q[t]'ht)
    (hYmajor _ (hqY _ (List.getElem_mem ht))).2
  have htr : t ≠ r := fun h => by subst h; exact hsat k i hki hkt hnir
  have hts : t ≠ s := fun h => by subst h; exact hsat k j hkj hkt hnjs
  exact hkt (hbetween k t ht (by omega) (by omega))

/-- A closest pair of misses on `q` by `beta i` and `beta j` yields an antipath between them
whose interior is the slice of `q` between the two indices. -/
theorem isAntipathFrom_slice_of_closest_misses
    {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {alpha beta : Fin 3 → V} {R : Fin 3 → List V} {q Q : List V}
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    {i j : Fin 3} {r s : ℕ} (hr : r < q.length) (hs : s < q.length)
    (hij : i ≠ j) (hrs : r < s)
    (hnibr : ¬ G.Adj (beta i) (q[r]'hr)) (hnibs : ¬ G.Adj (beta j) (q[s]'hs))
    (hbetween : ∀ (k : Fin 3) (t : ℕ) (ht : t < q.length),
      r < t → t < s → G.Adj (beta k) (q[t]'ht)) :
    IsAntipathFrom G (beta i :: ((q.drop r).take (s - r + 1) ++ [beta j])) (beta i) (beta j) ∧
      ∀ x ∈ interior (beta i :: ((q.drop r).take (s - r + 1) ++ [beta j])), x ∈ Y := by
  have hbeta_notY : ∀ k : Fin 3, beta k ∉ Y := fun k =>
    hRoutside k (beta k) (isPathFrom_ends_mem (formPrism_path hprism k)).2
  have hqpath : IsPathList Gᶜ q := by
    have hslice := isPathList_slice hQantipath.1 (i := 1) (j := q.length) (by omega)
      (by simp only [hQ, List.length_cons, List.length_append, List.length_nil]; omega)
    have hlen : q.length - 1 + 1 = q.length := by omega
    rw [hlen] at hslice
    have hdrop : (Q.drop 1).take q.length = q := by
      rw [hQ, List.drop_one, List.tail_cons, List.take_left]
    rwa [hdrop] at hslice
  have hp : IsPathFrom Gᶜ ((q.drop r).take (s - r + 1)) (q[r]'hr) (q[s]'hs) :=
    isPathFrom_slice hqpath hrs hs
  have hnot_mem_slice : ∀ k : Fin 3, beta k ∉ (q.drop r).take (s - r + 1) := by
    intro k hx
    obtain ⟨u, hu, -, -, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hx
    exact hbeta_notY k (hux ▸ hqY _ (List.getElem_mem hu))
  have hS : IsAntipathFrom G
      (beta i :: ((q.drop r).take (s - r + 1) ++ [beta j])) (beta i) (beta j) := by
    unfold IsAntipathFrom
    refine isPathFrom_cons_concat hp ?_ ?_ ?_ (hprism.2.1 i j hij).ne
      (hnot_mem_slice i) (hnot_mem_slice j) ?_ ?_
    · exact (G.compl_adj _ _).mpr
        ⟨fun h => hbeta_notY i (h ▸ hqY _ (List.getElem_mem hr)), hnibr⟩
    · exact (G.compl_adj _ _).mpr
        ⟨fun h => hbeta_notY j (h ▸ hqY _ (List.getElem_mem hs)), hnibs⟩
    · intro hc
      exact ((G.compl_adj _ _).mp hc).2 (hprism.2.1 i j hij)
    · intro x hx hxne hcx
      have hni : ¬ G.Adj (beta i) x := ((G.compl_adj _ _).mp hcx).2
      obtain ⟨u, hu, hru, hus, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hx
      by_cases hur : u = r
      · subst u
        exact hxne hux.symm
      by_cases hus' : u = s
      · subst u
        exact saturation_forbids_two_misses G beta (q[s]'hs)
          (hYmajor _ (hqY _ (List.getElem_mem hs))).2 i j hij (hux ▸ hni) hnibs
      · exact hni (hux ▸ hbetween i u hu (by omega) (by omega))
    · intro x hx hxne hcx
      have hni : ¬ G.Adj (beta j) x := ((G.compl_adj _ _).mp hcx).2
      obtain ⟨u, hu, hru, hus, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hx
      by_cases hus' : u = s
      · subst u
        exact hxne hux.symm
      by_cases hur : u = r
      · subst u
        exact saturation_forbids_two_misses G beta (q[r]'hr)
          (hYmajor _ (hqY _ (List.getElem_mem hr))).2 i j hij hnibr (hux ▸ hni)
      · exact hni (hux ▸ hbetween j u hu (by omega) (by omega))
  refine ⟨hS, ?_⟩
  intro x hx
  have hxp : x ∈ (q.drop r).take (s - r + 1) := by
    simpa only [interior, List.tail_cons, List.dropLast_concat] using hx
  obtain ⟨u, hu, -, -, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hxp
  exact hux ▸ hqY _ (List.getElem_mem hu)

/-- When all rungs of a prism have length at least two, no vertex of the second triangle is
adjacent to any vertex of the first triangle. -/
private theorem nonadj_opposite_of_rungs_gt_one
    {V : Type*} {G : SimpleGraph V} {alpha beta : Fin 3 → V} {R : Fin 3 → List V}
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRlength : ∀ i, 1 < pathLength (R i)) (i j : Fin 3) :
    ¬ G.Adj (beta i) (alpha j) := by
  obtain ⟨-, -, hdisj, -⟩ := id hprism
  have hbeta_mem : beta i ∈ R i := (isPathFrom_ends_mem (formPrism_path hprism i)).2
  by_cases hij : i = j
  · subst j
    intro hadj
    have hlen : 2 ≤ pathLength (R i) := by have := hRlength i; omega
    exact not_adj_of_two_le_pathLength (formPrism_path hprism i) hlen hadj.symm
  · intro hadj
    have hcross := formPrism_cross hprism (i := j) (j := i) (fun h => hij h.symm)
      (alpha j) (isPathFrom_ends_mem (formPrism_path hprism j)).1 (beta i) hbeta_mem
    rcases (hcross.mp hadj.symm) with ⟨-, hv⟩ | ⟨hu, -⟩
    · exact hdisj i i hv.symm
    · exact hdisj j j hu

/-- Let `G` be Berge with a prism whose rungs have length more than one, and let `Y` be a set of
major vertices off the rungs. Let `Q` be an antipath from `α 0` to `α 1` with interior `q` in `Y`,
where neither end is `Y`-complete, and suppose `Q` is a shortest antipath with interior in `Y`
between two vertices of one triangle that are not `Y`-complete. Then some `β i` is complete to `q`,
and `Q` is even with length at least four. -/
theorem exists_complete_opposite_and_even_of_shortest_antipath
    {V : Type*}
    (G : SimpleGraph V) (hG : IsBerge G) (Y : Set V)
    (alpha beta : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hRlength : ∀ i, 1 < pathLength (R i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    (hminimal : ∀ (u v : V) (S : List V),
      u ≠ v →
      ((u ∈ ({alpha 0, alpha 1, alpha 2} : Set V) ∧
          v ∈ ({alpha 0, alpha 1, alpha 2} : Set V)) ∨
        (u ∈ ({beta 0, beta 1, beta 2} : Set V) ∧
          v ∈ ({beta 0, beta 1, beta 2} : Set V))) →
      ¬ VertexComplete G u Y →
      ¬ VertexComplete G v Y →
      IsAntipathFrom G S u v →
      (∀ x ∈ interior S, x ∈ Y) →
      pathLength Q ≤ pathLength S) :
    (∃ i : Fin 3, VertexComplete G (beta i) {x : V | x ∈ q}) ∧
      4 ≤ pathLength Q ∧ Even (pathLength Q) := by
  classical
  obtain ⟨-, hbTri, hdisj, -⟩ := id hprism
  have hq_len_two : 2 ≤ q.length :=
    two_le_length_interior_of_major_antipath hprism hYmajor hQ hQantipath hqY
  have hQlen : pathLength Q = q.length + 1 := by
    simp only [hQ, pathLength, List.length_cons, List.length_append, List.length_nil]
    omega
  have hQ_len_four : 4 ≤ Q.length := by
    simp only [hQ, List.length_cons, List.length_append, List.length_nil]
    omega
  have hex : ∃ i : Fin 3, VertexComplete G (beta i) {x : V | x ∈ q} := by
    by_contra hnone
    push Not at hnone
    obtain ⟨i, j, r, s, hr, hs, hij, hrs, hnibr, hnibs, hbetween, hproper⟩ :=
      exists_closest_opposite_misses hYmajor hqY hnone
    obtain ⟨hS, hSint⟩ := isAntipathFrom_slice_of_closest_misses hprism hRoutside hYmajor
      hQ hQantipath hqY hr hs hij hrs hnibr hnibs hbetween
    have hbeta_tri : ∀ k : Fin 3, beta k ∈ ({beta 0, beta 1, beta 2} : Set V) := by
      intro k
      fin_cases k
      · exact Set.mem_insert (beta 0) _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert (beta 1) _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (beta 2)))
    have hbeta_notY : ∀ k : Fin 3, ¬ VertexComplete G (beta k) Y :=
      fun k hk => hnone k (fun x hx => hk x (hqY x hx))
    have hmin := hminimal (beta i) (beta j)
      (beta i :: ((q.drop r).take (s - r + 1) ++ [beta j]))
      (hbTri i j hij).ne (Or.inr ⟨hbeta_tri i, hbeta_tri j⟩)
      (hbeta_notY i) (hbeta_notY j) hS hSint
    have hSlen : pathLength (beta i :: ((q.drop r).take (s - r + 1) ++ [beta j])) = s - r + 2 := by
      rw [pathLength_cons_append_singleton, length_slice q (le_of_lt hrs) hs]
    have hshortlen : s - r + 2 < q.length + 1 := by
      by_contra hn
      exact hproper ⟨by omega, by omega⟩
    omega
  obtain ⟨i, hi⟩ := hex
  have hbeta_notY : beta i ∉ Y :=
    hRoutside i (beta i) (isPathFrom_ends_mem (formPrism_path hprism i)).2
  have hbeta_notQ : beta i ∉ Q := by
    intro hmem
    simp only [hQ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with hba | hq | hbb
    · exact hdisj 0 i hba.symm
    · exact hbeta_notY (hqY _ hq)
    · exact hdisj 1 i hbb.symm
  have hbeta_int : ∀ x ∈ interior Q, G.Adj (beta i) x := by
    intro x hx
    rw [hQ] at hx
    simp only [interior, List.tail_cons, List.dropLast_concat] at hx
    exact hi x hx
  obtain ⟨k, hk⟩ := even_length_of_antipath_closed_by_vertex hG hQantipath hQ_len_four
    hbeta_notQ (fun h => hdisj 0 i h.symm) (fun h => hdisj 1 i h.symm)
    (nonadj_opposite_of_rungs_gt_one hprism hRlength i 0)
    (nonadj_opposite_of_rungs_gt_one hprism hRlength i 1) hbeta_int
  have heven : Even (pathLength Q) := by
    refine ⟨k - 1, ?_⟩
    rw [length_eq_pathLength_add_one hQantipath.1] at hk
    omega
  refine ⟨⟨i, hi⟩, ?_, heven⟩
  rcases heven with ⟨m, hm⟩
  omega

end PaperLib.PerfectGraph
