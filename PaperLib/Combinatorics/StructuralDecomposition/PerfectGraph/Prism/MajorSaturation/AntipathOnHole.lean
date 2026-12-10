/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.OppositeTriangle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.ThirdTriangleVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.AntipathOnHole
import Mathlib.Tactic.TypeStar

/-!
# A shortest antipath through major vertices cannot exist

This file proves that there is no shortest antipath through major vertices of a prism with both ends
in one triangle. The opposite triangle has a vertex complete to the interior, and the third vertex
of the first triangle is complete to it too. Together with a hole through the prism, this
contradicts the result that only one vertex can be complete to an antipath on a hole.

## Main results

* `false_of_shortest_major_antipath_of_hole`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Whether `x` is complete to `q` with either the last or the first vertex removed. -/
private def truncated_interior_candidate {V : Type*}
    (G : SimpleGraph V) (x : V) (q : List V) : Prop :=
  VertexComplete G x {v : V | v ∈ q.dropLast} ∨
    VertexComplete G x {v : V | v ∈ q.tail}

/-- The ends of an antipath `a :: (q ++ [b])` are complete to `q.tail` and `q.dropLast`. -/
private theorem antipath_ends_complete_to_truncated_interior
    {V : Type*} {G : SimpleGraph V} {a b : V} {q Q : List V}
    (hshape : Q = a :: (q ++ [b])) (hQ : IsAntipathFrom G Q a b) :
    VertexComplete G a {x : V | x ∈ q.tail} ∧
      VertexComplete G b {x : V | x ∈ q.dropLast} := by
  classical
  subst Q
  obtain ⟨hQpath, hQhead, hQlast⟩ := hQ
  obtain ⟨-, hQnd, -⟩ := id hQpath
  have hQlen : (a :: (q ++ [b])).length = q.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  constructor
  · intro x hx
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_tail] at ht
    have hpos : t + 2 < (a :: (q ++ [b])).length := by omega
    have h0 : (a :: (q ++ [b]))[0]'(by omega) = a := getElem_zero_of_head? hQhead (by omega)
    have he : (a :: (q ++ [b]))[t + 2]'hpos = x := by
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega)]
      simpa only [List.getElem_tail] using htx
    have hne : a ≠ x := by
      rw [← h0, ← he]
      intro hc
      have hind := hQnd.getElem_inj_iff.mp hc
      omega
    have hncomp : ¬ Gᶜ.Adj a x := by
      rw [← h0, ← he, path_adj_iff hQpath (by omega) hpos]
      omega
    by_contra hn
    exact hncomp ((G.compl_adj a x).mpr ⟨hne, hn⟩)
  · intro x hx
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_dropLast] at ht
    have hpos : t + 1 < (a :: (q ++ [b])).length := by omega
    have hlastpos : (a :: (q ++ [b])).length - 1 < (a :: (q ++ [b])).length := by omega
    have he : (a :: (q ++ [b]))[t + 1]'hpos = x := by
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega)]
      simpa only [List.getElem_dropLast] using htx
    have hb : (a :: (q ++ [b]))[(a :: (q ++ [b])).length - 1]'hlastpos = b :=
      getElem_last_of_getLast? hQlast (by omega)
    have hne : b ≠ x := by
      rw [← hb, ← he]
      intro hc
      have hind := hQnd.getElem_inj_iff.mp hc
      omega
    have hncomp : ¬ Gᶜ.Adj b x := by
      rw [← hb, ← he, path_adj_iff hQpath hlastpos hpos]
      omega
    by_contra hn
    exact hncomp ((G.compl_adj b x).mpr ⟨hne, hn⟩)

/-- The end of an induced path with at least three vertices differs from its index-`1` vertex. -/
private theorem end_ne_getElem_one_of_isPathFrom
    {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hlen : 3 ≤ p.length) :
    v ≠ p[1]'(by omega) := by
  obtain ⟨⟨-, hnd, -⟩, -, hlast⟩ := hp
  intro he
  have hget := getElem_last_of_getLast? hlast (by omega)
  have helem : p[p.length - 1]'(by omega) = p[1]'(by omega) := by rw [hget, he]
  have hind := hnd.getElem_inj_iff.mp helem
  omega

/-- The hole formed by the first two rungs of a long prism has length at least six, starts with
`a 0, a 1`, and has `a 2` anticomplete to the remaining vertices. -/
private theorem prism_hole_first_two_rungs
    {V : Type*} {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hp : FormPrism G a b (R 0) (R 1) (R 2))
    (hRlen : ∀ i, 1 < pathLength (R i)) :
    let hlen : ∀ i, 3 ≤ (R i).length := fun i => by
      have heq := length_eq_pathLength_add_one (formPrism_path hp i).1
      have hh := hRlen i
      omega
    let p3 : V := (R 1)[1]'(by have := hlen 1; omega)
    let pm : V := (R 0)[1]'(by have := hlen 0; omega)
    let rest : List V := (R 1).drop 2 ++ (R 0).tail.reverse
    let C : List V := a 0 :: (R 1 ++ (R 0).tail.reverse)
    IsHoleList G C ∧ 6 ≤ holeLength C ∧
      C = a 0 :: a 1 :: p3 :: rest ∧ C.getLast? = some pm ∧
      R 1 = a 1 :: p3 :: (R 1).drop 2 ∧
      VertexAnticomplete G (a 2) {x : V | x ∈ C.drop 2} := by
  have hpath : ∀ i, IsPathFrom G (R i) (a i) (b i) := formPrism_path hp
  have hlen : ∀ i, 3 ≤ (R i).length := fun i => by
    have heq := length_eq_pathLength_add_one (hpath i).1
    have hh := hRlen i
    omega
  obtain ⟨-, -, hdisj, -⟩ := id hp
  let p3 : V := (R 1)[1]'(by have := hlen 1; omega)
  let pm : V := (R 0)[1]'(by have := hlen 0; omega)
  let rest : List V := (R 1).drop 2 ++ (R 0).tail.reverse
  let C : List V := a 0 :: (R 1 ++ (R 0).tail.reverse)
  have ht1 : (R 1).tail = p3 :: (R 1).drop 2 := by
    rw [← List.drop_one]
    exact List.drop_eq_getElem_cons (by have := hlen 1; omega)
  have hs1 : R 1 = a 1 :: p3 :: (R 1).drop 2 := by
    calc R 1 = a 1 :: (R 1).tail := (List.cons_head?_tail (hpath 1).2.1).symm
      _ = a 1 :: p3 :: (R 1).drop 2 := by rw [ht1]
  have hCdef : C = a 0 :: a 1 :: p3 :: rest :=
    congrArg (fun l => a 0 :: (l ++ (R 0).tail.reverse)) hs1
  have htail0 : (R 0).tail ≠ [] := by
    intro he
    have heq : (R 0).length = 1 := by
      rw [← List.cons_head?_tail (hpath 0).2.1, he]
      rfl
    have := hlen 0
    omega
  have hpm : C.getLast? = some pm := by
    have hCrewrite : C = (a 0 :: R 1) ++ (R 0).tail.reverse := rfl
    have hrevne : (R 0).tail.reverse ≠ [] := List.reverse_ne_nil_iff.mpr htail0
    rw [hCrewrite, List.getLast?_append_of_ne_nil _ hrevne, List.getLast?_reverse,
      List.head?_tail, List.getElem?_eq_getElem (by have := hlen 0; omega)]
  have hbase : IsHoleList G ((R 0).reverse ++ R 1) := by
    refine glue_hole (isPathFrom_reverse (hpath 0)) (hpath 1) ?_ ?_ ?_
    · intro x hx hx1
      exact formPrism_disjoint hp (i := 0) (j := 1) (by decide) x (List.mem_reverse.mp hx) hx1
    · intro x hx y hy
      exact formPrism_cross hp (i := 0) (j := 1) (by decide) x (List.mem_reverse.mp hx) y hy
    · have h0 := hlen 0
      have h1 := hlen 1
      simp only [List.length_reverse]
      omega
  have hrot : ((R 0).reverse ++ R 1).rotate ((R 0).length - 1) = C := by
    have hs : a 0 :: (R 0).tail = R 0 := List.cons_head?_tail (hpath 0).2.1
    have hr : (R 0).reverse = (R 0).tail.reverse ++ [a 0] :=
      (congrArg List.reverse hs.symm).trans List.reverse_cons
    have htail_len : (R 0).tail.reverse.length = (R 0).length - 1 := by
      rw [List.length_reverse, List.length_tail]
    rw [List.rotate_eq_drop_append_take]
    · rw [hr, List.append_assoc, ← htail_len,
        List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
        List.take_left]
      rfl
    · rw [List.length_append, List.length_reverse]
      have := hlen 0
      omega
  have hC : IsHoleList G C := by
    rw [← hrot]
    exact isHoleList_rotate hbase ((R 0).length - 1)
  have hC6 : 6 ≤ holeLength C := by
    have h0 := hlen 0
    have h1 := hlen 1
    simp only [holeLength, C, List.length_cons, List.length_append, List.length_reverse,
      List.length_tail]
    omega
  have ha2C : VertexAnticomplete G (a 2) {x : V | x ∈ C.drop 2} := by
    intro x hx
    have hxTail : x ∈ p3 :: rest := by
      rw [hCdef] at hx
      exact hx
    have hnd : (a 0 :: a 1 :: p3 :: rest).Nodup := hCdef ▸ hC.2.1
    have ha0not : a 0 ∉ a 1 :: p3 :: rest := (List.nodup_cons.mp hnd).1
    have ha1not : a 1 ∉ p3 :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hxne0 : x ≠ a 0 := fun he => ha0not (he ▸ List.mem_cons_of_mem _ hxTail)
    have hxne1 : x ≠ a 1 := fun he => ha1not (he ▸ hxTail)
    have hxC : x ∈ C := List.mem_of_mem_drop hx
    have hxpaths : x ∈ R 0 ∨ x ∈ R 1 := by
      simp only [C, List.mem_cons, List.mem_append, List.mem_reverse] at hxC
      rcases hxC with he | hx1 | hx0
      · exact (hxne0 he).elim
      · exact Or.inr hx1
      · exact Or.inl (List.mem_of_mem_tail hx0)
    intro hadj
    rcases hxpaths with hx0 | hx1
    · rcases (formPrism_cross hp (i := 2) (j := 0) (by decide)
          (a 2) (mem_of_head?_eq_some (hpath 2).2.1) x hx0).mp hadj with ⟨-, he⟩ | ⟨he, -⟩
      · exact hxne0 he
      · exact hdisj 2 2 he
    · rcases (formPrism_cross hp (i := 2) (j := 1) (by decide)
          (a 2) (mem_of_head?_eq_some (hpath 2).2.1) x hx1).mp hadj with ⟨-, he⟩ | ⟨he, -⟩
      · exact hxne1 he
      · exact hdisj 2 2 he
  exact ⟨hC, hC6, hCdef, hpm, hs1, ha2C⟩

/-- In a Berge graph with a long prism and an even antipath of length at least four between `a 0`
and `a 1` whose interior is dominated by `a 2`, neither `b 0` nor `b 1` dominates a truncated
interior. -/
private theorem long_prism_forbids_opposite_ends
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hp : FormPrism G a b (R 0) (R 1) (R 2))
    (hRlen : ∀ i, 1 < pathLength (R i))
    (hQshape : Q = a 0 :: (q ++ [a 1]))
    (hQa : IsAntipathFrom G Q (a 0) (a 1))
    (hQ4 : 4 ≤ pathLength Q) (hQeven : Even (pathLength Q))
    (ha2q : VertexComplete G (a 2) {x : V | x ∈ q}) :
    ¬ truncated_interior_candidate G (b 0) q ∧
      ¬ truncated_interior_candidate G (b 1) q := by
  have := Fintype.ofFinite V
  classical
  have hpath : ∀ i, IsPathFrom G (R i) (a i) (b i) := formPrism_path hp
  have hlen : ∀ i, 3 ≤ (R i).length := fun i => by
    have heq := length_eq_pathLength_add_one (hpath i).1
    have hh := hRlen i
    omega
  obtain ⟨haTri, -, hdisj, -⟩ := id hp
  let p3 : V := (R 1)[1]'(by have := hlen 1; omega)
  let pm : V := (R 0)[1]'(by have := hlen 0; omega)
  let rest : List V := (R 1).drop 2 ++ (R 0).tail.reverse
  let C : List V := a 0 :: (R 1 ++ (R 0).tail.reverse)
  obtain ⟨hC, hC6, hCdef, hpm, hs1, ha2C⟩ := prism_hole_first_two_rungs hp hRlen
  have ha2Q : VertexComplete G (a 2) {x : V | x ∈ Q} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, hQshape, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact haTri 2 0 (by decide)
    · exact ha2q x hx
    · exact haTri 2 1 (by decide)
  have huniq := unique_complete_vertex_of_antipath_on_hole G hG C (a 0) (a 1) p3 pm rest
    hC hC6 hCdef hpm q Q hQshape hQa hQ4 hQeven (a 2) ha2Q ha2C
  have hb0mem : b 0 ∈ R 0 := mem_of_getLast?_eq_some (hpath 0).2.2
  have hb1mem : b 1 ∈ R 1 := mem_of_getLast?_eq_some (hpath 1).2.2
  have hb0nepm : b 0 ≠ pm := end_ne_getElem_one_of_isPathFrom (hpath 0) (hlen 0)
  have hb1nep3 : b 1 ≠ p3 := end_ne_getElem_one_of_isPathFrom (hpath 1) (hlen 1)
  have hb0tail : b 0 ∈ (R 0).tail := by
    have hm := hb0mem
    rw [← List.cons_head?_tail (hpath 0).2.1] at hm
    rcases List.mem_cons.mp hm with he | he
    · exact (hdisj 0 0 he.symm).elim
    · exact he
  have hb1drop : b 1 ∈ (R 1).drop 2 := by
    rw [hs1] at hb1mem
    simp only [List.mem_cons] at hb1mem
    rcases hb1mem with he | he | he
    · exact (hdisj 1 1 he.symm).elim
    · exact (hb1nep3 he).elim
    · exact he
  have hb0Drop : b 0 ∈ C.drop 2 := by
    dsimp only [C]
    rw [hCdef]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_reverse.mpr hb0tail))
  have hb1Drop : b 1 ∈ C.drop 2 := by
    dsimp only [C]
    rw [hCdef]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hb1drop)
  have hb0nep3 : b 0 ≠ p3 := fun he =>
    formPrism_disjoint hp (i := 0) (j := 1) (by decide) (b 0) hb0mem
      (he ▸ List.getElem_mem (by have := hlen 1; omega))
  have hb1nepm : b 1 ≠ pm := fun he =>
    formPrism_disjoint hp (i := 1) (j := 0) (by decide) (b 1) hb1mem
      (he ▸ List.getElem_mem (by have := hlen 0; omega))
  constructor
  · intro hc
    rcases huniq.2 (b 0) hb0Drop hc with he | he
    · exact hb0nep3 he
    · exact hb0nepm he
  · intro hc
    rcases huniq.2 (b 1) hb1Drop hc with he | he
    · exact hb1nep3 he
    · exact hb1nepm he

/-- If `beta 0` and `beta 1` each miss a vertex of `q ⊆ Y`, there is a closest pair of misses on
`q` by two distinct vertices of `beta`, with no vertex of `beta` missing any entry between them. -/
private theorem exists_closest_opposite_misses_of_two
    {V : Type*} [Finite V] {G : SimpleGraph V} {Y : Set V}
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

/-- A closest pair of misses on `q` by `beta i` and `beta j` yields an antipath between them
with interior in `Y`. -/
private theorem isAntipathFrom_slice_of_closest_pair
    {V : Type*} [Finite V] {G : SimpleGraph V} {Y : Set V}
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
    let sl : List V := (q.drop r).take (s - r + 1)
    let S : List V := beta i :: (sl ++ [beta j])
    IsAntipathFrom G S (beta i) (beta j) ∧ ∀ x ∈ interior S, x ∈ Y := by
  have hbeta_notY : ∀ k : Fin 3, beta k ∉ Y := fun k =>
    hRoutside k (beta k) (mem_of_getLast?_eq_some (formPrism_path hprism k).2.2)
  have hqpath : IsPathList Gᶜ q := by
    have hslice := isPathList_slice hQantipath.1 (i := 1) (j := q.length) (by omega)
      (by simp only [hQ, List.length_cons, List.length_append, List.length_nil]; omega)
    have hlen : q.length - 1 + 1 = q.length := by omega
    rw [hlen] at hslice
    have hdrop : (Q.drop 1).take q.length = q := by
      rw [hQ, List.drop_one, List.tail_cons, List.take_left]
    rwa [hdrop] at hslice
  let sl : List V := (q.drop r).take (s - r + 1)
  have hslpath : IsPathFrom Gᶜ sl (q[r]'hr) (q[s]'hs) := isPathFrom_slice hqpath hrs hs
  have hnot_mem_sl : ∀ k : Fin 3, beta k ∉ sl := by
    intro k hx
    obtain ⟨u, hu, -, -, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hx
    exact hbeta_notY k (hux ▸ hqY _ (List.getElem_mem hu))
  have hS : IsAntipathFrom G (beta i :: (sl ++ [beta j])) (beta i) (beta j) := by
    unfold IsAntipathFrom
    refine isPathFrom_cons_concat hslpath ?_ ?_ ?_ (hprism.2.1 i j hij).ne
      (hnot_mem_sl i) (hnot_mem_sl j) ?_ ?_
    · exact (G.compl_adj _ _).mpr
        ⟨fun he => hbeta_notY i (he ▸ hqY _ (List.getElem_mem hr)), hnibr⟩
    · exact (G.compl_adj _ _).mpr
        ⟨fun he => hbeta_notY j (he ▸ hqY _ (List.getElem_mem hs)), hnibs⟩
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
  have hxsl : x ∈ sl := by
    simpa only [interior, List.tail_cons, List.dropLast_concat] using hx
  obtain ⟨u, hu, -, -, hux⟩ := (mem_slice_iff q (le_of_lt hrs) hs).mp hxsl
  exact hux ▸ hqY _ (List.getElem_mem hu)

/-- Let `G` be Berge with a prism whose rungs have length more than one, and let `Y` be a set of
major vertices off the rungs. Let `Q` be an antipath from `α 0` to `α 1` with interior `q` in `Y`,
where neither end is `Y`-complete, and suppose `Q` is a shortest antipath with interior in `Y`
between two vertices of one triangle that are not `Y`-complete. Then we have a contradiction. The
proof uses a hole through the prism and the result on complete vertices of antipaths on holes. -/
theorem false_of_shortest_major_antipath_of_hole
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (Y : Set V)
    (alpha beta : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hRlength : ∀ i, 1 < pathLength (R i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    (halpha0 : ¬ VertexComplete G (alpha 0) Y)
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
    False := by
  have := Fintype.ofFinite V
  classical
  have ha2q := vertexComplete_third_of_shortest_antipath G Y alpha beta R q Q
    hprism hRoutside hYmajor hQ hQantipath hqY halpha0 hminimal
  obtain ⟨⟨m, hmq⟩, hQ4, hQeven⟩ :=
    exists_complete_opposite_and_even_of_shortest_antipath G hG Y alpha beta R q Q
      hprism hRoutside hRlength hYmajor hQ hQantipath hqY hminimal
  have hbnot := long_prism_forbids_opposite_ends G hG alpha beta R q Q hprism hRlength hQ
    hQantipath hQ4 hQeven ha2q
  have hb0notq : ¬ VertexComplete G (beta 0) {x : V | x ∈ q} := fun hc =>
    hbnot.1 (Or.inl fun x hx => hc x (List.mem_of_mem_dropLast hx))
  have hb1notq : ¬ VertexComplete G (beta 1) {x : V | x ∈ q} := fun hc =>
    hbnot.2 (Or.inl fun x hx => hc x (List.mem_of_mem_dropLast hx))
  have hb2q : VertexComplete G (beta 2) {x : V | x ∈ q} := by
    rcases fin3_cases m with rfl | rfl | rfl
    · exact (hb0notq hmq).elim
    · exact (hb1notq hmq).elim
    · exact hmq
  obtain ⟨i, j, r, s, hrlt, hslt, hij, hrs, hnibr, hnibs, hbetween⟩ :=
    exists_closest_opposite_misses_of_two hYmajor hqY hb0notq hb1notq
  let sl : List V := (q.drop r).take (s - r + 1)
  let S : List V := beta i :: (sl ++ [beta j])
  obtain ⟨hS, hSint⟩ := isAntipathFrom_slice_of_closest_pair hprism hRoutside hYmajor
    hQ hQantipath hqY hrlt hslt hij hrs hnibr hnibs hbetween
  have hbeta_tri : ∀ k : Fin 3, beta k ∈ ({beta 0, beta 1, beta 2} : Set V) := by
    intro k
    fin_cases k
    · exact Set.mem_insert (beta 0) _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert (beta 1) _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (beta 2)))
  have hmin := hminimal (beta i) (beta j) S (hprism.2.1 i j hij).ne
    (Or.inr ⟨hbeta_tri i, hbeta_tri j⟩)
    (fun hc => hnibr (hc _ (hqY _ (List.getElem_mem hrlt))))
    (fun hc => hnibs (hc _ (hqY _ (List.getElem_mem hslt)))) hS hSint
  have hSlen : pathLength S = s - r + 2 := by
    dsimp only [S, sl]
    rw [pathLength_cons_append_singleton, length_slice q (le_of_lt hrs) hslt]
  have hQlen : pathLength Q = q.length + 1 := by
    simp only [hQ, pathLength, List.length_cons, List.length_append, List.length_nil]
    omega
  have hr0 : r = 0 := by omega
  have hslast : s = q.length - 1 := by omega
  have hslice : sl = q := by
    dsimp only [sl]
    rw [hr0, List.drop_zero, hslast]
    have he : q.length - 1 - 0 + 1 = q.length := by omega
    rw [he, List.take_length]
  have hSshape : S = beta i :: (q ++ [beta j]) := by dsimp only [S]; rw [hslice]
  have hlenEq : pathLength S = pathLength Q := by omega
  have hS4 : 4 ≤ pathLength S := hlenEq ▸ hQ4
  have hSeven : Even (pathLength S) := hlenEq ▸ hQeven
  have hi2 : i ≠ 2 := fun he => hnibr (he ▸ hb2q _ (List.getElem_mem hrlt))
  have hj2 : j ≠ 2 := fun he => hnibs (he ▸ hb2q _ (List.getElem_mem hslt))
  let RR : Fin 3 → List V := fun k => (R k).reverse
  have hswap' : FormPrism G beta alpha (RR 0) (RR 1) (RR 2) := formPrism_swap hprism
  have hRRlen : ∀ k, 1 < pathLength (RR k) := fun k => by
    rw [pathLength_reverse]
    exact hRlength k
  obtain ⟨ha0tail, -⟩ := antipath_ends_complete_to_truncated_interior hQ hQantipath
  rcases fin3_cases i with rfl | rfl | rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact (long_prism_forbids_opposite_ends G hG beta alpha RR q S hswap' hRRlen
        hSshape hS hS4 hSeven hb2q).1 (Or.inr ha0tail)
    · exact (hj2 rfl).elim
  · rcases fin3_cases j with rfl | rfl | rfl
    · have hSrev : IsAntipathFrom G S.reverse (beta 0) (beta 1) := isPathFrom_reverse hS
      have hrevshape : S.reverse = beta 0 :: (q.reverse ++ [beta 1]) := by
        rw [hSshape, List.reverse_cons, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons_append]
      have hb2qrev : VertexComplete G (beta 2) {x : V | x ∈ q.reverse} :=
        fun x hx => hb2q x (List.mem_reverse.mp hx)
      have hforbid := long_prism_forbids_opposite_ends G hG beta alpha RR q.reverse S.reverse
        hswap' hRRlen hrevshape hSrev (by rwa [pathLength_reverse])
        (by rwa [pathLength_reverse]) hb2qrev
      have ha0rev : VertexComplete G (alpha 0) {x : V | x ∈ q.reverse.dropLast} := by
        intro x hx
        rw [List.dropLast_reverse] at hx
        exact ha0tail x (List.mem_reverse.mp hx)
      exact hforbid.1 (Or.inl ha0rev)
    · exact (hij rfl).elim
    · exact (hj2 rfl).elim
  · exact (hi2 rfl).elim

end PaperLib.PerfectGraph
