module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantitative Line Graph Identities and Classical Family Isomorphisms

This module develops quantitative degree and edge-count formulas for line graphs together with
canonical line graph isomorphisms for paths, cycles, stars, and the exceptional pair `(K₃, K₁,₃)`:

1. **Quantitative line graph identities**:
   - `SimpleGraph.degree_lineGraph_eq`:
     `G.lineGraph.degree ⟨s(u, v), hadj⟩ = G.degree u + G.degree v - 2`.
   - `SimpleGraph.isRegularOfDegree_lineGraph_of_isRegularOfDegree`: if `G` is `r`-regular, then
     `G.lineGraph` is `2 * (r - 1)`-regular unconditionally for all `r : ℕ`.
   - `SimpleGraph.two_mul_card_edgeFinset_lineGraph` and `SimpleGraph.card_edgeFinset_lineGraph`:
     `2 * |E(L(G))| + 2 * |E(G)| = ∑ v, deg_G(v)^2`.
2. **Classical line graph family isomorphisms**:
   - `SimpleGraph.lineGraphPathGraphIso`: `(pathGraph (n + 1)).lineGraph ≃g pathGraph n`.
   - `SimpleGraph.lineGraphCycleGraphIso`: `(cycleGraph n).lineGraph ≃g cycleGraph n` for `3 ≤ n`,
     together with small-cycle boundary results for `n = 0, 1, 2`.
   - `SimpleGraph.lineGraphStarGraphIso` and `SimpleGraph.lineGraphStarGraphFinIso`:
     `(starGraph r).lineGraph ≃g (⊤ : SimpleGraph {v : V // v ≠ r})` and
     `(starGraph (0 : Fin (n + 1))).lineGraph ≃g (⊤ : SimpleGraph (Fin n))`.
   - `SimpleGraph.lineGraphCycleThreeIsoStarFour` and `SimpleGraph.not_iso_cycleThree_starFour`:
     the unique exceptional pair `(K₃, K₁,₃)`.

## Main declarations

- `SimpleGraph.degree_lineGraph_eq`,
  `SimpleGraph.isRegularOfDegree_lineGraph_of_isRegularOfDegree`,
  `SimpleGraph.two_mul_card_edgeFinset_lineGraph`,
  `SimpleGraph.card_edgeFinset_lineGraph`
- `SimpleGraph.lineGraphPathGraphIso`, `SimpleGraph.lineGraphCycleGraphIso`,
  `SimpleGraph.lineGraphCycleGraphZeroIso`, `SimpleGraph.isEmpty_lineGraph_cycleGraph_one_iso`,
  `SimpleGraph.lineGraphCycleGraphTwoIso`, `SimpleGraph.isEmpty_lineGraph_cycleGraph_two_iso`,
  `SimpleGraph.lineGraphStarGraphIso`, `SimpleGraph.lineGraphStarGraphFinIso`,
  `SimpleGraph.lineGraphCycleThreeIsoStarFour`, `SimpleGraph.not_iso_cycleThree_starFour`

## References

* Sevvandi Kandanaarachchi, Cheng Soon Ong, *Graphons of Line Graphs*, arXiv:2409.01656 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Quantitative Line Graph Identities -/

section QuantitativeLineGraph

/-- The degree of an edge `⟨s(u, v), hadj⟩` in `G.lineGraph` equals
`G.degree u + G.degree v - 2`. -/
theorem degree_lineGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    {u v : V} (hadj : G.Adj u v) :
    G.lineGraph.degree ⟨s(u, v), hadj⟩ = G.degree u + G.degree v - 2 := by
  classical
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  let A : Finset G.edgeSet := (G.incidentEdgeSetFinset u).erase e
  let B : Finset G.edgeSet := (G.incidentEdgeSetFinset v).erase e
  have hnb : G.lineGraph.neighborFinset e = A ∪ B := by
    ext f
    simp only [mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_union,
      Finset.mem_erase, mem_incidentEdgeSetFinset_iff, A, B]
    constructor
    · rintro ⟨hne, w, hwe, hwf⟩
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Or.inl ⟨hne.symm, hwf⟩
      · exact Or.inr ⟨hne.symm, hwf⟩
    · rintro (⟨hne, hfu⟩ | ⟨hne, hfv⟩)
      · exact ⟨hne.symm, u, Sym2.mem_mk_left u v, hfu⟩
      · exact ⟨hne.symm, v, Sym2.mem_mk_right u v, hfv⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro f hfa hfb
    simp only [Finset.mem_erase, mem_incidentEdgeSetFinset_iff, A, B] at hfa hfb
    exact hfa.1 (Subtype.ext ((Sym2.mem_and_mem_iff hadj.ne).mp ⟨hfa.2, hfb.2⟩))
  have heA : e ∈ G.incidentEdgeSetFinset u :=
    mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_left u v)
  have heB : e ∈ G.incidentEdgeSetFinset v :=
    mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_right u v)
  have hdegU : 1 ≤ G.degree u := hadj.degree_pos_left
  have hdegV : 1 ≤ G.degree v := hadj.degree_pos_right
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj]
  simp only [A, B, Finset.card_erase_of_mem heA, Finset.card_erase_of_mem heB,
    card_incidentEdgeSetFinset_eq_degree]
  omega

/-- If `G` is `r`-regular, then `G.lineGraph` is `2 * (r - 1)`-regular for every `r : ℕ`. -/
theorem isRegularOfDegree_lineGraph_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    {r : ℕ} (hr : G.IsRegularOfDegree r) :
    G.lineGraph.IsRegularOfDegree (2 * (r - 1)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := he
  rw [degree_lineGraph_eq G hadj, hr u, hr v]
  have hpos : 1 ≤ r := by rw [← hr u]; exact hadj.degree_pos_left
  omega

/-- Double-counting identity for edges of the line graph:
`2 * |E(L(G))| + 2 * |E(G)| = ∑ v, G.degree v ^ 2`. -/
theorem two_mul_card_edgeFinset_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] [Fintype G.lineGraph.edgeSet] :
    2 * G.lineGraph.edgeFinset.card + 2 * G.edgeFinset.card = ∑ v : V, G.degree v ^ 2 := by
  classical
  have hL : ∑ e : G.edgeSet, G.lineGraph.degree e = 2 * G.lineGraph.edgeFinset.card := by
    convert G.lineGraph.sum_degrees_eq_twice_card_edges
  have hperEdge : ∀ e : G.edgeSet,
      G.lineGraph.degree e + 2 = ∑ v : V, if v ∈ (e.val : Sym2 V) then G.degree v else 0 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := he
    have hdeg := degree_lineGraph_eq G hadj
    have h1u : 1 ≤ G.degree u := hadj.degree_pos_left
    have h1v : 1 ≤ G.degree v := hadj.degree_pos_right
    have hflt : Finset.univ.filter (fun w : V ↦ w ∈ s(u, v)) = {u, v} := by
      ext w; simp [Sym2.mem_iff]
    have hsum : (∑ w : V, if w ∈ s(u, v) then G.degree w else 0) = G.degree u + G.degree v := by
      rw [← Finset.sum_filter, hflt, Finset.sum_pair hadj.ne]
    change G.lineGraph.degree ⟨s(u, v), hadj⟩ + 2 =
      ∑ w : V, if w ∈ s(u, v) then G.degree w else 0
    rw [hdeg, hsum]; omega
  calc
    2 * G.lineGraph.edgeFinset.card + 2 * G.edgeFinset.card
        = ∑ e : G.edgeSet, G.lineGraph.degree e + ∑ _e : G.edgeSet, 2 := by
          rw [← hL, edgeFinset_card, ← Finset.card_univ, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e : G.edgeSet, (G.lineGraph.degree e + 2) := (Finset.sum_add_distrib).symm
    _ = ∑ e : G.edgeSet, ∑ v : V, if v ∈ (e.val : Sym2 V) then G.degree v else 0 :=
          Finset.sum_congr rfl fun e _ ↦ hperEdge e
    _ = ∑ v : V, ∑ e : G.edgeSet, if v ∈ (e.val : Sym2 V) then G.degree v else 0 := Finset.sum_comm
    _ = ∑ v : V, (G.incidentEdgeSetFinset v).card * G.degree v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 2; ext e; simp
    _ = ∑ v : V, G.degree v ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [card_incidentEdgeSetFinset_eq_degree G v, sq]

/-- Exact edge count of the line graph:
`G.lineGraph.edgeFinset.card = (∑ v : V, G.degree v ^ 2) / 2 - G.edgeFinset.card`. -/
theorem card_edgeFinset_lineGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] [Fintype G.lineGraph.edgeSet] :
    G.lineGraph.edgeFinset.card = (∑ v : V, G.degree v ^ 2) / 2 - G.edgeFinset.card := by
  have h := two_mul_card_edgeFinset_lineGraph G
  omega

end QuantitativeLineGraph

/-! ### 2. Classical Line Graph Family Isomorphisms -/

section FamilyIsomorphisms

private def pathEdgeOfFin (n : ℕ) (i : Fin n) : (pathGraph (n + 1)).edgeSet :=
  ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by simp [pathGraph_adj]⟩

private lemma pathEdgeOfFin_injective (n : ℕ) : Function.Injective (pathEdgeOfFin n) := by
  intro i j hij
  have hval := congrArg Subtype.val hij
  simp only [pathEdgeOfFin, Sym2.eq_iff, Fin.ext_iff] at hval
  ext; omega

private lemma pathEdgeOfFin_surjective (n : ℕ) : Function.Surjective (pathEdgeOfFin n) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : (pathGraph (n + 1)).Adj u v := he
  rw [pathGraph_adj] at huv
  rcases huv with h | h
  · exact ⟨⟨u.val, by omega⟩, Subtype.ext (by simp [pathEdgeOfFin, h])⟩
  · exact ⟨⟨v.val, by omega⟩, Subtype.ext (by simp [pathEdgeOfFin, h, Sym2.eq_swap])⟩

/-- The canonical isomorphism `(pathGraph (n + 1)).lineGraph ≃g pathGraph n`. -/
noncomputable def lineGraphPathGraphIso (n : ℕ) :
    (pathGraph (n + 1)).lineGraph ≃g pathGraph n :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (pathEdgeOfFin n)
        ⟨pathEdgeOfFin_injective n, pathEdgeOfFin_surjective n⟩
      map_rel_iff' := by
        intro i j
        change (pathGraph (n + 1)).lineGraph.Adj (pathEdgeOfFin n i) (pathEdgeOfFin n j) ↔
          (pathGraph n).Adj i j
        rw [lineGraph_adj_iff_exists, (pathEdgeOfFin_injective n).ne_iff, pathGraph_adj]
        constructor
        · rintro ⟨hne, w, hw1, hw2⟩
          simp only [pathEdgeOfFin, Sym2.mem_iff, Fin.ext_iff] at hw1 hw2
          have : i.val ≠ j.val := Fin.val_ne_of_ne hne
          omega
        · rintro (h | h)
          · exact ⟨Fin.ne_of_val_ne (by omega), ⟨i.val + 1, by omega⟩,
              by simp [pathEdgeOfFin], by simp [pathEdgeOfFin, Fin.ext_iff, h]⟩
          · exact ⟨Fin.ne_of_val_ne (by omega), ⟨j.val + 1, by omega⟩,
              by simp [pathEdgeOfFin, Fin.ext_iff, h], by simp [pathEdgeOfFin]⟩ }

@[simp]
theorem lineGraphPathGraphIso_symm_apply_coe (n : ℕ) (i : Fin n) :
    ((lineGraphPathGraphIso n).symm i : (pathGraph (n + 1)).edgeSet).val =
      s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
  rfl

theorem lineGraphPathGraphIso_apply_mk (n : ℕ) (i : Fin n)
    (h : (pathGraph (n + 1)).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :
    lineGraphPathGraphIso n ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), h⟩ = i := by
  have heq : (⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), h⟩ : (pathGraph (n + 1)).edgeSet) =
      (lineGraphPathGraphIso n).symm i :=
    Subtype.ext (lineGraphPathGraphIso_symm_apply_coe n i).symm
  rw [heq, (lineGraphPathGraphIso n).apply_symm_apply]

private def cycleEdgeOfFin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).edgeSet :=
  ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩

private lemma cycleEdgeOfFin_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (cycleEdgeOfFin hn) := by
  intro i j hij
  have hval := congrArg Subtype.val hij
  simp only [cycleEdgeOfFin, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have htwo : i + 1 + 1 = i := by rw [← h2] at h1; exact h1.symm
    have h2eq : (1 : Fin n) + 1 = 2 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)]
    have h2z : (2 : Fin n) = 0 := by
      rw [← h2eq]; exact add_left_cancel (by rw [← add_assoc, htwo, add_zero])
    have hval2 := congrArg Fin.val h2z
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hval2

private lemma cycleEdgeOfFin_surjective {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Surjective (cycleEdgeOfFin hn) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : (cycleGraph n).Adj u v := he
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
  · exact ⟨u, Subtype.ext (by simp [cycleEdgeOfFin, h])⟩
  · exact ⟨v, Subtype.ext (by simp [cycleEdgeOfFin, h, Sym2.eq_swap])⟩

/-- For `3 ≤ n`, the canonical isomorphism `(cycleGraph n).lineGraph ≃g cycleGraph n`. -/
noncomputable def lineGraphCycleGraphIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).lineGraph ≃g cycleGraph n :=
  have : NeZero n := ⟨by omega⟩
  RelIso.symm
    { toEquiv := Equiv.ofBijective (cycleEdgeOfFin hn)
        ⟨cycleEdgeOfFin_injective hn, cycleEdgeOfFin_surjective hn⟩
      map_rel_iff' := by
        intro i j
        change (cycleGraph n).lineGraph.Adj (cycleEdgeOfFin hn i) (cycleEdgeOfFin hn j) ↔
          (cycleGraph n).Adj i j
        rw [lineGraph_adj_iff_exists, (cycleEdgeOfFin_injective hn).ne_iff]
        constructor
        · rintro ⟨hne, w, hw1, hw2⟩
          simp only [cycleEdgeOfFin, Sym2.mem_iff] at hw1 hw2
          rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
          · exact (hne (hw1.symm.trans hw2)).elim
          · rw [hw1] at hw2; rw [hw2]; exact (TauCeti.cycleGraph_adj_add_one hn j).symm
          · rw [hw2] at hw1; rw [hw1]; exact TauCeti.cycleGraph_adj_add_one hn i
          · exact (hne (add_right_cancel (hw1.symm.trans hw2))).elim
        · intro hadj
          refine ⟨hadj.ne, ?_⟩
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
          · exact ⟨j, by simp [cycleEdgeOfFin, h], by simp [cycleEdgeOfFin]⟩
          · exact ⟨i, by simp [cycleEdgeOfFin], by simp [cycleEdgeOfFin, h]⟩ }

@[simp]
theorem lineGraphCycleGraphIso_symm_apply_coe {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    ((lineGraphCycleGraphIso hn).symm i : (cycleGraph n).edgeSet).val = s(i, i + 1) := by
  rfl

theorem lineGraphCycleGraphIso_apply_mk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    (h : (cycleGraph n).Adj i (i + 1)) :
    lineGraphCycleGraphIso hn ⟨s(i, i + 1), h⟩ = i := by
  have heq : (⟨s(i, i + 1), h⟩ : (cycleGraph n).edgeSet) = (lineGraphCycleGraphIso hn).symm i :=
    Subtype.ext (lineGraphCycleGraphIso_symm_apply_coe hn i).symm
  rw [heq, (lineGraphCycleGraphIso hn).apply_symm_apply]

/-- Degenerate cycle case `n = 0`: `(cycleGraph 0).lineGraph ≃g cycleGraph 0`. -/
noncomputable def lineGraphCycleGraphZeroIso : (cycleGraph 0).lineGraph ≃g cycleGraph 0 where
  toFun e := Fin.elim0 (Quot.out e.val).1
  invFun x := Fin.elim0 x
  left_inv e := Fin.elim0 (Quot.out e.val).1
  right_inv x := Fin.elim0 x
  map_rel_iff' := fun {a} ↦ Fin.elim0 (Quot.out a.val).1

/-- Sharpness for `n = 1`: `(cycleGraph 1).lineGraph` is empty whereas `cycleGraph 1` has `1`
vertex. -/
theorem isEmpty_lineGraph_cycleGraph_one_iso :
    IsEmpty ((cycleGraph 1).lineGraph ≃g cycleGraph 1) := by
  refine ⟨fun φ ↦ ?_⟩
  rcases h : φ.symm 0 with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  exact @cycleGraph_one_adj u v he

private lemma cycleGraph_two_edge_eq (e : (cycleGraph 2).edgeSet) :
    e = ⟨s(0, 1), by decide⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : (cycleGraph 2).Adj u v := he
  fin_cases u <;> fin_cases v
  · exact (huv.ne rfl).elim
  · rfl
  · exact Subtype.ext Sym2.eq_swap
  · exact (huv.ne rfl).elim

/-- Degenerate cycle case `n = 2`: `(cycleGraph 2).lineGraph ≃g cycleGraph 1`. -/
def lineGraphCycleGraphTwoIso : (cycleGraph 2).lineGraph ≃g cycleGraph 1 where
  toFun _ := 0
  invFun _ := ⟨s(0, 1), by decide⟩
  left_inv e := (cycleGraph_two_edge_eq e).symm
  right_inv x := Fin.ext (by omega)
  map_rel_iff' := by
    intro a b
    have hsub : Subsingleton (cycleGraph 2).edgeSet :=
      ⟨fun x y ↦ (cycleGraph_two_edge_eq x).trans (cycleGraph_two_edge_eq y).symm⟩
    simp [hsub.elim a b]

/-- Sharpness for `n = 2`: `(cycleGraph 2).lineGraph` has `1` vertex whereas `cycleGraph 2` has
`2` vertices. -/
theorem isEmpty_lineGraph_cycleGraph_two_iso :
    IsEmpty ((cycleGraph 2).lineGraph ≃g cycleGraph 2) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdiff := φ.symm.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  exact hdiff ((cycleGraph_two_edge_eq (φ.symm 0)).trans (cycleGraph_two_edge_eq (φ.symm 1)).symm)

private def starEdgeOfSubtype {V : Type*} (r : V) (v : {v : V // v ≠ r}) :
    (starGraph r).edgeSet :=
  ⟨s(r, v.val), starGraph_center_adj v.property.symm⟩

private lemma starEdgeOfSubtype_injective {V : Type*} (r : V) :
    Function.Injective (starEdgeOfSubtype r) := by
  intro u v huv
  have hval := congrArg Subtype.val huv
  simp only [starEdgeOfSubtype, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h⟩ | ⟨h, _⟩
  · exact Subtype.ext h
  · exact (v.property h.symm).elim

private lemma starEdgeOfSubtype_surjective {V : Type*} (r : V) :
    Function.Surjective (starEdgeOfSubtype r) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  have hxy : (starGraph r).Adj x y := he
  rw [starGraph_adj] at hxy
  rcases hxy with ⟨hne, rfl | rfl⟩
  · exact ⟨⟨y, hne.symm⟩, rfl⟩
  · exact ⟨⟨x, hne⟩, Subtype.ext Sym2.eq_swap⟩

/-- Canonical isomorphism `(starGraph r).lineGraph ≃g (⊤ : SimpleGraph {v : V // v ≠ r})`. -/
noncomputable def lineGraphStarGraphIso {V : Type*} (r : V) :
    (starGraph r).lineGraph ≃g (⊤ : SimpleGraph {v : V // v ≠ r}) :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective (starEdgeOfSubtype r)
        ⟨starEdgeOfSubtype_injective r, starEdgeOfSubtype_surjective r⟩
      map_rel_iff' := by
        intro u v
        change (starGraph r).lineGraph.Adj (starEdgeOfSubtype r u) (starEdgeOfSubtype r v) ↔
          (⊤ : SimpleGraph {v : V // v ≠ r}).Adj u v
        rw [lineGraph_adj_iff_exists, (starEdgeOfSubtype_injective r).ne_iff, top_adj]
        exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, r, by simp [starEdgeOfSubtype],
          by simp [starEdgeOfSubtype]⟩⟩ }

@[simp]
theorem lineGraphStarGraphIso_symm_apply_coe {V : Type*} (r : V) (v : {v : V // v ≠ r}) :
    ((lineGraphStarGraphIso r).symm v : (starGraph r).edgeSet).val = s(r, v.val) := by
  rfl

theorem lineGraphStarGraphIso_apply_mk {V : Type*} (r : V) (v : {v : V // v ≠ r})
    (h : (starGraph r).Adj r v.val) :
    lineGraphStarGraphIso r ⟨s(r, v.val), h⟩ = v := by
  have heq : (⟨s(r, v.val), h⟩ : (starGraph r).edgeSet) = (lineGraphStarGraphIso r).symm v :=
    Subtype.ext (lineGraphStarGraphIso_symm_apply_coe r v).symm
  rw [heq, (lineGraphStarGraphIso r).apply_symm_apply]

private def finPredSubtypeEquiv (n : ℕ) : {v : Fin (n + 1) // v ≠ 0} ≃ Fin n where
  toFun v := v.val.pred v.property
  invFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  left_inv v := Subtype.ext (Fin.succ_pred v.val v.property)
  right_inv i := Fin.pred_succ i

/-- Canonical isomorphism
`(starGraph (0 : Fin (n + 1))).lineGraph ≃g (⊤ : SimpleGraph (Fin n))`. -/
noncomputable def lineGraphStarGraphFinIso (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).lineGraph ≃g (⊤ : SimpleGraph (Fin n)) :=
  (lineGraphStarGraphIso (0 : Fin (n + 1))).trans (Iso.completeGraph (finPredSubtypeEquiv n))

@[simp]
theorem lineGraphStarGraphFinIso_symm_apply_coe (n : ℕ) (i : Fin n) :
    ((lineGraphStarGraphFinIso n).symm i : (starGraph (0 : Fin (n + 1))).edgeSet).val =
      s(0, i.succ) := by
  rfl

theorem lineGraphStarGraphFinIso_apply_mk (n : ℕ) (i : Fin n)
    (h : (starGraph (0 : Fin (n + 1))).Adj 0 i.succ) :
    lineGraphStarGraphFinIso n ⟨s(0, i.succ), h⟩ = i := by
  have heq : (⟨s(0, i.succ), h⟩ : (starGraph (0 : Fin (n + 1))).edgeSet) =
      (lineGraphStarGraphFinIso n).symm i :=
    Subtype.ext (lineGraphStarGraphFinIso_symm_apply_coe n i).symm
  rw [heq, (lineGraphStarGraphFinIso n).apply_symm_apply]

/-- Exceptional Whitney isomorphism:
`(cycleGraph 3).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph`. -/
noncomputable def lineGraphCycleThreeIsoStarFour :
    (cycleGraph 3).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph :=
  let isoTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by intro a b; simp [cycleGraph_three_eq_top] }
  ((lineGraphCycleGraphIso (n := 3) (by omega)).trans isoTop).trans
    (lineGraphStarGraphFinIso 3).symm

/-- `cycleGraph 3` and `starGraph (0 : Fin 4)` are not isomorphic. -/
theorem not_iso_cycleThree_starFour : IsEmpty (cycleGraph 3 ≃g starGraph (0 : Fin 4)) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := Fintype.card_congr φ.toEquiv
  simp at h

end FamilyIsomorphisms

end SimpleGraph
