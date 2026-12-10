/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The even prism on nine vertices is a line graph

The theta graph has two vertices joined by three disjoint paths of length three. It is bipartite,
and its line graph is the prism on nine vertices. This file proves this, so a graph that is an even
prism on nine vertices is the line graph of a bipartite graph. This handles the exceptional case in
the theorem on even prisms.

## Main results

* `exists_adj_mem_of_isPathList`: every vertex of a path of length at least two has a neighbour on
  the path
* `ninePrism_isLineGraphOfBipartite`: the nine-vertex even prism is a line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### The theta graph `H` and its line graph

`H` is the graph consisting of two vertices `x, y` joined by three internally disjoint paths
of length `3`. It is drawn on `Fin 8` as

```
0 = x,  1 = y,  2,3,4 = u₀,u₁,u₂,  5,6,7 = v₀,v₁,v₂
```

with edges `x uᵢ`, `uᵢ vᵢ`, `vᵢ y` for `i = 0,1,2`. All its cycles have length `6`, so it is
bipartite (`x, v₀, v₁, v₂` against `y, u₀, u₁, u₂`), and `L(H)` is the nine-vertex even prism:
the nine edges `xuᵢ`, `uᵢvᵢ`, `vᵢy` are the nine vertices, the triangles are `{xu₀,xu₁,xu₂}`
and `{v₀y,v₁y,v₂y}`, and `xuᵢ - uᵢvᵢ - vᵢy` are the three paths of length `2`. -/

/-- The edge relation of the theta graph, in one direction. -/
private def thetaRel (x y : Fin 8) : Bool :=
  (x == 0 && (y == 2 || y == 3 || y == 4)) ||
  (x == 2 && y == 5) || (x == 3 && y == 6) || (x == 4 && y == 7) ||
  ((x == 5 || x == 6 || x == 7) && y == 1)

/-- The edge relation of the theta graph, made symmetric. -/
private def ThetaAdj (x y : Fin 8) : Prop := thetaRel x y = true ∨ thetaRel y x = true

private instance : DecidableRel ThetaAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The theta graph: two vertices joined by three internally disjoint paths of length `3`. -/
private def theta : SimpleGraph (Fin 8) where
  Adj := ThetaAdj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel theta.Adj := inferInstanceAs (DecidableRel ThetaAdj)

/-- All cycles of the theta graph have length `6`; the two-colouring below witnesses it. -/
private theorem theta_bipartite : theta.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk ![0, 1, 1, 1, 1, 0, 0, 0] ?_⟩
  intro u v h
  revert h
  revert u v
  decide

/-! ### The abstract nine-vertex prism

Its vertices are indexed by pairs `(i, k)`: `i` says which of the three paths, and `k` says the
position `0,1,2` on that path, so `(i,0) = aᵢ`, `(i,1)` is the middle vertex, and `(i,2) = bᵢ`. -/

/-- Adjacency in the nine-vertex prism, where `(i, j)` is the `j`-th vertex of the `i`-th path. Two
vertices of one path are adjacent when they are consecutive, and vertices of different paths are
adjacent when both are first or both are last. -/
private def NinePrismAdj (p q : Fin 3 × Fin 3) : Prop :=
  if p.1 = q.1 then ((p.2 : ℕ) + 1 = (q.2 : ℕ) ∨ (q.2 : ℕ) + 1 = (p.2 : ℕ))
  else (((p.2 : ℕ) = 0 ∧ (q.2 : ℕ) = 0) ∨ ((p.2 : ℕ) = 2 ∧ (q.2 : ℕ) = 2))

private instance : DecidableRel NinePrismAdj := fun p q => by unfold NinePrismAdj; infer_instance

/-- The nine-vertex prism. -/
private def prism9 : SimpleGraph (Fin 3 × Fin 3) where
  Adj := NinePrismAdj
  symm := by
    refine ⟨?_⟩
    intro p q h
    unfold NinePrismAdj at h ⊢
    split_ifs at h ⊢ with h1 h2
    · omega
    · exact absurd h1.symm h2
    · tauto
    · tauto
  loopless := ⟨by decide⟩

private instance : DecidableRel prism9.Adj := inferInstanceAs (DecidableRel NinePrismAdj)

/-- The nine edges of the theta graph, indexed by the nine vertices of the prism. -/
private def thetaCellEdge (p : Fin 3 × Fin 3) : Sym2 (Fin 8) :=
  ![![s(0,2), s(2,5), s(5,1)],
    ![s(0,3), s(3,6), s(6,1)],
    ![s(0,4), s(4,7), s(7,1)]] p.1 p.2

/-- The edge for a prism vertex is an edge of the theta graph. -/
private theorem thetaCellEdge_mem (p : Fin 3 × Fin 3) : thetaCellEdge p ∈ theta.edgeSet := by
  revert p; decide

/-- The edge for a prism vertex, as a vertex of the line graph of the theta graph. -/
private def thetaCellEdgeSet (p : Fin 3 × Fin 3) : theta.edgeSet :=
    ⟨thetaCellEdge p, thetaCellEdge_mem p⟩

private theorem psiE_inj : Function.Injective thetaCellEdgeSet := by decide

private theorem psiE_bij : Function.Bijective thetaCellEdgeSet :=
  (Fintype.bijective_iff_injective_and_card thetaCellEdgeSet).mpr ⟨psiE_inj, by decide⟩

/-- The nine-vertex prism is the line graph of the theta graph. -/
private noncomputable def prismIsoLine : prism9 ≃g theta.lineGraph where
  toEquiv := Equiv.ofBijective thetaCellEdgeSet psiE_bij
  map_rel_iff' := by
    intro p q
    simp only [Equiv.ofBijective_apply, SimpleGraph.lineGraph_adj_iff_exists]
    revert p q
    decide

/-! ### Two small facts about paths -/

variable {V : Type*}

/-- Every vertex of a path with at least two vertices has a neighbour on the path. -/
theorem exists_adj_mem_of_isPathList {G : SimpleGraph V} {p : List V} (hp : IsPathList G p)
    (h2 : 2 ≤ p.length) {u : V} (hu : u ∈ p) : ∃ v ∈ p, G.Adj u v := by
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu
  by_cases hk1 : k + 1 < p.length
  · refine ⟨p[k + 1]'hk1, List.getElem_mem _, ?_⟩
    rw [← hku]
    exact path_adj_succ hp hk1
  · have hk0 : 1 ≤ k := by omega
    refine ⟨p[k - 1]'(by omega), List.getElem_mem _, ?_⟩
    rw [← hku, SimpleGraph.adj_comm]
    have := path_adj_succ (i := k - 1) hp (by omega)
    have he : k - 1 + 1 = k := by omega
    simpa only [he] using this

/-! ### The lemma -/

/-- Cross-adjacency between any two distinct rungs of a prism. -/
private lemma prism_cross_adj {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hform : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j)
    {u v : V} (hu : u ∈ R i) (hv : v ∈ R j) :
    G.Adj u v ↔ (u = a i ∧ v = a j) ∨ (u = b i ∧ v = b j) := by
  obtain ⟨_, _, _, _, _, _, e01, e02, e12⟩ := hform
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact e01 u hu v hv
  · exact e02 u hu v hv
  · rw [SimpleGraph.adj_comm, e01 v hv u hu]; tauto
  · exact absurd rfl hij
  · exact e12 u hu v hv
  · rw [SimpleGraph.adj_comm, e02 v hv u hu]; tauto
  · rw [SimpleGraph.adj_comm, e12 v hv u hu]; tauto
  · exact absurd rfl hij

/-- Distinct rungs of a prism are disjoint and each has length three in a nine-vertex even prism. -/
private lemma nine_vertex_evenPrism_disjoint_and_length [Finite V] {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (heven : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hcovset : {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2} = Set.univ)
    (hcard : Nat.card V = 9) :
    (∀ i j : Fin 3, i ≠ j → ∀ u ∈ R i, u ∉ R j) ∧ (∀ i : Fin 3, (R i).length = 3) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hform, hev0, hev1, hev2⟩ := heven
  have hform0 := hform
  obtain ⟨hAA, hBB, hAB, hp0, hp1, hp2, _⟩ := hform
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := by
    intro i
    fin_cases i
    exacts [hp0, hp1, hp2]
  have hnodup : ∀ i : Fin 3, (R i).Nodup := fun i ↦ by
    obtain ⟨⟨_, hn, _⟩, _⟩ := hpath i
    exact hn
  have hne2 : ∀ i : Fin 3, 2 ≤ (R i).length := by
    intro i
    by_contra hc
    have hpos : 0 < (R i).length := path_length_pos (hpath i).1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : (R i).length = 1)
    have h2 := (hpath i).2.1
    have h3 := (hpath i).2.2
    rw [hx] at h2 h3
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h2 h3
    exact hAB i i (h2.symm.trans h3)
  have hdisj : ∀ (i j : Fin 3), i ≠ j → ∀ u ∈ R i, u ∉ R j := by
    intro i j hij u hu huj
    obtain ⟨v, hv, hadjv⟩ := exists_adj_mem_of_isPathList (hpath j).1 (hne2 j) huj
    have h1 := (prism_cross_adj hform0 hij hu hv).mp hadjv
    obtain ⟨v', hv', hadjv'⟩ := exists_adj_mem_of_isPathList (hpath i).1 (hne2 i) hu
    have h2 := (prism_cross_adj hform0 hij.symm huj hv').mp hadjv'
    rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨he, -⟩ | ⟨he, -⟩
    · exact (hAA i j hij).ne he
    · exact hAB i j he
    · exact (hAB j i he.symm).elim
    · exact (hBB i j hij).ne he
  have hge3 : ∀ i : Fin 3, 3 ≤ (R i).length := by
    intro i
    have h2 := hne2 i
    have hE : Even (pathLength (R i)) := by
      fin_cases i
      exacts [hev0, hev1, hev2]
    rw [pathLength.eq_1, Nat.even_iff] at hE
    omega
  have hnodupL : (R 0 ++ R 1 ++ R 2).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnodup 0, hnodup 1, ?_⟩, hnodup 2, ?_⟩
    · intro x hx y hy hxy
      exact hdisj 0 1 (by decide) x hx (hxy ▸ hy)
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hdisj 0 2 (by decide) x hx' (hxy ▸ hy)
      · exact hdisj 1 2 (by decide) x hx' (hxy ▸ hy)
  have hmemL : ∀ v : V, v ∈ R 0 ++ R 1 ++ R 2 := by
    intro v
    have hmem : v ∈ {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2} :=
      hcovset.symm ▸ Set.mem_univ v
    rcases hmem with (hm | hm) | hm
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  have hlenL : (R 0 ++ R 1 ++ R 2).length = 9 := by
    have hu : (R 0 ++ R 1 ++ R 2).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hmemL v)
    have hc := List.toFinset_card_of_nodup hnodupL
    rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at hc
    omega
  simp only [List.length_append] at hlenL
  have h0 := hge3 0
  have h1 := hge3 1
  have h2 := hge3 2
  refine ⟨hdisj, fun i ↦ ?_⟩
  fin_cases i
  · exact (by omega : (R 0).length = 3)
  · exact (by omega : (R 1).length = 3)
  · exact (by omega : (R 2).length = 3)

/-- A nine-vertex graph spanned by an even prism is isomorphic to `prism9`. -/
private noncomputable def isoPrism9OfEvenPrism [Finite V] {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (heven : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hcovset : {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2} = Set.univ)
    (hcard : Nat.card V = 9) : prism9 ≃g G := by
  have := Fintype.ofFinite V
  classical
  have hform := heven.1
  obtain ⟨_, _, _, hp0, hp1, hp2, _⟩ := hform
  have hpath : ∀ i : Fin 3, IsPathFrom G (R i) (a i) (b i) := by
    intro i
    fin_cases i
    exacts [hp0, hp1, hp2]
  obtain ⟨hdisj, hlen3⟩ := nine_vertex_evenPrism_disjoint_and_length heven hcovset hcard
  have hcov : ∀ v : V, ∃ i : Fin 3, v ∈ R i := by
    intro v
    have hmem : v ∈ {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2} :=
      hcovset.symm ▸ Set.mem_univ v
    rcases hmem with (hm | hm) | hm
    exacts [⟨0, hm⟩, ⟨1, hm⟩, ⟨2, hm⟩]
  let w : Fin 3 × Fin 3 → V := fun p ↦ (R p.1)[(p.2 : ℕ)]'(by rw [hlen3]; exact p.2.isLt)
  have hend0 : ∀ i : Fin 3, (R i)[(0 : ℕ)]'(by rw [hlen3]; omega) = a i := fun i ↦
    getElem_zero_of_head? (hpath i).2.1 _
  have hend2 : ∀ i : Fin 3, (R i)[(2 : ℕ)]'(by rw [hlen3]; omega) = b i := by
    intro i
    have ht := getElem_last_of_getLast? (hpath i).2.2 (by rw [hlen3]; omega)
    have hl : (R i).length - 1 = 2 := by rw [hlen3]
    simpa only [hl] using ht
  have hinj : Function.Injective w := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hkl
    by_cases hij : i = j
    · subst hij
      have hkl' : (k : ℕ) = (l : ℕ) := by
        by_contra hne
        exact path_ne_of_ne_index (hpath i).1 _ _ hne hkl
      exact Prod.ext rfl (Fin.ext hkl')
    · exfalso
      dsimp only [w] at hkl
      have hmi : (R i)[(k : ℕ)]'(by rw [hlen3]; exact k.isLt) ∈ R i := List.getElem_mem _
      have hmj : (R j)[(l : ℕ)]'(by rw [hlen3]; exact l.isLt) ∈ R j := List.getElem_mem _
      exact hdisj j i (Ne.symm hij) _ hmj (hkl ▸ hmi)
  have hsurj : Function.Surjective w := by
    intro v
    obtain ⟨i, hi⟩ := hcov v
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hi
    exact ⟨(i, ⟨k, by rw [← hlen3 i]; exact hk⟩), hkv⟩
  have hA : ∀ (m n : Fin 3),
      ((R m)[(n : ℕ)]'(by rw [hlen3]; exact n.isLt) = a m) ↔ (n : ℕ) = 0 := by
    intro m n
    constructor
    · intro hn
      by_contra hne
      exact path_ne_of_ne_index (hpath m).1 _ _ hne (hn.trans (hend0 m).symm)
    · intro hn
      rw [← hend0 m]
      congr 1
  have hB : ∀ (m n : Fin 3),
      ((R m)[(n : ℕ)]'(by rw [hlen3]; exact n.isLt) = b m) ↔ (n : ℕ) = 2 := by
    intro m n
    constructor
    · intro hn
      by_contra hne
      exact path_ne_of_ne_index (hpath m).1 _ _ hne (hn.trans (hend2 m).symm)
    · intro hn
      rw [← hend2 m]
      congr 1
  have hadj : ∀ p q : Fin 3 × Fin 3, G.Adj (w p) (w q) ↔ NinePrismAdj p q := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    dsimp only [w, NinePrismAdj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact path_adj_iff (hpath i).1 _ _
    · rw [ite_eq_right hij,
        prism_cross_adj heven.1 hij (List.getElem_mem _) (List.getElem_mem _),
        hA i k, hA j l, hB i k, hB j l]
  exact ⟨Equiv.ofBijective w ⟨hinj, hsurj⟩, fun {p q} ↦ hadj p q⟩

/-- If `G` is an even prism whose three paths cover all of its nine vertices, then `G` is the line
graph of a bipartite graph. -/
theorem ninePrism_isLineGraphOfBipartite {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (h : (∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃ ∧
            {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} ∪ {v : V | v ∈ R₃} = Set.univ) ∧
          Nat.card V = 9) :
    IsLineGraphOfBipartite G := by
  obtain ⟨⟨a, b, R₁, R₂, R₃, heven, hcovset⟩, hcard⟩ := h
  exact ⟨8, theta, theta_bipartite,
    ⟨(isoPrism9OfEvenPrism (R := ![R₁, R₂, R₃]) heven hcovset hcard).symm.trans prismIsoLine⟩⟩

end PaperLib.PerfectGraph
