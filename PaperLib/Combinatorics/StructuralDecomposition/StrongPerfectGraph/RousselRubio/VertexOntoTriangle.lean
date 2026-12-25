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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

/-!
# Linking a vertex onto a triangle

If a vertex of a Berge graph can be linked onto a triangle, then it is adjacent to at least two
vertices of the triangle.

## Main results

* `isTriangleLinkage_of_paths`: three paths give a linkage
* `adj_two_of_linked_onto_triangle`: the vertex sees two triangle vertices
* `adj_two_of_connectedSets`: the same for three connected sets in place of paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `a` be an end of a path `p`, and let `v` have a neighbour on `p`. The part of `p` from the
neighbour `x` of `v` closest to `a` up to `a` is a path on which `x` is the only neighbour of `v`.
-/
private theorem exists_path_from_neighbour {G : SimpleGraph V} {p : List V} {a v : V}
    (hp : IsPathList G p) (hend : p.head? = some a ∨ p.getLast? = some a)
    (hex : ∃ x ∈ p, G.Adj v x) :
    ∃ (r : List V) (x : V), IsPathFrom G r x a ∧ (∀ y ∈ r, y ∈ p) ∧
      ∀ y ∈ r, (G.Adj v y ↔ y = x) := by
  wlog hlast : p.getLast? = some a generalizing p
  · simpa using this hp.reverse (by simpa [or_comm] using hend) (by simpa using hex)
      (by simpa using hend.resolve_right hlast)
  obtain ⟨r, x, hrp, hr, hvr⟩ := IsPathFrom.exists_suffix_from_last
    ⟨hp, List.head?_eq_getElem?.trans
    (List.getElem?_eq_getElem hp.length_pos), hlast⟩ hex
  exact ⟨r, x, hr, fun _ hy => hrp.subset hy, hvr⟩

/-- Let `rᵢ` and `rⱼ` be disjoint paths off `v` from the only neighbours `xᵢ, xⱼ` of `v` on them to
the triangle vertices `aᵢ, aⱼ`, and let `aᵢaⱼ` be the only edge between them. If the two paths have
lengths of the same parity, then `v` is adjacent to `aᵢ` and `aⱼ`. Otherwise `v` and the two paths
would form an odd hole. -/
private theorem adj_pair_of_equal_parity_links {G : SimpleGraph V} (hG : IsBerge G)
    {v ai aj xi xj : V} {ri rj : List V} (hdij : ∀ z ∈ ri, z ∉ rj)
    (hcij : ∀ x ∈ ri, ∀ y ∈ rj, (G.Adj x y ↔ (x = ai ∧ y = aj))) (hri : IsPathFrom G ri xi ai)
    (hrj : IsPathFrom G rj xj aj) (hvi : SeesOnly G ri xi v) (hvj : SeesOnly G rj xj v)
    (hpar : ri.length % 2 = rj.length % 2) :
    G.Adj v ai ∧ G.Adj v aj := by
  have hai := hri.ends_mem.2
  have haj := hrj.ends_mem.2
  by_cases h : xi = ai ∧ xj = aj
  · exact ⟨(hvi.adj_iff ai hai).mpr h.1.symm, (hvj.adj_iff aj haj).mpr h.2.symm⟩
  have hi := hri.isPathList.length_pos
  have hj := hrj.isPathList.length_pos
  have hlen : 2 ≤ ri.length ∨ 2 ≤ rj.length := (not_and_or.mp h).imp
    hri.two_le_length_of_ends_ne hrj.two_le_length_of_ends_ne
  have hev := even_length_add_of_ends_joined hG hri
    (hrj.cons_of_seesOnly hvj) ?_ ?_
    (by rw [List.length_cons]; omega)
  · rw [List.length_cons, Nat.even_iff] at hev
    omega
  · intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact hvi.notMem hz
    · exact hdij _ hz hz'
  · intro z hz y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have hya : y ≠ aj := fun h => hvj.notMem (h ▸ haj)
      simp [G.adj_comm z, hvi.adj_iff z hz, hya]
    · have hyv : y ≠ v := fun h => hvj.notMem (h ▸ hy)
      simp [hcij z hz y hy, hyv]

/-- Let `P₀, P₁, P₂` be disjoint paths, each with a vertex of the triangle `a₀, a₁, a₂` as an end.
Suppose that the edges of the triangle are the only edges between them, and that each path has a
vertex with the property `Q`. Then the three paths form a linkage. -/
theorem isTriangleLinkage_of_paths {G : SimpleGraph V} {Q : V → Prop} {a₀ a₁ a₂ : V}
    {P₀ P₁ P₂ : List V} (h₀ : IsPathList G P₀) (h₁ : IsPathList G P₁) (h₂ : IsPathList G P₂)
    (hd₀₁ : ∀ x ∈ P₀, x ∉ P₁) (hd₀₂ : ∀ x ∈ P₀, x ∉ P₂) (hd₁₂ : ∀ x ∈ P₁, x ∉ P₂)
    (he₀ : P₀.head? = some a₀ ∨ P₀.getLast? = some a₀)
    (he₁ : P₁.head? = some a₁ ∨ P₁.getLast? = some a₁)
    (he₂ : P₂.head? = some a₂ ∨ P₂.getLast? = some a₂)
    (ha₀₁ : G.Adj a₀ a₁) (ha₀₂ : G.Adj a₀ a₂) (ha₁₂ : G.Adj a₁ a₂)
    (hc₀₁ : ∀ x ∈ P₀, ∀ y ∈ P₁, G.Adj x y → x = a₀ ∧ y = a₁)
    (hc₀₂ : ∀ x ∈ P₀, ∀ y ∈ P₂, G.Adj x y → x = a₀ ∧ y = a₂)
    (hc₁₂ : ∀ x ∈ P₁, ∀ y ∈ P₂, G.Adj x y → x = a₁ ∧ y = a₂)
    (hQ₀ : ∃ x ∈ P₀, Q x) (hQ₁ : ∃ x ∈ P₁, Q x) (hQ₂ : ∃ x ∈ P₂, Q x) :
    IsTriangleLinkage G Q ![a₀, a₁, a₂] ![P₀, P₁, P₂] where
  isPathList i := by
    fin_cases i
    exacts [h₀, h₁, h₂]
  disjoint {i j} hij {x} :=
    fin3_pairs (motive := fun i j => x ∈ ![P₀, P₁, P₂] i → x ∉ ![P₀, P₁, P₂] j)
      (fun _ _ h hj hi => h hi hj) (hd₀₁ x) (hd₀₂ x) (hd₁₂ x) i j hij
  eq_end i := by
    fin_cases i
    exacts [he₀, he₁, he₂]
  adj_iff {i j} hij {x y} hx hy := by
    refine fin3_pairs (motive := fun i j => ∀ x ∈ ![P₀, P₁, P₂] i, ∀ y ∈ ![P₀, P₁, P₂] j,
      (G.Adj x y ↔ x = ![a₀, a₁, a₂] i ∧ y = ![a₀, a₁, a₂] j)) (fun i j h x hx y hy => ?_)
      (fun x hx y hy => ⟨hc₀₁ x hx y hy, ?_⟩) (fun x hx y hy => ⟨hc₀₂ x hx y hy, ?_⟩)
      (fun x hx y hy => ⟨hc₁₂ x hx y hy, ?_⟩) i j hij x hx y hy
    · rw [G.adj_comm, h y hy x hx, and_comm]
    all_goals rintro ⟨rfl, rfl⟩; assumption
  exists_mem i := by
    fin_cases i
    exacts [hQ₀, hQ₁, hQ₂]

/-- Let `G` be Berge, and let `v` be linkable onto the triangle `a 0, a 1, a 2`. Then `v` is
adjacent to at least two of the `a i`. This is statement 2.4 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem adj_two_of_linked_onto_triangle {G : SimpleGraph V} (hG : IsBerge G) {v : V}
    {a : Fin 3 → V} (hlink : VertexCanBeLinkedOntoTriangle G v a) :
    {i | G.Adj v (a i)}.Nontrivial := by
  obtain ⟨P, h⟩ := hlink
  by_cases hv : ∃ i, v ∈ P i
  · -- if `v` is on `P i`, then its neighbour on another path `P j` is `a j`
    obtain ⟨i, hi⟩ := hv
    have key : ∀ j, i ≠ j → G.Adj v (a j) := fun j hij => by
      obtain ⟨x, hx, hvx⟩ := h.exists_mem j
      exact ((h.adj_iff hij hi hx).mp hvx).2 ▸ hvx
    obtain ⟨j, k, hij, hik, hjk⟩ := fin3_exists_others i
    exact ⟨j, key j hij, k, key k hik, hjk⟩
  · rw [not_exists] at hv
    choose r x hr hs hb using fun i =>
      exists_path_from_neighbour (h.isPathList i) (h.eq_end i) (h.exists_mem i)
    obtain ⟨i, j, hij, hpar⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => Fin.ofNat 2 (r i).length) (by simp)
    replace hpar := congrArg Fin.val hpar
    have hij' := adj_pair_of_equal_parity_links hG
      (fun z hz hz' => h.disjoint hij (hs i z hz) (hs j z hz'))
      (fun x hx y hy => h.adj_iff hij (hs i x hx) (hs j y hy)) (hr i) (hr j)
      ⟨fun h => hv i (hs i v h), hb i⟩ ⟨fun h => hv j (hs j v h), hb j⟩ hpar
    exact ⟨i, hij'.1, j, hij'.2, hij⟩

/-- Let `S₁, S₂, S₃` be disjoint connected sets of a Berge graph with `aᵢ ∈ Sᵢ`, where `a₁, a₂, a₃`
is a triangle and the edges of the triangle are the only edges between the three sets. If `v` has a
neighbour in each of them, then `v` is adjacent to at least two of `a₁, a₂, a₃`. -/
theorem adj_two_of_connectedSets {G : SimpleGraph V} (hG : IsBerge G) {v a₁ a₂ a₃ : V}
    {S₁ S₂ S₃ : Set V} (h₁ : ConnectedSet G S₁) (h₂ : ConnectedSet G S₂) (h₃ : ConnectedSet G S₃)
    (ha₁ : a₁ ∈ S₁) (ha₂ : a₂ ∈ S₂) (ha₃ : a₃ ∈ S₃)
    (h12 : G.Adj a₁ a₂) (h13 : G.Adj a₁ a₃) (h23 : G.Adj a₂ a₃)
    (d12 : Disjoint S₁ S₂) (d13 : Disjoint S₁ S₃) (d23 : Disjoint S₂ S₃)
    (c12 : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = a₁ ∧ y = a₂)
    (c13 : ∀ x ∈ S₁, ∀ y ∈ S₃, G.Adj x y → x = a₁ ∧ y = a₃)
    (c23 : ∀ x ∈ S₂, ∀ y ∈ S₃, G.Adj x y → x = a₂ ∧ y = a₃)
    (hv₁ : ∃ x ∈ S₁, G.Adj v x) (hv₂ : ∃ x ∈ S₂, G.Adj v x) (hv₃ : ∃ x ∈ S₃, G.Adj v x) :
    (G.Adj v a₁ ∧ G.Adj v a₂) ∨ (G.Adj v a₁ ∧ G.Adj v a₃) ∨ (G.Adj v a₂ ∧ G.Adj v a₃) := by
  obtain ⟨x₁, hx₁, hvx₁⟩ := hv₁
  obtain ⟨x₂, hx₂, hvx₂⟩ := hv₂
  obtain ⟨x₃, hx₃, hvx₃⟩ := hv₃
  obtain ⟨p₁, hp₁, hs₁⟩ := h₁.exists_isPathFrom hx₁ ha₁
  obtain ⟨p₂, hp₂, hs₂⟩ := h₂.exists_isPathFrom hx₂ ha₂
  obtain ⟨p₃, hp₃, hs₃⟩ := h₃.exists_isPathFrom hx₃ ha₃
  exact fin3_cases_of_nontrivial <| adj_two_of_linked_onto_triangle hG
    ⟨_, isTriangleLinkage_of_paths
      hp₁.isPathList hp₂.isPathList hp₃.isPathList
      (fun x hx hx' => Set.disjoint_left.mp d12 (hs₁ x hx) (hs₂ x hx'))
      (fun x hx hx' => Set.disjoint_left.mp d13 (hs₁ x hx) (hs₃ x hx'))
      (fun x hx hx' => Set.disjoint_left.mp d23 (hs₂ x hx) (hs₃ x hx'))
      (Or.inr hp₁.getLast?_eq) (Or.inr hp₂.getLast?_eq) (Or.inr hp₃.getLast?_eq) h12 h13 h23
      (fun x hx y hy => c12 x (hs₁ x hx) y (hs₂ y hy))
      (fun x hx y hy => c13 x (hs₁ x hx) y (hs₃ y hy))
      (fun x hx y hy => c23 x (hs₂ x hx) y (hs₃ y hy))
      ⟨x₁, hp₁.ends_mem.1, hvx₁⟩ ⟨x₂, hp₂.ends_mem.1, hvx₂⟩
      ⟨x₃, hp₃.ends_mem.1, hvx₃⟩⟩

end PaperLib.PerfectGraph
