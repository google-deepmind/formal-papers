/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path from a complete vertex to the start of the path

Let `G` be in `F₆` with no balanced skew partition, and let `X` be nonempty. Let `p` be a path with
at least two vertices avoiding `X`, whose only `X`-complete vertex is its first vertex `p₁`. Let `z`
be an `X`-complete vertex outside `X` and off `p` that is not adjacent to `p₁`. This file finds a
path `Q` from `z` to `p₁` whose second vertex is adjacent to `z` and whose internal vertices neither
lie in `X` nor are `X`-complete. The path comes from the result that the vertices outside two
complete sets form a connected set.

## Main results

* `exists_path_from_complete_vertex_to_head`: the path from `z` to `p₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Packages a path `Q` from `z` to `p₁` whose interior avoids `X` and `X`-complete vertices
together with its second vertex `q`. -/
private lemma path_to_head_package {V : Type*} {G : SimpleGraph V} {X : Set V}
    {p Q : List V} {p₁ z : V} (hQ : IsPathFrom G Q z p₁) (hzp₁ne : z ≠ p₁) (hzp₁ : ¬ G.Adj z p₁)
    (hinterGood : ∀ v ∈ interior Q, v ∉ X ∧ ¬ VertexComplete G v X)
    (hmem : (∃ w ∈ p, G.Adj z w) → ∀ v ∈ Q, v = z ∨ v ∈ p) :
    ∃ (Q' : List V) (q : V),
      IsPathFrom G Q' z p₁ ∧ Q'.tail.head? = some q ∧ 3 ≤ Q'.length ∧
      q ∈ interior Q' ∧ G.Adj z q ∧ q ∉ X ∧ ¬ VertexComplete G q X ∧
      (∀ v ∈ interior Q', v ∉ X ∧ ¬ VertexComplete G v X) ∧
      ((∃ w ∈ p, G.Adj z w) → ∀ v ∈ Q', v = z ∨ v ∈ p) := by
  have hQlen : 3 ≤ Q.length := three_le_length_of_not_adj hQ hzp₁ne hzp₁
  let q : V := Q[1]'(by omega)
  have hqint : q ∈ interior Q := getElem_mem_interior hQ.isPathList (by omega) (by omega) (by omega)
  have hzq : G.Adj z q := by
    have hadj := path_adj_succ hQ.isPathList (show 0 + 1 < Q.length by omega)
    have hzero : Q[0]'(by omega) = z := getElem_zero_of_head? hQ.head?_eq (by omega)
    simpa [q, hzero] using hadj
  refine ⟨Q, q, hQ, ?_, hQlen, hqint, hzq, (hinterGood q hqint).1, (hinterGood q hqint).2,
    hinterGood, hmem⟩
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)]
  congr 1; simp [q, List.getElem_tail]

/-- Finds a path from `z` to `p₁` whose interior avoids both `X` and all `X`-complete vertices when
some vertex `pₙ` lies outside both sets. -/
private theorem exists_path_outside_complete_pair {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF6 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (X : Set V) (hX : X.Nonempty) {p₁ pₙ z : V} (hzp₁ne : z ≠ p₁)
    (hp₁comp : VertexComplete G p₁ X) (hzcomp : VertexComplete G z X)
    (hpₙnotcomp : ¬ VertexComplete G pₙ X) (hpₙX : pₙ ∉ X) :
    ∃ Q : List V, IsPathFrom G Q z p₁ ∧
      ∀ v ∈ interior Q, v ∉ X ∧ ¬ VertexComplete G v X := by
  let C : Set V := {w : V | VertexComplete G w X}
  have hCX : Disjoint C X := Set.disjoint_left.mpr fun c hcC hcX => G.irrefl (hcC c hcX)
  have hCcomplete : G.IsCompleteBetween C X := fun _ hcC x hx => hcC x hx
  have hCnt : C.Nontrivial := ⟨z, hzcomp, p₁, hp₁comp, hzp₁ne⟩
  have hnotuniv : C ∪ X ≠ Set.univ := fun heq => by
    rcases (heq ▸ Set.mem_univ pₙ : pₙ ∈ C ∪ X) with hpₙC | hpₙX'
    · exact hpₙnotcomp hpₙC
    · exact hpₙX hpₙX'
  obtain ⟨hconn, hattach⟩ :=
    (connectedSet_outside_complete_pair G hG hbsp C X ⟨z, hzcomp⟩ hX hCX hCcomplete).2 hnotuniv
  obtain ⟨Q, hQ, hQint⟩ :=
    exists_path_interior_subset hconn (hattach hCnt z hzcomp) (hattach hCnt p₁ hp₁comp)
  exact ⟨Q, hQ, fun v hv =>
    ⟨fun hvX => hQint v hv (Or.inr hvX), fun hvc => hQint v hv (Or.inl hvc)⟩⟩

/-- Let `G` be in `F₆` with no balanced skew partition, and let `X` be nonempty. Let `p` be a path
with at least two vertices, avoiding `X`, whose only `X`-complete vertex is its first vertex `p₁`.
Let `z` be `X`-complete and off `p`, and not adjacent to `p₁`. Then some path `Q` from
`z` to `p₁` with at least three vertices has its second vertex `q` adjacent to `z`, and no internal
vertex of `Q` lies in `X` or is `X`-complete. If `z` has a neighbour in `p`, then every vertex of
`Q` other than `z` lies in `p`. -/
theorem exists_path_from_complete_vertex_to_head
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF6 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (X : Set V) (hX : X.Nonempty)
    (p : List V) (p₁ pₙ z : V)
    (hp : IsPathList G p) (hn : 2 ≤ p.length)
    (hpX : ∀ w ∈ p, w ∉ X)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hzp : z ∉ p)
    (hzcomp : VertexComplete G z X) (hzp₁ : ¬ G.Adj z p₁) :
    ∃ (Q : List V) (q : V),
      IsPathFrom G Q z p₁ ∧
      Q.tail.head? = some q ∧ 3 ≤ Q.length ∧
      q ∈ interior Q ∧ G.Adj z q ∧
      q ∉ X ∧ ¬ VertexComplete G q X ∧
      (∀ v ∈ interior Q, v ∉ X ∧ ¬ VertexComplete G v X) ∧
      ((∃ w ∈ p, G.Adj z w) → ∀ v ∈ Q, v = z ∨ v ∈ p) := by
  classical
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpₙmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hpos : 0 < p.length := by omega
  have hp₁val : p[0]'hpos = p₁ := getElem_zero_of_head? hhead hpos
  have hpₙval : p[p.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hlast hpos
  have hp₁pₙ : p₁ ≠ pₙ := fun heq =>
    path_ne_of_ne_index hp hpos (show p.length - 1 < p.length by omega) (by omega)
      (by rw [hp₁val, hpₙval, heq])
  have hpₙnotcomp : ¬ VertexComplete G pₙ X := fun hc => hp₁pₙ ((hXuniq pₙ hpₙmem).mp hc).symm
  have hzp₁ne : z ≠ p₁ := fun heq => hzp (heq ▸ hp₁mem)
  by_cases hsees : ∃ w ∈ p, G.Adj z w
  · obtain ⟨a, hap, hza⟩ := hsees
    have huconn : ConnectedSet G ({w : V | w ∈ p} ∪ {z}) :=
      connectedSet_union_singleton (connectedSet_setOf_mem_of_isPathList hp) ⟨a, hap, hza⟩
    obtain ⟨Q, hQ, hQmem⟩ :=
      exists_isPathFrom_of_connected huconn (Or.inr rfl) (Or.inl hp₁mem)
    refine path_to_head_package hQ hzp₁ne hzp₁ (fun v hv => ?_) (fun _ v hv => ?_)
    · have hvp : v ∈ p := (hQmem v (interior_subset hv)).resolve_right fun hvz =>
        ((mem_interior_iff_of_pathFrom hQ).mp hv).2.1 (by simpa using hvz)
      exact ⟨hpX v hvp, fun hc =>
        ((mem_interior_iff_of_pathFrom hQ).mp hv).2.2 ((hXuniq v hvp).mp hc)⟩
    · rcases hQmem v hv with hvp | hvz
      · exact Or.inr hvp
      · exact Or.inl (by simpa using hvz)
  · obtain ⟨Q, hQ, hinterGood⟩ := exists_path_outside_complete_pair G hG hbsp X hX hzp₁ne
      ((hXuniq p₁ hp₁mem).mpr rfl) hzcomp hpₙnotcomp (hpX pₙ hpₙmem)
    exact path_to_head_package hQ hzp₁ne hzp₁ hinterGood (fun hs => (hsees hs).elim)

end PaperLib.PerfectGraph
