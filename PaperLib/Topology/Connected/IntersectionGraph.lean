module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic

/-!
# Connectedness via Intersection Graphs

This module characterizes disconnectedness of simple graphs via vertex bipartitions with no
crossing edges and proves that the union of a family of connected subspaces is preconnected
(respectively connected) whenever its intersection graph is preconnected (respectively connected).

## Main declarations

- `SimpleGraph.not_preconnected_iff_exists_partition`: characterization of `¬ G.Preconnected` by a
  nontrivial bipartition of the vertex set with no crossing edges.
- `SimpleGraph.not_connected_iff_isEmpty_or_exists_partition`: characterization of `¬ G.Connected`
  as emptiness of the vertex type or existence of a nontrivial edge-free bipartition.
- `Set.isPreconnected_iUnion_of_preconnected_intersectionGraph`: if each member of a family
  `S : V → Set X` is connected and `PaperLib.SimpleGraph.intersectionGraph S` is preconnected, then
  `⋃ v, S v` is preconnected.
- `Set.isConnected_iUnion_of_connected_intersectionGraph`: if each member of `S : V → Set X` is
  connected and `PaperLib.SimpleGraph.intersectionGraph S` is connected, then `⋃ v, S v` is
  connected.
- `Set.isConnected_biUnion_of_connected_intersectionGraph`: indexed-set version for
  `⋃ v ∈ I, S v`.

## References

- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  Chapter I (connectivity and vertex cuts).
- Kazimierz Kuratowski, *Topology*, Vol. II, Academic Press / PWN, 1968, §46 (connected unions
  of families of connected sets).
* Martin Klazar, *Thomassen's proof and Filippov's proof of the Weak Jordan Theorem*,
  arXiv:2604.04296 (2026) (source licensed under CC BY 4.0).

## Implementation notes

- All declarations are universe-polymorphic over arbitrary vertex and ambient space types.
- `Set.isConnected_iUnion_of_connected_intersectionGraph` infers nonemptiness of the index type
  `V` directly from `(PaperLib.SimpleGraph.intersectionGraph S).Connected` (`hG.nonempty`),
  avoiding any redundant `[Nonempty V]` typeclass parameter.
-/

public section

namespace SimpleGraph

private lemma walk_mem_left_of_no_crossing {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (huniv : A ∪ B = Set.univ) (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {u v : V} (w : G.Walk u v) (hu : u ∈ A) :
    v ∈ A := by
  induction w with
  | nil => exact hu
  | @cons u x v hadj _ ih =>
    have hx : x ∈ A ∪ B := huniv ▸ Set.mem_univ x
    rcases hx with hxA | hxB
    · exact ih hxA
    · exact absurd hadj (hno u hu x hxB)

/-- A simple graph `G` fails to be preconnected if and only if its vertex set partitions into two
nonempty disjoint sets `A` and `B` with no edge joining `A` to `B`. -/
theorem not_preconnected_iff_exists_partition {V : Type*} (G : SimpleGraph V) :
    ¬ G.Preconnected ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  constructor
  · intro hnot
    rw [SimpleGraph.Preconnected] at hnot
    push Not at hnot
    obtain ⟨u₀, v₀, hnot⟩ := hnot
    refine ⟨{w : V | G.Reachable u₀ w}, {w : V | G.Reachable u₀ w}ᶜ,
      ⟨u₀, SimpleGraph.Reachable.refl u₀⟩, ⟨v₀, hnot⟩, disjoint_compl_right,
      Set.union_compl_self _, ?_⟩
    intro u hu v hv hadj
    exact hv (hu.trans hadj.reachable)
  · rintro ⟨A, B, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hdisj, huniv, hno⟩ hpre
    obtain ⟨w⟩ := hpre u₀ v₀
    exact Set.disjoint_left.mp hdisj (walk_mem_left_of_no_crossing huniv hno w hu₀) hv₀

/-- A simple graph `G` fails to be connected if and only if its vertex type is empty or its vertex
set partitions into two nonempty disjoint sets `A` and `B` with no edge joining `A` to `B`. -/
theorem not_connected_iff_isEmpty_or_exists_partition {V : Type*} (G : SimpleGraph V) :
    ¬ G.Connected ↔
      IsEmpty V ∨
        ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
          ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  rw [← G.not_preconnected_iff_exists_partition, SimpleGraph.connected_iff, not_and_or,
    not_nonempty_iff, or_comm]

end SimpleGraph

namespace Set

private lemma subset_left_or_right_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S A B : Set X} (hS : IsPreconnected S) (hAo : IsOpen A) (hBo : IsOpen B)
    (hcov : S ⊆ A ∪ B) (hdisj : ¬ (S ∩ (A ∩ B)).Nonempty) :
    S ⊆ A ∨ S ⊆ B := by
  by_cases hB : (S ∩ B).Nonempty
  · by_cases hA : (S ∩ A).Nonempty
    · exact absurd (hS A B hAo hBo hcov hA hB) hdisj
    · refine Or.inr fun x hx ↦ ?_
      rcases hcov hx with hxA | hxB
      · exact absurd ⟨x, hx, hxA⟩ hA
      · exact hxB
  · refine Or.inl fun x hx ↦ ?_
    rcases hcov hx with hxA | hxB
    · exact hxA
    · exact absurd ⟨x, hx, hxB⟩ hB

/-- If every set in a family `S : V → Set X` is connected and the intersection graph
`PaperLib.SimpleGraph.intersectionGraph S` is preconnected, then `⋃ v, S v` is preconnected. -/
theorem isPreconnected_iUnion_of_preconnected_intersectionGraph {X V : Type*}
    [TopologicalSpace X] (S : V → Set X) (hS : ∀ v, IsConnected (S v))
    (hG : (PaperLib.SimpleGraph.intersectionGraph S).Preconnected) :
    IsPreconnected (⋃ v, S v) := by
  intro A B hAo hBo hcov hUA hUB
  by_contra hdisj
  have hsub_or : ∀ v : V, S v ⊆ A ∨ S v ⊆ B := fun v ↦
    subset_left_or_right_of_isPreconnected (hS v).isPreconnected hAo hBo
      ((subset_iUnion S v).trans hcov)
      fun ⟨x, hxv, hxAB⟩ ↦ hdisj ⟨x, mem_iUnion.mpr ⟨v, hxv⟩, hxAB⟩
  let VA : Set V := {v : V | S v ⊆ A}
  let VB : Set V := {v : V | S v ⊆ B}
  have hVA_ne : VA.Nonempty := by
    obtain ⟨x, hxU, hxA⟩ := hUA
    obtain ⟨v, hxv⟩ := mem_iUnion.mp hxU
    refine ⟨v, (hsub_or v).resolve_right fun hvB ↦ ?_⟩
    exact hdisj ⟨x, mem_iUnion.mpr ⟨v, hxv⟩, hxA, hvB hxv⟩
  have hVB_ne : VB.Nonempty := by
    obtain ⟨x, hxU, hxB⟩ := hUB
    obtain ⟨v, hxv⟩ := mem_iUnion.mp hxU
    refine ⟨v, (hsub_or v).resolve_left fun hvA ↦ ?_⟩
    exact hdisj ⟨x, mem_iUnion.mpr ⟨v, hxv⟩, hvA hxv, hxB⟩
  have hV_disj : Disjoint VA VB := by
    rw [disjoint_left]
    intro v hvA hvB
    obtain ⟨x, hxv⟩ := (hS v).nonempty
    exact hdisj ⟨x, mem_iUnion.mpr ⟨v, hxv⟩, hvA hxv, hvB hxv⟩
  have hV_univ : VA ∪ VB = univ := by
    ext v
    simp only [mem_union, mem_univ, iff_true]
    exact hsub_or v
  have hV_no : ∀ u ∈ VA, ∀ v ∈ VB, ¬ (PaperLib.SimpleGraph.intersectionGraph S).Adj u v := by
    rintro u huA v hvB ⟨_, x, hxu, hxv⟩
    exact hdisj ⟨x, mem_iUnion.mpr ⟨u, hxu⟩, huA hxu, hvB hxv⟩
  exact absurd hG
    ((PaperLib.SimpleGraph.intersectionGraph S).not_preconnected_iff_exists_partition.mpr
      ⟨VA, VB, hVA_ne, hVB_ne, hV_disj, hV_univ, hV_no⟩)

/-- If every set in a family `S : V → Set X` is connected and the intersection graph
`PaperLib.SimpleGraph.intersectionGraph S` is connected, then `⋃ v, S v` is connected. -/
theorem isConnected_iUnion_of_connected_intersectionGraph {X V : Type*}
    [TopologicalSpace X] (S : V → Set X) (hS : ∀ v, IsConnected (S v))
    (hG : (PaperLib.SimpleGraph.intersectionGraph S).Connected) :
    IsConnected (⋃ v, S v) := by
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨x₀, hx₀⟩ := (hS v₀).nonempty
  exact ⟨⟨x₀, mem_iUnion.mpr ⟨v₀, hx₀⟩⟩,
    isPreconnected_iUnion_of_preconnected_intersectionGraph S hS hG.preconnected⟩

/-- If every set `S v` for `v ∈ I` is connected and the intersection graph of the restricted
family `fun v : I ↦ S v.1` is connected, then `⋃ v ∈ I, S v` is connected. -/
theorem isConnected_biUnion_of_connected_intersectionGraph {X V : Type*}
    [TopologicalSpace X] {I : Set V} (S : V → Set X) (hS : ∀ v ∈ I, IsConnected (S v))
    (hG : (PaperLib.SimpleGraph.intersectionGraph (fun v : I ↦ S v.val)).Connected) :
    IsConnected (⋃ v ∈ I, S v) := by
  rw [biUnion_eq_iUnion]
  exact isConnected_iUnion_of_connected_intersectionGraph (fun v : I ↦ S v.val)
    (fun v ↦ hS v.val v.property) hG

end Set
