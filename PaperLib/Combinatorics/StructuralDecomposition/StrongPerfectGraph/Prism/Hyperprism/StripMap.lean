/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.LocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.SideSkew
import Mathlib.Tactic.TypeStar

/-!
# Two-joins from a hyperprism

In a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew partition, take a
maximal hyperprism. Every component of the remaining vertices has all its attachments in one strip,
and not all of them are in `A` or in `B`. We add every component to its strip. This divides the
vertices of the graph into three sets, and the only edges between these sets are the edges of the
hyperprism. One of these sets and the union of the other two form a proper 2-join, unless the set is
the vertex set of a path between a single vertex of `A` and a single vertex of `B`.

## Main definitions

* `IsStripMap`: a map that assigns every vertex to a strip

## Main results

* `HyperprismSetup.exists_isStripMap`: every component is assigned to a strip
* `IsStripMap.admitsProper2Join_or_exists_isRung`: a proper 2-join or a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B K : Set V} {c : V → Fin 3}
  {i j : Fin 3} {u v : V}

/-- The map `c` assigns every vertex of the graph to one of the strips. The only edges between
vertices of different strips are inside `A` and inside `B`, and every vertex is joined to `A` and to
`B` by paths in its strip. -/
structure IsStripMap (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) (c : V → Fin 3) :
    Prop where
  /-- A vertex of the strip `S i` is assigned to this strip. -/
  eq_of_mem {i : Fin 3} {v : V} (hv : v ∈ S i) : c v = i
  /-- An edge between different strips is inside `A` or inside `B`. -/
  mem_of_adj {u v : V} (hadj : G.Adj u v) (hne : c u ≠ c v) : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)
  /-- Every vertex reaches `A` in its strip. -/
  exists_reachableIn_a (v : V) : ∃ x ∈ A, ReachableIn G {w | c w = c v} v x
  /-- Every vertex reaches `B` in its strip. -/
  exists_reachableIn_b (v : V) : ∃ y ∈ B, ReachableIn G {w | c w = c v} v y

/-- Let `K` be a nonempty component of the vertices outside a maximal hyperprism. Then there is a
strip that contains all neighbours of `K` in the hyperprism, and it contains at least one. -/
private theorem exists_strip [Finite V] (h : HyperprismSetup G S A B)
    (hK : IsComponent G {v | ∀ i, v ∉ S i} K) (hne : K.Nonempty) :
    ∃ i, (∃ z ∈ K, ∃ v ∈ S i, G.Adj z v) ∧ ∀ z ∈ K, ∀ j, ∀ v ∈ S j, G.Adj z v → j = i := by
  -- some neighbour is not in `A`, and some neighbour is not in `B`
  have hbal := h.not_admitsBalancedSkewPartition
  have hnA := mt (h.toIsHyperprism.admitsBalancedSkewPartition h.isBerge hK hne) hbal
  have hnB := mt (h.toIsHyperprism.swap.admitsBalancedSkewPartition h.isBerge hK hne) hbal
  push Not at hnA hnB
  obtain ⟨z, hz, i, u, hu, hzu, huA⟩ := hnA
  obtain ⟨z', hz', i', u', hu', hzu', huB'⟩ := hnB
  have hlocal : ∀ ⦃j k⦄, j ≠ k → ∀ v ∈ S j, ∀ w ∈ S k, (∃ z ∈ K, G.Adj z v) →
      (∃ z ∈ K, G.Adj z w) → (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    intro j k hjk v hv w hw hKv hKw
    by_contra hc
    rw [← h.adj_iff hjk v hv w hw] at hc
    exact h.not_isNonlocal hK.connectedSet (fun z hz => hK.subset hz)
      ⟨j, k, hjk, v, hv, w, hw, hc, hKv, hKw⟩
  refine ⟨i, ⟨z, hz, u, hu, hzu⟩, fun y hy j v hv hyv => ?_⟩
  have hii : i' = i := by
    by_contra hne
    have := hlocal hne u' hu' u hu ⟨z', hz', hzu'⟩ ⟨z, hz, hzu⟩
    tauto
  subst hii
  by_contra hne
  have h1 := hlocal hne v hv u hu ⟨y, hy, hyv⟩ ⟨z, hz, hzu⟩
  have h2 := hlocal hne v hv u' hu' ⟨y, hy, hyv⟩ ⟨z', hz', hzu'⟩
  have := fun hvA : v ∈ A => Set.disjoint_left.mp h.disjoint_ends hvA
  tauto

/-- In a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew partition, every
vertex can be assigned to a strip of a maximal hyperprism. -/
theorem HyperprismSetup.exists_isStripMap [Finite V] (h : HyperprismSetup G S A B) :
    ∃ c, IsStripMap G S A B c := by
  have hex : ∀ v, ∃ i, v ∈ S i ∨ ∃ K, IsComponent G {v | ∀ i, v ∉ S i} K ∧ v ∈ K ∧
      (∃ z ∈ K, ∃ w ∈ S i, G.Adj z w) ∧ ∀ z ∈ K, ∀ j, ∀ w ∈ S j, G.Adj z w → j = i := by
    intro v
    by_cases hv : ∃ i, v ∈ S i
    · exact hv.imp fun _ => Or.inl
    · obtain ⟨K, hK, hvK⟩ := exists_isComponent_mem G {v | ∀ i, v ∉ S i} (not_exists.mp hv)
      obtain ⟨i, hi⟩ := exists_strip h hK ⟨v, hvK⟩
      exact ⟨i, Or.inr ⟨K, hK, hvK, hi⟩⟩
  choose c hc using hex
  have hmem : ∀ {i v}, v ∈ S i → c v = i := by
    intro i v hv
    rcases hc v with hv' | ⟨K, hK, hvK, -⟩
    · by_contra hne
      exact h.disjoint hne hv' hv
    · exact absurd hv (hK.subset hvK i)
  -- all vertices of a component are assigned to the strip that contains its neighbours
  have hcomp : ∀ {K v z w}, IsComponent G {v | ∀ i, v ∉ S i} K → v ∈ K → z ∈ K → w ∈ S (c v) →
      G.Adj z w → ∀ y ∈ K, c y = c v := by
    intro K v z w hK hvK hz hw hzw y hy
    rcases hc y with hy' | ⟨K', hK', hyK', -, hall⟩
    · exact absurd hy' (hK.subset hy _)
    · have hKK : K' = K := by
        by_contra hne
        exact Set.disjoint_left.mp (hK'.disjoint hK hne) hyK' hy
      exact (hall z (hKK ▸ hz) _ w hw hzw).symm
  have hout : ∀ {u v}, G.Adj u v → u ∉ S (c u) → c u = c v := by
    intro u v huv hu
    obtain ⟨K, hK, huK, ⟨z, hz, w, hw, hzw⟩, hall⟩ := (hc u).resolve_left hu
    by_cases hv : ∃ j, v ∈ S j
    · obtain ⟨j, hj⟩ := hv
      rw [hmem hj, hall u huK j v hj huv]
    · exact (hcomp hK huK hz hw hzw v (hK.mem_of_adj huK (not_exists.mp hv) huv)).symm
  have hreach : ∀ v, (∃ x ∈ A, ReachableIn G {w | c w = c v} v x) ∧
      ∃ y ∈ B, ReachableIn G {w | c w = c v} v y := by
    have hS : ∀ v, v ∈ S (c v) → (∃ x ∈ A, ReachableIn G {w | c w = c v} v x) ∧
        ∃ y ∈ B, ReachableIn G {w | c w = c v} v y := by
      intro v hv
      obtain ⟨p, x, y, hp, hvp⟩ := h.exists_rung hv
      have hreach := fun {w} => (hp.isPathFrom.isPathList.connectedSet_setOf_mem
        ).reachableIn (X := {w | c w = c v}) (b := w) (fun z hz => hmem (hp.subset hz)) hvp
      have hends := hp.isPathFrom.ends_mem
      exact ⟨⟨x, hp.a_mem, hreach hends.1⟩, y, hp.b_mem, hreach hends.2⟩
    intro v
    by_cases hv : v ∈ S (c v)
    · exact hS v hv
    · obtain ⟨K, hK, hvK, ⟨z, hz, w, hw, hzw⟩, -⟩ := (hc v).resolve_left hv
      have hKv := hcomp hK hvK hz hw hzw
      have hwv : c w = c v := hmem hw
      have hvw : ReachableIn G {w | c w = c v} v w :=
        (hK.connectedSet.reachableIn (fun y hy => hKv y hy) hvK hz).trans
          (.of_adj (hKv z hz) hwv hzw)
      obtain ⟨⟨x, hx, hwx⟩, y, hy, hwy⟩ := hS w (hwv ▸ hw)
      rw [hwv] at hwx hwy
      exact ⟨⟨x, hx, hvw.trans hwx⟩, y, hy, hvw.trans hwy⟩
  refine ⟨c, hmem, fun {u v} huv hne => ?_, fun v => (hreach v).1, fun v => (hreach v).2⟩
  have hu : u ∈ S (c u) := by_contra fun hu => hne (hout huv hu)
  have hv : v ∈ S (c v) := by_contra fun hv => hne (hout huv.symm hv).symm
  exact (h.adj_iff hne u hu v hv).mp huv

namespace IsStripMap

/-- Two vertices of different strips are adjacent exactly when both are in `A` or both are in `B`.
-/
theorem adj_iff (hc : IsStripMap G S A B c) (h : IsHyperprism G S A B) (hne : c u ≠ c v) :
    G.Adj u v ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  refine ⟨fun hadj => hc.mem_of_adj hadj hne, fun hm => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_mem (v := u) (hm.imp And.left And.left)
  obtain ⟨j, hj⟩ := h.exists_mem (v := v) (hm.imp And.right And.right)
  have hij : i ≠ j := fun hij => hne (by rw [hc.eq_of_mem hi, hc.eq_of_mem hj, hij])
  exact (h.adj_iff hij u hi v hj).mpr hm

/-- Either the graph admits a proper 2-join, or the vertices assigned to the strip `S i` are the
vertices of a path between a vertex of `A` and a vertex of `B`, with no other vertices in `A` and
`B`. -/
theorem admitsProper2Join_or_exists_isRung (hc : IsStripMap G S A B c)
    (h : IsHyperprism G S A B) (i : Fin 3) :
    AdmitsProper2Join G ∨ ∃ p x y, IsRung G {v | c v = i} A B p x y ∧ ∀ v, c v = i → v ∈ p := by
  refine or_iff_not_imp_right.mpr fun hno => ?_
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  have hAB := h.disjoint_ends
  have hdisj : ∀ X : Set V, Disjoint (A ∩ X) (B ∩ X) := fun X =>
    hAB.mono Set.inter_subset_left Set.inter_subset_left
  have ha : ∀ j, c (a j) = j := fun j => hc.eq_of_mem (hR j).left_mem
  have hb : ∀ j, c (b j) = j := fun j => hc.eq_of_mem (hR j).right_mem
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  refine ⟨{v | c v = i}, A ∩ {v | c v = i}, B ∩ {v | c v = i}, {v | c v = i}ᶜ,
    A ∩ {v | c v = i}ᶜ, B ∩ {v | c v = i}ᶜ, isCompl_compl, ?_, ?_, fun u hu v hv => ?_⟩
  · refine .of_reachableIn Set.inter_subset_right Set.inter_subset_right ⟨a i, (hR i).a_mem, ha i⟩
      ⟨b i, (hR i).b_mem, hb i⟩ (hdisj _) (fun v hv => ⟨?_, ?_⟩) fun x y hx hy p hp hpX => ?_
    · obtain rfl := hv
      obtain ⟨x, hx, hvx⟩ := hc.exists_reachableIn_a v
      exact ⟨x, ⟨hx, hvx.mem_right⟩, hvx⟩
    · obtain rfl := hv
      obtain ⟨y, hy, hvy⟩ := hc.exists_reachableIn_b v
      exact ⟨y, ⟨hy, hvy.mem_right⟩, hvy⟩
    · have hpX' : ∀ z, z ∈ p ↔ c z = i := fun z => Set.ext_iff.mp hpX z
      refine absurd ⟨p, x, y, ⟨hp, fun hz => (hpX' _).mp hz, fun {z} hz => ?_, fun {z} hz => ?_⟩,
        fun z hz => (hpX' z).mpr hz⟩ hno
      · simpa [(hpX' z).mp hz] using Set.ext_iff.mp hx z
      · simpa [(hpX' z).mp hz] using Set.ext_iff.mp hy z
  · refine .of_reachableIn Set.inter_subset_right Set.inter_subset_right
      ⟨a j, (hR j).a_mem, fun he => hj ((ha j).symm.trans he)⟩
      ⟨b j, (hR j).b_mem, fun he => hj ((hb j).symm.trans he)⟩ (hdisj _) (fun v hv => ?_)
      fun x y hx _ p _ _ => ?_
    · have hsub : {w | c w = c v} ⊆ {v | c v = i}ᶜ := fun w hw he => hv (hw.symm.trans he)
      obtain ⟨x, hx, hvx⟩ := hc.exists_reachableIn_a v
      obtain ⟨y, hy, hvy⟩ := hc.exists_reachableIn_b v
      exact ⟨⟨x, ⟨hx, hsub hvx.mem_right⟩, hvx.mono le_rfl hsub⟩,
        y, ⟨hy, hsub hvy.mem_right⟩, hvy.mono le_rfl hsub⟩
    · have hax : ∀ l ≠ i, a l = x := fun l hl =>
        (Set.ext_iff.mp hx (a l)).mp ⟨(hR l).a_mem, fun he => hl ((ha l).symm.trans he)⟩
      have hcjk := congrArg c ((hax k hki).trans (hax j hj).symm)
      exact absurd ((ha k).symm.trans (hcjk.trans (ha j))) hkj
  · have hu' : c u = i := hu
    have hv' : c v ≠ i := hv
    simp [hc.adj_iff h (hu'.trans_ne hv'.symm), hu', hv']

end IsStripMap

/-! ### Examples -/

/-- The graph used in the witness below: the triangles `0 1 2` and `3 4 5`, joined by the edges
`0 3`, `1 4` and `2 5`. -/
private def stripMapWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x.val < 3 ↔ y.val < 3) ∨ y.val = x.val + 3

/-- The residue modulo `3` assigns every vertex to one of the strips `{0, 3}`, `{1, 4}`, `{2, 5}`.
-/
example : IsStripMap stripMapWitness (fun i => {v | v.val % 3 = i.val}) {v | v.val < 3}
    {v | 3 ≤ v.val} (fun v => ⟨v % 3, by omega⟩) := by
  have hreach : ∀ v x : Fin 6, v.val % 3 = x.val % 3 → ReachableIn stripMapWitness
      {w | (⟨w % 3, by omega⟩ : Fin 3) = ⟨v % 3, by omega⟩} v x := fun v x hvx => by
    by_cases he : v = x
    · subst he
      exact .refl rfl
    · refine .of_adj rfl (Fin.ext hvx.symm) ?_
      rw [stripMapWitness, SimpleGraph.fromRel_adj]
      omega
  refine ⟨fun hv => Fin.ext hv, fun {u v} hadj hne => ?_,
    fun v => ⟨⟨v % 3, by omega⟩, ?_, hreach _ _ ?_⟩,
    fun v => ⟨⟨v % 3 + 3, by omega⟩, ?_, hreach _ _ ?_⟩⟩
  all_goals simp only [Set.mem_ofPred_eq, stripMapWitness, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff] at *
  all_goals omega

end PaperLib.PerfectGraph
