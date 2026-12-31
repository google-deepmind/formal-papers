/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs

An odd hole of a graph is an induced cycle of odd length at least five, and a graph is Berge if
neither the graph nor its complement has an odd hole. Odd holes and their complements are not
perfect, so every perfect graph is Berge. This file proves that fact, shows that bipartite,
acyclic, chordal, split graphs and cographs are Berge, and uses the cycle on seven vertices to show
that neither half of the Berge condition implies the other.

## Main definitions

- `PaperLib.SimpleGraph.HasOddHole`: some cycle of odd length at least five is an induced
  subgraph.
- `PaperLib.SimpleGraph.IsBerge`: neither the graph nor its complement has an odd hole.

## Main results

- `PaperLib.SimpleGraph.isBerge_compl_iff`, `PaperLib.SimpleGraph.IsBerge.induce`,
  `PaperLib.SimpleGraph.Iso.isBerge_iff`: being Berge is closed under complements, induced
  subgraphs and isomorphisms.
- `PaperLib.SimpleGraph.cliqueNum_cycleGraph_of_four_le`,
  `PaperLib.SimpleGraph.cliqueNum_compl_cycleGraph_of_odd_five_le`,
  `PaperLib.SimpleGraph.not_colorable_compl_cycleGraph_of_odd_five_le`: clique numbers of cycles
  and of their complements, and a coloring bound for odd antiholes.
- `PaperLib.SimpleGraph.IsPerfect.isBerge`: every perfect graph is Berge.
- `PaperLib.SimpleGraph.Colorable.isPerfect_of_two`: every bipartite graph is perfect.
- `PaperLib.SimpleGraph.not_hasOddHole_compl_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_isPerfect_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_seven`: the cycle on seven vertices and its
  complement each satisfy one half of the Berge condition and are not perfect.

## References

- C. Berge, *Färbung von Graphen, deren sämtliche bzw. deren ungerade Kreise starr sind*,
  Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe 10 (1961), 114–115.
- M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*,
  Ann. of Math. (2) 164 (2006), 51–229, doi:10.4007/annals.2006.164.51.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PerfectGraph

/-! ### Odd holes and Berge graphs -/

section OddHoleAndBerge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` has an *odd hole* if some odd cycle graph `cycleGraph n` with `n ≥ 5` embeds
into `G` as an induced subgraph. -/
@[expose] def HasOddHole (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G)

/-- Definitional expansion of `PaperLib.SimpleGraph.HasOddHole`. -/
lemma hasOddHole_def (G : SimpleGraph V) :
    HasOddHole G = ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) := rfl

-- `@[simp]` omitted on `hasOddHole_iff` so `not_hasOddHole_bot` and `not_hasOddHole_top` stay in
-- `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.HasOddHole`. -/
@[grind =]
theorem hasOddHole_iff :
    HasOddHole G ↔ ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) :=
  Iff.rfl

/-- An induced graph embedding `G ↪g H` pushes odd holes forward from `G` to `H`. -/
theorem Embedding.hasOddHole (f : G ↪g H) (hG : HasOddHole G) : HasOddHole H :=
  let ⟨n, hodd, hn, ⟨e⟩⟩ := hG
  ⟨n, hodd, hn, ⟨f.comp e⟩⟩

/-- Existence of an odd hole is invariant under graph isomorphism. -/
theorem Iso.hasOddHole_iff (e : G ≃g H) : HasOddHole G ↔ HasOddHole H :=
  ⟨Embedding.hasOddHole e.toEmbedding, Embedding.hasOddHole e.symm.toEmbedding⟩

/-- The edgeless simple graph `⊥` contains no odd hole. -/
@[simp]
theorem not_hasOddHole_bot : ¬ HasOddHole (⊥ : SimpleGraph V) := by
  rintro ⟨n, _, hn, ⟨f⟩⟩
  have : NeZero n := ⟨by omega⟩
  exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) 0)

/-- The complete simple graph `⊤` contains no odd hole. -/
@[simp]
theorem not_hasOddHole_top : ¬ HasOddHole (⊤ : SimpleGraph V) := by
  rintro ⟨n, _, hn, ⟨f⟩⟩
  have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne (by simp)))
  rw [TauCeti.cycleGraph_adj_iff_val (by omega)] at hadj
  dsimp only at hadj
  omega

/-- A simple graph `G` is a *Berge graph* if neither `G` nor its complement `Gᶜ` contains an odd
hole (equivalently, `G` contains neither an odd hole nor an odd antihole). -/
@[expose] def IsBerge (G : SimpleGraph V) : Prop :=
  ¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBerge`. -/
lemma isBerge_def (G : SimpleGraph V) : IsBerge G = (¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ) := rfl

-- `@[simp]` omitted on `isBerge_iff` so `isBerge_compl_iff`, `isBerge_bot`, and `isBerge_top`
-- stay in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.IsBerge`. -/
@[grind =]
theorem isBerge_iff : IsBerge G ↔ ¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ := Iff.rfl

/-- A simple graph `G` is Berge if and only if for every odd integer `n ≥ 5`, `cycleGraph n`
embeds as an induced subgraph into neither `G` nor `Gᶜ`. -/
theorem isBerge_iff_forall_isEmpty_cycleGraph_embedding :
    IsBerge G ↔ ∀ n : ℕ, Odd n → 5 ≤ n →
      IsEmpty (cycleGraph n ↪g G) ∧ IsEmpty (cycleGraph n ↪g Gᶜ) := by
  simp only [isBerge_iff, hasOddHole_iff, not_exists, not_and, not_nonempty_iff, forall_and]

/-- A Berge graph contains no odd hole. -/
theorem IsBerge.not_hasOddHole (hG : IsBerge G) : ¬ HasOddHole G := hG.1

/-- The complement of a Berge graph contains no odd hole (no odd antihole in `G`). -/
theorem IsBerge.not_hasOddHole_compl (hG : IsBerge G) : ¬ HasOddHole Gᶜ := hG.2

/-- The complement `Gᶜ` of any Berge graph `G` is Berge. -/
theorem IsBerge.compl (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩

/-- A simple graph's complement `Gᶜ` is Berge if and only if `G` is Berge. -/
@[simp]
theorem isBerge_compl_iff : IsBerge Gᶜ ↔ IsBerge G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsBerge.compl⟩

/-- Pulling back along an induced graph embedding `G ↪g H` preserves the Berge property. -/
theorem Embedding.isBerge (f : G ↪g H) (hH : IsBerge H) : IsBerge G :=
  ⟨fun h ↦ hH.1 (Embedding.hasOddHole f h),
    fun h ↦ hH.2 (Embedding.hasOddHole (Embedding.complEquiv f) h)⟩

/-- Being Berge is hereditary: every induced subgraph `G.induce S` of a Berge graph `G` is
Berge. -/
theorem IsBerge.induce (hG : IsBerge G) (S : Set V) : IsBerge (G.induce S) :=
  Embedding.isBerge (Embedding.induce S) hG

/-- Being Berge is invariant under graph isomorphism. -/
theorem Iso.isBerge_iff (e : G ≃g H) : IsBerge G ↔ IsBerge H :=
  ⟨Embedding.isBerge e.symm.toEmbedding, Embedding.isBerge e.toEmbedding⟩

/-- The edgeless simple graph `⊥` on any vertex type is Berge. -/
@[simp]
theorem isBerge_bot : IsBerge (⊥ : SimpleGraph V) :=
  ⟨not_hasOddHole_bot, by rw [compl_bot]; exact not_hasOddHole_top⟩

/-- The complete simple graph `⊤` on any vertex type is Berge. -/
@[simp]
theorem isBerge_top : IsBerge (⊤ : SimpleGraph V) :=
  ⟨not_hasOddHole_top, by rw [compl_top]; exact not_hasOddHole_bot⟩

end OddHoleAndBerge

/-! ### Perfect graphs are Berge -/

section ForwardAndBaseCases

/-- For every `n ≥ 4`, the cycle graph `cycleGraph n` has clique number `2` (every adjacent pair
forms a `2`-clique, and `cycleGraph n` is triangle-free). -/
theorem cliqueNum_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).cliqueNum = 2 := by
  rw [TauCeti.cliqueNum_cycleGraph, ite_eq_right (by omega)]

/-- No odd cycle graph `cycleGraph n` with odd `n ≥ 5` is perfect (`ω(Cₙ) = 2 < 3 = χ(Cₙ)`). -/
theorem not_isPerfect_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n).IsPerfect := by
  intro h
  have h := chromaticNumber_eq_cliqueNum_of_isPerfect _ h
  rw [chromaticNumber_cycleGraph_of_odd n (by omega) hodd,
    cliqueNum_cycleGraph_of_four_le (by omega)] at h
  exact absurd (congrArg ENat.toNat h) (by decide)

/-- For every `k ≥ 2`, the complement `(cycleGraph (2 * k + 1))ᶜ` of an odd cycle has clique number
`k` (equivalently, the independence number of `C_{2k+1}` is `k`). -/
theorem cliqueNum_compl_cycleGraph_of_odd_five_le {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k + 1))ᶜ.cliqueNum = k := by
  rw [cliqueNum_compl]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph (2 * k + 1)).exists_isNIndepSet_indepNum
    -- a stable set and its shift by one are disjoint
    have hdisj : Disjoint s (s.image (· + 1)) := by
      rw [Finset.disjoint_right]
      intro _ hv hs'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hadj := TauCeti.cycleGraph_adj_add_one (m := 2 * k + 1) (by omega) u
      exact hs.isIndepSet hu hs' hadj.ne hadj
    have hcard := Finset.card_le_univ (s ∪ s.image (· + 1))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective s
      (add_left_injective 1), Fintype.card_fin, hs.card_eq] at hcard
    omega
  · -- the vertices `0, 2, …, 2 * k - 2` form a stable set
    let e : Fin k ↪ Fin (2 * k + 1) :=
      ⟨fun i ↦ ⟨2 * i, by omega⟩, fun i j h ↦ by simpa [Fin.ext_iff] using h⟩
    have he : ∀ i, (e i : ℕ) = 2 * i := fun _ ↦ rfl
    have hs : (cycleGraph (2 * k + 1)).IsIndepSet (Finset.univ.map e : Finset _) := by
      intro _ hu _ hv _ hadj
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
      rw [TauCeti.cycleGraph_adj_iff_val (by omega)] at hadj
      simp only [he] at hadj
      omega
    simpa using hs.card_le_indepNum

/-- For every `k ≥ 2`, the odd antihole `(cycleGraph (2 * k + 1))ᶜ` is not `k`-colorable, since
each color class is a clique of `cycleGraph (2 * k + 1)` and therefore has cardinality at most
`2`. -/
theorem not_colorable_compl_cycleGraph_of_odd_five_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (cycleGraph (2 * k + 1))ᶜ.Colorable k := by
  refine not_colorable_of_mul_indepNum_lt_natCard ?_
  rw [indepNum_compl, cliqueNum_cycleGraph_of_four_le (by omega), Nat.card_fin]
  omega

/-- No odd antihole `(cycleGraph n)ᶜ` with odd `n ≥ 5` is perfect. -/
theorem not_isPerfect_compl_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n)ᶜ.IsPerfect := by
  obtain ⟨k, rfl⟩ := hodd
  intro h
  refine not_colorable_compl_cycleGraph_of_odd_five_le (k := k) (by omega) ?_
  simpa only [cliqueNum_compl_cycleGraph_of_odd_five_le (by omega : 2 ≤ k)] using
    colorable_cliqueNum_of_isPerfect _ h

/-- Every perfect graph is a Berge graph. The vertex set may be infinite. -/
theorem IsPerfect.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) : IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_isPerfect_cycleGraph_of_odd_five_le hodd hn (f.isPerfect hG)
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    let f' : (cycleGraph n)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
    exact not_isPerfect_compl_cycleGraph_of_odd_five_le hodd hn (f'.isPerfect hG)

/-- Every `2`-colorable (bipartite) simple graph on an arbitrary vertex type `V` is perfect. -/
theorem Colorable.isPerfect_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  by_cases h : ∃ u v, (G.induce S).Adj u v
  · obtain ⟨u, v, huv⟩ := h
    have hle : (G.induce S).chromaticNumber ≤ (2 : ℕ) :=
      (hG.of_hom (Embedding.induce S).toHom).chromaticNumber_le
    exact le_antisymm (hle.trans (Nat.cast_le.mpr huv.two_le_cliqueNum))
      (G.induce S).cliqueNum_le_chromaticNumber
  · push Not at h
    rw [eq_bot_iff_forall_not_adj.mpr h]
    exact isChordal_bot.chromaticNumber_eq_cliqueNum

/-- Every `2`-colorable (bipartite) simple graph on an arbitrary vertex type `V` is Berge. -/
theorem Colorable.isBerge_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    IsBerge G :=
  IsPerfect.isBerge (Colorable.isPerfect_of_two hG)

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is perfect. -/
theorem IsAcyclic.isPerfect {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) : G.IsPerfect :=
  hG.isChordal.isPerfect

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is Berge. -/
theorem IsAcyclic.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) : IsBerge G :=
  IsPerfect.isBerge (IsAcyclic.isPerfect hG)

/-- Every chordal simple graph on an arbitrary vertex type `V` is Berge. -/
theorem IsChordal.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

/-- Every cograph on an arbitrary vertex type `V` is Berge. -/
theorem IsCograph.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsCograph) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

/-- Every split graph on an arbitrary vertex type `V` is Berge. -/
theorem IsSplit.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsSplit) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

end ForwardAndBaseCases

/-! ### Both halves of the Berge condition are needed -/

section SharpnessCounterexamples

/-- The `5`-cycle `cycleGraph 5` contains an odd hole (itself). -/
theorem hasOddHole_cycleGraph_five : HasOddHole (cycleGraph 5) :=
  ⟨5, ⟨2, rfl⟩, le_rfl, ⟨Embedding.refl⟩⟩

/-- The `5`-cycle `cycleGraph 5` is not a Berge graph. -/
theorem not_isBerge_cycleGraph_five : ¬ IsBerge (cycleGraph 5) :=
  fun h ↦ h.not_hasOddHole hasOddHole_cycleGraph_five

/-- The `7`-cycle `cycleGraph 7` contains an odd hole (itself). -/
theorem hasOddHole_cycleGraph_seven : HasOddHole (cycleGraph 7) :=
  ⟨7, ⟨3, rfl⟩, by omega, ⟨Embedding.refl⟩⟩

/-- The complement `(cycleGraph 7)ᶜ` contains no odd hole (`C₇` has no odd antihole, witnessing
that odd-hole exclusion cannot be dropped while retaining odd-antihole exclusion). -/
theorem not_hasOddHole_compl_cycleGraph_seven : ¬ HasOddHole (cycleGraph 7)ᶜ := by
  rintro ⟨n, ⟨k, rfl⟩, hn, ⟨f⟩⟩
  let g : (cycleGraph (2 * k + 1))ᶜ ↪g cycleGraph 7 :=
    compl_compl (cycleGraph 7) ▸ Embedding.complEquiv f
  -- comparing clique numbers gives `k ≤ 2`, so the hole is `C₅`, which is its own complement
  have hk : k ≤ 2 := by
    have h := g.toHom.cliqueNum_le ⟨3, TauCeti.cliqueFree_three_cycleGraph (by omega)⟩
    rwa [cliqueNum_compl_cycleGraph_of_odd_five_le (by omega),
      cliqueNum_cycleGraph_of_four_le (by omega)] at h
  obtain rfl : k = 2 := by omega
  exact (isEmpty_embedding_cycleGraph_of_ne (m := 5) (n := 7) (by omega) (by omega)).false
    (g.comp cycleGraphFiveIsoCompl.toEmbedding)

/-- The `7`-cycle `cycleGraph 7` is not perfect (refuting perfection when `¬ HasOddHole G` is
dropped while `¬ HasOddHole Gᶜ` holds). -/
theorem not_isPerfect_cycleGraph_seven : ¬ (cycleGraph 7).IsPerfect :=
  not_isPerfect_cycleGraph_of_odd_five_le ⟨3, rfl⟩ (by omega)

/-- The `7`-antihole `(cycleGraph 7)ᶜ` is not perfect (refuting perfection when `¬ HasOddHole Gᶜ`
is dropped while `¬ HasOddHole G` holds). -/
theorem not_isPerfect_compl_cycleGraph_seven : ¬ (cycleGraph 7)ᶜ.IsPerfect :=
  not_isPerfect_compl_cycleGraph_of_odd_five_le ⟨3, rfl⟩ (by omega)

/-- The double complement `(cycleGraph 7)ᶜᶜ` contains an odd hole (witnessing that
`(cycleGraph 7)ᶜ` fails odd-antihole exclusion while satisfying `¬ HasOddHole (cycleGraph 7)ᶜ`). -/
theorem hasOddHole_compl_compl_cycleGraph_seven : HasOddHole (cycleGraph 7)ᶜᶜ := by
  rw [compl_compl]
  exact hasOddHole_cycleGraph_seven

/-- The clique number of the `7`-antihole `(cycleGraph 7)ᶜ` is `3`. -/
theorem cliqueNum_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.cliqueNum = 3 :=
  cliqueNum_compl_cycleGraph_of_odd_five_le (k := 3) (by omega)

/-- The chromatic number of the `7`-antihole `(cycleGraph 7)ᶜ` is `4` (witnessing
`ω(C₇ᶜ) = 3 < 4 = χ(C₇ᶜ)`). -/
theorem chromaticNumber_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.chromaticNumber = 4 := by
  have h4 : (cycleGraph 7)ᶜ.Colorable 4 :=
    ⟨Coloring.mk (fun i : Fin 7 ↦ ⟨i.val / 2, by omega⟩) (by
      intro u v huv hEq
      fin_cases u <;> fin_cases v <;> simp_all [cycleGraph])⟩
  have hle : (cycleGraph 7)ᶜ.chromaticNumber ≤ (4 : ℕ) := chromaticNumber_le_iff_colorable.mpr h4
  have hlt : ((3 : ℕ) : ℕ∞) < (cycleGraph 7)ᶜ.chromaticNumber :=
    lt_of_not_ge fun h ↦ not_colorable_compl_cycleGraph_of_odd_five_le (k := 3) (by omega)
      (chromaticNumber_le_iff_colorable.mp h)
  exact le_antisymm hle (Order.add_one_le_of_lt hlt)

end SharpnessCounterexamples

end PaperLib.SimpleGraph
