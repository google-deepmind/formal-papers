/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.TwoCoreConjecture
public import PaperLib.Combinatorics.Design.Supplementary
public import PaperLib.Combinatorics.Hypergraph.Grid

import Mathlib.Tactic.FinCases

/-!
# Grid-Free Steiner Systems and Dense Linear Small-Core Conjectures

This module develops `r`-uniform hypergraph bridges for Steiner systems `S(2, r, v)`, formalizes
the Füredi–Ruszinkó grid-free Steiner triple system and general Steiner system conjectures using
`TauCeti.UniformHypergraph.gridHypergraph`, formalizes the Solymosi–Solymosi dense linear
small-core conjectures alongside a general minimum-degree handshaking edge lower bound, and proves
unconditional separation witnesses and implications under standard Lean axioms:

1. **Steiner system hypergraphs and grid avoidance**:
   `PaperLib.SteinerTriple.blockUniformHypergraph`,
   `PaperLib.SteinerTriple.edges_blockUniformHypergraph`,
   `PaperLib.SteinerTriple.blockUniformHypergraph_eq_toUniformHypergraph`,
   `PaperLib.SteinerTriple.isLinear_blockUniformHypergraph_of_isSteinerDesign`,
   `PaperLib.SteinerTriple.not_embeds_gridHypergraph_of_card_lt_sq`,
   `PaperLib.SteinerTriple.embeds_gridHypergraph_blockUniformHypergraph_map_iff`,
   `PaperLib.SteinerTriple.embeds_gridHypergraph_toUniformHypergraph_congr_iso`.
2. **Füredi–Ruszinkó grid-free conjectures**:
   `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture` (`r = 3` Steiner triple systems
   avoiding `TauCeti.UniformHypergraph.gridHypergraph 3`),
   `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjectureAt` (`r`-uniform Steiner
   systems `S(2, r, v)` avoiding `TauCeti.UniformHypergraph.gridHypergraph r`),
   `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjecture` (for all `r ≥ 3`),
   universe-polymorphic equivalences across `Type u`, negation characterization at `r = 3`,
   exact identification at `r = 3`, and the implication
   `¬ FurediRuszinkoGridFreeSTSConjecture → NineVertexTwoCoreConjecture`.
3. **Dense linear small-core conjectures**:
   `PaperLib.SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`,
   `PaperLib.SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`,
   `PaperLib.SteinerTriple.denseLinearNineVertexTwoCoreConjecture_implies_atMostNine`, and the
   general minimum-degree handshaking bound
   `PaperLib.SteinerTriple.ceil_div_le_card_edges_of_le_minDegree`.
4. **Unconditional witnesses**: `PaperLib.SteinerTriple.not_embeds_gridHypergraph_three_fanoBlocks`,
   `PaperLib.SteinerTriple.embeds_gridHypergraph_three_boseBlocks_one`, and
   `PaperLib.SteinerTriple.exists_nontrivial_embeds_gridHypergraph_three_and_not`.

## Main declarations

- `PaperLib.SteinerTriple.blockUniformHypergraph`,
  `PaperLib.SteinerTriple.isLinear_blockUniformHypergraph_of_isSteinerDesign`,
  `PaperLib.SteinerTriple.not_embeds_gridHypergraph_of_card_lt_sq`,
  `PaperLib.SteinerTriple.embeds_gridHypergraph_toUniformHypergraph_congr_iso`
- `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`,
  `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjectureAt`,
  `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjecture`,
  `PaperLib.SteinerTriple.furediRuszinkoGridFreeSTSConjecture_iff_forall_fintype`,
  `PaperLib.SteinerTriple.furediRuszinkoGridFreeSteinerSystemConjectureAt_three_iff`,
  `PaperLib.SteinerTriple.not_furediRuszinkoGridFreeSTS_implies_nineVertexTwoCore`
- `PaperLib.SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`,
  `PaperLib.SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`,
  `PaperLib.SteinerTriple.denseLinearNineVertexTwoCoreConjecture_implies_atMostNine`,
  `PaperLib.SteinerTriple.ceil_div_le_card_edges_of_le_minDegree`
- `PaperLib.SteinerTriple.not_embeds_gridHypergraph_three_fanoBlocks`,
  `PaperLib.SteinerTriple.embeds_gridHypergraph_three_boseBlocks_one`,
  `PaperLib.SteinerTriple.exists_nontrivial_embeds_gridHypergraph_three_and_not`

## References

* Jozsef Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*,
  arXiv:2504.16973 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open _root_.SteinerTriple hiding map card_map

namespace PaperLib.SteinerTriple

section GridEmbedding

/-- View an `r`-uniform block family `blocks : Finset (Finset V)` as an `r`-uniform hypergraph
`TauCeti.UniformHypergraph r V`. -/
@[expose] def blockUniformHypergraph {r : ℕ} {V : Type*} (blocks : Finset (Finset V))
    (hunif : ∀ B ∈ blocks, #B = r) : TauCeti.UniformHypergraph r V where
  edges := blocks
  edge_card B hB := hunif B hB

/-- The hyperedge finset of `PaperLib.SteinerTriple.blockUniformHypergraph blocks hunif` is
`blocks`. -/
@[simp, grind =] lemma edges_blockUniformHypergraph {r : ℕ} {V : Type*}
    (blocks : Finset (Finset V)) (hunif : ∀ B ∈ blocks, #B = r) :
    (blockUniformHypergraph blocks hunif).edges = blocks := rfl

/-- On a Steiner triple design `blocks`, `PaperLib.SteinerTriple.blockUniformHypergraph` coincides
with `SteinerTriple.toUniformHypergraph blocks`. -/
lemma blockUniformHypergraph_eq_toUniformHypergraph {V : Type*} (blocks : Finset (Finset V))
    [hS : IsSteinerTriple blocks] :
    blockUniformHypergraph blocks (fun _ hB ↦ hS.card_eq_three _ hB) =
      toUniformHypergraph blocks := rfl

/-- The `r`-uniform hypergraph of any Steiner system `S(2, r, v)` is linear. -/
theorem isLinear_blockUniformHypergraph_of_isSteinerDesign {r v : ℕ} {V : Type*} [Fintype V]
    {blocks : Finset (Finset V)} (hB : blocks.IsSteinerDesign 2 r v) :
    (blockUniformHypergraph blocks fun _ hmem ↦ hB.card_block hmem).IsLinear := by
  classical
  refine TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one.mpr
    fun e₁ he₁ e₂ he₂ hne ↦ ?_
  have hlt := hB.card_inter_lt he₁ he₂ hne
  omega

/-- No `r`-uniform hypergraph on fewer than `r ^ 2` vertices embeds the `r × r` grid
`TauCeti.UniformHypergraph.gridHypergraph r`. -/
theorem not_embeds_gridHypergraph_of_card_lt_sq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hV : Fintype.card V < r ^ 2) :
    ¬ (TauCeti.UniformHypergraph.gridHypergraph r).Embeds H := by
  intro hemb
  have hle := hemb.card_le
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
  omega

/-- Transporting an `r`-uniform block family along an equivalence `e : V ≃ W` preserves and
reflects embedding of `TauCeti.UniformHypergraph.gridHypergraph r`. -/
theorem embeds_gridHypergraph_blockUniformHypergraph_map_iff {r : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) {blocks : Finset (Finset V)}
    (hunif : ∀ B ∈ blocks, #B = r)
    (hunif' : ∀ B ∈ blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, #B = r) :
    (TauCeti.UniformHypergraph.gridHypergraph r).Embeds
        (blockUniformHypergraph
          (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) hunif') ↔
      (TauCeti.UniformHypergraph.gridHypergraph r).Embeds
        (blockUniformHypergraph blocks hunif) := by
  let H₁ := blockUniformHypergraph blocks hunif
  let H₂ :=
    blockUniformHypergraph (blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) hunif'
  let φ : H₁.Iso H₂ := {
    toEquiv := e
    mem_edges_iff := fun {B} _ ↦ by
      change B ∈ blocks ↔
        B.map e.toEmbedding ∈ blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
      exact (Finset.mem_map' (Finset.mapEmbedding e.toEmbedding).toEmbedding).symm }
  constructor
  · intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    exact TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨_, φ.symm.isInducedEmbed.isEmbed.comp hf⟩
  · intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    exact TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨_, φ.isInducedEmbed.isEmbed.comp hf⟩

/-- Isomorphisms of Steiner triple designs preserve and reflect embedding of
`TauCeti.UniformHypergraph.gridHypergraph 3`. -/
theorem embeds_gridHypergraph_toUniformHypergraph_congr_iso {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂] (f : Iso blocks₁ blocks₂) :
    (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks₁) ↔
      (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks₂) := by
  let φ : (toUniformHypergraph blocks₁).Iso (toUniformHypergraph blocks₂) := {
    toEquiv := f.toEquiv
    mem_edges_iff := fun {B} _ ↦ by
      rw [edges_toUniformHypergraph, edges_toUniformHypergraph]
      exact f.map_mem.symm }
  constructor
  · intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨g, hg⟩
    exact TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨_, φ.isInducedEmbed.isEmbed.comp hg⟩
  · intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨g, hg⟩
    exact TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨_, φ.symm.isInducedEmbed.isEmbed.comp hg⟩

end GridEmbedding

section FurediRuszinko

/-- **Füredi–Ruszinkó Grid-Free Steiner Triple System Conjecture** (Füredi–Ruszinkó, 2013):
there exist arbitrarily large finite Steiner triple systems whose `3`-uniform hypergraph avoids
`TauCeti.UniformHypergraph.gridHypergraph 3`. -/
@[expose] def FurediRuszinkoGridFreeSTSConjecture : Prop :=
  ∀ N₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (blocks : Finset (Finset V)),
    ∃ _ : IsSteinerTriple blocks, N₀ ≤ Fintype.card V ∧
      ¬ (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks)

/-- Characterization of `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`. -/
lemma furediRuszinkoGridFreeSTSConjecture_iff :
    FurediRuszinkoGridFreeSTSConjecture ↔
      ∀ N₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (blocks : Finset (Finset V)),
        ∃ _ : IsSteinerTriple blocks, N₀ ≤ Fintype.card V ∧
          ¬ (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) :=
  Iff.rfl

/-- Universe-polymorphic characterization of
`PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture` across all finite types in universe
`u`. -/
theorem furediRuszinkoGridFreeSTSConjecture_iff_forall_fintype.{u} :
    FurediRuszinkoGridFreeSTSConjecture ↔
      ∀ N₀ : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
        (blocks : Finset (Finset V)),
        ∃ _ : IsSteinerTriple blocks, N₀ ≤ Fintype.card V ∧
          ¬ (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) := by
  constructor
  · intro hconj N₀
    obtain ⟨V, _, _, blocks, _, hcard, hfree⟩ := hconj N₀
    let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    refine ⟨ULift.{u} V, inferInstance, inferInstance,
      _root_.SteinerTriple.map e blocks, inferInstance, by simpa using hcard, fun hemb ↦ hfree ?_⟩
    exact (embeds_gridHypergraph_toUniformHypergraph_congr_iso (Iso.ofMap e blocks)).mpr hemb
  · intro hconj N₀
    obtain ⟨V, _, _, blocks, _, hcard, hfree⟩ := hconj N₀
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨Fin (Fintype.card V), inferInstance, inferInstance,
      _root_.SteinerTriple.map e blocks, inferInstance, by simpa using hcard, fun hemb ↦ hfree ?_⟩
    exact (embeds_gridHypergraph_toUniformHypergraph_congr_iso (Iso.ofMap e blocks)).mpr hemb

/-- Failure of `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture` is equivalent to every
sufficiently large Steiner triple system embedding `TauCeti.UniformHypergraph.gridHypergraph 3`. -/
theorem not_furediRuszinkoGridFreeSTSConjecture_iff :
    ¬ FurediRuszinkoGridFreeSTSConjecture ↔
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (blocks : Finset (Finset V))
        [IsSteinerTriple blocks], n₀ ≤ Fintype.card V →
          (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks) := by
  rw [furediRuszinkoGridFreeSTSConjecture_iff]
  push Not
  refine exists_congr fun n₀ ↦ ?_
  constructor
  · intro h V _ _ blocks _ hn₀
    exact h V ‹Fintype V› ‹DecidableEq V› blocks ‹IsSteinerTriple blocks› hn₀
  · intro h V hF hD blocks hS hn₀
    exact @h V hF hD blocks hS hn₀

/-- **Füredi–Ruszinkó Grid-Free Steiner System Conjecture at block size `r`**
(Füredi–Ruszinkó, 2013): there exist arbitrarily large finite Steiner systems `S(2, r, v)` whose
`r`-uniform hypergraph avoids the `r × r` grid `TauCeti.UniformHypergraph.gridHypergraph r`. -/
@[expose] def FurediRuszinkoGridFreeSteinerSystemConjectureAt (r : ℕ) : Prop :=
  ∀ N₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (v : ℕ) (blocks : Finset (Finset V)) (hB : blocks.IsSteinerDesign 2 r v),
    N₀ ≤ v ∧
      ¬ (TauCeti.UniformHypergraph.gridHypergraph r).Embeds
        (blockUniformHypergraph blocks fun _ hmem ↦ hB.card_block hmem)

/-- Characterization of
`PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjectureAt`. -/
lemma furediRuszinkoGridFreeSteinerSystemConjectureAt_iff (r : ℕ) :
    FurediRuszinkoGridFreeSteinerSystemConjectureAt r ↔
      ∀ N₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (v : ℕ) (blocks : Finset (Finset V)) (hB : blocks.IsSteinerDesign 2 r v),
        N₀ ≤ v ∧
          ¬ (TauCeti.UniformHypergraph.gridHypergraph r).Embeds
            (blockUniformHypergraph blocks fun _ hmem ↦ hB.card_block hmem) :=
  Iff.rfl

/-- **Füredi–Ruszinkó Grid-Free Steiner System Conjecture** (Füredi–Ruszinkó, 2013): for every
`r ≥ 3`, there exist arbitrarily large finite Steiner systems `S(2, r, v)` avoiding
`TauCeti.UniformHypergraph.gridHypergraph r`. -/
@[expose] def FurediRuszinkoGridFreeSteinerSystemConjecture : Prop :=
  ∀ r : ℕ, 3 ≤ r → FurediRuszinkoGridFreeSteinerSystemConjectureAt r

/-- Characterization of
`PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjecture`. -/
lemma furediRuszinkoGridFreeSteinerSystemConjecture_iff :
    FurediRuszinkoGridFreeSteinerSystemConjecture ↔
      ∀ r : ℕ, 3 ≤ r → FurediRuszinkoGridFreeSteinerSystemConjectureAt r :=
  Iff.rfl

/-- Universe-polymorphic characterization of
`PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjectureAt` across all finite types in
universe `u`. -/
theorem furediRuszinkoGridFreeSteinerSystemConjectureAt_iff_forall_fintype.{u} (r : ℕ) :
    FurediRuszinkoGridFreeSteinerSystemConjectureAt r ↔
      ∀ N₀ : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
        (v : ℕ) (blocks : Finset (Finset V)) (hB : blocks.IsSteinerDesign 2 r v),
        N₀ ≤ v ∧
          ¬ (TauCeti.UniformHypergraph.gridHypergraph r).Embeds
            (blockUniformHypergraph blocks fun _ hmem ↦ hB.card_block hmem) := by
  constructor
  · intro hconj N₀
    obtain ⟨V, _, _, v, blocks, hB, hv, hfree⟩ := hconj N₀
    let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let blocks' := blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
    have hB' : blocks'.IsSteinerDesign 2 r v := (e.isSteinerDesign_map_iff).mpr hB
    refine ⟨ULift.{u} V, inferInstance, inferInstance, v, blocks', hB', hv, fun hemb ↦ hfree ?_⟩
    exact (embeds_gridHypergraph_blockUniformHypergraph_map_iff e
      (fun _ hmem ↦ hB.card_block hmem) (fun _ hmem ↦ hB'.card_block hmem)).mp hemb
  · intro hconj N₀
    obtain ⟨V, _, _, v, blocks, hB, hv, hfree⟩ := hconj N₀
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let blocks' := blocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
    have hB' : blocks'.IsSteinerDesign 2 r v := (e.isSteinerDesign_map_iff).mpr hB
    refine ⟨Fin (Fintype.card V), inferInstance, inferInstance, v, blocks', hB', hv,
      fun hemb ↦ hfree ?_⟩
    exact (embeds_gridHypergraph_blockUniformHypergraph_map_iff e
      (fun _ hmem ↦ hB.card_block hmem) (fun _ hmem ↦ hB'.card_block hmem)).mp hemb

/-- At `r = 3`, `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSteinerSystemConjectureAt 3`
coincides with `PaperLib.SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`. -/
theorem furediRuszinkoGridFreeSteinerSystemConjectureAt_three_iff :
    FurediRuszinkoGridFreeSteinerSystemConjectureAt 3 ↔ FurediRuszinkoGridFreeSTSConjecture := by
  constructor
  · intro hconj N₀
    obtain ⟨V, hF, hD, v, blocks, hB, hv, hfree⟩ := hconj N₀
    obtain ⟨hcard, hS⟩ := Finset.isSteinerDesign_two_three_iff_isSteinerTriple.mp hB
    refine ⟨V, hF, hD, blocks, hS, hcard.symm ▸ hv, ?_⟩
    simpa [blockUniformHypergraph_eq_toUniformHypergraph] using hfree
  · intro hconj N₀
    obtain ⟨V, hF, hD, blocks, hS, hcard, hfree⟩ := hconj N₀
    have hB : blocks.IsSteinerDesign 2 3 (Fintype.card V) :=
      Finset.isSteinerDesign_two_three_iff_isSteinerTriple.mpr ⟨rfl, hS⟩
    refine ⟨V, hF, hD, Fintype.card V, blocks, hB, hcard, ?_⟩
    simpa [blockUniformHypergraph_eq_toUniformHypergraph] using hfree

/-- The general Füredi–Ruszinkó grid-free Steiner system conjecture implies the `r = 3` Steiner
triple system conjecture. -/
theorem FurediRuszinkoGridFreeSteinerSystemConjecture.sts
    (hconj : FurediRuszinkoGridFreeSteinerSystemConjecture) :
    FurediRuszinkoGridFreeSTSConjecture :=
  furediRuszinkoGridFreeSteinerSystemConjectureAt_three_iff.mp (hconj 3 le_rfl)

/-- If the Füredi–Ruszinkó grid-free Steiner triple system conjecture fails (so every sufficiently
large Steiner triple system embeds `TauCeti.UniformHypergraph.gridHypergraph 3`), then Solymosi's
nine-vertex `2`-core conjecture `SteinerTriple.NineVertexTwoCoreConjecture` holds. -/
theorem not_furediRuszinkoGridFreeSTS_implies_nineVertexTwoCore
    (hnot : ¬ FurediRuszinkoGridFreeSTSConjecture) :
    NineVertexTwoCoreConjecture := by
  obtain ⟨n₀, hn₀⟩ := not_furediRuszinkoGridFreeSTSConjecture_iff.mp hnot
  refine ⟨n₀, fun V _ blocks hS hcard ↦ ?_⟩
  classical
  have hemb := hn₀ V blocks hcard
  let e : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  let φ := TauCeti.UniformHypergraph.isoMapEquiv e (TauCeti.UniformHypergraph.gridHypergraph 3)
  let G : TauCeti.UniformHypergraph 3 (Fin 9) :=
    (TauCeti.UniformHypergraph.gridHypergraph 3).mapEquiv e
  have hmin : 2 ≤ G.minDegree := by
    rw [← φ.minDegree_eq]
    exact (TauCeti.UniformHypergraph.minDegree_gridHypergraph (r := 3) (by decide)).ge
  exact (hasNineVertexTwoCore_iff_exists_embeds blocks).mpr ⟨G, hmin, φ.embeds_iff.mp hemb⟩

end FurediRuszinko

section DenseLinearTwoCore

/-- **Solymosi–Solymosi Dense Linear Small-Core Conjecture (at most `9` vertices)**: every
sufficiently large linear `3`-uniform hypergraph on `n` vertices with at least `c * n ^ 2`
hyperedges embeds a non-empty `3`-uniform `2`-core on `m ≤ 9` vertices. -/
@[expose] def DenseLinearAtMostNineVertexTwoCoreConjecture : Prop :=
  ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
    ∀ H : TauCeti.UniformHypergraph 3 (Fin n), H.IsLinear →
      c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      ∃ m : ℕ, ∃ _ : NeZero m, m ≤ 9 ∧
        ∃ F : TauCeti.UniformHypergraph 3 (Fin m), 2 ≤ F.minDegree ∧ F.Embeds H

/-- Characterization of
`PaperLib.SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`. -/
lemma denseLinearAtMostNineVertexTwoCoreConjecture_iff :
    DenseLinearAtMostNineVertexTwoCoreConjecture ↔
      ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
        ∀ H : TauCeti.UniformHypergraph 3 (Fin n), H.IsLinear →
          c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ m : ℕ, ∃ _ : NeZero m, m ≤ 9 ∧
            ∃ F : TauCeti.UniformHypergraph 3 (Fin m), 2 ≤ F.minDegree ∧ F.Embeds H :=
  Iff.rfl

/-- **Solymosi–Solymosi Dense Linear Nine-Vertex `2`-Core Conjecture**: every sufficiently large
linear `3`-uniform hypergraph on `n` vertices with at least `c * n ^ 2` hyperedges embeds a
`3`-uniform `2`-core on `9` vertices. -/
@[expose] def DenseLinearNineVertexTwoCoreConjecture : Prop :=
  ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
    ∀ H : TauCeti.UniformHypergraph 3 (Fin n), H.IsLinear →
      c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      ∃ F : TauCeti.UniformHypergraph 3 (Fin 9), 2 ≤ F.minDegree ∧ F.Embeds H

/-- Characterization of
`PaperLib.SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`. -/
lemma denseLinearNineVertexTwoCoreConjecture_iff :
    DenseLinearNineVertexTwoCoreConjecture ↔
      ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
        ∀ H : TauCeti.UniformHypergraph 3 (Fin n), H.IsLinear →
          c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ F : TauCeti.UniformHypergraph 3 (Fin 9), 2 ≤ F.minDegree ∧ F.Embeds H :=
  Iff.rfl

/-- Embedding a `9`-vertex `2`-core immediately implies embedding a `2`-core on at most `9`
vertices. -/
theorem denseLinearNineVertexTwoCoreConjecture_implies_atMostNine
    (hconj : DenseLinearNineVertexTwoCoreConjecture) :
    DenseLinearAtMostNineVertexTwoCoreConjecture := by
  intro c hc
  obtain ⟨n₀, hn₀⟩ := hconj hc
  exact ⟨n₀, fun hn H hlin hdens ↦
    ⟨9, inferInstance, le_rfl, hn₀ hn H hlin hdens⟩⟩

/-- General minimum-degree handshaking edge lower bound: any `r`-uniform hypergraph (`1 ≤ r`) on a
nonempty finite vertex type `V` with `k ≤ F.minDegree` satisfies
`(k * Fintype.card V + r - 1) / r ≤ #F.edges`. -/
theorem ceil_div_le_card_edges_of_le_minDegree {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hr : 1 ≤ r) {F : TauCeti.UniformHypergraph r V} (hmin : k ≤ F.minDegree) :
    (k * Fintype.card V + r - 1) / r ≤ #F.edges := by
  have hmul : k * Fintype.card V ≤ r * #F.edges := by
    calc k * Fintype.card V
        = Fintype.card V * k := Nat.mul_comm _ _
      _ ≤ Fintype.card V * F.minDegree := Nat.mul_le_mul_left _ hmin
      _ ≤ r * #F.edges := F.card_mul_minDegree_le
  have hlt : k * Fintype.card V + r - 1 < r * (#F.edges + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

end DenseLinearTwoCore

section Witnesses

/-- Unconditional negative witness: the `7`-point Fano plane `SteinerTriple.fanoBlocks` does not
embed `TauCeti.UniformHypergraph.gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_fanoBlocks :
    ¬ (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph fanoBlocks) :=
  not_embeds_gridHypergraph_of_card_lt_sq (toUniformHypergraph fanoBlocks) (by decide)

private def boseGridEmbed : Fin 3 × Fin 3 → ZMod (2 * 1 + 1) × Fin 3
  | (i, 0) => (0, i)
  | (i, 1) => (1, i)
  | (i, 2) => (2, i + 1)

private lemma boseGridEmbed_injective : Function.Injective boseGridEmbed := by decide

/-- Unconditional positive witness: the `9`-point Bose Steiner triple system
`SteinerTriple.boseBlocks 1` embeds `TauCeti.UniformHypergraph.gridHypergraph 3`. -/
theorem embeds_gridHypergraph_three_boseBlocks_one :
    (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds
      (toUniformHypergraph (_root_.SteinerTriple.boseBlocks 1)) := by
  refine TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨boseGridEmbed, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨boseGridEmbed_injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [edges_toUniformHypergraph]
  have hrow : ∀ i : Fin 3, TauCeti.UniformHypergraph.rowEdge 3 i = {(i, 0), (i, 1), (i, 2)} :=
    fun i ↦ by
      ext ⟨a, b⟩
      rw [TauCeti.UniformHypergraph.mem_rowEdge_iff]
      fin_cases b <;> simp [Fin.ext_iff]
  have hcol : ∀ j : Fin 3, TauCeti.UniformHypergraph.colEdge 3 j = {(0, j), (1, j), (2, j)} :=
    fun j ↦ by
      ext ⟨a, b⟩
      rw [TauCeti.UniformHypergraph.mem_colEdge_iff]
      fin_cases a <;> simp [Fin.ext_iff]
  rcases TauCeti.UniformHypergraph.mem_edges_gridHypergraph_iff.mp he with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine _root_.SteinerTriple.mem_boseBlocks_iff.mpr (Or.inr ⟨0, 1, i, by decide, ?_⟩)
    rw [hrow i, image_insert, image_insert, image_singleton]
    fin_cases i <;> decide
  · refine _root_.SteinerTriple.mem_boseBlocks_iff.mpr (Or.inl ⟨(j.val : ZMod 3), ?_⟩)
    rw [hcol j, image_insert, image_insert, image_singleton]
    fin_cases j <;> decide

/-- Positive and negative `[Nontrivial]` Steiner triple design witnesses separating embedding of
`TauCeti.UniformHypergraph.gridHypergraph 3`. -/
theorem exists_nontrivial_embeds_gridHypergraph_three_and_not :
    (∃ (V₁ : Type) (_ : Nontrivial V₁) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (blocks₁ : Finset (Finset V₁)),
      ∃ _ : IsSteinerTriple blocks₁,
        (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks₁)) ∧
    (∃ (V₂ : Type) (_ : Nontrivial V₂) (_ : Fintype V₂) (_ : DecidableEq V₂)
      (blocks₂ : Finset (Finset V₂)),
      ∃ _ : IsSteinerTriple blocks₂,
        ¬ (TauCeti.UniformHypergraph.gridHypergraph 3).Embeds (toUniformHypergraph blocks₂)) :=
  ⟨⟨ZMod (2 * 1 + 1) × Fin 3, inferInstance, inferInstance, inferInstance,
      _root_.SteinerTriple.boseBlocks 1, inferInstance, embeds_gridHypergraph_three_boseBlocks_one⟩,
   ⟨Fin 7, inferInstance, inferInstance, inferInstance,
      fanoBlocks, inferInstance, not_embeds_gridHypergraph_three_fanoBlocks⟩⟩

end Witnesses

end PaperLib.SteinerTriple
