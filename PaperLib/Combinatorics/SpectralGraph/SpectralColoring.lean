/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Connected-Component Spectral Radius, Wilf's Bound, and the Martinsson–Steiner Conjecture

This module establishes the connected-component maximization principle for the real adjacency
spectral radius `SimpleGraph.adjSpectralRadius`, characterizes small spectral radii (`ρ(G) = 0` and
`ρ(G) ≤ 1` with the `√2` jump at degree `2`), proves the spectral degeneracy bound
`G.degeneracy ≤ ⌊G.adjSpectralRadius⌋₊` and Wilf's classical spectral coloring bounds (Wilf 1967)
for integral and fractional chromatic numbers, formulates the open Martinsson–Steiner spectral
chromatic conjecture (Martinsson and Steiner, *Local Shearer bound*, 2024, Conjecture 1.7) with its
arbitrary-finite-type and `o(1)`-rate equivalences and conditional fractional consequence, and
provides concrete `[Nontrivial]` sharpness and separation witnesses.

## Main declarations

- **Connected-component spectral radius (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_le_of_forall_connectedComponent`,
  `SimpleGraph.adjSpectralRadius_eq_sup'_connectedComponent`.
- **Small spectral-radius characterizations (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_eq_zero_iff_eq_bot`,
  `SimpleGraph.adjSpectralRadius_pos_iff_ne_bot`,
  `SimpleGraph.sqrt_two_le_adjSpectralRadius_of_two_le_degree`,
  `SimpleGraph.adjSpectralRadius_le_one_iff_forall_degree_le_one`,
  `SimpleGraph.one_lt_adjSpectralRadius_iff_exists_two_le_degree`.
- **Minimum degree, degeneracy, and Wilf's spectral coloring bounds (`SimpleGraph`)**:
  `SimpleGraph.minDegree_le_floor_adjSpectralRadius` (building on
  `SimpleGraph.minDegree_le_adjSpectralRadius`),
  `SimpleGraph.degeneracy_le_floor_adjSpectralRadius`,
  `SimpleGraph.colorable_floor_adjSpectralRadius_add_one`,
  `SimpleGraph.chromaticNumber_le_floor_adjSpectralRadius_add_one`,
  `SimpleGraph.chromaticNumber_toNat_le_adjSpectralRadius_add_one`,
  `SimpleGraph.fractionalChromaticNumber_le_adjSpectralRadius_add_one`.
- **Martinsson–Steiner spectral chromatic conjecture (`SimpleGraph`)**:
  `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`,
  `SimpleGraph.martinssonSteinerSpectralChromaticConjecture_def`,
  `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture.chromaticNumber_le`,
  `SimpleGraph.martinssonSteinerSpectralChromaticConjecture_iff_forall_fintype`,
  `SimpleGraph.martinssonSteinerSpectralChromaticConjecture_iff_exists_tendsto_zero`,
  `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture.fractionalChromaticNumber_le`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.spectralColoring_witness_completeGraph_fin_three`,
  `SimpleGraph.spectralColoring_witness_cycleGraph_five`,
  `SimpleGraph.spectralColoring_witness_pathGraph_three`,
  `SimpleGraph.spectralColoring_witness_sum_completeGraph_fin_two`.

## References

* Anders Martinsson, Raphael Steiner, *Local Shearer bound*, arXiv:2501.00567 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Connected-Component Maximization of the Adjacency Spectral Radius -/

section ConnectedComponent

/-- On any nonempty finite vertex type, some connected component `c : G.ConnectedComponent` attains
the full adjacency spectral radius of `G`. -/
private theorem exists_connectedComponent_adjSpectralRadius_eq {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : G.ConnectedComponent, ∀ [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj],
      (G.induce c.supp).adjSpectralRadius = G.adjSpectralRadius := by
  obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
  let c : G.ConnectedComponent := G.connectedComponentMk u₀
  refine ⟨c, fun [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj] ↦ ?_⟩
  refine le_antisymm (G.adjSpectralRadius_induce_le c.supp) ?_
  let w : c.supp → ℝ := fun u ↦ v u.val
  have hu₀_mem : u₀ ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨⟨u₀, hu₀_mem⟩, hu₀⟩
  have heig_w : (G.induce c.supp).adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    ext u
    have hrow := congrFun heig u.val
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, induce_adj, Pi.smul_apply,
      smul_eq_mul, w] at hrow ⊢
    rw [← hrow]
    let emb : c.supp ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap :
        (∑ y : c.supp, (if G.Adj u.val y.val then (1 : ℝ) else 0) * v y.val) =
          ∑ z ∈ Finset.univ.map emb, (if G.Adj u.val z then (1 : ℝ) else 0) * v z :=
      (Finset.sum_map Finset.univ emb
        (fun z : V ↦ (if G.Adj u.val z then (1 : ℝ) else 0) * v z)).symm
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz_not ↦ ?_
    have hna : ¬ G.Adj u.val z := fun hadj ↦
      hz_not (Finset.mem_map.mpr ⟨⟨z, c.mem_supp_of_adj_mem_supp u.property hadj⟩,
        Finset.mem_univ _, rfl⟩)
    simp [hna]
  have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne heig_w
  rwa [abs_of_nonneg G.adjSpectralRadius_nonneg, ← adjSpectralRadius_def] at habs

/-- Uniform connected-component upper-bound principle: if `0 ≤ B` and every connected component of
a finite simple graph `G` has induced adjacency spectral radius at most `B`, then
`G.adjSpectralRadius ≤ B`. -/
theorem adjSpectralRadius_le_of_forall_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : G.ConnectedComponent, ∀ [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj],
      (G.induce c.supp).adjSpectralRadius ≤ B) :
    G.adjSpectralRadius ≤ B := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjSpectralRadius_isEmpty]
    exact hB
  · obtain ⟨c, hc⟩ := G.exists_connectedComponent_adjSpectralRadius_eq
    rw [← hc]
    exact h c

/-- On a nonempty finite vertex type, `G.adjSpectralRadius` equals the supremum of
`(G.induce c.supp).adjSpectralRadius` over all connected components `c : G.ConnectedComponent`. -/
theorem adjSpectralRadius_eq_sup'_connectedComponent {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp]
    [∀ c : G.ConnectedComponent, DecidableRel (G.induce c.supp).Adj] :
    G.adjSpectralRadius =
      Finset.univ.sup' ⟨G.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
        (fun c : G.ConnectedComponent ↦ (G.induce c.supp).adjSpectralRadius) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun c _ ↦ G.adjSpectralRadius_induce_le c.supp)
  obtain ⟨c, hc⟩ := G.exists_connectedComponent_adjSpectralRadius_eq
  rw [← hc]
  exact Finset.le_sup' (fun d : G.ConnectedComponent ↦ (G.induce d.supp).adjSpectralRadius)
    (Finset.mem_univ c)

end ConnectedComponent

/-! ### 2. Small Spectral-Radius Characterizations -/

section SmallSpectralRadius

variable {V : Type*} [Fintype V]

/-- A finite simple graph has adjacency spectral radius `0` if and only if it is edgeless (`⊥`). -/
theorem adjSpectralRadius_eq_zero_iff_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ eq_bot_iff_forall_not_adj.mpr fun u w huw ↦ ?_, fun hbot ↦ ?_⟩
  · have hray := G.adjSpectralRadius_dotProduct_mulVec_le (Function.const V 1)
    have hsum : ∑ x : V, (G.degree x : ℝ) ≤ 0 := by
      simpa [Function.const, dotProduct, h0] using hray
    have hdeg_le : (G.degree u : ℝ) ≤ 0 :=
      (Finset.single_le_sum (fun x _ ↦ Nat.cast_nonneg (G.degree x))
        (Finset.mem_univ u)).trans hsum
    have hdeg_pos : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw⟩
    exact not_lt_of_ge hdeg_le (Nat.cast_pos.mpr hdeg_pos)
  · subst hbot
    exact adjSpectralRadius_bot

/-- A finite simple graph has strictly positive adjacency spectral radius if and only if it is
non-edgeless (`G ≠ ⊥`). -/
theorem adjSpectralRadius_pos_iff_ne_bot (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.adjSpectralRadius ↔ G ≠ ⊥ := by
  rw [ne_eq, ← G.adjSpectralRadius_eq_zero_iff_eq_bot]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne G.adjSpectralRadius_nonneg (Ne.symm hne)⟩

/-- Any finite simple graph containing a vertex of degree at least `2` has adjacency spectral radius
at least `√2`. -/
theorem sqrt_two_le_adjSpectralRadius_of_two_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hd : 2 ≤ G.degree v) :
    √2 ≤ G.adjSpectralRadius := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
  rw [G.mem_neighborFinset] at hu₁ hu₂
  let f : pathGraph 3 →g G :=
    { toFun := ![u₁, v, u₂]
      map_rel' := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hij
        · exact hu₁.symm
        · exact hu₁
        · exact hu₂
        · exact hu₂.symm }
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hu₁.ne' hij)
    · exact False.elim (hu₁₂ hij)
    · exact False.elim (hu₁.ne hij)
    · rfl
    · exact False.elim (hu₂.ne hij)
    · exact False.elim (hu₁₂.symm hij)
    · exact False.elim (hu₂.ne' hij)
    · rfl
  rw [← adjSpectralRadius_pathGraph_three]
  exact f.adjSpectralRadius_le_of_injective hf_inj

/-- A finite simple graph satisfies `G.adjSpectralRadius ≤ 1` if and only if every vertex has degree
at most `1`. -/
theorem adjSpectralRadius_le_one_iff_forall_degree_le_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ 1 ↔ ∀ v : V, G.degree v ≤ 1 := by
  refine ⟨fun hρ v ↦ ?_, fun hd ↦ ?_⟩
  · by_contra! hgt
    have h2 : √2 ≤ 1 := (sqrt_two_le_adjSpectralRadius_of_two_le_degree hgt).trans hρ
    have hsq : (√2 : ℝ) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2 2
    norm_num at hsq
  · have hmax : G.maxDegree ≤ 1 := G.maxDegree_le_of_forall_degree_le 1 hd
    exact G.adjSpectralRadius_le_maxDegree.trans (by exact_mod_cast hmax)

/-- A finite simple graph satisfies `1 < G.adjSpectralRadius` if and only if some vertex has degree
at least `2`. -/
theorem one_lt_adjSpectralRadius_iff_exists_two_le_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    1 < G.adjSpectralRadius ↔ ∃ v : V, 2 ≤ G.degree v := by
  rw [← not_le, G.adjSpectralRadius_le_one_iff_forall_degree_le_one]
  push Not
  rfl

end SmallSpectralRadius

/-! ### 3. Minimum Degree, Degeneracy, and Wilf's Spectral Coloring Bounds -/

section WilfBound

variable {V : Type*} [Fintype V]

/-- Floor form of `SimpleGraph.minDegree_le_adjSpectralRadius`: for every finite simple graph `G`,
`G.minDegree ≤ ⌊G.adjSpectralRadius⌋₊`. -/
theorem minDegree_le_floor_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ ⌊G.adjSpectralRadius⌋₊ :=
  Nat.le_floor G.minDegree_le_adjSpectralRadius

/-- Spectral upper bound on graph degeneracy: every finite simple graph `G` satisfies
`G.degeneracy ≤ ⌊G.adjSpectralRadius⌋₊`. -/
theorem degeneracy_le_floor_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degeneracy ≤ ⌊G.adjSpectralRadius⌋₊ := by
  classical
  rw [degeneracy_le_iff_of_finite, isSubgraphDegenerate_iff_forall_induce_minDegree]
  intro S _
  exact ((G.induce (S : Set V)).minDegree_le_floor_adjSpectralRadius).trans
    (Nat.floor_mono (G.adjSpectralRadius_induce_le (S : Set V)))

/-- **Wilf's spectral colorability theorem (1967)**: every finite simple graph `G` is
`(⌊G.adjSpectralRadius⌋₊ + 1)`-colorable. -/
theorem colorable_floor_adjSpectralRadius_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (⌊G.adjSpectralRadius⌋₊ + 1) :=
  (G.degeneracy_le_iff_of_finite.mp G.degeneracy_le_floor_adjSpectralRadius).colorable_of_finite

/-- **Wilf's spectral chromatic bound (1967, `ℕ∞` form)**: every finite simple graph `G` satisfies
`G.chromaticNumber ≤ (⌊G.adjSpectralRadius⌋₊ + 1 : ℕ)`. -/
theorem chromaticNumber_le_floor_adjSpectralRadius_add_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.chromaticNumber ≤ (⌊G.adjSpectralRadius⌋₊ + 1 : ℕ) :=
  G.colorable_floor_adjSpectralRadius_add_one.chromaticNumber_le

/-- **Wilf's spectral chromatic bound (1967, real form)**: every finite simple graph `G` satisfies
`(G.chromaticNumber.toNat : ℝ) ≤ G.adjSpectralRadius + 1`. -/
theorem chromaticNumber_toNat_le_adjSpectralRadius_add_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.chromaticNumber.toNat : ℝ) ≤ G.adjSpectralRadius + 1 := by
  have htop : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  have hle : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) ≤ ((⌊G.adjSpectralRadius⌋₊ + 1 : ℕ) : ℕ∞) := by
    simpa [ENat.natCast_toNat htop] using G.chromaticNumber_le_floor_adjSpectralRadius_add_one
  have hnat : G.chromaticNumber.toNat ≤ ⌊G.adjSpectralRadius⌋₊ + 1 := Nat.cast_le.mp hle
  have hreal : (G.chromaticNumber.toNat : ℝ) ≤ ((⌊G.adjSpectralRadius⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith [Nat.floor_le G.adjSpectralRadius_nonneg]

/-- For every finite simple graph `G`, its fractional chromatic number is bounded above by its
integral chromatic number: `G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ)`. -/
private theorem fractionalChromaticNumber_le_chromaticNumber_toNat (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  simpa using C.fractionalChromaticNumber_le

/-- Fractional Wilf bound: every finite simple graph `G` satisfies
`G.fractionalChromaticNumber ≤ G.adjSpectralRadius + 1`. -/
theorem fractionalChromaticNumber_le_adjSpectralRadius_add_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.fractionalChromaticNumber ≤ G.adjSpectralRadius + 1 :=
  G.fractionalChromaticNumber_le_chromaticNumber_toNat.trans
    G.chromaticNumber_toNat_le_adjSpectralRadius_add_one

end WilfBound

/-! ### 4. The Martinsson–Steiner Spectral Chromatic Conjecture -/

section MartinssonSteinerConjecture

/-- **Martinsson–Steiner Spectral Chromatic Conjecture** (Martinsson and Steiner,
*Local Shearer bound*, 2024, Conjecture 1.7): for every `ε > 0`, there exists `R > 1` such that
every finite triangle-free simple graph `G` on `Fin n` with `R ≤ G.adjSpectralRadius` satisfies
`(G.chromaticNumber.toNat : ℝ) ≤ (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius)`. -/
def MartinssonSteinerSpectralChromaticConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 < R ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
        (G.chromaticNumber.toNat : ℝ) ≤
          (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius)

/-- Definitional unfolding of `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`. -/
theorem martinssonSteinerSpectralChromaticConjecture_def :
    MartinssonSteinerSpectralChromaticConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 < R ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) :=
  Iff.rfl

/-- Universe-polymorphic elimination principle for
`SimpleGraph.MartinssonSteinerSpectralChromaticConjecture` across arbitrary finite vertex types. -/
theorem MartinssonSteinerSpectralChromaticConjecture.chromaticNumber_le
    (hMS : MartinssonSteinerSpectralChromaticConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
        (G.chromaticNumber.toNat : ℝ) ≤
          (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  obtain ⟨R, hR1, hR⟩ := hMS ε hε
  refine ⟨R, hR1, fun {V} _ G _ hcf hρ ↦ ?_⟩
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  have hcf' : (G.comap e).CliqueFree 3 := by
    rintro t ⟨hcl, hcard⟩
    refine hcf (t.map e.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simpa using hcard⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hcl ha hb fun hab ↦ hxy (congrArg e hab)
  have hρ' : R ≤ (G.comap e).adjSpectralRadius := iso.adjSpectralRadius_eq.symm ▸ hρ
  have hbound := hR (Fintype.card V) (G.comap e) hcf' hρ'
  rwa [chromaticNumber_congr iso, iso.adjSpectralRadius_eq] at hbound

/-- Equivalence of `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture` with quantification
over all finite vertex types `(V : Type u) [Fintype V]`. -/
theorem martinssonSteinerSpectralChromaticConjecture_iff_forall_fintype.{u} :
    MartinssonSteinerSpectralChromaticConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 < R ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  refine ⟨fun hMS ε hε ↦ ?_, fun hall ε hε ↦ ?_⟩
  · obtain ⟨R, hR1, hR⟩ := hMS.chromaticNumber_le hε
    exact ⟨R, hR1, fun V _ G _ hcf hρ ↦ hR G hcf hρ⟩
  · obtain ⟨R, hR1, hR⟩ := hall ε hε
    refine ⟨R, hR1, fun n G _ hcf hρ ↦ ?_⟩
    classical
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift.{u}
    let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
    have hcf' : (G.comap e).CliqueFree 3 := by
      rintro t ⟨hcl, hcard⟩
      refine hcf (t.map e.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simpa using hcard⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hcl ha hb fun hab ↦ hxy (congrArg e hab)
    have hρ' : R ≤ (G.comap e).adjSpectralRadius := iso.adjSpectralRadius_eq.symm ▸ hρ
    have hbound := hR (ULift.{u} (Fin n)) (G.comap e) hcf' hρ'
    rwa [chromaticNumber_congr iso, iso.adjSpectralRadius_eq] at hbound

/-- Equivalence between the `ε`-threshold and explicit `o(1)`-rate formulations of
`SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`. -/
theorem martinssonSteinerSpectralChromaticConjecture_iff_exists_tendsto_zero :
    MartinssonSteinerSpectralChromaticConjecture ↔
      ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.CliqueFree 3 → 1 < G.adjSpectralRadius →
            (G.chromaticNumber.toNat : ℝ) ≤
              (1 + η G.adjSpectralRadius) *
                (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  constructor
  · intro hMS
    let S : ℝ → Set ℝ := fun x ↦
      insert (0 : ℝ)
        {y : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (dG : DecidableRel G.Adj),
          G.CliqueFree 3 ∧ @adjSpectralRadius _ _ G dG = x ∧
            y = (G.chromaticNumber.toNat : ℝ) / (x / Real.log x) - 1}
    have hdiv_pos : ∀ {x : ℝ}, 1 < x → 0 < x / Real.log x := fun {x} hx ↦
      div_pos (zero_lt_one.trans hx) (Real.log_pos hx)
    have hbdd : ∀ {x : ℝ}, 1 < x → BddAbove (S x) := fun {x} hx ↦ by
      refine ⟨max 0 ((x + 1) / (x / Real.log x) - 1), ?_⟩
      rintro y (rfl | ⟨n, G, dG, -, rfl, rfl⟩)
      · exact le_max_left _ _
      · let _ : DecidableRel G.Adj := dG
        have hwilf := G.chromaticNumber_toNat_le_adjSpectralRadius_add_one
        have hdiv : (G.chromaticNumber.toNat : ℝ) / (G.adjSpectralRadius /
              Real.log G.adjSpectralRadius) ≤
            (G.adjSpectralRadius + 1) / (G.adjSpectralRadius /
              Real.log G.adjSpectralRadius) :=
          div_le_div_of_nonneg_right hwilf (hdiv_pos hx).le
        exact (sub_le_sub_right hdiv 1).trans (le_max_right _ _)
    classical
    let η : ℝ → ℝ := fun x ↦ if 1 < x then sSup (S x) else 0
    have hη_nonneg : ∀ x : ℝ, 0 ≤ η x := fun x ↦ by
      dsimp only [η]
      split_ifs with hx
      · exact le_csSup (hbdd hx) (Set.mem_insert 0 _)
      · exact le_rfl
    refine ⟨η, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
    · exact Filter.Eventually.of_forall fun x ↦ ha.trans_le (hη_nonneg x)
    · obtain ⟨R, hR1, hR⟩ := hMS (b / 2) (half_pos hb)
      refine Filter.eventually_atTop.mpr ⟨R, fun x hxR ↦ ?_⟩
      have hx1 : 1 < x := hR1.trans_le hxR
      have hη_eq : η x = sSup (S x) := by simp [η, hx1]
      rw [hη_eq]
      have hsup_le : sSup (S x) ≤ b / 2 := by
        refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
        rintro y (rfl | ⟨n, G, dG, hcf, rfl, rfl⟩)
        · exact (half_pos hb).le
        · let _ : DecidableRel G.Adj := dG
          have hbound := hR n G hcf hxR
          have hdiv := (div_le_iff₀ (hdiv_pos hx1)).mpr hbound
          linarith
      exact hsup_le.trans_lt (half_lt_self hb)
    · intro n G dG hcf hρ1
      have hη_eq : η G.adjSpectralRadius = sSup (S G.adjSpectralRadius) := by simp [η, hρ1]
      rw [hη_eq]
      have hmem :
          (G.chromaticNumber.toNat : ℝ) /
              (G.adjSpectralRadius / Real.log G.adjSpectralRadius) - 1 ∈
            S G.adjSpectralRadius :=
        Set.mem_insert_of_mem 0 ⟨n, G, dG, hcf, rfl, rfl⟩
      have hle :
          (G.chromaticNumber.toNat : ℝ) /
              (G.adjSpectralRadius / Real.log G.adjSpectralRadius) ≤
            1 + sSup (S G.adjSpectralRadius) := by
        linarith [le_csSup (hbdd hρ1) hmem]
      exact (div_le_iff₀ (hdiv_pos hρ1)).mp hle
  · rintro ⟨η, hη, hbound⟩ ε hε
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hη).2 ε hε)
    refine ⟨max R₀ 2, lt_of_lt_of_le one_lt_two (le_max_right R₀ 2), fun n G _ hcf hρ ↦ ?_⟩
    have hρ1 : 1 < G.adjSpectralRadius :=
      lt_of_lt_of_le (lt_of_lt_of_le one_lt_two (le_max_right R₀ 2)) hρ
    have hη_le : η G.adjSpectralRadius ≤ ε :=
      (hR₀ G.adjSpectralRadius ((le_max_left R₀ 2).trans hρ)).le
    have hdiv_nonneg : 0 ≤ G.adjSpectralRadius / Real.log G.adjSpectralRadius :=
      div_nonneg (zero_le_one.trans hρ1.le) (Real.log_pos hρ1).le
    exact (hbound n G hcf hρ1).trans
      (mul_le_mul_of_nonneg_right (by linarith) hdiv_nonneg)

/-- Conditional fractional corollary of
`SimpleGraph.MartinssonSteinerSpectralChromaticConjecture`: assuming the conjecture, for every
`ε > 0` there exists `R > 1` such that every finite triangle-free graph `G` with
`R ≤ G.adjSpectralRadius` satisfies
`G.fractionalChromaticNumber ≤ (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius)`. -/
theorem MartinssonSteinerSpectralChromaticConjecture.fractionalChromaticNumber_le
    (hMS : MartinssonSteinerSpectralChromaticConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → R ≤ G.adjSpectralRadius →
        G.fractionalChromaticNumber ≤
          (1 + ε) * (G.adjSpectralRadius / Real.log G.adjSpectralRadius) := by
  obtain ⟨R, hR1, hR⟩ := hMS.chromaticNumber_le hε
  exact ⟨R, hR1, fun {_} _ G _ hcf hρ ↦
    G.fractionalChromaticNumber_le_chromaticNumber_toNat.trans (hR G hcf hρ)⟩

end MartinssonSteinerConjecture

/-! ### 5. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Complete graph witness `completeGraph (Fin 3)` ($K_3$): contains a triangle and attains
equality in both integral and fractional Wilf bounds (`ρ = 2`, `degeneracy = 2`,
`χ = 3`, `χ_f = 3`). -/
theorem spectralColoring_witness_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).CliqueFree 3 ∧
      (completeGraph (Fin 3)).adjSpectralRadius = 2 ∧
      (completeGraph (Fin 3)).degeneracy = 2 ∧
      (completeGraph (Fin 3)).chromaticNumber = 3 ∧
      (completeGraph (Fin 3)).fractionalChromaticNumber = 3 := by
  refine ⟨?_, adjSpectralRadius_completeGraph_fin_three, ?_, ?_, ?_⟩
  · intro hcf
    exact hcf Finset.univ ⟨fun u _ v _ huv ↦ huv, by simp⟩
  · simpa [completeGraph] using (degeneracy_top_of_finite (V := Fin 3))
  · simp [completeGraph]
  · simp [completeGraph, fractionalChromaticNumber_top]

private lemma card_le_two_of_isIndepSet_cycleGraph_five {S : Finset (Fin 5)}
    (hS : (cycleGraph 5).IsIndepSet (S : Set (Fin 5))) :
    S.card ≤ 2 := by
  have hadj : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) ∧ i ≠ i + 1 := by decide
  have hstep : ∀ i : Fin 5, (if i ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0) ≤ 1 := by
    intro i
    by_cases hi : i ∈ S <;> by_cases hi1 : i + 1 ∈ S
    · exact False.elim (hS hi hi1 (hadj i).2 (hadj i).1)
    · simp [hi, hi1]
    · simp [hi, hi1]
    · simp [hi, hi1]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ ↦ hstep i
  rw [Finset.sum_add_distrib] at hsum
  have hs1 : (∑ i : Fin 5, if i ∈ S then 1 else 0) = S.card := by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun i : Fin 5 ↦ i ∈ S) = S by ext; simp,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hs2 : (∑ i : Fin 5, if i + 1 ∈ S then 1 else 0) = S.card :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) (fun i : Fin 5 ↦ if i + 1 ∈ S then 1 else 0)
      (fun j : Fin 5 ↦ if j ∈ S then 1 else 0) (fun _ ↦ rfl)).trans hs1
  have hfive : (∑ _i : Fin 5, 1) = 5 := by simp
  omega

/-- Five-cycle witness `cycleGraph 5` ($C_5$): triangle-free, `2`-regular (`ρ = 2`,
`degeneracy = 2`), attains Wilf's integral bound (`χ = 3`), and exhibits a strict fractional gap
(`χ_f = 5 / 2 < 3`). -/
theorem spectralColoring_witness_cycleGraph_five :
    (cycleGraph 5).CliqueFree 3 ∧
      (cycleGraph 5).adjSpectralRadius = 2 ∧
      (cycleGraph 5).degeneracy = 2 ∧
      (cycleGraph 5).chromaticNumber = 3 ∧
      (cycleGraph 5).fractionalChromaticNumber = 5 / 2 := by
  have hno3 : ∀ a b c : Fin 5,
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c) := by decide
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
    exact hno3 a b c ⟨hab, hac, hbc⟩
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hρ : (cycleGraph 5).adjSpectralRadius = 2 := by
    let v : Fin 5 → ℝ := Function.const (Fin 5) 1
    have hv_nn : ∀ i, 0 ≤ v i := fun _ ↦ zero_le_one
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [v]⟩
    have heig : (cycleGraph 5).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
      ext i
      simp only [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, v,
        Function.const_apply, mul_one, hreg i, Nat.cast_ofNat]
    exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hv_nn hv_ne heig).symm
  have hdeg : (cycleGraph 5).degeneracy = 2 :=
    le_antisymm ((degeneracy_le_maxDegree (cycleGraph 5)).trans hreg.maxDegree_eq.le)
      (hreg.minDegree_eq.symm.le.trans (minDegree_le_degeneracy (cycleGraph 5)))
  have hχ : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩
  have hχf : (cycleGraph 5).fractionalChromaticNumber = 5 / 2 := by
    let pair : Fin 5 → Finset (Fin 5) := fun i ↦ {i, i + 2}
    have hnot_adj2 : ∀ i : Fin 5,
        ¬ (cycleGraph 5).Adj i (i + 2) ∧ ¬ (cycleGraph 5).Adj (i + 2) i := by decide
    have hpair_indep : ∀ i : Fin 5, (cycleGraph 5).IsIndepSet (pair i : Set (Fin 5)) := by
      intro i u hu v hv huv
      simp only [pair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · rw [h1, h2]; exact (hnot_adj2 i).1
      · rw [h1, h2]; exact (hnot_adj2 i).2
      · exact absurd (h1.trans h2.symm) huv
    have hpair_eq : ∀ i j : Fin 5,
        (i = j ∨ i = j + 2) → (i + 2 = j ∨ i + 2 = j + 2) → i = j := by decide
    have hpair_inj : Function.Injective pair := by
      intro i j hij
      have hi : i ∈ pair j := hij ▸ Finset.mem_insert_self i {i + 2}
      have hi2 : i + 2 ∈ pair j :=
        hij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 2))
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi hi2
      exact hpair_eq i j hi hi2
    let P : Finset (Finset (Fin 5)) := Finset.univ.image pair
    let γ₀ : Finset (Fin 5) → ℝ := fun S ↦ if S ∈ P then (1 / 2 : ℝ) else 0
    have hP_sub : P ⊆ (cycleGraph 5).indepSets := by
      intro S hS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
      exact mem_indepSets_iff.mpr (hpair_indep i)
    have hv_ne_sub2 : ∀ v : Fin 5, v ≠ v - 2 := by decide
    have hγ₀_frac : (cycleGraph 5).IsFractionalColoring γ₀ := by
      refine ⟨fun S _ ↦ by dsimp only [γ₀]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      rw [vertexWeight_def]
      have hAB_ne : pair v ≠ pair (v - 2) := fun h ↦ hv_ne_sub2 v (hpair_inj h)
      have hsub : ({pair v, pair (v - 2)} : Finset (Finset (Fin 5))) ⊆
          (Set.toFinite {S : Finset (Fin 5) |
            (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) ∧ v ∈ S}).toFinset := by
        intro S hS
        rw [Set.Finite.mem_toFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact ⟨hpair_indep v, Finset.mem_insert_self v {v + 2}⟩
        · refine ⟨hpair_indep (v - 2), ?_⟩
          simp [pair]
      have hpA : pair v ∈ P := Finset.mem_image_of_mem pair (Finset.mem_univ v)
      have hpB : pair (v - 2) ∈ P := Finset.mem_image_of_mem pair (Finset.mem_univ (v - 2))
      calc
        (1 : ℝ) = γ₀ (pair v) + γ₀ (pair (v - 2)) := by simp [γ₀, hpA, hpB]; norm_num
        _ = ∑ S ∈ ({pair v, pair (v - 2)} : Finset (Finset (Fin 5))), γ₀ S :=
            (Finset.sum_pair hAB_ne).symm
        _ ≤ ∑ S ∈ (Set.toFinite {S : Finset (Fin 5) |
              (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) ∧ v ∈ S}).toFinset, γ₀ S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun S _ _ ↦ by dsimp only [γ₀]; split_ifs <;> norm_num)
    have hP_card : P.card = 5 := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin]
    have hγ₀_tot : (cycleGraph 5).totalWeight γ₀ = 5 / 2 := by
      rw [totalWeight_def, ← Finset.sum_subset hP_sub
        (fun S _ hnot ↦ by simp [γ₀, hnot])]
      calc
        ∑ S ∈ P, γ₀ S = ∑ _S ∈ P, (1 / 2 : ℝ) :=
            Finset.sum_congr rfl fun S hS ↦ by simp [γ₀, hS]
        _ = 5 / 2 := by rw [Finset.sum_const, hP_card]; norm_num
    refine le_antisymm
      ((fractionalChromaticNumber_le_totalWeight hγ₀_frac).trans_eq hγ₀_tot) ?_
    refine le_fractionalChromaticNumber_of_forall fun γ hγ ↦ ?_
    have h5 : (5 : ℝ) ≤ ∑ v : Fin 5, (cycleGraph 5).vertexWeight γ v := by
      calc
        (5 : ℝ) = ∑ _v : Fin 5, (1 : ℝ) := by norm_num
        _ ≤ ∑ v : Fin 5, (cycleGraph 5).vertexWeight γ v :=
            Finset.sum_le_sum fun v _ ↦ hγ.one_le_vertexWeight v
    have hswap :
        ∑ v : Fin 5, (cycleGraph 5).vertexWeight γ v =
          ∑ S ∈ (cycleGraph 5).indepSets, (S.card : ℝ) * γ S := by
      have hvw : ∀ v : Fin 5, (cycleGraph 5).vertexWeight γ v =
          ∑ S ∈ (cycleGraph 5).indepSets, if v ∈ S then γ S else 0 := fun v ↦ by
        rw [vertexWeight_def, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext S
        simp
      simp_rw [hvw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfv : (Finset.univ.filter fun v : Fin 5 ↦ v ∈ S) = S := by ext v; simp
      rw [hfv, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ S ∈ (cycleGraph 5).indepSets, (S.card : ℝ) * γ S ≤
        2 * (cycleGraph 5).totalWeight γ := by
      rw [totalWeight_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hc : (S.card : ℝ) ≤ 2 := by
        exact_mod_cast card_le_two_of_isIndepSet_cycleGraph_five (mem_indepSets_iff.mp hS)
      exact mul_le_mul_of_nonneg_right hc (hγ.nonneg hS)
    linarith
  exact ⟨hcf, hρ, hdeg, hχ, hχf⟩

/-- Three-vertex path witness `pathGraph 3` ($P_3$): triangle-free, has center degree `2`, and
attains the degree-`2` spectral-radius threshold `ρ(P_3) = √2 > 1`, with `degeneracy = 1` and
`χ(P_3) = 2`. -/
theorem spectralColoring_witness_pathGraph_three :
    (pathGraph 3).CliqueFree 3 ∧
      (pathGraph 3).degree 1 = 2 ∧
      (pathGraph 3).adjSpectralRadius = √2 ∧
      (pathGraph 3).degeneracy = 1 ∧
      (pathGraph 3).chromaticNumber = 2 := by
  have hacyc : (pathGraph 3).IsAcyclic := isAcyclic_pathGraph 3
  have hcf : (pathGraph 3).CliqueFree 3 := hacyc.cliqueFree_three
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hne : pathGraph 3 ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rwa [hbot] at hadj
  have hdegen : (pathGraph 3).degeneracy = 1 := by
    have hle : (pathGraph 3).degeneracy ≤ 1 := hacyc.degeneracy_le_one
    have hne0 : (pathGraph 3).degeneracy ≠ 0 := mt degeneracy_eq_zero_iff_of_finite.mp hne
    omega
  exact ⟨hcf, hdeg1, adjSpectralRadius_pathGraph_three, hdegen,
    chromaticNumber_pathGraph 3 (by omega)⟩

/-- Disconnected matching witness `completeGraph (Fin 2) ⊕g completeGraph (Fin 2)` ($K_2 \sqcup
K_2$): disconnected `1`-regular graph attaining `ρ = 1`, `degeneracy = 1`, and `χ = 2`. -/
theorem spectralColoring_witness_sum_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2) ⊕g completeGraph (Fin 2)).Connected ∧
      (∀ v : Fin 2 ⊕ Fin 2, (completeGraph (Fin 2) ⊕g completeGraph (Fin 2)).degree v = 1) ∧
      (completeGraph (Fin 2) ⊕g completeGraph (Fin 2)).adjSpectralRadius = 1 ∧
      (completeGraph (Fin 2) ⊕g completeGraph (Fin 2)).degeneracy = 1 ∧
      (completeGraph (Fin 2) ⊕g completeGraph (Fin 2)).chromaticNumber = 2 := by
  set G := completeGraph (Fin 2) ⊕g completeGraph (Fin 2)
  have hnot_conn : ¬ G.Connected :=
    not_connected_sum (G := completeGraph (Fin 2)) (H := completeGraph (Fin 2))
  have hdeg_any : ∀ (v : Fin 2 ⊕ Fin 2) [Fintype (G.neighborSet v)], G.degree v = 1 := by
    intro v _
    rw [← G.ncard_neighborSet v]
    rcases v with i | i
    · rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        ncard_neighborSet]
      simp
    · rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        ncard_neighborSet]
      simp
  have hdeg1 : ∀ v : Fin 2 ⊕ Fin 2, G.degree v = 1 := fun v ↦ hdeg_any v
  have hρ_le : G.adjSpectralRadius ≤ 1 :=
    G.adjSpectralRadius_le_one_iff_forall_degree_le_one.mpr fun v ↦ by rw [hdeg_any]
  have hρ_ge : 1 ≤ G.adjSpectralRadius := by
    let f : completeGraph (Fin 2) →g G :=
      { toFun := Sum.inl
        map_rel' := fun {_ _} h ↦ sum_adj_inl.mpr h }
    have h2 : (completeGraph (Fin 2)).adjSpectralRadius = 1 := adjSpectralRadius_top_fin_two
    exact h2 ▸ f.adjSpectralRadius_le_of_injective Sum.inl_injective
  have hρ : G.adjSpectralRadius = 1 := le_antisymm hρ_le hρ_ge
  have hne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (Sum.inl 0) (Sum.inl 1) := sum_adj_inl.mpr (by decide)
    rwa [hbot] at hadj
  have hdegen : G.degeneracy = 1 := by
    have hle : G.degeneracy ≤ 1 := by
      simpa [hρ] using G.degeneracy_le_floor_adjSpectralRadius
    have hne0 : G.degeneracy ≠ 0 := mt degeneracy_eq_zero_iff_of_finite.mp hne
    omega
  have hχ : G.chromaticNumber = 2 := by simp [G]
  exact ⟨hnot_conn, hdeg1, hρ, hdegen, hχ⟩

end Witnesses

end SimpleGraph
