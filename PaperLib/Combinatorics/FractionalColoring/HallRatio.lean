module

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weighted Independence Number, the Hall Ratio, and Subgraph Degree Weights

Weighted independence numbers of finite simple graphs, the scale-invariant ratio characterization
of `χ_f(G)`, the Hall ratio `ρ(G)` with induced-subgraph and `{0, 1}`-weight characterizations,
`ω(G) ≤ ρ(G) ≤ χ_f(G) ≤ χ(G)`, the harmonic/logarithmic bound `χ_f(G) ≤ (1 + log |V|) ρ(G)`,
disjoint-sum and isolated-vertex invariance, and subgraph degree weights.

## Main declarations

- **Weighted independence number**: `SimpleGraph.weightedIndepNum`,
  `SimpleGraph.weightedIndepNum_zero`, `SimpleGraph.weightedIndepNum_one`,
  `SimpleGraph.weightedIndepNum_const_one`, `SimpleGraph.sum_le_weightedIndepNum`,
  `SimpleGraph.weightedIndepNum_le_iff`, `SimpleGraph.exists_mem_indepSets_sum_eq_weightedIndepNum`,
  `SimpleGraph.weightedIndepNum_nonneg`, `SimpleGraph.weightedIndepNum_pos`,
  `SimpleGraph.weightedIndepNum_smul`, `SimpleGraph.weightedIndepNum_mono_weight`,
  `SimpleGraph.weightedIndepNum_anti_graph`, `SimpleGraph.Iso.weightedIndepNum_eq`,
  `SimpleGraph.weightedIndepNum_ite_mem`, `SimpleGraph.weightedIndepNum_sum`.
- **Ratio representation**: `SimpleGraph.div_weightedIndepNum_le_fractionalChromaticNumber`,
  `SimpleGraph.exists_div_weightedIndepNum_eq_fractionalChromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_eq_sSup_div_weightedIndepNum`.
- **Hall ratio, bounds, and disjoint sums**: `SimpleGraph.one_le_indepNum_of_nonempty`,
  `SimpleGraph.hallRatio`, `SimpleGraph.hallRatio_eq_sSup_induce`,
  `SimpleGraph.hallRatio_eq_sSup_zero_one_weight`, `SimpleGraph.exists_induce_eq_hallRatio`,
  `SimpleGraph.exists_subgraph_eq_hallRatio`, `SimpleGraph.div_indepNum_le_hallRatio_of_subgraph`,
  `SimpleGraph.div_indepNum_induce_le_hallRatio`, `SimpleGraph.hallRatio_of_isEmpty`,
  `SimpleGraph.hallRatio_nonneg`, `SimpleGraph.one_le_hallRatio`,
  `SimpleGraph.hallRatio_le_of_forall_subgraph`, `SimpleGraph.hallRatio_le_of_forall_induce`,
  `SimpleGraph.hallRatio_le_iff_forall_subgraph`, `SimpleGraph.hallRatio_le_iff_forall_induce`,
  `SimpleGraph.hallRatio_le_card`, `SimpleGraph.hallRatio_bot_of_nonempty`,
  `SimpleGraph.hallRatio_top`, `SimpleGraph.Iso.hallRatio_eq`, `SimpleGraph.hallRatio_induce_le`,
  `SimpleGraph.hallRatio_mono`, `SimpleGraph.cliqueNum_le_hallRatio`,
  `SimpleGraph.hallRatio_le_fractionalChromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_le_natCast_of_colorable`,
  `SimpleGraph.fractionalChromaticNumber_le_chromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_le_harmonic_mul_hallRatio`,
  `SimpleGraph.fractionalChromaticNumber_le_one_add_log_mul_hallRatio`,
  `SimpleGraph.fractionalChromaticNumber_sum`,
  `SimpleGraph.fractionalChromaticNumber_sum_bot_of_nonempty`,
  `SimpleGraph.hallRatio_sum`, `SimpleGraph.hallRatio_sum_bot_of_nonempty`.
- **Subgraph degree weights**: `SimpleGraph.Subgraph.degWeight`,
  `SimpleGraph.Subgraph.degWeight_nonneg`, `SimpleGraph.Subgraph.degWeight_eq_degree`,
  `SimpleGraph.Subgraph.degWeight_of_notMem_verts`,
  `SimpleGraph.Subgraph.sum_degWeight_eq_two_mul_ncard_edgeSet`,
  `SimpleGraph.Subgraph.sum_degWeight_eq_ncard_touched_edges`,
  `SimpleGraph.Subgraph.le_weightedIndepNum_degWeight_iff_exists_indepSet_touched`,
  `SimpleGraph.Subgraph.weightedIndepNum_degWeight_le_coe`,
  `SimpleGraph.Iso.forall_subgraph_degWeight_iff`, `SimpleGraph.forall_subgraph_degWeight_sum_bot`,
  `SimpleGraph.forall_subgraph_degWeight_div_le_iff_mul_ncard_edgeSet`.
- **Nontrivial witnesses**: `SimpleGraph.hallRatio_cycleGraph_five`,
  `SimpleGraph.cliqueNum_lt_hallRatio_cycleGraph_five`,
  `SimpleGraph.fractionalChromaticNumber_lt_chromaticNumber_cycleGraph_five`,
  `SimpleGraph.exists_strict_lt_weightedIndepNum_degWeight_coe`.

## References

* Raphael Steiner, *Fractional chromatic number vs. Hall ratio*, arXiv:2411.16465 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Weighted Independence Number -/

private lemma sum_extend_zero {V : Type*} [DecidableEq V] (s : Set V) [Fintype s]
    [DecidablePred (· ∈ s)] (w : s → ℝ) (S : Finset V) :
    (∑ v ∈ S, if hv : v ∈ s then w ⟨v, hv⟩ else 0) =
      ∑ x ∈ Finset.univ.filter (fun x : s ↦ x.val ∈ S), w x := by
  let w' : V → ℝ := fun v ↦ if hv : v ∈ s then w ⟨v, hv⟩ else 0
  have hsub : ∑ v ∈ S, w' v = ∑ v ∈ S.filter (· ∈ s), w' v := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp [w']; split_ifs <;> rfl
  have hmap : (Finset.univ.filter fun x : s ↦ x.val ∈ S).map
      ⟨Subtype.val, Subtype.val_injective⟩ = S.filter (· ∈ s) := by
    ext v; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨u, hu, huS, huv⟩ ↦ huv ▸ ⟨huS, hu⟩, fun ⟨hvS, hvs⟩ ↦ ⟨v, hvs, hvS, rfl⟩⟩
  change ∑ v ∈ S, w' v = _
  rw [hsub, ← hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by simp [w', x.property]

section WeightedIndepNum
variable {V : Type*} [Fintype V]

/-- The weighted independence number `α(G, w)` of a finite simple graph `G` with respect to a
vertex weight `w : V → ℝ`: the maximum weight sum over all independent sets of `G`. -/
noncomputable def weightedIndepNum (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  G.indepSets.sup' ⟨∅, G.empty_mem_indepSets⟩ (fun S ↦ ∑ v ∈ S, w v)

theorem weightedIndepNum_def (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedIndepNum w = G.indepSets.sup' ⟨∅, G.empty_mem_indepSets⟩ (fun S ↦ ∑ v ∈ S, w v) :=
  rfl

/-- Every independent vertex subset of `G` has weight sum at most `G.weightedIndepNum w`. -/
theorem sum_le_weightedIndepNum {G : SimpleGraph V} {w : V → ℝ} {S : Finset V}
    (hS : S ∈ G.indepSets) : ∑ v ∈ S, w v ≤ G.weightedIndepNum w :=
  Finset.le_sup' (f := fun T ↦ ∑ v ∈ T, w v) hS

@[grind =]
theorem weightedIndepNum_le_iff {G : SimpleGraph V} {w : V → ℝ} {c : ℝ} :
    G.weightedIndepNum w ≤ c ↔ ∀ S ∈ G.indepSets, ∑ v ∈ S, w v ≤ c :=
  Finset.sup'_le_iff ⟨∅, G.empty_mem_indepSets⟩ (fun T ↦ ∑ v ∈ T, w v)

/-- Some independent set of `G` attains `G.weightedIndepNum w`. -/
theorem exists_mem_indepSets_sum_eq_weightedIndepNum (G : SimpleGraph V) (w : V → ℝ) :
    ∃ S ∈ G.indepSets, ∑ v ∈ S, w v = G.weightedIndepNum w := by
  obtain ⟨S, hS, hEq⟩ :=
    Finset.exists_mem_eq_sup' ⟨∅, G.empty_mem_indepSets⟩ (fun T ↦ ∑ v ∈ T, w v)
  exact ⟨S, hS, hEq.symm⟩

/-- `G.weightedIndepNum w` is nonnegative for every vertex weight `w` (via `∅`). -/
theorem weightedIndepNum_nonneg (G : SimpleGraph V) (w : V → ℝ) : 0 ≤ G.weightedIndepNum w := by
  simpa using G.sum_le_weightedIndepNum (w := w) G.empty_mem_indepSets

@[simp]
theorem weightedIndepNum_zero (G : SimpleGraph V) : G.weightedIndepNum 0 = 0 :=
  le_antisymm (G.weightedIndepNum_le_iff.mpr fun _ _ ↦ by simp) (G.weightedIndepNum_nonneg 0)

@[simp]
theorem weightedIndepNum_one (G : SimpleGraph V) : G.weightedIndepNum 1 = (G.indepNum : ℝ) := by
  refine le_antisymm (G.weightedIndepNum_le_iff.mpr fun S hS ↦ ?_) ?_
  · rw [Pi.one_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (mem_indepSets_iff.mp hS).card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have hsum : (G.indepNum : ℝ) = ∑ v ∈ S, (1 : V → ℝ) v := by simp [← hS.card_eq]
    exact hsum ▸ G.sum_le_weightedIndepNum (mem_indepSets_iff.mpr hS.isIndepSet)

/-- Explicit lambda-form companion to `weightedIndepNum_one` (untagged to avoid `simpNF`). -/
theorem weightedIndepNum_const_one (G : SimpleGraph V) :
    G.weightedIndepNum (fun _ ↦ 1) = (G.indepNum : ℝ) :=
  G.weightedIndepNum_one

/-- If `w` is strictly positive at some vertex, then `0 < G.weightedIndepNum w`. -/
theorem weightedIndepNum_pos {G : SimpleGraph V} {w : V → ℝ} (hpos : ∃ v : V, 0 < w v) :
    0 < G.weightedIndepNum w := by
  obtain ⟨v, hv⟩ := hpos
  exact hv.trans_le (by simpa using G.sum_le_weightedIndepNum (G.singleton_mem_indepSets v))

private lemma weightedIndepNum_pos_of_ne_zero {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hne : ∃ v : V, w v ≠ 0) : 0 < G.weightedIndepNum w := by
  obtain ⟨v, hv⟩ := hne; exact G.weightedIndepNum_pos ⟨v, lt_of_le_of_ne (hw v) hv.symm⟩

/-- Positive homogeneity of `weightedIndepNum` under nonnegative scalar multiplication. -/
theorem weightedIndepNum_smul (G : SimpleGraph V) (w : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    G.weightedIndepNum (c • w) = c * G.weightedIndepNum w := by
  refine le_antisymm (G.weightedIndepNum_le_iff.mpr fun S hS ↦ ?_) ?_
  · simpa [Pi.smul_apply, Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (G.sum_le_weightedIndepNum hS) hc
  · obtain ⟨S, hS, hEq⟩ := G.exists_mem_indepSets_sum_eq_weightedIndepNum w
    simpa [← hEq, Pi.smul_apply, Finset.mul_sum] using G.sum_le_weightedIndepNum (w := c • w) hS

/-- Pointwise monotonicity of `weightedIndepNum` in the vertex weight function. -/
theorem weightedIndepNum_mono_weight {G : SimpleGraph V} {w₁ w₂ : V → ℝ}
    (hw : ∀ v : V, w₁ v ≤ w₂ v) : G.weightedIndepNum w₁ ≤ G.weightedIndepNum w₂ :=
  G.weightedIndepNum_le_iff.mpr fun _ hS ↦
    (Finset.sum_le_sum fun v _ ↦ hw v).trans (G.sum_le_weightedIndepNum hS)

/-- Antitonicity of `weightedIndepNum` with respect to spanning subgraph inclusion. -/
theorem weightedIndepNum_anti_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (w : V → ℝ) :
    G₂.weightedIndepNum w ≤ G₁.weightedIndepNum w :=
  G₂.weightedIndepNum_le_iff.mpr fun _ hS ↦
    G₁.sum_le_weightedIndepNum <| mem_indepSets_iff.mpr fun _ hx _ hy hxy hadj ↦
      (mem_indepSets_iff.mp hS) hx hy hxy (h hadj)

private lemma weightedIndepNum_extend_zero (G : SimpleGraph V) (s : Set V) [Fintype s]
    [DecidablePred (· ∈ s)] (w : s → ℝ) :
    G.weightedIndepNum (fun v ↦ if hv : v ∈ s then w ⟨v, hv⟩ else 0) =
      (G.induce s).weightedIndepNum w := by
  classical
  refine le_antisymm (G.weightedIndepNum_le_iff.mpr fun S hS ↦ ?_)
    ((G.induce s).weightedIndepNum_le_iff.mpr fun T hT ↦ ?_)
  · let T : Finset s := Finset.univ.filter fun x : s ↦ x.val ∈ S
    have hT : T ∈ (G.induce s).indepSets := mem_indepSets_iff.mpr fun _ hx _ hy hxy hadj ↦
      (mem_indepSets_iff.mp hS) (by simpa [T] using hx) (by simpa [T] using hy)
        (Subtype.coe_ne_coe.mpr hxy) hadj
    exact (sum_extend_zero s w S).trans_le ((G.induce s).sum_le_weightedIndepNum hT)
  · let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS : S ∈ G.indepSets := by
      rw [mem_indepSets_iff]; intro _ hx _ hy hxy hadj
      simp only [S, Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
      exact (mem_indepSets_iff.mp hT) hx' hy' (Subtype.coe_ne_coe.mp hxy) hadj
    simpa [S, Finset.sum_map] using
      G.sum_le_weightedIndepNum (w := fun v ↦ if hv : v ∈ s then w ⟨v, hv⟩ else 0) hS

/-- `G.weightedIndepNum (s.indicator 1)` equals `((G.induce s).indepNum : ℝ)`. -/
theorem weightedIndepNum_ite_mem (G : SimpleGraph V) (s : Set V) :
    G.weightedIndepNum (s.indicator 1) = ((G.induce s).indepNum : ℝ) := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  have hind : s.indicator (1 : V → ℝ) = fun v ↦ if hv : v ∈ s then (1 : s → ℝ) ⟨v, hv⟩ else 0 := by
    ext v; by_cases hv : v ∈ s <;> simp [hv]
  rw [hind, weightedIndepNum_extend_zero, weightedIndepNum_one]

end WeightedIndepNum

section WeightedIndepNumFunctoriality

private lemma weightedIndepNum_le_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (w : V₂ → ℝ) :
    G₁.weightedIndepNum (w ∘ e) ≤ G₂.weightedIndepNum w := by
  refine G₁.weightedIndepNum_le_iff.mpr fun S hS ↦ ?_
  let S' : Finset V₂ := S.map e.toEquiv.toEmbedding
  have hS' : S' ∈ G₂.indepSets := by
    rw [mem_indepSets_iff]; intro _ hx _ hy hxy hadj
    simp only [S', Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact (mem_indepSets_iff.mp hS) hx' hy' (fun h ↦ hxy (by rw [h])) (e.map_rel_iff.mp hadj)
  simpa [S', Finset.sum_map] using G₂.sum_le_weightedIndepNum (w := w) hS'

/-- Transporting vertex weights along a graph isomorphism preserves `weightedIndepNum`. -/
theorem Iso.weightedIndepNum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (w : V₂ → ℝ) :
    G₁.weightedIndepNum (w ∘ e) = G₂.weightedIndepNum w :=
  le_antisymm (weightedIndepNum_le_of_iso e w)
    (by simpa [Function.comp_def] using weightedIndepNum_le_of_iso e.symm (w ∘ e))

/-- `weightedIndepNum` of a disjoint graph sum `G₁ ⊕g G₂` splits additively. -/
theorem weightedIndepNum_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (w : V₁ ⊕ V₂ → ℝ) :
    (G₁ ⊕g G₂).weightedIndepNum w =
      G₁.weightedIndepNum (w ∘ Sum.inl) + G₂.weightedIndepNum (w ∘ Sum.inr) := by
  classical
  refine le_antisymm ((G₁ ⊕g G₂).weightedIndepNum_le_iff.mpr fun S hS ↦ ?_) ?_
  · let S₁ : Finset V₁ := Finset.univ.filter fun u ↦ Sum.inl u ∈ S
    let S₂ : Finset V₂ := Finset.univ.filter fun v ↦ Sum.inr v ∈ S
    have hdisj : S₁.disjSum S₂ = S := by ext x; cases x <;> simp [S₁, S₂]
    have hS₁ : S₁ ∈ G₁.indepSets := mem_indepSets_iff.mpr fun _ ha _ hb hab hadj ↦
      (mem_indepSets_iff.mp hS) (by simpa [S₁] using ha) (by simpa [S₁] using hb)
        (Sum.inl_injective.ne hab) (sum_adj_inl.mpr hadj)
    have hS₂ : S₂ ∈ G₂.indepSets := mem_indepSets_iff.mpr fun _ ha _ hb hab hadj ↦
      (mem_indepSets_iff.mp hS) (by simpa [S₂] using ha) (by simpa [S₂] using hb)
        (Sum.inr_injective.ne hab) (sum_adj_inr.mpr hadj)
    rw [← hdisj, Finset.sum_disjSum]
    exact add_le_add (G₁.sum_le_weightedIndepNum hS₁) (G₂.sum_le_weightedIndepNum hS₂)
  · obtain ⟨S₁, hS₁, hEq₁⟩ := G₁.exists_mem_indepSets_sum_eq_weightedIndepNum (w ∘ Sum.inl)
    obtain ⟨S₂, hS₂, hEq₂⟩ := G₂.exists_mem_indepSets_sum_eq_weightedIndepNum (w ∘ Sum.inr)
    have hmem : S₁.disjSum S₂ ∈ (G₁ ⊕g G₂).indepSets := by
      rw [mem_indepSets_iff]; rintro (a | a) ha (b | b) hb hab hadj
      · exact (mem_indepSets_iff.mp hS₁) (by simpa using ha) (by simpa using hb)
          (fun h ↦ hab (by rw [h])) (sum_adj_inl.mp hadj)
      · exact not_adj_sum_inl_inr a b hadj
      · exact not_adj_sum_inl_inr b a hadj.symm
      · exact (mem_indepSets_iff.mp hS₂) (by simpa using ha) (by simpa using hb)
          (fun h ↦ hab (by rw [h])) (sum_adj_inr.mp hadj)
    simp only [Function.comp_apply] at hEq₁ hEq₂
    rw [← hEq₁, ← hEq₂, ← Finset.sum_disjSum]; exact (G₁ ⊕g G₂).sum_le_weightedIndepNum hmem

end WeightedIndepNumFunctoriality

/-! ### 2. Ratio Representation `(M)` of `SimpleGraph.fractionalChromaticNumber` -/

section RatioRepresentation
variable {V : Type*} [Fintype V]

private lemma one_le_fractionalChromaticNumber [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.fractionalChromaticNumber :=
  fractionalChromaticNumber_bot_of_nonempty.symm.trans_le (fractionalChromaticNumber_mono bot_le)

/-- For every nonnegative vertex weight `w`, `(∑ v, w v) / G.weightedIndepNum w ≤ χ_f(G)`. -/
theorem div_weightedIndepNum_le_fractionalChromaticNumber {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    (∑ v : V, w v) / G.weightedIndepNum w ≤ G.fractionalChromaticNumber := by
  by_cases hne : ∃ v : V, w v ≠ 0
  · have hpos : 0 < G.weightedIndepNum w := G.weightedIndepNum_pos_of_ne_zero hw hne
    have hμ : G.IsFractionalClique (fun v ↦ w v / G.weightedIndepNum w) :=
      ⟨fun v ↦ div_nonneg (hw v) hpos.le, fun _ hS ↦ by
        rw [← Finset.sum_div]; exact (div_le_one hpos).mpr (G.sum_le_weightedIndepNum hS)⟩
    rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber, Finset.sum_div]
    exact le_fractionalCliqueNumber_of_isFractionalClique hμ
  · push Not at hne; simpa [hne] using G.fractionalChromaticNumber_nonneg

private lemma sum_le_weightedIndepNum_mul_fractionalChromaticNumber {G : SimpleGraph V}
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∑ v : V, w v ≤ G.weightedIndepNum w * G.fractionalChromaticNumber := by
  by_cases hne : ∃ v : V, w v ≠ 0
  · exact (div_le_iff₀' (G.weightedIndepNum_pos_of_ne_zero hw hne)).mp
      (G.div_weightedIndepNum_le_fractionalChromaticNumber hw)
  · push Not at hne; simp only [hne, Finset.sum_const_zero]
    exact mul_nonneg (G.weightedIndepNum_nonneg w) G.fractionalChromaticNumber_nonneg

/-- On a nonempty finite simple graph `G`, some nonzero nonnegative vertex weight `w` attains
`(∑ v, w v) / G.weightedIndepNum w = G.fractionalChromaticNumber`. -/
theorem exists_div_weightedIndepNum_eq_fractionalChromaticNumber [Nonempty V]
    (G : SimpleGraph V) :
    ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧ (∃ v : V, w v ≠ 0) ∧
      (∑ v : V, w v) / G.weightedIndepNum w = G.fractionalChromaticNumber := by
  obtain ⟨μ, hμ, hsum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  have hchi_pos : 0 < G.fractionalChromaticNumber :=
    zero_lt_one.trans_le G.one_le_fractionalChromaticNumber
  have hne : ∃ v : V, μ v ≠ 0 := by by_contra! hzero; simp [hzero] at hsum; linarith
  have hmul := G.sum_le_weightedIndepNum_mul_fractionalChromaticNumber hμ.1
  rw [hsum] at hmul
  have hwin : G.weightedIndepNum μ = 1 :=
    le_antisymm (G.weightedIndepNum_le_iff.mpr hμ.2) (by nlinarith)
  exact ⟨μ, hμ.1, hne, by rw [hwin, div_one, hsum]⟩

/-- **Ratio representation `(M)` of `χ_f(G)`**: `G.fractionalChromaticNumber` equals the supremum
of `(∑ v, w v) / α(G, w)` over all nonzero nonnegative vertex weights `w : V → ℝ`. -/
theorem fractionalChromaticNumber_eq_sSup_div_weightedIndepNum (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sSup {r : ℝ | ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧ (∃ v : V, w v ≠ 0) ∧
        (∑ v : V, w v) / G.weightedIndepNum w = r} := by
  let R : Set ℝ := {r : ℝ | ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧ (∃ v : V, w v ≠ 0) ∧
    (∑ v : V, w v) / G.weightedIndepNum w = r}
  by_cases hV : Nonempty V
  · obtain ⟨w₀, hw₀, hne₀, heq₀⟩ := G.exists_div_weightedIndepNum_eq_fractionalChromaticNumber
    have hmem : G.fractionalChromaticNumber ∈ R := ⟨w₀, hw₀, hne₀, heq₀⟩
    have hupper : ∀ r ∈ R, r ≤ G.fractionalChromaticNumber := fun _ ⟨_, hw, _, hEq⟩ ↦
      hEq ▸ G.div_weightedIndepNum_le_fractionalChromaticNumber hw
    exact le_antisymm (le_csSup ⟨_, hupper⟩ hmem) (csSup_le ⟨_, hmem⟩ hupper)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hempty : R = ∅ := by ext r; simp [R, IsEmpty.exists_iff]
    change _ = sSup R; rw [hempty, Real.sSup_empty, G.fractionalChromaticNumber_of_isEmpty]

end RatioRepresentation

/-! ### 3. Hall Ratio, Sandwich Inequalities, and Logarithmic Upper Bound -/

section HallRatioCore

/-- Any simple graph on a nonempty finite vertex type has independence number at least `1`. -/
theorem one_le_indepNum_of_nonempty {α : Type*} [Finite α] [Nonempty α] (G : SimpleGraph α) :
    1 ≤ G.indepNum := by
  rw [← G.cliqueNum_compl]; exact Nat.one_le_iff_ne_zero.mpr Gᶜ.cliqueNum_ne_zero_of_finite

private lemma indepNum_eq_one_of_forall_adj {α : Type*} [Finite α] [Nonempty α]
    (G : SimpleGraph α) (hadj : ∀ a b : α, a ≠ b → G.Adj a b) : G.indepNum = 1 := by
  have h1 := G.one_le_indepNum_of_nonempty
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  have h2 : #T ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab; exact hT.isIndepSet ha hb hab (hadj a b hab)
  rw [hT.card_eq] at h2; omega

/-- The Hall ratio `ρ(G)` of a simple graph `G`: the supremum of `|V(H)| / α(H)` over all
subgraphs `H` of `G` with nonempty vertex set (`0` when `V` is empty). -/
noncomputable def hallRatio {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) = r}

theorem hallRatio_def {V : Type*} (G : SimpleGraph V) :
    G.hallRatio = sSup {r : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) = r} :=
  rfl

/-- Any graph on an empty vertex type has Hall ratio `0`. -/
theorem hallRatio_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) : G.hallRatio = 0 := by
  have hempty : {r : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) = r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ ⟨v, _⟩ ↦ isEmptyElim v
  rw [hallRatio_def, hempty, Real.sSup_empty]

/-- Upper-bound criterion for `hallRatio` over nonempty subgraphs (`0 ≤ c` handles empty `V`). -/
theorem hallRatio_le_of_forall_subgraph {V : Type*} {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ H : G.Subgraph, H.verts.Nonempty →
      (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) ≤ c) : G.hallRatio ≤ c := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    refine csSup_le ⟨_, G.singletonSubgraph v₀, ⟨v₀, by simp⟩, rfl⟩
      fun _ ⟨H, hH, hEq⟩ ↦ hEq ▸ h H hH
  · have : IsEmpty V := not_nonempty_iff.mp hV; rwa [G.hallRatio_of_isEmpty]

end HallRatioCore

section HallRatioFinite
variable {V : Type*} [Finite V]

private lemma bddAbove_subgraph_ratios (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) = r} := by
  refine ⟨(Nat.card V : ℝ), ?_⟩; rintro r ⟨H, hH, rfl⟩
  have : Nonempty H.verts := hH.to_subtype
  have hncard : (H.verts.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ H.verts) Set.finite_univ).trans_eq
      (Set.ncard_univ V)
  exact (div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr H.coe.one_le_indepNum_of_nonempty)).trans hncard

private lemma bddAbove_induce_ratios (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ S : Finset V, S.Nonempty ∧
      (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) = r} := by
  refine ⟨(Nat.card V : ℝ), ?_⟩; rintro r ⟨S, hS, rfl⟩
  have : Nonempty (S : Set V) := hS.to_subtype
  exact (div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (G.induce (S : Set V)).one_le_indepNum_of_nonempty)).trans
    (Nat.cast_le.mpr S.card_le_natCard)

/-- Every nonempty subgraph `H` of `G` satisfies `|V(H)| / α(H) ≤ G.hallRatio`. -/
theorem div_indepNum_le_hallRatio_of_subgraph {G : SimpleGraph V} (H : G.Subgraph)
    (hH : H.verts.Nonempty) : (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) ≤ G.hallRatio :=
  le_csSup (bddAbove_subgraph_ratios G) ⟨H, hH, rfl⟩

/-- Induced-subgraph characterization of `G.hallRatio`. -/
theorem hallRatio_eq_sSup_induce (G : SimpleGraph V) :
    G.hallRatio = sSup {r : ℝ | ∃ S : Finset V, S.Nonempty ∧
      (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) = r} := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    refine le_antisymm
      (csSup_le ⟨_, G.singletonSubgraph v₀, ⟨v₀, by simp⟩, rfl⟩ ?_)
      (csSup_le ⟨_, {v₀}, ⟨v₀, by simp⟩, rfl⟩ ?_)
    · rintro r ⟨H, hH, rfl⟩
      let hfin := Set.toFinite H.verts
      let S : Finset V := hfin.toFinset
      have hS_coe : (S : Set V) = H.verts := hfin.coe_toFinset
      have hS_ne : S.Nonempty := by rwa [← Finset.coe_nonempty, hS_coe]
      have : Nonempty H.verts := hH.to_subtype
      have hind_pos : (0 : ℝ) < ((G.induce H.verts).indepNum : ℝ) :=
        Nat.cast_pos.mpr (G.induce H.verts).one_le_indepNum_of_nonempty
      have hind_le : (G.induce H.verts).indepNum ≤ H.coe.indepNum := by
        obtain ⟨T, hT⟩ := (G.induce H.verts).exists_isNIndepSet_indepNum
        have hT_coe : H.coe.IsIndepSet (T : Set H.verts) :=
          fun _ hx _ hy hxy hadj ↦ hT.isIndepSet hx hy hxy (H.adj_sub hadj)
        exact hT.card_eq ▸ hT_coe.card_le_indepNum
      have hdiv_le : (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) ≤
          (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) := by
        rw [show H.verts.ncard = #S by rw [← hS_coe, Set.ncard_coe_finset], hS_coe]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hind_pos (Nat.cast_le.mpr hind_le)
      exact hdiv_le.trans (le_csSup (bddAbove_induce_ratios G) ⟨S, hS_ne, rfl⟩)
    · rintro r ⟨S, hS, rfl⟩
      let H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
      have hcoe : H.coe.indepNum = (G.induce (S : Set V)).indepNum :=
        congrArg indepNum (G.induce_eq_coe_induce_top (S : Set V)).symm
      rw [← Set.ncard_coe_finset S, ← hcoe]
      exact G.div_indepNum_le_hallRatio_of_subgraph H (by simpa [H] using hS)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have h2 : {r : ℝ | ∃ S : Finset V, S.Nonempty ∧
        (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun _ ⟨v, _⟩ ↦ isEmptyElim v
    rw [G.hallRatio_of_isEmpty, h2, Real.sSup_empty]

/-- Every nonempty vertex subset `S` satisfies `|S| / α(G[S]) ≤ G.hallRatio`. -/
theorem div_indepNum_induce_le_hallRatio {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty) :
    (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) ≤ G.hallRatio := by
  rw [G.hallRatio_eq_sSup_induce]; exact le_csSup (bddAbove_induce_ratios G) ⟨S, hS, rfl⟩

/-- On a nonempty finite simple graph `G`, some nonempty vertex subset `S` attains `G.hallRatio`. -/
theorem exists_induce_eq_hallRatio [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.Nonempty ∧
      (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) = G.hallRatio := by
  classical
  cases nonempty_fintype V; obtain ⟨v₀⟩ := ‹Nonempty V›
  let fam : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  let f : Finset V → ℝ := fun S ↦ (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)
  obtain ⟨S, hS_mem, hS_max⟩ := fam.exists_max_image f
    ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, by simp⟩⟩⟩
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_ne, le_antisymm (G.div_indepNum_induce_le_hallRatio hS_ne) ?_⟩
  rw [G.hallRatio_eq_sSup_induce]
  refine csSup_le ⟨f S, S, hS_ne, rfl⟩ fun _ ⟨T, hT_ne, hEq⟩ ↦
    hEq ▸ hS_max T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ne⟩)

/-- On a nonempty finite simple graph `G`, some nonempty subgraph `H` attains `G.hallRatio`. -/
theorem exists_subgraph_eq_hallRatio [Nonempty V] (G : SimpleGraph V) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) = G.hallRatio := by
  obtain ⟨S, hS_ne, hS_eq⟩ := G.exists_induce_eq_hallRatio
  let H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hcoe : H.coe.indepNum = (G.induce (S : Set V)).indepNum :=
    congrArg indepNum (G.induce_eq_coe_induce_top (S : Set V)).symm
  exact ⟨H, by simpa [H] using hS_ne, by rw [show H.verts.ncard = #S from
    Set.ncard_coe_finset S, hcoe, hS_eq]⟩

/-- The Hall ratio of any finite simple graph is nonnegative. -/
theorem hallRatio_nonneg (G : SimpleGraph V) : 0 ≤ G.hallRatio := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (G.div_indepNum_induce_le_hallRatio (S := {v₀}) ⟨v₀, by simp⟩)
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [G.hallRatio_of_isEmpty]

/-- Every finite simple graph on a nonempty vertex type has Hall ratio at least `1`. -/
theorem one_le_hallRatio [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.hallRatio := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty (({v₀} : Finset V) : Set V) := ⟨⟨v₀, by simp⟩⟩
  have hind : (G.induce (({v₀} : Finset V) : Set V)).indepNum = 1 :=
    indepNum_eq_one_of_forall_adj _ fun a b hab ↦ False.elim <| hab <| Subtype.ext <|
      (Finset.mem_singleton.mp (Finset.mem_coe.mp a.property)).trans
        (Finset.mem_singleton.mp (Finset.mem_coe.mp b.property)).symm
  simpa [hind] using G.div_indepNum_induce_le_hallRatio (S := {v₀}) ⟨v₀, by simp⟩

/-- Upper-bound criterion for `hallRatio` over nonempty induced subgraphs (`0 ≤ c`). -/
theorem hallRatio_le_of_forall_induce {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : Finset V, S.Nonempty →
      (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) ≤ c) : G.hallRatio ≤ c := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV; rw [G.hallRatio_eq_sSup_induce]
    refine csSup_le ⟨_, {v₀}, ⟨v₀, by simp⟩, rfl⟩ fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ h S hS
  · have : IsEmpty V := not_nonempty_iff.mp hV; rwa [G.hallRatio_of_isEmpty]

theorem hallRatio_le_iff_forall_subgraph [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    G.hallRatio ≤ c ↔
      ∀ H : G.Subgraph, H.verts.Nonempty →
        (H.verts.ncard : ℝ) / (H.coe.indepNum : ℝ) ≤ c := by
  refine ⟨fun hle H hH ↦ (G.div_indepNum_le_hallRatio_of_subgraph H hH).trans hle, fun h ↦ ?_⟩
  obtain ⟨H, hH, hEq⟩ := G.exists_subgraph_eq_hallRatio; exact hEq ▸ h H hH

theorem hallRatio_le_iff_forall_induce [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    G.hallRatio ≤ c ↔
      ∀ S : Finset V, S.Nonempty →
        (#S : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ) ≤ c := by
  refine ⟨fun hle S hS ↦ (G.div_indepNum_induce_le_hallRatio hS).trans hle, fun h ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := G.exists_induce_eq_hallRatio; exact hEq ▸ h S hS

/-- The edgeless graph on a nonempty finite vertex type has Hall ratio `1`. -/
theorem hallRatio_bot_of_nonempty [Nonempty V] : (⊥ : SimpleGraph V).hallRatio = 1 := by
  refine le_antisymm ?_ (⊥ : SimpleGraph V).one_le_hallRatio
  refine hallRatio_le_of_forall_induce zero_le_one fun S hS ↦ ?_
  classical
  let _ : Fintype (S : Set V) := Fintype.ofFinite _
  have hind_bot : (⊥ : SimpleGraph V).induce (S : Set V) = ⊥ := by ext; simp
  have huniv_indep : (⊥ : SimpleGraph (S : Set V)).IsIndepSet
      ((Finset.univ : Finset (S : Set V)) : Set (S : Set V)) := fun _ _ _ _ _ hadj ↦ hadj
  have hgeR : (#S : ℝ) ≤ (((⊥ : SimpleGraph V).induce (S : Set V)).indepNum : ℝ) :=
    Nat.cast_le.mpr (by rw [hind_bot]; simpa [Fintype.card_coe] using huniv_indep.card_le_indepNum)
  exact (div_le_one ((Nat.cast_pos.mpr hS.card_pos).trans_le hgeR)).mpr hgeR

/-- The clique number of a finite simple graph is bounded above by its Hall ratio. -/
theorem cliqueNum_le_hallRatio (G : SimpleGraph V) : (G.cliqueNum : ℝ) ≤ G.hallRatio := by
  by_cases hV : Nonempty V
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hS_ne : S.Nonempty :=
      Finset.card_pos.mp (hS.card_eq.symm ▸ Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hind : (G.induce (S : Set V)).indepNum = 1 :=
      indepNum_eq_one_of_forall_adj _ fun a b hab ↦
        hS.isClique a.property b.property (Subtype.coe_ne_coe.mpr hab)
    simpa [hind, hS.card_eq] using G.div_indepNum_induce_le_hallRatio hS_ne
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [G.hallRatio_of_isEmpty]

end HallRatioFinite

section HallRatioFintype
variable {V : Type*} [Fintype V]

private lemma bddAbove_zero_one_ratios (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ w : V → ℝ, (∀ v : V, w v = 0 ∨ w v = 1) ∧
      (∃ v : V, w v ≠ 0) ∧ (∑ v : V, w v) / G.weightedIndepNum w = r} :=
  ⟨G.fractionalChromaticNumber, fun _ ⟨_, hw01, _, hEq⟩ ↦
    hEq ▸ G.div_weightedIndepNum_le_fractionalChromaticNumber fun v ↦ by
      rcases hw01 v with h0 | h1 <;> linarith⟩

/-- `{0, 1}`-weight characterization of `G.hallRatio`. -/
theorem hallRatio_eq_sSup_zero_one_weight (G : SimpleGraph V) :
    G.hallRatio = sSup {r : ℝ | ∃ w : V → ℝ, (∀ v : V, w v = 0 ∨ w v = 1) ∧
      (∃ v : V, w v ≠ 0) ∧ (∑ v : V, w v) / G.weightedIndepNum w = r} := by
  rw [G.hallRatio_eq_sSup_induce]; congr 1; ext r; constructor
  · rintro ⟨S, ⟨v₀, hv₀⟩, rfl⟩; classical
    let w : V → ℝ := (S : Set V).indicator 1
    have hsum : ∑ v : V, w v = (#S : ℝ) := by
      trans ∑ v : V, if v ∈ S then (1 : ℝ) else 0
      · exact Finset.sum_congr rfl fun v _ ↦ by simp [w, Set.indicator]
      · simp
    exact ⟨w, fun v ↦ by by_cases hv : v ∈ (S : Set V) <;> simp [w, hv],
      ⟨v₀, by simp [w, hv₀]⟩, by rw [hsum, G.weightedIndepNum_ite_mem]⟩
  · rintro ⟨w, hw01, ⟨v₀, hv₀⟩, rfl⟩; classical
    let S : Finset V := Finset.univ.filter fun v ↦ w v = 1
    have hw_eq : w = (S : Set V).indicator 1 := by
      ext v
      rcases hw01 v with h0 | h1
      · simp [S, Set.indicator, h0]
      · simp [S, Set.indicator, h1]
    have hsum : ∑ v : V, w v = (#S : ℝ) := by
      rw [hw_eq]
      trans ∑ v : V, if v ∈ S then (1 : ℝ) else 0
      · exact Finset.sum_congr rfl fun v _ ↦ by simp [Set.indicator]
      · simp
    exact ⟨S, ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw01 v₀).resolve_left hv₀⟩⟩,
      by rw [hsum, hw_eq, G.weightedIndepNum_ite_mem]⟩

private lemma div_weightedIndepNum_le_hallRatio {G : SimpleGraph V} {w : V → ℝ}
    (hw01 : ∀ v : V, w v = 0 ∨ w v = 1) (hne : ∃ v : V, w v ≠ 0) :
    (∑ v : V, w v) / G.weightedIndepNum w ≤ G.hallRatio := by
  rw [G.hallRatio_eq_sSup_zero_one_weight]
  exact le_csSup (bddAbove_zero_one_ratios G) ⟨w, hw01, hne, rfl⟩

private lemma hallRatio_le_of_forall_zero_one_weight {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : V → ℝ, (∀ v : V, w v = 0 ∨ w v = 1) → (∃ v : V, w v ≠ 0) →
      (∑ v : V, w v) / G.weightedIndepNum w ≤ c) : G.hallRatio ≤ c := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV; rw [G.hallRatio_eq_sSup_zero_one_weight]; classical
    refine csSup_le ⟨_, ({v₀} : Set V).indicator 1,
      fun v ↦ by by_cases hv : v ∈ ({v₀} : Set V) <;> simp [hv], ⟨v₀, by simp⟩, rfl⟩
      fun _ ⟨w, hw01, hne, hEq⟩ ↦ hEq ▸ h w hw01 hne
  · have : IsEmpty V := not_nonempty_iff.mp hV; rwa [G.hallRatio_of_isEmpty]

/-- The Hall ratio of any finite simple graph is at most its number of vertices. -/
theorem hallRatio_le_card (G : SimpleGraph V) : G.hallRatio ≤ (Fintype.card V : ℝ) := by
  refine G.hallRatio_le_of_forall_induce (Nat.cast_nonneg _) fun S hS ↦ ?_
  have : Nonempty (S : Set V) := hS.to_subtype
  exact (div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (G.induce (S : Set V)).one_le_indepNum_of_nonempty)).trans
    (Nat.cast_le.mpr (Finset.card_le_univ S))

/-- The complete graph on a finite vertex type `V` has Hall ratio `|V|`. -/
theorem hallRatio_top : (⊤ : SimpleGraph V).hallRatio = (Fintype.card V : ℝ) := by
  by_cases hV : Nonempty V
  · refine le_antisymm (⊤ : SimpleGraph V).hallRatio_le_card ?_
    have hle := (⊤ : SimpleGraph V).div_weightedIndepNum_le_hallRatio (w := 1)
      (fun _ ↦ Or.inr rfl) ⟨Classical.arbitrary V, one_ne_zero⟩
    simpa [indepNum_eq_one_of_forall_adj (⊤ : SimpleGraph V) fun _ _ hab ↦ hab] using hle
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [(⊤ : SimpleGraph V).hallRatio_of_isEmpty]

/-- The Hall ratio of a finite simple graph is bounded above by its fractional chromatic number. -/
theorem hallRatio_le_fractionalChromaticNumber (G : SimpleGraph V) :
    G.hallRatio ≤ G.fractionalChromaticNumber :=
  G.hallRatio_le_of_forall_zero_one_weight G.fractionalChromaticNumber_nonneg fun _ hw01 _ ↦
    G.div_weightedIndepNum_le_fractionalChromaticNumber fun v ↦ by
      rcases hw01 v with h0 | h1 <;> linarith

/-- If `G` is `n`-colorable, then `G.fractionalChromaticNumber ≤ n`. -/
theorem fractionalChromaticNumber_le_natCast_of_colorable {G : SimpleGraph V} {n : ℕ}
    (h : G.Colorable n) : G.fractionalChromaticNumber ≤ (n : ℝ) := by
  obtain ⟨C⟩ := h; simpa using C.fractionalChromaticNumber_le

/-- The fractional chromatic number of a finite simple graph is at most its chromatic number. -/
theorem fractionalChromaticNumber_le_chromaticNumber (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) :=
  fractionalChromaticNumber_le_natCast_of_colorable G.colorable_chromaticNumber_of_fintype

/-- **Harmonic upper bound**: for any finite simple graph `G`, `χ_f(G) ≤ H_{|V|} ρ(G)`. -/
theorem fractionalChromaticNumber_le_harmonic_mul_hallRatio (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (harmonic (Fintype.card V) : ℝ) * G.hallRatio := by
  obtain ⟨μ, hμ, hμ_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  let n : ℕ := Fintype.card V
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Fin n ≃ V := (Tuple.sortDesc (μ ∘ e₀)).trans e₀
  have hanti : Antitone (μ ∘ σ) := Tuple.antitone_sortDesc (μ ∘ e₀)
  have hterm : ∀ k : Fin n, μ (σ k) ≤ ((k.val + 1 : ℕ) : ℝ)⁻¹ * G.hallRatio := fun k ↦ by
    let S : Finset V := (Finset.Iic k).map σ.toEmbedding
    have hS_ne : S.Nonempty := ⟨σ k, Finset.mem_map.mpr ⟨k, Finset.mem_Iic.mpr le_rfl, rfl⟩⟩
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    obtain ⟨T, hT⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
    let I : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_indep : I ∈ G.indepSets := by
      rw [mem_indepSets_iff]; intro _ hx _ hy hxy hadj
      simp only [I, Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
      exact hT.isIndepSet hx' hy' (Subtype.coe_ne_coe.mp hxy) hadj
    have hle_on_I : ∀ v ∈ I, μ (σ k) ≤ μ v := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.property)
      have hi' : σ i = u.val := hi_eq
      change μ (σ k) ≤ μ u.val; rw [← hi']; exact hanti (Finset.mem_Iic.mp hi)
    have hmul_le : ((G.induce (S : Set V)).indepNum : ℝ) * μ (σ k) ≤ 1 :=
      (by simp [I, hT.card_eq] : _ = ∑ _v ∈ I, μ (σ k)).trans_le
        ((Finset.sum_le_sum hle_on_I).trans (hμ.sum_le_one hI_indep))
    have hind_pos : (0 : ℝ) < ((G.induce (S : Set V)).indepNum : ℝ) :=
      Nat.cast_pos.mpr (G.induce (S : Set V)).one_le_indepNum_of_nonempty
    have hμ_le_inv : μ (σ k) ≤ ((G.induce (S : Set V)).indepNum : ℝ)⁻¹ := by
      rw [← one_div]; exact (le_div_iff₀' hind_pos).mpr hmul_le
    have hhall := G.div_indepNum_induce_le_hallRatio hS_ne
    rw [show #S = k.val + 1 by simp [S]] at hhall
    have hk_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
    refine hμ_le_inv.trans ?_
    rw [show ((G.induce (S : Set V)).indepNum : ℝ)⁻¹ = ((k.val + 1 : ℕ) : ℝ)⁻¹ *
      (((k.val + 1 : ℕ) : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)) by field_simp [hk_pos.ne']]
    exact mul_le_mul_of_nonneg_left hhall (inv_nonneg.mpr hk_pos.le)
  calc
    G.fractionalChromaticNumber
        = ∑ k : Fin n, μ (σ k) := hμ_sum.symm.trans (Equiv.sum_comp σ μ).symm
    _ ≤ ∑ k : Fin n, ((k.val + 1 : ℕ) : ℝ)⁻¹ * G.hallRatio := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (harmonic n : ℝ) * G.hallRatio := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) n]
          simp [harmonic]

/-- **Logarithmic upper bound**: for any finite simple graph `G` on a nonempty vertex type `V`,
`χ_f(G) ≤ (1 + log |V|) ρ(G)`. -/
theorem fractionalChromaticNumber_le_one_add_log_mul_hallRatio [Nonempty V]
    (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (1 + Real.log (Fintype.card V)) * G.hallRatio :=
  G.fractionalChromaticNumber_le_harmonic_mul_hallRatio.trans
    (mul_le_mul_of_nonneg_right (harmonic_le_one_add_log (Fintype.card V))
      (zero_le_one.trans G.one_le_hallRatio))

end HallRatioFintype

section HallRatioFunctoriality

private lemma hallRatio_le_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) : G₁.hallRatio ≤ G₂.hallRatio := by
  cases nonempty_fintype V₁; cases nonempty_fintype V₂
  refine G₁.hallRatio_le_of_forall_zero_one_weight G₂.hallRatio_nonneg fun w hw01 ⟨u, hu⟩ ↦ ?_
  let w' : V₂ → ℝ := w ∘ e.symm
  rw [← Equiv.sum_comp e.symm.toEquiv w, ← (by simpa [w'] using e.symm.weightedIndepNum_eq w :
    G₂.weightedIndepNum w' = G₁.weightedIndepNum w)]
  exact G₂.div_weightedIndepNum_le_hallRatio (fun v ↦ hw01 (e.symm v)) ⟨e u, by simpa [w']⟩

/-- Isomorphic finite simple graphs have equal Hall ratios. -/
theorem Iso.hallRatio_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) : G₁.hallRatio = G₂.hallRatio :=
  le_antisymm (hallRatio_le_of_iso e) (hallRatio_le_of_iso e.symm)

/-- **Induced subgraph monotonicity of the Hall ratio**: `(G.induce s).hallRatio ≤ G.hallRatio`. -/
theorem hallRatio_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).hallRatio ≤ G.hallRatio := by
  classical
  cases nonempty_fintype V; let _ : Fintype s := Fintype.ofFinite s
  refine (G.induce s).hallRatio_le_of_forall_zero_one_weight G.hallRatio_nonneg
    fun w hw01 ⟨u, hu⟩ ↦ ?_
  let w' : V → ℝ := fun v ↦ if hv : v ∈ s then w ⟨v, hv⟩ else 0
  have hw'01 : ∀ v : V, w' v = 0 ∨ w' v = 1 := fun v ↦ by
    dsimp [w']
    split_ifs with hv
    · exact hw01 ⟨v, hv⟩
    · exact Or.inl rfl
  rw [← (by simpa [w'] using sum_extend_zero s w Finset.univ : ∑ v : V, w' v = ∑ x : s, w x),
    ← G.weightedIndepNum_extend_zero s w]
  exact G.div_weightedIndepNum_le_hallRatio hw'01 ⟨u.val, by simpa [w', u.property] using hu⟩

/-- **Spanning subgraph monotonicity of the Hall ratio**: adding edges cannot decrease
`hallRatio`. -/
theorem hallRatio_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.hallRatio ≤ G₂.hallRatio := by
  cases nonempty_fintype V
  refine G₁.hallRatio_le_of_forall_zero_one_weight G₂.hallRatio_nonneg fun w hw01 hne ↦ ?_
  have hw_nn : ∀ v : V, 0 ≤ w v := fun v ↦ by rcases hw01 v with h0 | h1 <;> linarith
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun v _ ↦ hw_nn v)
    (G₂.weightedIndepNum_pos_of_ne_zero hw_nn hne) (weightedIndepNum_anti_graph h w)).trans
    (G₂.div_weightedIndepNum_le_hallRatio hw01 hne)

end HallRatioFunctoriality

/-! ### 4. Disjoint Sum (`SimpleGraph.sum`, `⊕g`) and Isolated-Vertex Invariance -/

section DisjointSum

private lemma fractionalChromaticNumber_le_sum_left {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    G₁.fractionalChromaticNumber ≤ (G₁ ⊕g G₂).fractionalChromaticNumber := by
  obtain ⟨μ₁, hμ₁, hsum₁⟩ := G₁.exists_isFractionalClique_eq_fractionalChromaticNumber
  let μ : U₁ ⊕ U₂ → ℝ := Sum.elim μ₁ 0
  have hμ : (G₁ ⊕g G₂).IsFractionalClique μ := by
    refine ⟨fun x ↦ by cases x with | inl u => exact hμ₁.1 u | inr _ => exact le_rfl, ?_⟩
    rw [← (G₁ ⊕g G₂).weightedIndepNum_le_iff, weightedIndepNum_sum]
    change G₁.weightedIndepNum μ₁ + G₂.weightedIndepNum 0 ≤ 1
    rw [G₂.weightedIndepNum_zero, add_zero]; exact G₁.weightedIndepNum_le_iff.mpr hμ₁.2
  rw [← (G₁ ⊕g G₂).fractionalCliqueNumber_eq_fractionalChromaticNumber, ← hsum₁]
  simpa [μ, Fintype.sum_sum_type] using le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- The fractional chromatic number of `G₁ ⊕g G₂` equals `max χ_f(G₁) χ_f(G₂)`. -/
theorem fractionalChromaticNumber_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).fractionalChromaticNumber =
      max G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber := by
  refine le_antisymm ?_ (max_le (fractionalChromaticNumber_le_sum_left G₁ G₂)
    ((Iso.sumComm (G := G₂) (H := G₁)).fractionalChromaticNumber_eq ▸
      fractionalChromaticNumber_le_sum_left G₂ G₁))
  rw [← (G₁ ⊕g G₂).fractionalCliqueNumber_eq_fractionalChromaticNumber]
  refine fractionalCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  have hwin : G₁.weightedIndepNum (μ ∘ Sum.inl) + G₂.weightedIndepNum (μ ∘ Sum.inr) ≤ 1 := by
    rw [← weightedIndepNum_sum]; exact (G₁ ⊕g G₂).weightedIndepNum_le_iff.mpr hμ.2
  have h1 := G₁.sum_le_weightedIndepNum_mul_fractionalChromaticNumber (w := μ ∘ Sum.inl)
    (fun u ↦ hμ.1 (.inl u))
  have h2 := G₂.sum_le_weightedIndepNum_mul_fractionalChromaticNumber (w := μ ∘ Sum.inr)
    (fun v ↦ hμ.1 (.inr v))
  have hm1 := mul_le_mul_of_nonneg_left
    (le_max_left G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber)
    (G₁.weightedIndepNum_nonneg (μ ∘ Sum.inl))
  have hm2 := mul_le_mul_of_nonneg_left
    (le_max_right G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber)
    (G₂.weightedIndepNum_nonneg (μ ∘ Sum.inr))
  have hmax_nn : 0 ≤ max G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber :=
    G₁.fractionalChromaticNumber_nonneg.trans (le_max_left _ _)
  simp only [Function.comp_apply] at h1 h2
  have hmul_le : (G₁.weightedIndepNum (μ ∘ Sum.inl) + G₂.weightedIndepNum (μ ∘ Sum.inr)) *
      max G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber ≤
      max G₁.fractionalChromaticNumber G₂.fractionalChromaticNumber := by
    simpa using mul_le_mul_of_nonneg_right hwin hmax_nn
  rw [Fintype.sum_sum_type]; linarith

/-- Adding isolated vertices to a nonempty finite simple graph preserves `χ_f`. -/
theorem fractionalChromaticNumber_sum_bot_of_nonempty {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] (G₁ : SimpleGraph V₁) :
    (G₁ ⊕g (⊥ : SimpleGraph V₂)).fractionalChromaticNumber = G₁.fractionalChromaticNumber := by
  rw [fractionalChromaticNumber_sum, max_eq_left_iff]
  by_cases hV₂ : Nonempty V₂
  · rw [fractionalChromaticNumber_bot_of_nonempty]; exact G₁.one_le_fractionalChromaticNumber
  · have : IsEmpty V₂ := not_nonempty_iff.mp hV₂
    rw [(⊥ : SimpleGraph V₂).fractionalChromaticNumber_of_isEmpty]
    exact G₁.fractionalChromaticNumber_nonneg

private lemma hallRatio_le_sum_left {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) :
    G₁.hallRatio ≤ (G₁ ⊕g G₂).hallRatio := by
  cases nonempty_fintype U₁; cases nonempty_fintype U₂
  refine G₁.hallRatio_le_of_forall_zero_one_weight (G₁ ⊕g G₂).hallRatio_nonneg
    fun w₁ hw01 ⟨u, hu⟩ ↦ ?_
  let w : U₁ ⊕ U₂ → ℝ := Sum.elim w₁ 0
  have hw_01 : ∀ x : U₁ ⊕ U₂, w x = 0 ∨ w x = 1 := fun x ↦ by
    cases x with | inl a => exact hw01 a | inr _ => exact Or.inl rfl
  have hwin : (G₁ ⊕g G₂).weightedIndepNum w = G₁.weightedIndepNum w₁ := by
    rw [weightedIndepNum_sum]; change G₁.weightedIndepNum w₁ + G₂.weightedIndepNum 0 = _; simp
  rw [← (by simp [w, Fintype.sum_sum_type] : ∑ x : U₁ ⊕ U₂, w x = ∑ a : U₁, w₁ a), ← hwin]
  exact (G₁ ⊕g G₂).div_weightedIndepNum_le_hallRatio hw_01 ⟨.inl u, hu⟩

private lemma sum_le_weightedIndepNum_mul_hallRatio {U : Type*} [Fintype U] (G : SimpleGraph U)
    {w : U → ℝ} (hw01 : ∀ u : U, w u = 0 ∨ w u = 1) :
    ∑ u : U, w u ≤ G.weightedIndepNum w * G.hallRatio := by
  by_cases hne : ∃ u : U, w u ≠ 0
  · have hw_nn : ∀ u : U, 0 ≤ w u := fun u ↦ by rcases hw01 u with h0 | h1 <;> linarith
    exact (div_le_iff₀' (G.weightedIndepNum_pos_of_ne_zero hw_nn hne)).mp
      (G.div_weightedIndepNum_le_hallRatio hw01 hne)
  · push Not at hne; simp only [hne, Finset.sum_const_zero]
    exact mul_nonneg (G.weightedIndepNum_nonneg w) G.hallRatio_nonneg

/-- The Hall ratio of `G₁ ⊕g G₂` equals `max G₁.hallRatio G₂.hallRatio`. -/
theorem hallRatio_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).hallRatio = max G₁.hallRatio G₂.hallRatio := by
  refine le_antisymm ?_ (max_le (hallRatio_le_sum_left G₁ G₂)
    ((Iso.sumComm (G := G₂) (H := G₁)).hallRatio_eq ▸ hallRatio_le_sum_left G₂ G₁))
  cases nonempty_fintype V₁; cases nonempty_fintype V₂
  refine (G₁ ⊕g G₂).hallRatio_le_of_forall_zero_one_weight
    (G₁.hallRatio_nonneg.trans (le_max_left _ _)) fun w hw01 hne ↦ ?_
  have hw_nn : ∀ x : V₁ ⊕ V₂, 0 ≤ w x := fun x ↦ by rcases hw01 x with h0 | h1 <;> linarith
  refine (div_le_iff₀' ((G₁ ⊕g G₂).weightedIndepNum_pos_of_ne_zero hw_nn hne)).mpr ?_
  have h1 := sum_le_weightedIndepNum_mul_hallRatio G₁ (w := w ∘ Sum.inl) (fun u ↦ hw01 (.inl u))
  have h2 := sum_le_weightedIndepNum_mul_hallRatio G₂ (w := w ∘ Sum.inr) (fun v ↦ hw01 (.inr v))
  have hm1 := mul_le_mul_of_nonneg_left (le_max_left G₁.hallRatio G₂.hallRatio)
    (G₁.weightedIndepNum_nonneg (w ∘ Sum.inl))
  have hm2 := mul_le_mul_of_nonneg_left (le_max_right G₁.hallRatio G₂.hallRatio)
    (G₂.weightedIndepNum_nonneg (w ∘ Sum.inr))
  simp only [Function.comp_apply] at h1 h2
  rw [Fintype.sum_sum_type, weightedIndepNum_sum]
  change (∑ u : V₁, w (.inl u)) + ∑ v : V₂, w (.inr v) ≤ _; linarith

/-- Adding isolated vertices to a nonempty finite simple graph preserves its Hall ratio. -/
theorem hallRatio_sum_bot_of_nonempty {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₁]
    (G₁ : SimpleGraph V₁) :
    (G₁ ⊕g (⊥ : SimpleGraph V₂)).hallRatio = G₁.hallRatio := by
  rw [hallRatio_sum, max_eq_left_iff]
  by_cases hV₂ : Nonempty V₂
  · rw [hallRatio_bot_of_nonempty]; exact G₁.one_le_hallRatio
  · have : IsEmpty V₂ := not_nonempty_iff.mp hV₂
    rw [(⊥ : SimpleGraph V₂).hallRatio_of_isEmpty]; exact G₁.hallRatio_nonneg

end DisjointSum

/-! ### 5. Subgraph Degree Weights and Touched Edges -/

section SubgraphDegWeight

/-- The degree weight `d_H(v)` of a vertex `v : V` in a subgraph `H` of `G`: the cardinality of
`H.neighborSet v` as a real number. -/
noncomputable def Subgraph.degWeight {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (v : V) :
    ℝ :=
  ((H.neighborSet v).ncard : ℝ)

theorem Subgraph.degWeight_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (v : V) :
    H.degWeight v = ((H.neighborSet v).ncard : ℝ) :=
  rfl

/-- Subgraph degree weights are nonnegative at every vertex. -/
theorem Subgraph.degWeight_nonneg {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (v : V) :
    0 ≤ H.degWeight v :=
  Nat.cast_nonneg _

/-- When `H.neighborSet v` carries a `Fintype` instance, `H.degWeight v = (H.degree v : ℝ)`. -/
theorem Subgraph.degWeight_eq_degree {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (v : V)
    [Fintype (H.neighborSet v)] : H.degWeight v = (H.degree v : ℝ) := by
  rw [Subgraph.degWeight_def, Set.ncard_eq_toFinset_card', H.finset_card_neighborSet_eq_degree]

/-- Any vertex outside `H.verts` has degree weight `0` in `H`. -/
theorem Subgraph.degWeight_of_notMem_verts {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    {v : V} (hv : v ∉ H.verts) : H.degWeight v = 0 := by
  have hempty : H.neighborSet v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hadj ↦ hv (H.edge_vert hadj)
  simp [Subgraph.degWeight_def, hempty]

/-- **Edge-touching identity**: for any independent set `I` of `G`, `∑ v ∈ I, H.degWeight v` equals
the number of edges of `H` incident to at least one vertex of `I`. -/
theorem Subgraph.sum_degWeight_eq_ncard_touched_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∑ v ∈ I, H.degWeight v = ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ) := by
  classical
  let hfin : ∀ v : V, {e ∈ H.edgeSet | v ∈ e}.Finite := fun v ↦ Set.toFinite _
  let E : V → Finset (Sym2 V) := fun v ↦ (hfin v).toFinset
  have hcard_E : ∀ v : V, (#(E v) : ℝ) = H.degWeight v := fun v ↦ by
    rw [Subgraph.degWeight_def, ← Set.ncard_coe_finset, (hfin v).coe_toFinset]; congr 1; symm
    refine Set.ncard_congr (fun w _ ↦ s(v, w))
      (fun w hw ↦ ⟨Subgraph.mem_edgeSet.mpr hw, Sym2.mem_mk_left v w⟩)
      (fun w₁ w₂ _ _ hEq ↦ by rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) ?_
    rintro e ⟨he, hve⟩; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, Subgraph.mem_edgeSet.mp he, rfl⟩
    · exact ⟨a, (Subgraph.mem_edgeSet.mp he).symm, Sym2.eq_swap⟩
  have hdisj : (I : Set V).PairwiseDisjoint E := fun u hu v hv huv ↦
    Finset.disjoint_left.mpr fun e heu hev ↦ by
      have heu' := (hfin u).mem_toFinset.mp heu
      have hev' := (hfin v).mem_toFinset.mp hev
      induction e using Sym2.ind with | _ a b =>
      have hadjH : H.Adj a b := Subgraph.mem_edgeSet.mp heu'.1
      rcases Sym2.mem_iff.mp heu'.2 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hev'.2 with rfl | rfl
      · exact huv rfl
      · exact hI hu hv huv (H.adj_sub hadjH)
      · exact hI hu hv huv (H.adj_sub hadjH.symm)
      · exact huv rfl
  have hbiUnion : (I.biUnion E : Set (Sym2 V)) = {e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e} := by
    ext e; simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, E,
      (hfin _).coe_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, he, hve⟩ ↦ ⟨he, v, hv, hve⟩, fun ⟨he, v, hv, hve⟩ ↦ ⟨v, hv, he, hve⟩⟩
  rw [Finset.sum_congr rfl fun v _ ↦ (hcard_E v).symm,
    show (∑ v ∈ I, (#(E v) : ℝ)) = (#(I.biUnion E) : ℝ) from
      mod_cast (Finset.card_biUnion hdisj).symm, ← hbiUnion, Set.ncard_coe_finset]

section FiniteSubgraphDegWeight
variable {V : Type*} [Fintype V]

/-- **Handshaking identity for subgraph degree weights**: `∑ v, H.degWeight v = 2 * |E(H)|`. -/
theorem Subgraph.sum_degWeight_eq_two_mul_ncard_edgeSet {G : SimpleGraph V} (H : G.Subgraph) :
    ∑ v : V, H.degWeight v = 2 * (H.edgeSet.ncard : ℝ) := by
  classical
  simp_rw [show ∀ v : V, H.degWeight v = (H.spanningCoe.degree v : ℝ) from fun v ↦ by
    rw [H.degWeight_eq_degree v, ← H.degree_spanningCoe v]]
  rw [show (∑ v : V, (H.spanningCoe.degree v : ℝ)) = 2 * (#H.spanningCoe.edgeFinset : ℝ) from
    mod_cast H.spanningCoe.sum_degrees_eq_twice_card_edges,
    ← Set.ncard_coe_finset, coe_edgeFinset, H.edgeSet_spanningCoe]

theorem Subgraph.le_weightedIndepNum_degWeight_iff_exists_indepSet_touched
    {G : SimpleGraph V} (H : G.Subgraph) {c : ℝ} :
    c ≤ G.weightedIndepNum H.degWeight ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        c ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ) := by
  refine ⟨fun hc ↦ ?_, fun ⟨I, hI, hc⟩ ↦
    (hc.trans_eq (H.sum_degWeight_eq_ncard_touched_edges hI).symm).trans
      (G.sum_le_weightedIndepNum (mem_indepSets_iff.mpr hI))⟩
  obtain ⟨I, hI, hEq⟩ := G.exists_mem_indepSets_sum_eq_weightedIndepNum H.degWeight
  have hInd : G.IsIndepSet (I : Set V) := mem_indepSets_iff.mp hI
  exact ⟨I, hInd, hc.trans_eq (hEq.symm.trans (H.sum_degWeight_eq_ncard_touched_edges hInd))⟩

/-- Ambient-versus-intrinsic weighted independence inequality for subgraph degree weights:
`G.weightedIndepNum H.degWeight ≤ H.coe.weightedIndepNum (fun u ↦ H.degWeight u.1)`. -/
theorem Subgraph.weightedIndepNum_degWeight_le_coe {G : SimpleGraph V} (H : G.Subgraph)
    [Fintype H.verts] :
    G.weightedIndepNum H.degWeight ≤ H.coe.weightedIndepNum (fun u ↦ H.degWeight u.val) := by
  classical
  have hw_eq : H.degWeight = fun v ↦ if hv : v ∈ H.verts then H.degWeight v else 0 := by
    ext v; split_ifs with hv
    · rfl
    · exact H.degWeight_of_notMem_verts hv
  conv_lhs => rw [hw_eq]
  rw [G.weightedIndepNum_extend_zero H.verts (fun u ↦ H.degWeight u.val)]
  exact weightedIndepNum_anti_graph (G₁ := H.coe) (G₂ := G.induce H.verts)
    (fun _ _ hadj ↦ H.adj_sub hadj) _

/-- Equivalence between the nonempty-subgraph degree-weight ratio bound `≤ c` and the edge-touching
lower bound `(2 / c) * |E(H)| ≤ G.weightedIndepNum H.degWeight` for `0 < c`. -/
theorem forall_subgraph_degWeight_div_le_iff_mul_ncard_edgeSet {G : SimpleGraph V} {c : ℝ}
    (hc : 0 < c) :
    (∀ H : G.Subgraph, H.verts.Nonempty →
      (∑ v : V, H.degWeight v) / G.weightedIndepNum H.degWeight ≤ c) ↔
    (∀ H : G.Subgraph, (2 / c) * (H.edgeSet.ncard : ℝ) ≤ G.weightedIndepNum H.degWeight) := by
  refine ⟨fun h H ↦ ?_, fun h H _ ↦ ?_⟩
  · by_cases he : H.edgeSet.Nonempty
    · obtain ⟨e, heH⟩ := he; induction e using Sym2.ind with | _ a b =>
      have hncard_pos : 0 < H.edgeSet.ncard :=
        (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr ⟨s(a, b), heH⟩
      have hsum_pos : 0 < ∑ v : V, H.degWeight v := by
        rw [H.sum_degWeight_eq_two_mul_ncard_edgeSet]; positivity
      have hwin_pos : 0 < G.weightedIndepNum H.degWeight :=
        G.weightedIndepNum_pos_of_ne_zero H.degWeight_nonneg
          (by by_contra! h0; simp [h0] at hsum_pos)
      have hdiv := h H ⟨a, H.edge_vert (Subgraph.mem_edgeSet.mp heH)⟩
      rw [H.sum_degWeight_eq_two_mul_ncard_edgeSet, div_le_iff₀' hwin_pos] at hdiv
      rw [div_mul_eq_mul_div, div_le_iff₀' hc]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp he, Set.ncard_empty, Nat.cast_zero, mul_zero]
      exact G.weightedIndepNum_nonneg H.degWeight
  · by_cases he : H.edgeSet.Nonempty
    · have hncard_pos : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr he
      have hlhs_pos : 0 < (2 / c) * (H.edgeSet.ncard : ℝ) := by positivity
      have hH := h H; rw [div_mul_eq_mul_div, div_le_iff₀' hc] at hH
      rw [H.sum_degWeight_eq_two_mul_ncard_edgeSet, div_le_iff₀' (hlhs_pos.trans_le (h H))]
      linarith
    · rw [H.sum_degWeight_eq_two_mul_ncard_edgeSet, Set.not_nonempty_iff_eq_empty.mp he,
        Set.ncard_empty, Nat.cast_zero, mul_zero, zero_div]; exact hc.le

end FiniteSubgraphDegWeight

private lemma degWeight_comp_of_neighborSet {U₁ U₂ : Type*} {K₁ : SimpleGraph U₁}
    {K₂ : SimpleGraph U₂} {f : U₁ → U₂} (hf : Function.Injective f) (H₁ : K₁.Subgraph)
    (H₂ : K₂.Subgraph) (hnb : ∀ u : U₁, H₂.neighborSet (f u) = f '' H₁.neighborSet u) :
    H₂.degWeight ∘ f = H₁.degWeight := by
  ext u; rw [Function.comp_apply, Subgraph.degWeight_def, Subgraph.degWeight_def, hnb u,
    Set.ncard_image_of_injective _ hf]

private lemma forall_subgraph_degWeight_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {c : ℝ}
    (h₂ : ∀ H : G₂.Subgraph, H.verts.Nonempty →
      (∑ v : V₂, H.degWeight v) / G₂.weightedIndepNum H.degWeight ≤ c) :
    ∀ H : G₁.Subgraph, H.verts.Nonempty →
      (∑ u : V₁, H.degWeight u) / G₁.weightedIndepNum H.degWeight ≤ c := by
  intro H hH; let H' : G₂.Subgraph := H.map e.toHom
  have hdeg := (degWeight_comp_of_neighborSet (f := e) e.injective H H' fun u ↦ by
    ext v; simp only [H', Subgraph.mem_neighborSet, Subgraph.map_adj, Relation.Map, Set.mem_image]
    exact ⟨fun ⟨a, b, hab, hau, hbv⟩ ↦ ⟨b, (e.injective hau) ▸ hab, hbv⟩,
      fun ⟨w, hw, hwv⟩ ↦ ⟨u, w, hw, rfl, hwv⟩⟩).symm
  rw [show ∑ u : V₁, H.degWeight u = ∑ v : V₂, H'.degWeight v from
      hdeg ▸ Equiv.sum_comp e.toEquiv H'.degWeight,
    show G₁.weightedIndepNum H.degWeight = G₂.weightedIndepNum H'.degWeight from
      hdeg ▸ e.weightedIndepNum_eq H'.degWeight]
  exact h₂ H' (hH.image e)

/-- Graph isomorphisms preserve the subgraph degree-weight ratio bound across nonempty subgraphs. -/
theorem Iso.forall_subgraph_degWeight_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (c : ℝ) :
    (∀ H : G₁.Subgraph, H.verts.Nonempty →
      (∑ u : V₁, H.degWeight u) / G₁.weightedIndepNum H.degWeight ≤ c) ↔
    (∀ H : G₂.Subgraph, H.verts.Nonempty →
      (∑ v : V₂, H.degWeight v) / G₂.weightedIndepNum H.degWeight ≤ c) :=
  ⟨forall_subgraph_degWeight_of_iso e.symm, forall_subgraph_degWeight_of_iso e⟩

private lemma degWeight_sum_bot_comap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} (H : (G₁ ⊕g (⊥ : SimpleGraph V₂)).Subgraph) :
    (∑ x : V₁ ⊕ V₂, H.degWeight x =
      ∑ u : V₁, (H.comap Embedding.sumInl.toHom).degWeight u) ∧
    ((G₁ ⊕g (⊥ : SimpleGraph V₂)).weightedIndepNum H.degWeight =
      G₁.weightedIndepNum (H.comap Embedding.sumInl.toHom).degWeight) := by
  let H₁ : G₁.Subgraph := H.comap Embedding.sumInl.toHom
  have hdeg_inl : H.degWeight ∘ Sum.inl = H₁.degWeight :=
    degWeight_comp_of_neighborSet (f := Sum.inl) Sum.inl_injective H₁ H fun u ↦ by
      ext x; cases x with
      | inl u' =>
        change H.Adj (.inl u) (.inl u') ↔ ∃ w ∈ H₁.neighborSet u, Sum.inl w = Sum.inl u'
        simp only [H₁, Subgraph.mem_neighborSet, Subgraph.comap_adj, Sum.inl.injEq, exists_eq_right]
        exact ⟨fun hadj ↦ ⟨sum_adj_inl.mp (H.adj_sub hadj), hadj⟩, fun h ↦ h.2⟩
      | inr v =>
        simp only [Subgraph.mem_neighborSet, Set.mem_image, reduceCtorEq, and_false,
          exists_false, iff_false]
        exact fun hadj ↦ not_adj_sum_inl_inr u v (H.adj_sub hadj)
  have hdeg_inr : H.degWeight ∘ Sum.inr = 0 := by
    ext v; rw [Function.comp_apply, Pi.zero_apply, Subgraph.degWeight_def]
    have hempty : H.neighborSet (.inr v) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hadj ↦ by
      cases x with
      | inl u => exact not_adj_sum_inl_inr u v (H.adj_sub hadj).symm
      | inr _ => exact sum_adj_inr.mp (H.adj_sub hadj)
    simp [hempty]
  refine ⟨?_, by rw [weightedIndepNum_sum, hdeg_inl, hdeg_inr, weightedIndepNum_zero, add_zero]⟩
  rw [Fintype.sum_sum_type]
  have hs1 : (∑ u : V₁, H.degWeight (.inl u)) = ∑ u : V₁, H₁.degWeight u :=
    Finset.sum_congr rfl fun u _ ↦ congrFun hdeg_inl u
  have hs2 : (∑ v : V₂, H.degWeight (.inr v)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ congrFun hdeg_inr v
  linarith

/-- Invariance of the subgraph degree-weight ratio bound (`0 < c`) under adjoining an edgeless
graph `⊥ : SimpleGraph V₂`. -/
theorem forall_subgraph_degWeight_sum_bot {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) {c : ℝ} (hc : 0 < c) :
    (∀ H : (G₁ ⊕g (⊥ : SimpleGraph V₂)).Subgraph, H.verts.Nonempty →
      (∑ x : V₁ ⊕ V₂, H.degWeight x) /
        (G₁ ⊕g (⊥ : SimpleGraph V₂)).weightedIndepNum H.degWeight ≤ c) ↔
    (∀ H : G₁.Subgraph, H.verts.Nonempty →
      (∑ u : V₁, H.degWeight u) / G₁.weightedIndepNum H.degWeight ≤ c) := by
  refine ⟨fun h H₁ hH₁ ↦ ?_, fun h₁ H _ ↦ ?_⟩
  · let H : (G₁ ⊕g (⊥ : SimpleGraph V₂)).Subgraph := H₁.map Embedding.sumInl.toHom
    have hcomap : H.comap Embedding.sumInl.toHom = H₁ := by
      ext u v; · simp [H]
      · change (G₁ ⊕g (⊥ : SimpleGraph V₂)).Adj (.inl u) (.inl v) ∧
            Relation.Map H₁.Adj Sum.inl Sum.inl (.inl u) (.inl v) ↔ H₁.Adj u v
        exact ⟨fun ⟨_, a, b, hab, hau, hbv⟩ ↦
          (Sum.inl_injective hau) ▸ (Sum.inl_injective hbv) ▸ hab,
          fun hab ↦ ⟨sum_adj_inl.mpr (H₁.adj_sub hab), u, v, hab, rfl, rfl⟩⟩
    obtain ⟨hsum, hwin⟩ := degWeight_sum_bot_comap H
    rw [hcomap] at hsum hwin; simpa [hsum, hwin] using h H (hH₁.image Sum.inl)
  · obtain ⟨hsum, hwin⟩ := degWeight_sum_bot_comap H; rw [hsum, hwin]
    let H₁ : G₁.Subgraph := H.comap Embedding.sumInl.toHom
    by_cases hH₁_ne : H₁.verts.Nonempty
    · exact h₁ H₁ hH₁_ne
    · rw [Finset.sum_eq_zero fun u _ ↦
          H₁.degWeight_of_notMem_verts fun hu ↦ hH₁_ne ⟨u, hu⟩, zero_div]; exact hc.le

end SubgraphDegWeight

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma indepNum_cycleGraph_five_eq : (cycleGraph 5).indepNum = 2 := by
  have hle2 : ∀ S : Finset (Fin 5), (∀ a ∈ S, ∀ b ∈ S, ¬ (cycleGraph 5).Adj a b) → #S ≤ 2 := by
    decide
  obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
  have hupper : (cycleGraph 5).indepNum ≤ 2 :=
    hS.card_eq ▸ hle2 S fun a ha b hb hadj ↦ hS.isIndepSet ha hb hadj.ne hadj
  have hpair : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
    fun a ha b hb _ hadj ↦ (by decide : ∀ x y : Fin 5, (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) →
      ¬ (cycleGraph 5).Adj x y) a b (by simpa using ha) (by simpa using hb) hadj
  have hlower : 2 ≤ (cycleGraph 5).indepNum := by simpa using hpair.card_le_indepNum
  omega

private lemma cliqueNum_cycleGraph_five_eq : (cycleGraph 5).cliqueNum = 2 := by
  have hle2 : ∀ S : Finset (Fin 5),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (cycleGraph 5).Adj a b) → #S ≤ 2 := by decide
  obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
  have hupper : (cycleGraph 5).cliqueNum ≤ 2 :=
    hS.card_eq ▸ hle2 S fun a ha b hb hab ↦ hS.isClique ha hb hab
  have hpair : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) :=
    fun a ha b hb hab ↦ (by decide : ∀ x y : Fin 5, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → x ≠ y →
      (cycleGraph 5).Adj x y) a b (by simpa using ha) (by simpa using hb) hab
  have hlower : 2 ≤ (cycleGraph 5).cliqueNum := by simpa using hpair.card_le_cliqueNum
  omega

/-- Nontrivial witness: the 5-cycle `cycleGraph 5` has Hall ratio `5 / 2`. -/
theorem hallRatio_cycleGraph_five : (cycleGraph 5).hallRatio = 5 / 2 := by
  refine le_antisymm ((cycleGraph 5).hallRatio_le_fractionalChromaticNumber.trans_eq
    fractionalChromaticNumber_cycleGraph_five) ?_
  have hle := (cycleGraph 5).div_weightedIndepNum_le_hallRatio (w := 1)
    (fun _ ↦ Or.inr rfl) ⟨0, one_ne_zero⟩
  rw [weightedIndepNum_one, indepNum_cycleGraph_five_eq] at hle
  norm_num at hle; exact hle

/-- Strict separation `ω(C_5) < ρ(C_5)` on the 5-cycle. -/
theorem cliqueNum_lt_hallRatio_cycleGraph_five :
    ((cycleGraph 5).cliqueNum : ℝ) < (cycleGraph 5).hallRatio := by
  rw [cliqueNum_cycleGraph_five_eq, hallRatio_cycleGraph_five]; norm_num

/-- Strict separation `χ_f(C_5) < χ(C_5)` on the 5-cycle. -/
theorem fractionalChromaticNumber_lt_chromaticNumber_cycleGraph_five :
    (cycleGraph 5).fractionalChromaticNumber < ((cycleGraph 5).chromaticNumber.toNat : ℝ) := by
  have hcol : (cycleGraph 5).Colorable ((cycleGraph 5).chromaticNumber.toNat) :=
    (cycleGraph 5).colorable_chromaticNumber_of_fintype
  have hnot2 : ¬ (cycleGraph 5).Colorable 2 := fun h2 ↦ by
    have hle := fractionalChromaticNumber_le_natCast_of_colorable h2
    rw [fractionalChromaticNumber_cycleGraph_five] at hle; norm_num at hle
  have h3le : 3 ≤ (cycleGraph 5).chromaticNumber.toNat := by
    by_contra hlt; exact hnot2 (hcol.mono (by omega))
  rw [fractionalChromaticNumber_cycleGraph_five]
  linarith [show (3 : ℝ) ≤ ((cycleGraph 5).chromaticNumber.toNat : ℝ) from Nat.cast_le.mpr h3le]

/-- Nontrivial sharpness witness for `Subgraph.weightedIndepNum_degWeight_le_coe`: in the complete
graph `⊤ : SimpleGraph (Fin 4)`, the spanning two-edge matching `H` with edges `{0, 1}` and
`{2, 3}` satisfies `α(K_4, d_H) = 1 < 2 ≤ α(H, d_H)`. -/
theorem exists_strict_lt_weightedIndepNum_degWeight_coe :
    ∃ (H : (⊤ : SimpleGraph (Fin 4)).Subgraph) (_ : Fintype H.verts),
      (⊤ : SimpleGraph (Fin 4)).weightedIndepNum H.degWeight <
        H.coe.weightedIndepNum (fun u ↦ H.degWeight u.val) := by
  let H : (⊤ : SimpleGraph (Fin 4)).Subgraph :=
    { verts := Set.univ, Adj := fun a b ↦ s(a, b) = s(0, 1) ∨ s(a, b) = s(2, 3),
      adj_sub := by decide, edge_vert := fun _ ↦ Set.mem_univ _,
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  refine ⟨H, inferInstance, ?_⟩
  have hdeg_one : H.degWeight = 1 := by
    ext v; rw [Pi.one_apply, Subgraph.degWeight_def]
    have hcard : ∀ u : Fin 4, ∃ w : Fin 4, H.neighborSet u = {w} := fun u ↦ by
      fin_cases u
      · exact ⟨1, by ext w; fin_cases w <;> decide⟩
      · exact ⟨0, by ext w; fin_cases w <;> decide⟩
      · exact ⟨3, by ext w; fin_cases w <;> decide⟩
      · exact ⟨2, by ext w; fin_cases w <;> decide⟩
    obtain ⟨w, hw⟩ := hcard v; simp [hw]
  have hamb : (⊤ : SimpleGraph (Fin 4)).weightedIndepNum H.degWeight = 1 := by
    rw [hdeg_one, weightedIndepNum_one]
    simp [indepNum_eq_one_of_forall_adj (⊤ : SimpleGraph (Fin 4)) fun _ _ h ↦ h]
  let u₀ : H.verts := ⟨0, Set.mem_univ _⟩
  let u₂ : H.verts := ⟨2, Set.mem_univ _⟩
  have hJ : ({u₀, u₂} : Finset H.verts) ∈ H.coe.indepSets := by
    rw [mem_indepSets_iff]; intro x hx y hy hxy hadj
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hxy rfl
    · rw [Finset.mem_singleton.mp hy'] at hadj
      exact (by decide : ¬ (s((0 : Fin 4), 2) = s(0, 1) ∨ s((0 : Fin 4), 2) = s(2, 3))) hadj
    · rw [Finset.mem_singleton.mp hx'] at hadj
      exact (by decide : ¬ (s((2 : Fin 4), 0) = s(0, 1) ∨ s((2 : Fin 4), 0) = s(2, 3))) hadj
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy; exact hxy rfl
  have hsumJ : ∑ u ∈ ({u₀, u₂} : Finset H.verts), H.degWeight u.val = 2 := by
    rw [Finset.sum_pair (by decide : u₀ ≠ u₂), hdeg_one]; norm_num
  linarith [hsumJ ▸ H.coe.sum_le_weightedIndepNum (w := fun u ↦ H.degWeight u.val) hJ]

end Witnesses

end SimpleGraph
