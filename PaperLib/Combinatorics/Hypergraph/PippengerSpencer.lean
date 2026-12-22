/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.PippengerSpencerNibble

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# The Pippenger–Spencer Hypergraph Chromatic Index Theorem

This module proves the Pippenger–Spencer asymptotic edge-coloring theorem (1989) for uniform
hypergraphs of small pair codegree by combining the multi-round Rödl nibble matching bounds from
`PippengerSpencerNibble` with McDiarmid's bounded-differences inequality, the symmetric Lovász Local
Lemma, greedy residual coloring, and `Fin Δ × ZMod q` slope-cloning regularization:

1. **Residual hypergraphs and multi-matching color bounds**:
   `residualHypergraph H R` and `chromaticIndex_le_add_residualHypergraph`.
2. **Single Pippenger–Spencer macro-stage (`exists_pippengerSpencer_stage`)**:
   sampling `m = ⌊β D⌋₊` independent copies of the `T`-round Rödl nibble produces `m` matchings
   whose uncovered residual hypergraph `H'` concentrates around degree `D exp (-β)` at every vertex
   simultaneously (via 1-Lipschitz McDiarmid concentration across the `m` nibble blocks and the
   symmetric Lovász Local Lemma across `(vertBall H)^[2 T + 5] {v}`).
3. **Iterated macro-stages and `ZMod q` regularization (`pippengerSpencer_chromaticIndex_le`)**:
   iterating `S` macro-stages followed by `listChromaticIndex_le_greedy` colors `Δ`-regular
   `k`-uniform hypergraphs with at most `(1 + ε) Δ` colors, and `Fin Δ × ZMod q` slope-cloning
   embeds arbitrary bounded-degree `k`-uniform (`k ≥ 3`) hypergraphs into `Δ`-regular ones while
   preserving pair codegree bounds `≤ max B 1`.

## Main definitions

* `PaperLib.Combinatorics.Hypergraph.residualHypergraph`: `k`-uniform subhypergraph of `H` obtained
  by removing a hyperedge set `R`.

## Main results

* `PaperLib.Combinatorics.Hypergraph.chromaticIndex_le_add_residualHypergraph`: covering hyperedges
  by `m` matchings bounds `H.chromaticIndex` by `m` plus the residual chromatic index.
* `PaperLib.Combinatorics.Hypergraph.exists_pippengerSpencer_stage`: single semi-random nibble
  macro-stage reducing nearly-regular degrees by `exp (-β)` using `⌊β D⌋₊` matchings.
* `PaperLib.Combinatorics.Hypergraph.pippengerSpencer_regular_chromaticIndex_le`: Pippenger–Spencer
  theorem for strictly `Δ`-regular `k`-uniform hypergraphs (`k ≥ 2`).
* `PaperLib.Combinatorics.Hypergraph.pippengerSpencer_chromaticIndex_le`: general Pippenger–Spencer
  asymptotic chromatic index theorem for bounded-degree `k`-uniform hypergraphs (`k ≥ 3`).

## References

* N. Pippenger and J. Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*,
  J. Combin. Theory Ser. A **51** (1989), 24–42.
* J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A **73** (1996), 1–59.
* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).

## Tags

hypergraph, chromatic index, edge coloring, Pippenger–Spencer theorem, Rödl nibble,
Lovász Local Lemma, bounded differences
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped ENNReal

namespace PaperLib.Combinatorics.Hypergraph

/-! ### 1. Residual Hypergraphs and Multi-Matching Coloring Reduction -/

section ResidualHypergraph

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Subhypergraph of `H` obtained by deleting all hyperedges in `R`. -/
@[expose]
def residualHypergraph (H : UniformHypergraph k V) (R : Finset (Finset V)) :
    UniformHypergraph k V where
  edges := H.edges \ R
  edge_card e he := H.edge_card e (Finset.sdiff_subset he)

/-- Deleting no hyperedges leaves `H` unchanged. -/
@[simp]
theorem residualHypergraph_empty_right (H : UniformHypergraph k V) :
    residualHypergraph H ∅ = H := by
  ext e
  simp [residualHypergraph]

/-- Deleting any set from `empty k V` yields `empty k V`. -/
@[simp]
theorem residualHypergraph_empty_left (R : Finset (Finset V)) :
    residualHypergraph (empty k V) R = empty k V := by
  ext e
  simp [residualHypergraph]

/-- Every hyperedge of `residualHypergraph H R` belongs to `H.edges`. -/
theorem residualHypergraph_edges_subset (H : UniformHypergraph k V) (R : Finset (Finset V)) :
    (residualHypergraph H R).edges ⊆ H.edges :=
  Finset.sdiff_subset

/-- If `M : Fin m → Finset (Finset V)` is a family of `m` matchings, then `H.chromaticIndex` is at
most `m` plus the chromatic index of `residualHypergraph H (Finset.univ.biUnion M)`. -/
theorem chromaticIndex_le_add_residualHypergraph (H : UniformHypergraph k V) {m : ℕ}
    (M : Fin m → Finset (Finset V))
    (hM : ∀ i : Fin m, (M i : Set (Finset V)).PairwiseDisjoint id) :
    H.chromaticIndex ≤ m + (residualHypergraph H (Finset.univ.biUnion M)).chromaticIndex := by
  classical
  let H' := residualHypergraph H (Finset.univ.biUnion M)
  obtain ⟨c', hc'_lt, hc'_prop⟩ := H'.isEdgeColorable_chromaticIndex
  refine chromaticIndex_le_iff.mpr ⟨fun e ↦ if h : ∃ i : Fin m, e ∈ M i then
      (Classical.choose h).val else m + c' e, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne hnd ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact (Classical.choose h).isLt.trans_le (Nat.le_add_right m _)
    · push Not at h
      have he' : e ∈ H'.edges :=
        Finset.mem_sdiff.mpr ⟨he, by simp [Finset.mem_biUnion, h]⟩
      exact Nat.add_lt_add_left (hc'_lt e he') m
  · intro hEq
    dsimp only at hEq
    by_cases h1 : ∃ i : Fin m, e₁ ∈ M i <;> by_cases h2 : ∃ i : Fin m, e₂ ∈ M i <;>
      simp only [h1, h2, ↓reduceDIte] at hEq
    · have hi_eq : Classical.choose h1 = Classical.choose h2 := Fin.ext hEq
      have hm1 : e₁ ∈ M (Classical.choose h1) := Classical.choose_spec h1
      have hm2 : e₂ ∈ M (Classical.choose h1) := hi_eq ▸ Classical.choose_spec h2
      exact hnd (hM (Classical.choose h1) hm1 hm2 hne)
    · have _hlt : (Classical.choose h1).val < m := (Classical.choose h1).isLt
      omega
    · have _hlt : (Classical.choose h2).val < m := (Classical.choose h2).isLt
      omega
    · push Not at h1 h2
      have he₁' : e₁ ∈ H'.edges := Finset.mem_sdiff.mpr ⟨he₁, by simp [Finset.mem_biUnion, h1]⟩
      have he₂' : e₂ ∈ H'.edges := Finset.mem_sdiff.mpr ⟨he₂, by simp [Finset.mem_biUnion, h2]⟩
      exact hc'_prop he₁' he₂' hne hnd (Nat.add_left_cancel hEq)

end ResidualHypergraph

/-! ### 2. Single Pippenger–Spencer Macro-Stage via McDiarmid and Lovász Local Lemma -/

section MacroStage

private lemma sum_pi_fin_prod {α : Type*} [Fintype α] (g : α → ℝ) :
    ∀ m : ℕ, (∑ w : Fin m → α, ∏ i : Fin m, g (w i)) = (∑ x : α, g x) ^ m
  | 0 => by
      have hu : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun f ↦ funext fun x ↦ x.elim0⟩
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
        pow_zero]
  | m + 1 => by
      let eqv : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
        { toFun := fun w ↦ (w 0, fun j ↦ w j.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun w ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ (x : α) (w' : Fin m → α),
          (∏ i : Fin (m + 1), g (eqv.symm (x, w') i)) = g x * ∏ j : Fin m, g (w' j) := by
        intro x w'
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_pi_fin_prod g m, pow_succ']

private lemma integral_fintype_prob {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    ∫ w, f w ∂P = ∑ w : Ω, P.real ({w} : Set Ω) * f w := by
  have : DiscreteMeasurableSpace Ω := ⟨fun s ↦ s.to_countable.measurableSet⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private lemma not_disjoint_vertBall_comm {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {W U : Finset V}
    (hnd : ¬ Disjoint W (vertBall H U)) : ¬ Disjoint (vertBall H W) U := by
  obtain ⟨x, hxW, hxB⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨u, huU, hux⟩ := Finset.not_disjoint_iff.mp (mem_vertBall_symm_iff.mp hxB)
  have hsub : vertBall H {x} ⊆ vertBall H W :=
    Finset.union_subset_union (Finset.singleton_subset_iff.mpr hxW)
      (edgeVerts_mono (setIncEdges_mono (Finset.singleton_subset_iff.mpr hxW)))
  exact Finset.not_disjoint_iff.mpr ⟨u, hsub hux, huU⟩

private lemma mem_iterate_vertBall_of_not_disjoint {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) :
    ∀ (n : ℕ) {W : Finset V} {u : V},
      ¬ Disjoint W ((vertBall H)^[n] {u}) → u ∈ (vertBall H)^[n] W
  | 0, W, u, hnd => by
      obtain ⟨x, hxW, hxu⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_singleton.mp hxu ▸ hxW
  | n + 1, W, u, hnd => by
      rw [Function.iterate_succ_apply'] at hnd
      rw [Function.iterate_succ_apply]
      exact mem_iterate_vertBall_of_not_disjoint H n (not_disjoint_vertBall_comm hnd)

private lemma card_iterate_vertBall_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph k V} {Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    (hdeg : H.maxDegree ≤ Δ) (v : V) :
    ∀ r : ℕ, #((vertBall H)^[r] ({v} : Finset V)) ≤ (2 * k * Δ) ^ r
  | 0 => by simp
  | r + 1 => by
      rw [Function.iterate_succ_apply', pow_succ]
      exact (card_vertBall_le hk hΔ hdeg _).trans
        (Nat.mul_le_mul_right (2 * k * Δ) (card_iterate_vertBall_le hk hΔ hdeg v r))

private def remUncoveredInc {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (T m : ℕ) (v : V)
    (w : Fin m → (Fin T × ↥H.edges → Bool)) : Finset (Finset V) :=
  (H.incEdges v).filter fun e ↦ ∀ i : Fin m, e ∉ rodlNibbleMatching H T (w i)

private def remDegObs {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (T m : ℕ) (v : V)
    (w : Fin m → (Fin T × ↥H.edges → Bool)) : ℝ :=
  (#(remUncoveredInc H T m v w) : ℝ)

private lemma hasBoundedDifferences_remDegObs {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (T m : ℕ) (v : V) :
    HasBoundedDifferences (remDegObs H T m v) (fun _ : Fin m ↦ (1 : ℝ)) := by
  have hstep : ∀ (i₀ : Fin m) (x y : Fin m → (Fin T × ↥H.edges → Bool)),
      (∀ j, j ≠ i₀ → x j = y j) →
        #(remUncoveredInc H T m v x) ≤ #(remUncoveredInc H T m v y) + 1 := by
    intro i₀ x y hxy
    have hsdiff : #(remUncoveredInc H T m v x \ remUncoveredInc H T m v y) ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      rcases Finset.mem_sdiff.mp he₁ with ⟨hx₁, hy₁⟩
      rcases Finset.mem_sdiff.mp he₂ with ⟨hx₂, hy₂⟩
      simp only [remUncoveredInc, Finset.mem_filter] at hx₁ hy₁ hx₂ hy₂
      have hex₁ : ∃ j : Fin m, e₁ ∈ rodlNibbleMatching H T (y j) := by
        by_contra hnone
        push Not at hnone
        exact hy₁ ⟨hx₁.1, hnone⟩
      have hex₂ : ∃ j : Fin m, e₂ ∈ rodlNibbleMatching H T (y j) := by
        by_contra hnone
        push Not at hnone
        exact hy₂ ⟨hx₂.1, hnone⟩
      rcases hex₁ with ⟨j₁, hj₁⟩
      rcases hex₂ with ⟨j₂, hj₂⟩
      have hj₁_eq : j₁ = i₀ := by
        by_contra hne
        exact hx₁.2 j₁ ((hxy j₁ hne).symm ▸ hj₁)
      have hj₂_eq : j₂ = i₀ := by
        by_contra hne
        exact hx₂.2 j₂ ((hxy j₂ hne).symm ▸ hj₂)
      subst hj₁_eq
      have hm₂ : e₂ ∈ rodlNibbleMatching H T (y j₁) := hj₂_eq ▸ hj₂
      by_contra hne_e
      have hdisj := pairwiseDisjoint_rodlNibbleMatching H T (y j₁) hj₁ hm₂ hne_e
      exact Finset.disjoint_left.mp hdisj (mem_incEdges_iff.mp hx₁.1).2
        (mem_incEdges_iff.mp hx₂.1).2
    have hsub : remUncoveredInc H T m v x ⊆
        remUncoveredInc H T m v y ∪ (remUncoveredInc H T m v x \ remUncoveredInc H T m v y) :=
      fun e he ↦ by
        by_cases hey : e ∈ remUncoveredInc H T m v y
        · exact Finset.mem_union_left _ hey
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hey⟩)
    calc #(remUncoveredInc H T m v x)
        ≤ #(remUncoveredInc H T m v y ∪
            (remUncoveredInc H T m v x \ remUncoveredInc H T m v y)) := Finset.card_le_card hsub
      _ ≤ #(remUncoveredInc H T m v y) +
            #(remUncoveredInc H T m v x \ remUncoveredInc H T m v y) := Finset.card_union_le _ _
      _ ≤ #(remUncoveredInc H T m v y) + 1 := Nat.add_le_add_left hsdiff _
  refine hasBoundedDifferences_iff.mpr fun i₀ x x' hxx' ↦ ?_
  have h1 : (remDegObs H T m v x : ℝ) ≤ remDegObs H T m v x' + 1 := by
    dsimp only [remDegObs]
    exact_mod_cast hstep i₀ x x' hxx'
  have h2 : (remDegObs H T m v x' : ℝ) ≤ remDegObs H T m v x + 1 := by
    dsimp only [remDegObs]
    exact_mod_cast hstep i₀ x' x (fun j hj ↦ (hxx' j hj).symm)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integral_remDegObs_eq {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (T m : ℕ) (q_seq : ℕ → ℝ) (v : V) :
    ∫ w, remDegObs H T m v w ∂(Measure.pi fun _ : Fin m ↦ rodlNibbleMeasure H T q_seq) =
      ∑ e ∈ H.incEdges v,
        (1 - (rodlNibbleMeasure H T q_seq).real {σ | e ∈ rodlNibbleMatching H T σ}) ^ m := by
  let μ₀ := rodlNibbleMeasure H T q_seq
  let P_block := Measure.pi fun _ : Fin m ↦ μ₀
  rw [integral_fintype_prob P_block]
  have hpt : ∀ w : Fin m → (Fin T × ↥H.edges → Bool),
      remDegObs H T m v w =
        ∑ e ∈ H.incEdges v, ∏ i : Fin m, nibbleInd (e ∉ rodlNibbleMatching H T (w i)) := by
    intro w
    dsimp only [remDegObs, remUncoveredInc]
    rw [card_filter_eq_sum_nibbleInd]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hall : ∀ i : Fin m, e ∉ rodlNibbleMatching H T (w i)
    · rw [nibbleInd_pos hall]
      exact (Finset.prod_eq_one fun i _ ↦ nibbleInd_pos (hall i)).symm
    · rw [nibbleInd_neg hall]
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (nibbleInd_neg (not_not.mpr hi₀))).symm
  have hsing : ∀ w : Fin m → (Fin T × ↥H.edges → Bool),
      P_block.real ({w} : Set _) = ∏ i : Fin m, μ₀.real ({w i} : Set _) := fun w ↦ by
    have hs : ({w} : Set (Fin m → (Fin T × ↥H.edges → Bool))) =
        {w' | ∀ i ∈ (Finset.univ : Finset (Fin m)), w' i ∈ ({w i} : Set _)} := by
      ext w'
      simp [funext_iff]
    rw [hs, measureReal_pi_biInter_eval _ _ _ (fun i _ ↦ measurableSet_singleton (w i))]
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hterm : ∀ w : Fin m → (Fin T × ↥H.edges → Bool),
      P_block.real ({w} : Set _) * (∏ i : Fin m, nibbleInd (e ∉ rodlNibbleMatching H T (w i))) =
        ∏ i : Fin m, (μ₀.real ({w i} : Set _) * nibbleInd (e ∉ rodlNibbleMatching H T (w i))) :=
    fun w ↦ by rw [hsing w, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [sum_pi_fin_prod (fun σ ↦ μ₀.real ({σ} : Set _) * nibbleInd (e ∉ rodlNibbleMatching H T σ)) m]
  congr 1
  have huniv : ∑ σ : Fin T × ↥H.edges → Bool, μ₀.real ({σ} : Set _) = 1 := by
    have hu := measureReal_fintype_eq_sum μ₀ Set.univ
    simp only [Set.mem_univ, nibbleInd_pos, mul_one] at hu
    rw [measureReal_def, measure_univ, ENNReal.toReal_one] at hu
    exact hu.symm
  have hev : μ₀.real {σ | e ∈ rodlNibbleMatching H T σ} =
      ∑ σ : Fin T × ↥H.edges → Bool,
        μ₀.real ({σ} : Set _) * nibbleInd (e ∈ rodlNibbleMatching H T σ) :=
    measureReal_fintype_eq_sum μ₀ {σ | e ∈ rodlNibbleMatching H T σ}
  have hadd : (∑ σ : Fin T × ↥H.edges → Bool,
        μ₀.real ({σ} : Set _) * nibbleInd (e ∈ rodlNibbleMatching H T σ)) +
      (∑ σ : Fin T × ↥H.edges → Bool,
        μ₀.real ({σ} : Set _) * nibbleInd (e ∉ rodlNibbleMatching H T σ)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hpt1 : ∀ σ : Fin T × ↥H.edges → Bool,
        μ₀.real ({σ} : Set _) * nibbleInd (e ∈ rodlNibbleMatching H T σ) +
          μ₀.real ({σ} : Set _) * nibbleInd (e ∉ rodlNibbleMatching H T σ) =
        μ₀.real ({σ} : Set _) := fun σ ↦ by
      rw [← mul_add, nibbleInd_add_not, mul_one]
    simp_rw [hpt1]
    exact huniv
  linarith only [hev, hadd]

/-- **Single Pippenger–Spencer Macro-Stage**: for every uniformity `k ≥ 2`, block size parameter
`β ∈ (0, 1 / 8]`, and target regularity tolerance `δ_next ∈ (0, 1 / 2]`, there exist `D₀ ≥ 4` and
`δ ∈ (0, δ_next]` such that every `(1 ± δ) D`-nearly-regular `k`-uniform hypergraph `H` (`D ≥ D₀`)
with distinct-vertex pair codegrees at most `δ D` contains a residual subhypergraph `H'` whose
vertex degrees lie in `[(1 - δ_next) D exp(-β), (1 + δ_next) D exp(-β)]` and which satisfies
`H.chromaticIndex ≤ ⌊β * D⌋₊ + H'.chromaticIndex`. -/
theorem exists_pippengerSpencer_stage (k : ℕ) (hk : 2 ≤ k)
    {β δ_next : ℝ} (hβ0 : 0 < β) (hβ_le : β ≤ 1 / 8)
    (hδn0 : 0 < δ_next) (hδn_le : δ_next ≤ 1 / 2) :
    ∃ (D₀ δ : ℝ), 4 ≤ D₀ ∧ 0 < δ ∧ δ ≤ δ_next ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {D : ℝ},
        D₀ ≤ D →
        (∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) →
        ∃ H' : UniformHypergraph k V,
          H'.edges ⊆ H.edges ∧
          (∀ v : V,
            (1 - δ_next) * (D * Real.exp (-β)) ≤ (H'.degree v : ℝ) ∧
            (H'.degree v : ℝ) ≤ (1 + δ_next) * (D * Real.exp (-β))) ∧
          H.chromaticIndex ≤ ⌊β * D⌋₊ + H'.chromaticIndex := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = min (1 / 4) (δ_next / 16) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα_eq]; exact lt_min (by norm_num) (by positivity)
  have hα_qtr : α ≤ 1 / 4 := hα_eq ▸ min_le_left _ _
  have hα_δn : α ≤ δ_next / 16 := hα_eq ▸ min_le_right _ _
  have hα1 : α < 1 := hα_qtr.trans_lt (by norm_num)
  obtain ⟨T, D_nib, δ_nib, _hT1, hDnib4, hδnib0, _hδnib1, hNibble⟩ :=
    exists_rodlNibble_edge_prob_bounds k hk α hα0 hα1
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = min δ_nib (δ_next / 8) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_eq]; exact lt_min hδnib0 (by positivity)
  have hδ_nib : δ ≤ δ_nib := hδ_eq ▸ min_le_left _ _
  have hδ_8 : δ ≤ δ_next / 8 := hδ_eq ▸ min_le_right _ _
  have hδ_le_next : δ ≤ δ_next := hδ_8.trans (by linarith)
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = 2 * T + 5 := ⟨_, rfl⟩
  obtain ⟨C_lll, hC_eq⟩ : ∃ C_lll : ℝ,
      C_lll = 4 * Real.exp 1 * (8 * (k : ℝ)) ^ R * (((R + 1 : ℕ) : ℝ) / δ_next ^ 2) ^ (R + 1) :=
    ⟨_, rfl⟩
  have _hC_pos : 0 < C_lll := by rw [hC_eq]; positivity
  obtain ⟨D₀, hD₀_eq⟩ : ∃ D₀ : ℝ,
      D₀ = max D_nib (max (2 / β) (max (128 / δ_next) C_lll)) := ⟨_, rfl⟩
  have hD₀_4 : 4 ≤ D₀ := hDnib4.trans (hD₀_eq ▸ le_max_left _ _)
  refine ⟨D₀, δ, hD₀_4, hδ0, hδ_le_next, fun {V} _ _ H {D} hD_ge hdeg hcod ↦ ?_⟩
  by_cases hV_empty : IsEmpty V
  · refine ⟨H, Finset.Subset.rfl, fun v ↦ (hV_empty.false v).elim, Nat.le_add_left _ _⟩
  rw [not_isEmpty_iff] at hV_empty
  have : Nonempty V := hV_empty
  have hD_nib : D_nib ≤ D := (hD₀_eq ▸ le_max_left _ _).trans hD_ge
  have hD4 : 4 ≤ D := hDnib4.trans hD_nib
  have hD_pos : 0 < D := by linarith
  have h2β : 2 / β ≤ D :=
    (hD₀_eq ▸ (le_max_left _ _).trans (le_max_right _ _)).trans hD_ge
  have h128 : 128 / δ_next ≤ D :=
    (hD₀_eq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hD_ge
  have hC_le_D : C_lll ≤ D :=
    (hD₀_eq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hD_ge
  have hdeg_nib : ∀ v : V, (1 - δ_nib) * D ≤ (H.degree v : ℝ) ∧
      (H.degree v : ℝ) ≤ (1 + δ_nib) * D := fun v ↦
    ⟨by nlinarith only [(hdeg v).1, hδ_nib, hD_pos],
      by nlinarith only [(hdeg v).2, hδ_nib, hD_pos]⟩
  have hcod_nib : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ_nib * D := fun u v huv ↦
    (hcod u v huv).trans (mul_le_mul_of_nonneg_right hδ_nib hD_pos.le)
  obtain ⟨q_seq, _hq_bounds, hEdgeProb⟩ := hNibble H hD_nib hdeg_nib hcod_nib
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = ⌊β * D⌋₊ := ⟨_, rfl⟩
  have hβD_ge2 : 2 ≤ β * D := by
    have := (div_le_iff₀ hβ0).mp h2β
    linarith
  have hm_pos : 1 ≤ m := by
    rw [hm_eq]
    exact (show 1 ≤ 2 by omega).trans
      ((Nat.le_floor_iff (by positivity)).mpr (by simpa using hβD_ge2))
  have hm_le : (m : ℝ) ≤ β * D := hm_eq ▸ Nat.floor_le (by positivity)
  have hm_gt : β * D - 1 ≤ (m : ℝ) := hm_eq ▸ (Nat.sub_one_lt_floor (β * D)).le
  let SingleΩ := Fin T × ↥H.edges → Bool
  let BlockΩ := Fin m → SingleΩ
  let FineCoord := Fin m × (Fin T × ↥H.edges)
  let FineΩ := FineCoord → Bool
  let μ₀ : Measure SingleΩ := rodlNibbleMeasure H T q_seq
  let P_block : Measure BlockΩ := Measure.pi fun _ : Fin m ↦ μ₀
  let P_fine : Measure FineΩ :=
    Measure.pi fun c : FineCoord ↦ (rodlNibbleCoinPMF (q_seq c.2.1.val)).toMeasure
  let uncurryEquiv : BlockΩ ≃ FineΩ :=
    { toFun := fun w c ↦ w c.1 c.2
      invFun := fun ω i p ↦ ω (i, p)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmeas_bridge : ∀ E : Set BlockΩ,
      P_fine.real {ω : FineΩ | uncurryEquiv.symm ω ∈ E} = P_block.real E := fun E ↦ by
    rw [measureReal_fintype_eq_sum P_fine, measureReal_fintype_eq_sum P_block,
      ← uncurryEquiv.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    have hs_fine : ({uncurryEquiv w} : Set FineΩ) =
        {ω' | ∀ c ∈ (Finset.univ : Finset FineCoord),
          ω' c ∈ ({uncurryEquiv w c} : Set Bool)} :=
      Set.ext fun ω' ↦
        ⟨fun h c _ ↦ congrFun h c, fun h ↦ funext fun c ↦ h c (Finset.mem_univ c)⟩
    have hs_block : ({w} : Set BlockΩ) =
        {w' | ∀ i ∈ (Finset.univ : Finset (Fin m)), w' i ∈ ({w i} : Set SingleΩ)} :=
      Set.ext fun w' ↦
        ⟨fun h i _ ↦ congrFun h i, fun h ↦ funext fun i ↦ h i (Finset.mem_univ i)⟩
    rw [hs_fine, measureReal_pi_biInter_eval _ _ _ (fun c _ ↦ measurableSet_singleton _),
      hs_block, measureReal_pi_biInter_eval _ _ _ (fun i _ ↦ measurableSet_singleton _),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hs_single : ({w i} : Set SingleΩ) =
        {σ' | ∀ p ∈ (Finset.univ : Finset (Fin T × ↥H.edges)),
          σ' p ∈ ({w i p} : Set Bool)} :=
      Set.ext fun σ' ↦
        ⟨fun h p _ ↦ congrFun h p, fun h ↦ funext fun p ↦ h p (Finset.mem_univ p)⟩
    rw [show μ₀ = rodlNibbleMeasure H T q_seq from rfl, rodlNibbleMeasure_def, hs_single,
      measureReal_pi_biInter_eval _ _ _ (fun p _ ↦ measurableSet_singleton _)]
    rfl
  have hmean_approx : ∀ v : V,
      |∫ w, remDegObs H T m v w ∂P_block - D * Real.exp (-β)| ≤
        (δ_next / 2) * (D * Real.exp (-β)) := fun v ↦ by
    rw [integral_remDegObs_eq H T m q_seq v, abs_le]
    have hinv128 : 1 / D ≤ δ_next / 128 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num)]
      have := (div_le_iff₀ hδn0).mp h128
      linarith
    have hβa : β * α ≤ δ_next / 128 := by nlinarith only [hβ_le, hα0, hα_δn]
    obtain ⟨u_err, hu_eq⟩ : ∃ u_err : ℝ, u_err = β * α + 1 / D := ⟨_, rfl⟩
    have hu0 : 0 ≤ u_err := by rw [hu_eq]; positivity
    have hu_64 : u_err ≤ δ_next / 64 := by rw [hu_eq]; linarith
    have hu_half : u_err ≤ 1 / 2 := hu_64.trans (by linarith)
    have hedge_bounds : ∀ e ∈ H.incEdges v,
        Real.exp (-β) * (1 - δ_next / 64) ≤
          (1 - μ₀.real {σ | e ∈ rodlNibbleMatching H T σ}) ^ m ∧
        (1 - μ₀.real {σ | e ∈ rodlNibbleMatching H T σ}) ^ m ≤
          Real.exp (-β) * (1 + δ_next / 32) := fun e he_inc ↦ by
      have he : e ∈ H.edges := (mem_incEdges_iff.mp he_inc).1
      obtain ⟨hp_lo, hp_hi⟩ := hEdgeProb e he
      let p_e := μ₀.real {σ | e ∈ rodlNibbleMatching H T σ}
      have hp0 : 0 ≤ p_e := div_nonneg (by linarith) hD_pos.le |>.trans hp_lo
      have hp_2D : p_e ≤ 2 / D := hp_hi.trans (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
      have hp_half : p_e ≤ 1 / 2 := hp_2D.trans ((div_le_iff₀ hD_pos).mpr (by linarith))
      obtain ⟨hpow_lo, hpow_hi⟩ := one_sub_pow_bounds hp_half m
      refine ⟨?_, ?_⟩
      · have hmp_hi : (m : ℝ) * p_e ≤ β + β * α := by
          calc (m : ℝ) * p_e ≤ (β * D) * ((1 + α) / D) :=
                mul_le_mul hm_le hp_hi hp0 (by positivity)
            _ = β + β * α := by field_simp [hD_pos.ne']
        have h2pmp : 2 * p_e * ((m : ℝ) * p_e) ≤ 1 / D := by
          have hmp_2β : (m : ℝ) * p_e ≤ 2 * β := by nlinarith only [hmp_hi, hβ0, hα1]
          calc 2 * p_e * ((m : ℝ) * p_e)
              ≤ (2 * (2 / D)) * (2 * β) :=
                mul_le_mul (by linarith) hmp_2β (by positivity) (by positivity)
            _ = (8 * β) * (1 / D) := by ring
            _ ≤ 1 * (1 / D) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 1 / D := one_mul _
        calc Real.exp (-β) * (1 - δ_next / 64)
            ≤ Real.exp (-β) * (1 - u_err) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
          _ ≤ Real.exp (-β) * Real.exp (-u_err) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u_err)])
                (Real.exp_nonneg _)
          _ = Real.exp (-β + (-u_err)) := (Real.exp_add _ _).symm
          _ ≤ (1 - p_e) ^ m := (Real.exp_le_exp.mpr (by rw [hu_eq]; linarith)).trans hpow_lo
      · have hmp_lo : β - u_err ≤ (m : ℝ) * p_e := by
          have h1 : (β * D - 1) * ((1 - α) / D) ≤ (m : ℝ) * p_e :=
            mul_le_mul hm_gt hp_lo (div_nonneg (by linarith) hD_pos.le) (by linarith)
          have h2 : (β * D - 1) * ((1 - α) / D) = β - β * α - (1 - α) / D := by
            field_simp [hD_pos.ne']
          have h3 : (1 - α) / D ≤ 1 / D := div_le_div_of_nonneg_right (by linarith) hD_pos.le
          rw [hu_eq]
          linarith
        calc (1 - p_e) ^ m
            ≤ Real.exp (-β + u_err) :=
              hpow_hi.trans (Real.exp_le_exp.mpr (by linarith))
          _ = Real.exp (-β) * Real.exp u_err := Real.exp_add _ _
          _ ≤ Real.exp (-β) * (1 + 2 * u_err) :=
              mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hu0 hu_half) (Real.exp_nonneg _)
          _ ≤ Real.exp (-β) * (1 + δ_next / 32) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    refine ⟨?_, ?_⟩
    · have hsum_lo : (#(H.incEdges v) : ℝ) * (Real.exp (-β) * (1 - δ_next / 64)) ≤
          ∑ e ∈ H.incEdges v, (1 - μ₀.real {σ | e ∈ rodlNibbleMatching H T σ}) ^ m := by
        simpa using Finset.sum_le_sum fun e he ↦ (hedge_bounds e he).1
      rw [← degree_def] at hsum_lo
      have hdeg_lo : (1 - δ_next / 8) * D ≤ (H.degree v : ℝ) := by
        nlinarith only [(hdeg v).1, hδ_8, hD_pos]
      have hprod : (1 - δ_next / 2) * (D * Real.exp (-β)) ≤
          ((1 - δ_next / 8) * D) * (Real.exp (-β) * (1 - δ_next / 64)) := by
        have h1 : 1 - δ_next / 2 ≤ (1 - δ_next / 8) * (1 - δ_next / 64) := by
          nlinarith only [hδn0]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
      have hstep := mul_le_mul_of_nonneg_right hdeg_lo
        (show 0 ≤ Real.exp (-β) * (1 - δ_next / 64) by
          exact mul_nonneg (Real.exp_nonneg _) (by linarith))
      linarith
    · have hsum_hi : ∑ e ∈ H.incEdges v, (1 - μ₀.real {σ | e ∈ rodlNibbleMatching H T σ}) ^ m ≤
          (#(H.incEdges v) : ℝ) * (Real.exp (-β) * (1 + δ_next / 32)) := by
        simpa using Finset.sum_le_sum fun e he ↦ (hedge_bounds e he).2
      rw [← degree_def] at hsum_hi
      have hdeg_hi : (H.degree v : ℝ) ≤ (1 + δ_next / 8) * D := by
        nlinarith only [(hdeg v).2, hδ_8, hD_pos]
      have hprod : ((1 + δ_next / 8) * D) * (Real.exp (-β) * (1 + δ_next / 32)) ≤
          (1 + δ_next / 2) * (D * Real.exp (-β)) := by
        have h1 : (1 + δ_next / 8) * (1 + δ_next / 32) ≤ 1 + δ_next / 2 := by
          nlinarith only [hδn0, hδn_le]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq' (by ring)
      have hstep := mul_le_mul_of_nonneg_right hdeg_hi
        (show 0 ≤ Real.exp (-β) * (1 + δ_next / 32) by positivity)
      linarith
  let BadBlock : V → Set BlockΩ := fun v ↦
    {w | (δ_next / 2) * (D * Real.exp (-β)) ≤
      |remDegObs H T m v w - ∫ w', remDegObs H T m v w' ∂P_block|}
  let BadFine : V → Set FineΩ := fun v ↦ {ω | uncurryEquiv.symm ω ∈ BadBlock v}
  have hprob_bad : ∀ v : V, P_fine.real (BadFine v) ≤ 2 * Real.exp (-δ_next ^ 2 * D) := fun v ↦ by
    rw [hmeas_bridge (BadBlock v)]
    have : DiscreteMeasurableSpace BlockΩ := ⟨fun s ↦ s.to_countable.measurableSet⟩
    have hmcd := (hasBoundedDifferences_remDegObs H T m v).measureReal_abs_sub_integral_ge_le
      (fun _ : Fin m ↦ μ₀) Measurable.of_discrete
      (ε := (δ_next / 2) * (D * Real.exp (-β))) (by positivity)
    refine hmcd.trans ?_
    have hsum_c : (∑ _i : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
    rw [hsum_c]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hexp_half : 1 / 2 ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
    have hε_lo : (δ_next / 4) * D ≤ (δ_next / 2) * (D * Real.exp (-β)) := by
      have := mul_le_mul_of_nonneg_left hexp_half (show 0 ≤ (δ_next / 2) * D by positivity)
      linarith
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hdiv : δ_next ^ 2 * D ≤
        2 * ((δ_next / 2) * (D * Real.exp (-β))) ^ 2 / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos_r]
      have hsq : ((δ_next / 4) * D) ^ 2 ≤ ((δ_next / 2) * (D * Real.exp (-β))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_lo 2
      have hm_βD : δ_next ^ 2 * D * (m : ℝ) ≤ δ_next ^ 2 * D * (β * D) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      have h8β : δ_next ^ 2 * D * (β * D) ≤ 2 * ((δ_next / 4) * D) ^ 2 := by
        have : 8 * β ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ δ_next ^ 2 * D ^ 2 / 8 by positivity)
        linarith
      linarith
    linarith [show -2 * ((δ_next / 2) * (D * Real.exp (-β))) ^ 2 / (m : ℝ) =
      -(2 * ((δ_next / 2) * (D * Real.exp (-β))) ^ 2 / (m : ℝ)) by ring]
  let S_supp : V → Finset FineCoord := fun v ↦
    Finset.univ.filter fun c : FineCoord ↦ ¬ Disjoint c.2.2.val ((vertBall H)^[T + 2] {v})
  have hBadFine_supp : ∀ v : V, ∀ ⦃ω₁ ω₂ : FineΩ⦄,
      (∀ c ∈ S_supp v, ω₁ c = ω₂ c) → (ω₁ ∈ BadFine v ↔ ω₂ ∈ BadFine v) := by
    intro v ω₁ ω₂ hEq
    suffices hobs : remDegObs H T m v (uncurryEquiv.symm ω₁) =
        remDegObs H T m v (uncurryEquiv.symm ω₂) by
      change (δ_next / 2) * (D * Real.exp (-β)) ≤
          |remDegObs H T m v (uncurryEquiv.symm ω₁) - ∫ w', remDegObs H T m v w' ∂P_block| ↔
        (δ_next / 2) * (D * Real.exp (-β)) ≤
          |remDegObs H T m v (uncurryEquiv.symm ω₂) - ∫ w', remDegObs H T m v w' ∂P_block|
      rw [hobs]
    dsimp only [remDegObs, remUncoveredInc]
    congr 2
    refine Finset.filter_congr fun e he_inc ↦ ?_
    obtain ⟨heH, hve⟩ := mem_incEdges_iff.mp he_inc
    have he_sub : e ⊆ vertBall H {v} :=
      subset_vertBall_of_not_disjoint heH
        (Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_singleton_self v, hve⟩)
    have hball_sub : (vertBall H)^[T + 1] e ⊆ (vertBall H)^[T + 2] {v} := by
      have hmono : ∀ (n : ℕ) {U₁ U₂ : Finset V}, U₁ ⊆ U₂ →
          (vertBall H)^[n] U₁ ⊆ (vertBall H)^[n] U₂ := by
        intro n U₁ U₂ h
        induction n generalizing U₁ U₂ with
        | zero => exact h
        | succ _n ih =>
          exact ih (Finset.union_subset_union h (edgeVerts_mono (setIncEdges_mono h)))
      simpa only [Function.iterate_succ_apply] using hmono (T + 1) he_sub
    refine forall_congr' fun i ↦ not_congr <|
      rodlNibbleMatching_mem_congr_of_vertBall hk1 heH fun r f hnd ↦ hEq (i, r, f) ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hd ↦ hnd (Disjoint.mono_right hball_sub hd)⟩
  let Dep : Digraph V := ⟨fun u v ↦ u ≠ v ∧ ¬ Disjoint (S_supp u) (S_supp v)⟩
  have hDep : IsEventDependencyDigraph Dep BadFine P_fine :=
    isEventDependencyDigraph_pi_of_finset_support _ S_supp hBadFine_supp
      fun i j hne hnd ↦ ⟨hne.symm, hnd⟩
  let Δ_ub : ℕ := 2 * ⌈D⌉₊
  have hΔ_pos : 1 ≤ Δ_ub := by
    dsimp only [Δ_ub]
    have : 1 ≤ ⌈D⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hD_pos).ne'
    omega
  have hmaxDeg : H.maxDegree ≤ Δ_ub := by
    refine H.maxDegree_le_of_forall_degree_le fun v ↦ ?_
    have h1 : (H.degree v : ℝ) ≤ (Δ_ub : ℝ) := by
      dsimp only [Δ_ub]
      push_cast
      have hceil : D ≤ (⌈D⌉₊ : ℝ) := Nat.le_ceil D
      have hδ1 : δ ≤ 1 := hδ_le_next.trans (by linarith)
      nlinarith only [(hdeg v).2, hceil, hδ1, hD_pos]
    exact_mod_cast h1
  let d_lll : ℕ := (2 * k * Δ_ub) ^ R
  have hDep_deg : ∀ v ∈ (Finset.univ : Finset V),
      #(Dep.outNeighborFinsetIn Finset.univ v) ≤ d_lll := fun v _ ↦ by
    have hsub : Dep.outNeighborFinsetIn Finset.univ v ⊆ (vertBall H)^[R] {v} := fun u hu ↦ by
      obtain ⟨_, _, _, hnd⟩ := Digraph.mem_outNeighborFinsetIn.mp hu
      obtain ⟨c, hc_v, hc_u⟩ := Finset.not_disjoint_iff.mp hnd
      have hnd_v : ¬ Disjoint ((vertBall H)^[T + 2] {v}) c.2.2.val :=
        fun hd ↦ (Finset.mem_filter.mp hc_v).2 hd.symm
      have hc_sub : c.2.2.val ⊆ (vertBall H)^[T + 3] {v} := by
        rw [show T + 3 = (T + 2) + 1 by omega, Function.iterate_succ_apply']
        exact subset_vertBall_of_not_disjoint c.2.2.property hnd_v
      have hnd_balls : ¬ Disjoint ((vertBall H)^[T + 3] {v}) ((vertBall H)^[T + 2] {u}) := by
        obtain ⟨z, hzc, hzu⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc_u).2
        exact Finset.not_disjoint_iff.mpr ⟨z, hc_sub hzc, hzu⟩
      have hu_mem := mem_iterate_vertBall_of_not_disjoint H (T + 2) hnd_balls
      rwa [← Function.iterate_add_apply, show (T + 2) + (T + 3) = R by omega] at hu_mem
    exact (Finset.card_le_card hsub).trans (card_iterate_vertBall_le hk1 hΔ_pos hmaxDeg v R)
  have hcrit : Real.exp 1 * (2 * Real.exp (-δ_next ^ 2 * D)) * (d_lll + 1 : ℝ) ≤ 1 := by
    have hΔ_le_4D : (Δ_ub : ℝ) ≤ 4 * D := by
      dsimp only [Δ_ub]
      push_cast
      have hlt : (⌈D⌉₊ : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hD_pos.le).le
      linarith
    have hd_le : (d_lll : ℝ) + 1 ≤ 2 * (8 * (k : ℝ)) ^ R * D ^ R := by
      have hbase : (2 * k * Δ_ub : ℝ) ≤ 8 * (k : ℝ) * D := by
        calc (2 * k * Δ_ub : ℝ) = 2 * (k : ℝ) * (Δ_ub : ℝ) := by ring
          _ ≤ 2 * (k : ℝ) * (4 * D) := mul_le_mul_of_nonneg_left hΔ_le_4D (by positivity)
          _ = 8 * (k : ℝ) * D := by ring
      have hd1 : (d_lll : ℝ) ≤ (8 * (k : ℝ)) ^ R * D ^ R := by
        dsimp only [d_lll]
        rw [Nat.cast_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbase) R
      have hone : (1 : ℝ) ≤ (8 * (k : ℝ)) ^ R * D ^ R := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith only [hk2, hD4]
      linarith
    have hexp_poly : D ^ R * Real.exp (-δ_next ^ 2 * D) ≤
        (((R + 1 : ℕ) : ℝ) / δ_next ^ 2) ^ (R + 1) / D := by
      let y : ℝ := δ_next ^ 2 * D / ((R + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by positivity
      have hy_pow : y ^ (R + 1) ≤ Real.exp (δ_next ^ 2 * D) := by
        calc y ^ (R + 1) ≤ (1 + y) ^ (R + 1) := pow_le_pow_left₀ hy0 (by linarith) (R + 1)
          _ ≤ (Real.exp y) ^ (R + 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) (R + 1)
          _ = Real.exp (((R + 1 : ℕ) : ℝ) * y) := (Real.exp_natCast_mul (R + 1) y).symm
          _ = Real.exp (δ_next ^ 2 * D) := by
              congr 1
              dsimp only [y]
              field_simp [show ((R + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hmul_le : Real.exp (-δ_next ^ 2 * D) * y ^ (R + 1) ≤ 1 := by
        calc Real.exp (-δ_next ^ 2 * D) * y ^ (R + 1)
            ≤ Real.exp (-δ_next ^ 2 * D) * Real.exp (δ_next ^ 2 * D) :=
              mul_le_mul_of_nonneg_left hy_pow (Real.exp_nonneg _)
          _ = 1 := by
              rw [← Real.exp_add, show -δ_next ^ 2 * D + δ_next ^ 2 * D = 0 by ring, Real.exp_zero]
      have hy_pos : 0 < (δ_next ^ 2 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) := by positivity
      rw [le_div_iff₀ hD_pos]
      have hid : (D ^ R * Real.exp (-δ_next ^ 2 * D) * D) *
          (δ_next ^ 2 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) =
          Real.exp (-δ_next ^ 2 * D) * y ^ (R + 1) := by
        rw [show y = D * (δ_next ^ 2 / ((R + 1 : ℕ) : ℝ)) by dsimp only [y]; ring, mul_pow]
        ring
      have hprod1 : (D ^ R * Real.exp (-δ_next ^ 2 * D) * D) *
          (δ_next ^ 2 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) ≤
          (((R + 1 : ℕ) : ℝ) / δ_next ^ 2) ^ (R + 1) *
            (δ_next ^ 2 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) := by
        rw [hid, ← mul_pow, div_mul_div_cancel₀ (by positivity),
          div_self (by positivity), one_pow]
        exact hmul_le
      exact le_of_mul_le_mul_right hprod1 hy_pos
    calc Real.exp 1 * (2 * Real.exp (-δ_next ^ 2 * D)) * (d_lll + 1 : ℝ)
        ≤ Real.exp 1 * (2 * Real.exp (-δ_next ^ 2 * D)) *
            (2 * (8 * (k : ℝ)) ^ R * D ^ R) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = 4 * Real.exp 1 * (8 * (k : ℝ)) ^ R * (D ^ R * Real.exp (-δ_next ^ 2 * D)) := by ring
      _ ≤ 4 * Real.exp 1 * (8 * (k : ℝ)) ^ R *
            ((((R + 1 : ℕ) : ℝ) / δ_next ^ 2) ^ (R + 1) / D) :=
          mul_le_mul_of_nonneg_left hexp_poly (by positivity)
      _ = C_lll / D := by rw [hC_eq]; ring
      _ ≤ 1 := (div_le_one hD_pos).mpr hC_le_D
  obtain ⟨ω₀, hω₀⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hDep
    (J := Finset.univ) (fun v _ ↦ hprob_bad v) hDep_deg hcrit
  let w₀ : BlockΩ := uncurryEquiv.symm ω₀
  let M : Fin m → Finset (Finset V) := fun i ↦ rodlNibbleMatching H T (w₀ i)
  let H' : UniformHypergraph k V := residualHypergraph H (Finset.univ.biUnion M)
  refine ⟨H', residualHypergraph_edges_subset H _, fun v ↦ ?_, ?_⟩
  · have hgood_v : |remDegObs H T m v w₀ - ∫ w', remDegObs H T m v w' ∂P_block| <
        (δ_next / 2) * (D * Real.exp (-β)) :=
      lt_of_not_ge (hω₀ v (Finset.mem_univ v))
    have hdeg_eq : (H'.degree v : ℝ) = remDegObs H T m v w₀ := by
      dsimp only [remDegObs, remUncoveredInc]
      rw [degree_def]
      congr 1
      congr 1
      ext e
      simp only [mem_incEdges_iff, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_univ, true_and, not_exists, H', residualHypergraph, M]
      tauto
    rw [hdeg_eq]
    obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp (hmean_approx v)
    obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hgood_v
    exact ⟨by linarith, by linarith⟩
  · rw [← hm_eq]
    exact chromaticIndex_le_add_residualHypergraph H M
      (fun i ↦ pairwiseDisjoint_rodlNibbleMatching H T (w₀ i))

end MacroStage

/-! ### 3. Multi-Stage Iteration and `Fin Δ × ZMod q` Regularization -/

section IterationAndRegularization

private lemma exists_multi_stage_params (k : ℕ) (hk : 2 ≤ k)
    {β : ℝ} (hβ0 : 0 < β) (hβ_le : β ≤ 1 / 8) :
    ∀ (n : ℕ) {δ_target : ℝ}, 0 < δ_target → δ_target ≤ 1 / 2 →
      ∃ (D_start δ_start : ℝ), 4 ≤ D_start ∧ 0 < δ_start ∧ δ_start ≤ δ_target ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {D : ℝ},
          D_start ≤ D →
          (∀ v : V, (1 - δ_start) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ_start) * D) →
          (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ_start * D) →
          ∃ H_end : UniformHypergraph k V,
            (∀ v : V,
              (H_end.degree v : ℝ) ≤ (1 + δ_target) * (D * Real.exp (-(n : ℝ) * β))) ∧
            (H.chromaticIndex : ℝ) ≤
              (∑ r ∈ Finset.range n, β * (D * Real.exp (-(r : ℝ) * β))) +
                (H_end.chromaticIndex : ℝ)
  | 0, δ_target, hδt0, _ =>
      ⟨4, δ_target, le_rfl, hδt0, le_rfl, fun {V} _ _ H {D} _ hdeg _ ↦
        ⟨H, fun v ↦ by simpa using (hdeg v).2, by simp⟩⟩
  | n + 1, δ_target, hδt0, hδt_le => by
      obtain ⟨D_tail, δ_tail, _hDt4, hδt_pos, hδt_sub, hTail⟩ :=
        exists_multi_stage_params k hk hβ0 hβ_le n hδt0 hδt_le
      obtain ⟨D_stg, δ_stg, hDs4, hδs_pos, hδs_sub, hStage⟩ :=
        exists_pippengerSpencer_stage k hk hβ0 hβ_le hδt_pos (hδt_sub.trans hδt_le)
      obtain ⟨δ_start, hδ0_eq⟩ : ∃ δ_start : ℝ,
          δ_start = min δ_stg (δ_tail * Real.exp (-β)) := ⟨_, rfl⟩
      have hδ0_pos : 0 < δ_start := by rw [hδ0_eq]; exact lt_min hδs_pos (by positivity)
      have hδ0_le_stg : δ_start ≤ δ_stg := hδ0_eq ▸ min_le_left _ _
      have hδ0_le_exp : δ_start ≤ δ_tail * Real.exp (-β) := hδ0_eq ▸ min_le_right _ _
      obtain ⟨D_start, hD0_eq⟩ : ∃ D_start : ℝ,
          D_start = max D_stg (D_tail * Real.exp β) := ⟨_, rfl⟩
      have hD0_4 : 4 ≤ D_start := hDs4.trans (hD0_eq ▸ le_max_left _ _)
      refine ⟨D_start, δ_start, hD0_4, hδ0_pos,
        hδ0_le_stg.trans (hδs_sub.trans hδt_sub), fun {V} _ _ H {D} hD_ge hdeg hcod ↦ ?_⟩
      have hD_pos : 0 < D := by linarith
      have hD_stg : D_stg ≤ D := (hD0_eq ▸ le_max_left _ _).trans hD_ge
      obtain ⟨H₁, hH₁_sub, hH₁_deg, hH₁_chi⟩ := hStage H hD_stg
        (fun v ↦ ⟨by nlinarith only [(hdeg v).1, hδ0_le_stg, hD_pos],
          by nlinarith only [(hdeg v).2, hδ0_le_stg, hD_pos]⟩)
        (fun u v huv ↦ (hcod u v huv).trans (mul_le_mul_of_nonneg_right hδ0_le_stg hD_pos.le))
      have hD₁_ge : D_tail ≤ D * Real.exp (-β) := by
        have h1 : D_tail * Real.exp β ≤ D := (hD0_eq ▸ le_max_right _ _).trans hD_ge
        calc D_tail = (D_tail * Real.exp β) * Real.exp (-β) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ D * Real.exp (-β) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      have hH₁_cod : ∀ u v : V, u ≠ v →
          (H₁.codegree {u, v} : ℝ) ≤ δ_tail * (D * Real.exp (-β)) := fun u v huv ↦ by
        have hsub_c : H₁.codegree {u, v} ≤ H.codegree {u, v} := by
          rw [codegree_def, codegree_def]
          exact Finset.card_le_card (Finset.filter_subset_filter _ hH₁_sub)
        calc (H₁.codegree {u, v} : ℝ) ≤ (H.codegree {u, v} : ℝ) := by exact_mod_cast hsub_c
          _ ≤ δ_start * D := hcod u v huv
          _ ≤ (δ_tail * Real.exp (-β)) * D := mul_le_mul_of_nonneg_right hδ0_le_exp hD_pos.le
          _ = δ_tail * (D * Real.exp (-β)) := by ring
      obtain ⟨H_end, hHend_deg, hHend_chi⟩ := hTail H₁ hD₁_ge hH₁_deg hH₁_cod
      refine ⟨H_end, fun v ↦ ?_, ?_⟩
      · refine (hHend_deg v).trans_eq ?_
        push_cast
        rw [mul_assoc D, ← Real.exp_add]
        congr 3
        ring
      · have hchi1 : (H.chromaticIndex : ℝ) ≤ β * D + (H₁.chromaticIndex : ℝ) := by
          have hnat : (H.chromaticIndex : ℝ) ≤ (⌊β * D⌋₊ : ℝ) + (H₁.chromaticIndex : ℝ) := by
            exact_mod_cast hH₁_chi
          linarith [Nat.floor_le (show 0 ≤ β * D by positivity)]
        have hsum_shift : β * D +
            (∑ r ∈ Finset.range n, β * ((D * Real.exp (-β)) * Real.exp (-(r : ℝ) * β))) =
            ∑ r ∈ Finset.range (n + 1), β * (D * Real.exp (-(r : ℝ) * β)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          push_cast
          rw [mul_assoc D, ← Real.exp_add]
          congr 3
          ring
        linarith

/-- **Pippenger–Spencer theorem for regular uniform hypergraphs**: for every `k ≥ 2` and `ε > 0`,
there exist `Δ₀ ≥ 4` and `δ ∈ (0, 1)` such that every finite `Δ`-regular `k`-uniform hypergraph
`H` (`Δ ≥ Δ₀`) with distinct-vertex pair codegrees at most `δ Δ` satisfies
`(H.chromaticIndex : ℝ) ≤ (1 + ε) * Δ`. -/
theorem pippengerSpencer_regular_chromaticIndex_le (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Δ₀ : ℕ) (δ : ℝ), 4 ≤ Δ₀ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {Δ : ℕ},
        Δ₀ ≤ Δ →
        (∀ v : V, H.degree v = Δ) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * (Δ : ℝ)) →
        (H.chromaticIndex : ℝ) ≤ (1 + ε) * (Δ : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ε', hε'_eq⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'_eq]; exact lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := hε'_eq ▸ min_le_left _ _
  obtain ⟨β, hβ_eq⟩ : ∃ β : ℝ, β = min (1 / 8) (ε' / 8) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ_eq]; exact lt_min (by norm_num) (by positivity)
  have hβ_le : β ≤ 1 / 8 := hβ_eq ▸ min_le_left _ _
  have hβ_ε : β ≤ ε' / 8 := hβ_eq ▸ min_le_right _ _
  obtain ⟨S, hS_eq⟩ : ∃ S : ℕ, S = ⌈Real.log (8 * (k : ℝ) / ε') / β⌉₊ := ⟨_, rfl⟩
  have hexp_S : 2 * (k : ℝ) * Real.exp (-(S : ℝ) * β) ≤ ε' / 4 := by
    have hlog_le : Real.log (8 * (k : ℝ) / ε') ≤ (S : ℝ) * β := by
      have hceil : Real.log (8 * (k : ℝ) / ε') / β ≤ (S : ℝ) := hS_eq ▸ Nat.le_ceil _
      exact (div_le_iff₀ hβ0).mp hceil
    have h8k_pos : 0 < 8 * (k : ℝ) / ε' := by positivity
    have hexp_le : Real.exp (-(S : ℝ) * β) ≤ ε' / (8 * (k : ℝ)) := by
      calc Real.exp (-(S : ℝ) * β) ≤ Real.exp (-Real.log (8 * (k : ℝ) / ε')) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (8 * (k : ℝ) / ε')))⁻¹ := Real.exp_neg _
        _ = (8 * (k : ℝ) / ε')⁻¹ := by rw [Real.exp_log h8k_pos]
        _ = ε' / (8 * (k : ℝ)) := inv_div _ _
    calc 2 * (k : ℝ) * Real.exp (-(S : ℝ) * β)
        ≤ 2 * (k : ℝ) * (ε' / (8 * (k : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε' / 4 := by field_simp [hk_pos.ne']; ring
  obtain ⟨D_start, δ_start, _hD4, hδ0, hδ_half, hMulti⟩ :=
    exists_multi_stage_params k hk hβ0 hβ_le S (δ_target := 1 / 2) (by norm_num) le_rfl
  obtain ⟨Δ₀, hΔ₀_eq⟩ : ∃ Δ₀ : ℕ, Δ₀ = max 4 (max ⌈D_start⌉₊ ⌈4 / ε'⌉₊) := ⟨_, rfl⟩
  have hΔ₀_4 : 4 ≤ Δ₀ := hΔ₀_eq ▸ le_max_left _ _
  refine ⟨Δ₀, δ_start, hΔ₀_4, hδ0, hδ_half.trans_lt (by norm_num),
    fun {V} _ _ H {Δ} hΔ_ge hdeg hcod ↦ ?_⟩
  by_cases hV_empty : IsEmpty V
  · have hemp : H = empty k V := by
      ext e
      simp only [edges_empty, Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
      exact hV_empty.false v
    rw [hemp, chromaticIndex_empty, Nat.cast_zero]
    positivity
  rw [not_isEmpty_iff] at hV_empty
  have : Nonempty V := hV_empty
  have hD_le_Δ : D_start ≤ (Δ : ℝ) :=
    (Nat.le_ceil D_start).trans <| by
      exact_mod_cast ((hΔ₀_eq ▸ (le_max_left _ _).trans (le_max_right _ _)).trans hΔ_ge)
  have h4ε_le_Δ : 4 / ε' ≤ (Δ : ℝ) :=
    (Nat.le_ceil (4 / ε')).trans <| by
      exact_mod_cast ((hΔ₀_eq ▸ (le_max_right _ _).trans (le_max_right _ _)).trans hΔ_ge)
  have h1_le_εΔ : (1 : ℝ) ≤ (ε' / 4) * (Δ : ℝ) := by
    have := (div_le_iff₀ hε'0).mp h4ε_le_Δ
    linarith
  obtain ⟨H_end, hHend_deg, hHend_chi⟩ := hMulti H hD_le_Δ
    (fun v ↦ by
      rw [hdeg v]
      have hnn := mul_nonneg hδ0.le (Nat.cast_nonneg Δ)
      exact ⟨by linarith, by linarith⟩) hcod
  have hmaxDeg_end : (H_end.maxDegree : ℝ) ≤ 2 * ((Δ : ℝ) * Real.exp (-(S : ℝ) * β)) := by
    have hnat : H_end.maxDegree ≤ ⌊2 * ((Δ : ℝ) * Real.exp (-(S : ℝ) * β))⌋₊ := by
      refine H_end.maxDegree_le_of_forall_degree_le fun v ↦ ?_
      refine (Nat.le_floor_iff (by positivity)).mpr ?_
      exact (hHend_deg v).trans
        (by linarith only [show 0 ≤ (Δ : ℝ) * Real.exp (-(S : ℝ) * β) by positivity])
    exact (show (H_end.maxDegree : ℝ) ≤ (⌊2 * ((Δ : ℝ) * Real.exp (-(S : ℝ) * β))⌋₊ : ℝ) by
      exact_mod_cast hnat).trans (Nat.floor_le (by positivity))
  have hgreedy : (H_end.chromaticIndex : ℝ) ≤ (ε' / 2) * (Δ : ℝ) := by
    have h1 : H_end.chromaticIndex ≤ k * H_end.maxDegree + 1 :=
      H_end.chromaticIndex_le_listChromaticIndex.trans <|
        H_end.listChromaticIndex_le_greedy.trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.sub_le _ 1)) 1)
    have h1r : (H_end.chromaticIndex : ℝ) ≤ (k : ℝ) * (H_end.maxDegree : ℝ) + 1 := by
      exact_mod_cast h1
    calc (H_end.chromaticIndex : ℝ)
        ≤ (k : ℝ) * (2 * ((Δ : ℝ) * Real.exp (-(S : ℝ) * β))) + 1 := by
          linarith [mul_le_mul_of_nonneg_left hmaxDeg_end hk_pos.le]
      _ = (2 * (k : ℝ) * Real.exp (-(S : ℝ) * β)) * (Δ : ℝ) + 1 := by ring
      _ ≤ (ε' / 4) * (Δ : ℝ) + (ε' / 4) * (Δ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hexp_S (Nat.cast_nonneg Δ)) h1_le_εΔ
      _ = (ε' / 2) * (Δ : ℝ) := by ring
  have hsum_stages : (∑ r ∈ Finset.range S, β * ((Δ : ℝ) * Real.exp (-(r : ℝ) * β))) ≤
      (1 + ε' / 4) * (Δ : ℝ) := by
    have hrewrite : (∑ r ∈ Finset.range S, β * ((Δ : ℝ) * Real.exp (-(r : ℝ) * β))) =
        (Δ : ℝ) * ∑ r ∈ Finset.range S, β * Real.exp (-(r : ℝ) * β) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrewrite]
    have hsum_hi := (sum_eta_exp_neg_bounds hβ0 (hβ_le.trans (by norm_num)) S).2
    calc (Δ : ℝ) * ∑ r ∈ Finset.range S, β * Real.exp (-(r : ℝ) * β)
        ≤ (Δ : ℝ) * (1 + 2 * β) := mul_le_mul_of_nonneg_left hsum_hi (Nat.cast_nonneg Δ)
      _ ≤ (Δ : ℝ) * (1 + ε' / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Δ)
      _ = (1 + ε' / 4) * (Δ : ℝ) := by ring
  have htot : (H.chromaticIndex : ℝ) ≤ (1 + ε') * (Δ : ℝ) := by
    have hεΔ : 0 ≤ ε' * (Δ : ℝ) := mul_nonneg hε'0.le (Nat.cast_nonneg Δ)
    linarith only [hHend_chi, hsum_stages, hgreedy, hεΔ]
  exact htot.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg Δ))

private abbrev RegSlot {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ : ℕ) :=
  Σ u : Fin n, Fin (Δ - H.degree u)

private abbrev RegV {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ) :=
  (Fin n × Fin Δ × ZMod q) ⊕ (RegSlot H Δ × Fin (k - 1) × ZMod q)

private def regCopyFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (r : Fin Δ) (x : ZMod q) : Fin n ↪ RegV H Δ q :=
  ⟨fun v ↦ Sum.inl (v, r, x), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩

private def regCopyEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (e : Finset (Fin n)) (r : Fin Δ) (x : ZMod q) : Finset (RegV H Δ q) :=
  e.map (regCopyFun H Δ q r x)

private lemma mem_regCopyEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {e : Finset (Fin n)} {r r' : Fin Δ} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ regCopyEdge H Δ q e r x ↔ v ∈ e ∧ r' = r ∧ x' = x := by
  simp only [regCopyEdge, Finset.mem_map]
  constructor
  · rintro ⟨u, hu, hEq⟩
    change Sum.inl (u, r, x) = Sum.inl (v, r', x') at hEq
    have h1 := Prod.mk.inj (Sum.inl.inj hEq)
    have h2 := Prod.mk.inj h1.2
    obtain ⟨rfl, rfl, rfl⟩ : u = v ∧ r = r' ∧ x = x' := ⟨h1.1, h2.1, h2.2⟩
    exact ⟨hu, rfl, rfl⟩
  · rintro ⟨hv, rfl, rfl⟩
    exact ⟨v, hv, rfl⟩

private lemma not_mem_regCopyEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {e : Finset (Fin n)} {r : Fin Δ} {x : ZMod q}
    {w : RegSlot H Δ × Fin (k - 1) × ZMod q} :
    Sum.inr w ∉ regCopyEdge H Δ q e r x := by
  simp [regCopyEdge, regCopyFun]

private def regCrossFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (s : RegSlot H Δ) (r : Fin Δ) (x : ZMod q) :
    Option (Fin (k - 1)) → RegV H Δ q
  | none => Sum.inl (s.1, r, x)
  | some j => Sum.inr (s, j, x + ((j.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q))

private lemma regCrossFun_injective {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (s : RegSlot H Δ) (r : Fin Δ) (x : ZMod q) :
    Function.Injective (regCrossFun H Δ q s r x) := by
  intro a b hEq
  rcases a with _ | j₁ <;> rcases b with _ | j₂
  · rfl
  · simp [regCrossFun] at hEq
  · simp [regCrossFun] at hEq
  · exact congrArg some (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1

private def regCrossEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (s : RegSlot H Δ) (r : Fin Δ) (x : ZMod q) : Finset (RegV H Δ q) :=
  Finset.univ.map ⟨regCrossFun H Δ q s r x, regCrossFun_injective H Δ q s r x⟩

private lemma mem_regCrossEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {s : RegSlot H Δ} {r r' : Fin Δ} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ regCrossEdge H Δ q s r x ↔ v = s.1 ∧ r' = r ∧ x' = x := by
  simp only [regCrossEdge, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j, hEq⟩
    · simp only [regCrossFun, Sum.inl.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact ⟨rfl, rfl, rfl⟩
    · simp [regCrossFun] at hEq
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨none, rfl⟩

private lemma mem_regCrossEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {s s' : RegSlot H Δ} {r : Fin Δ} {x y : ZMod q} {j : Fin (k - 1)} :
    Sum.inr (s', j, y) ∈ regCrossEdge H Δ q s r x ↔
      s' = s ∧ y = x + ((j.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q) := by
  simp only [regCrossEdge, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j', hEq⟩
    · simp [regCrossFun] at hEq
    · simp only [regCrossFun, Sum.inr.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, hy⟩ := hEq
      exact ⟨rfl, hy.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨some j, rfl⟩

private lemma regCopyEdge_ne_regCrossEdge {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    (e : Finset (Fin n)) (r₁ : Fin Δ) (x₁ : ZMod q)
    (s : RegSlot H Δ) (r₂ : Fin Δ) (x₂ : ZMod q) :
    regCopyEdge H Δ q e r₁ x₁ ≠ regCrossEdge H Δ q s r₂ x₂ := by
  intro hEq
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hm : Sum.inr (s, j₀, x₂ + ((j₀.val + 1 : ℕ) : ZMod q) * (r₂.val : ZMod q)) ∈
      regCopyEdge H Δ q e r₁ x₁ :=
    hEq ▸ (mem_regCrossEdge_inr H Δ q).mpr ⟨rfl, rfl⟩
  exact not_mem_regCopyEdge_inr H Δ q hm

private lemma regCopyEdge_eq_of_mem {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {e₁ e₂ : Finset (Fin n)} (he₁ : e₁ ∈ H.edges)
    {r₁ r₂ : Fin Δ} {x₁ x₂ : ZMod q}
    (hEq : regCopyEdge H Δ q e₁ r₁ x₁ = regCopyEdge H Δ q e₂ r₂ x₂) :
    e₁ = e₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [H.edge_card e₁ he₁]; omega)
  have hm₀ : Sum.inl (v₀, r₁, x₁) ∈ regCopyEdge H Δ q e₂ r₂ x₂ :=
    hEq ▸ (mem_regCopyEdge_inl H Δ q).mpr ⟨hv₀, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := (mem_regCopyEdge_inl H Δ q).mp hm₀
  refine ⟨?_, rfl, rfl⟩
  ext v
  have hiff : Sum.inl (v, r₁, x₁) ∈ regCopyEdge H Δ q e₁ r₁ x₁ ↔
      Sum.inl (v, r₁, x₁) ∈ regCopyEdge H Δ q e₂ r₁ x₁ := by rw [hEq]
  simpa [mem_regCopyEdge_inl] using hiff

private lemma regCrossEdge_eq {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (Δ q : ℕ)
    {s₁ s₂ : RegSlot H Δ} {r₁ r₂ : Fin Δ} {x₁ x₂ : ZMod q}
    (hEq : regCrossEdge H Δ q s₁ r₁ x₁ = regCrossEdge H Δ q s₂ r₂ x₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  have hinl : Sum.inl (s₁.1, r₁, x₁) ∈ regCrossEdge H Δ q s₂ r₂ x₂ :=
    hEq ▸ (mem_regCrossEdge_inl H Δ q).mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hinl
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hinr : Sum.inr (s₁, j₀, x₁ + ((j₀.val + 1 : ℕ) : ZMod q) * (r₁.val : ZMod q)) ∈
      regCrossEdge H Δ q s₂ r₁ x₁ :=
    hEq ▸ (mem_regCrossEdge_inr H Δ q).mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, _⟩ := (mem_regCrossEdge_inr H Δ q).mp hinr
  exact ⟨rfl, rfl, rfl⟩

private def regCloneHypergraph {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (Δ q : ℕ) [NeZero q] :
    UniformHypergraph k (RegV H Δ q) where
  edges :=
    (H.edges ×ˢ (Finset.univ : Finset (Fin Δ × ZMod q))).image
        (fun p ↦ regCopyEdge H Δ q p.1 p.2.1 p.2.2) ∪
      (Finset.univ : Finset (RegSlot H Δ × Fin Δ × ZMod q)).image
        (fun p ↦ regCrossEdge H Δ q p.1 p.2.1 p.2.2)
  edge_card _ he := by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_image.mp he with ⟨⟨e, r, x⟩, hmem, rfl⟩
      rw [regCopyEdge, Finset.card_map]
      exact H.edge_card e (Finset.mem_product.mp hmem).1
    · rcases Finset.mem_image.mp he with ⟨⟨s, r, x⟩, _, rfl⟩
      rw [regCrossEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      omega

private lemma mem_regCloneHypergraph_edges_iff {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (Δ q : ℕ) [NeZero q] {e : Finset (RegV H Δ q)} :
    e ∈ (regCloneHypergraph hk H Δ q).edges ↔
      (∃ f ∈ H.edges, ∃ (r : Fin Δ) (x : ZMod q), regCopyEdge H Δ q f r x = e) ∨
      (∃ (s : RegSlot H Δ) (r : Fin Δ) (x : ZMod q), regCrossEdge H Δ q s r x = e) := by
  simp only [regCloneHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, and_true, Prod.exists]
  exact ⟨fun h ↦ h.elim (fun ⟨f, r, x, hf, heq⟩ ↦ Or.inl ⟨f, hf, r, x, heq⟩)
    (fun ⟨s, r, x, heq⟩ ↦ Or.inr ⟨s, r, x, heq⟩),
    fun h ↦ h.elim (fun ⟨f, hf, r, x, heq⟩ ↦ Or.inl ⟨f, r, x, hf, heq⟩)
      (fun ⟨s, r, x, heq⟩ ↦ Or.inr ⟨s, r, x, heq⟩)⟩

private lemma degree_regCloneHypergraph {k n Δ q : ℕ} (hk : 3 ≤ k) [NeZero q]
    {H : UniformHypergraph k (Fin n)} (hdeg : ∀ v : Fin n, H.degree v ≤ Δ)
    (w : RegV H Δ q) :
    (regCloneHypergraph hk H Δ q).degree w = Δ := by
  rcases w with ⟨v, r, x⟩ | ⟨s₀, j₀, y⟩
  · let S₁ : Finset (Finset (RegV H Δ q)) :=
      (H.incEdges v).image (fun e ↦ regCopyEdge H Δ q e r x)
    let S₂ : Finset (Finset (RegV H Δ q)) :=
      (Finset.univ : Finset (Fin (Δ - H.degree v))).image
        (fun t ↦ regCrossEdge H Δ q ⟨v, t⟩ r x)
    have hinc : (regCloneHypergraph hk H Δ q).incEdges (Sum.inl (v, r, x)) = S₁ ∪ S₂ := by
      ext e
      rw [mem_incEdges_iff, mem_regCloneHypergraph_edges_iff, Finset.mem_union]
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, mem_incEdges_iff]
      constructor
      · rintro ⟨(⟨f, hf, r', x', rfl⟩ | ⟨⟨u, t⟩, r', x', rfl⟩), hmem⟩
        · obtain ⟨hvf, rfl, rfl⟩ := (mem_regCopyEdge_inl H Δ q).mp hmem
          exact Or.inl ⟨f, ⟨hf, hvf⟩, rfl⟩
        · obtain ⟨hvs, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hmem
          dsimp only at hvs
          subst hvs
          exact Or.inr ⟨t, rfl⟩
      · rintro (⟨f, ⟨hfE, hvf⟩, rfl⟩ | ⟨t, rfl⟩)
        · exact ⟨Or.inl ⟨f, hfE, r, x, rfl⟩, (mem_regCopyEdge_inl H Δ q).mpr ⟨hvf, rfl, rfl⟩⟩
        · exact ⟨Or.inr ⟨⟨v, t⟩, r, x, rfl⟩, (mem_regCrossEdge_inl H Δ q).mpr ⟨rfl, rfl, rfl⟩⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨f, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t, _, hEq⟩
      exact regCopyEdge_ne_regCrossEdge hk H Δ q f r x ⟨v, t⟩ r x hEq.symm
    have hinj₁ : Set.InjOn (fun e ↦ regCopyEdge H Δ q e r x) (H.incEdges v) :=
      fun e₁ he₁ _ _ hEq ↦
        (regCopyEdge_eq_of_mem hk H Δ q (mem_incEdges_iff.mp (Finset.mem_coe.mp he₁)).1 hEq).1
    have hinj₂ : Function.Injective (fun t : Fin (Δ - H.degree v) ↦
        regCrossEdge H Δ q ⟨v, t⟩ r x) := fun _ _ hEq ↦
      eq_of_heq (Sigma.ext_iff.mp (regCrossEdge_eq hk H Δ q hEq).1).2
    rw [degree_def, hinc, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj₁, ← degree_def,
      Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_of_le (hdeg v)
  · let g : Fin Δ → Finset (RegV H Δ q) :=
      fun r ↦ regCrossEdge H Δ q s₀ r (y - ((j₀.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q))
    have hinc : (regCloneHypergraph hk H Δ q).incEdges (Sum.inr (s₀, j₀, y)) =
        (Finset.univ : Finset (Fin Δ)).image g := by
      ext e
      simp only [mem_incEdges_iff, mem_regCloneHypergraph_edges_iff, Finset.mem_image,
        Finset.mem_univ, true_and, g]
      constructor
      · rintro ⟨(⟨f, _, r, x, rfl⟩ | ⟨s, r, x, rfl⟩), hmem⟩
        · exact (not_mem_regCopyEdge_inr H Δ q hmem).elim
        · obtain ⟨rfl, hy⟩ := (mem_regCrossEdge_inr H Δ q).mp hmem
          exact ⟨r, by rw [hy, add_sub_cancel_right]⟩
      · rintro ⟨r, rfl⟩
        exact ⟨Or.inr ⟨s₀, r, _, rfl⟩, (mem_regCrossEdge_inr H Δ q).mpr ⟨rfl, by ring⟩⟩
    have hinj : Function.Injective g := fun _ _ hEq ↦ (regCrossEdge_eq hk H Δ q hEq).2.1
    rw [degree_def, hinc, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma codegree_regCloneHypergraph_le {k n Δ q : ℕ} (hk : 3 ≤ k) [NeZero q]
    (hq_prime : Nat.Prime q) (hkq : k ≤ q) (hΔq : Δ ≤ q)
    {H : UniformHypergraph k (Fin n)} {B : ℝ} (hB1 : 1 ≤ B)
    (hcod : ∀ u v : Fin n, u ≠ v → (H.codegree {u, v} : ℝ) ≤ B)
    (w₁ w₂ : RegV H Δ q) (hne : w₁ ≠ w₂) :
    ((regCloneHypergraph hk H Δ q).codegree {w₁, w₂} : ℝ) ≤ B := by
  have : Fact q.Prime := ⟨hq_prime⟩
  let G := regCloneHypergraph hk H Δ q
  have hsub_le_one : (∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
      {w₁, w₂} ⊆ e₁ → {w₁, w₂} ⊆ e₂ → e₁ = e₂) → (G.codegree {w₁, w₂} : ℝ) ≤ B := by
    intro huniq
    have hle1 : G.codegree {w₁, w₂} ≤ 1 := by
      rw [codegree_def]
      exact Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
        huniq e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
          (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    exact (show (G.codegree {w₁, w₂} : ℝ) ≤ 1 by exact_mod_cast hle1).trans hB1
  rcases w₁ with ⟨v₁, r₁, x₁⟩ | ⟨s₁, j₁, y₁⟩ <;>
    rcases w₂ with ⟨v₂, r₂, x₂⟩ | ⟨s₂, j₂, y₂⟩
  · by_cases hrx : r₁ = r₂ ∧ x₁ = x₂
    · rcases hrx with ⟨rfl, rfl⟩
      have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (by rw [h])
      have hsub : G.edges.filter ({Sum.inl (v₁, r₁, x₁), Sum.inl (v₂, r₁, x₁)} ⊆ ·) ⊆
          (H.edges.filter ({v₁, v₂} ⊆ ·)).image (fun f ↦ regCopyEdge H Δ q f r₁ x₁) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hpair⟩
        have hw₁ := hpair (Finset.mem_insert_self _ _)
        have hw₂ := hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp heG with
            ⟨f, hf, r, x, rfl⟩ | ⟨s, r, x, rfl⟩
        · obtain ⟨hv₁, rfl, rfl⟩ := (mem_regCopyEdge_inl H Δ q).mp hw₁
          obtain ⟨hv₂, _, _⟩ := (mem_regCopyEdge_inl H Δ q).mp hw₂
          refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, fun z hz ↦ ?_⟩, rfl⟩
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hv₁
          · exact Finset.mem_singleton.mp hz' ▸ hv₂
        · obtain ⟨rfl, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₁
          obtain ⟨hv₂_eq, _, _⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₂
          exact (hv_ne hv₂_eq.symm).elim
      have hcard : G.codegree {Sum.inl (v₁, r₁, x₁), Sum.inl (v₂, r₁, x₁)} ≤
          H.codegree {v₁, v₂} := by
        rw [codegree_def, codegree_def]
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      exact (show (G.codegree {Sum.inl (v₁, r₁, x₁), Sum.inl (v₂, r₁, x₁)} : ℝ) ≤
        (H.codegree {v₁, v₂} : ℝ) by exact_mod_cast hcard).trans (hcod v₁ v₂ hv_ne)
    · refine hsub_le_one fun e₁ he₁ _ _ hp₁ _ ↦ ?_
      have hw₁ := hp₁ (Finset.mem_insert_self _ _)
      have hw₂ := hp₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₁ with
          ⟨f, _, r, x, rfl⟩ | ⟨s, r, x, rfl⟩
      · obtain ⟨_, rfl, rfl⟩ := (mem_regCopyEdge_inl H Δ q).mp hw₁
        obtain ⟨_, hr₂, hx₂⟩ := (mem_regCopyEdge_inl H Δ q).mp hw₂
        exact (hrx ⟨hr₂.symm, hx₂.symm⟩).elim
      · obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₁
        obtain ⟨_, hr₂, hx₂⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₂
        exact (hrx ⟨hr₂.symm, hx₂.symm⟩).elim
  · refine hsub_le_one fun e₁ he₁ e₂ he₂ hp₁ hp₂ ↦ ?_
    have hw₁₁ := hp₁ (Finset.mem_insert_self _ _)
    have hw₁₂ := hp₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw₂₁ := hp₂ (Finset.mem_insert_self _ _)
    have hw₂₂ := hp₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₁ with
        ⟨_, _, _, _, rfl⟩ | ⟨sa, ra, xa, rfl⟩
    · exact (not_mem_regCopyEdge_inr H Δ q hw₁₂).elim
    · rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₂ with
          ⟨_, _, _, _, rfl⟩ | ⟨sb, rb, xb, rfl⟩
      · exact (not_mem_regCopyEdge_inr H Δ q hw₂₂).elim
      · obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₁₁
        obtain ⟨rfl, _⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₁₂
        obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₂₁
        obtain ⟨rfl, _⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₂₂
        rfl
  · refine hsub_le_one fun e₁ he₁ e₂ he₂ hp₁ hp₂ ↦ ?_
    have hw₁₁ := hp₁ (Finset.mem_insert_self _ _)
    have hw₁₂ := hp₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw₂₁ := hp₂ (Finset.mem_insert_self _ _)
    have hw₂₂ := hp₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₁ with
        ⟨_, _, _, _, rfl⟩ | ⟨sa, ra, xa, rfl⟩
    · exact (not_mem_regCopyEdge_inr H Δ q hw₁₁).elim
    · rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₂ with
          ⟨_, _, _, _, rfl⟩ | ⟨sb, rb, xb, rfl⟩
      · exact (not_mem_regCopyEdge_inr H Δ q hw₂₁).elim
      · obtain ⟨rfl, _⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₁₁
        obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₁₂
        obtain ⟨rfl, _⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₂₁
        obtain ⟨_, rfl, rfl⟩ := (mem_regCrossEdge_inl H Δ q).mp hw₂₂
        rfl
  · refine hsub_le_one fun e₁ he₁ e₂ he₂ hp₁ hp₂ ↦ ?_
    have hw₁₁ := hp₁ (Finset.mem_insert_self _ _)
    have hw₁₂ := hp₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw₂₁ := hp₂ (Finset.mem_insert_self _ _)
    have hw₂₂ := hp₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₁ with
        ⟨_, _, _, _, rfl⟩ | ⟨sa, ra, xa, rfl⟩
    · exact (not_mem_regCopyEdge_inr H Δ q hw₁₁).elim
    · rcases (mem_regCloneHypergraph_edges_iff hk H Δ q).mp he₂ with
          ⟨_, _, _, _, rfl⟩ | ⟨sb, rb, xb, rfl⟩
      · exact (not_mem_regCopyEdge_inr H Δ q hw₂₁).elim
      · obtain ⟨rfl, hy₁a⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₁₁
        obtain ⟨hs_eq, hy₂a⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₁₂
        subst hs_eq
        obtain ⟨rfl, hy₁b⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₂₁
        obtain ⟨_, hy₂b⟩ := (mem_regCrossEdge_inr H Δ q).mp hw₂₂
        have hj_ne : j₁ ≠ j₂ := fun hj ↦ by
          subst hj
          exact hne (by rw [hy₁a, hy₂a])
        have hj_zmod_ne : ((j₁.val : ZMod q) - (j₂.val : ZMod q)) ≠ 0 := by
          intro hzero
          have heq_cast : (j₁.val : ZMod q) = (j₂.val : ZMod q) := sub_eq_zero.mp hzero
          have hval := congrArg ZMod.val heq_cast
          rw [ZMod.val_natCast_of_lt (j₁.isLt.trans_le (by omega)),
            ZMod.val_natCast_of_lt (j₂.isLt.trans_le (by omega))] at hval
          exact hj_ne (Fin.ext hval)
        have hmul : (((j₁.val : ZMod q) - (j₂.val : ZMod q)) *
            ((ra.val : ZMod q) - (rb.val : ZMod q))) = 0 := by
          calc ((j₁.val : ZMod q) - (j₂.val : ZMod q)) * ((ra.val : ZMod q) - (rb.val : ZMod q))
              = (xa + ((j₁.val + 1 : ℕ) : ZMod q) * (ra.val : ZMod q) -
                  (xb + ((j₁.val + 1 : ℕ) : ZMod q) * (rb.val : ZMod q))) -
                (xa + ((j₂.val + 1 : ℕ) : ZMod q) * (ra.val : ZMod q) -
                  (xb + ((j₂.val + 1 : ℕ) : ZMod q) * (rb.val : ZMod q))) := by push_cast; ring
            _ = 0 := by rw [← hy₁a, ← hy₁b, ← hy₂a, ← hy₂b, sub_self, sub_self, sub_zero]
        have hr_cast : (ra.val : ZMod q) = (rb.val : ZMod q) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hj_zmod_ne)
        have hr_val := congrArg ZMod.val hr_cast
        rw [ZMod.val_natCast_of_lt (ra.isLt.trans_le hΔq),
          ZMod.val_natCast_of_lt (rb.isLt.trans_le hΔq)] at hr_val
        have hra_eq : ra = rb := Fin.ext hr_val
        subst hra_eq
        have hxa_eq : xa = xb := add_right_cancel (hy₁a.symm.trans hy₁b)
        subst hxa_eq
        rfl

private lemma chromaticIndex_le_regCloneHypergraph {k n Δ q : ℕ} (hk : 3 ≤ k)
    (hΔ : 1 ≤ Δ) [NeZero q] (H : UniformHypergraph k (Fin n)) :
    H.chromaticIndex ≤ (regCloneHypergraph hk H Δ q).chromaticIndex := by
  let G := regCloneHypergraph hk H Δ q
  obtain ⟨c_G, hcG_lt, hcG_prop⟩ := G.isEdgeColorable_chromaticIndex
  let r₀ : Fin Δ := ⟨0, hΔ⟩
  refine chromaticIndex_le_iff.mpr
    ⟨fun f ↦ c_G (regCopyEdge H Δ q f r₀ 0), fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ hne hnd ↦ ?_⟩
  · exact hcG_lt _ ((mem_regCloneHypergraph_edges_iff hk H Δ q).mpr (Or.inl ⟨f, hf, r₀, 0, rfl⟩))
  · have he₁ : regCopyEdge H Δ q f₁ r₀ 0 ∈ G.edges :=
      (mem_regCloneHypergraph_edges_iff hk H Δ q).mpr (Or.inl ⟨f₁, hf₁, r₀, 0, rfl⟩)
    have he₂ : regCopyEdge H Δ q f₂ r₀ 0 ∈ G.edges :=
      (mem_regCloneHypergraph_edges_iff hk H Δ q).mpr (Or.inl ⟨f₂, hf₂, r₀, 0, rfl⟩)
    have hne' : regCopyEdge H Δ q f₁ r₀ 0 ≠ regCopyEdge H Δ q f₂ r₀ 0 :=
      fun hEq ↦ hne (regCopyEdge_eq_of_mem hk H Δ q hf₁ hEq).1
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd
    have hnd' : ¬ Disjoint (regCopyEdge H Δ q f₁ r₀ 0) (regCopyEdge H Δ q f₂ r₀ 0) :=
      Finset.not_disjoint_iff.mpr ⟨Sum.inl (v, r₀, 0),
        (mem_regCopyEdge_inl H Δ q).mpr ⟨hv₁, rfl, rfl⟩,
        (mem_regCopyEdge_inl H Δ q).mpr ⟨hv₂, rfl, rfl⟩⟩
    exact hcG_prop he₁ he₂ hne' hnd'

/-- **The Pippenger–Spencer Chromatic Index Theorem**: for every uniformity `k ≥ 3` and `ε > 0`,
there exist `Δ₀ ≥ 4` and `δ ∈ (0, 1)` such that every finite `k`-uniform hypergraph `H` with
maximum vertex degree at most `Δ` (`Δ ≥ Δ₀`) and distinct-vertex pair codegrees at most `δ Δ`
satisfies `(H.chromaticIndex : ℝ) ≤ (1 + ε) * Δ`. -/
theorem pippengerSpencer_chromaticIndex_le (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Δ₀ : ℕ) (δ : ℝ), 4 ≤ Δ₀ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {Δ : ℕ},
        Δ₀ ≤ Δ →
        (∀ v : V, H.degree v ≤ Δ) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * (Δ : ℝ)) →
        (H.chromaticIndex : ℝ) ≤ (1 + ε) * (Δ : ℝ) := by
  obtain ⟨Δ_reg, δ_reg, hΔr4, hδr0, hδr1, hReg⟩ :=
    pippengerSpencer_regular_chromaticIndex_le k (by omega) ε hε
  obtain ⟨Δ₀, hΔ₀_eq⟩ : ∃ Δ₀ : ℕ, Δ₀ = max Δ_reg ⌈1 / δ_reg⌉₊ := ⟨_, rfl⟩
  have hΔ₀_4 : 4 ≤ Δ₀ := hΔr4.trans (hΔ₀_eq ▸ le_max_left _ _)
  refine ⟨Δ₀, δ_reg, hΔ₀_4, hδr0, hδr1, fun {V} _ _ H {Δ} hΔ_ge hdeg hcod ↦ ?_⟩
  have hΔ_reg : Δ_reg ≤ Δ := (hΔ₀_eq ▸ le_max_left _ _).trans hΔ_ge
  have hΔ_pos : 1 ≤ Δ := by omega
  have hB1 : 1 ≤ δ_reg * (Δ : ℝ) := by
    have h1 : 1 / δ_reg ≤ (Δ : ℝ) :=
      (Nat.le_ceil (1 / δ_reg)).trans (by exact_mod_cast (hΔ₀_eq ▸ le_max_right _ _).trans hΔ_ge)
    exact ((div_le_iff₀ hδr0).mp h1).trans_eq (mul_comm _ _)
  let n : ℕ := Fintype.card V
  let φ : V ≃ Fin n := Fintype.equivFin V
  let H_fin : UniformHypergraph k (Fin n) := H.mapEquiv φ
  have hdeg_fin : ∀ v : Fin n, H_fin.degree v ≤ Δ := fun v ↦ by
    have hEq := (H.isoMapEquiv φ).degree_eq (φ.symm v)
    simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hEq
    exact hEq.trans_le (hdeg (φ.symm v))
  have hcod_fin : ∀ u v : Fin n, u ≠ v → (H_fin.codegree {u, v} : ℝ) ≤ δ_reg * (Δ : ℝ) := by
    intro u v huv
    have hle : H_fin.codegree {u, v} ≤ H.codegree {φ.symm u, φ.symm v} := by
      rw [codegree_def, codegree_def]
      let emb : Finset (Fin n) ↪ Finset V :=
        (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
      refine (Finset.card_map emb).symm.trans_le (Finset.card_le_card fun e he ↦ ?_)
      rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨hfE, hpair⟩
      refine Finset.mem_filter.mpr ⟨mem_mapEquiv_edges_iff.mp hfE, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_map.mpr ⟨u, hpair (Finset.mem_insert_self _ _), rfl⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_map.mpr
          ⟨v, hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩
    exact (show (H_fin.codegree {u, v} : ℝ) ≤ _ by exact_mod_cast hle).trans
      (hcod (φ.symm u) (φ.symm v) (φ.symm.injective.ne huv))
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max k Δ + 1)
  have hkq : k ≤ q := by omega
  have hΔq : Δ ≤ q := by omega
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let G := regCloneHypergraph hk H_fin Δ q
  have hG_chi : (G.chromaticIndex : ℝ) ≤ (1 + ε) * (Δ : ℝ) :=
    hReg G hΔ_reg (degree_regCloneHypergraph hk hdeg_fin)
      (codegree_regCloneHypergraph_le hk hq_prime hkq hΔq hB1 hcod_fin)
  have hH_le_G : H.chromaticIndex ≤ G.chromaticIndex := by
    rw [← chromaticIndex_mapEquiv φ H]
    exact chromaticIndex_le_regCloneHypergraph hk hΔ_pos H_fin
  exact (show (H.chromaticIndex : ℝ) ≤ (G.chromaticIndex : ℝ) by exact_mod_cast hH_le_G).trans
    hG_chi

end IterationAndRegularization

end PaperLib.Combinatorics.Hypergraph
