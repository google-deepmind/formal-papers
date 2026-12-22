/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Adjacency Inertia, Normalized Eigenvalue Square Sums, and the Square-Sum Conjectures

This module develops the adjacency spectral inertia counts (`adjPosEigenvalueCount`,
`adjNegEigenvalueCount`, `adjZeroEigenvalueCount`, `adjInertia`), top-$k$ adjacency eigenvalue
square sums (`adjSqSum`) and edge-normalized square sums (`adjNormalizedSqSum`), Nikiforov's
(2002) theorem for `k = 1`, and the canonical open Bollobás–Nikiforov (2007) and
Elphick–Linz–Wocjan (2016) square-sum conjectures following the `RiemannHypothesis` pattern in
standard Lean axioms.

## Main declarations

- **Adjacency inertia & sorted spectral indexing**: `SimpleGraph.adjPosEigenvalueCount`,
  `SimpleGraph.adjPosEigenvalueCount_def`, `SimpleGraph.adjNegEigenvalueCount`,
  `SimpleGraph.adjNegEigenvalueCount_def`, `SimpleGraph.adjZeroEigenvalueCount`,
  `SimpleGraph.adjZeroEigenvalueCount_def`, `SimpleGraph.adjInertia`,
  `SimpleGraph.adjInertia_def`, `SimpleGraph.adjPosEigenvalueCount_bot`,
  `SimpleGraph.adjNegEigenvalueCount_bot`, `SimpleGraph.adjZeroEigenvalueCount_bot`,
  `SimpleGraph.adjInertia_bot`, `SimpleGraph.Iso.adjPosEigenvalueCount_eq`,
  `SimpleGraph.Iso.adjNegEigenvalueCount_eq`, `SimpleGraph.Iso.adjZeroEigenvalueCount_eq`,
  `SimpleGraph.Iso.adjInertia_eq`,
  `SimpleGraph.adjPosEigenvalueCount_add_neg_add_zero_eq_card`,
  `SimpleGraph.adjPosEigenvalueCount_pos_iff_card_edgeFinset_pos`,
  `SimpleGraph.adjNegEigenvalueCount_pos_iff_card_edgeFinset_pos`,
  `SimpleGraph.lt_adjPosEigenvalueCount_iff`, `SimpleGraph.sub_adjNegEigenvalueCount_le_iff`,
  `SimpleGraph.adjEigenvalues_top_zero`, `SimpleGraph.adjEigenvalues_top_of_pos`,
  `SimpleGraph.adjPosEigenvalueCount_top`, `SimpleGraph.adjNegEigenvalueCount_top`,
  `SimpleGraph.adjEigenvalues_one_nonneg_of_ne_top`.
- **Top-$k$ square sums & normalized square sums**: `SimpleGraph.adjSqSum`,
  `SimpleGraph.adjSqSum_def`, `SimpleGraph.adjNormalizedSqSum`,
  `SimpleGraph.adjNormalizedSqSum_def`, `SimpleGraph.adjSqSum_zero`, `SimpleGraph.adjSqSum_bot`,
  `SimpleGraph.adjNormalizedSqSum_zero`, `SimpleGraph.adjNormalizedSqSum_bot`,
  `SimpleGraph.adjSqSum_nonneg`, `SimpleGraph.adjNormalizedSqSum_nonneg`,
  `SimpleGraph.adjSqSum_mono`, `SimpleGraph.adjNormalizedSqSum_mono`, `SimpleGraph.adjSqSum_one`,
  `SimpleGraph.adjSqSum_two`, `SimpleGraph.adjSqSum_le_two_mul_card_edgeFinset`,
  `SimpleGraph.adjNormalizedSqSum_le_two`, `SimpleGraph.Iso.adjSqSum_eq`,
  `SimpleGraph.Iso.adjNormalizedSqSum_eq`.
- **Nikiforov's Theorem (2002)**: `SimpleGraph.cliqueFree_cliqueNum_add_one`,
  `SimpleGraph.two_le_cliqueNum_of_card_edgeFinset_pos`,
  `SimpleGraph.adjNormalizedSqSum_one_le`.
- **Canonical open conjectures & base cases (under standard Lean axioms) / witnesses**:
  `SimpleGraph.BollobasNikiforovAt`, `SimpleGraph.bollobasNikiforovAt_def`,
  `SimpleGraph.bollobasNikiforovAt_iff`, `SimpleGraph.BollobasNikiforovConjecture`,
  `SimpleGraph.bollobasNikiforovConjecture_def`, `SimpleGraph.ElphickLinzWocjanAt`,
  `SimpleGraph.elphickLinzWocjanAt_def`, `SimpleGraph.elphickLinzWocjanAt_iff`,
  `SimpleGraph.ElphickLinzWocjanConjecture`, `SimpleGraph.elphickLinzWocjanConjecture_def`,
  `SimpleGraph.Iso.bollobasNikiforovAt_iff`, `SimpleGraph.Iso.elphickLinzWocjanAt_iff`,
  `SimpleGraph.BollobasNikiforovConjecture.at`, `SimpleGraph.ElphickLinzWocjanConjecture.at`,
  `SimpleGraph.elphickLinzWocjanAt_of_adjPosEigenvalueCount_le_one`,
  `SimpleGraph.bollobasNikiforovAt_of_adjPosEigenvalueCount_le_one`,
  `SimpleGraph.ElphickLinzWocjanAt.bollobasNikiforovAt`,
  `SimpleGraph.elphickLinzWocjanConjecture_imp_bollobasNikiforovConjecture`,
  `SimpleGraph.elphickLinzWocjanAt_top`, `SimpleGraph.elphickLinzWocjanAt_bot`,
  `SimpleGraph.bollobasNikiforovAt_bot`, `SimpleGraph.not_bollobasNikiforov_ineq_top_fin_three`,
  `SimpleGraph.completeBipartiteGraph_fin_two_two_ne_top`,
  `SimpleGraph.cliqueNum_completeBipartite_fin_two_two`,
  `SimpleGraph.adjNormalizedSqSum_completeBipartite_fin_two_two_one`,
  `SimpleGraph.adjNormalizedSqSum_completeBipartite_fin_two_two_two`,
  `SimpleGraph.bollobasNikiforovAt_completeBipartite_fin_two_two`,
  `SimpleGraph.elphickLinzWocjanAt_completeBipartite_fin_two_two`.

## References

* Hitesh Kumar, Shivaramakrishna Pragada, *Bollob\'as-Nikiforov Conjecture for graphs with not
  so many triangles*, arXiv:2407.19341 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace SimpleGraph

/-! ### Private Spectral and Graph Helpers -/

section PrivateHelpers

private lemma adjEigenvalues_bot_entry {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).adjEigenvalues i = 0 := by
  have hsum :
      ∑ j : Fin (Fintype.card V), (⊥ : SimpleGraph V).adjEigenvalues j ^ 2 = 0 := by
    rw [(⊥ : SimpleGraph V).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    simp
  have hsq : (⊥ : SimpleGraph V).adjEigenvalues i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

private lemma card_filter_adjEigenvalues_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card V) | P (G.adjEigenvalues i)} =
      #{i : Fin (Fintype.card W) | P (H.adjEigenvalues i)} := by
  rw [e.adjEigenvalues_eq]
  exact Finset.card_equiv (finCongr (Fintype.card_congr e.toEquiv)) fun _ ↦ by simp

private lemma adjEigenvalues_eq_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin (Fintype.card V) → ℝ)
    (hf : Antitone f) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    G.adjEigenvalues = f := by
  rw [G.adjEigenvalues_def]
  have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma adjEigenvalues_top_formula {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (i : Fin (Fintype.card V)) :
    (⊤ : SimpleGraph V).adjEigenvalues i =
      if i.val = 0 then (Fintype.card V : ℝ) - 1 else -1 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  let f : Fin (Fintype.card V) → ℝ := fun k ↦ if k.val = 0 then (Fintype.card V : ℝ) - 1 else -1
  have hf_anti : Antitone f := by
    intro a b (hab : a.val ≤ b.val)
    have hcard_ge : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    dsimp only [f]
    split_ifs <;> first | omega | linarith
  have hroots : ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [show ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
        (Polynomial.X - ((Fintype.card V - 1 : ℕ) : ℝ[X])) *
          (Polynomial.X + 1) ^ (Fintype.card V - 1) from by
      convert charpoly_adjMatrix_top (V := V) ℝ]
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ[X]) =
        Polynomial.C ((Fintype.card V : ℝ) - 1) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      simp
    have hadd1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      simp [sub_eq_add_neg]
    have hne1 : Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hne2 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card V - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [hcast, hadd1, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    let i₀ : Fin (Fintype.card V) := ⟨0, hn⟩
    have hval_univ : (Finset.univ : Finset (Fin (Fintype.card V))).val =
        i₀ ::ₘ (Finset.univ.erase i₀).val := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀)]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase i₀ Finset.univ)
    rw [hval_univ, Multiset.map_cons]
    have hf0 : f i₀ = (Fintype.card V : ℝ) - 1 := rfl
    have htail : Multiset.map f (Finset.univ.erase i₀).val =
        Multiset.replicate (Fintype.card V - 1) (-1) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
      have hne : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_val.mp hk)
      have hk0 : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      dsimp only [f]
      split_ifs with h0
      · exact absurd h0 hk0
      · rfl
    rw [hf0, htail]
    rfl
  exact congrFun (adjEigenvalues_eq_of_roots_eq ⊤ f hf_anti hroots) i

private lemma iso_cliqueNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum := by
  have heq : {n | ∃ s, G.IsNClique n s} = {n | ∃ t, H.IsNClique n t} := by
    ext n
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEmbedding.toEmbedding, ⟨?_, by simp [hs.card_eq]⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEmbedding.toEmbedding, ⟨?_, by simp [ht.card_eq]⟩⟩⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.map_adj_iff.2 (hs.isClique ha hb (e.injective.ne_iff.mp hne))
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.symm.map_adj_iff.2 (ht.isClique ha hb (e.symm.injective.ne_iff.mp hne))
  simp only [cliqueNum, heq]

private lemma iso_eq_top_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G = ⊤ ↔ H = ⊤ := by
  constructor <;> rintro rfl <;> ext u v
  · rw [top_adj, ← e.symm.map_rel_iff, top_adj, e.symm.injective.ne_iff]
  · rw [top_adj, ← e.map_rel_iff, top_adj, e.injective.ne_iff]

private lemma one_sub_one_div_nat_nonneg (n : ℕ) : 0 ≤ 1 - 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hn1

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩

end PrivateHelpers

/-! ### 1. Adjacency Inertia and Sorted Spectral Indexing -/

section AdjacencyInertia

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of strictly positive real adjacency eigenvalues of a finite simple graph `G`,
counted with multiplicity. -/
noncomputable def adjPosEigenvalueCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i}

/-- Definitional unfolding of `SimpleGraph.adjPosEigenvalueCount`. -/
theorem adjPosEigenvalueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjPosEigenvalueCount = #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} :=
  rfl

/-- The number of strictly negative real adjacency eigenvalues of a finite simple graph `G`,
counted with multiplicity. -/
noncomputable def adjNegEigenvalueCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0}

/-- Definitional unfolding of `SimpleGraph.adjNegEigenvalueCount`. -/
theorem adjNegEigenvalueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjNegEigenvalueCount = #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} :=
  rfl

/-- The multiplicity of `0` as a real adjacency eigenvalue of a finite simple graph `G`. -/
noncomputable def adjZeroEigenvalueCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : Fin (Fintype.card V) | G.adjEigenvalues i = 0}

/-- Definitional unfolding of `SimpleGraph.adjZeroEigenvalueCount`. -/
theorem adjZeroEigenvalueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjZeroEigenvalueCount = #{i : Fin (Fintype.card V) | G.adjEigenvalues i = 0} :=
  rfl

/-- The adjacency spectral inertia triple `(n_+(G), n_-(G), n_0(G))` of a finite simple graph `G`.
-/
noncomputable def adjInertia (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ × ℕ × ℕ :=
  (G.adjPosEigenvalueCount, G.adjNegEigenvalueCount, G.adjZeroEigenvalueCount)

/-- Definitional unfolding of `SimpleGraph.adjInertia`. -/
theorem adjInertia_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjInertia =
      (G.adjPosEigenvalueCount, G.adjNegEigenvalueCount, G.adjZeroEigenvalueCount) :=
  rfl

/-- The edgeless graph `⊥` has zero strictly positive adjacency eigenvalues. -/
@[simp]
theorem adjPosEigenvalueCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjPosEigenvalueCount = 0 := by
  rw [adjPosEigenvalueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [adjEigenvalues_bot_entry]
  exact lt_irrefl 0

/-- The edgeless graph `⊥` has zero strictly negative adjacency eigenvalues. -/
@[simp]
theorem adjNegEigenvalueCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjNegEigenvalueCount = 0 := by
  rw [adjNegEigenvalueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [adjEigenvalues_bot_entry]
  exact lt_irrefl 0

/-- All `|V|` adjacency eigenvalues of the edgeless graph `⊥` equal `0`. -/
@[simp]
theorem adjZeroEigenvalueCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjZeroEigenvalueCount = Fintype.card V := by
  rw [adjZeroEigenvalueCount_def, Finset.filter_true_of_mem fun i _ ↦ adjEigenvalues_bot_entry i,
    Finset.card_univ, Fintype.card_fin]

/-- The adjacency inertia of the edgeless graph `⊥` is `(0, 0, |V|)`. -/
@[simp]
theorem adjInertia_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjInertia = (0, 0, Fintype.card V) := by
  rw [adjInertia_def, adjPosEigenvalueCount_bot, adjNegEigenvalueCount_bot,
    adjZeroEigenvalueCount_bot]

/-- Graph isomorphisms preserve `SimpleGraph.adjPosEigenvalueCount`. -/
theorem Iso.adjPosEigenvalueCount_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.adjPosEigenvalueCount = H.adjPosEigenvalueCount :=
  card_filter_adjEigenvalues_iso e (fun x ↦ 0 < x)

/-- Graph isomorphisms preserve `SimpleGraph.adjNegEigenvalueCount`. -/
theorem Iso.adjNegEigenvalueCount_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.adjNegEigenvalueCount = H.adjNegEigenvalueCount :=
  card_filter_adjEigenvalues_iso e (fun x ↦ x < 0)

/-- Graph isomorphisms preserve `SimpleGraph.adjZeroEigenvalueCount`. -/
theorem Iso.adjZeroEigenvalueCount_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.adjZeroEigenvalueCount = H.adjZeroEigenvalueCount :=
  card_filter_adjEigenvalues_iso e (fun x ↦ x = 0)

/-- Graph isomorphisms preserve `SimpleGraph.adjInertia`. -/
theorem Iso.adjInertia_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.adjInertia = H.adjInertia := by
  rw [adjInertia_def, adjInertia_def, e.adjPosEigenvalueCount_eq, e.adjNegEigenvalueCount_eq,
    e.adjZeroEigenvalueCount_eq]

/-- The positive, negative, and zero adjacency eigenvalue counts partition `Fintype.card V`. -/
theorem adjPosEigenvalueCount_add_neg_add_zero_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjPosEigenvalueCount + G.adjNegEigenvalueCount + G.adjZeroEigenvalueCount =
      Fintype.card V := by
  rw [adjPosEigenvalueCount_def, adjNegEigenvalueCount_def, adjZeroEigenvalueCount_def]
  have h1 :
      #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} +
        #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} =
        #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≠ 0} := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith)]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt]
    exact or_comm
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V)))) (p := fun i ↦ G.adjEigenvalues i ≠ 0)
  simp only [not_not, Finset.card_univ, Fintype.card_fin] at hpart
  rw [h1, hpart]

/-- A finite simple graph has a strictly positive adjacency eigenvalue if and only if it has at
least one edge. -/
theorem adjPosEigenvalueCount_pos_iff_card_edgeFinset_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.adjPosEigenvalueCount ↔ 0 < G.edgeFinset.card := by
  constructor
  · intro hpos
    by_contra h0
    have hedges : G.edgeFinset.card = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hedges)
    subst hbot
    rw [adjPosEigenvalueCount_bot] at hpos
    exact lt_irrefl 0 hpos
  · intro hE
    by_contra h0
    have hle0 : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ≤ 0 := by
      intro i
      by_contra! hgt
      have hcard : 0 < G.adjPosEigenvalueCount :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
      exact h0 hcard
    have hsum0 : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
    have heq0 : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := fun i ↦
      le_antisymm (hle0 i) (by
        have h := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hle0 j).mp hsum0 i
          (Finset.mem_univ i)
        exact h.ge)
    have hsq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    simp [heq0] at hsq
    simp [hsq] at hE

/-- A finite simple graph has a strictly negative adjacency eigenvalue if and only if it has at
least one edge. -/
theorem adjNegEigenvalueCount_pos_iff_card_edgeFinset_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.adjNegEigenvalueCount ↔ 0 < G.edgeFinset.card := by
  constructor
  · intro hpos
    by_contra h0
    have hedges : G.edgeFinset.card = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hedges)
    subst hbot
    rw [adjNegEigenvalueCount_bot] at hpos
    exact lt_irrefl 0 hpos
  · intro hE
    by_contra h0
    have hge0 : ∀ i : Fin (Fintype.card V), 0 ≤ G.adjEigenvalues i := by
      intro i
      by_contra! hlt
      have hcard : 0 < G.adjNegEigenvalueCount :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
      exact h0 hcard
    have hsum0 : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
    have heq0 : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge0 j).mp hsum0 i (Finset.mem_univ i)
    have hsq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    simp [heq0] at hsq
    simp [hsq] at hE

/-- Antitone prefix characterization of strictly positive adjacency eigenvalues:
`i.1 < G.adjPosEigenvalueCount ↔ 0 < G.adjEigenvalues i`. -/
theorem lt_adjPosEigenvalueCount_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    i.val < G.adjPosEigenvalueCount ↔ 0 < G.adjEigenvalues i := by
  rw [adjPosEigenvalueCount_def]
  exact Tuple.lt_card_gt_iff_apply_gt_of_antitone G.adjEigenvalues_antitone
    (j := i) (a := (0 : ℝ))

/-- Antitone suffix characterization of strictly negative adjacency eigenvalues:
`Fintype.card V - G.adjNegEigenvalueCount ≤ i.1 ↔ G.adjEigenvalues i < 0`. -/
theorem sub_adjNegEigenvalueCount_le_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    Fintype.card V - G.adjNegEigenvalueCount ≤ i.val ↔ G.adjEigenvalues i < 0 := by
  let g : Fin (Fintype.card V) → ℝ := fun k ↦ -G.adjEigenvalues k.rev
  have hg : Antitone g := fun a b hab ↦
    neg_le_neg (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab))
  have hcard : #{k : Fin (Fintype.card V) | 0 < g k} = G.adjNegEigenvalueCount := by
    rw [adjNegEigenvalueCount_def]
    refine Finset.card_equiv Fin.revPerm ?_
    intro k
    simp [g]
  have hlt := Tuple.lt_card_gt_iff_apply_gt_of_antitone hg (j := i.rev) (a := (0 : ℝ))
  have hneg_le : G.adjNegEigenvalueCount ≤ Fintype.card V := by
    rw [adjNegEigenvalueCount_def]
    simpa using Finset.card_le_univ (Finset.univ.filter fun k ↦ G.adjEigenvalues k < 0)
  have hidx : i.rev.val < G.adjNegEigenvalueCount ↔
      Fintype.card V - G.adjNegEigenvalueCount ≤ i.val := by
    simp only [Fin.val_rev]
    have hi := i.isLt
    omega
  rw [hcard] at hlt
  have h0 : 0 < g i.rev ↔ G.adjEigenvalues i < 0 := by
    simp [g]
  exact hidx.symm.trans (hlt.trans h0)

/-- On any nonempty finite vertex type, the largest adjacency eigenvalue of the complete graph `⊤`
is `Fintype.card V - 1`. -/
theorem adjEigenvalues_top_zero [Nonempty V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjEigenvalues ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) - 1 := by
  rw [← (⊤ : SimpleGraph V).adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_top]

/-- Every non-leading adjacency eigenvalue of the complete graph `⊤` equals `-1`. -/
theorem adjEigenvalues_top_of_pos [DecidableRel (⊤ : SimpleGraph V).Adj]
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    (⊤ : SimpleGraph V).adjEigenvalues i = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_trans hi i.isLt)
  simp [adjEigenvalues_top_formula, hi.ne']

/-- The number of strictly positive adjacency eigenvalues of the complete graph `⊤` is `1` when
`2 ≤ Fintype.card V` and `0` otherwise. -/
theorem adjPosEigenvalueCount_top [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjPosEigenvalueCount = if 2 ≤ Fintype.card V then 1 else 0 := by
  rw [adjPosEigenvalueCount_def]
  split_ifs with h2
  · have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        0 < (⊤ : SimpleGraph V).adjEigenvalues i) = {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hpos
        by_contra hne
        have hi : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
        rw [adjEigenvalues_top_of_pos hi] at hpos
        linarith
      · rintro rfl
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        rw [adjEigenvalues_top_zero]
        have h2r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
        linarith
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hlt2 : Fintype.card V < 2 := Nat.lt_of_not_ge h2
    have hcard1 : Fintype.card V = 1 := by have := i.isLt; omega
    have hi0 : i.val = 0 := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hieq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rw [hieq, adjEigenvalues_top_zero, hcard1]
    norm_num

/-- The number of strictly negative adjacency eigenvalues of the complete graph `⊤` is
`Fintype.card V - 1`. -/
theorem adjNegEigenvalueCount_top [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjNegEigenvalueCount = Fintype.card V - 1 := by
  rw [adjNegEigenvalueCount_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [Finset.eq_empty_of_isEmpty, h0]
  · have : Nonempty V := Fintype.card_pos_iff.mp hpos
    let i₀ : Fin (Fintype.card V) := ⟨0, hpos⟩
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        (⊤ : SimpleGraph V).adjEigenvalues i < 0) = Finset.univ.erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and, and_true]
      constructor
      · intro hlt heq
        subst heq
        rw [adjEigenvalues_top_zero] at hlt
        have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hpos
        linarith
      · intro hne
        have hi : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        rw [adjEigenvalues_top_of_pos hi]
        norm_num
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

/-- **Cauchy interlacing lower bound for non-complete graphs**: if `2 ≤ Fintype.card V` and
`G ≠ ⊤`, then the second largest adjacency eigenvalue satisfies
`0 ≤ G.adjEigenvalues ⟨1, by omega⟩`. -/
theorem adjEigenvalues_one_nonneg_of_ne_top {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    0 ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
  have hnot_all : ¬ ∀ u v : V, u ≠ v → G.Adj u v := fun h ↦ hne (G.eq_top_iff_forall_ne_adj.mpr h)
  push Not at hnot_all
  obtain ⟨u, v, huv, hnadj⟩ := hnot_all
  let f : Fin 2 ↪ V :=
    { toFun := fun i ↦ if i = 0 then u else v
      inj' := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hf0 : f 0 = u := rfl
  have hf1 : f 1 = v := rfl
  let B : Matrix (Fin 2) (Fin 2) ℝ := (G.adjMatrix ℝ).submatrix f f
  have hB_zero : B = Matrix.diagonal (fun _ : Fin 2 ↦ (0 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [B, hf0]
    · simp [B, hf0, hf1, adjMatrix_apply, hnadj]
    · simp [B, hf0, hf1, adjMatrix_apply, show ¬ G.Adj v u from fun h ↦ hnadj h.symm]
    · simp [B, hf1]
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have hinter := Matrix.Interlaces.submatrix hA f
  have hle := hinter.eigenvaluesInc_le ⟨0, by decide⟩
  have hB_diag_h : (Matrix.diagonal (fun _ : Fin 2 ↦ (0 : ℝ))).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have hB_eig : (hA.submatrix f).eigenvaluesInc ⟨0, by decide⟩ = 0 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hB_zero (hA.submatrix f) hB_diag_h]
    exact Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (d := fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ _ _ ↦ le_rfl) hB_diag_h ⟨0, by decide⟩
  have hA_eig : hA.eigenvaluesInc
      ⟨0 + (Fintype.card V - Fintype.card (Fin 2)), by simp; omega⟩ =
      G.adjEigenvalues ⟨1, by omega⟩ := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, adjEigenvalues_def]
    congr 1
    ext
    simp only [Fin.val_rev, Fintype.card_fin]
    omega
  rw [hB_eig, hA_eig] at hle
  exact hle

end AdjacencyInertia

/-! ### 2. Top-$k$ Adjacency Eigenvalue Square Sums and Normalized Square Sums -/

section SquareSums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of squares of the `k` largest real adjacency eigenvalues of a finite simple graph `G`:
`S_k(G) = ∑_{i < k} λ_i(G)^2`. -/
noncomputable def adjSqSum (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card V) with i.val < k, G.adjEigenvalues i ^ 2

/-- Definitional unfolding of `SimpleGraph.adjSqSum`. -/
theorem adjSqSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.adjSqSum k =
      ∑ i : Fin (Fintype.card V) with i.val < k, G.adjEigenvalues i ^ 2 :=
  rfl

/-- The edge-normalized top-`k` adjacency eigenvalue square sum of a finite simple graph `G`:
`Λ_k(G) = S_k(G) / |E(G)|` (totalized to `0` when `|E(G)| = 0`). -/
noncomputable def adjNormalizedSqSum (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  G.adjSqSum k / (G.edgeFinset.card : ℝ)

/-- Definitional unfolding of `SimpleGraph.adjNormalizedSqSum`. -/
theorem adjNormalizedSqSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.adjNormalizedSqSum k = G.adjSqSum k / (G.edgeFinset.card : ℝ) :=
  rfl

/-- Totalized-value guard: `G.adjNormalizedSqSum k = 0` whenever `G.edgeFinset.card = 0`. -/
theorem adjNormalizedSqSum_of_card_edgeFinset_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.card = 0) (k : ℕ) :
    G.adjNormalizedSqSum k = 0 := by
  rw [adjNormalizedSqSum_def, hE, Nat.cast_zero, div_zero]

/-- The top-`0` adjacency eigenvalue square sum vanishes. -/
@[simp]
theorem adjSqSum_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSqSum 0 = 0 := by
  simp [adjSqSum_def]

/-- The edgeless graph `⊥` has `adjSqSum k = 0`. -/
@[simp]
theorem adjSqSum_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (k : ℕ) :
    (⊥ : SimpleGraph V).adjSqSum k = 0 := by
  rw [adjSqSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [adjEigenvalues_bot_entry, zero_pow (by decide)]

/-- The normalized top-`0` adjacency eigenvalue square sum vanishes. -/
@[simp]
theorem adjNormalizedSqSum_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjNormalizedSqSum 0 = 0 := by
  rw [adjNormalizedSqSum_def, adjSqSum_zero, zero_div]

/-- The edgeless graph `⊥` has `adjNormalizedSqSum k = 0`. -/
@[simp]
theorem adjNormalizedSqSum_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (k : ℕ) :
    (⊥ : SimpleGraph V).adjNormalizedSqSum k = 0 := by
  rw [adjNormalizedSqSum_def, adjSqSum_bot, zero_div]

/-- `G.adjSqSum k` is always nonnegative. -/
theorem adjSqSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    0 ≤ G.adjSqSum k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `G.adjNormalizedSqSum k` is always nonnegative. -/
theorem adjNormalizedSqSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    0 ≤ G.adjNormalizedSqSum k :=
  div_nonneg (G.adjSqSum_nonneg k) (Nat.cast_nonneg _)

/-- `G.adjSqSum` is monotone in `k`. -/
theorem adjSqSum_mono (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone G.adjSqSum := by
  intro _ _ hle
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Nat.lt_of_lt_of_le hi hle

/-- `G.adjNormalizedSqSum` is monotone in `k`. -/
theorem adjNormalizedSqSum_mono (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone G.adjNormalizedSqSum := fun _ _ hle ↦
  div_le_div_of_nonneg_right (G.adjSqSum_mono hle) (Nat.cast_nonneg _)

/-- On a nonempty finite vertex type, `G.adjSqSum 1 = G.adjSpectralRadius ^ 2`. -/
theorem adjSqSum_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSqSum 1 = G.adjSpectralRadius ^ 2 := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < 1) =
      {⟨0, Fintype.card_pos⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [adjSqSum_def, hfilt, Finset.sum_singleton, G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- On a finite vertex type of cardinality at least `2`,
`G.adjSqSum 2 = G.adjEigenvalues 0 ^ 2 + G.adjEigenvalues 1 ^ 2`. -/
theorem adjSqSum_two (G : SimpleGraph V) [DecidableRel G.Adj] (h : 2 ≤ Fintype.card V) :
    G.adjSqSum 2 =
      G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < 2) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [adjSqSum_def, hfilt, Finset.sum_pair (by simp [Fin.ext_iff])]

/-- The top-`k` adjacency eigenvalue square sum is bounded above by `2 * #G.edgeFinset`. -/
theorem adjSqSum_le_two_mul_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.adjSqSum k ≤ 2 * (G.edgeFinset.card : ℝ) := by
  rw [adjSqSum_def, ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- The normalized top-`k` adjacency eigenvalue square sum is universally bounded above by `2`. -/
theorem adjNormalizedSqSum_le_two (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.adjNormalizedSqSum k ≤ 2 := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hm_pos
  · rw [G.adjNormalizedSqSum_of_card_edgeFinset_eq_zero hm0]
    norm_num
  · rw [adjNormalizedSqSum_def, div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    exact G.adjSqSum_le_two_mul_card_edgeFinset k

/-- Graph isomorphisms preserve `SimpleGraph.adjSqSum`. -/
theorem Iso.adjSqSum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.adjSqSum k = H.adjSqSum k := by
  rw [adjSqSum_def, adjSqSum_def, e.adjEigenvalues_eq]
  let φ : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr (Fintype.card_congr e.toEquiv)
  refine Finset.sum_bij (fun i _ ↦ φ i) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i hi
    simpa [φ] using hi
  · intro i _ j _ hij
    exact φ.injective hij
  · intro j hj
    refine ⟨φ.symm j, ?_, by simp⟩
    simpa [φ] using hj

/-- Graph isomorphisms preserve `SimpleGraph.adjNormalizedSqSum`. -/
theorem Iso.adjNormalizedSqSum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.adjNormalizedSqSum k = H.adjNormalizedSqSum k := by
  rw [adjNormalizedSqSum_def, adjNormalizedSqSum_def, e.adjSqSum_eq k, e.card_edgeFinset_eq]

end SquareSums

/-! ### 3. Nikiforov's Theorem (2002) for `Λ_1(G)` -/

section NikiforovTheorem

/-- Every finite simple graph `G` is `K_{ω(G)+1}`-free (`G.CliqueFree (G.cliqueNum + 1)`). -/
theorem cliqueFree_cliqueNum_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro s hs
  have hle := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at hle
  omega

/-- Every finite simple graph with at least one edge has clique number at least `2`. -/
theorem two_le_cliqueNum_of_card_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    2 ≤ G.cliqueNum := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hE
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ huv
    simpa [Finset.card_pair huv.ne] using hcl.card_le_cliqueNum

/-- **Nikiforov's Theorem (2002)**: for every finite simple graph `G` (including empty and edgeless
graphs), `G.adjNormalizedSqSum 1 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))`. -/
theorem adjNormalizedSqSum_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjNormalizedSqSum 1 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ)) := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hm_pos
  · rw [G.adjNormalizedSqSum_of_card_edgeFinset_eq_zero hm0]
    exact mul_nonneg zero_le_two (one_sub_one_div_nat_nonneg G.cliqueNum)
  · obtain ⟨e, he⟩ := Finset.card_pos.mp hm_pos
    have : Nonempty V := by
      induction e using Sym2.ind with
      | _ u _ => exact ⟨u⟩
    have hω : 1 ≤ G.cliqueNum := le_trans (by decide : 1 ≤ 2)
      (two_le_cliqueNum_of_card_edgeFinset_pos hm_pos)
    have hnik := (cliqueFree_cliqueNum_add_one G).adjSpectralRadius_sq_le hω
    have hm_real : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hm_pos
    rw [adjNormalizedSqSum_def, G.adjSqSum_one, div_le_iff₀ hm_real]
    linarith

end NikiforovTheorem

/-! ### 4. Canonical Open Square-Sum Conjectures and Standard Lean axioms Consequences / Witnesses
-/

section OpenConjectures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Object-wise **Bollobás–Nikiforov predicate**: a finite simple graph `G` satisfies the
Bollobás–Nikiforov inequality if `G ≠ ⊤` implies
`G.adjNormalizedSqSum 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))`. -/
def BollobasNikiforovAt (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G ≠ ⊤ → G.adjNormalizedSqSum 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))

/-- Definitional unfolding of `SimpleGraph.BollobasNikiforovAt`. -/
theorem bollobasNikiforovAt_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.BollobasNikiforovAt =
      (G ≠ ⊤ → G.adjNormalizedSqSum 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))) :=
  rfl

/-- Logical characterization of `SimpleGraph.BollobasNikiforovAt`. -/
@[simp, grind =]
theorem bollobasNikiforovAt_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.BollobasNikiforovAt ↔
      (G ≠ ⊤ → G.adjNormalizedSqSum 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))) :=
  Iff.rfl

/-- **Bollobás–Nikiforov Conjecture (2007)** (open): every non-complete finite simple graph `G`
satisfies `G.adjNormalizedSqSum 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))`. -/
def BollobasNikiforovConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.BollobasNikiforovAt

/-- Definitional unfolding of `SimpleGraph.BollobasNikiforovConjecture`. -/
theorem bollobasNikiforovConjecture_def :
    BollobasNikiforovConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.BollobasNikiforovAt :=
  rfl

/-- Object-wise **Elphick–Linz–Wocjan predicate**: a finite simple graph `G` satisfies the
Elphick–Linz–Wocjan square-sum inequality if
`G.adjNormalizedSqSum (min G.adjPosEigenvalueCount G.cliqueNum) ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))`.
-/
def ElphickLinzWocjanAt (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.adjNormalizedSqSum (min G.adjPosEigenvalueCount G.cliqueNum) ≤
    2 * (1 - 1 / (G.cliqueNum : ℝ))

/-- Definitional unfolding of `SimpleGraph.ElphickLinzWocjanAt`. -/
theorem elphickLinzWocjanAt_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.ElphickLinzWocjanAt =
      (G.adjNormalizedSqSum (min G.adjPosEigenvalueCount G.cliqueNum) ≤
        2 * (1 - 1 / (G.cliqueNum : ℝ))) :=
  rfl

/-- Logical characterization of `SimpleGraph.ElphickLinzWocjanAt`. -/
@[simp, grind =]
theorem elphickLinzWocjanAt_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.ElphickLinzWocjanAt ↔
      G.adjNormalizedSqSum (min G.adjPosEigenvalueCount G.cliqueNum) ≤
        2 * (1 - 1 / (G.cliqueNum : ℝ)) :=
  Iff.rfl

/-- **Elphick–Linz–Wocjan Conjecture (2016)** (open): every finite simple graph `G` satisfies
`G.adjNormalizedSqSum (min G.adjPosEigenvalueCount G.cliqueNum) ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ))`.
-/
def ElphickLinzWocjanConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.ElphickLinzWocjanAt

/-- Definitional unfolding of `SimpleGraph.ElphickLinzWocjanConjecture`. -/
theorem elphickLinzWocjanConjecture_def :
    ElphickLinzWocjanConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.ElphickLinzWocjanAt :=
  rfl

/-- Graph isomorphisms preserve `SimpleGraph.BollobasNikiforovAt`. -/
theorem Iso.bollobasNikiforovAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.BollobasNikiforovAt ↔ H.BollobasNikiforovAt := by
  rw [SimpleGraph.bollobasNikiforovAt_iff G, SimpleGraph.bollobasNikiforovAt_iff H,
    ne_eq, ne_eq, not_iff_not.mpr (iso_eq_top_iff e), e.adjNormalizedSqSum_eq 2,
    iso_cliqueNum_eq e]

/-- Graph isomorphisms preserve `SimpleGraph.ElphickLinzWocjanAt`. -/
theorem Iso.elphickLinzWocjanAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.ElphickLinzWocjanAt ↔ H.ElphickLinzWocjanAt := by
  rw [SimpleGraph.elphickLinzWocjanAt_iff G, SimpleGraph.elphickLinzWocjanAt_iff H,
    e.adjPosEigenvalueCount_eq, iso_cliqueNum_eq e, e.adjNormalizedSqSum_eq]

/-- Instantiates `SimpleGraph.BollobasNikiforovConjecture` at any finite simple graph `G` on an
arbitrary `[Fintype V] [DecidableEq V]` vertex type. -/
theorem BollobasNikiforovConjecture.at (h : BollobasNikiforovConjecture)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.BollobasNikiforovAt := by
  classical
  let e := Fintype.equivFin V
  let instDec : DecidableRel (G.map e.toEmbedding).Adj := Classical.decRel _
  let iso : G ≃g G.map e.toEmbedding := isoMapEquiv G e
  exact (@Iso.bollobasNikiforovAt_iff _ _ _ _ _ _ G (G.map e.toEmbedding) _ instDec iso).mpr
    (@h (Fintype.card V) (G.map e.toEmbedding) instDec)

/-- Instantiates `SimpleGraph.ElphickLinzWocjanConjecture` at any finite simple graph `G` on an
arbitrary `[Fintype V] [DecidableEq V]` vertex type. -/
theorem ElphickLinzWocjanConjecture.at (h : ElphickLinzWocjanConjecture)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.ElphickLinzWocjanAt := by
  classical
  let e := Fintype.equivFin V
  let instDec : DecidableRel (G.map e.toEmbedding).Adj := Classical.decRel _
  let iso : G ≃g G.map e.toEmbedding := isoMapEquiv G e
  exact (@Iso.elphickLinzWocjanAt_iff _ _ _ _ _ _ G (G.map e.toEmbedding) _ instDec iso).mpr
    (@h (Fintype.card V) (G.map e.toEmbedding) instDec)

end OpenConjectures

section UnconditionalAndConditionalResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite simple graph with at most one strictly positive adjacency eigenvalue satisfies
`SimpleGraph.ElphickLinzWocjanAt` unconditionally by Nikiforov's theorem. -/
theorem elphickLinzWocjanAt_of_adjPosEigenvalueCount_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpos : G.adjPosEigenvalueCount ≤ 1) :
    G.ElphickLinzWocjanAt := by
  rw [elphickLinzWocjanAt_iff]
  exact (G.adjNormalizedSqSum_mono ((min_le_left _ _).trans hpos)).trans
    G.adjNormalizedSqSum_one_le

/-- Every finite simple graph with at most one strictly positive adjacency eigenvalue satisfies
`SimpleGraph.BollobasNikiforovAt` unconditionally, combining Cauchy interlacing for non-complete
graphs with Nikiforov's theorem. -/
theorem bollobasNikiforovAt_of_adjPosEigenvalueCount_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpos : G.adjPosEigenvalueCount ≤ 1) :
    G.BollobasNikiforovAt := by
  rw [bollobasNikiforovAt_iff]
  intro hne
  have hcard : 2 ≤ Fintype.card V := by
    by_contra! hlt
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    exact hne (G.eq_top_iff_forall_ne_adj.mpr fun u v huv ↦ absurd (Subsingleton.elim u v) huv)
  have hnn : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hnp : ¬ (1 < G.adjPosEigenvalueCount) := Nat.not_lt.mpr hpos
  have hle0 : G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 :=
    not_lt.mp ((mt (G.lt_adjPosEigenvalueCount_iff ⟨1, by omega⟩).mpr) hnp)
  have h1 : G.adjEigenvalues ⟨1, by omega⟩ = 0 := le_antisymm hle0 hnn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsq2 : G.adjSqSum 2 = G.adjSqSum 1 := by
    rw [G.adjSqSum_two hcard, h1, zero_pow (by decide), add_zero, G.adjSqSum_one,
      G.adjSpectralRadius_eq_adjEigenvalues_zero]
  have hnorm2 : G.adjNormalizedSqSum 2 = G.adjNormalizedSqSum 1 := by
    rw [adjNormalizedSqSum_def, adjNormalizedSqSum_def, hsq2]
  rw [hnorm2]
  exact G.adjNormalizedSqSum_one_le

/-- **Conditional reduction (under standard Lean axioms)**: for every finite simple graph `G`,
`G.ElphickLinzWocjanAt` implies `G.BollobasNikiforovAt`. -/
theorem ElphickLinzWocjanAt.bollobasNikiforovAt {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.ElphickLinzWocjanAt) : G.BollobasNikiforovAt := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hm_pos
  · rw [bollobasNikiforovAt_iff]
    intro _
    rw [G.adjNormalizedSqSum_of_card_edgeFinset_eq_zero hm0]
    exact mul_nonneg zero_le_two (one_sub_one_div_nat_nonneg G.cliqueNum)
  · rcases le_or_gt G.adjPosEigenvalueCount 1 with hle1 | hge2
    · exact bollobasNikiforovAt_of_adjPosEigenvalueCount_le_one hle1
    · rw [bollobasNikiforovAt_iff]
      intro _
      have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_card_edgeFinset_pos hm_pos
      have hmin : 2 ≤ min G.adjPosEigenvalueCount G.cliqueNum := le_min hge2 hω
      exact (G.adjNormalizedSqSum_mono hmin).trans ((elphickLinzWocjanAt_iff G).mp h)

/-- **Conditional implication (under standard Lean axioms)**: the Elphick–Linz–Wocjan conjecture
  implies the
Bollobás–Nikiforov conjecture. -/
theorem elphickLinzWocjanConjecture_imp_bollobasNikiforovConjecture
    (h : ElphickLinzWocjanConjecture) : BollobasNikiforovConjecture :=
  fun n G _ ↦ (h n G).bollobasNikiforovAt

/-- Every finite complete graph `⊤` satisfies `SimpleGraph.ElphickLinzWocjanAt`. -/
theorem elphickLinzWocjanAt_top [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).ElphickLinzWocjanAt := by
  refine elphickLinzWocjanAt_of_adjPosEigenvalueCount_le_one ?_
  rw [adjPosEigenvalueCount_top]
  split_ifs <;> omega

/-- Every finite edgeless graph `⊥` satisfies `SimpleGraph.ElphickLinzWocjanAt`. -/
theorem elphickLinzWocjanAt_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).ElphickLinzWocjanAt :=
  elphickLinzWocjanAt_of_adjPosEigenvalueCount_le_one (by simp)

/-- Every finite edgeless graph `⊥` satisfies `SimpleGraph.BollobasNikiforovAt`. -/
theorem bollobasNikiforovAt_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).BollobasNikiforovAt := by
  rw [bollobasNikiforovAt_iff]
  intro _
  rw [adjNormalizedSqSum_bot]
  exact mul_nonneg zero_le_two (one_sub_one_div_nat_nonneg _)

/-- **Sharpness of `G ≠ ⊤` in the Bollobás–Nikiforov conjecture**: the triangle `K₃`
(`⊤ : SimpleGraph (Fin 3)`) satisfies `Λ₂(K₃) = 5 / 3 > 4 / 3 = 2(1 - 1 / ω(K₃))`. -/
theorem not_bollobasNikiforov_ineq_top_fin_three :
    ¬ ((⊤ : SimpleGraph (Fin 3)).adjNormalizedSqSum 2 ≤
      2 * (1 - 1 / ((⊤ : SimpleGraph (Fin 3)).cliqueNum : ℝ))) := by
  have h0 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨0, by decide⟩ = 2 := by
    rw [adjEigenvalues_top_zero, Fintype.card_fin]
    norm_num
  have h1 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨1, by decide⟩ = -1 :=
    adjEigenvalues_top_of_pos (by decide)
  have hsq2 : (⊤ : SimpleGraph (Fin 3)).adjSqSum 2 = 5 := by
    rw [adjSqSum_two _ (by decide), h0, h1]
    norm_num
  have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hnorm2 : (⊤ : SimpleGraph (Fin 3)).adjNormalizedSqSum 2 = 5 / 3 := by
    rw [adjNormalizedSqSum_def, hsq2, hedges]
    norm_num
  have hω : (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3 := by simp
  rw [hnorm2, hω]
  norm_num

private lemma isRegularOfDegree_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2 := by
  classical
  intro v
  rw [← card_neighborFinset_eq_degree]
  rcases v with a | b
  · have hs : (completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset (.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z
      rcases z with z | z <;> simp
    rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hs : (completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset (.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext z
      rcases z with z | z <;> simp
    rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma adjSpectralRadius_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjSpectralRadius = 2 := by
  simpa using isRegularOfDegree_completeBipartite_fin_two_two.adjSpectralRadius_eq

private lemma card_edgeFinset_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).edgeFinset.card = 4 := by
  have hcb : (completeBipartiteGraph (Fin 2) (Fin 2)).IsCompleteBipartite :=
    isCompleteBipartite_completeBipartiteGraph
  have hsq := hcb.adjSpectralRadius_sq_eq_card_edgeFinset
  rw [adjSpectralRadius_completeBipartite_fin_two_two] at hsq
  have hcast : ((completeBipartiteGraph (Fin 2) (Fin 2)).edgeFinset.card : ℝ) = 4 := by
    linarith
  exact_mod_cast hcast

private lemma adjEigenvalues_completeBipartite_fin_two_two_one
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjEigenvalues ⟨1, by decide⟩ = 0 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have h0 : G.adjEigenvalues ⟨0, by decide⟩ = 2 := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero,
      adjSpectralRadius_completeBipartite_fin_two_two]
  have hbip : G.IsBipartite := isCompleteBipartite_completeBipartiteGraph.isBipartite
  have h3 : G.adjEigenvalues ⟨3, by decide⟩ = -2 := by
    have hrev := hbip.adjEigenvalues_rev ⟨0, by decide⟩
    have hidx : Fin.rev (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 2))) =
        ⟨3, by decide⟩ := by
      ext
      simp [Fin.rev]
    rw [hidx, h0] at hrev
    exact hrev
  have hsum_sq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  rw [card_edgeFinset_completeBipartite_fin_two_two] at hsum_sq
  have hfin : ∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)), G.adjEigenvalues i ^ 2 =
      G.adjEigenvalues ⟨0, by decide⟩ ^ 2 + G.adjEigenvalues ⟨1, by decide⟩ ^ 2 +
        G.adjEigenvalues ⟨2, by decide⟩ ^ 2 + G.adjEigenvalues ⟨3, by decide⟩ ^ 2 := by
    have heqv := Fintype.sum_equiv (finCongr (show Fintype.card (Fin 2 ⊕ Fin 2) = 4 by decide))
      (fun i ↦ G.adjEigenvalues i ^ 2)
      (fun i ↦ G.adjEigenvalues ⟨i.val, by simp [i.isLt]⟩ ^ 2)
      (fun _ ↦ rfl)
    rw [heqv, Fin.sum_univ_four]
    rfl
  rw [hfin, h0, h3] at hsum_sq
  norm_num at hsum_sq
  have hsq1 : G.adjEigenvalues ⟨1, by decide⟩ ^ 2 = 0 := by
    nlinarith [sq_nonneg (G.adjEigenvalues ⟨1, by decide⟩),
      sq_nonneg (G.adjEigenvalues ⟨2, by decide⟩)]
  exact sq_eq_zero_iff.mp hsq1

private lemma adjPosEigenvalueCount_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjPosEigenvalueCount = 1 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have h1 : G.adjEigenvalues ⟨1, by decide⟩ = 0 :=
    adjEigenvalues_completeBipartite_fin_two_two_one
  have hle1 : (completeBipartiteGraph (Fin 2) (Fin 2)).adjPosEigenvalueCount ≤ 1 := by
    by_contra! hgt
    have hlt := (G.lt_adjPosEigenvalueCount_iff ⟨1, by decide⟩).mp hgt
    linarith
  have hge1 : 1 ≤ (completeBipartiteGraph (Fin 2) (Fin 2)).adjPosEigenvalueCount := by
    rw [Nat.succ_le_iff, adjPosEigenvalueCount_pos_iff_card_edgeFinset_pos,
      card_edgeFinset_completeBipartite_fin_two_two]
    decide
  omega

/-- `C₄ = K_{2,2}` is not complete (`completeBipartiteGraph (Fin 2) (Fin 2) ≠ ⊤`), showing that the
positive witness `bollobasNikiforovAt_completeBipartite_fin_two_two` is non-vacuous. -/
theorem completeBipartiteGraph_fin_two_two_ne_top :
    completeBipartiteGraph (Fin 2) (Fin 2) ≠ ⊤ := by
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inl 1) := by decide
  rw [← h] at hadj
  simp at hadj

/-- The clique number of `C₄ = K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)`) is `2`. -/
theorem cliqueNum_completeBipartite_fin_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).cliqueNum = 2 := by
  classical
  have hge : 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 2)).cliqueNum :=
    two_le_cliqueNum_of_card_edgeFinset_pos
      (card_edgeFinset_completeBipartite_fin_two_two ▸ by decide)
  have hle : (completeBipartiteGraph (Fin 2) (Fin 2)).cliqueNum ≤ 2 := by
    have hcf := isCompleteBipartite_completeBipartiteGraph (α := Fin 2) (β := Fin 2)
      |>.cliqueFree_three
    obtain ⟨s, hs⟩ := (completeBipartiteGraph (Fin 2) (Fin 2)).exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hs.card_eq ▸ hgt)
    exact hcf t ⟨hs.isClique.subset hts, ht⟩
  omega

/-- On `C₄ = K_{2,2}`, the normalized top-`1` adjacency eigenvalue square sum equals `1`. -/
theorem adjNormalizedSqSum_completeBipartite_fin_two_two_one
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjNormalizedSqSum 1 = 1 := by
  rw [adjNormalizedSqSum_def, adjSqSum_one, adjSpectralRadius_completeBipartite_fin_two_two,
    card_edgeFinset_completeBipartite_fin_two_two]
  norm_num

/-- On `C₄ = K_{2,2}`, the normalized top-`2` adjacency eigenvalue square sum equals `1`. -/
theorem adjNormalizedSqSum_completeBipartite_fin_two_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjNormalizedSqSum 2 = 1 := by
  have h0 : (completeBipartiteGraph (Fin 2) (Fin 2)).adjEigenvalues ⟨0, by decide⟩ = 2 := by
    rw [← (completeBipartiteGraph (Fin 2) (Fin 2)).adjSpectralRadius_eq_adjEigenvalues_zero,
      adjSpectralRadius_completeBipartite_fin_two_two]
  have h1 := adjEigenvalues_completeBipartite_fin_two_two_one
  rw [adjNormalizedSqSum_def, adjSqSum_two _ (by decide), h0, h1,
    card_edgeFinset_completeBipartite_fin_two_two]
  norm_num

/-- **Nontrivial positive witness (`C₄ = K_{2,2}`)**: `completeBipartiteGraph (Fin 2) (Fin 2)`
satisfies `SimpleGraph.BollobasNikiforovAt`. -/
theorem bollobasNikiforovAt_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).BollobasNikiforovAt :=
  bollobasNikiforovAt_of_adjPosEigenvalueCount_le_one
    adjPosEigenvalueCount_completeBipartite_fin_two_two.le

/-- **Nontrivial positive witness (`C₄ = K_{2,2}`)**: `completeBipartiteGraph (Fin 2) (Fin 2)`
satisfies `SimpleGraph.ElphickLinzWocjanAt`. -/
theorem elphickLinzWocjanAt_completeBipartite_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).ElphickLinzWocjanAt :=
  elphickLinzWocjanAt_of_adjPosEigenvalueCount_le_one
    adjPosEigenvalueCount_completeBipartite_fin_two_two.le

end UnconditionalAndConditionalResults

end SimpleGraph
