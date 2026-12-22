/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranEditStability
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Cast

/-!
# Spectral Stability and Balanced Maximum Cuts Near Turán Graphs

Formalizes Nikiforov's spectral stability theorem and the balanced maximum-cut structure of graphs
close in symmetric-difference edit distance to a Turán graph.

## Main results

- `PaperLib.SimpleGraph.adjSpectralRadius_le_add_of_le_sup`: subadditivity `ρ(G) ≤ ρ(G₁) + ρ(G₂)`
  whenever `G ≤ G₁ ⊔ G₂`, proved via a unit nonnegative Perron eigenvector of `G`.
- `PaperLib.SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_free_adjSpectralRadius`:
  Nikiforov's spectral stability theorem (2009): for every finite graph `F` with chromatic number
  `r + 1` (`r ≥ 2`) and every `ε > 0`, there exist `δ > 0` and `N₀` such that every `F`-free
  finite graph `G` on `n ≥ N₀` vertices with `ρ(G) ≥ (1 - 1 / r - δ) * n` is within `ε * n ^ 2`
  edge edits of a graph isomorphic to `turanGraph n r`.
- `PaperLib.SimpleGraph.exists_maxCut_balanced_of_symmDiff_turanGraph_le`: any graph `G` within
  `ε * n ^ 2` edge edits of a Turán graph `T ≃g turanGraph n r` (with `r / 4 ≤ ε * n ^ 2`) admits
  a maximum `r`-cut partition whose vertices minimize internal degree, whose crossing graph `K`
  satisfies `#(G \ K) ≤ 2 * ε * n ^ 2` and `#(K \ G) ≤ ε * n ^ 2`, and whose part sizes deviate
  from `n / r` by at most `√(3 * ε) * n`.

## References

- V. Nikiforov, *Stability for large forbidden subgraphs*, J. Graph Theory 62 (2009), 362–368.
- P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 51–57.
* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

open Finset Matrix SimpleGraph
open scoped BigOperators symmDiff

namespace PaperLib.SimpleGraph

public section

/-! ### 1. Subadditivity of the Adjacency Spectral Radius -/

/-- If a finite simple graph `G` is a subgraph of the union `G₁ ⊔ G₂`, then its adjacency spectral
radius is bounded above by `G₁.adjSpectralRadius + G₂.adjSpectralRadius`. -/
theorem adjSpectralRadius_le_add_of_le_sup
    {V : Type*} [Fintype V] {G G₁ G₂ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G ≤ G₁ ⊔ G₂) :
    G.adjSpectralRadius ≤ G₁.adjSpectralRadius + G₂.adjSpectralRadius := by
  by_cases hV : Nonempty V
  · obtain ⟨y, hy_nn, hy_unit, hy_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have h_entry : ∀ u v : V,
        G.adjMatrix ℝ u v ≤ G₁.adjMatrix ℝ u v + G₂.adjMatrix ℝ u v := by
      intro u v
      simp only [adjMatrix_apply]
      by_cases hG : G.Adj u v
      · rcases h hG with h1 | h2
        · simp [hG, h1]
          split_ifs <;> norm_num
        · simp [hG, h2]
          split_ifs <;> norm_num
      · simp only [hG, ↓reduceIte]
        positivity
    have h_quad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤
        y ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ y) + y ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ y) := by
      simp only [dotProduct, mulVec]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (hy_nn u)
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (h_entry u v) (hy_nn v)
    have h_lhs : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius := by
      rw [hy_eig, dotProduct_smul, smul_eq_mul, hy_unit, mul_one]
    have h1 := G₁.adjSpectralRadius_dotProduct_mulVec_le y
    have h2 := G₂.adjSpectralRadius_dotProduct_mulVec_le y
    rw [hy_unit, mul_one] at h1 h2
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [adjSpectralRadius_isEmpty]

private lemma adjSpectralRadius_le_sqrt_two_mul_card_edgeFinset_aux
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) := by
  by_cases hV : Nonempty V
  · obtain ⟨y, _, hy_unit, hy_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hy_sq : ∑ v : V, y v ^ 2 = 1 := by
      simpa [dotProduct, sq] using hy_unit
    have hsq : G.adjSpectralRadius ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
      have h_lhs : G.adjSpectralRadius ^ 2 = ∑ u : V, ((G.adjMatrix ℝ *ᵥ y) u) ^ 2 := by
        calc G.adjSpectralRadius ^ 2
            = G.adjSpectralRadius ^ 2 * ∑ u : V, y u ^ 2 := by rw [hy_sq, mul_one]
          _ = ∑ u : V, (G.adjSpectralRadius * y u) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ (mul_pow _ _ 2).symm
          _ = ∑ u : V, ((G.adjMatrix ℝ *ᵥ y) u) ^ 2 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hu := congr_fun hy_eig u
              simpa [Pi.smul_apply, smul_eq_mul] using congrArg (· ^ 2) hu.symm
      have h_row : ∀ u : V, ((G.adjMatrix ℝ *ᵥ y) u) ^ 2 ≤ (G.degree u : ℝ) := by
        intro u
        have hcs : (∑ v : V, G.adjMatrix ℝ u v * y v) ^ 2 ≤
            (∑ v : V, (G.adjMatrix ℝ u v) ^ 2) * (∑ v : V, y v ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v ↦ G.adjMatrix ℝ u v) y
        have hdeg : ∑ v : V, (G.adjMatrix ℝ u v) ^ 2 = (G.degree u : ℝ) := by
          have h1 : ∑ v : V, (G.adjMatrix ℝ u v) ^ 2 =
              ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [adjMatrix_apply]
            split_ifs <;> norm_num
          rw [h1, Finset.sum_boole, ← card_neighborFinset_eq_degree]
          congr 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
        rw [hdeg, hy_sq, mul_one] at hcs
        simpa [mulVec, dotProduct] using hcs
      have hhand : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc G.adjSpectralRadius ^ 2
          = ∑ u : V, ((G.adjMatrix ℝ *ᵥ y) u) ^ 2 := h_lhs
        _ ≤ ∑ u : V, (G.degree u : ℝ) := Finset.sum_le_sum fun u _ ↦ h_row u
        _ = 2 * (#G.edgeFinset : ℝ) := hhand
    exact Real.le_sqrt_of_sq_le hsq
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [adjSpectralRadius_isEmpty]

/-! ### 2. Nikiforov's Spectral Stability Theorem -/

/-- **Nikiforov's Spectral Stability Theorem.** For every finite simple graph `F` with chromatic
number `r + 1` (`2 ≤ r`) and every `ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that every
`F`-free finite graph `G` on `n ≥ N₀` vertices with adjacency spectral radius at least
`(1 - 1 / r - δ) * n` is within `ε * n ^ 2` edge edits of a graph isomorphic to
`turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_free_adjSpectralRadius.{u, w}
    {W : Type w} [Finite W] (F : SimpleGraph W) {r : ℕ} (hr : 2 ≤ r)
    (hχ : F.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      F.Free G →
      (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
        (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h_inv_le : 1 / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_one_sub_pos : 0 < 1 - 1 / (r : ℝ) := by linarith
  obtain ⟨δ₁, hδ₁_pos, N₁, hES⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_free.{u, w} F hr1 hχ hε
  let c : ℝ := min (1 / 4) (δ₁ / 4)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_left _ _
  have hc_le_delta : c ≤ δ₁ / 4 := min_le_right _ _
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := (c / 2) ^ 2 / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₂, _, hRem⟩ := exists_cliqueFree_sub_of_free_ge.{u, w} F r hχ hη_pos
  refine ⟨δ, hδ_pos, max N₁ N₂, fun {V} _ _ G _ hn hfree hρ ↦ ?_⟩
  set n := Fintype.card V
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨G', decG', hG'_le, hG'_diff, hcf⟩ :=
    hRem G ((le_max_right N₁ N₂).trans hn) hfree
  let D : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ¬ G'.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 h.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩ }
  have h_sup : G ≤ G' ⊔ D := by
    intro u v huv
    by_cases h' : G'.Adj u v
    · exact Or.inl h'
    · exact Or.inr ⟨huv, h'⟩
  have hD_edges : D.edgeFinset = G.edgeFinset \ G'.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, Finset.mem_sdiff, mem_edgeSet, D]
  have hD_card : (#D.edgeFinset : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    rw [hD_edges]
    exact hG'_diff
  have hD_rho : D.adjSpectralRadius ≤ (c / 2) * (n : ℝ) := by
    calc D.adjSpectralRadius
        ≤ Real.sqrt (2 * (#D.edgeFinset : ℝ)) :=
          adjSpectralRadius_le_sqrt_two_mul_card_edgeFinset_aux D
      _ ≤ Real.sqrt (2 * (η * (n : ℝ) ^ 2)) := by
          apply Real.sqrt_le_sqrt
          linarith
      _ = Real.sqrt (((c / 2) * (n : ℝ)) ^ 2) := by
          congr 1
          dsimp only [η]
          ring
      _ = (c / 2) * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hG'_rho : (1 - 1 / (r : ℝ) - c) * (n : ℝ) ≤ G'.adjSpectralRadius := by
    have hadd := adjSpectralRadius_le_add_of_le_sup h_sup
    have h_id : (1 - 1 / (r : ℝ) - c) * (n : ℝ) =
        (1 - 1 / (r : ℝ) - δ) * (n : ℝ) - (c / 2) * (n : ℝ) := by
      dsimp only [δ]
      ring
    linarith
  have h_coeff_nonneg : 0 ≤ 1 - 1 / (r : ℝ) - c := by linarith
  have hG'_sq : ((1 - 1 / (r : ℝ) - c) * (n : ℝ)) ^ 2 ≤ G'.adjSpectralRadius ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_coeff_nonneg hn_nonneg) hG'_rho 2
  have hG'_turan := hcf.adjSpectralRadius_sq_le hr1
  have hE_le : (#G'.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    exact_mod_cast Finset.card_le_card (edgeFinset_mono hG'_le)
  have h_chain :
      ((1 - 1 / (r : ℝ) - c) * (n : ℝ)) ^ 2 ≤
        (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
    calc ((1 - 1 / (r : ℝ) - c) * (n : ℝ)) ^ 2
        ≤ G'.adjSpectralRadius ^ 2 := hG'_sq
      _ ≤ (1 - 1 / (r : ℝ)) * (2 * (#G'.edgeFinset : ℝ)) := hG'_turan
      _ ≤ (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by nlinarith
  have h_sq_ge :
      (1 - 1 / (r : ℝ)) * (1 - 1 / (r : ℝ) - δ₁) * (n : ℝ) ^ 2 ≤
        ((1 - 1 / (r : ℝ) - c) * (n : ℝ)) ^ 2 := by
    have h_alg :
        (1 - 1 / (r : ℝ)) * (1 - 1 / (r : ℝ) - δ₁) ≤ (1 - 1 / (r : ℝ) - c) ^ 2 := by
      nlinarith [sq_nonneg c]
    calc (1 - 1 / (r : ℝ)) * (1 - 1 / (r : ℝ) - δ₁) * (n : ℝ) ^ 2
        ≤ (1 - 1 / (r : ℝ) - c) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h_alg (sq_nonneg _)
      _ = ((1 - 1 / (r : ℝ) - c) * (n : ℝ)) ^ 2 := by ring
  have hE_sq : (1 - 1 / (r : ℝ) - δ₁) * ((n : ℝ) ^ 2 / 2) ≤ (#G.edgeFinset : ℝ) := by
    have hmul :
        (1 - 1 / (r : ℝ)) * ((1 - 1 / (r : ℝ) - δ₁) * (n : ℝ) ^ 2) ≤
          (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
      linarith
    have hcancel := le_of_mul_le_mul_left hmul h_one_sub_pos
    linarith
  have hE_choose :
      (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    by_cases hsign : 0 ≤ 1 - 1 / (r : ℝ) - δ₁
    · have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          have hdiv := Nat.mul_div_le (n * (n - 1)) 2
          calc 2 * (n * (n - 1) / 2)
              ≤ n * (n - 1) := by omega
            _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
            _ = n ^ 2 := (sq n).symm
        have hreal : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast hnat
        linarith
      exact (mul_le_mul_of_nonneg_left hchoose_le hsign).trans hE_sq
    · push Not at hsign
      have hnonpos : (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsign.le (Nat.cast_nonneg _)
      exact hnonpos.trans (Nat.cast_nonneg _)
  exact hES G ((le_max_left N₁ N₂).trans hn) hfree hE_choose

/-! ### 3. Balanced Maximum `r`-Cuts Near Turán Graphs -/

private def cutGraph {V : Type*} {r : ℕ} (c : V → Fin r) : SimpleGraph V where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelCutGraphAdj {V : Type*} {r : ℕ} (c : V → Fin r) :
    DecidableRel (cutGraph c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (c u ≠ c v))

private lemma cutGraph_cliqueFree {V : Type*} {r : ℕ} (c : V → Fin r) :
    (cutGraph c).CliqueFree (r + 1) := by
  let col : (cutGraph c).Coloring (Fin r) := Coloring.mk c (fun h ↦ h)
  exact col.colorable.cliqueFree (by simp)

private lemma cutGraph_edgeFinset_eq {V : Type*} [Fintype V] {r : ℕ}
    {c : V → Fin r} {K : SimpleGraph V} [DecidableRel K.Adj]
    (hK : ∀ u v, K.Adj u v ↔ c u ≠ c v) :
    K.edgeFinset = (cutGraph c).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet]
    exact hK u v

private lemma card_inter_cutGraph_filter_mem_eq
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (v : V) :
    #((G.edgeFinset ∩ (cutGraph c).edgeFinset).filter (v ∈ ·)) =
      #(G.neighborFinset v) -
        #(G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ c w = c v) := by
  have hbij :
      #((G.edgeFinset ∩ (cutGraph c).edgeFinset).filter (v ∈ ·)) =
        #(G.neighborFinset v \ Finset.univ.filter fun w : V ↦ c w = c v) := by
    refine Finset.card_bij' (fun e _ ↦ if h : v ∈ e then Sym2.Mem.other h else v)
      (fun w _ ↦ s(v, w)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_inter, mem_edgeFinset] at he
      rcases he with ⟨⟨heG, heC⟩, hv⟩
      simp only [hv, ↓reduceDIte]
      have heq : s(v, Sym2.Mem.other hv) = e := Sym2.other_spec hv
      have hGadj : G.Adj v (Sym2.Mem.other hv) := by
        rwa [← mem_edgeSet, heq]
      have hCadj : (cutGraph c).Adj v (Sym2.Mem.other hv) := by
        rwa [← mem_edgeSet, heq]
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hGadj, Ne.symm hCadj⟩
    · intro w hw
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_inter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
        true_or, and_true]
      exact ⟨hw.1, Ne.symm hw.2⟩
    · intro e he
      simp only [Finset.mem_filter] at he
      simp only [he.2, ↓reduceDIte]
      exact Sym2.other_spec he.2
    · intro w hw
      have hv : v ∈ s(v, w) := Sym2.mem_mk_left v w
      simp only [hv, ↓reduceDIte]
      have hspec : s(v, Sym2.Mem.other hv) = s(v, w) := Sym2.other_spec hv
      rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨hvw, _⟩
      · exact h
      · simp only [Finset.mem_sdiff, mem_neighborFinset] at hw
        exact (G.ne_of_adj hw.1 hvw).elim
  have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset v)
    (Finset.univ.filter fun w : V ↦ c w = c v)
  omega

private lemma card_inter_cutGraph_update_filter_mem_eq
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (v : V) (j : Fin r) :
    #((G.edgeFinset ∩ (cutGraph (Function.update c v j)).edgeFinset).filter (v ∈ ·)) =
      #(G.neighborFinset v) -
        #(G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ c w = j) := by
  rw [card_inter_cutGraph_filter_mem_eq]
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.update_self]
  constructor
  · rintro ⟨hw, hcw⟩
    have hne : w ≠ v := (G.ne_of_adj hw).symm
    rw [Function.update_of_ne hne] at hcw
    exact ⟨hw, hcw⟩
  · rintro ⟨hw, hcw⟩
    have hne : w ≠ v := (G.ne_of_adj hw).symm
    rw [Function.update_of_ne hne]
    exact ⟨hw, hcw⟩

private lemma card_inter_cutGraph_update_filter_not_mem_eq
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (v : V) (j : Fin r) :
    #((G.edgeFinset ∩ (cutGraph (Function.update c v j)).edgeFinset).filter (v ∉ ·)) =
      #((G.edgeFinset ∩ (cutGraph c).edgeFinset).filter (v ∉ ·)) := by
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp only [Finset.mem_filter, Finset.mem_inter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
      not_or]
    constructor
    · rintro ⟨⟨hG, hC⟩, hvu, hvw⟩
      refine ⟨⟨hG, ?_⟩, hvu, hvw⟩
      dsimp only [cutGraph] at hC ⊢
      rwa [Function.update_of_ne (Ne.symm hvu), Function.update_of_ne (Ne.symm hvw)] at hC
    · rintro ⟨⟨hG, hC⟩, hvu, hvw⟩
      refine ⟨⟨hG, ?_⟩, hvu, hvw⟩
      dsimp only [cutGraph] at hC ⊢
      rwa [Function.update_of_ne (Ne.symm hvu), Function.update_of_ne (Ne.symm hvw)]

private lemma two_mul_card_cutGraph_edgeFinset_real
    {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) :
    let part := fun i : Fin r ↦ Finset.univ.filter fun v : V ↦ c v = i
    2 * (#(cutGraph c).edgeFinset : ℝ) =
      (Fintype.card V : ℝ) ^ 2 - ∑ i : Fin r, ((part i).card : ℝ) ^ 2 := by
  classical
  intro part
  have hhand : 2 * #(cutGraph c).edgeFinset = ∑ v : V, (cutGraph c).degree v :=
    (cutGraph c).sum_degrees_eq_twice_card_edges.symm
  have hdeg : ∀ v : V, ((cutGraph c).degree v : ℝ) =
      (Fintype.card V : ℝ) - ((part (c v)).card : ℝ) := by
    intro v
    have hnb : (cutGraph c).neighborFinset v = Finset.univ \ part (c v) := by
      ext w
      rw [mem_neighborFinset]
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, part, cutGraph,
        ne_comm]
    have hcard : (cutGraph c).degree v + (part (c v)).card = Fintype.card V := by
      rw [← card_neighborFinset_eq_degree, hnb]
      have hsub : part (c v) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_add_card_eq_card hsub, Finset.card_univ]
    have hreal : ((cutGraph c).degree v : ℝ) + ((part (c v)).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hsum_parts : ∑ v : V, ((part (c v)).card : ℝ) = ∑ i : Fin r, ((part i).card : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := c) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∑ v ∈ part i, ((part (c v)).card : ℝ) = ∑ _v ∈ part i, ((part i).card : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, part] at hv
        rw [hv]
    change ∑ v ∈ part i, ((part (c v)).card : ℝ) = ((part i).card : ℝ) ^ 2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, sq]
  calc 2 * (#(cutGraph c).edgeFinset : ℝ)
      = (∑ v : V, ((cutGraph c).degree v : ℝ)) := by exact_mod_cast hhand
    _ = ∑ v : V, ((Fintype.card V : ℝ) - ((part (c v)).card : ℝ)) :=
        Finset.sum_congr rfl fun v _ ↦ hdeg v
    _ = (∑ _v : V, (Fintype.card V : ℝ)) - ∑ v : V, ((part (c v)).card : ℝ) :=
        Finset.sum_sub_distrib _ _
    _ = (Fintype.card V : ℝ) ^ 2 - ∑ i : Fin r, ((part i).card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, hsum_parts]

/-- **Balanced Maximum `r`-Cut Near a Turán Graph.** If `G` is within `ε * n ^ 2` edge edits of a
graph `T` isomorphic to `turanGraph n r` (`1 ≤ r`, `0 < ε`, `r / 4 ≤ ε * n ^ 2`), then a maximum
`r`-cut coloring `c : V → Fin r` satisfies:
1. every vertex `v` has at most as many neighbors in its own color class `part (c v)` as in any
   other color class `part j`;
2. for the complete `r`-partite graph `K` induced by `c`, `#(G \ K) ≤ 2 * ε * n ^ 2` and
   `#(K \ G) ≤ ε * n ^ 2`;
3. every color class `part i` satisfies `|#(part i) - n / r| ≤ √(3 * ε) * n`. -/
theorem exists_maxCut_balanced_of_symmDiff_turanGraph_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (hn_sq : (r : ℝ) / 4 ≤ ε * (Fintype.card V : ℝ) ^ 2)
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : Nonempty (T ≃g turanGraph (Fintype.card V) r))
    (hdiff : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    ∃ c : V → Fin r,
      let part := fun i : Fin r ↦ Finset.univ.filter fun v : V ↦ c v = i
      (∀ (v : V) (j : Fin r),
        #(G.neighborFinset v ∩ part (c v)) ≤ #(G.neighborFinset v ∩ part j)) ∧
      (∀ (K : SimpleGraph V) [DecidableRel K.Adj], (∀ u v, K.Adj u v ↔ c u ≠ c v) →
        (#(G.edgeFinset \ K.edgeFinset) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2 ∧
        (#(K.edgeFinset \ G.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) ∧
      (∀ i : Fin r,
        |((part i).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤
          Real.sqrt (3 * ε) * (Fintype.card V : ℝ)) := by
  have hr_pos_nat : 0 < r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos_nat
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos_nat⟩⟩
  have h_univ_ne : (Finset.univ : Finset (V → Fin r)).Nonempty := Finset.univ_nonempty
  obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Fin r))
    (fun f ↦ #(G.edgeFinset ∩ (cutGraph f).edgeFinset)) h_univ_ne
  obtain ⟨e⟩ := hT
  let cT : V → Fin r := fun v ↦ ⟨(e v).val % r, Nat.mod_lt _ hr_pos_nat⟩
  have hcT_edges : (cutGraph cT).edgeFinset = T.edgeFinset := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet]
      dsimp only [cutGraph, cT]
      rw [← e.map_rel_iff, turanGraph_adj]
      simp only [ne_eq, Fin.mk.injEq]
  have hcut_ge : #(G.edgeFinset ∩ T.edgeFinset) ≤ #(G.edgeFinset ∩ (cutGraph c).edgeFinset) := by
    rw [← hcT_edges]
    exact hc_max cT (Finset.mem_univ _)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v j
    have hle := hc_max (Function.update c v j) (Finset.mem_univ _)
    have hsplit_c :
        #(G.edgeFinset ∩ (cutGraph c).edgeFinset) =
          #((G.edgeFinset ∩ (cutGraph c).edgeFinset).filter (v ∈ ·)) +
          #((G.edgeFinset ∩ (cutGraph c).edgeFinset).filter (v ∉ ·)) :=
      (Finset.card_filter_add_card_filter_not (p := (v ∈ ·))).symm
    have hsplit_u :
        #(G.edgeFinset ∩ (cutGraph (Function.update c v j)).edgeFinset) =
          #((G.edgeFinset ∩ (cutGraph (Function.update c v j)).edgeFinset).filter (v ∈ ·)) +
          #((G.edgeFinset ∩ (cutGraph (Function.update c v j)).edgeFinset).filter (v ∉ ·)) :=
      (Finset.card_filter_add_card_filter_not (p := (v ∈ ·))).symm
    rw [hsplit_c, hsplit_u, card_inter_cutGraph_update_filter_not_mem_eq,
      card_inter_cutGraph_update_filter_mem_eq, card_inter_cutGraph_filter_mem_eq] at hle
    have hle1 : #(G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ c w = c v) ≤
        #(G.neighborFinset v) := Finset.card_le_card Finset.inter_subset_left
    have hle2 : #(G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ c w = j) ≤
        #(G.neighborFinset v) := Finset.card_le_card Finset.inter_subset_left
    dsimp only
    omega
  · have hT_max : T.IsTuranMaximal r := isTuranMaximal_of_iso e hr_pos_nat
    have hK_card_le : #(cutGraph c).edgeFinset ≤ #T.edgeFinset :=
      hT_max.2 (cutGraph_cliqueFree c)
    intro K _ hK
    have hK_eq : K.edgeFinset = (cutGraph c).edgeFinset := cutGraph_edgeFinset_eq hK
    rw [hK_eq]
    have hG_sdiff_le :
        #(G.edgeFinset \ (cutGraph c).edgeFinset) ≤ #(G.edgeFinset \ T.edgeFinset) := by
      have h1 := Finset.card_sdiff_add_card_inter G.edgeFinset (cutGraph c).edgeFinset
      have h2 := Finset.card_sdiff_add_card_inter G.edgeFinset T.edgeFinset
      omega
    have hK_sdiff_le :
        #((cutGraph c).edgeFinset \ G.edgeFinset) ≤ #(T.edgeFinset \ G.edgeFinset) := by
      have h1 := Finset.card_sdiff_add_card_inter (cutGraph c).edgeFinset G.edgeFinset
      have h2 := Finset.card_sdiff_add_card_inter T.edgeFinset G.edgeFinset
      rw [Finset.inter_comm (cutGraph c).edgeFinset G.edgeFinset] at h1
      rw [Finset.inter_comm T.edgeFinset G.edgeFinset] at h2
      omega
    have hsymm := card_symmDiff_edgeFinset_eq G T
    have hG_sdiff_real : (#(G.edgeFinset \ (cutGraph c).edgeFinset) : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
      have hnat : #(G.edgeFinset \ (cutGraph c).edgeFinset) ≤ #(G.edgeFinset ∆ T.edgeFinset) := by
        omega
      exact (Nat.cast_le.mpr hnat).trans hdiff
    have hK_sdiff_real : (#((cutGraph c).edgeFinset \ G.edgeFinset) : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
      have hnat : #((cutGraph c).edgeFinset \ G.edgeFinset) ≤ #(G.edgeFinset ∆ T.edgeFinset) := by
        omega
      exact (Nat.cast_le.mpr hnat).trans hdiff
    refine ⟨?_, hK_sdiff_real⟩
    have hnonneg : 0 ≤ ε * (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith
  · intro i
    set n := Fintype.card V
    let part := fun j : Fin r ↦ Finset.univ.filter fun v : V ↦ c v = j
    have hK_ge_inter : #(G.edgeFinset ∩ (cutGraph c).edgeFinset) ≤ #(cutGraph c).edgeFinset :=
      Finset.card_le_card Finset.inter_subset_right
    have hT_split : #(T.edgeFinset \ G.edgeFinset) + #(G.edgeFinset ∩ T.edgeFinset) =
        #T.edgeFinset := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter T.edgeFinset G.edgeFinset
    have hsymm := card_symmDiff_edgeFinset_eq G T
    have hT_sdiff_real : (#(T.edgeFinset \ G.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      have hnat : #(T.edgeFinset \ G.edgeFinset) ≤ #(G.edgeFinset ∆ T.edgeFinset) := by omega
      exact (Nat.cast_le.mpr hnat).trans hdiff
    have hK_ge_T : (#T.edgeFinset : ℝ) - ε * (n : ℝ) ^ 2 ≤ (#(cutGraph c).edgeFinset : ℝ) := by
      have hnat : #T.edgeFinset ≤ #(cutGraph c).edgeFinset + #(T.edgeFinset \ G.edgeFinset) := by
        omega
      have hreal : (#T.edgeFinset : ℝ) ≤
          (#(cutGraph c).edgeFinset : ℝ) + (#(T.edgeFinset \ G.edgeFinset) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hT_card_eq : #T.edgeFinset = #(turanGraph n r).edgeFinset := by
      have heq : T.edgeFinset.card = (turanGraph n r).edgeFinset.card :=
        Finset.card_bij (fun x _ ↦ Sym2.map e x)
          (fun x hx ↦ by
            induction x using Sym2.ind with
            | _ u v =>
              simp only [mem_edgeFinset, mem_edgeSet] at hx ⊢
              exact e.map_rel_iff.mpr hx)
          (fun x₁ _ x₂ _ h ↦ Sym2.map.injective e.injective h)
          (fun y hy ↦ by
            induction y using Sym2.ind with
            | _ u v =>
              refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
              simp only [mem_edgeFinset, mem_edgeSet] at hy ⊢
              exact e.map_rel_iff.mp (by simpa using hy))
      exact heq
    have hT_lb := sub_le_card_edgeFinset_turanGraph_real n r hr_pos_nat
    rw [← hT_card_eq] at hT_lb
    have hK_lb :
        (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 - (r : ℝ) / 4 - 2 * ε * (n : ℝ) ^ 2 ≤
          2 * (#(cutGraph c).edgeFinset : ℝ) := by
      linarith
    have hsum_card : ∑ j : Fin r, ((part j).card : ℝ) = (n : ℝ) := by
      have hnat : ∑ j : Fin r, (part j).card = Fintype.card V := by
        have hf := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        simpa [part] using hf.symm
      exact_mod_cast hnat
    have h_var_eq :
        ∑ j : Fin r, (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
          (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 - 2 * (#(cutGraph c).edgeFinset : ℝ) := by
      have htwo := two_mul_card_cutGraph_edgeFinset_real c
      have hexp :
          ∑ j : Fin r, (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
            (∑ j : Fin r, ((part j).card : ℝ) ^ 2) -
            2 * ((n : ℝ) / (r : ℝ)) * (∑ j : Fin r, ((part j).card : ℝ)) +
            (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ 2 := by
        calc ∑ j : Fin r, (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2
            = ∑ j : Fin r, (((part j).card : ℝ) ^ 2 -
                2 * ((n : ℝ) / (r : ℝ)) * ((part j).card : ℝ) +
                ((n : ℝ) / (r : ℝ)) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          _ = (∑ j : Fin r, ((part j).card : ℝ) ^ 2) -
              (∑ j : Fin r, 2 * ((n : ℝ) / (r : ℝ)) * ((part j).card : ℝ)) +
              (∑ _j : Fin r, ((n : ℝ) / (r : ℝ)) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ j : Fin r, ((part j).card : ℝ) ^ 2) -
              2 * ((n : ℝ) / (r : ℝ)) * (∑ j : Fin r, ((part j).card : ℝ)) +
              (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      rw [hexp, hsum_card]
      have h_id :
          2 * ((n : ℝ) / (r : ℝ)) * (n : ℝ) - (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ 2 =
            (1 / (r : ℝ)) * (n : ℝ) ^ 2 := by
        field_simp
        ring
      have htwo' : (∑ j : Fin r, ((part j).card : ℝ) ^ 2) =
          (n : ℝ) ^ 2 - 2 * (#(cutGraph c).edgeFinset : ℝ) := by
        linarith [htwo]
      rw [htwo']
      linarith
    have h_sum_le :
        ∑ j : Fin r, (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤ 3 * ε * (n : ℝ) ^ 2 := by
      linarith
    have h_term_le :
        (((part i).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤
          (Real.sqrt (3 * ε) * (n : ℝ)) ^ 2 := by
      have hle_sum :
          (((part i).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤
            ∑ j : Fin r, (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin r ↦ (((part j).card : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hrhs : (Real.sqrt (3 * ε) * (n : ℝ)) ^ 2 = 3 * ε * (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    exact abs_le_of_sq_le_sq h_term_le (by positivity)

/-! ### 4. Concrete Non-Vacuity Witness -/

-- Concrete witness on `turanGraph 6 3` (`K_{2, 2, 2}`) with forbidden graph `K_4`:
-- `K_4` has chromatic number `4 = 3 + 1`, `turanGraph 6 3` is `K_4`-free with adjacency spectral
-- radius `4 = (1 - 1 / 3) * 6`, zero symmetric-difference distance to `turanGraph 6 3`, and a
-- canonical balanced `3`-cut whose every color class has size `2 = 6 / 3`.
example :
    let F : SimpleGraph (Fin 4) := ⊤
    let G := turanGraph 6 3
    F.chromaticNumber = (3 + 1 : ℕ) ∧
    F.Free G ∧
    (1 - 1 / (3 : ℝ)) * (Fintype.card (Fin 6) : ℝ) = G.adjSpectralRadius ∧
    #(G.edgeFinset ∆ (turanGraph (Fintype.card (Fin 6)) 3).edgeFinset) = 0 ∧
    ∃ c : Fin 6 → Fin 3,
      let part := fun i : Fin 3 ↦ Finset.univ.filter fun v : Fin 6 ↦ c v = i
      (∀ (v : Fin 6) (j : Fin 3),
        #(G.neighborFinset v ∩ part (c v)) ≤ #(G.neighborFinset v ∩ part j)) ∧
      (∀ u v : Fin 6, G.Adj u v ↔ c u ≠ c v) ∧
      (∀ i : Fin 3, ((part i).card : ℝ) = (Fintype.card (Fin 6) : ℝ) / (3 : ℝ)) := by
  intro F G
  obtain ⟨hcf, _, hρ, _, _⟩ := turanGraph_six_three_extremal_witness
  have hχ : F.chromaticNumber = (3 + 1 : ℕ) := by
    simp [F, chromaticNumber_top]
  have hfree : F.Free G := by
    intro ⟨f⟩
    have hclique : G.IsNClique 4 (Finset.univ.map f.toEmbedding) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        have hab : a ≠ b := fun h ↦ hxy (by rw [h])
        exact f.toHom.map_adj hab
      · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hcf (Finset.univ.map f.toEmbedding) hclique
  have hρ_eq : (1 - 1 / (3 : ℝ)) * (Fintype.card (Fin 6) : ℝ) = G.adjSpectralRadius := by
    rw [Fintype.card_fin, hρ]
    norm_num
  have hsymm : #(G.edgeFinset ∆ (turanGraph (Fintype.card (Fin 6)) 3).edgeFinset) = 0 := by
    change #(G.edgeFinset ∆ G.edgeFinset) = 0
    simp
  refine ⟨hχ, hfree, hρ_eq, hsymm, fun v ↦ ⟨v.val % 3, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_⟩
  · intro v j
    dsimp only
    have h0 : #(G.neighborFinset v ∩ Finset.univ.filter fun w : Fin 6 ↦
        (⟨w.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = ⟨v.val % 3, Nat.mod_lt _ (by omega)⟩) =
            0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.mk.injEq, G, turanGraph_adj] at hw
      exact hw.1 hw.2.symm
    rw [h0]
    exact Nat.zero_le _
  · intro u v
    simp only [G, turanGraph_adj, ne_eq, Fin.mk.injEq]
  · intro i
    have hcard : #(Finset.univ.filter fun v : Fin 6 ↦
        (⟨v.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i) = 2 := by
      fin_cases i <;> decide
    rw [hcard, Fintype.card_fin]
    norm_num

end

end PaperLib.SimpleGraph
