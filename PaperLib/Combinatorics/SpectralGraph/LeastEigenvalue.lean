/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Least Adjacency Eigenvalue, Complete Bipartite Equality, and Cut Bounds

This module develops the theory of the least real adjacency eigenvalue
`SimpleGraph.leastAdjEigenvalue` of finite simple graphs on top of
`PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum`,
`PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum`, and
`PaperLib.Combinatorics.SpectralGraph.SpectralSDP`:

1. **Least adjacency eigenvalue and Rayleigh variational API**:
   `SimpleGraph.leastAdjEigenvalue`, `SimpleGraph.leastAdjEigenvalue_def`,
   `SimpleGraph.leastAdjEigenvalue_congr`, `SimpleGraph.leastAdjEigenvalue_isEmpty`,
   `SimpleGraph.leastAdjEigenvalue_eq_adjEigenvalues_last`, `SimpleGraph.leastAdjEigenvalue_bot`,
   `SimpleGraph.Iso.leastAdjEigenvalue_eq`, `SimpleGraph.leastAdjEigenvalue_le_adjEigenvalues`,
   `SimpleGraph.leastAdjEigenvalue_nonpos`,
   `SimpleGraph.neg_adjSpectralRadius_le_leastAdjEigenvalue`,
   `SimpleGraph.leastAdjEigenvalue_le_dotProduct_mulVec`,
   `SimpleGraph.leastAdjEigenvalue_le_of_dotProduct_mulVec`,
   `SimpleGraph.exists_eigenvector_leastAdjEigenvalue`, and
   `SimpleGraph.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty`.
2. **Quadratic eigenvalue-edge inequality**:
   `SimpleGraph.leastAdjEigenvalue_sq_le_card_edgeFinset` proves `λₙ(G)^2 ≤ |E(G)|` for every
   finite simple graph `G` with at least one edge, combining `λₙ(G) ≤ -1` and `-ρ(G) ≤ λₙ(G)`
   with the second spectral moment identity `∑ i, λᵢ(G)^2 = 2 |E(G)|`.
3. **Complete bipartite equality characterization**:
   `SimpleGraph.leastAdjEigenvalue_sq_eq_card_edgeFinset_iff` characterizes equality
   `λₙ(G)^2 = |E(G)|` for nonempty-edge graphs `G` as isomorphism to `(⊥ : SimpleGraph (Fin t)) ⊕g
   completeMultipartiteGraphFin ![a, b]` (`1 ≤ a`, `1 ≤ b`), via Smith's theorem and bipartite
   spectral symmetry.
4. **Eigenvalue-cut bounds**:
   For any nonzero eigenvector `x` of `G.adjMatrix ℝ` with eigenvalue `λₙ(G)`, letting
   `X := Finset.univ.filter fun v ↦ 0 ≤ x v`, the spanning bipartite subgraph
   `H := G.between (X : Set V) (X : Set V)ᶜ` satisfies `H.IsBipartite`, `H ≤ G`, edge-count
   identities (`SimpleGraph.edgeFinset_between_compl`,
   `SimpleGraph.card_edgeFinset_between_compl_eq_filter`,
   `SimpleGraph.card_edgeFinset_between_compl_eq_card_prod_filter`), and the quadratic cut bounds
   `SimpleGraph.leastAdjEigenvalue_sq_le_cut_card` and
   `SimpleGraph.exists_bipartite_subgraph_leastAdjEigenvalue_sq_le`.
5. **Concrete `[Nontrivial]` witnesses**:
   Equality attainment on `(⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]`
   (`λₙ^2 = 2 = |E|`), strict inequality on `completeGraph (Fin 3)` (`λₙ = -1`, `λₙ^2 = 1 < 3`),
   and an explicit cut-bound witness on `completeGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.leastAdjEigenvalue`, `SimpleGraph.leastAdjEigenvalue_def`,
  `SimpleGraph.leastAdjEigenvalue_congr`, `SimpleGraph.leastAdjEigenvalue_isEmpty`,
  `SimpleGraph.leastAdjEigenvalue_eq_adjEigenvalues_last`, `SimpleGraph.leastAdjEigenvalue_bot`,
  `SimpleGraph.Iso.leastAdjEigenvalue_eq`, `SimpleGraph.leastAdjEigenvalue_le_adjEigenvalues`,
  `SimpleGraph.leastAdjEigenvalue_nonpos`,
  `SimpleGraph.neg_adjSpectralRadius_le_leastAdjEigenvalue`,
  `SimpleGraph.leastAdjEigenvalue_le_dotProduct_mulVec`,
  `SimpleGraph.leastAdjEigenvalue_le_of_dotProduct_mulVec`,
  `SimpleGraph.exists_eigenvector_leastAdjEigenvalue`,
  `SimpleGraph.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty`.
- `SimpleGraph.leastAdjEigenvalue_sq_le_card_edgeFinset`.
- `SimpleGraph.leastAdjEigenvalue_sq_eq_card_edgeFinset_iff`.
- `SimpleGraph.edgeFinset_between_compl`, `SimpleGraph.card_edgeFinset_between_compl_eq_filter`,
  `SimpleGraph.card_edgeFinset_between_compl_eq_card_prod_filter`,
  `SimpleGraph.dotProduct_between_compl_adjMatrix_mulVec_le`,
  `SimpleGraph.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl`,
  `SimpleGraph.leastAdjEigenvalue_sq_le_cut_card`,
  `SimpleGraph.exists_bipartite_subgraph_leastAdjEigenvalue_sq_le`,
  `SimpleGraph.exists_cut_leastAdjEigenvalue_sq_le`.
- Concrete witnesses on `(⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]` and
  `completeGraph (Fin 3)`.

## References

* Leyou Xu, Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
  eigenvalue*, arXiv:2608.03271 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Least Adjacency Eigenvalue and Rayleigh Variational API -/

section LeastAdjEigenvalue

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The least real adjacency eigenvalue `λₙ(G)` of a finite simple graph `G` (defaulting to
`0` when `V` is empty). -/
noncomputable def leastAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 0 < Fintype.card V then
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
  else 0

/-- Definitional expansion of `SimpleGraph.leastAdjEigenvalue`. -/
theorem leastAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.leastAdjEigenvalue =
      if h : 0 < Fintype.card V then
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
      else 0 := by
  rfl

/-- `SimpleGraph.leastAdjEigenvalue` is independent of the choice of `DecidableRel` instance. -/
theorem leastAdjEigenvalue_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @leastAdjEigenvalue V _ _ G d₁ = @leastAdjEigenvalue V _ _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- On an empty vertex type, `SimpleGraph.leastAdjEigenvalue` equals `0`. -/
@[simp]
theorem leastAdjEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.leastAdjEigenvalue = 0 := by
  rw [leastAdjEigenvalue_def]
  split_ifs with h
  · exact absurd h (by simp)
  · rfl

/-- On a nonempty finite vertex type, `G.leastAdjEigenvalue` equals the last entry of
`G.adjEigenvalues`. -/
theorem leastAdjEigenvalue_eq_adjEigenvalues_last [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.leastAdjEigenvalue =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [leastAdjEigenvalue_def]
  split_ifs with h
  · rfl
  · exact absurd (Fintype.card_pos (α := V)) h

/-- Isomorphic finite simple graphs have equal least adjacency eigenvalues. -/
theorem Iso.leastAdjEigenvalue_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.leastAdjEigenvalue = H.leastAdjEigenvalue := by
  rcases isEmpty_or_nonempty V with _ | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [leastAdjEigenvalue_isEmpty G, leastAdjEigenvalue_isEmpty H]
  · have : Nonempty W := hV.map e
    rw [leastAdjEigenvalue_eq_adjEigenvalues_last, leastAdjEigenvalue_eq_adjEigenvalues_last,
      e.adjEigenvalues_eq]
    exact congrArg H.adjEigenvalues (Fin.ext (by simp [Fintype.card_congr e.toEquiv]))

/-- `G.leastAdjEigenvalue` is at most every real adjacency eigenvalue `G.adjEigenvalues i`. -/
theorem leastAdjEigenvalue_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.leastAdjEigenvalue ≤ G.adjEigenvalues i := by
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  rw [leastAdjEigenvalue_eq_adjEigenvalues_last]
  exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- The least adjacency eigenvalue of any finite simple graph is nonpositive. -/
theorem leastAdjEigenvalue_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.leastAdjEigenvalue ≤ 0 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · have hle : ∑ _i : Fin (Fintype.card V), G.leastAdjEigenvalue ≤
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i :=
      Finset.sum_le_sum fun i _ ↦ G.leastAdjEigenvalue_le_adjEigenvalues i
    rw [G.sum_adjEigenvalues_eq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

/-- The least adjacency eigenvalue of a finite simple graph `G` is at least
`-G.adjSpectralRadius`. -/
theorem neg_adjSpectralRadius_le_leastAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    -G.adjSpectralRadius ≤ G.leastAdjEigenvalue := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [leastAdjEigenvalue_eq_adjEigenvalues_last]
    exact G.neg_adjSpectralRadius_le_adjEigenvalues _

/-- The edgeless graph `⊥` on any finite vertex type has least adjacency eigenvalue `0`. -/
@[simp]
theorem leastAdjEigenvalue_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).leastAdjEigenvalue = 0 := by
  have h1 := neg_adjSpectralRadius_le_leastAdjEigenvalue (⊥ : SimpleGraph V)
  have h2 := leastAdjEigenvalue_nonpos (⊥ : SimpleGraph V)
  rw [adjSpectralRadius_bot, neg_zero] at h1
  exact le_antisymm h2 h1

/-- Rayleigh quotient lower bound for `G.leastAdjEigenvalue`:
`G.leastAdjEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)` for all `x : V → ℝ`. -/
theorem leastAdjEigenvalue_le_dotProduct_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    G.leastAdjEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · rw [leastAdjEigenvalue_eq_adjEigenvalues_last, adjEigenvalues_def]
    exact eigenvalues₀_last_le_dotProduct_mulVec G.isSymm_adjMatrix x

/-- If `x ≠ 0` and `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ r * (x ⬝ᵥ x)`, then `G.leastAdjEigenvalue ≤ r`.
-/
theorem leastAdjEigenvalue_le_of_dotProduct_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : x ≠ 0) {r : ℝ}
    (hxr : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ r * (x ⬝ᵥ x)) :
    G.leastAdjEigenvalue ≤ r := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact le_of_mul_le_mul_right ((G.leastAdjEigenvalue_le_dotProduct_mulVec x).trans hxr) hx_pos

/-- On any nonempty finite vertex type, `G.adjMatrix ℝ` admits a nonzero eigenvector for
`G.leastAdjEigenvalue`. -/
theorem exists_eigenvector_leastAdjEigenvalue [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x := by
  let k : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e k)), ?_, ?_⟩
  · exact (WithLp.ofLp_eq_zero 2).ne.2
      (G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.ne_zero (e k))
  · have h := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e k)
    rwa [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, ← adjEigenvalues_def,
      ← G.leastAdjEigenvalue_eq_adjEigenvalues_last] at h

/-- Any finite simple graph `G` with at least one edge satisfies `G.leastAdjEigenvalue ≤ -1`. -/
theorem leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.leastAdjEigenvalue ≤ -1 := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    have huv : u ≠ v := he.ne
    let eu : V → ℝ := Pi.single u 1
    let ev : V → ℝ := Pi.single v 1
    let x : V → ℝ := eu - ev
    have hsingle_dot : ∀ a b : V, (Pi.single a (1 : ℝ)) ⬝ᵥ Pi.single b 1 =
        if a = b then 1 else 0 := fun a b ↦ by
      rw [dotProduct, Finset.sum_eq_single a]
      · simp [Pi.single_apply]
      · intro c _ hca
        simp [Pi.single_apply, hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    have hsingle_quad : ∀ a b : V,
        (Pi.single a (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Pi.single b 1) =
          G.adjMatrix ℝ a b := fun a b ↦ by
      rw [dotProduct, Finset.sum_eq_single a]
      · simp only [Pi.single_apply, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb
          simp [hdb]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      · intro c _ hca
        simp [Pi.single_apply, hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    have hxx : x ⬝ᵥ x = 2 := by
      simp only [x, sub_dotProduct, dotProduct_sub, eu, ev, hsingle_dot, ↓reduceIte, huv,
        huv.symm]
      norm_num
    have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = -2 := by
      simp only [x, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, eu, ev, hsingle_quad,
        adjMatrix_apply, SimpleGraph.irrefl, he, he.symm, ↓reduceIte]
      norm_num
    have hray := G.leastAdjEigenvalue_le_dotProduct_mulVec x
    rw [hxx, hxAx] at hray
    linarith

end LeastAdjEigenvalue

/-! ### 2. Quadratic Eigenvalue-Edge Inequality -/

section QuadraticBound

private lemma nonempty_and_two_le_card_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    Nonempty V ∧ 2 ≤ Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    have huv : u ≠ v := he.ne
    have hcard : 2 ≤ Fintype.card V := by
      have hpair : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [Finset.card_pair huv] at hpair
    exact ⟨⟨u⟩, hcard⟩

private lemma adjEigenvalues_zero_add_last_add_mid_sq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (h2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    i₀ ≠ iₙ ∧
      G.adjSpectralRadius ^ 2 + G.leastAdjEigenvalue ^ 2 +
          ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 =
        2 * (G.edgeFinset.card : ℝ) := by
  intro i₀ iₙ
  have hi_ne : i₀ ≠ iₙ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₀, iₙ] at hv
    omega
  refine ⟨hi_ne, ?_⟩
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.leastAdjEigenvalue_eq_adjEigenvalues_last,
    ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  have h1 : G.adjEigenvalues i₀ ^ 2 +
      ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 =
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 2) (Finset.mem_univ i₀)
  have hiₙ_mem : iₙ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ iₙ⟩
  have h2_sum : G.adjEigenvalues iₙ ^ 2 +
      ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 :=
    Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ G.adjEigenvalues i ^ 2) hiₙ_mem
  linarith

/-- For any finite simple graph `G` with at least one edge,
`G.leastAdjEigenvalue ^ 2 ≤ G.edgeFinset.card`. -/
theorem leastAdjEigenvalue_sq_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.leastAdjEigenvalue ^ 2 ≤ G.edgeFinset.card := by
  obtain ⟨hV, h2⟩ := nonempty_and_two_le_card_of_edgeFinset_nonempty hne
  obtain ⟨_, hsplit⟩ := adjEigenvalues_zero_add_last_add_mid_sq h2 G
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmid_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hneg_le : -G.adjSpectralRadius ≤ G.leastAdjEigenvalue :=
    G.neg_adjSpectralRadius_le_leastAdjEigenvalue
  have hle_neg1 : G.leastAdjEigenvalue ≤ -1 :=
    G.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hne
  have hsq_le : G.leastAdjEigenvalue ^ 2 ≤ G.adjSpectralRadius ^ 2 := by nlinarith
  linarith

end QuadraticBound

/-! ### 3. Complete Bipartite Equality Characterization -/

section EqualityCharacterization

private lemma card_filter_adjEigenvalues_iso_lt_zero {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (Finset.univ.filter fun i ↦ G.adjEigenvalues i < 0).card =
      (Finset.univ.filter fun i ↦ H.adjEigenvalues i < 0).card := by
  rw [e.adjEigenvalues_eq]
  refine Finset.card_equiv (finCongr (Fintype.card_congr e.toEquiv)) fun i ↦ ?_
  simp

private lemma isBipartite_bot_sum_completeMultipartiteGraphFin (t : ℕ) {r : ℕ} (p : Fin r → ℕ)
    (hr : r ≤ 2) :
    ((⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin p).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun v ↦ ⟨v.1.val, by omega⟩)) ?_⟩
  rintro (u | u) (v | v) huv
  · simp at huv
  · exact False.elim (not_adj_sum_inl_inr u v huv)
  · exact False.elim (not_adj_sum_inl_inr v u huv.symm)
  · rw [sum_adj_inr, completeMultipartiteGraphFin_adj] at huv
    intro hfin
    simp only [Sum.elim_inr, Fin.ext_iff] at hfin
    exact huv (Fin.ext hfin)

private lemma leastAdjEigenvalue_sq_eq_of_iso_bot_sum_completeBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : G ≃g (⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin ![a, b]) :
    G.leastAdjEigenvalue ^ 2 = G.edgeFinset.card := by
  let K := completeMultipartiteGraphFin ![a, b]
  let H := (⊥ : SimpleGraph (Fin t)) ⊕g K
  rw [e.leastAdjEigenvalue_eq, e.card_edgeFinset_eq]
  change H.leastAdjEigenvalue ^ 2 = H.edgeFinset.card
  let W := Fin t ⊕ Σ i : Fin 2, Fin ((![a, b] : Fin 2 → ℕ) i)
  have hp : ∀ i : Fin 2, 1 ≤ (![a, b] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  have hpos_card : (Finset.univ.filter fun i ↦ 0 < H.adjEigenvalues i).card = 1 := by
    rw [card_pos_adjEigenvalues_bot_sum,
      card_pos_adjEigenvalues_completeMultipartiteGraphFin le_rfl hp]
  have hneg_card : (Finset.univ.filter fun i ↦ H.adjEigenvalues i < 0).card = 1 := by
    rw [card_neg_adjEigenvalues_bot_sum,
      card_neg_adjEigenvalues_completeMultipartiteGraphFin le_rfl hp]
  have hbip : H.IsBipartite := isBipartite_bot_sum_completeMultipartiteGraphFin t ![a, b] le_rfl
  let w₀ : W := Sum.inr ⟨⟨0, by decide⟩,
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hp ⟨0, by decide⟩)⟩⟩
  let w₁ : W := Sum.inr ⟨⟨1, by decide⟩,
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hp ⟨1, by decide⟩)⟩⟩
  have hw_ne : w₀ ≠ w₁ := by
    intro h
    have h1 := Sigma.ext_iff.mp (Sum.inr.inj h)
    have h2 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := h1.1
    simp at h2
  have hW : Nonempty W := ⟨w₀⟩
  have h2 : 2 ≤ Fintype.card W := by
    have hpair : ({w₀, w₁} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    rwa [Finset.card_pair hw_ne] at hpair
  let j₀ : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
  let jₙ : Fin (Fintype.card W) := ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hj_ne : j₀ ≠ jₙ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j₀, jₙ] at hv
    omega
  have hj_nonpos : ∀ j : Fin (Fintype.card W), j ≠ j₀ → H.adjEigenvalues j ≤ 0 := by
    intro j hj
    by_contra! hpos
    have hj_pos_val : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
    have hj0_pos : 0 < H.adjEigenvalues j₀ :=
      lt_of_lt_of_le hpos (H.adjEigenvalues_antitone (Fin.zero_le j))
    have hsub : {j₀, j} ⊆ Finset.univ.filter fun i ↦ 0 < H.adjEigenvalues i := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hj0_pos, hpos]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_pair hj.symm, hpos_card] at hcard_le
    omega
  have hj_nonneg : ∀ j : Fin (Fintype.card W), j ≠ jₙ → 0 ≤ H.adjEigenvalues j := by
    intro j hj
    by_contra! hneg
    have hj_lt_val : j.val < Fintype.card W - 1 := by
      have hlt := j.isLt
      have hne_val : j.val ≠ Fintype.card W - 1 := fun hval ↦ hj (Fin.ext hval)
      omega
    have hjₙ_neg : H.adjEigenvalues jₙ < 0 :=
      lt_of_le_of_lt (H.adjEigenvalues_antitone hj_lt_val.le) hneg
    have hsub : {j, jₙ} ⊆ Finset.univ.filter fun i ↦ H.adjEigenvalues i < 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hneg, hjₙ_neg]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_pair hj, hneg_card] at hcard_le
    omega
  have hj_mid : ∀ j ∈ (Finset.univ.erase j₀).erase jₙ, H.adjEigenvalues j = 0 := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    exact le_antisymm (hj_nonpos j hj.2.1) (hj_nonneg j hj.1)
  have hrev_eq : Fin.rev j₀ = jₙ := by
    ext
    simp [j₀, jₙ, Fin.rev]
  have hsymm : H.adjEigenvalues jₙ = -H.adjEigenvalues j₀ := by
    rw [← hrev_eq]
    exact hbip.adjEigenvalues_rev j₀
  have hsum_sq : H.adjEigenvalues j₀ ^ 2 + H.adjEigenvalues jₙ ^ 2 =
      2 * (H.edgeFinset.card : ℝ) := by
    rw [← H.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    have h1 : H.adjEigenvalues j₀ ^ 2 +
        ∑ j ∈ Finset.univ.erase j₀, H.adjEigenvalues j ^ 2 =
        ∑ j : Fin (Fintype.card W), H.adjEigenvalues j ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun j ↦ H.adjEigenvalues j ^ 2) (Finset.mem_univ j₀)
    have hjₙ_mem : jₙ ∈ Finset.univ.erase j₀ :=
      Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ jₙ⟩
    have h2_sum : H.adjEigenvalues jₙ ^ 2 +
        ∑ j ∈ (Finset.univ.erase j₀).erase jₙ, H.adjEigenvalues j ^ 2 =
        ∑ j ∈ Finset.univ.erase j₀, H.adjEigenvalues j ^ 2 :=
      Finset.add_sum_erase (Finset.univ.erase j₀) (fun j ↦ H.adjEigenvalues j ^ 2) hjₙ_mem
    have hzero : ∑ j ∈ (Finset.univ.erase j₀).erase jₙ, H.adjEigenvalues j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hj_mid j hj, sq, mul_zero]
    linarith
  have hsq_eq : H.adjEigenvalues j₀ ^ 2 = H.adjEigenvalues jₙ ^ 2 := by
    rw [hsymm]
    ring
  rw [H.leastAdjEigenvalue_eq_adjEigenvalues_last]
  change H.adjEigenvalues jₙ ^ 2 = (H.edgeFinset.card : ℝ)
  linarith

/-- A nonempty-edge finite simple graph `G` attains `G.leastAdjEigenvalue ^ 2 =
G.edgeFinset.card` if and only if `G` is isomorphic to `(⊥ : SimpleGraph (Fin t)) ⊕g
completeMultipartiteGraphFin ![a, b]` for some `t : ℕ` and `1 ≤ a`, `1 ≤ b`. -/
theorem leastAdjEigenvalue_sq_eq_card_edgeFinset_iff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) :
    G.leastAdjEigenvalue ^ 2 = G.edgeFinset.card ↔
      ∃ (t a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin t)) ⊕g
          completeMultipartiteGraphFin ![a, b]) := by
  constructor
  · intro heq
    obtain ⟨hV, h2⟩ := nonempty_and_two_le_card_of_edgeFinset_nonempty hne
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨hi_ne, hsplit⟩ := adjEigenvalues_zero_add_last_add_mid_sq h2 G
    have hmid_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hneg_le : -G.adjSpectralRadius ≤ G.leastAdjEigenvalue :=
      G.neg_adjSpectralRadius_le_leastAdjEigenvalue
    have hle_neg1 : G.leastAdjEigenvalue ≤ -1 :=
      G.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hne
    have hsq_le : G.leastAdjEigenvalue ^ 2 ≤ G.adjSpectralRadius ^ 2 := by nlinarith
    have hmid_zero : ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 = 0 := by
      linarith
    have hρ_sq : G.adjSpectralRadius ^ 2 = G.edgeFinset.card := by linarith
    have hρ_pos : 0 < G.adjSpectralRadius := by linarith
    have hlast_neg : G.leastAdjEigenvalue < 0 := by linarith
    have hmid_each : ∀ i : Fin (Fintype.card V), i ≠ i₀ → i ≠ iₙ → G.adjEigenvalues i = 0 := by
      intro i hi0 hin
      have hmem : i ∈ (Finset.univ.erase i₀).erase iₙ :=
        Finset.mem_erase.mpr ⟨hin, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (G.adjEigenvalues j)).mp
        hmid_zero i hmem
      exact sq_eq_zero_iff.mp hall
    have hpos_filt : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases eq_or_ne i i₀ with rfl | hi0
      · exact iff_of_true (G.adjSpectralRadius_eq_adjEigenvalues_zero ▸ hρ_pos) rfl
      · rcases eq_or_ne i iₙ with rfl | hin
        · have hle0 : ¬ (0 < G.adjEigenvalues iₙ) := by
            rw [← G.leastAdjEigenvalue_eq_adjEigenvalues_last]
            linarith
          exact iff_of_false hle0 hi0
        · simp [hmid_each i hi0 hin, hi0]
    have hneg_filt : (Finset.univ.filter fun i ↦ G.adjEigenvalues i < 0) = {iₙ} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases eq_or_ne i iₙ with rfl | hin
      · exact iff_of_true (G.leastAdjEigenvalue_eq_adjEigenvalues_last ▸ hlast_neg) rfl
      · rcases eq_or_ne i i₀ with rfl | hi0
        · have hge0 : ¬ (G.adjEigenvalues i₀ < 0) := by
            rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
            linarith
          exact iff_of_false hge0 hin
        · simp [hmid_each i hi0 hin, hin]
    have hpos_card : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 := by
      rw [hpos_filt, Finset.card_singleton]
    have hneg_card : (Finset.univ.filter fun i ↦ G.adjEigenvalues i < 0).card = 1 := by
      rw [hneg_filt, Finset.card_singleton]
    obtain ⟨t, r, p, hr, hp, ⟨e⟩⟩ :=
      (card_pos_adjEigenvalues_eq_one_iff_exists_iso_bot_sum_completeMultipartite G).mp hpos_card
    have hr_sub : r - 1 = 1 := by
      rw [← card_neg_adjEigenvalues_completeMultipartiteGraphFin hr hp,
        ← card_neg_adjEigenvalues_bot_sum t (completeMultipartiteGraphFin p),
        ← card_filter_adjEigenvalues_iso_lt_zero e, hneg_card]
    have hr2 : r = 2 := by omega
    subst hr2
    let a : ℕ := p ⟨0, by decide⟩
    let b : ℕ := p ⟨1, by decide⟩
    have hp_eq : p = ![a, b] := by
      ext i
      fin_cases i <;> rfl
    rw [hp_eq] at e
    exact ⟨t, a, b, hp ⟨0, by decide⟩, hp ⟨1, by decide⟩, ⟨e⟩⟩
  · rintro ⟨t, a, b, ha, hb, ⟨e⟩⟩
    exact leastAdjEigenvalue_sq_eq_of_iso_bot_sum_completeBipartite G t a b ha hb e

end EqualityCharacterization

/-! ### 4. Eigenvalue-Cut Bounds -/

section CutBounds

/-- The edge finset of the spanning bipartite subgraph `G.between (X : Set V) (X : Set V)ᶜ`
coincides with the edges of `G` having one endpoint in `X` and one endpoint outside `X`. -/
theorem edgeFinset_between_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj]
    [DecidablePred (Sym2.lift ⟨fun u v ↦ (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X),
      fun _ _ ↦ propext or_comm⟩)] :
    (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset =
      G.edgeFinset.filter (Sym2.lift ⟨fun u v ↦ (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X),
        fun _ _ ↦ propext or_comm⟩) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, between_adj, Finset.mem_coe, Set.mem_compl_iff,
      Finset.mem_filter, Sym2.lift_mk]
    tauto

/-- Filter-cardinality formula for the edge finset of `G.between (X : Set V) (X : Set V)ᶜ`. -/
theorem card_edgeFinset_between_compl_eq_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj]
    [DecidablePred (Sym2.lift ⟨fun u v ↦ (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X),
      fun _ _ ↦ propext or_comm⟩)] :
    (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card =
      (G.edgeFinset.filter (Sym2.lift ⟨fun u v ↦ (u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X),
        fun _ _ ↦ propext or_comm⟩)).card :=
  congrArg Finset.card (edgeFinset_between_compl G X)

/-- Ordered-pair filter formula for the edge finset cardinality of
`G.between (X : Set V) (X : Set V)ᶜ`. -/
theorem card_edgeFinset_between_compl_eq_card_prod_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj] :
    (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card =
      #{p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X} := by
  classical
  let H := G.between (X : Set V) (X : Set V)ᶜ
  have hBip : H.IsBipartiteWith (X : Set V) ↑(Xᶜ) := by
    simpa [H] using between_isBipartiteWith (G := G) disjoint_compl_right
  have hdeg : ∑ v ∈ X, H.degree v = H.edgeFinset.card :=
    isBipartiteWith_sum_degrees_eq_card_edges hBip
  rw [← hdeg]
  let slice : V → Finset (V × V) := fun v ↦
    (Finset.univ.filter fun w ↦ G.Adj v w ∧ w ∉ X).map
      ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hdisj : (X : Set V).PairwiseDisjoint slice := by
    intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [slice, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨w₁, -, ha_eq⟩
    rcases hb with ⟨w₂, -, hb_eq⟩
    have ha1 : u = a := (Prod.ext_iff.mp ha_eq).1
    have hb1 : v = a := (Prod.ext_iff.mp hb_eq).1
    exact huv (ha1.trans hb1.symm)
  have hunion :
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X) =
        X.biUnion slice := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, slice,
      Finset.mem_map]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, huv_eq⟩
      rcases Prod.ext_iff.mp huv_eq with ⟨rfl, rfl⟩
      exact ⟨hadj, hu', hv'⟩
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← card_neighborFinset_eq_degree, Finset.card_map]
  congr 1
  ext w
  simp only [H, mem_neighborFinset, between_adj, Finset.mem_coe, Set.mem_compl_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hv h2.1)⟩,
    fun ⟨hadj, hw⟩ ↦ ⟨hadj, Or.inl ⟨hv, hw⟩⟩⟩

/-- For any vector `x : V → ℝ` and `X := Finset.univ.filter fun v ↦ 0 ≤ x v`, passing from `G`
to the spanning bipartite subgraph `H := G.between (X : Set V) (X : Set V)ᶜ` does not increase the
adjacency quadratic form `x ⬝ᵥ (A *ᵥ x)`. -/
theorem dotProduct_between_compl_adjMatrix_mulVec_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    [DecidableRel (G.between ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)
      ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)ᶜ).Adj] :
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    x ⬝ᵥ ((G.between (X : Set V) (X : Set V)ᶜ).adjMatrix ℝ *ᵥ x) ≤
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  intro X
  let H := G.between (X : Set V) (X : Set V)ᶜ
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · have hG : x u * (G.adjMatrix ℝ u v * x v) = x u * x v := by
      simp [adjMatrix_apply, huv]
    rw [hG]
    by_cases hH : H.Adj u v
    · simp [H, adjMatrix_apply, hH]
    · have hnot : ¬ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) := fun hc ↦
        hH ⟨huv, by simpa [and_comm] using hc⟩
      have hsame : (u ∈ X ∧ v ∈ X) ∨ (u ∉ X ∧ v ∉ X) := by tauto
      have hnonneg : 0 ≤ x u * x v := by
        rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact mul_nonneg hu hv
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu hv
          exact mul_nonneg_of_nonpos_of_nonpos hu.le hv.le
      have hH0 : H.adjMatrix ℝ u v = 0 := by simp [H, adjMatrix_apply, hH]
      rw [hH0, zero_mul, mul_zero]
      exact hnonneg
  · have hH : ¬ H.Adj u v := fun h ↦ huv h.1
    simp [H, adjMatrix_apply, huv, hH]

/-- **Eigenvalue-cut bound (bipartite subgraph form)**: for any nonzero eigenvector `x : V → ℝ`
of `G.adjMatrix ℝ` with eigenvalue `G.leastAdjEigenvalue`, letting
`X := Finset.univ.filter fun v ↦ 0 ≤ x v`, the spanning bipartite subgraph
`H := G.between (X : Set V) (X : Set V)ᶜ` satisfies
`G.leastAdjEigenvalue ^ 2 ≤ H.edgeFinset.card` (and `H.edgeFinset.Nonempty` whenever
`G.edgeFinset.Nonempty`). -/
theorem leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x)
    [DecidableRel (G.between ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)
      ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)ᶜ).Adj] :
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    let H := G.between (X : Set V) (X : Set V)ᶜ
    H.IsBipartite ∧ H ≤ G ∧ (G.edgeFinset.Nonempty → H.edgeFinset.Nonempty) ∧
      G.leastAdjEigenvalue ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
  intro X H
  have hBip : H.IsBipartite := between_isBipartite disjoint_compl_right
  have hLe : H ≤ G := between_le
  have hH_le_G : H.leastAdjEigenvalue ≤ G.leastAdjEigenvalue := by
    refine H.leastAdjEigenvalue_le_of_dotProduct_mulVec hx ?_
    have hquad := G.dotProduct_between_compl_adjMatrix_mulVec_le x
    have hGeig : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.leastAdjEigenvalue * (x ⬝ᵥ x) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    exact hquad.trans_eq hGeig
  have hH_ne : G.edgeFinset.Nonempty → H.edgeFinset.Nonempty := by
    intro hGne
    have hG_neg1 : G.leastAdjEigenvalue ≤ -1 :=
      G.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hGne
    by_contra hHempty
    rw [Finset.not_nonempty_iff_eq_empty, edgeFinset_eq_empty] at hHempty
    have hH0 : H.leastAdjEigenvalue = 0 := by
      have hcongr := H.leastAdjEigenvalue_congr inferInstance
        (by rw [hHempty]; exact inferInstance)
      rw [hcongr]
      have hbot : (⊥ : SimpleGraph V).leastAdjEigenvalue = 0 := leastAdjEigenvalue_bot
      convert hbot using 2
    linarith
  refine ⟨hBip, hLe, hH_ne, ?_⟩
  rcases G.edgeFinset.eq_empty_or_nonempty with hGempty | hGne
  · rw [edgeFinset_eq_empty] at hGempty
    have hG0 : G.leastAdjEigenvalue = 0 := by
      have hcongr := G.leastAdjEigenvalue_congr inferInstance
        (by rw [hGempty]; exact inferInstance)
      rw [hcongr]
      convert (leastAdjEigenvalue_bot (V := V)) using 2
    rw [hG0]
    norm_num
  · have hG_nonpos : G.leastAdjEigenvalue ≤ 0 := G.leastAdjEigenvalue_nonpos
    have hsq_le : G.leastAdjEigenvalue ^ 2 ≤ H.leastAdjEigenvalue ^ 2 := by nlinarith
    exact hsq_le.trans (H.leastAdjEigenvalue_sq_le_card_edgeFinset (hH_ne hGne))

/-- **Eigenvalue-cut bound (ordered-pair cut count form)**: for any nonzero eigenvector
`x : V → ℝ` of `G.adjMatrix ℝ` with eigenvalue `G.leastAdjEigenvalue`,
`G.leastAdjEigenvalue ^ 2 ≤ #{p : V × V | G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0}`. -/
theorem leastAdjEigenvalue_sq_le_cut_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x) :
    G.leastAdjEigenvalue ^ 2 ≤
      (#{p : V × V | G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0} : ℝ) := by
  classical
  let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
  obtain ⟨_, _, _, hsq⟩ := G.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl hx heig
  rw [G.card_edgeFinset_between_compl_eq_card_prod_filter X] at hsq
  have hfilt :
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X) =
        Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0 := by
    ext ⟨u, v⟩
    simp [X, not_le]
  rwa [hfilt] at hsq

/-- **Eigenvalue-cut subgraph theorem**: every finite simple graph `G` with at least one edge
admits a spanning bipartite subgraph `H ≤ G` with at least one edge such that
`G.leastAdjEigenvalue ^ 2 ≤ H.edgeFinset.card`. -/
theorem exists_bipartite_subgraph_leastAdjEigenvalue_sq_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.IsBipartite ∧ H ≤ G ∧ H.edgeFinset.Nonempty ∧
        G.leastAdjEigenvalue ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
  classical
  have : Nonempty V := (nonempty_and_two_le_card_of_edgeFinset_nonempty hne).1
  obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
  let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
  let H := G.between (X : Set V) (X : Set V)ᶜ
  obtain ⟨hBip, hLe, hHne, hsq⟩ :=
    G.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl hx heig
  exact ⟨H, inferInstance, hBip, hLe, hHne hne, hsq⟩

/-- Every finite simple graph `G` admits a vertex subset `X : Finset V` whose ordered cut count
`#{p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X}` is at least `G.leastAdjEigenvalue ^ 2`. -/
theorem exists_cut_leastAdjEigenvalue_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X : Finset V,
      G.leastAdjEigenvalue ^ 2 ≤ (#{p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X} : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp⟩
  · obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    obtain ⟨_, _, _, hsq⟩ := G.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl hx heig
    rw [G.card_edgeFinset_between_compl_eq_card_prod_filter X] at hsq
    exact ⟨X, hsq⟩

end CutBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def witnessOneTwoIso :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]) ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)) where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr ⟨⟨0, _⟩, j⟩ => Sum.inr (Sum.inl ⟨j.val, j.isLt⟩)
    | Sum.inr ⟨⟨1, _⟩, j⟩ => Sum.inr (Sum.inr ⟨j.val, j.isLt⟩)
  invFun
    | Sum.inl x => Sum.inl x
    | Sum.inr (Sum.inl j) => Sum.inr ⟨⟨0, by decide⟩, ⟨j.val, by simp⟩⟩
    | Sum.inr (Sum.inr j) => Sum.inr ⟨⟨1, by decide⟩, ⟨j.val, by simp; omega⟩⟩
  left_inv := by
    rintro (x | ⟨i, j⟩)
    · rfl
    · fin_cases i <;> rfl
  right_inv := by
    rintro (x | (j | j)) <;> rfl
  map_rel_iff' := by
    rintro (x | ⟨i₁, j₁⟩) (y | ⟨i₂, j₂⟩)
    · simp
    · fin_cases i₂ <;> simp
    · fin_cases i₁ <;> simp
    · fin_cases i₁ <;> fin_cases i₂ <;> simp

/-- Edge count of the `4`-vertex witness `(⊥ : SimpleGraph (Fin 1)) ⊕g
completeMultipartiteGraphFin ![1, 2]`. -/
theorem card_edgeFinset_bot_fin_one_sum_completeBipartite_one_two :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).edgeFinset.card = 2 := by
  classical
  rw [witnessOneTwoIso.card_edgeFinset_eq]
  let e₁ : Sym2 (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := s(Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0))
  let e₂ : Sym2 (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := s(Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 1))
  have hedges :
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).edgeFinset =
        {e₁, e₂} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
        fin_cases u <;> fin_cases v <;> simp [e₁, e₂]
  rw [hedges, Finset.card_pair (by decide)]

/-- Positive `[Nontrivial]` equality witness: the `4`-vertex graph
`(⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]` (`K_{1,2} ⊔ K_1`) attains
`λₙ^2 = 2 = |E|`. -/
theorem leastAdjEigenvalue_sq_bot_fin_one_sum_completeBipartite_one_two :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).leastAdjEigenvalue ^ 2 =
        2 ∧
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).leastAdjEigenvalue ^ 2 =
        (((⊥ : SimpleGraph (Fin 1)) ⊕g
          completeMultipartiteGraphFin ![1, 2]).edgeFinset.card : ℝ) := by
  have hcard :
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).edgeFinset.card = 2 :=
    card_edgeFinset_bot_fin_one_sum_completeBipartite_one_two
  have hne :
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).edgeFinset.Nonempty := by
    rw [← Finset.card_pos, hcard]
    decide
  have heq :
      ((⊥ : SimpleGraph (Fin 1)) ⊕g completeMultipartiteGraphFin ![1, 2]).leastAdjEigenvalue ^ 2 =
        (((⊥ : SimpleGraph (Fin 1)) ⊕g
          completeMultipartiteGraphFin ![1, 2]).edgeFinset.card : ℝ) :=
    (((⊥ : SimpleGraph (Fin 1)) ⊕g
      completeMultipartiteGraphFin ![1, 2]).leastAdjEigenvalue_sq_eq_card_edgeFinset_iff hne).mpr
      ⟨1, 1, 2, le_rfl, by decide, ⟨Iso.refl⟩⟩
  refine ⟨?_, heq⟩
  rw [heq, hcard]
  norm_num

/-- The least adjacency eigenvalue of `completeGraph (Fin 3)` (`K_3`) is `-1`. -/
theorem leastAdjEigenvalue_completeGraph_fin_three :
    (completeGraph (Fin 3)).leastAdjEigenvalue = -1 := by
  let G := completeGraph (Fin 3)
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  have h0 : G.adjEigenvalues (e 0) = 2 := by
    change G.adjEigenvalues ⟨0, by decide⟩ = 2
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact adjSpectralRadius_completeGraph_fin_three
  have hsum1 : ∑ i : Fin 3, G.adjEigenvalues (e i) = 0 := by
    rw [Fintype.sum_equiv e _ G.adjEigenvalues fun _ ↦ rfl]
    exact G.sum_adjEigenvalues_eq_zero
  have hcard : G.edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hsum2 : ∑ i : Fin 3, G.adjEigenvalues (e i) ^ 2 = 6 := by
    rw [Fintype.sum_equiv e _ (fun i ↦ G.adjEigenvalues i ^ 2) fun _ ↦ rfl,
      G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hcard]
    norm_num
  rw [Fin.sum_univ_three] at hsum1 hsum2
  have hlast : G.leastAdjEigenvalue = G.adjEigenvalues (e 2) := by
    rw [G.leastAdjEigenvalue_eq_adjEigenvalues_last]
    rfl
  nlinarith

/-- Negative `[Nontrivial]` strict-inequality witness: `completeGraph (Fin 3)` (`K_3`) has
`λₙ^2 = 1 < 3 = |E(K_3)|`. -/
theorem leastAdjEigenvalue_sq_lt_card_edgeFinset_completeGraph_fin_three :
    (completeGraph (Fin 3)).leastAdjEigenvalue ^ 2 = 1 ∧
      (completeGraph (Fin 3)).leastAdjEigenvalue ^ 2 <
        ((completeGraph (Fin 3)).edgeFinset.card : ℝ) := by
  have hcard : (completeGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [leastAdjEigenvalue_completeGraph_fin_three, hcard]
  norm_num

/-- Concrete `[Nontrivial]` cut-bound witness on `completeGraph (Fin 3)`: the eigenvector
`x = ![1, -1, 0]` for `λₙ(K_3) = -1` induces a `2`-edge cut satisfying `(-1)^2 ≤ 2`. -/
theorem cut_witness_completeGraph_fin_three :
    let G := completeGraph (Fin 3)
    let x : Fin 3 → ℝ := ![1, -1, 0]
    x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x ∧
      #{p : Fin 3 × Fin 3 | G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0} = 2 ∧
      G.leastAdjEigenvalue ^ 2 ≤
        (#{p : Fin 3 × Fin 3 | G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0} : ℝ) := by
  intro G x
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [x] at h00
  have heig : G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x := by
    rw [leastAdjEigenvalue_completeGraph_fin_three]
    ext i
    fin_cases i <;> simp [G, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply]
  have hcut : #{p : Fin 3 × Fin 3 | G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0} = 2 := by
    have hset :
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ G.Adj p.1 p.2 ∧ 0 ≤ x p.1 ∧ x p.2 < 0) =
          {(0, 1), (2, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [G, x]
    rw [hset, Finset.card_pair (by decide)]
  refine ⟨hx, heig, hcut, ?_⟩
  have hle := G.leastAdjEigenvalue_sq_le_cut_card hx heig
  simpa [hcut] using hle

end Witnesses

end SimpleGraph
