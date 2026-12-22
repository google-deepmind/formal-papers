/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.MatrixTree.Laplacian
import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multiplicative Degree-Kirchhoff Index and Normalized-Laplacian Spanning-Tree Formulas

Theory (under standard Lean axioms) of the connected normalized-Laplacian spectrum, the
multiplicative degree-Kirchhoff index `SimpleGraph.multiplicativeDegreeKirchhoff` ($R^*(G)$), its
spectral trace formula of Chen and Zhang (2007), the normalized-Laplacian spanning-tree product
formula, and concrete witnesses on $K_2$, $K_3$, $C_4$, and $2K_1$:

1. **Connected normalized-Laplacian rank and spectrum**:
   - `SimpleGraph.rank_normLapMatrix_of_connected`: $\mathrm{rank}(\mathcal{L}(G)) = |V| - 1$.
   - `SimpleGraph.eigenvalues₀_normLapMatrix_last_eq_zero_of_connected`:
     $\lambda_{|V|-1}(\mathcal{L}(G)) = 0$.
   - `SimpleGraph.eigenvalues₀_normLapMatrix_pos_of_connected`,
     `SimpleGraph.prod_eigenvalues₀_normLapMatrix_pos_of_connected`: strict positivity of the
     first $|V| - 1$ sorted eigenvalues and their product.
   - `SimpleGraph.kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix`:
     $\mathcal{K}(G) = \sum_{i < |V|-1} \lambda_i(\mathcal{L}(G))^{-1}$.
2. **Multiplicative degree-Kirchhoff index (`SimpleGraph.multiplicativeDegreeKirchhoff`)**:
   - Definition `R^*(G) = 2⁻¹ ∑ u, ∑ v, d_u d_v R_{\mathrm{eff}}(G, 1; u, v)` and
     `_def`/`_eq_sum_ncard` lemmas, nonnegativity, subsingleton and edgeless vanishing,
     isomorphism invariance `Iso.multiplicativeDegreeKirchhoff_eq`, moment expansion
     `multiplicativeDegreeKirchhoff_eq_sum_degree_mul_moment`, and ordered-pair equivalence
     `multiplicativeDegreeKirchhoff_eq_sum_lt`.
   - Chen–Zhang bridges `multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant`
     ($R^*(G) = 2m\,\mathcal{K}(G)$) and
     `multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv`
     ($R^*(G) = 2m \sum_{i < |V|-1} \lambda_i(\mathcal{L}(G))^{-1}$), Palacios–Renom lower bound
     `two_mul_card_edges_mul_card_sub_one_sq_div_card_le_multiplicativeDegreeKirchhoff`, and
     exact evaluations on $K_n$, $P_n$, and $S(c)$.
3. **Chen–Zhang normalized-Laplacian spanning-tree formula**:
   - Polynomial determinant identity `det_normLapMatrix_add_X_smul_one` and
     `two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀`:
     `2 m τ(G) = (∏ v, d_v) ∏_{i < |V|-1} λ_i(ℒ(G))`.
4. **Concrete `[Nontrivial]` witnesses**: exact normalized-Laplacian spectra, Kemeny constants,
   multiplicative degree-Kirchhoff indices, and spanning-tree counts on $K_2$, $K_3$, and $C_4$,
   plus a disconnected rank-drop witness on $2K_1$.

## Main declarations

- `SimpleGraph.rank_normLapMatrix_of_connected`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_last_eq_zero_of_connected`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_pos_of_connected`,
  `SimpleGraph.prod_eigenvalues₀_normLapMatrix_pos_of_connected`,
  `SimpleGraph.kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix`.
- `SimpleGraph.multiplicativeDegreeKirchhoff`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_def`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_eq_sum_ncard`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_nonneg`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_of_subsingleton`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_bot`,
  `SimpleGraph.Iso.multiplicativeDegreeKirchhoff_eq`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_eq_sum_degree_mul_moment`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_eq_sum_lt`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv`,
  `SimpleGraph.two_mul_card_edges_mul_card_sub_one_sq_div_card_le_multiplicativeDegreeKirchhoff`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_top`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_pathGraph`,
  `SimpleGraph.multiplicativeDegreeKirchhoff_starGraph`.
- `SimpleGraph.det_normLapMatrix_add_X_smul_one`,
  `SimpleGraph.two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀`,
  `SimpleGraph.card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀_div`.
- `SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_three`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_cycleGraph_four`,
  `SimpleGraph.degreeKirchhoff_top_fin_two_witness`,
  `SimpleGraph.degreeKirchhoff_top_fin_three_witness`,
  `SimpleGraph.degreeKirchhoff_cycleGraph_four_witness`,
  `SimpleGraph.rank_normLapMatrix_bot_fin_two_witness`.

## References

* Hao Li, Xinyi Chen, Hao Liu, *Hexagonal and k-hexagonal graph's normalized Laplacian spectrum
  and applications*, arXiv:2504.12781 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Connected Normalized-Laplacian Rank, Sorted Spectrum, and Kemeny Sum -/

section ConnectedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any connected finite simple graph `G`, the normalized Laplacian `G.normLapMatrix` has rank
`Fintype.card V - 1`. -/
theorem rank_normLapMatrix_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : G.normLapMatrix.rank = Fintype.card V - 1 := by
  have hnull : Module.finrank ℝ (LinearMap.ker G.normLapMatrix.mulVecLin) = 1 := by
    rw [← Matrix.toLin'_apply', G.finrank_ker_normLapMatrix_eq_card_connectedComponent,
      ← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hG]
  have hrk := G.normLapMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hnull, Module.finrank_fintype_fun_eq_card] at hrk
  omega

/-- On any connected finite simple graph `G`, the smallest sorted eigenvalue
`λ_{|V|-1}(ℒ(G))` equals `0`. -/
theorem eigenvalues₀_normLapMatrix_last_eq_zero_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.isHermitian_normLapMatrix.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) Nat.one_pos⟩ = 0 :=
  G.posSemidef_normLapMatrix.eigenvalues₀_eq_zero_of_rank_le
    (rank_normLapMatrix_of_connected hG).le _ le_rfl

/-- On any connected finite simple graph `G`, the first `|V| - 1` sorted eigenvalues of
`G.normLapMatrix` are strictly positive. -/
theorem eigenvalues₀_normLapMatrix_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {i : Fin (Fintype.card V)} (hi : i.val < Fintype.card V - 1) :
    0 < G.isHermitian_normLapMatrix.eigenvalues₀ i := by
  refine (G.eigenvalues₀_normLapMatrix_nonneg i).lt_of_ne' fun h0 ↦ ?_
  have hrank : G.normLapMatrix.rank ≤ i.val := by
    rw [G.posSemidef_normLapMatrix.rank_le_iff_eigenvalues₀_eq_zero]
    intro j hj
    exact le_antisymm
      ((G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)).trans_eq h0)
      (G.eigenvalues₀_normLapMatrix_nonneg j)
  have hrank_eq := rank_normLapMatrix_of_connected hG
  omega

/-- On any connected finite simple graph `G`, the product of the first `|V| - 1` sorted
normalized-Laplacian eigenvalues is strictly positive. -/
theorem prod_eigenvalues₀_normLapMatrix_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    0 < ∏ i : Fin (Fintype.card V - 1),
      G.isHermitian_normLapMatrix.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ :=
  Finset.prod_pos fun i _ ↦ eigenvalues₀_normLapMatrix_pos_of_connected hG i.isLt

/-- **Normalized-Laplacian spectral formula for Kemeny's constant.** On any connected finite
simple graph `G`, `G.kemenyConstant` equals the sum of reciprocals of the first `|V| - 1` sorted
eigenvalues of `G.normLapMatrix`. -/
theorem kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.kemenyConstant =
      ∑ i : Fin (Fintype.card V - 1),
        (G.isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hG,
    Matrix.hermitianPseudoInverse_def, G.isHermitian_normLapMatrix.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc ∑ v : V, (G.isHermitian_normLapMatrix.eigenvalues v)⁻¹
      = ∑ j : Fin (Fintype.card V), (G.isHermitian_normLapMatrix.eigenvalues (e j))⁻¹ :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ j : Fin (Fintype.card V), (G.isHermitian_normLapMatrix.eigenvalues₀ j)⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [G.isHermitian_normLapMatrix.eigenvalues_apply_equivOfCardEq]
    _ = ∑ k : Fin (Fintype.card V - 1 + 1),
          (G.isHermitian_normLapMatrix.eigenvalues₀ (finCongr hcard k))⁻¹ :=
        (Fintype.sum_equiv (finCongr hcard) _ _ fun _ ↦ rfl).symm
    _ = (∑ i : Fin (Fintype.card V - 1),
          (G.isHermitian_normLapMatrix.eigenvalues₀ (finCongr hcard i.castSucc))⁻¹) +
          (G.isHermitian_normLapMatrix.eigenvalues₀
            (finCongr hcard (Fin.last (Fintype.card V - 1))))⁻¹ :=
        Fin.sum_univ_castSucc _
    _ = ∑ i : Fin (Fintype.card V - 1),
          (G.isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹ := by
        have hlast_idx :
            finCongr hcard (Fin.last (Fintype.card V - 1)) =
              ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext rfl
        have hlast : G.isHermitian_normLapMatrix.eigenvalues₀
            (finCongr hcard (Fin.last (Fintype.card V - 1))) = 0 := by
          rw [hlast_idx]; exact eigenvalues₀_normLapMatrix_last_eq_zero_of_connected hG
        rw [hlast, inv_zero, add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ rfl

end ConnectedSpectrum

/-! ### 2. Multiplicative Degree-Kirchhoff Index and Chen–Zhang Spectral Formula -/

section DegreeKirchhoffIndex

variable {V W : Type*} [Fintype V]

/-- The **multiplicative degree-Kirchhoff index** `R^*(G)` (also denoted `Kf^*(G)`), defined as
`2⁻¹ * ∑ u, ∑ v, deg_G(u) * deg_G(v) * R_eff(G, 1; u, v)`. -/
noncomputable def multiplicativeDegreeKirchhoff (G : SimpleGraph V) : ℝ := by
  classical
  exact 2⁻¹ * ∑ u : V, ∑ v : V,
    (G.degree u : ℝ) * (G.degree v : ℝ) * G.effectiveResistance 1 u v

/-- Cardinality-form expansion of `SimpleGraph.multiplicativeDegreeKirchhoff` without requiring
decidable adjacency. -/
theorem multiplicativeDegreeKirchhoff_eq_sum_ncard (G : SimpleGraph V) :
    G.multiplicativeDegreeKirchhoff =
      2⁻¹ * ∑ u : V, ∑ v : V,
        ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) *
          G.effectiveResistance 1 u v := by
  classical
  simp only [multiplicativeDegreeKirchhoff, SimpleGraph.ncard_neighborSet]

/-- Definitional formula for `SimpleGraph.multiplicativeDegreeKirchhoff` with decidable adjacency.
-/
theorem multiplicativeDegreeKirchhoff_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.multiplicativeDegreeKirchhoff =
      2⁻¹ * ∑ u : V, ∑ v : V,
        (G.degree u : ℝ) * (G.degree v : ℝ) * G.effectiveResistance 1 u v := by
  rw [multiplicativeDegreeKirchhoff_eq_sum_ncard]
  simp only [SimpleGraph.ncard_neighborSet]

/-- The multiplicative degree-Kirchhoff index is always nonnegative. -/
theorem multiplicativeDegreeKirchhoff_nonneg (G : SimpleGraph V) :
    0 ≤ G.multiplicativeDegreeKirchhoff := by
  rw [multiplicativeDegreeKirchhoff_eq_sum_ncard]
  refine mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((G.resistorNetwork 1).effectiveResistance_nonneg u v)

/-- On any subsingleton vertex type (`|V| ≤ 1`), `G.multiplicativeDegreeKirchhoff = 0`. -/
theorem multiplicativeDegreeKirchhoff_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.multiplicativeDegreeKirchhoff = 0 := by
  rw [multiplicativeDegreeKirchhoff_eq_sum_ncard]
  have hzero : ∀ u v : V, ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) *
      G.effectiveResistance 1 u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, effectiveResistance_def,
      (G.resistorNetwork 1).effectiveResistance_self, mul_zero]
  simp_rw [hzero]
  simp

/-- On the edgeless graph `⊥`, `multiplicativeDegreeKirchhoff = 0`. -/
@[simp]
theorem multiplicativeDegreeKirchhoff_bot :
    (⊥ : SimpleGraph V).multiplicativeDegreeKirchhoff = 0 := by
  rw [multiplicativeDegreeKirchhoff_eq_sum_ncard]
  simp

/-- Graph isomorphisms preserve the multiplicative degree-Kirchhoff index. -/
theorem Iso.multiplicativeDegreeKirchhoff_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.multiplicativeDegreeKirchhoff = G.multiplicativeDegreeKirchhoff := by
  rw [multiplicativeDegreeKirchhoff_eq_sum_ncard, multiplicativeDegreeKirchhoff_eq_sum_ncard]
  congr 1
  refine Fintype.sum_equiv e.toEquiv.symm _ _ fun u ↦ ?_
  refine Fintype.sum_equiv e.toEquiv.symm _ _ fun v ↦ ?_
  have hdeg : ∀ x : W, (H.neighborSet x).ncard = (G.neighborSet (e.symm x)).ncard := fun x ↦ by
    rw [← Set.ncard_image_of_injective (H.neighborSet x) e.symm.injective]
    congr 1; ext y
    refine ⟨?_, fun hy ↦ ⟨e y, (H.mem_neighborSet _ _).mpr ?_, e.symm_apply_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact e.symm.map_rel_iff.mpr hz
    · simpa using e.map_rel_iff.mpr hy
  have heff : H.effectiveResistance 1 u v = G.effectiveResistance 1 (e.symm u) (e.symm v) := by
    have h := SimpleGraph.effectiveResistance_map_iso e 1 (e.symm u) (e.symm v)
    simpa only [e.apply_symm_apply] using h
  rw [hdeg u, hdeg v, heff]
  rfl

/-- Moment expansion of the multiplicative degree-Kirchhoff index:
`R^*(G) = 2⁻¹ * ∑ v, deg_G(v) * μ(G, v)`. -/
theorem multiplicativeDegreeKirchhoff_eq_sum_degree_mul_moment (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.multiplicativeDegreeKirchhoff = 2⁻¹ * ∑ v : V, (G.degree v : ℝ) * G.moment v := by
  rw [multiplicativeDegreeKirchhoff_def]; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [moment_eq_sum_degree, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Ordered-pair equivalence: under any linear order on `V`,
`R^*(G) = ∑ u, ∑ v ∈ Finset.univ.filter (u < ·), deg_G(u) * deg_G(v) * R_eff(G, 1; u, v)`. -/
theorem multiplicativeDegreeKirchhoff_eq_sum_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] :
    G.multiplicativeDegreeKirchhoff =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·),
        (G.degree u : ℝ) * (G.degree v : ℝ) * G.effectiveResistance 1 u v := by
  let f : V → V → ℝ := fun u v ↦
    (G.degree u : ℝ) * (G.degree v : ℝ) * G.effectiveResistance 1 u v
  have hf_symm : ∀ u v : V, f v u = f u v := fun u v ↦ by
    dsimp only [f]
    rw [effectiveResistance_def, ElectricalNetwork.ResistorNetwork.effectiveResistance_symm,
      ← effectiveResistance_def]
    ring
  have hf_diag : ∀ u : V, f u u = 0 := fun u ↦ by
    dsimp only [f]
    rw [effectiveResistance_def, (G.resistorNetwork 1).effectiveResistance_self, mul_zero]
  have hsplit : ∀ u v : V,
      f u v = (if u < v then f u v else 0) + (if v < u then f u v else 0) := fun u v ↦ by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp [hlt, hlt.asymm]
    · simp [hf_diag u]
    · simp [hgt, hgt.asymm]
  have hswap : (∑ u : V, ∑ v : V, if v < u then f u v else 0) =
      ∑ u : V, ∑ v : V, if u < v then f u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hf_symm]
  have hdouble : (∑ u : V, ∑ v : V, f u v) =
      2 * ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f u v := by
    calc (∑ u : V, ∑ v : V, f u v)
        = ∑ u : V, ∑ v : V, ((if u < v then f u v else 0) + if v < u then f u v else 0) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsplit u v
      _ = (∑ u : V, ∑ v : V, if u < v then f u v else 0) +
            ∑ u : V, ∑ v : V, if v < u then f u v else 0 := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ u : V, ∑ v : V, if u < v then f u v else 0 := by rw [hswap, two_mul]
      _ = 2 * ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f u v := by
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_filter]
  rw [multiplicativeDegreeKirchhoff_def]
  change 2⁻¹ * (∑ u : V, ∑ v : V, f u v) = _
  rw [hdouble, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

omit [Fintype V] in
private lemma card_edgeFinset_pos_of_connected_nontrivial {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [Nontrivial V] : 0 < G.edgeFinset.card := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact Finset.card_pos.mpr ⟨s(v, _), G.mem_edgeFinset.mpr hadj⟩

/-- **Chen–Zhang Kemeny–Kirchhoff identity.** For any connected finite simple graph `G`,
`R^*(G) = 2 * |E(G)| * K(G)`. -/
theorem multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) :
    G.multiplicativeDegreeKirchhoff = 2 * (G.edgeFinset.card : ℝ) * G.kemenyConstant := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := by
      ext u v; exact ⟨fun h ↦ absurd (Subsingleton.elim u v) h.ne, fun h ↦ by simp at h⟩
    subst hbot
    simp [multiplicativeDegreeKirchhoff_of_subsingleton, kemenyConstant_of_subsingleton]
  · have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
      Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_nontrivial hG)
    rw [kemenyConstant_eq_sum_degree_mul_effectiveResistance hG, multiplicativeDegreeKirchhoff_def]
    field_simp [hm_pos.ne']
    ring

/-- **Chen–Zhang (2007) Theorem 2.2.** On any connected finite simple graph `G`, the
multiplicative degree-Kirchhoff index equals `2 * |E(G)|` times the sum of reciprocals of the
positive normalized-Laplacian eigenvalues:
`R^*(G) = 2 * |E(G)| * ∑ i : Fin (|V| - 1), λ_i(ℒ(G))⁻¹`. -/
theorem multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_sum_inv [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.multiplicativeDegreeKirchhoff =
      2 * (G.edgeFinset.card : ℝ) *
        ∑ i : Fin (Fintype.card V - 1),
          (G.isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹ := by
  rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hG,
    kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix hG]

/-- **Palacios–Renom lower bound for the multiplicative degree-Kirchhoff index.** For any
connected finite simple graph `G`, `2 * |E(G)| * (|V| - 1)^2 / |V| ≤ R^*(G)`. -/
theorem two_mul_card_edges_mul_card_sub_one_sq_div_card_le_multiplicativeDegreeKirchhoff
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) :
    2 * (G.edgeFinset.card : ℝ) * (((Fintype.card V : ℝ) - 1) ^ 2 / (Fintype.card V : ℝ)) ≤
      G.multiplicativeDegreeKirchhoff := by
  rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hG]
  exact mul_le_mul_of_nonneg_left (card_sub_one_sq_div_card_le_kemenyConstant hG) (by positivity)

/-- Multiplicative degree-Kirchhoff index of the complete graph `K_n` (`1 ≤ n`):
`R^*(K_n) = (n - 1)^3`. -/
theorem multiplicativeDegreeKirchhoff_top {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).multiplicativeDegreeKirchhoff = ((n : ℝ) - 1) ^ 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [multiplicativeDegreeKirchhoff_of_subsingleton]; norm_num
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    have hconn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
    rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn,
      kemenyConstant_top hn, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_one, Nat.cast_ofNat]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]

/-- Multiplicative degree-Kirchhoff index of the path graph `P_n` (`1 ≤ n`):
`R^*(P_n) = (n - 1) * (2 * n^2 - 4 * n + 3) / 3`. -/
theorem multiplicativeDegreeKirchhoff_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).multiplicativeDegreeKirchhoff =
      ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) / 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [multiplicativeDegreeKirchhoff_of_subsingleton]; norm_num
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    have hedge : ((pathGraph n).edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
      have hcast : ((pathGraph n).edgeFinset.card : ℝ) + 1 = (Fintype.card (Fin n) : ℝ) := by
        exact_mod_cast (isTree_pathGraph.mpr (by omega : n ≠ 0)).card_edgeFinset
      rw [Fintype.card_fin] at hcast; linarith
    rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn,
      kemenyConstant_pathGraph hn2, hedge]
    ring

/-- Multiplicative degree-Kirchhoff index of the star graph `starGraph c` (`1 ≤ |V|`):
`R^*(S(c)) = (|V| - 1) * (2 * |V| - 3)`. -/
theorem multiplicativeDegreeKirchhoff_starGraph (c : V) (hV : 1 ≤ Fintype.card V) :
    (starGraph c).multiplicativeDegreeKirchhoff =
      ((Fintype.card V : ℝ) - 1) * (2 * (Fintype.card V : ℝ) - 3) := by
  classical
  rcases eq_or_lt_of_le hV with h1 | hV2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    rw [multiplicativeDegreeKirchhoff_of_subsingleton, ← h1]; norm_num
  · have hedge : ((starGraph c).edgeFinset.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hcast : ((starGraph c).edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
        exact_mod_cast (isTree_starGraph c).card_edgeFinset
      linarith
    rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant
        (connected_starGraph c),
      kemenyConstant_starGraph c hV2, hedge]
    ring

end DegreeKirchhoffIndex

/-! ### 3. Chen–Zhang Normalized-Laplacian Spanning-Tree Formula -/

section SpanningTreeFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Polynomial determinant of `G.normLapMatrix + X • 1` on a connected graph `G`:
`det(ℒ(G) + X I) = X * ∏ i : Fin (|V| - 1), (X + λ_i(ℒ(G)))`. -/
theorem det_normLapMatrix_add_X_smul_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ((G.normLapMatrix.map Polynomial.C) + (Polynomial.X : ℝ[X]) • 1).det =
      Polynomial.X *
        ∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X +
            Polynomial.C (G.isHermitian_normLapMatrix.eigenvalues₀
              ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)) := by
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := ↑hL.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hspec : G.normLapMatrix = U * Matrix.diagonal hL.eigenvalues * star U := by
    have hs := hL.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let UC : Matrix V V ℝ[X] := U.map Polynomial.C
  let UstC : Matrix V V ℝ[X] := (star U).map Polynomial.C
  have hUC_mul : UC * UstC = 1 := by
    simpa only [UC, UstC, RingHom.mapMatrix_apply, map_mul, map_one] using
      congrArg (RingHom.mapMatrix Polynomial.C) hUU
  have hmat : G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1 =
      UC * (Matrix.diagonal (fun v : V ↦ Polynomial.C (hL.eigenvalues v) + Polynomial.X)) *
        UstC := by
    have hLmap : G.normLapMatrix.map Polynomial.C =
        UC * Matrix.diagonal (fun v : V ↦ Polynomial.C (hL.eigenvalues v)) * UstC := by
      have hspecC := congrArg (RingHom.mapMatrix Polynomial.C) hspec
      simp only [RingHom.mapMatrix_apply, map_mul] at hspecC
      rw [hspecC]
      congr 1; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    have hXmap : (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) =
        UC * ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])) * UstC := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUC_mul]
    have hinner : Matrix.diagonal (fun v : V ↦ Polynomial.C (hL.eigenvalues v)) +
        (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) =
        Matrix.diagonal (fun v : V ↦ Polynomial.C (hL.eigenvalues v) + Polynomial.X) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hLmap, hXmap, ← hinner, Matrix.mul_add, Matrix.add_mul]
  have hdet_U : UC.det * UstC.det = 1 := by
    rw [← Matrix.det_mul, hUC_mul, Matrix.det_one]
  have hdet_prod : (G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1).det =
      ∏ v : V, (Polynomial.X + Polynomial.C (hL.eigenvalues v)) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc (UC.det * ∏ v : V, (Polynomial.C (hL.eigenvalues v) + Polynomial.X)) * UstC.det
        = (UC.det * UstC.det) * ∏ v : V, (Polynomial.X + Polynomial.C (hL.eigenvalues v)) := by
          rw [mul_assoc, mul_comm (∏ v : V, _), ← mul_assoc]
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ add_comm _ _
      _ = ∏ v : V, (Polynomial.X + Polynomial.C (hL.eigenvalues v)) := by rw [hdet_U, one_mul]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  calc (G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1).det
      = ∏ v : V, (Polynomial.X + Polynomial.C (hL.eigenvalues v)) := hdet_prod
    _ = ∏ j : Fin (Fintype.card V), (Polynomial.X + Polynomial.C (hL.eigenvalues (e j))) :=
        (Fintype.prod_equiv e (fun j ↦ Polynomial.X + Polynomial.C (hL.eigenvalues (e j)))
          (fun v ↦ Polynomial.X + Polynomial.C (hL.eigenvalues v)) fun _ ↦ rfl).symm
    _ = ∏ j : Fin (Fintype.card V), (Polynomial.X + Polynomial.C (hL.eigenvalues₀ j)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hL.eigenvalues_apply_equivOfCardEq]
    _ = ∏ k : Fin (Fintype.card V - 1 + 1),
          (Polynomial.X + Polynomial.C (hL.eigenvalues₀ (finCongr hcard k))) :=
        (Fintype.prod_equiv (finCongr hcard) _ _ fun _ ↦ rfl).symm
    _ = (∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X + Polynomial.C (hL.eigenvalues₀ (finCongr hcard i.castSucc)))) *
          (Polynomial.X +
            Polynomial.C (hL.eigenvalues₀ (finCongr hcard (Fin.last (Fintype.card V - 1))))) :=
        Fin.prod_univ_castSucc _
    _ = Polynomial.X *
          ∏ i : Fin (Fintype.card V - 1),
            (Polynomial.X +
              Polynomial.C (hL.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)) := by
        have hlast_idx :
            finCongr hcard (Fin.last (Fintype.card V - 1)) =
              ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext rfl
        have hlast : hL.eigenvalues₀ (finCongr hcard (Fin.last (Fintype.card V - 1))) = 0 := by
          rw [hlast_idx]; exact eigenvalues₀_normLapMatrix_last_eq_zero_of_connected hG
        rw [hlast, Polynomial.C_0, add_zero, mul_comm]
        rfl

private lemma sqrtDeg_mul_normLapMatrix_add_X_eq_groundedLapMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.sqrtDegMatrix.map Polynomial.C) *
        (G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1) *
        (G.sqrtDegMatrix.map Polynomial.C) =
      groundedLapMatrix G (fun _ _ ↦ (1 : ℝ[X]))
        (fun v ↦ Polynomial.X * Polynomial.C (G.degree v : ℝ)) := by
  have hL_eq : (G.lapMatrix ℝ).map Polynomial.C = weightedLapMatrix G (fun _ _ ↦ (1 : ℝ[X])) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, adjMatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, weightedLapMatrix_apply_same]
      have hdeg : (G.degree i : ℝ) = ∑ k : V, if G.Adj k i then (1 : ℝ) else 0 := by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
          Nat.cast_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [G.adj_comm]
      simp only [G.loopless.irrefl, ↓reduceIte, sub_zero, hdeg, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    · rw [Matrix.diagonal_apply_ne _ hij, weightedLapMatrix_apply_of_ne G _ hij]
      split_ifs <;> simp
  have hD_eq : G.sqrtDegMatrix * G.sqrtDegMatrix =
      Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ)) := by
    rw [G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext v; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsmul_eq : (Polynomial.X : ℝ[X]) •
      ((Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ))).map Polynomial.C) =
      Matrix.diagonal (fun v ↦ Polynomial.X * Polynomial.C (G.degree v : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc (G.sqrtDegMatrix.map Polynomial.C) *
        (G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1) *
        (G.sqrtDegMatrix.map Polynomial.C)
      = (G.sqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix).map Polynomial.C +
          (Polynomial.X : ℝ[X]) • ((G.sqrtDegMatrix * G.sqrtDegMatrix).map Polynomial.C) := by
        simp only [← RingHom.mapMatrix_apply, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, map_mul]
    _ = (G.lapMatrix ℝ).map Polynomial.C +
          (Polynomial.X : ℝ[X]) •
            ((Matrix.diagonal (fun v : V ↦ (G.degree v : ℝ))).map Polynomial.C) := by
        rw [G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix, hD_eq]
    _ = groundedLapMatrix G (fun _ _ ↦ (1 : ℝ[X]))
          (fun v ↦ Polynomial.X * Polynomial.C (G.degree v : ℝ)) := by
        rw [hL_eq, hsmul_eq, groundedLapMatrix_def]

omit [DecidableEq V] in
private lemma coneRootSet_eq_singleton_iff {G : SimpleGraph V} {T : (coneGraph G).SpanningTree}
    {x : V} : coneRootSet T = {x} ↔ coneRoots T = {x} := by
  rw [← coe_coneRoots, ← Finset.coe_inj, Finset.coe_singleton]

private noncomputable def coneSingleRootsEquivProdSpanningTree (G : SimpleGraph V) :
    {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1} ≃ V × G.SpanningTree :=
  let e₁ : {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1} ≃
      Σ x : V, {T : (coneGraph G).SpanningTree // coneRootSet T = {x}} :=
    { toFun := fun ⟨T, hT⟩ ↦
        ⟨(Finset.card_eq_one.mp hT).choose,
          ⟨T, coneRootSet_eq_singleton_iff.mpr (Finset.card_eq_one.mp hT).choose_spec⟩⟩
      invFun := fun ⟨x, ⟨T, hT⟩⟩ ↦
        ⟨T, by rw [coneRootSet_eq_singleton_iff.mp hT, Finset.card_singleton]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨x, ⟨T, hT⟩⟩ ↦ by
        have hcard : (coneRoots T).card = 1 := by
          rw [coneRootSet_eq_singleton_iff.mp hT, Finset.card_singleton]
        have hx : (Finset.card_eq_one.mp hcard).choose = x :=
          Finset.singleton_injective
            ((Finset.card_eq_one.mp hcard).choose_spec.symm.trans
              (coneRootSet_eq_singleton_iff.mp hT))
        refine Sigma.ext hx ?_
        subst hx
        exact heq_of_eq (Subtype.ext rfl) }
  e₁.trans ((Equiv.sigmaCongrRight fun x ↦ coneSingleRootEquivSpanningTree G x).trans
    (Equiv.sigmaEquivProd V G.SpanningTree))

omit [DecidableEq V] in
private lemma coneSingleRootsEquivProdSpanningTree_coneRoots (G : SimpleGraph V)
    (T : {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1}) :
    coneRoots T.val = {(coneSingleRootsEquivProdSpanningTree G T).1} := by
  dsimp only [coneSingleRootsEquivProdSpanningTree, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaEquivProd_apply]
  exact (Finset.card_eq_one.mp T.property).choose_spec

/-- **Chen–Zhang normalized-Laplacian spanning-tree formula.** For any connected finite simple
graph `G` with `m = G.edgeFinset.card` edges and `τ(G) = Fintype.card G.SpanningTree` spanning
trees, `2 * m * τ(G) = (∏ v, d_v) * ∏_{i < |V| - 1} λ_i(ℒ(G))`. -/
theorem two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (G.edgeFinset.card : ℝ) * (Fintype.card G.SpanningTree : ℝ) =
      (∏ v : V, (G.degree v : ℝ)) *
        ∏ i : Fin (Fintype.card V - 1),
          G.isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ := by
  let P_lhs : ℝ[X] :=
    ((G.sqrtDegMatrix.map Polynomial.C) *
      (G.normLapMatrix.map Polynomial.C + (Polynomial.X : ℝ[X]) • 1) *
      (G.sqrtDegMatrix.map Polynomial.C)).det
  let P_rhs : ℝ[X] :=
    (groundedLapMatrix G (fun _ _ ↦ (1 : ℝ[X]))
      (fun v ↦ Polynomial.X * Polynomial.C (G.degree v : ℝ))).det
  have hP : P_lhs = P_rhs :=
    congrArg Matrix.det (sqrtDeg_mul_normLapMatrix_add_X_eq_groundedLapMatrix G)
  have hP_lhs_eq : P_lhs =
      Polynomial.C (∏ v : V, (G.degree v : ℝ)) *
        (Polynomial.X *
          ∏ i : Fin (Fintype.card V - 1),
            (Polynomial.X +
              Polynomial.C (G.isHermitian_normLapMatrix.eigenvalues₀
                ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩))) := by
    have hsqrt_det : G.sqrtDegMatrix.det * G.sqrtDegMatrix.det = ∏ v : V, (G.degree v : ℝ) := by
      rw [G.sqrtDegMatrix_def, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
    dsimp only [P_lhs]
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_normLapMatrix_add_X_smul_one hG]
    set d : ℝ := G.sqrtDegMatrix.det
    set Q : ℝ[X] := ∏ i : Fin (Fintype.card V - 1),
      (Polynomial.X +
        Polynomial.C (G.isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩))
    calc Polynomial.C d * (Polynomial.X * Q) * Polynomial.C d
        = (Polynomial.C d * Polynomial.C d) * (Polynomial.X * Q) := by ring
      _ = Polynomial.C (d * d) * (Polynomial.X * Q) := by rw [map_mul]
      _ = Polynomial.C (∏ v : V, (G.degree v : ℝ)) * (Polynomial.X * Q) := by rw [hsqrt_det]
  have hcoeff_lhs : P_lhs.coeff 1 =
      (∏ v : V, (G.degree v : ℝ)) *
        ∏ i : Fin (Fintype.card V - 1),
          G.isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ := by
    rw [hP_lhs_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp
  have hP_rhs_eq : P_rhs =
      ∑ T : (coneGraph G).SpanningTree,
        Polynomial.C (∏ i ∈ coneRoots T, (G.degree i : ℝ)) * Polynomial.X ^ (coneRoots T).card := by
    dsimp only [P_rhs]
    rw [det_groundedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hw1 : ∀ e : Sym2 V, sym2Weight (fun _ _ ↦ (1 : ℝ[X])) e = 1 := fun _ ↦ rfl
    simp_rw [hw1, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
      ← map_prod, mul_comm]
  have hcoeff_rhs : P_rhs.coeff 1 =
      2 * (G.edgeFinset.card : ℝ) * (Fintype.card G.SpanningTree : ℝ) := by
    rw [hP_rhs_eq, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    have hterm : ∀ T : (coneGraph G).SpanningTree,
        (Polynomial.C (∏ i ∈ coneRoots T, (G.degree i : ℝ)) *
          Polynomial.X ^ (coneRoots T).card).coeff 1 =
          if (coneRoots T).card = 1 then ∏ i ∈ coneRoots T, (G.degree i : ℝ) else 0 := fun T ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h1 : (coneRoots T).card = 1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun T : (coneGraph G).SpanningTree ↦
      (coneRoots T).card = 1)]
    let φ := coneSingleRootsEquivProdSpanningTree G
    have hsub : (∑ T : {T : (coneGraph G).SpanningTree // T ∈ Finset.univ.filter
          (fun T : (coneGraph G).SpanningTree ↦ (coneRoots T).card = 1)},
          ∏ i ∈ coneRoots T.val, (G.degree i : ℝ)) =
        ∑ T : {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1},
          ∏ i ∈ coneRoots T.val, (G.degree i : ℝ) :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
    rw [hsub]
    calc ∑ T : {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1},
            ∏ i ∈ coneRoots T.val, (G.degree i : ℝ)
        = ∑ T : {T : (coneGraph G).SpanningTree // (coneRoots T).card = 1},
            (G.degree (φ T).1 : ℝ) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [coneSingleRootsEquivProdSpanningTree_coneRoots G T, Finset.prod_singleton]
      _ = ∑ p : V × G.SpanningTree, (G.degree p.1 : ℝ) :=
          Fintype.sum_equiv φ _ (fun p ↦ (G.degree p.1 : ℝ)) fun _ ↦ rfl
      _ = (∑ v : V, (G.degree v : ℝ)) * (Fintype.card G.SpanningTree : ℝ) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          exact (Finset.sum_const (G.degree v : ℝ)).trans
            (by rw [Finset.card_univ, nsmul_eq_mul, mul_comm])
      _ = 2 * (G.edgeFinset.card : ℝ) * (Fintype.card G.SpanningTree : ℝ) := by
          have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
            exact_mod_cast G.sum_degrees_eq_twice_card_edges
          rw [hdeg]
  exact (hcoeff_rhs.symm.trans (congrArg (fun p : ℝ[X] ↦ p.coeff 1) hP).symm).trans hcoeff_lhs

/-- Quotient form of the Chen–Zhang normalized-Laplacian spanning-tree formula for connected graphs
on at least two vertices (`Nontrivial V`). -/
theorem card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀_div
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    (Fintype.card G.SpanningTree : ℝ) =
      ((∏ v : V, (G.degree v : ℝ)) *
        ∏ i : Fin (Fintype.card V - 1),
          G.isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) /
        (2 * (G.edgeFinset.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_nontrivial hG)
  rw [eq_div_iff (by positivity)]
  rw [mul_comm (Fintype.card G.SpanningTree : ℝ)]
  exact two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀ hG

end SpanningTreeFormula

/-! ### 4. Concrete Nontrivial Witnesses (`K_2`, `K_3`, `C_4`, and `2K_1`) -/

section Witnesses

/-- The sorted normalized-Laplacian spectrum of `K_2` is `![2, 0]`. -/
theorem eigenvalues₀_normLapMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ = ![2, 0] := by
  refine funext fun (i : Fin 2) ↦ ?_
  have h := (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev i)
  rw [show (Fin.rev (Fin.rev i) : Fin (Fintype.card (Fin 2))) = i from Fin.rev_rev _,
    normAdjEigenvalue_top_fin_two] at h
  have h' : (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ i =
      1 - (![1, -1] : Fin 2 → ℝ) (Fin.rev i) := by
    change (![1, -1] : Fin 2 → ℝ) (Fin.rev i) =
      1 - (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ i at h
    linarith
  rw [h']
  fin_cases i <;> norm_num [Fin.rev]

/-- The sorted normalized-Laplacian spectrum of `K_3` is `![3 / 2, 3 / 2, 0]`. -/
theorem eigenvalues₀_normLapMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀ = ![3 / 2, 3 / 2, 0] := by
  refine funext fun (i : Fin 3) ↦ ?_
  have h := (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev i)
  rw [show (Fin.rev (Fin.rev i) : Fin (Fintype.card (Fin 3))) = i from Fin.rev_rev _,
    normAdjEigenvalue_top_fin_three] at h
  have h' : (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀ i =
      1 - (![1, -1 / 2, -1 / 2] : Fin 3 → ℝ) (Fin.rev i) := by
    change (![1, -1 / 2, -1 / 2] : Fin 3 → ℝ) (Fin.rev i) =
      1 - (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀ i at h
    linarith
  rw [h']
  fin_cases i <;> norm_num [Fin.rev]

/-- The sorted normalized-Laplacian spectrum of the 4-cycle `cycleGraph 4` is `![2, 1, 1, 0]`. -/
theorem eigenvalues₀_normLapMatrix_cycleGraph_four :
    (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀ = ![2, 1, 1, 0] := by
  refine funext fun (i : Fin 4) ↦ ?_
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have h := (cycleGraph 4).normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev i)
  rw [show (Fin.rev (Fin.rev i) : Fin (Fintype.card (Fin 4))) = i from Fin.rev_rev _,
    (cycleGraph 4).normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg (by decide),
    eigenvalues₀_normAdjMatrix_cycleGraph_four] at h
  have h' : (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀ i =
      1 - (![1, 0, 0, -1] : Fin 4 → ℝ) (Fin.rev i) := by
    change (![1, 0, 0, -1] : Fin 4 → ℝ) (Fin.rev i) =
      1 - (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀ i at h
    linarith
  rw [h']
  fin_cases i <;> norm_num [Fin.rev]

/-- Complete graph `K_2` witness: `K(K_2) = 1 / 2`, `R^*(K_2) = 1`, and `τ(K_2) = 1`. -/
theorem degreeKirchhoff_top_fin_two_witness :
    (⊤ : SimpleGraph (Fin 2)).kemenyConstant = 1 / 2 ∧
      (⊤ : SimpleGraph (Fin 2)).multiplicativeDegreeKirchhoff = 1 ∧
      Fintype.card (⊤ : SimpleGraph (Fin 2)).SpanningTree = 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
  have hK : (⊤ : SimpleGraph (Fin 2)).kemenyConstant = 1 / 2 := by
    have hsum : (∑ i : Fin (Fintype.card (Fin 2) - 1),
        ((⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹) =
        ∑ j : Fin 1,
          ((⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ ⟨j.val, by simp⟩)⁻¹ :=
      Fintype.sum_equiv (finCongr (by simp : Fintype.card (Fin 2) - 1 = 1)) _ _ fun _ ↦ rfl
    rw [kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix hconn, hsum, Fin.sum_univ_one,
      eigenvalues₀_normLapMatrix_top_fin_two]
    change ((2 : ℝ)⁻¹ = 1 / 2)
    norm_num
  have hR : (⊤ : SimpleGraph (Fin 2)).multiplicativeDegreeKirchhoff = 1 := by
    rw [multiplicativeDegreeKirchhoff_top (by decide : 1 ≤ 2)]; norm_num
  have hT : Fintype.card (⊤ : SimpleGraph (Fin 2)).SpanningTree = 1 := by
    have hsp := two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀ hconn
    have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    have hdeg : (∏ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ)) = 1 := by
      rw [Fin.prod_univ_two]
      simp
    have heig : (∏ i : Fin (Fintype.card (Fin 2) - 1),
        (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) = 2 := by
      have hprod : (∏ i : Fin (Fintype.card (Fin 2) - 1),
          (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) =
          ∏ j : Fin 1,
            (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ ⟨j.val, by simp⟩ :=
        Fintype.prod_equiv (finCongr (by simp : Fintype.card (Fin 2) - 1 = 1)) _ _ fun _ ↦ rfl
      rw [hprod, Fin.prod_univ_one, eigenvalues₀_normLapMatrix_top_fin_two]
      rfl
    rw [hedge, hdeg, heig] at hsp
    norm_num at hsp
    exact hsp
  exact ⟨hK, hR, hT⟩

/-- Complete graph `K_3` witness: `K(K_3) = 4 / 3`, `R^*(K_3) = 8`, and `τ(K_3) = 3`. -/
theorem degreeKirchhoff_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).kemenyConstant = 4 / 3 ∧
      (⊤ : SimpleGraph (Fin 3)).multiplicativeDegreeKirchhoff = 8 ∧
      Fintype.card (⊤ : SimpleGraph (Fin 3)).SpanningTree = 3 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hK : (⊤ : SimpleGraph (Fin 3)).kemenyConstant = 4 / 3 := by
    have hsum : (∑ i : Fin (Fintype.card (Fin 3) - 1),
        ((⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹) =
        ∑ j : Fin 2,
          ((⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀
            ⟨j.val, by simp; omega⟩)⁻¹ :=
      Fintype.sum_equiv (finCongr (by simp : Fintype.card (Fin 3) - 1 = 2)) _ _ fun _ ↦ rfl
    rw [kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix hconn, hsum, Fin.sum_univ_two,
      eigenvalues₀_normLapMatrix_top_fin_three]
    change (3 / 2 : ℝ)⁻¹ + (3 / 2 : ℝ)⁻¹ = 4 / 3
    norm_num
  have hR : (⊤ : SimpleGraph (Fin 3)).multiplicativeDegreeKirchhoff = 8 := by
    rw [multiplicativeDegreeKirchhoff_top (by decide : 1 ≤ 3)]; norm_num
  have hT : Fintype.card (⊤ : SimpleGraph (Fin 3)).SpanningTree = 3 := by
    have hsp := two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀ hconn
    have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have hdeg : (∏ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).degree v : ℝ)) = 8 := by
      rw [Fin.prod_univ_three]
      simp
      norm_num
    have heig : (∏ i : Fin (Fintype.card (Fin 3) - 1),
        (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) = 9 / 4 := by
      have hprod : (∏ i : Fin (Fintype.card (Fin 3) - 1),
          (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) =
          ∏ j : Fin 2,
            (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvalues₀
              ⟨j.val, by simp; omega⟩ :=
        Fintype.prod_equiv (finCongr (by simp : Fintype.card (Fin 3) - 1 = 2)) _ _ fun _ ↦ rfl
      rw [hprod, Fin.prod_univ_two, eigenvalues₀_normLapMatrix_top_fin_three]
      change (3 / 2 : ℝ) * (3 / 2 : ℝ) = 9 / 4
      norm_num
    rw [hedge, hdeg, heig] at hsp
    norm_num at hsp
    have hreal : (Fintype.card (⊤ : SimpleGraph (Fin 3)).SpanningTree : ℝ) = 3 := by linarith
    exact_mod_cast hreal
  exact ⟨hK, hR, hT⟩

/-- 4-cycle `C_4 = cycleGraph 4` witness: `K(C_4) = 5 / 2`, `R^*(C_4) = 20` (strictly exceeding the
Palacios–Renom lower bound `18 < 20`), and `τ(C_4) = 4`. -/
theorem degreeKirchhoff_cycleGraph_four_witness :
    (cycleGraph 4).kemenyConstant = 5 / 2 ∧
      (cycleGraph 4).multiplicativeDegreeKirchhoff = 20 ∧
      2 * ((cycleGraph 4).edgeFinset.card : ℝ) *
        (((Fintype.card (Fin 4) : ℝ) - 1) ^ 2 / (Fintype.card (Fin 4) : ℝ)) <
        (cycleGraph 4).multiplicativeDegreeKirchhoff ∧
      Fintype.card (cycleGraph 4).SpanningTree = 4 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hedge : (cycleGraph 4).edgeFinset.card = 4 := by decide
  have hK : (cycleGraph 4).kemenyConstant = 5 / 2 := by
    have hsum : (∑ i : Fin (Fintype.card (Fin 4) - 1),
        ((cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)⁻¹) =
        ∑ j : Fin 3,
          ((cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀ ⟨j.val, by simp; omega⟩)⁻¹ :=
      Fintype.sum_equiv (finCongr (by simp : Fintype.card (Fin 4) - 1 = 3)) _ _ fun _ ↦ rfl
    rw [kemenyConstant_eq_sum_inv_eigenvalues₀_normLapMatrix hconn, hsum, Fin.sum_univ_three,
      eigenvalues₀_normLapMatrix_cycleGraph_four]
    change (2 : ℝ)⁻¹ + (1 : ℝ)⁻¹ + (1 : ℝ)⁻¹ = 5 / 2
    norm_num
  have hR : (cycleGraph 4).multiplicativeDegreeKirchhoff = 20 := by
    rw [multiplicativeDegreeKirchhoff_eq_two_mul_card_edges_mul_kemenyConstant hconn, hedge, hK]
    norm_num
  have hstrict :
      2 * ((cycleGraph 4).edgeFinset.card : ℝ) *
        (((Fintype.card (Fin 4) : ℝ) - 1) ^ 2 / (Fintype.card (Fin 4) : ℝ)) <
        (cycleGraph 4).multiplicativeDegreeKirchhoff := by
    rw [hedge, hR, Fintype.card_fin]; norm_num
  have hT : Fintype.card (cycleGraph 4).SpanningTree = 4 := by
    have hsp := two_mul_card_edges_mul_card_spanningTree_eq_prod_degree_mul_prod_eigenvalues₀ hconn
    have hdeg : (∏ v : Fin 4, ((cycleGraph 4).degree v : ℝ)) = 16 := by
      have hreg : ∀ v : Fin 4, ((cycleGraph 4).degree v : ℝ) = 2 := fun v ↦ by
        rw [cycleGraph_degree_three_le (n := 1)]; norm_num
      simp [hreg]; norm_num
    have heig : (∏ i : Fin (Fintype.card (Fin 4) - 1),
        (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) = 2 := by
      have hprod : (∏ i : Fin (Fintype.card (Fin 4) - 1),
          (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) =
          ∏ j : Fin 3,
            (cycleGraph 4).isHermitian_normLapMatrix.eigenvalues₀ ⟨j.val, by simp; omega⟩ :=
        Fintype.prod_equiv (finCongr (by simp : Fintype.card (Fin 4) - 1 = 3)) _ _ fun _ ↦ rfl
      rw [hprod, Fin.prod_univ_three, eigenvalues₀_normLapMatrix_cycleGraph_four]
      change (2 : ℝ) * 1 * 1 = 2
      norm_num
    rw [hedge, hdeg, heig] at hsp
    norm_num at hsp
    have hreal : (Fintype.card (cycleGraph 4).SpanningTree : ℝ) = 4 := by linarith
    exact_mod_cast hreal
  exact ⟨hK, hR, hstrict, hT⟩

/-- Disconnected rank-drop witness on `2K_1 = ⊥ : SimpleGraph (Fin 2)`:
`rank(ℒ(2K_1)) = 0 ≠ 2 - 1`. -/
theorem rank_normLapMatrix_bot_fin_two_witness :
    (⊥ : SimpleGraph (Fin 2)).normLapMatrix.rank = 0 := by
  rw [normLapMatrix_bot, Matrix.rank_zero]

end Witnesses

end SimpleGraph

end
