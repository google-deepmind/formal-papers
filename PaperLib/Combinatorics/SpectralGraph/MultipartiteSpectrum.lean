/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Adjacency Spectra of Complete Multipartite Graphs and Smith's Theorem

This module develops the classical adjacency spectral theory of complete multipartite graphs
(Esser–Harary 1980), general degree bounds on the adjacency spectral radius, zero-insertion for
disjoint unions with isolated vertices, exact sorted spectra of complete equipartite graphs, and
Smith's theorem characterizing finite simple graphs with exactly one positive adjacency eigenvalue
(Cvetković–Doob–Sachs).

## Main declarations

- **Esser–Harary characteristic polynomial**:
  `SimpleGraph.charpoly_completeMultipartiteQuotientMatrix_adjWeight`,
  `SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin`,
  `SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_two`,
  `SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_three`.
- **Degree bounds & Esser–Harary largest-eigenvalue bounds**
:
  `SimpleGraph.avgDegree_le_adjSpectralRadius`, `SimpleGraph.minDegree_le_adjSpectralRadius`,
  `SimpleGraph.adjSpectralRadius_le_maxDegree`,
  `SimpleGraph.sub_last_le_adjEigenvalues_zero_completeMultipartiteGraphFin`,
  `SimpleGraph.adjEigenvalues_zero_completeMultipartiteGraphFin_le_sub_first`.
- **Esser–Harary interlacing & sign counts**:
  `SimpleGraph.symmCompleteMultipartiteQuotientMatrix_adjWeight_eq_diagonal_add_vecMulVec`,
  `SimpleGraph.quotientEigenvalues_completeMultipartite_interlace`,
  `SimpleGraph.quotientEigenvalues_completeMultipartite_zero_pos`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_middle`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_tail`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace`,
  `SimpleGraph.card_pos_adjEigenvalues_completeMultipartiteGraphFin`,
  `SimpleGraph.card_zero_adjEigenvalues_completeMultipartiteGraphFin`,
  `SimpleGraph.card_neg_adjEigenvalues_completeMultipartiteGraphFin`.
- **Isolated-vertex zero insertion & equipartite spectra**
:
  `SimpleGraph.adjEigenvalues_bot_sum`, `SimpleGraph.adjEigenvalues_bot_sum_of_lt`,
  `SimpleGraph.adjEigenvalues_bot_sum_of_mem`, `SimpleGraph.adjEigenvalues_bot_sum_of_le`,
  `SimpleGraph.card_pos_adjEigenvalues_bot_sum`, `SimpleGraph.card_zero_adjEigenvalues_bot_sum`,
  `SimpleGraph.card_neg_adjEigenvalues_bot_sum`,
  `SimpleGraph.charpoly_adjMatrix_completeEquipartiteGraph`,
  `SimpleGraph.adjEigenvalues_completeEquipartiteGraph`,
  `SimpleGraph.adjEigenvalues_completeEquipartiteGraph_two`,
  `SimpleGraph.adjEigenvalues_completeEquipartiteGraph_three`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_two_const`,
  `SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_three_const`.
- **Smith's theorem**:
  `SimpleGraph.isCompleteMultipartite_iff_forall`, `SimpleGraph.Iso.isCompleteMultipartite_iff`,
  `SimpleGraph.isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin`,
  `SimpleGraph.support_nonempty_and_isCompleteMultipartite_induce_support_iff`,
  `SimpleGraph.card_pos_adjEigenvalues_eq_one_iff`,
  `SimpleGraph.card_pos_adjEigenvalues_eq_one_iff_exists_iso_bot_sum_completeMultipartite`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.isCompleteMultipartite_completeMultipartiteGraphFin_one_two`,
  `SimpleGraph.card_pos_adjEigenvalues_completeMultipartiteGraphFin_one_two`,
  `SimpleGraph.not_isCompleteMultipartite_pathGraph_four`,
  `SimpleGraph.card_pos_adjEigenvalues_pathGraph_four`.

## References

* Arthur Braida, Simon Martiel, Ioan Todinca, *Anti-crossings occurrence as exponentially
  closing gaps in Quantum Annealing*, arXiv:2304.12872 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### Private Sorted-Eigenvalue and Multiset Helpers -/

private lemma eigenvalues₀_eq_of_roots_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : Fin (Fintype.card ι) → ℝ)
    (hf : Antitone f) (hroots : A.charpoly.roots = Multiset.map f Finset.univ.val) :
    hA.eigenvalues₀ = f := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma multiset_map_fin_congr {m n : ℕ} (h : m = n) (f : Fin m → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin n ↦ f ⟨i.val, h ▸ i.isLt⟩) Finset.univ.val := by
  subst h; rfl

private lemma multiset_map_fin_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin a ↦ f ⟨i.val, by omega⟩) Finset.univ.val +
        Multiset.map (fun i : Fin b ↦ f ⟨a + i.val, by omega⟩) Finset.univ.val := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map]
  change (↑(List.ofFn f) : Multiset ℝ) =
    ↑((List.ofFn fun i : Fin a ↦ f ⟨i.val, by omega⟩) ++
      (List.ofFn fun i : Fin b ↦ f ⟨a + i.val, by omega⟩))
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [List.length_ofFn] at hi1
  by_cases h : i < a
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
  · have hge : (List.ofFn fun j : Fin a ↦ f ⟨j.val, by omega⟩).length ≤ i := by simp; omega
    rw [List.getElem_ofFn, List.getElem_append_right hge, List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp; omega)

private lemma multiset_map_fin_split3 {N a b c : ℕ} (h : N = a + b + c) (f : Fin N → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin a ↦ f ⟨i.val, by omega⟩) Finset.univ.val +
        Multiset.map (fun i : Fin b ↦ f ⟨a + i.val, by omega⟩) Finset.univ.val +
        Multiset.map (fun i : Fin c ↦ f ⟨a + b + i.val, by omega⟩) Finset.univ.val := by
  subst h; rw [multiset_map_fin_add, multiset_map_fin_add]

private lemma multiset_map_fin_one (f : Fin 1 → ℝ) :
    Multiset.map f Finset.univ.val = {f 0} := by
  rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero]; rfl

private lemma multiset_map_fin_const (k : ℕ) (c : ℝ) :
    Multiset.map (fun _ : Fin k ↦ c) Finset.univ.val = Multiset.replicate k c := by
  rw [Multiset.map_const', ← Finset.card_def, Finset.card_univ, Fintype.card_fin]

private lemma multiset_filter_replicate_of_not {n : ℕ} {a : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (h : ¬ P a) : (Multiset.replicate n a).filter P = 0 :=
  Multiset.filter_eq_nil.mpr fun _ hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ h

private lemma multiset_filter_replicate_of_pos {n : ℕ} {a : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (h : P a) : (Multiset.replicate n a).filter P = Multiset.replicate n a :=
  Multiset.filter_eq_self.mpr fun _ hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ h

private lemma card_filter_adjEigenvalues_eq_card_filter_roots {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card =
      ((G.adjMatrix ℝ).charpoly.roots.filter P).card := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.filter_map, Multiset.card_map]; rfl

private lemma roots_charpoly_diagonal_fin {r : ℕ} (d : Fin r → ℝ) :
    (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hcp : (Matrix.diagonal d).charpoly =
        (Polynomial.X - Polynomial.C (d 0)) * (Matrix.diagonal (d ∘ Fin.succ)).charpoly := by
      rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_succ]; rfl
    have hne1 : Polynomial.X - Polynomial.C (d 0) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : (Matrix.diagonal (d ∘ Fin.succ)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    rw [hcp, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      ih (d ∘ Fin.succ), Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ]
    rfl

private lemma eigenvalues₀_diagonal_of_antitone {r : ℕ} (d : Fin r → ℝ) (hd : Antitone d) :
    (Matrix.isHermitian_diagonal d).eigenvalues₀ = d ∘ finCongr (Fintype.card_fin r) := by
  refine eigenvalues₀_eq_of_roots_charpoly_eq (Matrix.isHermitian_diagonal d)
    (d ∘ finCongr (Fintype.card_fin r)) (fun _ _ hij ↦ hd hij) ?_
  rw [roots_charpoly_diagonal_fin]
  exact (multiset_map_fin_congr (Fintype.card_fin r) (d ∘ finCongr (Fintype.card_fin r))).symm

private lemma adjEigenvalues_eq_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin (Fintype.card V) → ℝ)
    (hf : Antitone f) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    G.adjEigenvalues = f := by
  rw [G.adjEigenvalues_def]
  exact eigenvalues₀_eq_of_roots_charpoly_eq G.isHermitian_adjMatrix_real f hf hroots

/-! ### 2. Esser–Harary Characteristic Polynomial Formula -/

section EsserHararyCharpoly

/-- The characteristic polynomial of the unweighted multipartite quotient matrix
`completeMultipartiteQuotientMatrix p adjWeight` equals
`∏ i, (X + C (p i)) - ∑ i, C (p i) * ∏ j ≠ i, (X + C (p j))`. -/
theorem charpoly_completeMultipartiteQuotientMatrix_adjWeight {r : ℕ} (p : Fin r → ℕ) :
    (completeMultipartiteQuotientMatrix p adjWeight).charpoly =
      (∏ i : Fin r, (Polynomial.X + Polynomial.C (p i : ℝ))) -
        ∑ i : Fin r, Polynomial.C (p i : ℝ) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (p j : ℝ)) := by
  have hQ : completeMultipartiteQuotientMatrix p adjWeight =
      Matrix.of fun i j ↦ if i = j then 0 else (p j : ℝ) := by
    ext i j
    rw [completeMultipartiteQuotientMatrix_apply, Matrix.of_apply]
    split_ifs with hij
    · rfl
    · change (p j : ℝ) * 1 = (p j : ℝ); exact mul_one _
  have hcharmat : (completeMultipartiteQuotientMatrix p adjWeight).charmatrix =
      Matrix.diagonal (fun i : Fin r ↦ Polynomial.X + Polynomial.C (p i : ℝ)) -
        Matrix.vecMulVec (fun _ : Fin r ↦ (1 : ℝ[X])) (fun j : Fin r ↦ Polynomial.C (p j : ℝ)) := by
    rw [hQ]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, Matrix.vecMulVec_apply]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        zero_sub, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        Matrix.vecMulVec_apply, one_mul]
  rw [Matrix.charpoly, hcharmat, Matrix.det_diagonal_sub_vecMulVec]
  simp only [one_mul]

/-- **Esser–Harary characteristic polynomial formula** for complete multipartite graphs: when every
part is nonempty (`∀ i, 1 ≤ p i`),
`χ(K_{p_1,...,p_r}) = X ^ (∑ p_i - r) * (∏ (X + p_i) - ∑ p_i * ∏_{j ≠ i} (X + p_j))`. -/
theorem charpoly_adjMatrix_completeMultipartiteGraphFin {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    ((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((∑ i : Fin r, p i) - r) *
        ((∏ i : Fin r, (Polynomial.X + Polynomial.C (p i : ℝ))) -
          ∑ i : Fin r, Polynomial.C (p i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (p j : ℝ))) := by
  rw [← (completeMultipartiteGraphFin p).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp adjWeight,
    charpoly_completeMultipartiteQuotientMatrix_adjWeight, mul_comm]

/-- Specialization of the Esser–Harary characteristic polynomial formula to complete bipartite
graphs $K_{a,b}$ (`1 ≤ a`, `1 ≤ b`). -/
theorem charpoly_adjMatrix_completeMultipartiteGraphFin_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((completeMultipartiteGraphFin ![a, b]).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (a + b - 2) * (Polynomial.X ^ 2 - Polynomial.C ((a : ℝ) * b)) := by
  rw [charpoly_adjMatrix_completeMultipartiteGraphFin (fun i ↦ by fin_cases i <;> assumption),
    show ∑ i : Fin 2, (![a, b] : Fin 2 → ℕ) i = a + b by simp [Fin.sum_univ_two],
    Fin.prod_univ_two, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finset.prod_singleton, map_mul]
  ring

/-- Specialization of the Esser–Harary characteristic polynomial formula to complete tripartite
graphs $K_{a,b,c}$ (`1 ≤ a`, `1 ≤ b`, `1 ≤ c`). -/
theorem charpoly_adjMatrix_completeMultipartiteGraphFin_three {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ((completeMultipartiteGraphFin ![a, b, c]).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (a + b + c - 3) *
        (Polynomial.X ^ 3 -
          Polynomial.C ((a : ℝ) * b + a * c + b * c) * Polynomial.X -
          Polynomial.C (2 * (a : ℝ) * b * c)) := by
  rw [charpoly_adjMatrix_completeMultipartiteGraphFin (fun i ↦ by fin_cases i <;> assumption),
    show ∑ i : Fin 3, (![a, b, c] : Fin 3 → ℕ) i = a + b + c by simp [Fin.sum_univ_three],
    Fin.prod_univ_three, Fin.sum_univ_three,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, map_ofNat]
  ring

end EsserHararyCharpoly

/-! ### 3. Degree Bounds on Spectral Radius and Esser–Harary Largest-Eigenvalue Bounds -/

section DegreeBounds

variable {V : Type*} [Fintype V]

/-- **Average-degree lower bound** on the adjacency spectral radius of a nonempty finite simple
graph: `(∑ v, G.degree v) / |V| ≤ G.adjSpectralRadius`. -/
theorem avgDegree_le_adjSpectralRadius [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v : ℝ)) / Fintype.card V ≤ G.adjSpectralRadius := by
  let c : V → ℝ := Function.const V 1
  have hc_ne : c ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›; exact Function.ne_iff.mpr ⟨v₀, by simp [c]⟩
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show c ⬝ᵥ c = (Fintype.card V : ℝ) by simp [c, dotProduct],
    show c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = ∑ v : V, (G.degree v : ℝ) by simp [c, dotProduct],
    div_mul_cancel₀ _ hcard_ne]

/-- **Minimum-degree lower bound** on the adjacency spectral radius of any finite simple graph:
`G.minDegree ≤ G.adjSpectralRadius`. -/
theorem minDegree_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.minDegree : ℝ) ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [show G.minDegree = 0 by simp [SimpleGraph.minDegree], Nat.cast_zero,
      adjSpectralRadius_isEmpty]
  · have hsum : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
      simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
        (Nat.cast_le (α := ℝ)).mpr (G.minDegree_le_degree v)
    exact ((le_div_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr hsum).trans
      G.avgDegree_le_adjSpectralRadius

/-- **Maximum-degree upper bound** on the adjacency spectral radius of any finite simple graph:
`G.adjSpectralRadius ≤ G.maxDegree`. -/
theorem adjSpectralRadius_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (G.maxDegree : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]; exact Nat.cast_nonneg _
  · obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hi₀_pos : 0 < v i₀ := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := funext fun j ↦
        le_antisymm ((hmax j (Finset.mem_univ j)).trans hle) (hv_nn j)
      simp [hv0] at hv1
    have hrow := congrFun heig i₀
    simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hbound : G.adjSpectralRadius * v i₀ ≤ (G.maxDegree : ℝ) * v i₀ := by
      calc
        G.adjSpectralRadius * v i₀ = ∑ j ∈ G.neighborFinset i₀, v j := hrow.symm
        _ ≤ ∑ _j ∈ G.neighborFinset i₀, v i₀ :=
          Finset.sum_le_sum fun j _ ↦ hmax j (Finset.mem_univ j)
        _ = (G.degree i₀ : ℝ) * v i₀ := by
          rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
        _ ≤ (G.maxDegree : ℝ) * v i₀ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree i₀)) hi₀_pos.le
    exact le_of_mul_le_mul_right hbound hi₀_pos

/-- **Esser–Harary largest-eigenvalue lower bound**: for `1 ≤ r` and monotone nonempty part sizes
`p : Fin r → ℕ`, the largest adjacency eigenvalue of `completeMultipartiteGraphFin p` is at least
`(∑ i, p i) - p (r - 1)`. -/
theorem sub_last_le_adjEigenvalues_zero_completeMultipartiteGraphFin {r : ℕ} (hr : 1 ≤ r)
    {p : Fin r → ℕ} (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    ((∑ i : Fin r, p i : ℕ) : ℝ) - (p ⟨r - 1, by omega⟩ : ℝ) ≤
      (completeMultipartiteGraphFin p).adjEigenvalues
        ⟨0, by
          rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
          exact lt_of_lt_of_le (hp ⟨0, by omega⟩)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))⟩ := by
  have : Nonempty (Σ i : Fin r, Fin (p i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hp ⟨0, by omega⟩⟩⟩⟩
  rw [← (completeMultipartiteGraphFin p).adjSpectralRadius_eq_adjEigenvalues_zero]
  have hple : p ⟨r - 1, by omega⟩ ≤ ∑ i : Fin r, p i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨u, hu⟩ := (completeMultipartiteGraphFin p).exists_minimal_degree_vertex
  have hmin : (∑ i : Fin r, p i) - p ⟨r - 1, by omega⟩ ≤
      (completeMultipartiteGraphFin p).minDegree := by
    rw [hu, degree_completeMultipartiteGraphFin]
    exact Nat.sub_le_sub_left (hmono (by simp only [Fin.le_def]; omega)) _
  exact ((Nat.cast_sub hple).symm.trans_le (Nat.cast_le.mpr hmin)).trans
    (completeMultipartiteGraphFin p).minDegree_le_adjSpectralRadius

/-- **Esser–Harary largest-eigenvalue upper bound**: for `1 ≤ r` and monotone nonempty part sizes
`p : Fin r → ℕ`, the largest adjacency eigenvalue of `completeMultipartiteGraphFin p` is at most
`(∑ i, p i) - p 0`. -/
theorem adjEigenvalues_zero_completeMultipartiteGraphFin_le_sub_first {r : ℕ} (hr : 1 ≤ r)
    {p : Fin r → ℕ} (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).adjEigenvalues
        ⟨0, by
          rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
          exact lt_of_lt_of_le (hp ⟨0, by omega⟩)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))⟩ ≤
      ((∑ i : Fin r, p i : ℕ) : ℝ) - (p ⟨0, by omega⟩ : ℝ) := by
  have : Nonempty (Σ i : Fin r, Fin (p i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hp ⟨0, by omega⟩⟩⟩⟩
  rw [← (completeMultipartiteGraphFin p).adjSpectralRadius_eq_adjEigenvalues_zero]
  have hple : p ⟨0, by omega⟩ ≤ ∑ i : Fin r, p i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨u, hu⟩ := (completeMultipartiteGraphFin p).exists_maximal_degree_vertex
  have hmax : (completeMultipartiteGraphFin p).maxDegree ≤
      (∑ i : Fin r, p i) - p ⟨0, by omega⟩ := by
    rw [hu, degree_completeMultipartiteGraphFin]
    exact Nat.sub_le_sub_left (hmono (by simp only [Fin.le_def]; omega)) _
  exact ((completeMultipartiteGraphFin p).adjSpectralRadius_le_maxDegree.trans
    (Nat.cast_le.mpr hmax)).trans_eq (Nat.cast_sub hple)

end DegreeBounds

/-! ### 4. Esser–Harary Interlacing Theorem and Eigenvalue Sign Counts -/

section EsserHararyInterlacing

/-- Rank-one plus diagonal decomposition of the symmetrized unweighted multipartite quotient
matrix: `symmCompleteMultipartiteQuotientMatrix p adjWeight = diagonal (-p) + vecMulVec √p √p`. -/
theorem symmCompleteMultipartiteQuotientMatrix_adjWeight_eq_diagonal_add_vecMulVec {r : ℕ}
    (p : Fin r → ℕ) :
    symmCompleteMultipartiteQuotientMatrix p adjWeight =
      Matrix.diagonal (fun i : Fin r ↦ -(p i : ℝ)) +
        Matrix.vecMulVec (fun i : Fin r ↦ Real.sqrt (p i : ℝ))
          (fun i : Fin r ↦ Real.sqrt (p i : ℝ)) := by
  ext i j
  simp only [symmCompleteMultipartiteQuotientMatrix_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  split_ifs with hij
  · subst hij; simp [Real.mul_self_sqrt (Nat.cast_nonneg (p i))]
  · change Real.sqrt ((p i : ℝ) * (p j : ℝ)) * 1 = 0 + Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ)
    rw [mul_one, zero_add, Real.sqrt_mul (Nat.cast_nonneg (p i))]

/-- **Esser–Harary quotient interlacing**: for monotone part sizes `p : Fin r → ℕ`, the sorted
eigenvalues `μ` of `symmCompleteMultipartiteQuotientMatrix p adjWeight` satisfy
`p j ≤ -μ (j + 1) ≤ p (j + 1)` for every `j : Fin (r - 1)`. -/
theorem quotientEigenvalues_completeMultipartite_interlace {r : ℕ} {p : Fin r → ℕ}
    (hmono : Monotone p) (j : Fin (r - 1)) :
    let hS := isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm
    (p ⟨j.val, by omega⟩ : ℝ) ≤ -hS.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩ ∧
      -hS.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩ ≤ (p ⟨j.val + 1, by omega⟩ : ℝ) := by
  intro hS
  have hjlt : j.val < r - 1 := j.isLt
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i : Fin r ↦ -(p i : ℝ))
  let v : Fin r → ℝ := fun i : Fin r ↦ Real.sqrt (p i : ℝ)
  let P : Matrix (Fin r) (Fin r) ℝ := Matrix.vecMulVec v v
  have hDeq : symmCompleteMultipartiteQuotientMatrix p adjWeight = D + P :=
    symmCompleteMultipartiteQuotientMatrix_adjWeight_eq_diagonal_add_vecMulVec p
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
  have hP_psd : P.PosSemidef := by
    simpa [P, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  have hP : P.IsHermitian := hP_psd.isHermitian
  have hP_rank : P.rank ≤ 1 := Matrix.rank_vecMulVec_le v v
  have hDeig : hD.eigenvalues₀ =
      (fun i : Fin r ↦ -(p i : ℝ)) ∘ finCongr (Fintype.card_fin r) :=
    eigenvalues₀_diagonal_of_antitone _ fun a b hab ↦ neg_le_neg (Nat.cast_le.mpr (hmono hab))
  have hSeig : hS.eigenvalues₀ = (hD.add hP).eigenvalues₀ := by
    refine eigenvalues₀_eq_of_roots_charpoly_eq hS _ (hD.add hP).eigenvalues₀_antitone ?_
    rw [hDeq, (hD.add hP).roots_charpoly_eq_eigenvalues₀]; rfl
  constructor
  · have hup := hD.eigenvalues₀_add_le hP
      (i := ⟨j.val, by simp; omega⟩) (j := ⟨1, by simp; omega⟩) (k := ⟨j.val + 1, by simp; omega⟩)
      (by simp)
    have hP1 : hP.eigenvalues₀ ⟨1, by simp; omega⟩ = 0 :=
      hP_psd.eigenvalues₀_eq_zero_of_rank_le hP_rank _ le_rfl
    have hDj : hD.eigenvalues₀ ⟨j.val, by simp; omega⟩ = -(p ⟨j.val, by omega⟩ : ℝ) := by
      rw [hDeig]; rfl
    rw [hSeig]; linarith
  · have hlo := hD.le_eigenvalues₀_add hP
      (i := ⟨j.val + 1, by simp; omega⟩) (j := ⟨r - 1, by simp; omega⟩)
      (k := ⟨j.val + 1, by simp; omega⟩) (by simp; omega)
    have hPlast : 0 ≤ hP.eigenvalues₀ ⟨r - 1, by simp; omega⟩ := hP_psd.eigenvalues₀_nonneg _
    have hDj1 : hD.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩ = -(p ⟨j.val + 1, by omega⟩ : ℝ) := by
      rw [hDeig]; rfl
    rw [hSeig]; linarith

private lemma quotientEigenvalues_completeMultipartite_neg {r : ℕ} {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) (k : Fin (Fintype.card (Fin r))) (hk : 1 ≤ k.val) :
    (isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm).eigenvalues₀
      k < 0 := by
  have hk_lt : k.val < r := by simpa using k.isLt
  have hle := (quotientEigenvalues_completeMultipartite_interlace hmono ⟨k.val - 1, by omega⟩).1
  have hidx : (⟨(k.val - 1) + 1, by simp; omega⟩ : Fin (Fintype.card (Fin r))) = k :=
    Fin.ext (by simp; omega)
  rw [hidx] at hle
  linarith [show (1 : ℝ) ≤ (p ⟨k.val - 1, by omega⟩ : ℝ) from Nat.one_le_cast.mpr (hp _)]

/-- For `2 ≤ r` and monotone nonempty part sizes `p : Fin r → ℕ`, the largest eigenvalue of
`symmCompleteMultipartiteQuotientMatrix p adjWeight` is strictly positive. -/
theorem quotientEigenvalues_completeMultipartite_zero_pos {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    0 < (isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm).eigenvalues₀
      ⟨0, by simp; omega⟩ := by
  let hS := isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm
  have htrace : ∑ i : Fin (Fintype.card (Fin r)), hS.eigenvalues₀ i = 0 := by
    have hsum : ∑ i : Fin (Fintype.card (Fin r)), hS.eigenvalues₀ i =
        ∑ i : Fin r, hS.eigenvalues i :=
      (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
    exact hsum.trans (by simpa [Matrix.trace] using hS.trace_eq_sum_eigenvalues.symm)
  have hsum_erase : ∑ k ∈ Finset.univ.erase ⟨0, by simp; omega⟩, hS.eigenvalues₀ k < 0 :=
    Finset.sum_neg (fun k hk ↦ quotientEigenvalues_completeMultipartite_neg hmono hp k
      (Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hk (Fin.ext h0)))
      ⟨⟨1, by simp; omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by simp; omega⟩)] at htrace
  linarith

private lemma card_sigma_fin {r : ℕ} (p : Fin r → ℕ) :
    Fintype.card (Σ i : Fin r, Fin (p i)) = ∑ i : Fin r, p i := by
  simp [Fintype.card_sigma]

private lemma sum_ge_card_of_one_le {r : ℕ} {p : Fin r → ℕ} (hp : ∀ i, 1 ≤ p i) :
    r ≤ ∑ i : Fin r, p i := by
  calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, p i := Finset.sum_le_sum fun i _ ↦ hp i

private lemma adjEigenvalues_completeMultipartiteGraphFin_eq_piecewise {r : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    let hS := isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm
    let N := ∑ i : Fin r, p i
    ∀ k : Fin (Fintype.card (Σ i : Fin r, Fin (p i))),
      (completeMultipartiteGraphFin p).adjEigenvalues k =
        if k.val = 0 then hS.eigenvalues₀ ⟨0, by simp; omega⟩
        else if k.val ≤ N - r then 0
        else hS.eigenvalues₀ ⟨k.val - (N - r), by
          have hk : k.val < N := by simpa [N, card_sigma_fin] using k.isLt
          have hNr : r ≤ N := sum_ge_card_of_one_le hp
          simp; omega⟩ := by
  intro hS N
  have hNr : r ≤ N := sum_ge_card_of_one_le hp
  have hcardN : Fintype.card (Σ i : Fin r, Fin (p i)) = N := card_sigma_fin p
  have hμ0 : 0 < hS.eigenvalues₀ ⟨0, by simp; omega⟩ :=
    quotientEigenvalues_completeMultipartite_zero_pos hr hmono hp
  let f : Fin (Fintype.card (Σ i : Fin r, Fin (p i))) → ℝ := fun k ↦
    if k.val = 0 then hS.eigenvalues₀ ⟨0, by simp; omega⟩
    else if k.val ≤ N - r then 0
    else hS.eigenvalues₀ ⟨k.val - (N - r), by
      have hk : k.val < N := by rw [← hcardN]; exact k.isLt
      simp; omega⟩
  have hf_anti : Antitone f := by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    dsimp only [f]
    split_ifs with hb0 ha0 ha1 hb1 ha2 ha3
    · exact le_rfl
    · omega
    · omega
    · exact hμ0.le
    · exact le_rfl
    · omega
    · exact hS.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    · exact (quotientEigenvalues_completeMultipartite_neg hmono hp _ (by simp; omega)).le
    · exact hS.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
  have hroots : ((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [← (completeMultipartiteGraphFin p).weightedAdjMatrix_adjWeight_eq_adjMatrix,
      roots_charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp adjWeight,
      charpoly_completeMultipartiteQuotientMatrix_eq_symm hp adjWeight,
      hS.roots_charpoly_eq_eigenvalues₀]
    change Multiset.map hS.eigenvalues₀ Finset.univ.val + Multiset.replicate (N - r) 0 =
      Multiset.map f Finset.univ.val
    rw [multiset_map_fin_split3 (a := 1) (b := N - r) (c := r - 1) (by rw [hcardN]; omega) f,
      multiset_map_fin_congr (show Fintype.card (Fin r) = 1 + (r - 1) by simp; omega)
        hS.eigenvalues₀,
      multiset_map_fin_add]
    have h1 : Multiset.map (fun i : Fin 1 ↦ f ⟨i.val, by rw [hcardN]; omega⟩) Finset.univ.val =
        Multiset.map (fun i : Fin 1 ↦ hS.eigenvalues₀ ⟨i.val, by simp; omega⟩) Finset.univ.val :=
      Multiset.map_congr rfl fun i _ ↦ by
        simp only [f, show i.val = 0 by omega, ↓reduceIte]
    have h2 : Multiset.map (fun i : Fin (N - r) ↦ f ⟨1 + i.val, by rw [hcardN]; omega⟩)
        Finset.univ.val = Multiset.replicate (N - r) 0 := by
      rw [← multiset_map_fin_const (N - r) 0]
      exact Multiset.map_congr rfl fun i _ ↦ by
        simp only [f, show 1 + i.val ≠ 0 by omega, show 1 + i.val ≤ N - r by omega, ↓reduceIte]
    have h3 : Multiset.map (fun i : Fin (r - 1) ↦ f ⟨1 + (N - r) + i.val, by rw [hcardN]; omega⟩)
        Finset.univ.val =
        Multiset.map (fun i : Fin (r - 1) ↦ hS.eigenvalues₀ ⟨1 + i.val, by simp; omega⟩)
          Finset.univ.val :=
      Multiset.map_congr rfl fun i _ ↦ by
        simp only [f, show 1 + (N - r) + i.val ≠ 0 by omega,
          show ¬ (1 + (N - r) + i.val ≤ N - r) by omega, ↓reduceIte]
        congr 1; exact Fin.ext (by simp; omega)
    rw [h1, h2, h3]; abel
  intro k
  exact congrFun (adjEigenvalues_eq_of_roots_eq (completeMultipartiteGraphFin p) f hf_anti hroots) k

/-- **Esser–Harary interlacing (top eigenvalue)**: for `2 ≤ r` and monotone nonempty part sizes
`p : Fin r → ℕ`, the largest adjacency eigenvalue of `completeMultipartiteGraphFin p` equals the
largest quotient eigenvalue and is strictly positive. -/
theorem adjEigenvalues_completeMultipartiteGraphFin_zero {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).adjEigenvalues
        ⟨0, by rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩ =
      (isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm).eigenvalues₀
        ⟨0, by simp; omega⟩ ∧
      0 < (completeMultipartiteGraphFin p).adjEigenvalues
        ⟨0, by rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩ := by
  have heq := adjEigenvalues_completeMultipartiteGraphFin_eq_piecewise hr hmono hp
    ⟨0, by rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩
  simp only [↓reduceIte] at heq
  exact ⟨heq, heq ▸ quotientEigenvalues_completeMultipartite_zero_pos hr hmono hp⟩

/-- **Esser–Harary interlacing (zero eigenvalues)**: for `2 ≤ r` and monotone nonempty part sizes
`p : Fin r → ℕ`, every eigenvalue of `completeMultipartiteGraphFin p` with index
`1 ≤ k.1 ≤ (∑ i, p i) - r` vanishes. -/
theorem adjEigenvalues_completeMultipartiteGraphFin_middle {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i)
    (k : Fin (Fintype.card (Σ i : Fin r, Fin (p i))))
    (hk₁ : 1 ≤ k.val) (hk₂ : k.val ≤ (∑ i : Fin r, p i) - r) :
    (completeMultipartiteGraphFin p).adjEigenvalues k = 0 := by
  have heq := adjEigenvalues_completeMultipartiteGraphFin_eq_piecewise hr hmono hp k
  simp only [show k.val ≠ 0 by omega, ↓reduceIte, hk₂] at heq
  exact heq

/-- **Esser–Harary interlacing (negative tail identification)**: for `2 ≤ r` and monotone nonempty
part sizes `p : Fin r → ℕ`, the last `r - 1` adjacency eigenvalues of
`completeMultipartiteGraphFin p` coincide with the negative quotient eigenvalues `μ (j + 1)`. -/
theorem adjEigenvalues_completeMultipartiteGraphFin_tail {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) (j : Fin (r - 1)) :
    (completeMultipartiteGraphFin p).adjEigenvalues
        ⟨(∑ i : Fin r, p i) - r + 1 + j.val, by
          rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩ =
      (isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm).eigenvalues₀
        ⟨j.val + 1, by simp; omega⟩ := by
  have hNr := sum_ge_card_of_one_le hp
  have heq := adjEigenvalues_completeMultipartiteGraphFin_eq_piecewise hr hmono hp
    ⟨(∑ i : Fin r, p i) - r + 1 + j.val, by rw [card_sigma_fin]; omega⟩
  simp only [show (∑ i : Fin r, p i) - r + 1 + j.val ≠ 0 by omega,
    show ¬ ((∑ i : Fin r, p i) - r + 1 + j.val ≤ (∑ i : Fin r, p i) - r) by omega,
    ↓reduceIte] at heq
  rw [heq]; congr 1; exact Fin.ext (by simp; omega)

/-- **Esser–Harary interlacing theorem**: for `2 ≤ r` and monotone nonempty part sizes
`p : Fin r → ℕ`, the `r - 1` negative adjacency eigenvalues of `completeMultipartiteGraphFin p`
interlace the negated part sizes: `p j ≤ -λ_{(∑ p_i) - r + 1 + j} ≤ p (j + 1)` for every
`j : Fin (r - 1)`. -/
theorem adjEigenvalues_completeMultipartiteGraphFin_interlace {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) (j : Fin (r - 1)) :
    (p ⟨j.val, by omega⟩ : ℝ) ≤
        -(completeMultipartiteGraphFin p).adjEigenvalues
          ⟨(∑ i : Fin r, p i) - r + 1 + j.val, by
            rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩ ∧
      -(completeMultipartiteGraphFin p).adjEigenvalues
          ⟨(∑ i : Fin r, p i) - r + 1 + j.val, by
            rw [card_sigma_fin]; have := sum_ge_card_of_one_le hp; omega⟩ ≤
        (p ⟨j.val + 1, by omega⟩ : ℝ) := by
  rw [adjEigenvalues_completeMultipartiteGraphFin_tail hr hmono hp j]
  exact quotientEigenvalues_completeMultipartite_interlace hmono j

private def completeMultipartitePermIso {r : ℕ} (p : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    completeMultipartiteGraphFin (p ∘ σ) ≃g completeMultipartiteGraphFin p where
  toFun v := ⟨σ v.1, v.2⟩
  invFun v := ⟨σ.symm v.1, Equiv.cast (by simp) v.2⟩
  left_inv v := by cases v; exact Sigma.ext (by simp) (by simp)
  right_inv v := by cases v; exact Sigma.ext (by simp) (by simp)
  map_rel_iff' := by intro u v; simp

private lemma card_filter_adjEigenvalues_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card =
      (Finset.univ.filter fun i ↦ P (H.adjEigenvalues i)).card := by
  rw [e.adjEigenvalues_eq]
  exact Finset.card_equiv (finCongr (Fintype.card_congr e.toEquiv)) fun _ ↦ by simp

private lemma sign_counts_completeMultipartiteGraphFin_of_monotone {r : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hmono : Monotone p) (hp : ∀ i, 1 ≤ p i) :
    (Finset.univ.filter fun i ↦ 0 < (completeMultipartiteGraphFin p).adjEigenvalues i).card = 1 ∧
      (Finset.univ.filter fun i ↦
        (completeMultipartiteGraphFin p).adjEigenvalues i = 0).card = (∑ i : Fin r, p i) - r ∧
      (Finset.univ.filter fun i ↦
        (completeMultipartiteGraphFin p).adjEigenvalues i < 0).card = r - 1 := by
  let hS := isHermitian_symmCompleteMultipartiteQuotientMatrix p adjWeight adjWeight_comm
  have hμ0 : 0 < hS.eigenvalues₀ ⟨0, by simp; omega⟩ :=
    quotientEigenvalues_completeMultipartite_zero_pos hr hmono hp
  have hμneg : ∀ j : Fin (r - 1), hS.eigenvalues₀ ⟨1 + j.val, by simp; omega⟩ < 0 := fun j ↦
    quotientEigenvalues_completeMultipartite_neg hmono hp _ (by simp)
  let tail : Multiset ℝ :=
    Multiset.map (fun j : Fin (r - 1) ↦ hS.eigenvalues₀ ⟨1 + j.val, by simp; omega⟩) Finset.univ.val
  have hroots : ((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.roots =
      {hS.eigenvalues₀ ⟨0, by simp; omega⟩} + tail +
        Multiset.replicate ((∑ i : Fin r, p i) - r) 0 := by
    rw [← (completeMultipartiteGraphFin p).weightedAdjMatrix_adjWeight_eq_adjMatrix,
      roots_charpoly_weightedAdjMatrix_completeMultipartiteGraphFin hp adjWeight,
      charpoly_completeMultipartiteQuotientMatrix_eq_symm hp adjWeight,
      hS.roots_charpoly_eq_eigenvalues₀]
    change Multiset.map hS.eigenvalues₀ Finset.univ.val +
      Multiset.replicate ((∑ i : Fin r, p i) - r) 0 = _
    rw [multiset_map_fin_congr (show Fintype.card (Fin r) = 1 + (r - 1) by simp; omega)
      hS.eigenvalues₀, multiset_map_fin_add, multiset_map_fin_one]; rfl
  have htail_pos : tail.filter (fun x ↦ 0 < x) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx ↦ by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact not_lt.mpr (hμneg j).le
  have htail_zero : tail.filter (fun x ↦ x = 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx ↦ by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact (hμneg j).ne
  have htail_neg : tail.filter (fun x ↦ x < 0) = tail :=
    Multiset.filter_eq_self.mpr fun _ hx ↦ by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact hμneg j
  refine ⟨?_, ?_, ?_⟩
  · rw [card_filter_adjEigenvalues_eq_card_filter_roots (completeMultipartiteGraphFin p)
      (fun x ↦ 0 < x), hroots, Multiset.filter_add, Multiset.filter_add, Multiset.card_add,
      Multiset.card_add, multiset_filter_replicate_of_not (fun x ↦ 0 < x) (lt_irrefl 0),
      Multiset.card_zero, add_zero, Multiset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hμ0 h), Multiset.card_singleton, htail_pos,
      Multiset.card_zero, add_zero]
  · rw [card_filter_adjEigenvalues_eq_card_filter_roots (completeMultipartiteGraphFin p)
      (fun x ↦ x = 0), hroots, Multiset.filter_add, Multiset.filter_add, Multiset.card_add,
      Multiset.card_add, multiset_filter_replicate_of_pos (fun x ↦ x = 0) rfl,
      Multiset.card_replicate, Multiset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hμ0.ne'), Multiset.empty_eq_zero, Multiset.card_zero,
      zero_add, htail_zero, Multiset.card_zero, zero_add]
  · rw [card_filter_adjEigenvalues_eq_card_filter_roots (completeMultipartiteGraphFin p)
      (fun x ↦ x < 0), hroots, Multiset.filter_add, Multiset.filter_add, Multiset.card_add,
      Multiset.card_add, multiset_filter_replicate_of_not (fun x ↦ x < 0) (lt_irrefl 0),
      Multiset.card_zero, add_zero, Multiset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hμ0.le)), Multiset.empty_eq_zero,
      Multiset.card_zero, zero_add, htail_neg, Multiset.card_map, ← Finset.card_def,
      Finset.card_univ, Fintype.card_fin]

/-- For any `2 ≤ r` and arbitrary nonempty part sizes `p : Fin r → ℕ`, the complete multipartite
graph `completeMultipartiteGraphFin p` has exactly `1` strictly positive adjacency eigenvalue. -/
theorem card_pos_adjEigenvalues_completeMultipartiteGraphFin {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (Finset.univ.filter fun i ↦
      0 < (completeMultipartiteGraphFin p).adjEigenvalues i).card = 1 := by
  let σ : Equiv.Perm (Fin r) := Tuple.sort p
  rw [← card_filter_adjEigenvalues_iso (completeMultipartitePermIso p σ) (fun x ↦ 0 < x)]
  exact (sign_counts_completeMultipartiteGraphFin_of_monotone hr (Tuple.monotone_sort p)
    (fun i ↦ hp (σ i))).1

/-- For any `2 ≤ r` and arbitrary nonempty part sizes `p : Fin r → ℕ`, the complete multipartite
graph `completeMultipartiteGraphFin p` has exactly `(∑ i, p i) - r` zero adjacency eigenvalues. -/
theorem card_zero_adjEigenvalues_completeMultipartiteGraphFin {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (Finset.univ.filter fun i ↦ (completeMultipartiteGraphFin p).adjEigenvalues i = 0).card =
      (∑ i : Fin r, p i) - r := by
  let σ : Equiv.Perm (Fin r) := Tuple.sort p
  rw [← card_filter_adjEigenvalues_iso (completeMultipartitePermIso p σ) (fun x ↦ x = 0),
    (sign_counts_completeMultipartiteGraphFin_of_monotone hr (Tuple.monotone_sort p)
      (fun i ↦ hp (σ i))).2.1]
  exact congrArg (· - r) (Equiv.sum_comp σ p)

/-- For any `2 ≤ r` and arbitrary nonempty part sizes `p : Fin r → ℕ`, the complete multipartite
graph `completeMultipartiteGraphFin p` has exactly `r - 1` strictly negative adjacency eigenvalues.
-/
theorem card_neg_adjEigenvalues_completeMultipartiteGraphFin {r : ℕ} (hr : 2 ≤ r) {p : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (Finset.univ.filter fun i ↦ (completeMultipartiteGraphFin p).adjEigenvalues i < 0).card =
      r - 1 := by
  let σ : Equiv.Perm (Fin r) := Tuple.sort p
  rw [← card_filter_adjEigenvalues_iso (completeMultipartitePermIso p σ) (fun x ↦ x < 0)]
  exact (sign_counts_completeMultipartiteGraphFin_of_monotone hr (Tuple.monotone_sort p)
    (fun i ↦ hp (σ i))).2.2

end EsserHararyInterlacing

/-! ### 5. Disjoint Union with Isolated Vertices and Exact Equipartite Spectra -/

section BotSumAndEquipartite

private lemma roots_charpoly_bot_sum_adjMatrix_real {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    (((⊥ : SimpleGraph (Fin t)) ⊕g G).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate t 0 + (G.adjMatrix ℝ).charpoly.roots := by
  have hbot : ((⊥ : SimpleGraph (Fin t)).adjMatrix ℝ).charpoly = Polynomial.X ^ t := by
    rw [show (⊥ : SimpleGraph (Fin t)).adjMatrix ℝ = 0 by ext; simp [adjMatrix_apply],
      Matrix.charpoly_zero, Fintype.card_fin]
  rw [adjMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂, hbot,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_pow t).ne_zero
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Multiset.nsmul_singleton]

/-- **Zero-insertion formula for disjoint union with isolated vertices**: for any finite simple
graph `G` on `W` with `k` strictly positive adjacency eigenvalues, the sorted eigenvalues of
`(⊥ : SimpleGraph (Fin t)) ⊕g G` are obtained by inserting `t` zeros immediately after the `k`
positive eigenvalues of `G`. -/
theorem adjEigenvalues_bot_sum {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin t ⊕ W))) :
    let k := (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card
    ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i =
      if h₁ : i.val < k then
        G.adjEigenvalues ⟨i.val, lt_of_lt_of_le h₁ (by
          simpa using Finset.card_le_univ
            (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j))⟩
      else if h₂ : i.val < k + t then 0
      else
        G.adjEigenvalues ⟨i.val - t, by
          have hi : i.val < t + Fintype.card W := by simpa [Fintype.card_sum] using i.isLt
          omega⟩ := by
  intro k
  have hk_le : k ≤ Fintype.card W := by
    simpa [k] using Finset.card_le_univ (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j)
  have hcard : Fintype.card (Fin t ⊕ W) = t + Fintype.card W := by simp
  have hpos_iff : ∀ j : Fin (Fintype.card W), 0 < G.adjEigenvalues j ↔ j.val < k := fun j ↦
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone G.adjEigenvalues_antitone).symm
  let f : Fin (Fintype.card (Fin t ⊕ W)) → ℝ := fun m ↦
    if h₁ : m.val < k then G.adjEigenvalues ⟨m.val, lt_of_lt_of_le h₁ hk_le⟩
    else if h₂ : m.val < k + t then 0
    else G.adjEigenvalues ⟨m.val - t, by
      have hm : m.val < t + Fintype.card W := by rw [← hcard]; exact m.isLt
      omega⟩
  have hf_anti : Antitone f := by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    have hb_lt : b.val < t + Fintype.card W := by rw [← hcard]; exact b.isLt
    dsimp only [f]
    by_cases ha1 : a.val < k
    · simp only [ha1, ↓reduceDIte]
      by_cases hb1 : b.val < k
      · simp only [hb1, ↓reduceDIte]
        exact G.adjEigenvalues_antitone (by simp only [Fin.le_def]; omega)
      · simp only [hb1, ↓reduceDIte]
        by_cases hb2 : b.val < k + t
        · simp only [hb2, ↓reduceDIte]
          exact ((hpos_iff ⟨a.val, lt_of_lt_of_le ha1 hk_le⟩).mpr ha1).le
        · simp only [hb2, ↓reduceDIte]
          exact G.adjEigenvalues_antitone (by simp only [Fin.le_def]; omega)
    · have hb1 : ¬ b.val < k := by omega
      simp only [ha1, hb1, ↓reduceDIte]
      by_cases ha2 : a.val < k + t
      · simp only [ha2, ↓reduceDIte]
        by_cases hb2 : b.val < k + t
        · simp only [hb2, ↓reduceDIte, le_rfl]
        · simp only [hb2, ↓reduceDIte]
          exact le_of_not_gt fun hpos ↦ by
            have := (hpos_iff ⟨b.val - t, by omega⟩).mp hpos
            simp at this; omega
      · simp only [ha2, show ¬ b.val < k + t by omega, ↓reduceDIte]
        exact G.adjEigenvalues_antitone (by simp only [Fin.le_def]; omega)
  have hroots : (((⊥ : SimpleGraph (Fin t)) ⊕g G).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [roots_charpoly_bot_sum_adjMatrix_real, G.roots_charpoly_adjMatrix_real,
      multiset_map_fin_split3 (a := k) (b := t) (c := Fintype.card W - k)
        (by rw [hcard]; omega) f,
      multiset_map_fin_congr (show Fintype.card W = k + (Fintype.card W - k) by omega)
        G.adjEigenvalues,
      multiset_map_fin_add]
    have h1 : Multiset.map (fun j : Fin k ↦ f ⟨j.val, by rw [hcard]; omega⟩) Finset.univ.val =
        Multiset.map (fun j : Fin k ↦ G.adjEigenvalues ⟨j.val, by omega⟩) Finset.univ.val :=
      Multiset.map_congr rfl fun j _ ↦ by simp only [f, j.isLt, ↓reduceDIte]
    have h2 : Multiset.map (fun j : Fin t ↦ f ⟨k + j.val, by rw [hcard]; omega⟩) Finset.univ.val =
        Multiset.replicate t 0 := by
      rw [← multiset_map_fin_const t 0]
      exact Multiset.map_congr rfl fun j _ ↦ by
        simp only [f, show ¬ (k + j.val < k) by omega, show k + j.val < k + t by omega, ↓reduceDIte]
    have h3 : Multiset.map (fun j : Fin (Fintype.card W - k) ↦
        f ⟨k + t + j.val, by rw [hcard]; omega⟩) Finset.univ.val =
        Multiset.map (fun j : Fin (Fintype.card W - k) ↦ G.adjEigenvalues ⟨k + j.val, by omega⟩)
          Finset.univ.val :=
      Multiset.map_congr rfl fun j _ ↦ by
        simp only [f, show ¬ (k + t + j.val < k) by omega,
          show ¬ (k + t + j.val < k + t) by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
    rw [h1, h2, h3]; abel
  exact congrFun (adjEigenvalues_eq_of_roots_eq ((⊥ : SimpleGraph (Fin t)) ⊕g G) f hf_anti hroots) i

/-- Positive-part projection of `adjEigenvalues_bot_sum`: for `i.1` below the number of positive
eigenvalues of `G`, `((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i = G.adjEigenvalues i`. -/
theorem adjEigenvalues_bot_sum_of_lt {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin t ⊕ W)))
    (hi : i.val < (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card) :
    ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i =
      G.adjEigenvalues ⟨i.val, lt_of_lt_of_le hi (by
        simpa using Finset.card_le_univ
          (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j))⟩ := by
  rw [adjEigenvalues_bot_sum]; simp only [hi, ↓reduceDIte]

/-- Zero-insertion block of `adjEigenvalues_bot_sum`: for `k ≤ i.1 < k + t`,
`((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i = 0`. -/
theorem adjEigenvalues_bot_sum_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin t ⊕ W)))
    (hi₁ : (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card ≤ i.val)
    (hi₂ : i.val < (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card + t) :
    ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i = 0 := by
  rw [adjEigenvalues_bot_sum]; simp only [not_lt.mpr hi₁, hi₂, ↓reduceDIte]

/-- Nonpositive tail of `adjEigenvalues_bot_sum`: for `k + t ≤ i.1`,
`((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i = G.adjEigenvalues (i - t)`. -/
theorem adjEigenvalues_bot_sum_of_le {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin t ⊕ W)))
    (hi : (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card + t ≤ i.val) :
    ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i =
      G.adjEigenvalues ⟨i.val - t, by
        have hlt : i.val < t + Fintype.card W := by simpa [Fintype.card_sum] using i.isLt
        omega⟩ := by
  have hnot1 : ¬ (i.val < (Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j).card) := by omega
  rw [adjEigenvalues_bot_sum]; simp only [hnot1, not_lt.mpr hi, ↓reduceDIte]

private lemma card_filter_bot_sum_of_not_zero {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (P : ℝ → Prop) [DecidablePred P] (hP0 : ¬ P 0) :
    (Finset.univ.filter fun i ↦ P (((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i)).card =
      (Finset.univ.filter fun i ↦ P (G.adjEigenvalues i)).card := by
  rw [card_filter_adjEigenvalues_eq_card_filter_roots ((⊥ : SimpleGraph (Fin t)) ⊕g G) P,
    card_filter_adjEigenvalues_eq_card_filter_roots G P, roots_charpoly_bot_sum_adjMatrix_real,
    Multiset.filter_add, Multiset.card_add, multiset_filter_replicate_of_not P hP0,
    Multiset.card_zero, zero_add]

/-- Adding `t` isolated vertices does not change the number of strictly positive adjacency
eigenvalues. -/
theorem card_pos_adjEigenvalues_bot_sum {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦
        0 < ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i).card =
      (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card :=
  card_filter_bot_sum_of_not_zero t G (fun x ↦ 0 < x) (lt_irrefl 0)

/-- Adding `t` isolated vertices does not change the number of strictly negative adjacency
eigenvalues. -/
theorem card_neg_adjEigenvalues_bot_sum {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦
        ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i < 0).card =
      (Finset.univ.filter fun i ↦ G.adjEigenvalues i < 0).card :=
  card_filter_bot_sum_of_not_zero t G (fun x ↦ x < 0) (lt_irrefl 0)

/-- Adding `t` isolated vertices increases the multiplicity of `0` as an adjacency eigenvalue by
exactly `t`. -/
theorem card_zero_adjEigenvalues_bot_sum {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦
        ((⊥ : SimpleGraph (Fin t)) ⊕g G).adjEigenvalues i = 0).card =
      t + (Finset.univ.filter fun i ↦ G.adjEigenvalues i = 0).card := by
  rw [card_filter_adjEigenvalues_eq_card_filter_roots ((⊥ : SimpleGraph (Fin t)) ⊕g G)
    (fun x ↦ x = 0),
    card_filter_adjEigenvalues_eq_card_filter_roots G (fun x ↦ x = 0),
    roots_charpoly_bot_sum_adjMatrix_real, Multiset.filter_add, Multiset.card_add,
    multiset_filter_replicate_of_pos (fun x ↦ x = 0) rfl, Multiset.card_replicate]

/-- For `1 ≤ r` and `1 ≤ n`, the unweighted adjacency characteristic polynomial of the complete
equipartite graph `completeEquipartiteGraph r n` factors as
`(X - C ((r - 1) * n)) * (X + C n) ^ (r - 1) * X ^ (r * n - r)`. -/
theorem charpoly_adjMatrix_completeEquipartiteGraph {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ((completeEquipartiteGraph r n).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((r - 1 : ℕ) : ℝ) * (n : ℝ))) *
        (Polynomial.X + Polynomial.C (n : ℝ)) ^ (r - 1) *
        Polynomial.X ^ (r * n - r) := by
  rw [← (completeEquipartiteGraph r n).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_completeEquipartiteGraph hr hn adjWeight]
  simp only [adjWeight_self, mul_one]

/-- Exact sorted adjacency spectrum of the complete equipartite graph `completeEquipartiteGraph r n`
for `2 ≤ r` and `1 ≤ n`: `(r - 1) * n` at index `0`, `0` on `1 ≤ i ≤ r * (n - 1)`, and `-n` on
`r * (n - 1) < i`. -/
theorem adjEigenvalues_completeEquipartiteGraph {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin r × Fin n))) :
    (completeEquipartiteGraph r n).adjEigenvalues i =
      if i.val = 0 then ((r - 1 : ℕ) : ℝ) * (n : ℝ)
      else if i.val ≤ r * (n - 1) then 0 else -(n : ℝ) := by
  have hsub : r * n - r = r * (n - 1) := by rw [Nat.mul_sub, mul_one]
  have hr_le : r ≤ r * n := Nat.le_mul_of_pos_right r (by omega)
  have hsplit_eq : Fintype.card (Fin r × Fin n) = 1 + r * (n - 1) + (r - 1) := by
    rw [show Fintype.card (Fin r × Fin n) = r * n by simp, ← hsub]; omega
  let f : Fin (Fintype.card (Fin r × Fin n)) → ℝ := fun k ↦
    if k.val = 0 then ((r - 1 : ℕ) : ℝ) * (n : ℝ)
    else if k.val ≤ r * (n - 1) then 0 else -(n : ℝ)
  have hf_anti : Antitone f := fun a b (hab : a.val ≤ b.val) ↦ by
    have hpos : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
    have hneg : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    dsimp only [f]; split_ifs <;> first | omega | linarith
  have hroots : ((completeEquipartiteGraph r n).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [← (completeEquipartiteGraph r n).weightedAdjMatrix_adjWeight_eq_adjMatrix,
      roots_charpoly_weightedAdjMatrix_completeEquipartiteGraph (by omega) hn adjWeight]
    simp only [adjWeight_self, mul_one]
    rw [multiset_map_fin_split3 hsplit_eq f]
    have h1 : Multiset.map (fun j : Fin 1 ↦ f ⟨j.val, by omega⟩) Finset.univ.val =
        {((r - 1 : ℕ) : ℝ) * (n : ℝ)} := by
      rw [multiset_map_fin_one]; simp only [f, Fin.val_zero, ↓reduceIte]
    have h2 : Multiset.map (fun j : Fin (r * (n - 1)) ↦ f ⟨1 + j.val, by omega⟩)
        Finset.univ.val = Multiset.replicate (r * n - r) 0 := by
      rw [hsub, ← multiset_map_fin_const (r * (n - 1)) 0]
      exact Multiset.map_congr rfl fun j _ ↦ by
        simp only [f, show 1 + j.val ≠ 0 by omega, show 1 + j.val ≤
            r * (n - 1) by omega, ↓reduceIte]
    have h3 : Multiset.map (fun j : Fin (r - 1) ↦ f ⟨1 + r * (n - 1) + j.val, by omega⟩)
        Finset.univ.val = Multiset.replicate (r - 1) (-(n : ℝ)) := by
      rw [← multiset_map_fin_const (r - 1) (-(n : ℝ))]
      exact Multiset.map_congr rfl fun j _ ↦ by
        simp only [f, show 1 + r * (n - 1) + j.val ≠ 0 by omega,
          show ¬ (1 + r * (n - 1) + j.val ≤ r * (n - 1)) by omega, ↓reduceIte]
    rw [h1, h2, h3]; abel
  exact congrFun (adjEigenvalues_eq_of_roots_eq (completeEquipartiteGraph r n) f hf_anti hroots) i

/-- Exact sorted adjacency spectrum of the balanced complete bipartite graph `K_{n,n}` (`1 ≤ n`). -/
theorem adjEigenvalues_completeEquipartiteGraph_two {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin 2 × Fin n))) :
    (completeEquipartiteGraph 2 n).adjEigenvalues i =
      if i.val = 0 then (n : ℝ) else if i.val ≤ 2 * (n - 1) then 0 else -(n : ℝ) := by
  simpa using adjEigenvalues_completeEquipartiteGraph (r := 2) (by omega) hn i

/-- Exact sorted adjacency spectrum of the balanced complete tripartite graph `K_{n,n,n}` (`1 ≤ n`).
-/
theorem adjEigenvalues_completeEquipartiteGraph_three {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin 3 × Fin n))) :
    (completeEquipartiteGraph 3 n).adjEigenvalues i =
      if i.val = 0 then 2 * (n : ℝ) else if i.val ≤ 3 * (n - 1) then 0 else -(n : ℝ) := by
  simpa using adjEigenvalues_completeEquipartiteGraph (r := 3) (by omega) hn i

private def completeMultipartiteConstIso {r n : ℕ} {p : Fin r → ℕ} (hp : ∀ j, p j = n) :
    completeMultipartiteGraphFin p ≃g completeEquipartiteGraph r n where
  toFun v := (v.1, Fin.cast (hp v.1) v.2)
  invFun v := ⟨v.1, Fin.cast (hp v.1).symm v.2⟩
  left_inv v := by cases v; ext <;> simp
  right_inv v := by cases v; ext <;> simp
  map_rel_iff' := by intro u v; rfl

/-- Exact sorted adjacency spectrum of `completeMultipartiteGraphFin ![n, n]` (`1 ≤ n`). -/
theorem adjEigenvalues_completeMultipartiteGraphFin_two_const {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Σ j : Fin 2, Fin ((![n, n] : Fin 2 → ℕ) j)))) :
    (completeMultipartiteGraphFin ![n, n]).adjEigenvalues i =
      if i.val = 0 then (n : ℝ) else if i.val ≤ 2 * (n - 1) then 0 else -(n : ℝ) := by
  have hp : ∀ j : Fin 2, (![n, n] : Fin 2 → ℕ) j = n := fun j ↦ by fin_cases j <;> rfl
  rw [(completeMultipartiteConstIso hp).adjEigenvalues_eq, Function.comp_apply,
    adjEigenvalues_completeEquipartiteGraph_two hn]; rfl

/-- Exact sorted adjacency spectrum of `completeMultipartiteGraphFin ![n, n, n]` (`1 ≤ n`). -/
theorem adjEigenvalues_completeMultipartiteGraphFin_three_const {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Σ j : Fin 3, Fin ((![n, n, n] : Fin 3 → ℕ) j)))) :
    (completeMultipartiteGraphFin ![n, n, n]).adjEigenvalues i =
      if i.val = 0 then 2 * (n : ℝ) else if i.val ≤ 3 * (n - 1) then 0 else -(n : ℝ) := by
  have hp : ∀ j : Fin 3, (![n, n, n] : Fin 3 → ℕ) j = n := fun j ↦ by fin_cases j <;> rfl
  rw [(completeMultipartiteConstIso hp).adjEigenvalues_eq, Function.comp_apply,
    adjEigenvalues_completeEquipartiteGraph_three hn]; rfl

end BotSumAndEquipartite

/-! ### 6. Smith's Theorem -/

section SmithTheorem

/-- Pointwise non-adjacency transitivity characterization of `SimpleGraph.IsCompleteMultipartite`.
-/
theorem isCompleteMultipartite_iff_forall {V : Type*} (G : SimpleGraph V) :
    G.IsCompleteMultipartite ↔ ∀ ⦃u v w : V⦄, ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w :=
  ⟨fun h _ _ _ ↦ h.trans _ _ _, fun h ↦ ⟨fun u v w ↦ @h u v w⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsCompleteMultipartite`. -/
theorem Iso.isCompleteMultipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsCompleteMultipartite ↔ H.IsCompleteMultipartite :=
  ⟨fun h ↦ h.comap e.symm.toEmbedding, fun h ↦ h.comap e.toEmbedding⟩

/-- A finite simple graph satisfies `SimpleGraph.IsCompleteMultipartite` if and only if it is
isomorphic to `completeMultipartiteGraphFin p` for some `r : ℕ` and nonempty part sizes
`p : Fin r → ℕ`. -/
theorem isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsCompleteMultipartite ↔
      ∃ (r : ℕ) (p : Fin r → ℕ), (∀ i, 1 ≤ p i) ∧
        Nonempty (G ≃g completeMultipartiteGraphFin p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro h
    let Q := Quotient h.setoid
    let r := Fintype.card Q
    let eQ : Q ≃ Fin r := Fintype.equivFin Q
    let p : Fin r → ℕ := fun i ↦ Fintype.card {x : V // h.setoid.r (eQ.symm i).out x}
    have hp : ∀ i, 1 ≤ p i := fun i ↦ by
      have : Nonempty {x : V // h.setoid.r (eQ.symm i).out x} :=
        ⟨⟨(eQ.symm i).out, h.setoid.refl _⟩⟩
      exact Fintype.card_pos
    let ePart : ∀ c : Q, {x : V // h.setoid.r c.out x} ≃ Fin (p (eQ c)) := fun c ↦
      (Equiv.subtypeEquivRight fun x ↦ by rw [eQ.symm_apply_apply]).trans
        (Fintype.equivFin {x : V // h.setoid.r (eQ.symm (eQ c)).out x})
    let eSig : completeMultipartiteGraph (fun c : Q ↦ {x : V // h.setoid.r c.out x}) ≃g
        completeMultipartiteGraphFin p :=
      { eQ.sigmaCongr (β₂ := fun i ↦ Fin (p i)) ePart with
        map_rel_iff' := fun {u v} ↦ by
          change eQ u.1 ≠ eQ v.1 ↔ u.1 ≠ v.1
          exact eQ.injective.ne_iff }
    exact ⟨r, p, hp, ⟨h.iso.trans eSig⟩⟩
  · rintro ⟨r, p, -, ⟨e⟩⟩
    exact e.isCompleteMultipartite_iff.mpr (completeMultipartiteGraph.isCompleteMultipartite _)

/-- A finite simple graph `G` has nonempty support and complete multipartite induced graph on its
support if and only if `G` is isomorphic to `(⊥ : SimpleGraph (Fin t)) ⊕g
completeMultipartiteGraphFin p` for some `t : ℕ`, `2 ≤ r`, and nonempty part sizes `p : Fin r → ℕ`.
-/
theorem support_nonempty_and_isCompleteMultipartite_induce_support_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (G.support.Nonempty ∧ (G.induce G.support).IsCompleteMultipartite) ↔
      ∃ (t r : ℕ) (p : Fin r → ℕ), 2 ≤ r ∧ (∀ i, 1 ≤ p i) ∧
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcm⟩
    obtain ⟨r, p, hp, ⟨eSupp⟩⟩ :=
      (isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin
        (G.induce G.support)).mp hcm
    have hr : 2 ≤ r := by
      obtain ⟨w₀, hvw⟩ := G.mem_support.mp hv₀
      have hne : (eSupp ⟨v₀, hv₀⟩).1 ≠ (eSupp ⟨w₀, hvw.mem_support_right⟩).1 :=
        eSupp.map_rel_iff.mpr hvw
      by_contra hlt; exact hne (Fin.ext (by omega))
    let t := Fintype.card ↑(G.supportᶜ : Set V)
    let eIso : ↑(G.supportᶜ : Set V) ≃ Fin t := Fintype.equivFin _
    let fFun : V → Fin t ⊕ Σ i : Fin r, Fin (p i) := fun v ↦
      if h : v ∈ G.support then Sum.inr (eSupp ⟨v, h⟩) else Sum.inl (eIso ⟨v, h⟩)
    let eSplit : G ≃g (⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin p :=
      { toFun := fFun
        invFun := fun | Sum.inl a => (eIso.symm a).val | Sum.inr b => (eSupp.symm b).val
        left_inv := fun v ↦ by by_cases h : v ∈ G.support <;> simp [fFun, h]
        right_inv := fun
          | Sum.inl a => by
            have hmem : (eIso.symm a).val ∉ G.support := (eIso.symm a).property; simp [fFun, hmem]
          | Sum.inr b => by
            have hmem : (eSupp.symm b).val ∈ G.support := (eSupp.symm b).property; simp [fFun, hmem]
        map_rel_iff' := fun {u v} ↦ by
          change ((⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin p).Adj
            (fFun u) (fFun v) ↔ G.Adj u v
          by_cases hu : u ∈ G.support <;> by_cases hv : v ∈ G.support
          · simp only [fFun, hu, hv, ↓reduceDIte, sum_adj_inr, eSupp.map_rel_iff]; rfl
          · simp only [fFun, hu, hv, ↓reduceDIte]
            exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm),
              fun huv ↦ False.elim (hv huv.mem_support_right)⟩
          · simp only [fFun, hu, hv, ↓reduceDIte]
            exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h),
              fun huv ↦ False.elim (hu huv.mem_support_left)⟩
          · simp only [fFun, hu, hv, ↓reduceDIte, sum_adj_inl, bot_adj]
            exact ⟨False.elim, fun huv ↦ False.elim (hu huv.mem_support_left)⟩ }
    exact ⟨t, r, p, hr, hp, ⟨eSplit⟩⟩
  · rintro ⟨t, r, p, hr, hp, ⟨e⟩⟩
    have hsupp_iff : ∀ v : V, v ∈ G.support ↔ ∃ b, e v = Sum.inr b := fun v ↦ by
      constructor
      · rintro ⟨w, hvw⟩
        have hadj := e.map_rel_iff.mpr hvw
        rcases hv : e v with a | b
        · rcases hw : e w with c | d <;> rw [hv, hw] at hadj
          · rw [sum_adj_inl] at hadj; exact False.elim hadj
          · exact False.elim (not_adj_sum_inl_inr a d hadj)
        · exact ⟨b, rfl⟩
      · rintro ⟨⟨i, _⟩, hv⟩
        let j : Fin r := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hij : i ≠ j := fun h ↦ by
          have hv' := congrArg Fin.val h; dsimp only [j] at hv'; split_ifs at hv' <;> simp_all
        refine ⟨e.symm (Sum.inr ⟨j, ⟨0, hp j⟩⟩), e.map_rel_iff.mp ?_⟩
        rw [hv, e.apply_symm_apply, sum_adj_inr]; exact hij
    have hne : G.support.Nonempty :=
      ⟨e.symm (Sum.inr ⟨⟨0, by omega⟩, ⟨0, hp ⟨0, by omega⟩⟩⟩),
        (hsupp_iff _).mpr ⟨_, e.apply_symm_apply _⟩⟩
    let toF : ↑G.support → Σ i : Fin r, Fin (p i) :=
        fun v ↦ ((hsupp_iff v.val).mp v.property).choose
    have htoF : ∀ v : ↑G.support, e v.val = Sum.inr (toF v) :=
      fun v ↦ ((hsupp_iff v.val).mp v.property).choose_spec
    let invF : (Σ i : Fin r, Fin (p i)) → ↑G.support :=
      fun b ↦ ⟨e.symm (Sum.inr b), (hsupp_iff _).mpr ⟨b, e.apply_symm_apply _⟩⟩
    let eInd : G.induce G.support ≃g completeMultipartiteGraphFin p :=
      { toFun := toF, invFun := invF
        left_inv := fun v ↦ Subtype.ext (by
          change e.symm (Sum.inr (toF v)) = v.val; rw [← htoF v, e.symm_apply_apply])
        right_inv := fun b ↦ Sum.inr.inj
          ((htoF (invF b)).symm.trans (e.apply_symm_apply (Sum.inr b)))
        map_rel_iff' := fun {u v} ↦ by
          change (completeMultipartiteGraphFin p).Adj (toF u) (toF v) ↔ G.Adj u.val v.val
          rw [← e.map_rel_iff, htoF u, htoF v, sum_adj_inr] }
    exact ⟨hne, eInd.isCompleteMultipartite_iff.mpr
      (completeMultipartiteGraph.isCompleteMultipartite _)⟩

private lemma dotProduct_adjMatrix_mulVec_eq_sum_eigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    let hA := G.isHermitian_adjMatrix_real
    let y : EuclideanSpace ℝ V := WithLp.toLp 2 x
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ k : V, hA.eigenvalues k * inner ℝ (hA.eigenvectorBasis k) y ^ 2 := by
  intro hA y
  let b := hA.eigenvectorBasis
  have hinner : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      inner ℝ y (Matrix.toEuclideanLin (G.adjMatrix ℝ) y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial]
  have hAy : Matrix.toEuclideanLin (G.adjMatrix ℝ) y =
      ∑ k : V, (inner ℝ (b k) y * hA.eigenvalues k) • b k := by
    conv_lhs => rw [(b.sum_repr' y).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, show Matrix.toEuclideanLin (G.adjMatrix ℝ) (b k) = hA.eigenvalues k • b k from
      WithLp.ofLp_injective 2 (by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b] using hA.mulVec_eigenvectorBasis k),
      smul_smul]
  rw [hinner, hAy, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, real_inner_comm y (b k)]; ring

private lemma quad_form_four_vertex_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w z : V}
    (huv : G.Adj u v) (hwz : G.Adj w z) (hwu : ¬ G.Adj w u) (hwv : ¬ G.Adj w v)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    let x : V → ℝ := a • (Pi.single u 1 + Pi.single v 1) + b • (Pi.single w 2 + Pi.single z 1)
    0 < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  intro x
  have hne_uv : u ≠ v := huv.ne
  have hne_wz : w ≠ z := hwz.ne
  have hne_wu : w ≠ u := fun h ↦ hwv (h ▸ huv)
  have hne_wv : w ≠ v := fun h ↦ hwu (h ▸ huv.symm)
  have hne_zu : z ≠ u := fun h ↦ hwu (h ▸ hwz)
  have hne_zv : z ≠ v := fun h ↦ hwv (h ▸ hwz)
  have hxu : x u = a := by simp [x, hne_uv, hne_wu.symm, hne_zu.symm]
  have hxv : x v = a := by simp [x, hne_uv.symm, hne_wv.symm, hne_zv.symm]
  have hxw : x w = 2 * b := by simp [x, hne_wu, hne_wv, hne_wz]; ring
  have hxz : x z = b := by simp [x, hne_zu, hne_zv, hne_wz.symm]
  have hx_zero : ∀ y : V, y ∉ ({u, v, w, z} : Finset V) → x y = 0 := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [x, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  let S : Finset V := {u, v, w, z}
  have hsum_eq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ i ∈ S, x i * ∑ j ∈ S, G.adjMatrix ℝ i j * x j := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hx_zero i hi, zero_mul]]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg _
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hx_zero j hj, mul_zero]).symm
  let c₁ : ℝ := G.adjMatrix ℝ u z
  let c₂ : ℝ := G.adjMatrix ℝ v z
  have hc1_sym : G.adjMatrix ℝ z u = c₁ := by simp [c₁, adjMatrix_apply, G.adj_comm]
  have hc2_sym : G.adjMatrix ℝ z v = c₂ := by simp [c₂, adjMatrix_apply, G.adj_comm]
  have hc1_bounds : 0 ≤ c₁ ∧ c₁ ≤ 1 := by simp only [c₁, adjMatrix_apply]; split_ifs <;> norm_num
  have hc2_bounds : 0 ≤ c₂ ∧ c₂ ≤ 1 := by simp only [c₂, adjMatrix_apply]; split_ifs <;> norm_num
  have hsumS : ∀ g : V → ℝ, ∑ i ∈ S, g i = g u + (g v + (g w + g z)) := fun g ↦ by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hne_uv, hne_wu.symm, hne_zu.symm]),
      Finset.sum_insert (by simp [hne_wv.symm, hne_zv.symm]),
      Finset.sum_insert (by simp [hne_wz]), Finset.sum_singleton]
  have hquad_eval : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 * a ^ 2 + 2 * (c₁ + c₂) * a * b + 4 * b ^ 2 := by
    rw [hsum_eq, hsumS]; simp_rw [hsumS]
    have hnuw : ¬ G.Adj u w := fun h ↦ hwu h.symm
    have hnvw : ¬ G.Adj v w := fun h ↦ hwv h.symm
    rw [hxu, hxv, hxw, hxz, hc1_sym, hc2_sym]
    simp only [adjMatrix_apply, SimpleGraph.irrefl, huv, huv.symm, hwz, hwz.symm, hwu, hnuw,
      hwv, hnvw, ↓reduceIte]
    change a * (0 * a + (1 * a + (0 * (2 * b) + c₁ * b))) +
      (a * (1 * a + (0 * a + (0 * (2 * b) + c₂ * b))) +
      (2 * b * (0 * a + (0 * a + (0 * (2 * b) + 1 * b))) +
      b * (c₁ * a + (c₂ * a + (1 * (2 * b) + 0 * b))))) = _
    ring
  rw [hquad_eval]
  set s : ℝ := c₁ + c₂
  have hs_sq : s ^ 2 ≤ 4 := by nlinarith [hc1_bounds.1, hc1_bounds.2, hc2_bounds.1, hc2_bounds.2]
  rw [show 2 * a ^ 2 + 2 * s * a * b + 4 * b ^ 2 =
    2 * (a + s / 2 * b) ^ 2 + (4 - s ^ 2 / 2) * b ^ 2 by ring]
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero (hab.resolve_right (not_not.mpr rfl))
    nlinarith
  · have hb_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    have hsq : 0 ≤ 2 * (a + s / 2 * b) ^ 2 := by positivity
    nlinarith

/-- **Smith's theorem** (Cvetković–Doob–Sachs): a finite simple graph `G` has exactly one strictly
positive adjacency eigenvalue if and only if its support is nonempty and its induced subgraph on
`G.support` is complete multipartite. -/
theorem card_pos_adjEigenvalues_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 ↔
      G.support.Nonempty ∧ (G.induce G.support).IsCompleteMultipartite := by
  constructor
  · intro hcard
    have hsupp_ne : G.support.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]; intro hempty
      have hA0 : G.adjMatrix ℝ = 0 := by
        ext; simp [adjMatrix_apply, G.support_eq_bot_iff.mp hempty]
      rw [card_filter_adjEigenvalues_eq_card_filter_roots G (fun x ↦ 0 < x), hA0,
        Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.nsmul_singleton,
        multiset_filter_replicate_of_not (fun x ↦ 0 < x) (lt_irrefl 0),
        Multiset.card_zero] at hcard
      exact Nat.zero_ne_one hcard
    refine ⟨hsupp_ne, ?_⟩
    by_contra hnot_cm
    obtain ⟨w', u', v', hp3⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot_cm
    obtain ⟨z, hwz⟩ := G.mem_support.mp w'.property
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u'.val⟩
    have hnonpos : ∀ i : Fin (Fintype.card V), i ≠ ⟨0, hcard_pos⟩ → G.adjEigenvalues i ≤ 0 := by
      intro i hi; by_contra hpos; push Not at hpos
      have hlt : i.val < 1 := by
        rw [← hcard]
        exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone G.adjEigenvalues_antitone).mpr hpos
      exact hi (Fin.ext (Nat.lt_one_iff.mp hlt))
    let hA := G.isHermitian_adjMatrix_real
    let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let u₀ : EuclideanSpace ℝ V := hA.eigenvectorBasis (eV ⟨0, hcard_pos⟩)
    let x₁ : V → ℝ := Pi.single u'.val 1 + Pi.single v'.val 1
    let x₂ : V → ℝ := Pi.single w'.val 2 + Pi.single z 1
    let α : ℝ := inner ℝ u₀ (WithLp.toLp 2 x₁)
    let β : ℝ := inner ℝ u₀ (WithLp.toLp 2 x₂)
    let a : ℝ := if α = 0 ∧ β = 0 then 1 else -β
    let b : ℝ := if α = 0 ∧ β = 0 then 0 else α
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      dsimp only [a, b]; split_ifs with h
      · exact Or.inl one_ne_zero
      · by_cases hα : α = 0
        · exact Or.inl (neg_ne_zero.mpr fun hβ ↦ h ⟨hα, hβ⟩)
        · exact Or.inr hα
    let x : V → ℝ := a • x₁ + b • x₂
    have hpos_quad : 0 < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) :=
      quad_form_four_vertex_pos G hp3.adj hwz hp3.not_adj_fst hp3.not_adj_snd hab
    have horth : inner ℝ u₀ (WithLp.toLp 2 x) = 0 := by
      have htoLp : WithLp.toLp 2 x = a • WithLp.toLp 2 x₁ + b • WithLp.toLp 2 x₂ := rfl
      rw [htoLp, inner_add_right, inner_smul_right, inner_smul_right]
      change a * α + b * β = 0
      dsimp only [a, b]; split_ifs with h
      · rw [h.1, h.2]; ring
      · ring
    have hle_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 0 := by
      rw [dotProduct_adjMatrix_mulVec_eq_sum_eigenvalues G x]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hk : k = eV ⟨0, hcard_pos⟩
      · subst hk
        change hA.eigenvalues _ * inner ℝ u₀ (WithLp.toLp 2 x) ^ 2 ≤ 0
        rw [horth]; simp
      · have hne : eV.symm k ≠ ⟨0, hcard_pos⟩ := fun h ↦ hk (by simpa using congrArg eV h)
        have hle0 : hA.eigenvalues k ≤ 0 := by
          have heig : hA.eigenvalues k = G.adjEigenvalues (eV.symm k) := by
            rw [adjEigenvalues_def]; rfl
          rw [heig]; exact hnonpos (eV.symm k) hne
        exact mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)
    linarith
  · intro h
    obtain ⟨t, r, p, hr, hp, ⟨e⟩⟩ :=
      (support_nonempty_and_isCompleteMultipartite_induce_support_iff G).mp h
    rw [card_filter_adjEigenvalues_iso e (fun x ↦ 0 < x), card_pos_adjEigenvalues_bot_sum,
      card_pos_adjEigenvalues_completeMultipartiteGraphFin hr hp]

/-- **Smith's theorem (structural decomposition form)**: a finite simple graph `G` has exactly one
strictly positive adjacency eigenvalue if and only if `G` is isomorphic to the disjoint union of
`t` isolated vertices and a complete multipartite graph with `r ≥ 2` nonempty parts. -/
theorem card_pos_adjEigenvalues_eq_one_iff_exists_iso_bot_sum_completeMultipartite
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 ↔
      ∃ (t r : ℕ) (p : Fin r → ℕ), 2 ≤ r ∧ (∀ i, 1 ≤ p i) ∧
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin t)) ⊕g completeMultipartiteGraphFin p) :=
  (card_pos_adjEigenvalues_eq_one_iff G).trans
    (support_nonempty_and_isCompleteMultipartite_induce_support_iff G)

end SmithTheorem

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the star `K_{1,2}` (`completeMultipartiteGraphFin ![1, 2]`)
is complete multipartite. -/
theorem isCompleteMultipartite_completeMultipartiteGraphFin_one_two :
    (completeMultipartiteGraphFin ![1, 2]).IsCompleteMultipartite :=
  completeMultipartiteGraph.isCompleteMultipartite _

/-- Positive `[Nontrivial]` witness: `K_{1,2}` (`completeMultipartiteGraphFin ![1, 2]`) has
exactly `1` strictly positive adjacency eigenvalue. -/
theorem card_pos_adjEigenvalues_completeMultipartiteGraphFin_one_two :
    (Finset.univ.filter fun i ↦
      0 < (completeMultipartiteGraphFin ![1, 2]).adjEigenvalues i).card = 1 :=
  card_pos_adjEigenvalues_completeMultipartiteGraphFin (r := 2) le_rfl (fun i ↦ by
    fin_cases i <;> decide)

/-- Negative `[Nontrivial]` witness: the `4`-vertex path `pathGraph 4` is not complete
multipartite. -/
theorem not_isCompleteMultipartite_pathGraph_four :
    ¬ (pathGraph 4).IsCompleteMultipartite := by
  rw [not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
  exact ⟨3, 0, 1, by simp [pathGraph_adj], by simp [pathGraph_adj], by simp [pathGraph_adj]⟩

/-- Negative `[Nontrivial]` witness: the `4`-vertex path `pathGraph 4` has exactly `2` strictly
positive adjacency eigenvalues (`2 cos(π/5)` and `2 cos(2π/5)`). -/
theorem card_pos_adjEigenvalues_pathGraph_four :
    (Finset.univ.filter fun i ↦ 0 < (pathGraph 4).adjEigenvalues i).card = 2 := by
  have heig : ∀ i : Fin 4, (pathGraph 4).adjEigenvalues ⟨i.val, by simp [i.isLt]⟩ =
      2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / 5) := fun i ↦ by
    rw [show (⟨i.val, by simp [i.isLt]⟩ : Fin (Fintype.card (Fin 4))) =
      Fin.cast (Fintype.card_fin 4).symm i from Fin.ext rfl,
      adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 4 i, pathAdjEigenvalue_apply]
    norm_num
  have hpos1 : 0 < (pathGraph 4).adjEigenvalues ⟨1, by simp⟩ := by
    rw [heig ⟨1, by decide⟩]
    have hc : ((((⟨1, by decide⟩ : Fin 4).val : ℝ) + 1) * Real.pi / 5) = 2 * Real.pi / 5 := by
      norm_num
    rw [hc]
    exact mul_pos two_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hneg2 : (pathGraph 4).adjEigenvalues ⟨2, by simp⟩ < 0 := by
    rw [heig ⟨2, by decide⟩]
    have hc : ((((⟨2, by decide⟩ : Fin 4).val : ℝ) + 1) * Real.pi / 5) = 3 * Real.pi / 5 := by
      norm_num
    rw [hc]
    exact mul_neg_of_pos_of_neg two_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hpos0 : 0 < (pathGraph 4).adjEigenvalues ⟨0, by simp⟩ :=
    lt_of_lt_of_le hpos1 ((pathGraph 4).adjEigenvalues_antitone (by decide))
  have hneg3 : (pathGraph 4).adjEigenvalues ⟨3, by simp⟩ < 0 :=
    lt_of_le_of_lt ((pathGraph 4).adjEigenvalues_antitone (by decide)) hneg2
  have hfilt : (Finset.univ.filter fun i ↦ 0 < (pathGraph 4).adjEigenvalues i) =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hi : i.val < 4 := by simpa using i.isLt
    interval_cases h : i.val
    · have hi0 : i = ⟨0, by simp⟩ := Fin.ext h; subst hi0; exact iff_of_true hpos0 (Or.inl rfl)
    · have hi1 : i = ⟨1, by simp⟩ := Fin.ext h; subst hi1; exact iff_of_true hpos1 (Or.inr rfl)
    · have hi2 : i = ⟨2, by simp⟩ := Fin.ext h; subst hi2; simp [not_lt.mpr hneg2.le, Fin.ext_iff]
    · have hi3 : i = ⟨3, by simp⟩ := Fin.ext h; subst hi3; simp [not_lt.mpr hneg3.le, Fin.ext_iff]
  rw [hfilt, Finset.card_pair (by simp [Fin.ext_iff])]

end Witnesses

end SimpleGraph
