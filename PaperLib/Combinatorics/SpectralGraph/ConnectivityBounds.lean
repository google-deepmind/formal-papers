/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Laplacian Spectral Bounds from Edge-Connectivity and Exact Complete/Path Spectra

This module develops universal upper and lower bounds connecting the combinatorial graph Laplacian
spectrum (`SimpleGraph.algebraicConnectivity`, `SimpleGraph.largestLapEigenvalue`,
`SimpleGraph.lapEigenvalues`) with global edge-connectivity (`SimpleGraph.edgeConnectivity`,
`SimpleGraph.IsEdgeConnected`, `SimpleGraph.unitCutCapacity`), together with exact spectra and
edge-connectivity for complete graphs $K_n$ and path graphs $P_n$:

1. **Universal upper bound $\lambda_{\max}(G) \le |V|$**: complementary Laplacian identity
   `SimpleGraph.lapMatrix_add_compl` ($L(G) + L(G^c) = L(K_n)$), complete-graph quadratic form
   `SimpleGraph.dotProduct_lapMatrix_top_mulVec`, universal Rayleigh bound
   `SimpleGraph.dotProduct_lapMatrix_mulVec_le_card`, and eigenvalue bounds
   `SimpleGraph.le_card_of_lapMatrix_eigenvector` and `SimpleGraph.lapEigenvalues_le_card`.
2. **Edge-connectivity cut & finiteness characterization**: cut threshold equivalence
   `SimpleGraph.le_edgeConnectivity_iff_forall_unitCutCapacity`, finite upper bound
   `SimpleGraph.edgeConnectivity_le_card_sub_one` (complementing Mathlib's
   `SimpleGraph.IsEdgeConnected.le_degree` and TauCeti's `SimpleGraph.edgeConnectivity_le_degree`),
   finiteness `SimpleGraph.edgeConnectivity_ne_top` and `SimpleGraph.coe_toNat_edgeConnectivity`,
   and exact cut equality `SimpleGraph.edgeConnectivity_eq_iff`.
3. **Universal spectral lower bound from edge-connectivity**: proving via Popoviciu's spread
   inequality, threshold-cut crossing edges, local neighbor concentration, and disjoint open
   interval packing that every $k$-edge-connected graph on $N \ge 2$ vertices satisfies
   $a(G) \ge (k / N)^3 / 36$ (`SimpleGraph.algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected`,
   `SimpleGraph.algebraicConnectivity_ge_cube_ratio_edgeConnectivity`, and the linear
   edge-connectivity consequence `SimpleGraph.algebraicConnectivity_ge_of_edgeConnectivity_linear`).
4. **Exact edge-connectivity and Laplacian spectra of $K_n$ and $P_n$**:
   `SimpleGraph.unitCutCapacity_top`, `SimpleGraph.edgeConnectivity_top`,
   `SimpleGraph.edgeConnectivity_pathGraph`, `SimpleGraph.lapMatrix_eigenvalue_top_eq`,
   `SimpleGraph.algebraicConnectivity_top`, `SimpleGraph.largestLapEigenvalue_top`,
   `SimpleGraph.mem_spectrum_lapMatrix_top_iff`, `SimpleGraph.mem_spectrum_lapMatrix_pathGraph_iff`,
   `SimpleGraph.largestLapEigenvalue_pathGraph`,
   `SimpleGraph.largestLapEigenvalue_pathGraph_lt_four`, and the sharp counterexample $P_5$ refuting
   the linear lower bound $a(G) \ge 2\kappa'(G)/N$
   (`SimpleGraph.pathGraph_five_algebraicConnectivity_lt_two_div_card`).
5. **Concrete witnesses** on $K_3$ (`⊤ : SimpleGraph (Fin 3)`), $P_3$ (`pathGraph 3`), and $P_5$
   (`pathGraph 5`).

## Main declarations

- **Universal upper bound $\lambda_{\max}(G) \le |V|$**: `SimpleGraph.lapMatrix_add_compl`,
  `SimpleGraph.lapMatrix_top_mulVec_apply`, `SimpleGraph.dotProduct_lapMatrix_top_mulVec`,
  `SimpleGraph.dotProduct_lapMatrix_mulVec_le_card`,
  `SimpleGraph.le_card_of_lapMatrix_eigenvector`, `SimpleGraph.lapEigenvalues_le_card`.
- **Edge-connectivity cut & finiteness characterization**:
  `SimpleGraph.le_edgeConnectivity_iff_forall_unitCutCapacity`,
  `SimpleGraph.edgeConnectivity_le_card_sub_one`, `SimpleGraph.edgeConnectivity_ne_top`,
  `SimpleGraph.coe_toNat_edgeConnectivity`, `SimpleGraph.edgeConnectivity_eq_iff`.
- **Universal spectral lower bound from edge-connectivity**:
  `SimpleGraph.algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected`,
  `SimpleGraph.algebraicConnectivity_ge_cube_ratio_edgeConnectivity`,
  `SimpleGraph.algebraicConnectivity_ge_of_edgeConnectivity_linear`.
- **Exact spectra & edge-connectivity of $K_n$ and $P_n$**:
  `SimpleGraph.unitCutCapacity_top`, `SimpleGraph.edgeConnectivity_top`,
  `SimpleGraph.edgeConnectivity_pathGraph`, `SimpleGraph.lapMatrix_eigenvalue_top_eq`,
  `SimpleGraph.algebraicConnectivity_top`, `SimpleGraph.largestLapEigenvalue_top`,
  `SimpleGraph.mem_spectrum_lapMatrix_top_iff`, `SimpleGraph.mem_spectrum_lapMatrix_pathGraph_iff`,
  `SimpleGraph.largestLapEigenvalue_pathGraph`,
  `SimpleGraph.largestLapEigenvalue_pathGraph_lt_four`,
  `SimpleGraph.pathGraph_five_algebraicConnectivity_lt_two_div_card`.
- **Concrete witnesses**: `SimpleGraph.edgeConnectivity_top_fin_three`,
  `SimpleGraph.algebraicConnectivity_top_fin_three`,
  `SimpleGraph.largestLapEigenvalue_top_fin_three`,
  `SimpleGraph.algebraicConnectivity_pathGraph_three`,
  `SimpleGraph.largestLapEigenvalue_pathGraph_three`,
  `SimpleGraph.edgeConnectivity_pathGraph_five`,
  `SimpleGraph.algebraicConnectivity_pathGraph_five`,
  `SimpleGraph.largestLapEigenvalue_pathGraph_five`.

## References

* Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, *Networks of Pendula with
  Diffusive Interactions*, arXiv:2408.02352 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Universal Upper Bound $\lambda_{\max}(G) \le |V|$ -/

section UniversalUpperBound

variable {V : Type*}

/-- Complementary Laplacian identity: the combinatorial Laplacian matrices of a finite simple graph
`G` and its complement `Gᶜ` sum to the Laplacian matrix of the complete graph `⊤`. -/
theorem lapMatrix_add_compl (R : Type*) [Fintype V] [DecidableEq V] [AddGroupWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.lapMatrix R + Gᶜ.lapMatrix R = (⊤ : SimpleGraph V).lapMatrix R := by
  rw [lapMatrix_top]
  convert lapMatrix_add_lapMatrix_compl R G

/-- Coordinatewise action of the complete-graph Laplacian `(⊤ : SimpleGraph V).lapMatrix ℝ`:
`((⊤).lapMatrix ℝ *ᵥ y) v = |V| * y v - ∑ w, y w`. -/
theorem lapMatrix_top_mulVec_apply [Fintype V] [DecidableEq V] (y : V → ℝ) (v : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ y) v = (Fintype.card V : ℝ) * y v - ∑ w : V, y w := by
  rw [lapMatrix_top]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.natCast_apply, Matrix.of_apply,
    Pi.one_apply, sub_mul, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Quadratic form of the complete-graph Laplacian:
`y ⬝ᵥ ((⊤).lapMatrix ℝ *ᵥ y) = |V| * (y ⬝ᵥ y) - (∑ v, y v) ^ 2`. -/
theorem dotProduct_lapMatrix_top_mulVec [Fintype V] [DecidableEq V] (y : V → ℝ) :
    y ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ y) =
      (Fintype.card V : ℝ) * (y ⬝ᵥ y) - (∑ v : V, y v) ^ 2 := by
  simp only [dotProduct, lapMatrix_top_mulVec_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ by ring
  · simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sq]

/-- Universal Rayleigh upper bound for the combinatorial graph Laplacian:
`y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ |V| * (y ⬝ᵥ y)` for every finite simple graph `G` and `y : V → ℝ`. -/
theorem dotProduct_lapMatrix_mulVec_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ (Fintype.card V : ℝ) * (y ⬝ᵥ y) := by
  classical
  have hcompl_nn : 0 ≤ y ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ y) := by
    simpa only [star_trivial] using (Gᶜ.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg y
  have hsum :
      y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) + y ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ y) =
        y ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ y) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, lapMatrix_add_compl ℝ G]
  rw [dotProduct_lapMatrix_top_mulVec] at hsum
  nlinarith [sq_nonneg (∑ v : V, y v)]

/-- Any real eigenvalue `μ` of `G.lapMatrix ℝ` with a nonzero eigenvector satisfies `μ ≤ |V|`. -/
theorem le_card_of_lapMatrix_eigenvector [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ} (hu : u ≠ 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    μ ≤ (Fintype.card V : ℝ) := by
  have hpos : 0 < u ⬝ᵥ u := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu
    have hsum : 0 < ∑ v : V, u v ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
    simpa [dotProduct, sq] using hsum
  have hle := dotProduct_lapMatrix_mulVec_le_card G u
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Every sorted Laplacian eigenvalue of a finite simple graph satisfies
`G.lapEigenvalues i ≤ |V|`. -/
theorem lapEigenvalues_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.lapEigenvalues i ≤ (Fintype.card V : ℝ) := by
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hv : hH.eigenvalues (e i) = G.lapEigenvalues i := by
    rw [lapEigenvalues_def]
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hne : (⇑(hH.eigenvectorBasis (e i)) : V → ℝ) ≠ 0 := fun h0 ↦
    hH.eigenvectorBasis.orthonormal.ne_zero (e i) (PiLp.ext fun w ↦ congr_fun h0 w)
  exact hv ▸ le_card_of_lapMatrix_eigenvector G hne (hH.mulVec_eigenvectorBasis (e i))

end UniversalUpperBound

/-! ### 2. Edge-Connectivity Cut and Finiteness Characterization -/

section EdgeConnectivityCut

variable {V : Type*}

private lemma card_filter_crosses_eq_unitCutCapacity [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)] :
    (G.edgeFinset.filter fun e ↦ e.Crosses (S : Set V)).card = G.unitCutCapacity S := by
  rw [unitCutCapacity_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_edgeFinset]

/-- Cut threshold characterization of global edge-connectivity on a finite simple graph:
`k ≤ G.edgeConnectivity` if and only if every proper nonempty vertex subset has unit cut capacity
at least `k`. -/
theorem le_edgeConnectivity_iff_forall_unitCutCapacity [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ G.edgeConnectivity ↔
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ G.unitCutCapacity S := by
  classical
  rw [← isEdgeConnected_iff_le_edgeConnectivity]
  constructor
  · intro hconn S ⟨u, hu⟩ ⟨v, hv⟩
    let C : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.Crosses (S : Set V)
    rw [← card_filter_crosses_eq_unitCutCapacity G S]
    by_contra! hlt
    have henc : (C : Set (Sym2 V)).encard < (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    obtain ⟨p⟩ := isEdgeConnected_iff.mp hconn henc u v
    obtain ⟨d, -, hd1, hd2⟩ :=
      p.exists_boundary_dart (S : Set V) hu (by simpa [Finset.mem_compl] using hv)
    have hadj := deleteEdges_adj.mp d.adj
    exact hadj.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr hadj.1, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)⟩))
  · intro hcut
    rw [isEdgeConnected_iff]
    intro F hF u v
    by_contra hnr
    let S : Finset V := Finset.univ.filter fun x ↦ (G.deleteEdges F).Reachable u x
    have hS : S.Nonempty := ⟨u, by simp [S]⟩
    have hSc : Sᶜ.Nonempty := ⟨v, by simp [S, hnr]⟩
    let C : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.Crosses (S : Set V)
    have hsub : (C : Set (Sym2 V)) ⊆ F := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxy, hcross⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have hadj : G.Adj x y := mem_edgeFinset.mp hxy
        rcases Sym2.crosses_mk_iff.mp hcross with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          by_contra hnotF
          exact hy (hx.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, hnotF⟩)))
        · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          by_contra hnotF
          exact hx (hy.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hadj.symm, by
            simpa [Sym2.eq_swap] using hnotF⟩)))
    have hle_enc : ((C.card : ℕ) : ℕ∞) ≤ F.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    have hk_le : (k : ℕ∞) ≤ (C.card : ℕ∞) := by
      rw [card_filter_crosses_eq_unitCutCapacity G S]
      exact Nat.cast_le.mpr (hcut S hS hSc)
    exact not_lt_of_ge (hk_le.trans hle_enc) hF

/-- On a finite nontrivial vertex type, global edge-connectivity is at most `|V| - 1`. -/
theorem edgeConnectivity_le_card_sub_one [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    G.edgeConnectivity ≤ (Fintype.card V - 1 : ℕ) := by
  classical
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  exact (G.edgeConnectivity_le_degree v).trans
    (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)))

/-- On a finite nontrivial vertex type, global edge-connectivity is finite (`≠ ⊤`). -/
theorem edgeConnectivity_ne_top [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    G.edgeConnectivity ≠ ⊤ :=
  edgeConnectivity_eq_top_iff.not.mpr (not_subsingleton V)

/-- On a finite nontrivial vertex type, coercing `G.edgeConnectivity.toNat` back to `ℕ∞` recovers
`G.edgeConnectivity`. -/
theorem coe_toNat_edgeConnectivity [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    (G.edgeConnectivity.toNat : ℕ∞) = G.edgeConnectivity :=
  ENat.natCast_toNat (edgeConnectivity_ne_top G)

/-- Exact cut characterization of finite global edge-connectivity: `G.edgeConnectivity = k` if and
only if every proper nonempty vertex subset has unit cut capacity at least `k` and some proper
nonempty vertex subset attains unit cut capacity exactly `k`. -/
theorem edgeConnectivity_eq_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} :
    G.edgeConnectivity = (k : ℕ∞) ↔
      (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ G.unitCutCapacity S) ∧
        (∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ G.unitCutCapacity S = k) := by
  constructor
  · intro h
    have hge : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ G.unitCutCapacity S :=
      le_edgeConnectivity_iff_forall_unitCutCapacity.mp h.ge
    refine ⟨hge, ?_⟩
    have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ G.edgeConnectivity := by
      rw [h]
      exact not_le.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [le_edgeConnectivity_iff_forall_unitCutCapacity] at hnot
    push Not at hnot
    obtain ⟨S, hS, hSc, hlt⟩ := hnot
    exact ⟨S, hS, hSc, le_antisymm (Nat.le_of_lt_succ hlt) (hge S hS hSc)⟩
  · rintro ⟨hge, ⟨S, hS, hSc, hcard⟩⟩
    have hle_ec : (k : ℕ∞) ≤ G.edgeConnectivity :=
      le_edgeConnectivity_iff_forall_unitCutCapacity.mpr hge
    have hlt_succ : G.edgeConnectivity < ((k + 1 : ℕ) : ℕ∞) := by
      by_contra hnot
      rw [not_lt, le_edgeConnectivity_iff_forall_unitCutCapacity] at hnot
      have hcontra := hnot S hS hSc
      omega
    exact le_antisymm
      (ENat.lt_natCast_add_one_iff.mp (by simpa [Nat.cast_add] using hlt_succ)) hle_ec

end EdgeConnectivityCut

/-! ### 3. Universal Spectral Lower Bound from Edge-Connectivity -/

section SpectralLowerBound

variable {V : Type*}

private def edgeDiffSq (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩

private lemma edgeDiffSq_nonneg (x : V → ℝ) (e : Sym2 V) : 0 ≤ edgeDiffSq x e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact sq_nonneg (x u - x v)

private lemma sum_edgeFinset_edgeDiffSq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ e ∈ G.edgeFinset, edgeDiffSq x e = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) :=
  (G.dotProduct_mulVec_lapMatrix_self x).symm

private lemma sum_neighborFinset_sq_le_dotProduct_lapMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    ∑ w ∈ G.neighborFinset v, (x w - x v) ^ 2 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [← sum_edgeFinset_edgeDiffSq G x]
  let f : V → Sym2 V := fun w ↦ s(v, w)
  have hinj : Set.InjOn f (G.neighborFinset v) := by
    intro w₁ hw₁ w₂ _ hEq
    have h1 : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp hw₁
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hEq'⟩
    · rfl
    · exact False.elim (h1.ne.symm hEq')
  calc
    ∑ w ∈ G.neighborFinset v, (x w - x v) ^ 2
        = ∑ w ∈ G.neighborFinset v, edgeDiffSq x (f w) :=
          Finset.sum_congr rfl fun w _ ↦ by
            change (x w - x v) ^ 2 = (x v - x w) ^ 2; ring
    _ = ∑ e ∈ (G.neighborFinset v).image f, edgeDiffSq x e := (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ G.edgeFinset, edgeDiffSq x e :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he ↦ by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
              exact mem_edgeFinset.mpr ((mem_neighborFinset G v w).mp hw))
            (fun e _ _ ↦ edgeDiffSq_nonneg x e)

private lemma popoviciu_spread_sq [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx_sq : ∑ v : V, x v ^ 2 = 1) (hx_sum : ∑ v : V, x v = 0) :
    let m := Finset.univ.inf' Finset.univ_nonempty x
    let M := Finset.univ.sup' Finset.univ_nonempty x
    4 ≤ (Fintype.card V : ℝ) * (M - m) ^ 2 := by
  intro m M
  have hnonneg : 0 ≤ ∑ v : V, (x v - m) * (M - x v) :=
    Finset.sum_nonneg fun v _ ↦
      mul_nonneg (sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ v)))
        (sub_nonneg.mpr (Finset.le_sup' x (Finset.mem_univ v)))
  have hexpand :
      ∑ v : V, (x v - m) * (M - x v) = -1 - (Fintype.card V : ℝ) * (m * M) := by
    have hterm : ∀ v : V, (x v - m) * (M - x v) = (m + M) * x v - x v ^ 2 - m * M :=
      fun v ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, hx_sq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hexpand] at hnonneg
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have ham : -(4 * m * M) ≤ (M - m) ^ 2 := by nlinarith [sq_nonneg (m + M)]
  nlinarith

private lemma exists_good_neighbors_in_interval [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hconn : G.IsEdgeConnected k)
    {x : V → ℝ} {E δ t : ℝ} (hδ_pos : 0 < δ) (hE_eq : E = (k : ℝ) * δ ^ 2)
    (hquad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = E)
    (hm_lt : Finset.univ.inf' Finset.univ_nonempty x < t)
    (ht_lt : t < Finset.univ.sup' Finset.univ_nonempty x) :
    k < 2 * (Finset.univ.filter fun w : V ↦
      t - (3 / 2 : ℝ) * δ < x w ∧ x w < t + (5 / 2 : ℝ) * δ).card := by
  let S : Finset V := Finset.univ.filter fun w ↦ x w ≤ t
  obtain ⟨v_min, _, hv_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  obtain ⟨v_max, _, hv_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hS : S.Nonempty := ⟨v_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  have hSc : Sᶜ.Nonempty :=
    ⟨v_max, Finset.mem_compl.mpr fun h ↦ not_le.mpr (by linarith) (Finset.mem_filter.mp h).2⟩
  classical
  let C : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.Crosses (S : Set V)
  have hcut : k ≤ C.card := by
    rw [card_filter_crosses_eq_unitCutCapacity G S]
    exact le_edgeConnectivity_iff_forall_unitCutCapacity.mp
      (isEdgeConnected_iff_le_edgeConnectivity.mp hconn) S hS hSc
  have hcut_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hcut_sum : ∑ e ∈ C, edgeDiffSq x e ≤ E := by
    rw [← hquad, ← sum_edgeFinset_edgeDiffSq G x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ ↦ edgeDiffSq_nonneg x e)
  have hex_edge : ∃ e ∈ C, edgeDiffSq x e ≤ δ ^ 2 := by
    by_contra hno
    push Not at hno
    have hlt : ∑ _e ∈ C, δ ^ 2 < ∑ e ∈ C, edgeDiffSq x e :=
      Finset.sum_lt_sum_of_nonempty hcut_ne fun e he ↦ hno e he
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hk_le : (k : ℝ) ≤ (C.card : ℝ) := Nat.cast_le.mpr hcut
    nlinarith [sq_pos_of_pos hδ_pos]
  obtain ⟨e, he_mem, he_le⟩ := hex_edge
  have hex_v : ∃ v : V, t < x v ∧ x v ≤ t + δ := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, hcross⟩ := Finset.mem_filter.mp he_mem
      rcases Sym2.crosses_mk_iff.mp hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hxa : x a ≤ t := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hxb : t < x b :=
          not_le.mp fun h ↦ hb (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hsq : (x b - x a) ^ 2 ≤ δ ^ 2 := by
          have : (x a - x b) ^ 2 ≤ δ ^ 2 := he_le
          linarith [show (x b - x a) ^ 2 = (x a - x b) ^ 2 by ring]
        exact ⟨b, hxb, by nlinarith⟩
      · have hxb : x b ≤ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hxa : t < x a :=
          not_le.mp fun h ↦ ha (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hsq : (x a - x b) ^ 2 ≤ δ ^ 2 := he_le
        exact ⟨a, hxa, by nlinarith⟩
  obtain ⟨v, htv, hvt⟩ := hex_v
  have hdeg : k ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact Nat.cast_le.mp (hconn.le_degree (u := v))
  have hnbhd_sum : ∑ w ∈ G.neighborFinset v, (x w - x v) ^ 2 ≤ E :=
    hquad ▸ sum_neighborFinset_sq_le_dotProduct_lapMatrix G x v
  let Bad : Finset V := (G.neighborFinset v).filter fun w ↦ 2 * δ ^ 2 < (x w - x v) ^ 2
  let Good : Finset V := (G.neighborFinset v).filter fun w ↦ (x w - x v) ^ 2 ≤ 2 * δ ^ 2
  have hbad_lt : 2 * Bad.card < k := by
    by_cases hBad_ne : Bad.Nonempty
    · have hlt : ∑ _w ∈ Bad, (2 * δ ^ 2) < ∑ w ∈ Bad, (x w - x v) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hBad_ne fun w hw ↦ (Finset.mem_filter.mp hw).2
      have hsub : ∑ w ∈ Bad, (x w - x v) ^ 2 ≤ ∑ w ∈ G.neighborFinset v, (x w - x v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hreal : 2 * (Bad.card : ℝ) < (k : ℝ) := by nlinarith [sq_pos_of_pos hδ_pos]
      exact_mod_cast hreal
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBad_ne, Finset.card_empty]
      omega
  have hcard_split : Bad.card + Good.card = (G.neighborFinset v).card := by
    have hdisj : Disjoint Bad Good := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact not_lt_of_ge (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [Bad, Good, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases lt_or_ge (2 * δ ^ 2) ((x w - x v) ^ 2) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hGood_sub :
      Good ⊆ Finset.univ.filter fun w : V ↦
        t - (3 / 2 : ℝ) * δ < x w ∧ x w < t + (5 / 2 : ℝ) * δ := by
    intro w hw
    have hw_le : (x w - x v) ^ 2 ≤ 2 * δ ^ 2 := (Finset.mem_filter.mp hw).2
    have hstrict : (x w - x v) ^ 2 < ((3 / 2 : ℝ) * δ) ^ 2 := by nlinarith [sq_pos_of_pos hδ_pos]
    have hlo : -((3 / 2 : ℝ) * δ) < x w - x v := by nlinarith
    have hhi : x w - x v < (3 / 2 : ℝ) * δ := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by linarith⟩
  have hGood_le := Finset.card_le_card hGood_sub
  omega

/-- **Universal spectral lower bound from $k$-edge-connectivity**: every $k$-edge-connected simple
graph $G$ on a finite nontrivial vertex set $V$ satisfies
$((k : \mathbb{R}) / |V|)^3 / 36 \le a(G)$. -/
theorem algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hconn : G.IsEdgeConnected k) :
    ((k : ℝ) / (Fintype.card V : ℝ)) ^ 3 / 36 ≤ G.algebraicConnectivity := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa using algebraicConnectivity_nonneg G
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  classical
  set N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_le_N : k ≤ N := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hdeg : k ≤ G.degree v₀ := Nat.cast_le.mp (hconn.le_degree (u := v₀))
    exact hdeg.trans (G.degree_lt_card_verts v₀).le
  have hG_conn : G.Connected := hconn.connected (Nat.cast_ne_zero.mpr hk0)
  obtain ⟨x, hx_sq, hx_sum, hx_eig⟩ := exists_unit_eigenvector_algebraicConnectivity G
  set E : ℝ := G.algebraicConnectivity
  have hE_pos : 0 < E := (algebraicConnectivity_pos_iff_connected G Fintype.one_lt_card).mpr hG_conn
  have hquad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = E := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
    have hdot : x ⬝ᵥ x = 1 := by simpa [dotProduct, sq] using hx_sq
    rw [hdot, mul_one]
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hpop : 4 ≤ (N : ℝ) * (M - m) ^ 2 := popoviciu_spread_sq hx_sq hx_sum
  have hm_le_M : m ≤ M := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact (Finset.inf'_le x (Finset.mem_univ v₀)).trans (Finset.le_sup' x (Finset.mem_univ v₀))
  have hm_lt_M : m < M := lt_of_le_of_ne hm_le_M fun hEq ↦ by
    rw [hEq, sub_self, zero_pow two_ne_zero, mul_zero] at hpop
    linarith
  set δ : ℝ := Real.sqrt (E / (k : ℝ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hE_pos hk_pos)
  have hδ_sq : δ ^ 2 = E / (k : ℝ) := Real.sq_sqrt (div_pos hE_pos hk_pos).le
  have hE_eq : E = (k : ℝ) * δ ^ 2 := by
    rw [hδ_sq]
    field_simp
  set L : ℕ := Nat.floor ((M - m) / (4 * δ))
  let B : Fin L → Finset V := fun j ↦
    Finset.univ.filter fun w : V ↦
      m + 4 * (j : ℝ) * δ < x w ∧ x w < m + 4 * ((j : ℝ) + 1) * δ
  have hB_card : ∀ j : Fin L, k < 2 * (B j).card := by
    intro j
    set t : ℝ := m + (4 * (j : ℝ) + 3 / 2) * δ
    have hL_le : (L : ℝ) ≤ (M - m) / (4 * δ) :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hm_le_M) (by positivity))
    have hj1 : ((j : ℝ) + 1) ≤ (L : ℝ) := by
      have : j.val + 1 ≤ L := j.isLt
      exact_mod_cast this
    have h4j1 : 4 * ((j : ℝ) + 1) * δ ≤ M - m := by
      have hmul := mul_le_mul_of_nonneg_right (hj1.trans hL_le) (by positivity : 0 ≤ 4 * δ)
      rw [div_mul_cancel₀ _ (by positivity : (4 : ℝ) * δ ≠ 0)] at hmul
      linarith
    have hm_lt : m < t := by
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      dsimp [t]
      nlinarith
    have ht_lt : t < M := by
      dsimp [t]
      nlinarith
    have hEq_set : B j = Finset.univ.filter fun w : V ↦
        t - (3 / 2 : ℝ) * δ < x w ∧ x w < t + (5 / 2 : ℝ) * δ := by
      ext w
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, t]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hEq_set]
    exact exists_good_neighbors_in_interval G hk hconn hδ_pos hE_eq hquad hm_lt ht_lt
  have hB_disj : ((Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hj : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith
    · have hj : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      nlinarith
  have hsum_B : ∑ j : Fin L, (B j).card ≤ N := by
    rw [← Finset.card_biUnion hB_disj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have hLk_le : L * k ≤ 2 * N := by
    calc
      L * k = ∑ _j : Fin L, k := by simp
      _ ≤ ∑ j : Fin L, 2 * (B j).card := Finset.sum_le_sum fun j _ ↦ (hB_card j).le
      _ = 2 * ∑ j : Fin L, (B j).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hsum_B
  have hfloor_lt : (M - m) / (4 * δ) < (L : ℝ) + 1 :=
    Nat.lt_floor_add_one ((M - m) / (4 * δ))
  have hspread_le : (M - m) * (k : ℝ) ≤ 12 * (N : ℝ) * δ := by
    have hLk_r : (L : ℝ) * (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hLk_le
    have hk_N_r : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le_N
    have hmul : (M - m) / (4 * δ) * (k : ℝ) < ((L : ℝ) + 1) * (k : ℝ) :=
      mul_lt_mul_of_pos_right hfloor_lt hk_pos
    have h1 : (M - m) * (k : ℝ) / (4 * δ) < 3 * (N : ℝ) := by
      have : (M - m) / (4 * δ) * (k : ℝ) = (M - m) * (k : ℝ) / (4 * δ) := by ring
      linarith
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp h1
    linarith
  have hsq_le : (M - m) ^ 2 * (k : ℝ) ^ 2 ≤ 144 * (N : ℝ) ^ 2 * δ ^ 2 := by
    have hnn : 0 ≤ (M - m) * (k : ℝ) := mul_nonneg (sub_nonneg.mpr hm_le_M) hk_pos.le
    have hpow := pow_le_pow_left₀ hnn hspread_le 2
    nlinarith
  have h4k3 : 4 * (k : ℝ) ^ 3 ≤ 144 * (N : ℝ) ^ 3 * E := by
    calc
      4 * (k : ℝ) ^ 3 ≤ ((N : ℝ) * (M - m) ^ 2) * (k : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hpop (pow_nonneg hk_pos.le 3)
      _ = (N : ℝ) * ((M - m) ^ 2 * (k : ℝ) ^ 2) * (k : ℝ) := by ring
      _ ≤ (N : ℝ) * (144 * (N : ℝ) ^ 2 * δ ^ 2) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hN_pos.le) hk_pos.le
      _ = 144 * (N : ℝ) ^ 3 * ((k : ℝ) * δ ^ 2) := by ring
      _ = 144 * (N : ℝ) ^ 3 * E := by rw [← hE_eq]
  rw [div_pow, div_div]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 3 * 36)]
  linarith

/-- Universal spectral lower bound in terms of `SimpleGraph.edgeConnectivity`: every simple graph
$G$ on a finite nontrivial vertex set $V$ satisfies
$((G.\mathrm{edgeConnectivity}.\mathrm{toNat} : \mathbb{R}) / |V|)^3 / 36 \le a(G)$. -/
theorem algebraicConnectivity_ge_cube_ratio_edgeConnectivity [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.edgeConnectivity.toNat : ℝ) / (Fintype.card V : ℝ)) ^ 3 / 36 ≤ G.algebraicConnectivity :=
  algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected G
    (isEdgeConnected_iff_le_edgeConnectivity.mpr (coe_toNat_edgeConnectivity G).le)

/-- Linear edge-connectivity implies a dimension-free spectral gap: if $G$ on a finite nontrivial
vertex set $V$ is $k$-edge-connected with $c |V| \le k$, then $c^3 / 36 \le a(G)$. -/
theorem algebraicConnectivity_ge_of_edgeConnectivity_linear [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} {k : ℕ}
    (hck : c * (Fintype.card V : ℝ) ≤ (k : ℝ)) (hconn : G.IsEdgeConnected k) :
    c ^ 3 / 36 ≤ G.algebraicConnectivity := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_le : c ≤ (k : ℝ) / (Fintype.card V : ℝ) := (le_div_iff₀ hN_pos).mpr hck
  have hcube : c ^ 3 ≤ ((k : ℝ) / (Fintype.card V : ℝ)) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)).monotone hc_le
  exact (div_le_div_of_nonneg_right hcube (by norm_num : (0 : ℝ) ≤ 36)).trans
    (algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected G hconn)

end SpectralLowerBound

/-! ### 4. Exact Edge-Connectivity and Laplacian Spectra of $K_n$ and $P_n$ -/

section CompleteAndPathSpectra

variable {V : Type*}

/-- Unit cut capacity in the complete graph `⊤`: `(⊤).unitCutCapacity S = |S| * |Sᶜ|`. -/
theorem unitCutCapacity_top [Fintype V] [DecidableEq V] (S : Finset V) :
    (⊤ : SimpleGraph V).unitCutCapacity S = S.card * Sᶜ.card := by
  classical
  rw [← card_filter_crosses_eq_unitCutCapacity (⊤ : SimpleGraph V) S, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_product, Finset.mem_compl] at hp
    have hne : u ≠ v := fun h ↦ hp.2 (h ▸ hp.1)
    exact Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr hne, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hp.1, hp.2⟩)⟩
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
    simp only [Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hp₂.2 hp₁.1).elim
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_, hcross⟩ := Finset.mem_filter.mp he
      rcases Sym2.crosses_mk_iff.mp hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hu,
          Finset.mem_compl.mpr (Finset.mem_coe.not.mp hv)⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hv,
          Finset.mem_compl.mpr (Finset.mem_coe.not.mp hu)⟩, Sym2.eq_swap⟩

/-- The complete graph on a finite nontrivial vertex type `V` has edge-connectivity `|V| - 1`. -/
theorem edgeConnectivity_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).edgeConnectivity = (Fintype.card V - 1 : ℕ) := by
  classical
  rw [edgeConnectivity_eq_iff]
  constructor
  · intro S hS hSc
    rw [unitCutCapacity_top]
    have ha : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hb : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    have hmul : (S.card - 1) * 1 ≤ (S.card - 1) * Sᶜ.card := Nat.mul_le_mul_left _ hb
    have hmul2 : Sᶜ.card ≤ S.card * Sᶜ.card := Nat.le_mul_of_pos_left _ ha
    simp only [mul_one, Nat.sub_mul, one_mul] at hmul
    omega
  · obtain ⟨v, w, hne⟩ := exists_pair_ne V
    refine ⟨{v}, Finset.singleton_nonempty v, ⟨w, by simp [hne.symm]⟩, ?_⟩
    rw [unitCutCapacity_top, Finset.card_singleton, one_mul, Finset.card_compl,
      Finset.card_singleton]

/-- Every path graph `pathGraph n` with `n ≥ 2` has edge-connectivity `1`. -/
theorem edgeConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).edgeConnectivity = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hge : (1 : ℕ∞) ≤ (pathGraph n).edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mp
      (isEdgeConnected_one.mpr (connected_pathGraph.mpr (by omega)).preconnected)
  have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnbhd : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
      ext v
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hnbhd, Finset.card_singleton]
  have hle : (pathGraph n).edgeConnectivity ≤ 1 := by
    simpa [hdeg0] using (pathGraph n).edgeConnectivity_le_degree ⟨0, by omega⟩
  exact le_antisymm hle hge

/-- Every eigenvalue `μ` of `(⊤ : SimpleGraph V).lapMatrix ℝ` with a nonzero eigenvector equals `0`
or `|V|`. -/
theorem lapMatrix_eigenvalue_top_eq [Fintype V] [DecidableEq V] {u : V → ℝ} {μ : ℝ}
    (hu : u ≠ 0) (heig : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u = μ • u) :
    μ = 0 ∨ μ = (Fintype.card V : ℝ) := by
  by_cases hsum : ∑ w : V, u w = 0
  · right
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu
    have hcoord := congr_fun heig v₀
    rw [lapMatrix_top_mulVec_apply, hsum, sub_zero, Pi.smul_apply, smul_eq_mul] at hcoord
    exact (mul_right_cancel₀ hv₀ hcoord).symm
  · left
    have hsum_eq : ∑ v : V, ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u) v = ∑ v : V, (μ • u) v :=
      Finset.sum_congr rfl fun v _ ↦ congr_fun heig v
    simp_rw [lapMatrix_top_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hsum_eq
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_self, ← Finset.mul_sum] at hsum_eq
    exact (mul_eq_zero.mp hsum_eq.symm).resolve_right hsum

/-- On any finite nontrivial vertex type `V`, the algebraic connectivity of the complete graph `⊤`
equals `|V|`. -/
theorem algebraicConnectivity_top [Fintype V] [DecidableEq V] [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = (Fintype.card V : ℝ) := by
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu_ne
  have hcoord := congr_fun heig v₀
  rw [lapMatrix_top_mulVec_apply, hu0, sub_zero, Pi.smul_apply, smul_eq_mul] at hcoord
  exact (mul_right_cancel₀ hv₀ hcoord).symm

/-- On any finite nontrivial vertex type `V`, the largest Laplacian eigenvalue of the complete graph
`⊤` equals `|V|`. -/
theorem largestLapEigenvalue_top [Fintype V] [DecidableEq V] [Nontrivial V] :
    (⊤ : SimpleGraph V).largestLapEigenvalue = (Fintype.card V : ℝ) :=
  le_antisymm
    ((largestLapEigenvalue_def (⊤ : SimpleGraph V)).trans_le (lapEigenvalues_le_card ⊤ _))
    ((algebraicConnectivity_top (V := V)).symm.le.trans
      (algebraicConnectivity_le_largestLapEigenvalue ⊤))

private lemma mem_spectrum_of_eigenvector [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {u : V → ℝ} {μ : ℝ} (hu : u ≠ 0) (heig : A *ᵥ u = μ • u) :
    μ ∈ spectrum ℝ A := by
  rw [← Matrix.spectrum_mulVecLin]
  apply Module.End.HasEigenvalue.mem_spectrum
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.mulVecLin_apply] using heig), hu⟩

/-- The real spectrum of the complete-graph Laplacian `(⊤ : SimpleGraph V).lapMatrix ℝ` on a finite
nontrivial vertex type `V` is `{0, |V|}`. -/
theorem mem_spectrum_lapMatrix_top_iff [Fintype V] [DecidableEq V] [Nontrivial V] (μ : ℝ) :
    μ ∈ spectrum ℝ ((⊤ : SimpleGraph V).lapMatrix ℝ) ↔ μ = 0 ∨ μ = (Fintype.card V : ℝ) := by
  constructor
  · intro hμ
    let hH := (⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ
    rw [hH.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i, rfl⟩ := hμ
    have hne : (⇑(hH.eigenvectorBasis i) : V → ℝ) ≠ 0 := fun h0 ↦
      hH.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun v ↦ congr_fun h0 v)
    exact lapMatrix_eigenvalue_top_eq hne (hH.mulVec_eigenvectorBasis i)
  · rintro (rfl | rfl)
    · exact zero_mem_spectrum_lapMatrix ℝ (⊤ : SimpleGraph V)
    · obtain ⟨u, hu1, _, heig⟩ := exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
      rw [algebraicConnectivity_top] at heig
      exact mem_spectrum_of_eigenvector (fun h0 ↦ by simp [h0] at hu1) heig

/-- Complete real Laplacian spectrum of the path graph `pathGraph n`:
`μ ∈ spectrum ℝ ((pathGraph n).lapMatrix ℝ)` if and only if
`μ = 2 - 2 * cos (π * j / n)` for some `j : Fin n`. -/
theorem mem_spectrum_lapMatrix_pathGraph_iff (n : ℕ) (μ : ℝ) :
    μ ∈ spectrum ℝ ((pathGraph n).lapMatrix ℝ) ↔
      ∃ j : Fin n, μ = 2 - 2 * Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) := by
  rw [← mem_lapSpectrum_iff, lapSpectrum_pathGraph, Multiset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Multiset.mem_range.mp hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, Multiset.mem_range.mpr j.isLt, rfl⟩

/-- Exact largest Laplacian eigenvalue of the path graph `pathGraph n` for `n ≠ 0`:
`(pathGraph n).largestLapEigenvalue = 2 - 2 * cos (π * (n - 1) / n)`. -/
theorem largestLapEigenvalue_pathGraph (n : ℕ) [NeZero n] :
    (pathGraph n).largestLapEigenvalue =
      2 - 2 * Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hpos : 0 < n := NeZero.pos n
  have hle : (pathGraph n).largestLapEigenvalue ≤
      2 - 2 * Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hmem : (pathGraph n).largestLapEigenvalue ∈ spectrum ℝ ((pathGraph n).lapMatrix ℝ) := by
      rw [← mem_lapSpectrum_iff, lapSpectrum_eq_map_lapEigenvalues, largestLapEigenvalue_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
    rw [mem_spectrum_lapMatrix_pathGraph_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [hj, ← pathLaplacianEigenvalue_eq_two_sub_two_cos,
      ← pathLaplacianEigenvalue_eq_two_sub_two_cos]
    exact pathLaplacianEigenvalue_mono (Nat.le_sub_one_of_lt j.isLt) (Nat.sub_le n 1)
  have hge : 2 - 2 * Real.cos (Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      (pathGraph n).largestLapEigenvalue :=
    le_largestLapEigenvalue_of_eigenvector (pathGraph n)
      (TauCeti.pathCosVec_ne_zero (Nat.sub_lt hpos Nat.one_pos))
      (lapMatrix_pathGraph_mulVec_pathCosVec n (n - 1))
  exact le_antisymm hle hge

/-- Strict universal upper bound `(pathGraph n).largestLapEigenvalue < 4` for every `n ≠ 0`. -/
theorem largestLapEigenvalue_pathGraph_lt_four (n : ℕ) [NeZero n] :
    (pathGraph n).largestLapEigenvalue < 4 := by
  have hn : 1 ≤ n := NeZero.one_le
  rw [largestLapEigenvalue_pathGraph]
  set θ : ℝ := Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_lt_iff₀ hn_pos]
    have hsub : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.sub_lt hn Nat.one_pos
    nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_nn, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
  linarith

/-- Sharp refutation of the linear lower bound $a(G) \ge 2\kappa'(G)/|V|$: on the $5$-vertex path
graph $P_5$, $a(P_5) = (3 - \sqrt{5})/2 < 2/5 = 2\kappa'(P_5)/5$. -/
theorem pathGraph_five_algebraicConnectivity_lt_two_div_card :
    (pathGraph 5).algebraicConnectivity <
      2 * ((pathGraph 5).edgeConnectivity.toNat : ℝ) / 5 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos (by decide : 2 ≤ 5),
    edgeConnectivity_pathGraph (by decide : 2 ≤ 5)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  norm_num [Real.cos_pi_div_five]
  nlinarith

end CompleteAndPathSpectra

/-! ### 5. Concrete Witnesses on $K_3$, $P_3$, and $P_5$ -/

section ConcreteWitnesses

/-- Concrete witness: the complete graph $K_3$ has edge-connectivity $2$. -/
theorem edgeConnectivity_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeConnectivity = 2 := by
  simpa using edgeConnectivity_top (V := Fin 3)

/-- Concrete witness: the complete graph $K_3$ has algebraic connectivity $3$. -/
theorem algebraicConnectivity_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  simpa using algebraicConnectivity_top (V := Fin 3)

/-- Concrete witness: the complete graph $K_3$ has largest Laplacian eigenvalue $3$. -/
theorem largestLapEigenvalue_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).largestLapEigenvalue = 3 := by
  simpa using largestLapEigenvalue_top (V := Fin 3)

/-- Concrete witness: the $3$-vertex path graph $P_3$ has algebraic connectivity $1$. -/
theorem algebraicConnectivity_pathGraph_three :
    (pathGraph 3).algebraicConnectivity = 1 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos (by decide : 2 ≤ 3)]
  norm_num [Real.cos_pi_div_three]

/-- Concrete witness: the $3$-vertex path graph $P_3$ has largest Laplacian eigenvalue $3$
(attaining the universal upper bound $\lambda_{\max}(G) \le |V|$). -/
theorem largestLapEigenvalue_pathGraph_three :
    (pathGraph 3).largestLapEigenvalue = 3 := by
  rw [largestLapEigenvalue_pathGraph]
  have harg : Real.pi * ((3 - 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    norm_num; ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Concrete witness: the $5$-vertex path graph $P_5$ has edge-connectivity $1$. -/
theorem edgeConnectivity_pathGraph_five :
    (pathGraph 5).edgeConnectivity = 1 :=
  edgeConnectivity_pathGraph (by decide : 2 ≤ 5)

/-- Concrete witness: the $5$-vertex path graph $P_5$ has algebraic connectivity
$(3 - \sqrt{5}) / 2$. -/
theorem algebraicConnectivity_pathGraph_five :
    (pathGraph 5).algebraicConnectivity = (3 - Real.sqrt 5) / 2 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos (by decide : 2 ≤ 5)]
  norm_num [Real.cos_pi_div_five]
  ring

/-- Concrete witness: the $5$-vertex path graph $P_5$ has largest Laplacian eigenvalue
$(5 + \sqrt{5}) / 2$. -/
theorem largestLapEigenvalue_pathGraph_five :
    (pathGraph 5).largestLapEigenvalue = (5 + Real.sqrt 5) / 2 := by
  rw [largestLapEigenvalue_pathGraph]
  have harg : Real.pi * ((5 - 1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = Real.pi - Real.pi / 5 := by
    norm_num; ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

end ConcreteWitnesses

end SimpleGraph
