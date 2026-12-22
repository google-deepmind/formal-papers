/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Distance Spectral Radius, Wiener Bounds, Perron–Frobenius Theory, and Lin–Zhang Minimization

This module develops the Wiener index `SimpleGraph.distanceWienerIndex` ($W(G)$), the real
distance spectral radius `SimpleGraph.distMatrixSpectralRadius` ($\rho_D(G)$) of the all-pairs
distance matrix `SimpleGraph.distanceMatrix` ($D(G)$), row-sum and Rayleigh bounds,
Perron–Frobenius existence and uniqueness for $D(G)$ on connected graphs
(`SimpleGraph.Connected.distMatrixPerronVec`), the Xing–Zhou–Li lower bound and
transmission-regularity equality characterization for the distance signless Laplacian spectral
radius $\rho_Q(G)$, Lin–Zhang strict spectral monotonicity under edge addition/deletion on
connected graphs, and Lin–Zhang's extremal clique-join minimization theorem for
$K_s \vee \bigsqcup_{i=1}^p K_{n_i}$.

## Main declarations

- **Wiener index (`SimpleGraph`)**: `distanceWienerIndex`, `distanceWienerIndex_def`,
  `two_mul_distanceWienerIndex_eq_sum_transmission`, `distanceWienerIndex_isEmpty`,
  `distanceWienerIndex_bot`, `distanceWienerIndex_eq_zero_of_subsingleton`,
  `distanceWienerIndex_top`, `Iso.distanceWienerIndex_eq`,
  `Connected.card_mul_sub_one_sub_card_edgeFinset_le_distanceWienerIndex`.
- **Distance spectral radius & Rayleigh/row-sum/Wiener bounds (`SimpleGraph`)**:
  `distMatrixSpectralRadius`, `distMatrixSpectralRadius_def`, `distMatrixSpectralRadius_nonneg`,
  `distMatrixSpectralRadius_isEmpty`, `distMatrixSpectralRadius_bot`,
  `distMatrixSpectralRadius_subsingleton`, `distMatrixSpectralRadius_eq_maxEigenvalue`,
  `distMatrixSpectralRadius_dotProduct_mulVec_le`,
  `le_distMatrixSpectralRadius_of_dotProduct_mulVec`,
  `mulVec_eq_distMatrixSpectralRadius_smul_of_dotProduct`,
  `exists_unit_nonneg_eigenvector_distMatrixSpectralRadius`,
  `sub_distMatrixSpectralRadius_ge_dotProduct`,
  `distMatrixSpectralRadius_lt_of_dotProduct_sub_pos`, `Iso.distMatrixSpectralRadius_eq`,
  `distMatrixSpectralRadius_le_of_mulVec_le`, `distMatrixSpectralRadius_le_maxTransmission`,
  `distSignlessLapSpectralRadius_le_two_mul_maxTransmission`,
  `two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius`,
  `two_mul_distanceWienerIndex_div_lt_distMatrixSpectralRadius_of_not_transmissionRegular`.
- **Distance Perron vector & Xing–Zhou–Li inequality (`SimpleGraph`)**:
  `Connected.isIrreducible_distMatrix`,
  `Connected.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius`,
  `Connected.distMatrixPerronVec`, `Connected.distMatrixPerronVec_pos`,
  `Connected.distMatrixPerronVec_dotProduct_self`,
  `Connected.distanceMatrix_mulVec_distMatrixPerronVec`,
  `Connected.distMatrixSpectralRadius_mul_distMatrixPerronVec`,
  `Connected.eq_distMatrixPerronVec`, `Connected.distMatrixPerronVec_comp_iso`,
  `Connected.distMatrixPerronVec_comp_aut`,
  `Connected.four_mul_distanceWienerIndex_div_le_distSignlessLapSpectralRadius`,
  `Connected.four_mul_distanceWienerIndex_div_eq_distSignlessLapSpectralRadius_iff`.
- **Lin–Zhang monotonicity & clique-join minimization (`SimpleGraph`)**:
  `Connected.distMatrixSpectralRadius_lt_of_lt_connected`,
  `Connected.distMatrixSpectralRadius_lt_deleteEdge`,
  `distMatrixSpectralRadius_extremalJoinClique_le_joinCliqueUnion`.
- **Concrete witnesses (`SimpleGraph`)**: `distMatrixSpectralRadius_top`,
  `distMatrixSpectralRadius_top_fin_three`, `distanceWienerIndex_top_fin_three`,
  `distMatrixSpectralRadius_completeGraph_fin_three_lt_pathGraph_three`,
  `not_distMatrixSpectralRadius_lt_of_not_connected`,
  `exists_lt_not_distMatrixSpectralRadius_lt_of_not_connected`.

## References

* Tingyan Ma, Ligong Wang, *Distance spectral conditions for $ID$-factor-critical and fractional
  $[a, b]$-factor of graphs*, arXiv:2310.19259 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Wiener Index and Transmission Sums -/

section DistanceWienerIndex

variable {V : Type*} [Fintype V]

/-- The *Wiener index* `W(G)` of a finite simple graph `G`, defined as half the sum of all
vertex transmissions `∑ u, G.transmission u` (equivalently, the sum of distances over unordered
pairs of vertices). -/
noncomputable def distanceWienerIndex (G : SimpleGraph V) : ℕ := (∑ u : V, G.transmission u) / 2

/-- Definitional unfolding of `SimpleGraph.distanceWienerIndex`. -/
theorem distanceWienerIndex_def (G : SimpleGraph V) :
    G.distanceWienerIndex = (∑ u : V, G.transmission u) / 2 := by rfl

private lemma sum_transmission_eq_two_mul (G : SimpleGraph V) :
    ∃ S : ℕ, ∑ u : V, G.transmission u = 2 * S := by
  classical
  let lt : V → V → Prop := fun u v ↦ Fintype.equivFin V u < Fintype.equivFin V v
  let S : ℕ := ∑ u : V, ∑ v : V, if lt u v then G.dist u v else 0
  refine ⟨S, ?_⟩
  have hterm : ∀ u v : V,
      G.dist u v = (if lt u v then G.dist u v else 0) +
        (if lt v u then G.dist v u else 0) := fun u v ↦ by
    rcases lt_trichotomy (Fintype.equivFin V u) (Fintype.equivFin V v) with huv | heq | hvu
    · have h1 : lt u v := huv
      have h2 : ¬ lt v u := fun h ↦ lt_asymm huv h
      simp [h1, h2]
    · have huv : u = v := (Fintype.equivFin V).injective heq
      subst huv
      simp [lt]
    · have h1 : ¬ lt u v := fun h ↦ lt_asymm hvu h
      have h2 : lt v u := hvu
      simp [h1, h2, G.dist_comm]
  have hsum : ∑ u : V, G.transmission u =
      (∑ u : V, ∑ v : V, if lt u v then G.dist u v else 0) +
        (∑ u : V, ∑ v : V, if lt v u then G.dist v u else 0) := by
    simp_rw [transmission_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hterm u v
  rw [hsum]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  omega

/-- Twice the Wiener index equals the sum of all vertex transmissions:
`2 * G.distanceWienerIndex = ∑ u, G.transmission u`. -/
theorem two_mul_distanceWienerIndex_eq_sum_transmission (G : SimpleGraph V) :
    2 * G.distanceWienerIndex = ∑ u : V, G.transmission u := by
  obtain ⟨S, hS⟩ := sum_transmission_eq_two_mul G
  rw [distanceWienerIndex_def, hS, Nat.mul_div_right _ (by omega)]

@[simp]
theorem distanceWienerIndex_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.distanceWienerIndex = 0 := by
  simp [distanceWienerIndex_def]

@[simp]
theorem distanceWienerIndex_bot : (⊥ : SimpleGraph V).distanceWienerIndex = 0 := by
  simp [distanceWienerIndex_def]

/-- On a subsingleton vertex type, the Wiener index is `0`. -/
theorem distanceWienerIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.distanceWienerIndex = 0 := by
  simp [distanceWienerIndex_def, G.transmission_eq_zero_of_subsingleton]

/-- The complete graph `⊤` on `V` has Wiener index `|V| * (|V| - 1) / 2`. -/
theorem distanceWienerIndex_top :
    (⊤ : SimpleGraph V).distanceWienerIndex = Fintype.card V * (Fintype.card V - 1) / 2 := by
  simp [distanceWienerIndex_def, transmission_top]

/-- Graph isomorphisms preserve the Wiener index. -/
theorem Iso.distanceWienerIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.distanceWienerIndex = H.distanceWienerIndex := by
  rw [distanceWienerIndex_def, distanceWienerIndex_def]
  congr 1
  exact Fintype.sum_equiv e.toEquiv (fun u ↦ G.transmission u) (fun w ↦ H.transmission w)
    fun u ↦ (e.transmission_eq u).symm

/-- For any connected finite simple graph `G` on `V`,
`|V| * (|V| - 1) - |E(G)| ≤ G.distanceWienerIndex`. -/
theorem Connected.card_mul_sub_one_sub_card_edgeFinset_le_distanceWienerIndex
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) - G.edgeFinset.card ≤ G.distanceWienerIndex := by
  classical
  have hvertex : ∀ u : V, 2 * (Fintype.card V - 1) ≤ G.degree u + G.transmission u := fun u ↦ by
    have hdeg : G.degree u = ∑ v ∈ Finset.univ.erase u, if G.Adj u v then 1 else 0 := by
      have hf : (Finset.univ.erase u).filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset, Finset.mem_univ,
          and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_one, hf, card_neighborFinset_eq_degree]
    have htr : G.transmission u = ∑ v ∈ Finset.univ.erase u, G.dist u v := by
      rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v)
        (Finset.mem_univ u), dist_self, zero_add]
    rw [hdeg, htr, ← Finset.sum_add_distrib]
    calc 2 * (Fintype.card V - 1)
        = ∑ _v ∈ Finset.univ.erase u, 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Finset.univ.erase u, ((if G.Adj u v then 1 else 0) + G.dist u v) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          by_cases hadj : G.Adj u v
          · simp [hadj, dist_eq_one_iff_adj.mpr hadj]
          · have hd : 1 < G.dist u v := hG.one_lt_dist_of_ne_of_not_adj hne hadj
            simp only [hadj, ↓reduceIte, zero_add]; omega
  have hsum : 2 * (Fintype.card V * (Fintype.card V - 1)) ≤
      2 * G.edgeFinset.card + 2 * G.distanceWienerIndex := by
    calc 2 * (Fintype.card V * (Fintype.card V - 1))
        = ∑ _u : V, 2 * (Fintype.card V - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      _ ≤ ∑ u : V, (G.degree u + G.transmission u) := Finset.sum_le_sum fun u _ ↦ hvertex u
      _ = (∑ u : V, G.degree u) + (∑ u : V, G.transmission u) := Finset.sum_add_distrib
      _ = 2 * G.edgeFinset.card + 2 * G.distanceWienerIndex := by
          rw [sum_degrees_eq_twice_card_edges, two_mul_distanceWienerIndex_eq_sum_transmission]
  omega

end DistanceWienerIndex

/-! ### 2. Distance Spectral Radius, Rayleigh Bounds, and Row-Sum / Wiener Bounds -/

section DistMatrixSpectralRadius

variable {V : Type*} [Fintype V]

/-- The *distance spectral radius* `ρ_D(G)` of a finite simple graph `G`, defined as the real
spectral radius of its all-pairs distance matrix `G.distanceMatrix ℝ`. -/
noncomputable def distMatrixSpectralRadius (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `SimpleGraph.distMatrixSpectralRadius`. -/
theorem distMatrixSpectralRadius_def (G : SimpleGraph V) :
    G.distMatrixSpectralRadius = (G.distanceMatrix ℝ).realSpectralRadius := by rfl

/-- Nonnegativity of `SimpleGraph.distMatrixSpectralRadius`. -/
theorem distMatrixSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ G.distMatrixSpectralRadius := by
  rw [distMatrixSpectralRadius_def]
  exact (G.distanceMatrix ℝ).realSpectralRadius_nonneg

@[simp]
theorem distMatrixSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.distMatrixSpectralRadius = 0 := by
  rw [distMatrixSpectralRadius_def]
  exact (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

@[simp]
theorem distMatrixSpectralRadius_bot : (⊥ : SimpleGraph V).distMatrixSpectralRadius = 0 := by
  have hzero : (⊥ : SimpleGraph V).distanceMatrix ℝ = 0 := by ext u v; simp
  rw [distMatrixSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On any subsingleton vertex type, the distance spectral radius is `0`. -/
theorem distMatrixSpectralRadius_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.distMatrixSpectralRadius = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v; rw [Subsingleton.elim v u, distanceMatrix_self, Matrix.zero_apply]
  rw [distMatrixSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `G.distMatrixSpectralRadius` equals the largest eigenvalue
`maxEigenvalue` of `G.distanceMatrix ℝ`. -/
theorem distMatrixSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    G.distMatrixSpectralRadius = (G.isSymm_distanceMatrix ℝ).maxEigenvalue := by
  rw [distMatrixSpectralRadius_def]
  exact (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    G.distanceMatrix_nonneg

/-- Rayleigh upper bound for the distance spectral radius:
`c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ G.distMatrixSpectralRadius * (c ⬝ᵥ c)`. -/
theorem distMatrixSpectralRadius_dotProduct_mulVec_le (G : SimpleGraph V) (c : V → ℝ) :
    c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ G.distMatrixSpectralRadius * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distMatrixSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for the distance spectral radius: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c)`, then `r ≤ G.distMatrixSpectralRadius`. -/
theorem le_distMatrixSpectralRadius_of_dotProduct_mulVec {G : SimpleGraph V} {c : V → ℝ}
    (hc : c ≠ 0) {r : ℝ} (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c)) :
    r ≤ G.distMatrixSpectralRadius := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right
    (hrc.trans (G.distMatrixSpectralRadius_dotProduct_mulVec_le c)) hc_pos

/-- Rayleigh equality criterion: if a vector `c` attains equality in the Rayleigh upper bound for
`G.distanceMatrix ℝ`, then `c` is an eigenvector for `G.distMatrixSpectralRadius`. -/
theorem mulVec_eq_distMatrixSpectralRadius_smul_of_dotProduct [Nonempty V] {G : SimpleGraph V}
    {c : V → ℝ} (hc : c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) = G.distMatrixSpectralRadius * (c ⬝ᵥ c)) :
    G.distanceMatrix ℝ *ᵥ c = G.distMatrixSpectralRadius • c := by
  rw [distMatrixSpectralRadius_eq_maxEigenvalue] at hc ⊢
  exact (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hc

/-- Every finite simple graph on a nonempty vertex type admits a nonnegative unit eigenvector for
`G.distMatrixSpectralRadius`. -/
theorem exists_unit_nonneg_eigenvector_distMatrixSpectralRadius [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      G.distanceMatrix ℝ *ᵥ v = G.distMatrixSpectralRadius • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hDw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg G.distanceMatrix_nonneg
  have hr_eq : G.distMatrixSpectralRadius = r := by
    rw [distMatrixSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((G.distanceMatrix ℝ).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  refine ⟨s • w, fun i ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hDw, hr_eq, smul_comm]

/-- Rayleigh difference lower bound for comparing two finite simple graphs `G` and `G'` on the
same vertex type `V`: for any unit eigenvector `x` of `D(G)` for `ρ_D(G)`,
`x ⬝ᵥ ((D(G') - D(G)) *ᵥ x) ≤ ρ_D(G') - ρ_D(G)`. -/
theorem sub_distMatrixSpectralRadius_ge_dotProduct {G G' : SimpleGraph V} {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (heig : G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x) :
    x ⬝ᵥ ((G'.distanceMatrix ℝ - G.distanceMatrix ℝ) *ᵥ x) ≤
      G'.distMatrixSpectralRadius - G.distMatrixSpectralRadius := by
  have hG : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) = G.distMatrixSpectralRadius := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG' : x ⬝ᵥ (G'.distanceMatrix ℝ *ᵥ x) ≤ G'.distMatrixSpectralRadius := by
    simpa only [hx1, mul_one] using G'.distMatrixSpectralRadius_dotProduct_mulVec_le x
  rw [Matrix.sub_mulVec, dotProduct_sub, hG]
  linarith

/-- Strict spectral radius increase from a strictly positive Rayleigh difference at a unit
eigenvector `x` of `D(G)`. -/
theorem distMatrixSpectralRadius_lt_of_dotProduct_sub_pos {G G' : SimpleGraph V} {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (heig : G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x)
    (hpos : 0 < x ⬝ᵥ ((G'.distanceMatrix ℝ - G.distanceMatrix ℝ) *ᵥ x)) :
    G.distMatrixSpectralRadius < G'.distMatrixSpectralRadius := by
  linarith [sub_distMatrixSpectralRadius_ge_dotProduct (G' := G') hx1 heig]

private lemma iso_distMatrixSpectralRadius_le {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distMatrixSpectralRadius ≤ H.distMatrixSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distMatrixSpectralRadius_isEmpty, distMatrixSpectralRadius_isEmpty]
  · obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← G.distMatrixSpectralRadius_eq_maxEigenvalue] at heig
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hDw_vec : ∀ a : W,
        (H.distanceMatrix ℝ *ᵥ w) a = (G.distanceMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_distanceMatrix ℝ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]; rfl
    have hDw : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hDw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = G.distMatrixSpectralRadius := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := H.distMatrixSpectralRadius_dotProduct_mulVec_le w
    rw [hDw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Isomorphic finite simple graphs have equal distance spectral radii. -/
theorem Iso.distMatrixSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distMatrixSpectralRadius = H.distMatrixSpectralRadius :=
  le_antisymm (iso_distMatrixSpectralRadius_le e) (iso_distMatrixSpectralRadius_le e.symm)

/-- Weighted row-sum upper bound for `G.distMatrixSpectralRadius`: if `u : V → ℝ` is strictly
positive and `G.distanceMatrix ℝ *ᵥ u ≤ c • u` entrywise, then `G.distMatrixSpectralRadius ≤ c`. -/
theorem distMatrixSpectralRadius_le_of_mulVec_le [Nonempty V] {G : SimpleGraph V} {u : V → ℝ}
    (hu : ∀ v, 0 < u v) {c : ℝ} (hcu : ∀ v, (G.distanceMatrix ℝ *ᵥ u) v ≤ c * u v) :
    G.distMatrixSpectralRadius ≤ c := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_distMatrixSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  have hdot_pos : 0 < x ⬝ᵥ u :=
    lt_of_lt_of_le (mul_pos ((hx_nn v₀).lt_of_ne' hv₀) (hu v₀)) <|
      Finset.single_le_sum (f := fun v ↦ x v * u v)
        (fun v _ ↦ mul_nonneg (hx_nn v) (hu v).le) (Finset.mem_univ v₀)
  have hsym : (G.distanceMatrix ℝ *ᵥ x) ⬝ᵥ u = x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ u) := by
    rw [dotProduct_comm, (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_comm]
  have hmul : G.distMatrixSpectralRadius * (x ⬝ᵥ u) ≤ c * (x ⬝ᵥ u) := by
    calc G.distMatrixSpectralRadius * (x ⬝ᵥ u)
        = (G.distMatrixSpectralRadius • x) ⬝ᵥ u := by rw [smul_dotProduct, smul_eq_mul]
      _ = (G.distanceMatrix ℝ *ᵥ x) ⬝ᵥ u := by rw [heig]
      _ = x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ u) := hsym
      _ ≤ x ⬝ᵥ (c • u) := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (hcu v) (hx_nn v)
      _ = c * (x ⬝ᵥ u) := by rw [dotProduct_smul, smul_eq_mul]
  exact le_of_mul_le_mul_right hmul hdot_pos

/-- Maximum transmission upper bound: `G.distMatrixSpectralRadius ≤ (G.maxTransmission : ℝ)`. -/
theorem distMatrixSpectralRadius_le_maxTransmission (G : SimpleGraph V) :
    G.distMatrixSpectralRadius ≤ (G.maxTransmission : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine G.distMatrixSpectralRadius_le_of_mulVec_le (u := (1 : V → ℝ)) (fun _ ↦ zero_lt_one)
      fun v ↦ ?_
    have hrow : (G.distanceMatrix ℝ *ᵥ (1 : V → ℝ)) v = (G.transmission v : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.one_apply, mul_one,
        transmission_def, Nat.cast_sum]
    rw [hrow, Pi.one_apply, mul_one]
    exact Nat.cast_le.mpr (G.transmission_le_maxTransmission v)

/-- Maximum transmission upper bound for the distance signless Laplacian spectral radius:
`G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ)`. -/
theorem distSignlessLapSpectralRadius_le_two_mul_maxTransmission (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨r, hr0, hρ, x, hx_nn, hx_ne, heig⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg G.distSignlessLapMatrix_nonneg
    have hr_eq : G.distSignlessLapSpectralRadius = r := by
      rw [distSignlessLapSpectralRadius_def, Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ ((G.distSignlessLapMatrix ℝ).map (↑) : Matrix V V ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    have hdot_pos : 0 < x ⬝ᵥ (1 : V → ℝ) :=
      lt_of_lt_of_le (by simpa using (hx_nn v₀).lt_of_ne' hv₀) <|
        Finset.single_le_sum (f := fun v ↦ x v * (1 : V → ℝ) v)
          (fun v _ ↦ by simpa using hx_nn v) (Finset.mem_univ v₀)
    have hsym : (G.distSignlessLapMatrix ℝ *ᵥ x) ⬝ᵥ (1 : V → ℝ) =
        x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) := by
      rw [dotProduct_comm, (G.isSymm_distSignlessLapMatrix ℝ).dotProduct_mulVec_comm]
    have hrow : ∀ v : V, (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) v ≤
        2 * (G.maxTransmission : ℝ) * (1 : V → ℝ) v := fun v ↦ by
      rw [distSignlessLapMatrix_mulVec_apply, Pi.one_apply, mul_one]
      have htr : ∑ u : V, (G.dist u v : ℝ) * ((1 : V → ℝ) u + 1) =
          2 * (G.transmission v : ℝ) := by
        rw [transmission_def, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Pi.one_apply, G.dist_comm]; ring
      rw [htr]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.transmission_le_maxTransmission v))
        (by norm_num)
    have hmul : G.distSignlessLapSpectralRadius * (x ⬝ᵥ (1 : V → ℝ)) ≤
        (2 * (G.maxTransmission : ℝ)) * (x ⬝ᵥ (1 : V → ℝ)) := by
      calc G.distSignlessLapSpectralRadius * (x ⬝ᵥ (1 : V → ℝ))
          = (r • x) ⬝ᵥ (1 : V → ℝ) := by rw [hr_eq, smul_dotProduct, smul_eq_mul]
        _ = (G.distSignlessLapMatrix ℝ *ᵥ x) ⬝ᵥ (1 : V → ℝ) := by rw [heig]
        _ = x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) := hsym
        _ ≤ x ⬝ᵥ ((2 * (G.maxTransmission : ℝ)) • (1 : V → ℝ)) :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hrow v) (hx_nn v)
        _ = (2 * (G.maxTransmission : ℝ)) * (x ⬝ᵥ (1 : V → ℝ)) := by
            rw [dotProduct_smul, smul_eq_mul]
    exact le_of_mul_le_mul_right hmul hdot_pos

private lemma ones_dotProduct_ones : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by
  simp [dotProduct]

private lemma ones_dotProduct_distanceMatrix_mulVec (G : SimpleGraph V) :
    (1 : V → ℝ) ⬝ᵥ (G.distanceMatrix ℝ *ᵥ (1 : V → ℝ)) = 2 * (G.distanceWienerIndex : ℝ) := by
  have hsum : (1 : V → ℝ) ⬝ᵥ (G.distanceMatrix ℝ *ᵥ (1 : V → ℝ)) =
      ∑ u : V, (G.transmission u : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, Pi.one_apply, one_mul, mul_one,
      transmission_def, Nat.cast_sum]
  rw [hsum, ← Nat.cast_sum, ← G.two_mul_distanceWienerIndex_eq_sum_transmission, Nat.cast_mul,
    Nat.cast_two]

/-- Wiener lower bound for the distance spectral radius:
`2 * W(G) / |V| ≤ G.distMatrixSpectralRadius`. -/
theorem two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius [Nonempty V]
    (G : SimpleGraph V) :
    2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤ G.distMatrixSpectralRadius := by
  let c : V → ℝ := 1
  have hc : c ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (Classical.arbitrary V)
    norm_num [c] at this
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine G.le_distMatrixSpectralRadius_of_dotProduct_mulVec hc ?_
  rw [ones_dotProduct_ones, ones_dotProduct_distanceMatrix_mulVec, div_mul_cancel₀ _ hn_pos.ne']

/-- Strict Wiener lower bound when `G` is not transmission-regular: if there exist `u, v : V`
with `G.transmission u ≠ G.transmission v`, then
`2 * W(G) / |V| < G.distMatrixSpectralRadius`. -/
theorem two_mul_distanceWienerIndex_div_lt_distMatrixSpectralRadius_of_not_transmissionRegular
    [Nonempty V] {G : SimpleGraph V} (hreg : ∃ u v : V, G.transmission u ≠ G.transmission v) :
    2 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) < G.distMatrixSpectralRadius := by
  refine lt_of_le_of_ne G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius fun heq ↦ ?_
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdot : (1 : V → ℝ) ⬝ᵥ (G.distanceMatrix ℝ *ᵥ (1 : V → ℝ)) =
      G.distMatrixSpectralRadius * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
    rw [ones_dotProduct_distanceMatrix_mulVec, ones_dotProduct_ones, ← heq,
      div_mul_cancel₀ _ hn_pos.ne']
  have heig := mulVec_eq_distMatrixSpectralRadius_smul_of_dotProduct hdot
  obtain ⟨u, v, huv⟩ := hreg
  have hcoord : ∀ w : V, (G.transmission w : ℝ) = G.distMatrixSpectralRadius := fun w ↦ by
    have hrow := congrFun heig w
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul] at hrow
    have htr : ∑ a : V, (G.dist w a : ℝ) = (G.transmission w : ℝ) := by
      rw [transmission_def, Nat.cast_sum]
    rwa [htr] at hrow
  exact huv (Nat.cast_injective ((hcoord u).trans (hcoord v).symm))

end DistMatrixSpectralRadius

/-! ### 3. Perron–Frobenius Theory for `D(G)` and the Xing–Zhou–Li Inequality -/

section PerronAndXingZhouLi

/-- For any connected simple graph on a nontrivial vertex type, `G.distanceMatrix ℝ` is an
irreducible nonnegative matrix. -/
theorem Connected.isIrreducible_distMatrix {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.distanceMatrix ℝ).IsIrreducible := by
  refine ⟨G.distanceMatrix_nonneg, fun i j ↦ ?_⟩
  let _ : Quiver V := (G.distanceMatrix ℝ).toQuiver
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have h1 : (0 : ℝ) < (G.distanceMatrix ℝ) i k := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki.symm)
    have h2 : (0 : ℝ) < (G.distanceMatrix ℝ) k i := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki)
    refine ⟨(Quiver.Hom.toPath (PLift.up h1)).comp (Quiver.Hom.toPath (PLift.up h2)), ?_⟩
    simp only [@Quiver.Path.length_comp V _, @Quiver.Path.length_toPath V _]; omega
  · have hpos : (0 : ℝ) < (G.distanceMatrix ℝ) i j := by
      rw [distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hij)
    refine ⟨Quiver.Hom.toPath (PLift.up hpos), ?_⟩
    simp only [@Quiver.Path.length_toPath V _]; omega

variable {V : Type*} [Fintype V]

/-- **Perron–Frobenius existence and uniqueness** for the all-pairs distance matrix of a
connected finite simple graph `G`: there is a unique strictly positive unit vector `x : V → ℝ`
satisfying `G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v
      rw [distMatrixSpectralRadius_subsingleton, zero_smul, Pi.zero_apply, Matrix.mulVec,
        dotProduct]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [Subsingleton.elim u v, distanceMatrix_self, zero_mul]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      have hy0 : y default = 1 := by nlinarith [hy_pos default]
      ext v; rw [Subsingleton.elim v default, hy0]
  · have hIrr : (G.distanceMatrix ℝ).IsIrreducible := hG.isIrreducible_distMatrix
    obtain ⟨r, -, w, hw_pos, hDw⟩ := hIrr.exists_mulVec_eq_smul
    have hr_eq : G.distMatrixSpectralRadius = r := by
      rw [distMatrixSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distanceMatrix_nonneg hw_pos hDw
    have hw_ne : w ≠ 0 := fun h0 ↦ (hw_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hw_norm_pos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
    let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
    let x : V → ℝ := s • w
    have hx_pos : ∀ v, 0 < x v := fun v ↦
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hw_norm_pos)) (hw_pos v)
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
        simp only [s, ← mul_inv, Real.mul_self_sqrt hw_norm_pos.le]
      rw [hsq, inv_mul_cancel₀ hw_norm_pos.ne']
    have hx_eig : G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x := by
      rw [Matrix.mulVec_smul, hDw, hr_eq, smul_comm]
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hy_eig⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    obtain ⟨c, hc_pos, rfl⟩ := hIrr.exists_pos_eq_smul_of_mulVec_eq_smul hx_pos hx_eig
      (fun v ↦ (hy_pos v).le) hy_ne hy_eig
    have hc_sq : c * c = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
        mul_one] at hy1
      exact hy1
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul]

/-- The unique strictly positive unit Perron eigenvector of `G.distanceMatrix ℝ` corresponding to
`G.distMatrixSpectralRadius` for a connected finite simple graph `G`. -/
noncomputable def Connected.distMatrixPerronVec {G : SimpleGraph V} (hG : G.Connected) : V → ℝ :=
  Classical.choose hG.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius

/-- Every coordinate of `hG.distMatrixPerronVec` is strictly positive. -/
theorem Connected.distMatrixPerronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < hG.distMatrixPerronVec v :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius).1.1 v

/-- `hG.distMatrixPerronVec` is a unit vector in `ℝ^V`. -/
theorem Connected.distMatrixPerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    hG.distMatrixPerronVec ⬝ᵥ hG.distMatrixPerronVec = 1 :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius).1.2.1

/-- `hG.distMatrixPerronVec` satisfies the eigenvalue equation
`G.distanceMatrix ℝ *ᵥ x = G.distMatrixSpectralRadius • x`. -/
theorem Connected.distanceMatrix_mulVec_distMatrixPerronVec {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distanceMatrix ℝ *ᵥ hG.distMatrixPerronVec =
      G.distMatrixSpectralRadius • hG.distMatrixPerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius).1.2.2

/-- Coordinate form of the distance Perron eigenvalue equation for a connected finite simple graph
`G`: `ρ_D(G) * x v = ∑ u, d_G(u, v) * x u`. -/
theorem Connected.distMatrixSpectralRadius_mul_distMatrixPerronVec {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    G.distMatrixSpectralRadius * hG.distMatrixPerronVec v =
      ∑ u : V, (G.dist u v : ℝ) * hG.distMatrixPerronVec u := by
  have hrow := congrFun hG.distanceMatrix_mulVec_distMatrixPerronVec v
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
  rw [← hrow]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [distanceMatrix_apply, G.dist_comm]

/-- Uniqueness characterization of `hG.distMatrixPerronVec`: any strictly positive unit
eigenvector of `G.distanceMatrix ℝ` for `G.distMatrixSpectralRadius` equals
`hG.distMatrixPerronVec`. -/
theorem Connected.eq_distMatrixPerronVec {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ}
    (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distanceMatrix ℝ *ᵥ y = G.distMatrixSpectralRadius • y) :
    y = hG.distMatrixPerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distMatrixSpectralRadius).2 y
    ⟨hy_pos, hy1, heig⟩

/-- Isomorphism invariance of the distance Perron vector: for any graph isomorphism
`e : G ≃g H` between connected finite simple graphs,
`hH.distMatrixPerronVec (e v) = hG.distMatrixPerronVec v`. -/
theorem Connected.distMatrixPerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (v : V) :
    hH.distMatrixPerronVec (e v) = hG.distMatrixPerronVec v := by
  let y : V → ℝ := fun u ↦ hH.distMatrixPerronVec (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distMatrixPerronVec_pos (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv
        (fun u ↦ hH.distMatrixPerronVec (e u) * hH.distMatrixPerronVec (e u))
        (fun w ↦ hH.distMatrixPerronVec w * hH.distMatrixPerronVec w) fun _ ↦ rfl).trans
        hH.distMatrixPerronVec_dotProduct_self
  have hy_eig : G.distanceMatrix ℝ *ᵥ y = G.distMatrixSpectralRadius • y := by
    ext u
    rw [Pi.smul_apply, smul_eq_mul, e.distMatrixSpectralRadius_eq,
      hH.distMatrixSpectralRadius_mul_distMatrixPerronVec (e u), Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist u a : ℝ) * hH.distMatrixPerronVec (e a) = (H.dist (e a) (e u) : ℝ) *
      hH.distMatrixPerronVec (e a)
    rw [e.dist_eq, G.dist_comm]
  exact congrFun (hG.eq_distMatrixPerronVec hy_pos hy1 hy_eig) v

/-- Automorphism invariance of the distance Perron vector: for every automorphism `φ : G ≃g G`
of a connected finite simple graph `G`,
`hG.distMatrixPerronVec (φ v) = hG.distMatrixPerronVec v`. -/
theorem Connected.distMatrixPerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected) (φ : G ≃g G)
    (v : V) : hG.distMatrixPerronVec (φ v) = hG.distMatrixPerronVec v :=
  hG.distMatrixPerronVec_comp_iso hG φ v

private lemma distSignlessLapMatrix_mulVec_ones_apply [DecidableEq V] (G : SimpleGraph V)
    (v : V) :
    (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) v = 2 * (G.transmission v : ℝ) := by
  rw [distSignlessLapMatrix_mulVec_apply, transmission_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Pi.one_apply, Pi.one_apply, G.dist_comm]; ring

private lemma ones_dotProduct_distSignlessLapMatrix_mulVec [DecidableEq V] (G : SimpleGraph V) :
    (1 : V → ℝ) ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
      4 * (G.distanceWienerIndex : ℝ) := by
  have hsum : (1 : V → ℝ) ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
      2 * ∑ v : V, (G.transmission v : ℝ) := by
    simp_rw [dotProduct, distSignlessLapMatrix_mulVec_ones_apply, Pi.one_apply, one_mul,
      ← Finset.mul_sum]
  rw [hsum, ← Nat.cast_sum, ← G.two_mul_distanceWienerIndex_eq_sum_transmission, Nat.cast_mul,
    Nat.cast_two]; ring

/-- **Xing–Zhou–Li lower bound**: for any connected finite simple graph `G`,
`4 * W(G) / |V| ≤ G.distSignlessLapSpectralRadius`. -/
theorem Connected.four_mul_distanceWienerIndex_div_le_distSignlessLapSpectralRadius
    {G : SimpleGraph V} (hG : G.Connected) :
    4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤ G.distSignlessLapSpectralRadius := by
  classical
  have : Nonempty V := hG.nonempty
  let c : V → ℝ := 1
  have hc : c ≠ 0 := fun h0 ↦ by
    have := congrFun h0 hG.nonempty.some
    norm_num [c] at this
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine G.le_distSignlessLapSpectralRadius_of_dotProduct_mulVec hc ?_
  rw [ones_dotProduct_ones, ones_dotProduct_distSignlessLapMatrix_mulVec,
    div_mul_cancel₀ _ hn_pos.ne']

/-- **Xing–Zhou–Li equality characterization**: for any connected finite simple graph `G`,
`4 * W(G) / |V| = G.distSignlessLapSpectralRadius` if and only if `G` is transmission-regular
(`∀ u v, G.transmission u = G.transmission v`). -/
theorem Connected.four_mul_distanceWienerIndex_div_eq_distSignlessLapSpectralRadius_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) = G.distSignlessLapSpectralRadius ↔
      ∀ u v : V, G.transmission u = G.transmission v := by
  classical
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq u v
    have hdot : (1 : V → ℝ) ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) =
        G.distSignlessLapSpectralRadius * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
      rw [ones_dotProduct_distSignlessLapMatrix_mulVec, ones_dotProduct_ones, ← heq,
        div_mul_cancel₀ _ hn_pos.ne']
    have heig := mulVec_eq_distSignlessLapSpectralRadius_smul_of_dotProduct hdot
    have hcoord :
        ∀ w : V, 2 * (G.transmission w : ℝ) = G.distSignlessLapSpectralRadius := fun w ↦ by
      have hrow := congrFun heig w
      rwa [distSignlessLapMatrix_mulVec_ones_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one] at hrow
    have htr : (G.transmission u : ℝ) = (G.transmission v : ℝ) := by linarith [hcoord u, hcoord v]
    exact Nat.cast_injective htr
  · intro hreg
    let v₀ : V := hG.nonempty.some
    have heig : G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ) =
        (2 * (G.transmission v₀ : ℝ)) • (1 : V → ℝ) := by
      ext v
      rw [distSignlessLapMatrix_mulVec_ones_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one, hreg v v₀]
    have hρ : G.distSignlessLapSpectralRadius = 2 * (G.transmission v₀ : ℝ) := by
      rw [distSignlessLapSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distSignlessLapMatrix_nonneg
        (fun _ ↦ zero_lt_one) heig
    have hW : 2 * (G.distanceWienerIndex : ℝ) = (Fintype.card V : ℝ) * (G.transmission v₀ : ℝ) := by
      have hnat : 2 * G.distanceWienerIndex = Fintype.card V * G.transmission v₀ := by
        rw [two_mul_distanceWienerIndex_eq_sum_transmission]
        calc ∑ u : V, G.transmission u
            = ∑ _u : V, G.transmission v₀ := Finset.sum_congr rfl fun u _ ↦ hreg u v₀
          _ = Fintype.card V * G.transmission v₀ := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact_mod_cast hnat
    rw [hρ, div_eq_iff hn_pos.ne']
    linarith

end PerronAndXingZhouLi

/-! ### 4. Lin–Zhang Spectral Monotonicity and Extremal Clique-Join Minimization -/

section LinZhang

variable {V : Type*} [Fintype V]

/-- **Lin–Zhang strict distance spectral monotonicity**: if `H < G` and `H` is connected, then
`G.distMatrixSpectralRadius < H.distMatrixSpectralRadius`. -/
theorem Connected.distMatrixSpectralRadius_lt_of_lt_connected {G H : SimpleGraph V}
    (hH : H.Connected) (hHG : H < G) : G.distMatrixSpectralRadius < H.distMatrixSpectralRadius := by
  have hG : G.Connected := hH.mono hHG.le
  have hle : ∀ u v : V, G.dist u v ≤ H.dist u v := fun u v ↦ (hH u v).dist_anti hHG.le
  obtain ⟨a, b, hadj, hnadj⟩ : ∃ a b : V, G.Adj a b ∧ ¬ H.Adj a b := by
    by_contra h; push Not at h
    exact hHG.ne (le_antisymm hHG.le fun u v huv ↦ h u v huv)
  have hlt_ab : G.dist a b < H.dist a b := by
    rw [dist_eq_one_iff_adj.mpr hadj]
    exact hH.one_lt_dist_of_ne_of_not_adj (G.ne_of_adj hadj) hnadj
  let x : V → ℝ := hG.distMatrixPerronVec
  have hterm_nn : ∀ u v : V, 0 ≤ x u * (((H.dist u v : ℝ) - (G.dist u v : ℝ)) * x v) :=
    fun u v ↦ mul_nonneg (hG.distMatrixPerronVec_pos u).le
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hle u v))) (hG.distMatrixPerronVec_pos v).le)
  have hterm_ab : 0 < x a * (((H.dist a b : ℝ) - (G.dist a b : ℝ)) * x b) :=
    mul_pos (hG.distMatrixPerronVec_pos a)
      (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt_ab)) (hG.distMatrixPerronVec_pos b))
  have hpos : 0 < x ⬝ᵥ ((H.distanceMatrix ℝ - G.distanceMatrix ℝ) *ᵥ x) := by
    have hexp : x ⬝ᵥ ((H.distanceMatrix ℝ - G.distanceMatrix ℝ) *ᵥ x) =
        ∑ u : V, ∑ v : V, x u * (((H.dist u v : ℝ) - (G.dist u v : ℝ)) * x v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, distanceMatrix_apply,
        Finset.mul_sum]
    rw [hexp]
    exact lt_of_lt_of_le (lt_of_lt_of_le hterm_ab (Finset.single_le_sum
        (fun v _ ↦ hterm_nn a v) (Finset.mem_univ b)))
      (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nn u v)
        (Finset.mem_univ a))
  exact distMatrixSpectralRadius_lt_of_dotProduct_sub_pos hG.distMatrixPerronVec_dotProduct_self
    hG.distanceMatrix_mulVec_distMatrixPerronVec hpos

/-- Deleting an edge `s(u, v)` from a finite simple graph `G` strictly increases its distance
spectral radius whenever `G.deleteEdges {s(u, v)}` remains connected. -/
theorem Connected.distMatrixSpectralRadius_lt_deleteEdge {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hdel : (G.deleteEdges {s(u, v)}).Connected) :
    G.distMatrixSpectralRadius < (G.deleteEdges {s(u, v)}).distMatrixSpectralRadius := by
  refine hdel.distMatrixSpectralRadius_lt_of_lt_connected ?_
  refine lt_of_le_of_ne (deleteEdges_le {s(u, v)}) fun heq ↦ ?_
  have hadj : (G.deleteEdges {s(u, v)}).Adj u v := by rw [heq]; exact huv
  exact ((deleteEdges_adj.mp hadj).2 rfl).elim

private lemma Connected.card_sub_one_le_distMatrixSpectralRadius {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.Connected) :
    (Fintype.card W : ℝ) - 1 ≤ G.distMatrixSpectralRadius := by
  have : Nonempty W := hG.nonempty
  have htr_ge : ∀ v : W, Fintype.card W - 1 ≤ G.transmission v := fun v ↦ by
    classical
    rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist v u)
      (Finset.mem_univ v), dist_self, zero_add]
    calc Fintype.card W - 1
        = ∑ _u ∈ Finset.univ.erase v, 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ Finset.univ.erase v, G.dist v u :=
          Finset.sum_le_sum fun u hu ↦ hG.pos_dist_of_ne (Finset.mem_erase.mp hu).1.symm
  have hW : (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) ≤
      2 * (G.distanceWienerIndex : ℝ) := by
    have hnat : Fintype.card W * (Fintype.card W - 1) ≤ 2 * G.distanceWienerIndex := by
      rw [two_mul_distanceWienerIndex_eq_sum_transmission]
      calc Fintype.card W * (Fintype.card W - 1)
          = ∑ _v : W, (Fintype.card W - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ v : W, G.transmission v := Finset.sum_le_sum fun v _ ↦ htr_ge v
    rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos]; exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  exact ((le_div_iff₀ hn_pos).mpr (by linarith)).trans
    G.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius

private lemma quadForm_eq_two_mul_row_of_support_singleton {W : Type*} [Fintype W]
    {M : Matrix W W ℝ} (hM : ∀ u w, M u w = M w u) (v₀ : W) (h0 : M v₀ v₀ = 0)
    (hoff : ∀ u w, u ≠ v₀ → w ≠ v₀ → M u w = 0) (x : W → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = 2 * x v₀ * ∑ w : W, M v₀ w * x w := by
  classical
  have hexp : x ⬝ᵥ (M *ᵥ x) = ∑ u : W, ∑ w : W, x u * (M u w * x w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
  have h1 : ∑ w : W, x v₀ * (M v₀ w * x w) = x v₀ * ∑ w : W, M v₀ w * x w := by
    rw [Finset.mul_sum]
  have h2 : ∑ u ∈ Finset.univ.erase v₀, ∑ w : W, x u * (M u w * x w) =
      x v₀ * ∑ w : W, M v₀ w * x w := by
    have hrow : ∀ u ∈ Finset.univ.erase v₀,
        ∑ w : W, x u * (M u w * x w) = x v₀ * (M v₀ u * x u) := fun u hu ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hrest : ∑ w ∈ Finset.univ.erase v₀, x u * (M u w * x w) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          rw [hoff u w (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hw).1, zero_mul, mul_zero]
      rw [hrest, add_zero, hM u v₀]; ring
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun w ↦ M v₀ w * x w) (Finset.mem_univ v₀), h0,
      zero_mul, zero_add]
  rw [h1, h2]; ring

private lemma dist_joinCliqueUnion_inl_inr {ι : Type*} {s : ℕ} (ns : ι → ℕ)
    (u : Fin s) (v : (i : ι) × Fin (ns i)) :
    (joinCliqueUnion s ns).dist (.inl u) (.inr v) = 1 :=
  dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inl_inr u v)

private lemma dist_joinCliqueUnion_inl_inl {ι : Type*} {s : ℕ} (ns : ι → ℕ) [DecidableEq (Fin s)]
    (u v : Fin s) :
    (joinCliqueUnion s ns).dist (.inl u) (.inl v) = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inl.mpr huv)]

private lemma dist_joinCliqueUnion_inr_inr {ι : Type*} {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ)
    [DecidableEq ((i : ι) × Fin (ns i))] [DecidableEq ι] (u v : (i : ι) × Fin (ns i)) :
    (joinCliqueUnion s ns).dist (.inr u) (.inr v) =
      if u = v then 0 else if u.1 = v.1 then 1 else 2 := by
  have hconn := connected_joinCliqueUnion hs ns
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hc : u.1 = v.1
    · simp [huv, hc, dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inr.mpr ⟨huv, hc⟩)]
    · have hne : (Sum.inr u : Fin s ⊕ (i : ι) × Fin (ns i)) ≠ .inr v :=
        fun h ↦ huv (Sum.inr.inj h)
      have hnadj : ¬ (joinCliqueUnion s ns).Adj (.inr u) (.inr v) :=
        fun hadj ↦ hc (joinCliqueUnion_adj_inr.mp hadj).2
      have hgt : 1 < (joinCliqueUnion s ns).dist (.inr u) (.inr v) :=
        hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
      let s₀ : Fin s := ⟨0, hs⟩
      let w : (joinCliqueUnion s ns).Walk (.inr u) (.inr v) :=
        Walk.cons (joinCliqueUnion_adj_inr_inl u s₀)
          (Walk.cons (joinCliqueUnion_adj_inl_inr s₀ v) Walk.nil)
      have hle : (joinCliqueUnion s ns).dist (.inr u) (.inr v) ≤ 2 := by
        simpa [w] using dist_le w
      have heq : (joinCliqueUnion s ns).dist (.inr u) (.inr v) = 2 := by omega
      simp [huv, hc, heq]

private lemma distMatrixPerronVec_joinCliqueUnion_eq_of_fst_eq {p s : ℕ} (hs : 1 ≤ s)
    (ns : Fin p → ℕ) (k : Fin p) (a b : Fin (ns k)) :
    (connected_joinCliqueUnion hs ns).distMatrixPerronVec (.inr ⟨k, a⟩) =
      (connected_joinCliqueUnion hs ns).distMatrixPerronVec (.inr ⟨k, b⟩) := by
  let eSig : ((l : Fin p) × Fin (ns l)) ≃ ((l : Fin p) × Fin (ns l)) :=
    Equiv.swap ⟨k, a⟩ ⟨k, b⟩
  have hfst : ∀ u : (l : Fin p) × Fin (ns l), (eSig u).1 = u.1 := fun u ↦ by
    by_cases h1 : u = ⟨k, a⟩
    · subst h1; simp [eSig]
    · by_cases h2 : u = ⟨k, b⟩
      · subst h2; simp [eSig]
      · simp [eSig, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let φ : joinCliqueUnion s ns ≃g joinCliqueUnion s ns :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin s)) eSig
      map_rel_iff' := by
        rintro (u | u) (v | v)
        · simp
        · simp
        · simp
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, joinCliqueUnion_adj_inr, hfst]
          exact and_congr_left fun _ ↦ eSig.injective.ne_iff }
  simpa [φ, eSig] using
    ((connected_joinCliqueUnion hs ns).distMatrixPerronVec_comp_aut φ (.inr ⟨k, a⟩)).symm

private lemma joinCliqueUnion_perron_rel {p s : ℕ} (hs : 1 ≤ s) {ns : Fin p → ℕ}
    (hns : ∀ k, 1 ≤ ns k) (k : Fin p) :
    let hG := connected_joinCliqueUnion hs ns
    let x := hG.distMatrixPerronVec
    let xK : Fin p → ℝ := fun l ↦ x (.inr ⟨l, ⟨0, hns l⟩⟩)
    let C0 : ℝ := (∑ u : Fin s, x (.inl u)) + 2 * ∑ l : Fin p, (ns l : ℝ) * xK l
    ((joinCliqueUnion s ns).distMatrixSpectralRadius + (ns k : ℝ) + 1) * xK k = C0 := by
  classical
  intro hG x xK C0
  have hx_eq : ∀ l : Fin p, ∀ a : Fin (ns l), x (.inr ⟨l, a⟩) = xK l := fun l a ↦
    distMatrixPerronVec_joinCliqueUnion_eq_of_fst_eq hs ns l a ⟨0, hns l⟩
  have hrow := hG.distMatrixSpectralRadius_mul_distMatrixPerronVec (.inr ⟨k, ⟨0, hns k⟩⟩)
  rw [Fintype.sum_sum_type] at hrow
  have hS : ∑ u : Fin s, ((joinCliqueUnion s ns).dist (.inl u) (.inr ⟨k, ⟨0, hns k⟩⟩) : ℝ) *
      x (.inl u) = ∑ u : Fin s, x (.inl u) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [dist_joinCliqueUnion_inl_inr, Nat.cast_one, one_mul]
  have hK :
      ∑ u : (l : Fin p) × Fin (ns l),
        ((joinCliqueUnion s ns).dist (.inr u) (.inr ⟨k, ⟨0, hns k⟩⟩) : ℝ) * x (.inr u) =
      2 * (∑ l : Fin p, (ns l : ℝ) * xK l) - ((ns k : ℝ) + 1) * xK k := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ l : Fin p,
        ∑ a : Fin (ns l),
          ((joinCliqueUnion s ns).dist (.inr ⟨l, a⟩) (.inr ⟨k, ⟨0, hns k⟩⟩) : ℝ) *
            x (.inr ⟨l, a⟩) =
        if l = k then ((ns k : ℝ) - 1) * xK k else 2 * (ns l : ℝ) * xK l := fun l ↦ by
      by_cases hlk : l = k
      · subst hlk
        rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨0, hns l⟩ : Fin (ns l)))]
        have h0 : ((joinCliqueUnion s ns).dist (.inr ⟨l, ⟨0, hns l⟩⟩)
            (.inr ⟨l, ⟨0, hns l⟩⟩) : ℝ) * x (.inr ⟨l, ⟨0, hns l⟩⟩) = 0 := by simp
        have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hns l⟩ : Fin (ns l)),
            ((joinCliqueUnion s ns).dist (.inr ⟨l, a⟩) (.inr ⟨l, ⟨0, hns l⟩⟩) : ℝ) *
              x (.inr ⟨l, a⟩) = ((ns l : ℝ) - 1) * xK l := by
          calc ∑ a ∈ Finset.univ.erase (⟨0, hns l⟩ : Fin (ns l)),
                  ((joinCliqueUnion s ns).dist (.inr ⟨l, a⟩) (.inr ⟨l, ⟨0, hns l⟩⟩) : ℝ) *
                    x (.inr ⟨l, a⟩)
              = ∑ _a ∈ Finset.univ.erase (⟨0, hns l⟩ : Fin (ns l)), xK l := by
                refine Finset.sum_congr rfl fun a ha ↦ ?_
                have hne : (⟨l, a⟩ : (m : Fin p) × Fin (ns m)) ≠ ⟨l, ⟨0, hns l⟩⟩ := fun h ↦
                  (Finset.mem_erase.mp ha).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
                rw [dist_joinCliqueUnion_inr_inr hs ns, ite_eq_right hne, ite_eq_left rfl,
                  Nat.cast_one, one_mul, hx_eq l a]
            _ = ((ns l - 1 : ℕ) : ℝ) * xK l := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ((ns l : ℝ) - 1) * xK l := by rw [Nat.cast_sub (hns l), Nat.cast_one]
        rw [h0, zero_add, hrest]
      · rw [ite_eq_right hlk]
        calc ∑ a : Fin (ns l),
                ((joinCliqueUnion s ns).dist (.inr ⟨l, a⟩) (.inr ⟨k, ⟨0, hns k⟩⟩) : ℝ) *
                  x (.inr ⟨l, a⟩)
            = ∑ _a : Fin (ns l), 2 * xK l := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hne : (⟨l, a⟩ : (m : Fin p) × Fin (ns m)) ≠ ⟨k, ⟨0, hns k⟩⟩ :=
                fun h ↦ hlk (Sigma.mk.inj_iff.mp h).1
              rw [dist_joinCliqueUnion_inr_inr hs ns, ite_eq_right hne, ite_eq_right hlk,
                Nat.cast_two, hx_eq l a]
          _ = 2 * (ns l : ℝ) * xK l := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl]
    have h2 : ∑ l ∈ Finset.univ.erase k,
        (if l = k then ((ns k : ℝ) - 1) * xK k else 2 * (ns l : ℝ) * xK l) =
        ∑ l ∈ Finset.univ.erase k, 2 * ((ns l : ℝ) * xK l) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_right (Finset.mem_erase.mp hl).1]; ring
    rw [h2, ← Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun l ↦ (ns l : ℝ) * xK l) (Finset.mem_univ k)]
    ring
  rw [hS, hK] at hrow
  change (joinCliqueUnion s ns).distMatrixSpectralRadius * xK k = _ at hrow
  linarith [show C0 = (∑ u : Fin s, x (.inl u)) + 2 * ∑ l : Fin p, (ns l : ℝ) * xK l from rfl]

private def joinCliqueUnionShiftEquiv {p : ℕ} {ns ns' : Fin p → ℕ} {i j : Fin p} (hij : i ≠ j)
    (hns : ∀ k, 1 ≤ ns k) (hi : ns' i = ns i + 1) (hj : ns' j = ns j - 1)
    (hne : ∀ {k}, k ≠ i → k ≠ j → ns' k = ns k) :
    ((k : Fin p) × Fin (ns' k)) ≃ ((k : Fin p) × Fin (ns k)) where
  toFun := fun ⟨k, c⟩ ↦
    if hki : k = i then
      if hc : c.val < ns i then ⟨i, ⟨c.val, hc⟩⟩
      else ⟨j, ⟨ns j - 1, by have := hns j; omega⟩⟩
    else if hkj : k = j then
      ⟨j, ⟨c.val, by have hlt : c.val < ns' j := hkj ▸ c.isLt; rw [hj] at hlt; omega⟩⟩
    else ⟨k, ⟨c.val, by rw [← hne hki hkj]; exact c.isLt⟩⟩
  invFun := fun ⟨k, c⟩ ↦
    if hki : k = i then
      ⟨i, ⟨c.val, by have hlt : c.val < ns i := hki ▸ c.isLt; rw [hi]; omega⟩⟩
    else if hkj : k = j then
      if hc : c.val < ns j - 1 then ⟨j, ⟨c.val, by rw [hj]; exact hc⟩⟩
      else ⟨i, ⟨ns i, by rw [hi]; omega⟩⟩
    else ⟨k, ⟨c.val, by rw [hne hki hkj]; exact c.isLt⟩⟩
  left_inv := fun ⟨k, c⟩ ↦ by
    by_cases hki : k = i
    · by_cases hc : c.val < ns i
      · dsimp only; rw [dite_eq_left hki, dite_eq_left hc]; dsimp only; rw [dite_eq_left rfl]
        exact Sigma.ext hki.symm ((Fin.heq_ext_iff (congrArg ns' hki.symm)).mpr rfl)
      · have hval : c.val = ns i := by
          have hlt : c.val < ns' i := hki ▸ c.isLt; rw [hi] at hlt; omega
        dsimp only; rw [dite_eq_left hki, dite_eq_right hc]; dsimp only
        rw [dite_eq_right hij.symm, dite_eq_left rfl, dite_eq_right (lt_irrefl (ns j - 1))]
        exact Sigma.ext hki.symm ((Fin.heq_ext_iff (congrArg ns' hki.symm)).mpr hval.symm)
    · by_cases hkj : k = j
      · have hc : c.val < ns j - 1 := by
          have hlt : c.val < ns' j := hkj ▸ c.isLt; rwa [hj] at hlt
        dsimp only; rw [dite_eq_right hki, dite_eq_left hkj]; dsimp only
        rw [dite_eq_right hij.symm, dite_eq_left rfl, dite_eq_left hc]
        exact Sigma.ext hkj.symm ((Fin.heq_ext_iff (congrArg ns' hkj.symm)).mpr rfl)
      · dsimp only; rw [dite_eq_right hki, dite_eq_right hkj]; dsimp only
        rw [dite_eq_right hki, dite_eq_right hkj]
  right_inv := fun ⟨k, c⟩ ↦ by
    by_cases hki : k = i
    · have hc : c.val < ns i := hki ▸ c.isLt
      dsimp only; rw [dite_eq_left hki]; dsimp only; rw [dite_eq_left rfl, dite_eq_left hc]
      exact Sigma.ext hki.symm ((Fin.heq_ext_iff (congrArg ns hki.symm)).mpr rfl)
    · by_cases hkj : k = j
      · by_cases hc : c.val < ns j - 1
        · dsimp only; rw [dite_eq_right hki, dite_eq_left hkj, dite_eq_left hc]; dsimp only
          rw [dite_eq_right hij.symm, dite_eq_left rfl]
          exact Sigma.ext hkj.symm ((Fin.heq_ext_iff (congrArg ns hkj.symm)).mpr rfl)
        · have hval : c.val = ns j - 1 := by
            have hlt : c.val < ns j := hkj ▸ c.isLt; omega
          dsimp only; rw [dite_eq_right hki, dite_eq_left hkj, dite_eq_right hc]; dsimp only
          rw [dite_eq_left rfl, dite_eq_right (lt_irrefl (ns i))]
          exact Sigma.ext hkj.symm ((Fin.heq_ext_iff (congrArg ns hkj.symm)).mpr hval.symm)
      · dsimp only; rw [dite_eq_right hki, dite_eq_right hkj]; dsimp only
        rw [dite_eq_right hki, dite_eq_right hkj]

private lemma joinCliqueUnion_shift_distMatrixSpectralRadius_lt {p s : ℕ} (hs : 1 ≤ s)
    {ns : Fin p → ℕ} (hns : ∀ k, 1 ≤ ns k) {i j : Fin p} (hij : i ≠ j)
    (hnj : 2 ≤ ns j) (hni : ns j ≤ ns i) :
    (joinCliqueUnion s
      (Function.update (Function.update ns i (ns i + 1)) j (ns j - 1))).distMatrixSpectralRadius <
      (joinCliqueUnion s ns).distMatrixSpectralRadius := by
  classical
  let ns' : Fin p → ℕ := Function.update (Function.update ns i (ns i + 1)) j (ns j - 1)
  have hns'_i : ns' i = ns i + 1 := by
    dsimp only [ns']; rw [Function.update_of_ne hij, Function.update_self]
  have hns'_j : ns' j = ns j - 1 := by dsimp only [ns']; rw [Function.update_self]
  have hns'_ne : ∀ {k : Fin p}, k ≠ i → k ≠ j → ns' k = ns k := fun {k} hki hkj ↦ by
    dsimp only [ns']; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hns' : ∀ k, 1 ≤ ns' k := fun k ↦ by
    by_cases hki : k = i
    · rw [hki, hns'_i]; omega
    · by_cases hkj : k = j
      · rw [hkj, hns'_j]; omega
      · rw [hns'_ne hki hkj]; exact hns k
  let G := joinCliqueUnion s ns
  let G' := joinCliqueUnion s ns'
  let hG' := connected_joinCliqueUnion hs ns'
  let x : (Fin s ⊕ (k : Fin p) × Fin (ns' k)) → ℝ := hG'.distMatrixPerronVec
  let xK : Fin p → ℝ := fun k ↦ x (.inr ⟨k, ⟨0, hns' k⟩⟩)
  have hx_eq : ∀ k : Fin p, ∀ a : Fin (ns' k), x (.inr ⟨k, a⟩) = xK k := fun k a ↦
    distMatrixPerronVec_joinCliqueUnion_eq_of_fst_eq hs ns' k a ⟨0, hns' k⟩
  have hxK_pos : ∀ k : Fin p, 0 < xK k := fun k ↦ hG'.distMatrixPerronVec_pos _
  let C0 : ℝ := (∑ u : Fin s, x (.inl u)) + 2 * ∑ l : Fin p, (ns' l : ℝ) * xK l
  have hC0_pos : 0 < C0 := by
    have hs_pos : 0 < ∑ u : Fin s, x (.inl u) :=
      Finset.sum_pos (fun u _ ↦ hG'.distMatrixPerronVec_pos (.inl u)) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have hp_nn : 0 ≤ ∑ l : Fin p, (ns' l : ℝ) * xK l :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (hxK_pos l).le
    dsimp only [C0]; linarith
  let ρ' : ℝ := G'.distMatrixSpectralRadius
  have hi_eq : (ρ' + (ns i : ℝ) + 2) * xK i = C0 := by
    have h := joinCliqueUnion_perron_rel hs hns' i
    dsimp only at h
    have hr : (ns' i : ℝ) = (ns i : ℝ) + 1 := by rw [hns'_i, Nat.cast_add, Nat.cast_one]
    rw [hr] at h
    simpa only [G', ρ', x, xK, C0, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hj_eq : (ρ' + (ns j : ℝ)) * xK j = C0 := by
    have h := joinCliqueUnion_perron_rel hs hns' j
    dsimp only at h
    have hr : (ns' j : ℝ) = (ns j : ℝ) - 1 := by
      rw [hns'_j, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hr] at h
    simpa only [G', ρ', x, xK, C0, add_assoc, sub_add_cancel] using h
  have hρ_ge : (ns i : ℝ) + (ns j : ℝ) ≤ ρ' := by
    have hcard_ge : ns i + ns j + 1 ≤ Fintype.card (Fin s ⊕ (k : Fin p) × Fin (ns' k)) := by
      rw [card_joinCliqueUnion_verts]
      have hpair : ns' i + ns' j ≤ ∑ k : Fin p, ns' k := by
        rw [← Finset.add_sum_erase Finset.univ ns' (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) ns'
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        omega
      rw [hns'_i, hns'_j] at hpair; omega
    have hcard_r : (ns i : ℝ) + (ns j : ℝ) + 1 ≤
        (Fintype.card (Fin s ⊕ (k : Fin p) × Fin (ns' k)) : ℝ) := by exact_mod_cast hcard_ge
    linarith [hG'.card_sub_one_le_distMatrixSpectralRadius]
  have hdiff_xi_xj : ((ns j - 1 : ℕ) : ℝ) * xK j < (ns i : ℝ) * xK i := by
    have hdi_pos : 0 < ρ' + (ns i : ℝ) + 2 := by positivity [G'.distMatrixSpectralRadius_nonneg]
    have hdj_pos : 0 < ρ' + (ns j : ℝ) := by
      have : (2 : ℝ) ≤ ns j := by exact_mod_cast hnj
      linarith [G'.distMatrixSpectralRadius_nonneg]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (ns i : ℝ) * xK i * ((ρ' + (ns i : ℝ) + 2) * (ρ' + (ns j : ℝ))) =
        C0 * (ns i : ℝ) * (ρ' + (ns j : ℝ)) := by
      linear_combination (ns i : ℝ) * (ρ' + ns j) * hi_eq
    have h2 : ((ns j : ℝ) - 1) * xK j * ((ρ' + (ns i : ℝ) + 2) * (ρ' + (ns j : ℝ))) =
        C0 * ((ns j : ℝ) - 1) * (ρ' + (ns i : ℝ) + 2) := by
      linear_combination ((ns j : ℝ) - 1) * (ρ' + ns i + 2) * hj_eq
    have hni_r : (ns j : ℝ) ≤ (ns i : ℝ) := by exact_mod_cast hni
    have hnj_r : (2 : ℝ) ≤ (ns j : ℝ) := by exact_mod_cast hnj
    have hpoly : 0 < ((ns i : ℝ) - (ns j : ℝ) + 1) * ρ' + (ns i : ℝ) - 2 * (ns j : ℝ) + 2 := by
      nlinarith
    have hmul_lt : ((ns j : ℝ) - 1) * xK j * ((ρ' + (ns i : ℝ) + 2) * (ρ' + (ns j : ℝ))) <
        (ns i : ℝ) * xK i * ((ρ' + (ns i : ℝ) + 2) * (ρ' + (ns j : ℝ))) := by
      nlinarith [mul_pos hC0_pos hpoly]
    exact lt_of_mul_lt_mul_right hmul_lt (mul_pos hdi_pos hdj_pos).le
  let σSig := joinCliqueUnionShiftEquiv hij hns hns'_i hns'_j hns'_ne
  let σ := Equiv.sumCongr (Equiv.refl (Fin s)) σSig
  let G₀ : SimpleGraph (Fin s ⊕ (k : Fin p) × Fin (ns' k)) := G.comap σ
  let iso : G₀ ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  let vStar : (k : Fin p) × Fin (ns' k) := ⟨i, ⟨ns i, by rw [hns'_i]; omega⟩⟩
  have hσ_vStar : (σSig vStar).1 = j := by
    dsimp only [σSig, joinCliqueUnionShiftEquiv, Equiv.coe_fn_mk, vStar]
    rw [dite_eq_left rfl, dite_eq_right (lt_irrefl (ns i))]
  have hσ_ne : ∀ u : (k : Fin p) × Fin (ns' k), u ≠ vStar → (σSig u).1 = u.1 :=
    fun ⟨k, c⟩ hu ↦ by
      by_cases hki : k = i
      · have hc : c.val < ns i := by
          have hlt : c.val < ns' i := hki ▸ c.isLt
          rw [hns'_i] at hlt
          by_contra hge
          have hval : c.val = ns i := by omega
          exact hu (Sigma.ext hki ((Fin.heq_ext_iff (congrArg ns' hki)).mpr hval))
        dsimp only [σSig, joinCliqueUnionShiftEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_left hki, dite_eq_left hc]
        exact hki.symm
      · by_cases hkj : k = j
        · dsimp only [σSig, joinCliqueUnionShiftEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_right hki, dite_eq_left hkj]
          exact hkj.symm
        · dsimp only [σSig, joinCliqueUnionShiftEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_right hki, dite_eq_right hkj]
  let M : Matrix (Fin s ⊕ (k : Fin p) × Fin (ns' k))
      (Fin s ⊕ (k : Fin p) × Fin (ns' k)) ℝ :=
    G₀.distanceMatrix ℝ - G'.distanceMatrix ℝ
  have hM_symm : ∀ u w, M u w = M w u := fun u w ↦ by
    simp [M, G₀.dist_comm, G'.dist_comm]
  have hM_diag : M (.inr vStar) (.inr vStar) = 0 := by simp [M]
  have hM_off : ∀ u w, u ≠ .inr vStar → w ≠ .inr vStar → M u w = 0 := fun u w hu hw ↦ by
    rcases u with a | a <;> rcases w with b | b
    · simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
      change (G.dist (.inl a) (.inl b) : ℝ) - (G'.dist (.inl a) (.inl b) : ℝ) = 0
      simp only [G, G', dist_joinCliqueUnion_inl_inl, sub_self]
    · simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
      change (G.dist (.inl a) (.inr (σSig b)) : ℝ) - (G'.dist (.inl a) (.inr b) : ℝ) = 0
      rw [dist_joinCliqueUnion_inl_inr, dist_joinCliqueUnion_inl_inr, sub_self]
    · simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
      change (G.dist (.inr (σSig a)) (.inl b) : ℝ) - (G'.dist (.inr a) (.inl b) : ℝ) = 0
      rw [G.dist_comm, G'.dist_comm, dist_joinCliqueUnion_inl_inr, dist_joinCliqueUnion_inl_inr,
        sub_self]
    · have ha : a ≠ vStar := fun h ↦ hu (congrArg Sum.inr h)
      have hb : b ≠ vStar := fun h ↦ hw (congrArg Sum.inr h)
      simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
      change (G.dist (.inr (σSig a)) (.inr (σSig b)) : ℝ) - (G'.dist (.inr a) (.inr b) : ℝ) = 0
      simp only [G, G', dist_joinCliqueUnion_inr_inr hs, σSig.injective.eq_iff,
        hσ_ne a ha, hσ_ne b hb, sub_self]
  have hM_vStar_inr : ∀ u : (k : Fin p) × Fin (ns' k), u ≠ vStar →
      M (.inr vStar) (.inr u) =
        (if j = u.1 then (1 : ℝ) else 2) - (if i = u.1 then 1 else 2) := fun u hu ↦ by
    simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
    change (G.dist (.inr (σSig vStar)) (.inr (σSig u)) : ℝ) -
      (G'.dist (.inr vStar) (.inr u) : ℝ) = _
    have h1 : σSig vStar ≠ σSig u := σSig.injective.ne hu.symm
    have h2 : vStar ≠ u := hu.symm
    rw [dist_joinCliqueUnion_inr_inr hs, dist_joinCliqueUnion_inr_inr hs,
      ite_eq_right h1, ite_eq_right h2, hσ_vStar, hσ_ne u hu]
    split_ifs <;> norm_num
  have hquad := quadForm_eq_two_mul_row_of_support_singleton hM_symm (.inr vStar) hM_diag hM_off x
  have hrow_sum : ∑ w : Fin s ⊕ (k : Fin p) × Fin (ns' k), M (.inr vStar) w * x w =
      (ns i : ℝ) * xK i - ((ns j - 1 : ℕ) : ℝ) * xK j := by
    rw [Fintype.sum_sum_type]
    have hS0 : ∑ a : Fin s, M (.inr vStar) (.inl a) * x (.inl a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        simp only [M, Matrix.sub_apply, distanceMatrix_apply, ← iso.dist_eq]
        change ((G.dist (.inr (σSig vStar)) (.inl a) : ℝ) -
          (G'.dist (.inr vStar) (.inl a) : ℝ)) * _ = 0
        rw [G.dist_comm, G'.dist_comm, dist_joinCliqueUnion_inl_inr, dist_joinCliqueUnion_inl_inr,
          sub_self, zero_mul]
    rw [hS0, zero_add, Fintype.sum_sigma]
    have hk_term : ∀ k : Fin p,
        ∑ c : Fin (ns' k), M (.inr vStar) (.inr ⟨k, c⟩) * x (.inr ⟨k, c⟩) =
        if k = i then (ns i : ℝ) * xK i
        else if k = j then -((ns j - 1 : ℕ) : ℝ) * xK j else 0 := fun k ↦ by
      by_cases hki : k = i
      · rw [ite_eq_left hki]
        let c₀ : Fin (ns' k) := ⟨ns i, by rw [hki, hns'_i]; omega⟩
        have hlast : (⟨k, c₀⟩ : (l : Fin p) × Fin (ns' l)) = vStar :=
          Sigma.ext hki ((Fin.heq_ext_iff (congrArg ns' hki)).mpr rfl)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
        have h0 : M (.inr vStar) (.inr ⟨k, c₀⟩) * x (.inr ⟨k, c₀⟩) = 0 := by
          rw [hlast, hM_diag, zero_mul]
        have hrest : ∑ c ∈ Finset.univ.erase c₀,
            M (.inr vStar) (.inr ⟨k, c⟩) * x (.inr ⟨k, c⟩) = (ns i : ℝ) * xK i := by
          calc ∑ c ∈ Finset.univ.erase c₀, M (.inr vStar) (.inr ⟨k, c⟩) * x (.inr ⟨k, c⟩)
              = ∑ _c ∈ Finset.univ.erase c₀, xK i := by
                refine Finset.sum_congr rfl fun c hc ↦ ?_
                have hne_c : (⟨k, c⟩ : (l : Fin p) × Fin (ns' l)) ≠ vStar := fun heq ↦ by
                  apply (Finset.mem_erase.mp hc).1
                  have hv : c.val = c₀.val := by
                    have := congrArg (fun z : (l : Fin p) × Fin (ns' l) ↦ z.2.val) heq
                    simpa [c₀, vStar] using this
                  exact Fin.ext hv
                rw [hM_vStar_inr ⟨k, c⟩ hne_c, hx_eq k c]
                change ((if j = k then (1 : ℝ) else 2) - (if i = k then 1 else 2)) * xK k = xK i
                rw [hki, ite_eq_right hij.symm, ite_eq_left rfl]
                ring
            _ = (ns i : ℝ) * xK i := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, hki, hns'_i, Nat.add_sub_cancel,
                  nsmul_eq_mul]
        rw [h0, zero_add, hrest]
      · rw [ite_eq_right hki]
        by_cases hkj : k = j
        · rw [ite_eq_left hkj]
          calc ∑ c : Fin (ns' k), M (.inr vStar) (.inr ⟨k, c⟩) * x (.inr ⟨k, c⟩)
              = ∑ _c : Fin (ns' k), (-xK j) := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hne_c : (⟨k, c⟩ : (l : Fin p) × Fin (ns' l)) ≠ vStar :=
                  fun h ↦ hki (Sigma.mk.inj_iff.mp h).1
                rw [hM_vStar_inr ⟨k, c⟩ hne_c, hx_eq k c]
                change ((if j = k then (1 : ℝ) else 2) - (if i = k then 1 else 2)) * xK k =
                  -xK j
                rw [hkj, ite_eq_left rfl, ite_eq_right hij]
                ring
            _ = -((ns j - 1 : ℕ) : ℝ) * xK j := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hkj, hns'_j,
                  nsmul_eq_mul]
                ring
        · rw [ite_eq_right hkj]
          exact Finset.sum_eq_zero fun c _ ↦ by
            have hne_c : (⟨k, c⟩ : (l : Fin p) × Fin (ns' l)) ≠ vStar :=
              fun h ↦ hki (Sigma.mk.inj_iff.mp h).1
            rw [hM_vStar_inr ⟨k, c⟩ hne_c, ite_eq_right (Ne.symm hkj),
              ite_eq_right (Ne.symm hki), sub_self, zero_mul]
    simp_rw [hk_term]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl,
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ite_eq_right hij.symm, ite_eq_left rfl]
    have hrest0 : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then (ns i : ℝ) * xK i
         else if k = j then -((ns j - 1 : ℕ) : ℝ) * xK j else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          ite_eq_right (Finset.mem_erase.mp hk).1]
    rw [hrest0, add_zero]; ring
  have hpos : 0 < x ⬝ᵥ (M *ᵥ x) := by
    rw [hquad, hrow_sum, hx_eq i ⟨ns i, by rw [hns'_i]; omega⟩]
    exact mul_pos (mul_pos (by norm_num) (hxK_pos i)) (sub_pos.mpr hdiff_xi_xj)
  have hlt := distMatrixSpectralRadius_lt_of_dotProduct_sub_pos
    hG'.distMatrixPerronVec_dotProduct_self hG'.distanceMatrix_mulVec_distMatrixPerronVec hpos
  rwa [iso.distMatrixSpectralRadius_eq] at hlt

private lemma sum_sq_le_sq_sum {α : Type*} (S : Finset α) (f : α → ℕ) :
    ∑ i ∈ S, (f i) ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; omega

private lemma joinCliqueUnion_iso_of_equiv {ι κ : Type*} (s : ℕ) (e : ι ≃ κ) (ns : κ → ℕ) :
    Nonempty (joinCliqueUnion s (ns ∘ e) ≃g joinCliqueUnion s ns) := by
  let σSig : ((i : ι) × Fin (ns (e i))) ≃ ((j : κ) × Fin (ns j)) :=
    { toFun := fun ⟨i, a⟩ ↦ ⟨e i, a⟩
      invFun := fun ⟨j, a⟩ ↦ ⟨e.symm j, a.cast (congrArg ns (e.apply_symm_apply j).symm)⟩
      left_inv := fun ⟨i, a⟩ ↦
        Sigma.ext (e.symm_apply_apply i)
          ((Fin.heq_ext_iff (congrArg (fun x ↦ ns (e x)) (e.symm_apply_apply i))).mpr rfl)
      right_inv := fun ⟨j, a⟩ ↦
        Sigma.ext (e.apply_symm_apply j)
          ((Fin.heq_ext_iff (congrArg ns (e.apply_symm_apply j))).mpr rfl) }
  refine ⟨Iso.joinCongr Iso.refl ⟨σSig, ?_⟩⟩
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  simp only [cliqueUnion_adj, σSig, Equiv.coe_fn_mk]
  have hne : (⟨e i₁, a₁⟩ : (j : κ) × Fin (ns j)) ≠ ⟨e i₂, a₂⟩ ↔
      (⟨i₁, a₁⟩ : (i : ι) × Fin (ns (e i))) ≠ ⟨i₂, a₂⟩ := by
    constructor <;> intro h heq
    · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, ha⟩; exact h (Sigma.ext rfl ha)
    · rcases Sigma.mk.inj_iff.mp heq with ⟨hi, ha⟩
      have hi' : i₁ = i₂ := e.injective hi; subst hi'; exact h (Sigma.ext rfl ha)
  exact and_congr hne e.injective.eq_iff

/-- **Lin–Zhang extremal clique-join theorem**: among all clique-union joins
`joinCliqueUnion s ns` with `s ≥ 1`, `p ≥ 2` components of sizes `ns i ≥ 1` summing to `n - s`,
the distance spectral radius is minimized by `extremalJoinClique s (n - s - p + 1) (p - 1) 1`. -/
theorem distMatrixSpectralRadius_extremalJoinClique_le_joinCliqueUnion {p s n : ℕ} (hp : 2 ≤ p)
    (hs : 1 ≤ s) {ns : Fin p → ℕ} (hns : ∀ i, 1 ≤ ns i) (hsum : ∑ i : Fin p, ns i = n - s) :
    (extremalJoinClique s (n - s - p + 1) (p - 1) 1).distMatrixSpectralRadius ≤
      (joinCliqueUnion s ns).distMatrixSpectralRadius := by
  classical
  have hbound : ∀ fs : Fin p → ℕ, (∀ i, 1 ≤ fs i) → ∑ i : Fin p, fs i = n - s →
      ∑ i : Fin p, (fs i) ^ 2 ≤ n ^ 2 := fun fs _ hfs_sum ↦ by
    calc ∑ i : Fin p, (fs i) ^ 2
        ≤ (∑ i : Fin p, fs i) ^ 2 := sum_sq_le_sq_sum Finset.univ fs
      _ = (n - s) ^ 2 := by rw [hfs_sum]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.sub_le n s) 2
  suffices hmain : ∀ m : ℕ, ∀ fs : Fin p → ℕ, (∀ i, 1 ≤ fs i) → ∑ i : Fin p, fs i = n - s →
      n ^ 2 - ∑ i : Fin p, (fs i) ^ 2 = m →
      (extremalJoinClique s (n - s - p + 1) (p - 1) 1).distMatrixSpectralRadius ≤
        (joinCliqueUnion s fs).distMatrixSpectralRadius from
    hmain (n ^ 2 - ∑ i : Fin p, (ns i) ^ 2) ns hns hsum rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fs hfs hfs_sum hm
    let S₂ : Finset (Fin p) := Finset.univ.filter fun i ↦ 2 ≤ fs i
    by_cases hcard : S₂.card ≤ 1
    · have hex : ∃ i₀ : Fin p, fs i₀ = n - s - p + 1 ∧ ∀ j : Fin p, j ≠ i₀ → fs j = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · have hall1 : ∀ i : Fin p, fs i = 1 := fun i ↦ by
            have hnot : i ∉ S₂ := by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty i
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            have := hfs i; omega
          have hns_eq : n - s = p := by
            calc n - s = ∑ i : Fin p, fs i := hfs_sum.symm
              _ = ∑ _i : Fin p, 1 := Finset.sum_congr rfl fun i _ ↦ hall1 i
              _ = p := by simp
          have h0_eq : fs ⟨0, by omega⟩ = 1 := hall1 ⟨0, by omega⟩
          exact ⟨⟨0, by omega⟩, by omega, fun j _ ↦ hall1 j⟩
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hall1 : ∀ j : Fin p, j ≠ i₀ → fs j = 1 := fun j hj ↦ by
            have hnot : j ∉ S₂ := by rw [hi₀, Finset.mem_singleton]; exact hj
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            have := hfs j; omega
          have hsum_split : ∑ j : Fin p, fs j = fs i₀ + (p - 1) := by
            rw [← Finset.add_sum_erase Finset.univ fs (Finset.mem_univ i₀)]
            have hrest : ∑ j ∈ Finset.univ.erase i₀, fs j = p - 1 := by
              calc ∑ j ∈ Finset.univ.erase i₀, fs j
                  = ∑ _j ∈ Finset.univ.erase i₀, 1 :=
                    Finset.sum_congr rfl fun j hj ↦ hall1 j (Finset.mem_erase.mp hj).1
                _ = p - 1 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            rw [hrest]
          have hi₀_pos : 1 ≤ fs i₀ := hfs i₀
          have hsum' : fs i₀ + (p - 1) = n - s := hsum_split.symm.trans hfs_sum
          exact ⟨i₀, by omega, hall1⟩
      obtain ⟨i₀, hi₀, hrest⟩ := hex
      let e : Fin ((p - 1) + 1) ≃ Fin p :=
        (finCongr (show p - 1 + 1 = p by omega)).trans (Equiv.swap ⟨0, by omega⟩ i₀)
      have he0 : e 0 = i₀ := by
        have h0 : (finCongr (show p - 1 + 1 = p by omega)) 0 = ⟨0, by omega⟩ := Fin.ext rfl
        simp [e, h0]
      have he_succ : ∀ k : Fin (p - 1), e k.succ ≠ i₀ := fun k h ↦ by
        have h1 : (finCongr (show p - 1 + 1 = p by omega)) k.succ = ⟨0, by omega⟩ := by
          apply (Equiv.swap ⟨0, by omega⟩ i₀).injective
          simpa [e] using h
        have hval := congrArg Fin.val h1
        simp [Fin.val_succ] at hval
      obtain ⟨iso1⟩ := joinCliqueUnion_iso_of_equiv s e fs
      let iso2 := joinCliqueUnionIsoExtremalJoinClique (t := p - 1) (s := s) (ns := fs ∘ e)
        (by rw [Function.comp_apply, he0, hi₀])
        (fun k ↦ hrest (e k.succ) (he_succ k))
      rw [Iso.distMatrixSpectralRadius_eq (iso2.symm.trans iso1)]
    · have hgt : 1 < S₂.card := by omega
      obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := Finset.one_lt_card.mp hgt
      have h2i₀ : 2 ≤ fs i₀ := (Finset.mem_filter.mp hi₀).2
      have h2j₀ : 2 ≤ fs j₀ := (Finset.mem_filter.mp hj₀).2
      have hex_pair : ∃ i j : Fin p, i ≠ j ∧ 2 ≤ fs j ∧ fs j ≤ fs i := by
        rcases le_total (fs j₀) (fs i₀) with hle | hle
        · exact ⟨i₀, j₀, hij₀, h2j₀, hle⟩
        · exact ⟨j₀, i₀, hij₀.symm, h2i₀, hle⟩
      obtain ⟨i, j, hij, hnj, hni⟩ := hex_pair
      let fs' : Fin p → ℕ := Function.update (Function.update fs i (fs i + 1)) j (fs j - 1)
      have hfs'_i : fs' i = fs i + 1 := by
        dsimp only [fs']; rw [Function.update_of_ne hij, Function.update_self]
      have hfs'_j : fs' j = fs j - 1 := by dsimp only [fs']; rw [Function.update_self]
      have hfs'_ne : ∀ {k : Fin p}, k ≠ i → k ≠ j → fs' k = fs k := fun {k} hki hkj ↦ by
        dsimp only [fs']; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      have hfs' : ∀ k, 1 ≤ fs' k := fun k ↦ by
        by_cases hki : k = i
        · subst hki; rw [hfs'_i]; omega
        · by_cases hkj : k = j
          · subst hkj; rw [hfs'_j]; omega
          · rw [hfs'_ne hki hkj]; exact hfs k
      have hsum_split : ∀ g : Fin p → ℕ,
          ∑ k : Fin p, g k = g i + g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k := fun g ↦ by
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) g
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      have hrest_eq : ∑ k ∈ (Finset.univ.erase i).erase j, fs' k =
          ∑ k ∈ (Finset.univ.erase i).erase j, fs k :=
        Finset.sum_congr rfl fun k hk ↦
          hfs'_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            (Finset.mem_erase.mp hk).1
      have hfs'_sum : ∑ k : Fin p, fs' k = n - s := by
        rw [hsum_split fs', hfs'_i, hfs'_j, hrest_eq]
        have := hsum_split fs; omega
      have hrest_sq_eq : ∑ k ∈ (Finset.univ.erase i).erase j, (fs' k) ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, (fs k) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [hfs'_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            (Finset.mem_erase.mp hk).1]
      have hsq_lt : ∑ k : Fin p, (fs k) ^ 2 < ∑ k : Fin p, (fs' k) ^ 2 := by
        rw [hsum_split (fun k ↦ (fs k) ^ 2), hsum_split (fun k ↦ (fs' k) ^ 2),
          hfs'_i, hfs'_j, hrest_sq_eq]
        rcases Nat.exists_eq_add_of_le' hnj with ⟨d, hd⟩
        rw [hd]
        have hd' : d + 2 - 1 = d + 1 := by omega
        rw [hd']
        nlinarith
      have hsq_le : ∑ k : Fin p, (fs' k) ^ 2 ≤ n ^ 2 := hbound fs' hfs' hfs'_sum
      have hIH := ih (n ^ 2 - ∑ k : Fin p, (fs' k) ^ 2) (by omega) fs' hfs' hfs'_sum rfl
      exact hIH.trans (joinCliqueUnion_shift_distMatrixSpectralRadius_lt hs hfs hij hnj hni).le

end LinZhang

/-! ### 5. Complete Graphs and Concrete `[Nontrivial]` Witnesses -/

section Witnesses

variable {V : Type*} [Fintype V]

/-- The complete graph `⊤ : SimpleGraph V` on any nonempty finite vertex type has distance
spectral radius `Fintype.card V - 1`. -/
theorem distMatrixSpectralRadius_top [Nonempty V] :
    (⊤ : SimpleGraph V).distMatrixSpectralRadius = (Fintype.card V : ℝ) - 1 := by
  rw [distMatrixSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (⊤ : SimpleGraph V).distanceMatrix_nonneg
    (v := (1 : V → ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext v
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.one_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ u : V, ((⊤ : SimpleGraph V).dist v u : ℝ) =
      (((⊤ : SimpleGraph V).transmission v : ℕ) : ℝ) := by
    rw [transmission_def, Nat.cast_sum]
  rw [hsum, transmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) has distance spectral radius `2`. -/
theorem distMatrixSpectralRadius_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).distMatrixSpectralRadius = 2 := by
  rw [distMatrixSpectralRadius_top, Fintype.card_fin]; norm_num

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) has Wiener index `3`. -/
theorem distanceWienerIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).distanceWienerIndex = 3 := by
  rw [distanceWienerIndex_top, Fintype.card_fin]

/-- Concrete connected strict-monotonicity witness on `Fin 3`:
`ρ_D(K₃) < ρ_D(P₃)`. -/
theorem distMatrixSpectralRadius_completeGraph_fin_three_lt_pathGraph_three :
    (completeGraph (Fin 3)).distMatrixSpectralRadius < (pathGraph 3).distMatrixSpectralRadius :=
  (connected_pathGraph_add_one 2).distMatrixSpectralRadius_lt_of_lt_connected
    pathGraph_three_lt_completeGraph_fin_three

/-- Connectedness of the subgraph is necessary in Lin–Zhang distance spectral monotonicity:
on `Fin 2`, `⊥ < ⊤`, yet `¬ (⊤ : SimpleGraph (Fin 2)).distMatrixSpectralRadius <
(⊥ : SimpleGraph (Fin 2)).distMatrixSpectralRadius` (indeed `0 < 1`). -/
theorem not_distMatrixSpectralRadius_lt_of_not_connected :
    ¬ ((⊤ : SimpleGraph (Fin 2)).distMatrixSpectralRadius <
      (⊥ : SimpleGraph (Fin 2)).distMatrixSpectralRadius) := by
  have htop : (⊤ : SimpleGraph (Fin 2)).distMatrixSpectralRadius = 1 := by
    rw [distMatrixSpectralRadius_top, Fintype.card_fin]; norm_num
  rw [distMatrixSpectralRadius_bot, htop]; norm_num

/-- Sharpness witness for connectedness in Lin–Zhang monotonicity: on `Fin 2`, `⊥ < ⊤` and
`¬ (⊤.distMatrixSpectralRadius < ⊥.distMatrixSpectralRadius)`. -/
theorem exists_lt_not_distMatrixSpectralRadius_lt_of_not_connected :
    ∃ H G : SimpleGraph (Fin 2),
      H < G ∧ ¬ (G.distMatrixSpectralRadius < H.distMatrixSpectralRadius) :=
  ⟨⊥, ⊤, bot_lt_top, not_distMatrixSpectralRadius_lt_of_not_connected⟩

end Witnesses

end SimpleGraph
