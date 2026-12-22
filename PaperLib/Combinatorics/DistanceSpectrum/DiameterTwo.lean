/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Laplacian, Signless Laplacian, and Distance Laplacian Spectra at Diameter at Most Two

This module develops distance Laplacian spectrum multisets, eigenspaces, and integrality predicates
for finite simple graphs on top of `TauCeti`'s `SimpleGraph.adjSpectrum`,
`SimpleGraph.lapSpectrum`, and `SimpleGraph.signlessLapSpectrum`, Nikiforov's
$A_\alpha$-specializations, and the Aouchiche–Hansen distance Laplacian spectral theory for
connected graphs of diameter at most two, with explicit witnesses on `pathGraph 3` and sharpness
counterexamples on `pathGraph 4`.

## Main declarations

- **Spectra, integrality & Nikiforov identities (`SimpleGraph`)**: `distLapSpectrum`,
  `IsLaplacianIntegral`, `IsDistLapIntegral`, `lapEigenspace`, `distLapEigenspace`,
  `convexAdjSpectrum_zero_eq_adjSpectrum`,
  `signlessLapSpectrum_eq_map_two_mul_convexAdjSpectrum_half`,
  `sub_convexAdjMatrix_div_eq_lapMatrix`.
- **Aouchiche–Hansen diameter `≤ 2` theory (`SimpleGraph`)**: `eigenvalues₀_lapMatrix_le_card`,
  `Connected.distanceMatrix_eq_of_diam_le_two`, `Connected.transmission_eq_of_diam_le_two`,
  `Connected.distLapMatrix_eq_of_diam_le_two`, `Connected.lapEigenspace_zero_eq_span_one`,
  `Connected.distLapEigenspace_zero_eq_span_one`,
  `Connected.lapEigenspace_eq_distLapEigenspace_of_diam_le_two`,
  `Connected.distLapSpectrum_eq_of_diam_le_two`,
  `Connected.eigenvalues₀_distLapMatrix_of_diam_le_two`,
  `Connected.isDistLapIntegral_iff_isLaplacianIntegral_of_diam_le_two`.
- **Witnesses (`SimpleGraph`)**: `diam_pathGraph_three`, `lapSpectrum_pathGraph_three`,
  `distLapSpectrum_pathGraph_three`, `isLaplacianIntegral_pathGraph_three`,
  `isDistLapIntegral_pathGraph_three`,
  `lapEigenspace_three_ne_distLapEigenspace_five_pathGraph_three`,
  `lapEigenspace_six_ne_distLapEigenspace_zero_pathGraph_three`,
  `trace_distLapMatrix_pathGraph_four`, `distLapMatrix_pathGraph_four_ne`,
  `distLapSpectrum_pathGraph_four_ne`.

## References

* Bilal Ahmad Rather, *Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial
  Rings*, arXiv:2604.03101 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

/-! ### 1. Laplacian, Signless Laplacian, and Distance Laplacian Spectra and Integrality -/

namespace SimpleGraph

section SpectraAndIntegrality
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real distance Laplacian spectrum multiset of `G`. -/
@[expose] noncomputable def distLapSpectrum (G : SimpleGraph V) : Multiset ℝ :=
  ((G.distLapMatrix ℝ).charpoly).roots

theorem distLapSpectrum_def (G : SimpleGraph V) :
    G.distLapSpectrum = ((G.distLapMatrix ℝ).charpoly).roots := rfl

/-- `G.distLapSpectrum` equals the multiset of sorted eigenvalues of `G.distLapMatrix ℝ`. -/
theorem distLapSpectrum_eq_map_univ_eigenvalues₀ (G : SimpleGraph V) :
    G.distLapSpectrum = Multiset.map (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ Finset.univ.val :=
  (G.isHermitian_distLapMatrix ℝ).roots_charpoly_eq_eigenvalues₀

@[simp] theorem card_distLapSpectrum (G : SimpleGraph V) :
    G.distLapSpectrum.card = Fintype.card V := by
  rw [G.distLapSpectrum_eq_map_univ_eigenvalues₀, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]

/-- Isomorphic finite simple graphs have equal real distance Laplacian spectra. -/
theorem Iso.distLapSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.distLapSpectrum = H.distLapSpectrum := by
  rw [distLapSpectrum_def, distLapSpectrum_def, ← e.reindex_distLapMatrix ℝ,
    Matrix.charpoly_reindex]

/-- A finite simple graph `G` is **Laplacian integral** if `(G.lapMatrix ℝ).HasIntegralSpectrum`. -/
@[expose] def IsLaplacianIntegral (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.lapMatrix ℝ).HasIntegralSpectrum

theorem isLaplacianIntegral_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLaplacianIntegral ↔ (G.lapMatrix ℝ).HasIntegralSpectrum := Iff.rfl

@[simp, grind =] theorem isLaplacianIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLaplacianIntegral ↔ ∀ r ∈ (G.lapMatrix ℝ).charpoly.roots, ∃ k : ℤ, r = (k : ℝ) := by
  rw [isLaplacianIntegral_def, Matrix.hasIntegralSpectrum_iff]

/-- Characterizing `SimpleGraph.IsLaplacianIntegral` via membership in `G.lapSpectrum`. -/
theorem isLaplacianIntegral_iff_forall_mem_lapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLaplacianIntegral ↔ ∀ μ ∈ G.lapSpectrum, ∃ k : ℤ, μ = (k : ℝ) := by
  rw [isLaplacianIntegral_iff, ← lapSpectrum_eq_roots_charpoly]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsLaplacianIntegral`. -/
theorem Iso.isLaplacianIntegral_iff {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsLaplacianIntegral ↔ H.IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_forall_mem_lapSpectrum,
    isLaplacianIntegral_iff_forall_mem_lapSpectrum, e.lapSpectrum_eq]

/-- Any simple graph on an empty vertex type is vacuously Laplacian integral. -/
theorem isLaplacianIntegral_of_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff, Matrix.charpoly_isEmpty, Polynomial.roots_one]; rintro _ ⟨⟩

/-- Distance Laplacian integrality: `(G.distLapMatrix ℝ).HasIntegralSpectrum`. -/
@[expose] def IsDistLapIntegral (G : SimpleGraph V) : Prop :=
  (G.distLapMatrix ℝ).HasIntegralSpectrum

theorem isDistLapIntegral_def (G : SimpleGraph V) :
    G.IsDistLapIntegral ↔ (G.distLapMatrix ℝ).HasIntegralSpectrum := Iff.rfl

@[simp, grind =] theorem isDistLapIntegral_iff (G : SimpleGraph V) :
    G.IsDistLapIntegral ↔ ∀ r ∈ (G.distLapMatrix ℝ).charpoly.roots, ∃ k : ℤ, r = (k : ℝ) := by
  rw [isDistLapIntegral_def, Matrix.hasIntegralSpectrum_iff]

/-- Characterizing `SimpleGraph.IsDistLapIntegral` via membership in `G.distLapSpectrum`. -/
theorem isDistLapIntegral_iff_forall_mem_distLapSpectrum (G : SimpleGraph V) :
    G.IsDistLapIntegral ↔ ∀ μ ∈ G.distLapSpectrum, ∃ k : ℤ, μ = (k : ℝ) := by
  rw [isDistLapIntegral_iff, ← distLapSpectrum_def]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDistLapIntegral`. -/
theorem Iso.isDistLapIntegral_iff {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsDistLapIntegral ↔ H.IsDistLapIntegral := by
  rw [isDistLapIntegral_iff_forall_mem_distLapSpectrum,
    isDistLapIntegral_iff_forall_mem_distLapSpectrum, e.distLapSpectrum_eq]

/-- Any simple graph on an empty vertex type is vacuously distance Laplacian integral. -/
theorem isDistLapIntegral_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.IsDistLapIntegral := by
  rw [isDistLapIntegral_iff, Matrix.charpoly_isEmpty, Polynomial.roots_one]; rintro _ ⟨⟩

/-- The real combinatorial Laplacian eigenspace of `G` for scalar `μ : ℝ`. -/
@[expose] noncomputable def lapEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Submodule ℝ (V → ℝ) := LinearMap.ker ((G.lapMatrix ℝ).toLin' - μ • LinearMap.id)

theorem lapEigenspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.lapEigenspace μ = LinearMap.ker ((G.lapMatrix ℝ).toLin' - μ • LinearMap.id) := rfl

@[simp, grind =] theorem mem_lapEigenspace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ)
    (x : V → ℝ) : x ∈ G.lapEigenspace μ ↔ G.lapMatrix ℝ *ᵥ x = μ • x := by
  simp [lapEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- The real distance Laplacian eigenspace of `G` for scalar `μ : ℝ`. -/
@[expose] noncomputable def distLapEigenspace (G : SimpleGraph V) (μ : ℝ) :
    Submodule ℝ (V → ℝ) :=
  LinearMap.ker ((G.distLapMatrix ℝ).toLin' - μ • LinearMap.id)

theorem distLapEigenspace_def (G : SimpleGraph V) (μ : ℝ) :
    G.distLapEigenspace μ = LinearMap.ker ((G.distLapMatrix ℝ).toLin' - μ • LinearMap.id) := rfl

@[simp, grind =] theorem mem_distLapEigenspace_iff (G : SimpleGraph V) (μ : ℝ) (x : V → ℝ) :
    x ∈ G.distLapEigenspace μ ↔ G.distLapMatrix ℝ *ᵥ x = μ • x := by
  simp [distLapEigenspace_def, LinearMap.mem_ker, sub_eq_zero]

/-- At `α = 0`, Nikiforov's $A_\alpha$-spectrum coincides with `G.adjSpectrum`. -/
theorem convexAdjSpectrum_zero_eq_adjSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjSpectrum 0 = G.adjSpectrum := by
  rw [convexAdjSpectrum_def, convexAdjCharpoly_def, convexAdjMatrix_zero,
    adjSpectrum_eq_roots_charpoly]

/-- Since `Q = 2 • A_{1/2}`, `G.signlessLapSpectrum = (G.convexAdjSpectrum (1 / 2)).map (2 * ·)`. -/
theorem signlessLapSpectrum_eq_map_two_mul_convexAdjSpectrum_half (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.signlessLapSpectrum = (G.convexAdjSpectrum (1 / 2)).map (2 * ·) := by
  rw [signlessLapSpectrum_eq_roots_charpoly, ← G.two_smul_convexAdjMatrix_half,
    (G.isHermitian_convexAdjMatrix (1 / 2)).charpoly_smul_eq 2, convexAdjSpectrum_def,
    convexAdjCharpoly_def, (G.isHermitian_convexAdjMatrix (1 / 2)).roots_charpoly_eq_eigenvalues,
    Polynomial.roots_prod _ _
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]

/-- Nikiforov's difference-quotient recovery of the combinatorial Laplacian for `α ≠ β`. -/
theorem sub_convexAdjMatrix_div_eq_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {α β : ℝ}
    (hαβ : α ≠ β) : (α - β)⁻¹ • (G.convexAdjMatrix α - G.convexAdjMatrix β) = G.lapMatrix ℝ := by
  rw [show G.convexAdjMatrix α - G.convexAdjMatrix β = (α - β) • G.lapMatrix ℝ by
      ext u v; rw [convexAdjMatrix_def, convexAdjMatrix_def, lapMatrix]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring,
    smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hαβ), one_smul]
end SpectraAndIntegrality

/-! ### 3. Aouchiche–Hansen Distance Laplacian Theory for Graphs of Diameter at Most Two -/

section DiameterTwo
section DistanceAndTransmission

/-- For a finite connected simple graph `G` with `G.diam ≤ 2`, its distance matrix satisfies
`D(G) = 2(J - I) - A(G)`. -/
theorem Connected.distanceMatrix_eq_of_diam_le_two {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    G.distanceMatrix ℝ =
      (2 : ℝ) • (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - 1) - G.adjMatrix ℝ := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  ext u v; by_cases huv : u = v
  · subst huv; simp [adjMatrix_apply]
  · simp only [distanceMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply_ne huv, sub_zero, smul_eq_mul, mul_one, adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · rw [dist_eq_one_iff_adj.mpr hadj]; simp [hadj]; norm_num
    · rw [show G.dist u v = 2 from le_antisymm ((dist_le_diam hed).trans hdiam)
        (hG.one_lt_dist_of_ne_of_not_adj huv hadj)]; simp [hadj]

/-- In a finite connected simple graph of diameter at most `2`, every vertex `v` has transmission
`2 * |V| - 2 - G.degree v`. -/
theorem Connected.transmission_eq_of_diam_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) (v : V) :
    (G.transmission v : ℝ) = 2 * (Fintype.card V : ℝ) - 2 - (G.degree v : ℝ) := by
  classical
  have hrow : (G.transmission v : ℝ) = ∑ u : V, G.distanceMatrix ℝ v u := by simp [transmission_def]
  have h1 : ∑ x : V, (1 : Matrix V V ℝ) v x = 1 := by simp [Matrix.one_apply]
  have hc : ∑ _x : V, (1 : ℝ) = Fintype.card V := by simp
  rw [hrow, hG.distanceMatrix_eq_of_diam_le_two hdiam]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, adjMatrix_apply,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← G.degree_eq_sum_if_adj, hc, h1]; ring
end DistanceAndTransmission

private lemma mulVec_ones_matrix {V : Type*} [Fintype V] (x : V → ℝ) :
    Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ x = (∑ u : V, x u) • (1 : V → ℝ) := by
  ext v; simp [Matrix.mulVec, dotProduct]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_lapMatrix_mulVec_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : dotProduct x (G.lapMatrix ℝ *ᵥ x) ≤ (Fintype.card V : ℝ) * dotProduct x x := by
  have hquad := G.lapMatrix_toLinearMap₂' ℝ x; rw [Matrix.toLinearMap₂'_apply'] at hquad
  have hle_all : (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
      ∑ i : V, ∑ j : V, (x i - x j) ^ 2 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
      split_ifs; exacts [le_rfl, sq_nonneg _]
  let S : ℝ := ∑ j : V, x j
  have hident : (∑ i : V, ∑ j : V, (x i - x j) ^ 2) =
      2 * ((Fintype.card V : ℝ) * dotProduct x x - S ^ 2) := by
    have h1 : ∀ i : V, ∑ j : V, (x i - x j) ^ 2 =
        (Fintype.card V : ℝ) * x i ^ 2 - (2 * S) * x i + ∑ j : V, x j ^ 2 := fun i ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ show (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2 by
          ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]; dsimp only [S]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (∑ i : V, x i ^ 2) = dotProduct x x from Finset.sum_congr rfl fun _ _ ↦ sq _]
    dsimp only [S]; ring
  linarith [sq_nonneg S]

/-- Every real Laplacian eigenvalue `(G.isHermitian_lapMatrix ℝ).eigenvalues₀ i` is `≤ |V|`. -/
theorem eigenvalues₀_lapMatrix_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i ≤ Fintype.card V := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis
  have heq := (G.isHermitian_lapMatrix ℝ).eigenvalues_eq j
  simp only [RCLike.re_to_real, star_trivial] at heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    rw [← show inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
      real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  rw [← (G.isHermitian_lapMatrix ℝ).eigenvalues_apply_equivOfCardEq i, heq]
  exact (G.dotProduct_lapMatrix_mulVec_le_card_mul _).trans_eq (by rw [hnorm, mul_one])

private lemma le_card_of_mem_lapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : μ ∈ G.lapSpectrum) : μ ≤ Fintype.card V := by
  rw [G.lapSpectrum_eq_map_lapEigenvalues, G.lapEigenvalues_def] at hμ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hμ; exact G.eigenvalues₀_lapMatrix_le_card i

/-- For a finite connected simple graph `G` with `G.diam ≤ 2`, `D^L(G) = 2n • I - L(G) - 2 • J`. -/
theorem Connected.distLapMatrix_eq_of_diam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdiam : G.diam ≤ 2) : G.distLapMatrix ℝ =
      (2 * (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ -
        (2 : ℝ) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
  rw [distLapMatrix_def, hG.distanceMatrix_eq_of_diam_le_two hdiam]; ext u v; by_cases huv : u = v
  · subst huv; simp only [Matrix.sub_apply, transmissionMatrix_apply_eq,
      hG.transmission_eq_of_diam_le_two hdiam u, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply_eq, smul_eq_mul, lapMatrix, degMatrix, Matrix.diagonal_apply_eq,
      adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte]; ring
  · simp only [Matrix.sub_apply, transmissionMatrix_apply_ne G ℝ huv, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply_ne huv, smul_eq_mul, lapMatrix, degMatrix,
      Matrix.diagonal_apply_ne _ huv, adjMatrix_apply]; ring

/-- The kernel of `G.lapMatrix ℝ` on a connected finite graph is `Submodule.span ℝ {1}`. -/
theorem Connected.lapEigenspace_zero_eq_span_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : G.lapEigenspace 0 = Submodule.span ℝ {(1 : V → ℝ)} := by
  obtain ⟨v₀⟩ := hG.nonempty; ext x
  rw [mem_lapEigenspace_iff, zero_smul, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable,
    Submodule.mem_span_singleton]
  exact ⟨fun hx ↦ ⟨x v₀, funext fun v ↦ by simpa using (hx v v₀ (hG v v₀)).symm⟩,
    fun ⟨_, hc⟩ _ _ _ ↦ by subst hc; rfl⟩

private lemma sum_lapMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ v : V, (G.lapMatrix ℝ *ᵥ x) v = 0 := by
  rw [show (∑ v : V, (G.lapMatrix ℝ *ᵥ x) v) = dotProduct (1 : V → ℝ) (G.lapMatrix ℝ *ᵥ x) by
      simp [dotProduct], Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]

private lemma sum_distLapMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    ∑ v : V, (G.distLapMatrix ℝ *ᵥ x) v = 0 := by
  have hone : G.distLapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := by ext v; simp [distLapMatrix_mulVec_apply]
  rw [show (∑ v : V, (G.distLapMatrix ℝ *ᵥ x) v) =
      dotProduct (1 : V → ℝ) (G.distLapMatrix ℝ *ᵥ x) by simp [dotProduct],
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_distLapMatrix ℝ).eq,
    hone, zero_dotProduct]

/-- For connected `G` with `G.diam ≤ 2`, `G.distLapEigenspace 0 = Submodule.span ℝ {1}`. -/
theorem Connected.distLapEigenspace_zero_eq_span_one {G : SimpleGraph V}
    (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    G.distLapEigenspace 0 = Submodule.span ℝ {(1 : V → ℝ)} := by
  classical
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hDL_one : G.distLapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := by ext v; simp [distLapMatrix_mulVec_apply]
  ext x; rw [mem_distLapEigenspace_iff, zero_smul, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; rw [Matrix.mulVec_smul, hDL_one, smul_zero]⟩
  let c : ℝ := (∑ u : V, x u) / (Fintype.card V : ℝ); let y : V → ℝ := x - c • (1 : V → ℝ)
  have hy_sum : ∑ u : V, y u = 0 := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hDL_y : G.distLapMatrix ℝ *ᵥ y = 0 := by
    rw [show y = x - c • (1 : V → ℝ) from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, hx,
      hDL_one, smul_zero, sub_self]
  rw [hG.distLapMatrix_eq_of_diam_le_two hdiam, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_ones_matrix, hy_sum,
    zero_smul, smul_zero, sub_zero, sub_eq_zero] at hDL_y
  have hdot_eq : dotProduct y (G.lapMatrix ℝ *ᵥ y) = (2 * (Fintype.card V : ℝ)) * dotProduct y y :=
    by rw [← hDL_y, dotProduct_smul, smul_eq_mul]
  have hyy_le : dotProduct y y ≤ 0 := by nlinarith [G.dotProduct_lapMatrix_mulVec_le_card_mul y]
  exact ⟨c, (sub_eq_zero.mp <| funext fun v ↦ mul_self_eq_zero.mp <| le_antisymm
    ((Finset.single_le_sum (f := fun u ↦ y u * y u) (fun u _ ↦ mul_self_nonneg (y u))
      (Finset.mem_univ v)).trans hyy_le) (mul_self_nonneg (y v))).symm⟩

/-- For connected `G` with `G.diam ≤ 2`, `G.lapEigenspace 0 = G.distLapEigenspace 0`. -/
theorem Connected.lapEigenspace_zero_eq_distLapEigenspace_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    G.lapEigenspace 0 = G.distLapEigenspace 0 := by
  rw [hG.lapEigenspace_zero_eq_span_one, hG.distLapEigenspace_zero_eq_span_one hdiam]

/-- For `μ ≠ 0` and `G.diam ≤ 2`, `G.lapEigenspace μ ≤ G.distLapEigenspace (2 * |V| - μ)`. -/
theorem Connected.lapEigenspace_le_distLapEigenspace_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) {μ : ℝ} (hμ : μ ≠ 0) :
    G.lapEigenspace μ ≤ G.distLapEigenspace (2 * (Fintype.card V : ℝ) - μ) := by
  intro x hx; rw [mem_lapEigenspace_iff] at hx
  rw [mem_distLapEigenspace_iff, hG.distLapMatrix_eq_of_diam_le_two hdiam]
  have h0 := G.sum_lapMatrix_mulVec x; rw [hx] at h0
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h0
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx,
    Matrix.smul_mulVec, mulVec_ones_matrix, (mul_eq_zero.mp h0).resolve_left hμ, zero_smul,
    smul_zero, sub_zero, sub_smul]

/-- **Aouchiche–Hansen eigenspace correspondence**: for connected `G` with `G.diam ≤ 2` and
`μ ∉ {0, 2 * |V|}`, `G.lapEigenspace μ = G.distLapEigenspace (2 * |V| - μ)`. -/
theorem Connected.lapEigenspace_eq_distLapEigenspace_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) {μ : ℝ} (hμ : μ ≠ 0)
    (hμ2 : μ ≠ 2 * (Fintype.card V : ℝ)) :
    G.lapEigenspace μ = G.distLapEigenspace (2 * (Fintype.card V : ℝ) - μ) := by
  refine le_antisymm (hG.lapEigenspace_le_distLapEigenspace_of_diam_le_two hdiam hμ) fun x hx ↦ ?_
  rw [mem_distLapEigenspace_iff] at hx; rw [mem_lapEigenspace_iff]
  have h0 := G.sum_distLapMatrix_mulVec x; rw [hx] at h0
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h0
  have hsum : ∑ v : V, x v = 0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hμ2.symm)
  ext v; have hv := congrFun (congrArg (· *ᵥ x) (hG.distLapMatrix_eq_of_diam_le_two hdiam)) v
  rw [hx, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, mulVec_ones_matrix, hsum, zero_smul, smul_zero, sub_zero] at hv
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hv ⊢; linarith

/-- For every nonzero `μ ∈ G.lapSpectrum`, `G.lapEigenspace μ = G.distLapEigenspace (2n - μ)`. -/
theorem Connected.lapEigenspace_eq_distLapEigenspace_of_mem_lapSpectrum_of_diam_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) {μ : ℝ}
    (hmem : μ ∈ G.lapSpectrum) (hμ : μ ≠ 0) :
    G.lapEigenspace μ = G.distLapEigenspace (2 * (Fintype.card V : ℝ) - μ) := by
  have : Nonempty V := hG.nonempty
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact hG.lapEigenspace_eq_distLapEigenspace_of_diam_le_two hdiam hμ
    (by linarith [G.le_card_of_mem_lapSpectrum hmem])

private lemma Connected.eigenvalues₀_lapMatrix_pos_of_lt' {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    0 < (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  have hcc : Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_connectedComponent_eq_one_iff.mpr hG
  rw [← congrFun G.lapEigenvalues_def i, G.lapEigenvalues_pos_iff]; omega

/-- Indexed Aouchiche–Hansen eigenspace correspondence for `i.1 + 1 < |V|`. -/
theorem Connected.lapEigenspace_eigenvalues₀_eq_distLapEigenspace_of_diam_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2)
    {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    G.lapEigenspace ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) =
      G.distLapEigenspace
        (2 * (Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) := by
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  exact hG.lapEigenspace_eq_distLapEigenspace_of_diam_le_two hdiam
    (hG.eigenvalues₀_lapMatrix_pos_of_lt' hi).ne' (by linarith [G.eigenvalues₀_lapMatrix_le_card i])

private lemma Connected.charpoly_distLapMatrix_eq_X_mul_prod {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (G.distLapMatrix ℝ).charpoly = Polynomial.X * ∏ i : Fin (Fintype.card V - 1),
      (Polynomial.X - Polynomial.C (2 * (Fintype.card V : ℝ) -
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨i.val, by omega⟩)) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  let hL := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have hi₀ : hL.eigenvalues₀ i₀ = 0 := by
    rw [← congrFun G.lapEigenvalues_def i₀]
    exact G.lapEigenvalues_eq_zero_of_add_one_eq (by dsimp [i₀]; omega)
  let d : Fin (Fintype.card V) → ℝ := fun i ↦
    if i = i₀ then 0 else 2 * (Fintype.card V : ℝ) - hL.eigenvalues₀ i
  have heig : ∀ j : V, G.distLapMatrix ℝ *ᵥ ⇑(hL.eigenvectorBasis j) =
      d (e.symm j) • ⇑(hL.eigenvectorBasis j) := fun j ↦ by
    have hLj : G.lapMatrix ℝ *ᵥ ⇑(hL.eigenvectorBasis j) =
        hL.eigenvalues₀ (e.symm j) • ⇑(hL.eigenvectorBasis j) := hL.mulVec_eigenvectorBasis j
    by_cases hj : e.symm j = i₀
    · simp only [d, hj, ↓reduceIte, zero_smul]
      have h0 : ⇑(hL.eigenvectorBasis j) ∈ G.lapEigenspace 0 := by
        rw [mem_lapEigenspace_iff, zero_smul]
        simpa [hj, hi₀] using hLj
      rwa [hG.lapEigenspace_zero_eq_distLapEigenspace_zero hdiam, mem_distLapEigenspace_iff,
        zero_smul] at h0
    · simp only [d, hj, ↓reduceIte]
      have hlt : (e.symm j).val + 1 < Fintype.card V := by
        have := (e.symm j).isLt; have : (e.symm j).val ≠ Fintype.card V - 1 :=
            fun h ↦ hj (Fin.ext h)
        omega
      exact (mem_distLapEigenspace_iff _ _ _).mp
        (hG.lapEigenspace_le_distLapEigenspace_of_diam_le_two hdiam
          (hG.eigenvalues₀_lapMatrix_pos_of_lt' hlt).ne' ((mem_lapEigenspace_iff _ _ _).mpr hLj))
  have hconj : Unitary.conjStarAlgAut ℝ _ (star hL.eigenvectorUnitary) (G.distLapMatrix ℝ) =
      Matrix.diagonal (d ∘ e.symm) := by
    ext i j
    have hcol : (Unitary.conjStarAlgAut ℝ _ (star hL.eigenvectorUnitary) (G.distLapMatrix ℝ)) *ᵥ
        Pi.single j 1 = Matrix.diagonal (d ∘ e.symm) *ᵥ Pi.single j 1 := by
      rw [Unitary.conjStarAlgAut_star_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hL.eigenvectorUnitary_mulVec j, heig j, Matrix.mulVec_smul,
        hL.star_eigenvectorUnitary_mulVec j, Matrix.diagonal_mulVec_single, Function.comp_apply,
        mul_one]
      ext k; simp [Pi.single_apply]
    have hi := congrFun hcol i; rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hi
  have hDL : G.distLapMatrix ℝ =
      Unitary.conjStarAlgAut ℝ _ hL.eigenvectorUnitary (Matrix.diagonal (d ∘ e.symm)) := by
    rw [← hconj, ← Unitary.conjStarAlgAut_mul_apply]; simp
  have hcp : (G.distLapMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (d i)) := by
    conv_lhs => rw [hDL, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal, Function.comp_apply]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcp, ← (finCongr hcard).prod_comp, Fin.prod_univ_castSucc,
    show (finCongr hcard) (Fin.last (Fintype.card V - 1)) = i₀ from Fin.ext rfl]
  simp only [d, ↓reduceIte, map_zero, sub_zero]; rw [mul_comm]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne : (finCongr hcard) i.castSucc ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h; simp [finCongr, i₀] at hv; omega
  simp only [hne, ↓reduceIte]; rfl

/-- **Aouchiche–Hansen distance Laplacian spectrum multiset formula**: for a connected finite
simple graph `G` with `G.diam ≤ 2`,
`G.distLapSpectrum = {0} + (G.lapSpectrum.erase 0).map (fun μ ↦ 2 * |V| - μ)`. -/
theorem Connected.distLapSpectrum_eq_of_diam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    G.distLapSpectrum =
      {0} + (G.lapSpectrum.erase 0).map (fun μ ↦ 2 * (Fintype.card V : ℝ) - μ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  have hroots : ∀ f : Fin (Fintype.card V - 1) → ℝ,
      (Polynomial.X * ∏ i, (Polynomial.X - Polynomial.C (f i))).roots =
        {0} + Finset.univ.val.map f := fun f ↦ by
    have hne : (∏ i, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hne), Polynomial.roots_X,
      Polynomial.roots_prod _ _ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hcpL : (G.lapMatrix ℝ).charpoly = Polynomial.X * ∏ i : Fin (Fintype.card V - 1),
      (Polynomial.X -
        Polynomial.C ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨i.val, by omega⟩)) := by
    rw [(G.isHermitian_lapMatrix ℝ).charpoly_eq_prod_eigenvalues₀]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← (finCongr hcard).prod_comp, Fin.prod_univ_castSucc,
      show (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ((finCongr hcard) (Fin.last _)) = 0 by
        rw [← congrFun G.lapEigenvalues_def]
        exact G.lapEigenvalues_eq_zero_of_add_one_eq (by simp [finCongr]; omega),
      map_zero, sub_zero, mul_comm]; rfl
  have her : G.lapSpectrum.erase 0 = Finset.univ.val.map (fun i : Fin (Fintype.card V - 1) ↦
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨i.val, by omega⟩) := by
    rw [lapSpectrum_eq_roots_charpoly, hcpL, hroots, Multiset.singleton_add,
      Multiset.erase_cons_head]
  rw [distLapSpectrum_def, hG.charpoly_distLapMatrix_eq_X_mul_prod hdiam, hroots, her,
    Multiset.map_map]; rfl

private lemma eq_of_antitone_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f)
    (hg : Antitone g) (hmult : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have hcoe : ∀ h : Fin n → ℝ, (List.ofFn h : Multiset ℝ) = Multiset.map h Finset.univ.val :=
    fun h ↦ by rw [List.ofFn_eq_map]; rfl
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, hcoe, hcoe, hmult]
  have hlist := hperm.eq_of_pairwise' (r := fun a b : ℝ ↦ b ≤ a)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le)
  funext i; simpa [List.getElem?_ofFn, i.isLt] using congrArg (fun l : List ℝ ↦ l[i.val]?) hlist

private lemma Connected.eigenvalues₀_distLapMatrix_eq_ite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdiam : G.diam ≤ 2) (k : Fin (Fintype.card V)) :
    (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ k = if hk : k.val + 1 < Fintype.card V then
      2 * (Fintype.card V : ℝ) -
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2 - k.val, by omega⟩ else 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  let μ : Fin (Fintype.card V) → ℝ := fun i ↦ if hi : i.val + 1 < Fintype.card V then
    2 * (Fintype.card V : ℝ) -
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2 - i.val, by omega⟩ else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]; by_cases hj : j.val + 1 < Fintype.card V
    · simp only [show i.val + 1 < Fintype.card V by omega, hj, ↓reduceDIte]
      exact sub_le_sub_left ((G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone
        (Fin.le_def.mpr (by dsimp; omega))) _
    · simp only [hj, ↓reduceDIte]; by_cases hi : i.val + 1 < Fintype.card V
      · simp only [hi, ↓reduceDIte]
        have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hpos
        linarith [G.eigenvalues₀_lapMatrix_le_card ⟨Fintype.card V - 2 - i.val, by omega⟩]
      · simp [hi]
  have hcp_μ : (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ i))) =
      (G.distLapMatrix ℝ).charpoly := by
    have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
    rw [← (finCongr hcard).prod_comp, Fin.prod_univ_castSucc,
      show μ ((finCongr hcard) (Fin.last (Fintype.card V - 1))) = 0 by
        dsimp only [μ]
        simp [finCongr, show ¬ ((Fintype.card V - 1) + 1 < Fintype.card V) by omega],
      map_zero, sub_zero, mul_comm, hG.charpoly_distLapMatrix_eq_X_mul_prod hdiam]
    congr 1; refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    dsimp only [μ, Fin.revPerm_apply]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc,
      show i.val + 1 < Fintype.card V by omega, ↓reduceDIte]
    congr 4; exact Fin.ext (by have := i.isLt; simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  have hmult : Multiset.map (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ Finset.univ.val =
      Multiset.map μ Finset.univ.val := by
    rw [← G.distLapSpectrum_eq_map_univ_eigenvalues₀, distLapSpectrum_def, ← hcp_μ,
      Polynomial.roots_prod _ _
        (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  exact congrFun (eq_of_antitone_of_multiset_map_eq
    (G.isHermitian_distLapMatrix ℝ).eigenvalues₀_antitone hμ_anti hmult) k

/-- On a connected finite simple graph `G` with `G.diam ≤ 2`, the smallest sorted distance
Laplacian eigenvalue `eigenvalues₀ ⟨|V| - 1, _⟩` equals `0`. -/
theorem Connected.eigenvalues₀_distLapMatrix_last_of_diam_le_two {G : SimpleGraph V}
    (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (G.isHermitian_distLapMatrix ℝ).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) Nat.zero_lt_one⟩ =
      0 := by
  classical
  have := Fintype.card_pos_iff.mpr hG.nonempty
  rw [hG.eigenvalues₀_distLapMatrix_eq_ite hdiam]
  simp [show ¬ (Fintype.card V - 1 + 1 < Fintype.card V) by omega]

/-- **Aouchiche–Hansen ordered eigenvalue formula**: on a connected finite simple graph `G` with
`G.diam ≤ 2` and `i.1 + 1 < |V|`, `∂_i^L = 2 * |V| - λ_{|V| - 2 - i}^L`. -/
theorem Connected.eigenvalues₀_distLapMatrix_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2)
    {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i = 2 * (Fintype.card V : ℝ) -
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2 - i.val, by omega⟩ := by
  rw [hG.eigenvalues₀_distLapMatrix_eq_ite hdiam]; simp [hi]

/-- On a connected finite simple graph `G` with `G.diam ≤ 2`, every sorted distance Laplacian
eigenvalue of index `i.1 + 1 < |V|` is strictly positive. -/
theorem Connected.eigenvalues₀_distLapMatrix_pos_of_diam_le_two {G : SimpleGraph V}
    (hG : G.Connected) (hdiam : G.diam ≤ 2) {i : Fin (Fintype.card V)}
    (hi : i.val + 1 < Fintype.card V) : 0 < (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i := by
  classical
  rw [hG.eigenvalues₀_distLapMatrix_of_diam_le_two hdiam hi]
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  linarith [G.eigenvalues₀_lapMatrix_le_card ⟨Fintype.card V - 2 - i.val, by omega⟩]

/-- **Aouchiche–Hansen spectral integrality equivalence**: a connected finite simple graph `G` of
diameter at most `2` is distance Laplacian integral if and only if it is Laplacian integral. -/
theorem Connected.isDistLapIntegral_iff_isLaplacianIntegral_of_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    G.IsDistLapIntegral ↔ G.IsLaplacianIntegral := by
  rw [isDistLapIntegral_iff_forall_mem_distLapSpectrum,
    isLaplacianIntegral_iff_forall_mem_lapSpectrum, hG.distLapSpectrum_eq_of_diam_le_two hdiam]
  refine ⟨fun h μ hμ ↦ ?_, fun h ν hν ↦ ?_⟩
  · by_cases hμ0 : μ = 0
    · exact ⟨0, by simp [hμ0]⟩
    · obtain ⟨k, hk⟩ := h (2 * (Fintype.card V : ℝ) - μ) (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_map.mpr ⟨μ, (Multiset.mem_erase_of_ne hμ0).mpr hμ, rfl⟩)))
      exact ⟨2 * (Fintype.card V : ℤ) - k, by push_cast; linarith⟩
  · rcases Multiset.mem_add.mp hν with h0 | hmap
    · exact ⟨0, by simp [Multiset.mem_singleton.mp h0]⟩
    · obtain ⟨μ, hμ_er, rfl⟩ := Multiset.mem_map.mp hmap
      obtain ⟨k, rfl⟩ := h μ (Multiset.mem_of_mem_erase hμ_er)
      exact ⟨2 * (Fintype.card V : ℤ) - k, by push_cast; ring⟩

end DiameterTwo

/-! ### 3. Concrete Evaluations on `pathGraph 3` and Diameter-Three Sharpness on `pathGraph 4` -/

section PathGraphWitnesses

/-- The path graph `pathGraph 3` (`P₃`) has diameter `2`. -/
theorem diam_pathGraph_three : (pathGraph 3).diam = 2 := by rw [diam_pathGraph]

/-- The characteristic polynomial of `(pathGraph 3).lapMatrix ℝ` factors as
`X * (X - 1) * (X - 3)`. -/
theorem charpoly_lapMatrix_pathGraph_three :
    ((pathGraph 3).lapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    (pathGraph 3).loopless.irrefl, (by decide : (pathGraph 3).degree 0 = 1),
    (by decide : (pathGraph 3).degree 1 = 2), (by decide : (pathGraph 3).degree 2 = 1),
    (by decide : (pathGraph 3).Adj 0 1), (by decide : (pathGraph 3).Adj 1 0),
    (by decide : (pathGraph 3).Adj 1 2), (by decide : (pathGraph 3).Adj 2 1),
    (by decide : ¬ (pathGraph 3).Adj 0 2), (by decide : ¬ (pathGraph 3).Adj 2 0), ↓reduceIte,
    (by decide : ¬ ((0 : Fin 3) = 1)), (by decide : ¬ ((0 : Fin 3) = 2)),
    (by decide : ¬ ((1 : Fin 3) = 0)), (by decide : ¬ ((1 : Fin 3) = 2)),
    (by decide : ¬ ((2 : Fin 3) = 0)), (by decide : ¬ ((2 : Fin 3) = 1)),
    Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, map_one, map_ofNat, map_neg, map_zero]; ring

/-- The combinatorial Laplacian spectrum multiset of `pathGraph 3` is `{3, 1, 0}`. -/
theorem lapSpectrum_pathGraph_three : (pathGraph 3).lapSpectrum = {3, 1, 0} := by
  have h12 : Polynomial.X * (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  rw [lapSpectrum_eq_roots_charpoly, charpoly_lapMatrix_pathGraph_three,
    Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero 3)),
    Polynomial.roots_mul h12, Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  change ({0} : Multiset ℝ) + {1} + {3} = (3 : ℝ) ::ₘ (1 : ℝ) ::ₘ {0}
  simp only [← Multiset.singleton_add]; abel

/-- The distance Laplacian spectrum multiset of `pathGraph 3` is `{5, 3, 0}`. -/
theorem distLapSpectrum_pathGraph_three : (pathGraph 3).distLapSpectrum = {5, 3, 0} := by
  rw [(connected_pathGraph_add_one 2).distLapSpectrum_eq_of_diam_le_two diam_pathGraph_three.le,
    lapSpectrum_pathGraph_three, show ({3, 1, 0} : Multiset ℝ).erase 0 = {3, 1} by
      rw [show ({3, 1, 0} : Multiset ℝ) = (0 : ℝ) ::ₘ {3, 1} by
        change (3 : ℝ) ::ₘ (1 : ℝ) ::ₘ {0} = (0 : ℝ) ::ₘ (3 : ℝ) ::ₘ {1}
        simp only [← Multiset.singleton_add]; abel, Multiset.erase_cons_head]]
  change ({0} : Multiset ℝ) + Multiset.map (fun μ : ℝ ↦ 2 * (Fintype.card (Fin 3) : ℝ) - μ)
    ((3 : ℝ) ::ₘ {1}) = (5 : ℝ) ::ₘ (3 : ℝ) ::ₘ {0}
  rw [Multiset.map_cons, Multiset.map_singleton]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ← Multiset.singleton_add]
  rw [show (2 : ℝ) * 3 - 3 = 3 by norm_num, show (2 : ℝ) * 3 - 1 = 5 by norm_num]; abel

/-- The path graph `pathGraph 3` is Laplacian integral. -/
theorem isLaplacianIntegral_pathGraph_three : (pathGraph 3).IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_forall_mem_lapSpectrum, lapSpectrum_pathGraph_three]
  intro μ hμ; rcases Multiset.mem_cons.mp hμ with rfl | hμ
  · exact ⟨3, by norm_num⟩
  · rcases Multiset.mem_cons.mp hμ with rfl | hμ
    · exact ⟨1, by norm_num⟩
    · rw [Multiset.mem_singleton.mp hμ]; exact ⟨0, by norm_num⟩

/-- The path graph `pathGraph 3` is distance Laplacian integral. -/
theorem isDistLapIntegral_pathGraph_three : (pathGraph 3).IsDistLapIntegral :=
  ((connected_pathGraph_add_one 2).isDistLapIntegral_iff_isLaplacianIntegral_of_diam_le_two
    diam_pathGraph_three.le).mpr isLaplacianIntegral_pathGraph_three

/-- Order-reversal witness on `pathGraph 3`: `lapEigenspace 3 ≠ distLapEigenspace 5`. -/
theorem lapEigenspace_three_ne_distLapEigenspace_five_pathGraph_three :
    (pathGraph 3).lapEigenspace 3 ≠ (pathGraph 3).distLapEigenspace 5 := by
  intro heq; let x : Fin 3 → ℝ := ![1, -2, 1]
  have hxL : x ∈ (pathGraph 3).lapEigenspace 3 := by
    rw [mem_lapEigenspace_iff]; ext i; rw [lapMatrix_mulVec_apply']; fin_cases i
    · change ∑ u ∈ (pathGraph 3).neighborFinset 0, (x 0 - x u) = (3 • x) 0
      rw [show (pathGraph 3).neighborFinset 0 = {1} by decide]; simp [x]; norm_num
    · change ∑ u ∈ (pathGraph 3).neighborFinset 1, (x 1 - x u) = (3 • x) 1
      rw [show (pathGraph 3).neighborFinset 1 = {0, 2} by decide, Finset.sum_pair (by decide)]
      simp [x]; norm_num
    · change ∑ u ∈ (pathGraph 3).neighborFinset 2, (x 2 - x u) = (3 • x) 2
      rw [show (pathGraph 3).neighborFinset 2 = {1} by decide]; simp [x]; norm_num
  have h0 := congrFun ((mem_distLapEigenspace_iff _ _ _).mp (heq ▸ hxL)) 0
  rw [distLapMatrix_mulVec_apply, Fin.sum_univ_three] at h0
  simp only [dist_pathGraph, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul] at h0; norm_num at h0

/-- Boundary witness at `μ = 6` on `pathGraph 3`: `lapEigenspace 6 ≠ distLapEigenspace 0`. -/
theorem lapEigenspace_six_ne_distLapEigenspace_zero_pathGraph_three :
    (pathGraph 3).lapEigenspace 6 ≠ (pathGraph 3).distLapEigenspace 0 := by
  intro heq
  have h1 : (1 : Fin 3 → ℝ) ∈ (pathGraph 3).lapEigenspace 6 := heq.symm ▸ by
    rw [mem_distLapEigenspace_iff, zero_smul]; ext v; simp [distLapMatrix_mulVec_apply]
  rw [mem_lapEigenspace_iff, (pathGraph 3).lapMatrix_mulVec_one_eq_zero ℝ] at h1
  have h0 := congrFun h1 0; norm_num at h0

/-- On `pathGraph 4` (`diam = 3 > 2`), the trace of `distLapMatrix ℝ` equals `20`. -/
theorem trace_distLapMatrix_pathGraph_four : ((pathGraph 4).distLapMatrix ℝ).trace = 20 := by
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, distLapMatrix_apply_self, transmission_def, Fin.sum_univ_four,
    dist_pathGraph]; norm_num

private lemma trace_lapMatrix_pathGraph_four : ((pathGraph 4).lapMatrix ℝ).trace = 6 := by
  rw [Matrix.trace, Finset.sum_congr rfl fun i _ ↦
    show ((pathGraph 4).lapMatrix ℝ).diag i = ((pathGraph 4).degree i : ℝ) by
      simp [lapMatrix, degMatrix, adjMatrix_apply]]
  exact_mod_cast (by decide : (∑ i : Fin 4, (pathGraph 4).degree i) = 6)

private lemma sum_roots_charpoly_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : A.charpoly.roots.sum = A.trace := by
  rw [hA.roots_charpoly_eq_eigenvalues, ← Finset.sum_eq_multiset_sum]
  simpa [RCLike.ofReal_real_eq_id] using hA.trace_eq_sum_eigenvalues.symm

/-- Diameter-three sharpness on `pathGraph 4`: `D^L(P₄) ≠ 8I - L(P₄) - 2J`. -/
theorem distLapMatrix_pathGraph_four_ne :
    (pathGraph 4).distLapMatrix ℝ ≠
      (2 * (Fintype.card (Fin 4) : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        (pathGraph 4).lapMatrix ℝ - (2 : ℝ) • Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) := by
  intro heq; have htr := congrArg Matrix.trace heq
  rw [trace_distLapMatrix_pathGraph_four, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Matrix.trace_smul, trace_lapMatrix_pathGraph_four,
    show (Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ))).trace = 4 by
      rw [Matrix.trace, Fin.sum_univ_four]; norm_num] at htr
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at htr; norm_num at htr

/-- Diameter-three sharpness on `pathGraph 4`: the Aouchiche–Hansen spectrum multiset identity
fails on `pathGraph 4` (the LHS sums to `20` while the RHS sums to `18`). -/
theorem distLapSpectrum_pathGraph_four_ne :
    (pathGraph 4).distLapSpectrum ≠
      {0} + ((pathGraph 4).lapSpectrum.erase 0).map
        (fun μ ↦ 2 * (Fintype.card (Fin 4) : ℝ) - μ) := by
  intro heq; have hsum := congrArg Multiset.sum heq
  have hDL_sum : (pathGraph 4).distLapSpectrum.sum = 20 := by
    rw [distLapSpectrum_def,
      sum_roots_charpoly_isHermitian ((pathGraph 4).isHermitian_distLapMatrix ℝ),
      trace_distLapMatrix_pathGraph_four]
  have hL_sum : (pathGraph 4).lapSpectrum.sum = 6 := by
    rw [lapSpectrum_eq_roots_charpoly,
      sum_roots_charpoly_isHermitian ((pathGraph 4).isHermitian_lapMatrix ℝ),
      trace_lapMatrix_pathGraph_four]
  have h0_mem : (0 : ℝ) ∈ (pathGraph 4).lapSpectrum := by
    rw [(pathGraph 4).lapSpectrum_eq_map_lapEigenvalues]
    exact Multiset.mem_map.mpr ⟨⟨3, by decide⟩, Finset.mem_def.mp (Finset.mem_univ _),
      (pathGraph 4).lapEigenvalues_eq_zero_of_add_one_eq (by decide)⟩
  have her_card : ((pathGraph 4).lapSpectrum.erase 0).card = 3 := by
    rw [Multiset.card_erase_of_mem h0_mem, card_lapSpectrum, Fintype.card_fin]; rfl
  have her_sum : ((pathGraph 4).lapSpectrum.erase 0).sum = 6 := by
    have hcsum := congrArg Multiset.sum (Multiset.cons_erase h0_mem)
    rwa [Multiset.sum_cons, zero_add, hL_sum] at hcsum
  have hmap_eq : ∀ s : Multiset ℝ, (s.map (fun μ : ℝ ↦ 8 - μ)).sum = s.card * (8 : ℝ) - s.sum :=
    fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons _ _ ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          Nat.cast_add, Nat.cast_one]; linarith
  simp only [Fintype.card_fin, Nat.cast_ofNat, Multiset.sum_add, Multiset.sum_singleton, zero_add,
    show (2 : ℝ) * 4 = 8 by norm_num] at hsum
  rw [hDL_sum, hmap_eq, her_card, her_sum] at hsum; norm_num at hsum

end PathGraphWitnesses
end SimpleGraph
