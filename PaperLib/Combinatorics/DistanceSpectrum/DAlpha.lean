/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# The Distance $D_\alpha$-Matrix and $D_\alpha$-Spectral Radius

This module develops the generalized distance matrix `SimpleGraph.distAlphaMatrix`
(`D_α(G) = α • Tr(G) + (1 - α) • D(G)` for `α : ℝ`, primarily `α ∈ [0, 1]`) of a finite simple
graph `G`, together with its real spectral radius `SimpleGraph.distAlphaSpectralRadius` (`ρ_α(G)`),
specializations at `α = 0` (`D(G)`, `λ_1(G)`), `α = 1/2` (`(1/2) D^Q(G)`, `μ_1(G) / 2`), and
`α = 1` (`Tr(G)`, `Tr_max(G)`), quadratic-form and Rayleigh bounds for `α ∈ [0, 1]`,
irreducibility and unique strictly positive unit Perron eigenvector
`SimpleGraph.Connected.distAlphaPerronVec` for `0 ≤ α < 1`, and concrete `[Nontrivial]` and
`α = 1` sharpness witnesses.

## Main declarations

- **Matrix & basic API (`SimpleGraph`)**: `distAlphaMatrix`, `distAlphaMatrix_def`,
  `distAlphaMatrix_apply_eq`, `distAlphaMatrix_apply_ne`, `distAlphaMatrix_zero`,
  `distAlphaMatrix_half`, `distAlphaMatrix_one`, `distAlphaMatrix_bot`,
  `isSymm_distAlphaMatrix`, `isHermitian_distAlphaMatrix`, `distAlphaMatrix_nonneg`,
  `Iso.reindex_distAlphaMatrix`, `distAlphaMatrix_mulVec_apply`,
  `dotProduct_distAlphaMatrix_mulVec`, `dotProduct_sub_distAlphaMatrix_mulVec`.
- **Spectral radius & Rayleigh theory (`SimpleGraph`)**: `distAlphaSpectralRadius`,
  `distAlphaSpectralRadius_def`, `distAlphaSpectralRadius_nonneg`,
  `distAlphaSpectralRadius_isEmpty`, `distAlphaSpectralRadius_bot`,
  `distAlphaSpectralRadius_subsingleton`, `distAlphaSpectralRadius_zero`,
  `distAlphaSpectralRadius_half`, `distAlphaSpectralRadius_one`,
  `distAlphaSpectralRadius_eq_maxEigenvalue`, `distAlphaSpectralRadius_dotProduct_mulVec_le`,
  `le_distAlphaSpectralRadius_of_dotProduct_mulVec`,
  `mulVec_eq_distAlphaSpectralRadius_smul_of_dotProduct`,
  `sub_distAlphaSpectralRadius_ge_dotProduct`,
  `distAlphaSpectralRadius_lt_of_dotProduct_sub_pos`,
  `sub_distAlphaMatrix_mulVec_eq_zero_of_spectralRadius_eq`, `Iso.distAlphaSpectralRadius_eq`.
- **Irreducibility & Perron vector (`SimpleGraph`)**:
  `Connected.isIrreducible_distAlphaMatrix`,
  `Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius`,
  `Connected.distAlphaPerronVec`, `Connected.distAlphaPerronVec_pos`,
  `Connected.distAlphaPerronVec_dotProduct_self`, `Connected.distAlphaMatrix_mulVec_perronVec`,
  `Connected.distAlphaSpectralRadius_mul_perronVec`, `Connected.eq_distAlphaPerronVec`,
  `Connected.distAlphaPerronVec_comp_iso`, `Connected.distAlphaPerronVec_comp_aut`.
- **Bounds & concrete witnesses (`SimpleGraph`)**: `distAlphaSpectralRadius_top`,
  `distAlphaSpectralRadius_le_maxTransmission`, `distAlphaSpectralRadius_top_fin_three`,
  `not_distAlphaSpectralRadius_pos_fin_one`,
  `not_forall_pos_eigenvector_distAlphaMatrix_one_pathGraph_three`.

## References

* Iswar Mahato, M. Rajesh Kannan, *A note on the distance and distance signless Laplacian
  spectral radius of complements of trees*, arXiv:2306.05155 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. The $D_\alpha$-Matrix and Quadratic Forms -/

section DistAlphaMatrix

variable {V : Type*} [Fintype V]

/-- The generalized distance matrix `D_α(G) = α • Tr(G) + (1 - α) • D(G)` of a finite simple
graph `G` for parameter `α : ℝ`. -/
noncomputable def distAlphaMatrix [DecidableEq V] (G : SimpleGraph V) (α : ℝ) :
    Matrix V V ℝ :=
  α • G.transmissionMatrix ℝ + (1 - α) • G.distanceMatrix ℝ

theorem distAlphaMatrix_def [DecidableEq V] (G : SimpleGraph V) (α : ℝ) :
    G.distAlphaMatrix α = α • G.transmissionMatrix ℝ + (1 - α) • G.distanceMatrix ℝ := by
  unfold distAlphaMatrix
  rfl

@[simp, grind =] theorem distAlphaMatrix_apply_eq [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (v : V) : G.distAlphaMatrix α v v = α * (G.transmission v : ℝ) := by
  simp [distAlphaMatrix_def]

@[simp, grind =] theorem distAlphaMatrix_apply_ne [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    {u v : V} (h : u ≠ v) :
    G.distAlphaMatrix α u v = (1 - α) * (G.dist u v : ℝ) := by
  simp [distAlphaMatrix_def, h]

/-- At `α = 0`, `G.distAlphaMatrix 0` is the real distance matrix `G.distanceMatrix ℝ`. -/
@[simp] theorem distAlphaMatrix_zero [DecidableEq V] (G : SimpleGraph V) :
    G.distAlphaMatrix 0 = G.distanceMatrix ℝ := by
  simp [distAlphaMatrix_def]

/-- At `α = 1 / 2`, `G.distAlphaMatrix (1 / 2) = (1 / 2 : ℝ) • G.distSignlessLapMatrix ℝ`. -/
theorem distAlphaMatrix_half [DecidableEq V] (G : SimpleGraph V) :
    G.distAlphaMatrix (1 / 2) = (1 / 2 : ℝ) • G.distSignlessLapMatrix ℝ := by
  rw [distAlphaMatrix_def, distSignlessLapMatrix_def, smul_add]
  norm_num

/-- At `α = 1`, `G.distAlphaMatrix 1` is the transmission diagonal matrix
`G.transmissionMatrix ℝ`. -/
@[simp] theorem distAlphaMatrix_one [DecidableEq V] (G : SimpleGraph V) :
    G.distAlphaMatrix 1 = G.transmissionMatrix ℝ := by
  simp [distAlphaMatrix_def]

@[simp] theorem distAlphaMatrix_bot [DecidableEq V] (α : ℝ) :
    (⊥ : SimpleGraph V).distAlphaMatrix α = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

/-- For every `α : ℝ`, `G.distAlphaMatrix α` is symmetric. -/
theorem isSymm_distAlphaMatrix [DecidableEq V] (G : SimpleGraph V) (α : ℝ) :
    (G.distAlphaMatrix α).IsSymm :=
  (Matrix.IsSymm.smul (G.isSymm_transmissionMatrix ℝ) α).add
    (Matrix.IsSymm.smul (G.isSymm_distanceMatrix ℝ) (1 - α))

/-- For every `α : ℝ`, `G.distAlphaMatrix α` is Hermitian. -/
theorem isHermitian_distAlphaMatrix [DecidableEq V] (G : SimpleGraph V) (α : ℝ) :
    (G.distAlphaMatrix α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_distAlphaMatrix α)

/-- For `α ∈ [0, 1]`, every entry of `G.distAlphaMatrix α` is nonnegative. -/
theorem distAlphaMatrix_nonneg [DecidableEq V] (G : SimpleGraph V) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : V) :
    0 ≤ G.distAlphaMatrix α u v := by
  by_cases h : u = v
  · subst h; rw [distAlphaMatrix_apply_eq]; exact mul_nonneg hα0 (Nat.cast_nonneg _)
  · rw [distAlphaMatrix_apply_ne G α h]
    exact mul_nonneg (sub_nonneg.mpr hα1) (Nat.cast_nonneg _)

/-- A graph isomorphism `e : G ≃g H` conjugates `G.distAlphaMatrix α` to `H.distAlphaMatrix α`. -/
theorem Iso.reindex_distAlphaMatrix {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    (G.distAlphaMatrix α).reindex e e = H.distAlphaMatrix α := by
  ext u v
  have hT := congrFun (congrFun (e.reindex_transmissionMatrix ℝ) u) v
  have hD := congrFun (congrFun (e.reindex_distanceMatrix ℝ) u) v
  simp only [distAlphaMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] at hT hD ⊢
  rw [hT, hD]

/-- Coordinate action of `G.distAlphaMatrix α` on a vector `x : V → ℝ`:
`(G.distAlphaMatrix α *ᵥ x) v = ∑ u, d_G(u, v) * (α * x v + (1 - α) * x u)`. -/
theorem distAlphaMatrix_mulVec_apply [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (v : V) (x : V → ℝ) :
    (G.distAlphaMatrix α *ᵥ x) v =
      ∑ u : V, (G.dist u v : ℝ) * (α * x v + (1 - α) * x u) := by
  rw [distAlphaMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    transmissionMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
    transmission_def, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [distanceMatrix_apply, G.dist_comm]
  ring

/-- Symmetric quadratic-form identity for `G.distAlphaMatrix α`:
`2 * (x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x)) = ∑ u, ∑ v, d_G(u, v) * (α * (x u ^ 2 + x v ^ 2) +
2 * (1 - α) * x u * x v)`. -/
theorem two_mul_dotProduct_distAlphaMatrix_mulVec [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (x : V → ℝ) :
    2 * (x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x)) =
      ∑ u : V, ∑ v : V,
        (G.dist u v : ℝ) * (α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v)) := by
  have hdot : x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x) =
      ∑ v : V, ∑ u : V, (G.dist u v : ℝ) * (x v * (α * x v + (1 - α) * x u)) := by
    simp only [dotProduct, distAlphaMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [two_mul, hdot]
  conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.dist_comm (u := v) (v := u)]
  ring

/-- Quadratic-form identity for `G.distAlphaMatrix α`:
`x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x) = (∑ u, ∑ v, d_G(u, v) * (α * (x u ^ 2 + x v ^ 2) +
2 * (1 - α) * (x u * x v))) / 2`. -/
theorem dotProduct_distAlphaMatrix_mulVec [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (x : V → ℝ) :
    x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x) =
      (∑ u : V, ∑ v : V,
        (G.dist u v : ℝ) * (α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v))) / 2 := by
  rw [← two_mul_dotProduct_distAlphaMatrix_mulVec, mul_div_cancel_left₀ _ two_ne_zero]

/-- Difference of real `D_α` quadratic forms for two finite simple graphs `G` and `G'` on `V`:
`x ⬝ᵥ ((D_α(G') - D_α(G)) *ᵥ x) = (∑ u, ∑ v, (d_{G'}(u, v) - d_G(u, v)) *
(α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v))) / 2`. -/
theorem dotProduct_sub_distAlphaMatrix_mulVec [DecidableEq V] (G G' : SimpleGraph V) (α : ℝ)
    (x : V → ℝ) :
    x ⬝ᵥ ((G'.distAlphaMatrix α - G.distAlphaMatrix α) *ᵥ x) =
      (∑ u : V, ∑ v : V, ((G'.dist u v : ℝ) - (G.dist u v : ℝ)) *
        (α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v))) / 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, G'.dotProduct_distAlphaMatrix_mulVec,
    G.dotProduct_distAlphaMatrix_mulVec, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

end DistAlphaMatrix

/-! ### 2. The $D_\alpha$-Spectral Radius and Rayleigh Theory -/

section DistAlphaSpectralRadius

variable {V : Type*} [Fintype V]

private lemma distAlphaMatrix_congr_decEq (G : SimpleGraph V) (α : ℝ) (d₁ d₂ : DecidableEq V) :
    @distAlphaMatrix V _ d₁ G α = @distAlphaMatrix V _ d₂ G α := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂; subst hd; rfl

/-- The *$D_\alpha$-spectral radius* `ρ_α(G)` of a finite simple graph `G`, defined as the real
spectral radius of `G.distAlphaMatrix α`. -/
noncomputable def distAlphaSpectralRadius (G : SimpleGraph V) (α : ℝ) : ℝ := by
  classical exact (G.distAlphaMatrix α).realSpectralRadius

theorem distAlphaSpectralRadius_def [DecidableEq V] (G : SimpleGraph V) (α : ℝ) :
    G.distAlphaSpectralRadius α = (G.distAlphaMatrix α).realSpectralRadius := by
  unfold distAlphaSpectralRadius
  exact congrArg Matrix.realSpectralRadius (distAlphaMatrix_congr_decEq G α _ _)

/-- Nonnegativity of `SimpleGraph.distAlphaSpectralRadius`. -/
theorem distAlphaSpectralRadius_nonneg (G : SimpleGraph V) (α : ℝ) :
    0 ≤ G.distAlphaSpectralRadius α := by
  classical
  rw [distAlphaSpectralRadius_def]
  exact (G.distAlphaMatrix α).realSpectralRadius_nonneg

@[simp] theorem distAlphaSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) (α : ℝ) :
    G.distAlphaSpectralRadius α = 0 := by
  classical
  rw [distAlphaSpectralRadius_def]
  exact (G.distAlphaMatrix α).realSpectralRadius_isEmpty

@[simp] theorem distAlphaSpectralRadius_bot (α : ℝ) :
    (⊥ : SimpleGraph V).distAlphaSpectralRadius α = 0 := by
  classical
  rw [distAlphaSpectralRadius_def, distAlphaMatrix_bot, Matrix.realSpectralRadius_zero]

/-- On any subsingleton vertex type, `G.distAlphaSpectralRadius α` is `0`. -/
theorem distAlphaSpectralRadius_subsingleton [Subsingleton V] (G : SimpleGraph V) (α : ℝ) :
    G.distAlphaSpectralRadius α = 0 := by
  classical
  have hzero : G.distAlphaMatrix α = 0 := by
    ext u v
    rw [Subsingleton.elim v u, distAlphaMatrix_apply_eq,
      G.transmission_eq_zero_of_subsingleton u, Nat.cast_zero, mul_zero, Matrix.zero_apply]
  rw [distAlphaSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- At `α = 0`, `G.distAlphaSpectralRadius 0 = PaperLib.SimpleGraph.distSpectralRadius G`. -/
@[simp] theorem distAlphaSpectralRadius_zero (G : SimpleGraph V) :
    G.distAlphaSpectralRadius 0 = PaperLib.SimpleGraph.distSpectralRadius G := by
  classical
  rw [distAlphaSpectralRadius_def, distAlphaMatrix_zero,
    PaperLib.SimpleGraph.distSpectralRadius_def]

/-- At `α = 1 / 2`, `2 * G.distAlphaSpectralRadius (1 / 2) = G.distSignlessLapSpectralRadius`. -/
theorem two_mul_distAlphaSpectralRadius_half (G : SimpleGraph V) :
    2 * G.distAlphaSpectralRadius (1 / 2) = G.distSignlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distAlphaSpectralRadius_def, distSignlessLapSpectralRadius_def, distAlphaMatrix_half]
    have hsm : ((1 / 2 : ℝ) • G.distSignlessLapMatrix ℝ).IsSymm :=
      Matrix.IsSymm.smul (G.isSymm_distSignlessLapMatrix ℝ) (1 / 2)
    have hnn : ∀ i j, 0 ≤ ((1 / 2 : ℝ) • G.distSignlessLapMatrix ℝ) i j := fun i j ↦
      mul_nonneg (by norm_num) (G.distSignlessLapMatrix_nonneg i j)
    rw [hsm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn,
      (G.isSymm_distSignlessLapMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
        G.distSignlessLapMatrix_nonneg]
    obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_distSignlessLapMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    have h1 :
        hsm.maxEigenvalue ≤ (1 / 2 : ℝ) * (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue := by
      obtain ⟨w, hw1, hweig⟩ := hsm.exists_unit_eigenvector_maxEigenvalue
      have hw_ray : w ⬝ᵥ (((1 / 2 : ℝ) • G.distSignlessLapMatrix ℝ) *ᵥ w) = hsm.maxEigenvalue := by
        rw [hweig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
      have hQ_ray :=
        (G.isSymm_distSignlessLapMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul w
      rw [hw1, mul_one] at hQ_ray
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hw_ray
      linarith
    have h2 :
        (1 / 2 : ℝ) * (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue ≤ hsm.maxEigenvalue := by
      have hray := hsm.dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [Matrix.smul_mulVec, dotProduct_smul, heig, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hv1, mul_one, mul_one] at hray
      exact hray
    linarith

/-- At `α = 1 / 2`, `G.distAlphaSpectralRadius (1 / 2) = G.distSignlessLapSpectralRadius / 2`. -/
theorem distAlphaSpectralRadius_half (G : SimpleGraph V) :
    G.distAlphaSpectralRadius (1 / 2) = G.distSignlessLapSpectralRadius / 2 := by
  linarith [G.two_mul_distAlphaSpectralRadius_half]

/-- At `α = 1`, `G.distAlphaSpectralRadius 1` equals the maximum transmission
`G.maxTransmission`. -/
@[simp] theorem distAlphaSpectralRadius_one (G : SimpleGraph V) :
    G.distAlphaSpectralRadius 1 = (G.maxTransmission : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distAlphaSpectralRadius_isEmpty, maxTransmission_def]; simp
  · rw [distAlphaSpectralRadius_def, distAlphaMatrix_one]
    have hT_symm : (G.transmissionMatrix ℝ).IsSymm := G.isSymm_transmissionMatrix ℝ
    have hT_nn : ∀ u v : V, 0 ≤ G.transmissionMatrix ℝ u v := fun u v ↦ by
      by_cases h : u = v
      · subst h; simp
      · simp [h]
    rw [hT_symm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hT_nn]
    obtain ⟨v₀, hv₀⟩ := G.exists_transmission_eq_maxTransmission
    let e : V → ℝ := fun u ↦ if u = v₀ then 1 else 0
    have he1 : e ⬝ᵥ e = 1 := by simp [dotProduct, e]
    have hge : (G.maxTransmission : ℝ) ≤ hT_symm.maxEigenvalue := by
      have hray := hT_symm.dotProduct_mulVec_le_maxEigenvalue_mul e
      have heT : e ⬝ᵥ (G.transmissionMatrix ℝ *ᵥ e) = (G.maxTransmission : ℝ) := by
        simp [dotProduct, transmissionMatrix_def, Matrix.mulVec_diagonal, e, hv₀]
      rwa [he1, mul_one, heT] at hray
    have hle : hT_symm.maxEigenvalue ≤ (G.maxTransmission : ℝ) := by
      obtain ⟨w, hw1, hweig⟩ := hT_symm.exists_unit_eigenvector_maxEigenvalue
      have hwT : w ⬝ᵥ (G.transmissionMatrix ℝ *ᵥ w) = hT_symm.maxEigenvalue := by
        rw [hweig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
      have hsum_le :
          w ⬝ᵥ (G.transmissionMatrix ℝ *ᵥ w) ≤ (G.maxTransmission : ℝ) * (w ⬝ᵥ w) := by
        simp only [dotProduct, transmissionMatrix_def, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hu : (G.transmission u : ℝ) ≤ G.maxTransmission :=
          Nat.cast_le.mpr (G.transmission_le_maxTransmission u)
        nlinarith [mul_self_nonneg (w u)]
      rw [hwT, hw1, mul_one] at hsum_le
      exact hsum_le
    exact le_antisymm hle hge

/-- For `α ∈ [0, 1]` on a nonempty finite vertex type, `G.distAlphaSpectralRadius α` equals the
largest eigenvalue `maxEigenvalue` of `G.distAlphaMatrix α`. -/
theorem distAlphaSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.distAlphaSpectralRadius α = (G.isSymm_distAlphaMatrix α).maxEigenvalue := by
  rw [distAlphaSpectralRadius_def]
  exact (G.isSymm_distAlphaMatrix α).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (G.distAlphaMatrix_nonneg hα0 hα1)

/-- Rayleigh upper bound for `G.distAlphaSpectralRadius α` when `α ∈ [0, 1]`. -/
theorem distAlphaSpectralRadius_dotProduct_mulVec_le [DecidableEq V] (G : SimpleGraph V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : V → ℝ) :
    c ⬝ᵥ (G.distAlphaMatrix α *ᵥ c) ≤ G.distAlphaSpectralRadius α * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distAlphaSpectralRadius_eq_maxEigenvalue G hα0 hα1]
    exact (G.isSymm_distAlphaMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for `G.distAlphaSpectralRadius α` when `α ∈ [0, 1]`. -/
theorem le_distAlphaSpectralRadius_of_dotProduct_mulVec [DecidableEq V] {G : SimpleGraph V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {c : V → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distAlphaMatrix α *ᵥ c)) :
    r ≤ G.distAlphaSpectralRadius α := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right
    (hrc.trans (G.distAlphaSpectralRadius_dotProduct_mulVec_le hα0 hα1 c)) hc_pos

/-- Rayleigh equality criterion for `G.distAlphaMatrix α` when `α ∈ [0, 1]`. -/
theorem mulVec_eq_distAlphaSpectralRadius_smul_of_dotProduct [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {c : V → ℝ}
    (hc : c ⬝ᵥ (G.distAlphaMatrix α *ᵥ c) = G.distAlphaSpectralRadius α * (c ⬝ᵥ c)) :
    G.distAlphaMatrix α *ᵥ c = G.distAlphaSpectralRadius α • c := by
  rw [distAlphaSpectralRadius_eq_maxEigenvalue G hα0 hα1] at hc ⊢
  exact (G.isSymm_distAlphaMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct hc

/-- Rayleigh difference lower bound for comparing two finite simple graphs `G` and `G'` on `V`:
for any unit eigenvector `x` of `D_α(G)` for `ρ_α(G)` (`α ∈ [0, 1]`),
`x ⬝ᵥ ((D_α(G') - D_α(G)) *ᵥ x) ≤ ρ_α(G') - ρ_α(G)`. -/
theorem sub_distAlphaSpectralRadius_ge_dotProduct [DecidableEq V] {G G' : SimpleGraph V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x) :
    x ⬝ᵥ ((G'.distAlphaMatrix α - G.distAlphaMatrix α) *ᵥ x) ≤
      G'.distAlphaSpectralRadius α - G.distAlphaSpectralRadius α := by
  have hG : x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x) = G.distAlphaSpectralRadius α := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG' : x ⬝ᵥ (G'.distAlphaMatrix α *ᵥ x) ≤ G'.distAlphaSpectralRadius α := by
    simpa only [hx1, mul_one] using G'.distAlphaSpectralRadius_dotProduct_mulVec_le hα0 hα1 x
  rw [Matrix.sub_mulVec, dotProduct_sub, hG]
  linarith

/-- Strict spectral radius increase from a strictly positive Rayleigh difference at a unit
eigenvector `x` of `D_α(G)` (`α ∈ [0, 1]`). -/
theorem distAlphaSpectralRadius_lt_of_dotProduct_sub_pos [DecidableEq V] {G G' : SimpleGraph V}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x)
    (hpos : 0 < x ⬝ᵥ ((G'.distAlphaMatrix α - G.distAlphaMatrix α) *ᵥ x)) :
    G.distAlphaSpectralRadius α < G'.distAlphaSpectralRadius α := by
  linarith [sub_distAlphaSpectralRadius_ge_dotProduct (G' := G') hα0 hα1 hx1 heig]

/-- Rayleigh equality contradiction step: if `x` is a unit eigenvector of `D_α(G)` for `ρ_α(G)`,
the Rayleigh difference is nonnegative, and `ρ_α(G') = ρ_α(G)`, then
`(D_α(G') - D_α(G)) *ᵥ x = 0`. -/
theorem sub_distAlphaMatrix_mulVec_eq_zero_of_spectralRadius_eq [Nonempty V] [DecidableEq V]
    {G G' : SimpleGraph V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x)
    (hdiff : 0 ≤ x ⬝ᵥ ((G'.distAlphaMatrix α - G.distAlphaMatrix α) *ᵥ x))
    (heq : G'.distAlphaSpectralRadius α = G.distAlphaSpectralRadius α) :
    (G'.distAlphaMatrix α - G.distAlphaMatrix α) *ᵥ x = 0 := by
  have hG : x ⬝ᵥ (G.distAlphaMatrix α *ᵥ x) = G.distAlphaSpectralRadius α := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hG'_le : x ⬝ᵥ (G'.distAlphaMatrix α *ᵥ x) ≤ G'.distAlphaSpectralRadius α := by
    simpa only [hx1, mul_one] using G'.distAlphaSpectralRadius_dotProduct_mulVec_le hα0 hα1 x
  rw [Matrix.sub_mulVec, dotProduct_sub, hG] at hdiff
  have hG'_eq : x ⬝ᵥ (G'.distAlphaMatrix α *ᵥ x) = G'.distAlphaSpectralRadius α * (x ⬝ᵥ x) := by
    rw [hx1, mul_one]; linarith
  have heig' := mulVec_eq_distAlphaSpectralRadius_smul_of_dotProduct hα0 hα1 hG'_eq
  rw [Matrix.sub_mulVec, heig', heig, heq, sub_self]

private lemma spectrum_subset_of_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    spectrum ℂ ((G.distAlphaMatrix α).map Complex.ofRealHom) ⊆
      spectrum ℂ ((H.distAlphaMatrix α).map Complex.ofRealHom) := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ ⊢
  obtain ⟨z, hz0, hz⟩ := hμ
  refine ⟨fun w ↦ z (e.symm w), fun h0 ↦ hz0 (funext fun v ↦ ?_), funext fun w ↦ ?_⟩
  · simpa using congrFun h0 (e v)
  · have h1 := congrFun hz (e.symm w)
    have hre := e.reindex_distAlphaMatrix α
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_).symm
    change (G.distAlphaMatrix α (e.symm w) a : ℂ) * z a =
      (H.distAlphaMatrix α w (e a) : ℂ) * z (e.symm (e a))
    rw [e.symm_apply_apply]
    have hge : G.distAlphaMatrix α (e.symm w) a = H.distAlphaMatrix α w (e a) := by
      have h' := congrFun (congrFun hre w) (e a)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h'
      change G.distAlphaMatrix α (e.symm w) (e.symm (e a)) = H.distAlphaMatrix α w (e a) at h'
      rwa [e.symm_apply_apply] at h'
    rw [hge]

private lemma iso_distAlphaSpectralRadius_le {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    G.distAlphaSpectralRadius α ≤ H.distAlphaSpectralRadius α := by
  classical
  rcases isEmpty_or_nonempty V with _hV | _hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distAlphaSpectralRadius_isEmpty, distAlphaSpectralRadius_isEmpty]
  · rw [distAlphaSpectralRadius_def, distAlphaSpectralRadius_def,
      Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def,
      spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    have hsp :
        spectrum ℂ ((G.distAlphaMatrix α).map Complex.ofRealHom) =
          spectrum ℂ ((H.distAlphaMatrix α).map Complex.ofRealHom) :=
      Set.Subset.antisymm (spectrum_subset_of_iso e α) (spectrum_subset_of_iso e.symm α)
    rw [hsp]

private lemma distAlphaSpectralRadius_congr_symm {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    G.distAlphaSpectralRadius α = H.distAlphaSpectralRadius α :=
  le_antisymm (iso_distAlphaSpectralRadius_le e α) (iso_distAlphaSpectralRadius_le e.symm α)

/-- Isomorphic finite simple graphs have equal `D_α`-spectral radii for all `α : ℝ`. -/
theorem Iso.distAlphaSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    G.distAlphaSpectralRadius α = H.distAlphaSpectralRadius α :=
  distAlphaSpectralRadius_congr_symm e α

end DistAlphaSpectralRadius

/-! ### 3. Irreducibility and the $D_\alpha$ Perron Vector for $0 \le \alpha < 1$ -/

section DistAlphaPerron

variable {V : Type*} [Fintype V]

/-- For a connected finite simple graph on a nontrivial vertex type and `0 ≤ α < 1`,
`G.distAlphaMatrix α` is irreducible. -/
theorem Connected.isIrreducible_distAlphaMatrix [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (G.distAlphaMatrix α).IsIrreducible := by
  let q : Quiver V := (G.distAlphaMatrix α).toQuiver
  refine ⟨G.distAlphaMatrix_nonneg hα0 hα1.le, fun i j ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have hik : (0 : ℝ) < G.distAlphaMatrix α i k := by
      rw [distAlphaMatrix_apply_ne G α hki.symm]
      exact mul_pos h1α (Nat.cast_pos.mpr (hG.pos_dist_of_ne hki.symm))
    have hki_pos : (0 : ℝ) < G.distAlphaMatrix α k i := by
      rw [distAlphaMatrix_apply_ne G α hki]
      exact mul_pos h1α (Nat.cast_pos.mpr (hG.pos_dist_of_ne hki))
    let e₁ : @Quiver.Hom V q i k := PLift.up hik
    let e₂ : @Quiver.Hom V q k i := PLift.up hki_pos
    refine ⟨(@Quiver.Hom.toPath V q i k e₁).comp (@Quiver.Hom.toPath V q k i e₂), ?_⟩
    rw [@Quiver.Path.length_comp V q, @Quiver.Path.length_toPath V q,
      @Quiver.Path.length_toPath V q]
    exact Nat.zero_lt_succ 1
  · have hij_pos : (0 : ℝ) < G.distAlphaMatrix α i j := by
      rw [distAlphaMatrix_apply_ne G α hij]
      exact mul_pos h1α (Nat.cast_pos.mpr (hG.pos_dist_of_ne hij))
    let e : @Quiver.Hom V q i j := PLift.up hij_pos
    refine ⟨@Quiver.Hom.toPath V q i j e, ?_⟩
    rw [@Quiver.Path.length_toPath V q]
    exact Nat.zero_lt_one

private lemma realSpectralRadius_eq_perronRoot (A : Matrix V V ℝ) :
    A.realSpectralRadius = Matrix.perronRoot A := by
  rw [Matrix.realSpectralRadius_def, Matrix.perronRoot_def]
  rfl

/-- **Perron–Frobenius existence and uniqueness** for `G.distAlphaMatrix α` (`0 ≤ α < 1`) on a
connected finite simple graph `G`: there is a unique strictly positive unit vector `x : V → ℝ`
satisfying `G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v
      rw [distAlphaMatrix_mulVec_apply, distAlphaSpectralRadius_subsingleton, zero_smul,
        Pi.zero_apply]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [Subsingleton.elim u v, dist_self, Nat.cast_zero, zero_mul]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      have hy0 : y default = 1 := by nlinarith [hy_pos default]
      ext v; rw [Subsingleton.elim v default, hy0]
  · have hirr : (G.distAlphaMatrix α).IsIrreducible :=
      hG.isIrreducible_distAlphaMatrix hα0 hα1
    have hρ : G.distAlphaSpectralRadius α = Matrix.perronRoot (G.distAlphaMatrix α) := by
      rw [distAlphaSpectralRadius_def, realSpectralRadius_eq_perronRoot]
    obtain ⟨v, hv_pos, hv1, hveig⟩ := Matrix.exists_unit_perronVec hirr
    rw [← hρ] at hveig
    refine ⟨v, ⟨hv_pos, hv1, hveig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hyeig⟩
    have hy_eq : y = Matrix.perronVec (G.distAlphaMatrix α) :=
      Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr (fun u ↦ (hy_pos u).le) hy1 hyeig
    have hv_eq : v = Matrix.perronVec (G.distAlphaMatrix α) :=
      Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr (fun u ↦ (hv_pos u).le) hv1 hveig
    exact hy_eq.trans hv_eq.symm

/-- The canonical strictly positive unit Perron eigenvector of `G.distAlphaMatrix α` for
`0 ≤ α < 1` on a connected finite simple graph `G` (returning `0` if `α ∉ [0, 1)`). -/
noncomputable def Connected.distAlphaPerronVec {G : SimpleGraph V} (hG : G.Connected)
    (α : ℝ) : V → ℝ := by
  classical
  exact if h : 0 ≤ α ∧ α < 1 then
    Classical.choose (hG.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius h.1 h.2)
  else 0

private lemma Connected.distAlphaPerronVec_spec_aux [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∀ v, 0 < hG.distAlphaPerronVec α v) ∧
      hG.distAlphaPerronVec α ⬝ᵥ hG.distAlphaPerronVec α = 1 ∧
      G.distAlphaMatrix α *ᵥ hG.distAlphaPerronVec α =
        G.distAlphaSpectralRadius α • hG.distAlphaPerronVec α := by
  have hspec := (Classical.choose_spec
    (@Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius V _
      (Classical.decEq V) G hG α hα0 hα1)).1
  have hdef : hG.distAlphaPerronVec α =
      Classical.choose
        (@Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius V _
          (Classical.decEq V) G hG α hα0 hα1) := by
    unfold Connected.distAlphaPerronVec
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hα0, hα1⟩ hcond
  rw [hdef]
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  convert hspec.2.2 using 2
  exact distAlphaMatrix_congr_decEq G α _ _

/-- For `0 ≤ α < 1`, every coordinate of `hG.distAlphaPerronVec α` is strictly positive. -/
theorem Connected.distAlphaPerronVec_pos {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    0 < hG.distAlphaPerronVec α v := by
  classical exact (hG.distAlphaPerronVec_spec_aux hα0 hα1).1 v

/-- For `0 ≤ α < 1`, `hG.distAlphaPerronVec α` is a unit vector in `ℝ^V`. -/
theorem Connected.distAlphaPerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    hG.distAlphaPerronVec α ⬝ᵥ hG.distAlphaPerronVec α = 1 := by
  classical exact (hG.distAlphaPerronVec_spec_aux hα0 hα1).2.1

/-- For `0 ≤ α < 1`, `hG.distAlphaPerronVec α` satisfies the eigenvalue equation
`G.distAlphaMatrix α *ᵥ x = G.distAlphaSpectralRadius α • x`. -/
theorem Connected.distAlphaMatrix_mulVec_perronVec [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.distAlphaMatrix α *ᵥ hG.distAlphaPerronVec α =
      G.distAlphaSpectralRadius α • hG.distAlphaPerronVec α :=
  (hG.distAlphaPerronVec_spec_aux hα0 hα1).2.2

/-- Coordinate form of the `D_α` Perron eigenvalue equation for `0 ≤ α < 1`. -/
theorem Connected.distAlphaSpectralRadius_mul_perronVec {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    G.distAlphaSpectralRadius α * hG.distAlphaPerronVec α v =
      ∑ u : V, (G.dist u v : ℝ) *
        (α * hG.distAlphaPerronVec α v + (1 - α) * hG.distAlphaPerronVec α u) := by
  classical
  have hrow := congrFun (hG.distAlphaMatrix_mulVec_perronVec hα0 hα1) v
  rw [distAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  exact hrow.symm

/-- Uniqueness characterization of `hG.distAlphaPerronVec α` for `0 ≤ α < 1`. -/
theorem Connected.eq_distAlphaPerronVec [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {y : V → ℝ} (hy_pos : ∀ v, 0 < y v)
    (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distAlphaMatrix α *ᵥ y = G.distAlphaSpectralRadius α • y) :
    y = hG.distAlphaPerronVec α := by
  have huniq := (Classical.choose_spec
    (@Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius V _
      (Classical.decEq V) G hG α hα0 hα1)).2
  have hdef : hG.distAlphaPerronVec α =
      Classical.choose
        (@Connected.existsUnique_pos_unit_eigenvector_distAlphaSpectralRadius V _
          (Classical.decEq V) G hG α hα0 hα1) := by
    unfold Connected.distAlphaPerronVec
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hα0, hα1⟩ hcond
  rw [hdef]
  refine huniq y ⟨hy_pos, hy1, ?_⟩
  convert heig using 2
  exact distAlphaMatrix_congr_decEq G α _ _

/-- Isomorphism invariance of `distAlphaPerronVec` for `0 ≤ α < 1`. -/
theorem Connected.distAlphaPerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    hH.distAlphaPerronVec α (e v) = hG.distAlphaPerronVec α v := by
  classical
  let y : V → ℝ := fun u ↦ hH.distAlphaPerronVec α (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distAlphaPerronVec_pos hα0 hα1 (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv (fun u ↦ hH.distAlphaPerronVec α (e u) *
        hH.distAlphaPerronVec α (e u))
        (fun w ↦ hH.distAlphaPerronVec α w * hH.distAlphaPerronVec α w)
        fun _ ↦ rfl).trans (hH.distAlphaPerronVec_dotProduct_self hα0 hα1)
  have hy_eig : G.distAlphaMatrix α *ᵥ y = G.distAlphaSpectralRadius α • y := by
    ext u
    rw [distAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      e.distAlphaSpectralRadius_eq, hH.distAlphaSpectralRadius_mul_perronVec hα0 hα1 (e u)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist a u : ℝ) * (α * hH.distAlphaPerronVec α (e u) +
        (1 - α) * hH.distAlphaPerronVec α (e a)) =
      (H.dist (e a) (e u) : ℝ) * (α * hH.distAlphaPerronVec α (e u) +
        (1 - α) * hH.distAlphaPerronVec α (e a))
    rw [e.dist_eq]
  exact congrFun (hG.eq_distAlphaPerronVec hα0 hα1 hy_pos hy1 hy_eig) v

/-- Automorphism invariance of `distAlphaPerronVec` for `0 ≤ α < 1`. -/
theorem Connected.distAlphaPerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected)
    (φ : G ≃g G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    hG.distAlphaPerronVec α (φ v) = hG.distAlphaPerronVec α v :=
  hG.distAlphaPerronVec_comp_iso hG φ hα0 hα1 v

end DistAlphaPerron

/-! ### 4. Row-Sum Bounds, Complete-Graph Evaluations, and Concrete Witnesses -/

section BoundsAndWitnesses

variable {V : Type*} [Fintype V]

/-- For `α ∈ [0, 1]`, the `D_α`-spectral radius of `G` is bounded above by `G.maxTransmission`. -/
theorem distAlphaSpectralRadius_le_maxTransmission (G : SimpleGraph V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.distAlphaSpectralRadius α ≤ (G.maxTransmission : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distAlphaSpectralRadius_isEmpty]
    exact Nat.cast_nonneg _
  · obtain ⟨w, hw1, heig⟩ :=
      (G.isSymm_distAlphaMatrix α).exists_unit_eigenvector_maxEigenvalue
    rw [← G.distAlphaSpectralRadius_eq_maxEigenvalue hα0 hα1] at heig
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |w u|) Finset.univ_nonempty
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hw_ne
    have hwk_pos : 0 < |w k| :=
      lt_of_lt_of_le (abs_pos.mpr hu₀) (hk u₀ (Finset.mem_univ u₀))
    have hnn := G.distAlphaMatrix_nonneg hα0 hα1
    have hrow_sum : ∑ j : V, G.distAlphaMatrix α k j = (G.transmission k : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G.distAlphaMatrix α k j)
          (Finset.mem_univ k), distAlphaMatrix_apply_eq]
      have hrest : ∑ j ∈ Finset.univ.erase k, G.distAlphaMatrix α k j =
          (1 - α) * (G.transmission k : ℝ) := by
        have hcon : ∑ j ∈ Finset.univ.erase k, G.distAlphaMatrix α k j =
            ∑ j ∈ Finset.univ.erase k, (1 - α) * (G.dist k j : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦
            distAlphaMatrix_apply_ne G α (Ne.symm (Finset.mem_erase.mp hj).1)
        rw [hcon, ← Finset.mul_sum, transmission_def, Nat.cast_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (G.dist k j : ℝ))
          (Finset.mem_univ k), dist_self, Nat.cast_zero, zero_add]
      rw [hrest]
      ring
    have hrow : G.distAlphaSpectralRadius α * |w k| ≤ (G.maxTransmission : ℝ) * |w k| := by
      have hcoord := congrArg abs (congrFun heig k)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (G.distAlphaSpectralRadius_nonneg α)] at hcoord
      calc G.distAlphaSpectralRadius α * |w k|
          = |∑ j : V, G.distAlphaMatrix α k j * w j| := by
            simpa only [Matrix.mulVec, dotProduct] using hcoord.symm
        _ ≤ ∑ j : V, |G.distAlphaMatrix α k j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : V, G.distAlphaMatrix α k j * |w j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hnn k j)]
        _ ≤ ∑ j : V, G.distAlphaMatrix α k j * |w k| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hnn k j)
        _ = (G.transmission k : ℝ) * |w k| := by rw [← Finset.sum_mul, hrow_sum]
        _ ≤ (G.maxTransmission : ℝ) * |w k| :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (G.transmission_le_maxTransmission k)) hwk_pos.le
    exact le_of_mul_le_mul_right hrow hwk_pos

/-- For `α ∈ [0, 1]`, the complete graph `⊤ : SimpleGraph V` has `D_α`-spectral radius
`Fintype.card V - 1`. -/
theorem distAlphaSpectralRadius_top {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (⊤ : SimpleGraph V).distAlphaSpectralRadius α = (Fintype.card V - 1 : ℕ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distAlphaSpectralRadius_isEmpty, Fintype.card_eq_zero]; simp
  · rw [distAlphaSpectralRadius_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      ((⊤ : SimpleGraph V).distAlphaMatrix_nonneg hα0 hα1) (v := fun _ : V ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) ?_
    ext u
    simp only [distAlphaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have hsum :
        ∑ v : V, ((⊤ : SimpleGraph V).dist v u : ℝ) * (α + (1 - α)) =
          (((⊤ : SimpleGraph V).transmission u : ℕ) : ℝ) := by
      simp only [add_sub_cancel, mul_one, transmission_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [SimpleGraph.dist_comm]
    rw [hsum, transmission_top]

/-- Concrete witness on `⊤ : SimpleGraph (Fin 3)`: `ρ_α(K₃) = 2` for every `α ∈ [0, 1]`. -/
theorem distAlphaSpectralRadius_top_fin_three {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (⊤ : SimpleGraph (Fin 3)).distAlphaSpectralRadius α = 2 := by
  rw [distAlphaSpectralRadius_top hα0 hα1, Fintype.card_fin]
  norm_num

/-- Sharpness on `Fin 1`: `ρ_α(K₁) = 0`. -/
theorem not_distAlphaSpectralRadius_pos_fin_one (α : ℝ) :
    ¬ (0 : ℝ) < (⊥ : SimpleGraph (Fin 1)).distAlphaSpectralRadius α := by
  simp

/-- Sharpness of `α < 1` for Perron positivity: at `α = 1`, `D₁(P₃) = Tr(P₃)` admits the
non-positive Perron eigenvector `![1, 0, 0]` for eigenvalue `ρ₁(P₃) = 3` and is not irreducible. -/
theorem not_forall_pos_eigenvector_distAlphaMatrix_one_pathGraph_three :
    ¬ ((pathGraph 3).distAlphaMatrix 1).IsIrreducible ∧
      ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∃ i, x i = 0) ∧
        (pathGraph 3).distAlphaMatrix 1 *ᵥ x =
          (pathGraph 3).distAlphaSpectralRadius 1 • x := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have h01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have h12 : (pathGraph 3).dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have h02 : (pathGraph 3).dist 0 2 = 2 := by
    have hn : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
    have hge : 1 < (pathGraph 3).dist 0 2 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide) hn
    have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
      (hconn.dist_triangle (v := 1)).trans (by rw [h01, h12])
    omega
  have htr0 : (pathGraph 3).transmission 0 = 3 := by
    rw [transmission_def, Fin.sum_univ_three, dist_self, h01, h02]
  have htr1 : (pathGraph 3).transmission 1 = 2 := by
    rw [transmission_def, Fin.sum_univ_three, dist_comm, h01, dist_self, h12]
  have htr2 : (pathGraph 3).transmission 2 = 3 := by
    rw [transmission_def, Fin.sum_univ_three, dist_comm (u := 2) (v := 0),
      dist_comm (u := 2) (v := 1), dist_self, h02, h12]
  have hmax : (pathGraph 3).maxTransmission = 3 := by
    rw [maxTransmission_def]
    refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) ?_
    · fin_cases u <;> simp [htr0, htr1, htr2]
    · simpa [htr0] using
        Finset.le_sup (f := (pathGraph 3).transmission) (Finset.mem_univ (0 : Fin 3))
  constructor
  · intro hirr
    let _ : Quiver (Fin 3) := ((pathGraph 3).distAlphaMatrix 1).toQuiver
    obtain ⟨p, _⟩ := hirr.connected 0 1
    have hstep : ∀ {a b : Fin 3}, a ≠ b → IsEmpty (a ⟶ b) := fun {a b} hab ↦
      ⟨fun e ↦ by
        have hpos := e.down
        simp [hab] at hpos⟩
    have h0 : ∀ b : Fin 3, Quiver.Path (0 : Fin 3) b → b = 0 := by
      intro b q
      induction q with
      | nil => rfl
      | @cons b' c _ e ih =>
        have hbc : b' = c := by
          by_contra hne
          exact (hstep hne).false e
        exact hbc ▸ ih
    exact absurd (h0 1 p) (by decide)
  · refine ⟨![1, 0, 0], fun h0 ↦ by simpa using congrFun h0 0, ?_, ⟨1, rfl⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · rw [distAlphaSpectralRadius_one, hmax, distAlphaMatrix_one]
      ext i
      fin_cases i <;>
        simp [transmissionMatrix_def, Matrix.mulVec_diagonal, htr0, htr1, htr2]

end BoundsAndWitnesses

end SimpleGraph
