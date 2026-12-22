/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Adjacency Spectral Radius, Perron–Frobenius Positivity, and Monotonicity

This module develops the real adjacency spectral radius `SimpleGraph.adjSpectralRadius` of finite
simple graphs via `Matrix.realSpectralRadius`, bridges real symmetric spectral radii with
`Matrix.IsSymm.maxEigenvalue` and `SimpleGraph.adjEigenvalues`, establishes Perron–Frobenius
positivity and uniqueness for connected simple graphs, and proves subgraph and edge-addition
strict monotonicity together with concrete `[Nontrivial]` witnesses.

## Main declarations

- **Symmetric matrix bridges (`Matrix`)**: `Matrix.realSpectralRadius_zero`,
  `Matrix.realSpectralRadius_isEmpty`, `Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul`,
  `Matrix.realSpectralRadius_eq_of_mulVec_eq_smul`,
  `Matrix.IsSymm.abs_eigenvalue_le_realSpectralRadius`,
  `Matrix.IsSymm.maxEigenvalue_le_realSpectralRadius`,
  `Matrix.IsSymm.neg_realSpectralRadius_le_minEigenvalue`,
  `Matrix.IsSymm.realSpectralRadius_eq_max_abs_eigenvalues`,
  `Matrix.IsSymm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue`,
  `Matrix.IsSymm.maxEigenvalue_eq_eigenvalues₀_zero`,
  `Matrix.IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg`,
  `Matrix.IsSymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct`.
- **Adjacency spectral radius and Rayleigh bounds (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius`, `SimpleGraph.adjSpectralRadius_def`,
  `SimpleGraph.adjSpectralRadius_nonneg`, `SimpleGraph.adjSpectralRadius_isEmpty`,
  `SimpleGraph.adjSpectralRadius_bot`, `SimpleGraph.adjSpectralRadius_eq_maxEigenvalue`,
  `SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero`, `SimpleGraph.Iso.adjSpectralRadius_eq`,
  `SimpleGraph.adjSpectralRadius_dotProduct_mulVec_le`,
  `SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec`,
  `SimpleGraph.exists_unit_nonneg_eigenvector_adjSpectralRadius`.
- **Connected Perron–Frobenius theory and strict monotonicity (`SimpleGraph`)**:
  `SimpleGraph.Connected.isIrreducible_adjMatrix`,
  `SimpleGraph.Connected.pos_of_adjMatrix_mulVec_eq_smul`,
  `SimpleGraph.Connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius`,
  `SimpleGraph.adjSpectralRadius_mono`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_iff_eq_of_le_right`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_iff_eq_of_le_left`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_of_lt_right`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_of_lt_left`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_sup_edge`.
- **Special families and `[Nontrivial]` witnesses**: `SimpleGraph.adjSpectralRadius_top`,
  `SimpleGraph.adjSpectralRadius_pathGraph`, `SimpleGraph.adjSpectralRadius_top_fin_two`,
  `SimpleGraph.adjSpectralRadius_bot_fin_two`, `SimpleGraph.adjSpectralRadius_pathGraph_three`,
  `SimpleGraph.adjSpectralRadius_completeGraph_fin_three`,
  `SimpleGraph.pathGraph_three_lt_completeGraph_fin_three`,
  `SimpleGraph.adjSpectralRadius_pathGraph_three_lt_completeGraph_fin_three`,
  `SimpleGraph.exists_lt_adjSpectralRadius_eq_of_not_connected`.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

/-! ### 1. Bridges Between `Matrix.realSpectralRadius` and `Matrix.IsSymm` Eigenvalues -/

namespace Matrix

section RealSpectralRadius

variable {V : Type*} [Fintype V]

/-- The real spectral radius of the zero matrix is `0`. -/
@[simp]
theorem realSpectralRadius_zero : (0 : Matrix V V ℝ).realSpectralRadius = 0 := by
  rw [realSpectralRadius_def]
  simp

/-- On an empty index type, the real spectral radius of any matrix is `0`. -/
@[simp]
theorem realSpectralRadius_isEmpty [IsEmpty V] (A : Matrix V V ℝ) :
    A.realSpectralRadius = 0 := by
  rw [realSpectralRadius_def, spectralRadius_of_subsingleton, ENNReal.toReal_zero]

/-- Any real eigenvalue `r` of a finite real matrix `A` with a nonzero real eigenvector satisfies
`|r| ≤ A.realSpectralRadius`. -/
theorem abs_le_realSpectralRadius_of_mulVec_eq_smul {A : Matrix V V ℝ} {r : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hAv : A *ᵥ v = r • v) : |r| ≤ A.realSpectralRadius := by
  classical
  let z : V → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨i, by simpa [z] using hi⟩
  have hAz : (A.map Complex.ofRealHom : Matrix V V ℂ) *ᵥ z = (r : ℂ) • z := by
    ext i
    simpa [z, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
  have hle : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal A.realSpectralRadius := by
    rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  have hof : ENNReal.ofReal |r| = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
    rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
  rw [← hof] at hle
  exact (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hle

/-- If an entrywise nonnegative real matrix `A` on a nonempty finite index type admits a strictly
positive eigenvector for `r`, then `A.realSpectralRadius = r`. -/
theorem realSpectralRadius_eq_of_mulVec_eq_smul [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    A.realSpectralRadius = r := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hr_nonneg : 0 ≤ r := by
    have hmul : 0 ≤ (A *ᵥ v) i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i₀ j) (hv j).le
    rw [hAv, Pi.smul_apply, smul_eq_mul] at hmul
    exact nonneg_of_mul_nonneg_left hmul (hv i₀)
  have hρ := spectralRadius_eq_of_mulVec_eq_smul hA hv hAv
  rw [realSpectralRadius_def]
  change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
  rw [hρ, ENNReal.toReal_ofReal hr_nonneg]

end RealSpectralRadius

section SymmetricBridges

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ}

private lemma IsHermitian.eigenvalues_congr_decEq (hH : A.IsHermitian) (d₁ d₂ : DecidableEq V) :
    @IsHermitian.eigenvalues _ _ _ _ A d₁ hH = @IsHermitian.eigenvalues _ _ _ _ A d₂ hH := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- Every eigenvalue of a real symmetric matrix has absolute value at most
`A.realSpectralRadius`. -/
theorem IsSymm.abs_eigenvalue_le_realSpectralRadius [DecidableEq V] (hA : A.IsSymm) (i : V) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues i| ≤ A.realSpectralRadius := by
  let hH := isHermitian_iff_isSymm.mpr hA
  have hv : (⇑(hH.eigenvectorBasis i) : V → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  exact abs_le_realSpectralRadius_of_mulVec_eq_smul hv (hH.mulVec_eigenvectorBasis i)

/-- The largest eigenvalue of a real symmetric matrix is bounded above by `A.realSpectralRadius`. -/
theorem IsSymm.maxEigenvalue_le_realSpectralRadius (hA : A.IsSymm) :
    hA.maxEigenvalue ≤ A.realSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    exact A.realSpectralRadius_nonneg
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (le_abs_self hA.maxEigenvalue).trans
      (abs_le_realSpectralRadius_of_mulVec_eq_smul hv heig)

/-- The smallest eigenvalue of a real symmetric matrix is bounded below by
`-A.realSpectralRadius`. -/
theorem IsSymm.neg_realSpectralRadius_le_minEigenvalue (hA : A.IsSymm) :
    -A.realSpectralRadius ≤ hA.minEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
    exact neg_nonpos.mpr A.realSpectralRadius_nonneg
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have habs := abs_le_realSpectralRadius_of_mulVec_eq_smul hv heig
    exact neg_le.mp ((neg_le_abs hA.minEigenvalue).trans habs)

/-- For any real symmetric matrix on a nonempty finite index type, `A.realSpectralRadius` equals
the maximum of `|λ|` over its real spectrum. -/
theorem IsSymm.realSpectralRadius_eq_max_abs_eigenvalues [DecidableEq V] [Nonempty V]
    (hA : A.IsSymm) :
    A.realSpectralRadius =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        |(isHermitian_iff_isSymm.mpr hA).eigenvalues i| := by
  let hH := isHermitian_iff_isSymm.mpr hA
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ |hH.eigenvalues i|
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i : V ↦ |hH.eigenvalues i|) (Finset.mem_univ i₀))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ hA.abs_eigenvalue_le_realSpectralRadius i)
  have hof : ENNReal.ofReal A.realSpectralRadius ≤ ENNReal.ofReal M := by
    rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hroot : Polynomial.IsRoot ((A.map Complex.ofRealHom : Matrix V V ℂ).charpoly) μ :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
    rw [Polynomial.IsRoot, Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod] at hroot
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and] at hroot
    obtain ⟨i, hi⟩ := hroot
    have hμ_eq : μ = (hH.eigenvalues i : ℂ) := sub_eq_zero.mp hi
    have hle_M : ‖μ‖ ≤ M := by
      rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs]
      exact Finset.le_sup' (fun j : V ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle_M
  exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hof

/-- For any real symmetric matrix on a nonempty finite index type, `A.realSpectralRadius` equals
`max hA.maxEigenvalue (-hA.minEigenvalue)`. -/
theorem IsSymm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue [Nonempty V]
    (hA : A.IsSymm) :
    A.realSpectralRadius = max hA.maxEigenvalue (-hA.minEigenvalue) := by
  classical
  let hH := isHermitian_iff_isSymm.mpr hA
  have hrhs_le : max hA.maxEigenvalue (-hA.minEigenvalue) ≤ A.realSpectralRadius :=
    max_le hA.maxEigenvalue_le_realSpectralRadius
      (neg_le.mp hA.neg_realSpectralRadius_le_minEigenvalue)
  refine le_antisymm ?_ hrhs_le
  rw [hA.realSpectralRadius_eq_max_abs_eigenvalues]
  refine Finset.sup'_le _ _ fun i _ ↦ abs_le.mpr ⟨?_, ?_⟩
  · have hle : hA.minEigenvalue ≤ hH.eigenvalues i := by
      rw [IsSymm.minEigenvalue_def, hH.eigenvalues_congr_decEq (Classical.decEq V) inferInstance]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    linarith [le_max_right hA.maxEigenvalue (-hA.minEigenvalue)]
  · have hle : hH.eigenvalues i ≤ hA.maxEigenvalue := by
      rw [IsSymm.maxEigenvalue_def, hH.eigenvalues_congr_decEq (Classical.decEq V) inferInstance]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    exact hle.trans (le_max_left hA.maxEigenvalue (-hA.minEigenvalue))

/-- On a nonempty finite index type, `hA.maxEigenvalue` equals the leading entry
`eigenvalues₀ 0` of the antitone real eigenvalue list. -/
theorem IsSymm.maxEigenvalue_eq_eigenvalues₀_zero [DecidableEq V] [Nonempty V] (hA : A.IsSymm) :
    hA.maxEigenvalue = (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [IsSymm.maxEigenvalue_def, hH.eigenvalues_congr_decEq (Classical.decEq V) ‹DecidableEq V›]
  refine IsGreatest.csSup_eq ⟨⟨e ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
  · simp [IsHermitian.eigenvalues, e]
  · rintro _ ⟨j, rfl⟩
    exact hH.eigenvalues₀_antitone (Fin.zero_le (e.symm j))

/-- For an entrywise nonnegative real symmetric matrix on a nonempty finite index type,
`A.realSpectralRadius` equals `hA.maxEigenvalue`. -/
theorem IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg [Nonempty V] (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) :
    A.realSpectralRadius = hA.maxEigenvalue := by
  obtain ⟨r, hr0, hρ, v, -, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hnn
  have hr_eq : A.realSpectralRadius = r := by
    rw [realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hr_le : r ≤ hA.maxEigenvalue := (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hAv).2
  exact le_antisymm (hr_eq ▸ hr_le) hA.maxEigenvalue_le_realSpectralRadius

/-- If a vector `v` achieves equality in the Rayleigh upper bound `v ⬝ᵥ (A *ᵥ v) = λ_max(A) *
(v ⬝ᵥ v)` for a real symmetric matrix `A`, then `v` is an eigenvector of `A` with eigenvalue
`λ_max(A)`. -/
theorem IsSymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct (hA : A.IsSymm) {v : V → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = hA.maxEigenvalue * (v ⬝ᵥ v)) :
    A *ᵥ v = hA.maxEigenvalue • v := by
  let μ := hA.maxEigenvalue
  let w : V → ℝ := μ • v - A *ᵥ v
  have hC : 0 ≤ μ * (w ⬝ᵥ w) - w ⬝ᵥ (A *ᵥ w) :=
    sub_nonneg.mpr (hA.dotProduct_mulVec_le_maxEigenvalue_mul w)
  let C : ℝ := μ * (w ⬝ᵥ w) - w ⬝ᵥ (A *ᵥ w)
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := fun t ↦ by
    let c : V → ℝ := v + t • w
    have hc : 0 ≤ μ * (c ⬝ᵥ c) - c ⬝ᵥ (A *ᵥ c) :=
      sub_nonneg.mpr (hA.dotProduct_mulVec_le_maxEigenvalue_mul c)
    have hsym : v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w :=
      hA.dotProduct_mulVec_comm.trans (dotProduct_comm w (A *ᵥ v))
    have hw_sq : w ⬝ᵥ w = μ * (v ⬝ᵥ w) - (A *ᵥ v) ⬝ᵥ w := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hexp : μ * (c ⬝ᵥ c) - c ⬝ᵥ (A *ᵥ c) = 2 * t * (w ⬝ᵥ w) + t ^ 2 * C := by
      simp only [c, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        mulVec_add, mulVec_smul, smul_eq_mul]
      rw [hsym, dotProduct_comm w v, dotProduct_comm w (A *ᵥ v), show C = μ * (w ⬝ᵥ w) -
        w ⬝ᵥ (A *ᵥ w) from rfl, hw_sq]
      linear_combination -hv
    linarith
  have hww_le : w ⬝ᵥ w ≤ 0 := by
    have ht := hquad (-(w ⬝ᵥ w) / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have hmul : 0 ≤ -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
      have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (C + 1))
      have hne : C + 1 ≠ 0 := hC1.ne'
      have hid : (2 * (-(w ⬝ᵥ w) / (C + 1)) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / (C + 1)) ^ 2 * C) * (C + 1) ^ 2 = -(C + 2) * (w ⬝ᵥ w) ^ 2 := by
        field_simp
        ring
      linarith
    have hsq_nonpos : (w ⬝ᵥ w) ^ 2 ≤ 0 := by nlinarith
    have hsq0 : (w ⬝ᵥ w) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    exact (sq_eq_zero_iff.mp hsq0).le
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w)).mpr hne
    linarith
  exact (sub_eq_zero.mp hw0).symm

end SymmetricBridges

end Matrix

/-! ### 2. Adjacency Spectral Radius of Finite Simple Graphs -/

namespace SimpleGraph

private lemma adjMatrix_eq_of_eq {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) :
    H.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext i j
  simp only [adjMatrix_apply, hHG]

section Basic

variable {V : Type*} [Fintype V]

/-- The real adjacency spectral radius of a finite simple graph `G`, defined as the real spectral
radius of its real adjacency matrix `G.adjMatrix ℝ`. -/
noncomputable def adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.adjMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `SimpleGraph.adjSpectralRadius`. -/
theorem adjSpectralRadius_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = (G.adjMatrix ℝ).realSpectralRadius :=
  rfl

/-- `SimpleGraph.adjSpectralRadius` is independent of the choice of `DecidableRel` instance. -/
theorem adjSpectralRadius_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @adjSpectralRadius V _ G d₁ = @adjSpectralRadius V _ G d₂ := by
  rw [adjSpectralRadius_def, adjSpectralRadius_def, @adjMatrix_eq_of_eq V G G d₁ d₂ rfl]

/-- Nonnegativity of `SimpleGraph.adjSpectralRadius`. -/
theorem adjSpectralRadius_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.adjSpectralRadius :=
  (G.adjMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, the adjacency spectral radius is `0`. -/
@[simp]
theorem adjSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = 0 :=
  (G.adjMatrix ℝ).realSpectralRadius_isEmpty

/-- The edgeless graph `⊥` on any finite vertex type has adjacency spectral radius `0`. -/
@[simp]
theorem adjSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjSpectralRadius = 0 := by
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext i j; simp [adjMatrix_apply]
  rw [adjSpectralRadius_def, hbot, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `G.adjSpectralRadius` equals the largest eigenvalue
`maxEigenvalue` of `G.adjMatrix ℝ`. -/
theorem adjSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue := by
  refine (G.isSymm_adjMatrix (α := ℝ)).realSpectralRadius_eq_maxEigenvalue_of_nonneg fun i j ↦ ?_
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

/-- On a nonempty finite vertex type, `G.adjSpectralRadius` equals the leading adjacency
eigenvalue `G.adjEigenvalues ⟨0, Fintype.card_pos⟩`. -/
theorem adjSpectralRadius_eq_adjEigenvalues_zero [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  rw [adjSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue_eq_eigenvalues₀_zero, adjEigenvalues_def]

/-- Isomorphic finite simple graphs have equal adjacency spectral radii. -/
theorem Iso.adjSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.adjSpectralRadius = H.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_eq_adjEigenvalues_zero,
      e.adjEigenvalues_eq]
    rfl

end Basic

/-! ### 3. Rayleigh Quotients and Nonnegative Perron Eigenvectors -/

section Rayleigh

variable {V : Type*} [Fintype V]

/-- Rayleigh upper bound for the adjacency spectral radius:
`c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) ≤ G.adjSpectralRadius * (c ⬝ᵥ c)` for all `c : V → ℝ`. -/
theorem adjSpectralRadius_dotProduct_mulVec_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℝ) :
    c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) ≤ G.adjSpectralRadius * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [adjSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for the adjacency spectral radius: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)`, then `r ≤ G.adjSpectralRadius`. -/
theorem le_adjSpectralRadius_of_dotProduct_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℝ} (hc : c ≠ 0) {r : ℝ} (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)) :
    r ≤ G.adjSpectralRadius := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right (hrc.trans (G.adjSpectralRadius_dotProduct_mulVec_le c)) hc_pos

/-- Every finite simple graph on a nonempty vertex type admits a nonnegative unit eigenvector for
`G.adjSpectralRadius`. -/
theorem exists_unit_nonneg_eigenvector_adjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧ G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v := by
  have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hnn
  have hr_eq : G.adjSpectralRadius = r := by
    rw [adjSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((G.adjMatrix ℝ).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun i ↦ mul_nonneg hs_nonneg (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

end Rayleigh

/-! ### 4. Connected Perron–Frobenius Positivity and Strict Monotonicity -/

section ConnectedPerronFrobenius

private noncomputable def walkToAdjQuiverPath {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.adjMatrix ℝ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.adjMatrix ℝ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (G.adjMatrix ℝ).toQuiver
    have hpos : (0 : ℝ) < (G.adjMatrix ℝ) _ _ := by
      simp only [adjMatrix_apply, hadj, ↓reduceIte, zero_lt_one]
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToAdjQuiverPath G w)

private lemma walkToAdjQuiverPath_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (G.adjMatrix ℝ).toQuiver _ _ (walkToAdjQuiverPath G w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (G.adjMatrix ℝ).toQuiver
    dsimp only [walkToAdjQuiverPath]
    rw [@Quiver.Path.length_comp V (G.adjMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.adjMatrix ℝ).toQuiver,
      walkToAdjQuiverPath_length G w, Walk.length_cons, Nat.add_comm]

/-- For any connected simple graph on a nontrivial vertex type, `G.adjMatrix ℝ` is an irreducible
nonnegative matrix. -/
theorem Connected.isIrreducible_adjMatrix {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (G.adjMatrix ℝ).IsIrreducible := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  · obtain ⟨k, hki⟩ := exists_ne i
    obtain ⟨w₁⟩ := hG i k
    obtain ⟨w₂⟩ := hG k j
    have hw₁_pos : 0 < w₁.length := by
      rw [Nat.pos_iff_ne_zero]
      intro hlen
      exact hki.symm (Walk.eq_of_length_eq_zero hlen)
    let w : G.Walk i j := w₁.append w₂
    refine ⟨walkToAdjQuiverPath G w, ?_⟩
    rw [walkToAdjQuiverPath_length G w, Walk.length_append]
    exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

variable {V : Type*} [Fintype V]

/-- Every nonzero nonnegative eigenvector of the adjacency matrix of a connected finite simple
graph has strictly positive entries. -/
theorem Connected.pos_of_adjMatrix_mulVec_eq_smul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have hwj : 0 < w j := (hw j).lt_of_ne' hj
    exact Subsingleton.elim i j ▸ hwj
  · exact hG.isIrreducible_adjMatrix.pos_of_mulVec_eq_smul hw hw0 heig i

/-- Every nonzero nonnegative eigenvector of the adjacency matrix of a connected finite simple
graph corresponds to the eigenvalue `G.adjSpectralRadius`. -/
theorem Connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ w = r • w) :
    r = G.adjSpectralRadius := by
  have : Nonempty V := hG.nonempty
  have hw_pos : ∀ i, 0 < w i := hG.pos_of_adjMatrix_mulVec_eq_smul hw hw0 heig
  have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hw_pos heig).symm

/-- Every connected finite simple graph admits a strictly positive unit eigenvector for its
adjacency spectral radius `G.adjSpectralRadius`. -/
theorem Connected.exists_pos_unit_eigenvector_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧ G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact ⟨v, hG.pos_of_adjMatrix_mulVec_eq_smul hv_nn hv_ne heig, hv1, heig⟩

omit [Fintype V] in
private lemma adjMatrix_le_of_le {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (i j : V) :
    H.adjMatrix ℝ i j ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact zero_le_one
  · exact le_rfl

private lemma dotProduct_adjMatrix_mulVec_le_of_le {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (adjMatrix_le_of_le hHG i j) (hv j))
    (hv i)

/-- Subgraph monotonicity of the adjacency spectral radius: if `H ≤ G`, then
`H.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem adjSpectralRadius_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · obtain ⟨v, hv_nn, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hle := dotProduct_adjMatrix_mulVec_le_of_le hHG hv_nn
    have hG_ray := G.adjSpectralRadius_dotProduct_mulVec_le v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hle
    rw [hv1, mul_one] at hG_ray
    exact hle.trans hG_ray

/-- **Strict monotonicity equality criterion (connected supergraph)**: if `H ≤ G` and `G` is
connected, then `H.adjSpectralRadius = G.adjSpectralRadius ↔ H = G`. -/
theorem Connected.adjSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    H.adjSpectralRadius = G.adjSpectralRadius ↔ H = G := by
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨v, hv_nn, hv1, heigH⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hH_ray : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) = G.adjSpectralRadius := by
      rw [heigH, dotProduct_smul, smul_eq_mul, hv1, mul_one, heq]
    have hHG_le := dotProduct_adjMatrix_mulVec_le_of_le hHG hv_nn
    have hG_ray : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ G.adjSpectralRadius := by
      simpa [hv1] using G.adjSpectralRadius_dotProduct_mulVec_le v
    have hG_att : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
        (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [← G.adjSpectralRadius_eq_maxEigenvalue, hv1, mul_one]
      exact le_antisymm hG_ray (hH_ray ▸ hHG_le)
    have heigG : G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v := by
      rw [G.adjSpectralRadius_eq_maxEigenvalue]
      exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hG_att
    have hv_pos : ∀ i, 0 < v i := hG.pos_of_adjMatrix_mulVec_eq_smul hv_nn hv_ne heigG
    have hdiff_zero : v ⬝ᵥ ((G.adjMatrix ℝ - H.adjMatrix ℝ) *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hH_ray, heigG, dotProduct_smul, smul_eq_mul, hv1,
        mul_one, sub_self]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply] at hdiff_zero
    have hrow : ∀ i ∈ (Finset.univ : Finset V),
        v i * ∑ j : V, (G.adjMatrix ℝ i j - H.adjMatrix ℝ i j) * v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hv_nn i)
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (adjMatrix_le_of_le hHG i j)) (hv_nn j))).mp hdiff_zero
    ext i j
    refine ⟨fun hij ↦ hHG hij, fun hij ↦ ?_⟩
    have hrow_i := (mul_eq_zero.mp (hrow i (Finset.mem_univ i))).resolve_left (hv_pos i).ne'
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (adjMatrix_le_of_le hHG i k)) (hv_nn k)).mp
      hrow_i j (Finset.mem_univ j)
    have hsub0 : G.adjMatrix ℝ i j - H.adjMatrix ℝ i j = 0 :=
      (mul_eq_zero.mp hcol).resolve_right (hv_pos j).ne'
    by_contra hnH
    simp only [adjMatrix_apply, hij, ↓reduceIte, hnH, sub_zero, one_ne_zero] at hsub0
  · rw [adjSpectralRadius_def, adjSpectralRadius_def, adjMatrix_eq_of_eq h_eq]

/-- **Strict monotonicity equality criterion (connected subgraph)**: if `H ≤ G` and `H` is
connected, then `H.adjSpectralRadius = G.adjSpectralRadius ↔ H = G`. -/
theorem Connected.adjSpectralRadius_eq_iff_eq_of_le_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H ≤ G) :
    H.adjSpectralRadius = G.adjSpectralRadius ↔ H = G :=
  (hH.mono hHG).adjSpectralRadius_eq_iff_eq_of_le_right hHG

/-- Strict subgraph monotonicity of `SimpleGraph.adjSpectralRadius` when the supergraph `G` is
connected: `H < G → H.adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_of_lt_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) :
    H.adjSpectralRadius < G.adjSpectralRadius :=
  (adjSpectralRadius_mono hHG.le).lt_of_ne
    (mt (hG.adjSpectralRadius_eq_iff_eq_of_le_right hHG.le).mp hHG.ne)

/-- Strict subgraph monotonicity of `SimpleGraph.adjSpectralRadius` when the subgraph `H` is
connected: `H < G → H.adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_of_lt_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H < G) :
    H.adjSpectralRadius < G.adjSpectralRadius :=
  (hH.mono hHG.le).adjSpectralRadius_lt_of_lt_right hHG

/-- Adding any non-edge `s(u, v)` (`u ≠ v`, `¬ G.Adj u v`) to a connected finite simple graph `G`
strictly increases its adjacency spectral radius. -/
theorem Connected.adjSpectralRadius_lt_sup_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj] :
    G.adjSpectralRadius < (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).adjSpectralRadius :=
  hG.adjSpectralRadius_lt_of_lt_left (G.lt_sup_edge u v huv hadj)

end ConnectedPerronFrobenius

/-! ### 5. Special Graph Families and `[Nontrivial]` Witnesses -/

section FamiliesAndWitnesses

/-- The complete graph `⊤ : SimpleGraph V` on a nonempty finite vertex type has adjacency spectral
radius `Fintype.card V - 1`. -/
theorem adjSpectralRadius_top {V : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjSpectralRadius = (Fintype.card V : ℝ) - 1 := by
  classical
  let v : V → ℝ := Function.const V 1
  have hv_nn : ∀ i, 0 ≤ v i := fun _ ↦ zero_le_one
  have hv_ne : v ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨i₀, by simp [v]⟩
  have heig : (⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ v = ((Fintype.card V : ℝ) - 1) • v := by
    ext i
    simp only [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, v, Function.const_apply,
      mul_one]
    have hdeg : (⊤ : SimpleGraph V).degree i = Fintype.card V - 1 :=
      ((⊤ : SimpleGraph V).degree_eq_card_sub_one i).mpr fun _ h ↦ (top_adj i _).mpr h
    rw [hdeg, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact ((connected_top (V := V)).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

/-- The `n`-vertex path graph `pathGraph n` (`n ≠ 0`) has adjacency spectral radius
`2 * Real.cos (Real.pi / (n + 1))`. -/
theorem adjSpectralRadius_pathGraph {n : ℕ} (hn : n ≠ 0) :
    (pathGraph n).adjSpectralRadius = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [adjSpectralRadius_eq_adjEigenvalues_zero]
  have hi : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) =
      Fin.cast (Fintype.card_fin n).symm ⟨0, Nat.pos_of_ne_zero hn⟩ := rfl
  rw [hi, adjEigenvalues_pathGraph_eq_pathAdjEigenvalue, pathAdjEigenvalue_apply]
  norm_num

/-- On `Fin 2`, the complete graph `⊤` (`K₂`) has adjacency spectral radius `1`. -/
theorem adjSpectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).adjSpectralRadius = 1 := by
  rw [adjSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- On `Fin 2`, the edgeless graph `⊥` has adjacency spectral radius `0`. -/
theorem adjSpectralRadius_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).adjSpectralRadius = 0 :=
  adjSpectralRadius_bot

/-- On `Fin 3`, the path graph `pathGraph 3` (`P₃`) has adjacency spectral radius `√2`. -/
theorem adjSpectralRadius_pathGraph_three :
    (pathGraph 3).adjSpectralRadius = √2 := by
  let v : Fin 3 → ℝ := ![1, √2, 1]
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [v] at this
  have heig : (pathGraph 3).adjMatrix ℝ *ᵥ v = √2 • v := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj, v]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, v]
      norm_num
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj, v]
  exact ((connected_pathGraph_add_one 2).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hv_nn hv_ne heig).symm

/-- On `Fin 3`, the complete graph `completeGraph (Fin 3)` (`K₃`) has adjacency spectral radius
`2`. -/
theorem adjSpectralRadius_completeGraph_fin_three :
    (completeGraph (Fin 3)).adjSpectralRadius = 2 := by
  rw [adjSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- On `Fin 3`, `pathGraph 3 < completeGraph (Fin 3)`. -/
theorem pathGraph_three_lt_completeGraph_fin_three :
    pathGraph 3 < completeGraph (Fin 3) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hadj : (completeGraph (Fin 3)).Adj 0 2 := by decide
  rw [← heq] at hadj
  simp [pathGraph_adj] at hadj

/-- Concrete connected strict-increase witness:
`(pathGraph 3).adjSpectralRadius < (completeGraph (Fin 3)).adjSpectralRadius` (`√2 < 2`). -/
theorem adjSpectralRadius_pathGraph_three_lt_completeGraph_fin_three :
    (pathGraph 3).adjSpectralRadius < (completeGraph (Fin 3)).adjSpectralRadius :=
  (connected_pathGraph_add_one 2).adjSpectralRadius_lt_of_lt_left
    pathGraph_three_lt_completeGraph_fin_three

/-- Connectedness is necessary for strict subgraph monotonicity: on `Fin 4`, adding a disjoint
edge (`K₂ ⊔ K₁ ⊔ K₁ < K₂ ⊔ K₂`) preserves the adjacency spectral radius `1`. -/
theorem exists_lt_adjSpectralRadius_eq_of_not_connected :
    ∃ (H G : SimpleGraph (Fin 4)) (dH : DecidableRel H.Adj) (dG : DecidableRel G.Adj),
      H < G ∧ @adjSpectralRadius _ _ H dH = @adjSpectralRadius _ _ G dG := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        cases h⟩ }
  let _ : DecidableRel H.Adj := fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ _))
  let _ : DecidableRel G.Adj := fun a b ↦
    inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ _))
  refine ⟨H, G, inferInstance, inferInstance, ?_, ?_⟩
  · refine lt_of_le_of_ne (fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)) fun heq ↦ ?_
    have hadj : G.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [← heq] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have hH_ge : (1 : ℝ) ≤ H.adjSpectralRadius := by
      let v : Fin 4 → ℝ := ![1, 1, 0, 0]
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0
        norm_num [v] at this
      refine H.le_adjSpectralRadius_of_dotProduct_mulVec hv_ne ?_
      have hv1 : v ⬝ᵥ v = 2 := by
        simp only [v, dotProduct, Fin.sum_univ_four]
        norm_num
      have hHv : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) = 2 := by
        simp only [v, H, Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply]
        norm_num
      rw [hv1, hHv, one_mul]
    have hG_le : G.adjSpectralRadius ≤ 1 := by
      obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hG_ray : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjSpectralRadius := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      have hquad : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ v ⬝ᵥ v := by
        have hG_eq : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 2 * (v 0 * v 1) + 2 * (v 2 * v 3) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, adjMatrix_apply, G]
          norm_num
          ring
        have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_four, sq]
        rw [hG_eq, hvv]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 2 - v 3)]
      linarith [hv1]
    have hmono : H.adjSpectralRadius ≤ G.adjSpectralRadius :=
      adjSpectralRadius_mono fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)
    linarith

end FamiliesAndWitnesses

end SimpleGraph
