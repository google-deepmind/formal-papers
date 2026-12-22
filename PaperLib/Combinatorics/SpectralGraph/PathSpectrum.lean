/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.ContinuousWalk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Spectral Decomposition, Projections, State Transfer, and Fractional Revival on Path Graphs

This module develops the complete real adjacency spectral decomposition, rank-one orthogonal
spectral projections, vertex eigenvalue supports, and canonical continuous-time quantum state
transfer / proper fractional revival theorems for finite path graphs `SimpleGraph.pathGraph n`
(and the four-cycle `SimpleGraph.cycleGraph 4`) under standard Lean axioms.

For every `n: ℕ` and `j: Fin n`, the adjacency eigenvalue
`pathEigenvalue n j = 2 * cos ((j + 1) π / (n + 1))` is simple with normalized Euclidean
sine eigenvector `pathSinVec n j` having entries
`sqrt (2 / (n + 1)) * sin ((j + 1) (k + 1) π / (n + 1))`. These eigenvectors assemble into the
canonical orthonormal basis `pathEigenbasis n` of `EuclideanSpace ℝ (Fin n)`, yielding explicit
closed forms for `(pathGraph n).spectralProj`, reflection parity under `TauCeti.pathGraphRevIso n`,
arithmetic characterization of `(pathGraph n).eigenvalueSupport`, and difference-of-vertices
projection vanishing criteria.

## Main declarations

- **Path eigenvalues & sine eigenbasis**: `SimpleGraph.pathEigenvalue`,
  `SimpleGraph.strictAnti_pathEigenvalue`, `SimpleGraph.pathEigenvalue_injective`,
  `SimpleGraph.neg_two_lt_pathEigenvalue`, `SimpleGraph.pathEigenvalue_lt_two`,
  `SimpleGraph.pathEigenvalue_rev`, `SimpleGraph.pathSinVec`, `SimpleGraph.pathSinVec_rev`,
  `SimpleGraph.adjMatrix_mulVec_pathSinVec`, `SimpleGraph.sum_sin_sq_pathGraph`,
  `SimpleGraph.orthonormal_pathSinVec`, `SimpleGraph.pathEigenbasis`.
- **Eigenspaces, projections, reflection & support**:
  `SimpleGraph.adjEuclideanEigenspace_pathEigenvalue`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_pathEigenvalue`,
  `SimpleGraph.count_roots_charpoly_pathEigenvalue`,
  `SimpleGraph.mem_roots_charpoly_pathGraph_iff`,
  `SimpleGraph.spectrumMultiset_toFinset_pathGraph`,
  `SimpleGraph.spectralProj_pathEigenvalue_apply`,
  `SimpleGraph.spectralProj_pathGraph_eq_zero_of_notMem_range`,
  `SimpleGraph.spectralProj_pathEigenvalue_rev_right`,
  `SimpleGraph.spectralProj_pathEigenvalue_self_rev`,
  `SimpleGraph.pathEigenvalue_mem_eigenvalueSupport_iff`,
  `SimpleGraph.eigenvalueSupport_pathGraph_zero`,
  `SimpleGraph.spectralProj_pathEigenvalue_mulVec_sub_single_eq_zero_iff`,
  `SimpleGraph.quantumWalk_pathGraph_apply`,
  `SimpleGraph.quantumWalk_mulVec_of_adjMatrix_mulVec`.
- **Concrete state-transfer & fractional-revival classifications**:
  `SimpleGraph.hasPerfectStateTransferAt_pathGraph_three`,
  `SimpleGraph.isPeriodicAt_pathGraph_three_one`,
  `SimpleGraph.hasProperFractionalRevivalWithAt_pathGraph_four`,
  `SimpleGraph.hasProperFractionalRevival_pathGraph_four`,
  `SimpleGraph.not_isPeriodicAt_pathGraph_four`,
  `SimpleGraph.not_hasPerfectStateTransfer_pathGraph_four`,
  `SimpleGraph.not_hasPerfectStateTransfer_pathGraph_five`,
  `SimpleGraph.hasPerfectStateTransferAt_cycleGraph_four_zero_two`,
  `SimpleGraph.hasPerfectStateTransferAt_cycleGraph_four_one_three`.

## Source correspondence

-:
  `pathEigenvalue`, `pathSinVec`, `pathEigenbasis`, and their monotonicity, eigenvector, and
  orthonormality theorems (Brouwer & Haemers, *Spectra of Graphs*, Springer, 2012, §1.4.4).
- eigenspace dimensions, characteristic polynomial
  roots, `spectralProj_pathEigenvalue_apply`, vertex-reversal reflection parity,
  `pathEigenvalue_mem_eigenvalueSupport_iff`, and difference-of-vertices projection vanishing.
- perfect state transfer on `pathGraph 3` and
  `cycleGraph 4`, proper fractional revival on `pathGraph 4`, and impossibility of perfect state
  transfer on `pathGraph 4` and `pathGraph 5` (Christandl et al., *Phys. Rev. Lett.* 92,
  187902, 2004; Godsil, *Discrete Math.* 312, 2012, 129–147; Chan et al., *J. Combin. Theory
  Ser. A* 164, 2019, 36–64).

## References

* Hiranmoy Pal, Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches*,
  arXiv:2402.07078 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Path Eigenvalues and Normalized Sine Eigenbasis -/

section PathEigenbasis

private lemma pathAngle_pos {n : ℕ} (j : Fin n) :
    0 < ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
  have hj : 0 < (j.val : ℝ) + 1 := by positivity
  have hn : 0 < (n : ℝ) + 1 := by positivity
  exact div_pos (mul_pos hj Real.pi_pos) hn

private lemma pathAngle_lt_pi {n : ℕ} (j : Fin n) :
    ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hn]
  have hj : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  nlinarith [Real.pi_pos]

private lemma pathAngle_mem_Icc {n : ℕ} (j : Fin n) :
    ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
  ⟨(pathAngle_pos j).le, (pathAngle_lt_pi j).le⟩

/-- The `j`-th adjacency eigenvalue `2 * cos ((j + 1) π / (n + 1))` of `SimpleGraph.pathGraph n`,
indexed in strictly decreasing order by `j : Fin n`. -/
noncomputable def pathEigenvalue (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.cos (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `SimpleGraph.pathEigenvalue`. -/
theorem pathEigenvalue_def (n : ℕ) :
    pathEigenvalue n =
      fun j : Fin n ↦ 2 * Real.cos (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Evaluation of `SimpleGraph.pathEigenvalue` at `j : Fin n`. -/
@[simp, grind =]
theorem pathEigenvalue_apply (n : ℕ) (j : Fin n) :
    pathEigenvalue n j = 2 * Real.cos (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- `SimpleGraph.pathEigenvalue n` is strictly decreasing on `Fin n`. -/
theorem strictAnti_pathEigenvalue (n : ℕ) : StrictAnti (pathEigenvalue n) := by
  intro i j hij
  simp only [pathEigenvalue_apply]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hlt :
      ((i.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) <
        ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) Real.pi_pos) hn
  linarith [Real.strictAntiOn_cos (pathAngle_mem_Icc i) (pathAngle_mem_Icc j) hlt]

/-- `SimpleGraph.pathEigenvalue n` is injective on `Fin n`. -/
theorem pathEigenvalue_injective (n : ℕ) : Function.Injective (pathEigenvalue n) :=
  (strictAnti_pathEigenvalue n).injective

/-- Equality of path eigenvalues is equivalent to equality of mode indices. -/
theorem pathEigenvalue_eq_iff {n : ℕ} {i j : Fin n} :
    pathEigenvalue n i = pathEigenvalue n j ↔ i = j :=
  (pathEigenvalue_injective n).eq_iff

/-- Every eigenvalue `pathEigenvalue n j` of `pathGraph n` is strictly greater than `-2`. -/
theorem neg_two_lt_pathEigenvalue {n : ℕ} (j : Fin n) : -2 < pathEigenvalue n j := by
  simp only [pathEigenvalue_apply]
  have hcos := Real.strictAntiOn_cos (pathAngle_mem_Icc j)
    (Set.right_mem_Icc.mpr Real.pi_pos.le) (pathAngle_lt_pi j)
  rw [Real.cos_pi] at hcos
  linarith

/-- Every eigenvalue `pathEigenvalue n j` of `pathGraph n` is strictly less than `2`. -/
theorem pathEigenvalue_lt_two {n : ℕ} (j : Fin n) : pathEigenvalue n j < 2 := by
  simp only [pathEigenvalue_apply]
  have hcos := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
    (pathAngle_mem_Icc j) (pathAngle_pos j)
  rw [Real.cos_zero] at hcos
  linarith

/-- Every eigenvalue `pathEigenvalue n j` has absolute value strictly less than `2`. -/
theorem abs_pathEigenvalue_lt_two {n : ℕ} (j : Fin n) : |pathEigenvalue n j| < 2 :=
  abs_lt.mpr ⟨neg_two_lt_pathEigenvalue j, pathEigenvalue_lt_two j⟩

/-- Reversing the mode index `j ↦ j.rev` negates `pathEigenvalue n j`. -/
theorem pathEigenvalue_rev (n : ℕ) (j : Fin n) :
    pathEigenvalue n j.rev = -pathEigenvalue n j := by
  simp only [pathEigenvalue_apply, Fin.val_rev]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hrev : ((n - (j.val + 1) : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) - ((j.val : ℝ) + 1) := by
    rw [Nat.cast_sub j.isLt]; push_cast; ring
  have harg :
      (((n - (j.val + 1) : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        Real.pi - ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [hrev]; field_simp [hn]
  rw [harg, Real.cos_pi_sub]; ring

/-- The `j`-th normalized Euclidean sine eigenvector of `SimpleGraph.pathGraph n`, with `k`-th
coordinate `sqrt (2 / (n + 1)) * sin ((j + 1) (k + 1) π / (n + 1))`. -/
noncomputable def pathSinVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦
    Real.sqrt (2 / ((n : ℝ) + 1)) *
      Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `SimpleGraph.pathSinVec`. -/
theorem pathSinVec_def (n : ℕ) (j : Fin n) :
    pathSinVec n j =
      WithLp.toLp 2 fun k : Fin n ↦
        Real.sqrt (2 / ((n : ℝ) + 1)) *
          Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Coordinate evaluation of `SimpleGraph.pathSinVec` at `k : Fin n`. -/
@[simp, grind =]
theorem pathSinVec_apply (n : ℕ) (j k : Fin n) :
    pathSinVec n j k =
      Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

private lemma sin_pathAngle_rev (n : ℕ) (j k : Fin n) :
    Real.sin (((j.val : ℝ) + 1) * ((k.rev.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
      (-1 : ℝ) ^ j.val *
        Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  simp only [Fin.val_rev]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hrev : ((n - (k.val + 1) : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) - ((k.val : ℝ) + 1) := by
    rw [Nat.cast_sub k.isLt]; push_cast; ring
  have harg :
      ((j.val : ℝ) + 1) * (((n - (k.val + 1) : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        ((j.val + 1 : ℕ) : ℝ) * Real.pi -
          ((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [hrev]; push_cast; field_simp [hn]
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi, pow_succ]
  ring

/-- Reversing the vertex coordinate `k ↦ k.rev` multiplies `pathSinVec n j k` by `(-1) ^ j.1`. -/
theorem pathSinVec_rev (n : ℕ) (j k : Fin n) :
    pathSinVec n j k.rev = (-1 : ℝ) ^ j.val * pathSinVec n j k := by
  simp only [pathSinVec_apply, sin_pathAngle_rev]; ring

/-- Action of `(pathGraph n).adjMatrix ℝ` on a vector `u : Fin n → ℝ` at coordinate `k : Fin n`. -/
theorem adjMatrix_mulVec_pathGraph_apply {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    ((pathGraph n).adjMatrix ℝ *ᵥ u) k =
      (if hk0 : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0) +
        (if hk1 : k.val + 1 < n then u ⟨k.val + 1, hk1⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit (m : Fin n) :
      (pathGraph n).adjMatrix ℝ k m * u m =
        (if m.val + 1 = k.val then u m else 0) + (if k.val + 1 = m.val then u m else 0) := by
    simp only [adjMatrix_apply, pathGraph_adj]
    by_cases h1 : m.val + 1 = k.val
    · simp [h1, show ¬ k.val + 1 = m.val by omega]
    · by_cases h2 : k.val + 1 = m.val <;> simp [h1, h2]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  congr 1
  · split_ifs with hk0
    · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hk0]
      · intro m _ hm
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hm
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · exact Finset.sum_eq_zero fun m _ ↦ by simp [show m.val + 1 ≠ k.val by omega]
  · split_ifs with hk1
    · rw [Finset.sum_eq_single ⟨k.val + 1, hk1⟩]
      · simp
      · intro m _ hm
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hm
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · exact Finset.sum_eq_zero fun m _ ↦ by simp [show k.val + 1 ≠ m.val by omega]

/-- **Adjacency eigenvector equation for `pathGraph n`**: `pathSinVec n j` is an eigenvector of
`(pathGraph n).adjMatrix ℝ` with eigenvalue `pathEigenvalue n j`. -/
theorem adjMatrix_mulVec_pathSinVec (n : ℕ) (j : Fin n) :
    (pathGraph n).adjMatrix ℝ *ᵥ ⇑(pathSinVec n j) = pathEigenvalue n j • ⇑(pathSinVec n j) := by
  funext k
  rw [adjMatrix_mulVec_pathGraph_apply, Pi.smul_apply, smul_eq_mul, pathEigenvalue_apply,
    pathSinVec_apply]
  set c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))
  set θ : ℝ := ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hangle (m : ℝ) : ((j.val : ℝ) + 1) * m * Real.pi / ((n : ℝ) + 1) = m * θ := by
    dsimp [θ]; ring
  have hleft :
      (if hk0 : 0 < k.val then pathSinVec n j ⟨k.val - 1, by omega⟩ else 0) =
        c * Real.sin ((k.val : ℝ) * θ) := by
    split_ifs with hk0
    · simp only [pathSinVec_apply]
      have hsub : ((k.val - 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk0
      rw [hsub, hangle]
    · simp [show k.val = 0 by omega]
  have hright :
      (if hk1 : k.val + 1 < n then pathSinVec n j ⟨k.val + 1, hk1⟩ else 0) =
        c * Real.sin (((k.val : ℝ) + 2) * θ) := by
    split_ifs with hk1
    · simp only [pathSinVec_apply]
      have hadd : ((k.val + 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) + 2 := by push_cast; ring
      rw [hadd, hangle]
    · have hk1' : k.val + 1 = n := by omega
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      have harg : ((k.val : ℝ) + 2) * θ = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
        have hkR : (k.val : ℝ) + 2 = (n : ℝ) + 1 := by exact_mod_cast congrArg (· + 1) hk1'
        rw [hkR]; dsimp [θ]; push_cast; field_simp [hn]
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
  rw [hleft, hright, hangle ((k.val : ℝ) + 1)]
  have htrig :
      Real.sin ((k.val : ℝ) * θ) + Real.sin (((k.val : ℝ) + 2) * θ) =
        2 * Real.cos θ * Real.sin (((k.val : ℝ) + 1) * θ) := by
    rw [show (k.val : ℝ) * θ = ((k.val : ℝ) + 1) * θ - θ by ring,
      show ((k.val : ℝ) + 2) * θ = ((k.val : ℝ) + 1) * θ + θ by ring,
      Real.sin_sub, Real.sin_add]
    ring
  linear_combination c * htrig

/-- `pathSinVec n j` belongs to `(pathGraph n).adjEuclideanEigenspace (pathEigenvalue n j)`. -/
theorem pathSinVec_mem_adjEuclideanEigenspace (n : ℕ) (j : Fin n) :
    pathSinVec n j ∈ (pathGraph n).adjEuclideanEigenspace (pathEigenvalue n j) :=
  ((pathGraph n).mem_adjEuclideanEigenspace_iff _ _).mpr (adjMatrix_mulVec_pathSinVec n j)

/-- Exact squared-sine sum identity for the `j`-th standing wave on `pathGraph n`:
`∑ k : Fin n, sin (((j + 1) (k + 1) π) / (n + 1)) ^ 2 = (n + 1) / 2`. -/
theorem sum_sin_sq_pathGraph (n : ℕ) (j : Fin n) :
    ∑ k : Fin n,
        Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2 =
      ((n : ℝ) + 1) / 2 := by
  set φ : ℝ := 2 * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcos_sum : ∑ m ∈ Finset.range (n + 1), Real.cos ((m : ℝ) * φ) = 0 := by
    let ζ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
    have hφ_pos : 0 < φ := by dsimp [φ]; positivity
    have hφ_lt : φ < 2 * Real.pi := by
      dsimp [φ]
      rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      have hj : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hφ_eq : φ = (q : ℝ) * (2 * Real.pi) := by
        have hIcancel : (φ : ℂ) = (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
          mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hq)
        exact Complex.ofReal_inj.mp hIcancel
      rw [hφ_eq] at hφ_pos hφ_lt
      have hq1 : (0 : ℤ) < q :=
        Int.cast_pos.mp (pos_of_mul_pos_left hφ_pos (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      have hq2 : q < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (q : ℝ) < 1)
      omega
    have hpow : ζ ^ (n + 1) = 1 := by
      dsimp [ζ]; rw [← Complex.exp_natCast_mul]
      have hexp :
          ((n + 1 : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) =
            (((j.val + 1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hnC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn_ne
        dsimp [φ]; push_cast; field_simp [hnC]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ m ∈ Finset.range (n + 1), ζ ^ m = 0 := by
      rw [geom_sum_eq hζ_ne, hpow, sub_self, zero_div]
    have hre := congrArg Complex.re hgeom
    simp only [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul,
      show (m : ℂ) * ((φ : ℂ) * Complex.I) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hshift :
      ∑ m ∈ Finset.range (n + 1),
          Real.sin (((j.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((n : ℝ) + 1)) ^ 2 =
        ∑ k : Fin n,
          Real.sin (((j.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2 := by
    rw [Finset.sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        Real.sin (((j.val : ℝ) + 1) * ((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2)]
    simp
  rw [← hshift]
  have hsin_sq (m : ℕ) :
      Real.sin (((j.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((n : ℝ) + 1)) ^ 2 =
        1 / 2 - Real.cos ((m : ℝ) * φ) / 2 := by
    have hc := Real.cos_two_mul' (((j.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((n : ℝ) + 1))
    have h1 := Real.sin_sq_add_cos_sq (((j.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((n : ℝ) + 1))
    rw [show 2 * (((j.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((n : ℝ) + 1)) = (m : ℝ) * φ by
      dsimp [φ]; ring] at hc
    linarith
  simp_rw [hsin_sq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hcos_sum, zero_div, sub_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- The sine eigenvectors `pathSinVec n` form an orthonormal family in `EuclideanSpace ℝ (Fin n)`.
-/
theorem orthonormal_pathSinVec (n : ℕ) : Orthonormal ℝ (pathSinVec n) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      pathSinVec_apply]
    have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) :=
      Real.mul_self_sqrt (by positivity)
    have hterm (k : Fin n) :
        Real.sqrt (2 / ((n : ℝ) + 1)) *
            Real.sin (((i.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
          (Real.sqrt (2 / ((n : ℝ) + 1)) *
            Real.sin (((i.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) =
          (2 / ((n : ℝ) + 1)) *
            Real.sin (((i.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2 := by
      linear_combination
        Real.sin (((i.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2 * hsq
    simp_rw [hterm, ← Finset.mul_sum, sum_sin_sq_pathGraph]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn]
  · simp only [hij, ↓reduceIte]
    exact ((pathGraph n).isOrtho_adjEuclideanEigenspace
      ((pathEigenvalue_injective n).ne hij)).inner_eq
      (pathSinVec_mem_adjEuclideanEigenspace n i)
      (pathSinVec_mem_adjEuclideanEigenspace n j)

/-- Every `pathSinVec n j` has Euclidean norm `1`. -/
theorem norm_pathSinVec (n : ℕ) (j : Fin n) : ‖pathSinVec n j‖ = 1 :=
  (orthonormal_pathSinVec n).1 j

/-- Dot-product orthonormality of `pathSinVec n`. -/
theorem dotProduct_pathSinVec (n : ℕ) (i j : Fin n) :
    ⇑(pathSinVec n i) ⬝ᵥ ⇑(pathSinVec n j) = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_pathSinVec n)) i j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

/-- The canonical sine orthonormal eigenbasis of `EuclideanSpace ℝ (Fin n)` for `pathGraph n`. -/
noncomputable def pathEigenbasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_pathSinVec n)
    ((orthonormal_pathSinVec n).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- Evaluation of `SimpleGraph.pathEigenbasis` at `j : Fin n`. -/
@[simp, grind =]
theorem pathEigenbasis_apply (n : ℕ) (j : Fin n) : pathEigenbasis n j = pathSinVec n j := by
  dsimp [pathEigenbasis]; rw [OrthonormalBasis.coe_mk]

/-- Every basis vector `pathEigenbasis n j` is an adjacency eigenvector for `pathEigenvalue n j`.
-/
theorem adjMatrix_mulVec_pathEigenbasis (n : ℕ) (j : Fin n) :
    (pathGraph n).adjMatrix ℝ *ᵥ ⇑(pathEigenbasis n j) =
      pathEigenvalue n j • ⇑(pathEigenbasis n j) := by
  rw [pathEigenbasis_apply]; exact adjMatrix_mulVec_pathSinVec n j

/-- The normalized sine eigenvectors `pathSinVec n` span `EuclideanSpace ℝ (Fin n)`. -/
theorem span_pathSinVec_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range (pathSinVec n)) = ⊤ := by
  have h := (pathEigenbasis n).toBasis.span_eq
  have hcoe : ⇑(pathEigenbasis n).toBasis = pathSinVec n := by
    funext j; simp
  rwa [hcoe] at h

end PathEigenbasis

/-! ### 2. Eigenspaces, Characteristic Polynomial Roots, `spectralProj`, and `eigenvalueSupport` -/

section PathProjectionsAndSupport

private lemma adjEuclideanEigenspace_pathGraph_eq_span (n : ℕ) (θ : ℝ) :
    (pathGraph n).adjEuclideanEigenspace θ =
      Submodule.span ℝ
        {x : EuclideanSpace ℝ (Fin n) |
          ∃ j : Fin n, pathEigenvalue n j = θ ∧ pathSinVec n j = x} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hAx : Matrix.toEuclideanLin ((pathGraph n).adjMatrix ℝ) x = θ • x := by
      ext v
      simpa [Matrix.toLpLin_apply] using
        congrFun (((pathGraph n).mem_adjEuclideanEigenspace_iff θ x).mp hx) v
    have hcoeff : ∀ j : Fin n, pathEigenvalue n j ≠ θ → (pathEigenbasis n).repr x j = 0 :=
      fun j hne ↦ by
        have h1 :
            inner ℝ (pathEigenbasis n j)
              (Matrix.toEuclideanLin ((pathGraph n).adjMatrix ℝ) x) =
              pathEigenvalue n j * (pathEigenbasis n).repr x j := by
          rw [(pathEigenbasis n).repr_apply_apply]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
          rw [dotProduct_comm,
            ← ((pathGraph n).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
            adjMatrix_mulVec_pathEigenbasis n j, dotProduct_smul, smul_eq_mul,
            mul_comm (pathEigenvalue n j), dotProduct_comm]
        have h2 : inner ℝ (pathEigenbasis n j) (θ • x) = θ * (pathEigenbasis n).repr x j := by
          rw [inner_smul_right, (pathEigenbasis n).repr_apply_apply]
        rw [hAx, h2] at h1
        by_contra h0
        exact hne (mul_right_cancel₀ h0 h1.symm)
    rw [← (pathEigenbasis n).sum_repr' x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : pathEigenvalue n j = θ
    · rw [pathEigenbasis_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [← (pathEigenbasis n).repr_apply_apply, hcoeff j hj, zero_smul]
      exact Submodule.zero_mem _
  · rintro x ⟨j, rfl, rfl⟩
    exact pathSinVec_mem_adjEuclideanEigenspace n j

/-- The Euclidean eigenspace of `pathGraph n` for `pathEigenvalue n j` is spanned by
`pathSinVec n j`. -/
theorem adjEuclideanEigenspace_pathEigenvalue (n : ℕ) (j : Fin n) :
    (pathGraph n).adjEuclideanEigenspace (pathEigenvalue n j) =
      Submodule.span ℝ {pathSinVec n j} := by
  rw [adjEuclideanEigenspace_pathGraph_eq_span]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, pathEigenvalue_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, hx⟩ ↦ hx.symm, fun hx ↦ ⟨j, rfl, hx.symm⟩⟩

/-- For `θ ∉ Set.range (pathEigenvalue n)`, `(pathGraph n).adjEuclideanEigenspace θ` is trivial. -/
theorem adjEuclideanEigenspace_pathGraph_eq_bot_of_notMem_range {n : ℕ} {θ : ℝ}
    (hθ : θ ∉ Set.range (pathEigenvalue n)) :
    (pathGraph n).adjEuclideanEigenspace θ = ⊥ := by
  rw [adjEuclideanEigenspace_pathGraph_eq_span, Submodule.span_eq_bot]
  rintro x ⟨j, hj, rfl⟩
  exact False.elim (hθ ⟨j, hj⟩)

/-- Every eigenvalue `pathEigenvalue n j` of `pathGraph n` has geometric multiplicity `1`. -/
theorem finrank_adjEuclideanEigenspace_pathEigenvalue (n : ℕ) (j : Fin n) :
    Module.finrank ℝ ((pathGraph n).adjEuclideanEigenspace (pathEigenvalue n j)) = 1 := by
  rw [adjEuclideanEigenspace_pathEigenvalue]
  refine finrank_span_singleton fun h0 ↦ zero_ne_one (α := ℝ) ?_
  simpa [h0] using norm_pathSinVec n j

/-- Every eigenvalue `pathEigenvalue n j` is a simple root of `((pathGraph n).adjMatrix ℝ).charpoly`
(algebraic multiplicity `1`). -/
theorem count_roots_charpoly_pathEigenvalue (n : ℕ) (j : Fin n) :
    ((pathGraph n).adjMatrix ℝ).charpoly.roots.count (pathEigenvalue n j) = 1 := by
  rw [← (pathGraph n).finrank_adjEuclideanEigenspace_eq_count_roots]
  exact finrank_adjEuclideanEigenspace_pathEigenvalue n j

/-- A real number `θ` is a root of `((pathGraph n).adjMatrix ℝ).charpoly` if and only if
`θ ∈ Set.range (pathEigenvalue n)`. -/
theorem mem_roots_charpoly_pathGraph_iff (n : ℕ) (θ : ℝ) :
    θ ∈ ((pathGraph n).adjMatrix ℝ).charpoly.roots ↔ θ ∈ Set.range (pathEigenvalue n) := by
  constructor
  · intro hmem
    by_contra hnot
    exact (((pathGraph n).adjEuclideanEigenspace_eq_bot_iff θ).mp
      (adjEuclideanEigenspace_pathGraph_eq_bot_of_notMem_range hnot))
      (Multiset.mem_toFinset.mpr hmem)
  · rintro ⟨j, rfl⟩
    exact Multiset.count_pos.mp (by rw [count_roots_charpoly_pathEigenvalue]; omega)

/-- The distinct real spectrum `(pathGraph n).spectrumMultiset.toFinset` equals
`Finset.univ.image (pathEigenvalue n)`. -/
theorem spectrumMultiset_toFinset_pathGraph (n : ℕ) :
    (pathGraph n).spectrumMultiset.toFinset = Finset.univ.image (pathEigenvalue n) := by
  ext θ
  rw [spectrumMultiset_def, Multiset.mem_toFinset, mem_roots_charpoly_pathGraph_iff,
    Finset.mem_image]
  simp

/-- Explicit rank-one formula for the `(u, v)` entry of the spectral projection of `pathGraph n`
at `pathEigenvalue n j`. -/
theorem spectralProj_pathEigenvalue_apply (n : ℕ) (j u v : Fin n) :
    (pathGraph n).spectralProj (pathEigenvalue n j) u v =
      (2 / ((n : ℝ) + 1)) *
        Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
        Real.sin (((j.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  have hne : (⇑(pathSinVec n j) : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have hdot := dotProduct_pathSinVec n j j; simp [h0] at hdot
  rw [(pathGraph n).spectralProj_apply_of_finrank_eq_one
    (finrank_adjEuclideanEigenspace_pathEigenvalue n j) hne (adjMatrix_mulVec_pathSinVec n j) u v]
  have hdot : ⇑(pathSinVec n j) ⬝ᵥ ⇑(pathSinVec n j) = 1 := by
    simpa using dotProduct_pathSinVec n j j
  rw [hdot, div_one, pathSinVec_apply, pathSinVec_apply]
  have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  linear_combination
    Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
      Real.sin (((j.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) * hsq

/-- Outside `Set.range (pathEigenvalue n)`, `(pathGraph n).spectralProj θ` vanishes. -/
theorem spectralProj_pathGraph_eq_zero_of_notMem_range {n : ℕ} {θ : ℝ}
    (hθ : θ ∉ Set.range (pathEigenvalue n)) :
    (pathGraph n).spectralProj θ = 0 := by
  refine (pathGraph n).spectralProj_eq_zero_of_notMem ?_
  rwa [Multiset.mem_toFinset, mem_roots_charpoly_pathGraph_iff]

/-- Reflection parity of `(pathGraph n).spectralProj (pathEigenvalue n j)` in the second vertex:
replacing `v` by `v.rev` multiplies the entry by `(-1) ^ j.1`. -/
theorem spectralProj_pathEigenvalue_rev_right (n : ℕ) (j u v : Fin n) :
    (pathGraph n).spectralProj (pathEigenvalue n j) u v.rev =
      (-1 : ℝ) ^ j.val * (pathGraph n).spectralProj (pathEigenvalue n j) u v := by
  rw [spectralProj_pathEigenvalue_apply, spectralProj_pathEigenvalue_apply, sin_pathAngle_rev]
  ring

/-- Antidiagonal-to-diagonal reflection identity for path spectral projections:
`E_j(u, u.rev) = (-1) ^ j.1 * E_j(u, u)`. -/
theorem spectralProj_pathEigenvalue_self_rev (n : ℕ) (j u : Fin n) :
    (pathGraph n).spectralProj (pathEigenvalue n j) u u.rev =
      (-1 : ℝ) ^ j.val * (pathGraph n).spectralProj (pathEigenvalue n j) u u :=
  spectralProj_pathEigenvalue_rev_right n j u u

/-- Reversing the eigenvalue index `j ↦ j.rev` preserves diagonal entries of `spectralProj`. -/
theorem spectralProj_pathEigenvalue_rev_diag (n : ℕ) (j u : Fin n) :
    (pathGraph n).spectralProj (pathEigenvalue n j.rev) u u =
      (pathGraph n).spectralProj (pathEigenvalue n j) u u := by
  have hmul (a b : Fin n) :
      ((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
        ((b.val : ℝ) + 1) * ((a.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by ring
  rw [spectralProj_pathEigenvalue_apply, spectralProj_pathEigenvalue_apply, hmul j.rev u,
    sin_pathAngle_rev, hmul u j]
  have hsign : ((-1 : ℝ) ^ u.val) ^ 2 = 1 := by simp [← pow_mul]
  linear_combination
    (2 / ((n : ℝ) + 1) *
      Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
      Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) * hsign

/-- Arithmetic divisibility criterion for vertex eigenvalue support in `pathGraph n`:
`pathEigenvalue n j ∈ (pathGraph n).eigenvalueSupport u ↔ ¬ (n + 1) ∣ (j.1 + 1) * (u.1 + 1)`. -/
theorem pathEigenvalue_mem_eigenvalueSupport_iff (n : ℕ) (j u : Fin n) :
    pathEigenvalue n j ∈ (pathGraph n).eigenvalueSupport u ↔
      ¬ (n + 1) ∣ (j.val + 1) * (u.val + 1) := by
  rw [(pathGraph n).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    spectralProj_pathEigenvalue_apply]
  refine not_congr ?_
  have hc_ne : (2 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  set s := Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hzero_iff : 2 / ((n : ℝ) + 1) * s * s = 0 ↔ s = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp h).elim (fun hs ↦ (mul_eq_zero.mp hs).resolve_left hc_ne) id,
      fun hs ↦ by simp [hs]⟩
  rw [hzero_iff]; dsimp [s]; rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (k : ℝ) * ((n : ℝ) + 1) * Real.pi =
        ((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi := by
      have h1 := congrArg (· * ((n : ℝ) + 1)) hk
      rw [div_mul_cancel₀ _ hn_ne] at h1
      linarith
    have hreal : (k : ℝ) * ((n : ℝ) + 1) = ((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) :=
      mul_right_cancel₀ Real.pi_ne_zero hmul
    have hint : ((n + 1 : ℕ) : ℤ) * k = (((j.val + 1) * (u.val + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : ((n : ℝ) + 1) * (k : ℝ) = ((j.val : ℝ) + 1) * ((u.val : ℝ) + 1))
    exact Int.natCast_dvd_natCast.mp ⟨k, hint.symm⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hqR : ((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) = ((n : ℝ) + 1) * (q : ℝ) := by
      exact_mod_cast hq
    rw [hqR]; push_cast; field_simp [hn_ne]

/-- The endpoint `0` of `pathGraph n` (`0 < n`) has full eigenvalue support equal to the entire
spectrum `Finset.univ.image (pathEigenvalue n)`. -/
theorem eigenvalueSupport_pathGraph_zero {n : ℕ} (hn : 0 < n) :
    (pathGraph n).eigenvalueSupport ⟨0, hn⟩ = Finset.univ.image (pathEigenvalue n) := by
  ext θ
  constructor
  · intro hθ
    have hsub := (pathGraph n).eigenvalueSupport_subset_roots ⟨0, hn⟩ hθ
    rwa [← spectrumMultiset_def, spectrumMultiset_toFinset_pathGraph] at hsub
  · intro hθ
    rcases Finset.mem_image.mp hθ with ⟨j, _, rfl⟩
    rw [pathEigenvalue_mem_eigenvalueSupport_iff]
    intro hdvd
    have hjlt := j.isLt
    dsimp at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Vanishing criterion for the spectral projection of a vertex-pair difference state
`e_u - e_v` on `pathGraph n`: `E_j (e_u - e_v) = 0` iff the `j`-th standing wave takes equal
values at `u` and `v`. -/
theorem spectralProj_pathEigenvalue_mulVec_sub_single_eq_zero_iff (n : ℕ) (j u v : Fin n) :
    (pathGraph n).spectralProj (pathEigenvalue n j) *ᵥ (Pi.single u 1 - Pi.single v 1) = 0 ↔
      Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
        Real.sin (((j.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  constructor
  · intro h
    have hw0 := congrFun h ⟨0, j.pos⟩
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
      spectralProj_pathEigenvalue_apply, spectralProj_pathEigenvalue_apply] at hw0
    simp only [Nat.cast_zero, zero_add, mul_one] at hw0
    have hc_ne : (2 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    have hsin0_ne : Real.sin (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (pathAngle_pos j) (pathAngle_lt_pi j)).ne'
    have hfac :
        (2 / ((n : ℝ) + 1)) * Real.sin (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
          (Real.sin (((j.val : ℝ) + 1) * ((u.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) -
            Real.sin (((j.val : ℝ) + 1) * ((v.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc_ne hsin0_ne))
  · intro hsin
    funext w
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
      spectralProj_pathEigenvalue_apply, spectralProj_pathEigenvalue_apply, hsin, sub_self]

/-- Entrywise expansion of `(pathGraph n).quantumWalk t u v` indexed directly over `Fin n`. -/
theorem quantumWalk_pathGraph_apply (n : ℕ) (t : ℝ) (u v : Fin n) :
    (pathGraph n).quantumWalk t u v =
      ∑ j : Fin n,
        Complex.exp (Complex.I * (t : ℂ) * (pathEigenvalue n j : ℂ)) *
          ((pathGraph n).spectralProj (pathEigenvalue n j) u v : ℂ) := by
  rw [(pathGraph n).quantumWalk_apply_eq_sum_spectralProj, spectrumMultiset_toFinset_pathGraph,
    Finset.sum_image fun i _ j _ hij ↦ pathEigenvalue_injective n hij]

/-- Action of `G.quantumWalk t` on a real adjacency eigenvector `v : V → ℝ` lifted to `V → ℂ`. -/
theorem quantumWalk_mulVec_of_adjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {v : V → ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = θ • v) (t : ℝ) :
    G.quantumWalk t *ᵥ (fun u ↦ (v u : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • (fun u ↦ (v u : ℂ)) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [show (fun u : V ↦ (((0 : V → ℝ) u : ℝ) : ℂ)) = 0 by funext; simp]
    simp
  · have hmem : θ ∈ G.spectrumMultiset.toFinset := by
      rw [spectrumMultiset_def]
      by_contra hnot
      have hbot := (G.adjEuclideanEigenspace_eq_bot_iff θ).mpr hnot
      have hx : WithLp.toLp 2 v ∈ G.adjEuclideanEigenspace θ :=
        (G.mem_adjEuclideanEigenspace_iff θ _).mpr hv
      rw [hbot, Submodule.mem_bot] at hx
      exact hv0 (funext fun u ↦ congrArg (fun y : EuclideanSpace ℝ V ↦ y u) hx)
    have hmap_mulVec (μ : ℝ) :
        (G.spectralProj μ).map Complex.ofRealHom *ᵥ (fun u ↦ (v u : ℂ)) =
          fun u ↦ ((G.spectralProj μ *ᵥ v) u : ℂ) := by
      funext u; simp [Matrix.mulVec, dotProduct]
    rw [G.quantumWalk_eq_sum_spectralProj, Matrix.sum_mulVec, Finset.sum_eq_single θ]
    · rw [Matrix.smul_mulVec, hmap_mulVec, G.spectralProj_mulVec_eq_self hv]
    · intro μ _ hne
      rw [Matrix.smul_mulVec, hmap_mulVec, ← G.spectralProj_mulVec_eq_self hv,
        Matrix.mulVec_mulVec, G.spectralProj_mul_spectralProj_of_ne hne, Matrix.zero_mulVec,
        show (fun u : V ↦ (((0 : V → ℝ) u : ℝ) : ℂ)) = 0 by funext; simp, smul_zero]
    · exact fun hnot ↦ absurd hmem hnot

end PathProjectionsAndSupport

/-! ### 3. Concrete State-Transfer and Fractional-Revival Classifications -/

section SmallPathsAndCycleFour

private lemma pathEigenvalue_three_zero : pathEigenvalue 3 0 = Real.sqrt 2 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  rw [show ((0 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  ring

private lemma pathEigenvalue_three_one : pathEigenvalue 3 1 = 0 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((1 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    mul_zero]

private lemma pathEigenvalue_three_two : pathEigenvalue 3 2 = -Real.sqrt 2 := by
  have hrev : (2 : Fin 3) = (0 : Fin 3).rev := by decide
  rw [hrev, pathEigenvalue_rev, pathEigenvalue_three_zero]

private lemma exp_neg_pi_mul_I : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- On `pathGraph 3`, at time `π / √2` the quantum walk transfers `e_0` to `-e_2`. -/
theorem quantumWalk_pathGraph_three_mulVec_single_zero :
    (pathGraph 3).quantumWalk (Real.pi / Real.sqrt 2) *ᵥ Pi.single 0 1 =
      (-1 : ℂ) • Pi.single 2 1 := by
  rw [(pathGraph 3).quantumWalk_mulVec_single_eq_smul_iff]
  refine ⟨?_, by simp⟩
  have h2rev : (2 : Fin 3) = (0 : Fin 3).rev := by decide
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hexp0 :
      Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (pathEigenvalue 3 0 : ℂ)) = -1 := by
    rw [pathEigenvalue_three_zero,
      show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hsqrt],
      Complex.exp_pi_mul_I]
  have hexp1 :
      Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (pathEigenvalue 3 1 : ℂ)) = 1 := by
    rw [pathEigenvalue_three_one]; simp
  have hexp2 :
      Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (pathEigenvalue 3 2 : ℂ)) = -1 := by
    rw [pathEigenvalue_three_two,
      show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.sqrt 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * Complex.I by push_cast; field_simp [hsqrt],
      exp_neg_pi_mul_I]
  have hE00 : (pathGraph 3).spectralProj (pathEigenvalue 3 0) 0 0 = 1 / 4 := by
    rw [spectralProj_pathEigenvalue_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
    rw [show ((0 : ℝ) + 1) * ((0 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 4 by ring,
      Real.sin_pi_div_four]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hE0 : (pathGraph 3).spectralProj (pathEigenvalue 3 0) 0 2 = 1 / 4 := by
    conv_lhs => rw [h2rev]
    rw [spectralProj_pathEigenvalue_self_rev, hE00]; norm_num
  have hE1 : (pathGraph 3).spectralProj (pathEigenvalue 3 1) 0 2 = -(1 / 2) := by
    conv_lhs => rw [show (2 : Fin 3) = (0 : Fin 3).rev from h2rev]
    rw [spectralProj_pathEigenvalue_self_rev, spectralProj_pathEigenvalue_apply]
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    rw [show ((1 : ℝ) + 1) * ((0 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num
  have hE2 : (pathGraph 3).spectralProj (pathEigenvalue 3 2) 0 2 = 1 / 4 := by
    have hE20 : (pathGraph 3).spectralProj (pathEigenvalue 3 2) 0 0 = 1 / 4 := by
      rw [h2rev, spectralProj_pathEigenvalue_rev_diag, hE00]
    change (pathGraph 3).spectralProj (pathEigenvalue 3 2) 0 (Fin.rev 0) = 1 / 4
    rw [spectralProj_pathEigenvalue_self_rev, hE20]; norm_num
  rw [quantumWalk_pathGraph_apply, Fin.sum_univ_three, hexp0, hexp1, hexp2, hE0, hE1, hE2]
  norm_num

/-- **Perfect state transfer on `pathGraph 3`**: PST occurs between endpoints `0` and `2` at time
`π / √2`. -/
theorem hasPerfectStateTransferAt_pathGraph_three :
    (pathGraph 3).HasPerfectStateTransferAt 0 2 (Real.pi / Real.sqrt 2) := by
  rw [hasPerfectStateTransferAt_def]
  exact ⟨by decide, by positivity, -1, by simp, quantumWalk_pathGraph_three_mulVec_single_zero⟩

/-- `pathGraph 3` admits perfect state transfer between `0` and `2`. -/
theorem hasPerfectStateTransfer_pathGraph_three :
    (pathGraph 3).HasPerfectStateTransfer 0 2 := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨Real.pi / Real.sqrt 2, hasPerfectStateTransferAt_pathGraph_three⟩

/-- On `pathGraph 3`, at time `π / √2` the center vertex `1` returns with phase `-1`. -/
theorem quantumWalk_pathGraph_three_mulVec_single_one :
    (pathGraph 3).quantumWalk (Real.pi / Real.sqrt 2) *ᵥ Pi.single 1 1 =
      (-1 : ℂ) • Pi.single 1 1 := by
  rw [(pathGraph 3).quantumWalk_mulVec_single_eq_smul_iff]
  refine ⟨?_, by simp⟩
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hexp0 :
      Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (pathEigenvalue 3 0 : ℂ)) = -1 := by
    rw [pathEigenvalue_three_zero,
      show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hsqrt],
      Complex.exp_pi_mul_I]
  have hexp2 :
      Complex.exp (Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
        (pathEigenvalue 3 2 : ℂ)) = -1 := by
    rw [pathEigenvalue_three_two,
      show Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.sqrt 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * Complex.I by push_cast; field_simp [hsqrt],
      exp_neg_pi_mul_I]
  have hE0 : (pathGraph 3).spectralProj (pathEigenvalue 3 0) 1 1 = 1 / 2 := by
    rw [spectralProj_pathEigenvalue_apply]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((0 : ℝ) + 1) * ((1 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num
  have hE1 : (pathGraph 3).spectralProj (pathEigenvalue 3 1) 1 1 = 0 := by
    rw [spectralProj_pathEigenvalue_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((1 : ℝ) + 1) * ((1 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi by ring, Real.sin_pi]
    norm_num
  have hE2 : (pathGraph 3).spectralProj (pathEigenvalue 3 2) 1 1 = 1 / 2 := by
    have h2rev : (2 : Fin 3) = (0 : Fin 3).rev := by decide
    rw [h2rev, spectralProj_pathEigenvalue_rev_diag, hE0]
  rw [quantumWalk_pathGraph_apply, Fin.sum_univ_three, hexp0, hexp2, hE0, hE1, hE2]
  norm_num

/-- The center vertex `1` of `pathGraph 3` is periodic at time `π / √2`. -/
theorem isPeriodicAt_pathGraph_three_one :
    (pathGraph 3).IsPeriodicAt 1 (Real.pi / Real.sqrt 2) := by
  rw [isPeriodicAt_def]
  exact ⟨by positivity, -1, by simp, quantumWalk_pathGraph_three_mulVec_single_one⟩

private lemma pathEigenvalue_four_zero : pathEigenvalue 4 0 = (Real.sqrt 5 + 1) / 2 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  rw [show ((0 : ℝ) + 1) * Real.pi / (4 + 1) = Real.pi / 5 by ring, Real.cos_pi_div_five]
  ring

private lemma pathEigenvalue_four_one : pathEigenvalue 4 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((1 : ℝ) + 1) * Real.pi / (4 + 1) = 2 * (Real.pi / 5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma pathEigenvalue_four_two : pathEigenvalue 4 2 = -(Real.sqrt 5 - 1) / 2 := by
  have hrev : (2 : Fin 4) = (1 : Fin 4).rev := by decide
  rw [hrev, pathEigenvalue_rev, pathEigenvalue_four_one]; ring

private lemma pathEigenvalue_four_three : pathEigenvalue 4 3 = -(Real.sqrt 5 + 1) / 2 := by
  have hrev : (3 : Fin 4) = (0 : Fin 4).rev := by decide
  rw [hrev, pathEigenvalue_rev, pathEigenvalue_four_zero]; ring

/-- **Proper fractional revival on `pathGraph 4`**: at time `2π / √5`, the quantum walk from
endpoint `0` revives on `{0, 3}` with amplitudes `-cos (π / √5)` at `0` and `-i sin (π / √5)`
at `3`. -/
theorem hasProperFractionalRevivalWithAt_pathGraph_four :
    ((pathGraph 4).adjMatrix ℝ).HasProperFractionalRevivalWithAt 0 3
      (-Complex.cos (Real.pi / Real.sqrt 5))
      (-Complex.I * Complex.sin (Real.pi / Real.sqrt 5))
      (2 * Real.pi / Real.sqrt 5) := by
  rw [Matrix.hasProperFractionalRevivalWithAt_def,
    Matrix.hasFractionalRevivalWithAt_iff_entries
      ((pathGraph 4).isHermitian_adjMatrix (R := ℝ)),
    SimpleGraph.adjMatrix_quantumWalk]
  set θ : ℝ := Real.pi / Real.sqrt 5
  have hθC : (Real.pi : ℂ) / (Real.sqrt 5 : ℂ) = (θ : ℂ) := by dsimp [θ]; push_cast; rfl
  rw [hθC]
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5)]
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hsqrt5_pos
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hsqrt5_pos]; nlinarith [Real.pi_pos]
  have hsin_ne : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hsqrtC : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt5_pos.ne'
  set τ : ℝ := 2 * Real.pi / Real.sqrt 5
  have hexp0 :
      Complex.exp (Complex.I * (τ : ℂ) * (pathEigenvalue 4 0 : ℂ)) =
        -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [pathEigenvalue_four_zero,
      show Complex.I * (τ : ℂ) * (((Real.sqrt 5 + 1) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + Complex.I * (θ : ℂ) by
        dsimp [τ, θ]; push_cast; field_simp [hsqrtC],
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hexp1 :
      Complex.exp (Complex.I * (τ : ℂ) * (pathEigenvalue 4 1 : ℂ)) =
        -Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [pathEigenvalue_four_one,
      show Complex.I * (τ : ℂ) * (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + -(Complex.I * (θ : ℂ)) by
        dsimp [τ, θ]; push_cast; field_simp [hsqrtC]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hexp2 :
      Complex.exp (Complex.I * (τ : ℂ) * (pathEigenvalue 4 2 : ℂ)) =
        -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [pathEigenvalue_four_two,
      show Complex.I * (τ : ℂ) * ((-(Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * Complex.I + Complex.I * (θ : ℂ) by
        dsimp [τ, θ]; push_cast; field_simp [hsqrtC]; ring,
      Complex.exp_add, exp_neg_pi_mul_I, neg_one_mul]
  have hexp3 :
      Complex.exp (Complex.I * (τ : ℂ) * (pathEigenvalue 4 3 : ℂ)) =
        -Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [pathEigenvalue_four_three,
      show Complex.I * (τ : ℂ) * ((-(Real.sqrt 5 + 1) / 2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * Complex.I + -(Complex.I * (θ : ℂ)) by
        dsimp [τ, θ]; push_cast; field_simp [hsqrtC]; ring,
      Complex.exp_add, exp_neg_pi_mul_I, neg_one_mul]
  set p0 : ℝ := (pathGraph 4).spectralProj (pathEigenvalue 4 0) 0 0
  set p1 : ℝ := (pathGraph 4).spectralProj (pathEigenvalue 4 1) 0 0
  have hE2_diag : (pathGraph 4).spectralProj (pathEigenvalue 4 2) 0 0 = p1 := by
    have h2 : (2 : Fin 4) = (1 : Fin 4).rev := by decide
    rw [h2, spectralProj_pathEigenvalue_rev_diag]
  have hE3_diag : (pathGraph 4).spectralProj (pathEigenvalue 4 3) 0 0 = p0 := by
    have h3 : (3 : Fin 4) = (0 : Fin 4).rev := by decide
    rw [h3, spectralProj_pathEigenvalue_rev_diag]
  have hsum_half : p0 + p1 = 1 / 2 := by
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0)
      (pathGraph 4).sum_spectralProj_eq_one
    rw [← spectrumMultiset_def, spectrumMultiset_toFinset_pathGraph,
      Finset.sum_image fun i _ j _ hij ↦ pathEigenvalue_injective 4 hij] at h1
    simp only [Matrix.sum_apply, Matrix.one_apply_eq, Fin.sum_univ_four] at h1
    change p0 + p1 + (pathGraph 4).spectralProj (pathEigenvalue 4 2) 0 0 +
      (pathGraph 4).spectralProj (pathEigenvalue 4 3) 0 0 = 1 at h1
    rw [hE2_diag, hE3_diag] at h1
    linarith
  have hsumC : (p0 : ℂ) + (p1 : ℂ) = 1 / 2 := by
    simpa using congrArg ((↑) : ℝ → ℂ) hsum_half
  have hE0_off : (pathGraph 4).spectralProj (pathEigenvalue 4 0) 0 3 = p0 := by
    change (pathGraph 4).spectralProj (pathEigenvalue 4 0) 0 (Fin.rev 0) = p0
    rw [spectralProj_pathEigenvalue_self_rev]; simp [p0]
  have hE1_off : (pathGraph 4).spectralProj (pathEigenvalue 4 1) 0 3 = -p1 := by
    change (pathGraph 4).spectralProj (pathEigenvalue 4 1) 0 (Fin.rev 0) = -p1
    rw [spectralProj_pathEigenvalue_self_rev]; simp [p1]
  have hE2_off : (pathGraph 4).spectralProj (pathEigenvalue 4 2) 0 3 = p1 := by
    change (pathGraph 4).spectralProj (pathEigenvalue 4 2) 0 (Fin.rev 0) = p1
    rw [spectralProj_pathEigenvalue_self_rev, hE2_diag]; simp
  have hE3_off : (pathGraph 4).spectralProj (pathEigenvalue 4 3) 0 3 = -p0 := by
    change (pathGraph 4).spectralProj (pathEigenvalue 4 3) 0 (Fin.rev 0) = -p0
    rw [spectralProj_pathEigenvalue_self_rev, hE3_diag]; norm_num
  refine ⟨⟨by decide, by positivity, ?_, ?_, ?_⟩,
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsin_ne⟩
  · rw [quantumWalk_pathGraph_apply, Fin.sum_univ_four, hexp0, hexp1, hexp2, hexp3, hE2_diag,
      hE3_diag]
    change -Complex.exp (Complex.I * (θ : ℂ)) * (p0 : ℂ) +
        -Complex.exp (-(Complex.I * (θ : ℂ))) * (p1 : ℂ) +
        -Complex.exp (Complex.I * (θ : ℂ)) * (p1 : ℂ) +
        -Complex.exp (-(Complex.I * (θ : ℂ))) * (p0 : ℂ) = -Complex.cos (θ : ℂ)
    rw [Complex.cos, show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
      show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring]
    linear_combination
      (-(Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))))) * hsumC
  · rw [quantumWalk_pathGraph_apply, Fin.sum_univ_four, hexp0, hexp1, hexp2, hexp3, hE0_off,
      hE1_off, hE2_off, hE3_off]
    rw [Complex.sin, show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
      show -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by ring]
    push_cast
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    linear_combination
      (-2 * (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))))) * hsumC
  · rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_neg, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, Real.cos_sq_add_sin_sq]

/-- Endpoints `0` and `3` of `pathGraph 4` exhibit proper vertex fractional revival. -/
theorem hasProperFractionalRevival_pathGraph_four :
    ((pathGraph 4).adjMatrix ℝ).HasProperFractionalRevival 0 3 := by
  rw [Matrix.hasProperFractionalRevival_def]
  simp_rw [Matrix.hasProperFractionalRevivalAt_def]
  exact ⟨2 * Real.pi / Real.sqrt 5, _, _, hasProperFractionalRevivalWithAt_pathGraph_four⟩

/-- No vertex of `pathGraph 4` is periodic at any time `τ` (by Godsil's ratio condition and
irrationality of `√5`). -/
theorem not_isPeriodicAt_pathGraph_four (u : Fin 4) (τ : ℝ) :
    ¬ (pathGraph 4).IsPeriodicAt u τ := by
  intro hper
  have hmem (j : Fin 4) : pathEigenvalue 4 j ∈ (pathGraph 4).eigenvalueSupport u := by
    rw [pathEigenvalue_mem_eigenvalueSupport_iff]
    fin_cases j <;> fin_cases u <;> decide
  have hne : pathEigenvalue 4 0 ≠ pathEigenvalue 4 1 :=
    (pathEigenvalue_injective 4).ne (by decide)
  obtain ⟨q, hq⟩ :=
    hper.ratio_mem_range_ratCast (hmem 0) (hmem 3) (hmem 0) (hmem 1) hne
  rw [pathEigenvalue_four_zero, pathEigenvalue_four_three, pathEigenvalue_four_one] at hq
  have hsimp :
      ((Real.sqrt 5 + 1) / 2 - -(Real.sqrt 5 + 1) / 2) /
          ((Real.sqrt 5 + 1) / 2 - (Real.sqrt 5 - 1) / 2) =
        Real.sqrt 5 + 1 := by ring
  rw [hsimp] at hq
  have hirr : Irrational (Real.sqrt (5 : ℕ)) :=
    (by decide : Nat.Prime 5).irrational_sqrt
  exact hirr ⟨q - 1, by push_cast; linarith⟩

/-- **No perfect state transfer on `pathGraph 4`**: no pair of vertices in `pathGraph 4` admits
perfect state transfer. -/
theorem not_hasPerfectStateTransfer_pathGraph_four (u v : Fin 4) :
    ¬ (pathGraph 4).HasPerfectStateTransfer u v := by
  rw [hasPerfectStateTransfer_def]
  rintro ⟨τ, hτ⟩
  exact not_isPeriodicAt_pathGraph_four u (2 * τ) hτ.isPeriodicAt_two_mul

private lemma pathEigenvalue_five_zero : pathEigenvalue 5 0 = Real.sqrt 3 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  rw [show ((0 : ℝ) + 1) * Real.pi / (5 + 1) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  ring

private lemma pathEigenvalue_five_one : pathEigenvalue 5 1 = 1 := by
  rw [pathEigenvalue_apply]
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((1 : ℝ) + 1) * Real.pi / (5 + 1) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  norm_num

private lemma pathEigenvalue_five_three : pathEigenvalue 5 3 = -1 := by
  have hrev : (3 : Fin 5) = (1 : Fin 5).rev := by decide
  rw [hrev, pathEigenvalue_rev, pathEigenvalue_five_one]

private lemma pathEigenvalue_five_four : pathEigenvalue 5 4 = -Real.sqrt 3 := by
  have hrev : (4 : Fin 5) = (0 : Fin 5).rev := by decide
  rw [hrev, pathEigenvalue_rev, pathEigenvalue_five_zero]

/-- **No perfect state transfer on `pathGraph 5`**: no pair of vertices in `pathGraph 5` admits
perfect state transfer. -/
theorem not_hasPerfectStateTransfer_pathGraph_five (u v : Fin 5) :
    ¬ (pathGraph 5).HasPerfectStateTransfer u v := by
  intro hpst
  by_cases hu2 : u = 2
  · subst hu2
    have hfix := hpst.hasPrettyGoodStateTransfer.aut_eq_of_eq (TauCeti.pathGraphRevIso 5)
      (by rw [TauCeti.pathGraphRevIso_apply]; decide)
    rw [TauCeti.pathGraphRevIso_apply] at hfix
    have hv2 : v = 2 := by fin_cases v <;> simp at hfix ⊢
    rw [hasPerfectStateTransfer_def] at hpst
    obtain ⟨_, hτ⟩ := hpst
    rw [hasPerfectStateTransferAt_def] at hτ
    exact hτ.1 hv2.symm
  · have hmem0 : pathEigenvalue 5 0 ∈ (pathGraph 5).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff]; fin_cases u <;> simp_all
    have hmem1 : pathEigenvalue 5 1 ∈ (pathGraph 5).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff]; fin_cases u <;> simp_all
    have hmem3 : pathEigenvalue 5 3 ∈ (pathGraph 5).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff]; fin_cases u <;> simp_all
    have hmem4 : pathEigenvalue 5 4 ∈ (pathGraph 5).eigenvalueSupport u := by
      rw [pathEigenvalue_mem_eigenvalueSupport_iff]; fin_cases u <;> simp_all
    have hne : pathEigenvalue 5 1 ≠ pathEigenvalue 5 3 :=
      (pathEigenvalue_injective 5).ne (by decide)
    obtain ⟨q, hq⟩ := hpst.ratio_mem_range_ratCast hmem0 hmem4 hmem1 hmem3 hne
    rw [pathEigenvalue_five_zero, pathEigenvalue_five_four, pathEigenvalue_five_one,
      pathEigenvalue_five_three] at hq
    have hsimp : (Real.sqrt 3 - -Real.sqrt 3) / (1 - -1) = Real.sqrt 3 := by ring
    rw [hsimp] at hq
    exact (by decide : Nat.Prime 3).irrational_sqrt ⟨q, hq⟩

private def cycleFourShiftIso : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight (1 : Fin 4)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- **Perfect state transfer on `cycleGraph 4` (`0` to `2`)**: PST occurs between antipodal
vertices `0` and `2` at time `π / 2` (with phase `-1`). -/
theorem hasPerfectStateTransferAt_cycleGraph_four_zero_two :
    (cycleGraph 4).HasPerfectStateTransferAt 0 2 (Real.pi / 2) := by
  rw [hasPerfectStateTransferAt_def]
  refine ⟨by decide, by positivity, -1, by simp, ?_⟩
  let vPosZ : Fin 4 → ℤ := ![1, 1, 1, 1]
  let vNegZ : Fin 4 → ℤ := ![1, -1, 1, -1]
  let vZeroZ : Fin 4 → ℤ := ![1, 0, -1, 0]
  let vPos : Fin 4 → ℝ := fun u ↦ (vPosZ u : ℝ)
  let vNeg : Fin 4 → ℝ := fun u ↦ (vNegZ u : ℝ)
  let vZero : Fin 4 → ℝ := fun u ↦ (vZeroZ u : ℝ)
  have hlift {v : Fin 4 → ℤ} {k : ℤ} (h : (cycleGraph 4).adjMatrix ℤ *ᵥ v = k • v) :
      (cycleGraph 4).adjMatrix ℝ *ᵥ (fun u ↦ (v u : ℝ)) = (k : ℝ) • (fun u ↦ (v u : ℝ)) := by
    funext i
    have hi := congrArg ((↑) : ℤ → ℝ) (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply] using hi
  have hPos : (cycleGraph 4).adjMatrix ℝ *ᵥ vPos = (2 : ℝ) • vPos := by
    simpa [vPos] using hlift (v := vPosZ) (k := 2) (by decide)
  have hNeg : (cycleGraph 4).adjMatrix ℝ *ᵥ vNeg = (-2 : ℝ) • vNeg := by
    simpa [vNeg] using hlift (v := vNegZ) (k := -2) (by decide)
  have hZero : (cycleGraph 4).adjMatrix ℝ *ᵥ vZero = (0 : ℝ) • vZero := by
    simpa [vZero] using hlift (v := vZeroZ) (k := 0) (by decide)
  have he0 :
      (Pi.single (0 : Fin 4) 1 : Fin 4 → ℂ) =
        (1 / 4 : ℂ) • (fun u ↦ (vPos u : ℂ)) +
          (1 / 4 : ℂ) • (fun u ↦ (vNeg u : ℂ)) +
          (1 / 2 : ℂ) • (fun u ↦ (vZero u : ℂ)) := by
    funext i; fin_cases i <;> simp [vPos, vNeg, vZero, vPosZ, vNegZ, vZeroZ] <;> norm_num
  rw [he0, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul,
    quantumWalk_mulVec_of_adjMatrix_mulVec (cycleGraph 4) hPos,
    quantumWalk_mulVec_of_adjMatrix_mulVec (cycleGraph 4) hNeg,
    quantumWalk_mulVec_of_adjMatrix_mulVec (cycleGraph 4) hZero]
  have hexpPos :
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hexpNeg :
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ) =
        -(Real.pi : ℂ) * Complex.I by push_cast; ring,
      exp_neg_pi_mul_I]
  have hexpZero :
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [hexpPos, hexpNeg, hexpZero]
  funext i; fin_cases i <;> simp [vPos, vNeg, vZero, vPosZ, vNegZ, vZeroZ] <;> norm_num

/-- **Perfect state transfer on `cycleGraph 4` (`1` to `3`)**: PST occurs between antipodal
vertices `1` and `3` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_cycleGraph_four_one_three :
    (cycleGraph 4).HasPerfectStateTransferAt 1 3 (Real.pi / 2) :=
  (cycleFourShiftIso.hasPerfectStateTransferAt_iff 0 2 (Real.pi / 2)).mpr
    hasPerfectStateTransferAt_cycleGraph_four_zero_two

/-- `cycleGraph 4` admits perfect state transfer between `0` and `2`. -/
theorem hasPerfectStateTransfer_cycleGraph_four_zero_two :
    (cycleGraph 4).HasPerfectStateTransfer 0 2 := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨Real.pi / 2, hasPerfectStateTransferAt_cycleGraph_four_zero_two⟩

/-- `cycleGraph 4` admits perfect state transfer between `1` and `3`. -/
theorem hasPerfectStateTransfer_cycleGraph_four_one_three :
    (cycleGraph 4).HasPerfectStateTransfer 1 3 := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨Real.pi / 2, hasPerfectStateTransferAt_cycleGraph_four_one_three⟩

end SmallPathsAndCycleFour

end SimpleGraph
