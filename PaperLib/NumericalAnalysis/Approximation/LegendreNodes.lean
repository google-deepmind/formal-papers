/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

/-!
# Classical Gauss--Legendre Nodes, Symmetry, and Colatitude Grids

This module develops classical Gauss--Legendre nodes on `(-1, 1)` in strictly decreasing spectral
order, proves root uniqueness for `Polynomial.legendre`, establishes antipodal reflection symmetry,
origin parity, and upper-half positivity, constructs the `(n + 1)`-point nonnegative radial
Gauss--Legendre half-grids on `[0, 1)` with injective squared nodes, and defines spherical
colatitude grids `θ_j = arccos(z_j) ∈ (0, π)` together with low-degree closed forms. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.legendreNode`: classical degree-`n` Gauss--Legendre nodes in `(-1, 1)` in
  strictly decreasing order.
* `PaperLib.Polynomial.legendreHalfNode`: `(n + 1)`-point nonnegative Gauss--Legendre radial
  half-grid on `[0, 1)` with optional origin inclusion.
* `PaperLib.Polynomial.legendreColatitudeNode`: spherical Gauss--Legendre colatitude nodes
  `θ_j = arccos(z_j) ∈ (0, π)`.

## Main results

* `PaperLib.Polynomial.strictAnti_legendreNode`, `PaperLib.Polynomial.legendreNode_mem_Ioo`,
  `PaperLib.Polynomial.eval_legendre_legendreNode`,
  `PaperLib.Polynomial.eq_legendreNode_of_strictAnti_roots`,
  `PaperLib.Polynomial.existsUnique_strictAnti_roots_legendre`: strict decreasing separation,
  root property, and unique characterization of the roots of `Polynomial.legendre n`.
* `PaperLib.Polynomial.legendreNode_rev`, `PaperLib.Polynomial.legendreNode_two_mul_add_one_mid`,
  `PaperLib.Polynomial.legendreNode_two_mul_ne_zero`,
  `PaperLib.Polynomial.legendreNode_pos_of_two_mul_lt`,
  `PaperLib.Polynomial.legendreNode_nonneg_of_two_mul_lt`: antipodal reflection symmetry
  `z_{n - 1 - j}^{(n)} = -z_j^{(n)}`, odd-degree origin root, even-degree nonvanishing, and
  upper-half positivity/nonnegativity.
* `PaperLib.Polynomial.strictAnti_legendreHalfNode`, `PaperLib.Polynomial.legendreHalfNode_mem_Ico`,
  `PaperLib.Polynomial.legendreHalfNode_true_last`,
  `PaperLib.Polynomial.legendreHalfNode_true_pos_of_lt`,
  `PaperLib.Polynomial.legendreHalfNode_false_mem_Ioo`,
  `PaperLib.Polynomial.strictAnti_sq_legendreHalfNode`,
  `PaperLib.Polynomial.injective_sq_legendreHalfNode`,
  `PaperLib.Polynomial.zero_mem_range_legendreHalfNode_iff`: order, origin inclusion
  characterization, and squared-node injectivity for radial half-grids on `[0, 1)`.
* `PaperLib.Polynomial.strictMono_legendreColatitudeNode`,
  `PaperLib.Polynomial.legendreColatitudeNode_mem_Ioo`,
  `PaperLib.Polynomial.cos_legendreColatitudeNode`,
  `PaperLib.Polynomial.eval_legendre_cos_legendreColatitudeNode`,
  `PaperLib.Polynomial.sin_legendreColatitudeNode_pos`,
  `PaperLib.Polynomial.legendreColatitudeNode_rev`,
  `PaperLib.Polynomial.legendreColatitudeNode_two_mul_add_one_mid`: monotonicity, trigonometric
  recovery, Legendre root property, strict sine positivity, and equatorial reflection symmetry
  for colatitude nodes.
* `PaperLib.Polynomial.legendreNode_one_zero`, `PaperLib.Polynomial.legendreNode_two_zero`,
  `PaperLib.Polynomial.legendreNode_two_one`,
  `PaperLib.Polynomial.legendreHalfNode_zero_false_zero`,
  `PaperLib.Polynomial.legendreColatitudeNode_one_zero`: explicit low-degree closed-form
  benchmarks.

## References

* Gábor Szegő, *Orthogonal Polynomials*, Colloquium Publications, vol. 23, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Numerical Mathematics
  and Scientific Computation, Oxford University Press, 2004,
  `doi:10.1093/oso/9780198506720.001.0001`, ISBN 978-0-19-850672-0.
* Gene H. Golub and John H. Welsch, *Calculation of Gauss Quadrature Rules*, Mathematics of
  Computation 23 (1969), 221–230, `doi:10.1090/s0025-5718-69-99647-1`.
* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics, vol. 41, Springer-Verlag, Berlin, 2011,
  `doi:10.1007/978-3-540-71041-7`, ISBN 978-3-540-71040-0.
* Michael Chiwere, Grady B. Wright, *Barycentric interpolation formulas for the sphere and the
  disk*, arXiv:2410.05439 (2024) (source licensed under CC BY 4.0).

## Tags

Gauss--Legendre nodes, Legendre polynomials, orthogonal polynomials, colatitude grid, quadrature
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma eval_legendre_eq_shiftedLegendreReal (n : ℕ) (x : ℝ) :
    (legendre n).eval x = (Quadrature.shiftedLegendreReal n).eval ((1 - x) / 2) := by
  rw [legendre_eval, Quadrature.shiftedLegendreReal_def, aeval_def, eval₂_eq_eval_map]
  rfl

/-! ### Classical Gauss--Legendre nodes on `(-1, 1)` -/

/-- Classical degree-`n` Gauss--Legendre nodes in `(-1, 1)`, ordered strictly decreasingly
`1 > z_0 > z_1 > ... > z_{n-1} > -1` via the affine reflection `z_j = 1 - 2 * ξ_j` of the
shifted Gauss--Legendre nodes `ξ_j ∈ (0, 1)`. -/
@[expose]
noncomputable def legendreNode : (n : ℕ) → Fin n → ℝ
  | 0, j => j.elim0
  | m + 1, j => 1 - 2 * Quadrature.gaussLegendreUnitNodes m j

/-- Definitional unfolding of `PaperLib.Polynomial.legendreNode`. -/
theorem legendreNode_def (n : ℕ) (j : Fin n) :
    legendreNode n j =
      match n, j with
      | 0, j => j.elim0
      | m + 1, j => 1 - 2 * Quadrature.gaussLegendreUnitNodes m j := by
  cases n <;> rfl

/-- Successor formula
`legendreNode (m + 1) j = 1 - 2 * Quadrature.gaussLegendreUnitNodes m j`. -/
theorem legendreNode_succ (m : ℕ) (j : Fin (m + 1)) :
    legendreNode (m + 1) j = 1 - 2 * Quadrature.gaussLegendreUnitNodes m j :=
  rfl

/-- The classical degree-`n` Gauss--Legendre nodes are strictly decreasing. -/
theorem strictAnti_legendreNode (n : ℕ) : StrictAnti (legendreNode n) := by
  cases n with
  | zero => exact fun i ↦ i.elim0
  | succ m =>
    intro i j hij
    simp only [legendreNode_succ]
    linarith [Quadrature.strictMono_gaussLegendreUnitNodes m hij]

/-- The classical degree-`n` Gauss--Legendre nodes are pairwise distinct. -/
theorem injective_legendreNode (n : ℕ) : Function.Injective (legendreNode n) :=
  (strictAnti_legendreNode n).injective

/-- Every classical Gauss--Legendre node lies in the open interval `(-1, 1)`. -/
theorem legendreNode_mem_Ioo (n : ℕ) (j : Fin n) : legendreNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    simp only [legendreNode_succ, Set.mem_Ioo]
    have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo m j
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Every classical Gauss--Legendre node lies in the closed interval `[-1, 1]`. -/
theorem legendreNode_mem_Icc (n : ℕ) (j : Fin n) : legendreNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (legendreNode_mem_Ioo n j)

/-- Every classical Gauss--Legendre node `legendreNode n j` is a root of `Polynomial.legendre n`. -/
@[grind =]
theorem eval_legendre_legendreNode (n : ℕ) (j : Fin n) :
    (legendre n).eval (legendreNode n j) = 0 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [eval_legendre_eq_shiftedLegendreReal, legendreNode_succ,
      show (1 - (1 - 2 * Quadrature.gaussLegendreUnitNodes m j)) / 2 =
        Quadrature.gaussLegendreUnitNodes m j by ring]
    exact Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes m j

/-- Uniqueness characterization of `PaperLib.Polynomial.legendreNode`: any strictly decreasing
`n`-tuple of real roots of `Polynomial.legendre n` coincides with `legendreNode n`. -/
theorem eq_legendreNode_of_strictAnti_roots {n : ℕ} {z : Fin n → ℝ}
    (hanti : StrictAnti z) (hroot : ∀ j, (legendre n).eval (z j) = 0) :
    z = legendreNode n := by
  cases n with
  | zero => funext j; exact j.elim0
  | succ m =>
    let ξ : Fin (m + 1) → ℝ := fun j ↦ (1 - z j) / 2
    have hξ_mono : StrictMono ξ := fun i j hij ↦ by
      dsimp only [ξ]
      linarith [hanti hij]
    have hξ_root : ∀ j, (Quadrature.shiftedLegendreReal (m + 1)).eval (ξ j) = 0 := fun j ↦ by
      rw [← eval_legendre_eq_shiftedLegendreReal]
      exact hroot j
    have hξ_eq := Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hξ_mono hξ_root
    funext j
    have hj := congrFun hξ_eq j
    dsimp only [ξ] at hj
    rw [legendreNode_succ]
    linarith

/-- **Unique strict root separation for classical Legendre polynomials**: for every `n : ℕ`,
`Polynomial.legendre n` possesses a unique strictly decreasing `n`-tuple of roots in `(-1, 1)`. -/
theorem existsUnique_strictAnti_roots_legendre (n : ℕ) :
    ∃! z : Fin n → ℝ, StrictAnti z ∧ (∀ j, z j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ j, (legendre n).eval (z j) = 0) := by
  refine ⟨legendreNode n,
    ⟨strictAnti_legendreNode n, legendreNode_mem_Ioo n, eval_legendre_legendreNode n⟩, ?_⟩
  intro z hz
  exact eq_legendreNode_of_strictAnti_roots (z := z) hz.1 hz.2.2

/-! ### Reflection symmetry, origin parity, and nonnegative `[0, 1)` half-grid nodes -/

/-- Antipodal reflection symmetry of classical Gauss--Legendre nodes:
`z_{n - 1 - j}^{(n)} = -z_j^{(n)}`. -/
@[simp, grind =]
theorem legendreNode_rev (n : ℕ) (j : Fin n) :
    legendreNode n j.rev = -legendreNode n j := by
  have hanti : StrictAnti (fun i : Fin n ↦ -legendreNode n i.rev) := fun i k hik ↦
    neg_lt_neg (strictAnti_legendreNode n (Fin.rev_lt_rev.mpr hik))
  have hroot : ∀ i : Fin n, (legendre n).eval (-legendreNode n i.rev) = 0 := fun i ↦ by
    rw [legendre_eval_neg, eval_legendre_legendreNode, mul_zero]
  have hEq := eq_legendreNode_of_strictAnti_roots hanti hroot
  have hj := congrFun hEq j.rev
  rw [Fin.rev_rev] at hj
  exact hj.symm

/-- For odd degree `2 * k + 1`, the middle Gauss--Legendre node vanishes. -/
@[simp, grind =]
theorem legendreNode_two_mul_add_one_mid (k : ℕ) :
    legendreNode (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  set mid : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hrev : mid.rev = mid := by
    ext
    simp only [mid, Fin.val_rev]
    omega
  have h := legendreNode_rev (2 * k + 1) mid
  rw [hrev] at h
  linarith

/-- For even degree `2 * k`, no Gauss--Legendre node vanishes. -/
theorem legendreNode_two_mul_ne_zero (k : ℕ) (j : Fin (2 * k)) :
    legendreNode (2 * k) j ≠ 0 := by
  intro h0
  have hrev_val : legendreNode (2 * k) j.rev = legendreNode (2 * k) j := by
    rw [legendreNode_rev, h0, neg_zero]
  have hrev_eq : j.rev = j := injective_legendreNode (2 * k) hrev_val
  have hval := congrArg Fin.val hrev_eq
  rw [Fin.val_rev] at hval
  omega

/-- Strict positivity of classical Gauss--Legendre nodes strictly in the upper half
(`2 * j + 1 < n`). -/
theorem legendreNode_pos_of_two_mul_lt {n : ℕ} {j : Fin n} (hj : 2 * (j : ℕ) + 1 < n) :
    0 < legendreNode n j := by
  have hj_lt : j < j.rev := by
    rw [Fin.lt_def, Fin.val_rev]
    omega
  have h := strictAnti_legendreNode n hj_lt
  rw [legendreNode_rev] at h
  linarith

/-- Nonnegativity of classical Gauss--Legendre nodes in the closed upper half (`2 * j < n`). -/
theorem legendreNode_nonneg_of_two_mul_lt {n : ℕ} {j : Fin n} (hj : 2 * (j : ℕ) < n) :
    0 ≤ legendreNode n j := by
  have hj_le : j ≤ j.rev := by
    rw [Fin.le_def, Fin.val_rev]
    omega
  have h := (strictAnti_legendreNode n).antitone hj_le
  rw [legendreNode_rev] at h
  linarith

/-- Nonnegative `(n + 1)`-point radial Gauss--Legendre half-grid on `[0, 1)`, extracting the upper
half of `legendreNode (2 * n + 1)` when `originIncluded = true` (ending at `0`) and of
`legendreNode (2 * n + 2)` when `originIncluded = false` (strictly positive on `(0, 1)`). -/
@[expose]
noncomputable def legendreHalfNode (n : ℕ) (originIncluded : Bool) (j : Fin (n + 1)) : ℝ :=
  if originIncluded then legendreNode (2 * n + 1) ⟨j.val, by omega⟩
  else legendreNode (2 * n + 2) ⟨j.val, by omega⟩

/-- Definitional unfolding of `PaperLib.Polynomial.legendreHalfNode`. -/
theorem legendreHalfNode_def (n : ℕ) (originIncluded : Bool) (j : Fin (n + 1)) :
    legendreHalfNode n originIncluded j =
      if originIncluded then legendreNode (2 * n + 1) ⟨j.val, by omega⟩
      else legendreNode (2 * n + 2) ⟨j.val, by omega⟩ :=
  rfl

/-- The nonnegative Gauss--Legendre half-grid `legendreHalfNode n b` is strictly decreasing. -/
theorem strictAnti_legendreHalfNode (n : ℕ) (b : Bool) : StrictAnti (legendreHalfNode n b) := by
  intro i j hij
  cases b
  · exact strictAnti_legendreNode (2 * n + 2) (Fin.mk_lt_mk.mpr hij)
  · exact strictAnti_legendreNode (2 * n + 1) (Fin.mk_lt_mk.mpr hij)

/-- The nonnegative Gauss--Legendre half-grid `legendreHalfNode n b` is injective. -/
theorem injective_legendreHalfNode (n : ℕ) (b : Bool) :
    Function.Injective (legendreHalfNode n b) :=
  (strictAnti_legendreHalfNode n b).injective

/-- When `originIncluded = true`, the last half-grid node at index `n` equals `0`. -/
@[simp, grind =]
theorem legendreHalfNode_true_last (n : ℕ) :
    legendreHalfNode n true ⟨n, Nat.lt_succ_self n⟩ = 0 :=
  legendreNode_two_mul_add_one_mid n

/-- When `originIncluded = true`, every non-terminal half-grid node (`j < n`) is strictly
positive. -/
theorem legendreHalfNode_true_pos_of_lt {n : ℕ} {j : Fin (n + 1)} (hj : (j : ℕ) < n) :
    0 < legendreHalfNode n true j :=
  legendreNode_pos_of_two_mul_lt (n := 2 * n + 1) (j := ⟨j.val, by omega⟩) (by dsimp only; omega)

/-- When `originIncluded = false`, every half-grid node lies strictly inside `(0, 1)`. -/
theorem legendreHalfNode_false_mem_Ioo (n : ℕ) (j : Fin (n + 1)) :
    legendreHalfNode n false j ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨legendreNode_pos_of_two_mul_lt (n := 2 * n + 2) (j := ⟨j.val, by omega⟩) (by dsimp only; omega),
    (legendreNode_mem_Ioo (2 * n + 2) ⟨j.val, by omega⟩).2⟩

/-- When `originIncluded = false`, no half-grid node vanishes. -/
theorem legendreHalfNode_false_ne_zero (n : ℕ) (j : Fin (n + 1)) :
    legendreHalfNode n false j ≠ 0 :=
  (legendreHalfNode_false_mem_Ioo n j).1.ne'

/-- Every nonnegative Gauss--Legendre half-grid node lies in `[0, 1)`. -/
theorem legendreHalfNode_mem_Ico (n : ℕ) (b : Bool) (j : Fin (n + 1)) :
    legendreHalfNode n b j ∈ Set.Ico (0 : ℝ) 1 := by
  cases b with
  | false => exact Set.Ioo_subset_Ico_self (legendreHalfNode_false_mem_Ioo n j)
  | true =>
    exact ⟨legendreNode_nonneg_of_two_mul_lt (n := 2 * n + 1) (j := ⟨j.val, by omega⟩)
      (by dsimp only; omega), (legendreNode_mem_Ioo (2 * n + 1) ⟨j.val, by omega⟩).2⟩

/-- The squared half-grid nodes `j ↦ legendreHalfNode n b j ^ 2` are strictly decreasing. -/
theorem strictAnti_sq_legendreHalfNode (n : ℕ) (b : Bool) :
    StrictAnti (fun j ↦ legendreHalfNode n b j ^ 2) := fun _ _ hij ↦
  pow_lt_pow_left₀ (strictAnti_legendreHalfNode n b hij)
    (legendreHalfNode_mem_Ico n b _).1 (by decide)

/-- The squared half-grid nodes `j ↦ legendreHalfNode n b j ^ 2` are pairwise distinct. -/
theorem injective_sq_legendreHalfNode (n : ℕ) (b : Bool) :
    Function.Injective (fun j ↦ legendreHalfNode n b j ^ 2) :=
  (strictAnti_sq_legendreHalfNode n b).injective

/-- Zero belongs to the range of `legendreHalfNode n b` if and only if `b = true`. -/
theorem zero_mem_range_legendreHalfNode_iff (n : ℕ) (b : Bool) :
    (∃ j, legendreHalfNode n b j = 0) ↔ b = true := by
  cases b with
  | false => simp [legendreHalfNode_false_ne_zero]
  | true =>
    simp only [iff_true]
    exact ⟨⟨n, Nat.lt_succ_self n⟩, legendreHalfNode_true_last n⟩

/-! ### Spherical colatitude nodes `θ_j = arccos(z_j) ∈ (0, π)` -/

/-- Spherical Gauss--Legendre colatitude nodes `θ_j = arccos(z_j) ∈ (0, π)`. -/
@[expose]
noncomputable def legendreColatitudeNode (n : ℕ) (j : Fin n) : ℝ :=
  Real.arccos (legendreNode n j)

/-- Definitional unfolding of `PaperLib.Polynomial.legendreColatitudeNode`. -/
theorem legendreColatitudeNode_def (n : ℕ) (j : Fin n) :
    legendreColatitudeNode n j = Real.arccos (legendreNode n j) :=
  rfl

/-- The Gauss--Legendre colatitude nodes are strictly increasing from `0` toward `π`. -/
theorem strictMono_legendreColatitudeNode (n : ℕ) :
    StrictMono (legendreColatitudeNode n) := fun i j hij ↦
  Real.arccos_lt_arccos (legendreNode_mem_Icc n j).1
    (strictAnti_legendreNode n hij) (legendreNode_mem_Icc n i).2

/-- The Gauss--Legendre colatitude nodes are pairwise distinct. -/
theorem injective_legendreColatitudeNode (n : ℕ) :
    Function.Injective (legendreColatitudeNode n) :=
  (strictMono_legendreColatitudeNode n).injective

/-- Every Gauss--Legendre colatitude node lies strictly inside `(0, π)`. -/
theorem legendreColatitudeNode_mem_Ioo (n : ℕ) (j : Fin n) :
    legendreColatitudeNode n j ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (legendreNode_mem_Ioo n j).2,
    Real.arccos_lt_pi.mpr (legendreNode_mem_Ioo n j).1⟩

/-- Every Gauss--Legendre colatitude node is strictly nonzero (avoids the north pole). -/
theorem legendreColatitudeNode_ne_zero (n : ℕ) (j : Fin n) :
    legendreColatitudeNode n j ≠ 0 :=
  (legendreColatitudeNode_mem_Ioo n j).1.ne'

/-- Every Gauss--Legendre colatitude node is distinct from `π` (avoids the south pole). -/
theorem legendreColatitudeNode_ne_pi (n : ℕ) (j : Fin n) :
    legendreColatitudeNode n j ≠ Real.pi :=
  (legendreColatitudeNode_mem_Ioo n j).2.ne

/-- Cosine of the `j`-th colatitude node recovers `legendreNode n j`. -/
@[simp, grind =]
theorem cos_legendreColatitudeNode (n : ℕ) (j : Fin n) :
    Real.cos (legendreColatitudeNode n j) = legendreNode n j :=
  Real.cos_arccos (legendreNode_mem_Icc n j).1 (legendreNode_mem_Icc n j).2

/-- Every colatitude cosine `Real.cos (legendreColatitudeNode n j)` is a root of
`Polynomial.legendre n`. -/
theorem eval_legendre_cos_legendreColatitudeNode (n : ℕ) (j : Fin n) :
    (legendre n).eval (Real.cos (legendreColatitudeNode n j)) = 0 := by
  rw [cos_legendreColatitudeNode, eval_legendre_legendreNode]

/-- Sine of the `j`-th colatitude node equals `√(1 - z_j^2)`. -/
theorem sin_legendreColatitudeNode (n : ℕ) (j : Fin n) :
    Real.sin (legendreColatitudeNode n j) = Real.sqrt (1 - legendreNode n j ^ 2) :=
  Real.sin_arccos (legendreNode n j)

/-- Sine is strictly positive at every Gauss--Legendre colatitude node. -/
theorem sin_legendreColatitudeNode_pos (n : ℕ) (j : Fin n) :
    0 < Real.sin (legendreColatitudeNode n j) :=
  Real.sin_pos_of_mem_Ioo (legendreColatitudeNode_mem_Ioo n j)

/-- Sine never vanishes at any Gauss--Legendre colatitude node. -/
theorem sin_legendreColatitudeNode_ne_zero (n : ℕ) (j : Fin n) :
    Real.sin (legendreColatitudeNode n j) ≠ 0 :=
  (sin_legendreColatitudeNode_pos n j).ne'

/-- Equatorial reflection symmetry of Gauss--Legendre colatitude nodes:
`θ_{n - 1 - j}^{(n)} = π - θ_j^{(n)}`. -/
@[simp, grind =]
theorem legendreColatitudeNode_rev (n : ℕ) (j : Fin n) :
    legendreColatitudeNode n j.rev = Real.pi - legendreColatitudeNode n j := by
  rw [legendreColatitudeNode_def, legendreColatitudeNode_def, legendreNode_rev, Real.arccos_neg]

/-- For odd degree `2 * k + 1`, the middle colatitude node lies on the equator `π / 2`. -/
@[simp, grind =]
theorem legendreColatitudeNode_two_mul_add_one_mid (k : ℕ) :
    legendreColatitudeNode (2 * k + 1) ⟨k, by omega⟩ = Real.pi / 2 := by
  rw [legendreColatitudeNode_def, legendreNode_two_mul_add_one_mid, Real.arccos_zero]

/-! ### Concrete low-degree benchmarks -/

/-- The unique degree-`1` Gauss--Legendre node is `0`. -/
@[simp, grind =]
theorem legendreNode_one_zero : legendreNode 1 0 = 0 := by
  rw [legendreNode_succ, Quadrature.gaussLegendreUnitNodes_zero_zero]
  norm_num

/-- First node of the degree-`2` Gauss--Legendre grid: `1 / √3`. -/
theorem legendreNode_two_zero : legendreNode 2 0 = 1 / Real.sqrt 3 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [legendreNode_succ, Quadrature.gaussLegendreUnitNodes_one_zero]
  field_simp [hpos.ne']
  ring

/-- Second node of the degree-`2` Gauss--Legendre grid: `-(1 / √3)`. -/
theorem legendreNode_two_one : legendreNode 2 1 = -(1 / Real.sqrt 3) := by
  have h := legendreNode_rev 2 0
  simpa [legendreNode_two_zero] using h

/-- Concrete half-grid witness at `(0, false)`: `legendreHalfNode 0 false 0 = 1 / √3`. -/
theorem legendreHalfNode_zero_false_zero :
    legendreHalfNode 0 false 0 = 1 / Real.sqrt 3 :=
  legendreNode_two_zero

/-- The unique degree-`1` Gauss--Legendre colatitude node lies on the equator `π / 2`. -/
@[simp, grind =]
theorem legendreColatitudeNode_one_zero : legendreColatitudeNode 1 0 = Real.pi / 2 := by
  rw [legendreColatitudeNode_def, legendreNode_one_zero, Real.arccos_zero]

end PaperLib.Polynomial
