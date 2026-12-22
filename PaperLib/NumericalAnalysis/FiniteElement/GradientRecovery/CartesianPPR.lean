module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.LeastSquares

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cartesian Polynomial-Preserving Gradient Recovery and Polynomial Preservation

Constructs the tensor-product Cartesian Polynomial-Preserving Recovery (`PPR`) gradient operator
on `d`-dimensional hyperrectangle meshes of arbitrary Lagrange degree `r ≥ 1`, combining
`2^d`-cell boundary-shifted vertex patches, local `Q_{r+1}` discrete least-squares polynomial
fitting, and multilinear barycentric vertex weights. Establishes unisolvency of vertex patches,
convexity and cell-corner support localization of the multilinear weights, `L^2(Ω)` operator
embedding, exact `P_{r+1}` gradient preservation, and unit-square non-vacuity and cubic degree
sharpness witnesses under standard Lean axioms.

## Main declarations

* Patches & weights: `FiniteElement.CartesianVertexIdx`, `FiniteElement.CartesianPatchNodeIdx`,
  `FiniteElement.patchCellStart1D`, `FiniteElement.cartesianPatchNodeIdx`,
  `FiniteElement.cartesianPatchNode`, `FiniteElement.isNodallyInjective_cartesianPatchNode`,
  `FiniteElement.pprWeight1D`, `FiniteElement.pprVertexWeight`, `FiniteElement.sum_pprVertexWeight`,
  `FiniteElement.pprVertexWeight_eq_zero_of_not_cell_corner`.
* Operator & `P_{r+1}` preservation: `FiniteElement.cartesianPPR`, `FiniteElement.cartesianPPRLM`,
  `FiniteElement.cartesianPPRNodal`, `FiniteElement.cartesianPPRToLpLM`,
  `FiniteElement.coeFn_cartesianPPRToLpLM_ae`, `FiniteElement.cartesianPPR_interp_eq_gradient`,
  `FiniteElement.cartesianPPRToLpLM_interp_eq_iteratedGradient`.
* Witnesses: `FiniteElement.exists_cartesianPPR_unitSquare_witness`,
  `FiniteElement.exists_cartesianPPR_not_exact_cubic_witness`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Polynomial

namespace FiniteElement

/-! ### 1. Cartesian Vertex Patches & Multilinear Convex Weights -/

section PatchesAndWeights

/-- Multi-index type `∏ k, Fin (M k + 1)` indexing coarse vertices of a Cartesian partition. -/
abbrev CartesianVertexIdx {d : ℕ} (M : Fin d → ℕ) := ∀ k : Fin d, Fin (M k + 1)

/-- Local multi-index type `Fin d → Fin (2 * r + 1)` indexing `(2 * r + 1)^d` patch nodes. -/
abbrev CartesianPatchNodeIdx (d r : ℕ) := ∀ _ : Fin d, Fin (2 * r + 1)

/-- Univariate starting cell index of the two-cell vertex patch centered at coarse vertex `v` in a
partition of `M ≥ 2` cells, shifted inward by one cell at boundary vertices `v = 0` and `v ≥ M`. -/
def patchCellStart1D (M v : ℕ) : ℕ :=
  if v = 0 then 0 else if M ≤ v then M - 2 else v - 1

theorem patchCellStart1D_def (M v : ℕ) :
    patchCellStart1D M v = if v = 0 then 0 else if M ≤ v then M - 2 else v - 1 := by rfl

/-- When `2 ≤ M` and `v ≤ M`, the two-cell patch starting at `patchCellStart1D M v` fits in `M`. -/
theorem patchCellStart1D_add_two_le {M v : ℕ} (hM2 : 2 ≤ M) (hv : v ≤ M) :
    patchCellStart1D M v + 2 ≤ M := by rw [patchCellStart1D_def]; split_ifs <;> omega

/-- Every coarse vertex `v ≤ M` lies at or to the right of `patchCellStart1D M v`. -/
theorem patchCellStart1D_le_of_le {M v : ℕ} (hv : v ≤ M) :
    patchCellStart1D M v ≤ v := by rw [patchCellStart1D_def]; split_ifs <;> omega

/-- Every coarse vertex `v ≤ M` (`2 ≤ M`) satisfies `v ≤ patchCellStart1D M v + 2`. -/
theorem le_patchCellStart1D_add_two {M v : ℕ} (hM2 : 2 ≤ M) (hv : v ≤ M) :
    v ≤ patchCellStart1D M v + 2 := by rw [patchCellStart1D_def]; split_ifs <;> omega

/-- Global `CartesianNodeIdx M r` of local node `s` in the `2^d`-cell vertex patch around `v`. -/
def cartesianPatchNodeIdx {d : ℕ} (M : Fin d → ℕ) (r : ℕ) (hM2 : ∀ k, 2 ≤ M k)
    (v : CartesianVertexIdx M) (s : CartesianPatchNodeIdx d r) : CartesianNodeIdx M r :=
  fun k ↦ ⟨r * patchCellStart1D (M k) (v k).val + (s k).val, by
    have := patchCellStart1D_add_two_le (hM2 k) (Nat.le_of_lt_succ (v k).isLt)
    nlinarith [(s k).isLt]⟩

@[simp, grind =]
theorem val_cartesianPatchNodeIdx_apply {d : ℕ} (M : Fin d → ℕ) (r : ℕ) (hM2 : ∀ k, 2 ≤ M k)
    (v : CartesianVertexIdx M) (s : CartesianPatchNodeIdx d r) (k : Fin d) :
    (cartesianPatchNodeIdx M r hM2 v s k).val =
      r * patchCellStart1D (M k) (v k).val + (s k).val := by rfl

/-- Spatial sample node `y^{(v)}_s ∈ closure (openBox a b)` of the vertex patch at `v`. -/
def cartesianPatchNode {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ) (hM2 : ∀ k, 2 ≤ M k)
    (v : CartesianVertexIdx M) (s : CartesianPatchNodeIdx d r) : EuclideanSpace ℝ (Fin d) :=
  cartesianNode a b M r (cartesianPatchNodeIdx M r hM2 v s)

theorem cartesianPatchNode_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hM2 : ∀ k, 2 ≤ M k) (v : CartesianVertexIdx M) (s : CartesianPatchNodeIdx d r) :
    cartesianPatchNode a b M r hM2 v s =
      cartesianNode a b M r (cartesianPatchNodeIdx M r hM2 v s) := by rfl

@[simp, grind =]
theorem cartesianPatchNode_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hM2 : ∀ k, 2 ≤ M k) (v : CartesianVertexIdx M) (s : CartesianPatchNodeIdx d r) (k : Fin d) :
    cartesianPatchNode a b M r hM2 v s k =
      uniformNode1D (a k) (b k) (M k) r (cartesianPatchNodeIdx M r hM2 v s k) := by
  rw [cartesianPatchNode_def, cartesianNode_apply]

/-- Every `2^d`-cell Cartesian vertex patch (`2 ≤ M k`, `1 ≤ r`) supplies `(2 * r + 1)^d` sample
nodes with `2 * r + 1 ≥ r + 2` per coordinate, hence is nodally injective on `Q_{r+1}`. -/
theorem isNodallyInjective_cartesianPatchNode {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) (v : CartesianVertexIdx M) :
    IsNodallyInjective (coordPolySubmodule (fun _ : Fin d ↦ r + 1))
      (cartesianPatchNode a b M r hM2 v) := by
  let t : ∀ k : Fin d, Fin (2 * r + 1) → ℝ := fun k j ↦
    uniformNode1D (a k) (b k) (M k) r ⟨r * patchCellStart1D (M k) (v k).val + j.val, by
      have := patchCellStart1D_add_two_le (hM2 k) (Nat.le_of_lt_succ (v k).isLt)
      nlinarith [j.isLt]⟩
  rw [show cartesianPatchNode a b M r hM2 v =
      fun s : CartesianPatchNodeIdx d r ↦ WithLp.toLp 2 (fun k ↦ t k (s k)) from by
    funext s; ext k; rw [cartesianPatchNode_apply]; rfl]
  refine isNodallyInjective_coordPolySubmodule_of_product
    (m := fun _ ↦ 2 * r + 1) (p := fun _ ↦ r + 1) (fun _ ↦ by omega) fun k j₁ j₂ hj ↦ ?_
  have hval := congrArg Fin.val (injective_uniformNode1D (hab k) (M k) r hj)
  dsimp only at hval; exact Fin.ext (by omega)

/-- Univariate barycentric (`Q_1` hat) weight assigning node `j : Fin (r * M + 1)` to coarse
vertex `v : Fin (M + 1)`: weight `1` at `v = j / r` when `r ∣ j`, and convex weights
`1 - (j % r) / r` and `(j % r) / r` at `j / r` and `j / r + 1` otherwise. -/
def pprWeight1D (M r : ℕ) (j : Fin (r * M + 1)) (v : Fin (M + 1)) : ℝ :=
  if j.val % r = 0 then (if v.val = j.val / r then 1 else 0)
  else if v.val = j.val / r then 1 - ((j.val % r : ℕ) : ℝ) / (r : ℝ)
  else if v.val = j.val / r + 1 then ((j.val % r : ℕ) : ℝ) / (r : ℝ) else 0

theorem pprWeight1D_def (M r : ℕ) (j : Fin (r * M + 1)) (v : Fin (M + 1)) :
    pprWeight1D M r j v =
      if j.val % r = 0 then (if v.val = j.val / r then 1 else 0)
      else if v.val = j.val / r then 1 - ((j.val % r : ℕ) : ℝ) / (r : ℝ)
      else if v.val = j.val / r + 1 then ((j.val % r : ℕ) : ℝ) / (r : ℝ) else 0 := by rfl

/-- Nonnegativity of the univariate PPR convex weights when `1 ≤ r`. -/
theorem pprWeight1D_nonneg {M r : ℕ} (hr : 1 ≤ r) (j : Fin (r * M + 1)) (v : Fin (M + 1)) :
    0 ≤ pprWeight1D M r j v := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmod_lt : ((j.val % r : ℕ) : ℝ) < r := Nat.cast_lt.mpr (Nat.mod_lt j.val hr)
  rw [pprWeight1D_def]
  split_ifs
  exacts [zero_le_one, le_rfl, sub_nonneg.mpr ((div_le_one hr_pos).mpr hmod_lt.le),
    div_nonneg (Nat.cast_nonneg _) hr_pos.le, le_rfl]

/-- Partition of unity for the univariate PPR weights: `∑ v, pprWeight1D M r j v = 1`. -/
theorem sum_pprWeight1D {M r : ℕ} (hr : 1 ≤ r) (j : Fin (r * M + 1)) :
    ∑ v : Fin (M + 1), pprWeight1D M r j v = 1 := by
  by_cases hmod : j.val % r = 0
  · have hdiv_le : j.val / r ≤ M := by
      have h1 := Nat.div_add_mod j.val r; rw [hmod, add_zero] at h1; nlinarith [j.isLt]
    let v₀ : Fin (M + 1) := ⟨j.val / r, Nat.lt_succ_of_le hdiv_le⟩
    exact (Finset.sum_eq_single v₀
      (fun v _ hv ↦ by simp [pprWeight1D_def, hmod, show v.val ≠ j.val / r from fun h ↦ hv
          (Fin.ext h)])
      fun h ↦ absurd (Finset.mem_univ v₀) h).trans (by simp [pprWeight1D_def, hmod, v₀])
  · have hj_lt : j.val < r * M := (Nat.le_of_lt_succ j.isLt).lt_of_ne fun heq ↦
      hmod (by rw [heq, Nat.mul_mod_right])
    have hdiv_lt : j.val / r < M := (Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith)
    let vL : Fin (M + 1) := ⟨j.val / r, by omega⟩; let vR : Fin (M + 1) := ⟨j.val / r + 1, by omega⟩
    have hvLR : vL ≠ vR := fun h ↦ by have := congrArg Fin.val h; dsimp [vL, vR] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({vL, vR} : Finset (Fin (M + 1)))) fun v _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [pprWeight1D_def, hmod, show v.val ≠ j.val / r from fun h ↦ hv.1 (Fin.ext h),
        show v.val ≠ j.val / r + 1 from fun h ↦ hv.2 (Fin.ext h)], Finset.sum_pair hvLR]
    simp only [pprWeight1D_def, hmod, ↓reduceIte, vL, vR,
      show j.val / r + 1 ≠ j.val / r by omega]; ring

/-- At a coarse vertex node `j.1 = r * v₀.1`, the univariate PPR weight is the Kronecker delta. -/
theorem pprWeight1D_vertex {M r : ℕ} (hr : 1 ≤ r) {j : Fin (r * M + 1)} {v₀ : Fin (M + 1)}
    (hj : j.val = r * v₀.val) (v : Fin (M + 1)) :
    pprWeight1D M r j v = if v = v₀ then 1 else 0 := by
  simp only [pprWeight1D_def, show j.val % r = 0 by rw [hj, Nat.mul_mod_right], ↓reduceIte,
    show j.val / r = v₀.val by rw [hj, Nat.mul_div_right _ hr]]
  by_cases hv : v = v₀
  · subst hv; simp
  · have hv' : v.val ≠ v₀.val := fun h ↦ hv (Fin.ext h)
    simp [hv, hv']

private theorem cell_corner_of_pprWeight1D_ne_zero {M r : ℕ} (hr : 1 ≤ r) {e : ℕ}
    {j : Fin (r * M + 1)} {v : Fin (M + 1)} (hj : r * e ≤ j.val ∧ j.val ≤ r * (e + 1))
    (hw : pprWeight1D M r j v ≠ 0) : e ≤ v.val ∧ v.val ≤ e + 1 := by
  rw [pprWeight1D_def] at hw
  by_cases hmod : j.val % r = 0
  · simp only [hmod, ↓reduceIte] at hw
    by_cases hv : v.val = j.val / r
    · have h1 := Nat.div_add_mod j.val r; rw [hmod, add_zero, ← hv] at h1
      rw [← h1] at hj; exact ⟨by nlinarith, by nlinarith⟩
    · simp [hv] at hw
  · simp only [hmod, ↓reduceIte] at hw
    have hj_lt : j.val < r * (e + 1) :=
      lt_of_le_of_ne hj.2 fun h ↦ hmod (by rw [h, Nat.mul_mod_right])
    have hdiv : j.val / r = e := le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith)))
      ((Nat.le_div_iff_mul_le hr).mpr (by nlinarith [hj.1]))
    split_ifs at hw <;> first | omega | exact absurd rfl hw

/-- Tensor-product multilinear PPR convex weight `w_{ν, v} = ∏ k, pprWeight1D (M k) r (ν k) (v k)`.
-/
def pprVertexWeight {d : ℕ} (M : Fin d → ℕ) (r : ℕ) (ν : CartesianNodeIdx M r)
    (v : CartesianVertexIdx M) : ℝ :=
  ∏ k : Fin d, pprWeight1D (M k) r (ν k) (v k)

theorem pprVertexWeight_def {d : ℕ} (M : Fin d → ℕ) (r : ℕ) :
    pprVertexWeight M r = fun ν v ↦ ∏ k : Fin d, pprWeight1D (M k) r (ν k) (v k) := by rfl

theorem pprVertexWeight_apply {d : ℕ} (M : Fin d → ℕ) (r : ℕ) (ν : CartesianNodeIdx M r)
    (v : CartesianVertexIdx M) :
    pprVertexWeight M r ν v = ∏ k : Fin d, pprWeight1D (M k) r (ν k) (v k) := by rfl

/-- Nonnegativity of `pprVertexWeight` when `1 ≤ r`. -/
theorem pprVertexWeight_nonneg {d : ℕ} {M : Fin d → ℕ} {r : ℕ} (hr : 1 ≤ r)
    (ν : CartesianNodeIdx M r) (v : CartesianVertexIdx M) : 0 ≤ pprVertexWeight M r ν v :=
  Finset.prod_nonneg fun k _ ↦ pprWeight1D_nonneg hr (ν k) (v k)

/-- Partition of unity for `pprVertexWeight`: `∑ v, pprVertexWeight M r ν v = 1`. -/
theorem sum_pprVertexWeight {d : ℕ} {M : Fin d → ℕ} {r : ℕ} (hr : 1 ≤ r)
    (ν : CartesianNodeIdx M r) : ∑ v : CartesianVertexIdx M, pprVertexWeight M r ν v = 1 := by
  simp_rw [pprVertexWeight_apply, ← Fintype.prod_sum fun k v ↦ pprWeight1D (M k) r (ν k) v]
  exact Finset.prod_eq_one fun k _ ↦ sum_pprWeight1D hr (ν k)

/-- At a coarse vertex node `(ν k).1 = r * (v₀ k).1`, `pprVertexWeight` is the Kronecker delta. -/
theorem pprVertexWeight_vertex {d : ℕ} {M : Fin d → ℕ} {r : ℕ} (hr : 1 ≤ r)
    {ν : CartesianNodeIdx M r} {v₀ : CartesianVertexIdx M} (hν : ∀ k, (ν k).val = r * (v₀ k).val)
    (v : CartesianVertexIdx M) : pprVertexWeight M r ν v = if v = v₀ then 1 else 0 := by
  rw [pprVertexWeight_apply]; simp_rw [fun k ↦ pprWeight1D_vertex hr (hν k) (v k)]
  by_cases hv : v = v₀
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    have ⟨k, hk⟩ : ∃ k, v k ≠ v₀ k := by by_contra hall; push Not at hall; exact hv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h ↦ absurd h hk)

/-- Support localization: if `ν` lies in closed cell `α` and `pprVertexWeight M r ν v ≠ 0`, then
`v` is one of the `2^d` corner vertices of cell `α`. -/
theorem cell_corner_of_pprVertexWeight_ne_zero {d : ℕ} {M : Fin d → ℕ} {r : ℕ} (hr : 1 ≤ r)
    {α : CartesianCellIdx M} {ν : CartesianNodeIdx M r} {v : CartesianVertexIdx M}
    (hν : ∀ k, r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1))
    (hw : pprVertexWeight M r ν v ≠ 0) : ∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1 :=
  fun k ↦ cell_corner_of_pprWeight1D_ne_zero hr (hν k) fun hk0 ↦
    hw (by rw [pprVertexWeight_apply]; exact Finset.prod_eq_zero (Finset.mem_univ k) hk0)

/-- Contrapositive support localization: `pprVertexWeight M r ν v = 0` when `v` is not a corner of
closed cell `α` containing node `ν`. -/
theorem pprVertexWeight_eq_zero_of_not_cell_corner {d : ℕ} {M : Fin d → ℕ} {r : ℕ} (hr : 1 ≤ r)
    {α : CartesianCellIdx M} {ν : CartesianNodeIdx M r} {v : CartesianVertexIdx M}
    (hν : ∀ k, r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1))
    (hv : ¬ ∀ k, (α k).val ≤ (v k).val ∧
        (v k).val ≤ (α k).val + 1) : pprVertexWeight M r ν v = 0 := by
  by_contra hw; exact hv (cell_corner_of_pprVertexWeight_ne_zero hr hν hw)

end PatchesAndWeights

/-! ### 2. Cartesian PPR Operator, `L^2` Embedding & Exact `P_{r+1}` Preservation -/

section OperatorAndPreservation

/-- Global Cartesian degree-`r` Polynomial-Preserving Recovery (`PPR`) gradient operator on
`openBox a b`, fitting `Q_{r+1}` on `2^d`-cell vertex patches and blending with `pprVertexWeight`.
-/
def cartesianPPR {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  pprRecoveredGrad (cartesianNode a b M r) (tensorLagrangeBasis a b M r)
    (fun _ : CartesianVertexIdx M ↦ coordPolySubmodule (fun _ : Fin d ↦ r + 1))
    (cartesianPatchNode a b M r hM2) (isNodallyInjective_cartesianPatchNode hab hM2 hr)
    (pprVertexWeight M r) u x

theorem cartesianPPR_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) :
    cartesianPPR a b M r hab hM2 hr =
      pprRecoveredGrad (cartesianNode a b M r) (tensorLagrangeBasis a b M r)
        (fun _ : CartesianVertexIdx M ↦ coordPolySubmodule (fun _ : Fin d ↦ r + 1))
        (cartesianPatchNode a b M r hM2) (isNodallyInjective_cartesianPatchNode hab hM2 hr)
        (pprVertexWeight M r) := by rfl

theorem cartesianPPR_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPR a b M r hab hM2 hr u x =
      pprRecoveredGrad (cartesianNode a b M r) (tensorLagrangeBasis a b M r)
        (fun _ : CartesianVertexIdx M ↦ coordPolySubmodule (fun _ : Fin d ↦ r + 1))
        (cartesianPatchNode a b M r hM2) (isNodallyInjective_cartesianPatchNode hab hM2 hr)
        (pprVertexWeight M r) u x := by rfl

/-- Bundled linear map `u ↦ cartesianPPR a b M r hab hM2 hr u`. -/
def cartesianPPRLM {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  pprRecoveredGradLM (cartesianNode a b M r) (tensorLagrangeBasis a b M r)
    (fun _ : CartesianVertexIdx M ↦ coordPolySubmodule (fun _ : Fin d ↦ r + 1))
    (cartesianPatchNode a b M r hM2) (isNodallyInjective_cartesianPatchNode hab hM2 hr)
    (fun _ _ hq ↦ (contDiff_of_mem_coordPolySubmodule hq).differentiable (by simp))
    (pprVertexWeight M r)

@[simp, grind =]
theorem cartesianPPRLM_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPRLM a b M r hab hM2 hr u x = cartesianPPR a b M r hab hM2 hr u x := by
  change pprRecoveredGradLM _ _ _ _ _ _ _ u x = _; rw [pprRecoveredGradLM_apply, cartesianPPR_apply]

/-- Nodal Cartesian PPR operator acting on discrete nodal vectors via `tensorLagrangeFun`. -/
def cartesianPPRNodal {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c) x

theorem cartesianPPRNodal_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) (c : CartesianNodeIdx M r → ℝ) :
    cartesianPPRNodal a b M r hab hM2 hr c =
      cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c) := by rfl

@[simp, grind =]
theorem cartesianPPRNodal_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (c : CartesianNodeIdx M r → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPRNodal a b M r hab hM2 hr c x =
      cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c) x := by rfl

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (S : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Global continuity of `cartesianPPR a b M r hab hM2 hr u` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_cartesianPPR {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Continuous (cartesianPPR a b M r hab hM2 hr u) := by
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  rw [show cartesianPPR a b M r hab hM2 hr u = fun x ↦ ∑ ν : CartesianNodeIdx M r,
      tensorLagrangeBasis a b M r ν x • pprNodalGrad (cartesianNode a b M r)
        (fun _ : CartesianVertexIdx M ↦ coordPolySubmodule (fun _ : Fin d ↦ r + 1))
        (cartesianPatchNode a b M r hM2) (isNodallyInjective_cartesianPatchNode hab hM2 hr)
        (pprVertexWeight M r) u ν from funext fun x ↦ by
    rw [cartesianPPR_apply, pprRecoveredGrad_apply]]
  refine continuous_sum_finset Finset.univ _ fun ν _ ↦ ?_
  obtain ⟨K, hK⟩ := exists_lipschitzWith_tensorLagrangeFun hab hM1 hr
    (fun μ : CartesianNodeIdx M r ↦ if μ = ν then (1 : ℝ) else 0)
  rw [show tensorLagrangeBasis a b M r ν =
      tensorLagrangeFun a b M r (fun μ ↦ if μ = ν then 1 else 0) from
    funext fun x ↦ by simp [tensorLagrangeFun_apply]]
  exact hK.continuous.smul continuous_const

private lemma memLp_of_continuous_openBox {d : ℕ} (a b : Fin d → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hUb := isBounded_openBox a b
  have : IsFiniteMeasure (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  rcases (openBox a b : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
  · refine MemLp.of_bound hg.aestronglyMeasurable 0 ?_
    rw [h_emp, Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
  · obtain ⟨y₀, _, hy₀⟩ := hUb.isCompact_closure.exists_isMaxOn
      ⟨x₀, subset_closure hx₀⟩ hg.norm.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable ‖g y₀‖
      ((ae_restrict_mem (openBox a b).isOpen.measurableSet).mono fun x hx ↦ hy₀ (subset_closure hx))

/-- Linear operator mapping discrete nodal vectors `c : CartesianNodeIdx M r → ℝ` to the `L^2(Ω)`
class of `cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c)`. -/
def cartesianPPRToLpLM {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) :
    (CartesianNodeIdx M r → ℝ) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun c := (memLp_of_continuous_openBox a b
    (continuous_cartesianPPR hab hM2 hr (tensorLagrangeFun a b M r c))).toLp _
  map_add' c₁ c₂ := by
    apply Lp.ext
    let m := fun c ↦ memLp_of_continuous_openBox a b
      (continuous_cartesianPPR hab hM2 hr (tensorLagrangeFun a b M r c))
    filter_upwards [(m (c₁ + c₂)).coeFn_toLp, (m c₁).coeFn_toLp, (m c₂).coeFn_toLp,
      Lp.coeFn_add (m c₁).toLp (m c₂).toLp] with x h12 h1 h2 ha
    have hlin := congr_fun (map_add (cartesianPPRLM a b M r hab hM2 hr)
      (tensorLagrangeFun a b M r c₁) (tensorLagrangeFun a b M r c₂)) x
    simp only [cartesianPPRLM_apply, Pi.add_apply] at hlin
    rw [h12, ha, Pi.add_apply, h1, h2, show tensorLagrangeFun a b M r (c₁ + c₂) =
      tensorLagrangeFun a b M r c₁ + tensorLagrangeFun a b M r c₂ from by
      ext y; simp [tensorLagrangeFun_apply, add_mul, Finset.sum_add_distrib], hlin]
  map_smul' s c := by
    apply Lp.ext
    let m := fun c ↦ memLp_of_continuous_openBox a b
      (continuous_cartesianPPR hab hM2 hr (tensorLagrangeFun a b M r c))
    filter_upwards [(m (s • c)).coeFn_toLp, (m c).coeFn_toLp,
      Lp.coeFn_smul s (m c).toLp] with x hsc hc hs
    have hlin := congr_fun (map_smul (cartesianPPRLM a b M r hab hM2 hr) s
      (tensorLagrangeFun a b M r c)) x
    simp only [cartesianPPRLM_apply, Pi.smul_apply] at hlin
    rw [RingHom.id_apply, hsc, hs, Pi.smul_apply, hc, show tensorLagrangeFun a b M r (s • c) =
      s • tensorLagrangeFun a b M r c from by
      ext y; simp [tensorLagrangeFun_apply, mul_assoc, ← Finset.mul_sum], hlin]

/-- Almost-everywhere representative identity for `cartesianPPRToLpLM` on `openBox a b`. -/
theorem coeFn_cartesianPPRToLpLM_ae {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r) (c : CartesianNodeIdx M r → ℝ) :
    (cartesianPPRToLpLM a b M r hab hM2 hr c :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
      cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c) :=
  (memLp_of_continuous_openBox a b
    (continuous_cartesianPPR hab hM2 hr (tensorLagrangeFun a b M r c))).coeFn_toLp

/-- Patch-support locality of `cartesianPPR` at point `x`. -/
theorem cartesianPPR_congr {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ ν, tensorLagrangeBasis a b M r ν x ≠ 0 → ∀ v, pprVertexWeight M r ν v ≠ 0 →
      ∀ s, u₁ (cartesianPatchNode a b M r hM2 v s) = u₂ (cartesianPatchNode a b M r hM2 v s)) :
    cartesianPPR a b M r hab hM2 hr u₁ x = cartesianPPR a b M r hab hM2 hr u₂ x :=
  pprRecoveredGrad_congr _ _ _ _ _ _ hu

/-- Invariance of `cartesianPPR` under precomposition with `tensorLagrangeInterp`. -/
theorem cartesianPPR_tensorLagrangeInterp {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPR a b M r hab hM2 hr (tensorLagrangeInterp a b M r u) x =
      cartesianPPR a b M r hab hM2 hr u x :=
  cartesianPPR_congr hab hM2 hr fun _ _ v _ s ↦ by
    rw [cartesianPatchNode_def]
    exact tensorLagrangeInterp_cartesianNode hab (fun k ↦ by have := hM2 k; omega) hr u _

/-- Constant annihilation of `cartesianPPR` everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem cartesianPPR_const_eq_zero {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPR a b M r hab hM2 hr (fun _ ↦ c) x = 0 :=
  pprRecoveredGrad_const_eq_zero (r := r + 1) _ _ _ _ _
    (fun _ ↦ totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl) c x

/-- Constant-vector annihilation of `cartesianPPRNodal` everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem cartesianPPRNodal_const_eq_zero {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cartesianPPRNodal a b M r hab hM2 hr (fun _ ↦ c₀) x = 0 := by
  rw [cartesianPPRNodal_apply, show tensorLagrangeFun a b M r (fun _ ↦ c₀) =
      tensorLagrangeInterp a b M r (fun _ ↦ c₀) from
    funext fun y ↦ (tensorLagrangeInterp_apply a b M r (fun _ ↦ c₀) y).symm,
    cartesianPPR_tensorLagrangeInterp, cartesianPPR_const_eq_zero]

/-- Exact `P_{r+1}` gradient preservation of `cartesianPPR` for any `uh` agreeing at all global
nodes with `p ∈ totalDegreePolySubmodule d (r + 1)`. -/
theorem cartesianPPR_eq_gradient_of_mem_totalDegreePolySubmodule {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} {r : ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    {p uh : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    (huh : ∀ ν, uh (cartesianNode a b M r ν) = p (cartesianNode a b M r ν))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    cartesianPPR a b M r hab hM2 hr uh x = ∇ p x :=
  pprRecoveredGrad_eq_gradient_of_mem_totalDegreePolySubmodule
    (D := closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))))
    (isNodallyInjective_cartesianPatchNode hab hM2 hr)
    (fun v s ↦ ⟨cartesianPatchNodeIdx M r hM2 v s, rfl⟩) (sum_pprVertexWeight hr)
    (fun _ ↦ totalDegreePolySubmodule_le_coordPolySubmodule fun _ ↦ le_rfl)
    (fun _ hq _ hy ↦ by
      simpa only [tensorLagrangeInterp_apply, tensorLagrangeFun_apply] using
        tensorLagrangeInterp_mem_totalDegreePolySubmodule hab
          (fun k ↦ by have := hM2 k; omega) hr hq hy)
    hp huh hx

/-- Exact `P_{r+1}` gradient preservation of `cartesianPPR` on `tensorLagrangeInterp a b M r p`. -/
theorem cartesianPPR_interp_eq_gradient {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    cartesianPPR a b M r hab hM2 hr (tensorLagrangeInterp a b M r p) x = ∇ p x :=
  cartesianPPR_eq_gradient_of_mem_totalDegreePolySubmodule hab hM2 hr hp
    (tensorLagrangeInterp_cartesianNode hab (fun k ↦ by have := hM2 k; omega) hr p) hx

/-- `L^2(Ω)` polynomial gradient preservation: for `p ∈ totalDegreePolySubmodule d (r + 1)` and
`u : TauCeti.Wkp volume (openBox a b) 2 1` agreeing a.e. on `openBox a b` with `p`,
`cartesianPPRToLpLM` on the nodal trace of `p` equals `TauCeti.Wkp.iteratedGradient 0 u`. -/
theorem cartesianPPRToLpLM_interp_eq_iteratedGradient {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d (r + 1))
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    (hu : (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] p) :
    cartesianPPRToLpLM a b M r hab hM2 hr (fun ν ↦ p (cartesianNode a b M r ν)) =
      TauCeti.Wkp.iteratedGradient 0 u := by
  apply Lp.ext
  have hcd : ContDiffOn ℝ ((0 : ℕ) + 1) p (openBox a b) :=
    ((contDiff_of_mem_totalDegreePolySubmodule hp).of_le (by simp)).contDiffOn
  filter_upwards [coeFn_cartesianPPRToLpLM_ae hab hM2 hr (fun ν ↦ p (cartesianNode a b M r ν)),
    TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 u hcd hu,
    ae_restrict_mem (openBox a b).isOpen.measurableSet] with x h1 h2 hx
  rw [h1, show tensorLagrangeFun a b M r (fun ν ↦ p (cartesianNode a b M r ν)) =
      tensorLagrangeInterp a b M r p from
      funext fun y ↦ (tensorLagrangeInterp_apply a b M r p y).symm,
    cartesianPPR_interp_eq_gradient hab hM2 hr hp (subset_closure hx)]
  exact (h2.trans (by simp)).symm

end OperatorAndPreservation

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private theorem gradient_apply_coord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∇ f x) k = fderiv ℝ f x (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := ek)
  rw [PiLp.inner_apply, Finset.sum_eq_single k (fun i _ hik ↦ by simp [ek, hik])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at h
  simpa [ek] using h

private theorem gradient_finset_sum {d : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hq : ∀ s ∈ S, Differentiable ℝ (q s))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ ∑ s ∈ S, w s * q s y) x = ∑ s ∈ S, w s • ∇ (q s) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    have hd₀ := ((hq s₀ (Finset.mem_insert_self s₀ S)) x).const_mul (w s₀)
    have hdS :=
      (Differentiable.fun_sum fun s hs ↦ (hq s (Finset.mem_insert_of_mem hs)).const_mul (w s)) x
    rw [show (fun y ↦ ∑ s ∈ insert s₀ S, w s * q s y) =
        (fun y ↦ w s₀ * q s₀ y) + (fun y ↦ ∑ s ∈ S, w s * q s y) from by
      ext y; simp [Finset.sum_insert hs₀]]
    ext k
    have h0_coord : fderiv ℝ (fun y ↦ w s₀ * q s₀ y) x
        (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) = w s₀ * (∇ (q s₀) x) k := by
      rw [show (fun y ↦ w s₀ * q s₀ y) = w s₀ • q s₀ from rfl,
        fderiv_const_smul ((hq s₀ (Finset.mem_insert_self s₀ S)) x),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← gradient_apply_coord]
    rw [gradient_apply_coord, fderiv_add hd₀ hdS, FunLike.coe_add, Pi.add_apply, h0_coord,
      ← gradient_apply_coord (fun y ↦ ∑ s ∈ S, w s * q s y) x k,
      ih (fun s hs ↦ hq s (Finset.mem_insert_of_mem hs)), Finset.sum_insert hs₀,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma eq_zero_on_open_of_ae_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (U : Opens (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Continuous f) (hae : ∀ᵐ x ∂volume.restrict (U : Set _), f x = 0) :
    ∀ x ∈ U, f x = 0 := fun x hx ↦ by
  by_contra hfx
  have hpos := (U.isOpen.inter (isOpen_compl_singleton.preimage hf)).measure_pos volume
    ⟨x, hx, hfx⟩
  have h0 := ae_iff.mp hae; rw [Measure.restrict_apply' U.isOpen.measurableSet, inter_comm] at h0
  exact hpos.ne' h0

private theorem gradient_pow_first_coord_2d (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (m + 1)) x =
      WithLp.toLp 2 ![((m + 1 : ℕ) : ℝ) * (x 0) ^ m, 0] := by
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (m + 1))
      (((m + 1 : ℕ) • (x 0) ^ m) • pr0) x := pr0.hasFDerivAt.pow (m + 1)
  ext k; rw [gradient_apply_coord, hd.fderiv]; fin_cases k <;> simp [pr0, nsmul_eq_mul]

/-- Concrete 2D witness on `(0, 1)^2` (`M = ![2, 2]`, `r = 1`): `cartesianPPR` on `I_h^1(x₀^2)`
recovers `(2 x₀, 0)` everywhere on `closure (openBox 0 1)` with strictly positive `L^2` norm. -/
theorem exists_cartesianPPR_unitSquare_witness :
    ∃ (hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k)
      (hM2 : ∀ k : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) k),
      let p2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
      let c2 : CartesianNodeIdx ![2, 2] 1 → ℝ :=
        fun ν ↦ p2 (cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 ν)
      (∀ x ∈ closure
          (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        cartesianPPR (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 hab hM2 le_rfl
          (tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 p2) x =
          WithLp.toLp 2 ![2 * x 0, 0]) ∧
      0 < ‖cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 hab hM2 le_rfl c2‖ := by
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hM2 : ∀ k : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  refine ⟨hab, hM2, ?_⟩; intro p2 c2
  have hp2 : p2 ∈ totalDegreePolySubmodule 2 2 := by
    rw [show p2 = monomialFun ![2, 0] from by ext x; simp [p2, monomialFun_def, Fin.prod_univ_two]]
    exact monomialFun_mem_totalDegreePolySubmodule (by decide)
  have hexact : ∀ x ∈ closure (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
      cartesianPPR (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 hab hM2 le_rfl
        (tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 p2) x =
        WithLp.toLp 2 ![2 * x 0, 0] := fun x hx ↦ by
    rw [cartesianPPR_interp_eq_gradient hab hM2 le_rfl hp2 hx]
    simpa [Nat.cast_add] using gradient_pow_first_coord_2d 1 x
  refine ⟨hexact, norm_pos_iff.mpr fun h0 ↦ ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict
      (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
      cartesianPPR (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 hab hM2 le_rfl
        (tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 c2) x = 0 := by
    filter_upwards [coeFn_cartesianPPRToLpLM_ae hab hM2 le_rfl c2,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) :
          Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2
    rw [← hx1, h0, hx2, Pi.zero_apply]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀ : x₀ ∈ openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    rw [mem_openBox_iff]; intro k; fin_cases k <;> simp [x₀] <;> norm_num
  have hzero := eq_zero_on_open_of_ae_zero (openBox 0 1)
    (continuous_cartesianPPR hab hM2 le_rfl _) hae x₀ hx₀
  have htf : tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 c2 =
      tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 p2 :=
    funext fun y ↦ (tensorLagrangeInterp_apply _ _ _ _ p2 y).symm
  rw [htf, hexact x₀ (subset_closure hx₀)] at hzero
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; simp [x₀] at hc

/-- Sharpness witness for polynomial degree `r + 1 = 2` (`r = 1` on `(0, 1)^2` with `M = ![2, 2]`):
`cartesianPPR` is not exact on the cubic `p₃(x) = x₀^3 ∉ P_2(ℝ^2)`, failing at `x = 0`. -/
theorem exists_cartesianPPR_not_exact_cubic_witness :
    ∃ (hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k)
      (hM2 : ∀ k : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) k),
      let p3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3
      cartesianPPR (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 hab hM2 le_rfl
        (tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 p3) 0 ≠ ∇ p3 0 := by
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hM2 : ∀ k : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  refine ⟨hab, hM2, ?_⟩; dsimp only; intro h_eq
  let p3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3
  let q2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (3 / 2 : ℝ) * (x 0) ^ 2 + (-1 / 2 : ℝ) * (x 0) ^ 1
  have hq2_mem : q2 ∈ totalDegreePolySubmodule 2 2 := by
    rw [show q2 = (3 / 2 : ℝ) • monomialFun ![2, 0] + (-1 / 2 : ℝ) • monomialFun ![1, 0] from by
      ext x; simp [q2, monomialFun_def, Fin.prod_univ_two]]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (monomialFun_mem_totalDegreePolySubmodule (by decide)))
      (Submodule.smul_mem _ _ (monomialFun_mem_totalDegreePolySubmodule (by decide)))
  have hnod : ∀ ν : CartesianNodeIdx ![2, 2] 1,
      tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 p3
          (cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 ν) =
        q2 (cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![2, 2] 1 ν) := fun ν ↦ by
    rw [tensorLagrangeInterp_cartesianNode hab (fun k ↦ by have := hM2 k; omega) le_rfl]
    dsimp only [p3, q2]; rw [cartesianNode_apply, uniformNode1D_apply]
    simp only [Pi.zero_apply, Pi.one_apply, Matrix.cons_val_zero, sub_zero, mul_one, zero_add]
    have hj : (ν 0).val < 3 := by simpa using (ν 0).isLt
    interval_cases hval : (ν 0).val <;> norm_num
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _) := by
    rw [closure_openBox hab]; exact fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hboth : ∇ q2 0 = ∇ p3 0 :=
    (cartesianPPR_eq_gradient_of_mem_totalDegreePolySubmodule hab hM2 le_rfl hq2_mem hnod
      h0_cl).symm.trans h_eq
  have hgrad_p3 : (∇ p3 0) 0 = 0 := by
    simpa [p3] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (gradient_pow_first_coord_2d 2 0)
  have hq2_sum : q2 = fun y ↦ ∑ i : Fin 2, (![3 / 2, -1 / 2] : Fin 2 → ℝ) i *
      (![fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2,
         fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 1] i y) := by
    ext y; simp [q2, Fin.sum_univ_two]
  have hgrad_q2_vec := gradient_finset_sum Finset.univ (![3 / 2, -1 / 2] : Fin 2 → ℝ)
    ![fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2,
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 1]
    (fun i _ ↦ by
      fin_cases i <;> exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.pow _)) 0
  rw [← hq2_sum, Fin.sum_univ_two] at hgrad_q2_vec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    gradient_pow_first_coord_2d 1 0, gradient_pow_first_coord_2d 0 0] at hgrad_q2_vec
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hboth
  rw [hgrad_p3, hgrad_q2_vec] at hc; simp at hc

end Witnesses

end FiniteElement
end
