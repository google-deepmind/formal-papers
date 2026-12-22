module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Gauss–Lobatto–Legendre Mesh, Weights, and Reference Stiffness Matrix

Uniform-mesh global Gauss–Lobatto–Legendre (GLL) nodes, assembled lumped quadrature weights, and
reference `P_k` Lagrange element stiffness matrices on `[0, 1]` and `[a, b]` for `M ≥ 1` elements
of polynomial degree `k ≥ 1` under homogeneous Dirichlet, homogeneous Neumann, and periodic
boundary conditions.

## Main declarations

* `BoundaryCondition`, `glDofCount`, `uniformMeshNode`, `glGlobalNode`, `strictMono_glGlobalNode`:
  boundary condition enumeration, active DOF counts, uniform partition vertices, and strictly
  increasing global GLL nodes on `[a, b]`.
* `glGlobalWeight`, `glGlobalWeight_pos`, `glPeriodicWeight`, `glPeriodicWeight_pos`: assembled
  global and periodic lumped GLL weights with explicit endpoint, interface, and interior formulas
  and strict positivity.
* `glRefStiffMatrix`, `glRefStiffMatrix_eq_quadrature`, `isSymm_glRefStiffMatrix`,
  `posSemidef_glRefStiffMatrix`, `glRefStiffMatrix_zero_last`,
  `posSemidef_glRefStiffMatrix_truncLastInterior`, `posSemidef_glRefStiffMatrix_blockLast`:
  reference `(k + 1) × (k + 1)` GLL stiffness matrix, exact `(k + 1)`-point quadrature identity,
  positive semidefiniteness, exact shifted Legendre endpoint coupling
  `glRefStiffMatrix k 0 (Fin.last k) = (-1) ^ k * 2 / (k * (k + 1))`, and positive semidefiniteness
  of its periodic bandwidth-truncation masks.

## References

* Joy Saha, Jun Yang, Peimeng Yin, *Low-cost non-iterative Sylvester solvers for dynamical
  low-rank approximation of reaction-diffusion equations*, arXiv:2610.18419 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators Polynomial

namespace FiniteElement

/-! ### Boundary conditions and degree-of-freedom counts -/

/-- One-dimensional boundary condition for mass-lumped Gauss–Lobatto–Legendre `P_k` elements. -/
inductive BoundaryCondition
  | dirichlet | neumann | periodic
  deriving DecidableEq, Repr

/-- Number of active degrees of freedom on a uniform 1D mesh of `M` elements of polynomial
degree `k` under boundary condition `bc`. -/
def glDofCount (M k : ℕ) : BoundaryCondition → ℕ
  | .dirichlet => M * k - 1
  | .neumann => M * k + 1
  | .periodic => M * k

@[simp, grind =] theorem glDofCount_dirichlet (M k : ℕ) : glDofCount M k .dirichlet = M * k - 1 :=
  rfl

@[simp, grind =] theorem glDofCount_neumann (M k : ℕ) : glDofCount M k .neumann = M * k + 1 := rfl

@[simp, grind =] theorem glDofCount_periodic (M k : ℕ) : glDofCount M k .periodic = M * k := rfl

/-! ### Uniform 1D mesh, global GLL nodes, and assembled weights -/

/-- Vertex `a + i * ((b - a) / M)` of a uniform `M`-element partition of `[a, b]`. -/
noncomputable def uniformMeshNode (a b : ℝ) (M : ℕ) (i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (M : ℝ))

/-- Definitional expansion of `FiniteElement.uniformMeshNode`. -/
theorem uniformMeshNode_def (a b : ℝ) (M i : ℕ) :
    uniformMeshNode a b M i = a + (i : ℝ) * ((b - a) / (M : ℝ)) := rfl

@[simp, grind =] theorem uniformMeshNode_zero (a b : ℝ) (M : ℕ) : uniformMeshNode a b M 0 = a := by
  simp [uniformMeshNode]

/-- The right-most mesh vertex `uniformMeshNode a b M M` equals `b` when `1 ≤ M`. -/
theorem uniformMeshNode_last (a b : ℝ) {M : ℕ} (hM : 1 ≤ M) : uniformMeshNode a b M M = b := by
  simp [uniformMeshNode, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)]

/-- Stepwise recurrence `uniformMeshNode a b M (i + 1) = uniformMeshNode a b M i + (b - a) / M`. -/
theorem uniformMeshNode_succ (a b : ℝ) (M i : ℕ) :
    uniformMeshNode a b M (i + 1) = uniformMeshNode a b M i + (b - a) / (M : ℝ) := by
  simp only [uniformMeshNode, Nat.cast_add, Nat.cast_one]; ring

/-- Global Gauss–Lobatto–Legendre node `p : Fin (M * k + 1)` on `[a, b]` with `M` uniform
elements of degree `k`. -/
noncomputable def glGlobalNode (a b : ℝ) (M k : ℕ) (p : Fin (M * k + 1)) : ℝ :=
  if p.val = M * k then b
  else if hk : k = 0 then a
  else uniformMeshNode a b M (p.val / k) + ((b - a) / (M : ℝ)) *
    Quadrature.gaussLobattoUnitNodes k
      ⟨p.val % k, (Nat.mod_lt _ (Nat.pos_of_ne_zero hk)).trans (Nat.lt_succ_self k)⟩

/-- Definitional expansion of `FiniteElement.glGlobalNode`. -/
theorem glGlobalNode_def (a b : ℝ) (M k : ℕ) (p : Fin (M * k + 1)) :
    glGlobalNode a b M k p = if p.val = M * k then b else if hk : k = 0 then a
      else uniformMeshNode a b M (p.val / k) + ((b - a) / (M : ℝ)) *
        Quadrature.gaussLobattoUnitNodes k
          ⟨p.val % k, (Nat.mod_lt _ (Nat.pos_of_ne_zero hk)).trans (Nat.lt_succ_self k)⟩ := rfl

/-- The first global GLL node `glGlobalNode a b M k 0` equals `a` when `1 ≤ M` and `1 ≤ k`. -/
theorem glGlobalNode_zero (a b : ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    glGlobalNode a b M k 0 = a := by
  have hk0 : k ≠ 0 := by omega
  rw [glGlobalNode, ite_eq_right (by rw [Fin.val_zero]; exact (Nat.mul_pos hM hk).ne),
    dite_eq_right hk0, show (⟨(0 : Fin (M * k + 1)).val % k,
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)).trans (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = 0 from
      Fin.ext (by simp), Quadrature.gaussLobattoUnitNodes_zero]; simp

/-- The last global GLL node `glGlobalNode a b M k (Fin.last (M * k))` equals `b`. -/
theorem glGlobalNode_last (a b : ℝ) (M k : ℕ) :
    glGlobalNode a b M k (Fin.last (M * k)) = b := by simp [glGlobalNode]

/-- On element `e : Fin M` and local index `l : Fin (k + 1)`, the global node at `e * k + l`
equals the affine image `x_e + h * ξ_l`. -/
theorem glGlobalNode_elem_loc (a b : ℝ) {M k : ℕ} (hk : 1 ≤ k) (e : Fin M) (l : Fin (k + 1)) :
    glGlobalNode a b M k ⟨e.val * k + l.val, by nlinarith [e.isLt, l.isLt]⟩ =
      uniformMeshNode a b M e.val +
        ((b - a) / (M : ℝ)) * Quadrature.gaussLobattoUnitNodes k l := by
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨e⟩).ne')
  have hk0 : k ≠ 0 := by omega
  by_cases hlast : l.val = k
  · rw [show l = Fin.last k from Fin.ext hlast, Quadrature.gaussLobattoUnitNodes_last hk, mul_one,
      ← uniformMeshNode_succ]
    have hsum : e.val * k + (Fin.last k).val = (e.val + 1) * k := by simp; ring
    by_cases he : e.val + 1 = M
    · rw [glGlobalNode, ite_eq_left (by change e.val * k + (Fin.last k).val = M * k; rw [hsum, he]),
        he, uniformMeshNode_last a b hM]
    · have hlt : (e.val + 1) * k < M * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
      rw [glGlobalNode,
        ite_eq_right (by change e.val * k + (Fin.last k).val ≠ M * k; rw [hsum]; exact hlt.ne),
        dite_eq_right hk0,
        show (e.val * k + (Fin.last k).val) / k = e.val + 1 from hsum ▸ Nat.mul_div_cancel _ hk,
        show (⟨(e.val * k + (Fin.last k).val) % k, _⟩ : Fin (k + 1)) = 0 from Fin.ext (by
          change (e.val * k + (Fin.last k).val) % k = 0; rw [hsum, Nat.mul_mod_left]),
        Quadrature.gaussLobattoUnitNodes_zero, mul_zero, add_zero]
  · have hl_lt : l.val < k := by omega
    rw [glGlobalNode, ite_eq_right (by nlinarith [e.isLt]), dite_eq_right hk0,
      show (e.val * k + l.val) / k = e.val by
        rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hl_lt, add_zero],
      show (⟨(e.val * k + l.val) % k, _⟩ : Fin (k + 1)) = l from
        Fin.ext (by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl_lt])]

private theorem fin_div_lt {M k : ℕ} (p : Fin (M * k + 1)) (h : p.val ≠ M * k) :
    p.val / k < M :=
  Nat.div_lt_of_lt_mul (calc p.val < M * k := by have := p.isLt; omega
    _ = k * M := Nat.mul_comm M k)

private theorem sub_one_mul_add {m k : ℕ} (hm : 1 ≤ m) : (m - 1) * k + k = m * k := by
  cases m with | zero => omega | succ n => simp [Nat.add_mul]

/-- Global Gauss–Lobatto–Legendre nodes on `[a, b]` are strictly increasing for `a < b`,
`1 ≤ M`, `1 ≤ k`. -/
theorem strictMono_glGlobalNode {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M)
    (hk : 1 ≤ k) : StrictMono (glGlobalNode a b M k) := by
  have hh : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  let e : Fin M := ⟨i.val / k, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
  let l : Fin (k + 1) := ⟨i.val % k, (Nat.mod_lt i.val hk).trans (Nat.lt_succ_self k)⟩
  let l' : Fin (k + 1) := ⟨i.val % k + 1, Nat.succ_lt_succ (Nat.mod_lt i.val hk)⟩
  have hdiv : e.val * k + l.val = i.val := by
    dsimp [e, l]; rw [mul_comm]; exact Nat.div_add_mod i.val k
  rw [show i.castSucc = ⟨e.val * k + l.val, by nlinarith [e.isLt, l.isLt]⟩ from
        Fin.ext (by simp [hdiv]),
      show i.succ = ⟨e.val * k + l'.val, by nlinarith [e.isLt, l'.isLt]⟩ from
        Fin.ext (by change i.val + 1 = e.val * k + (i.val % k + 1); dsimp [l] at hdiv; omega),
      glGlobalNode_elem_loc a b hk e l, glGlobalNode_elem_loc a b hk e l']
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Quadrature.strictMono_gaussLobattoUnitNodes hk (show l < l' by simp [Fin.lt_def, l, l'])) hh) _

/-- Assembled global Gauss–Lobatto–Legendre lumped weight at global node `p : Fin (M * k + 1)`,
summing the scaled element weights `((b - a) / M) * ω_l` over all `(e, l)` incident to `p`. -/
noncomputable def glGlobalWeight (a b : ℝ) (M k : ℕ) (p : Fin (M * k + 1)) : ℝ :=
  ∑ e : Fin M, ∑ l : Fin (k + 1), if e.val * k + l.val = p.val then
    ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l else 0

/-- Definitional expansion of `FiniteElement.glGlobalWeight`. -/
theorem glGlobalWeight_def (a b : ℝ) (M k : ℕ) (p : Fin (M * k + 1)) :
    glGlobalWeight a b M k p = ∑ e : Fin M, ∑ l : Fin (k + 1), if e.val * k + l.val = p.val then
      ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l else 0 := rfl

private theorem glGlobalWeight_sum_elem (a b : ℝ) {M k : ℕ} (p : Fin (M * k + 1)) (e : Fin M) :
    (∑ l : Fin (k + 1), if e.val * k + l.val = p.val then
        ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l else 0) =
      if h : e.val * k ≤ p.val ∧ p.val ≤ e.val * k + k then
        ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights
          ⟨p.val - e.val * k, by omega⟩
      else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p.val - e.val * k, by omega⟩ (Finset.mem_univ _)]
    · exact ite_eq_left (by simp; omega)
    · intro l _ hl; exact ite_eq_right (fun heq ↦ hl (Fin.ext (by simp; omega)))
  · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right (by omega)

/-- At the left endpoint `p = 0`, the assembled global weight is `h * ω_0`. -/
theorem glGlobalWeight_zero (a b : ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    glGlobalWeight a b M k 0 =
      ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights 0 := by
  rw [glGlobalWeight_def]; simp_rw [glGlobalWeight_sum_elem a b]
  rw [Finset.sum_eq_single_of_mem (⟨0, hM⟩ : Fin M) (Finset.mem_univ _)]
  · simp
  · intro e _ he
    have := Nat.mul_pos (Nat.pos_of_ne_zero fun h ↦ he (Fin.ext h)) hk
    exact dite_eq_right (by simp only [Fin.val_zero]; omega)

/-- At the right endpoint `p = M * k`, the assembled global weight is `h * ω_k`. -/
theorem glGlobalWeight_last (a b : ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    glGlobalWeight a b M k (Fin.last (M * k)) =
      ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights (Fin.last k) := by
  rw [glGlobalWeight_def]; simp_rw [glGlobalWeight_sum_elem a b]
  have hMk := sub_one_mul_add (k := k) hM
  rw [Finset.sum_eq_single_of_mem (⟨M - 1, by omega⟩ : Fin M) (Finset.mem_univ _)]
  · rw [dite_eq_left (by simp; omega)]; congr 2; exact Fin.ext (by simp; omega)
  · intro e _ he
    have hlt := Nat.mul_lt_mul_of_pos_right
      (by have : e.val ≠ M - 1 := fun h ↦ he (Fin.ext h); omega : e.val + 1 < M) hk
    have : e.val * k + k = (e.val + 1) * k := by ring
    exact dite_eq_right (by simp only [Fin.val_last]; omega)

/-- At an interior element interface `p = m * k` (`1 ≤ m < M`), the assembled global weight is
`h * (ω_k + ω_0)`. -/
theorem glGlobalWeight_interface (a b : ℝ) {M k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m)
    (hmM : m < M) :
    glGlobalWeight a b M k ⟨m * k, by nlinarith⟩ =
      ((b - a) / (M : ℝ)) *
        ((Quadrature.gaussLobattoUnitRule k).weights (Fin.last k) +
          (Quadrature.gaussLobattoUnitRule k).weights 0) := by
  let p : Fin (M * k + 1) := ⟨m * k, by nlinarith⟩; change glGlobalWeight a b M k p = _
  rw [glGlobalWeight_def]; simp_rw [glGlobalWeight_sum_elem a b p]
  let eL : Fin M := ⟨m - 1, by omega⟩; let eR : Fin M := ⟨m, hmM⟩
  have heLR : eL ≠ eR := fun h ↦ by have := congrArg Fin.val h; dsimp [eL, eR] at this; omega
  have hmk := sub_one_mul_add (k := k) hm1
  rw [← Finset.sum_subset (Finset.subset_univ {eL, eR}) fun e _ he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have : e.val ≠ m - 1 := fun h ↦ he.1 (Fin.ext h)
    have : e.val ≠ m := fun h ↦ he.2 (Fin.ext h)
    refine dite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    have := Nat.le_of_mul_le_mul_right h1 hk
    have := Nat.le_of_mul_le_mul_right (by change m * k ≤ e.val * k + k at h2; nlinarith :
      m * k ≤ (e.val + 1) * k) hk; omega, Finset.sum_pair heLR]
  rw [dite_eq_left (by change (m - 1) * k ≤ m * k ∧ m * k ≤ (m - 1) * k + k; omega),
    dite_eq_left (by change m * k ≤ m * k ∧ m * k ≤ m * k + k; omega),
    show (⟨p.val - eL.val * k, by dsimp [p, eL]; omega⟩ : Fin (k + 1)) = Fin.last k from
      Fin.ext (by change m * k - (m - 1) * k = k; omega),
    show (⟨p.val - eR.val * k, by dsimp [p, eR]; omega⟩ : Fin (k + 1)) = 0 from
      Fin.ext (by change m * k - m * k = 0; omega), mul_add]

/-- At a strictly interior node `p = e * k + l` (`1 ≤ l < k`), the assembled global weight is
`h * ω_l`. -/
theorem glGlobalWeight_interior (a b : ℝ) {M k : ℕ} (e : Fin M) (l : Fin (k + 1))
    (hl0 : 1 ≤ l.val) (hlk : l.val < k) :
    glGlobalWeight a b M k ⟨e.val * k + l.val, by nlinarith [e.isLt]⟩ =
      ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l := by
  let p : Fin (M * k + 1) := ⟨e.val * k + l.val, by nlinarith [e.isLt]⟩
  change glGlobalWeight a b M k p = _
  rw [glGlobalWeight_def]; simp_rw [glGlobalWeight_sum_elem a b p]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · rw [dite_eq_left (by
      change e.val * k ≤ e.val * k + l.val ∧ e.val * k + l.val ≤ e.val * k + k; omega)]
    congr 2; exact Fin.ext (by change e.val * k + l.val - e.val * k = l.val; omega)
  · intro e' _ he'; refine dite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ he' (Fin.ext h)) with hlt | hgt <;>
      have := Nat.mul_le_mul_right k (by assumption) <;> dsimp [p] at h1 h2 <;> nlinarith

/-- Every assembled global GLL weight is strictly positive when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem glGlobalWeight_pos {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (p : Fin (M * k + 1)) : 0 < glGlobalWeight a b M k p := by
  have hh : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hw := Quadrature.isPositive_gaussLobattoUnitRule hk
  by_cases hp0 : p.val = 0
  · rw [show p = 0 from Fin.ext hp0, glGlobalWeight_zero a b hM hk]; exact mul_pos hh (hw 0)
  · by_cases hplast : p.val = M * k
    · rw [show p = Fin.last (M * k) from Fin.ext hplast, glGlobalWeight_last a b hM hk]
      exact mul_pos hh (hw (Fin.last k))
    · have hdiv_lt : p.val / k < M := fin_div_lt p hplast
      by_cases hmod : p.val % k = 0
      · have hdiv : p.val / k * k = p.val := by
          have := Nat.div_add_mod p.val k; rw [hmod, add_zero, mul_comm] at this; exact this
        have hm1 : 1 ≤ p.val / k := by
          by_contra h0; rw [Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0), zero_mul] at hdiv; omega
        rw [show p = ⟨(p.val / k) * k, by nlinarith⟩ from Fin.ext hdiv.symm,
          glGlobalWeight_interface a b hk hm1 hdiv_lt]
        exact mul_pos hh (add_pos (hw (Fin.last k)) (hw 0))
      · let e : Fin M := ⟨p.val / k, hdiv_lt⟩
        let l : Fin (k + 1) := ⟨p.val % k, (Nat.mod_lt _ hk).trans (Nat.lt_succ_self k)⟩
        have hsum : e.val * k + l.val = p.val := by
          dsimp [e, l]; rw [mul_comm]; exact Nat.div_add_mod p.val k
        rw [show p = ⟨e.val * k + l.val, by rw [hsum]; exact p.isLt⟩ from Fin.ext hsum.symm,
          glGlobalWeight_interior a b e l (by dsimp [l]; omega) (Nat.mod_lt _ hk)]
        exact mul_pos hh (hw l)

/-- Assembled periodic Gauss–Lobatto–Legendre lumped weight at DOF `p : Fin (M * k)`,
identifying the two domain endpoints `0` and `M * k`. -/
noncomputable def glPeriodicWeight (a b : ℝ) (M k : ℕ) (p : Fin (M * k)) : ℝ :=
  ∑ e : Fin M, ∑ l : Fin (k + 1),
    if (e.val * k + l.val) % (M * k) = p.val then
      ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l else 0

/-- Definitional expansion of `FiniteElement.glPeriodicWeight`. -/
theorem glPeriodicWeight_def (a b : ℝ) (M k : ℕ) (p : Fin (M * k)) :
    glPeriodicWeight a b M k p =
      ∑ e : Fin M, ∑ l : Fin (k + 1),
        if (e.val * k + l.val) % (M * k) = p.val then
          ((b - a) / (M : ℝ)) * (Quadrature.gaussLobattoUnitRule k).weights l else 0 := rfl

/-- At the periodic wrap-around node `p = 0`, the periodic weight equals the sum of the two
endpoint weights `glGlobalWeight 0 + glGlobalWeight (M * k)`. -/
theorem glPeriodicWeight_zero (a b : ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    glPeriodicWeight a b M k ⟨0, Nat.mul_pos hM hk⟩ =
      glGlobalWeight a b M k 0 + glGlobalWeight a b M k (Fin.last (M * k)) := by
  have hMk : 0 < M * k := Nat.mul_pos hM hk
  rw [glPeriodicWeight_def, glGlobalWeight_def, glGlobalWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hle : e.val * k + l.val ≤ M * k := by nlinarith [e.isLt, l.isLt]
  by_cases h0 : e.val * k + l.val = 0
  · simp only [h0, Nat.zero_mod, ↓reduceIte, Fin.val_zero, Fin.val_last, hMk.ne, add_zero]
  · by_cases hlast : e.val * k + l.val = M * k
    · simp only [hlast, Nat.mod_self, ↓reduceIte, Fin.val_zero, Fin.val_last, hMk.ne', zero_add]
    · simp only [Nat.mod_eq_of_lt (by omega : e.val * k + l.val < M * k), h0, ↓reduceIte,
        Fin.val_zero, Fin.val_last, hlast, add_zero]

/-- At any nonzero periodic DOF `p.val ≠ 0`, `glPeriodicWeight` equals `glGlobalWeight`. -/
theorem glPeriodicWeight_of_ne_zero (a b : ℝ) {M k : ℕ} (p : Fin (M * k)) (hp : p.val ≠ 0) :
    glPeriodicWeight a b M k p = glGlobalWeight a b M k ⟨p.val, by omega⟩ := by
  rw [glPeriodicWeight_def, glGlobalWeight_def]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hle : e.val * k + l.val ≤ M * k := by nlinarith [e.isLt, l.isLt]
  suffices (e.val * k + l.val) % (M * k) = p.val ↔ e.val * k + l.val = p.val by simp only [this]
  refine ⟨fun hmod ↦ ?_, fun heq ↦ by rw [heq, Nat.mod_eq_of_lt p.isLt]⟩
  by_cases hlt : e.val * k + l.val < M * k
  · rwa [Nat.mod_eq_of_lt hlt] at hmod
  · rw [show e.val * k + l.val = M * k by omega, Nat.mod_self] at hmod; exact (hp hmod.symm).elim

/-- Every assembled periodic GLL weight is strictly positive when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem glPeriodicWeight_pos {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (p : Fin (M * k)) : 0 < glPeriodicWeight a b M k p := by
  by_cases hp : p.val = 0
  · rw [show p = ⟨0, Nat.mul_pos hM hk⟩ from Fin.ext hp, glPeriodicWeight_zero a b hM hk]
    exact add_pos (glGlobalWeight_pos hab hM hk 0) (glGlobalWeight_pos hab hM hk _)
  · rw [glPeriodicWeight_of_ne_zero a b p hp]; exact glGlobalWeight_pos hab hM hk _

/-! ### Reference GLL Lagrange element stiffness matrix -/

private theorem continuous_poly_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 := by
  rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by ext t; simp]
  exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).intervalIntegrable 0 1

/-- Reference `(k + 1) × (k + 1)` Gauss–Lobatto–Legendre Lagrange element stiffness matrix on
`[0, 1]`, with entries `∫ t in 0..1, (L_p)'(t) * (L_q)'(t)`. -/
noncomputable def glRefStiffMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ ∫ t in (0 : ℝ)..1,
    (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval t *
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q).derivative.eval t

/-- Definitional expansion of `FiniteElement.glRefStiffMatrix`. -/
theorem glRefStiffMatrix_def (k : ℕ) :
    glRefStiffMatrix k = Matrix.of fun p q ↦ ∫ t in (0 : ℝ)..1,
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval t *
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q).derivative.eval t := rfl

@[simp, grind =] theorem glRefStiffMatrix_apply (k : ℕ) (p q : Fin (k + 1)) :
    glRefStiffMatrix k p q = ∫ t in (0 : ℝ)..1,
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval t *
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q).derivative.eval t := rfl

private theorem natDegree_gll_basis_le (k : ℕ) (p : Fin (k + 1)) :
    (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).natDegree ≤ k := by
  have hdeg := Lagrange.degree_basis (Quadrature.injective_gaussLobattoUnitNodes k).injOn
    (Finset.mem_univ p)
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg
  exact natDegree_le_of_degree_le hdeg.le

/-- Exactness of GLL quadrature for the reference stiffness matrix: for `1 ≤ k`, the exact `L²`
derivative inner product equals the GLL quadrature sum because `deg(L_p' * L_q') ≤ 2 * k - 2`. -/
theorem glRefStiffMatrix_eq_quadrature {k : ℕ} (hk : 1 ≤ k) (p q : Fin (k + 1)) :
    glRefStiffMatrix k p q = ∑ r : Fin (k + 1), (Quadrature.gaussLobattoUnitRule k).weights r *
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval
        (Quadrature.gaussLobattoUnitNodes k r) *
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q).derivative.eval
        (Quadrature.gaussLobattoUnitNodes k r) := by
  let Lp := Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p
  let Lq := Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q
  have := (natDegree_derivative_le Lp).trans (Nat.sub_le_sub_right (natDegree_gll_basis_le k p) 1)
  have := (natDegree_derivative_le Lq).trans (Nat.sub_le_sub_right (natDegree_gll_basis_le k q) 1)
  have hexact := Quadrature.isExactOfDegree_gaussLobattoUnitRule hk (Lp.derivative * Lq.derivative)
    (natDegree_mul_le.trans (by omega))
  rw [glRefStiffMatrix_apply, show (fun t ↦ Lp.derivative.eval t * Lq.derivative.eval t) =
      fun t ↦ (Lp.derivative * Lq.derivative).eval t by ext t; simp,
    ← hexact, Quadrature.UnitRule.eval_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Quadrature.gaussLobattoUnitRule_nodes, smul_eq_mul, eval_mul]; ring

/-- The reference GLL element stiffness matrix is symmetric. -/
theorem isSymm_glRefStiffMatrix (k : ℕ) : (glRefStiffMatrix k).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, glRefStiffMatrix_apply, mul_comm]

/-- Quadratic-form formula for the reference GLL element stiffness matrix via GLL quadrature. -/
theorem dotProduct_mulVec_glRefStiffMatrix_eq_quadrature {k : ℕ} (hk : 1 ≤ k)
    (z : Fin (k + 1) → ℝ) :
    z ⬝ᵥ (glRefStiffMatrix k *ᵥ z) =
      ∑ r : Fin (k + 1), (Quadrature.gaussLobattoUnitRule k).weights r *
        (∑ p : Fin (k + 1), z p *
          (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval
            (Quadrature.gaussLobattoUnitNodes k r)) ^ 2 := by
  simp only [dotProduct, mulVec, glRefStiffMatrix_eq_quadrature hk, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Quadratic-form formula for the reference GLL element stiffness matrix as an exact `L²`
derivative integral `∫ t in 0..1, ((∑ p, z p • L_p)'(t)) ^ 2`. -/
theorem dotProduct_mulVec_glRefStiffMatrix_eq_integral (k : ℕ) (z : Fin (k + 1) → ℝ) :
    z ⬝ᵥ (glRefStiffMatrix k *ᵥ z) = ∫ t in (0 : ℝ)..1, (∑ p : Fin (k + 1),
      z p * (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval
        t) ^ 2 := by
  let term : Fin (k + 1) → Fin (k + 1) → ℝ → ℝ := fun p q t ↦
    z p * ((Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval t *
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) q).derivative.eval t * z q)
  have hcont : ∀ p q, Continuous (term p q) := fun p q ↦ continuous_const.mul
    (((continuous_poly_eval _).mul (continuous_poly_eval _)).mul continuous_const)
  simp_rw [show ∀ t : ℝ, (∑ p : Fin (k + 1), z p *
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) p).derivative.eval t) ^ 2 =
      ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), term p q t from fun _ ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by dsimp [term]; ring]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦
    intervalIntegrable_finset_sum Finset.univ fun q _ ↦ hcont p q]
  simp only [dotProduct, mulVec, glRefStiffMatrix_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun q _ ↦ (hcont p q).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [term]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- The reference GLL element stiffness matrix is positive semidefinite for `1 ≤ k`. -/
theorem posSemidef_glRefStiffMatrix {k : ℕ} (hk : 1 ≤ k) : (glRefStiffMatrix k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_glRefStiffMatrix k) fun z ↦ ?_
  simp only [star_trivial, dotProduct_mulVec_glRefStiffMatrix_eq_quadrature hk]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (Quadrature.isPositive_gaussLobattoUnitRule hk r).le (sq_nonneg _)

/-- Scaled element stiffness matrix `h⁻¹ • glRefStiffMatrix k` is symmetric. -/
theorem isSymm_scaled_glRefStiffMatrix {h : ℝ} (k : ℕ) : (h⁻¹ • glRefStiffMatrix k).IsSymm :=
  (isSymm_glRefStiffMatrix k).smul h⁻¹

/-- Scaled element stiffness matrix `h⁻¹ • glRefStiffMatrix k` (`h > 0`, `1 ≤ k`) is PSD. -/
theorem posSemidef_scaled_glRefStiffMatrix {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    (h⁻¹ • glRefStiffMatrix k).PosSemidef :=
  (posSemidef_glRefStiffMatrix hk).smul (inv_nonneg.mpr hh.le)

/-! ### Shifted Legendre ODE and endpoint stiffness coupling `K_{0, k}` -/

private theorem shiftedLegendreReal_eval_zero (k : ℕ) :
    (Quadrature.shiftedLegendreReal k).eval 0 = 1 := by
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.eval_map, Polynomial.eval₂_at_zero,
    Polynomial.coeff_shiftedLegendre]; simp

private theorem shiftedLegendreReal_eval_one (k : ℕ) :
    (Quadrature.shiftedLegendreReal k).eval 1 = (-1 : ℝ) ^ k := by
  have hsym := Polynomial.shiftedLegendre_eval_symm k (R := ℝ) (0 : ℝ)
  have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext fun _ ↦ rfl
  simp only [sub_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, halg,
    ← Quadrature.shiftedLegendreReal_def, shiftedLegendreReal_eval_zero] at hsym
  have h1 := congrArg (fun t ↦ (-1 : ℝ) ^ k * t) hsym
  rw [← mul_assoc, ← mul_pow] at h1; norm_num at h1; exact h1.symm

private theorem integral_poly_ibp (u v : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
      u.eval 1 * v.eval 1 - u.eval 0 * v.eval 0 -
        ∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
    (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x) (fun x _ ↦ v.hasDerivAt x)
    (fun x _ ↦ u.hasDerivAt x) ((continuous_poly_eval v.derivative).intervalIntegrable _ _)
    ((continuous_poly_eval u.derivative).intervalIntegrable _ _)
  simp_rw [mul_comm (u.derivative.eval _), mul_comm (u.eval _)]; linarith

private theorem poly_int_mul (p q : ℝ[X]) :
    IntervalIntegrable (fun x ↦ p.eval x * q.eval x) MeasureTheory.volume 0 1 :=
  ((continuous_poly_eval p).mul (continuous_poly_eval q)).intervalIntegrable _ _

private theorem shiftedLegendreReal_ode (k : ℕ) :
    (Polynomial.X * (1 - Polynomial.X) * (Quadrature.shiftedLegendreReal k).derivative).derivative =
      -Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * Quadrature.shiftedLegendreReal k := by
  let P := Quadrature.shiftedLegendreReal k; let X1 : ℝ[X] := Polynomial.X * (1 - Polynomial.X)
  let c : ℝ := (k : ℝ) * ((k : ℝ) + 1); let D : ℝ[X] := (X1 * P.derivative).derivative + C c * P
  suffices hD0 : D = 0 by simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hD0
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hX1_deg : X1.natDegree ≤ 2 := natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le h1X)
  rcases k with _ | m
  · have hP0 : P = 1 := by
      rw [show P = Quadrature.shiftedLegendreReal 0 from rfl, Quadrature.shiftedLegendreReal_def,
        Polynomial.shiftedLegendre]; simp
    simp [D, c, hP0]
  · have hPdeg : P.natDegree = m + 1 := Quadrature.natDegree_shiftedLegendreReal (m + 1)
    have hP'_deg := (natDegree_derivative_le P).trans (by omega : P.natDegree - 1 ≤ m)
    have hD_le : D.natDegree ≤ m + 1 := (natDegree_add_le _ _).trans (max_le (by
      have := natDegree_derivative_le (X1 * P.derivative)
      have := natDegree_mul_le.trans (Nat.add_le_add hX1_deg hP'_deg); omega)
      ((natDegree_C_mul_le _ _).trans hPdeg.le))
    have hlt : D.natDegree < m + 1 := lt_of_le_of_ne hD_le fun heq ↦ by
      have hd1 : (X1 * P.derivative).coeff (m + 2) = -((m + 1 : ℕ) : ℝ) * P.coeff (m + 1) := by
        rw [show X1 = X - X ^ 2 by dsimp [X1]; ring, sub_mul, coeff_sub, coeff_X_mul,
          show X ^ 2 * P.derivative = X * (X * P.derivative) by ring, coeff_X_mul, coeff_X_mul,
          coeff_derivative, coeff_derivative,
          coeff_eq_zero_of_natDegree_lt (hPdeg ▸ Nat.lt_succ_self (m + 1))]; push_cast; ring
      have hne := leadingCoeff_ne_zero.mpr fun h0 : D = 0 ↦ by rw [h0, natDegree_zero] at heq; omega
      rw [leadingCoeff, heq] at hne; exact hne (by
        simp only [D, c, coeff_add, coeff_derivative, hd1, coeff_C_mul]; push_cast; ring)
    have hD_ortho : ∫ x in (0 : ℝ)..1, D.eval x * D.eval x = 0 := by
      have hX01 : ∀ q : ℝ[X], (X1 * q).eval 0 = 0 ∧ (X1 * q).eval 1 = 0 := fun q ↦ by simp [X1]
      have h1 : ∫ x in (0 : ℝ)..1, (X1 * P.derivative).derivative.eval x * D.eval x = 0 := by
        rw [integral_poly_ibp (X1 * P.derivative) D, (hX01 _).1, (hX01 _).2,
          zero_mul, zero_mul, sub_self, zero_sub]
        simp_rw [show ∀ x : ℝ, (X1 * P.derivative).eval x * D.derivative.eval x =
            (X1 * D.derivative).eval x * P.derivative.eval x from fun _ ↦ by simp [eval_mul]; ring]
        have h2 := integral_poly_ibp (X1 * D.derivative) P
        rw [(hX01 _).1, (hX01 _).2, zero_mul, zero_mul, sub_self, zero_sub] at h2
        have hdeg_q : (X1 * D.derivative).derivative.natDegree < m + 1 := by
          have := natDegree_derivative_le (X1 * D.derivative)
          have := natDegree_mul_le.trans (Nat.add_le_add_right hX1_deg D.derivative.natDegree)
          have := natDegree_derivative_le D
          by_cases hD1 : D.natDegree = 0
          · rw [derivative_eq_zero.mpr hD1]; simp
          · omega
        have h3 : ∫ x in (0 : ℝ)..1, (X1 * D.derivative).derivative.eval x * P.eval x = 0 := by
          simpa [mul_comm] using Quadrature.integral_shiftedLegendreReal_mul_eq_zero hdeg_q
        linarith
      have h2 : ∫ x in (0 : ℝ)..1, (C c * P).eval x * D.eval x = 0 := by
        simp_rw [show ∀ x : ℝ, (C c * P).eval x * D.eval x = c * (P.eval x * D.eval x) from
          fun _ ↦ by simp [mul_assoc]]
        rw [intervalIntegral.integral_const_mul,
          Quadrature.integral_shiftedLegendreReal_mul_eq_zero hlt, mul_zero]
      simp_rw [show ∀ x : ℝ, D.eval x * D.eval x =
          (X1 * P.derivative).derivative.eval x * D.eval x + (C c * P).eval x * D.eval x from
        fun _ ↦ by simp only [D, eval_add]; ring]
      rw [intervalIntegral.integral_add (poly_int_mul _ D) (poly_int_mul _ D), h1, h2, add_zero]
    by_contra hDne
    have hpos : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < (D * D).eval c := by
      by_contra hnone; push Not at hnone
      exact hDne (eq_zero_of_infinite_isRoot D ((Set.Icc_infinite zero_lt_one).mono fun x hx ↦
        mul_self_eq_zero.mp (le_antisymm (by simpa using hnone x hx) (mul_self_nonneg _))))
    have hgt : 0 < ∫ x in (0 : ℝ)..1, (D * D).eval x := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const
        (continuous_poly_eval (D * D)).continuousOn (fun _ _ ↦ by simp [mul_self_nonneg]) hpos
    simp only [eval_mul] at hgt; linarith

private theorem shiftedLegendreReal_ode_eval (k : ℕ) (t : ℝ) :
    t * (1 - t) * (Quadrature.shiftedLegendreReal k).derivative.derivative.eval t +
      (1 - 2 * t) * (Quadrature.shiftedLegendreReal k).derivative.eval t =
      -((k : ℝ) * ((k : ℝ) + 1)) * (Quadrature.shiftedLegendreReal k).eval t := by
  have h := congrArg (Polynomial.eval t) (shiftedLegendreReal_ode k)
  simp only [derivative_mul, derivative_X, derivative_sub, derivative_one, zero_sub, one_mul,
    mul_neg, mul_one, eval_add, eval_mul, eval_neg, eval_sub, eval_one, eval_X, eval_C] at h
  linarith

private theorem shiftedLegendreReal_deriv_zero (k : ℕ) :
    (Quadrature.shiftedLegendreReal k).derivative.eval 0 = -(k : ℝ) * ((k : ℝ) + 1) := by
  have h := shiftedLegendreReal_ode_eval k 0; rw [shiftedLegendreReal_eval_zero] at h; linarith

private theorem shiftedLegendreReal_deriv_one (k : ℕ) :
    (Quadrature.shiftedLegendreReal k).derivative.eval 1 =
      (-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1) := by
  have h := shiftedLegendreReal_ode_eval k 1; rw [shiftedLegendreReal_eval_one] at h; linarith

private theorem eq_of_gll_nodes_eval_eq {k : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ k)
    (hq : q.natDegree ≤ k) (heq : ∀ j : Fin (k + 1),
      p.eval (Quadrature.gaussLobattoUnitNodes k j) =
        q.eval (Quadrature.gaussLobattoUnitNodes k j)) : p = q := by
  by_contra hne; have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le : (p - q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp hq)
  have hroots :
      Finset.univ.image (Quadrature.gaussLobattoUnitNodes k) ⊆ (p - q).roots.toFinset := by
    intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hsub_ne).mpr (by simp [IsRoot, heq j]))
  have hcard : k + 1 ≤ (p - q).natDegree :=
    calc k + 1 = (Finset.univ.image (Quadrature.gaussLobattoUnitNodes k)).card := by
          rw [Finset.card_image_of_injective _ (Quadrature.injective_gaussLobattoUnitNodes k),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := card_roots' _
  omega

private theorem eval_deriv_shiftedLegendreReal_interior {k : ℕ} (hk : 1 ≤ k) {j : Fin (k + 1)}
    (hj0 : j ≠ 0) (hjl : j ≠ Fin.last k) :
    (Quadrature.shiftedLegendreReal k).derivative.eval
      (Quadrature.gaussLobattoUnitNodes k j) = 0 := by
  have hroot := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hk j
  have hj_pos : 0 < Quadrature.gaussLobattoUnitNodes k j :=
    Quadrature.gaussLobattoUnitNodes_zero k ▸
      Quadrature.strictMono_gaussLobattoUnitNodes hk (Fin.pos_of_ne_zero hj0)
  have hj_lt : Quadrature.gaussLobattoUnitNodes k j < 1 :=
    Quadrature.gaussLobattoUnitNodes_last hk ▸
      Quadrature.strictMono_gaussLobattoUnitNodes hk (lt_of_le_of_ne (Fin.le_last j) hjl)
  simp only [eval_mul, eval_sub, eval_one, eval_X] at hroot
  rcases mul_eq_zero.mp hroot with h1 | h2
  · rcases mul_eq_zero.mp h1 with h1a | h1b <;> linarith
  · exact h2

private theorem lagrange_basis_gll_zero {k : ℕ} (hk : 1 ≤ k) :
    Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) 0 =
      C ((-(k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        ((1 - X) * (Quadrature.shiftedLegendreReal k).derivative) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdenom : -(k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by nlinarith
  refine eq_of_gll_nodes_eval_eq (natDegree_gll_basis_le k 0) ?_ fun j ↦ ?_
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have : (Quadrature.shiftedLegendreReal k).derivative.natDegree ≤ k - 1 :=
      (natDegree_derivative_le _).trans (by simp)
    omega
  · by_cases hj0 : j = 0
    · subst hj0; rw [Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoUnitNodes k).injOn
        (Finset.mem_univ _)]
      simp only [Quadrature.gaussLobattoUnitNodes_zero, eval_mul, eval_C, eval_sub, eval_one,
        eval_X, sub_zero, one_mul, shiftedLegendreReal_deriv_zero, inv_mul_cancel₀ hdenom]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hj0) (Finset.mem_univ _)]
      by_cases hjl : j = Fin.last k
      · subst hjl; simp [Quadrature.gaussLobattoUnitNodes_last hk]
      · simp [eval_deriv_shiftedLegendreReal_interior hk hj0 hjl]

private theorem lagrange_basis_gll_last {k : ℕ} (hk : 1 ≤ k) :
    Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) (Fin.last k) =
      C (((-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        (X * (Quadrature.shiftedLegendreReal k).derivative) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdenom : (-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk'.ne') (by linarith)
  refine eq_of_gll_nodes_eval_eq (natDegree_gll_basis_le k (Fin.last k)) ?_ fun j ↦ ?_
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := natDegree_X_le (R := ℝ)
    have : (Quadrature.shiftedLegendreReal k).derivative.natDegree ≤ k - 1 :=
      (natDegree_derivative_le _).trans (by simp)
    omega
  · by_cases hjl : j = Fin.last k
    · subst hjl; rw [Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoUnitNodes k).injOn
        (Finset.mem_univ _)]
      simp only [Quadrature.gaussLobattoUnitNodes_last hk, eval_mul, eval_C, eval_X, one_mul,
        shiftedLegendreReal_deriv_one, inv_mul_cancel₀ hdenom]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hjl) (Finset.mem_univ _)]
      by_cases hj0 : j = 0
      · subst hj0; simp [Quadrature.gaussLobattoUnitNodes_zero]
      · simp [eval_deriv_shiftedLegendreReal_interior hk hj0 hjl]

/-- Exact endpoint coupling of the reference GLL stiffness matrix:
`glRefStiffMatrix k 0 (Fin.last k) = (-1) ^ k * 2 / (k * (k + 1))` for `1 ≤ k`. -/
theorem glRefStiffMatrix_zero_last {k : ℕ} (hk : 1 ≤ k) :
    glRefStiffMatrix k 0 (Fin.last k) = (-1 : ℝ) ^ k * 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  let P := Quadrature.shiftedLegendreReal k; have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkk : (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := mul_ne_zero hk'.ne' (by linarith)
  have hPPdd : ∫ t in (0 : ℝ)..1, P.eval t * P.derivative.derivative.eval t = 0 :=
    Quadrature.integral_shiftedLegendreReal_mul_eq_zero (by
      have := natDegree_derivative_le P.derivative; have := natDegree_derivative_le P
      have hP : P.natDegree = k := Quadrature.natDegree_shiftedLegendreReal k
      by_cases hk1 : k = 1
      · subst hk1; rw [derivative_eq_zero.mpr (by omega), natDegree_zero]; omega
      · omega)
  have hP'sq : ∫ t in (0 : ℝ)..1, P.derivative.eval t * P.derivative.eval t =
      2 * ((k : ℝ) * ((k : ℝ) + 1)) := by
    have hibp := integral_poly_ibp P P.derivative
    rw [hPPdd, shiftedLegendreReal_eval_one, shiftedLegendreReal_deriv_one,
      shiftedLegendreReal_eval_zero, shiftedLegendreReal_deriv_zero] at hibp
    have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1)) =
        (k : ℝ) * ((k : ℝ) + 1) := by rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hcross : ∫ t in (0 : ℝ)..1,
      ((1 - X) * P.derivative).derivative.eval t * (X * P.derivative).derivative.eval t =
      -(2 * ((k : ℝ) * ((k : ℝ) + 1))) := by
    simp_rw [show ∀ t : ℝ, ((1 - X) * P.derivative).derivative.eval t *
          (X * P.derivative).derivative.eval t = -(P.derivative.eval t * P.derivative.eval t) -
          ((k : ℝ) * ((k : ℝ) + 1)) * (P.eval t * P.derivative.derivative.eval t) from fun t ↦ by
        simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, zero_sub, one_mul,
          neg_mul, eval_add, eval_mul, eval_neg, eval_sub, eval_one, eval_X]
        linear_combination P.derivative.derivative.eval t * shiftedLegendreReal_ode_eval k t]
    rw [intervalIntegral.integral_sub
        (show IntervalIntegrable (fun t ↦ -(P.derivative.eval t * P.derivative.eval t))
          MeasureTheory.volume 0 1 from (poly_int_mul _ _).neg)
        ((poly_int_mul P P.derivative.derivative).const_mul _),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hP'sq, hPPdd]; ring
  rw [glRefStiffMatrix_apply, lagrange_basis_gll_zero hk, lagrange_basis_gll_last hk]
  have hrew : ∫ t in (0 : ℝ)..1, (C ((-(k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        ((1 - X) * P.derivative)).derivative.eval t *
      (C (((-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1))⁻¹) * (X * P.derivative)).derivative.eval t =
      ((-(k : ℝ) * ((k : ℝ) + 1))⁻¹ * ((-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        ∫ t in (0 : ℝ)..1, ((1 - X) * P.derivative).derivative.eval t *
          (X * P.derivative).derivative.eval t := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]; ring
  rw [hrew, hcross]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hdenom_ne : -(k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by nlinarith
  have hdenom2_ne : (-1 : ℝ) ^ k * (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hkk
  field_simp [hdenom_ne, hdenom2_ne, hkk]; rw [sq, hsign]

private theorem sq_integral_le_integral_sq_poly (p : ℝ[X]) :
    (p.eval 1 - p.eval 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (p.derivative.eval t) ^ 2 := by
  set c : ℝ := p.eval 1 - p.eval 0
  have hftc : ∫ t in (0 : ℝ)..1, p.derivative.eval t = c := by
    simpa [c] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ p.hasDerivAt t) ((continuous_poly_eval p.derivative).intervalIntegrable _ _)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (p.derivative.eval t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  simp_rw [show ∀ t : ℝ, (p.derivative.eval t - c) ^ 2 =
      (p.derivative.eval t) ^ 2 - 2 * c * p.derivative.eval t + c ^ 2 from fun _ ↦ by ring] at hnn
  have hi1 : IntervalIntegrable (fun t ↦ (p.derivative.eval t) ^ 2) MeasureTheory.volume 0 1 :=
    ((continuous_poly_eval p.derivative).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ 2 * c * p.derivative.eval t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_poly_eval p.derivative)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hftc,
    intervalIntegral.integral_const] at hnn
  simp only [sub_zero, smul_eq_mul, one_mul] at hnn; linarith

private theorem isSymm_mask_glRefStiffMatrix (k : ℕ) (P : Fin (k + 1) → Fin (k + 1) → Prop)
    [DecidableRel P] (hP : ∀ p q, P p q ↔ P q p) :
    (Matrix.of fun p q : Fin (k + 1) ↦ if P p q then 0 else glRefStiffMatrix k p q).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : P q p
  · rw [ite_eq_left h, ite_eq_left ((hP q p).mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((hP p q).mp h')]
    exact (isSymm_glRefStiffMatrix k).apply p q

/-- Positive semidefiniteness of `glRefStiffMatrix k` (`1 ≤ k`) after zeroing interior entries in
the last row and column while retaining the `(0, k)` and `(k, 0)` endpoint couplings. -/
theorem posSemidef_glRefStiffMatrix_truncLastInterior {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.of fun p q : Fin (k + 1) ↦
      if (p.val = k ∧ 1 ≤ q.val ∧ q.val < k) ∨
          (q.val = k ∧ 1 ≤ p.val ∧ p.val < k) then 0 else glRefStiffMatrix k p q).PosSemidef := by
  set T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun p q ↦
    if (p.val = k ∧ 1 ≤ q.val ∧ q.val < k) ∨
        (q.val = k ∧ 1 ≤ p.val ∧ p.val < k) then 0 else glRefStiffMatrix k p q
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_mask_glRefStiffMatrix k _ fun _ _ ↦ or_comm) fun z ↦ ?_
  simp only [star_trivial]
  let z' : Fin (k + 1) → ℝ := fun p ↦ if p = Fin.last k then 0 else z p
  have h0_ne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hquad : z ⬝ᵥ (T *ᵥ z) = z' ⬝ᵥ (glRefStiffMatrix k *ᵥ z') +
      2 * glRefStiffMatrix k 0 (Fin.last k) * z 0 * z (Fin.last k) +
      glRefStiffMatrix k (Fin.last k) (Fin.last k) * (z (Fin.last k)) ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]; simp_rw [Fin.sum_univ_castSucc]
    have hsplit : ∀ f : Fin k → ℝ,
        ∑ p : Fin k, f p = f ⟨0, hk⟩ + ∑ p ∈ Finset.univ.erase ⟨0, hk⟩, f p :=
      fun f ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hKsym := (isSymm_glRefStiffMatrix k).apply 0 (Fin.last k)
    have h0eq : (⟨0, hk⟩ : Fin k).castSucc = (0 : Fin (k + 1)) := rfl
    have h1 : ∀ p : Fin k, ∑ q : Fin k, z p.castSucc * (T p.castSucc q.castSucc * z q.castSucc) =
        ∑ q : Fin k, z' p.castSucc * (glRefStiffMatrix k p.castSucc q.castSucc * z' q.castSucc) :=
      fun p ↦ Finset.sum_congr rfl fun q _ ↦ by
        simp [-glRefStiffMatrix_apply, T, z', Fin.castSucc_ne_last, p.isLt.ne, q.isLt.ne]
    have hpos : ∀ {p : Fin k}, p ∈ Finset.univ.erase ⟨0, hk⟩ → 1 ≤ p.val := fun {p} hp ↦ by
      have : p.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hp).1 (Fin.ext h); omega
    have h2 : ∑ p : Fin k, z p.castSucc * (T p.castSucc (Fin.last k) * z (Fin.last k)) =
        z 0 * (glRefStiffMatrix k 0 (Fin.last k) * z (Fin.last k)) := by
      rw [hsplit, Finset.sum_eq_zero fun p hp ↦ by
        simp [-glRefStiffMatrix_apply, T, hpos hp, p.isLt], add_zero, h0eq]
      simp [-glRefStiffMatrix_apply, T]
    have h3 : ∑ q : Fin k, z (Fin.last k) * (T (Fin.last k) q.castSucc * z q.castSucc) =
        z (Fin.last k) * (glRefStiffMatrix k (Fin.last k) 0 * z 0) := by
      rw [hsplit, Finset.sum_eq_zero fun q hq ↦ by
        simp [-glRefStiffMatrix_apply, T, hpos hq, q.isLt], add_zero, h0eq]
      simp [-glRefStiffMatrix_apply, T]
    simp_rw [Finset.sum_add_distrib, h1, h2, h3]; simp [-glRefStiffMatrix_apply, T, z', hKsym]; ring
  rw [hquad]; let ξ := Quadrature.gaussLobattoUnitNodes k
  let poly : ℝ[X] := ∑ p : Fin (k + 1), C (z' p) * Lagrange.basis Finset.univ ξ p
  have hpoly_eval : ∀ j : Fin (k + 1), poly.eval (ξ j) = z' j := fun j ↦ by
    simp only [poly, eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
      Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoUnitNodes k).injOn
        (Finset.mem_univ _), mul_one]
    intro p _ hp; rw [Lagrange.eval_basis_of_ne hp (Finset.mem_univ _), mul_zero]
  have hz'_ge : (z 0) ^ 2 ≤ z' ⬝ᵥ (glRefStiffMatrix k *ᵥ z') := by
    rw [dotProduct_mulVec_glRefStiffMatrix_eq_integral]
    have hcs := sq_integral_le_integral_sq_poly poly
    rw [show poly.eval 1 = 0 by
          simpa [ξ, Quadrature.gaussLobattoUnitNodes_last hk, z'] using hpoly_eval (Fin.last k),
      show poly.eval 0 = z 0 by
        simpa [ξ, Quadrature.gaussLobattoUnitNodes_zero, z', h0_ne] using hpoly_eval 0,
      zero_sub, neg_sq] at hcs
    simpa [poly, eval_finsetSum] using hcs
  have hkk : 1 ≤ glRefStiffMatrix k (Fin.last k) (Fin.last k) := by
    have hle := sq_integral_le_integral_sq_poly (Lagrange.basis Finset.univ ξ (Fin.last k))
    have h1 := Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoUnitNodes k).injOn
      (Finset.mem_univ (Fin.last k))
    have h0 := Lagrange.eval_basis_of_ne (v := Quadrature.gaussLobattoUnitNodes k)
      h0_ne.symm (Finset.mem_univ (0 : Fin (k + 1)))
    rw [Quadrature.gaussLobattoUnitNodes_last hk] at h1
    rw [Quadrature.gaussLobattoUnitNodes_zero k] at h0
    rw [h1, h0, sub_zero, one_pow] at hle; simpa [glRefStiffMatrix_apply, ξ, sq] using hle
  have habs : |glRefStiffMatrix k 0 (Fin.last k)| ≤ 1 := by
    rw [glRefStiffMatrix_zero_last hk, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1)), div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; nlinarith
  have hcross : -(2 * |z 0| * |z (Fin.last k)|) ≤
      2 * glRefStiffMatrix k 0 (Fin.last k) * z 0 * z (Fin.last k) := by
    have h1 : |glRefStiffMatrix k 0 (Fin.last k) * z 0 * z (Fin.last k)| ≤
        |z 0| * |z (Fin.last k)| := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) habs
    linarith [neg_abs_le (glRefStiffMatrix k 0 (Fin.last k) * z 0 * z (Fin.last k))]
  nlinarith [sq_nonneg (z (Fin.last k)), sq_abs (z 0), sq_abs (z (Fin.last k)),
    sq_nonneg (|z 0| - |z (Fin.last k)|)]

/-- Positive semidefiniteness of `glRefStiffMatrix k` (`1 ≤ k`) after zeroing all off-diagonal
entries in the last row and column. -/
theorem posSemidef_glRefStiffMatrix_blockLast {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.of fun p q : Fin (k + 1) ↦
      if (p.val = k ∧ q.val < k) ∨ (q.val = k ∧ p.val < k) then 0
      else glRefStiffMatrix k p q).PosSemidef := by
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun p q ↦
    if (p.val = k ∧ q.val < k) ∨ (q.val = k ∧ p.val < k) then 0 else glRefStiffMatrix k p q
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_mask_glRefStiffMatrix k _ fun _ _ ↦ or_comm) fun z ↦ ?_
  simp only [star_trivial]
  let z0 : Fin (k + 1) → ℝ := fun p ↦ if p = Fin.last k then 0 else z p
  let z1 : Fin (k + 1) → ℝ := fun p ↦ if p = Fin.last k then z p else 0
  have hdecomp : z ⬝ᵥ (B *ᵥ z) =
      z0 ⬝ᵥ (glRefStiffMatrix k *ᵥ z0) + z1 ⬝ᵥ (glRefStiffMatrix k *ᵥ z1) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hp_lt : p ≠ Fin.last k → p.val < k := fun h ↦
      lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) fun he ↦ h (Fin.ext he)
    have hq_lt : q ≠ Fin.last k → q.val < k := fun h ↦
      lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) fun he ↦ h (Fin.ext he)
    by_cases hp : p = Fin.last k <;> by_cases hq : q = Fin.last k
    · subst hp hq; simp [-glRefStiffMatrix_apply, B, z0, z1]
    · subst hp; simp [-glRefStiffMatrix_apply, B, z0, z1, hq, hq_lt hq]
    · subst hq; simp [-glRefStiffMatrix_apply, B, z0, z1, hp, hp_lt hp]
    · simp [-glRefStiffMatrix_apply, B, z0, z1, hp, hq, (hp_lt hp).ne, (hq_lt hq).ne]
  rw [hdecomp]; have hpsd := posSemidef_glRefStiffMatrix hk
  exact add_nonneg (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z0)
    (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z1)

/-- Exact `(k + 1)`-point `P_1` GLL unit weights: both endpoint weights equal `1 / 2`. -/
theorem gaussLobattoUnitRule_one_weights :
    (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 ∧
      (Quadrature.gaussLobattoUnitRule 1).weights 1 = 1 / 2 := by
  have h1 := Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 1) le_rfl
  have hw0 := h1 1 (by simp); have hw1 := h1 X (by simp)
  simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLobattoUnitRule_nodes, smul_eq_mul,
    eval_one, eval_X, mul_one, intervalIntegral.integral_const, sub_zero] at hw0 hw1
  rw [Fin.sum_univ_two] at hw0 hw1
  rw [Quadrature.gaussLobattoUnitNodes_zero 1,
    show Quadrature.gaussLobattoUnitNodes 1 1 = 1 from Quadrature.gaussLobattoUnitNodes_last le_rfl,
    mul_zero, zero_add, mul_one,
    show ∫ t in (0 : ℝ)..1, t = 1 / 2 by rw [integral_id]; norm_num] at hw1
  exact ⟨by linarith, hw1⟩

/-- Exact `2 × 2` entries of the `P_1` (`k = 1`) reference GLL stiffness matrix on `[0, 1]`. -/
theorem glRefStiffMatrix_one :
    glRefStiffMatrix 1 0 0 = 1 ∧ glRefStiffMatrix 1 0 1 = -1 ∧
      glRefStiffMatrix 1 1 0 = -1 ∧ glRefStiffMatrix 1 1 1 = 1 := by
  have h01 : glRefStiffMatrix 1 0 1 = -1 := by
    have := glRefStiffMatrix_zero_last (k := 1) le_rfl; norm_num at this; exact this
  have hP1 : (Quadrature.shiftedLegendreReal 1).derivative = -C (2 : ℝ) := by
    rw [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre]
    simp [Finset.sum_range_succ, C_ofNat]; norm_num
  have hL0 : Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes 1) 0 =
      (1 - X : ℝ[X]) := by
    rw [lagrange_basis_gll_zero (k := 1) le_rfl, hP1]; ext n; simp; ring
  have hL1 : Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes 1) 1 = X := by
    have := lagrange_basis_gll_last (k := 1) le_rfl
    rw [show Fin.last 1 = (1 : Fin 2) from rfl, hP1] at this; rw [this]; ext n; simp; ring
  exact ⟨by rw [glRefStiffMatrix_apply, hL0]; simp, h01,
    by rw [(isSymm_glRefStiffMatrix 1).apply 0 1, h01], by rw [glRefStiffMatrix_apply, hL1]; simp⟩

end FiniteElement
