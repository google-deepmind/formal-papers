module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multidimensional Lattice Difference Calculus and Discrete Differential Forms

This module develops coordinate lattice shift operators, forward and backward finite-difference
operators, discrete 1-forms and skew-symmetric discrete 2-forms on `ℤ^d`, discrete exterior
derivatives, Discrete Stokes' Theorems on elementary 3-cubes and rectangular 3D lattice boxes,
the discrete Poincaré lemma `d(dα) = 0` for 1-forms, the elementary 4-cell cocycle identity for
2-forms, and explicit 2D (`ℤ → ℤ → α`) and 3D (`ℤ → ℤ → ℤ → α`) grid specializations.

## Main definitions

- **Lattice shifts & differences (`ℤ^d`)**: `PaperLib.Dynamics.shiftStep`,
  `PaperLib.Dynamics.shiftFwd`, `PaperLib.Dynamics.shiftBwd`, `PaperLib.Dynamics.fwdDiff`,
  `PaperLib.Dynamics.bwdDiff`.
- **Discrete forms & exterior derivatives**: `PaperLib.Dynamics.DiscreteOneForm`,
  `PaperLib.Dynamics.DiscreteTwoForm`, `PaperLib.Dynamics.DiscreteTwoForm.ofAntisymmetrize`,
  `PaperLib.Dynamics.zeroFormExteriorDeriv`, `PaperLib.Dynamics.oneFormExteriorDeriv`,
  `PaperLib.Dynamics.cubeExteriorDeriv`.
- **2D and 3D grid specializations**: `PaperLib.Dynamics.shift2P`, `PaperLib.Dynamics.shift2Q`,
  `PaperLib.Dynamics.shift2PInv`, `PaperLib.Dynamics.shift2QInv`, `PaperLib.Dynamics.fwdDiff2P`,
  `PaperLib.Dynamics.fwdDiff2Q`, `PaperLib.Dynamics.shift3P`, `PaperLib.Dynamics.shift3Q`,
  `PaperLib.Dynamics.shift3R`, `PaperLib.Dynamics.shift3PInv`, `PaperLib.Dynamics.shift3QInv`,
  `PaperLib.Dynamics.shift3RInv`, `PaperLib.Dynamics.fwdDiff3P`, `PaperLib.Dynamics.fwdDiff3Q`,
  `PaperLib.Dynamics.fwdDiff3R`, `PaperLib.Dynamics.cubeBoxAction`,
  `PaperLib.Dynamics.gridTwoForm3D`.

## Main results

- **Shift, commutation & discrete Leibniz identities**: `PaperLib.Dynamics.shiftStep_zero`,
  `PaperLib.Dynamics.shiftStep_add`, `PaperLib.Dynamics.shiftFwd_comp_shiftBwd`,
  `PaperLib.Dynamics.shiftBwd_comp_shiftFwd`, `PaperLib.Dynamics.shiftStep_comm`,
  `PaperLib.Dynamics.shiftStep_comm_all`, `PaperLib.Dynamics.shiftFwd_comm`,
  `PaperLib.Dynamics.shiftBwd_comm`, `PaperLib.Dynamics.shiftFwd_shiftBwd_comm`,
  `PaperLib.Dynamics.shiftBwd_fwdDiff`, `PaperLib.Dynamics.shiftFwd_bwdDiff`,
  `PaperLib.Dynamics.shiftStep_fwdDiff`, `PaperLib.Dynamics.shiftFwd_fwdDiff`,
  `PaperLib.Dynamics.shiftBwd_bwdDiff`, `PaperLib.Dynamics.fwdDiff_const`,
  `PaperLib.Dynamics.fwdDiff_add`, `PaperLib.Dynamics.bwdDiff_add`,
  `PaperLib.Dynamics.fwdDiff_sub`, `PaperLib.Dynamics.bwdDiff_sub`,
  `PaperLib.Dynamics.fwdDiff_neg`, `PaperLib.Dynamics.bwdDiff_neg`,
  `PaperLib.Dynamics.fwdDiff_smul`, `PaperLib.Dynamics.bwdDiff_smul`,
  `PaperLib.Dynamics.fwdDiff_mul`, `PaperLib.Dynamics.fwdDiff_mul_symm`,
  `PaperLib.Dynamics.bwdDiff_mul`, `PaperLib.Dynamics.fwdDiff_comm`,
  `PaperLib.Dynamics.bwdDiff_comm`, `PaperLib.Dynamics.fwdDiff_bwdDiff_comm`,
  `PaperLib.Dynamics.sum_Ico_fwdDiff`, `PaperLib.Dynamics.sum_range_fwdDiff`.
- **Discrete Stokes, Poincaré & cocycle theorems**:
  `PaperLib.Dynamics.DiscreteTwoForm.coeff_skew`,
  `PaperLib.Dynamics.DiscreteTwoForm.coeff_self_add_self`,
  `PaperLib.Dynamics.DiscreteTwoForm.coeff_self_eq_zero_of_two_ne_zero`,
  `PaperLib.Dynamics.DiscreteTwoForm.coeff_self_eq_zero`,
  `PaperLib.Dynamics.oneFormExteriorDeriv_zeroFormExteriorDeriv_eq_zero`,
  `PaperLib.Dynamics.oneFormExteriorDeriv_eq_plaquette_boundary`,
  `PaperLib.Dynamics.cubeExteriorDeriv_cycle`,
  `PaperLib.Dynamics.cubeExteriorDeriv_swap_fst_snd`,
  `PaperLib.Dynamics.cubeExteriorDeriv_swap_snd_trd`,
  `PaperLib.Dynamics.cubeExteriorDeriv_eq_boundary_sum`,
  `PaperLib.Dynamics.cubeExteriorDeriv_eq_oriented_boundary_sum`,
  `PaperLib.Dynamics.sum_box_cubeExteriorDeriv_eq_boundary_sum`,
  `PaperLib.Dynamics.cubeExteriorDeriv_oneFormExteriorDeriv_eq_zero`,
  `PaperLib.Dynamics.fourCell_exteriorDeriv_eq_zero`.
- **2D and 3D grid identities & witnesses**:
  `PaperLib.Dynamics.shift2P_shift2Q`, `PaperLib.Dynamics.shift2P_shift2PInv`,
  `PaperLib.Dynamics.shift2Q_shift2QInv`, `PaperLib.Dynamics.fwdDiff2P_fwdDiff2Q`,
  `PaperLib.Dynamics.cubeBoxAction_eq_boundary_sum`,
  `PaperLib.Dynamics.cubeBoxAction_exact_eq_zero`,
  `PaperLib.Dynamics.cubeExteriorDeriv_gridTwoForm3D_eq_cubeBoxAction`,
  `PaperLib.Dynamics.sampleOneForm3`, `PaperLib.Dynamics.sampleOneForm3_exteriorDeriv_ne_zero`,
  `PaperLib.Dynamics.sampleOneForm3_poincare`, `PaperLib.Dynamics.sampleTwoForm3`,
  `PaperLib.Dynamics.sampleTwoForm3_cubeExteriorDeriv_eq_one`,
  `PaperLib.Dynamics.sampleTwoForm4`, `PaperLib.Dynamics.sampleTwoForm4_fourCell_cocycle`.

## References

- P. E. Hydon and E. L. Mansfield, *A Variational Complex for Difference Equations*,
  Foundations of Computational Mathematics (2004), doi:10.1007/s10208-002-0071-9.
- V. E. Adler, A. I. Bobenko, and Yu. B. Suris, *Classification of Integrable Equations on
  Quad-Graphs. The Consistency Approach*, Comm. Math. Phys. (2003), doi:10.1007/s00220-002-0762-8.
- J. Hietarinta, N. Joshi, and F. W. Nijhoff, *Discrete Systems and Integrability*,
  Cambridge University Press (2016), doi:10.1017/cbo9781107337411.
* F. W. Nijhoff, D. J. Zhang, *On the Lagrangian multiform structure of the extended lattice
  Boussinesq system*, arXiv:2312.12684 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Multidimensional lattice shift operators -/

section Shifts

variable {d : ℕ} {α : Type*}

/-- Coordinate lattice shift by `k : ℤ` along axis `i : Fin d` on `(Fin d → ℤ) → α`. -/
@[expose] def shiftStep (i : Fin d) (k : ℤ) (u : (Fin d → ℤ) → α) : (Fin d → ℤ) → α :=
  fun n ↦ u (Function.update n i (n i + k))

/-- Forward unit lattice shift `T_i` along axis `i : Fin d`. -/
@[expose] def shiftFwd (i : Fin d) (u : (Fin d → ℤ) → α) : (Fin d → ℤ) → α := shiftStep i 1 u

/-- Backward unit lattice shift `T_i⁻¹` along axis `i : Fin d`. -/
@[expose] def shiftBwd (i : Fin d) (u : (Fin d → ℤ) → α) : (Fin d → ℤ) → α := shiftStep i (-1) u

theorem shiftStep_def (i : Fin d) (k : ℤ) (u : (Fin d → ℤ) → α) :
    shiftStep i k u = fun n ↦ u (Function.update n i (n i + k)) := rfl

theorem shiftFwd_def (i : Fin d) (u : (Fin d → ℤ) → α) : shiftFwd i u = shiftStep i 1 u := rfl

theorem shiftBwd_def (i : Fin d) (u : (Fin d → ℤ) → α) : shiftBwd i u = shiftStep i (-1) u := rfl

@[grind =] theorem shiftStep_apply (i : Fin d) (k : ℤ) (u : (Fin d → ℤ) → α)
    (n : Fin d → ℤ) : shiftStep i k u n = u (Function.update n i (n i + k)) := rfl

@[grind =] theorem shiftFwd_apply (i : Fin d) (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    shiftFwd i u n = u (Function.update n i (n i + 1)) := rfl

@[grind =] theorem shiftBwd_apply (i : Fin d) (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    shiftBwd i u n = u (Function.update n i (n i + -1)) := rfl

@[simp, grind =] theorem shiftStep_zero (i : Fin d) (u : (Fin d → ℤ) → α) :
    shiftStep i 0 u = u := by
  ext n; simp only [shiftStep_apply, add_zero, Function.update_eq_self]

@[simp, grind =] theorem shiftStep_add (i : Fin d) (k l : ℤ) (u : (Fin d → ℤ) → α) :
    shiftStep i k (shiftStep i l u) = shiftStep i (k + l) u := by
  ext n; simp only [shiftStep_apply, Function.update_self, Function.update_idem, add_assoc]

@[simp, grind =] theorem shiftFwd_comp_shiftBwd (i : Fin d) (u : (Fin d → ℤ) → α) :
    shiftFwd i (shiftBwd i u) = u := by
  rw [shiftFwd_def, shiftBwd_def, shiftStep_add, add_neg_cancel, shiftStep_zero]

@[simp, grind =] theorem shiftBwd_comp_shiftFwd (i : Fin d) (u : (Fin d → ℤ) → α) :
    shiftBwd i (shiftFwd i u) = u := by
  rw [shiftFwd_def, shiftBwd_def, shiftStep_add, neg_add_cancel, shiftStep_zero]

/-- Lattice shifts along distinct coordinate axes `i ≠ j` commute. -/
theorem shiftStep_comm {i j : Fin d} (hij : i ≠ j) (k l : ℤ) (u : (Fin d → ℤ) → α) :
    shiftStep i k (shiftStep j l u) = shiftStep j l (shiftStep i k u) := by
  ext n
  simp only [shiftStep_apply, Function.update_of_ne hij.symm, Function.update_of_ne hij]
  rw [Function.update_comm hij]

/-- Lattice shifts along arbitrary coordinate axes `i, j : Fin d` commute. -/
theorem shiftStep_comm_all (i j : Fin d) (k l : ℤ) (u : (Fin d → ℤ) → α) :
    shiftStep i k (shiftStep j l u) = shiftStep j l (shiftStep i k u) := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [shiftStep_add, add_comm]
  · exact shiftStep_comm hij k l u

theorem shiftFwd_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    shiftFwd i (shiftFwd j u) = shiftFwd j (shiftFwd i u) := shiftStep_comm_all i j 1 1 u

theorem shiftBwd_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    shiftBwd i (shiftBwd j u) = shiftBwd j (shiftBwd i u) := shiftStep_comm_all i j (-1) (-1) u

theorem shiftFwd_shiftBwd_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    shiftFwd i (shiftBwd j u) = shiftBwd j (shiftFwd i u) := shiftStep_comm_all i j 1 (-1) u

end Shifts

/-! ### Forward and backward difference operators -/

section Differences

section SubOps

variable {d : ℕ} {α : Type*} [Sub α]

/-- Forward unit difference operator `Δ_i u = T_i u - u` along axis `i : Fin d`. -/
@[expose] def fwdDiff (i : Fin d) (u : (Fin d → ℤ) → α) : (Fin d → ℤ) → α :=
  fun n ↦ shiftFwd i u n - u n

/-- Backward unit difference operator `∇_i u = u - T_i⁻¹ u` along axis `i : Fin d`. -/
@[expose] def bwdDiff (i : Fin d) (u : (Fin d → ℤ) → α) : (Fin d → ℤ) → α :=
  fun n ↦ u n - shiftBwd i u n

theorem fwdDiff_def (i : Fin d) (u : (Fin d → ℤ) → α) :
    fwdDiff i u = fun n ↦ shiftFwd i u n - u n := rfl

theorem bwdDiff_def (i : Fin d) (u : (Fin d → ℤ) → α) :
    bwdDiff i u = fun n ↦ u n - shiftBwd i u n := rfl

@[grind =] theorem fwdDiff_apply (i : Fin d) (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    fwdDiff i u n = shiftFwd i u n - u n := rfl

@[grind =] theorem bwdDiff_apply (i : Fin d) (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    bwdDiff i u n = u n - shiftBwd i u n := rfl

@[simp, grind =] theorem shiftBwd_fwdDiff (i : Fin d) (u : (Fin d → ℤ) → α) :
    shiftBwd i (fwdDiff i u) = bwdDiff i u := by
  ext n; have h1 : shiftBwd i (shiftFwd i u) n = u n := congrFun (shiftBwd_comp_shiftFwd i u) n
  simp only [shiftBwd_apply, fwdDiff_apply, bwdDiff_apply] at h1 ⊢; rw [h1]

@[simp, grind =] theorem shiftFwd_bwdDiff (i : Fin d) (u : (Fin d → ℤ) → α) :
    shiftFwd i (bwdDiff i u) = fwdDiff i u := by
  ext n; have h1 : shiftFwd i (shiftBwd i u) n = u n := congrFun (shiftFwd_comp_shiftBwd i u) n
  simp only [shiftFwd_apply, bwdDiff_apply, fwdDiff_apply] at h1 ⊢; rw [h1]

theorem shiftStep_fwdDiff (i j : Fin d) (k : ℤ) (u : (Fin d → ℤ) → α) :
    shiftStep i k (fwdDiff j u) = fwdDiff j (shiftStep i k u) := by
  ext n
  have h1 : shiftStep i k (shiftFwd j u) n = shiftFwd j (shiftStep i k u) n :=
    congrFun (shiftStep_comm_all i j k 1 u) n
  simp only [shiftStep_apply, fwdDiff_apply] at h1 ⊢; rw [h1]

theorem shiftFwd_fwdDiff (i j : Fin d) (u : (Fin d → ℤ) → α) :
    shiftFwd i (fwdDiff j u) = fwdDiff j (shiftFwd i u) := shiftStep_fwdDiff i j 1 u

theorem shiftBwd_bwdDiff (i j : Fin d) (u : (Fin d → ℤ) → α) :
    shiftBwd i (bwdDiff j u) = bwdDiff j (shiftBwd i u) := by
  ext n
  have h1 : shiftBwd i (shiftBwd j u) n = shiftBwd j (shiftBwd i u) n :=
    congrFun (shiftBwd_comm i j u) n
  simp only [shiftBwd_apply, bwdDiff_apply] at h1 ⊢; rw [h1]

end SubOps

section AddCommGroupOps

variable {d : ℕ} {α : Type*} [AddCommGroup α]

@[simp] theorem fwdDiff_const (i : Fin d) (c : α) :
    fwdDiff i (fun _ : Fin d → ℤ ↦ c) = 0 := by
  ext; simp only [fwdDiff_apply, shiftFwd_apply, Pi.zero_apply, sub_self]

theorem fwdDiff_add (i : Fin d) (u v : (Fin d → ℤ) → α) :
    fwdDiff i (u + v) = fwdDiff i u + fwdDiff i v := by
  ext n; simp only [fwdDiff_apply, Pi.add_apply, shiftFwd_apply]; abel

theorem bwdDiff_add (i : Fin d) (u v : (Fin d → ℤ) → α) :
    bwdDiff i (u + v) = bwdDiff i u + bwdDiff i v := by
  ext n; simp only [bwdDiff_apply, Pi.add_apply, shiftBwd_apply]; abel

theorem fwdDiff_sub (i : Fin d) (u v : (Fin d → ℤ) → α) :
    fwdDiff i (u - v) = fwdDiff i u - fwdDiff i v := by
  ext n; simp only [fwdDiff_apply, Pi.sub_apply, shiftFwd_apply]; abel

theorem bwdDiff_sub (i : Fin d) (u v : (Fin d → ℤ) → α) :
    bwdDiff i (u - v) = bwdDiff i u - bwdDiff i v := by
  ext n; simp only [bwdDiff_apply, Pi.sub_apply, shiftBwd_apply]; abel

theorem fwdDiff_neg (i : Fin d) (u : (Fin d → ℤ) → α) : fwdDiff i (-u) = -fwdDiff i u := by
  ext n; simp only [fwdDiff_apply, Pi.neg_apply, shiftFwd_apply]; abel

theorem bwdDiff_neg (i : Fin d) (u : (Fin d → ℤ) → α) : bwdDiff i (-u) = -bwdDiff i u := by
  ext n; simp only [bwdDiff_apply, Pi.neg_apply, shiftBwd_apply]; abel

/-- Forward difference operators along arbitrary axes commute: `Δ_i (Δ_j u) = Δ_j (Δ_i u)`. -/
theorem fwdDiff_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    fwdDiff i (fwdDiff j u) = fwdDiff j (fwdDiff i u) := by
  ext n; have hij := congrFun (shiftFwd_comm i j u) n
  simp only [fwdDiff_apply, shiftFwd_apply] at hij ⊢; rw [hij]; abel

/-- Backward difference operators along arbitrary axes commute: `∇_i (∇_j u) = ∇_j (∇_i u)`. -/
theorem bwdDiff_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    bwdDiff i (bwdDiff j u) = bwdDiff j (bwdDiff i u) := by
  ext n; have hij := congrFun (shiftBwd_comm i j u) n
  simp only [bwdDiff_apply, shiftBwd_apply] at hij ⊢; rw [hij]; abel

theorem fwdDiff_bwdDiff_comm (i j : Fin d) (u : (Fin d → ℤ) → α) :
    fwdDiff i (bwdDiff j u) = bwdDiff j (fwdDiff i u) := by
  ext n; have hij := congrFun (shiftFwd_shiftBwd_comm i j u) n
  simp only [fwdDiff_apply, bwdDiff_apply, shiftFwd_apply, shiftBwd_apply] at hij ⊢; rw [hij]; abel

/-- Discrete fundamental theorem of calculus (telescoping sum) for `fwdDiff` along `Finset.Ico a b`
on coordinate line `i`. -/
theorem sum_Ico_fwdDiff {a b : ℤ} (hab : a ≤ b) (i : Fin d)
    (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    ∑ k ∈ Finset.Ico a b, fwdDiff i u (Function.update n i k) =
      u (Function.update n i b) - u (Function.update n i a) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    fwdDiff_apply, shiftFwd_apply, Function.update_self, Function.update_idem]
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ u (Function.update n i (a + k))) (b - a).toNat
  have hmax : a + max (b - a) 0 = b := by omega
  simpa [add_assoc, hmax] using htel

/-- Telescoping sum of `m` unit forward steps along axis `i` starting at `n`. -/
theorem sum_range_fwdDiff (m : ℕ) (i : Fin d) (u : (Fin d → ℤ) → α) (n : Fin d → ℤ) :
    ∑ k ∈ Finset.range m, fwdDiff i u (Function.update n i (n i + k)) =
      shiftStep i m u n - u n := by
  simp only [fwdDiff_apply, shiftFwd_apply, Function.update_self, Function.update_idem]
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ u (Function.update n i (n i + k))) m
  simpa [shiftStep_apply, add_assoc] using htel

end AddCommGroupOps

section ModuleOps

variable {d : ℕ} {R α : Type*} [Semiring R] [AddCommGroup α] [Module R α]

theorem fwdDiff_smul (i : Fin d) (c : R) (u : (Fin d → ℤ) → α) :
    fwdDiff i (c • u) = c • fwdDiff i u := by
  ext n; simp only [fwdDiff_apply, Pi.smul_apply, shiftFwd_apply, smul_sub]

theorem bwdDiff_smul (i : Fin d) (c : R) (u : (Fin d → ℤ) → α) :
    bwdDiff i (c • u) = c • bwdDiff i u := by
  ext n; simp only [bwdDiff_apply, Pi.smul_apply, shiftBwd_apply, smul_sub]

end ModuleOps

section RingOps

variable {d : ℕ} {α : Type*} [Ring α]

/-- Discrete forward Leibniz rule: `Δ_i (u * v) = (T_i u) * Δ_i v + (Δ_i u) * v`. -/
theorem fwdDiff_mul (i : Fin d) (u v : (Fin d → ℤ) → α) :
    fwdDiff i (u * v) = shiftFwd i u * fwdDiff i v + fwdDiff i u * v := by
  ext n; simp only [fwdDiff_apply, Pi.mul_apply, Pi.add_apply, shiftFwd_apply, mul_sub, sub_mul]
  abel

/-- Symmetric discrete forward Leibniz rule: `Δ_i (u * v) = u * Δ_i v + (Δ_i u) * T_i v`. -/
theorem fwdDiff_mul_symm (i : Fin d) (u v : (Fin d → ℤ) → α) :
    fwdDiff i (u * v) = u * fwdDiff i v + fwdDiff i u * shiftFwd i v := by
  ext n; simp only [fwdDiff_apply, Pi.mul_apply, Pi.add_apply, shiftFwd_apply, mul_sub, sub_mul]
  abel

/-- Discrete backward Leibniz rule: `∇_i (u * v) = u * ∇_i v + (∇_i u) * T_i⁻¹ v`. -/
theorem bwdDiff_mul (i : Fin d) (u v : (Fin d → ℤ) → α) :
    bwdDiff i (u * v) = u * bwdDiff i v + bwdDiff i u * shiftBwd i v := by
  ext n; simp only [bwdDiff_apply, Pi.mul_apply, Pi.add_apply, shiftBwd_apply, mul_sub, sub_mul]
  abel

end RingOps

end Differences

/-! ### Discrete 1-forms, discrete 2-forms, exterior derivatives, and Stokes / cocycle theorems -/

section DiscreteForms

/-- A discrete 1-form on `ℤ^d` with values in `K`, assigning a component `coeff i n : K` to each
coordinate edge direction `i : Fin d` at lattice vertex `n : Fin d → ℤ`. -/
@[ext]
structure DiscreteOneForm (d : ℕ) (K : Type*) where
  /-- Component of the discrete 1-form along coordinate direction `i` at lattice vertex `n`. -/
  coeff : Fin d → (Fin d → ℤ) → K

namespace DiscreteOneForm

variable {d : ℕ} {K : Type*}

@[simp] theorem mk_coeff (f : Fin d → (Fin d → ℤ) → K) :
    (⟨f⟩ : DiscreteOneForm d K).coeff = f := rfl

instance [Zero K] : Zero (DiscreteOneForm d K) := ⟨⟨0⟩⟩

@[simp] theorem zero_coeff [Zero K] (i : Fin d) (n : Fin d → ℤ) :
    (0 : DiscreteOneForm d K).coeff i n = 0 := rfl

instance [Add K] : Add (DiscreteOneForm d K) := ⟨fun α β ↦ ⟨α.coeff + β.coeff⟩⟩

@[simp] theorem add_coeff [Add K] (α β : DiscreteOneForm d K) (i : Fin d) (n : Fin d → ℤ) :
    (α + β).coeff i n = α.coeff i n + β.coeff i n := rfl

instance [Neg K] : Neg (DiscreteOneForm d K) := ⟨fun α ↦ ⟨-α.coeff⟩⟩

@[simp] theorem neg_coeff [Neg K] (α : DiscreteOneForm d K) (i : Fin d) (n : Fin d → ℤ) :
    (-α).coeff i n = -α.coeff i n := rfl

instance [Sub K] : Sub (DiscreteOneForm d K) := ⟨fun α β ↦ ⟨α.coeff - β.coeff⟩⟩

@[simp] theorem sub_coeff [Sub K] (α β : DiscreteOneForm d K) (i : Fin d) (n : Fin d → ℤ) :
    (α - β).coeff i n = α.coeff i n - β.coeff i n := rfl

instance {R : Type*} [SMul R K] : SMul R (DiscreteOneForm d K) :=
  ⟨fun c α ↦ ⟨c • α.coeff⟩⟩

@[simp] theorem smul_coeff {R : Type*} [SMul R K] (c : R) (α : DiscreteOneForm d K)
    (i : Fin d) (n : Fin d → ℤ) : (c • α).coeff i n = c • α.coeff i n := rfl

instance [AddCommGroup K] : AddCommGroup (DiscreteOneForm d K) where
  add_assoc α β γ := by ext i n; exact add_assoc _ _ _
  zero_add α := by ext i n; exact zero_add _
  add_zero α := by ext i n; exact add_zero _
  neg_add_cancel α := by ext i n; exact neg_add_cancel _
  add_comm α β := by ext i n; exact add_comm _ _
  sub_eq_add_neg α β := by ext i n; exact sub_eq_add_neg _ _
  nsmul := (· • ·)
  nsmul_zero α := by ext i n; exact zero_smul ℕ _
  nsmul_succ k α := by ext i n; exact succ_nsmul (α.coeff i n) k
  zsmul := (· • ·)
  zsmul_zero' α := by ext i n; exact zero_smul ℤ _
  zsmul_succ' k α := by
    ext i n; change ((k + 1 : ℕ) : ℤ) • α.coeff i n = (k : ℤ) • α.coeff i n + α.coeff i n
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k α := by
    ext i n; change (Int.negSucc k : ℤ) • α.coeff i n = -((k.succ : ℤ) • α.coeff i n)
    rw [negSucc_zsmul, natCast_zsmul]

instance {R : Type*} [Semiring R] [AddCommGroup K] [Module R K] :
    Module R (DiscreteOneForm d K) where
  one_smul α := by ext i n; exact one_smul R (α.coeff i n)
  mul_smul a b α := by ext i n; exact mul_smul a b (α.coeff i n)
  smul_zero a := by ext _ _; exact smul_zero a
  smul_add a α β := by ext i n; exact smul_add a (α.coeff i n) (β.coeff i n)
  add_smul a b α := by ext i n; exact add_smul a b (α.coeff i n)
  zero_smul α := by ext i n; exact zero_smul R (α.coeff i n)

end DiscreteOneForm

/-- A skew-symmetric discrete 2-form on `ℤ^d` with values in `K`, assigning a component
`coeff i j n : K` to each ordered pair of coordinate directions `(i, j)` at vertex `n` such that
`coeff i j n = -coeff j i n`. -/
@[ext]
structure DiscreteTwoForm (d : ℕ) (K : Type*) [Neg K] where
  /-- Component of the discrete 2-form along coordinate plane `(i, j)` at lattice vertex `n`. -/
  coeff : Fin d → Fin d → (Fin d → ℤ) → K
  /-- Skew-symmetry under exchange of coordinate directions `i` and `j`. -/
  skew : ∀ i j n, coeff i j n = -coeff j i n

namespace DiscreteTwoForm

variable {d : ℕ} {K : Type*}

@[simp] theorem mk_coeff [Neg K] (f : Fin d → Fin d → (Fin d → ℤ) → K)
    (hf : ∀ i j n, f i j n = -f j i n) : (⟨f, hf⟩ : DiscreteTwoForm d K).coeff = f := rfl

theorem coeff_skew [Neg K] (ω : DiscreteTwoForm d K) (i j : Fin d) (n : Fin d → ℤ) :
    ω.coeff j i n = -ω.coeff i j n := ω.skew j i n

theorem coeff_self_add_self [AddCommGroup K] (ω : DiscreteTwoForm d K) (i : Fin d) (n : Fin d → ℤ) :
    ω.coeff i i n + ω.coeff i i n = 0 := add_eq_zero_iff_eq_neg.mpr (ω.skew i i n)

theorem coeff_self_eq_zero_of_two_ne_zero [Ring K] [NoZeroDivisors K] (h2 : (2 : K) ≠ 0)
    (ω : DiscreteTwoForm d K) (i : Fin d) (n : Fin d → ℤ) : ω.coeff i i n = 0 := by
  have hmul : (2 : K) * ω.coeff i i n = 0 := by rw [two_mul]; exact ω.coeff_self_add_self i n
  exact (mul_eq_zero.mp hmul).resolve_left h2

@[simp] theorem coeff_self_eq_zero [Ring K] [NoZeroDivisors K] [NeZero (2 : K)]
    (ω : DiscreteTwoForm d K) (i : Fin d) (n : Fin d → ℤ) :
    ω.coeff i i n = 0 := ω.coeff_self_eq_zero_of_two_ne_zero (NeZero.ne 2) i n

/-- Antisymmetrization of an arbitrary `(i, j)`-indexed lattice field into a discrete 2-form with
components `(i, j, n) ↦ F i j n - F j i n`. -/
@[expose] def ofAntisymmetrize [AddGroup K]
    (F : Fin d → Fin d → (Fin d → ℤ) → K) : DiscreteTwoForm d K where
  coeff i j n := F i j n - F j i n
  skew i j n := (neg_sub (F j i n) (F i j n)).symm

@[simp, grind =] theorem ofAntisymmetrize_apply [AddGroup K]
    (F : Fin d → Fin d → (Fin d → ℤ) → K) (i j : Fin d) (n : Fin d → ℤ) :
    (ofAntisymmetrize F).coeff i j n = F i j n - F j i n := rfl

instance [AddCommGroup K] : Zero (DiscreteTwoForm d K) := ⟨⟨0, fun _ _ _ ↦ neg_zero.symm⟩⟩

@[simp] theorem zero_coeff [AddCommGroup K] (i j : Fin d) (n : Fin d → ℤ) :
    (0 : DiscreteTwoForm d K).coeff i j n = 0 := rfl

instance [AddCommGroup K] : Add (DiscreteTwoForm d K) where
  add ω η := ⟨ω.coeff + η.coeff, fun i j n ↦ by
    change ω.coeff i j n + η.coeff i j n = -(ω.coeff j i n + η.coeff j i n)
    rw [ω.skew i j n, η.skew i j n, neg_add]⟩

@[simp] theorem add_coeff [AddCommGroup K] (ω η : DiscreteTwoForm d K)
    (i j : Fin d) (n : Fin d → ℤ) : (ω + η).coeff i j n = ω.coeff i j n + η.coeff i j n := rfl

instance [InvolutiveNeg K] : Neg (DiscreteTwoForm d K) where
  neg ω := ⟨-ω.coeff, fun i j n ↦ by change -ω.coeff i j n = -(-ω.coeff j i n); rw [ω.skew i j n]⟩

@[simp] theorem neg_coeff [InvolutiveNeg K] (ω : DiscreteTwoForm d K)
    (i j : Fin d) (n : Fin d → ℤ) : (-ω).coeff i j n = -ω.coeff i j n := rfl

instance [AddCommGroup K] : Sub (DiscreteTwoForm d K) where
  sub ω η := ⟨ω.coeff - η.coeff, fun i j n ↦ by
    change ω.coeff i j n - η.coeff i j n = -(ω.coeff j i n - η.coeff j i n)
    rw [ω.skew i j n, η.skew i j n]; abel⟩

@[simp] theorem sub_coeff [AddCommGroup K] (ω η : DiscreteTwoForm d K)
    (i j : Fin d) (n : Fin d → ℤ) : (ω - η).coeff i j n = ω.coeff i j n - η.coeff i j n := rfl

instance {R : Type*} [AddCommGroup K] [DistribSMul R K] :
    SMul R (DiscreteTwoForm d K) where
  smul c ω := ⟨c • ω.coeff, fun i j n ↦ by
    change c • ω.coeff i j n = -(c • ω.coeff j i n); rw [ω.skew i j n, smul_neg]⟩

@[simp] theorem smul_coeff {R : Type*} [AddCommGroup K] [DistribSMul R K]
    (c : R) (ω : DiscreteTwoForm d K) (i j : Fin d) (n : Fin d → ℤ) :
    (c • ω).coeff i j n = c • ω.coeff i j n := rfl

instance [AddCommGroup K] : AddCommGroup (DiscreteTwoForm d K) where
  add_assoc ω η θ := by ext i j n; exact add_assoc _ _ _
  zero_add ω := by ext i j n; exact zero_add _
  add_zero ω := by ext i j n; exact add_zero _
  neg_add_cancel ω := by ext i j n; exact neg_add_cancel _
  add_comm ω η := by ext i j n; exact add_comm _ _
  sub_eq_add_neg ω η := by ext i j n; exact sub_eq_add_neg _ _
  nsmul := (· • ·)
  nsmul_zero ω := by ext i j n; exact zero_smul ℕ _
  nsmul_succ k ω := by ext i j n; exact succ_nsmul (ω.coeff i j n) k
  zsmul := (· • ·)
  zsmul_zero' ω := by ext i j n; exact zero_smul ℤ _
  zsmul_succ' k ω := by
    ext i j n
    change ((k + 1 : ℕ) : ℤ) • ω.coeff i j n = (k : ℤ) • ω.coeff i j n + ω.coeff i j n
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k ω := by
    ext i j n; change (Int.negSucc k : ℤ) • ω.coeff i j n = -((k.succ : ℤ) • ω.coeff i j n)
    rw [negSucc_zsmul, natCast_zsmul]

instance {R : Type*} [Semiring R] [AddCommGroup K] [Module R K] :
    Module R (DiscreteTwoForm d K) where
  one_smul ω := by ext i j n; exact one_smul R (ω.coeff i j n)
  mul_smul a b ω := by ext i j n; exact mul_smul a b (ω.coeff i j n)
  smul_zero a := by ext _ _ _; exact smul_zero a
  smul_add a ω η := by ext i j n; exact smul_add a (ω.coeff i j n) (η.coeff i j n)
  add_smul a b ω := by ext i j n; exact add_smul a b (ω.coeff i j n)
  zero_smul ω := by ext i j n; exact zero_smul R (ω.coeff i j n)

end DiscreteTwoForm

/-- Discrete exterior derivative `df` of a 0-form `f : (Fin d → ℤ) → K`, giving `(df)_i = Δ_i f`.
-/
@[expose] def zeroFormExteriorDeriv {d : ℕ} {K : Type*} [Sub K]
    (f : (Fin d → ℤ) → K) : DiscreteOneForm d K where
  coeff i := fwdDiff i f

@[simp] theorem zeroFormExteriorDeriv_coeff {d : ℕ} {K : Type*} [Sub K]
    (f : (Fin d → ℤ) → K) (i : Fin d) : (zeroFormExteriorDeriv f).coeff i = fwdDiff i f := rfl

@[simp, grind =] theorem zeroFormExteriorDeriv_apply {d : ℕ} {K : Type*} [Sub K]
    (f : (Fin d → ℤ) → K) (i : Fin d) (n : Fin d → ℤ) :
    (zeroFormExteriorDeriv f).coeff i n = fwdDiff i f n := rfl

/-- Discrete exterior derivative `dα` of a discrete 1-form `α`, giving the skew-symmetric discrete
2-form `(dα)_{ij}(n) = Δ_i α_j(n) - Δ_j α_i(n)`. -/
@[expose] def oneFormExteriorDeriv {d : ℕ} {K : Type*} [AddGroup K]
    (α : DiscreteOneForm d K) : DiscreteTwoForm d K :=
  DiscreteTwoForm.ofAntisymmetrize fun i j ↦ fwdDiff i (α.coeff j)

@[simp, grind =] theorem oneFormExteriorDeriv_apply {d : ℕ} {K : Type*} [AddGroup K]
    (α : DiscreteOneForm d K) (i j : Fin d) (n : Fin d → ℤ) :
    (oneFormExteriorDeriv α).coeff i j n = fwdDiff i (α.coeff j) n - fwdDiff j (α.coeff i) n :=
  rfl

/-- Exactness of discrete 0-forms: `d(df) = 0` for any lattice field `f : (Fin d → ℤ) → K`. -/
theorem oneFormExteriorDeriv_zeroFormExteriorDeriv_eq_zero {d : ℕ} {K : Type*} [AddCommGroup K]
    (f : (Fin d → ℤ) → K) :
    oneFormExteriorDeriv (zeroFormExteriorDeriv f) = 0 := by
  ext i j n
  simp only [oneFormExteriorDeriv_apply, zeroFormExteriorDeriv_coeff, DiscreteTwoForm.zero_coeff]
  rw [congrFun (fwdDiff_comm i j f) n, sub_self]

/-- Discrete 2D Stokes' (Green's) theorem on an elementary `(i, j)`-plaquette at vertex `n`. -/
theorem oneFormExteriorDeriv_eq_plaquette_boundary {d : ℕ} {K : Type*} [AddCommGroup K]
    (α : DiscreteOneForm d K) (i j : Fin d) (n : Fin d → ℤ) :
    (oneFormExteriorDeriv α).coeff i j n =
      (α.coeff i n + α.coeff j (Function.update n i (n i + 1))) -
        (α.coeff j n + α.coeff i (Function.update n j (n j + 1))) := by
  simp only [oneFormExteriorDeriv_apply, fwdDiff_apply, shiftFwd_apply]; abel

/-- Elementary 3-cube exterior derivative `(dω)_{ijk}(n)` of a discrete 2-form `ω`, given by the
cyclic forward-difference sum `Δ_i ω_{jk}(n) + Δ_j ω_{ki}(n) + Δ_k ω_{ij}(n)`. -/
@[expose] def cubeExteriorDeriv {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) : K :=
  fwdDiff i (ω.coeff j k) n + fwdDiff j (ω.coeff k i) n + fwdDiff k (ω.coeff i j) n

@[grind =] theorem cubeExteriorDeriv_apply {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω i j k n =
      fwdDiff i (ω.coeff j k) n + fwdDiff j (ω.coeff k i) n + fwdDiff k (ω.coeff i j) n := rfl

theorem cubeExteriorDeriv_cycle {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω j k i n = cubeExteriorDeriv ω i j k n := by
  simp only [cubeExteriorDeriv_apply]; abel

theorem cubeExteriorDeriv_swap_fst_snd {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω j i k n = -cubeExteriorDeriv ω i j k n := by
  simp only [cubeExteriorDeriv_apply, fwdDiff_apply, shiftFwd_apply]
  simp_rw [ω.skew i k, ω.skew k j, ω.skew j i]; abel

theorem cubeExteriorDeriv_swap_snd_trd {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω i k j n = -cubeExteriorDeriv ω i j k n := by
  rw [← cubeExteriorDeriv_cycle ω i k j n, cubeExteriorDeriv_swap_fst_snd,
    cubeExteriorDeriv_cycle ω i j k n]

/-- **Discrete Stokes' Theorem on an elementary 3-cube**: `cubeExteriorDeriv ω i j k n` equals the
sum of forward-minus-back face fluxes across the three pairs of opposite faces of the unit 3-cube
anchored at `n`. -/
theorem cubeExteriorDeriv_eq_boundary_sum {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω i j k n =
      (ω.coeff j k (Function.update n i (n i + 1)) - ω.coeff j k n) +
      (ω.coeff k i (Function.update n j (n j + 1)) - ω.coeff k i n) +
      (ω.coeff i j (Function.update n k (n k + 1)) - ω.coeff i j n) := rfl

/-- **Oriented Discrete Stokes' Theorem on an elementary 3-cube**: expressing
`cubeExteriorDeriv ω i j k n` in canonical `(j, k), (i, k), (i, j)` face orientation via
skew-symmetry `ω_{ki} = -ω_{ik}`. -/
theorem cubeExteriorDeriv_eq_oriented_boundary_sum {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv ω i j k n =
      (ω.coeff j k (Function.update n i (n i + 1)) - ω.coeff j k n) -
      (ω.coeff i k (Function.update n j (n j + 1)) - ω.coeff i k n) +
      (ω.coeff i j (Function.update n k (n k + 1)) - ω.coeff i j n) := by
  rw [cubeExteriorDeriv_eq_boundary_sum, ω.skew k i, ω.skew k i]; abel

/-- **Discrete Stokes' Theorem on a 3D rectangular lattice box**: summing
`cubeExteriorDeriv ω i j k` over `[a₁, b₁) × [a₂, b₂) × [a₃, b₃)` along pairwise distinct axes
`i, j, k` telescopes all interior faces to the oriented flux across the 6 boundary faces. -/
theorem sum_box_cubeExteriorDeriv_eq_boundary_sum {d : ℕ} {K : Type*} [AddCommGroup K]
    {i j k : Fin d} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (ω : DiscreteTwoForm d K) (n : Fin d → ℤ) :
    let site : ℤ → ℤ → ℤ → Fin d → ℤ :=
      fun x y z ↦ Function.update (Function.update (Function.update n i x) j y) k z
    ∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
        cubeExteriorDeriv ω i j k (site x y z) =
      (∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
        (ω.coeff j k (site b₁ y z) - ω.coeff j k (site a₁ y z))) +
      (∑ x ∈ Finset.Ico a₁ b₁, ∑ z ∈ Finset.Ico a₃ b₃,
        (ω.coeff k i (site x b₂ z) - ω.coeff k i (site x a₂ z))) +
      (∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂,
        (ω.coeff i j (site x y b₃) - ω.coeff i j (site x y a₃))) := by
  intro site
  have hsi : ∀ x' x y z, Function.update (site x y z) i x' = site x' y z := fun x' x y z ↦ by
    dsimp [site]; rw [Function.update_comm hik.symm, Function.update_comm hij.symm,
      Function.update_idem, Function.update_comm hij, Function.update_comm hik]
  have hsj : ∀ y' x y z, Function.update (site x y z) j y' = site x y' z := fun y' x y z ↦ by
    dsimp [site]; rw [Function.update_comm hjk.symm, Function.update_idem, Function.update_comm hjk]
  have hsk : ∀ z' x y z, Function.update (site x y z) k z' = site x y z' := fun z' x y z ↦ by
    dsimp [site]; rw [Function.update_idem]
  have hsp : ∀ x y z, cubeExteriorDeriv ω i j k (site x y z) =
      fwdDiff i (ω.coeff j k) (site x y z) + fwdDiff j (ω.coeff k i) (site x y z) +
        fwdDiff k (ω.coeff i j) (site x y z) := fun _ _ _ ↦ rfl
  simp_rw [hsp, Finset.sum_add_distrib]
  have hx : (∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
      fwdDiff i (ω.coeff j k) (site x y z)) = ∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
      (ω.coeff j k (site b₁ y z) - ω.coeff j k (site a₁ y z)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    simpa [hsi] using sum_Ico_fwdDiff h₁ i (ω.coeff j k) (site 0 y z)
  have hy : (∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
      fwdDiff j (ω.coeff k i) (site x y z)) = ∑ x ∈ Finset.Ico a₁ b₁, ∑ z ∈ Finset.Ico a₃ b₃,
      (ω.coeff k i (site x b₂ z) - ω.coeff k i (site x a₂ z)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    simpa [hsj] using sum_Ico_fwdDiff h₂ j (ω.coeff k i) (site x 0 z)
  have hz : (∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂, ∑ z ∈ Finset.Ico a₃ b₃,
      fwdDiff k (ω.coeff i j) (site x y z)) = ∑ x ∈ Finset.Ico a₁ b₁, ∑ y ∈ Finset.Ico a₂ b₂,
      (ω.coeff i j (site x y b₃) - ω.coeff i j (site x y a₃)) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      simpa [hsk] using sum_Ico_fwdDiff h₃ k (ω.coeff i j) (site x y 0)
  rw [hx, hy, hz]

/-- **Exactness / Discrete Poincaré Lemma for 1-forms**: the elementary 3-cube exterior derivative
of the exterior derivative of any discrete 1-form vanishes identically: `d(dα) = 0`. -/
theorem cubeExteriorDeriv_oneFormExteriorDeriv_eq_zero {d : ℕ} {K : Type*} [AddCommGroup K]
    (α : DiscreteOneForm d K) (i j k : Fin d) (n : Fin d → ℤ) :
    cubeExteriorDeriv (oneFormExteriorDeriv α) i j k n = 0 := by
  change fwdDiff i (fwdDiff j (α.coeff k) - fwdDiff k (α.coeff j)) n +
    fwdDiff j (fwdDiff k (α.coeff i) - fwdDiff i (α.coeff k)) n +
    fwdDiff k (fwdDiff i (α.coeff j) - fwdDiff j (α.coeff i)) n = 0
  simp only [fwdDiff_sub, Pi.sub_apply]
  rw [congrFun (fwdDiff_comm i j (α.coeff k)) n, congrFun (fwdDiff_comm j k (α.coeff i)) n,
    congrFun (fwdDiff_comm k i (α.coeff j)) n]; abel

/-- **Closedness / Cocycle Identity for 2-forms on an elementary 4-cell**: for every discrete
2-form `ω`, `Δ_i (□ω)_{jkl} - Δ_j (□ω)_{ikl} + Δ_k (□ω)_{ijl} - Δ_l (□ω)_{ijk} = 0`. -/
theorem fourCell_exteriorDeriv_eq_zero {d : ℕ} {K : Type*} [AddCommGroup K]
    (ω : DiscreteTwoForm d K) (i j k l : Fin d) (n : Fin d → ℤ) :
    fwdDiff i (cubeExteriorDeriv ω j k l) n -
      fwdDiff j (cubeExteriorDeriv ω i k l) n +
      fwdDiff k (cubeExteriorDeriv ω i j l) n -
      fwdDiff l (cubeExteriorDeriv ω i j k) n = 0 := by
  have hexp : ∀ a b c : Fin d, cubeExteriorDeriv ω a b c =
      fwdDiff a (ω.coeff b c) + fwdDiff b (ω.coeff c a) + fwdDiff c (ω.coeff a b) :=
    fun _ _ _ ↦ rfl
  simp only [hexp, fwdDiff_add, Pi.add_apply]
  have hik : fwdDiff i (fwdDiff k (ω.coeff l j)) n = -fwdDiff k (fwdDiff i (ω.coeff j l)) n := by
    have hsk : ω.coeff l j = -ω.coeff j l := by ext m; exact ω.skew l j m
    rw [hsk, fwdDiff_neg, fwdDiff_neg, Pi.neg_apply, congrFun (fwdDiff_comm i k (ω.coeff j l)) n]
  have hjl : fwdDiff j (fwdDiff l (ω.coeff i k)) n = -fwdDiff l (fwdDiff j (ω.coeff k i)) n := by
    have hsk : ω.coeff i k = -ω.coeff k i := by ext m; exact ω.skew i k m
    rw [hsk, fwdDiff_neg, fwdDiff_neg, Pi.neg_apply, congrFun (fwdDiff_comm j l (ω.coeff k i)) n]
  rw [congrFun (fwdDiff_comm i j (ω.coeff k l)) n, hik,
    congrFun (fwdDiff_comm i l (ω.coeff j k)) n, congrFun (fwdDiff_comm j k (ω.coeff l i)) n,
    hjl, congrFun (fwdDiff_comm k l (ω.coeff i j)) n]
  abel

end DiscreteForms

/-! ### Two-dimensional lattice grid specializations (`ℤ → ℤ → α`) -/

section Grid2D

variable {α : Type*}

/-- Forward unit shift in the first coordinate on `ℤ → ℤ → α`. -/
@[expose] def shift2P (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ u (m + 1) n

/-- Forward unit shift in the second coordinate on `ℤ → ℤ → α`. -/
@[expose] def shift2Q (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ u m (n + 1)

/-- Backward unit shift in the first coordinate on `ℤ → ℤ → α`. -/
@[expose] def shift2PInv (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ u (m - 1) n

/-- Backward unit shift in the second coordinate on `ℤ → ℤ → α`. -/
@[expose] def shift2QInv (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ u m (n - 1)

/-- Forward difference operator in the first coordinate on `ℤ → ℤ → α`. -/
@[expose] def fwdDiff2P [Sub α] (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ shift2P u m n - u m n

/-- Forward difference operator in the second coordinate on `ℤ → ℤ → α`. -/
@[expose] def fwdDiff2Q [Sub α] (u : ℤ → ℤ → α) : ℤ → ℤ → α := fun m n ↦ shift2Q u m n - u m n

section Lemmas2D

variable (u : ℤ → ℤ → α)

@[grind =] theorem shift2P_apply (m n : ℤ) : shift2P u m n = u (m + 1) n := rfl

@[grind =] theorem shift2Q_apply (m n : ℤ) : shift2Q u m n = u m (n + 1) := rfl

@[grind =] theorem shift2PInv_apply (m n : ℤ) : shift2PInv u m n = u (m - 1) n := rfl

@[grind =] theorem shift2QInv_apply (m n : ℤ) : shift2QInv u m n = u m (n - 1) := rfl

@[simp, grind =] theorem shift2P_shift2PInv : shift2P (shift2PInv u) = u := by
  ext; simp only [shift2P_apply, shift2PInv_apply, Int.add_sub_cancel]

@[simp, grind =] theorem shift2PInv_shift2P : shift2PInv (shift2P u) = u := by
  ext; simp only [shift2PInv_apply, shift2P_apply, Int.sub_add_cancel]

@[simp, grind =] theorem shift2Q_shift2QInv : shift2Q (shift2QInv u) = u := by
  ext; simp only [shift2Q_apply, shift2QInv_apply, Int.add_sub_cancel]

@[simp, grind =] theorem shift2QInv_shift2Q : shift2QInv (shift2Q u) = u := by
  ext; simp only [shift2QInv_apply, shift2Q_apply, Int.sub_add_cancel]

theorem shift2P_shift2Q : shift2P (shift2Q u) = shift2Q (shift2P u) := rfl

theorem shift2P_shift2QInv : shift2P (shift2QInv u) = shift2QInv (shift2P u) := rfl

@[grind =] theorem fwdDiff2P_apply [Sub α] (m n : ℤ) :
    fwdDiff2P u m n = shift2P u m n - u m n := rfl

@[grind =] theorem fwdDiff2Q_apply [Sub α] (m n : ℤ) :
    fwdDiff2Q u m n = shift2Q u m n - u m n := rfl

theorem fwdDiff2P_fwdDiff2Q [AddCommGroup α] :
    fwdDiff2P (fwdDiff2Q u) = fwdDiff2Q (fwdDiff2P u) := by
  ext m n; simp only [fwdDiff2P_apply, fwdDiff2Q_apply, shift2P_apply, shift2Q_apply]; abel

end Lemmas2D

end Grid2D

/-! ### Three-dimensional lattice grid specializations (`ℤ → ℤ → ℤ → α`) -/

section Grid3D

variable {α : Type*}

/-- Forward unit shift in the first coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3P (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u (l + 1) m n

/-- Forward unit shift in the second coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3Q (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u l (m + 1) n

/-- Forward unit shift in the third coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3R (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u l m (n + 1)

/-- Backward unit shift in the first coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3PInv (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u (l - 1) m n

/-- Backward unit shift in the second coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3QInv (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u l (m - 1) n

/-- Backward unit shift in the third coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def shift3RInv (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α := fun l m n ↦ u l m (n - 1)

/-- Forward difference operator in the first coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def fwdDiff3P [Sub α] (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α :=
  fun l m n ↦ shift3P u l m n - u l m n

/-- Forward difference operator in the second coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def fwdDiff3Q [Sub α] (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α :=
  fun l m n ↦ shift3Q u l m n - u l m n

/-- Forward difference operator in the third coordinate on `ℤ → ℤ → ℤ → α`. -/
@[expose] def fwdDiff3R [Sub α] (u : ℤ → ℤ → ℤ → α) : ℤ → ℤ → ℤ → α :=
  fun l m n ↦ shift3R u l m n - u l m n

section Lemmas3D

variable (u : ℤ → ℤ → ℤ → α)

@[grind =] theorem shift3P_apply (l m n : ℤ) : shift3P u l m n = u (l + 1) m n := rfl

@[grind =] theorem shift3Q_apply (l m n : ℤ) : shift3Q u l m n = u l (m + 1) n := rfl

@[grind =] theorem shift3R_apply (l m n : ℤ) : shift3R u l m n = u l m (n + 1) := rfl

@[grind =] theorem shift3PInv_apply (l m n : ℤ) : shift3PInv u l m n = u (l - 1) m n := rfl

@[grind =] theorem shift3QInv_apply (l m n : ℤ) : shift3QInv u l m n = u l (m - 1) n := rfl

@[grind =] theorem shift3RInv_apply (l m n : ℤ) : shift3RInv u l m n = u l m (n - 1) := rfl

@[simp, grind =] theorem shift3P_shift3PInv : shift3P (shift3PInv u) = u := by
  ext; simp only [shift3P_apply, shift3PInv_apply, Int.add_sub_cancel]

@[simp, grind =] theorem shift3PInv_shift3P : shift3PInv (shift3P u) = u := by
  ext; simp only [shift3PInv_apply, shift3P_apply, Int.sub_add_cancel]

@[simp, grind =] theorem shift3Q_shift3QInv : shift3Q (shift3QInv u) = u := by
  ext; simp only [shift3Q_apply, shift3QInv_apply, Int.add_sub_cancel]

@[simp, grind =] theorem shift3QInv_shift3Q : shift3QInv (shift3Q u) = u := by
  ext; simp only [shift3QInv_apply, shift3Q_apply, Int.sub_add_cancel]

@[simp, grind =] theorem shift3R_shift3RInv : shift3R (shift3RInv u) = u := by
  ext; simp only [shift3R_apply, shift3RInv_apply, Int.add_sub_cancel]

@[simp, grind =] theorem shift3RInv_shift3R : shift3RInv (shift3R u) = u := by
  ext; simp only [shift3RInv_apply, shift3R_apply, Int.sub_add_cancel]

theorem shift3P_shift3Q : shift3P (shift3Q u) = shift3Q (shift3P u) := rfl

theorem shift3P_shift3R : shift3P (shift3R u) = shift3R (shift3P u) := rfl

theorem shift3Q_shift3R : shift3Q (shift3R u) = shift3R (shift3Q u) := rfl

@[grind =] theorem fwdDiff3P_apply [Sub α] (l m n : ℤ) :
    fwdDiff3P u l m n = shift3P u l m n - u l m n := rfl

@[grind =] theorem fwdDiff3Q_apply [Sub α] (l m n : ℤ) :
    fwdDiff3Q u l m n = shift3Q u l m n - u l m n := rfl

@[grind =] theorem fwdDiff3R_apply [Sub α] (l m n : ℤ) :
    fwdDiff3R u l m n = shift3R u l m n - u l m n := rfl

theorem fwdDiff3P_fwdDiff3Q [AddCommGroup α] :
    fwdDiff3P (fwdDiff3Q u) = fwdDiff3Q (fwdDiff3P u) := by
  ext l m n; simp only [fwdDiff3P_apply, fwdDiff3Q_apply, shift3P_apply, shift3Q_apply]; abel

theorem fwdDiff3P_fwdDiff3R [AddCommGroup α] :
    fwdDiff3P (fwdDiff3R u) = fwdDiff3R (fwdDiff3P u) := by
  ext l m n; simp only [fwdDiff3P_apply, fwdDiff3R_apply, shift3P_apply, shift3R_apply]; abel

theorem fwdDiff3Q_fwdDiff3R [AddCommGroup α] :
    fwdDiff3Q (fwdDiff3R u) = fwdDiff3R (fwdDiff3Q u) := by
  ext l m n; simp only [fwdDiff3Q_apply, fwdDiff3R_apply, shift3Q_apply, shift3R_apply]; abel

end Lemmas3D

/-- Elementary 3D cube box action `Δ_p L_{qr} + Δ_q L_{rp} + Δ_r L_{pq}` on three 3D lattice face
fields `Lqr, Lrp, Lpq : ℤ → ℤ → ℤ → α`. -/
@[expose] def cubeBoxAction [Add α] [Sub α] (Lqr Lrp Lpq : ℤ → ℤ → ℤ → α) (l m n : ℤ) : α :=
  fwdDiff3P Lqr l m n + fwdDiff3Q Lrp l m n + fwdDiff3R Lpq l m n

@[grind =] theorem cubeBoxAction_apply [Add α] [Sub α]
    (Lqr Lrp Lpq : ℤ → ℤ → ℤ → α) (l m n : ℤ) :
    cubeBoxAction Lqr Lrp Lpq l m n =
      fwdDiff3P Lqr l m n + fwdDiff3Q Lrp l m n + fwdDiff3R Lpq l m n := rfl

/-- 3D Discrete Stokes' Theorem for `cubeBoxAction` on an elementary unit cube. -/
theorem cubeBoxAction_eq_boundary_sum [Add α] [Sub α]
    (Lqr Lrp Lpq : ℤ → ℤ → ℤ → α) (l m n : ℤ) :
    cubeBoxAction Lqr Lrp Lpq l m n =
      (Lqr (l + 1) m n - Lqr l m n) + (Lrp l (m + 1) n - Lrp l m n) +
        (Lpq l m (n + 1) - Lpq l m n) := rfl

/-- Exactness of `cubeBoxAction` on the discrete curl of any 3D discrete 1-form `(Ap, Aq, Ar)`. -/
theorem cubeBoxAction_exact_eq_zero [AddCommGroup α]
    (Ap Aq Ar : ℤ → ℤ → ℤ → α) (l m n : ℤ) :
    cubeBoxAction
      (fun x y z ↦ fwdDiff3Q Ar x y z - fwdDiff3R Aq x y z)
      (fun x y z ↦ fwdDiff3R Ap x y z - fwdDiff3P Ar x y z)
      (fun x y z ↦ fwdDiff3P Aq x y z - fwdDiff3Q Ap x y z) l m n = 0 := by
  simp only [cubeBoxAction_apply, fwdDiff3P_apply, fwdDiff3Q_apply, fwdDiff3R_apply,
    shift3P_apply, shift3Q_apply, shift3R_apply]; abel

/-- Construct a skew-symmetric `DiscreteTwoForm 3 α` from three 3D lattice face components
`(Lqr, Lrp, Lpq)` corresponding to the `(1, 2)`, `(2, 0)`, and `(0, 1)` coordinate planes. -/
@[expose] def gridTwoForm3D [AddCommGroup α] (Lqr Lrp Lpq : ℤ → ℤ → ℤ → α) : DiscreteTwoForm 3 α :=
  DiscreteTwoForm.ofAntisymmetrize fun i j x ↦
    match i.val, j.val with
    | 1, 2 => Lqr (x 0) (x 1) (x 2)
    | 2, 0 => Lrp (x 0) (x 1) (x 2)
    | 0, 1 => Lpq (x 0) (x 1) (x 2)
    | _, _ => 0

/-- Identification of `cubeExteriorDeriv` on `gridTwoForm3D Lqr Lrp Lpq` with `cubeBoxAction`. -/
theorem cubeExteriorDeriv_gridTwoForm3D_eq_cubeBoxAction [AddCommGroup α]
    (Lqr Lrp Lpq : ℤ → ℤ → ℤ → α) (l m n : ℤ) :
    cubeExteriorDeriv (gridTwoForm3D Lqr Lrp Lpq) 0 1 2 ![l, m, n] =
      cubeBoxAction Lqr Lrp Lpq l m n := by
  simp [gridTwoForm3D, cubeExteriorDeriv_apply, cubeBoxAction_apply, fwdDiff_apply, shiftFwd_apply,
    fwdDiff3P_apply, fwdDiff3Q_apply, fwdDiff3R_apply, shift3P_apply, shift3Q_apply, shift3R_apply]

end Grid3D

/-! ### Non-degenerate lattice witnesses -/

section Witnesses

/-- Sample non-constant discrete 1-form on `ℤ^3` with non-zero exterior derivative. -/
@[expose] def sampleOneForm3 : DiscreteOneForm 3 ℤ where
  coeff i x := match i.val with | 0 => x 1 | 1 => 2 * x 0 | _ => x 0 * x 1

theorem sampleOneForm3_exteriorDeriv_ne_zero :
    (oneFormExteriorDeriv sampleOneForm3).coeff 0 1 ![0, 0, 0] ≠ 0 := by decide

theorem sampleOneForm3_poincare (x y z : ℤ) :
    cubeExteriorDeriv (oneFormExteriorDeriv sampleOneForm3) 0 1 2 ![x, y, z] = 0 :=
  cubeExteriorDeriv_oneFormExteriorDeriv_eq_zero sampleOneForm3 0 1 2 ![x, y, z]

/-- Sample non-closed discrete 2-form on `ℤ^3` with unit 3-cube exterior derivative `1`. -/
@[expose] def sampleTwoForm3 : DiscreteTwoForm 3 ℤ :=
  gridTwoForm3D (fun l _ _ ↦ l) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)

theorem sampleTwoForm3_cubeExteriorDeriv_eq_one :
    cubeExteriorDeriv sampleTwoForm3 0 1 2 ![0, 0, 0] = 1 := by decide

/-- Sample discrete 2-form on `ℤ^4` constructed via `DiscreteTwoForm.ofAntisymmetrize`. -/
@[expose] def sampleTwoForm4 : DiscreteTwoForm 4 ℤ :=
  DiscreteTwoForm.ofAntisymmetrize fun i j x ↦ (i.val : ℤ) * x j

theorem sampleTwoForm4_fourCell_cocycle (x y z w : ℤ) :
    fwdDiff 0 (cubeExteriorDeriv sampleTwoForm4 1 2 3) ![x, y, z, w] -
      fwdDiff 1 (cubeExteriorDeriv sampleTwoForm4 0 2 3) ![x, y, z, w] +
      fwdDiff 2 (cubeExteriorDeriv sampleTwoForm4 0 1 3) ![x, y, z, w] -
      fwdDiff 3 (cubeExteriorDeriv sampleTwoForm4 0 1 2) ![x, y, z, w] = 0 :=
  fourCell_exteriorDeriv_eq_zero sampleTwoForm4 0 1 2 3 ![x, y, z, w]

end Witnesses

end PaperLib.Dynamics
