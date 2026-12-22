module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert-Space BiCGSTAB Iteration and Preconditioned Krylov Stabilization

Biconjugate Gradient Stabilized (BiCGSTAB) iteration and shadow-restarted BiCGSTAB over arbitrary
real inner product and Hilbert spaces `H`: state/transition operators (`BiCGSTABState`,
`bicgstabStep`, `bicgstabRestartedStep`, `bicgstabIterate`, `bicgstabRestartedIterate`,
`bicgstabDualKrylovSubspace`), unconditional residual invariance and zero-residual fixed points,
1D steepest-descent orthogonality and optimality, Krylov containment, Sonneveld--van der Vorst
polynomial factorization, Petrov--Galerkin biorthogonality, finite termination on unipotent
perturbations `(A - I)^N = 0`, perturbation and coercivity contraction bounds, and
infinite-dimensional `lp 2` witnesses.

## Main declarations

- `NumericalAnalysis.BiCGSTABState`, `NumericalAnalysis.bicgstabAlpha`,
  `NumericalAnalysis.bicgstabHalfVec`, `NumericalAnalysis.bicgstabOmega`,
  `NumericalAnalysis.bicgstabNextIterate`, `NumericalAnalysis.bicgstabNextResidual`,
  `NumericalAnalysis.bicgstabBeta`, `NumericalAnalysis.bicgstabNextDir`,
  `NumericalAnalysis.bicgstabStep`, `NumericalAnalysis.bicgstabRestartedStep`,
  `NumericalAnalysis.bicgstabInit`, `NumericalAnalysis.bicgstabIterate`,
  `NumericalAnalysis.bicgstabRestartedIterate`, `NumericalAnalysis.bicgstabDualKrylovSubspace`,
  `NumericalAnalysis.bicgstabStep_residual_invariant`,
  `NumericalAnalysis.bicgstabRestartedStep_residual_invariant`,
  `NumericalAnalysis.bicgstabRestartedIterate_residual_eq`,
  `NumericalAnalysis.bicgstabRestartedStep_eq_self_of_r_eq_zero`,
  `NumericalAnalysis.inner_bicgstabNextResidual_eq_zero`,
  `NumericalAnalysis.norm_bicgstabNextResidual_sq`,
  `NumericalAnalysis.norm_bicgstabNextResidual_le`,
  `NumericalAnalysis.bicgstabIterate_mem_krylovSubspace`,
  `NumericalAnalysis.bicgstabRestartedIterate_mem_krylovSubspace`,
  `NumericalAnalysis.exists_bicgstabIterate_residual_poly`,
  `NumericalAnalysis.krylovSubspace_eq_of_sub_id_pow_eq_zero`,
  `NumericalAnalysis.bicgstabRestartedIterate_id_one`,
  `NumericalAnalysis.bicgstabPoly_biorthogonal`,
  `NumericalAnalysis.bicgstabResidualPoly_mem_orthogonal_dualKrylovSubspace`,
  `NumericalAnalysis.bicgstabIterate_exact_of_nilpotent_sub_id`,
  `NumericalAnalysis.bicgstabIterate_r_eq_zero_of_nilpotent_sub_id`,
  `NumericalAnalysis.bicgstabRestartedStep_norm_le_of_norm_sub_id_le`,
  `NumericalAnalysis.norm_bicgstabNextResidual_le_of_coercive`,
  `NumericalAnalysis.not_finiteDimensional_l2Nat`, `NumericalAnalysis.l2RightShift`,
  `NumericalAnalysis.exists_bicgstab_l2_contraction_witness`,
  `NumericalAnalysis.exists_bicgstab_l2_sharpness_witness`.

## References

* Mohamed Kamel Riahi, *PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm*,
  arXiv:2203.10148 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped InnerProductSpace ENNReal

namespace NumericalAnalysis

/-! ### 1. BiCGSTAB State, Transition Operators, and Dual Krylov Subspaces -/

/-- State of the Hilbert-space BiCGSTAB iteration, storing the current approximate solution `x`,
residual `r`, search direction `p`, and shadow residual `rTilde`. -/
@[ext]
structure BiCGSTABState (H : Type*) where
  /-- Current approximate solution vector. -/
  x : H
  /-- Current residual vector `b - A x`. -/
  r : H
  /-- Current search direction vector. -/
  p : H
  /-- Shadow residual vector used for Petrov--Galerkin inner products. -/
  rTilde : H

section InnerProductDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- BiCG step length $\alpha = \langle r, \tilde{r} \rangle / \langle A p, \tilde{r} \rangle$. -/
noncomputable def bicgstabAlpha (A : H →L[ℝ] H) (st : BiCGSTABState H) : ℝ :=
  ⟪st.r, st.rTilde⟫_ℝ / ⟪A st.p, st.rTilde⟫_ℝ

/-- Definitional expansion of `NumericalAnalysis.bicgstabAlpha`. -/
theorem bicgstabAlpha_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabAlpha A st = ⟪st.r, st.rTilde⟫_ℝ / ⟪A st.p, st.rTilde⟫_ℝ := by rfl

/-- BiCG intermediate vector $s = r - \alpha A p$ at state `st`. -/
noncomputable def bicgstabHalfVec (A : H →L[ℝ] H) (st : BiCGSTABState H) : H :=
  st.r - bicgstabAlpha A st • A st.p

/-- Definitional expansion of `NumericalAnalysis.bicgstabHalfVec`. -/
theorem bicgstabHalfVec_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabHalfVec A st = st.r - bicgstabAlpha A st • A st.p := by rfl

/-- Steepest-descent stabilization $\omega = \langle A s, s \rangle / \langle A s, A s \rangle$. -/
noncomputable def bicgstabOmega (A : H →L[ℝ] H) (s : H) : ℝ := ⟪A s, s⟫_ℝ / ⟪A s, A s⟫_ℝ

/-- Definitional expansion of `NumericalAnalysis.bicgstabOmega`. -/
theorem bicgstabOmega_def (A : H →L[ℝ] H) (s : H) :
    bicgstabOmega A s = ⟪A s, s⟫_ℝ / ⟪A s, A s⟫_ℝ := by rfl

/-- At `s = 0`, the stabilization parameter `bicgstabOmega A 0` vanishes. -/
@[simp, grind =] theorem bicgstabOmega_zero (A : H →L[ℝ] H) : bicgstabOmega A 0 = 0 := by
  simp [bicgstabOmega_def]

/-- For the zero operator `0`, `bicgstabOmega 0 s` vanishes. -/
@[simp, grind =] theorem bicgstabOmega_zero_op (s : H) : bicgstabOmega (0 : H →L[ℝ] H) s = 0 := by
  simp [bicgstabOmega_def]

/-- Next approximate solution $x_{\mathrm{next}} = x + \alpha p + \omega s$ at state `st`. -/
noncomputable def bicgstabNextIterate (A : H →L[ℝ] H) (st : BiCGSTABState H) : H :=
  st.x + bicgstabAlpha A st • st.p + bicgstabOmega A (bicgstabHalfVec A st) • bicgstabHalfVec A st

/-- Definitional expansion of `NumericalAnalysis.bicgstabNextIterate`. -/
theorem bicgstabNextIterate_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabNextIterate A st = st.x + bicgstabAlpha A st • st.p +
      bicgstabOmega A (bicgstabHalfVec A st) • bicgstabHalfVec A st := by rfl

/-- Next residual $r_{\mathrm{next}} = s - \omega A s$ at state `st`. -/
noncomputable def bicgstabNextResidual (A : H →L[ℝ] H) (st : BiCGSTABState H) : H :=
  bicgstabHalfVec A st - bicgstabOmega A (bicgstabHalfVec A st) • A (bicgstabHalfVec A st)

/-- Definitional expansion of `NumericalAnalysis.bicgstabNextResidual`. -/
theorem bicgstabNextResidual_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabNextResidual A st = bicgstabHalfVec A st -
      bicgstabOmega A (bicgstabHalfVec A st) • A (bicgstabHalfVec A st) := by rfl

/-- BiCG direction update scalar $\beta = (\alpha / \omega)(\langle r_{\mathrm{next}}, \tilde{r}
\rangle / \langle r, \tilde{r} \rangle)$. -/
noncomputable def bicgstabBeta (A : H →L[ℝ] H) (st : BiCGSTABState H) : ℝ :=
  (bicgstabAlpha A st / bicgstabOmega A (bicgstabHalfVec A st)) *
    (⟪bicgstabNextResidual A st, st.rTilde⟫_ℝ / ⟪st.r, st.rTilde⟫_ℝ)

/-- Definitional expansion of `NumericalAnalysis.bicgstabBeta`. -/
theorem bicgstabBeta_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabBeta A st = (bicgstabAlpha A st / bicgstabOmega A (bicgstabHalfVec A st)) *
      (⟪bicgstabNextResidual A st, st.rTilde⟫_ℝ / ⟪st.r, st.rTilde⟫_ℝ) := by rfl

/-- Next BiCGSTAB search direction $p_{\mathrm{next}} = r_{\mathrm{next}} + \beta (p - \omega A p)$
at state `st`. -/
noncomputable def bicgstabNextDir (A : H →L[ℝ] H) (st : BiCGSTABState H) : H :=
  bicgstabNextResidual A st +
    bicgstabBeta A st • (st.p - bicgstabOmega A (bicgstabHalfVec A st) • A st.p)

/-- Definitional expansion of `NumericalAnalysis.bicgstabNextDir`. -/
theorem bicgstabNextDir_def (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    bicgstabNextDir A st = bicgstabNextResidual A st +
      bicgstabBeta A st • (st.p - bicgstabOmega A (bicgstabHalfVec A st) • A st.p) := by rfl

/-- One unrestarted BiCGSTAB step preserving the shadow residual `st.rTilde`. -/
noncomputable def bicgstabStep (A : H →L[ℝ] H) (st : BiCGSTABState H) : BiCGSTABState H :=
  ⟨bicgstabNextIterate A st, bicgstabNextResidual A st, bicgstabNextDir A st, st.rTilde⟩

/-- Definitional expansion of `NumericalAnalysis.bicgstabStep`. -/
theorem bicgstabStep_def (A : H →L[ℝ] H) (st : BiCGSTABState H) : bicgstabStep A st =
    ⟨bicgstabNextIterate A st, bicgstabNextResidual A st, bicgstabNextDir A st, st.rTilde⟩ := by
  rfl

@[simp, grind =] theorem bicgstabStep_x (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    (bicgstabStep A st).x = bicgstabNextIterate A st := by rfl

@[simp, grind =] theorem bicgstabStep_r (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    (bicgstabStep A st).r = bicgstabNextResidual A st := by rfl

@[simp, grind =] theorem bicgstabStep_p (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    (bicgstabStep A st).p = bicgstabNextDir A st := by rfl

@[simp, grind =] theorem bicgstabStep_rTilde (A : H →L[ℝ] H) (st : BiCGSTABState H) :
    (bicgstabStep A st).rTilde = st.rTilde := by rfl

/-- One shadow-restarted BiCGSTAB step with threshold `eps0`: resets `p` and `rTilde` to
`bicgstabNextResidual A st` whenever `|⟪bicgstabNextResidual A st, st.rTilde⟫_ℝ| ≤ eps0`. -/
noncomputable def bicgstabRestartedStep (A : H →L[ℝ] H) (eps0 : ℝ) (st : BiCGSTABState H) :
    BiCGSTABState H :=
  if |⟪bicgstabNextResidual A st, st.rTilde⟫_ℝ| ≤ eps0 then
    ⟨bicgstabNextIterate A st, bicgstabNextResidual A st,
      bicgstabNextResidual A st, bicgstabNextResidual A st⟩
  else
    ⟨bicgstabNextIterate A st, bicgstabNextResidual A st, bicgstabNextDir A st, st.rTilde⟩

/-- Definitional expansion of `NumericalAnalysis.bicgstabRestartedStep`. -/
theorem bicgstabRestartedStep_def (A : H →L[ℝ] H) (eps0 : ℝ) (st : BiCGSTABState H) :
    bicgstabRestartedStep A eps0 st =
      if |⟪bicgstabNextResidual A st, st.rTilde⟫_ℝ| ≤ eps0 then
        ⟨bicgstabNextIterate A st, bicgstabNextResidual A st,
          bicgstabNextResidual A st, bicgstabNextResidual A st⟩
      else
        ⟨bicgstabNextIterate A st, bicgstabNextResidual A st,
          bicgstabNextDir A st, st.rTilde⟩ := by rfl

/-- The solution component of `bicgstabRestartedStep` always equals `bicgstabNextIterate`. -/
@[simp, grind =] theorem bicgstabRestartedStep_x (A : H →L[ℝ] H) (eps0 : ℝ)
    (st : BiCGSTABState H) : (bicgstabRestartedStep A eps0 st).x = bicgstabNextIterate A st := by
  rw [bicgstabRestartedStep_def]; split_ifs <;> rfl

/-- The residual component of `bicgstabRestartedStep` always equals `bicgstabNextResidual`. -/
@[simp, grind =] theorem bicgstabRestartedStep_r (A : H →L[ℝ] H) (eps0 : ℝ)
    (st : BiCGSTABState H) : (bicgstabRestartedStep A eps0 st).r = bicgstabNextResidual A st := by
  rw [bicgstabRestartedStep_def]; split_ifs <;> rfl

/-- Initial BiCGSTAB state for `A x = b` with initial guess `x0` and shadow residual `b - A x0`. -/
def bicgstabInit (A : H →L[ℝ] H) (b x0 : H) : BiCGSTABState H :=
  ⟨x0, b - A x0, b - A x0, b - A x0⟩

/-- Definitional expansion of `NumericalAnalysis.bicgstabInit`. -/
theorem bicgstabInit_def (A : H →L[ℝ] H) (b x0 : H) :
    bicgstabInit A b x0 = ⟨x0, b - A x0, b - A x0, b - A x0⟩ := by rfl

@[simp, grind =] theorem bicgstabInit_x (A : H →L[ℝ] H) (b x0 : H) :
    (bicgstabInit A b x0).x = x0 := by rfl

@[simp, grind =] theorem bicgstabInit_r (A : H →L[ℝ] H) (b x0 : H) :
    (bicgstabInit A b x0).r = b - A x0 := by rfl

@[simp, grind =] theorem bicgstabInit_p (A : H →L[ℝ] H) (b x0 : H) :
    (bicgstabInit A b x0).p = b - A x0 := by rfl

@[simp, grind =] theorem bicgstabInit_rTilde (A : H →L[ℝ] H) (b x0 : H) :
    (bicgstabInit A b x0).rTilde = b - A x0 := by rfl

/-- The $k$-th unrestarted BiCGSTAB state starting from `bicgstabInit A b x0`. -/
noncomputable def bicgstabIterate (A : H →L[ℝ] H) (b x0 : H) : ℕ → BiCGSTABState H
  | 0 => bicgstabInit A b x0
  | k + 1 => bicgstabStep A (bicgstabIterate A b x0 k)

@[simp, grind =] theorem bicgstabIterate_zero (A : H →L[ℝ] H) (b x0 : H) :
    bicgstabIterate A b x0 0 = bicgstabInit A b x0 := by rfl

@[simp, grind =] theorem bicgstabIterate_succ (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    bicgstabIterate A b x0 (k + 1) = bicgstabStep A (bicgstabIterate A b x0 k) := by rfl

/-- In unrestarted BiCGSTAB, the shadow residual remains equal to `b - A x0` for all steps `k`. -/
@[simp, grind =] theorem bicgstabIterate_rTilde (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabIterate A b x0 k).rTilde = b - A x0 := by
  induction k with | zero => rfl | succ k ih => rw [bicgstabIterate_succ, bicgstabStep_rTilde, ih]

/-- The $k$-th shadow-restarted BiCGSTAB state with threshold `eps0` starting from
`bicgstabInit A b x0`. -/
noncomputable def bicgstabRestartedIterate (A : H →L[ℝ] H) (eps0 : ℝ) (b x0 : H) :
    ℕ → BiCGSTABState H
  | 0 => bicgstabInit A b x0
  | k + 1 => bicgstabRestartedStep A eps0 (bicgstabRestartedIterate A eps0 b x0 k)

@[simp, grind =] theorem bicgstabRestartedIterate_zero (A : H →L[ℝ] H) (eps0 : ℝ) (b x0 : H) :
    bicgstabRestartedIterate A eps0 b x0 0 = bicgstabInit A b x0 := by rfl

@[simp, grind =] theorem bicgstabRestartedIterate_succ (A : H →L[ℝ] H) (eps0 : ℝ) (b x0 : H)
    (k : ℕ) : bicgstabRestartedIterate A eps0 b x0 (k + 1) =
      bicgstabRestartedStep A eps0 (bicgstabRestartedIterate A eps0 b x0 k) := by rfl

end InnerProductDefs

section CompleteDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The order-$k$ dual Krylov subspace $\mathcal{K}_k(A^\dagger, w)$ generated by the
Hilbert-space adjoint `ContinuousLinearMap.adjoint A`. -/
noncomputable def bicgstabDualKrylovSubspace (A : H →L[ℝ] H) (w : H) (k : ℕ) :
    Submodule ℝ H :=
  Module.End.krylovSubspace (ContinuousLinearMap.adjoint A).toLinearMap w k

/-- Definitional expansion of `NumericalAnalysis.bicgstabDualKrylovSubspace`. -/
theorem bicgstabDualKrylovSubspace_def (A : H →L[ℝ] H) (w : H) (k : ℕ) :
    bicgstabDualKrylovSubspace A w k =
      Module.End.krylovSubspace (ContinuousLinearMap.adjoint A).toLinearMap w k := by rfl

@[simp, grind =] theorem bicgstabDualKrylovSubspace_zero (A : H →L[ℝ] H) (w : H) :
    bicgstabDualKrylovSubspace A w 0 = ⊥ := by
  rw [bicgstabDualKrylovSubspace_def, Module.End.krylovSubspace_zero]

@[simp, grind =] theorem bicgstabDualKrylovSubspace_one (A : H →L[ℝ] H) (w : H) :
    bicgstabDualKrylovSubspace A w 1 = ℝ ∙ w := by
  rw [bicgstabDualKrylovSubspace_def, Module.End.krylovSubspace_one]

end CompleteDefs

/-! ### 2. Residual Invariance, Zero-Residual Fixed Points, and 1D Stabilization -/

section AlgebraicAndStabilization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma bicgstabNextResidual_eq_sub_bicgstabNextIterate (A : H →L[ℝ] H) (b : H)
    {st : BiCGSTABState H} (hr : st.r = b - A st.x) :
    bicgstabNextResidual A st = b - A (bicgstabNextIterate A st) := by
  rw [bicgstabNextIterate_def, bicgstabNextResidual_def, bicgstabHalfVec_def]
  simp only [map_add, map_smul]; rw [hr]; abel

/-- Unconditional residual invariant for one unrestarted BiCGSTAB step: if `st.r = b - A st.x`,
then `(bicgstabStep A st).r = b - A (bicgstabStep A st).x`. -/
theorem bicgstabStep_residual_invariant (A : H →L[ℝ] H) (b : H) {st : BiCGSTABState H}
    (hr : st.r = b - A st.x) :
    (bicgstabStep A st).r = b - A (bicgstabStep A st).x :=
  bicgstabNextResidual_eq_sub_bicgstabNextIterate A b hr

/-- Unconditional residual invariant for one restarted BiCGSTAB step: if `st.r = b - A st.x`,
then `(bicgstabRestartedStep A eps0 st).r = b - A (bicgstabRestartedStep A eps0 st).x`. -/
theorem bicgstabRestartedStep_residual_invariant (A : H →L[ℝ] H) (eps0 : ℝ) (b : H)
    {st : BiCGSTABState H} (hr : st.r = b - A st.x) :
    (bicgstabRestartedStep A eps0 st).r = b - A (bicgstabRestartedStep A eps0 st).x := by
  rw [bicgstabRestartedStep_x, bicgstabRestartedStep_r]
  exact bicgstabNextResidual_eq_sub_bicgstabNextIterate A b hr

/-- Unconditional residual identity across all unrestarted BiCGSTAB iterates `k`. -/
theorem bicgstabIterate_residual_eq (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabIterate A b x0 k).r = b - A (bicgstabIterate A b x0 k).x := by
  induction k with | zero => rfl | succ k ih => exact bicgstabStep_residual_invariant A b ih

/-- Unconditional residual identity across all restarted BiCGSTAB iterates `k`. -/
theorem bicgstabRestartedIterate_residual_eq (A : H →L[ℝ] H) (eps0 : ℝ) (b x0 : H) (k : ℕ) :
    (bicgstabRestartedIterate A eps0 b x0 k).r =
      b - A (bicgstabRestartedIterate A eps0 b x0 k).x := by
  induction k with
  | zero => rfl
  | succ k ih => exact bicgstabRestartedStep_residual_invariant A eps0 b ih

private lemma bicgstabNext_eq_of_r_eq_zero (A : H →L[ℝ] H) {st : BiCGSTABState H}
    (hr : st.r = 0) :
    bicgstabNextIterate A st = st.x ∧ bicgstabNextResidual A st = 0 := by
  have hα : bicgstabAlpha A st = 0 := by simp [bicgstabAlpha_def, hr]
  have hs : bicgstabHalfVec A st = 0 := by simp [bicgstabHalfVec_def, hr, hα]
  exact ⟨by simp [bicgstabNextIterate_def, hα, hs], by simp [bicgstabNextResidual_def, hs]⟩

private lemma bicgstabIterate_r_eq_zero_add (A : H →L[ℝ] H) (b x0 : H) {m : ℕ}
    (hm : (bicgstabIterate A b x0 m).r = 0) (t : ℕ) :
    (bicgstabIterate A b x0 (m + t)).r = 0 := by
  induction t with
  | zero => exact hm
  | succ t ih =>
    rw [← Nat.add_assoc, bicgstabIterate_succ, bicgstabStep_r]
    exact (bicgstabNext_eq_of_r_eq_zero A ih).2

/-- Zero-residual fixed-point property: if `st.r = 0`, then one restarted BiCGSTAB step leaves
`st.x` unchanged and keeps the residual equal to `0`. -/
theorem bicgstabRestartedStep_eq_self_of_r_eq_zero (A : H →L[ℝ] H) (eps0 : ℝ)
    {st : BiCGSTABState H} (hr : st.r = 0) :
    (bicgstabRestartedStep A eps0 st).x = st.x ∧ (bicgstabRestartedStep A eps0 st).r = 0 := by
  rw [bicgstabRestartedStep_x, bicgstabRestartedStep_r]
  exact bicgstabNext_eq_of_r_eq_zero A hr

/-- Orthogonality of the 1D steepest-descent residual `s - bicgstabOmega A s • A s` to `A s`
whenever `A s ≠ 0`. -/
theorem inner_sub_bicgstabOmega_smul_eq_zero (A : H →L[ℝ] H) {s : H} (hAs : A s ≠ 0) :
    ⟪A s, s - bicgstabOmega A s • A s⟫_ℝ = 0 := by
  have hnorm2 : ⟪A s, A s⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hAs)
  rw [inner_sub_right, real_inner_smul_right, bicgstabOmega_def, div_mul_cancel₀ _ hnorm2, sub_self]

/-- Exact Pythagorean decomposition for 1D stabilization: when `A s ≠ 0`,
`‖s - ω' • A s‖ ^ 2 = ‖s - bicgstabOmega A s • A s‖ ^ 2 + (bicgstabOmega A s - ω') ^ 2 * ‖A s‖ ^ 2`
for every `ω' : ℝ`. -/
theorem norm_sub_smul_sq_eq_bicgstabOmega (A : H →L[ℝ] H) {s : H} (hAs : A s ≠ 0) (ω' : ℝ) :
    ‖s - ω' • A s‖ ^ 2 =
      ‖s - bicgstabOmega A s • A s‖ ^ 2 + (bicgstabOmega A s - ω') ^ 2 * ‖A s‖ ^ 2 := by
  set ω := bicgstabOmega A s
  have hdecomp : s - ω' • A s = (s - ω • A s) + (ω - ω') • A s := by rw [sub_smul]; abel
  have horth : ⟪s - ω • A s, (ω - ω') • A s⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, inner_sub_bicgstabOmega_smul_eq_zero A hAs,
      mul_zero]
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- Steepest-descent orthogonality for `bicgstabNextResidual`: when `A (bicgstabHalfVec A st) ≠ 0`,
`⟪A (bicgstabHalfVec A st), bicgstabNextResidual A st⟫_ℝ = 0`. -/
theorem inner_bicgstabNextResidual_eq_zero (A : H →L[ℝ] H) (st : BiCGSTABState H)
    (hAs : A (bicgstabHalfVec A st) ≠ 0) :
    ⟪A (bicgstabHalfVec A st), bicgstabNextResidual A st⟫_ℝ = 0 :=
  inner_sub_bicgstabOmega_smul_eq_zero A hAs

/-- Exact squared-norm drop for `bicgstabNextResidual`: when `A (bicgstabHalfVec A st) ≠ 0`,
`‖bicgstabNextResidual A st‖ ^ 2 = ‖s‖ ^ 2 - (bicgstabOmega A s) ^ 2 * ‖A s‖ ^ 2` where
`s = bicgstabHalfVec A st`. -/
theorem norm_bicgstabNextResidual_sq (A : H →L[ℝ] H) (st : BiCGSTABState H)
    (hAs : A (bicgstabHalfVec A st) ≠ 0) :
    let s := bicgstabHalfVec A st
    ‖bicgstabNextResidual A st‖ ^ 2 = ‖s‖ ^ 2 - bicgstabOmega A s ^ 2 * ‖A s‖ ^ 2 := by
  intro s
  have h0 := norm_sub_smul_sq_eq_bicgstabOmega A hAs 0
  simp only [zero_smul, sub_zero] at h0; rw [bicgstabNextResidual_def]; linarith

/-- Unconditional norm non-expansion of the 1D stabilization step: for every `s : H`,
`‖s - bicgstabOmega A s • A s‖ ≤ ‖s‖`. -/
theorem norm_sub_bicgstabOmega_smul_le_self (A : H →L[ℝ] H) (s : H) :
    ‖s - bicgstabOmega A s • A s‖ ≤ ‖s‖ := by
  by_cases hAs : A s = 0
  · simp [hAs]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h0 := norm_sub_smul_sq_eq_bicgstabOmega A hAs 0
    simp only [zero_smul, sub_zero] at h0
    nlinarith [sq_nonneg (bicgstabOmega A s), sq_nonneg ‖A s‖]

/-- Global 1D steepest-descent optimality of `bicgstabNextResidual`: when
`A (bicgstabHalfVec A st) ≠ 0`, `‖bicgstabNextResidual A st‖ ≤ ‖s - ω' • A s‖` for all `ω' : ℝ`
where `s = bicgstabHalfVec A st`. -/
theorem norm_bicgstabNextResidual_le (A : H →L[ℝ] H) (st : BiCGSTABState H)
    (hAs : A (bicgstabHalfVec A st) ≠ 0) (ω' : ℝ) :
    let s := bicgstabHalfVec A st
    ‖bicgstabNextResidual A st‖ ≤ ‖s - ω' • A s‖ := by
  intro s
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [bicgstabNextResidual_def, norm_sub_smul_sq_eq_bicgstabOmega A hAs ω']
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end AlgebraicAndStabilization

/-! ### 3. Krylov Subspace Containment and Factored Polynomial Representation -/

section KrylovAndPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma apply_mem_krylovSubspace_succ (A : H →L[ℝ] H) (r0 : H) {m : ℕ} {v : H}
    (hv : v ∈ Module.End.krylovSubspace A.toLinearMap r0 m) :
    A v ∈ Module.End.krylovSubspace A.toLinearMap r0 (m + 1) := by
  have hmap : (Module.End.krylovSubspace A.toLinearMap r0 m).map A.toLinearMap ≤
      Module.End.krylovSubspace A.toLinearMap r0 (m + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    change A.toLinearMap ((A.toLinearMap ^ j) r0) ∈
      Module.End.krylovSubspace A.toLinearMap r0 (m + 1)
    rw [show A.toLinearMap ((A.toLinearMap ^ j) r0) = (A.toLinearMap ^ (j + 1)) r0 by
      rw [pow_succ']; rfl]
    exact Module.End.pow_apply_mem_krylovSubspace A.toLinearMap r0 (Nat.succ_lt_succ hj)
  exact hmap (Submodule.mem_map_of_mem hv)

private lemma bicgstabNext_mem_krylovSubspace (A : H →L[ℝ] H) (r0 x0 : H) {k : ℕ}
    {st : BiCGSTABState H}
    (hr : st.r ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * k + 1))
    (hp : st.p ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * k + 1))
    (hx : st.x - x0 ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * k)) :
    bicgstabNextResidual A st ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * (k + 1) + 1) ∧
      bicgstabNextDir A st ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * (k + 1) + 1) ∧
      bicgstabNextIterate A st - x0 ∈ Module.End.krylovSubspace A.toLinearMap r0 (2 * (k + 1)) := by
  let f := A.toLinearMap
  have hr2 := Module.End.krylovSubspace_mono f r0 (by omega : 2 * k + 1 ≤ 2 * k + 2) hr
  have hp2 := Module.End.krylovSubspace_mono f r0 (by omega : 2 * k + 1 ≤ 2 * k + 2) hp
  have hAp2 := apply_mem_krylovSubspace_succ A r0 hp
  have hs2 : bicgstabHalfVec A st ∈ Module.End.krylovSubspace f r0 (2 * k + 2) := by
    rw [bicgstabHalfVec_def]; exact Submodule.sub_mem _ hr2 (Submodule.smul_mem _ _ hAp2)
  have hx2 : bicgstabNextIterate A st - x0 ∈ Module.End.krylovSubspace f r0 (2 * (k + 1)) := by
    rw [bicgstabNextIterate_def, show st.x + bicgstabAlpha A st • st.p +
      bicgstabOmega A (bicgstabHalfVec A st) • bicgstabHalfVec A st - x0 =
      (st.x - x0) + bicgstabAlpha A st • st.p +
      bicgstabOmega A (bicgstabHalfVec A st) • bicgstabHalfVec A st by abel]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Module.End.krylovSubspace_mono f r0 (by omega)
      hx) (Submodule.smul_mem _ _ hp2)) (Submodule.smul_mem _ _ hs2)
  have hs3 := Module.End.krylovSubspace_mono f r0 (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1) hs2
  have hAs3 := apply_mem_krylovSubspace_succ A r0 hs2
  have hr3 : bicgstabNextResidual A st ∈ Module.End.krylovSubspace f r0 (2 * (k + 1) + 1) := by
    rw [bicgstabNextResidual_def]; exact Submodule.sub_mem _ hs3 (Submodule.smul_mem _ _ hAs3)
  have hp3 : bicgstabNextDir A st ∈ Module.End.krylovSubspace f r0 (2 * (k + 1) + 1) := by
    rw [bicgstabNextDir_def]
    exact Submodule.add_mem _ hr3 (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Module.End.krylovSubspace_mono f r0 (by omega) hp)
        (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono f r0 (by omega) hAp2))))
  exact ⟨hr3, hp3, hx2⟩

/-- Krylov subspace containment for unrestarted BiCGSTAB: at every step `k`, `.r` and `.p` lie in
`K_{2k+1}(A, b - A x0)` and `.x - x0` lies in `K_{2k}(A, b - A x0)`. -/
theorem bicgstabIterate_mem_krylovSubspace (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabIterate A b x0 k).r ∈ Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k + 1) ∧
      (bicgstabIterate A b x0 k).p ∈
        Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k + 1) ∧
      (bicgstabIterate A b x0 k).x - x0 ∈
        Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k) := by
  induction k with
  | zero =>
    refine ⟨Module.End.mem_krylovSubspace_self (by omega),
      Module.End.mem_krylovSubspace_self (by omega), ?_⟩
    rw [bicgstabIterate_zero, bicgstabInit_x, sub_self]; exact Submodule.zero_mem _
  | succ k ih => exact bicgstabNext_mem_krylovSubspace A (b - A x0) x0 ih.1 ih.2.1 ih.2.2

/-- Krylov subspace containment for shadow-restarted BiCGSTAB: at every step `k`, `.r` and `.p`
lie in `K_{2k+1}(A, b - A x0)` and `.x - x0` lies in `K_{2k}(A, b - A x0)`. -/
theorem bicgstabRestartedIterate_mem_krylovSubspace (A : H →L[ℝ] H) (eps0 : ℝ) (b x0 : H)
    (k : ℕ) :
    (bicgstabRestartedIterate A eps0 b x0 k).r ∈
        Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k + 1) ∧
      (bicgstabRestartedIterate A eps0 b x0 k).p ∈
        Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k + 1) ∧
      (bicgstabRestartedIterate A eps0 b x0 k).x - x0 ∈
        Module.End.krylovSubspace A.toLinearMap (b - A x0) (2 * k) := by
  induction k with
  | zero =>
    refine ⟨Module.End.mem_krylovSubspace_self (by omega),
      Module.End.mem_krylovSubspace_self (by omega), ?_⟩
    rw [bicgstabRestartedIterate_zero, bicgstabInit_x, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨hr3, hp3, hx2⟩ := bicgstabNext_mem_krylovSubspace A (b - A x0) x0 ih.1 ih.2.1 ih.2.2
    rw [bicgstabRestartedIterate_succ, bicgstabRestartedStep_x, bicgstabRestartedStep_r]
    refine ⟨hr3, ?_, hx2⟩
    rw [bicgstabRestartedStep_def]; split_ifs <;> assumption

/-- Coupled pair `(φ_k, π_k)` of BiCG residual and search-direction polynomials at step `k`. -/
noncomputable def bicgstabPolyPair (A : H →L[ℝ] H) (b x0 : H) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 1)
  | k + 1 =>
    let st := bicgstabIterate A b x0 k
    let φ_next := (bicgstabPolyPair A b x0 k).1 -
      Polynomial.C (bicgstabAlpha A st) * Polynomial.X * (bicgstabPolyPair A b x0 k).2
    let π_next := φ_next + Polynomial.C (bicgstabBeta A st) * (bicgstabPolyPair A b x0 k).2
    (φ_next, π_next)

/-- The BiCG residual polynomial $\varphi_k \in \mathbb{R}[X]$ at step `k` of unrestarted
BiCGSTAB. -/
noncomputable def bicgstabResidualPoly (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) : ℝ[X] :=
  (bicgstabPolyPair A b x0 k).1

/-- The BiCG search-direction polynomial $\pi_k \in \mathbb{R}[X]$ at step `k` of unrestarted
BiCGSTAB. -/
noncomputable def bicgstabDirPoly (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) : ℝ[X] :=
  (bicgstabPolyPair A b x0 k).2

/-- The list of stabilization parameters $[\omega_{k-1}, \dots, \omega_0]$ accumulated in the
first `k` steps of unrestarted BiCGSTAB. -/
noncomputable def bicgstabOmegaList (A : H →L[ℝ] H) (b x0 : H) : ℕ → List ℝ
  | 0 => []
  | k + 1 =>
    bicgstabOmega A (bicgstabHalfVec A (bicgstabIterate A b x0 k)) :: bicgstabOmegaList A b x0 k

@[simp, grind =] theorem bicgstabResidualPoly_zero (A : H →L[ℝ] H) (b x0 : H) :
    bicgstabResidualPoly A b x0 0 = 1 := by rfl

@[simp, grind =] theorem bicgstabResidualPoly_succ (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    bicgstabResidualPoly A b x0 (k + 1) = bicgstabResidualPoly A b x0 k -
      Polynomial.C (bicgstabAlpha A (bicgstabIterate A b x0 k)) * Polynomial.X *
        bicgstabDirPoly A b x0 k := by rfl

@[simp, grind =] theorem bicgstabDirPoly_zero (A : H →L[ℝ] H) (b x0 : H) :
    bicgstabDirPoly A b x0 0 = 1 := by rfl

@[simp, grind =] theorem bicgstabDirPoly_succ (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    bicgstabDirPoly A b x0 (k + 1) = bicgstabResidualPoly A b x0 (k + 1) +
      Polynomial.C (bicgstabBeta A (bicgstabIterate A b x0 k)) *
        bicgstabDirPoly A b x0 k := by rfl

@[simp, grind =] theorem bicgstabOmegaList_zero (A : H →L[ℝ] H) (b x0 : H) :
    bicgstabOmegaList A b x0 0 = [] := by rfl

@[simp, grind =] theorem bicgstabOmegaList_succ (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    bicgstabOmegaList A b x0 (k + 1) =
      bicgstabOmega A (bicgstabHalfVec A (bicgstabIterate A b x0 k)) ::
        bicgstabOmegaList A b x0 k := by rfl

@[simp, grind =] theorem bicgstabOmegaList_length (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabOmegaList A b x0 k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Normalization at `0`: `(bicgstabResidualPoly A b x0 k).eval 0 = 1` for every `k`. -/
@[simp, grind =] theorem bicgstabResidualPoly_eval_zero (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabResidualPoly A b x0 k).eval 0 = 1 := by
  induction k with | zero => simp | succ k ih => simp [ih]

private lemma bicgstabPoly_degree_le (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabResidualPoly A b x0 k).degree ≤ (k : WithBot ℕ) ∧
      (bicgstabDirPoly A b x0 k).degree ≤ (k : WithBot ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hφ, hπ⟩
    set α := bicgstabAlpha A (bicgstabIterate A b x0 k)
    set β := bicgstabBeta A (bicgstabIterate A b x0 k)
    have hXπ : (C α * X * bicgstabDirPoly A b x0 k).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans ((add_le_add ((degree_mul_le _ _).trans
        (add_le_add degree_C_le degree_X_le)) hπ).trans (by norm_cast; omega))
    have hφ1 : (bicgstabResidualPoly A b x0 (k + 1)).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [bicgstabResidualPoly_succ]
      exact (degree_sub_le _ _).trans (max_le
        (hφ.trans (WithBot.coe_le_coe.mpr (Nat.le_succ k))) hXπ)
    have hβπ : (C β * bicgstabDirPoly A b x0 k).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans ((add_le_add degree_C_le hπ).trans (by norm_cast; omega))
    have hπ1 : (bicgstabDirPoly A b x0 (k + 1)).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [bicgstabDirPoly_succ]; exact (degree_add_le _ _).trans (max_le hφ1 hβπ)
    exact ⟨hφ1, hπ1⟩

/-- Degree bound `(bicgstabResidualPoly A b x0 k).natDegree ≤ k`. -/
theorem bicgstabResidualPoly_natDegree_le (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabResidualPoly A b x0 k).natDegree ≤ k :=
  natDegree_le_of_degree_le (bicgstabPoly_degree_le A b x0 k).1

/-- Degree bound `(bicgstabDirPoly A b x0 k).natDegree ≤ k`. -/
theorem bicgstabDirPoly_natDegree_le (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabDirPoly A b x0 k).natDegree ≤ k :=
  natDegree_le_of_degree_le (bicgstabPoly_degree_le A b x0 k).2

private lemma bicgstabIterate_r_p_eq_aeval (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    (bicgstabIterate A b x0 k).r = aeval A.toLinearMap
        (stabilizingPoly (bicgstabOmegaList A b x0 k) * bicgstabResidualPoly A b x0 k)
        (b - A x0) ∧
      (bicgstabIterate A b x0 k).p = aeval A.toLinearMap
        (stabilizingPoly (bicgstabOmegaList A b x0 k) * bicgstabDirPoly A b x0 k)
        (b - A x0) := by
  let f := A.toLinearMap; let r0 := b - A x0
  have hA_mul : ∀ q : ℝ[X], A (aeval f q r0) = aeval f (X * q) r0 := fun q ↦ by
    rw [map_mul, aeval_X]; rfl
  have hC_smul : ∀ (c : ℝ) (q : ℝ[X]), aeval f (C c * q) r0 = c • aeval f q r0 := fun c q ↦ by
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply]
  have hstep_poly : ∀ (q : ℝ[X]) (c : ℝ),
      aeval f q r0 - c • A (aeval f q r0) = aeval f ((1 - C c * X) * q) r0 := fun q c ↦ by
    rw [hA_mul, sub_mul, one_mul, mul_assoc, map_sub (aeval (R := ℝ) f), LinearMap.sub_apply,
      hC_smul]
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihr, ihp⟩
    set st := bicgstabIterate A b x0 k
    set α := bicgstabAlpha A st; set ω := bicgstabOmega A (bicgstabHalfVec A st)
    set β := bicgstabBeta A st
    set ψ := stabilizingPoly (bicgstabOmegaList A b x0 k); set π := bicgstabDirPoly A b x0 k
    have hs_eq : bicgstabHalfVec A st =
        aeval f (ψ * bicgstabResidualPoly A b x0 (k + 1)) r0 := by
      have hAp : A st.p = aeval f (X * (ψ * π)) r0 := by rw [ihp]; exact hA_mul (ψ * π)
      rw [bicgstabHalfVec_def, ihr, hAp, bicgstabResidualPoly_succ, mul_sub,
        show ψ * (C α * X * π) = C α * (X * (ψ * π)) by ring,
        map_sub (aeval (R := ℝ) f), LinearMap.sub_apply, hC_smul]
    have hr_next : (bicgstabIterate A b x0 (k + 1)).r = aeval f
        (stabilizingPoly (bicgstabOmegaList A b x0 (k + 1)) *
          bicgstabResidualPoly A b x0 (k + 1)) r0 := by
      rw [bicgstabIterate_succ, bicgstabStep_r, bicgstabNextResidual_def, hs_eq, hstep_poly,
        bicgstabOmegaList_succ, stabilizingPoly_cons, mul_assoc, ← hs_eq]
    have hp_next : (bicgstabIterate A b x0 (k + 1)).p = aeval f
        (stabilizingPoly (bicgstabOmegaList A b x0 (k + 1)) *
          bicgstabDirPoly A b x0 (k + 1)) r0 := by
      have hp_stab : st.p - ω • A st.p =
          aeval f (stabilizingPoly (bicgstabOmegaList A b x0 (k + 1)) * π) r0 := by
        rw [ihp, hstep_poly, bicgstabOmegaList_succ, stabilizingPoly_cons, mul_assoc]
      rw [bicgstabIterate_succ, bicgstabStep_p, bicgstabNextDir_def,
        ← bicgstabStep_r A st, ← bicgstabIterate_succ, hr_next, hp_stab,
        bicgstabDirPoly_succ, mul_add,
        show stabilizingPoly (bicgstabOmegaList A b x0 (k + 1)) * (C β * π) =
          C β * (stabilizingPoly (bicgstabOmegaList A b x0 (k + 1)) * π) by ring,
        map_add (aeval (R := ℝ) f), LinearMap.add_apply, hC_smul]
    exact ⟨hr_next, hp_next⟩

/-- Sonneveld--van der Vorst polynomial representation: for every step `k` of unrestarted
BiCGSTAB, there exist `φ, ψ : ℝ[X]` with `φ.natDegree ≤ k`, `ψ.natDegree ≤ k`, `φ.eval 0 = 1`,
`ψ.eval 0 = 1`, and `ψ = Polynomial.stabilizingPoly (bicgstabOmegaList A b x0 k)` such that
`(bicgstabIterate A b x0 k).r = Polynomial.aeval A.toLinearMap (ψ * φ) (b - A x0)`. -/
theorem exists_bicgstabIterate_residual_poly (A : H →L[ℝ] H) (b x0 : H) (k : ℕ) :
    ∃ (φ ψ : ℝ[X]) (ωs : List ℝ),
      φ.natDegree ≤ k ∧ ψ.natDegree ≤ k ∧ φ.eval 0 = 1 ∧ ψ.eval 0 = 1 ∧
      ωs.length = k ∧ ψ = stabilizingPoly ωs ∧
      (bicgstabIterate A b x0 k).r = aeval A.toLinearMap (ψ * φ) (b - A x0) := by
  refine ⟨bicgstabResidualPoly A b x0 k, stabilizingPoly (bicgstabOmegaList A b x0 k),
    bicgstabOmegaList A b x0 k, bicgstabResidualPoly_natDegree_le A b x0 k, ?_,
    bicgstabResidualPoly_eval_zero A b x0 k, eval_zero_stabilizingPoly _,
    bicgstabOmegaList_length A b x0 k, rfl, (bicgstabIterate_r_p_eq_aeval A b x0 k).1⟩
  simpa using natDegree_stabilizingPoly_le (bicgstabOmegaList A b x0 k)

end KrylovAndPolynomials

/-! ### 4. Biorthogonality and Finite Termination on Unipotent Perturbations -/

section BiorthogonalityAndExactness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma continuousLinearMap_pow_apply (A : H →L[ℝ] H) (j : ℕ) (v : H) :
    (A.toLinearMap ^ j) v = (A ^ j) v := by
  induction j with | zero => rfl | succ j ih =>
    rw [pow_succ', pow_succ']; change A ((A.toLinearMap ^ j) v) = A ((A ^ j) v); rw [ih]

private noncomputable def krylovHankelForm (A : H →L[ℝ] H) (r0 : H) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun q := ⟪aeval A.toLinearMap q r0, r0⟫_ℝ
  map_add' p q := by simp [map_add, inner_add_left]
  map_smul' c p := by simp [map_smul, real_inner_smul_left]

private lemma krylovHankelForm_X_pow_mul (A : H →L[ℝ] H) (r0 : H) (j : ℕ) (q : ℝ[X]) :
    krylovHankelForm A r0 (X ^ j * q) = ⟪(A ^ j) (aeval A.toLinearMap q r0), r0⟫_ℝ := by
  change ⟪aeval A.toLinearMap (X ^ j * q) r0, r0⟫_ℝ = _
  rw [map_mul, map_pow, aeval_X, ← continuousLinearMap_pow_apply]; rfl

private lemma eq_zero_of_mem_degreeLT_zero {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ 0) :
    q = 0 := by
  rw [Polynomial.mem_degreeLT] at hq
  rcases h : q.degree with _ | n
  · exact degree_eq_bot.mp h
  · exfalso; rw [h] at hq; exact absurd (WithBot.coe_lt_coe.mp hq) (Nat.not_lt_zero n)

private lemma degree_le_of_mem_degreeLT_succ {k : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ (k + 1)) : q.degree ≤ (k : WithBot ℕ) := by
  by_cases h0 : q = 0
  · simp [h0]
  · exact degree_le_of_natDegree_le
      (Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hq)))

private lemma eq_C_mul_X_pow_add_of_mem_degreeLT_succ {k : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ (k + 1)) :
    ∃ q' ∈ Polynomial.degreeLT ℝ k, q = C (q.coeff k) * X ^ k + q' := by
  refine ⟨q - C (q.coeff k) * X ^ k, Polynomial.mem_degreeLT.mpr ?_, by ring⟩
  by_cases h0 : q - C (q.coeff k) * X ^ k = 0
  · simp [h0]
  · have hdeg_le : (q - C (q.coeff k) * X ^ k).degree ≤ (k : WithBot ℕ) :=
      (degree_sub_le _ _).trans (max_le (degree_le_of_mem_degreeLT_succ hq)
        ((degree_C_mul_X_pow_le k (q.coeff k)).trans (by norm_cast)))
    have hcoeff : (q - C (q.coeff k) * X ^ k).coeff k = 0 := by simp
    have hne_deg : (q - C (q.coeff k) * X ^ k).degree ≠ (k : WithBot ℕ) := by
      intro heq; have hlead := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq, hcoeff] at hlead; exact hlead rfl
    exact lt_of_le_of_ne hdeg_le hne_deg

private lemma mul_X_mem_degreeLT_succ {k : ℕ} {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ k) :
    q * X ∈ Polynomial.degreeLT ℝ (k + 1) := by
  rw [Polynomial.mem_degreeLT] at hq ⊢
  calc (q * X).degree ≤ q.degree + X.degree := degree_mul_le q X
    _ ≤ q.degree + (1 : WithBot ℕ) := add_le_add le_rfl degree_X_le
    _ < (k : WithBot ℕ) + (1 : WithBot ℕ) := WithBot.add_lt_add_right (by simp) hq
    _ = ((k + 1 : ℕ) : WithBot ℕ) := by norm_cast

private lemma X_pow_mem_degreeLT {j k : ℕ} (hj : j < k) :
    (X ^ j : ℝ[X]) ∈ Polynomial.degreeLT ℝ k :=
  Polynomial.mem_degreeLT.mpr ((degree_X_pow_le j).trans_lt (WithBot.coe_lt_coe.mpr hj))

private lemma bicgstab_dir_hankel (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (ihπ : ∀ q ∈ Polynomial.degreeLT ℝ k,
      krylovHankelForm A (b - A x0) (q * X * bicgstabDirPoly A b x0 k) = 0)
    {c : ℝ} {q_low : ℝ[X]} (hq_low : q_low ∈ Polynomial.degreeLT ℝ k)
    (hψ_eq : stabilizingPoly (bicgstabOmegaList A b x0 k) = C c * X ^ k + q_low) :
    ⟪A (bicgstabIterate A b x0 k).p, b - A x0⟫_ℝ =
      c * krylovHankelForm A (b - A x0) (X ^ (k + 1) * bicgstabDirPoly A b x0 k) := by
  set r0 := b - A x0; set B := krylovHankelForm A r0
  set ψ := stabilizingPoly (bicgstabOmegaList A b x0 k); set π := bicgstabDirPoly A b x0 k
  have hAp : ⟪A (bicgstabIterate A b x0 k).p, r0⟫_ℝ = B (X * ψ * π) := by
    rw [(bicgstabIterate_r_p_eq_aeval A b x0 k).2]
    change ⟪A (aeval A.toLinearMap (ψ * π) r0), r0⟫_ℝ = ⟪aeval A.toLinearMap (X * ψ * π) r0, r0⟫_ℝ
    rw [mul_assoc, map_mul (aeval (R := ℝ) A.toLinearMap) X, aeval_X]; rfl
  rw [hAp, hψ_eq, show X * (C c * X ^ k + q_low) * π =
      C c * (X ^ (k + 1) * π) + (q_low * X * π) by rw [pow_succ']; ring,
    ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, ihπ q_low hq_low, add_zero]

private lemma bicgstabResidualPoly_step_orth (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (ihφ : ∀ q ∈ Polynomial.degreeLT ℝ k,
      krylovHankelForm A (b - A x0) (q * bicgstabResidualPoly A b x0 k) = 0)
    (ihπ : ∀ q ∈ Polynomial.degreeLT ℝ k,
      krylovHankelForm A (b - A x0) (q * X * bicgstabDirPoly A b x0 k) = 0)
    {c : ℝ} (hc_ne : c ≠ 0) {q_low : ℝ[X]} (hq_low : q_low ∈ Polynomial.degreeLT ℝ k)
    (hψ_eq : stabilizingPoly (bicgstabOmegaList A b x0 k) = C c * X ^ k + q_low)
    (_hr_ne : ⟪(bicgstabIterate A b x0 k).r, b - A x0⟫_ℝ ≠ 0)
    (hp_ne : ⟪A (bicgstabIterate A b x0 k).p, b - A x0⟫_ℝ ≠ 0) :
    ∀ q ∈ Polynomial.degreeLT ℝ (k + 1),
      krylovHankelForm A (b - A x0) (q * bicgstabResidualPoly A b x0 (k + 1)) = 0 := by
  set r0 := b - A x0; set B := krylovHankelForm A r0; set st := bicgstabIterate A b x0 k
  set α := bicgstabAlpha A st; set φ := bicgstabResidualPoly A b x0 k
  set π := bicgstabDirPoly A b x0 k; set ψ := stabilizingPoly (bicgstabOmegaList A b x0 k)
  set φ1 := bicgstabResidualPoly A b x0 (k + 1)
  have hr_hankel : ⟪st.r, r0⟫_ℝ = c * B (X ^ k * φ) := by
    rw [(bicgstabIterate_r_p_eq_aeval A b x0 k).1]; change B (ψ * φ) = c * B (X ^ k * φ)
    rw [hψ_eq, add_mul, mul_assoc, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul,
      ihφ q_low hq_low, add_zero]
  have hp_hankel := bicgstab_dir_hankel A b x0 k ihπ hq_low hψ_eq
  have hXkφ1 : B (X ^ k * φ1) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hc_ne
    rw [show X ^ k * φ1 = X ^ k * φ - C α * (X ^ (k + 1) * π) by
        rw [show φ1 = φ - C α * X * π from bicgstabResidualPoly_succ A b x0 k, pow_succ']; ring,
      ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, mul_sub, ← hr_hankel,
      show c * (α * B (X ^ (k + 1) * π)) = α * (c * B (X ^ (k + 1) * π)) by ring,
      ← hp_hankel, show α = bicgstabAlpha A st from rfl, bicgstabAlpha_def,
      bicgstabIterate_rTilde, div_mul_cancel₀ _ hp_ne, sub_self]
  intro q hq; obtain ⟨q', hq', hq_eq⟩ := eq_C_mul_X_pow_add_of_mem_degreeLT_succ hq
  have hq'φ1 : B (q' * φ1) = 0 := by
    rw [show q' * φ1 = q' * φ - C α * (q' * X * π) by
      rw [show φ1 = φ - C α * X * π from bicgstabResidualPoly_succ A b x0 k]; ring,
      ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, ihφ q' hq', ihπ q' hq', mul_zero, sub_zero]
  conv_lhs => rw [hq_eq]
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, hXkφ1, hq'φ1,
    mul_zero, add_zero]

private lemma bicgstabPoly_biorthogonal_aux (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (hnb : ∀ j < k,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
        bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0) :
    let r0 := b - A x0
    let B := krylovHankelForm A r0
    let φ := bicgstabResidualPoly A b x0 k
    let π := bicgstabDirPoly A b x0 k
    let ψ := stabilizingPoly (bicgstabOmegaList A b x0 k)
    (∀ q ∈ Polynomial.degreeLT ℝ k, B (q * φ) = 0) ∧
      (∀ q ∈ Polynomial.degreeLT ℝ k, B (q * X * π) = 0) ∧
      (∃ c : ℝ, c ≠ 0 ∧ ∃ q_low ∈ Polynomial.degreeLT ℝ k, ψ = C c * X ^ k + q_low) ∧
      (φ.coeff k ≠ 0 ∧ π.coeff k ≠ 0) := by
  induction k with
  | zero =>
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨1, one_ne_zero, 0, by simp, by simp⟩, by simp⟩
    · rw [eq_zero_of_mem_degreeLT_zero hq, zero_mul, map_zero]
    · rw [eq_zero_of_mem_degreeLT_zero hq, zero_mul, zero_mul, map_zero]
  | succ k ih =>
    rcases ih (fun j hj ↦ hnb j (Nat.lt_succ_of_lt hj)) with
      ⟨ihφ, ihπ, ⟨c, hc_ne, q_low, hq_low, hψ_eq⟩, -, hπ_coeff⟩
    rcases hnb k (Nat.lt_succ_self k) with ⟨hr_ne, hp_ne, hs_ne⟩
    set r0 := b - A x0; set B := krylovHankelForm A r0; set st := bicgstabIterate A b x0 k
    set s := bicgstabHalfVec A st; set α := bicgstabAlpha A st; set ω := bicgstabOmega A s
    set β := bicgstabBeta A st; set φ := bicgstabResidualPoly A b x0 k
    set π := bicgstabDirPoly A b x0 k; set ψ := stabilizingPoly (bicgstabOmegaList A b x0 k)
    set φ1 := bicgstabResidualPoly A b x0 (k + 1); set π1 := bicgstabDirPoly A b x0 (k + 1)
    set ψ1 := stabilizingPoly (bicgstabOmegaList A b x0 (k + 1))
    have hAs_ne : A s ≠ 0 := fun h0 ↦ hs_ne (by simp [s, h0])
    have hω_ne : ω ≠ 0 := div_ne_zero hs_ne (by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hAs_ne))
    have hα_ne : α ≠ 0 :=
      div_ne_zero (by simpa [st, r0] using hr_ne) (by simpa [st, r0] using hp_ne)
    have hφ1_orth : ∀ q ∈ Polynomial.degreeLT ℝ (k + 1), B (q * φ1) = 0 :=
      bicgstabResidualPoly_step_orth A b x0 k ihφ ihπ hc_ne hq_low hψ_eq hr_ne hp_ne
    have hp_hankel := bicgstab_dir_hankel A b x0 k ihπ hq_low hψ_eq
    set q_low1 : ℝ[X] := C c * X ^ k + q_low - C ω * (q_low * X)
    have hq_low1_mem : q_low1 ∈ Polynomial.degreeLT ℝ (k + 1) := by
      refine Submodule.sub_mem _ (Submodule.add_mem _
        (Polynomial.mem_degreeLT.mpr ((degree_C_mul_X_pow_le k c).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))))
        (Polynomial.degreeLT_mono (Nat.le_succ k) hq_low)) ?_
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (mul_X_mem_degreeLT_succ hq_low)
    have hψ1_eq : ψ1 = C (-(ω * c)) * X ^ (k + 1) + q_low1 := by
      dsimp only [ψ1]; rw [bicgstabOmegaList_succ, stabilizingPoly_cons]
      change (1 - C ω * X) * ψ = C (-(ω * c)) * X ^ (k + 1) + q_low1
      rw [hψ_eq, pow_succ']; simp only [q_low1, map_neg, map_mul]; ring
    have hr1_hankel : ⟪(bicgstabIterate A b x0 (k + 1)).r, r0⟫_ℝ =
        -(ω * c) * B (X ^ (k + 1) * φ1) := by
      rw [(bicgstabIterate_r_p_eq_aeval A b x0 (k + 1)).1]
      change B (ψ1 * φ1) = -(ω * c) * B (X ^ (k + 1) * φ1)
      rw [hψ1_eq, add_mul, mul_assoc, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul,
        hφ1_orth q_low1 hq_low1_mem, add_zero]
    have hXk1π1 : B (X ^ (k + 1) * π1) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hc_ne
      rw [show X ^ (k + 1) * π1 = X ^ (k + 1) * φ1 + C β * (X ^ (k + 1) * π) by
          rw [show π1 = φ1 + C β * π from bicgstabDirPoly_succ A b x0 k]; ring,
        ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, mul_add]
      have hterm1 : c * B (X ^ (k + 1) * φ1) =
          -⟪(bicgstabIterate A b x0 (k + 1)).r, r0⟫_ℝ / ω := by rw [hr1_hankel]; field_simp [hω_ne]
      have hterm2 : c * (β * B (X ^ (k + 1) * π)) =
          ⟪(bicgstabIterate A b x0 (k + 1)).r, r0⟫_ℝ / ω := by
        rw [show c * (β * B (X ^ (k + 1) * π)) = β * (c * B (X ^ (k + 1) * π)) by ring, ← hp_hankel]
        have hr1_eq : bicgstabNextResidual A st = (bicgstabIterate A b x0 (k + 1)).r := by
          rw [bicgstabIterate_succ, bicgstabStep_r]
        dsimp only [β, st]; rw [bicgstabBeta_def, bicgstabAlpha_def, hr1_eq, bicgstabIterate_rTilde]
        change ((⟪st.r, r0⟫_ℝ / ⟪A st.p, r0⟫_ℝ / ω) *
          (⟪(bicgstabIterate A b x0 (k + 1)).r, r0⟫_ℝ / ⟪st.r, r0⟫_ℝ)) * ⟪A st.p, r0⟫_ℝ =
          ⟪(bicgstabIterate A b x0 (k + 1)).r, r0⟫_ℝ / ω
        field_simp [hp_ne, hr_ne]
      rw [hterm1, hterm2, neg_div, neg_add_cancel]
    have hπ1_orth : ∀ q ∈ Polynomial.degreeLT ℝ (k + 1), B (q * X * π1) = 0 := by
      intro q hq; obtain ⟨q', hq', hq_eq⟩ := eq_C_mul_X_pow_add_of_mem_degreeLT_succ hq
      have hq'π1 : B (q' * X * π1) = 0 := by
        rw [show q' * X * π1 = (q' * X) * φ1 + C β * (q' * X * π) by
          rw [show π1 = φ1 + C β * π from bicgstabDirPoly_succ A b x0 k]; ring,
          ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul,
          hφ1_orth (q' * X) (mul_X_mem_degreeLT_succ hq'), ihπ q' hq', mul_zero, add_zero]
      conv_lhs => rw [hq_eq]
      rw [show (C (q.coeff k) * X ^ k + q') * X * π1 =
          C (q.coeff k) * (X ^ (k + 1) * π1) + (q' * X * π1) by rw [pow_succ']; ring,
        ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, hXk1π1, hq'π1, mul_zero, add_zero]
    have hφ1_coeff : φ1.coeff (k + 1) ≠ 0 := by
      have hφ_c0 : φ.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (bicgstabResidualPoly_natDegree_le A b x0 k))
      rw [show φ1 = φ - C α * X * π from bicgstabResidualPoly_succ A b x0 k, coeff_sub, hφ_c0,
        mul_assoc, coeff_C_mul, coeff_X_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hα_ne hπ_coeff
    have hπ1_coeff : π1.coeff (k + 1) ≠ 0 := by
      have hπ_c0 : π.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (bicgstabDirPoly_natDegree_le A b x0 k))
      rw [show π1 = φ1 + C β * π from bicgstabDirPoly_succ A b x0 k, coeff_add, coeff_C_mul,
        hπ_c0, mul_zero, add_zero]
      exact hφ1_coeff
    exact ⟨hφ1_orth, hπ1_orth, ⟨-(ω * c), neg_ne_zero.mpr (mul_ne_zero hω_ne hc_ne),
      q_low1, hq_low1_mem, hψ1_eq⟩, hφ1_coeff, hπ1_coeff⟩

/-- Petrov--Galerkin biorthogonality of unrestarted BiCGSTAB polynomials: under non-breakdown for
all `j < k`, `(A ^ j) (aeval A.toLinearMap φ_k (b - A x0))` and
`(A ^ (j + 1)) (aeval A.toLinearMap π_k (b - A x0))` are orthogonal to `b - A x0`; moreover,
when `⟪(bicgstabIterate A b x0 k).r, b - A x0⟫_ℝ ≠ 0`, the `k`-th Hankel entry
`⟪(A ^ k) (aeval A.toLinearMap φ_k (b - A x0)), b - A x0⟫_ℝ` is nonzero. -/
theorem bicgstabPoly_biorthogonal (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (hnb : ∀ j < k,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
        bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0) :
    let r0 := b - A x0
    let φ := bicgstabResidualPoly A b x0 k
    let π := bicgstabDirPoly A b x0 k
    (∀ j < k, ⟪(A ^ j) (aeval A.toLinearMap φ r0), r0⟫_ℝ = 0) ∧
      (∀ j < k, ⟪(A ^ (j + 1)) (aeval A.toLinearMap π r0), r0⟫_ℝ = 0) ∧
      (⟪(bicgstabIterate A b x0 k).r, r0⟫_ℝ ≠ 0 →
        ⟪(A ^ k) (aeval A.toLinearMap φ r0), r0⟫_ℝ ≠ 0) := by
  intro r0 φ π
  rcases bicgstabPoly_biorthogonal_aux A b x0 k hnb with
    ⟨hφ_orth, hπ_orth, ⟨c, _, q_low, hq_low, hψ_eq⟩, -⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun hrk_ne ↦ ?_⟩
  · rw [← krylovHankelForm_X_pow_mul]; exact hφ_orth (X ^ j) (X_pow_mem_degreeLT hj)
  · rw [← krylovHankelForm_X_pow_mul, pow_succ]; exact hπ_orth (X ^ j) (X_pow_mem_degreeLT hj)
  · rw [← krylovHankelForm_X_pow_mul]
    have hrk_eq : ⟪(bicgstabIterate A b x0 k).r, r0⟫_ℝ =
        c * krylovHankelForm A r0 (X ^ k * φ) := by
      rw [(bicgstabIterate_r_p_eq_aeval A b x0 k).1]
      change krylovHankelForm A r0 (stabilizingPoly (bicgstabOmegaList A b x0 k) * φ) = _
      rw [hψ_eq, add_mul, mul_assoc, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul,
        hφ_orth q_low hq_low, add_zero]
    intro hz; rw [hz, mul_zero] at hrk_eq; exact hrk_ne hrk_eq

/-- On a real Hilbert space `[CompleteSpace H]`, under non-breakdown for `j < k`,
`aeval A.toLinearMap (bicgstabResidualPoly A b x0 k) (b - A x0)` is orthogonal to the dual
Krylov subspace `bicgstabDualKrylovSubspace A (b - A x0) k`. -/
theorem bicgstabResidualPoly_mem_orthogonal_dualKrylovSubspace [CompleteSpace H]
    (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (hnb : ∀ j < k,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
        bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0) :
    aeval A.toLinearMap (bicgstabResidualPoly A b x0 k) (b - A x0) ∈
      (bicgstabDualKrylovSubspace A (b - A x0) k)ᗮ := by
  rw [bicgstabDualKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.mem_orthogonal]
  intro u hu
  have hspan : Submodule.span ℝ ((fun j : ℕ ↦
      ((ContinuousLinearMap.adjoint A).toLinearMap ^ j) (b - A x0)) '' Set.Iio k) ≤
      (ℝ ∙ aeval A.toLinearMap (bicgstabResidualPoly A b x0 k) (b - A x0))ᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      continuousLinearMap_pow_apply]
    have hadj : ∀ m : ℕ, ∀ x y : H,
        ⟪((ContinuousLinearMap.adjoint A) ^ m) x, y⟫_ℝ = ⟪x, (A ^ m) y⟫_ℝ := fun m ↦ by
      induction m with | zero => intro _ _; rfl | succ m ihm =>
        intro x y; rw [pow_succ', pow_succ]
        change ⟪(ContinuousLinearMap.adjoint A) ((ContinuousLinearMap.adjoint A ^ m) x), y⟫_ℝ =
          ⟪x, (A ^ m) (A y)⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_left, ihm]
    rw [hadj j, real_inner_comm]; exact (bicgstabPoly_biorthogonal A b x0 k hnb).1 j hj
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hu)

/-- Krylov subspace stabilization for unipotent perturbations: if
`(A - ContinuousLinearMap.id ℝ H) ^ N = 0`, then for every `v : H` and `m ≥ N`,
`Module.End.krylovSubspace A.toLinearMap v m = Module.End.krylovSubspace A.toLinearMap v N`. -/
theorem krylovSubspace_eq_of_sub_id_pow_eq_zero (A : H →L[ℝ] H) {N : ℕ}
    (hN : (A - ContinuousLinearMap.id ℝ H) ^ N = 0) (v : H) {m : ℕ} (hm : N ≤ m) :
    Module.End.krylovSubspace A.toLinearMap v m =
      Module.End.krylovSubspace A.toLinearMap v N := by
  let f := A.toLinearMap; let T : Module.End ℝ H := f - 1
  have hT_pow : T ^ N = 0 := by
    have hpow : ∀ k : ℕ, T ^ k = ((A - ContinuousLinearMap.id ℝ H) ^ k).toLinearMap := fun k ↦ by
      induction k with | zero => rfl | succ k ih =>
        rw [pow_succ', pow_succ', show T * T ^ k = T.comp (T ^ k) from rfl, ih]; rfl
    rw [hpow N, hN]; rfl
  have hT_mem : ∀ j : ℕ, (T ^ j) v ∈ Module.End.krylovSubspace f v (j + 1) := fun j ↦ by
    induction j with
    | zero => rw [pow_zero]; exact Module.End.mem_krylovSubspace_self (Nat.succ_pos 0)
    | succ j ih =>
      rw [pow_succ']; change A ((T ^ j) v) - (T ^ j) v ∈ Module.End.krylovSubspace f v (j + 2)
      exact Submodule.sub_mem _ (apply_mem_krylovSubspace_succ A v ih)
        (Module.End.krylovSubspace_mono f v (Nat.le_succ (j + 1)) ih)
  have hfN_mem : (f ^ N) v ∈ Module.End.krylovSubspace f v N := by
    have hf_eq : f = T + 1 := (sub_add_cancel f 1).symm
    have hmul_nat : ∀ (j n : ℕ), (T ^ j * (n : Module.End ℝ H)) v = (n : ℝ) • (T ^ j) v :=
      fun j n ↦ by induction n with | zero => simp | succ n ih => simp [mul_add, add_smul, ih]
    have hpow_eq : (f ^ N) v = ∑ j ∈ Finset.range N, (N.choose j : ℝ) • (T ^ j) v := by
      rw [hf_eq, (Commute.one_right T).add_pow, Finset.sum_range_succ, hT_pow, zero_mul, zero_mul,
        add_zero]; simp only [one_pow, mul_one, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hmul_nat j (N.choose j)
    rw [hpow_eq]; exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Module.End.krylovSubspace_mono f v (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (hT_mem j))
  have hsucc_eq : Module.End.krylovSubspace f v (N + 1) = Module.End.krylovSubspace f v N := by
    refine le_antisymm ?_ (Module.End.krylovSubspace_mono f v (Nat.le_succ N))
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
    · exact Module.End.pow_apply_mem_krylovSubspace f v hj_lt
    · exact hfN_mem
  exact Module.End.krylovSubspace_eq_of_succ_eq hsucc_eq hm

/-- One-step exactness on the identity operator: for `A = ContinuousLinearMap.id ℝ H`,
`(bicgstabRestartedIterate (.id ℝ H) eps0 b x0 1).r = 0` and `.x = b` unconditionally. -/
theorem bicgstabRestartedIterate_id_one (eps0 : ℝ) (b x0 : H) :
    (bicgstabRestartedIterate (ContinuousLinearMap.id ℝ H) eps0 b x0 1).r = 0 ∧
      (bicgstabRestartedIterate (ContinuousLinearMap.id ℝ H) eps0 b x0 1).x = b := by
  rw [bicgstabRestartedIterate_succ, bicgstabRestartedIterate_zero, bicgstabRestartedStep_r,
    bicgstabRestartedStep_x]
  set st0 := bicgstabInit (ContinuousLinearMap.id ℝ H) b x0
  by_cases hr0 : b - x0 = 0
  · obtain ⟨hx, hr⟩ := bicgstabNext_eq_of_r_eq_zero (ContinuousLinearMap.id ℝ H)
      (by rw [bicgstabInit_r, ContinuousLinearMap.id_apply, hr0])
    exact ⟨hr, hx.trans (sub_eq_zero.mp hr0).symm⟩
  · have hinner_ne : ⟪b - x0, b - x0⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0)
    have hα : bicgstabAlpha (ContinuousLinearMap.id ℝ H) st0 = 1 := by
      rw [bicgstabAlpha_def, bicgstabInit_r, bicgstabInit_p, bicgstabInit_rTilde]
      simp only [ContinuousLinearMap.id_apply]; exact div_self hinner_ne
    have hs : bicgstabHalfVec (ContinuousLinearMap.id ℝ H) st0 = 0 := by
      rw [bicgstabHalfVec_def, bicgstabInit_r, bicgstabInit_p, hα, one_smul]
      simp only [ContinuousLinearMap.id_apply, sub_self]
    refine ⟨by rw [bicgstabNextResidual_def, hs, map_zero, smul_zero, sub_zero], ?_⟩
    rw [bicgstabNextIterate_def, hα, hs, one_smul, smul_zero, add_zero, bicgstabInit_x,
      bicgstabInit_p]
    simp only [ContinuousLinearMap.id_apply, add_sub_cancel]

private lemma bicgstabResidualPoly_orth_of_prefix (A : H →L[ℝ] H) (b x0 : H) (k : ℕ)
    (hnb : ∀ j < k,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      (j + 1 < k →
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0)) :
    ∀ q ∈ Polynomial.degreeLT ℝ k,
      krylovHankelForm A (b - A x0) (q * bicgstabResidualPoly A b x0 k) = 0 := by
  cases k with
  | zero => intro q hq; rw [eq_zero_of_mem_degreeLT_zero hq, zero_mul, map_zero]
  | succ m =>
    have hnb_m : ∀ j < m,
        ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
        ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0 :=
      fun j hj ↦ ⟨(hnb j (Nat.lt_succ_of_lt hj)).1, (hnb j (Nat.lt_succ_of_lt hj)).2.1,
        (hnb j (Nat.lt_succ_of_lt hj)).2.2 (Nat.succ_lt_succ hj)⟩
    rcases bicgstabPoly_biorthogonal_aux A b x0 m hnb_m with
      ⟨ihφ, ihπ, ⟨c, hc_ne, q_low, hq_low, hψ_eq⟩, -⟩
    rcases hnb m (Nat.lt_succ_self m) with ⟨hr_ne, hp_ne, -⟩
    exact bicgstabResidualPoly_step_orth A b x0 m ihφ ihπ hc_ne hq_low hψ_eq hr_ne hp_ne

private lemma hankel_degreeLT_injective (A : H →L[ℝ] H) (b x0 : H) (N : ℕ)
    (hnb : ∀ j < N,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      (j + 1 < N →
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0)) :
    ∀ q ∈ Polynomial.degreeLT ℝ N,
      (∀ j < N, krylovHankelForm A (b - A x0) (X ^ j * q) = 0) → q = 0 := by
  induction N with
  | zero => intro q hq _; exact eq_zero_of_mem_degreeLT_zero hq
  | succ N ih =>
    intro q hq hqj
    have hnbN : ∀ j < N,
        ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
        ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0 :=
      fun j hj ↦ ⟨(hnb j (Nat.lt_succ_of_lt hj)).1, (hnb j (Nat.lt_succ_of_lt hj)).2.1,
        (hnb j (Nat.lt_succ_of_lt hj)).2.2 (Nat.succ_lt_succ hj)⟩
    rcases bicgstabPoly_biorthogonal_aux A b x0 N hnbN with ⟨hφ_orth, -, -, hφ_coeff, -⟩
    rcases hnb N (Nat.lt_succ_self N) with ⟨hr_ne, -, -⟩
    set B := krylovHankelForm A (b - A x0); set φ := bicgstabResidualPoly A b x0 N
    have hXNφ : B (X ^ N * φ) ≠ 0 := by
      rw [krylovHankelForm_X_pow_mul]; exact (bicgstabPoly_biorthogonal A b x0 N hnbN).2.2 hr_ne
    set d := q.coeff N / φ.coeff N; set q' := q - C d * φ
    have hq'_mem : q' ∈ Polynomial.degreeLT ℝ N := by
      rw [Polynomial.mem_degreeLT]; by_cases hq'0 : q' = 0
      · simp [hq'0]
      · have hdeg_q' : q'.degree ≤ (N : WithBot ℕ) :=
          (degree_sub_le _ _).trans (max_le (degree_le_of_mem_degreeLT_succ hq)
            ((degree_mul_le _ _).trans ((add_le_add degree_C_le
              (bicgstabPoly_degree_le A b x0 N).1).trans (by rw [zero_add]))))
        have hcoeff_q' : q'.coeff N = 0 := by simp [q', d, div_mul_cancel₀ _ hφ_coeff]
        have hne_deg : q'.degree ≠ (N : WithBot ℕ) := by
          intro heq; have hlead := leadingCoeff_ne_zero.mpr hq'0
          rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq, hcoeff_q'] at hlead; exact hlead rfl
        exact lt_of_le_of_ne hdeg_q' hne_deg
    have hq'_orth : ∀ j < N, B (X ^ j * q') = 0 := fun j hj ↦ by
      rw [show X ^ j * q' = X ^ j * q - C d * (X ^ j * φ) by simp only [q']; ring,
        ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, hqj j (Nat.lt_succ_of_lt hj),
        hφ_orth (X ^ j) (X_pow_mem_degreeLT hj), mul_zero, sub_zero]
    have hq_eq : q = C d * φ :=
      sub_eq_zero.mp (ih (fun j hj ↦ ⟨(hnbN j hj).1, (hnbN j hj).2.1, fun _ ↦ (hnbN j hj).2.2⟩)
        q' hq'_mem hq'_orth)
    have hd0 : d = 0 := by
      have hN_orth := hqj N (Nat.lt_succ_self N)
      rw [hq_eq, show X ^ N * (C d * φ) = C d * (X ^ N * φ) by ring, ← smul_eq_C_mul,
        map_smul, smul_eq_mul] at hN_orth
      exact (mul_eq_zero.mp hN_orth).resolve_right hXNφ
    rw [hq_eq, hd0, map_zero, zero_mul]

/-- Exact finite termination of unrestarted BiCGSTAB on unipotent perturbations: if
`(A - ContinuousLinearMap.id ℝ H) ^ N = 0` and non-breakdown holds for all `j < N` (requiring
`⟪A s_j, s_j⟫_ℝ ≠ 0` whenever `j + 1 < N`), then the `N`-th Lanczos residual polynomial
annihilates `b - A x0`, `(bicgstabIterate A b x0 N).r = 0`, and
`A (bicgstabIterate A b x0 N).x = b`. -/
theorem bicgstabIterate_exact_of_nilpotent_sub_id (A : H →L[ℝ] H) (b x0 : H) {N : ℕ}
    (hN : (A - ContinuousLinearMap.id ℝ H) ^ N = 0)
    (hnb : ∀ j < N,
      ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
      ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0 ∧
      (j + 1 < N →
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0)) :
    aeval A.toLinearMap (bicgstabResidualPoly A b x0 N) (b - A x0) = 0 ∧
      (bicgstabIterate A b x0 N).r = 0 ∧
      A (bicgstabIterate A b x0 N).x = b := by
  set r0 := b - A x0; set φ := bicgstabResidualPoly A b x0 N; set Q : ℝ[X] := φ.comp (X + 1)
  have hQ_deg : Q.natDegree ≤ N :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (bicgstabResidualPoly_natDegree_le A b x0 N)
      ((natDegree_add_le X 1).trans (by simp))).trans_eq (mul_one N))
  have hφ_comp : φ = Q.comp (X - 1) := by
    change φ = (φ.comp (X + 1)).comp (X - 1)
    rw [Polynomial.comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  set R : ℝ[X] := ∑ k ∈ Finset.range N, C (Q.coeff k) * (X - 1) ^ k
  have hφ_split : φ = R + C (Q.coeff N) * (X - 1) ^ N := by
    have hQ_sum : Q = (∑ k ∈ Finset.range N, C (Q.coeff k) * X ^ k) + C (Q.coeff N) * X ^ N := by
      simpa [Finset.sum_range_succ, C_mul_X_pow_eq_monomial] using
        as_sum_range' Q (N + 1) (Nat.lt_succ_of_le hQ_deg)
    calc φ = Q.comp (X - 1) := hφ_comp
      _ = (∑ k ∈ Finset.range N, C (Q.coeff k) * (X - 1) ^ k) + C (Q.coeff N) * (X - 1) ^ N := by
          conv_lhs => rw [hQ_sum]; simp [sum_comp, mul_comp, pow_comp]
  have haeval_sub_id : aeval A.toLinearMap ((X - 1 : ℝ[X]) ^ N) = 0 := by
    have hpow : ∀ k : ℕ, aeval A.toLinearMap ((X - 1 : ℝ[X]) ^ k) =
        ((A - ContinuousLinearMap.id ℝ H) ^ k).toLinearMap := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', map_mul, ih]; ext; simp
    rw [hpow N, hN]; rfl
  have haeval_φ_eq_R : aeval A.toLinearMap φ = aeval A.toLinearMap R := by
    rw [hφ_split, map_add, map_mul, haeval_sub_id, mul_zero, add_zero]
  have hR_mem : R ∈ Polynomial.degreeLT ℝ N := by
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [Polynomial.mem_degreeLT]
    refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le ((degree_pow_le _ k).trans
      (by simpa using nsmul_le_nsmul_right ((degree_sub_le X 1).trans
        (max_le degree_X_le (degree_one_le.trans (by norm_cast)))) k))).trans_lt
      (by norm_cast; omega))
  have hR_orth : ∀ j < N, krylovHankelForm A r0 (X ^ j * R) = 0 := fun j hj ↦ by
    rw [krylovHankelForm_X_pow_mul, ← haeval_φ_eq_R, ← krylovHankelForm_X_pow_mul]
    exact bicgstabResidualPoly_orth_of_prefix A b x0 N hnb (X ^ j) (X_pow_mem_degreeLT hj)
  have hφ_r0 : aeval A.toLinearMap φ r0 = 0 := by
    rw [haeval_φ_eq_R, hankel_degreeLT_injective A b x0 N hnb R hR_mem hR_orth,
      map_zero, LinearMap.zero_apply]
  have hrN : (bicgstabIterate A b x0 N).r = 0 := by
    rw [(bicgstabIterate_r_p_eq_aeval A b x0 N).1, map_mul]
    change (aeval A.toLinearMap (stabilizingPoly (bicgstabOmegaList A b x0 N)))
      (aeval A.toLinearMap φ r0) = 0
    rw [hφ_r0, map_zero]
  have hxN : A (bicgstabIterate A b x0 N).x = b := by
    have hres := bicgstabIterate_residual_eq A b x0 N; rw [hrN] at hres
    exact (sub_eq_zero.mp hres.symm).symm
  exact ⟨hφ_r0, hrN, hxN⟩

/-- Exact residual termination of unrestarted BiCGSTAB on unipotent perturbations under
early-termination-guarded non-breakdown: if `(A - ContinuousLinearMap.id ℝ H) ^ N = 0` and
non-breakdown holds at every step `j < N` where `.r ≠ 0` and `bicgstabHalfVec ≠ 0`, then
`(bicgstabIterate A b x0 N).r = 0` and `A (bicgstabIterate A b x0 N).x = b`. -/
theorem bicgstabIterate_r_eq_zero_of_nilpotent_sub_id (A : H →L[ℝ] H) (b x0 : H) {N : ℕ}
    (hN : (A - ContinuousLinearMap.id ℝ H) ^ N = 0)
    (hnb : ∀ j < N,
      ((bicgstabIterate A b x0 j).r ≠ 0 →
        ⟪(bicgstabIterate A b x0 j).r, b - A x0⟫_ℝ ≠ 0 ∧
        ⟪A (bicgstabIterate A b x0 j).p, b - A x0⟫_ℝ ≠ 0) ∧
      (bicgstabHalfVec A (bicgstabIterate A b x0 j) ≠ 0 →
        ⟪A (bicgstabHalfVec A (bicgstabIterate A b x0 j)),
          bicgstabHalfVec A (bicgstabIterate A b x0 j)⟫_ℝ ≠ 0)) :
    (bicgstabIterate A b x0 N).r = 0 ∧ A (bicgstabIterate A b x0 N).x = b := by
  have hrN : (bicgstabIterate A b x0 N).r = 0 := by
    by_cases hzero : ∃ j < N,
        (bicgstabIterate A b x0 j).r = 0 ∨ bicgstabHalfVec A (bicgstabIterate A b x0 j) = 0
    · rcases hzero with ⟨j, hj, hrj | hsj⟩
      · rw [← Nat.add_sub_of_le hj.le]; exact bicgstabIterate_r_eq_zero_add A b x0 hrj (N - j)
      · have hj1 : (bicgstabIterate A b x0 (j + 1)).r = 0 := by
          simp [bicgstabIterate_succ, bicgstabStep_r, bicgstabNextResidual_def, hsj]
        rw [← Nat.add_sub_of_le hj]
        exact bicgstabIterate_r_eq_zero_add A b x0 hj1 (N - (j + 1))
    · push Not at hzero
      refine (bicgstabIterate_exact_of_nilpotent_sub_id A b x0 hN fun j hj ↦ ?_).2.1
      exact ⟨((hnb j hj).1 (hzero j hj).1).1, ((hnb j hj).1 (hzero j hj).1).2,
        fun _ ↦ (hnb j hj).2 (hzero j hj).2⟩
  have hxN : A (bicgstabIterate A b x0 N).x = b := by
    have hres := bicgstabIterate_residual_eq A b x0 N; rw [hrN] at hres
    exact (sub_eq_zero.mp hres.symm).symm
  exact ⟨hrN, hxN⟩

end BiorthogonalityAndExactness

/-! ### 5. Perturbation and Coercivity Contraction Bounds -/

section ContractionBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-step non-breakdown and contraction near the identity: if
`‖A - ContinuousLinearMap.id ℝ H‖ ≤ δ` with `δ < 1`, `st.p = st.r`, `st.rTilde = st.r`, and
`st.r ≠ 0`, then `0 < (1 - δ) * ‖st.r‖ ^ 2 ≤ ⟪A st.r, st.r⟫_ℝ` and
`‖(bicgstabRestartedStep A eps0 st).r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st.r‖`. -/
theorem bicgstabRestartedStep_norm_le_of_norm_sub_id_le (A : H →L[ℝ] H) (eps0 : ℝ) {δ : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ H‖ ≤ δ) (hδ : δ < 1) {st : BiCGSTABState H}
    (hp : st.p = st.r) (hrT : st.rTilde = st.r) (hr : st.r ≠ 0) :
    (0 < (1 - δ) * ‖st.r‖ ^ 2 ∧ (1 - δ) * ‖st.r‖ ^ 2 ≤ ⟪A st.r, st.r⟫_ℝ) ∧
      ‖(bicgstabRestartedStep A eps0 st).r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st.r‖ := by
  set r := st.r; set E := A - ContinuousLinearMap.id ℝ H
  have hδ0 : 0 ≤ δ := (norm_nonneg E).trans hA
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr; have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ
  have hEr_abs : |⟪E r, r⟫_ℝ| ≤ δ * ‖r‖ ^ 2 :=
    (abs_real_inner_le_norm (E r) r).trans ((mul_le_mul_of_nonneg_right
      ((E.le_opNorm r).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg r)))
      (norm_nonneg r)).trans_eq (by ring))
  have hA_split : ∀ v : H, A v = v + E v := fun v ↦ by change A v = v + (A v - v); abel
  have hAr_eq : ⟪A r, r⟫_ℝ = ‖r‖ ^ 2 + ⟪E r, r⟫_ℝ := by
    rw [hA_split r, inner_add_left, real_inner_self_eq_norm_sq]
  have hcoerc : (1 - δ) * ‖r‖ ^ 2 ≤ ⟪A r, r⟫_ℝ := by linarith [(abs_le.mp hEr_abs).1]
  have hcoerc_pos : 0 < (1 - δ) * ‖r‖ ^ 2 := mul_pos h1δ_pos (sq_pos_of_pos hr_pos)
  have hAr_pos : 0 < ⟪A r, r⟫_ℝ := lt_of_lt_of_le hcoerc_pos hcoerc
  set α := bicgstabAlpha A st
  have hα_eq : α = ‖r‖ ^ 2 / ⟪A r, r⟫_ℝ := by
    change bicgstabAlpha A st = _; rw [bicgstabAlpha_def, hp, hrT, real_inner_self_eq_norm_sq]
  have hα_nonneg : 0 ≤ α := by rw [hα_eq]; positivity
  have hα_le : α ≤ 1 / (1 - δ) := by rw [hα_eq, div_le_div_iff₀ hAr_pos h1δ_pos]; nlinarith
  have h1α_abs : |1 - α| ≤ δ / (1 - δ) := by
    have h1α_eq : 1 - α = ⟪E r, r⟫_ℝ / ⟪A r, r⟫_ℝ := by
      have hden : ‖r‖ ^ 2 + ⟪E r, r⟫_ℝ ≠ 0 := by rw [← hAr_eq]; exact hAr_pos.ne'
      rw [hα_eq, hAr_eq]; field_simp [hden]; ring
    rw [h1α_eq, abs_div, abs_of_pos hAr_pos]
    exact (div_le_div₀ (mul_nonneg hδ0 (sq_nonneg ‖r‖)) hEr_abs hcoerc_pos hcoerc).trans_eq
      (mul_div_mul_right δ (1 - δ) (pow_ne_zero 2 hr_pos.ne'))
  set s := bicgstabHalfVec A st
  have hs_eq : s = (1 - α) • r - α • E r := by
    rw [show s = bicgstabHalfVec A st from rfl, bicgstabHalfVec_def, hp, hA_split r,
      sub_smul, one_smul, smul_add]; abel
  have hs_le : ‖s‖ ≤ (2 * δ / (1 - δ)) * ‖r‖ := by
    calc ‖s‖ = ‖(1 - α) • r - α • E r‖ := by rw [hs_eq]
      _ ≤ ‖(1 - α) • r‖ + ‖α • E r‖ := norm_sub_le _ _
      _ = |1 - α| * ‖r‖ + α * ‖E r‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nonneg]
      _ ≤ (δ / (1 - δ)) * ‖r‖ + (1 / (1 - δ)) * (δ * ‖r‖) := add_le_add
          (mul_le_mul_of_nonneg_right h1α_abs (norm_nonneg r))
          (mul_le_mul hα_le ((E.le_opNorm r).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg r)))
            (norm_nonneg _) (by positivity))
      _ = (2 * δ / (1 - δ)) * ‖r‖ := by ring
  have hnext_le_s : ‖(bicgstabRestartedStep A eps0 st).r‖ ≤ ‖s‖ := by
    rw [bicgstabRestartedStep_r, bicgstabNextResidual_def]
    exact norm_sub_bicgstabOmega_smul_le_self A s
  have hratio_le : 2 * δ / (1 - δ) ≤ 4 * δ / (1 - δ ^ 2) := by
    rw [div_le_div_iff₀ h1δ_pos (by nlinarith : 0 < 1 - δ ^ 2)]
    linarith [show 0 ≤ 2 * δ * (1 - δ) ^ 2 by positivity]
  exact ⟨⟨hcoerc_pos, hcoerc⟩, hnext_le_s.trans (hs_le.trans
    (mul_le_mul_of_nonneg_right hratio_le (norm_nonneg r)))⟩

/-- Coercive stabilization contraction: if `0 < c`, `∀ v : H, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ`, and
`‖A‖ ≤ M` with `0 < M`, then for every `s ≠ 0`, `A s ≠ 0` and
`‖s - bicgstabOmega A s • A s‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖s‖ ^ 2`. -/
theorem norm_bicgstabNextResidual_le_of_coercive (A : H →L[ℝ] H) {c M : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : H, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hM_norm : ‖A‖ ≤ M) (hM : 0 < M)
    {s : H} (hs : s ≠ 0) :
    A s ≠ 0 ∧ ‖s - bicgstabOmega A s • A s‖ ^ 2 ≤ (1 - c ^ 2 / M ^ 2) * ‖s‖ ^ 2 := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs; have hAss_ge : c * ‖s‖ ^ 2 ≤ ⟪A s, s⟫_ℝ := hcoerc s
  have hAss_pos : 0 < ⟪A s, s⟫_ℝ := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hs_pos)) hAss_ge
  have hAs_ne : A s ≠ 0 := fun h0 ↦ hAss_pos.ne' (by simp [h0])
  have hAs_pos : 0 < ‖A s‖ := norm_pos_iff.mpr hAs_ne
  have hAs_sq_le : ‖A s‖ ^ 2 ≤ M ^ 2 * ‖s‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm s).trans
      (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg s))) 2).trans_eq (by ring)
  have hAss_sq_ge : c ^ 2 * ‖s‖ ^ 4 ≤ ⟪A s, s⟫_ℝ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hAss_ge 2).trans_eq' (by ring)
  have hdrop : (c ^ 2 / M ^ 2) * ‖s‖ ^ 2 ≤ bicgstabOmega A s ^ 2 * ‖A s‖ ^ 2 := by
    have hω_sq : bicgstabOmega A s ^ 2 * ‖A s‖ ^ 2 = ⟪A s, s⟫_ℝ ^ 2 / ‖A s‖ ^ 2 := by
      rw [bicgstabOmega_def, real_inner_self_eq_norm_sq]; field_simp [hAs_pos.ne']
    rw [hω_sq]
    have hdiv : (c ^ 2 * ‖s‖ ^ 4) / (M ^ 2 * ‖s‖ ^ 2) ≤ ⟪A s, s⟫_ℝ ^ 2 / ‖A s‖ ^ 2 :=
      div_le_div₀ (by positivity) hAss_sq_ge (sq_pos_of_pos hAs_pos) hAs_sq_le
    rwa [show (c ^ 2 * ‖s‖ ^ 4) / (M ^ 2 * ‖s‖ ^ 2) = (c ^ 2 / M ^ 2) * ‖s‖ ^ 2 by
      field_simp [hM.ne', hs_pos.ne']] at hdiv
  have hpyth : ‖s - bicgstabOmega A s • A s‖ ^ 2 =
      ‖s‖ ^ 2 - bicgstabOmega A s ^ 2 * ‖A s‖ ^ 2 := by
    have h0 := norm_sub_smul_sq_eq_bicgstabOmega A hAs_ne 0
    simp only [zero_smul, sub_zero] at h0; linarith
  refine ⟨hAs_ne, ?_⟩; rw [hpyth]; linarith

end ContractionBounds

/-! ### 6. Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Witnesses -/

section L2Witnesses

private def l2RightShiftFun (f : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | n + 1 => f n

private lemma memℓp_l2RightShiftFun (f : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (l2RightShiftFun f) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]; exact (summable_nat_add_iff 1).mp ((lp.memℓp f).summable hp)

private lemma norm_l2RightShiftFun_eq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨l2RightShiftFun f, memℓp_l2RightShiftFun f⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ = ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_; dsimp only
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
  have hsum : Summable (fun n : ℕ ↦ ‖l2RightShiftFun f n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_l2RightShiftFun f).summable hp
  change ∑' n : ℕ, ‖l2RightShiftFun f n‖ ^ (2 : ℝ≥0∞).toReal =
    ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ≥0∞).toReal
  rw [hsum.tsum_eq_zero_add]; simp [l2RightShiftFun]

/-- Isometric right shift operator $R$ on the infinite-dimensional real Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$, sending $(u_0, u_1, \dots)$ to $(0, u_0, u_1, \dots)$. -/
noncomputable def l2RightShift : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨l2RightShiftFun f, memℓp_l2RightShiftFun f⟩
      map_add' := fun f g ↦ by
        ext n; change l2RightShiftFun (fun k ↦ f k + g k) n =
          l2RightShiftFun f n + l2RightShiftFun g n; cases n <;> simp [l2RightShiftFun]
      map_smul' := fun c f ↦ by
        ext n; change l2RightShiftFun (fun k ↦ c * f k) n = c * l2RightShiftFun f n
        cases n <;> simp [l2RightShiftFun] }
    1 (fun f ↦ by rw [one_mul]; exact (norm_l2RightShiftFun_eq f).le)

private lemma l2RightShift_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (l2RightShift f) n = l2RightShiftFun f n := by
  rw [l2RightShift, LinearMap.mkContinuous_apply]; rfl

@[simp, grind =] theorem l2RightShift_single (k : ℕ) (c : ℝ) :
    l2RightShift (lp.single 2 k c : lp (fun _ : ℕ ↦ ℝ) 2) = lp.single 2 (k + 1) c := by
  ext n; rw [l2RightShift_apply]
  cases n <;> simp [l2RightShiftFun, lp.single_apply, Pi.single_apply]

theorem l2RightShift_isometry (f : lp (fun _ : ℕ ↦ ℝ) 2) : ‖l2RightShift f‖ = ‖f‖ := by
  rw [l2RightShift, LinearMap.mkContinuous_apply]; exact norm_l2RightShiftFun_eq f

private lemma l2_inner_single (i j : ℕ) :
    ⟪(lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = if i = j then 1 else 0 := by
  rw [lp.inner_single_left]; simp [lp.single_apply, Pi.single_apply]

private lemma l2_inner_single_self (i : ℕ) :
    ⟪(lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = 1 := by rw [l2_inner_single]; simp

private lemma l2_inner_single_ne {i j : ℕ} (hij : i ≠ j) :
    ⟪(lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = 0 := by rw [l2_inner_single]; simp [hij]

/-- The Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2Nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin; set d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let e : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℝ)
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪(lp.single 2 (i : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (lp.single 2 (j : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = if i = j then 1 else 0
    rw [l2_inner_single]; split_ifs with h1 h2 h2 <;> [rfl; exact absurd (Fin.ext h1) h2;
      exact absurd (congr_arg Fin.val h2) h1; rfl]
  have hcard := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

private def l2TailProjFun (f : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | n + 1 => f (n + 1)

private lemma memℓp_l2TailProjFun (f : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (l2TailProjFun f) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr ((lp.memℓp f).summable hp))

/-- Coordinate-`0` annihilating projection on `lp (fun _ : ℕ ↦ ℝ) 2`, mapping
`(u_0, u_1, u_2, ...)` to `(0, u_1, u_2, ...)`. -/
noncomputable def l2TailProj : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨l2TailProjFun f, memℓp_l2TailProjFun f⟩
      map_add' := fun f g ↦ by
        ext n; change l2TailProjFun (fun k ↦ f k + g k) n = l2TailProjFun f n + l2TailProjFun g n
        cases n <;> simp [l2TailProjFun]
      map_smul' := fun c f ↦ by
        ext n; change l2TailProjFun (fun k ↦ c * f k) n = c * l2TailProjFun f n
        cases n <;> simp [l2TailProjFun] }
    1 (fun f ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num) fun n ↦ ?_
      change ‖l2TailProjFun f n‖ ≤ ‖f n‖; cases n <;> simp [l2TailProjFun])

private lemma l2TailProj_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (l2TailProj f) n = l2TailProjFun f n := by rw [l2TailProj, LinearMap.mkContinuous_apply]; rfl

private lemma l2ShiftOp_apply (δ : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + δ • l2RightShift) x =
      x + δ • l2RightShift x := rfl

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: for any `δ ∈ (0, 1/5]`,
the non-symmetric weighted-shift perturbation `A = I + δ • l2RightShift` satisfies `‖A - I‖ ≤ δ`,
guarantees first-step non-breakdown `0 < (1 - δ) * ‖r_0‖ ^ 2 ≤ ⟪A r_0, r_0⟫_ℝ`, contracts the
residual norm strictly below `(4 * δ / (1 - δ ^ 2)) * ‖r_0‖ < ‖r_0‖`, and triggers a shadow
restart (`⟪r_1, r_0⟫_ℝ = 0` with `r_1 ≠ 0`) when `0 ≤ eps0`. -/
theorem exists_bicgstab_l2_contraction_witness {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 5)
    {eps0 : ℝ} (heps : 0 ≤ eps0) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + δ • l2RightShift
    let b : H := lp.single 2 0 (1 : ℝ)
    let st0 : BiCGSTABState H := bicgstabInit A b 0
    let st1 : BiCGSTABState H := bicgstabRestartedStep A eps0 st0
    ¬ FiniteDimensional ℝ H ∧
      ⟪A (lp.single 2 0 1), lp.single 2 1 1⟫_ℝ ≠ ⟪lp.single 2 0 1, A (lp.single 2 1 1)⟫_ℝ ∧
      ‖A - ContinuousLinearMap.id ℝ H‖ ≤ δ ∧
      (0 < (1 - δ) * ‖st0.r‖ ^ 2 ∧ (1 - δ) * ‖st0.r‖ ^ 2 ≤ ⟪A st0.r, st0.r⟫_ℝ) ∧
      ‖st1.r‖ ≤ (4 * δ / (1 - δ ^ 2)) * ‖st0.r‖ ∧
      ‖st1.r‖ < ‖st0.r‖ ∧
      (st1.r ≠ 0 ∧ st1.rTilde = st1.r ∧ st1.p = st1.r) := by
  intro H A b st0 st1; have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hnorm_sub : ‖A - ContinuousLinearMap.id ℝ H‖ ≤ δ := by
    rw [show A - ContinuousLinearMap.id ℝ H = δ • l2RightShift by simp [A], norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun f ↦ by rw [one_mul, l2RightShift_isometry]) hδ_pos.le).trans_eq (mul_one δ)
  have hr0_eq : st0.r = lp.single 2 0 (1 : ℝ) := by simp [st0, b]
  have hr0_norm : ‖st0.r‖ = 1 := by rw [hr0_eq, lp.norm_single (by norm_num), norm_one]
  have hr0_ne : st0.r ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hr0_norm; exact zero_ne_one hr0_norm
  obtain ⟨hcoerc, hcontr⟩ := bicgstabRestartedStep_norm_le_of_norm_sub_id_le A eps0 hnorm_sub
    hδ_lt rfl rfl hr0_ne
  have hstrict : ‖st1.r‖ < ‖st0.r‖ := by
    have h4δ_lt : 4 * δ / (1 - δ ^ 2) < 1 := by rw [div_lt_one (by nlinarith)]; nlinarith
    exact hcontr.trans_lt ((mul_lt_mul_of_pos_right h4δ_lt
      (by rw [hr0_norm]; exact zero_lt_one)).trans_eq (one_mul _))
  let e0 : H := lp.single 2 0 (1 : ℝ); let e1 : H := lp.single 2 1 (1 : ℝ)
  let e2 : H := lp.single 2 2 (1 : ℝ)
  have hAe0 : A e0 = e0 + δ • e1 := by
    rw [show A e0 = e0 + δ • l2RightShift e0 from rfl, l2RightShift_single]
  have hAe1 : A e1 = e1 + δ • e2 := by
    rw [show A e1 = e1 + δ • l2RightShift e1 from rfl, l2RightShift_single]
  have hnotsym : ⟪A e0, e1⟫_ℝ ≠ ⟪e0, A e1⟫_ℝ := by
    have h1 : ⟪A e0, e1⟫_ℝ = δ := by
      rw [hAe0, inner_add_left, real_inner_smul_left, l2_inner_single_ne (by decide),
        l2_inner_single_self]; ring
    have h2 : ⟪e0, A e1⟫_ℝ = 0 := by
      rw [hAe1, inner_add_right, real_inner_smul_right, l2_inner_single_ne (by decide),
        l2_inner_single_ne (by decide)]; ring
    rw [h1, h2]; exact hδ_pos.ne'
  have hinner_Ae0 : ⟪A b, b⟫_ℝ = 1 := by
    rw [show b = e0 from rfl, hAe0, inner_add_left, real_inner_smul_left, l2_inner_single_self,
      l2_inner_single_ne (by decide)]; ring
  have hα : bicgstabAlpha A st0 = 1 := by
    rw [bicgstabAlpha_def, bicgstabInit_r, bicgstabInit_p, bicgstabInit_rTilde, map_zero, sub_zero,
      hinner_Ae0, div_one, show b = e0 from rfl, l2_inner_single_self]
  have hs : bicgstabHalfVec A st0 = (-δ) • e1 := by
    rw [bicgstabHalfVec_def, bicgstabInit_r, bicgstabInit_p, map_zero, sub_zero, hα, one_smul,
      show b = e0 from rfl, hAe0, neg_smul]; abel
  have hAs : A (bicgstabHalfVec A st0) = (-δ) • e1 + (-δ ^ 2) • e2 := by
    rw [hs, map_smul, hAe1, smul_add, smul_smul, show (-δ) * δ = -δ ^ 2 by ring]
  have hinner_r1_r0 : ⟪st1.r, st0.rTilde⟫_ℝ = 0 := by
    rw [bicgstabRestartedStep_r, bicgstabNextResidual_def, hAs, hs, bicgstabInit_rTilde,
      map_zero, sub_zero, show b = e0 from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      l2_inner_single_ne (by decide), l2_inner_single_ne (by decide)]; ring
  have hr1_ne : st1.r ≠ 0 := by
    rw [bicgstabRestartedStep_r, bicgstabNextResidual_def]
    set ω := bicgstabOmega A (bicgstabHalfVec A st0)
    have hω_eq : ω = 1 / (1 + δ ^ 2) := by
      have hnum : ⟪A (bicgstabHalfVec A st0), bicgstabHalfVec A st0⟫_ℝ = δ ^ 2 := by
        rw [hAs, hs, inner_add_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, l2_inner_single_self,
          l2_inner_single_ne (by decide)]; ring
      have hden : ⟪A (bicgstabHalfVec A st0), A (bicgstabHalfVec A st0)⟫_ℝ =
          δ ^ 2 * (1 + δ ^ 2) := by
        rw [hAs, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          l2_inner_single_self, l2_inner_single_ne (by decide), l2_inner_single_ne (by decide),
          l2_inner_single_self]; ring
      rw [show ω = ⟪A (bicgstabHalfVec A st0), bicgstabHalfVec A st0⟫_ℝ /
        ⟪A (bicgstabHalfVec A st0), A (bicgstabHalfVec A st0)⟫_ℝ from rfl, hnum, hden]
      field_simp [pow_ne_zero 2 hδ_pos.ne']
    rw [hAs, hs, hω_eq]; intro h0
    have hcoord2 := congr_arg (fun f : H ↦ ⟪f, e2⟫_ℝ) h0
    simp only [inner_zero_left, inner_sub_left, inner_add_left, real_inner_smul_left] at hcoord2
    rw [l2_inner_single_ne (by decide), l2_inner_single_self] at hcoord2
    ring_nf at hcoord2
    have hpos : 0 < δ ^ 2 * (1 + δ ^ 2)⁻¹ := by positivity
    linarith
  have hrst_branch : st1.rTilde = st1.r ∧ st1.p = st1.r := by
    have hcond : |⟪bicgstabNextResidual A st0, st0.rTilde⟫_ℝ| ≤ eps0 := by
      have hnr : ⟪bicgstabNextResidual A st0, st0.rTilde⟫_ℝ = 0 := by simpa [st1] using hinner_r1_r0
      simpa [hnr] using heps
    simp only [st1, bicgstabRestartedStep_def]
    split_ifs with h <;> [exact ⟨rfl, rfl⟩; exact absurd hcond h]
  exact ⟨not_finiteDimensional_l2Nat, hnotsym, hnorm_sub, hcoerc, hcontr, hstrict,
    hr1_ne, hrst_branch⟩

/-- Boundary sharpness witness at `δ = 1` on `lp (fun _ : ℕ ↦ ℝ) 2`: the tail projection
`l2TailProj` satisfies `‖l2TailProj - ContinuousLinearMap.id ℝ H‖ ≤ 1`, yet starting from
`b = lp.single 2 0 1` and `x0 = 0`, the denominator `⟪l2TailProj r_0, r_0⟫_ℝ` vanishes and the
residual norm fails to contract (`‖r_1‖ = ‖r_0‖ = 1`). -/
theorem exists_bicgstab_l2_sharpness_witness (eps0 : ℝ) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : H →L[ℝ] H := l2TailProj
    let b : H := lp.single 2 0 (1 : ℝ)
    let st0 : BiCGSTABState H := bicgstabInit A b 0
    let st1 : BiCGSTABState H := bicgstabRestartedStep A eps0 st0
    ‖A - ContinuousLinearMap.id ℝ H‖ ≤ 1 ∧ st0.r ≠ 0 ∧
      ⟪A st0.r, st0.r⟫_ℝ = 0 ∧ ‖st1.r‖ = ‖st0.r‖ := by
  intro H A b st0 st1
  have hnorm_sub : ‖A - ContinuousLinearMap.id ℝ H‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]; refine lp.norm_mono (by norm_num) fun n ↦ ?_
    dsimp only [H, A]; rw [sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sub, Pi.sub_apply,
      l2TailProj_apply]; cases n <;> simp [l2TailProjFun]
  have hr0_eq : st0.r = lp.single 2 0 (1 : ℝ) := by simp [st0, b]
  have hr0_ne : st0.r ≠ 0 := fun h0 ↦ by
    have hn : ‖st0.r‖ = 1 := by rw [hr0_eq, lp.norm_single (by norm_num), norm_one]
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hAe0 : A (lp.single 2 0 (1 : ℝ)) = 0 := by
    ext n; dsimp only [H, A]; rw [l2TailProj_apply, FunLike.coe_zero, Pi.zero_apply]
    cases n <;> simp [l2TailProjFun, lp.single_apply]
  have hinner0 : ⟪A st0.r, st0.r⟫_ℝ = 0 := by rw [hr0_eq, hAe0, inner_zero_left]
  have hr1_eq : st1.r = st0.r := by
    have hα : bicgstabAlpha A st0 = 0 := by
      rw [bicgstabAlpha_def, bicgstabInit_p, bicgstabInit_rTilde, map_zero, sub_zero,
        show ⟪A b, b⟫_ℝ = 0 from by simpa [hr0_eq, b] using hinner0, div_zero]
    dsimp only [st1]; rw [bicgstabRestartedStep_r, bicgstabNextResidual_def,
      show bicgstabHalfVec A st0 = st0.r by simp [bicgstabHalfVec_def, hα],
      show A st0.r = 0 by rw [hr0_eq, hAe0], smul_zero, sub_zero]
  exact ⟨hnorm_sub, hr0_ne, hinner0, congr_arg norm hr1_eq⟩

end L2Witnesses

end NumericalAnalysis
