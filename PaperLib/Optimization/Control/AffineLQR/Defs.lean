/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Time-Varying Affine-Quadratic LQR: Trajectories, Costs, and Backward Riccati Pass

Definitions, structural identities, and symmetry preservation for finite-horizon discrete-time
time-varying affine-quadratic regulation (affine LQR) on canonical `Matrix` carriers over
$\mathbb{R}$, handling arbitrary finite index types `n` and `m` (including empty index types):

1. **Time-varying discrete-time linear trajectories (`PaperLib.Matrix.timeVaryingTrajectory`)**:
   defined via `PaperLib.Dynamics.stateRollout` for $x_{t+1} = A_t x_t + B_t u_t$, with strict
   causality, joint additivity and homogeneity, and recovery of `Matrix.controlTrajectory`.
2. **Affine-quadratic cost functionals**: stage cost `PaperLib.Matrix.affineQuadStageCost` with
   symmetric state/control Hessians $(Q, R)$, cross-coupling $M$, and linear terms $(q, r)$;
   terminal cost `PaperLib.Matrix.affineQuadTerminalCost`; and finite-horizon cost
   `PaperLib.Matrix.affineLqrCost`.
3. **Backward Riccati step and pass**: Bellman expansion blocks (`PaperLib.Matrix.affineLqrQx`,
   `PaperLib.Matrix.affineLqrQu`, `PaperLib.Matrix.affineLqrQxx`, `PaperLib.Matrix.affineLqrQux`,
   `PaperLib.Matrix.affineLqrQuu`), feedforward and feedback gains
   (`PaperLib.Matrix.affineLqrFeedforward`, `PaperLib.Matrix.affineLqrFeedback`), one-step gradient
   and Hessian updates (`PaperLib.Matrix.affineRiccatiStepGrad`,
   `PaperLib.Matrix.affineRiccatiStepHess`), full backward pass from horizon `T`
   (`PaperLib.Matrix.affineRiccatiFrom`, `PaperLib.Matrix.affineRiccatiGrad`,
   `PaperLib.Matrix.affineRiccatiHess`, `PaperLib.Matrix.affineRiccatiFeedforward`,
   `PaperLib.Matrix.affineRiccatiFeedback`), symmetry preservation, and scaled closed-loop
   trajectory and control (`PaperLib.Matrix.affineLqrClosedLoopTraj`,
   `PaperLib.Matrix.affineLqrClosedLoopCtrl`).

## Main definitions

- `PaperLib.Matrix.timeVaryingTrajectory`, `PaperLib.Matrix.affineQuadStageCost`,
  `PaperLib.Matrix.affineQuadTerminalCost`, `PaperLib.Matrix.affineLqrCost`.
- `PaperLib.Matrix.affineLqrQx`, `PaperLib.Matrix.affineLqrQu`, `PaperLib.Matrix.affineLqrQxx`,
  `PaperLib.Matrix.affineLqrQux`, `PaperLib.Matrix.affineLqrQuu`,
  `PaperLib.Matrix.affineLqrFeedforward`, `PaperLib.Matrix.affineLqrFeedback`,
  `PaperLib.Matrix.affineRiccatiStepGrad`, `PaperLib.Matrix.affineRiccatiStepHess`.
- `PaperLib.Matrix.affineRiccatiFrom`, `PaperLib.Matrix.affineRiccatiHess`,
  `PaperLib.Matrix.affineRiccatiGrad`, `PaperLib.Matrix.affineRiccatiFeedforward`,
  `PaperLib.Matrix.affineRiccatiFeedback`, `PaperLib.Matrix.affineLqrClosedLoopTraj`,
  `PaperLib.Matrix.affineLqrClosedLoopCtrl`.

## Main results

- `PaperLib.Matrix.timeVaryingTrajectory_congr`, `PaperLib.Matrix.timeVaryingTrajectory_add`,
  `PaperLib.Matrix.timeVaryingTrajectory_smul`,
  `PaperLib.Matrix.timeVaryingTrajectory_const_eq_controlTrajectory`,
  `PaperLib.Matrix.affineLqrCost_zero`, `PaperLib.Matrix.affineLqrCost_succ`.
- `PaperLib.Matrix.isSymm_affineLqrQxx`, `PaperLib.Matrix.isSymm_affineLqrQuu`,
  `PaperLib.Matrix.isSymm_affineRiccatiStepHess`, `PaperLib.Matrix.isSymm_affineRiccatiHess`,
  `PaperLib.Matrix.affineRiccatiStepGrad_eq_sub_transpose_feedback`.
- `PaperLib.Matrix.timeVaryingTrajectory_affineLqrClosedLoopCtrl`,
  `PaperLib.Matrix.affineLqrClosedLoopTraj_zero_init_smul`,
  `PaperLib.Matrix.affineLqrClosedLoopCtrl_zero_init_smul`.

## References

- D. H. Jacobson, *New second-order and first-order algorithms for determining optimal control:
  A differential dynamic programming approach*, Journal of Optimization Theory and Applications
  **2** (1968), no. 6, 411–440, DOI: `10.1007/bf00925746`.
- D. M. Murray, S. J. Yakowitz, *Differential dynamic programming and Newton's method for discrete
  optimal control problems*, Journal of Optimization Theory and Applications **43** (1984), no. 3,
  395–414, DOI: `10.1007/bf00934463`.
- L.-Z. Liao, C. A. Shoemaker, *Convergence in unconstrained discrete-time differential dynamic
  programming*, IEEE Transactions on Automatic Control **36** (1991), no. 6, 692–706,
  DOI: `10.1109/9.86943`.
- V. Sima, *Algorithms for Linear-Quadratic Optimization*, Chapman and Hall/CRC, 2021,
  DOI: `10.1201/9781003067450`.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
* Abhijeet, Suman Chakravorty, *A Sequential Quadratic Programming Perspective on Optimal
  Control*, arXiv:2510.03475 (2025) (source licensed under CC0 1.0).
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Private matrix symmetry and transpose helpers -/

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

end PrivateHelpers

/-! ### Time-varying discrete-time linear trajectories -/

section TimeVaryingTrajectory
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Time-varying discrete-time linear state trajectory $x(t)$ starting at $x_0 \in \mathbb{R}^n$
under state matrices $A : \mathbb{N} \to M_n(\mathbb{R})$, input matrices
$B : \mathbb{N} \to M_{n \times m}(\mathbb{R})$, and control sequence $u : \mathbb{N} \to
\mathbb{R}^m$, defined via `PaperLib.Dynamics.stateRollout` by $x(0) = x_0$ and
$x(t + 1) = A_t x_t + B_t u_t$. -/
def timeVaryingTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) : ℕ → n → ℝ :=
  PaperLib.Dynamics.stateRollout (fun t x v ↦ A t *ᵥ x + B t *ᵥ v) x₀ u

/-- Definitional characterization of `PaperLib.Matrix.timeVaryingTrajectory` via
`PaperLib.Dynamics.stateRollout`. -/
theorem timeVaryingTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    timeVaryingTrajectory A B x₀ u =
      PaperLib.Dynamics.stateRollout (fun t x v ↦ A t *ᵥ x + B t *ᵥ v) x₀ u := by rfl

/-- At time step `0`, `PaperLib.Matrix.timeVaryingTrajectory A B x₀ u 0` equals `x₀`. -/
@[simp, grind =]
lemma timeVaryingTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) : timeVaryingTrajectory A B x₀ u 0 = x₀ := by rfl

/-- One-step state transition equation for `PaperLib.Matrix.timeVaryingTrajectory`:
$x_{t+1} = A_t x_t + B_t u_t$. -/
@[simp, grind =]
lemma timeVaryingTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (t : ℕ) :
    timeVaryingTrajectory A B x₀ u (t + 1) =
      A t *ᵥ timeVaryingTrajectory A B x₀ u t + B t *ᵥ u t := by rfl

/-- **Strict causality** of `PaperLib.Matrix.timeVaryingTrajectory`: the state at time `t` depends
only on
`A s`, `B s`, and `u s` at strictly earlier times `s < t`. -/
theorem timeVaryingTrajectory_congr {A₁ A₂ : ℕ → Matrix n n ℝ} {B₁ B₂ : ℕ → Matrix n m ℝ}
    {x₀ : n → ℝ} {u₁ u₂ : ℕ → m → ℝ} {t : ℕ}
    (hA : ∀ s < t, A₁ s = A₂ s) (hB : ∀ s < t, B₁ s = B₂ s) (hu : ∀ s < t, u₁ s = u₂ s) :
    timeVaryingTrajectory A₁ B₁ x₀ u₁ t = timeVaryingTrajectory A₂ B₂ x₀ u₂ t :=
  PaperLib.Dynamics.stateRollout_congr
    (fun s hs ↦ by funext x v; rw [hA s hs, hB s hs]) hu

/-- Joint additivity of `PaperLib.Matrix.timeVaryingTrajectory` in initial state and control
sequence. -/
theorem timeVaryingTrajectory_add (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x₀ y₀ : n → ℝ) (u v : ℕ → m → ℝ) (t : ℕ) :
    timeVaryingTrajectory A B (x₀ + y₀) (u + v) t =
      timeVaryingTrajectory A B x₀ u t + timeVaryingTrajectory A B y₀ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [timeVaryingTrajectory_succ, ih, Pi.add_apply, mulVec_add]
    abel

/-- Joint scalar homogeneity of `PaperLib.Matrix.timeVaryingTrajectory` in initial state and control
sequence. -/
theorem timeVaryingTrajectory_smul (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (c : ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    timeVaryingTrajectory A B (c • x₀) (c • u) t = c • timeVaryingTrajectory A B x₀ u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [timeVaryingTrajectory_succ, ih, Pi.smul_apply, mulVec_smul, smul_add]

/-- Specializing `PaperLib.Matrix.timeVaryingTrajectory` to constant matrices `(fun _ ↦ A)` and
`(fun _ ↦ B)` recovers `Matrix.controlTrajectory`. -/
theorem timeVaryingTrajectory_const_eq_controlTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    timeVaryingTrajectory (fun _ ↦ A) (fun _ ↦ B) x₀ u = controlTrajectory A B x₀ u :=
  PaperLib.Dynamics.stateRollout_linear_eq_controlTrajectory A B x₀ u

end TimeVaryingTrajectory

/-! ### Affine-quadratic stage, terminal, and finite-horizon cost functionals -/

section CostFunctionals
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Affine-quadratic stage cost
$q \cdot x + r \cdot u + \frac{1}{2} x \cdot (Q x) + u \cdot (M x) + \frac{1}{2} u \cdot (R u)$.
-/
noncomputable def affineQuadStageCost (Q : Matrix n n ℝ) (M : Matrix m n ℝ) (R : Matrix m m ℝ)
    (q : n → ℝ) (r : m → ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  q ⬝ᵥ x + r ⬝ᵥ u + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + u ⬝ᵥ (M *ᵥ x) +
    (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u))

/-- Definitional formula for `PaperLib.Matrix.affineQuadStageCost`. -/
theorem affineQuadStageCost_def (Q : Matrix n n ℝ) (M : Matrix m n ℝ) (R : Matrix m m ℝ)
    (q : n → ℝ) (r : m → ℝ) (x : n → ℝ) (u : m → ℝ) :
    affineQuadStageCost Q M R q r x u =
      q ⬝ᵥ x + r ⬝ᵥ u + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + u ⬝ᵥ (M *ᵥ x) +
        (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u)) := by rfl

/-- At `(0, 0)`, `PaperLib.Matrix.affineQuadStageCost` vanishes. -/
@[simp, grind =]
lemma affineQuadStageCost_zero_zero (Q : Matrix n n ℝ) (M : Matrix m n ℝ) (R : Matrix m m ℝ)
    (q : n → ℝ) (r : m → ℝ) : affineQuadStageCost Q M R q r 0 0 = 0 := by
  simp [affineQuadStageCost]

/-- Homogeneous quadratic scaling of `PaperLib.Matrix.affineQuadStageCost` when `q = 0` and
`r = 0`. -/
theorem affineQuadStageCost_smul_zero_lin (Q : Matrix n n ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (c : ℝ) (x : n → ℝ) (u : m → ℝ) :
    affineQuadStageCost Q M R 0 0 (c • x) (c • u) =
      c ^ 2 * affineQuadStageCost Q M R 0 0 x u := by
  simp only [affineQuadStageCost_def, zero_dotProduct, zero_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Affine-quadratic terminal cost $q_T \cdot x + \frac{1}{2} x \cdot (Q_T x)$. -/
noncomputable def affineQuadTerminalCost (QT : Matrix n n ℝ) (qT : n → ℝ) (x : n → ℝ) : ℝ :=
  qT ⬝ᵥ x + (1 / 2 : ℝ) * (x ⬝ᵥ (QT *ᵥ x))

/-- Definitional formula for `PaperLib.Matrix.affineQuadTerminalCost`. -/
theorem affineQuadTerminalCost_def (QT : Matrix n n ℝ) (qT : n → ℝ) (x : n → ℝ) :
    affineQuadTerminalCost QT qT x = qT ⬝ᵥ x + (1 / 2 : ℝ) * (x ⬝ᵥ (QT *ᵥ x)) := by rfl

/-- At `0`, `PaperLib.Matrix.affineQuadTerminalCost` vanishes. -/
@[simp, grind =]
lemma affineQuadTerminalCost_zero (QT : Matrix n n ℝ) (qT : n → ℝ) :
    affineQuadTerminalCost QT qT 0 = 0 := by
  simp [affineQuadTerminalCost]

/-- Homogeneous quadratic scaling of `PaperLib.Matrix.affineQuadTerminalCost` when `qT = 0`. -/
theorem affineQuadTerminalCost_smul_zero_lin (QT : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    affineQuadTerminalCost QT 0 (c • x) = c ^ 2 * affineQuadTerminalCost QT 0 x := by
  simp only [affineQuadTerminalCost_def, zero_dotProduct, zero_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Finite-horizon time-varying affine LQR cost over `t ∈ Finset.range T` plus terminal cost at
step `T`. -/
noncomputable def affineLqrCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T,
      affineQuadStageCost (Q t) (M t) (R t) (q t) (r t)
        (timeVaryingTrajectory A B x₀ u t) (u t)) +
    affineQuadTerminalCost QT qT (timeVaryingTrajectory A B x₀ u T)

/-- Definitional sum formula for `PaperLib.Matrix.affineLqrCost`. -/
theorem affineLqrCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT T x₀ u =
      (∑ t ∈ Finset.range T,
          affineQuadStageCost (Q t) (M t) (R t) (q t) (r t)
            (timeVaryingTrajectory A B x₀ u t) (u t)) +
        affineQuadTerminalCost QT qT (timeVaryingTrajectory A B x₀ u T) := by rfl

/-- At horizon `0`, `PaperLib.Matrix.affineLqrCost` reduces to the terminal cost at `x₀`. -/
@[simp, grind =]
lemma affineLqrCost_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT 0 x₀ u = affineQuadTerminalCost QT qT x₀ := by
  simp [affineLqrCost]

/-- One-step horizon extension formula for `PaperLib.Matrix.affineLqrCost` at `T + 1`. -/
theorem affineLqrCost_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT (T + 1) x₀ u =
      (∑ t ∈ Finset.range T,
          affineQuadStageCost (Q t) (M t) (R t) (q t) (r t)
            (timeVaryingTrajectory A B x₀ u t) (u t)) +
        (affineQuadStageCost (Q T) (M T) (R T) (q T) (r T)
            (timeVaryingTrajectory A B x₀ u T) (u T) +
          affineQuadTerminalCost QT qT (timeVaryingTrajectory A B x₀ u (T + 1))) := by
  rw [affineLqrCost_def, Finset.sum_range_succ, add_assoc]

end CostFunctionals

/-! ### Backward Riccati step blocks, gains, and symmetry preservation -/

section RiccatiBlocks
variable {n m : Type*} [Fintype n]

/-- One-step Bellman state gradient block $Q_x = q + A^\top v'$. -/
def affineLqrQx (A : Matrix n n ℝ) (q v' : n → ℝ) : n → ℝ :=
  q + Aᵀ *ᵥ v'

/-- Definitional formula for `PaperLib.Matrix.affineLqrQx`. -/
theorem affineLqrQx_def (A : Matrix n n ℝ) (q v' : n → ℝ) :
    affineLqrQx A q v' = q + Aᵀ *ᵥ v' := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.affineLqrQx`. -/
@[simp, grind =]
lemma affineLqrQx_apply (A : Matrix n n ℝ) (q v' : n → ℝ) (i : n) :
    affineLqrQx A q v' i = (q + Aᵀ *ᵥ v') i := by rfl

/-- One-step Bellman control gradient block $Q_u = r + B^\top v'$. -/
def affineLqrQu (B : Matrix n m ℝ) (r : m → ℝ) (v' : n → ℝ) : m → ℝ :=
  r + Bᵀ *ᵥ v'

/-- Definitional formula for `PaperLib.Matrix.affineLqrQu`. -/
theorem affineLqrQu_def (B : Matrix n m ℝ) (r : m → ℝ) (v' : n → ℝ) :
    affineLqrQu B r v' = r + Bᵀ *ᵥ v' := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.affineLqrQu`. -/
@[simp, grind =]
lemma affineLqrQu_apply (B : Matrix n m ℝ) (r : m → ℝ) (v' : n → ℝ) (i : m) :
    affineLqrQu B r v' i = (r + Bᵀ *ᵥ v') i := by rfl

/-- One-step Bellman state Hessian block $Q_{xx} = Q + A^\top V' A$. -/
def affineLqrQxx (A : Matrix n n ℝ) (Q V' : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * V' * A

/-- Definitional formula for `PaperLib.Matrix.affineLqrQxx`. -/
theorem affineLqrQxx_def (A : Matrix n n ℝ) (Q V' : Matrix n n ℝ) :
    affineLqrQxx A Q V' = Q + Aᵀ * V' * A := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineLqrQxx`. -/
@[simp, grind =]
lemma affineLqrQxx_apply (A : Matrix n n ℝ) (Q V' : Matrix n n ℝ) (i j : n) :
    affineLqrQxx A Q V' i j = (Q + Aᵀ * V' * A) i j := by rfl

/-- Symmetry of `PaperLib.Matrix.affineLqrQxx` when `Q` and `V'` are symmetric. -/
theorem isSymm_affineLqrQxx (A : Matrix n n ℝ) {Q V' : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hV' : V'.IsSymm) : (affineLqrQxx A Q V').IsSymm :=
  hQ.add (isSymm_transpose_mul_mul A hV')

/-- One-step Bellman cross Hessian block $Q_{ux} = M + B^\top V' A$. -/
def affineLqrQux (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (V' : Matrix n n ℝ) : Matrix m n ℝ :=
  M + Bᵀ * V' * A

/-- Definitional formula for `PaperLib.Matrix.affineLqrQux`. -/
theorem affineLqrQux_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (V' : Matrix n n ℝ) : affineLqrQux A B M V' = M + Bᵀ * V' * A := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineLqrQux`. -/
@[simp, grind =]
lemma affineLqrQux_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (V' : Matrix n n ℝ) (i : m) (j : n) :
    affineLqrQux A B M V' i j = (M + Bᵀ * V' * A) i j := by rfl

/-- One-step Bellman control Hessian block $Q_{uu} = R + B^\top V' B$. -/
def affineLqrQuu (B : Matrix n m ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) : Matrix m m ℝ :=
  R + Bᵀ * V' * B

/-- Definitional formula for `PaperLib.Matrix.affineLqrQuu`. -/
theorem affineLqrQuu_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    affineLqrQuu B R V' = R + Bᵀ * V' * B := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineLqrQuu`. -/
@[simp, grind =]
lemma affineLqrQuu_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) (i j : m) :
    affineLqrQuu B R V' i j = (R + Bᵀ * V' * B) i j := by rfl

/-- Symmetry of `PaperLib.Matrix.affineLqrQuu` when `R` and `V'` are symmetric. -/
theorem isSymm_affineLqrQuu (B : Matrix n m ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hR : R.IsSymm) (hV' : V'.IsSymm) : (affineLqrQuu B R V').IsSymm :=
  hR.add (isSymm_transpose_mul_mul B hV')

end RiccatiBlocks

section RiccatiStep
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- One-step affine LQR feedforward term $k = Q_{uu}^{-1} Q_u$. -/
noncomputable def affineLqrFeedforward (B : Matrix n m ℝ) (R : Matrix m m ℝ) (r : m → ℝ)
    (V' : Matrix n n ℝ) (v' : n → ℝ) : m → ℝ :=
  (affineLqrQuu B R V')⁻¹ *ᵥ affineLqrQu B r v'

/-- Definitional formula for `PaperLib.Matrix.affineLqrFeedforward`. -/
theorem affineLqrFeedforward_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (r : m → ℝ)
    (V' : Matrix n n ℝ) (v' : n → ℝ) :
    affineLqrFeedforward B R r V' v' = (affineLqrQuu B R V')⁻¹ *ᵥ affineLqrQu B r v' := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.affineLqrFeedforward`. -/
@[simp, grind =]
lemma affineLqrFeedforward_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ) (r : m → ℝ)
    (V' : Matrix n n ℝ) (v' : n → ℝ) (i : m) :
    affineLqrFeedforward B R r V' v' i =
      ((affineLqrQuu B R V')⁻¹ *ᵥ affineLqrQu B r v') i := by rfl

/-- When `r = 0` and `v' = 0`, `PaperLib.Matrix.affineLqrFeedforward` vanishes. -/
@[simp, grind =]
lemma affineLqrFeedforward_zero (B : Matrix n m ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    affineLqrFeedforward B R 0 V' 0 = 0 := by
  simp [affineLqrFeedforward, affineLqrQu]

/-- When `Quu` is invertible, `Quu *ᵥ k = Qu`. -/
theorem affineLqrQuu_mulVec_affineLqrFeedforward (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    (r : m → ℝ) {V' : Matrix n n ℝ} (v' : n → ℝ)
    (hQuu : IsUnit (affineLqrQuu B R V')) :
    affineLqrQuu B R V' *ᵥ affineLqrFeedforward B R r V' v' = affineLqrQu B r v' := by
  rw [affineLqrFeedforward_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQuu), one_mulVec]

/-- One-step affine LQR feedback gain matrix $K = Q_{uu}^{-1} Q_{ux}$. -/
noncomputable def affineLqrFeedback (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (V' : Matrix n n ℝ) : Matrix m n ℝ :=
  (affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V'

/-- Definitional formula for `PaperLib.Matrix.affineLqrFeedback`. -/
theorem affineLqrFeedback_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    affineLqrFeedback A B M R V' = (affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V' := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineLqrFeedback`. -/
@[simp, grind =]
lemma affineLqrFeedback_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (V' : Matrix n n ℝ) (i : m) (j : n) :
    affineLqrFeedback A B M R V' i j =
      ((affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V') i j := by rfl

/-- When `Quu` is invertible, `Quu * K = Qux`. -/
theorem affineLqrQuu_mul_affineLqrFeedback (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m n ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hQuu : IsUnit (affineLqrQuu B R V')) :
    affineLqrQuu B R V' * affineLqrFeedback A B M R V' = affineLqrQux A B M V' := by
  rw [affineLqrFeedback_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQuu), Matrix.one_mul]

/-- When `R` and `V'` are symmetric and `Quu` is invertible, `Kᵀ * Quu = Quxᵀ`. -/
theorem transpose_affineLqrFeedback_mul_affineLqrQuu (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m n ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hR : R.IsSymm) (hV' : V'.IsSymm) (hQuu : IsUnit (affineLqrQuu B R V')) :
    (affineLqrFeedback A B M R V')ᵀ * affineLqrQuu B R V' =
      (affineLqrQux A B M V')ᵀ := by
  have htr := congrArg Matrix.transpose (affineLqrQuu_mul_affineLqrFeedback A B M hQuu)
  rwa [Matrix.transpose_mul, (isSymm_affineLqrQuu B hR hV').eq] at htr

/-- One-step backward Riccati gradient update $v = Q_x - Q_{ux}^\top k$. -/
noncomputable def affineRiccatiStepGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m n ℝ) (R : Matrix m m ℝ) (q : n → ℝ) (r : m → ℝ)
    (V' : Matrix n n ℝ) (v' : n → ℝ) : n → ℝ :=
  affineLqrQx A q v' - (affineLqrQux A B M V')ᵀ *ᵥ affineLqrFeedforward B R r V' v'

/-- Definitional formula for `PaperLib.Matrix.affineRiccatiStepGrad`. -/
theorem affineRiccatiStepGrad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (q : n → ℝ) (r : m → ℝ) (V' : Matrix n n ℝ) (v' : n → ℝ) :
    affineRiccatiStepGrad A B M R q r V' v' =
      affineLqrQx A q v' - (affineLqrQux A B M V')ᵀ *ᵥ affineLqrFeedforward B R r V' v' := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.affineRiccatiStepGrad`. -/
@[simp, grind =]
lemma affineRiccatiStepGrad_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (q : n → ℝ) (r : m → ℝ) (V' : Matrix n n ℝ) (v' : n → ℝ) (i : n) :
    affineRiccatiStepGrad A B M R q r V' v' i =
      (affineLqrQx A q v' -
        (affineLqrQux A B M V')ᵀ *ᵥ affineLqrFeedforward B R r V' v') i := by rfl

/-- When `R` and `V'` are symmetric, `affineRiccatiStepGrad` equals `Qx - Kᵀ *ᵥ Qu`. -/
theorem affineRiccatiStepGrad_eq_sub_transpose_feedback (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m n ℝ) {R : Matrix m m ℝ} (q : n → ℝ) (r : m → ℝ)
    {V' : Matrix n n ℝ} (v' : n → ℝ) (hR : R.IsSymm) (hV' : V'.IsSymm) :
    affineRiccatiStepGrad A B M R q r V' v' =
      affineLqrQx A q v' - (affineLqrFeedback A B M R V')ᵀ *ᵥ affineLqrQu B r v' := by
  rw [affineRiccatiStepGrad_def, affineLqrFeedforward_def, affineLqrFeedback_def,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, (isSymm_affineLqrQuu B hR hV').eq,
    mulVec_mulVec]

/-- When `q = 0`, `r = 0`, and `v' = 0`, `PaperLib.Matrix.affineRiccatiStepGrad` vanishes. -/
@[simp, grind =]
lemma affineRiccatiStepGrad_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    affineRiccatiStepGrad A B M R 0 0 V' 0 = 0 := by
  simp [affineRiccatiStepGrad, affineLqrQx]

/-- One-step backward Riccati Hessian update $V = Q_{xx} - Q_{ux}^\top Q_{uu}^{-1} Q_{ux}$. -/
noncomputable def affineRiccatiStepHess (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (M : Matrix m n ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    Matrix n n ℝ :=
  affineLqrQxx A Q V' -
    (affineLqrQux A B M V')ᵀ * (affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V'

/-- Definitional formula for `PaperLib.Matrix.affineRiccatiStepHess`. -/
theorem affineRiccatiStepHess_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (M : Matrix m n ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) :
    affineRiccatiStepHess A B Q M R V' =
      affineLqrQxx A Q V' -
        (affineLqrQux A B M V')ᵀ * (affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V' := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineRiccatiStepHess`. -/
@[simp, grind =]
lemma affineRiccatiStepHess_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (M : Matrix m n ℝ) (R : Matrix m m ℝ) (V' : Matrix n n ℝ) (i j : n) :
    affineRiccatiStepHess A B Q M R V' i j =
      (affineLqrQxx A Q V' -
        (affineLqrQux A B M V')ᵀ * (affineLqrQuu B R V')⁻¹ * affineLqrQux A B M V') i j := by rfl

/-- `PaperLib.Matrix.affineRiccatiStepHess` preserves symmetry whenever `Q`, `R`, and `V'` are
symmetric. -/
theorem isSymm_affineRiccatiStepHess (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} (M : Matrix m n ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hV' : V'.IsSymm) :
    (affineRiccatiStepHess A B Q M R V').IsSymm := by
  rw [affineRiccatiStepHess_def]
  exact (isSymm_affineLqrQxx A hQ hV').sub
    (isSymm_transpose_mul_mul (affineLqrQux A B M V') (isSymm_affineLqrQuu B hR hV').inv)

end RiccatiStep

/-! ### Backward Riccati pass and scaled closed-loop rollout -/

section BackwardPass
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Full backward Riccati pass from horizon `T` evaluated at time `t`, returning `(V_t, v_t)` with
`(V_T, v_T) = (QT, qT)` and `t < T` stepping backward from `t + 1`. -/
noncomputable def affineRiccatiFrom (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T t : ℕ) : Matrix n n ℝ × (n → ℝ) :=
  Nat.rec (motive := fun _ ↦ Matrix n n ℝ × (n → ℝ)) (QT, qT)
    (fun d prev ↦
      let s := T - (d + 1)
      (affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev.1,
       affineRiccatiStepGrad (A s) (B s) (M s) (R s) (q s) (r s) prev.1 prev.2))
    (T - t)

/-- Definitional `Nat.rec` formula for `PaperLib.Matrix.affineRiccatiFrom`. -/
theorem affineRiccatiFrom_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T t : ℕ) :
    affineRiccatiFrom A B Q M R q r QT qT T t =
      Nat.rec (motive := fun _ ↦ Matrix n n ℝ × (n → ℝ)) (QT, qT)
        (fun d prev ↦
          let s := T - (d + 1)
          (affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev.1,
           affineRiccatiStepGrad (A s) (B s) (M s) (R s) (q s) (r s) prev.1 prev.2))
        (T - t) := by rfl

/-- For `T ≤ t`, `PaperLib.Matrix.affineRiccatiFrom` equals the terminal pair `(QT, qT)`. -/
theorem affineRiccatiFrom_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    {T t : ℕ} (ht : T ≤ t) :
    affineRiccatiFrom A B Q M R q r QT qT T t = (QT, qT) := by
  rw [affineRiccatiFrom_def, Nat.sub_eq_zero_of_le ht]; rfl

/-- At terminal time `T`, `PaperLib.Matrix.affineRiccatiFrom` equals `(QT, qT)`. -/
@[simp, grind =]
lemma affineRiccatiFrom_T (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T : ℕ) :
    affineRiccatiFrom A B Q M R q r QT qT T T = (QT, qT) :=
  affineRiccatiFrom_of_le A B Q M R q r QT qT le_rfl

/-- One-step backward recurrence for `PaperLib.Matrix.affineRiccatiFrom` at `t < T`. -/
@[simp, grind =]
lemma affineRiccatiFrom_step_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    {T t : ℕ} (ht : t < T) :
    affineRiccatiFrom A B Q M R q r QT qT T t =
      (affineRiccatiStepHess (A t) (B t) (Q t) (M t) (R t)
          (affineRiccatiFrom A B Q M R q r QT qT T (t + 1)).1,
       affineRiccatiStepGrad (A t) (B t) (M t) (R t) (q t) (r t)
          (affineRiccatiFrom A B Q M R q r QT qT T (t + 1)).1
          (affineRiccatiFrom A B Q M R q r QT qT T (t + 1)).2) := by
  rw [affineRiccatiFrom_def, show T - t = (T - (t + 1)) + 1 by omega]
  dsimp only
  rw [show T - (T - (t + 1) + 1) = t by omega, ← affineRiccatiFrom_def]

/-- Backward Riccati value-function Hessian $V_t$ from horizon `T`. -/
noncomputable def affineRiccatiHess (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T t : ℕ) : Matrix n n ℝ :=
  Nat.rec (motive := fun _ ↦ Matrix n n ℝ) QT
    (fun d prev ↦
      let s := T - (d + 1)
      affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev)
    (T - t)

/-- Definitional `Nat.rec` formula for `PaperLib.Matrix.affineRiccatiHess`. -/
theorem affineRiccatiHess_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T t : ℕ) :
    affineRiccatiHess A B Q M R QT T t =
      Nat.rec (motive := fun _ ↦ Matrix n n ℝ) QT
        (fun d prev ↦
          let s := T - (d + 1)
          affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev)
        (T - t) := by rfl

private lemma affineRiccatiFrom_fst_aux (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T d : ℕ) :
    (Nat.rec (motive := fun _ ↦ Matrix n n ℝ × (n → ℝ)) (QT, qT)
        (fun k prev ↦
          let s := T - (k + 1)
          (affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev.1,
           affineRiccatiStepGrad (A s) (B s) (M s) (R s) (q s) (r s) prev.1 prev.2))
        d).1 =
      Nat.rec (motive := fun _ ↦ Matrix n n ℝ) QT
        (fun k prev ↦
          let s := T - (k + 1)
          affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev)
        d := by
  induction d with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]

/-- The first component of `PaperLib.Matrix.affineRiccatiFrom` equals
`PaperLib.Matrix.affineRiccatiHess`. -/
@[simp, grind =]
lemma affineRiccatiFrom_fst (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T t : ℕ) :
    (affineRiccatiFrom A B Q M R q r QT qT T t).1 =
      affineRiccatiHess A B Q M R QT T t :=
  affineRiccatiFrom_fst_aux A B Q M R q r QT qT T (T - t)

/-- For `T ≤ t`, `PaperLib.Matrix.affineRiccatiHess` equals `QT`. -/
theorem affineRiccatiHess_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) {T t : ℕ} (ht : T ≤ t) :
    affineRiccatiHess A B Q M R QT T t = QT := by
  rw [affineRiccatiHess_def, Nat.sub_eq_zero_of_le ht]; rfl

/-- At terminal time `T`, `PaperLib.Matrix.affineRiccatiHess` equals `QT`. -/
@[simp, grind =]
lemma affineRiccatiHess_T (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T : ℕ) :
    affineRiccatiHess A B Q M R QT T T = QT :=
  affineRiccatiHess_of_le A B Q M R QT le_rfl

/-- One-step backward recurrence for `PaperLib.Matrix.affineRiccatiHess` at `t < T`. -/
@[simp, grind =]
lemma affineRiccatiHess_step_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) {T t : ℕ} (ht : t < T) :
    affineRiccatiHess A B Q M R QT T t =
      affineRiccatiStepHess (A t) (B t) (Q t) (M t) (R t)
        (affineRiccatiHess A B Q M R QT T (t + 1)) := by
  rw [← affineRiccatiFrom_fst A B Q M R (fun _ ↦ 0) (fun _ ↦ 0) QT 0 T t,
    affineRiccatiFrom_step_of_lt _ _ _ _ _ _ _ _ _ ht, affineRiccatiFrom_fst]

/-- Symmetry preservation along the backward Riccati pass: every `affineRiccatiHess ... T t` is
symmetric whenever `Q s` (`s < T`), `R s` (`s < T`), and `QT` are symmetric. -/
theorem isSymm_affineRiccatiHess (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ} {QT : Matrix n n ℝ}
    (T : ℕ) (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).IsSymm) (hQT : QT.IsSymm)
    (t : ℕ) : (affineRiccatiHess A B Q M R QT T t).IsSymm := by
  have hrec : ∀ d ≤ T,
      (Nat.rec (motive := fun _ ↦ Matrix n n ℝ) QT
        (fun k prev ↦
          let s := T - (k + 1)
          affineRiccatiStepHess (A s) (B s) (Q s) (M s) (R s) prev) d).IsSymm := by
    intro d hd
    induction d with
    | zero => exact hQT
    | succ k ih =>
      have hk : T - (k + 1) < T := by omega
      exact isSymm_affineRiccatiStepHess (A _) (B _) (M _)
        (hQ _ hk) (hR _ hk) (ih (Nat.le_of_succ_le hd))
  exact hrec (T - t) (Nat.sub_le T t)

/-- Backward Riccati value-function gradient $v_t$ from horizon `T`. -/
noncomputable def affineRiccatiGrad (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T t : ℕ) : n → ℝ :=
  (affineRiccatiFrom A B Q M R q r QT qT T t).2

/-- Definitional formula for `PaperLib.Matrix.affineRiccatiGrad`. -/
theorem affineRiccatiGrad_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T t : ℕ) :
    affineRiccatiGrad A B Q M R q r QT qT T t =
      (affineRiccatiFrom A B Q M R q r QT qT T t).2 := by rfl

/-- The second component of `PaperLib.Matrix.affineRiccatiFrom` equals
`PaperLib.Matrix.affineRiccatiGrad`. -/
@[simp, grind =]
lemma affineRiccatiFrom_snd (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T t : ℕ) :
    (affineRiccatiFrom A B Q M R q r QT qT T t).2 =
      affineRiccatiGrad A B Q M R q r QT qT T t := by rfl

/-- For `T ≤ t`, `PaperLib.Matrix.affineRiccatiGrad` equals `qT`. -/
theorem affineRiccatiGrad_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    {T t : ℕ} (ht : T ≤ t) :
    affineRiccatiGrad A B Q M R q r QT qT T t = qT := by
  rw [affineRiccatiGrad_def, affineRiccatiFrom_of_le A B Q M R q r QT qT ht]

/-- At terminal time `T`, `PaperLib.Matrix.affineRiccatiGrad` equals `qT`. -/
@[simp, grind =]
lemma affineRiccatiGrad_T (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ) (T : ℕ) :
    affineRiccatiGrad A B Q M R q r QT qT T T = qT :=
  affineRiccatiGrad_of_le A B Q M R q r QT qT le_rfl

/-- One-step backward recurrence for `PaperLib.Matrix.affineRiccatiGrad` at `t < T`. -/
@[simp, grind =]
lemma affineRiccatiGrad_step_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    {T t : ℕ} (ht : t < T) :
    affineRiccatiGrad A B Q M R q r QT qT T t =
      affineRiccatiStepGrad (A t) (B t) (M t) (R t) (q t) (r t)
        (affineRiccatiHess A B Q M R QT T (t + 1))
        (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) := by
  rw [affineRiccatiGrad_def, affineRiccatiFrom_step_of_lt _ _ _ _ _ _ _ _ _ ht,
    affineRiccatiFrom_fst, affineRiccatiFrom_snd]

/-- Backward-pass feedforward vector $k_t = Q_{uu,t}^{-1} Q_{u,t}$ at step `t` for horizon `T`. -/
noncomputable def affineRiccatiFeedforward (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T t : ℕ) : m → ℝ :=
  affineLqrFeedforward (B t) (R t) (r t)
    (affineRiccatiHess A B Q M R QT T (t + 1))
    (affineRiccatiGrad A B Q M R q r QT qT T (t + 1))

/-- Definitional formula for `PaperLib.Matrix.affineRiccatiFeedforward`. -/
theorem affineRiccatiFeedforward_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T t : ℕ) :
    affineRiccatiFeedforward A B Q M R q r QT qT T t =
      affineLqrFeedforward (B t) (R t) (r t)
        (affineRiccatiHess A B Q M R QT T (t + 1))
        (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.affineRiccatiFeedforward`. -/
@[simp, grind =]
lemma affineRiccatiFeedforward_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T t : ℕ) (i : m) :
    affineRiccatiFeedforward A B Q M R q r QT qT T t i =
      affineLqrFeedforward (B t) (R t) (r t)
        (affineRiccatiHess A B Q M R QT T (t + 1))
        (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) i := by rfl

/-- Backward-pass feedback matrix $K_t = Q_{uu,t}^{-1} Q_{ux,t}$ at step `t` for horizon `T`. -/
noncomputable def affineRiccatiFeedback (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T t : ℕ) : Matrix m n ℝ :=
  affineLqrFeedback (A t) (B t) (M t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))

/-- Definitional formula for `PaperLib.Matrix.affineRiccatiFeedback`. -/
theorem affineRiccatiFeedback_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T t : ℕ) :
    affineRiccatiFeedback A B Q M R QT T t =
      affineLqrFeedback (A t) (B t) (M t) (R t)
        (affineRiccatiHess A B Q M R QT T (t + 1)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.affineRiccatiFeedback`. -/
@[simp, grind =]
lemma affineRiccatiFeedback_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (QT : Matrix n n ℝ) (T t : ℕ) (i : m) (j : n) :
    affineRiccatiFeedback A B Q M R QT T t i j =
      affineLqrFeedback (A t) (B t) (M t) (R t)
        (affineRiccatiHess A B Q M R QT T (t + 1)) i j := by rfl

/-- Scaled closed-loop state trajectory under control law $u_t = -\alpha k_t - K_t x_t$ for
$t < T$ and $u_t = 0$ for $t \ge T$. -/
noncomputable def affineLqrClosedLoopTraj (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
      let xt := affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t
      if t < T then
        let kt := affineRiccatiFeedforward A B Q M R q r QT qT T t
        let Kt := affineRiccatiFeedback A B Q M R QT T t
        A t *ᵥ xt + B t *ᵥ (-α • kt - Kt *ᵥ xt)
      else A t *ᵥ xt

/-- Structural recursion characterization of `PaperLib.Matrix.affineLqrClosedLoopTraj`. -/
theorem affineLqrClosedLoopTraj_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) :
    affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ =
      Nat.rec x₀ (fun t xt ↦
        if t < T then
          let kt := affineRiccatiFeedforward A B Q M R q r QT qT T t
          let Kt := affineRiccatiFeedback A B Q M R QT T t
          A t *ᵥ xt + B t *ᵥ (-α • kt - Kt *ᵥ xt)
        else A t *ᵥ xt) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if t < T then _ else _) = _
    rw [ih]

/-- At step `0`, `PaperLib.Matrix.affineLqrClosedLoopTraj` equals `x₀`. -/
@[simp, grind =]
lemma affineLqrClosedLoopTraj_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) :
    affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ 0 = x₀ := by rfl

/-- One-step recursion for `PaperLib.Matrix.affineLqrClosedLoopTraj` at `t + 1`. -/
@[simp, grind =]
lemma affineLqrClosedLoopTraj_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ (t + 1) =
      let xt := affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t
      if t < T then
        let kt := affineRiccatiFeedforward A B Q M R q r QT qT T t
        let Kt := affineRiccatiFeedback A B Q M R QT T t
        A t *ᵥ xt + B t *ᵥ (-α • kt - Kt *ᵥ xt)
      else A t *ᵥ xt := by rfl

/-- Scaled closed-loop control sequence $u_t = -\alpha k_t - K_t x_t$ for `t < T` and `0` for
`T ≤ t`. -/
noncomputable def affineLqrClosedLoopCtrl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) : m → ℝ :=
  if t < T then
    -α • affineRiccatiFeedforward A B Q M R q r QT qT T t -
      affineRiccatiFeedback A B Q M R QT T t *ᵥ
        affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t
  else 0

/-- Definitional piecewise formula for `PaperLib.Matrix.affineLqrClosedLoopCtrl`. -/
theorem affineLqrClosedLoopCtrl_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀ t =
      if t < T then
        -α • affineRiccatiFeedforward A B Q M R q r QT qT T t -
          affineRiccatiFeedback A B Q M R QT T t *ᵥ
            affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t
      else 0 := by rfl

/-- For `t < T`, `PaperLib.Matrix.affineLqrClosedLoopCtrl` equals `-α • k_t - K_t *ᵥ x_t`. -/
@[simp, grind =]
lemma affineLqrClosedLoopCtrl_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) {t : ℕ} (ht : t < T) :
    affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀ t =
      -α • affineRiccatiFeedforward A B Q M R q r QT qT T t -
        affineRiccatiFeedback A B Q M R QT T t *ᵥ
          affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t := by
  simp [affineLqrClosedLoopCtrl, ht]

/-- For `T ≤ t`, `PaperLib.Matrix.affineLqrClosedLoopCtrl` vanishes. -/
@[simp, grind =]
lemma affineLqrClosedLoopCtrl_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (x₀ : n → ℝ) {t : ℕ} (ht : T ≤ t) :
    affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀ t = 0 := by
  simp [affineLqrClosedLoopCtrl, not_lt_of_ge ht]

/-- At every time step `t`, the rolled-out trajectory of `affineLqrClosedLoopCtrl` agrees with
`affineLqrClosedLoopTraj`. -/
theorem timeVaryingTrajectory_affineLqrClosedLoopCtrl (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ)
    (R : ℕ → Matrix m m ℝ) (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ)
    (qT : n → ℝ) (T : ℕ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    timeVaryingTrajectory A B x₀ (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀) t =
      affineLqrClosedLoopTraj A B Q M R q r QT qT T α x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [timeVaryingTrajectory_succ, ih, affineLqrClosedLoopTraj_succ]
    by_cases ht : t < T <;> simp [ht, not_lt.mp]

/-- From `x₀ = 0`, `PaperLib.Matrix.affineLqrClosedLoopTraj` scales linearly in `α`. -/
theorem affineLqrClosedLoopTraj_zero_init_smul (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (t : ℕ) :
    affineLqrClosedLoopTraj A B Q M R q r QT qT T α 0 t =
      α • affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 0 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [affineLqrClosedLoopTraj_succ, affineLqrClosedLoopTraj_succ]
    by_cases ht : t < T
    · simp only [ht, ↓reduceIte, ih, mulVec_smul, smul_add]
      rw [neg_smul, neg_smul, one_smul, ← smul_neg, ← smul_sub, mulVec_smul]
    · simp only [ht, ↓reduceIte, ih, mulVec_smul]

/-- From `x₀ = 0`, `PaperLib.Matrix.affineLqrClosedLoopCtrl` scales linearly in `α`. -/
theorem affineLqrClosedLoopCtrl_zero_init_smul (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) (QT : Matrix n n ℝ) (qT : n → ℝ)
    (T : ℕ) (α : ℝ) (t : ℕ) :
    affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0 t =
      α • affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 0 t := by
  by_cases ht : t < T
  · rw [affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht,
      affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht,
      affineLqrClosedLoopTraj_zero_init_smul, mulVec_smul, neg_smul, neg_smul, one_smul,
      ← smul_neg, ← smul_sub]
  · rw [affineLqrClosedLoopCtrl_of_le _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_not_lt ht),
      affineLqrClosedLoopCtrl_of_le _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_of_not_lt ht), smul_zero]

end BackwardPass

end PaperLib.Matrix
