module

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.Basic
public import TauCeti.Topology.PL.Map

import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CriticalRegion

/-!
# Finite-Horizon Constrained LQR Condensing into Multiparametric Quadratic Programs

Algebraic condensing of finite-horizon constrained discrete-time linear-quadratic regulation (LQR)
problems into multiparametric quadratic programs (`PaperLib.Optimization.mpqpObj`,
`PaperLib.Optimization.IsMPQPFeasible`, `PaperLib.Optimization.mpqpFeasibleParams`,
`PaperLib.Optimization.mpqpOptSol`, `PaperLib.Optimization.mpqpVal`) in the initial state $x_0$:

1. **Stacked control sequences and prediction matrices ($\Phi, \Gamma$)**: conversions
   `PaperLib.Optimization.unstackControl` and `PaperLib.Optimization.stackControl` between finite
   stacked control vectors $z \in \mathbb{R}^{\mathrm{Fin}\,T \times \nu}$ and infinite control
   sequences $u : \mathbb{N} \to \mathbb{R}^\nu$, together with the free-response prediction
   matrix `PaperLib.Optimization.lqrPredState` ($\Phi$) and forced-response prediction matrix
   `PaperLib.Optimization.lqrPredInput` ($\Gamma$), satisfying the exact trajectory condensing
   identity `PaperLib.Optimization.controlTrajectory_eq_lqrPred`.
2. **Block-diagonal cost and constraint matrices and condensed mpQP data**: block-diagonal stage
   and terminal cost matrices `PaperLib.Optimization.lqrBlockStateCost` ($\bar{Q}$) and
   `PaperLib.Optimization.lqrBlockInputCost` ($\bar{R}$) with positive (semi-)definiteness
   preservation, condensed objective matrices `PaperLib.Optimization.condensedLQRHessian` ($P$),
   `PaperLib.Optimization.condensedLQRCross` ($F$), and
   `PaperLib.Optimization.condensedLQRStateCost` ($Y$), and condensed linear inequality constraint
   blocks `PaperLib.Optimization.lqrBlockControlCon` ($\bar{A}_u$),
   `PaperLib.Optimization.lqrBlockStateCon` ($\bar{A}_x$),
   `PaperLib.Optimization.condensedLQRConG` ($G$), `PaperLib.Optimization.condensedLQRConW` ($W$),
   and `PaperLib.Optimization.condensedLQRConS` ($S$).
3. **Exact condensing equivalence, joint convexity, strict convexity, and explicit MPC**:
   - Exact objective identity `PaperLib.Optimization.mpqpObj_condensedLQR_eq_lqrFiniteCost`
     equating the condensed mpQP objective to `Matrix.lqrFiniteCost`, and exact feasibility
     equivalence `PaperLib.Optimization.isMPQPFeasible_condensedLQR_iff`, yielding polyhedrality
     of the feasible initial-state set
     (`PaperLib.Optimization.isConvexPolyhedron_mpqpFeasibleParams_condensedLQR`).
   - Joint block positive semidefiniteness
     `PaperLib.Optimization.posSemidef_fromBlocks_condensedLQR` of
     $\begin{psmallmatrix} P & F \\ F^\top & Y \end{psmallmatrix}$ whenever $Q, R, Q_f \succeq 0$.
   - Strict convexity ($P \succ 0$) under both standard regimes: strictly positive control penalty
     $R \succ 0$ (`PaperLib.Optimization.posDef_condensedLQRHessian_of_posDef_input`), and
     semidefinite control penalty $R \succeq 0$ (including $R = 0$) with strictly positive state
     weights $Q, Q_f \succ 0$ and injective input matrix $B$
     (`PaperLib.Optimization.posDef_condensedLQRHessian_of_posDef_state`).
   - First-step explicit MPC feedback law `PaperLib.Optimization.condensedLQRFirstControl` with
     value-function convexity, constraint feasibility, continuity, and piecewise-affine explicit
     MPC feedback theorems (`PaperLib.Optimization.isPiecewiseAffineOn_condensedLQRFirstControl`,
     `PaperLib.Optimization.continuousOn_condensedLQRFirstControl`).

## Main declarations

- `PaperLib.Optimization.unstackControl`, `PaperLib.Optimization.stackControl`,
  `stackControl_unstackControl`, `unstackControl_stackControl_of_lt`.
- `PaperLib.Optimization.lqrPredState`, `PaperLib.Optimization.lqrPredInput`,
  `controlTrajectory_eq_lqrPred`, `lqrPredInput_mulVec_eq_controlTrajectory`.
- `PaperLib.Optimization.lqrBlockStateCost`, `PaperLib.Optimization.lqrBlockInputCost`,
  `posSemidef_lqrBlockStateCost`, `posDef_lqrBlockStateCost`,
  `posSemidef_lqrBlockInputCost`, `posDef_lqrBlockInputCost`.
- `PaperLib.Optimization.condensedLQRHessian`, `PaperLib.Optimization.condensedLQRCross`,
  `PaperLib.Optimization.condensedLQRStateCost`, `PaperLib.Optimization.lqrBlockControlCon`,
  `PaperLib.Optimization.lqrBlockStateCon`, `PaperLib.Optimization.condensedLQRConG`,
  `PaperLib.Optimization.condensedLQRConW`, `PaperLib.Optimization.condensedLQRConS`.
- `PaperLib.Optimization.mpqpObj_condensedLQR_eq_lqrFiniteCost`,
  `PaperLib.Optimization.isMPQPFeasible_condensedLQR_iff`,
  `PaperLib.Optimization.isConvexPolyhedron_mpqpFeasibleParams_condensedLQR`,
  `PaperLib.Optimization.posSemidef_fromBlocks_condensedLQR`,
  `PaperLib.Optimization.posDef_condensedLQRHessian_of_posDef_input`,
  `PaperLib.Optimization.posDef_condensedLQRHessian_of_posDef_state`,
  `PaperLib.Optimization.convexOn_mpqpVal_condensedLQR_of_posDef_input`,
  `PaperLib.Optimization.convexOn_mpqpVal_condensedLQR_of_posDef_state`,
  `PaperLib.Optimization.condensedLQRFirstControl`,
  `PaperLib.Optimization.mulVec_condensedLQRFirstControl_le`,
  `PaperLib.Optimization.continuousOn_condensedLQRFirstControl_of_continuousOn`,
  `PaperLib.Optimization.isPiecewiseAffineOn_condensedLQRFirstControl`,
  `PaperLib.Optimization.continuousOn_condensedLQRFirstControl`.

## References

- A. Bemporad, M. Morari, V. Dua, E. N. Pistikopoulos, *The explicit linear quadratic regulator for
  constrained systems*, Automatica **38** (2002), no. 1, 3–20,
  DOI `10.1016/S0005-1098(01)00174-1`.
- F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, DOI `10.1017/9781139061759`.
- P. Tøndel, T. A. Johansen, A. Bemporad, *An algorithm for multi-parametric quadratic programming
  and explicit MPC solutions*, Automatica **39** (2003), no. 3, 489–497,
  DOI `10.1016/S0005-1098(02)00250-9`.
* Marsalis Gibson, Yiling You, Alexandre Bayen, *Parallel Network Flow Allocation in Repeated
  Routing Games via LQR Optimal Control*, arXiv:2112.14888 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Stacked Control Sequences -/

section ControlStacking

variable {nu : Type*}

/-- Embed a finite-horizon stacked control vector `z : Fin T × nu → ℝ` as an infinite control
sequence `ℕ → nu → ℝ` padded with `0` for `t ≥ T`. -/
def unstackControl (T : ℕ) (z : Fin T × nu → ℝ) (t : ℕ) : nu → ℝ :=
  if h : t < T then fun j ↦ z (⟨t, h⟩, j) else 0

/-- Definitional unfolding of `PaperLib.Optimization.unstackControl`. -/
lemma unstackControl_def (T : ℕ) (z : Fin T × nu → ℝ) :
    unstackControl T z = fun t ↦ if h : t < T then fun j ↦ z (⟨t, h⟩, j) else 0 := by rfl

/-- Extract the first `T` stages of an infinite control sequence `u : ℕ → nu → ℝ` into a stacked
control vector `Fin T × nu → ℝ`. -/
def stackControl (T : ℕ) (u : ℕ → nu → ℝ) : Fin T × nu → ℝ :=
  fun p ↦ u p.1.val p.2

/-- Definitional unfolding of `PaperLib.Optimization.stackControl`. -/
lemma stackControl_def (T : ℕ) (u : ℕ → nu → ℝ) :
    stackControl T u = fun p ↦ u p.1.val p.2 := by rfl

@[simp, grind =]
lemma stackControl_apply (T : ℕ) (u : ℕ → nu → ℝ) (t : Fin T) (j : nu) :
    stackControl T u (t, j) = u t.val j := by rfl

@[simp, grind =]
lemma unstackControl_apply_of_lt {T : ℕ} (z : Fin T × nu → ℝ) {t : ℕ} (ht : t < T) :
    unstackControl T z t = fun j ↦ z (⟨t, ht⟩, j) := by
  simp [unstackControl_def, ht]

@[simp, grind =]
lemma unstackControl_apply_of_ge {T : ℕ} (z : Fin T × nu → ℝ) {t : ℕ} (ht : T ≤ t) :
    unstackControl T z t = 0 := by
  simp [unstackControl_def, Nat.not_lt.mpr ht]

@[grind =]
lemma unstackControl_fin (T : ℕ) (z : Fin T × nu → ℝ) (t : Fin T) :
    unstackControl T z t.val = fun j ↦ z (t, j) := by
  simp

@[simp, grind =]
lemma stackControl_unstackControl (T : ℕ) (z : Fin T × nu → ℝ) :
    stackControl T (unstackControl T z) = z := by
  ext ⟨t, j⟩
  simp [stackControl_apply]

@[grind =]
lemma unstackControl_stackControl_of_lt {T : ℕ} (u : ℕ → nu → ℝ) {t : ℕ} (ht : t < T) :
    unstackControl T (stackControl T u) t = u t := by
  ext j; simp [unstackControl_apply_of_lt _ ht, stackControl_apply]

/-- Continuity of the coordinate projection `z ↦ unstackControl T z t`. -/
theorem continuous_unstackControl (T : ℕ) (t : ℕ) :
    Continuous (fun z : Fin T × nu → ℝ ↦ unstackControl T z t) := by
  by_cases ht : t < T
  · have heq : (fun z : Fin T × nu → ℝ ↦ unstackControl T z t) = fun z j ↦ z (⟨t, ht⟩, j) :=
      funext fun z ↦ unstackControl_apply_of_lt z ht
    rw [heq]; exact continuous_pi fun j ↦ continuous_apply ((⟨t, ht⟩ : Fin T), j)
  · have heq : (fun z : Fin T × nu → ℝ ↦ unstackControl T z t) = fun _ ↦ 0 :=
      funext fun z ↦ unstackControl_apply_of_ge z (Nat.le_of_not_lt ht)
    rw [heq]; exact continuous_const

end ControlStacking

/-! ### State Prediction Matrices and Trajectory Condensing -/

section PredictionMatrices

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx]

/-- Free-response state prediction matrix $\Phi \in \mathbb{R}^{(\mathrm{Fin}(T+1) \times n_x)
\times n_x}$ with block row $t$ equal to $A^t$. -/
def lqrPredState (A : Matrix nx nx ℝ) (T : ℕ) : Matrix (Fin (T + 1) × nx) nx ℝ :=
  Matrix.of fun p j ↦ (A ^ p.1.val) p.2 j

/-- Definitional unfolding of `PaperLib.Optimization.lqrPredState`. -/
lemma lqrPredState_def (A : Matrix nx nx ℝ) (T : ℕ) :
    lqrPredState A T = Matrix.of fun p j ↦ (A ^ p.1.val) p.2 j := by rfl

@[simp, grind =]
lemma lqrPredState_apply (A : Matrix nx nx ℝ) (T : ℕ) (t : Fin (T + 1)) (i j : nx) :
    lqrPredState A T (t, i) j = (A ^ t.val) i j := by rfl

/-- Forced-response state prediction matrix $\Gamma \in \mathbb{R}^{(\mathrm{Fin}(T+1) \times n_x)
\times (\mathrm{Fin}\,T \times n_u)}$ with block $(t, k)$ equal to $A^{t - 1 - k} B$ for $k < t$
and $0$ otherwise. -/
def lqrPredInput (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (T : ℕ) :
    Matrix (Fin (T + 1) × nx) (Fin T × nu) ℝ :=
  Matrix.of fun p q ↦ if q.1.val < p.1.val then (A ^ (p.1.val - 1 - q.1.val) * B) p.2 q.2 else 0

/-- Definitional unfolding of `PaperLib.Optimization.lqrPredInput`. -/
lemma lqrPredInput_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (T : ℕ) :
    lqrPredInput A B T =
      Matrix.of fun p q ↦ if q.1.val < p.1.val then (A ^ (p.1.val - 1 -
          q.1.val) * B) p.2 q.2 else 0 := by
  rfl

@[simp, grind =]
lemma lqrPredInput_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (T : ℕ)
    (t : Fin (T + 1)) (i : nx) (k : Fin T) (j : nu) :
    lqrPredInput A B T (t, i) (k, j) =
      if k.val < t.val then (A ^ (t.val - 1 - k.val) * B) i j else 0 := by rfl

/-- Evaluation of the free-response prediction `lqrPredState A T *ᵥ x₀` at stage `t` equals
`(A ^ t.1) *ᵥ x₀`. -/
theorem lqrPredState_mulVec_apply (A : Matrix nx nx ℝ) (T : ℕ) (x₀ : nx → ℝ)
    (t : Fin (T + 1)) (i : nx) :
    (lqrPredState A T *ᵥ x₀) (t, i) = ((A ^ t.val) *ᵥ x₀) i := by rfl

/-- Evaluation of the forced-response prediction `lqrPredInput A B T *ᵥ z` at stage `t` equals
the discrete convolution sum over `k < t`. -/
theorem lqrPredInput_mulVec_apply [Fintype nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (T : ℕ)
    (z : Fin T × nu → ℝ) (t : Fin (T + 1)) (i : nx) :
    (lqrPredInput A B T *ᵥ z) (t, i) =
      ∑ k : Fin T, if k.val < t.val then
        ((A ^ (t.val - 1 - k.val) * B) *ᵥ unstackControl T z k.val) i
      else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, lqrPredInput_apply, unstackControl_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- **Exact trajectory condensing identity**: for any initial state `x₀` and stacked control
`z : Fin T × nu → ℝ`, the state trajectory at stage `t : Fin (T + 1)` equals the `t`-th block of
`lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z`. -/
theorem controlTrajectory_eq_lqrPred [Fintype nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (T : ℕ) (x₀ : nx → ℝ) (z : Fin T × nu → ℝ) (t : Fin (T + 1)) (i : nx) :
    Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val i =
      (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (t, i) := by
  rcases t with ⟨t, ht⟩
  induction t generalizing i with
  | zero =>
    simp [Matrix.controlTrajectory_zero, Pi.add_apply, lqrPredState_mulVec_apply,
      lqrPredInput_mulVec_apply]
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_lt_succ ht
    let t' : Fin (T + 1) := ⟨t, Nat.lt_succ_of_lt htT⟩
    have hih : Matrix.controlTrajectory A B x₀ (unstackControl T z) t =
        (fun j ↦ (lqrPredState A T *ᵥ x₀) (t', j)) +
          fun j ↦ (lqrPredInput A B T *ᵥ z) (t', j) :=
      funext fun j ↦ ih j (Nat.lt_succ_of_lt htT)
    change (A *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) t) i +
      (B *ᵥ unstackControl T z t) i = _
    rw [hih, mulVec_add, Pi.add_apply]
    have hA_state : (A *ᵥ fun j ↦ (lqrPredState A T *ᵥ x₀) (t', j)) i =
        ((A ^ (t + 1)) *ᵥ x₀) i := by
      have heq : (fun j ↦ (lqrPredState A T *ᵥ x₀) (t', j)) = (A ^ t) *ᵥ x₀ :=
        funext fun j ↦ lqrPredState_mulVec_apply A T x₀ t' j
      rw [heq, mulVec_mulVec, ← pow_succ']
    have hA_inp : (A *ᵥ fun j ↦ (lqrPredInput A B T *ᵥ z) (t', j)) i =
        ∑ k : Fin T, if k.val < t then ((A ^ (t -
            k.val) * B) *ᵥ unstackControl T z k.val) i else 0 := by
      have heq : (fun j ↦ (lqrPredInput A B T *ᵥ z) (t', j)) =
          ∑ k : Fin T,
            if k.val < t then (A ^ (t - 1 - k.val) * B) *ᵥ unstackControl T z k.val else 0 := by
        ext j; rw [lqrPredInput_mulVec_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      rw [heq, show A *ᵥ ∑ k : Fin T, (if k.val < t then
          (A ^ (t - 1 - k.val) * B) *ᵥ unstackControl T z k.val else 0) =
          ∑ k : Fin T, A *ᵥ (if k.val < t then
            (A ^ (t - 1 - k.val) * B) *ᵥ unstackControl T z k.val else 0)
        from map_sum A.mulVecLin _ _, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show t - 1 - k.val + 1 = t - k.val by omega]
      · simp
    have hsingle : (B *ᵥ unstackControl T z t) i =
        ∑ k : Fin T, if k.val =
            t then ((A ^ (t - k.val) * B) *ᵥ unstackControl T z k.val) i else 0 := by
      rw [Finset.sum_eq_single (⟨t, htT⟩ : Fin T)]
      · simp
      · intro k _ hne; simp [show k.val ≠ t from fun h ↦ hne (Fin.ext h)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hA_state, hA_inp, hsingle, Pi.add_apply, lqrPredState_mulVec_apply,
      lqrPredInput_mulVec_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    by_cases hlt : k.val < t
    · simp [hlt, Nat.ne_of_lt hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : k.val = t
      · simp [heq]
      · simp [hlt, heq, show ¬ k.val < t + 1 by omega]

/-- Specialization of `controlTrajectory_eq_lqrPred` at zero initial state `x₀ = 0`:
`(lqrPredInput A B T *ᵥ z) (t, i) = controlTrajectory A B 0 (unstackControl T z) t.1 i`. -/
theorem lqrPredInput_mulVec_eq_controlTrajectory [Fintype nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (T : ℕ) (z : Fin T × nu → ℝ) (t : Fin (T + 1)) (i : nx) :
    (lqrPredInput A B T *ᵥ z) (t, i) =
      Matrix.controlTrajectory A B 0 (unstackControl T z) t.val i := by
  simpa using (controlTrajectory_eq_lqrPred A B T 0 z t i).symm

end PredictionMatrices

/-! ### Block-Diagonal Cost Matrices -/

section BlockCostMatrices

variable {nx nu : Type*}

/-- Block-diagonal state cost matrix $\bar{Q} = \mathrm{blkdiag}(Q, \dots, Q, Q_f)$ on
`Fin (T + 1) × nx`. -/
def lqrBlockStateCost (Q Qf : Matrix nx nx ℝ) (T : ℕ) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1.val < T then Q p.2 q.2 else Qf p.2 q.2) else 0

/-- Definitional unfolding of `PaperLib.Optimization.lqrBlockStateCost`. -/
lemma lqrBlockStateCost_def (Q Qf : Matrix nx nx ℝ) (T : ℕ) :
    lqrBlockStateCost Q Qf T =
      Matrix.of fun p q ↦
        if p.1 = q.1 then (if p.1.val < T then Q p.2 q.2 else Qf p.2 q.2) else 0 := by rfl

@[simp, grind =]
lemma lqrBlockStateCost_apply (Q Qf : Matrix nx nx ℝ) (T : ℕ)
    (t s : Fin (T + 1)) (i j : nx) :
    lqrBlockStateCost Q Qf T (t, i) (s, j) =
      if t = s then (if t.val < T then Q i j else Qf i j) else 0 := by rfl

/-- Block-diagonal input cost matrix $\bar{R} = \mathrm{blkdiag}(R, \dots, R)$ on `Fin T × nu`. -/
def lqrBlockInputCost (R : Matrix nu nu ℝ) (T : ℕ) : Matrix (Fin T × nu) (Fin T × nu) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then R p.2 q.2 else 0

/-- Definitional unfolding of `PaperLib.Optimization.lqrBlockInputCost`. -/
lemma lqrBlockInputCost_def (R : Matrix nu nu ℝ) (T : ℕ) :
    lqrBlockInputCost R T = Matrix.of fun p q ↦ if p.1 = q.1 then R p.2 q.2 else 0 := by rfl

@[simp, grind =]
lemma lqrBlockInputCost_apply (R : Matrix nu nu ℝ) (T : ℕ) (t s : Fin T) (i j : nu) :
    lqrBlockInputCost R T (t, i) (s, j) = if t = s then R i j else 0 := by rfl

/-- Symmetry of `lqrBlockStateCost Q Qf T` when `Q` and `Qf` are symmetric. -/
theorem isSymm_lqrBlockStateCost {Q Qf : Matrix nx nx ℝ} (hQ : Q.IsSymm) (hQf : Qf.IsSymm)
    (T : ℕ) : (lqrBlockStateCost Q Qf T).IsSymm := by
  ext ⟨t, i⟩ ⟨s, j⟩; simp only [transpose_apply, lqrBlockStateCost_apply]
  by_cases hts : t = s
  · subst hts; by_cases ht : t.val < T
    · simpa [ht] using congrFun (congrFun hQ.eq i) j
    · simpa [ht] using congrFun (congrFun hQf.eq i) j
  · simp [hts, Ne.symm hts]

/-- Symmetry of `lqrBlockInputCost R T` when `R` is symmetric. -/
theorem isSymm_lqrBlockInputCost {R : Matrix nu nu ℝ} (hR : R.IsSymm) (T : ℕ) :
    (lqrBlockInputCost R T).IsSymm := by
  ext ⟨t, i⟩ ⟨s, j⟩; simp only [transpose_apply, lqrBlockInputCost_apply]
  by_cases hts : t = s
  · subst hts; simpa using congrFun (congrFun hR.eq i) j
  · simp [hts, Ne.symm hts]

/-- Quadratic-form expansion of `lqrBlockStateCost Q Qf T` as the sum over stages `t : Fin (T + 1)`
of stage costs `Q` (`t < T`) and terminal cost `Qf` (`t = T`). -/
theorem dotProduct_lqrBlockStateCost_mulVec [Fintype nx] (Q Qf : Matrix nx nx ℝ) (T : ℕ)
    (X : Fin (T + 1) × nx → ℝ) :
    X ⬝ᵥ (lqrBlockStateCost Q Qf T *ᵥ X) =
      ∑ t : Fin (T + 1),
        (fun i ↦ X (t, i)) ⬝ᵥ ((if t.val < T then Q else Qf) *ᵥ fun i ↦ X (t, i)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, lqrBlockStateCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single t]
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases ht : t.val < T <;> simp [ht]
  · intro s _ hst; simp [Ne.symm hst]
  · exact fun h ↦ (h (Finset.mem_univ t)).elim

/-- Quadratic-form expansion of `lqrBlockInputCost R T` as the sum over stages `t : Fin T`. -/
theorem dotProduct_lqrBlockInputCost_mulVec [Fintype nu] (R : Matrix nu nu ℝ) (T : ℕ)
    (z : Fin T × nu → ℝ) :
    z ⬝ᵥ (lqrBlockInputCost R T *ᵥ z) =
      ∑ t : Fin T, (fun j ↦ z (t, j)) ⬝ᵥ (R *ᵥ fun j ↦ z (t, j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, lqrBlockInputCost_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · exact fun h ↦ (h (Finset.mem_univ t)).elim

/-- `lqrBlockStateCost Q Qf T` is positive semidefinite when `Q` and `Qf` are positive
semidefinite. -/
theorem posSemidef_lqrBlockStateCost [Finite nx] {Q Qf : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (T : ℕ) :
    (lqrBlockStateCost Q Qf T).PosSemidef := by
  let _ := Fintype.ofFinite nx
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr
      (isSymm_lqrBlockStateCost hQ.isHermitian.isSymm hQf.isHermitian.isSymm T)) fun X ↦ ?_
  rw [star_trivial, dotProduct_lqrBlockStateCost_mulVec]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs
  · simpa using hQ.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))
  · simpa using hQf.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))

/-- `lqrBlockStateCost Q Qf T` is positive definite when `Q` and `Qf` are positive definite. -/
theorem posDef_lqrBlockStateCost [Finite nx] {Q Qf : Matrix nx nx ℝ}
    (hQ : Q.PosDef) (hQf : Qf.PosDef) (T : ℕ) :
    (lqrBlockStateCost Q Qf T).PosDef := by
  let _ := Fintype.ofFinite nx
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr
      (isSymm_lqrBlockStateCost hQ.isHermitian.isSymm hQf.isHermitian.isSymm T)) fun X hX ↦ ?_
  rw [star_trivial, dotProduct_lqrBlockStateCost_mulVec]
  have hex : ∃ t : Fin (T + 1), (fun i ↦ X (t, i)) ≠ 0 := by
    by_contra h; push Not at h; exact hX (funext fun ⟨t, i⟩ ↦ congrFun (h t) i)
  obtain ⟨t₀, ht₀⟩ := hex
  refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
  · split_ifs
    · simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))
    · simpa using hQf.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))
  · split_ifs
    · simpa using hQ.dotProduct_mulVec_pos ht₀
    · simpa using hQf.dotProduct_mulVec_pos ht₀

/-- `lqrBlockInputCost R T` is positive semidefinite when `R` is positive semidefinite. -/
theorem posSemidef_lqrBlockInputCost [Finite nu] {R : Matrix nu nu ℝ}
    (hR : R.PosSemidef) (T : ℕ) : (lqrBlockInputCost R T).PosSemidef := by
  let _ := Fintype.ofFinite nu
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_lqrBlockInputCost hR.isHermitian.isSymm T)) fun z ↦ ?_
  rw [star_trivial, dotProduct_lqrBlockInputCost_mulVec]
  exact Finset.sum_nonneg fun t _ ↦ by simpa using hR.dotProduct_mulVec_nonneg (fun j ↦ z (t, j))

/-- `lqrBlockInputCost R T` is positive definite when `R` is positive definite. -/
theorem posDef_lqrBlockInputCost [Finite nu] {R : Matrix nu nu ℝ}
    (hR : R.PosDef) (T : ℕ) : (lqrBlockInputCost R T).PosDef := by
  let _ := Fintype.ofFinite nu
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_lqrBlockInputCost hR.isHermitian.isSymm T)) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_lqrBlockInputCost_mulVec]
  have hex : ∃ t : Fin T, (fun j ↦ z (t, j)) ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext fun ⟨t, j⟩ ↦ congrFun (h t) j)
  obtain ⟨t₀, ht₀⟩ := hex
  exact Finset.sum_pos'
    (fun t _ ↦ by simpa using hR.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ z (t, j)))
    ⟨t₀, Finset.mem_univ t₀, by simpa using hR.dotProduct_mulVec_pos ht₀⟩

end BlockCostMatrices

/-! ### Condensed LQR mpQP Matrices and Constraints -/

section CondensedMatrices

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx]

/-- Condensed mpQP decision Hessian
$P = 2(\Gamma^\top \bar{Q} \Gamma + \bar{R}) \in \mathbb{R}^{(\mathrm{Fin}\,T \times n_u)
\times (\mathrm{Fin}\,T \times n_u)}$. -/
def condensedLQRHessian (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ) (T : ℕ) :
    Matrix (Fin T × nu) (Fin T × nu) ℝ :=
  (2 : ℝ) • ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredInput A B T +
    lqrBlockInputCost R T)

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRHessian`. -/
lemma condensedLQRHessian_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ) (T : ℕ) :
    condensedLQRHessian A B Q R Qf T =
      (2 : ℝ) • ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredInput A B T +
        lqrBlockInputCost R T) := by rfl

/-- Condensed mpQP cross-term matrix
$F = 2\,\Gamma^\top \bar{Q} \Phi \in \mathbb{R}^{(\mathrm{Fin}\,T \times n_u) \times n_x}$. -/
def condensedLQRCross (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q Qf : Matrix nx nx ℝ) (T : ℕ) : Matrix (Fin T × nu) nx ℝ :=
  (2 : ℝ) • ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredState A T)

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRCross`. -/
lemma condensedLQRCross_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q Qf : Matrix nx nx ℝ) (T : ℕ) :
    condensedLQRCross A B Q Qf T =
      (2 : ℝ) • ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredState A T) := by rfl

/-- Condensed mpQP initial-state quadratic cost matrix
$Y = 2\,\Phi^\top \bar{Q} \Phi \in \mathbb{R}^{n_x \times n_x}$. -/
def condensedLQRStateCost (A : Matrix nx nx ℝ) (Q Qf : Matrix nx nx ℝ) (T : ℕ) :
    Matrix nx nx ℝ :=
  (2 : ℝ) • ((lqrPredState A T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredState A T)

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRStateCost`. -/
lemma condensedLQRStateCost_def (A : Matrix nx nx ℝ) (Q Qf : Matrix nx nx ℝ) (T : ℕ) :
    condensedLQRStateCost A Q Qf T =
      (2 : ℝ) • ((lqrPredState A T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredState A T) := by rfl

end CondensedMatrices

section BlockConstraintMatrices

variable {nx nu cu cx : Type*}

/-- Block-diagonal control inequality matrix $\bar{A}_u = \mathrm{blkdiag}(A_u, \dots, A_u)$. -/
def lqrBlockControlCon (Au : Matrix cu nu ℝ) (T : ℕ) :
    Matrix (Fin T × cu) (Fin T × nu) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Au p.2 q.2 else 0

/-- Definitional unfolding of `PaperLib.Optimization.lqrBlockControlCon`. -/
lemma lqrBlockControlCon_def (Au : Matrix cu nu ℝ) (T : ℕ) :
    lqrBlockControlCon Au T = Matrix.of fun p q ↦ if p.1 = q.1 then Au p.2 q.2 else 0 := by rfl

@[simp, grind =]
lemma lqrBlockControlCon_apply (Au : Matrix cu nu ℝ) (T : ℕ)
    (t s : Fin T) (i : cu) (j : nu) :
    lqrBlockControlCon Au T (t, i) (s, j) = if t = s then Au i j else 0 := by rfl

/-- Block-diagonal state inequality matrix $\bar{A}_x = \mathrm{blkdiag}(A_x, \dots, A_x)$. -/
def lqrBlockStateCon (Ax : Matrix cx nx ℝ) (T : ℕ) :
    Matrix (Fin (T + 1) × cx) (Fin (T + 1) × nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Ax p.2 q.2 else 0

/-- Definitional unfolding of `PaperLib.Optimization.lqrBlockStateCon`. -/
lemma lqrBlockStateCon_def (Ax : Matrix cx nx ℝ) (T : ℕ) :
    lqrBlockStateCon Ax T = Matrix.of fun p q ↦ if p.1 = q.1 then Ax p.2 q.2 else 0 := by rfl

@[simp, grind =]
lemma lqrBlockStateCon_apply (Ax : Matrix cx nx ℝ) (T : ℕ)
    (t s : Fin (T + 1)) (i : cx) (j : nx) :
    lqrBlockStateCon Ax T (t, i) (s, j) = if t = s then Ax i j else 0 := by rfl

/-- Condensed mpQP right-hand-side offset vector
$W = \begin{pmatrix} \bar{b}_u \\ \bar{b}_x \end{pmatrix}$. -/
def condensedLQRConW (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) :
    (Fin T × cu) ⊕ (Fin (T + 1) × cx) → ℝ :=
  Sum.elim (fun p ↦ bu p.2) (fun p ↦ bx p.2)

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRConW`. -/
lemma condensedLQRConW_def (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) :
    condensedLQRConW bu bx T = Sum.elim (fun p ↦ bu p.2) (fun p ↦ bx p.2) := by rfl

@[simp, grind =]
lemma condensedLQRConW_apply_inl (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) (p : Fin T × cu) :
    condensedLQRConW bu bx T (Sum.inl p) = bu p.2 := by rfl

@[simp, grind =]
lemma condensedLQRConW_apply_inr (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) (p : Fin (T + 1) × cx) :
    condensedLQRConW bu bx T (Sum.inr p) = bx p.2 := by rfl

private lemma lqrBlockStateCon_mulVec_apply [Fintype nx] (Ax : Matrix cx nx ℝ)
    (T : ℕ) (X : Fin (T + 1) × nx → ℝ) (t : Fin (T + 1)) (i : cx) :
    (lqrBlockStateCon Ax T *ᵥ X) (t, i) = (Ax *ᵥ fun j ↦ X (t, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, lqrBlockStateCon_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · exact fun h ↦ (h (Finset.mem_univ t)).elim

end BlockConstraintMatrices

section CondensedConstraintMatrices

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx]

/-- Condensed mpQP decision-constraint matrix
$G = \begin{pmatrix} \bar{A}_u \\ \bar{A}_x \Gamma \end{pmatrix}$. -/
def condensedLQRConG (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ) :
    Matrix ((Fin T × cu) ⊕ (Fin (T + 1) × cx)) (Fin T × nu) ℝ :=
  Matrix.of fun r q ↦ match r with
    | Sum.inl p => lqrBlockControlCon Au T p q
    | Sum.inr p => (lqrBlockStateCon Ax T * lqrPredInput A B T) p q

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRConG`. -/
lemma condensedLQRConG_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ) :
    condensedLQRConG A B Au Ax T = Matrix.of fun r q ↦ match r with
      | Sum.inl p => lqrBlockControlCon Au T p q
      | Sum.inr p => (lqrBlockStateCon Ax T * lqrPredInput A B T) p q := by rfl

@[simp, grind =]
lemma condensedLQRConG_apply_inl (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ)
    (p : Fin T × cu) (q : Fin T × nu) :
    condensedLQRConG A B Au Ax T (Sum.inl p) q = lqrBlockControlCon Au T p q := by rfl

@[simp, grind =]
lemma condensedLQRConG_apply_inr (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ)
    (p : Fin (T + 1) × cx) (q : Fin T × nu) :
    condensedLQRConG A B Au Ax T (Sum.inr p) q =
      (lqrBlockStateCon Ax T * lqrPredInput A B T) p q := by rfl

/-- Condensed mpQP parameter-constraint matrix
$S = \begin{pmatrix} 0 \\ -\bar{A}_x \Phi \end{pmatrix}$. -/
def condensedLQRConS (A : Matrix nx nx ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ) :
    Matrix ((Fin T × cu) ⊕ (Fin (T + 1) × cx)) nx ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr p => -(lqrBlockStateCon Ax T * lqrPredState A T) p j

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRConS`. -/
lemma condensedLQRConS_def (A : Matrix nx nx ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ) :
    condensedLQRConS (cu := cu) A Ax T = Matrix.of fun r j ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr p => -(lqrBlockStateCon Ax T * lqrPredState A T) p j := by rfl

@[simp, grind =]
lemma condensedLQRConS_apply_inl (A : Matrix nx nx ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ)
    (p : Fin T × cu) (j : nx) :
    condensedLQRConS A Ax T (Sum.inl p) j = 0 := by rfl

@[simp, grind =]
lemma condensedLQRConS_apply_inr (A : Matrix nx nx ℝ) (Ax : Matrix cx nx ℝ) (T : ℕ)
    (p : Fin (T + 1) × cx) (j : nx) :
    condensedLQRConS (cu := cu) A Ax T (Sum.inr p) j =
      -(lqrBlockStateCon Ax T * lqrPredState A T) p j := by rfl

end CondensedConstraintMatrices

/-! ### Exact Condensing Equivalences, Joint Convexity, and Strict Convexity -/

section PrivateMatrixHelpers

private lemma dotProduct_transpose_mul_mul_mulVec_lqr {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix β α ℝ) (S : Matrix β β ℝ) (N : Matrix β γ ℝ) (u : α → ℝ) (v : γ → ℝ) :
    u ⬝ᵥ ((Mᵀ * S * N) *ᵥ v) = (M *ᵥ u) ⬝ᵥ (S *ᵥ (N *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec u Mᵀ (S *ᵥ (N *ᵥ v)), vecMul_transpose]

private lemma posDef_real_smul {α : Type*} [Finite α] {M : Matrix α α ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  let _ := Fintype.ofFinite α
  have hHerm : (c • M).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, hM.isHermitian.isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa using hM.dotProduct_mulVec_pos hx)

end PrivateMatrixHelpers

section CondensingTheorems

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

private lemma lqrBlockControlCon_mulVec_apply (Au : Matrix cu nu ℝ) (T : ℕ)
    (z : Fin T × nu → ℝ) (t : Fin T) (i : cu) :
    (lqrBlockControlCon Au T *ᵥ z) (t, i) = (Au *ᵥ unstackControl T z t.val) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, lqrBlockControlCon_apply,
    unstackControl_fin]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · exact fun h ↦ (h (Finset.mem_univ t)).elim

private lemma mpqpObj_condensedLQR_eq_quad (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} (R : Matrix nu nu ℝ)
    (hQ : Q.IsSymm) (hQf : Qf.IsSymm) (T : ℕ) (x₀ : nx → ℝ) (z : Fin T × nu → ℝ) :
    mpqpObj (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
      (condensedLQRStateCost A Q Qf T) x₀ z =
      (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) ⬝ᵥ
        (lqrBlockStateCost Q Qf T *ᵥ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z)) +
        z ⬝ᵥ (lqrBlockInputCost R T *ᵥ z) := by
  let Φ := lqrPredState A T
  let Γ := lqrPredInput A B T
  let Qbar := lqrBlockStateCost Q Qf T
  let Rbar := lqrBlockInputCost R T
  have hQbar : Qbar.IsSymm := isSymm_lqrBlockStateCost hQ hQf T
  have hPterm : (1 / 2 : ℝ) * (z ⬝ᵥ (condensedLQRHessian A B Q R Qf T *ᵥ z)) =
      (Γ *ᵥ z) ⬝ᵥ (Qbar *ᵥ (Γ *ᵥ z)) + z ⬝ᵥ (Rbar *ᵥ z) := by
    rw [condensedLQRHessian_def, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec,
      dotProduct_add, dotProduct_transpose_mul_mul_mulVec_lqr]
    ring
  have hFterm : (condensedLQRCross A B Q Qf T *ᵥ x₀ + 0) ⬝ᵥ z =
      2 * ((Γ *ᵥ z) ⬝ᵥ (Qbar *ᵥ (Φ *ᵥ x₀))) := by
    rw [add_zero, dotProduct_comm, condensedLQRCross_def, smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_transpose_mul_mul_mulVec_lqr]
  have hYterm : (1 / 2 : ℝ) * (x₀ ⬝ᵥ (condensedLQRStateCost A Q Qf T *ᵥ x₀)) =
      (Φ *ᵥ x₀) ⬝ᵥ (Qbar *ᵥ (Φ *ᵥ x₀)) := by
    rw [condensedLQRStateCost_def, smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_transpose_mul_mul_mulVec_lqr]
    ring
  have hsym : (Φ *ᵥ x₀) ⬝ᵥ (Qbar *ᵥ (Γ *ᵥ z)) = (Γ *ᵥ z) ⬝ᵥ (Qbar *ᵥ (Φ *ᵥ x₀)) :=
    hQbar.dotProduct_mulVec_comm
  rw [mpqpObj_def, hPterm, hFterm, hYterm, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, hsym]
  ring

/-- **Exact LQR-to-mpQP objective identity**: for symmetric `Q` and `Qf` (and any `R`), the
condensed mpQP objective `mpqpObj P F 0 Y x₀ z` coincides identically with
`Matrix.lqrFiniteCost A B Q R Qf T x₀ (unstackControl T z)`. -/
theorem mpqpObj_condensedLQR_eq_lqrFiniteCost (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.IsSymm) (hQf : Qf.IsSymm)
    (T : ℕ) (x₀ : nx → ℝ) (z : Fin T × nu → ℝ) :
    mpqpObj (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
      (condensedLQRStateCost A Q Qf T) x₀ z =
      Matrix.lqrFiniteCost A B Q R Qf T x₀ (unstackControl T z) := by
  have hobj := mpqpObj_condensedLQR_eq_quad A B R hQ hQf T x₀ z
  rw [hobj, dotProduct_lqrBlockStateCost_mulVec, dotProduct_lqrBlockInputCost_mulVec,
    Matrix.lqrFiniteCost_def, Fin.sum_univ_castSucc]
  have hstate_sum :
      (∑ t : Fin T,
          (fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (t.castSucc, i)) ⬝ᵥ
            ((if t.castSucc.val < T then Q else Qf) *ᵥ
              fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (t.castSucc, i))) =
        ∑ t : Fin T, Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htraj : (fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (t.castSucc, i)) =
        Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val :=
      funext fun i ↦ (controlTrajectory_eq_lqrPred A B T x₀ z t.castSucc i).symm
    simp only [Fin.val_castSucc, t.isLt, ↓reduceIte, htraj]
  have hstate_last :
      (fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (Fin.last T, i)) ⬝ᵥ
          ((if (Fin.last T).val < T then Q else Qf) *ᵥ
            fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (Fin.last T, i)) =
        Matrix.controlTrajectory A B x₀ (unstackControl T z) T ⬝ᵥ
          (Qf *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) T) := by
    have htraj : (fun i ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (Fin.last T, i)) =
        Matrix.controlTrajectory A B x₀ (unstackControl T z) T :=
      funext fun i ↦ (controlTrajectory_eq_lqrPred A B T x₀ z (Fin.last T) i).symm
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, htraj]
  have hinput_sum :
      (∑ t : Fin T, (fun j ↦ z (t, j)) ⬝ᵥ (R *ᵥ fun j ↦ z (t, j))) =
        ∑ t : Fin T, unstackControl T z t.val ⬝ᵥ (R *ᵥ unstackControl T z t.val) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [unstackControl_fin]
  rw [hstate_sum, hstate_last, hinput_sum, add_right_comm, ← Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun k ↦
      Matrix.controlTrajectory A B x₀ (unstackControl T z) k ⬝ᵥ
        (Q *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) k) +
        unstackControl T z k ⬝ᵥ (R *ᵥ unstackControl T z k)) T]

/-- **Exact LQR-to-mpQP feasibility equivalence**: a stacked control vector `z : Fin T × nu → ℝ` is
mpQP-feasible for `(G, W, S)` at initial state `x₀` if and only if every control stage satisfies
`Au *ᵥ u_t ≤ bu` (`t < T`) and every predicted state stage satisfies `Ax *ᵥ x_t ≤ bx` (`t ≤ T`). -/
theorem isMPQPFeasible_condensedLQR_iff (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ)
    (x₀ : nx → ℝ) (z : Fin T × nu → ℝ) :
    IsMPQPFeasible (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
      (condensedLQRConS A Ax T) x₀ z ↔
      (∀ t : Fin T, Au *ᵥ unstackControl T z t.val ≤ bu) ∧
      (∀ t : Fin (T + 1), Ax *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val ≤
          bx) := by
  rw [isMPQPFeasible_iff, Sum.forall]
  have hinl : (∀ p : Fin T × cu,
      (condensedLQRConG A B Au Ax T *ᵥ z) (Sum.inl p) ≤
        condensedLQRConW bu bx T (Sum.inl p) +
          (condensedLQRConS (cu := cu) A Ax T *ᵥ x₀) (Sum.inl p)) ↔
      ∀ t : Fin T, Au *ᵥ unstackControl T z t.val ≤ bu := by
    rw [Prod.forall]; refine forall_congr' fun t ↦ ?_
    rw [Pi.le_def]; refine forall_congr' fun i ↦ ?_
    have hG : (condensedLQRConG A B Au Ax T *ᵥ z) (Sum.inl (t, i)) =
        (Au *ᵥ unstackControl T z t.val) i := lqrBlockControlCon_mulVec_apply Au T z t i
    have hS : (condensedLQRConS (cu := cu) A Ax T *ᵥ x₀) (Sum.inl (t, i)) = 0 := by
      simp [mulVec, dotProduct]
    rw [hG, hS, condensedLQRConW_apply_inl, add_zero]
  have hinr : (∀ p : Fin (T + 1) × cx,
      (condensedLQRConG A B Au Ax T *ᵥ z) (Sum.inr p) ≤
        condensedLQRConW bu bx T (Sum.inr p) +
          (condensedLQRConS (cu := cu) A Ax T *ᵥ x₀) (Sum.inr p)) ↔
      ∀ t : Fin (T + 1), Ax *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val ≤ bx := by
    rw [Prod.forall]; refine forall_congr' fun t ↦ ?_
    rw [Pi.le_def]; refine forall_congr' fun i ↦ ?_
    have hG : (condensedLQRConG A B Au Ax T *ᵥ z) (Sum.inr (t, i)) =
        (lqrBlockStateCon Ax T *ᵥ (lqrPredInput A B T *ᵥ z)) (t, i) := by
      change ((lqrBlockStateCon Ax T * lqrPredInput A B T) *ᵥ z) (t, i) = _; rw [← mulVec_mulVec]
    have hS : (condensedLQRConS (cu := cu) A Ax T *ᵥ x₀) (Sum.inr (t, i)) =
        -(lqrBlockStateCon Ax T *ᵥ (lqrPredState A T *ᵥ x₀)) (t, i) := by
      have heq : (condensedLQRConS (cu := cu) A Ax T *ᵥ x₀) (Sum.inr (t, i)) =
          -((lqrBlockStateCon Ax T * lqrPredState A T) *ᵥ x₀) (t, i) := by
        simp [mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [heq, ← mulVec_mulVec]
    have htraj : (fun j ↦ (lqrPredState A T *ᵥ x₀ + lqrPredInput A B T *ᵥ z) (t, j)) =
        Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val :=
      funext fun j ↦ (controlTrajectory_eq_lqrPred A B T x₀ z t j).symm
    have hsum : (lqrBlockStateCon Ax T *ᵥ (lqrPredState A T *ᵥ x₀)) (t, i) +
        (lqrBlockStateCon Ax T *ᵥ (lqrPredInput A B T *ᵥ z)) (t, i) =
        (Ax *ᵥ Matrix.controlTrajectory A B x₀ (unstackControl T z) t.val) i := by
      rw [← Pi.add_apply, ← mulVec_add, lqrBlockStateCon_mulVec_apply, htraj]
    rw [hG, hS, condensedLQRConW_apply_inr]; constructor <;> intro h <;> linarith
  exact and_congr hinl hinr

/-- For finite constraint index types `cu` and `cx`, the feasible initial-state set of the
condensed finite-horizon constrained LQR problem is a convex polyhedron. -/
theorem isConvexPolyhedron_mpqpFeasibleParams_condensedLQR [Finite cu] [Finite cx]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) :
    TauCeti.IsConvexPolyhedron
      (mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
        (condensedLQRConS A Ax T)) :=
  isConvexPolyhedron_mpqpFeasibleParams _ _ _

end CondensingTheorems

section FiniteNuPositivity

variable {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Finite nu]

/-- **Joint block Hessian positive semidefiniteness**: whenever `Q`, `R`, and `Qf` are positive
semidefinite, the joint symmetric block matrix `Matrix.fromBlocks P F Fᵀ Y` of the condensed LQR
mpQP is positive semidefinite. -/
theorem posSemidef_fromBlocks_condensedLQR (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hQf : Qf.PosSemidef) (T : ℕ) :
    (Matrix.fromBlocks (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T)
      (condensedLQRCross A B Q Qf T)ᵀ (condensedLQRStateCost A Q Qf T)).PosSemidef := by
  let _ := Fintype.ofFinite nu
  let Φ := lqrPredState A T
  let Γ := lqrPredInput A B T
  let Qbar := lqrBlockStateCost Q Qf T
  let Rbar := lqrBlockInputCost R T
  have hQbar : Qbar.PosSemidef := posSemidef_lqrBlockStateCost hQ hQf T
  have hRbar : Rbar.PosSemidef := posSemidef_lqrBlockInputCost hR T
  have hQbarSymm : Qbar.IsSymm := hQbar.isHermitian.isSymm
  have hRbarSymm : Rbar.IsSymm := hRbar.isHermitian.isSymm
  have hPsymm : (condensedLQRHessian A B Q R Qf T).IsSymm := by
    rw [condensedLQRHessian_def, IsSymm, transpose_smul, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, hQbarSymm.eq, hRbarSymm.eq, Matrix.mul_assoc]
  have hYsymm : (condensedLQRStateCost A Q Qf T).IsSymm := by
    rw [condensedLQRStateCost_def, IsSymm, transpose_smul, transpose_mul, transpose_mul,
      transpose_transpose, hQbarSymm.eq, Matrix.mul_assoc]
  have hM_herm : (Matrix.fromBlocks (condensedLQRHessian A B Q R Qf T)
      (condensedLQRCross A B Q Qf T) (condensedLQRCross A B Q Qf T)ᵀ
      (condensedLQRStateCost A Q Qf T)).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, hPsymm.eq, hYsymm.eq,
      transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun w ↦ ?_
  let z : Fin T × nu → ℝ := w ∘ Sum.inl
  let x₀ : nx → ℝ := w ∘ Sum.inr
  have hw : w = Sum.elim z x₀ := by ext (p | j) <;> rfl
  rw [hw, star_trivial]
  have hobj := mpqpObj_eq_fromBlocks (condensedLQRHessian A B Q R Qf T)
    (condensedLQRCross A B Q Qf T) 0 (condensedLQRStateCost A Q Qf T) x₀ z
  rw [zero_dotProduct, add_zero] at hobj
  have hval := mpqpObj_condensedLQR_eq_quad A B R hQ.isHermitian.isSymm hQf.isHermitian.isSymm
    T x₀ z
  have hqnn : 0 ≤ (Φ *ᵥ x₀ + Γ *ᵥ z) ⬝ᵥ (Qbar *ᵥ (Φ *ᵥ x₀ + Γ *ᵥ z)) := by
    simpa using hQbar.dotProduct_mulVec_nonneg (Φ *ᵥ x₀ + Γ *ᵥ z)
  have hrnn : 0 ≤ z ⬝ᵥ (Rbar *ᵥ z) := by
    simpa using hRbar.dotProduct_mulVec_nonneg z
  linarith

/-- **Strict convexity of the condensed LQR Hessian (Regime 1: strictly positive control penalty)**:
whenever `Q.PosSemidef`, `R.PosDef`, and `Qf.PosSemidef`, `condensedLQRHessian A B Q R Qf T` is
positive definite. -/
theorem posDef_condensedLQRHessian_of_posDef_input (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef) (T : ℕ) :
    (condensedLQRHessian A B Q R Qf T).PosDef := by
  let _ := Fintype.ofFinite nu
  rw [condensedLQRHessian_def]
  have h1 : ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredInput A B T).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_lqrBlockStateCost hQ hQf T).conjTranspose_mul_mul_same (lqrPredInput A B T)
  have h2 : (lqrBlockInputCost R T).PosDef := posDef_lqrBlockInputCost hR T
  exact posDef_real_smul (Matrix.PosDef.posSemidef_add h1 h2) (by norm_num : (0 : ℝ) < 2)

end FiniteNuPositivity

section StatePositivityAndConvexity

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- If the input matrix `B` has injective action `B.mulVec`, then the forced-response prediction
matrix `lqrPredInput A B T` also has injective `mulVec`. -/
theorem injective_mulVec_lqrPredInput (A : Matrix nx nx ℝ) {B : Matrix nx nu ℝ}
    (hB : Function.Injective B.mulVec) (T : ℕ) :
    Function.Injective (lqrPredInput A B T).mulVec := by
  intro z₁ z₂ h
  have hsub : lqrPredInput A B T *ᵥ (z₁ - z₂) = 0 := by
    rw [mulVec_sub, h, sub_self]
  suffices hz : z₁ - z₂ = 0 from sub_eq_zero.mp hz
  have htraj : ∀ t : Fin (T + 1),
      Matrix.controlTrajectory A B 0 (unstackControl T (z₁ - z₂)) t.val = 0 := fun t ↦ by
    ext i
    rw [← lqrPredInput_mulVec_eq_controlTrajectory A B T (z₁ - z₂) t i, hsub]
    rfl
  ext ⟨t, j⟩
  have hsucc : Matrix.controlTrajectory A B 0 (unstackControl T (z₁ - z₂)) (t.val + 1) = 0 :=
    htraj ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
  have hcurr : Matrix.controlTrajectory A B 0 (unstackControl T (z₁ - z₂)) t.val = 0 :=
    htraj ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
  rw [Matrix.controlTrajectory_succ, hcurr, mulVec_zero, zero_add] at hsucc
  have hu : unstackControl T (z₁ - z₂) t.val = 0 :=
    hB (hsucc.trans (mulVec_zero B).symm)
  simpa [unstackControl_fin] using congrFun hu j

/-- **Strict convexity of the condensed LQR Hessian (Regime 2: strictly positive state weights and
injective input matrix)**: whenever `Q.PosDef`, `R.PosSemidef` (including `R = 0`), `Qf.PosDef`,
and `B.mulVec` is injective, `condensedLQRHessian A B Q R Qf T` is positive definite. -/
theorem posDef_condensedLQRHessian_of_posDef_state (A : Matrix nx nx ℝ) {B : Matrix nx nu ℝ}
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hQf : Qf.PosDef)
    (hB : Function.Injective B.mulVec) (T : ℕ) :
    (condensedLQRHessian A B Q R Qf T).PosDef := by
  rw [condensedLQRHessian_def]
  have hQbar : (lqrBlockStateCost Q Qf T).PosDef := posDef_lqrBlockStateCost hQ hQf T
  have hRbar : (lqrBlockInputCost R T).PosSemidef := posSemidef_lqrBlockInputCost hR T
  have hΓQΓ : ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T * lqrPredInput A B T).PosDef := by
    have hHerm : ((lqrPredInput A B T)ᵀ * lqrBlockStateCost Q Qf T *
        lqrPredInput A B T).IsHermitian := by
      rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hQbar.isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
    rw [star_trivial, dotProduct_transpose_mul_mul_mulVec_lqr]
    have hΓz : lqrPredInput A B T *ᵥ z ≠ 0 := fun h0 ↦
      hz (injective_mulVec_lqrPredInput A hB T (h0.trans (mulVec_zero _).symm))
    simpa using hQbar.dotProduct_mulVec_pos hΓz
  exact posDef_real_smul (hΓQΓ.add_posSemidef hRbar) (by norm_num : (0 : ℝ) < 2)

/-- Under Regime 1 (`Q, Qf ⪰ 0`, `R ≻ 0`), the condensed LQR optimal value function is convex on
the feasible initial-state set. -/
theorem convexOn_mpqpVal_condensedLQR_of_posDef_input (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) :
    ConvexOn ℝ
      (mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
        (condensedLQRConS A Ax T))
      (mpqpVal (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
        (condensedLQRStateCost A Q Qf T) (condensedLQRConG A B Au Ax T)
        (condensedLQRConW bu bx T) (condensedLQRConS A Ax T)) :=
  convexOn_mpqpVal_of_posSemidef (posDef_condensedLQRHessian_of_posDef_input A B hQ hR hQf T)
    (posSemidef_fromBlocks_condensedLQR A B hQ hR.posSemidef hQf T) 0 _ _ _

/-- Under Regime 2 (`Q, Qf ≻ 0`, `R ⪰ 0`, injective `B`), the condensed LQR optimal value function
is convex on the feasible initial-state set. -/
theorem convexOn_mpqpVal_condensedLQR_of_posDef_state (A : Matrix nx nx ℝ) {B : Matrix nx nu ℝ}
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hQf : Qf.PosDef) (hB : Function.Injective B.mulVec)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ) (T : ℕ) :
    ConvexOn ℝ
      (mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
        (condensedLQRConS A Ax T))
      (mpqpVal (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
        (condensedLQRStateCost A Q Qf T) (condensedLQRConG A B Au Ax T)
        (condensedLQRConW bu bx T) (condensedLQRConS A Ax T)) :=
  convexOn_mpqpVal_of_posSemidef (posDef_condensedLQRHessian_of_posDef_state A hQ hR hQf hB T)
    (posSemidef_fromBlocks_condensedLQR A B hQ.posSemidef hR hQf.posSemidef T) 0 _ _ _

end StatePositivityAndConvexity

/-! ### First-Step Explicit MPC Feedback Law -/

section FirstStepMPC

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- First-step explicit MPC state-feedback law $\kappa_{\mathrm{MPC}}(x_0) = u_0^*(x_0)$ extracted
from the optimal stacked control sequence `mpqpOptSol` of the condensed LQR mpQP (returning `0`
when `T = 0`). -/
noncomputable def condensedLQRFirstControl (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ)
    (T : ℕ) (x₀ : nx → ℝ) : nu → ℝ :=
  unstackControl T
    (mpqpOptSol (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
      (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T) (condensedLQRConS A Ax T) x₀) 0

/-- Definitional unfolding of `PaperLib.Optimization.condensedLQRFirstControl`. -/
lemma condensedLQRFirstControl_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ)
    (T : ℕ) (x₀ : nx → ℝ) :
    condensedLQRFirstControl A B Q R Qf Au Ax bu bx T x₀ =
      unstackControl T
        (mpqpOptSol (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
          (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T) (condensedLQRConS A Ax T) x₀)
        0 := by rfl

@[simp, grind =]
lemma condensedLQRFirstControl_zero_horizon (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ) (x₀ : nx → ℝ) :
    condensedLQRFirstControl A B Q R Qf Au Ax bu bx 0 x₀ = 0 := by
  simp [condensedLQRFirstControl_def]

/-- Coordinatewise evaluation of `condensedLQRFirstControl` when `0 < T`. -/
lemma condensedLQRFirstControl_apply_of_pos (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ)
    {T : ℕ} (hT : 0 < T) (x₀ : nx → ℝ) (j : nu) :
    condensedLQRFirstControl A B Q R Qf Au Ax bu bx T x₀ j =
      mpqpOptSol (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
        (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T) (condensedLQRConS A Ax T)
        x₀ (⟨0, hT⟩, j) := by
  simp [condensedLQRFirstControl_def, unstackControl_apply_of_lt _ hT]

/-- When `0 < T` and `condensedLQRHessian A B Q R Qf T` is positive definite, the first-step MPC
control satisfies the input constraint `Au *ᵥ u₀*(x₀) ≤ bu` at every feasible initial state `x₀`. -/
theorem mulVec_condensedLQRFirstControl_le (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q Qf : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ)
    {T : ℕ} (hP : (condensedLQRHessian A B Q R Qf T).PosDef) (hT : 0 < T) {x₀ : nx → ℝ}
    (hx₀ : x₀ ∈ mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
      (condensedLQRConS A Ax T)) :
    Au *ᵥ condensedLQRFirstControl A B Q R Qf Au Ax bu bx T x₀ ≤ bu := by
  have hfeas := isMPQPFeasible_mpqpOptSol hP (condensedLQRCross A B Q Qf T) 0
    (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T) (condensedLQRConS A Ax T) hx₀
  simpa [condensedLQRFirstControl_def] using
    ((isMPQPFeasible_condensedLQR_iff A B Au Ax bu bx T x₀ _).mp hfeas).1 ⟨0, hT⟩

/-- Continuity of `condensedLQRFirstControl` on any set `s` on which the condensed `mpqpOptSol`
is continuous. -/
theorem continuousOn_condensedLQRFirstControl_of_continuousOn
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Qf : Matrix nx nx ℝ)
    (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ) (bx : cx → ℝ)
    (T : ℕ) {s : Set (nx → ℝ)}
    (hcont : ContinuousOn
      (mpqpOptSol (condensedLQRHessian A B Q R Qf T) (condensedLQRCross A B Q Qf T) 0
        (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T) (condensedLQRConS A Ax T)) s) :
    ContinuousOn (condensedLQRFirstControl A B Q R Qf Au Ax bu bx T) s :=
  (continuous_unstackControl T 0).comp_continuousOn hcont

end FirstStepMPC

section ExplicitMPCFeedback

variable {nx nu cu cx : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
  [Finite cu] [Finite cx]

/-- **Explicit MPC piecewise-affine feedback law**: whenever the condensed finite-horizon LQR
Hessian `condensedLQRHessian A B Q R Qf T` is positive definite, the receding-horizon first-step
optimal control `condensedLQRFirstControl` is piecewise affine on the polyhedral set of feasible
initial states. -/
theorem isPiecewiseAffineOn_condensedLQRFirstControl
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Qf : Matrix nx nx ℝ) (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ)
    (bx : cx → ℝ) (T : ℕ)
    (hP : (condensedLQRHessian A B Q R Qf T).PosDef) :
    TauCeti.IsPiecewiseAffineOn
      (condensedLQRFirstControl A B Q R Qf Au Ax bu bx T)
      (mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
        (condensedLQRConS A Ax T)) := by
  classical
  cases nonempty_fintype cu
  cases nonempty_fintype cx
  by_cases hT : 0 < T
  · let proj0 : (Fin T × nu → ℝ) →ₗ[ℝ] (nu → ℝ) :=
      { toFun := fun z j ↦ z (⟨0, hT⟩, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous proj0 :=
      continuous_pi fun j ↦ continuous_apply ((⟨0, hT⟩ : Fin T), j)
    let proj0Aff : (Fin T × nu → ℝ) →ᴬ[ℝ] (nu → ℝ) :=
      ContinuousLinearMap.toContinuousAffineMap ⟨proj0, hcont⟩
    have hpwa := isPiecewiseAffineOn_mpqpOptSol
      (F := condensedLQRCross A B Q Qf T) (c := (0 : Fin T × nu → ℝ))
      (G := condensedLQRConG A B Au Ax T) (W := condensedLQRConW bu bx T)
      (S := condensedLQRConS A Ax T) hP
    obtain ⟨m, C, L, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hpwa
    refine TauCeti.isPiecewiseAffineOn_iff.mpr ⟨m, C, fun k ↦ proj0Aff.comp (L k), hC, hcov,
      fun k x hx ↦ ?_⟩
    ext j
    rw [condensedLQRFirstControl_apply_of_pos A B Q R Qf Au Ax bu bx hT x j, heq k hx]
    rfl
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    refine (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ (nx → ℝ) (0 : nu → ℝ)) _).congr fun x _ ↦ ?_
    simp [condensedLQRFirstControl_zero_horizon]

/-- Continuity of the explicit MPC receding-horizon feedback law `condensedLQRFirstControl` on the
feasible initial state polyhedron whenever `condensedLQRHessian A B Q R Qf T` is positive
definite. -/
theorem continuousOn_condensedLQRFirstControl
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Qf : Matrix nx nx ℝ) (Au : Matrix cu nu ℝ) (Ax : Matrix cx nx ℝ) (bu : cu → ℝ)
    (bx : cx → ℝ) (T : ℕ)
    (hP : (condensedLQRHessian A B Q R Qf T).PosDef) :
    ContinuousOn
      (condensedLQRFirstControl A B Q R Qf Au Ax bu bx T)
      (mpqpFeasibleParams (condensedLQRConG A B Au Ax T) (condensedLQRConW bu bx T)
        (condensedLQRConS A Ax T)) :=
  (isPiecewiseAffineOn_condensedLQRFirstControl A B Q R Qf Au Ax bu bx T hP).continuousOn

end ExplicitMPCFeedback

end PaperLib.Optimization
