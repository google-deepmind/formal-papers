module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Horizon Time-Varying LQG Rollout and Purified-Output Parameterization

Reusable foundations for discrete-time finite-horizon time-varying linear-quadratic-Gaussian
(LQG) control and causal purified-output feedback parameterization on canonical `Matrix` and
`ProbabilityTheory` carriers:

1. **Time-varying state rollout, causal output-feedback policies, and quadratic cost**:
   finite-horizon state evolution `Optimization.tvStateRollout`, causal output policies
   `Optimization.CausalOutputPolicy`, closed-loop trajectory `Optimization.closedLoopTraj`,
   trajectory and expected quadratic costs `Optimization.quadraticTrajectoryCost`,
   `Optimization.expectedQuadraticCost`, and `Optimization.expectedQuadraticCostENNReal`, and
   linear causal gains `Optimization.LinearOutputGain`.
2. **Batch state-space matrices, causal block lower-triangular gains, and bijection**:
   state transition products `Optimization.stateTransitionProd`, stacked system and cost matrices
   (`Optimization.batchStateMatrix`, `Optimization.batchProcessMatrix`,
   `Optimization.batchInputBlockMatrix`, `Optimization.batchInputMatrix`,
   `Optimization.batchObsMatrix`, `Optimization.batchStateCostMatrix`,
   `Optimization.batchInputCostMatrix`), the convex set `Optimization.causalGainSet` of block
   lower-triangular matrices (`Optimization.IsBlockLowerTriangular`), and the closed-loop
   bijection between linear output-feedback gains and purified-output gains
   (`Optimization.purifiedToOutputPolicy`, `Optimization.outputToPurifiedGain`).

## Main declarations

- `Optimization.tvStateRollout`, `Optimization.CausalOutputPolicy`, `Optimization.closedLoopTraj`,
  `Optimization.measurable_closedLoopTraj`, `Optimization.quadraticTrajectoryCost`,
  `Optimization.quadraticTrajectoryCost_nonneg`, `Optimization.expectedQuadraticCost`,
  `Optimization.expectedQuadraticCostENNReal`, `Optimization.LinearOutputGain`,
  `Optimization.LinearOutputGain.toPolicy`.
- `Optimization.stateTransitionProd`, `Optimization.batchStateMatrix`,
  `Optimization.batchProcessMatrix`, `Optimization.batchInputBlockMatrix`,
  `Optimization.batchInputMatrix`, `Optimization.batchObsMatrix`,
  `Optimization.batchStateCostMatrix`, `Optimization.batchInputCostMatrix`,
  `Optimization.IsBlockLowerTriangular`, `Optimization.causalGainSet`,
  `Optimization.convex_causalGainSet`, `Optimization.linearGainOfBlock`,
  `Optimization.blockOfLinearGain`, `Optimization.purifiedToOutputPolicy`,
  `Optimization.outputToPurifiedGain`, `Optimization.outputToPurifiedGain_mem_causalGainSet`,
  `Optimization.linearGainOfBlock_blockOfLinearGain`,
  `Optimization.blockOfLinearGain_linearGainOfBlock`,
  `Optimization.outputToPurifiedGain_purifiedToOutputPolicy`,
  `Optimization.purifiedToOutputPolicy_outputToPurifiedGain`,
  `Optimization.purifiedToOutputPolicy_traj_eq`, `Optimization.purifiedToOutputPolicy_cost_eq`,
  `Optimization.exists_purifiedToOutputPolicy_bijection_fin_one`.

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Optimization

/-! ### Section 1: Time-varying rollout, causal output policies, and quadratic cost -/

section RolloutAndPolicies

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m]

/-- Finite-horizon time-varying state rollout $x_0, x_1, \dots, x_T$ evolving via
$x_{t+1} = A_t x_t + B_t u_t + v_t$. -/
def tvStateRollout (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) (t : Fin (T + 1)) : n → ℝ :=
  Nat.rec (motive := fun k ↦ k ≤ T → n → ℝ) (fun _ ↦ x₀)
    (fun k ih hk ↦
      let s : Fin T := ⟨k, hk⟩
      A s *ᵥ ih (Nat.le_of_succ_le hk) + B s *ᵥ u s + v s)
    t.val (Nat.le_of_lt_succ t.isLt)

/-- Definitional recursion characterization of `tvStateRollout`. -/
lemma tvStateRollout_def (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) (t : Fin (T + 1)) :
    tvStateRollout A B x₀ u v t =
      Nat.rec (motive := fun k ↦ k ≤ T → n → ℝ) (fun _ ↦ x₀)
        (fun k ih hk ↦
          let s : Fin T := ⟨k, hk⟩
          A s *ᵥ ih (Nat.le_of_succ_le hk) + B s *ᵥ u s + v s)
        t.val (Nat.le_of_lt_succ t.isLt) := by
  rw [tvStateRollout]

/-- Initial state `tvStateRollout A B x₀ u v 0 = x₀`. -/
@[simp, grind =] lemma tvStateRollout_zero (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) :
    tvStateRollout A B x₀ u v 0 = x₀ := by
  rw [tvStateRollout_def]; rfl

/-- One-step state transition `tvStateRollout A B x₀ u v t.succ`. -/
@[simp, grind =] lemma tvStateRollout_succ (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) (t : Fin T) :
    tvStateRollout A B x₀ u v t.succ =
      A t *ᵥ tvStateRollout A B x₀ u v t.castSucc + B t *ᵥ u t + v t := by
  rw [tvStateRollout_def, tvStateRollout_def]; rfl

/-- Causal output-feedback policy mapping observation prefixes $(y_0, \dots, y_t)$ to
control actions $u_t \in \mathbb{R}^m$ at each step $t < T$. -/
abbrev CausalOutputPolicy (T : ℕ) (m p : Type*) :=
  ∀ t : Fin T, (Fin (t + 1) → p → ℝ) → (m → ℝ)

/-- Closed-loop state, control, and observation trajectory `(x, u, y)` generated by a causal
output-feedback policy `π` from initial state `x₀` and disturbance sequences `(v, w)`. -/
def closedLoopTraj (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    (Fin (T + 1) → n → ℝ) × (Fin T → m → ℝ) × (Fin T → p → ℝ) :=
  Nat.rec (motive := fun j ↦ j ≤ T → (Fin (j + 1) → n → ℝ) × (Fin j → m → ℝ) × (Fin j → p → ℝ))
    (fun _ ↦ (fun _ ↦ x₀, Fin.elim0, Fin.elim0))
    (fun j ih hj ↦
      let prev := ih (Nat.le_of_succ_le hj)
      let t : Fin T := ⟨j, hj⟩
      let yj : p → ℝ := C t *ᵥ prev.1 (Fin.last j) + w t
      let yNext : Fin (j + 1) → p → ℝ := Fin.snoc prev.2.2 yj
      let uj : m → ℝ := π t yNext
      let uNext : Fin (j + 1) → m → ℝ := Fin.snoc prev.2.1 uj
      let xj1 : n → ℝ := A t *ᵥ prev.1 (Fin.last j) + B t *ᵥ uj + v t
      let xNext : Fin (j + 2) → n → ℝ := Fin.snoc prev.1 xj1
      (xNext, uNext, yNext))
    T le_rfl

private abbrev closedLoopPrefix (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) (k : ℕ) (hk : k ≤ T) :
    (Fin (k + 1) → n → ℝ) × (Fin k → m → ℝ) × (Fin k → p → ℝ) :=
  Nat.rec (motive := fun j ↦ j ≤ T → (Fin (j + 1) → n → ℝ) × (Fin j → m → ℝ) × (Fin j → p → ℝ))
    (fun _ ↦ (fun _ ↦ x₀, Fin.elim0, Fin.elim0))
    (fun j ih hj ↦
      let prev := ih (Nat.le_of_succ_le hj)
      let t : Fin T := ⟨j, hj⟩
      let yj : p → ℝ := C t *ᵥ prev.1 (Fin.last j) + w t
      let yNext : Fin (j + 1) → p → ℝ := Fin.snoc prev.2.2 yj
      let uj : m → ℝ := π t yNext
      let uNext : Fin (j + 1) → m → ℝ := Fin.snoc prev.2.1 uj
      let xj1 : n → ℝ := A t *ᵥ prev.1 (Fin.last j) + B t *ᵥ uj + v t
      let xNext : Fin (j + 2) → n → ℝ := Fin.snoc prev.1 xj1
      (xNext, uNext, yNext))
    k hk

private lemma closedLoopPrefix_congr (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hk₁ : k₁ ≤ T) (hk₂ : k₂ ≤ T) :
    (∀ s : Fin (k₁ + 1),
      (closedLoopPrefix A B C π x₀ v w k₁ hk₁).1 s =
        (closedLoopPrefix A B C π x₀ v w k₂ hk₂).1 ⟨s.val, by omega⟩) ∧
    (∀ τ : Fin k₁,
      (closedLoopPrefix A B C π x₀ v w k₁ hk₁).2.1 τ =
        (closedLoopPrefix A B C π x₀ v w k₂ hk₂).2.1 ⟨τ.val, by omega⟩) ∧
    (∀ τ : Fin k₁,
      (closedLoopPrefix A B C π x₀ v w k₁ hk₁).2.2 τ =
        (closedLoopPrefix A B C π x₀ v w k₂ hk₂).2.2 ⟨τ.val, by omega⟩) := by
  subst hk
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma closedLoopPrefix_eq (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (∀ s : Fin (k + 1),
        (closedLoopPrefix A B C π x₀ v w k hk).1 s =
          (closedLoopTraj A B C π x₀ v w).1 ⟨s.val, by omega⟩) ∧
      (∀ τ : Fin k,
        (closedLoopPrefix A B C π x₀ v w k hk).2.1 τ =
          (closedLoopTraj A B C π x₀ v w).2.1 ⟨τ.val, by omega⟩) ∧
      (∀ τ : Fin k,
        (closedLoopPrefix A B C π x₀ v w k hk).2.2 τ =
          (closedLoopTraj A B C π x₀ v w).2.2 ⟨τ.val, by omega⟩) := by
  suffices hstep : ∀ (k : ℕ) (hk : k + 1 ≤ T),
      (∀ s : Fin (k + 1),
        (closedLoopPrefix A B C π x₀ v w k (Nat.le_of_succ_le hk)).1 s =
          (closedLoopPrefix A B C π x₀ v w (k + 1) hk).1 s.castSucc) ∧
      (∀ τ : Fin k,
        (closedLoopPrefix A B C π x₀ v w k (Nat.le_of_succ_le hk)).2.1 τ =
          (closedLoopPrefix A B C π x₀ v w (k + 1) hk).2.1 τ.castSucc) ∧
      (∀ τ : Fin k,
        (closedLoopPrefix A B C π x₀ v w k (Nat.le_of_succ_le hk)).2.2 τ =
          (closedLoopPrefix A B C π x₀ v w (k + 1) hk).2.2 τ.castSucc) by
    suffices hdiff : ∀ (d k : ℕ) (hk : k + d ≤ T),
        (∀ s : Fin (k + 1),
          (closedLoopPrefix A B C π x₀ v w k (by omega)).1 s =
            (closedLoopPrefix A B C π x₀ v w (k + d) hk).1 ⟨s.val, by omega⟩) ∧
        (∀ τ : Fin k,
          (closedLoopPrefix A B C π x₀ v w k (by omega)).2.1 τ =
            (closedLoopPrefix A B C π x₀ v w (k + d) hk).2.1 ⟨τ.val, by omega⟩) ∧
        (∀ τ : Fin k,
          (closedLoopPrefix A B C π x₀ v w k (by omega)).2.2 τ =
            (closedLoopPrefix A B C π x₀ v w (k + d) hk).2.2 ⟨τ.val, by omega⟩) by
      intro k hk
      obtain ⟨hx, hu, hy⟩ := hdiff (T - k) k (by omega)
      obtain ⟨cx, cu, cy⟩ := closedLoopPrefix_congr A B C π x₀ v w (Nat.add_sub_of_le hk)
        (by omega) le_rfl
      exact ⟨fun s ↦ (hx s).trans (cx _), fun τ ↦ (hu τ).trans (cu _),
        fun τ ↦ (hy τ).trans (cy _)⟩
    intro d; induction d with
    | zero =>
        intro k hk
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ d ih =>
        intro k hk
        obtain ⟨ihx, ihu, ihy⟩ := ih k (by omega)
        obtain ⟨sx, su, sy⟩ := hstep (k + d) (by omega)
        refine ⟨fun s ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
        · exact (ihx s).trans (sx ⟨s.val, by omega⟩)
        · exact (ihu τ).trans (su ⟨τ.val, by omega⟩)
        · exact (ihy τ).trans (sy ⟨τ.val, by omega⟩)
  intro k hk
  refine ⟨fun s ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simp [closedLoopPrefix, Fin.snoc_castSucc]
  · simp [closedLoopPrefix, Fin.snoc_castSucc]
  · simp [closedLoopPrefix, Fin.snoc_castSucc]

/-- Initial state `(closedLoopTraj A B C π x₀ v w).1 0 = x₀`. -/
@[simp, grind =] lemma closedLoopTraj_zero (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    (closedLoopTraj A B C π x₀ v w).1 0 = x₀ := by
  have h := (closedLoopPrefix_eq A B C π x₀ v w 0 (Nat.zero_le T)).1 0
  simpa [closedLoopPrefix] using h.symm

/-- Closed-loop observation equation $y_t = C_t x_t + w_t$ at step `t : Fin T`. -/
@[simp, grind =] lemma closedLoopTraj_output (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) (t : Fin T) :
    (closedLoopTraj A B C π x₀ v w).2.2 t =
      C t *ᵥ (closedLoopTraj A B C π x₀ v w).1 t.castSucc + w t := by
  have hy := (closedLoopPrefix_eq A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.2
    (Fin.last t.val)
  have hx := (closedLoopPrefix_eq A B C π x₀ v w t.val (Nat.le_of_lt t.isLt)).1 (Fin.last t.val)
  have hlast : (closedLoopPrefix A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.2
      (Fin.last t.val) =
    C t *ᵥ (closedLoopPrefix A B C π x₀ v w t.val (Nat.le_of_lt t.isLt)).1 (Fin.last t.val) +
        w t := by
    simp [Fin.snoc_last]
  have ht1 : (⟨(Fin.last t.val).val, by omega⟩ : Fin T) = t := Fin.ext rfl
  have ht2 : (⟨(Fin.last t.val).val, by omega⟩ : Fin (T + 1)) = t.castSucc := Fin.ext rfl
  rw [ht1] at hy; rw [ht2] at hx
  rw [← hy, hlast, hx]

/-- Closed-loop control law $u_t = \pi_t(y_0, \dots, y_t)$ at step `t : Fin T`. -/
@[simp, grind =] lemma closedLoopTraj_input (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) (t : Fin T) :
    (closedLoopTraj A B C π x₀ v w).2.1 t =
      π t (fun τ : Fin (t + 1) ↦
        (closedLoopTraj A B C π x₀ v w).2.2 ⟨τ.val, by omega⟩) := by
  have hu := (closedLoopPrefix_eq A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.1
    (Fin.last t.val)
  have hy := (closedLoopPrefix_eq A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.2
  have hlast : (closedLoopPrefix A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.1
      (Fin.last t.val) =
    π t (fun τ : Fin (t.val + 1) ↦
      (closedLoopPrefix A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.2 τ) := by
    simp [Fin.snoc_last]
  have ht1 : (⟨(Fin.last t.val).val, by omega⟩ : Fin T) = t := Fin.ext rfl
  rw [ht1] at hu
  rw [← hu, hlast]
  congr 1; funext τ; exact hy τ

/-- Closed-loop state transition $x_{t+1} = A_t x_t + B_t u_t + v_t$ at step `t : Fin T`. -/
@[simp, grind =] lemma closedLoopTraj_succ (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) (t : Fin T) :
    (closedLoopTraj A B C π x₀ v w).1 t.succ =
      A t *ᵥ (closedLoopTraj A B C π x₀ v w).1 t.castSucc +
        B t *ᵥ (closedLoopTraj A B C π x₀ v w).2.1 t + v t := by
  have hx1 := (closedLoopPrefix_eq A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).1
    (Fin.last (t.val + 1))
  have hx0 := (closedLoopPrefix_eq A B C π x₀ v w t.val (Nat.le_of_lt t.isLt)).1 (Fin.last t.val)
  have hu := (closedLoopPrefix_eq A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.1
    (Fin.last t.val)
  have hlast : (closedLoopPrefix A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).1
      (Fin.last (t.val + 1)) =
    A t *ᵥ (closedLoopPrefix A B C π x₀ v w t.val (Nat.le_of_lt t.isLt)).1 (Fin.last t.val) +
      B t *ᵥ (closedLoopPrefix A B C π x₀ v w (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2.1
        (Fin.last t.val) + v t := by
    simp [Fin.snoc_last]
  have ht1 : (⟨(Fin.last (t.val + 1)).val, by omega⟩ : Fin (T + 1)) = t.succ := Fin.ext rfl
  have ht0 : (⟨(Fin.last t.val).val, by omega⟩ : Fin (T + 1)) = t.castSucc := Fin.ext rfl
  have htu : (⟨(Fin.last t.val).val, by omega⟩ : Fin T) = t := Fin.ext rfl
  rw [ht1] at hx1; rw [ht0] at hx0; rw [htu] at hu
  rw [← hx1, hlast, hx0, hu]

private lemma measurable_mulVec_const {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) :
    Measurable (fun x : ι → ℝ ↦ M *ᵥ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma measurable_fin_snoc {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : ℕ} {f : Ω → Fin k → α} {a : Ω → α} (hf : Measurable f) (ha : Measurable a) :
    Measurable (fun ω ↦ (Fin.snoc (f ω) (a ω) : Fin (k + 1) → α)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc_last] using ha
  · simpa [Fin.snoc_castSucc] using (measurable_pi_iff.mp hf j)

/-- Measurability of the closed-loop trajectory `closedLoopTraj` under measurable causal
policies and measurable disturbances. -/
theorem measurable_closedLoopTraj {Ω : Type*} [MeasurableSpace Ω]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t))
    {x₀ : Ω → n → ℝ} {v : Fin T → Ω → n → ℝ} {w : Fin T → Ω → p → ℝ}
    (hx₀ : Measurable x₀) (hv : ∀ t, Measurable (v t)) (hw : ∀ t, Measurable (w t)) :
    Measurable (fun ω ↦ closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ T), Measurable (fun ω ↦
      closedLoopPrefix A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω) k hk) from
    h T le_rfl
  intro k; induction k with
  | zero =>
      intro hk
      refine Measurable.prod (measurable_pi_iff.mpr fun _ ↦ hx₀)
        (Measurable.prod (measurable_pi_iff.mpr fun τ ↦ τ.elim0)
          (measurable_pi_iff.mpr fun τ ↦ τ.elim0))
  | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let t : Fin T := ⟨k, hk⟩
      have hx_last : Measurable (fun ω ↦
          (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).1 (Fin.last k)) :=
        (measurable_pi_iff.mp hprev.fst) (Fin.last k)
      have hyk : Measurable (fun ω ↦
          C t *ᵥ (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).1 (Fin.last k) + w t ω) :=
        ((measurable_mulVec_const (C t)).comp hx_last).add (hw t)
      have hyNext : Measurable (fun ω ↦ (Fin.snoc
          (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).2.2
          (C t *ᵥ (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).1 (Fin.last k) + w t ω) : Fin (k + 1) → p → ℝ)) :=
        measurable_fin_snoc hprev.snd.snd hyk
      have huk : Measurable (fun ω ↦ π t (Fin.snoc
          (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).2.2
          (C t *ᵥ (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).1 (Fin.last k) + w t ω))) :=
        (hπ t).comp hyNext
      have huNext := measurable_fin_snoc hprev.snd.fst huk
      have hxk1 : Measurable (fun ω ↦
          A t *ᵥ (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
            (Nat.le_of_succ_le hk)).1 (Fin.last k) +
          B t *ᵥ (π t (Fin.snoc
            (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
              (Nat.le_of_succ_le hk)).2.2
            (C t *ᵥ (closedLoopPrefix A B C π (x₀ ω) (fun s ↦ v s ω) (fun s ↦ w s ω) k
              (Nat.le_of_succ_le hk)).1 (Fin.last k) + w t ω))) + v t ω) :=
        (((measurable_mulVec_const (A t)).comp hx_last).add
          ((measurable_mulVec_const (B t)).comp huk)).add (hv t)
      have hxNext := measurable_fin_snoc hprev.fst hxk1
      exact hxNext.prod (huNext.prod hyNext)

/-- The state component of `closedLoopTraj` equals `tvStateRollout` driven by the closed-loop
control sequence. -/
theorem closedLoopTraj_state_eq_tvStateRollout (A : Fin T → Matrix n n ℝ)
    (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ) (π : CausalOutputPolicy T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    (closedLoopTraj A B C π x₀ v w).1 =
      tvStateRollout A B x₀ (closedLoopTraj A B C π x₀ v w).2.1 v := by
  funext ⟨k, hk⟩
  induction k with
  | zero =>
      have h0 : (⟨0, hk⟩ : Fin (T + 1)) = 0 := Fin.ext rfl
      rw [h0, closedLoopTraj_zero, tvStateRollout_zero]
  | succ k ih =>
      let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hs : (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ := Fin.ext rfl
      have hcast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (T + 1)) = t.castSucc := Fin.ext rfl
      have ih' := ih (Nat.lt_of_succ_lt hk)
      rw [hcast] at ih'
      rw [hs, closedLoopTraj_succ, tvStateRollout_succ, ih']

/-- Finite-horizon quadratic trajectory cost
$\sum_{t=0}^{T-1} (x_t^\top Q_t x_t + u_t^\top R_t u_t) + x_T^\top P x_T$. -/
def quadraticTrajectoryCost (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ)
    (R : Fin T → Matrix m m ℝ) (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) : ℝ :=
  (∑ t : Fin T, (x t.castSucc ⬝ᵥ (Q t *ᵥ x t.castSucc) + u t ⬝ᵥ (R t *ᵥ u t))) +
    x (Fin.last T) ⬝ᵥ (P *ᵥ x (Fin.last T))

/-- Definitional sum formula for `quadraticTrajectoryCost`. -/
lemma quadraticTrajectoryCost_def (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ)
    (R : Fin T → Matrix m m ℝ) (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) :
    quadraticTrajectoryCost P Q R x u =
      (∑ t : Fin T, (x t.castSucc ⬝ᵥ (Q t *ᵥ x t.castSucc) + u t ⬝ᵥ (R t *ᵥ u t))) +
        x (Fin.last T) ⬝ᵥ (P *ᵥ x (Fin.last T)) := by
  rw [quadraticTrajectoryCost]

/-- Nonnegativity of `quadraticTrajectoryCost` when `P`, `Q t`, and `R t` are positive
semidefinite. -/
theorem quadraticTrajectoryCost_nonneg {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ}
    {R : Fin T → Matrix m m ℝ} (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef)
    (hR : ∀ t, (R t).PosSemidef) (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) :
    0 ≤ quadraticTrajectoryCost P Q R x u := by
  rw [quadraticTrajectoryCost_def]
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ add_nonneg ?_ ?_) ?_
  · simpa only [star_trivial] using (hQ t).dotProduct_mulVec_nonneg (x t.castSucc)
  · simpa only [star_trivial] using (hR t).dotProduct_mulVec_nonneg (u t)
  · simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x (Fin.last T))

private lemma measurable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : Matrix ι ι ℝ) {z : Ω → ι → ℝ} (hz : Measurable z) :
    Measurable (fun ω ↦ z ω ⬝ᵥ (M *ᵥ z ω)) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hz).mul
      ((measurable_pi_apply i).comp ((measurable_mulVec_const M).comp hz))

/-- Measurability of `quadraticTrajectoryCost` as a function of measurable trajectories. -/
theorem measurable_quadraticTrajectoryCost {Ω : Type*} [MeasurableSpace Ω]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    {x : Ω → Fin (T + 1) → n → ℝ} {u : Ω → Fin T → m → ℝ}
    (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun ω ↦ quadraticTrajectoryCost P Q R (x ω) (u ω)) := by
  simp only [quadraticTrajectoryCost_def]
  refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).add
    (measurable_dotProduct_mulVec P ((measurable_pi_iff.mp hx) (Fin.last T)))
  exact (measurable_dotProduct_mulVec (Q t) ((measurable_pi_iff.mp hx) t.castSucc)).add
    (measurable_dotProduct_mulVec (R t) ((measurable_pi_iff.mp hu) t))

/-- Expected finite-horizon quadratic cost under a causal output-feedback policy `π` and
probability measure `μ`. -/
noncomputable def expectedQuadraticCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : Ω → n → ℝ) (v : Fin T → Ω → n → ℝ)
    (w : Fin T → Ω → p → ℝ) : ℝ :=
  ∫ ω, quadraticTrajectoryCost P Q R
    (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
    (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1 ∂μ

/-- Definitional integral formula for `expectedQuadraticCost`. -/
lemma expectedQuadraticCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : Ω → n → ℝ) (v : Fin T → Ω → n → ℝ)
    (w : Fin T → Ω → p → ℝ) :
    expectedQuadraticCost μ P Q R A B C π x₀ v w =
      ∫ ω, quadraticTrajectoryCost P Q R
        (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
        (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1 ∂μ := by
  rw [expectedQuadraticCost]

/-- Extended nonnegative expected finite-horizon quadratic cost via Lebesgue integral, guarding
against non-integrable trajectory blowups returning `0` in Bochner integration. -/
noncomputable def expectedQuadraticCostENNReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : Ω → n → ℝ) (v : Fin T → Ω → n → ℝ)
    (w : Fin T → Ω → p → ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (quadraticTrajectoryCost P Q R
    (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
    (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1) ∂μ

/-- Definitional Lebesgue-integral formula for `expectedQuadraticCostENNReal`. -/
lemma expectedQuadraticCostENNReal_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : Ω → n → ℝ) (v : Fin T → Ω → n → ℝ)
    (w : Fin T → Ω → p → ℝ) :
    expectedQuadraticCostENNReal μ P Q R A B C π x₀ v w =
      ∫⁻ ω, ENNReal.ofReal (quadraticTrajectoryCost P Q R
        (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
        (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1) ∂μ := by
  rw [expectedQuadraticCostENNReal]

/-- Agreement of `expectedQuadraticCostENNReal` with `ENNReal.ofReal (expectedQuadraticCost ...)`
when the trajectory cost is nonnegative and `μ`-integrable. -/
theorem expectedQuadraticCostENNReal_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : Ω → n → ℝ) (v : Fin T → Ω → n → ℝ)
    (w : Fin T → Ω → p → ℝ)
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (hint : Integrable (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
      (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1) μ) :
    expectedQuadraticCostENNReal μ P Q R A B C π x₀ v w =
      ENNReal.ofReal (expectedQuadraticCost μ P Q R A B C π x₀ v w) := by
  rw [expectedQuadraticCostENNReal_def, expectedQuadraticCost_def,
    ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall fun ω ↦ quadraticTrajectoryCost_nonneg hP hQ hR _ _

/-- Finite `expectedQuadraticCostENNReal` yields `Integrable` trajectory cost when `π` and the
disturbances are measurable and stage/terminal cost matrices are positive semidefinite. -/
theorem integrable_quadraticTrajectoryCost_of_expectedQuadraticCostENNReal_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {π : CausalOutputPolicy T m p} (hπ : ∀ t, Measurable (π t))
    {x₀ : Ω → n → ℝ} {v : Fin T → Ω → n → ℝ} {w : Fin T → Ω → p → ℝ}
    (hx₀ : Measurable x₀) (hv : ∀ t, Measurable (v t)) (hw : ∀ t, Measurable (w t))
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (hf : expectedQuadraticCostENNReal μ P Q R A B C π x₀ v w ≠ ⊤) :
    Integrable (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).1
      (closedLoopTraj A B C π (x₀ ω) (fun t ↦ v t ω) (fun t ↦ w t ω)).2.1) μ := by
  have htraj := measurable_closedLoopTraj A B C hπ hx₀ hv hw
  have hcost := measurable_quadraticTrajectoryCost P Q R htraj.fst htraj.snd.fst
  refine ⟨hcost.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦
    quadraticTrajectoryCost_nonneg hP hQ hR _ _)]
  exact lt_top_iff_ne_top.mpr hf

/-- Linear causal output-feedback gain family $G = (G_{t, \tau})_{0 \le \tau \le t < T}$
with $G_{t, \tau} \in \mathbb{R}^{m \times p}$. -/
abbrev LinearOutputGain (T : ℕ) (m p : Type*) :=
  ∀ t : Fin T, Fin (t + 1) → Matrix m p ℝ

/-- Causal output-feedback policy induced by a linear gain family $G$:
$\pi_t(y_0, \dots, y_t) = \sum_{\tau = 0}^t G_{t, \tau} y_\tau$. -/
def LinearOutputGain.toPolicy {T : ℕ} {m p : Type*} [Fintype p]
    (G : LinearOutputGain T m p) : CausalOutputPolicy T m p :=
  fun t y ↦ ∑ τ : Fin (t + 1), G t τ *ᵥ y τ

/-- Pointwise evaluation of `LinearOutputGain.toPolicy`. -/
@[simp, grind =] lemma LinearOutputGain.toPolicy_apply {T : ℕ} {m p : Type*} [Fintype p]
    (G : LinearOutputGain T m p) (t : Fin T) (y : Fin (t + 1) → p → ℝ) :
    G.toPolicy t y = ∑ τ : Fin (t + 1), G t τ *ᵥ y τ := by
  rw [LinearOutputGain.toPolicy]

end RolloutAndPolicies

/-! ### Section 2: Batch state-space matrices, causal gains, and purified-output bijection -/

section BatchAndPurifiedBijection

variable {T : ℕ} {n m p : Type*}

/-- State transition product $\Phi(\tau, t) = A_{t-1} \cdots A_\tau$ for $\tau < t \le T$ and
$I_n$ for $t \le \tau$. -/
def stateTransitionProd [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    (τ t : ℕ) : Matrix n n ℝ :=
  Nat.rec (1 : Matrix n n ℝ)
    (fun k ih ↦ if h : τ ≤ k ∧ k < T then A ⟨k, h.2⟩ * ih else ih) t

/-- Definitional recursion characterization of `stateTransitionProd`. -/
lemma stateTransitionProd_def [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    (τ t : ℕ) :
    stateTransitionProd A τ t =
      Nat.rec (1 : Matrix n n ℝ)
        (fun k ih ↦ if h : τ ≤ k ∧ k < T then A ⟨k, h.2⟩ * ih else ih) t := by
  rw [stateTransitionProd]

/-- `stateTransitionProd A τ t = 1` whenever `t ≤ τ`. -/
lemma stateTransitionProd_of_le [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    {τ t : ℕ} (ht : t ≤ τ) : stateTransitionProd A τ t = 1 := by
  induction t with
  | zero => rw [stateTransitionProd_def]; rfl
  | succ k ih =>
      have hk : ¬(τ ≤ k ∧ k < T) := by omega
      rw [stateTransitionProd_def]
      change (if h : τ ≤ k ∧ k < T then A ⟨k, h.2⟩ * stateTransitionProd A τ k
        else stateTransitionProd A τ k) = 1
      simp only [hk, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le ht)

/-- `stateTransitionProd A τ τ = 1`. -/
@[simp, grind =] lemma stateTransitionProd_self [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (τ : ℕ) : stateTransitionProd A τ τ = 1 :=
  stateTransitionProd_of_le A le_rfl

/-- One-step forward extension of `stateTransitionProd` for `τ ≤ t < T`. -/
lemma stateTransitionProd_succ_of_le [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t < T) :
    stateTransitionProd A τ (t + 1) = A ⟨t, ht⟩ * stateTransitionProd A τ t := by
  rw [stateTransitionProd_def, stateTransitionProd_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hτt, ht⟩ h

private lemma stateTransitionProd_split [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    {τ s t : ℕ} (hτs : τ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    stateTransitionProd A s t * stateTransitionProd A τ s = stateTransitionProd A τ t := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hsk ih =>
      have hkT : k < T := Nat.lt_of_succ_le ht
      rw [stateTransitionProd_succ_of_le A hsk hkT, Matrix.mul_assoc, ih (Nat.le_of_lt hkT),
        stateTransitionProd_succ_of_le A (le_trans hτs hsk) hkT]

/-- Stacked initial-state propagation matrix $L \in \mathbb{R}^{(T+1)n \times n}$ with block
$(t, \cdot)$ equal to $\Phi(0, t)$. -/
def batchStateMatrix [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ) :
    Matrix (Fin (T + 1) × n) n ℝ :=
  Matrix.of fun r j ↦ stateTransitionProd A 0 r.1.val r.2 j

/-- Entry `(r, j)` of `batchStateMatrix A`. -/
@[simp, grind =] lemma batchStateMatrix_apply [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (r : Fin (T + 1) × n) (j : n) :
    batchStateMatrix A r j = stateTransitionProd A 0 r.1.val r.2 j := by
  rw [batchStateMatrix]; rfl

/-- Stacked disturbance-to-state impulse matrix $G \in \mathbb{R}^{(T+1)n \times Tn}$ with
$(t, s)$ block equal to $\Phi(s + 1, t)$ for $s < t$ and $0$ otherwise. -/
def batchProcessMatrix [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ) :
    Matrix (Fin (T + 1) × n) (Fin T × n) ℝ :=
  Matrix.of fun r c ↦
    if c.1.val < r.1.val then stateTransitionProd A (c.1.val + 1) r.1.val r.2 c.2 else 0

/-- Entry `(r, c)` of `batchProcessMatrix A`. -/
@[simp, grind =] lemma batchProcessMatrix_apply [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (r : Fin (T + 1) × n) (c : Fin T × n) :
    batchProcessMatrix A r c =
      if c.1.val < r.1.val then stateTransitionProd A (c.1.val + 1) r.1.val r.2 c.2 else 0 := by
  rw [batchProcessMatrix]; rfl

/-- Block-diagonal input matrix $\mathrm{blkdiag}(B_0, \dots, B_{T-1}) \in
\mathbb{R}^{Tn \times Tm}$. -/
def batchInputBlockMatrix (B : Fin T → Matrix n m ℝ) :
    Matrix (Fin T × n) (Fin T × m) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then B r.1 r.2 c.2 else 0

/-- Entry `(r, c)` of `batchInputBlockMatrix B`. -/
@[simp, grind =] lemma batchInputBlockMatrix_apply (B : Fin T → Matrix n m ℝ)
    (r : Fin T × n) (c : Fin T × m) :
    batchInputBlockMatrix B r c = if r.1 = c.1 then B r.1 r.2 c.2 else 0 := by
  rw [batchInputBlockMatrix]; rfl

/-- Stacked input-to-state impulse matrix $H = G B \in \mathbb{R}^{(T+1)n \times Tm}$. -/
def batchInputMatrix [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    (B : Fin T → Matrix n m ℝ) : Matrix (Fin (T + 1) × n) (Fin T × m) ℝ :=
  batchProcessMatrix A * batchInputBlockMatrix B

/-- Definitional product formula for `batchInputMatrix`. -/
lemma batchInputMatrix_def [Fintype n] [DecidableEq n] (A : Fin T → Matrix n n ℝ)
    (B : Fin T → Matrix n m ℝ) :
    batchInputMatrix A B = batchProcessMatrix A * batchInputBlockMatrix B := by
  rw [batchInputMatrix]

/-- Stacked observation matrix $C_{\mathrm{batch}} \in \mathbb{R}^{Tp \times (T+1)n}$ mapping
$(x_0, \dots, x_T)$ to $(C_0 x_0, \dots, C_{T-1} x_{T-1})$. -/
def batchObsMatrix (C : Fin T → Matrix p n ℝ) :
    Matrix (Fin T × p) (Fin (T + 1) × n) ℝ :=
  Matrix.of fun r c ↦ if c.1 = r.1.castSucc then C r.1 r.2 c.2 else 0

/-- Entry `(r, c)` of `batchObsMatrix C`. -/
@[simp, grind =] lemma batchObsMatrix_apply (C : Fin T → Matrix p n ℝ)
    (r : Fin T × p) (c : Fin (T + 1) × n) :
    batchObsMatrix C r c = if c.1 = r.1.castSucc then C r.1 r.2 c.2 else 0 := by
  rw [batchObsMatrix]; rfl

/-- Stacked state cost matrix $\mathrm{blkdiag}(Q_0, \dots, Q_{T-1}, P) \in
\mathbb{R}^{(T+1)n \times (T+1)n}$. -/
def batchStateCostMatrix (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) :
    Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then @Fin.snoc T (fun _ ↦ Matrix n n ℝ) Q P r.1 r.2 c.2 else 0

/-- Entry `(r, c)` of `batchStateCostMatrix P Q`. -/
@[simp, grind =] lemma batchStateCostMatrix_apply (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ)
    (r c : Fin (T + 1) × n) :
    batchStateCostMatrix P Q r c =
      if r.1 = c.1 then @Fin.snoc T (fun _ ↦ Matrix n n ℝ) Q P r.1 r.2 c.2 else 0 := by
  rw [batchStateCostMatrix]; rfl

/-- Stacked input cost matrix $\mathrm{blkdiag}(R_0, \dots, R_{T-1}) \in
\mathbb{R}^{Tm \times Tm}$. -/
def batchInputCostMatrix (R : Fin T → Matrix m m ℝ) :
    Matrix (Fin T × m) (Fin T × m) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then R r.1 r.2 c.2 else 0

/-- Entry `(r, c)` of `batchInputCostMatrix R`. -/
@[simp, grind =] lemma batchInputCostMatrix_apply (R : Fin T → Matrix m m ℝ)
    (r c : Fin T × m) :
    batchInputCostMatrix R r c = if r.1 = c.1 then R r.1 r.2 c.2 else 0 := by
  rw [batchInputCostMatrix]; rfl

/-- A block matrix $M \in \mathbb{R}^{(T \times \alpha) \times (T \times \beta)}$ is
**block lower-triangular** if every strictly upper block $(t, s)$ with $t < s$ vanishes. -/
def IsBlockLowerTriangular {α β : Type*} (M : Matrix (Fin T × α) (Fin T × β) ℝ) : Prop :=
  ∀ ⦃t s : Fin T⦄, t < s → ∀ (i : α) (j : β), M (t, i) (s, j) = 0

/-- Definitional characterization of `IsBlockLowerTriangular`. -/
@[simp, grind =] lemma isBlockLowerTriangular_iff {α β : Type*}
    (M : Matrix (Fin T × α) (Fin T × β) ℝ) :
    IsBlockLowerTriangular M ↔
      ∀ ⦃t s : Fin T⦄, t < s → ∀ (i : α) (j : β), M (t, i) (s, j) = 0 := by
  rw [IsBlockLowerTriangular]

/-- Convex set of causal (block lower-triangular) purified-output feedback gains
$K \in \mathbb{R}^{Tm \times Tp}$. -/
def causalGainSet (T : ℕ) (m p : Type*) : Set (Matrix (Fin T × m) (Fin T × p) ℝ) :=
  {K | IsBlockLowerTriangular K}

/-- Membership characterization for `causalGainSet T m p`. -/
@[simp, grind =] lemma mem_causalGainSet_iff (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    K ∈ causalGainSet T m p ↔ IsBlockLowerTriangular K := by
  rw [causalGainSet]; rfl

/-- `causalGainSet T m p` is convex over $\mathbb{R}$. -/
theorem convex_causalGainSet : Convex ℝ (causalGainSet T m p) := by
  intro K₁ hK₁ K₂ hK₂ a b _ _ _ t s hts i j
  rw [mem_causalGainSet_iff, isBlockLowerTriangular_iff] at hK₁ hK₂
  simp [hK₁ hts i j, hK₂ hts i j]

private def VanishesBelowShift {α β : Type*} (k : ℕ)
    (M : Matrix (Fin T × α) (Fin T × β) ℝ) : Prop :=
  ∀ ⦃t s : Fin T⦄, t.val < s.val + k → ∀ (i : α) (j : β), M (t, i) (s, j) = 0

private lemma vanishesBelowShift_zero_iff {α β : Type*}
    (M : Matrix (Fin T × α) (Fin T × β) ℝ) :
    VanishesBelowShift 0 M ↔ IsBlockLowerTriangular M := by
  refine ⟨fun h t s hts i j ↦ h (Nat.add_zero s.val ▸ Fin.lt_def.mp hts) i j,
    fun h t s hts i j ↦ h (Fin.lt_def.mpr (Nat.add_zero s.val ▸ hts)) i j⟩

private lemma vanishesBelowShift_one {α : Type*} [DecidableEq α] [DecidableEq (Fin T)] :
    VanishesBelowShift 0 (1 : Matrix (Fin T × α) (Fin T × α) ℝ) := by
  intro t s hts i j
  have hne : (t, i) ≠ (s, j) := fun h ↦ by cases h; omega
  simp [hne]

private lemma vanishesBelowShift_mul {α β γ : Type*} [Fintype β] {k₁ k₂ : ℕ}
    {M₁ : Matrix (Fin T × α) (Fin T × β) ℝ} {M₂ : Matrix (Fin T × β) (Fin T × γ) ℝ}
    (h₁ : VanishesBelowShift k₁ M₁) (h₂ : VanishesBelowShift k₂ M₂) :
    VanishesBelowShift (k₁ + k₂) (M₁ * M₂) := by
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases htr : t.val < r.val + k₁
  · rw [h₁ htr i l, zero_mul]
  · rw [h₂ (by omega) l j, mul_zero]

private lemma vanishesBelowShift_pow {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix (Fin T × α) (Fin T × α) ℝ} (hN : VanishesBelowShift 1 N) (k : ℕ) :
    VanishesBelowShift k (N ^ k) := by
  classical
  induction k with
  | zero => simpa using vanishesBelowShift_one
  | succ k ih =>
      rw [pow_succ]
      exact vanishesBelowShift_mul ih hN

private lemma vanishesBelowShift_horizon_eq_zero {α β : Type*}
    {M : Matrix (Fin T × α) (Fin T × β) ℝ} (hM : VanishesBelowShift T M) : M = 0 := by
  ext ⟨t, i⟩ ⟨s, j⟩
  exact hM (by omega) i j

private def neumannInv {α : Type*} [Fintype α] [DecidableEq α]
    (N : Matrix (Fin T × α) (Fin T × α) ℝ) : Matrix (Fin T × α) (Fin T × α) ℝ :=
  ∑ k ∈ Finset.range T, (-1 : ℝ) ^ k • N ^ k

private lemma one_add_mul_neumannInv {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix (Fin T × α) (Fin T × α) ℝ} (hN : N ^ T = 0) :
    (1 + N) * neumannInv N = 1 := by
  have hsum : (1 + N) * neumannInv N =
      ∑ k ∈ Finset.range T, ((-1 : ℝ) ^ k • N ^ k - (-1 : ℝ) ^ (k + 1) • N ^ (k + 1)) := by
    simp only [neumannInv, add_mul, one_mul, Finset.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_comm ((-1 : ℝ) ^ k) (-1), neg_one_mul, neg_smul, sub_neg_eq_add,
      pow_succ']
  rw [hsum, Finset.sum_range_sub' (fun k ↦ (-1 : ℝ) ^ k • N ^ k) T]
  simp [hN]

private lemma neumannInv_mul_one_add {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix (Fin T × α) (Fin T × α) ℝ} (hN : N ^ T = 0) :
    neumannInv N * (1 + N) = 1 := by
  have hcomm : neumannInv N * (1 + N) = (1 + N) * neumannInv N := by
    simp only [neumannInv, mul_add, add_mul, mul_one, one_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← pow_succ, ← pow_succ']
    rw [← Finset.sum_add_distrib]
  rw [hcomm, one_add_mul_neumannInv hN]

private lemma isUnit_one_add_of_strict {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix (Fin T × α) (Fin T × α) ℝ} (hN : VanishesBelowShift 1 N) :
    IsUnit (1 + N) := by
  have hNT : N ^ T = 0 := vanishesBelowShift_horizon_eq_zero (vanishesBelowShift_pow hN T)
  exact ⟨⟨1 + N, neumannInv N, one_add_mul_neumannInv hNT, neumannInv_mul_one_add hNT⟩, rfl⟩

private lemma isBlockLowerTriangular_inv_one_add_of_strict {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix (Fin T × α) (Fin T × α) ℝ} (hN : VanishesBelowShift 1 N) :
    IsBlockLowerTriangular (1 + N)⁻¹ := by
  have hNT : N ^ T = 0 := vanishesBelowShift_horizon_eq_zero (vanishesBelowShift_pow hN T)
  have hinv : (1 + N)⁻¹ = neumannInv N :=
    Matrix.inv_eq_left_inv (neumannInv_mul_one_add hNT)
  rw [hinv, ← vanishesBelowShift_zero_iff]
  intro t s hts i j
  simp only [neumannInv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := vanishesBelowShift_pow hN k (t := t) (s := s) (by omega) i j
  rw [hk, mul_zero]

private lemma vanishesBelowShift_batchObs_mul_batchInput [Fintype n] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ) :
    VanishesBelowShift 1 (batchObsMatrix C * batchInputMatrix A B) := by
  intro t s hts i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hr : r = t.castSucc
  · subst hr
    have hzero : batchInputMatrix A B (t.castSucc, l) (s, j) = 0 := by
      rw [batchInputMatrix_def]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, batchProcessMatrix_apply,
        batchInputBlockMatrix_apply]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h1 : q.val < t.castSucc.val
      · by_cases h2 : q = s
        · subst h2; exfalso; simp at h1; omega
        · simp [h2]
      · have h1' : ¬q.val < t.val := by simpa using h1
        simp [h1']
    rw [hzero, mul_zero]
  · have hobs : batchObsMatrix C (t, i) (r, l) = 0 := by rw [batchObsMatrix_apply]; simp [hr]
    rw [hobs, zero_mul]

/-- Extract a causal `LinearOutputGain` from the lower-triangular blocks of a batch matrix. -/
def linearGainOfBlock (M : Matrix (Fin T × m) (Fin T × p) ℝ) : LinearOutputGain T m p :=
  fun t τ ↦ Matrix.of fun i j ↦ M (t, i) (⟨τ.val, by omega⟩, j)

/-- Entry `(i, j)` of block `(t, τ)` in `linearGainOfBlock M`. -/
@[simp, grind =] lemma linearGainOfBlock_apply (M : Matrix (Fin T × m) (Fin T × p) ℝ)
    (t : Fin T) (τ : Fin (t + 1)) (i : m) (j : p) :
    linearGainOfBlock M t τ i j = M (t, i) (⟨τ.val, by omega⟩, j) := by
  rw [linearGainOfBlock]; rfl

/-- Embed a causal `LinearOutputGain` as a block lower-triangular batch matrix. -/
def blockOfLinearGain (G : LinearOutputGain T m p) : Matrix (Fin T × m) (Fin T × p) ℝ :=
  Matrix.of fun r c ↦
    if h : c.1.val ≤ r.1.val then G r.1 ⟨c.1.val, Nat.lt_succ_of_le h⟩ r.2 c.2 else 0

/-- Entry `(r, c)` of `blockOfLinearGain G`. -/
@[simp, grind =] lemma blockOfLinearGain_apply (G : LinearOutputGain T m p)
    (r : Fin T × m) (c : Fin T × p) :
    blockOfLinearGain G r c =
      if h : c.1.val ≤ r.1.val then G r.1 ⟨c.1.val, Nat.lt_succ_of_le h⟩ r.2 c.2 else 0 := by
  rw [blockOfLinearGain]; rfl

private lemma isBlockLowerTriangular_blockOfLinearGain (G : LinearOutputGain T m p) :
    IsBlockLowerTriangular (blockOfLinearGain G) := by
  intro t s hts i j
  rw [blockOfLinearGain_apply]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hts)

/-- Recovering a linear causal gain after embedding via `blockOfLinearGain`. -/
@[simp, grind =] lemma linearGainOfBlock_blockOfLinearGain (G : LinearOutputGain T m p) :
    linearGainOfBlock (blockOfLinearGain G) = G := by
  funext t τ i j
  rw [linearGainOfBlock_apply, blockOfLinearGain_apply]
  have hle : τ.val ≤ t.val := Nat.le_of_lt_succ τ.isLt
  simp [hle]

/-- Recovering a block lower-triangular matrix `K` after extracting its lower-triangular blocks
and re-embedding via `blockOfLinearGain`. -/
lemma blockOfLinearGain_linearGainOfBlock {K : Matrix (Fin T × m) (Fin T × p) ℝ}
    (hK : IsBlockLowerTriangular K) :
    blockOfLinearGain (linearGainOfBlock K) = K := by
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [blockOfLinearGain_apply]
  by_cases hst : s.val ≤ t.val
  · simp [hst, linearGainOfBlock_apply]
  · have hts : t < s := Fin.lt_def.mpr (Nat.lt_of_not_ge hst)
    simp [hst, hK hts i j]

/-- Causal output-feedback policy induced by a purified-output gain
$K \in \mathbb{R}^{Tm \times Tp}$ via $\tilde{K} = K (I + C_{\mathrm{batch}} H K)^{-1}$. -/
noncomputable def purifiedToOutputPolicy [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : CausalOutputPolicy T m p :=
  (linearGainOfBlock (K * (1 + batchObsMatrix C * batchInputMatrix A B * K)⁻¹)).toPolicy

/-- Definitional formula for `purifiedToOutputPolicy`. -/
lemma purifiedToOutputPolicy_def [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedToOutputPolicy A B C K =
      (linearGainOfBlock (K * (1 + batchObsMatrix C * batchInputMatrix A B * K)⁻¹)).toPolicy := by
  rw [purifiedToOutputPolicy]

/-- Purified-output feedback gain $K = (I - \tilde{K} C_{\mathrm{batch}} H)^{-1} \tilde{K}$
corresponding to a linear causal output-feedback gain family $G$. -/
noncomputable def outputToPurifiedGain [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (G : LinearOutputGain T m p) : Matrix (Fin T × m) (Fin T × p) ℝ :=
  let Ktilde := blockOfLinearGain G
  (1 - Ktilde * batchObsMatrix C * batchInputMatrix A B)⁻¹ * Ktilde

/-- Definitional formula for `outputToPurifiedGain`. -/
lemma outputToPurifiedGain_def [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (G : LinearOutputGain T m p) :
    outputToPurifiedGain A B C G =
      (1 - blockOfLinearGain G * batchObsMatrix C * batchInputMatrix A B)⁻¹ *
        blockOfLinearGain G := by
  rw [outputToPurifiedGain]

/-- For every linear causal output-feedback gain $G$, `outputToPurifiedGain A B C G` belongs to
`causalGainSet T m p`. -/
theorem outputToPurifiedGain_mem_causalGainSet [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (G : LinearOutputGain T m p) :
    outputToPurifiedGain A B C G ∈ causalGainSet T m p := by
  rw [mem_causalGainSet_iff, isBlockLowerTriangular_iff]
  intro t s hts i j
  let Ktilde := blockOfLinearGain G
  have hKt0 : VanishesBelowShift 0 Ktilde :=
    (vanishesBelowShift_zero_iff Ktilde).mpr (isBlockLowerTriangular_blockOfLinearGain G)
  have hCH1 : VanishesBelowShift 1 (batchObsMatrix C * batchInputMatrix A B) :=
    vanishesBelowShift_batchObs_mul_batchInput A B C
  have hN1 : VanishesBelowShift 1 (-Ktilde * batchObsMatrix C * batchInputMatrix A B) := by
    have hneg0 : VanishesBelowShift 0 (-Ktilde) := by
      intro a b hab r c; simp [hKt0 hab r c]
    have h1 := vanishesBelowShift_mul hneg0 hCH1
    simpa [Matrix.mul_assoc] using h1
  have hinv0 : VanishesBelowShift 0 (1 - Ktilde * batchObsMatrix C * batchInputMatrix A B)⁻¹ := by
    rw [sub_eq_add_neg, ← Matrix.neg_mul, ← Matrix.neg_mul]
    exact (vanishesBelowShift_zero_iff _).mp (isBlockLowerTriangular_inv_one_add_of_strict hN1)
  have hprod0 := vanishesBelowShift_mul hinv0 hKt0
  rw [outputToPurifiedGain_def]
  simpa [Ktilde, zero_add] using hprod0 (Fin.lt_def.mp hts) i j

/-- Left-inverse bijection identity: `outputToPurifiedGain` recovers any
$K \in \mathrm{causalGainSet}$ from the linear gain induced by
$\tilde{K} = K (I + C_{\mathrm{batch}} H K)^{-1}$. -/
theorem outputToPurifiedGain_purifiedToOutputPolicy [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p) :
    outputToPurifiedGain A B C
      (linearGainOfBlock (K * (1 + batchObsMatrix C * batchInputMatrix A B * K)⁻¹)) = K := by
  set CH := batchObsMatrix C * batchInputMatrix A B
  have hK0 : VanishesBelowShift 0 K :=
    (vanishesBelowShift_zero_iff K).mpr ((mem_causalGainSet_iff K).mp hK)
  have hCH1 : VanishesBelowShift 1 CH := vanishesBelowShift_batchObs_mul_batchInput A B C
  have hCHK1 : VanishesBelowShift 1 (CH * K) := by
    simpa using vanishesBelowShift_mul hCH1 hK0
  have hKCH1 : VanishesBelowShift 1 (K * CH) := by
    simpa using vanishesBelowShift_mul hK0 hCH1
  have hinv_blt : IsBlockLowerTriangular (1 + CH * K)⁻¹ :=
    isBlockLowerTriangular_inv_one_add_of_strict hCHK1
  have hKt_blt : IsBlockLowerTriangular (K * (1 + CH * K)⁻¹) :=
    (vanishesBelowShift_zero_iff _).mp
      (by simpa using vanishesBelowShift_mul hK0 ((vanishesBelowShift_zero_iff _).mpr hinv_blt))
  have hblock : blockOfLinearGain (linearGainOfBlock (K * (1 + CH * K)⁻¹)) =
      K * (1 + CH * K)⁻¹ :=
    blockOfLinearGain_linearGainOfBlock hKt_blt
  have hu1 : IsUnit (1 + CH * K) := isUnit_one_add_of_strict hCHK1
  have hu2 : IsUnit (1 + K * CH) := isUnit_one_add_of_strict hKCH1
  have hpush_mul :
      (1 + K * CH) * (K * (1 + CH * K)⁻¹) = (1 + K * CH) * ((1 + K * CH)⁻¹ * K) := by
    calc (1 + K * CH) * (K * (1 + CH * K)⁻¹)
        = ((1 + K * CH) * K) * (1 + CH * K)⁻¹ := by
          rw [Matrix.mul_assoc (1 + K * CH) K (1 + CH * K)⁻¹]
      _ = (K * (1 + CH * K)) * (1 + CH * K)⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_assoc K CH K]
      _ = K * ((1 + CH * K) * (1 + CH * K)⁻¹) := by
          rw [Matrix.mul_assoc K (1 + CH * K) (1 + CH * K)⁻¹]
      _ = K := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1), Matrix.mul_one]
      _ = ((1 + K * CH) * (1 + K * CH)⁻¹) * K := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mul]
      _ = (1 + K * CH) * ((1 + K * CH)⁻¹ * K) := by
          rw [Matrix.mul_assoc (1 + K * CH) (1 + K * CH)⁻¹ K]
  have hpush : K * (1 + CH * K)⁻¹ = (1 + K * CH)⁻¹ * K := by
    have hmul := congrArg ((1 + K * CH)⁻¹ * ·) hpush_mul
    rw [← Matrix.mul_assoc (1 + K * CH)⁻¹ (1 + K * CH),
      ← Matrix.mul_assoc (1 + K * CH)⁻¹ (1 + K * CH),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2),
      Matrix.one_mul, Matrix.one_mul] at hmul
    exact hmul
  have h1sub : 1 - (K * (1 + CH * K)⁻¹) * CH = (1 + K * CH)⁻¹ := by
    have hsplit : (1 + K * CH)⁻¹ * (1 + K * CH) = (1 + K * CH)⁻¹ + (1 + K * CH)⁻¹ * (K * CH) := by
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2)] at hsplit
    calc 1 - (K * (1 + CH * K)⁻¹) * CH
        = ((1 + K * CH)⁻¹ + (1 + K * CH)⁻¹ * (K * CH)) - (1 + K * CH)⁻¹ * (K * CH) := by
          rw [← hsplit, hpush, Matrix.mul_assoc]
      _ = (1 + K * CH)⁻¹ := by abel
  have h1sub_inv : (1 - (K * (1 + CH * K)⁻¹) * CH)⁻¹ = 1 + K * CH := by
    rw [h1sub]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2)
  rw [outputToPurifiedGain_def, hblock,
    Matrix.mul_assoc _ (batchObsMatrix C) (batchInputMatrix A B)]
  change (1 - (K * (1 + CH * K)⁻¹) * CH)⁻¹ * (K * (1 + CH * K)⁻¹) = K
  rw [h1sub_inv, hpush, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mul]

/-- Right-inverse bijection identity: `purifiedToOutputPolicy` applied to
`outputToPurifiedGain A B C G` equals `G.toPolicy`. -/
theorem purifiedToOutputPolicy_outputToPurifiedGain [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (G : LinearOutputGain T m p) :
    purifiedToOutputPolicy A B C (outputToPurifiedGain A B C G) = G.toPolicy := by
  set CH := batchObsMatrix C * batchInputMatrix A B
  set Kt := blockOfLinearGain G
  set K := outputToPurifiedGain A B C G
  have hK : K ∈ causalGainSet T m p := outputToPurifiedGain_mem_causalGainSet A B C G
  have hK0 : VanishesBelowShift 0 K :=
    (vanishesBelowShift_zero_iff K).mpr ((mem_causalGainSet_iff K).mp hK)
  have hKt0 : VanishesBelowShift 0 Kt :=
    (vanishesBelowShift_zero_iff Kt).mpr (isBlockLowerTriangular_blockOfLinearGain G)
  have hCH1 : VanishesBelowShift 1 CH := vanishesBelowShift_batchObs_mul_batchInput A B C
  have hCHK1 : VanishesBelowShift 1 (CH * K) := by
    simpa using vanishesBelowShift_mul hCH1 hK0
  have huCHK : IsUnit (1 + CH * K) := isUnit_one_add_of_strict hCHK1
  have hN1 : VanishesBelowShift 1 (-(Kt * CH)) := by
    intro a b hab r c
    simpa using vanishesBelowShift_mul hKt0 hCH1 hab r c
  have hsub_unit : IsUnit (1 - Kt * CH) := by
    rw [sub_eq_add_neg]
    exact isUnit_one_add_of_strict hN1
  have hKt_eq : (1 - Kt * CH) * K = Kt := by
    calc (1 - Kt * CH) * K
        = (1 - Kt * CH) * ((1 - Kt * CH)⁻¹ * Kt) := by
          dsimp only [K]
          rw [outputToPurifiedGain_def, Matrix.mul_assoc Kt (batchObsMatrix C) _]
      _ = ((1 - Kt * CH) * (1 - Kt * CH)⁻¹) * Kt := by rw [Matrix.mul_assoc]
      _ = Kt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hsub_unit),
            Matrix.one_mul]
  have hK_eq : K = Kt * (1 + CH * K) := by
    calc K
        = (1 - Kt * CH) * K + Kt * (CH * K) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = Kt + Kt * (CH * K) := by rw [hKt_eq]
      _ = Kt * (1 + CH * K) := by rw [Matrix.mul_add, Matrix.mul_one]
  have hKtilde_eq : K * (1 + CH * K)⁻¹ = Kt := by
    calc K * (1 + CH * K)⁻¹
        = (Kt * (1 + CH * K)) * (1 + CH * K)⁻¹ := by nth_rw 1 [hK_eq]
      _ = Kt * ((1 + CH * K) * (1 + CH * K)⁻¹) := by rw [Matrix.mul_assoc]
      _ = Kt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huCHK),
            Matrix.mul_one]
  rw [purifiedToOutputPolicy_def]
  change (linearGainOfBlock (K * (1 + CH * K)⁻¹)).toPolicy = G.toPolicy
  rw [hKtilde_eq]
  change (linearGainOfBlock (blockOfLinearGain G)).toPolicy = G.toPolicy
  rw [linearGainOfBlock_blockOfLinearGain]

/-- Stack a finite-horizon state trajectory into a single vector indexed by `Fin (T + 1) × n`. -/
abbrev packState (x : Fin (T + 1) → n → ℝ) : Fin (T + 1) × n → ℝ := fun r ↦ x r.1 r.2

/-- Stack a finite-horizon step sequence into a single vector indexed by `Fin T × α`. -/
abbrev packStepVec {α : Type*} (z : Fin T → α → ℝ) : Fin T × α → ℝ := fun r ↦ z r.1 r.2

private lemma packState_tvStateRollout [Fintype n] [Fintype m] [DecidableEq n]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : Fin T → m → ℝ) (v : Fin T → n → ℝ) :
    packState (tvStateRollout A B x₀ u v) =
      batchStateMatrix A *ᵥ x₀ + batchInputMatrix A B *ᵥ packStepVec u +
        batchProcessMatrix A *ᵥ packStepVec v := by
  have hroll : ∀ (k : ℕ) (hk : k ≤ T),
      tvStateRollout A B x₀ u v ⟨k, Nat.lt_succ_of_le hk⟩ =
        stateTransitionProd A 0 k *ᵥ x₀ +
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
            stateTransitionProd A (s.val + 1) k *ᵥ (B s *ᵥ u s + v s) := by
    intro k; induction k with
    | zero =>
        intro hk
        have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = 0 := Fin.ext rfl
        simp [h0]
    | succ k ih =>
        intro hk
        let t : Fin T := ⟨k, hk⟩
        have hs : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = t.succ := Fin.ext rfl
        have hc : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (T + 1)) = t.castSucc :=
          Fin.ext rfl
        rw [hs, tvStateRollout_succ, ← hc, ih (Nat.le_of_succ_le hk)]
        rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
          ← stateTransitionProd_succ_of_le A (Nat.zero_le k) hk]
        have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.val < k + 1) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s.val < k)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, t]
          omega
        rw [hfilt, Finset.sum_insert (by simp [t]), stateTransitionProd_self, Matrix.one_mulVec]
        have hsum : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
              A t *ᵥ (stateTransitionProd A (s.val + 1) k *ᵥ (B s *ᵥ u s + v s)) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < k),
              stateTransitionProd A (s.val + 1) (k + 1) *ᵥ (B s *ᵥ u s + v s) := by
          refine Finset.sum_congr rfl fun s hs' ↦ ?_
          have hsk : s.val + 1 ≤ k := by simp at hs'; omega
          rw [Matrix.mulVec_mulVec, ← stateTransitionProd_succ_of_le A hsk hk]
        rw [hsum]; abel
  ext ⟨t, i⟩
  have ht := congrFun (hroll t.val (Nat.le_of_lt_succ t.isLt)) i
  simp only [packState, Pi.add_apply, Matrix.mulVec, dotProduct, batchStateMatrix_apply,
    batchInputMatrix_def, ← Matrix.mulVec_mulVec, batchProcessMatrix_apply,
    batchInputBlockMatrix_apply, packStepVec, Fintype.sum_prod_type] at ht ⊢
  rw [ht, Finset.sum_apply, Finset.sum_filter]
  have hBv : ∀ s : Fin T,
      (stateTransitionProd A (s.val + 1) t.val *ᵥ (B s *ᵥ u s + v s)) i =
        (∑ j : n, stateTransitionProd A (s.val + 1) t.val i j *
          ∑ q : Fin T, ∑ r : m, (if s = q then B s j r else 0) * u q r) +
        ∑ j : n, stateTransitionProd A (s.val + 1) t.val i j * v s j := by
    intro s
    rw [Matrix.mulVec_add, Pi.add_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single s (fun q _ hqs ↦ by simp [Ne.symm hqs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [hBv]
  have hif : ∀ s : Fin T,
      (if s.val < t.val then
        (∑ j : n, stateTransitionProd A (s.val + 1) t.val i j *
          ∑ q : Fin T, ∑ r : m, (if s = q then B s j r else 0) * u q r) +
        ∑ j : n, stateTransitionProd A (s.val + 1) t.val i j * v s j
      else 0) =
      (∑ j : n, (if s.val < t.val then stateTransitionProd A (s.val + 1) t.val i j else 0) *
        ∑ q : Fin T, ∑ r : m, (if s = q then B s j r else 0) * u q r) +
      ∑ j : n, (if s.val < t.val then stateTransitionProd A (s.val +
          1) t.val i j else 0) * v s j := by
    intro s; split_ifs <;> simp
  simp_rw [hif, Finset.sum_add_distrib]
  abel

private lemma packStepVec_closedLoop_output [Fintype n] [Fintype m]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (π : CausalOutputPolicy T m p) (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    packStepVec (closedLoopTraj A B C π x₀ v w).2.2 =
      batchObsMatrix C *ᵥ packState (closedLoopTraj A B C π x₀ v w).1 + packStepVec w := by
  ext ⟨t, i⟩
  simp only [packStepVec, closedLoopTraj_output, Pi.add_apply, Matrix.mulVec, dotProduct,
    batchObsMatrix_apply, packState, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single t.castSucc
    (fun s _ hs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hs])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma packStepVec_linearGain_input [Fintype n] [Fintype m] [Fintype p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (G : LinearOutputGain T m p) (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    packStepVec (closedLoopTraj A B C G.toPolicy x₀ v w).2.1 =
      blockOfLinearGain G *ᵥ packStepVec (closedLoopTraj A B C G.toPolicy x₀ v w).2.2 := by
  ext ⟨t, i⟩
  simp only [packStepVec, closedLoopTraj_input, LinearOutputGain.toPolicy_apply, Finset.sum_apply,
    Matrix.mulVec, dotProduct, blockOfLinearGain_apply, Fintype.sum_prod_type]
  have hsplit : ∀ s : Fin T,
      (∑ j : p, (if h : s.val ≤ t.val then G t ⟨s.val, Nat.lt_succ_of_le h⟩ i j else 0) *
        (closedLoopTraj A B C G.toPolicy x₀ v w).2.2 s j) =
      if h : s.val ≤ t.val then
        ∑ j : p, G t ⟨s.val, Nat.lt_succ_of_le h⟩ i j *
          (closedLoopTraj A B C G.toPolicy x₀ v w).2.2 s j
      else 0 := by
    intro s; by_cases hs : s.val ≤ t.val <;> simp [hs]
  simp_rw [hsplit]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s.val ≤ t.val)]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬s.val ≤ t.val),
      (if h : s.val ≤ t.val then
        ∑ j : p, G t ⟨s.val, Nat.lt_succ_of_le h⟩ i j *
          (closedLoopTraj A B C G.toPolicy x₀ v w).2.2 s j
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' : ¬s.val ≤ t.val := (Finset.mem_filter.mp hs).2
    simp only [hs', ↓reduceDIte]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (τ : Fin (t + 1)) _ ↦ (⟨τ.val, by omega⟩ : Fin T))
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ τ.isLt⟩)
    (fun τ₁ _ τ₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s hs ↦ ⟨⟨s.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩,
      Finset.mem_univ _, Fin.ext rfl⟩)
    (fun τ _ ↦ ?_)
  have hle : τ.val ≤ t.val := Nat.le_of_lt_succ τ.isLt
  simp only [hle, ↓reduceDIte]

/-- Closed-loop state and input vectors under `purifiedToOutputPolicy A B C K` for
$K \in \mathrm{causalGainSet}$. -/
theorem purifiedToOutputPolicy_traj_eq [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    let traj := closedLoopTraj A B C (purifiedToOutputPolicy A B C K) x₀ v w
    let η :=
      batchObsMatrix C *ᵥ (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
        packStepVec w
    (∀ t i, traj.2.1 t i = (K *ᵥ η) (t, i)) ∧
    (∀ t i, traj.1 t i =
      ((batchInputMatrix A B * K * batchObsMatrix C +
            (1 : Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ)) *ᵥ
          (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
        (batchInputMatrix A B * K) *ᵥ packStepVec w) (t, i)) := by
  classical
  intro traj η
  set CH := batchObsMatrix C * batchInputMatrix A B
  have hK0 : VanishesBelowShift 0 K :=
    (vanishesBelowShift_zero_iff K).mpr ((mem_causalGainSet_iff K).mp hK)
  have hCH1 : VanishesBelowShift 1 CH := vanishesBelowShift_batchObs_mul_batchInput A B C
  have hCHK1 : VanishesBelowShift 1 (CH * K) := by simpa using vanishesBelowShift_mul hCH1 hK0
  have hinv_blt : IsBlockLowerTriangular (1 + CH * K)⁻¹ :=
    isBlockLowerTriangular_inv_one_add_of_strict hCHK1
  have hKt_blt : IsBlockLowerTriangular (K * (1 + CH * K)⁻¹) :=
    (vanishesBelowShift_zero_iff _).mp
      (by simpa using vanishesBelowShift_mul hK0 ((vanishesBelowShift_zero_iff _).mpr hinv_blt))
  set Ktilde := K * (1 + CH * K)⁻¹
  have hG : purifiedToOutputPolicy A B C K = (linearGainOfBlock Ktilde).toPolicy := by
    rw [purifiedToOutputPolicy_def]
  have hu_eq : packStepVec traj.2.1 = Ktilde *ᵥ packStepVec traj.2.2 := by
    change packStepVec (closedLoopTraj A B C (purifiedToOutputPolicy A B C K) x₀ v w).2.1 = _
    rw [hG]
    change packStepVec (closedLoopTraj A B C (linearGainOfBlock Ktilde).toPolicy x₀ v w).2.1 =
      Ktilde *ᵥ packStepVec (closedLoopTraj A B C (purifiedToOutputPolicy A B C K) x₀ v w).2.2
    rw [packStepVec_linearGain_input, blockOfLinearGain_linearGainOfBlock hKt_blt, ← hG]
  have hy_eq : packStepVec traj.2.2 = batchObsMatrix C *ᵥ packState traj.1 + packStepVec w :=
    packStepVec_closedLoop_output A B C _ x₀ v w
  have hx_eq : packState traj.1 =
      batchStateMatrix A *ᵥ x₀ + batchInputMatrix A B *ᵥ packStepVec traj.2.1 +
        batchProcessMatrix A *ᵥ packStepVec v := by
    have hst := closedLoopTraj_state_eq_tvStateRollout A B C
      (purifiedToOutputPolicy A B C K) x₀ v w
    change packState (closedLoopTraj A B C _ x₀ v w).1 = _
    rw [hst, packState_tvStateRollout]
  have hy_eta : packStepVec traj.2.2 = CH *ᵥ packStepVec traj.2.1 + η := by
    rw [hy_eq, hx_eq]
    simp only [η, CH, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  have hu_lin : (1 - Ktilde * CH) *ᵥ packStepVec traj.2.1 = Ktilde *ᵥ η := by
    calc (1 - Ktilde * CH) *ᵥ packStepVec traj.2.1
        = packStepVec traj.2.1 - Ktilde *ᵥ (CH *ᵥ packStepVec traj.2.1) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = Ktilde *ᵥ packStepVec traj.2.2 - Ktilde *ᵥ (CH *ᵥ packStepVec traj.2.1) := by
          rw [hu_eq]
      _ = Ktilde *ᵥ (packStepVec traj.2.2 - CH *ᵥ packStepVec traj.2.1) := by
          rw [← Matrix.mulVec_sub]
      _ = Ktilde *ᵥ η := by
          rw [hy_eta, add_sub_cancel_left]
  have hKCH1 : VanishesBelowShift 1 (K * CH) := by simpa using vanishesBelowShift_mul hK0 hCH1
  have hu1 : IsUnit (1 + CH * K) := isUnit_one_add_of_strict hCHK1
  have hu2 : IsUnit (1 + K * CH) := isUnit_one_add_of_strict hKCH1
  have hpush_mul : (1 + K * CH) * Ktilde = (1 + K * CH) * ((1 + K * CH)⁻¹ * K) := by
    dsimp only [Ktilde]
    calc (1 + K * CH) * (K * (1 + CH * K)⁻¹)
        = ((1 + K * CH) * K) * (1 + CH * K)⁻¹ := by
          rw [Matrix.mul_assoc (1 + K * CH) K (1 + CH * K)⁻¹]
      _ = (K * (1 + CH * K)) * (1 + CH * K)⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_assoc K CH K]
      _ = K * ((1 + CH * K) * (1 + CH * K)⁻¹) := by
          rw [Matrix.mul_assoc K (1 + CH * K) (1 + CH * K)⁻¹]
      _ = K := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1), Matrix.mul_one]
      _ = ((1 + K * CH) * (1 + K * CH)⁻¹) * K := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mul]
      _ = (1 + K * CH) * ((1 + K * CH)⁻¹ * K) := by
          rw [Matrix.mul_assoc (1 + K * CH) (1 + K * CH)⁻¹ K]
  have hpush : Ktilde = (1 + K * CH)⁻¹ * K := by
    have hmul := congrArg ((1 + K * CH)⁻¹ * ·) hpush_mul
    rw [← Matrix.mul_assoc (1 + K * CH)⁻¹ (1 + K * CH),
      ← Matrix.mul_assoc (1 + K * CH)⁻¹ (1 + K * CH),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2),
      Matrix.one_mul, Matrix.one_mul] at hmul
    exact hmul
  have h1sub : 1 - Ktilde * CH = (1 + K * CH)⁻¹ := by
    have hsplit : (1 + K * CH)⁻¹ * (1 + K * CH) = (1 + K * CH)⁻¹ + (1 + K * CH)⁻¹ * (K * CH) := by
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2)] at hsplit
    calc 1 - Ktilde * CH
        = ((1 + K * CH)⁻¹ + (1 + K * CH)⁻¹ * (K * CH)) - (1 + K * CH)⁻¹ * (K * CH) := by
          rw [← hsplit, hpush, Matrix.mul_assoc]
      _ = (1 + K * CH)⁻¹ := by abel
  have hu_sol : packStepVec traj.2.1 = K *ᵥ η := by
    have hmul := congrArg ((1 + K * CH) *ᵥ ·) hu_lin
    rw [Matrix.mulVec_mulVec, h1sub,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hpush, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mul] at hmul
    exact hmul
  have hx_sol : packState traj.1 =
      (batchInputMatrix A B * K * batchObsMatrix C +
          (1 : Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ)) *ᵥ
          (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
        (batchInputMatrix A B * K) *ᵥ packStepVec w := by
    rw [hx_eq, hu_sol]
    simp only [η, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  exact ⟨fun t i ↦ congrFun hu_sol (t, i), fun t i ↦ congrFun hx_sol (t, i)⟩

/-- Trajectory quadratic cost under `purifiedToOutputPolicy A B C K` expressed in batch matrix
form. -/
theorem purifiedToOutputPolicy_cost_eq [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    let traj := closedLoopTraj A B C (purifiedToOutputPolicy A B C K) x₀ v w
    let η :=
      batchObsMatrix C *ᵥ (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
        packStepVec w
    let X := (batchInputMatrix A B * K * batchObsMatrix C +
          (1 : Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ)) *ᵥ
        (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
      (batchInputMatrix A B * K) *ᵥ packStepVec w
    quadraticTrajectoryCost P Q R traj.1 traj.2.1 =
      X ⬝ᵥ (batchStateCostMatrix P Q *ᵥ X) + (K *ᵥ η) ⬝ᵥ (batchInputCostMatrix R *ᵥ (K *ᵥ η)) := by
  intro traj η X
  obtain ⟨hu, hx⟩ := purifiedToOutputPolicy_traj_eq A B C hK x₀ v w
  have hu_eq : packStepVec traj.2.1 = K *ᵥ η := funext fun ⟨t, i⟩ ↦ hu t i
  have hx_eq : packState traj.1 = X := funext fun ⟨t, i⟩ ↦ hx t i
  rw [quadraticTrajectoryCost_def, ← hx_eq, ← hu_eq]
  simp only [dotProduct, Matrix.mulVec, batchStateCostMatrix_apply, batchInputCostMatrix_apply,
    packState, packStepVec, Fintype.sum_prod_type]
  have hQ_sum : ∑ t : Fin (T + 1), ∑ i : n, traj.1 t i *
      ∑ s : Fin (T + 1), ∑ j : n,
        (if t = s then @Fin.snoc T (fun _ ↦ Matrix n n ℝ) Q P t i j else 0) * traj.1 s j =
    (∑ t : Fin T, traj.1 t.castSucc ⬝ᵥ (Q t *ᵥ traj.1 t.castSucc)) +
      traj.1 (Fin.last T) ⬝ᵥ (P *ᵥ traj.1 (Fin.last T)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single t.castSucc
        (fun s _ hs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [Fin.snoc_castSucc]
    · simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single (Fin.last T)
        (fun s _ hs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [Fin.snoc_last]
  have hR_sum : ∑ t : Fin T, ∑ i : m, traj.2.1 t i *
      ∑ s : Fin T, ∑ j : m, (if t = s then R t i j else 0) * traj.2.1 s j =
    ∑ t : Fin T, traj.2.1 t ⬝ᵥ (R t *ᵥ traj.2.1 t) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single t
      (fun s _ hs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hQ_sum, hR_sum, Finset.sum_add_distrib]
  simp only [dotProduct, Matrix.mulVec]
  abel

/-- Non-vacuity witness on `T = 2, n = m = p = Fin 1`: a nonzero causal purified-output gain
`K = 1` satisfies `K ∈ causalGainSet 2 (Fin 1) (Fin 1)`, exhibits the forward-inverse bijection
identity, and produces the expected closed-loop quadratic trajectory cost. -/
theorem exists_purifiedToOutputPolicy_bijection_fin_one :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    K ∈ causalGainSet 2 (Fin 1) (Fin 1) ∧
    outputToPurifiedGain A B C
      (linearGainOfBlock (K * (1 + batchObsMatrix C * batchInputMatrix A B * K)⁻¹)) = K ∧
    purifiedToOutputPolicy A B C (outputToPurifiedGain A B C (linearGainOfBlock K)) =
      (linearGainOfBlock K).toPolicy ∧
    0 ≤ quadraticTrajectoryCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1)
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K) 1 (fun _ ↦ 1) (fun _ ↦ 1)).1
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K) 1 (fun _ ↦ 1) (fun _ ↦ 1)).2.1 := by
  intro A B C K
  have hK : K ∈ causalGainSet 2 (Fin 1) (Fin 1) := by
    rw [mem_causalGainSet_iff, isBlockLowerTriangular_iff]
    intro t s hts i j
    have hne : (t, i) ≠ (s, j) := fun h ↦ by cases h; omega
    simp [K, hne]
  refine ⟨hK, outputToPurifiedGain_purifiedToOutputPolicy A B C hK,
    purifiedToOutputPolicy_outputToPurifiedGain A B C _,
    quadraticTrajectoryCost_nonneg Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one)
      (fun _ ↦ Matrix.PosSemidef.one) _ _⟩

end BatchAndPurifiedBijection

end Optimization
