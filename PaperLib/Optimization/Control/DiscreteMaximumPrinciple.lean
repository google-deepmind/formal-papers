module

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Discrete-Time Optimal Control: Bolza Costs, Adjoint Recursion, and Maximum Principle

General discrete-time optimal control theory over real normed spaces and coordinate spaces:

1. **Discrete Hamiltonian & finite-horizon Bolza cost**: `dotDual`, `discreteHamiltonian`,
   `discreteBolzaCost`, horizon recursion, and causal congruence.
2. **Backward discrete adjoint recursion**: `discreteAdjointStep`, `discreteAdjoint`,
   `IsDiscreteAdjoint`, uniqueness, Hamiltonian state derivative, and telescoping identity.
3. **Exact first-order control sensitivity**: single-step (`hasFDerivAt_discreteBolzaCost_update`,
   `hasDerivAt_discreteBolzaCost_update`) and joint finite-horizon
   (`hasFDerivAt_stateRollout_fin`, `hasStrictFDerivAt_stateRollout_fin`,
   `hasFDerivAt_discreteBolzaCost_fin`).
4. **Discrete Pontryagin / Euler–Lagrange necessary conditions**: unconstrained local optimality,
   terminal-inequality constrained KKT optimality under regularity, and coordinate partial
   derivatives (`discreteAdjoint_single_eq_deriv_discreteHamiltonian`).
5. **Non-vacuity & sharpness witnesses**: 2-step scalar LQ global minimizer, non-convex stationary
   non-minimizer, and degenerate terminal-constraint counterexample where LICQ fails.

## Main declarations

- `Dynamics.dotDual`, `Dynamics.dotDual_def`, `Dynamics.dotDual_apply`, `Dynamics.dotDual_single`.
- `Dynamics.discreteHamiltonian`, `Dynamics.discreteHamiltonian_def`,
  `Dynamics.discreteHamiltonian_apply`, `Dynamics.discreteHamiltonian_dotDual`,
  `Dynamics.discreteHamiltonian_add_costate`, `Dynamics.discreteHamiltonian_smul_costate`.
- `Dynamics.discreteBolzaCost`, `Dynamics.discreteBolzaCost_def`,
  `Dynamics.discreteBolzaCost_apply`, `Dynamics.discreteBolzaCost_zero`,
  `Dynamics.discreteBolzaCost_succ`, `Dynamics.discreteBolzaCost_congr`,
  `Dynamics.discreteBolzaCost_congr_control`.
- `Dynamics.discreteAdjointStep`, `Dynamics.discreteAdjointStep_def`,
  `Dynamics.discreteAdjointStep_apply`, `Dynamics.discreteAdjoint`, `Dynamics.discreteAdjoint_def`,
  `Dynamics.discreteAdjoint_eq_terminal`, `Dynamics.discreteAdjoint_self`,
  `Dynamics.discreteAdjoint_lt`, `Dynamics.IsDiscreteAdjoint`, `Dynamics.isDiscreteAdjoint_def`,
  `Dynamics.isDiscreteAdjoint_iff`, `Dynamics.isDiscreteAdjoint_discreteAdjoint`,
  `Dynamics.IsDiscreteAdjoint.eq_discreteAdjoint`,
  `Dynamics.hasFDerivAt_discreteHamiltonian_state`,
  `Dynamics.fderiv_discreteHamiltonian_state_eq_discreteAdjoint`,
  `Dynamics.discreteAdjoint_telescoping`.
- `Dynamics.hasFDerivAt_discreteHamiltonian_control`,
  `Dynamics.hasFDerivAt_discreteBolzaCost_update`,
  `Dynamics.fderiv_discreteBolzaCost_update_eq_fderiv_discreteHamiltonian`,
  `Dynamics.hasDerivAt_discreteBolzaCost_update`,
  `Dynamics.extendFinControl`, `Dynamics.extendFinControl_def`,
  `Dynamics.extendFinControl_apply_of_lt`, `Dynamics.extendFinControl_apply_of_ge`,
  `Dynamics.stateRolloutFDeriv`, `Dynamics.hasFDerivAt_stateRollout_fin`,
  `Dynamics.hasStrictFDerivAt_stateRollout_fin`, `Dynamics.hasFDerivAt_discreteBolzaCost_fin`.
- `Dynamics.fderiv_discreteHamiltonian_control_eq_zero_of_isLocalMin`,
  `Dynamics.deriv_discreteHamiltonian_control_eq_zero_of_isLocalMin`,
  `Dynamics.exists_discreteAdjoint_terminal_ineq_of_isLocalMinOn`,
  `Dynamics.exists_discreteAdjoint_terminal_ineq_scalar_of_isLocalMinOn`,
  `Dynamics.discreteAdjoint_single_eq_deriv_discreteHamiltonian`.
- `Dynamics.twoStepLQ_discreteAdjoint_and_globalMin`,
  `Dynamics.exists_stationary_not_isLocalMin_discreteBolzaCost`,
  `Dynamics.exists_degenerate_terminal_constraint_no_multiplier`.

## References

* Vinith Lakshmanan, Xavier Guichet, Antonio Sciarretta, *Backcasting Policies in Transport
  Systems as an Optimal Control Problem : An Example with Electric Vehicle Purchase Incentives*,
  arXiv:2502.02204 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology
open PaperLib.Dynamics (stateRollout stateRollout_succ stateRollout_congr
  stateRollout_congr_control)

namespace Dynamics

/-! ### 1. Coordinate Dual Functional, Discrete Hamiltonian, and Bolza Cost -/

section DotDual
variable {ι : Type*} [Fintype ι]

/-- Continuous linear functional `v ↦ ∑ i, lam i * v i` on `ι → ℝ`, embedding coordinate costate
vectors into `StrongDual ℝ (ι → ℝ)`. -/
def dotDual (lam : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i : ι, lam i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

/-- Definitional expansion of `Dynamics.dotDual`. -/
theorem dotDual_def (lam : ι → ℝ) :
    dotDual lam =
      ∑ i : ι, lam i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := rfl

@[simp, grind =] lemma dotDual_apply (lam v : ι → ℝ) :
    dotDual lam v = ∑ i : ι, lam i * v i := by simp [dotDual, smul_eq_mul]

/-- Evaluating `Dynamics.dotDual lam` on the `i`-th basis vector recovers `lam i`. -/
lemma dotDual_single [DecidableEq ι] (lam : ι → ℝ) (i : ι) :
    dotDual lam (Pi.single i (1 : ℝ)) = lam i := by simp [dotDual_apply, Pi.single_apply]

end DotDual

section DiscreteHamiltonian
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time Pontryagin Hamiltonian `H(t, x, u, p) = L(t, x, u) + p (f(t, x, u))`. -/
def discreteHamiltonian (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (t : ℕ) (x : E) (u : U) (p : StrongDual ℝ E) : ℝ :=
  L t x u + p (f t x u)

/-- Function-level definitional identity for `Dynamics.discreteHamiltonian`. -/
theorem discreteHamiltonian_def (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) :
    discreteHamiltonian L f = fun t x u p ↦ L t x u + p (f t x u) := rfl

@[simp, grind =] lemma discreteHamiltonian_apply (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (t : ℕ) (x : E) (u : U) (p : StrongDual ℝ E) :
    discreteHamiltonian L f t x u p = L t x u + p (f t x u) := rfl

/-- Coordinate-space evaluation of `Dynamics.discreteHamiltonian` along `dotDual lam`. -/
theorem discreteHamiltonian_dotDual {ι : Type*} [Fintype ι]
    (L : ℕ → (ι → ℝ) → U → ℝ) (f : ℕ → (ι → ℝ) → U → (ι → ℝ))
    (t : ℕ) (x : ι → ℝ) (u : U) (lam : ι → ℝ) :
    discreteHamiltonian L f t x u (dotDual lam) = L t x u + ∑ i : ι, lam i * f t x u i := by
  simp [discreteHamiltonian_apply, dotDual_apply]

/-- Additivity of `Dynamics.discreteHamiltonian` in the costate variable `p`. -/
theorem discreteHamiltonian_add_costate (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (t : ℕ) (x : E) (u : U) (p₁ p₂ : StrongDual ℝ E) :
    discreteHamiltonian L f t x u (p₁ + p₂) =
      discreteHamiltonian L f t x u p₁ + p₂ (f t x u) := by
  simp [discreteHamiltonian_apply, add_assoc]

/-- Scaling of the costate in `Dynamics.discreteHamiltonian`. -/
theorem discreteHamiltonian_smul_costate (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (t : ℕ) (x : E) (u : U) (c : ℝ) (p : StrongDual ℝ E) :
    discreteHamiltonian L f t x u (c • p) = L t x u + c * p (f t x u) := by
  simp [discreteHamiltonian_apply, smul_eq_mul]

end DiscreteHamiltonian

section DiscreteBolzaCost
variable {S U : Type*}

/-- Finite-horizon discrete-time Bolza cost `∑_{t < T} L(t, x_t, u_t) + φ(x_T)` along
`x = stateRollout f x₀ u`. -/
def discreteBolzaCost (L : ℕ → S → U → ℝ) (φ : S → ℝ) (f : ℕ → S → U → S)
    (x₀ : S) (u : ℕ → U) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, L t (stateRollout f x₀ u t) (u t)) + φ (stateRollout f x₀ u T)

/-- Function-level definitional identity for `Dynamics.discreteBolzaCost`. -/
theorem discreteBolzaCost_def (L : ℕ → S → U → ℝ) (φ : S → ℝ) (f : ℕ → S → U → S) :
    discreteBolzaCost L φ f = fun x₀ u T ↦
      (∑ t ∈ Finset.range T, L t (stateRollout f x₀ u t) (u t)) +
        φ (stateRollout f x₀ u T) := rfl

@[simp, grind =] lemma discreteBolzaCost_apply (L : ℕ → S → U → ℝ) (φ : S → ℝ)
    (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) (T : ℕ) :
    discreteBolzaCost L φ f x₀ u T =
      (∑ t ∈ Finset.range T, L t (stateRollout f x₀ u t) (u t)) +
        φ (stateRollout f x₀ u T) := rfl

/-- At horizon `0`, `Dynamics.discreteBolzaCost` reduces to the terminal cost `φ x₀`. -/
lemma discreteBolzaCost_zero (L : ℕ → S → U → ℝ) (φ : S → ℝ) (f : ℕ → S → U → S)
    (x₀ : S) (u : ℕ → U) : discreteBolzaCost L φ f x₀ u 0 = φ x₀ := by
  simp [discreteBolzaCost_apply]

/-- Horizon-step identity for `Dynamics.discreteBolzaCost` from `T` to `T + 1`. -/
theorem discreteBolzaCost_succ (L : ℕ → S → U → ℝ) (φ : S → ℝ) (f : ℕ → S → U → S)
    (x₀ : S) (u : ℕ → U) (T : ℕ) :
    discreteBolzaCost L φ f x₀ u (T + 1) =
      (∑ t ∈ Finset.range T, L t (stateRollout f x₀ u t) (u t)) +
        L T (stateRollout f x₀ u T) (u T) + φ (f T (stateRollout f x₀ u T) (u T)) := by
  rw [discreteBolzaCost_apply, Finset.sum_range_succ, stateRollout_succ]

/-- **Causal congruence** of `Dynamics.discreteBolzaCost`: depends only on `L t`, `f t`, `u t`
for `t < T` and on `φ`. -/
theorem discreteBolzaCost_congr {L₁ L₂ : ℕ → S → U → ℝ} {φ : S → ℝ}
    {f₁ f₂ : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : ℕ → U} {T : ℕ}
    (hL : ∀ t < T, L₁ t = L₂ t) (hf : ∀ t < T, f₁ t = f₂ t) (hu : ∀ t < T, u₁ t = u₂ t) :
    discreteBolzaCost L₁ φ f₁ x₀ u₁ T = discreteBolzaCost L₂ φ f₂ x₀ u₂ T := by
  rw [discreteBolzaCost_apply, discreteBolzaCost_apply, stateRollout_congr hf hu]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  rw [hL t htT, hu t htT,
    stateRollout_congr (fun s hs ↦ hf s (lt_trans hs htT)) (fun s hs ↦ hu s (lt_trans hs htT))]

/-- Control-only causal congruence of `Dynamics.discreteBolzaCost` on `t < T`. -/
theorem discreteBolzaCost_congr_control {L : ℕ → S → U → ℝ} {φ : S → ℝ}
    {f : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : ℕ → U} {T : ℕ} (hu : ∀ t < T, u₁ t = u₂ t) :
    discreteBolzaCost L φ f x₀ u₁ T = discreteBolzaCost L φ f x₀ u₂ T :=
  discreteBolzaCost_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hu

private lemma stateRollout_update_eq_of_le (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U)
    (k : ℕ) (v : U) {t : ℕ} (ht : t ≤ k) :
    stateRollout f x₀ (Function.update u k v) t = stateRollout f x₀ u t :=
  stateRollout_congr_control fun _ hs ↦
    Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hs ht)) v u

end DiscreteBolzaCost

/-! ### 2. Backward Discrete Adjoint Recursion -/

section DiscreteAdjoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One backward step of the discrete adjoint equation: `p_t = L_x + p_{t+1} ∘ f_x`. -/
def discreteAdjointStep (Lx : StrongDual ℝ E) (fx : E →L[ℝ] E)
    (pNext : StrongDual ℝ E) : StrongDual ℝ E := Lx + pNext.comp fx

/-- Definitional identity for `Dynamics.discreteAdjointStep`. -/
theorem discreteAdjointStep_def (Lx : StrongDual ℝ E) (fx : E →L[ℝ] E) :
    discreteAdjointStep Lx fx = fun pNext ↦ Lx + pNext.comp fx := rfl

@[simp, grind =] lemma discreteAdjointStep_apply (Lx : StrongDual ℝ E) (fx : E →L[ℝ] E)
    (pNext : StrongDual ℝ E) : discreteAdjointStep Lx fx pNext = Lx + pNext.comp fx := rfl

/-- Backward discrete-time adjoint sequence on horizon `T`: `p t = pT` for `T ≤ t` and
`p t = Lx t + (p (t + 1)).comp (fx t)` for `t < T`. -/
def discreteAdjoint (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T t : ℕ) : StrongDual ℝ E :=
  Nat.rec pT (fun k pNext ↦ discreteAdjointStep (Lx (T - (k + 1))) (fx (T - (k + 1))) pNext)
    (T - t)

/-- Definitional identity for `Dynamics.discreteAdjoint`. -/
theorem discreteAdjoint_def (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) :
    discreteAdjoint Lx fx pT T = fun t ↦
      Nat.rec pT (fun k pNext ↦ discreteAdjointStep (Lx (T - (k + 1))) (fx (T - (k + 1))) pNext)
        (T - t) := rfl

/-- For `T ≤ t`, `Dynamics.discreteAdjoint` equals the terminal costate `pT`. -/
theorem discreteAdjoint_eq_terminal (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) {T t : ℕ} (ht : T ≤ t) :
    discreteAdjoint Lx fx pT T t = pT := by rw [discreteAdjoint, Nat.sub_eq_zero_of_le ht]; rfl

@[simp] lemma discreteAdjoint_self (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) : discreteAdjoint Lx fx pT T T = pT :=
  discreteAdjoint_eq_terminal Lx fx pT le_rfl

/-- Backward recursion step for `t < T`. -/
theorem discreteAdjoint_lt (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) {T t : ℕ} (ht : t < T) :
    discreteAdjoint Lx fx pT T t = Lx t + (discreteAdjoint Lx fx pT T (t + 1)).comp (fx t) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  have hback : T - ((T - (t + 1)) + 1) = t := by omega
  rw [discreteAdjoint, hsub]; dsimp only; rw [hback, discreteAdjointStep_apply]; rfl

/-- Predicate characterizing solutions of the backward discrete adjoint system on horizon `T`. -/
def IsDiscreteAdjoint (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) (p : ℕ → StrongDual ℝ E) : Prop :=
  p T = pT ∧ ∀ t < T, p t = Lx t + (p (t + 1)).comp (fx t)

/-- Definitional unfolding of `Dynamics.IsDiscreteAdjoint`. -/
theorem isDiscreteAdjoint_def (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) (p : ℕ → StrongDual ℝ E) :
    IsDiscreteAdjoint Lx fx pT T p =
      (p T = pT ∧ ∀ t < T, p t = Lx t + (p (t + 1)).comp (fx t)) := rfl

@[simp, grind =] lemma isDiscreteAdjoint_iff (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) (p : ℕ → StrongDual ℝ E) :
    IsDiscreteAdjoint Lx fx pT T p ↔
      p T = pT ∧ ∀ t < T, p t = Lx t + (p (t + 1)).comp (fx t) := Iff.rfl

/-- `Dynamics.discreteAdjoint` satisfies `Dynamics.IsDiscreteAdjoint`. -/
theorem isDiscreteAdjoint_discreteAdjoint (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) :
    IsDiscreteAdjoint Lx fx pT T (discreteAdjoint Lx fx pT T) :=
  ⟨discreteAdjoint_self Lx fx pT T, fun _ ht ↦ discreteAdjoint_lt Lx fx pT ht⟩

/-- **Uniqueness of discrete adjoints on `0 ≤ t ≤ T`**. -/
theorem IsDiscreteAdjoint.eq_discreteAdjoint {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E}
    {pT : StrongDual ℝ E} {T : ℕ} {p : ℕ → StrongDual ℝ E}
    (hp : IsDiscreteAdjoint Lx fx pT T p) {t : ℕ} (ht : t ≤ T) :
    p t = discreteAdjoint Lx fx pT T t := by
  obtain ⟨k, hk⟩ : ∃ k, t + k = T := ⟨T - t, Nat.add_sub_of_le ht⟩
  induction k generalizing t with
  | zero =>
    have htT : t = T := by omega
    subst htT; rw [hp.1, discreteAdjoint_self]
  | succ k ih =>
    have htlt : t < T := by omega
    rw [hp.2 t htlt, discreteAdjoint_lt Lx fx pT htlt, ih (by omega) (by omega)]

/-- State Fréchet derivative of `Dynamics.discreteHamiltonian`. -/
theorem hasFDerivAt_discreteHamiltonian_state {U : Type*}
    {L : ℕ → E → U → ℝ} {f : ℕ → E → U → E} {t : ℕ} {x : E} {u : U}
    {pNext Lx : StrongDual ℝ E} {fx : E →L[ℝ] E}
    (hL : HasFDerivAt (fun y ↦ L t y u) Lx x) (hf : HasFDerivAt (fun y ↦ f t y u) fx x) :
    HasFDerivAt (fun y ↦ discreteHamiltonian L f t y u pNext) (Lx + pNext.comp fx) x :=
  hL.add (pNext.hasFDerivAt.comp x hf)

/-- Along any trajectory with state derivatives `Lx t` and `fx t`, the discrete adjoint satisfies
`p t = fderiv ℝ (fun y ↦ discreteHamiltonian L f t y (u t) (p (t + 1))) (x t)` for `t < T`. -/
theorem fderiv_discreteHamiltonian_state_eq_discreteAdjoint {U : Type*}
    {L : ℕ → E → U → ℝ} {f : ℕ → E → U → E} {x : ℕ → E} {u : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E} {T t : ℕ} (ht : t < T)
    (hL : HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (x t))
    (hf : HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (x t)) :
    fderiv ℝ (fun y ↦ discreteHamiltonian L f t y (u t)
        (discreteAdjoint Lx fx pT T (t + 1))) (x t) =
      discreteAdjoint Lx fx pT T t := by
  rw [(hasFDerivAt_discreteHamiltonian_state hL hf).fderiv, discreteAdjoint_lt Lx fx pT ht]

/-- **Telescoping adjoint identity**:
`∑_{t < T} Lx_t(δx_t) + p_T(δx_T) = p_0(δx_0) + ∑_{t < T} p_{t+1}(δx_{t+1} - fx_t(δx_t))`. -/
theorem discreteAdjoint_telescoping (Lx : ℕ → StrongDual ℝ E) (fx : ℕ → E →L[ℝ] E)
    (pT : StrongDual ℝ E) (T : ℕ) (δx : ℕ → E) :
    (∑ t ∈ Finset.range T, Lx t (δx t)) + pT (δx T) =
      discreteAdjoint Lx fx pT T 0 (δx 0) +
        ∑ t ∈ Finset.range T,
          discreteAdjoint Lx fx pT T (t + 1) (δx (t + 1) - fx t (δx t)) := by
  let p := discreteAdjoint Lx fx pT T
  have hterm : ∀ t ∈ Finset.range T, Lx t (δx t) = p t (δx t) - p (t + 1) (fx t (δx t)) := by
    intro t ht
    have hp := congr_arg (fun φ : StrongDual ℝ E ↦ φ (δx t))
      (discreteAdjoint_lt Lx fx pT (Finset.mem_range.mp ht))
    simp only [add_apply, ContinuousLinearMap.comp_apply] at hp; linarith
  have htele : ∑ t ∈ Finset.range T, (p (t + 1) (δx (t + 1)) - p t (δx t)) =
      p T (δx T) - p 0 (δx 0) := Finset.sum_range_sub (fun t ↦ p t (δx t)) T
  have hsumRHS : ∑ t ∈ Finset.range T, p (t + 1) (δx (t + 1) - fx t (δx t)) =
      (∑ t ∈ Finset.range T, (p (t + 1) (δx (t + 1)) - p t (δx t))) +
        ∑ t ∈ Finset.range T, (p t (δx t) - p (t + 1) (fx t (δx t))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_sub]; ring
  rw [Finset.sum_congr rfl hterm, hsumRHS, htele,
    show p T = pT from discreteAdjoint_self Lx fx pT T]
  ring

end DiscreteAdjoint

/-! ### 3. Exact First-Order Control Sensitivity (Discrete Adjoint Method) -/

section ControlSensitivity
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Control Fréchet derivative of `Dynamics.discreteHamiltonian`. -/
theorem hasFDerivAt_discreteHamiltonian_control
    {L : ℕ → E → U → ℝ} {f : ℕ → E → U → E} {t : ℕ} {x : E} {u : U}
    {pNext : StrongDual ℝ E} {Lu : StrongDual ℝ U} {fu : U →L[ℝ] E}
    (hL : HasFDerivAt (fun v ↦ L t x v) Lu u) (hf : HasFDerivAt (fun v ↦ f t x v) fu u) :
    HasFDerivAt (fun v ↦ discreteHamiltonian L f t x v pNext) (Lu + pNext.comp fu) u :=
  hL.add (pNext.hasFDerivAt.comp u hf)

/-- **Exact single-step control sensitivity (discrete adjoint method)**: perturbing the control
only at step `k < T` differentiates `v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T`
at `u k` with Fréchet derivative `Lu + (p (k + 1)).comp fu`. -/
theorem hasFDerivAt_discreteBolzaCost_update
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {u : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E}
    {Lu : StrongDual ℝ U} {fu : U →L[ℝ] E} {T k : ℕ} (hk : k < T)
    (hLx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (stateRollout f x₀ u t))
    (hfx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (stateRollout f x₀ u t))
    (hLu : HasFDerivAt (fun v ↦ L k (stateRollout f x₀ u k) v) Lu (u k))
    (hfu : HasFDerivAt (fun v ↦ f k (stateRollout f x₀ u k) v) fu (u k))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ u T)) :
    HasFDerivAt (fun v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T)
      (Lu + (discreteAdjoint Lx fx pT T (k + 1)).comp fu) (u k) := by
  let x : ℕ → E := stateRollout f x₀ u
  let xPert : ℕ → U → E := fun t v ↦ stateRollout f x₀ (Function.update u k v) t
  have hxPert_at : ∀ t, xPert t (u k) = x t := fun t ↦ by
    simp only [xPert, x, Function.update_eq_self]
  let S : ℕ → U →L[ℝ] E := fun t ↦
    if t ≤ k then 0 else Nat.rec fu (fun m sm ↦ (fx (k + 1 + m)).comp sm) (t - (k + 1))
  have hS_le : ∀ t, t ≤ k → S t = 0 := fun t ht ↦ by simp [S, ht]
  have hS_k1 : S (k + 1) = fu := by simp [S]
  have hS_step : ∀ t, k < t → S (t + 1) = (fx t).comp (S t) := fun t ht ↦ by
    have hsub : t + 1 - (k + 1) = (t - (k + 1)) + 1 := by omega
    have hidx : k + 1 + (t - (k + 1)) = t := by omega
    simp only [S, not_le.mpr ht, show ¬ t + 1 ≤ k by omega, ↓reduceIte, hsub, hidx]
  have hxPert_deriv : ∀ t ≤ T, HasFDerivAt (xPert t) (S t) (u k) := by
    intro t ht
    induction t with
    | zero => rw [hS_le 0 (Nat.zero_le k)]; simpa [xPert] using hasFDerivAt_const x₀ (u k)
    | succ t ih =>
      rcases lt_trichotomy t k with hlt | rfl | hgt
      · have heq : xPert (t + 1) = fun _ ↦ x (t + 1) := funext fun v ↦
          stateRollout_update_eq_of_le f x₀ u k v (Nat.succ_le_of_lt hlt)
        rw [heq, hS_le (t + 1) (Nat.succ_le_of_lt hlt)]; exact hasFDerivAt_const (x (t + 1)) (u k)
      · have heq : xPert (t + 1) = fun v ↦ f t (x t) v := funext fun v ↦ by
          dsimp only [xPert]
          rw [stateRollout_succ, stateRollout_update_eq_of_le f x₀ u t v le_rfl,
            Function.update_self]
        rw [heq, hS_k1]; exact hfu
      · have heq : xPert (t + 1) = fun v ↦ f t (xPert t v) (u t) := funext fun v ↦ by
          dsimp only [xPert]; rw [stateRollout_succ, Function.update_of_ne (Nat.ne_of_gt hgt)]
        rw [heq, hS_step t hgt]
        have hf' : HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (xPert t (u k)) := by
          rw [hxPert_at t]; exact hfx t hgt (Nat.lt_of_succ_le ht)
        exact hf'.comp (u k) (ih (Nat.le_of_succ_le ht))
  have hterm_deriv : ∀ t ∈ Finset.range T,
      HasFDerivAt (fun v ↦ L t (xPert t v) (Function.update u k v t))
        (if t < k then 0 else if t = k then Lu else (Lx t).comp (S t)) (u k) := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    rcases lt_trichotomy t k with hlt | hEq | hgt
    · have heq : (fun v ↦ L t (xPert t v) (Function.update u k v t)) = fun _ ↦ L t (x t) (u t) :=
        funext fun v ↦ by
          dsimp only [xPert]
          rw [stateRollout_update_eq_of_le f x₀ u k v hlt.le,
            Function.update_of_ne (Nat.ne_of_lt hlt)]
      rw [heq, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]; exact hasFDerivAt_const _ (u k)
    · subst hEq
      have heq : (fun v ↦ L t (xPert t v) (Function.update u t v t)) = fun v ↦ L t (x t) v :=
        funext fun v ↦ by
          dsimp only [xPert]
          rw [stateRollout_update_eq_of_le f x₀ u t v le_rfl, Function.update_self]
      rw [heq, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl t)),
        ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]; exact hLu
    · have heq :
          (fun v ↦ L t (xPert t v) (Function.update u k v t)) = fun v ↦ L t (xPert t v) (u t) :=
        funext fun v ↦ by rw [Function.update_of_ne (Nat.ne_of_gt hgt)]
      rw [heq, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hgt.le)),
        ite_eq_right_iff.mpr (fun he ↦ absurd he (Nat.ne_of_gt hgt))]
      have hL' : HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (xPert t (u k)) := by
        rw [hxPert_at t]; exact hLx t hgt htT
      exact hL'.comp (u k) (hxPert_deriv t htT.le)
  have hφ_deriv : HasFDerivAt (fun v ↦ φ (xPert T v)) (pT.comp (S T)) (u k) :=
    (by rw [hxPert_at T]; exact hφ : HasFDerivAt φ pT (xPert T (u k))).comp (u k)
      (hxPert_deriv T le_rfl)
  have hD_eq : Lu + (discreteAdjoint Lx fx pT T (k + 1)).comp fu =
      (∑ t ∈ Finset.range T, if t < k then 0 else if t = k then Lu else (Lx t).comp (S t)) +
        pT.comp (S T) := by
    ext w
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply]
    have htele := discreteAdjoint_telescoping Lx fx pT T (fun t ↦ S t w)
    have hS0 : S 0 w = 0 := by rw [hS_le 0 (Nat.zero_le k)]; rfl
    have hsum_diff : ∑ t ∈ Finset.range T,
        discreteAdjoint Lx fx pT T (t + 1) (S (t + 1) w - fx t (S t w)) =
        discreteAdjoint Lx fx pT T (k + 1) (fu w) := by
      rw [Finset.sum_eq_single k]
      · rw [hS_k1, hS_le k le_rfl]; simp
      · intro t _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hS_le (t + 1) (Nat.succ_le_of_lt hlt), hS_le t hlt.le]; simp
        · rw [hS_step t hgt]; simp
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot
    have hsum_split : ∑ t ∈ Finset.range T,
        (if t < k then (0 : StrongDual ℝ U) else if t = k then Lu else (Lx t).comp (S t)) w =
        Lu w + ∑ t ∈ Finset.range T, Lx t (S t w) := by
      have hLzero : ∀ t ≤ k, Lx t (S t w) = 0 := fun t ht ↦ by rw [hS_le t ht]; simp
      have hite : ∀ t ∈ Finset.range T,
          (if t < k then (0 : StrongDual ℝ U) else if t = k then Lu else (Lx t).comp (S t)) w =
          (if t = k then Lu w else 0) + Lx t (S t w) := fun t _ ↦ by
        rcases lt_trichotomy t k with hlt | rfl | hgt
        · simp [hlt, hlt.ne, hLzero t hlt.le]
        · simp [hLzero t le_rfl]
        · simp [not_lt.mpr hgt.le, Nat.ne_of_gt hgt]
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_range.mpr hk) hn)]
    rw [hS0, map_zero, zero_add, hsum_diff] at htele; rw [hsum_split]; linarith
  rw [hD_eq]
  exact (HasFDerivAt.fun_sum hterm_deriv).add hφ_deriv

/-- Identification of the Fréchet derivative of the single-step perturbed Bolza cost with
`fderiv ℝ (fun v ↦ discreteHamiltonian L f k (x k) v (p (k + 1))) (u k)`. -/
theorem fderiv_discreteBolzaCost_update_eq_fderiv_discreteHamiltonian
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {u : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E}
    {Lu : StrongDual ℝ U} {fu : U →L[ℝ] E} {T k : ℕ} (hk : k < T)
    (hLx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (stateRollout f x₀ u t))
    (hfx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (stateRollout f x₀ u t))
    (hLu : HasFDerivAt (fun v ↦ L k (stateRollout f x₀ u k) v) Lu (u k))
    (hfu : HasFDerivAt (fun v ↦ f k (stateRollout f x₀ u k) v) fu (u k))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ u T)) :
    fderiv ℝ (fun v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T) (u k) =
      fderiv ℝ (fun v ↦ discreteHamiltonian L f k (stateRollout f x₀ u k) v
        (discreteAdjoint Lx fx pT T (k + 1))) (u k) := by
  rw [(hasFDerivAt_discreteBolzaCost_update hk hLx hfx hLu hfu hφ).fderiv,
    (hasFDerivAt_discreteHamiltonian_control hLu hfu).fderiv]

/-- **Scalar-control specialization (`U = ℝ`)** of single-step Bolza sensitivity. -/
theorem hasDerivAt_discreteBolzaCost_update
    {L : ℕ → E → ℝ → ℝ} {φ : E → ℝ} {f : ℕ → E → ℝ → E} {x₀ : E} {u : ℕ → ℝ}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E}
    {Lu' : ℝ} {fu' : E} {T k : ℕ} (hk : k < T)
    (hLx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (stateRollout f x₀ u t))
    (hfx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (stateRollout f x₀ u t))
    (hLu : HasDerivAt (fun v ↦ L k (stateRollout f x₀ u k) v) Lu' (u k))
    (hfu : HasDerivAt (fun v ↦ f k (stateRollout f x₀ u k) v) fu' (u k))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ u T)) :
    HasDerivAt (fun v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T)
      (deriv (fun v ↦ discreteHamiltonian L f k (stateRollout f x₀ u k) v
        (discreteAdjoint Lx fx pT T (k + 1))) (u k)) (u k) := by
  let pNext := discreteAdjoint Lx fx pT T (k + 1)
  have hF := hasFDerivAt_discreteBolzaCost_update hk hLx hfx hLu.hasFDerivAt hfu.hasFDerivAt hφ
  have hHF := hasFDerivAt_discreteHamiltonian_control (pNext := pNext)
    hLu.hasFDerivAt hfu.hasFDerivAt
  rw [hHF.hasDerivAt.deriv]; exact hF.hasDerivAt

end ControlSensitivity

/-! ### 4. Joint Finite-Horizon Control Sensitivity -/

section ExtendFinControl
variable {U : Type*} [Zero U]

/-- Zero-padded extension of a finite-horizon control tuple `u : Fin T → U` to `ℕ → U`. -/
def extendFinControl {T : ℕ} (u : Fin T → U) (t : ℕ) : U :=
  if h : t < T then u ⟨t, h⟩ else 0

/-- Function-level definitional identity for `Dynamics.extendFinControl`. -/
theorem extendFinControl_def {T : ℕ} (u : Fin T → U) :
    extendFinControl u = fun t ↦ if h : t < T then u ⟨t, h⟩ else 0 := rfl

@[simp, grind =] lemma extendFinControl_apply_of_lt {T : ℕ} (u : Fin T → U) {t : ℕ} (ht : t < T) :
    extendFinControl u t = u ⟨t, ht⟩ := by simp [extendFinControl, ht]

@[simp, grind =] lemma extendFinControl_apply_of_ge {T : ℕ} (u : Fin T → U) {t : ℕ} (ht : T ≤ t) :
    extendFinControl u t = 0 := by simp [extendFinControl, Nat.not_lt.mpr ht]

/-- Updating `u : Fin T → U` at `k : Fin T` commutes with `Dynamics.extendFinControl` on `t < T`. -/
lemma extendFinControl_update_eq_of_lt {T : ℕ} (u : Fin T → U)
    (k : Fin T) (v : U) {t : ℕ} (ht : t < T) :
    extendFinControl (Function.update u k v) t =
        Function.update (extendFinControl u) k.val v t := by
  rw [extendFinControl_apply_of_lt _ ht]
  by_cases htk : t = k.val
  · rw [show (⟨t, ht⟩ : Fin T) = k from Fin.ext htk, Function.update_self, htk,
      Function.update_self]
  · have hfin : (⟨t, ht⟩ : Fin T) ≠ k := fun h ↦ htk (congr_arg Fin.val h)
    rw [Function.update_of_ne hfin, Function.update_of_ne htk, extendFinControl_apply_of_lt _ ht]

end ExtendFinControl

section JointControlSensitivity
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Linearized state sensitivity map `δu ↦ δx_t` on `Fin T → U` driven by `(fx, fu)` with
`δx_0 = 0` and `δx_{t+1} = fx t (δx_t) + fu t (δu_t)` for `t < T`. -/
def stateRolloutFDeriv (fx : ℕ → E →L[ℝ] E) (fu : ℕ → U →L[ℝ] E) (T : ℕ) :
    ℕ → (Fin T → U) →L[ℝ] E
  | 0 => 0
  | t + 1 =>
    if h : t < T then
      (fx t).comp (stateRolloutFDeriv fx fu T t) +
        (fu t).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) ⟨t, h⟩)
    else 0

@[simp, grind =] lemma stateRolloutFDeriv_zero (fx : ℕ → E →L[ℝ] E) (fu : ℕ → U →L[ℝ] E) (T : ℕ) :
    stateRolloutFDeriv fx fu T 0 = 0 := rfl

/-- One-step recursion for `Dynamics.stateRolloutFDeriv` when `t < T`. -/
theorem stateRolloutFDeriv_succ_of_lt (fx : ℕ → E →L[ℝ] E) (fu : ℕ → U →L[ℝ] E)
    {T t : ℕ} (ht : t < T) :
    stateRolloutFDeriv fx fu T (t + 1) =
      (fx t).comp (stateRolloutFDeriv fx fu T t) +
        (fu t).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) ⟨t, ht⟩) := by
  simp [stateRolloutFDeriv, ht]

/-- **Joint control-sequence Fréchet derivative of `stateRollout`** on `Fin T → U`. -/
theorem hasFDerivAt_stateRollout_fin
    {f : ℕ → E → U → E} {x₀ : E} {T : ℕ} {u : Fin T → U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E}
    (hf : ∀ t : Fin T,
      HasFDerivAt (fun p : E × U ↦ f t.val p.1 p.2) ((fx t.val).coprod (fu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    {t : ℕ} (ht : t ≤ T) :
    HasFDerivAt (fun w : Fin T → U ↦ stateRollout f x₀ (extendFinControl w) t)
      (stateRolloutFDeriv fx fu T t) u := by
  induction t with
  | zero => simpa [stateRolloutFDeriv_zero] using hasFDerivAt_const x₀ u
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    let k : Fin T := ⟨t, htT⟩
    have hstep : (fun w : Fin T → U ↦ stateRollout f x₀ (extendFinControl w) (t + 1)) =
        (fun p : E × U ↦ f t p.1 p.2) ∘
          (fun w : Fin T → U ↦ (stateRollout f x₀ (extendFinControl w) t, w k)) :=
      funext fun w ↦ by simp [stateRollout_succ, extendFinControl_apply_of_lt _ htT, k]
    rw [hstep, stateRolloutFDeriv_succ_of_lt fx fu htT]
    have hpair := (ih (Nat.le_of_succ_le ht)).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k).hasFDerivAt
    have hlin : (fx t).comp (stateRolloutFDeriv fx fu T t) +
        (fu t).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k) =
        ((fx k.val).coprod (fu k.val)).comp ((stateRolloutFDeriv fx fu T t).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k)) := by ext w; simp [k]
    rw [hlin]; exact (hf k).comp u hpair

/-- **Strict Fréchet differentiability of `stateRollout`** with respect to `u : Fin T → U`. -/
theorem hasStrictFDerivAt_stateRollout_fin
    {f : ℕ → E → U → E} {x₀ : E} {T : ℕ} {u : Fin T → U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E}
    (hf : ∀ t : Fin T,
      HasStrictFDerivAt (fun p : E × U ↦ f t.val p.1 p.2) ((fx t.val).coprod (fu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    {t : ℕ} (ht : t ≤ T) :
    HasStrictFDerivAt (fun w : Fin T → U ↦ stateRollout f x₀ (extendFinControl w) t)
      (stateRolloutFDeriv fx fu T t) u := by
  induction t with
  | zero => simpa [stateRolloutFDeriv_zero] using hasStrictFDerivAt_const x₀ u
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    let k : Fin T := ⟨t, htT⟩
    have hstep : (fun w : Fin T → U ↦ stateRollout f x₀ (extendFinControl w) (t + 1)) =
        (fun p : E × U ↦ f t p.1 p.2) ∘
          (fun w : Fin T → U ↦ (stateRollout f x₀ (extendFinControl w) t, w k)) :=
      funext fun w ↦ by simp [stateRollout_succ, extendFinControl_apply_of_lt _ htT, k]
    rw [hstep, stateRolloutFDeriv_succ_of_lt fx fu htT]
    have hpair := (ih (Nat.le_of_succ_le ht)).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k).hasStrictFDerivAt
    have hlin : (fx t).comp (stateRolloutFDeriv fx fu T t) +
        (fu t).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k) =
        ((fx k.val).coprod (fu k.val)).comp ((stateRolloutFDeriv fx fu T t).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k)) := by ext w; simp [k]
    rw [hlin]; exact (hf k).comp u hpair

/-- **Joint finite-horizon Bolza Fréchet derivative** on `Fin T → U`:
`D J_T u δu = ∑ k : Fin T, (Lu k + (p (k + 1)).comp (fu k)) (δu k)`. -/
theorem hasFDerivAt_discreteBolzaCost_fin
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {T : ℕ} {u : Fin T → U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E} {pT : StrongDual ℝ E}
    (hL : ∀ t : Fin T,
      HasFDerivAt (fun p : E × U ↦ L t.val p.1 p.2) ((Lx t.val).coprod (Lu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hf : ∀ t : Fin T,
      HasFDerivAt (fun p : E × U ↦ f t.val p.1 p.2) ((fx t.val).coprod (fu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ (extendFinControl u) T)) :
    HasFDerivAt (fun w : Fin T → U ↦ discreteBolzaCost L φ f x₀ (extendFinControl w) T)
      (∑ k : Fin T,
        (Lu k.val + (discreteAdjoint Lx fx pT T (k.val + 1)).comp (fu k.val)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k)) u := by
  have hx : ∀ t ≤ T,
      HasFDerivAt (fun w : Fin T → U ↦ stateRollout f x₀ (extendFinControl w) t)
        (stateRolloutFDeriv fx fu T t) u := fun t ht ↦ hasFDerivAt_stateRollout_fin hf ht
  have hterm : ∀ k : Fin T,
      HasFDerivAt
        (fun w : Fin T → U ↦ L k.val (stateRollout f x₀ (extendFinControl w) k.val) (w k))
        ((Lx k.val).comp (stateRolloutFDeriv fx fu T k.val) +
          (Lu k.val).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k)) u := by
    intro k
    have hpair := (hx k.val k.isLt.le).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k).hasFDerivAt
    have hlin : (Lx k.val).comp (stateRolloutFDeriv fx fu T k.val) +
        (Lu k.val).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k) =
        ((Lx k.val).coprod (Lu k.val)).comp ((stateRolloutFDeriv fx fu T k.val).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k)) := by ext w; simp
    rw [hlin]; exact (hL k).comp u hpair
  have hsum_fin := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin T))) fun k _ ↦ hterm k
  have hBolza_eq : (fun w : Fin T → U ↦ discreteBolzaCost L φ f x₀ (extendFinControl w) T) =
      fun w : Fin T → U ↦
        (∑ k : Fin T, L k.val (stateRollout f x₀ (extendFinControl w) k.val) (w k)) +
          φ (stateRollout f x₀ (extendFinControl w) T) := funext fun w ↦ by
    rw [discreteBolzaCost_apply]; congr 1; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [extendFinControl_apply_of_lt _ k.isLt]
  rw [hBolza_eq]
  have hD_eq : ∑ k : Fin T,
      (Lu k.val + (discreteAdjoint Lx fx pT T (k.val + 1)).comp (fu k.val)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k) =
      (∑ k : Fin T,
        ((Lx k.val).comp (stateRolloutFDeriv fx fu T k.val) +
          (Lu k.val).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k))) +
        pT.comp (stateRolloutFDeriv fx fu T T) := by
    ext δu
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.proj_apply]
    have htele := discreteAdjoint_telescoping Lx fx pT T (fun t ↦ stateRolloutFDeriv fx fu T t δu)
    rw [stateRolloutFDeriv_zero, zero_apply, map_zero, zero_add] at htele
    have hdiff : ∑ t ∈ Finset.range T,
        discreteAdjoint Lx fx pT T (t + 1)
          (stateRolloutFDeriv fx fu T (t + 1) δu - fx t (stateRolloutFDeriv fx fu T t δu)) =
        ∑ k : Fin T, discreteAdjoint Lx fx pT T (k.val + 1) (fu k.val (δu k)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [stateRolloutFDeriv_succ_of_lt fx fu k.isLt]; simp
    rw [hdiff] at htele
    have hLx_fin : ∑ k : Fin T, Lx k.val (stateRolloutFDeriv fx fu T k.val δu) =
        ∑ t ∈ Finset.range T, Lx t (stateRolloutFDeriv fx fu T t δu) :=
      Fin.sum_univ_eq_sum_range (fun t ↦ Lx t (stateRolloutFDeriv fx fu T t δu)) T
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hLx_fin]; linarith
  rw [hD_eq]
  exact hsum_fin.add (hφ.comp u (hx T le_rfl))

end JointControlSensitivity

/-! ### 5. Discrete Pontryagin / Euler–Lagrange Necessary Conditions -/

section DiscretePontryagin
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Unconstrained discrete Pontryagin / Euler–Lagrange stationarity**: if `u k` is a local
minimizer of `v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T` for `k < T`, then
`fderiv ℝ (fun v ↦ discreteHamiltonian L f k (x k) v (p (k + 1))) (u k) = 0`. -/
theorem fderiv_discreteHamiltonian_control_eq_zero_of_isLocalMin
    {L : ℕ → E → U → ℝ} {φ : E → ℝ} {f : ℕ → E → U → E} {x₀ : E} {u : ℕ → U}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E}
    {Lu : StrongDual ℝ U} {fu : U →L[ℝ] E} {T k : ℕ} (hk : k < T)
    (hmin : IsLocalMin (fun v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T) (u k))
    (hLx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (stateRollout f x₀ u t))
    (hfx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (stateRollout f x₀ u t))
    (hLu : HasFDerivAt (fun v ↦ L k (stateRollout f x₀ u k) v) Lu (u k))
    (hfu : HasFDerivAt (fun v ↦ f k (stateRollout f x₀ u k) v) fu (u k))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ u T)) :
    fderiv ℝ (fun v ↦ discreteHamiltonian L f k (stateRollout f x₀ u k) v
      (discreteAdjoint Lx fx pT T (k + 1))) (u k) = 0 := by
  rw [← fderiv_discreteBolzaCost_update_eq_fderiv_discreteHamiltonian hk hLx hfx hLu hfu hφ]
  exact hmin.fderiv_eq_zero

/-- **Scalar unconstrained discrete Pontryagin / Euler–Lagrange stationarity (`U = ℝ`)**. -/
theorem deriv_discreteHamiltonian_control_eq_zero_of_isLocalMin
    {L : ℕ → E → ℝ → ℝ} {φ : E → ℝ} {f : ℕ → E → ℝ → E} {x₀ : E} {u : ℕ → ℝ}
    {Lx : ℕ → StrongDual ℝ E} {fx : ℕ → E →L[ℝ] E} {pT : StrongDual ℝ E}
    {Lu' : ℝ} {fu' : E} {T k : ℕ} (hk : k < T)
    (hmin : IsLocalMin (fun v ↦ discreteBolzaCost L φ f x₀ (Function.update u k v) T) (u k))
    (hLx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (stateRollout f x₀ u t))
    (hfx : ∀ t, k < t → t < T →
      HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (stateRollout f x₀ u t))
    (hLu : HasDerivAt (fun v ↦ L k (stateRollout f x₀ u k) v) Lu' (u k))
    (hfu : HasDerivAt (fun v ↦ f k (stateRollout f x₀ u k) v) fu' (u k))
    (hφ : HasFDerivAt φ pT (stateRollout f x₀ u T)) :
    deriv (fun v ↦ discreteHamiltonian L f k (stateRollout f x₀ u k) v
      (discreteAdjoint Lx fx pT T (k + 1))) (u k) = 0 :=
  hmin.hasDerivAt_eq_zero (hasDerivAt_discreteBolzaCost_update hk hLx hfx hLu hfu hφ)

/-- **Terminal-inequality constrained discrete Pontryagin necessary conditions (KKT form)**:
if `u : Fin T → U` (with `CompleteSpace U`) is a local minimizer of
`w ↦ discreteBolzaCost L 0 f x₀ (extendFinControl w) T` on `{w | g (x_T(w)) ≤ c}` under joint
differentiability of `L`, strict differentiability of `f` and `g`, and regularity
(`g (x_T(u)) < c` or nonzero terminal constraint derivative), then there exists `μ ≥ 0` with
`μ * (g (x_T(u)) - c) = 0` such that along `p = discreteAdjoint Lx fx (μ • g') T`,
`fderiv ℝ (fun v ↦ discreteHamiltonian L f k (x k) v (p (k + 1))) (u k) = 0` for all `k`. -/
theorem exists_discreteAdjoint_terminal_ineq_of_isLocalMinOn [CompleteSpace U]
    {L : ℕ → E → U → ℝ} {f : ℕ → E → U → E} {g : E → ℝ} {x₀ : E} {c : ℝ} {T : ℕ} {u : Fin T → U}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ U}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → U →L[ℝ] E} {g' : StrongDual ℝ E}
    (hfeas : g (stateRollout f x₀ (extendFinControl u) T) ≤ c)
    (hmin : IsLocalMinOn
      (fun w : Fin T → U ↦ discreteBolzaCost L (fun _ ↦ 0) f x₀ (extendFinControl w) T)
      {w : Fin T → U | g (stateRollout f x₀ (extendFinControl w) T) ≤ c} u)
    (hL : ∀ t : Fin T,
      HasFDerivAt (fun p : E × U ↦ L t.val p.1 p.2) ((Lx t.val).coprod (Lu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hf : ∀ t : Fin T,
      HasStrictFDerivAt (fun p : E × U ↦ f t.val p.1 p.2) ((fx t.val).coprod (fu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hg : HasStrictFDerivAt g g' (stateRollout f x₀ (extendFinControl u) T))
    (hreg : g (stateRollout f x₀ (extendFinControl u) T) < c ∨
      g'.comp (stateRolloutFDeriv fx fu T T) ≠ 0) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ * (g (stateRollout f x₀ (extendFinControl u) T) - c) = 0 ∧
      ∀ k : Fin T,
        fderiv ℝ (fun v ↦ discreteHamiltonian L f k.val
          (stateRollout f x₀ (extendFinControl u) k.val) v
          (discreteAdjoint Lx fx (μ • g') T (k.val + 1))) (u k) = 0 := by
  classical
  let G : (Fin T → U) → ℝ := fun w ↦ c - g (stateRollout f x₀ (extendFinControl w) T)
  let P : Optimization.NonlinearProgram (Fin T → U) Empty Unit :=
    ⟨fun w ↦ discreteBolzaCost L (fun _ ↦ 0) f x₀ (extendFinControl w) T, Empty.elim, fun _ ↦ G⟩
  have hPfeas : P.IsFeasible u := ⟨fun e ↦ e.elim, fun _ ↦ sub_nonneg.mpr hfeas⟩
  have hPset : P.feasibleSet =
      {w : Fin T → U | g (stateRollout f x₀ (extendFinControl w) T) ≤ c} := by
    ext w
    simp [P, G, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff, sub_nonneg]
  have hJ_fderiv := hasFDerivAt_discreteBolzaCost_fin hL (fun t ↦ (hf t).hasFDerivAt)
    (hasFDerivAt_const (0 : ℝ) (stateRollout f x₀ (extendFinControl u) T))
  have hxT_strict := hasStrictFDerivAt_stateRollout_fin hf (le_refl T)
  have hG_strict : HasStrictFDerivAt G (-(g'.comp (stateRolloutFDeriv fx fu T T))) u := by
    simpa [G] using (hasStrictFDerivAt_const c u).fun_sub (hg.comp u hxT_strict)
  have hG_fderiv_eq : fderiv ℝ G u = -(g'.comp (stateRolloutFDeriv fx fu T T)) :=
    hG_strict.hasFDerivAt.fderiv
  have hPlicq : P.HasLICQ u := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero u]
    intro μ lam hzero hsum
    refine ⟨funext fun e ↦ e.elim, funext fun j ↦ ?_⟩
    cases j
    rcases hreg with hlt | hne
    · exact hzero () (by
        simp [P, G, Optimization.NonlinearProgram.mem_activeSet_iff, sub_eq_zero, ne_of_gt hlt])
    · have hsum' : lam () • fderiv ℝ G u = 0 := by simpa [P] using hsum
      exact (smul_eq_zero.mp hsum').resolve_right (by rw [hG_fderiv_eq]; exact neg_ne_zero.mpr hne)
  obtain ⟨_, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hPfeas
    (by rwa [hPset]) hJ_fderiv.differentiableAt (fun e ↦ e.elim)
    (fun _ ↦ by simpa [P, hG_fderiv_eq] using hG_strict) hPlicq
  let μ : ℝ := lam ()
  have hμ_slack : μ * (g (stateRollout f x₀ (extendFinControl u) T) - c) = 0 := by
    have hcs : μ * (c - g (stateRollout f x₀ (extendFinControl u) T)) = 0 := hkkt.compl_slackness ()
    linarith
  have hstat : fderiv ℝ P.obj u + μ • (g'.comp (stateRolloutFDeriv fx fu T T)) = 0 := by
    have hs := hkkt.stationarity
    simp only [P, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, hG_fderiv_eq, smul_neg, sub_neg_eq_add] at hs
    exact hs
  have hBolza_μ := hasFDerivAt_discreteBolzaCost_fin (φ := fun y ↦ μ * g y) hL
    (fun t ↦ (hf t).hasFDerivAt) (hg.hasFDerivAt.const_mul μ)
  have hsum_zero : ∑ k : Fin T,
      (Lu k.val + (discreteAdjoint Lx fx (μ • g') T (k.val + 1)).comp (fu k.val)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ U) k) = 0 := by
    have hBolza_eq : (fun w : Fin T → U ↦
        discreteBolzaCost L (fun y ↦ μ * g y) f x₀ (extendFinControl w) T) =
        fun w : Fin T → U ↦ P.obj w + μ * g (stateRollout f x₀ (extendFinControl w) T) :=
      funext fun w ↦ by simp [P, discreteBolzaCost_apply]
    have hsum_fderiv : HasFDerivAt
        (fun w : Fin T → U ↦ P.obj w + μ * g (stateRollout f x₀ (extendFinControl w) T))
        (fderiv ℝ P.obj u + μ • (g'.comp (stateRolloutFDeriv fx fu T T))) u :=
      hJ_fderiv.differentiableAt.hasFDerivAt.add (by
        simpa [Function.comp_def, ContinuousLinearMap.smul_comp] using
          (hg.hasFDerivAt.const_mul μ).comp u hxT_strict.hasFDerivAt)
    rw [hBolza_eq] at hBolza_μ
    rw [hBolza_μ.unique hsum_fderiv, hstat]
  refine ⟨μ, hkkt.2.1 (), hμ_slack, fun k ↦ ?_⟩
  have hin : HasFDerivAt (fun v : U ↦ (stateRollout f x₀ (extendFinControl u) k.val, v))
      (ContinuousLinearMap.inr ℝ E U) (u k) := (hasFDerivAt_const _ (u k)).prodMk (hasFDerivAt_id _)
  have hLu_k : HasFDerivAt
      (fun v ↦ L k.val (stateRollout f x₀ (extendFinControl u) k.val) v) (Lu k.val) (u k) := by
    rw [show Lu k.val = ((Lx k.val).coprod (Lu k.val)).comp (ContinuousLinearMap.inr ℝ E U) by
      ext v; simp]
    exact (hL k).comp (u k) hin
  have hfu_k : HasFDerivAt
      (fun v ↦ f k.val (stateRollout f x₀ (extendFinControl u) k.val) v) (fu k.val) (u k) := by
    rw [show fu k.val = ((fx k.val).coprod (fu k.val)).comp (ContinuousLinearMap.inr ℝ E U) by
      ext v; simp]
    exact (hf k).hasFDerivAt.comp (u k) hin
  rw [(hasFDerivAt_discreteHamiltonian_control hLu_k hfu_k).fderiv]
  ext v
  have heval := congr_arg (fun φ : StrongDual ℝ (Fin T → U) ↦ φ (Pi.single k v)) hsum_zero
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, zero_apply] at heval
  rw [Finset.sum_eq_single k] at heval
  · simpa [Pi.single_eq_same] using heval
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · exact fun hnot ↦ absurd (Finset.mem_univ k) hnot

/-- **Scalar-control (`U = ℝ`) specialization of terminal-inequality constrained discrete
Pontryagin necessary conditions**. -/
theorem exists_discreteAdjoint_terminal_ineq_scalar_of_isLocalMinOn
    {L : ℕ → E → ℝ → ℝ} {f : ℕ → E → ℝ → E} {g : E → ℝ} {x₀ : E} {c : ℝ} {T : ℕ} {u : Fin T → ℝ}
    {Lx : ℕ → StrongDual ℝ E} {Lu : ℕ → StrongDual ℝ ℝ}
    {fx : ℕ → E →L[ℝ] E} {fu : ℕ → ℝ →L[ℝ] E} {g' : StrongDual ℝ E}
    (hfeas : g (stateRollout f x₀ (extendFinControl u) T) ≤ c)
    (hmin : IsLocalMinOn
      (fun w : Fin T → ℝ ↦ discreteBolzaCost L (fun _ ↦ 0) f x₀ (extendFinControl w) T)
      {w : Fin T → ℝ | g (stateRollout f x₀ (extendFinControl w) T) ≤ c} u)
    (hL : ∀ t : Fin T,
      HasFDerivAt (fun p : E × ℝ ↦ L t.val p.1 p.2) ((Lx t.val).coprod (Lu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hf : ∀ t : Fin T,
      HasStrictFDerivAt (fun p : E × ℝ ↦ f t.val p.1 p.2) ((fx t.val).coprod (fu t.val))
        (stateRollout f x₀ (extendFinControl u) t.val, u t))
    (hg : HasStrictFDerivAt g g' (stateRollout f x₀ (extendFinControl u) T))
    (hreg : g (stateRollout f x₀ (extendFinControl u) T) < c ∨
      g'.comp (stateRolloutFDeriv fx fu T T) ≠ 0) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ * (g (stateRollout f x₀ (extendFinControl u) T) - c) = 0 ∧
      ∀ k : Fin T,
        deriv (fun v ↦ discreteHamiltonian L f k.val
          (stateRollout f x₀ (extendFinControl u) k.val) v
          (discreteAdjoint Lx fx (μ • g') T (k.val + 1))) (u k) = 0 := by
  obtain ⟨μ, hμ, hcs, hstat⟩ :=
    exists_discreteAdjoint_terminal_ineq_of_isLocalMinOn hfeas hmin hL hf hg hreg
  refine ⟨μ, hμ, hcs, fun k ↦ ?_⟩
  simpa [fderiv_eq_deriv_mul] using congr_arg (fun φ : StrongDual ℝ ℝ ↦ φ (1 : ℝ)) (hstat k)

end DiscretePontryagin

/-! ### 6. Coordinate-Space Partial-Derivative Characterization -/

section CoordinateAdjoint
variable {ι U : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coordinate partial-derivative adjoint equation**: on `E = ι → ℝ`, evaluating the discrete
adjoint `p t` on `Pi.single i 1` equals the partial derivative
`∂H(t, ·, u t, p (t + 1))/∂x_i` at `x t` for every `t < T`. -/
theorem discreteAdjoint_single_eq_deriv_discreteHamiltonian
    {L : ℕ → (ι → ℝ) → U → ℝ} {f : ℕ → (ι → ℝ) → U → (ι → ℝ)}
    {x : ℕ → (ι → ℝ)} {u : ℕ → U}
    {Lx : ℕ → StrongDual ℝ (ι → ℝ)} {fx : ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {pT : StrongDual ℝ (ι → ℝ)} {T t : ℕ} (ht : t < T) (i : ι)
    (hL : HasFDerivAt (fun y ↦ L t y (u t)) (Lx t) (x t))
    (hf : HasFDerivAt (fun y ↦ f t y (u t)) (fx t) (x t)) :
    discreteAdjoint Lx fx pT T t (Pi.single i (1 : ℝ)) =
      deriv (fun s : ℝ ↦
        discreteHamiltonian L f t (Function.update (x t) i s) (u t)
          (discreteAdjoint Lx fx pT T (t + 1))) (x t i) := by
  have hH : HasFDerivAt
      (fun y : ι → ℝ ↦ discreteHamiltonian L f t y (u t) (discreteAdjoint Lx fx pT T (t + 1)))
      (discreteAdjoint Lx fx pT T t) (x t) := by
    rw [discreteAdjoint_lt Lx fx pT ht]; exact hasFDerivAt_discreteHamiltonian_state hL hf
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update (x t) i s) (Pi.single i (1 : ℝ)) (x t i) := by
    have h := (hasFDerivAt_update (x t) (i := i) (x t i)).hasDerivAt
    convert h using 1; ext j; by_cases hji : j = i <;> simp [hji]
  have hH' : HasFDerivAt
      (fun y : ι → ℝ ↦ discreteHamiltonian L f t y (u t) (discreteAdjoint Lx fx pT T (t + 1)))
      (discreteAdjoint Lx fx pT T t) (Function.update (x t) i (x t i)) := by simpa using hH
  exact (hH'.comp_hasDerivAt (x t i) hupd).deriv.symm

end CoordinateAdjoint

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity 2-step scalar LQ witness**: for `f _ x u = x + u`, `L _ x u = u^2`,
`φ x = (x - 1)^2`, `x₀ = 0`, and `T = 2`, the control `u* = (1/3, 1/3, 0, ...)` produces
terminal state `2/3`, constant adjoint `p_t = (-2/3) • id`, satisfies `deriv_u H = 0` at
`k = 0, 1`, and is the global minimizer with value `1/3`. -/
theorem twoStepLQ_discreteAdjoint_and_globalMin :
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x u ↦ x + u
    let L : ℕ → ℝ → ℝ → ℝ := fun _ _ u ↦ u ^ 2
    let φ : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let uStar : ℕ → ℝ := fun t ↦ if t < 2 then (1 / 3 : ℝ) else 0
    let pT : StrongDual ℝ ℝ := (-2 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let p := discreteAdjoint (fun _ ↦ (0 : StrongDual ℝ ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) pT 2
    stateRollout f 0 uStar 2 = 2 / 3 ∧
    discreteBolzaCost L φ f 0 uStar 2 = 1 / 3 ∧
    (∀ k < 2, p (k + 1) 1 = -2 / 3) ∧
    (∀ k < 2,
      deriv (fun v ↦ discreteHamiltonian L f k (stateRollout f 0 uStar k) v (p (k + 1)))
        (uStar k) = 0) ∧
    (∀ u : ℕ → ℝ, discreteBolzaCost L φ f 0 uStar 2 ≤ discreteBolzaCost L φ f 0 u 2) := by
  intro f L φ uStar pT p
  have hx1 : stateRollout f 0 uStar 1 = 1 / 3 := by simp [stateRollout_succ, f, uStar]
  have hx2 : stateRollout f 0 uStar 2 = 2 / 3 := by
    rw [stateRollout_succ, hx1]; simp [f, uStar]; ring
  have hcost : discreteBolzaCost L φ f 0 uStar 2 = 1 / 3 := by
    rw [discreteBolzaCost_apply, Finset.sum_range_succ, Finset.sum_range_one, hx2]
    simp [L, φ, uStar]; ring
  have hp2 : p 2 = pT := discreteAdjoint_self _ _ pT 2
  have hp1 : p 1 = pT := by
    change discreteAdjoint (fun _ ↦ (0 : StrongDual ℝ ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) pT 2 1 = pT
    rw [discreteAdjoint_lt _ _ pT (by omega : 1 < 2), discreteAdjoint_self _ _ pT 2]; ext; simp
  have hp_val : ∀ k < 2, p (k + 1) 1 = -2 / 3 := fun k hk ↦ by
    interval_cases k <;> [rw [hp1]; rw [hp2]] <;> simp [pT]
  have hglobal : ∀ u : ℕ → ℝ,
      discreteBolzaCost L φ f 0 uStar 2 ≤ discreteBolzaCost L φ f 0 u 2 := fun u ↦ by
    rw [hcost, discreteBolzaCost_apply, Finset.sum_range_succ, Finset.sum_range_one,
      show stateRollout f 0 u 2 = u 0 + u 1 by simp [stateRollout_succ, f]]
    dsimp only [L, φ]
    nlinarith [sq_nonneg (u 0 - 1 / 3), sq_nonneg (u 1 - 1 / 3), sq_nonneg (u 0 + u 1 - 2 / 3)]
  have hstat : ∀ k < 2,
      deriv (fun v ↦ discreteHamiltonian L f k (stateRollout f 0 uStar k) v (p (k + 1)))
        (uStar k) = 0 := by
    intro k hk
    have hmin : IsLocalMin
        (fun v ↦ discreteBolzaCost L φ f 0 (Function.update uStar k v) 2) (uStar k) :=
      Filter.Eventually.of_forall fun v ↦ by
        simpa [Function.update_eq_self] using hglobal (Function.update uStar k v)
    have hφ : HasFDerivAt φ pT (stateRollout f 0 uStar 2) := by
      rw [hx2]
      have hd : HasDerivAt φ (-2 / 3) (2 / 3) := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2)
            (2 * ((2 / 3 : ℝ) - 1) ^ (2 - 1) * 1) (2 / 3) :=
          ((hasDerivAt_id (2 / 3 : ℝ)).sub_const 1).pow 2
        have hval : (2 * ((2 / 3 : ℝ) - 1) ^ (2 - 1) * 1 : ℝ) = -2 / 3 := by norm_num
        rwa [hval] at h1
      have heq : pT = ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) (-2 / 3 : ℝ) := by
        ext; simp [pT]
      rw [heq]; exact hd.hasFDerivAt
    exact deriv_discreteHamiltonian_control_eq_zero_of_isLocalMin hk hmin
      (fun _ _ _ ↦ hasFDerivAt_const _ _) (fun _ _ _ ↦ (hasFDerivAt_id _).add_const _)
      (by simpa [L] using hasDerivAt_pow 2 (uStar k))
      (by simpa [f] using (hasDerivAt_id (uStar k)).const_add _) hφ
  exact ⟨hx2, hcost, hp_val, hstat, hglobal⟩

/-- **Sharpness witness (necessity is not sufficient without convexity)**: for `T = 1`,
`f _ x u = u`, `L _ x u = 0`, and `φ x = x^3`, `u = 0` satisfies `deriv_u H = 0` with `p_1 = 0`,
yet is not a local minimizer of the Bolza cost. -/
theorem exists_stationary_not_isLocalMin_discreteBolzaCost :
    ∃ (L : ℕ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (f : ℕ → ℝ → ℝ → ℝ) (u : ℕ → ℝ),
      deriv (fun v ↦ discreteHamiltonian L f 0 (stateRollout f 0 u 0) v
        (discreteAdjoint (fun _ ↦ 0) (fun _ ↦ 0) (0 : StrongDual ℝ ℝ) 1 1)) (u 0) = 0 ∧
      ¬ IsLocalMin (fun v ↦ discreteBolzaCost L φ f 0 (Function.update u 0 v) 1) (u 0) := by
  refine ⟨fun _ _ _ ↦ 0, fun x ↦ x ^ 3, fun _ _ v ↦ v, fun _ ↦ 0, by simp, fun hmin ↦ ?_⟩
  have heq : (fun v : ℝ ↦ discreteBolzaCost (fun _ _ _ ↦ 0) (fun x ↦ x ^ 3)
      (fun _ _ w ↦ w) 0 (Function.update (fun _ ↦ 0) 0 v) 1) = fun v ↦ v ^ 3 :=
    funext fun v ↦ by simp [discreteBolzaCost_apply]
  rw [heq] at hmin
  obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
  have hmem : dist (-(ε / 2)) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hnonneg : (0 : ℝ) ^ 3 ≤ (-(ε / 2)) ^ 3 := hle hmem
  have hpos : 0 < (ε / 2) ^ 3 := pow_pos (half_pos hε) 3
  have hodd : (-(ε / 2)) ^ 3 = -((ε / 2) ^ 3) := by ring
  linarith

/-- **Sharpness witness (constraint qualification is essential)**: for `T = 1`, `f _ x u = u`,
`L _ x u = u`, and `g(x_1) = -(x_1)^3 ≤ 0`, `u* = 0` is the global minimizer on
`{w | g(x_1(w)) ≤ 0}`, yet `g'(0) = 0` and no multiplier `μ ∈ ℝ` makes `deriv_u H = 0`. -/
theorem exists_degenerate_terminal_constraint_no_multiplier :
    let L : ℕ → ℝ → ℝ → ℝ := fun _ _ v ↦ v
    let f : ℕ → ℝ → ℝ → ℝ := fun _ _ v ↦ v
    let g : ℝ → ℝ := fun x ↦ -(x ^ 3)
    let uStar : Fin 1 → ℝ := fun _ ↦ 0
    g (stateRollout f 0 (extendFinControl uStar) 1) ≤ 0 ∧
    IsLocalMinOn (fun w : Fin 1 → ℝ ↦ discreteBolzaCost L (fun _ ↦ 0) f 0 (extendFinControl w) 1)
      {w : Fin 1 → ℝ | g (stateRollout f 0 (extendFinControl w) 1) ≤ 0} uStar ∧
    fderiv ℝ g (stateRollout f 0 (extendFinControl uStar) 1) = 0 ∧
    ¬ ∃ μ : ℝ, deriv (fun v ↦ discreteHamiltonian L f 0 0 v
      (discreteAdjoint (fun _ ↦ 0) (fun _ ↦ 0)
        (μ • fderiv ℝ g (stateRollout f 0 (extendFinControl uStar) 1)) 1 1)) (uStar 0) = 0 := by
  intro L f g uStar
  have hx1 : ∀ w : Fin 1 → ℝ, stateRollout f 0 (extendFinControl w) 1 = w 0 :=
    fun w ↦ by simp [stateRollout_succ, f]
  have hfeas : g (stateRollout f 0 (extendFinControl uStar) 1) ≤ 0 := by
    rw [hx1]; simp [g, uStar]
  have hmin : IsLocalMinOn
      (fun w : Fin 1 → ℝ ↦ discreteBolzaCost L (fun _ ↦ 0) f 0 (extendFinControl w) 1)
      {w : Fin 1 → ℝ | g (stateRollout f 0 (extendFinControl w) 1) ≤ 0} uStar := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ ?_
    have hcube : 0 ≤ (w 0) ^ 3 := by
      have hw' : -((w 0) ^ 3) ≤ 0 := by simpa [g, hx1 w] using hw
      linarith
    have hw0 : 0 ≤ w 0 := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (-w 0) ^ 3 := pow_pos (neg_pos.mpr hlt) 3
      have hodd : (w 0) ^ 3 = -((-w 0) ^ 3) := by ring
      linarith
    simpa [discreteBolzaCost_apply, L, uStar] using hw0
  have hg0 : fderiv ℝ g (stateRollout f 0 (extendFinControl uStar) 1) = 0 := by
    rw [hx1]
    have hd : HasDerivAt g 0 (0 : ℝ) := by
      simpa [g] using (hasDerivAt_pow 3 (0 : ℝ)).fun_neg
    simpa [uStar] using hd.hasFDerivAt.fderiv
  refine ⟨hfeas, hmin, hg0, ?_⟩
  rintro ⟨μ, hstat⟩
  rw [hg0, smul_zero, discreteAdjoint_self] at hstat
  have h1 : deriv (fun v : ℝ ↦ discreteHamiltonian L f 0 0 v 0) (uStar 0) = 1 := by
    simp [discreteHamiltonian_apply, L]
  linarith

end Witnesses

end Dynamics
