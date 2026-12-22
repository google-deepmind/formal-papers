module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Companion Linearization and Spectral Stability of Multi-Delay Difference Equations

This module develops finite-dimensional state-space embeddings, companion block matrices,
$\mathcal{Z}$-transform spectral determinant equivalences, and nonlinear Schur linearization for
autonomous vector-valued multi-delay difference equations
$q(t + 1) = F(q(t), q(t - 1), \dots, q(t - m))$ on $\mathbb{R}^{\kappa}$:

1. **Multi-delay phase space and canonical orbits**:
   `Dynamics.delayWindow`, `Dynamics.constDelayState`, `Dynamics.delayStateStep`,
   `Dynamics.IsMultiDelaySolution`, `Dynamics.delayHistoryWindow`,
   `Dynamics.delayHistoryOrbit`, their two-way orbit correspondence
   (`Dynamics.iterate_delayStateStep_delayHistoryWindow`,
   `Dynamics.isMultiDelaySolution_delayHistoryOrbit`), and the zero-delay topological conjugacy
   `Dynamics.delayZeroEquiv` (`Dynamics.isDiscreteLocallyAsymptoticallyStable_delayZero_iff`).
2. **Delay companion matrix and $\mathcal{Z}$-transform spectrum**:
   `Matrix.delayCompanionMatrix` and `Matrix.zTransformPencil`, proving that for any
   $\lambda \ne 0$, $\lambda \in \sigma_{\mathbb{C}}(\mathrm{delayCompanionMatrix}(M))$ iff
   $\det(\sum_{k=0}^m \lambda^{-k} M_k - \lambda I) = 0$
   (`Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero`), together with
   `Matrix.zero_mem_spectrum_delayCompanionMatrix_iff` and the Schur stability equivalence
   `Matrix.isSchurStable_delayCompanionMatrix_iff`.
3. **Nonlinear Fr\'echet linearization bridge**:
   `Dynamics.hasFDerivAt_delayStateStep` and
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateStep_of_zTransform`, upgrading
   $\mathcal{Z}$-transform root exclusion on $\{\lambda \in \mathbb{C} : 1 \le \|\lambda\|\}$ to
   local asymptotic stability in the $(m + 1)$-step history phase space.
4. **Two-step scalar delay witnesses**:
   contractive and expansive `Fin 2 × Unit` witnesses demonstrating both Schur stability and
   spectral instability (`Dynamics.isDiscreteLocallyAsymptoticallyStable_twoStepContract`,
   `Dynamics.not_isSchurStable_twoStepExpand`).

## Main declarations

- `Dynamics.delayWindow`, `Dynamics.delayWindowCLM`, `Dynamics.constDelayState`,
  `Dynamics.delayStateStep`, `Dynamics.IsMultiDelaySolution`, `Dynamics.delayHistoryWindow`,
  `Dynamics.delayHistoryOrbit`, `Dynamics.iterate_delayStateStep_delayHistoryWindow`,
  `Dynamics.delayHistoryWindow_delayHistoryOrbit`,
  `Dynamics.isMultiDelaySolution_delayHistoryOrbit`, `Dynamics.delayZeroEquiv`,
  `Dynamics.isDiscreteLyapunovStable_delayZero_iff`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayZero_iff`.
- `Matrix.delayCompanionMatrix`, `Matrix.zTransformPencil`,
  `Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero`,
  `Matrix.zero_mem_spectrum_delayCompanionMatrix_iff`,
  `Matrix.isSchurStable_delayCompanionMatrix_iff`.
- `Dynamics.hasFDerivAt_delayStateStep`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateStep_of_zTransform`.
- `Dynamics.twoStepDelayFun`, `Dynamics.twoStepLagMatrices`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_twoStepContract`,
  `Dynamics.not_isSchurStable_twoStepExpand`.

## References

* Loredana Camelia Culda, Eva Kaslik, Mihaela Neamtu, *Dynamics of a discrete-time mixed
  oligopoly Cournot-type model with three time delays*, arXiv:2307.02895 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

/-! ### 1. Multi-delay phase space, orbits, and zero-delay conjugacy -/

namespace Dynamics

section StateEmbedding

variable {R : Type*} {m : ℕ} {κ : Type*}

/-- View a flat `(m + 1) × κ`-indexed delay state `x` as a lag-indexed history
`k ↦ fun j ↦ x (k, j)`. -/
def delayWindow (x : Fin (m + 1) × κ → R) : Fin (m + 1) → κ → R :=
  fun k j ↦ x (k, j)

/-- Definitional unfolding of `Dynamics.delayWindow`. -/
theorem delayWindow_def (x : Fin (m + 1) × κ → R) :
    delayWindow x = fun k j ↦ x (k, j) := rfl

/-- Evaluation formula for `Dynamics.delayWindow`. -/
@[simp, grind =]
theorem delayWindow_apply (x : Fin (m + 1) × κ → R) (k : Fin (m + 1)) (j : κ) :
    delayWindow x k j = x (k, j) := rfl

/-- Constant delay history state `constDelayState m xstar` repeating `xstar : κ → R` at every lag
`0, ..., m`. -/
def constDelayState (m : ℕ) (xstar : κ → R) : Fin (m + 1) × κ → R :=
  fun p ↦ xstar p.2

/-- Definitional unfolding of `Dynamics.constDelayState`. -/
theorem constDelayState_def (m : ℕ) (xstar : κ → R) :
    constDelayState m xstar = fun p ↦ xstar p.2 := rfl

/-- Evaluation formula for `Dynamics.constDelayState`. -/
@[simp, grind =]
theorem constDelayState_apply (m : ℕ) (xstar : κ → R) (k : Fin (m + 1)) (j : κ) :
    constDelayState m xstar (k, j) = xstar j := rfl

/-- The lag window of a constant delay state is the constant lag family. -/
@[simp, grind =]
theorem delayWindow_constDelayState (m : ℕ) (xstar : κ → R) :
    delayWindow (constDelayState m xstar) = fun _ ↦ xstar := rfl

/-- `constDelayState m` is injective on `κ → R`. -/
theorem constDelayState_injective (R κ : Type*) (m : ℕ) :
    Function.Injective (constDelayState (R := R) (κ := κ) m) := by
  intro x y h
  ext j
  simpa using congr_fun h ((0 : Fin (m + 1)), j)

/-- One-step state-space lift of an `(m + 1)`-lag delay step operator
`F : (Fin (m + 1) → κ → R) → κ → R` to `Fin (m + 1) × κ → R`: lag `0` receives
`F (delayWindow x)` and lag `k + 1` shifts lag `k`. -/
def delayStateStep (F : (Fin (m + 1) → κ → R) → κ → R)
    (x : Fin (m + 1) × κ → R) : Fin (m + 1) × κ → R :=
  fun p ↦ Fin.cases (F (delayWindow x) p.2) (fun k ↦ x (k.castSucc, p.2)) p.1

/-- Definitional unfolding of `Dynamics.delayStateStep`. -/
theorem delayStateStep_def (F : (Fin (m + 1) → κ → R) → κ → R)
    (x : Fin (m + 1) × κ → R) :
    delayStateStep F x =
      fun p ↦ Fin.cases (F (delayWindow x) p.2) (fun k ↦ x (k.castSucc, p.2)) p.1 := rfl

/-- Lag-`0` output coordinate of `Dynamics.delayStateStep`. -/
@[simp, grind =]
theorem delayStateStep_zero (F : (Fin (m + 1) → κ → R) → κ → R)
    (x : Fin (m + 1) × κ → R) (j : κ) :
    delayStateStep F x (0, j) = F (delayWindow x) j := rfl

/-- Positive-lag shift coordinate of `Dynamics.delayStateStep`. -/
@[simp, grind =]
theorem delayStateStep_succ (F : (Fin (m + 1) → κ → R) → κ → R)
    (x : Fin (m + 1) × κ → R) (k : Fin m) (j : κ) :
    delayStateStep F x (k.succ, j) = x (k.castSucc, j) := rfl

/-- A constant delay state `constDelayState m xstar` is a fixed point of `delayStateStep F`
if and only if `xstar` is a diagonal equilibrium of `F`. -/
@[simp, grind =]
theorem delayStateStep_constDelayState_iff {F : (Fin (m + 1) → κ → R) → κ → R}
    {xstar : κ → R} :
    delayStateStep F (constDelayState m xstar) = constDelayState m xstar ↔
      F (fun _ ↦ xstar) = xstar := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun h ((0 : Fin (m + 1)), j)
  · ext ⟨k, j⟩
    cases k using Fin.cases with
    | zero => simp [h]
    | succ r => simp

/-- Predicate that a sequence `q : ℕ → κ → R` satisfies the multi-delay recurrence
`q (t + 1) = F (q t, q (t - 1), ..., q (t - m))` for all `t ≥ m`. -/
def IsMultiDelaySolution (m : ℕ) (F : (Fin (m + 1) → κ → R) → κ → R) (q : ℕ → κ → R) : Prop :=
  ∀ t ≥ m, q (t + 1) = F (fun k : Fin (m + 1) ↦ q (t - k.val))

/-- Definitional unfolding of `Dynamics.IsMultiDelaySolution`. -/
theorem isMultiDelaySolution_def (m : ℕ) (F : (Fin (m + 1) → κ → R) → κ → R) (q : ℕ → κ → R) :
    IsMultiDelaySolution m F q = ∀ t ≥ m, q (t + 1) = F (fun k : Fin (m + 1) ↦ q (t - k.val)) := rfl

/-- Characterization of `Dynamics.IsMultiDelaySolution`. -/
@[simp, grind =]
theorem isMultiDelaySolution_iff {m : ℕ} {F : (Fin (m + 1) → κ → R) → κ → R} {q : ℕ → κ → R} :
    IsMultiDelaySolution m F q ↔ ∀ t ≥ m, q (t + 1) = F (fun k : Fin (m + 1) ↦ q (t - k.val)) :=
  Iff.rfl

/-- History-window embedding of a sequence `q : ℕ → κ → R` at time shift `t : ℕ`, storing
`q (t + m - k)` at lag `k : Fin (m + 1)`. -/
def delayHistoryWindow (m : ℕ) (q : ℕ → κ → R) (t : ℕ) : Fin (m + 1) × κ → R :=
  fun p ↦ q (t + m - p.1.val) p.2

/-- Definitional unfolding of `Dynamics.delayHistoryWindow`. -/
theorem delayHistoryWindow_def (m : ℕ) (q : ℕ → κ → R) (t : ℕ) :
    delayHistoryWindow m q t = fun p ↦ q (t + m - p.1.val) p.2 := rfl

/-- Evaluation formula for `Dynamics.delayHistoryWindow`. -/
@[simp, grind =]
theorem delayHistoryWindow_apply (m : ℕ) (q : ℕ → κ → R) (t : ℕ)
    (k : Fin (m + 1)) (j : κ) :
    delayHistoryWindow m q t (k, j) = q (t + m - k.val) j := rfl

/-- Any multi-delay solution `q` of `F` evolves under iteration of `delayStateStep F` on its
history windows: `(delayStateStep F)^[t] (delayHistoryWindow m q 0) = delayHistoryWindow m q t`. -/
theorem iterate_delayStateStep_delayHistoryWindow {F : (Fin (m + 1) → κ → R) → κ → R}
    {q : ℕ → κ → R} (hq : IsMultiDelaySolution m F q) (t : ℕ) :
    (delayStateStep F)^[t] (delayHistoryWindow m q 0) = delayHistoryWindow m q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    ext ⟨k, j⟩
    cases k using Fin.cases with
    | zero =>
      have hrec := hq (t + m) (by omega)
      have harg : (fun r : Fin (m + 1) ↦ q (t + m - r.val)) =
          delayWindow (delayHistoryWindow m q t) := by
        ext r s
        rfl
      have hsum : t + 1 + m - 0 = t + m + 1 := by omega
      simp only [delayStateStep_zero, delayHistoryWindow_apply, Fin.val_zero, hsum]
      rw [← harg]
      exact (congr_fun hrec j).symm
    | succ r =>
      have heq : (t + 1) + m - (r.val + 1) = t + m - r.val := by omega
      simp [delayStateStep_succ, heq]

/-- Sequence `ℕ → κ → R` reconstructed from an initial history-window state
`x₀ : Fin (m + 1) × κ → R` by iterating `delayStateStep F`. -/
def delayHistoryOrbit (m : ℕ) (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) (t : ℕ) : κ → R :=
  if h : t ≤ m then fun j ↦ x₀ (⟨m - t, by omega⟩, j)
  else fun j ↦ ((delayStateStep F)^[t - m] x₀) (0, j)

/-- Definitional unfolding of `Dynamics.delayHistoryOrbit`. -/
theorem delayHistoryOrbit_def (m : ℕ) (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) (t : ℕ) :
    delayHistoryOrbit m F x₀ t =
      if h : t ≤ m then fun j ↦ x₀ (⟨m - t, by omega⟩, j)
      else fun j ↦ ((delayStateStep F)^[t - m] x₀) (0, j) := rfl

/-- Initial-history evaluation of `delayHistoryOrbit` for `t ≤ m`. -/
@[simp, grind =]
theorem delayHistoryOrbit_le (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) {t : ℕ} (ht : t ≤ m) (j : κ) :
    delayHistoryOrbit m F x₀ t j = x₀ (⟨m - t, by omega⟩, j) := by
  rw [delayHistoryOrbit_def]
  simp [ht]

/-- Positive-time evaluation of `delayHistoryOrbit` at `m + (s + 1)`. -/
@[simp, grind =]
theorem delayHistoryOrbit_add_succ (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) (s : ℕ) (j : κ) :
    delayHistoryOrbit m F x₀ (m + (s + 1)) j =
      ((delayStateStep F)^[s + 1] x₀) (0, j) := by
  have hnot : ¬ (m + (s + 1) ≤ m) := by omega
  have hsub : m + (s + 1) - m = s + 1 := by omega
  rw [delayHistoryOrbit_def]
  simp [hnot, hsub]

/-- At `t = m`, `delayHistoryOrbit m F x₀ m` equals the `0`-lag slice of `x₀`. -/
theorem delayHistoryOrbit_zero_eq (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) (j : κ) :
    delayHistoryOrbit m F x₀ m j = x₀ (0, j) := by
  simp [delayHistoryOrbit_le]

/-- At any time `t : ℕ`, the history window of `delayHistoryOrbit m F x₀` agrees with the `t`-th
iterate `(delayStateStep F)^[t] x₀`. -/
theorem delayHistoryWindow_delayHistoryOrbit (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) (t : ℕ) :
    delayHistoryWindow m (delayHistoryOrbit m F x₀) t = (delayStateStep F)^[t] x₀ := by
  induction t with
  | zero =>
    ext ⟨k, j⟩
    have hle : m - k.val ≤ m := by omega
    rw [delayHistoryWindow_apply, Function.iterate_zero_apply, Nat.zero_add,
      delayHistoryOrbit_le _ _ hle]
    congr 2
    ext
    dsimp only
    omega
  | succ t ih =>
    ext ⟨k, j⟩
    rw [Function.iterate_succ_apply', ← ih]
    cases k using Fin.cases with
    | zero =>
      have heq_idx : t + 1 + m - (0 : Fin (m + 1)).val = m + (t + 1) := by simp; omega
      rw [delayHistoryWindow_apply, heq_idx, delayHistoryOrbit_add_succ,
        Function.iterate_succ_apply', ih]
    | succ r =>
      have heq : (t + 1) + m - (r.val + 1) = t + m - r.val := by omega
      rw [delayHistoryWindow_apply, Fin.val_succ, heq, delayStateStep_succ,
        delayHistoryWindow_apply]
      rfl

/-- Every reconstructed `delayHistoryOrbit m F x₀` is a multi-delay solution of `F`. -/
theorem isMultiDelaySolution_delayHistoryOrbit (F : (Fin (m + 1) → κ → R) → κ → R)
    (x₀ : Fin (m + 1) × κ → R) :
    IsMultiDelaySolution m F (delayHistoryOrbit m F x₀) := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = m + s := ⟨t - m, by omega⟩
  ext j
  have heq : ((delayStateStep F)^[s + 1] x₀) (0, j) =
      delayStateStep F ((delayStateStep F)^[s] x₀) (0, j) := by
    rw [Function.iterate_succ_apply']
  have harg : delayWindow ((delayStateStep F)^[s] x₀) =
      fun k : Fin (m + 1) ↦ delayHistoryOrbit m F x₀ (m + s - k.val) := by
    rw [← delayHistoryWindow_delayHistoryOrbit F x₀ s]
    ext k r
    simp [Nat.add_comm]
  rw [show m + s + 1 = m + (s + 1) by omega, delayHistoryOrbit_add_succ, heq,
    delayStateStep_zero, harg]

end StateEmbedding

section ZeroDelayAndContinuousWindow

variable {m : ℕ} {κ : Type*}

/-- Continuous linear window map viewing `x : Fin (m + 1) × κ → ℝ` as `Fin (m + 1) → κ → ℝ`. -/
def delayWindowCLM (m : ℕ) (κ : Type*) :
    (Fin (m + 1) × κ → ℝ) →L[ℝ] (Fin (m + 1) → κ → ℝ) where
  toFun := delayWindow
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun k ↦ continuous_pi fun j ↦ continuous_apply (k, j)

/-- Evaluation formula for `Dynamics.delayWindowCLM`. -/
@[simp, grind =]
theorem delayWindowCLM_apply (x : Fin (m + 1) × κ → ℝ) :
    delayWindowCLM m κ x = delayWindow x := rfl

/-- Canonical homeomorphism `(Fin 1 × κ → R) ≃ₜ (κ → R)` collapsing a zero-delay history state to
its unique lag-`0` slice. -/
def delayZeroEquiv (R κ : Type*) [TopologicalSpace R] :
    (Fin 1 × κ → R) ≃ₜ (κ → R) where
  toFun x j := x (0, j)
  invFun := constDelayState 0
  left_inv x := by
    ext ⟨k, j⟩
    rw [Fin.eq_zero k]
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (0, j)
  continuous_invFun := continuous_pi fun p ↦ continuous_apply p.2

/-- Forward evaluation of `Dynamics.delayZeroEquiv`. -/
@[simp, grind =]
theorem delayZeroEquiv_apply {R : Type*} [TopologicalSpace R] (x : Fin 1 × κ → R) (j : κ) :
    delayZeroEquiv R κ x j = x (0, j) := rfl

/-- Inverse evaluation of `Dynamics.delayZeroEquiv`. -/
@[simp, grind =]
theorem delayZeroEquiv_symm_apply {R : Type*} [TopologicalSpace R] (x : κ → R) :
    (delayZeroEquiv R κ).symm x = constDelayState 0 x := rfl

/-- When `m = 0`, `delayZeroEquiv` semiconjugates `delayStateStep F` onto the zero-delay map
`x ↦ F (fun _ ↦ x)`. -/
theorem semiconj_delayZeroEquiv {R : Type*} [TopologicalSpace R]
    (F : (Fin 1 → κ → R) → κ → R) :
    Function.Semiconj (delayZeroEquiv R κ) (delayStateStep F) (fun x ↦ F (fun _ ↦ x)) := by
  intro x
  ext j
  have hwin : delayWindow x = fun _ ↦ delayZeroEquiv R κ x := by
    ext k s
    rw [Fin.eq_zero k]
    rfl
  simp [hwin]

/-- For zero delay (`m = 0`), Lyapunov stability of `constDelayState 0 xstar` under
`delayStateStep F` is equivalent to Lyapunov stability of `xstar` under `x ↦ F (fun _ ↦ x)`. -/
theorem isDiscreteLyapunovStable_delayZero_iff {R : Type*} [TopologicalSpace R]
    {F : (Fin 1 → κ → R) → κ → R} {xstar : κ → R} :
    IsDiscreteLyapunovStable (delayStateStep F) (constDelayState 0 xstar) ↔
      IsDiscreteLyapunovStable (fun x ↦ F (fun _ ↦ x)) xstar :=
  (isDiscreteLyapunovStable_homeomorph_iff (delayZeroEquiv R κ)
    (semiconj_delayZeroEquiv F)).symm

/-- For zero delay (`m = 0`), local asymptotic stability of `constDelayState 0 xstar` under
`delayStateStep F` is equivalent to local asymptotic stability of `xstar` under
`x ↦ F (fun _ ↦ x)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayZero_iff {R : Type*} [TopologicalSpace R]
    {F : (Fin 1 → κ → R) → κ → R} {xstar : κ → R} :
    IsDiscreteLocallyAsymptoticallyStable (delayStateStep F) (constDelayState 0 xstar) ↔
      IsDiscreteLocallyAsymptoticallyStable (fun x ↦ F (fun _ ↦ x)) xstar :=
  (isDiscreteLocallyAsymptoticallyStable_homeomorph_iff (delayZeroEquiv R κ)
    (semiconj_delayZeroEquiv F)).symm

/-- If `xstar` is Lyapunov stable in the `(m + 1)`-step phase space under `delayStateStep F`,
then every `delayHistoryOrbit` starting sufficiently close to `constDelayState m xstar` stays
within `ε` of `xstar` for all `t : ℕ`. -/
theorem delayHistoryOrbit_norm_sub_lt_of_isDiscreteLyapunovStable [Fintype κ]
    {F : (Fin (m + 1) → κ → ℝ) → κ → ℝ} {xstar : κ → ℝ}
    (hlyap : IsDiscreteLyapunovStable (delayStateStep F) (constDelayState m xstar))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₀ : Fin (m + 1) × κ → ℝ,
      ‖x₀ - constDelayState m xstar‖ < δ → ∀ t : ℕ,
        ‖delayHistoryOrbit m F x₀ t - xstar‖ < ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (isDiscreteLyapunovStable_iff_norm.mp hlyap) ε hε
  refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun x₀ hx₀ t ↦ ?_⟩
  by_cases hle : t ≤ m
  · refine (pi_norm_lt_iff hε).mpr fun j ↦ ?_
    have hcoord :
        ‖x₀ (⟨m - t, by omega⟩, j) - constDelayState m xstar (⟨m - t, by omega⟩, j)‖ ≤
          ‖x₀ - constDelayState m xstar‖ :=
      norm_le_pi_norm (x₀ - constDelayState m xstar) (⟨m - t, by omega⟩, j)
    simpa [delayHistoryOrbit_le _ _ hle] using hcoord.trans_lt (hx₀.trans_le (min_le_right _ _))
  · have hpos : 0 < t - m := by omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hts : t = m + (s + 1) := by omega
    rw [hts]
    refine (pi_norm_lt_iff hε).mpr fun j ↦ ?_
    have hstep := hδ₀ x₀ (hx₀.trans_le (min_le_left _ _)) (s + 1)
    have hcoord :
        ‖((delayStateStep F)^[s + 1] x₀) (0, j) - constDelayState m xstar (0, j)‖ ≤
          ‖(delayStateStep F)^[s + 1] x₀ - constDelayState m xstar‖ :=
      norm_le_pi_norm ((delayStateStep F)^[s + 1] x₀ - constDelayState m xstar) (0, j)
    simpa [delayHistoryOrbit_add_succ] using hcoord.trans_lt hstep

/-- If `constDelayState m xstar` is locally asymptotically stable under `delayStateStep F`, then
every `delayHistoryOrbit` starting in a sufficiently small neighborhood of `constDelayState m xstar`
remains close and converges to `xstar`. -/
theorem tendsto_delayHistoryOrbit_of_isDiscreteLocallyAsymptoticallyStable [Fintype κ]
    {F : (Fin (m + 1) → κ → ℝ) → κ → ℝ} {xstar : κ → ℝ}
    (hlas : IsDiscreteLocallyAsymptoticallyStable (delayStateStep F) (constDelayState m xstar)) :
    ∃ r > 0, ∀ x₀ : Fin (m + 1) × κ → ℝ, ‖x₀ - constDelayState m xstar‖ < r →
      Tendsto (fun t : ℕ ↦ delayHistoryOrbit m F x₀ t) atTop (𝓝 xstar) := by
  obtain ⟨r, hr_pos, hr⟩ := (isDiscreteLocallyAsymptoticallyStable_iff_norm.mp hlas).2
  refine ⟨r, hr_pos, fun x₀ hx₀ ↦ ?_⟩
  have hlim : Tendsto (fun s : ℕ ↦ ‖(delayStateStep F)^[s] x₀ - constDelayState m xstar‖)
      atTop (𝓝 0) := hr x₀ hx₀
  have hshift : Tendsto (fun t : ℕ ↦ delayHistoryOrbit m F x₀ (t + (m + 1))) atTop (𝓝 xstar) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      (hlim.comp (tendsto_add_atTop_nat 1)))
    intro t
    rw [show t + (m + 1) = m + (t + 1) by omega, delayHistoryOrbit_add_succ]
    simpa using norm_le_pi_norm ((delayStateStep F)^[t + 1] x₀ - constDelayState m xstar) (0, j)
  exact (tendsto_add_atTop_iff_nat (m + 1)).mp hshift

end ZeroDelayAndContinuousWindow

end Dynamics

/-! ### 2. Companion block matrix and Z-transform spectral characterization -/

namespace Matrix

section DelayCompanionDefs

variable {m : ℕ} {κ R : Type*} [Zero R] [One R] [DecidableEq κ]

/-- Companion block matrix associated to lag matrices `M : Fin (m + 1) → Matrix κ κ R` on
`Fin (m + 1) × κ`: the top block row holds `[M 0, M 1, ..., M m]` and lower block rows shift
`Fin.castSucc r` onto `Fin.succ r`. -/
def delayCompanionMatrix (M : Fin (m + 1) → Matrix κ κ R) :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R :=
  Matrix.of fun p q ↦
    Fin.cases (M q.1 p.2 q.2)
      (fun r ↦ if r.castSucc = q.1 ∧ p.2 = q.2 then 1 else 0) p.1

/-- Definitional unfolding of `Matrix.delayCompanionMatrix`. -/
theorem delayCompanionMatrix_def (M : Fin (m + 1) → Matrix κ κ R) :
    delayCompanionMatrix M =
      Matrix.of fun p q ↦
        Fin.cases (M q.1 p.2 q.2)
          (fun r ↦ if r.castSucc = q.1 ∧ p.2 = q.2 then 1 else 0) p.1 := rfl

/-- Top block-row entry of `Matrix.delayCompanionMatrix`. -/
@[simp, grind =]
theorem delayCompanionMatrix_apply_zero (M : Fin (m + 1) → Matrix κ κ R)
    (k : Fin (m + 1)) (i j : κ) :
    delayCompanionMatrix M (0, i) (k, j) = M k i j := rfl

/-- Shift block-row entry of `Matrix.delayCompanionMatrix`. -/
@[simp, grind =]
theorem delayCompanionMatrix_apply_succ (M : Fin (m + 1) → Matrix κ κ R)
    (r : Fin m) (k : Fin (m + 1)) (i j : κ) :
    delayCompanionMatrix M (r.succ, i) (k, j) =
      if r.castSucc = k ∧ i = j then 1 else 0 := rfl

end DelayCompanionDefs

section DelayCompanionMap

variable {m : ℕ} {κ R S : Type*} [DecidableEq κ] [NonAssocSemiring R] [NonAssocSemiring S]

/-- Mapping a ring homomorphism across `delayCompanionMatrix M` commutes with taking
`delayCompanionMatrix`. -/
theorem map_delayCompanionMatrix (f : R →+* S) (M : Fin (m + 1) → Matrix κ κ R) :
    (delayCompanionMatrix M).map f = delayCompanionMatrix (fun k ↦ (M k).map f) := by
  ext ⟨p₁, i⟩ ⟨q₁, j⟩
  cases p₁ using Fin.cases with
  | zero => simp
  | succ r =>
    simp only [Matrix.map_apply, delayCompanionMatrix_apply_succ]
    split_ifs <;> simp

end DelayCompanionMap

section DelayCompanionMulVec

variable {m : ℕ} {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]

/-- Top block-row action of `delayCompanionMatrix M` on a vector `x`. -/
@[simp]
theorem delayCompanionMatrix_mulVec_zero (M : Fin (m + 1) → Matrix κ κ R)
    (x : Fin (m + 1) × κ → R) (i : κ) :
    (delayCompanionMatrix M *ᵥ x) (0, i) =
      ∑ k : Fin (m + 1), (M k *ᵥ (fun j ↦ x (k, j))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Shift block-row action of `delayCompanionMatrix M` on a vector `x`. -/
@[simp]
theorem delayCompanionMatrix_mulVec_succ (M : Fin (m + 1) → Matrix κ κ R)
    (x : Fin (m + 1) × κ → R) (r : Fin m) (i : κ) :
    (delayCompanionMatrix M *ᵥ x) (r.succ, i) = x (r.castSucc, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, delayCompanionMatrix_apply_succ]
  rw [Finset.sum_eq_single r.castSucc]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hk.symm]
  · intro hr; exact (hr (Finset.mem_univ r.castSucc)).elim

end DelayCompanionMulVec

section ZTransformPencilDef

variable {m : ℕ} {κ : Type*} [DecidableEq κ]

/-- $\mathcal{Z}$-transform characteristic matrix pencil
$\sum_{k=0}^m \lambda^{-k} M_k - \lambda I$ in $M_\kappa(\mathbb{C})$. -/
noncomputable def zTransformPencil (M : Fin (m + 1) → Matrix κ κ ℝ) (lam : ℂ) :
    Matrix κ κ ℂ :=
  (∑ k : Fin (m + 1), (lam ^ (-(k.val : ℤ))) • (M k).map Complex.ofRealHom) - lam • 1

/-- Definitional unfolding of `Matrix.zTransformPencil`. -/
theorem zTransformPencil_def (M : Fin (m + 1) → Matrix κ κ ℝ) (lam : ℂ) :
    zTransformPencil M lam =
      (∑ k : Fin (m + 1), (lam ^ (-(k.val : ℤ))) • (M k).map Complex.ofRealHom) - lam • 1 := rfl

/-- Entrywise formula for `Matrix.zTransformPencil`. -/
@[simp, grind =]
theorem zTransformPencil_apply (M : Fin (m + 1) → Matrix κ κ ℝ) (lam : ℂ) (i j : κ) :
    zTransformPencil M lam i j =
      (∑ k : Fin (m + 1), (lam ^ (-(k.val : ℤ))) * (M k i j : ℂ)) -
        if i = j then lam else 0 := by
  simp [zTransformPencil_def, Matrix.sum_apply, Matrix.one_apply]

/-- At `m = 0`, `zTransformPencil M lam` simplifies to `(M 0).map Complex.ofRealHom - lam • 1`. -/
@[simp]
theorem zTransformPencil_zero_delay (M : Fin 1 → Matrix κ κ ℝ) (lam : ℂ) :
    zTransformPencil M lam = (M 0).map Complex.ofRealHom - lam • 1 := by
  simp [zTransformPencil_def]

end ZTransformPencilDef

section ZTransformSpectral

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Vector multiplication identity for `Matrix.zTransformPencil`. -/
theorem zTransformPencil_mulVec (M : Fin (m + 1) → Matrix κ κ ℝ) (lam : ℂ) (v : κ → ℂ) :
    zTransformPencil M lam *ᵥ v =
      (∑ k : Fin (m + 1), (lam ^ (-(k.val : ℤ))) • ((M k).map Complex.ofRealHom *ᵥ v)) -
        lam • v := by
  ext i
  simp [zTransformPencil_def, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- **$\mathcal{Z}$-transform spectral equivalence for nonzero eigenvalues**: for any `lam ≠ 0`,
`lam` lies in `spectrum ℂ ((delayCompanionMatrix M).map Complex.ofRealHom)` if and only if
`(zTransformPencil M lam).det = 0`. -/
theorem mem_spectrum_delayCompanionMatrix_iff_of_ne_zero (M : Fin (m + 1) → Matrix κ κ ℝ)
    {lam : ℂ} (hlam : lam ≠ 0) :
    lam ∈ spectrum ℂ ((delayCompanionMatrix M).map Complex.ofRealHom) ↔
      (zTransformPencil M lam).det = 0 := by
  rw [map_delayCompanionMatrix, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    have hpow : ∀ r : ℕ, ∀ hr : r < m + 1, ∀ j : κ,
        lam ^ r * v (⟨r, hr⟩, j) = v (0, j) := by
      intro r
      induction r with
      | zero => intro _ j; simp
      | succ r ih =>
        intro hr j
        let rf : Fin m := ⟨r, by omega⟩
        have hshift : v (rf.castSucc, j) = lam * v (rf.succ, j) := by
          simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hv_eq (rf.succ, j)
        have hr_lt : r < m + 1 := by omega
        have hprev := ih hr_lt j
        have hfin : (⟨r + 1, hr⟩ : Fin (m + 1)) = rf.succ := rfl
        rw [hfin]
        calc lam ^ (r + 1) * v (rf.succ, j)
            = lam ^ r * (lam * v (rf.succ, j)) := by ring
          _ = lam ^ r * v (rf.castSucc, j) := by rw [← hshift]
          _ = lam ^ r * v (⟨r, hr_lt⟩, j) := rfl
          _ = v (0, j) := hprev
    have hv_lag : ∀ (k : Fin (m + 1)) (j : κ),
        v (k, j) = lam ^ (-(k.val : ℤ)) * v (0, j) := fun k j ↦ by
      have hk := hpow k.val k.isLt j
      calc v (k, j)
          = lam ^ (-(k.val : ℤ)) * (lam ^ k.val * v (⟨k.val, k.isLt⟩, j)) := by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, one_mul]
        _ = lam ^ (-(k.val : ℤ)) * v (0, j) := by rw [hk]
    let v₀ : κ → ℂ := fun j ↦ v (0, j)
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz
      apply hv_ne
      ext ⟨k, j⟩
      have h0j : v₀ j = 0 := congr_fun hz j
      rw [hv_lag k j]
      simp [v₀, h0j]
    refine ⟨v₀, hv₀_ne, ?_⟩
    rw [zTransformPencil_mulVec]
    ext i
    have hrow := congr_fun hv_eq (0, i)
    rw [delayCompanionMatrix_mulVec_zero] at hrow
    have hsum : (∑ k : Fin (m + 1),
        (((M k).map Complex.ofRealHom) *ᵥ (fun j ↦ v (k, j))) i) =
        ∑ k : Fin (m + 1), (lam ^ (-(k.val : ℤ))) * (((M k).map Complex.ofRealHom) *ᵥ v₀) i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hvec : (fun j ↦ v (k, j)) = lam ^ (-(k.val : ℤ)) • v₀ := by
        ext j; exact hv_lag k j
      rw [hvec, Matrix.mulVec_smul]
      rfl
    rw [hsum] at hrow
    simpa [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v₀] using
      sub_eq_zero.mpr hrow
  · rintro ⟨v₀, hv₀_ne, hv₀_eq⟩
    rw [zTransformPencil_mulVec] at hv₀_eq
    let v : Fin (m + 1) × κ → ℂ := fun p ↦ lam ^ (-(p.1.val : ℤ)) * v₀ p.2
    have hv_ne : v ≠ 0 := by
      intro hz
      apply hv₀_ne
      ext j
      simpa [v] using congr_fun hz (0, j)
    refine ⟨v, hv_ne, ?_⟩
    ext ⟨k, i⟩
    cases k using Fin.cases with
    | zero =>
      rw [delayCompanionMatrix_mulVec_zero]
      have hsum : (∑ r : Fin (m + 1),
          (((M r).map Complex.ofRealHom) *ᵥ (fun j ↦ v (r, j))) i) =
          ∑ r : Fin (m + 1), (lam ^ (-(r.val : ℤ))) * (((M r).map Complex.ofRealHom) *ᵥ v₀) i := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hvec : (fun j ↦ v (r, j)) = lam ^ (-(r.val : ℤ)) • v₀ := rfl
        rw [hvec, Matrix.mulVec_smul]
        rfl
      have hrow := sub_eq_zero.mp (congr_fun hv₀_eq i)
      rw [hsum]
      simpa [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] using hrow
    | succ r =>
      rw [delayCompanionMatrix_mulVec_succ]
      simp only [v, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
      have hexp : (-(r.val : ℤ)) = 1 + -((r.val + 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_add₀ hlam, zpow_one, mul_assoc]

/-- `0` lies in the complex spectrum of `delayCompanionMatrix M` if and only if the deepest lag
matrix `M (Fin.last m)` is singular. -/
theorem zero_mem_spectrum_delayCompanionMatrix_iff (M : Fin (m + 1) → Matrix κ κ ℝ) :
    (0 : ℂ) ∈ spectrum ℂ ((delayCompanionMatrix M).map Complex.ofRealHom) ↔
      (M (Fin.last m)).det = 0 := by
  rw [map_delayCompanionMatrix, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  have hdet_lift :
      ((M (Fin.last m)).map Complex.ofRealHom).det = 0 ↔ (M (Fin.last m)).det = 0 := by
    change (Complex.ofRealHom.mapMatrix (M (Fin.last m))).det = 0 ↔ (M (Fin.last m)).det = 0
    rw [← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero]
  rw [← hdet_lift, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    have hzero_lt : ∀ r : Fin (m + 1), r ≠ Fin.last m → ∀ j : κ, v (r, j) = 0 := by
      intro r hr j
      have hlt : r.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt)
        (fun heq ↦ hr (Fin.ext heq))
      let rf : Fin m := ⟨r.val, hlt⟩
      have hrow := congr_fun hv_eq (rf.succ, j)
      rw [delayCompanionMatrix_mulVec_succ, zero_smul, Pi.zero_apply] at hrow
      simpa [show rf.castSucc = r from Fin.ext rfl] using hrow
    let vLast : κ → ℂ := fun j ↦ v (Fin.last m, j)
    have hvLast_ne : vLast ≠ 0 := by
      intro hz
      apply hv_ne
      ext ⟨r, j⟩
      by_cases hlast : r = Fin.last m
      · subst hlast; exact congr_fun hz j
      · exact hzero_lt r hlast j
    refine ⟨vLast, hvLast_ne, ?_⟩
    ext i
    have hrow := congr_fun hv_eq (0, i)
    rw [delayCompanionMatrix_mulVec_zero, zero_smul, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single (Fin.last m)] at hrow
    · exact hrow
    · intro k _ hk
      have hvec : (fun j ↦ v (k, j)) = 0 := funext fun j ↦ hzero_lt k hk j
      simp [hvec]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rintro ⟨vLast, hvLast_ne, hvLast_eq⟩
    let v : Fin (m + 1) × κ → ℂ := fun p ↦ if p.1 = Fin.last m then vLast p.2 else 0
    have hv_ne : v ≠ 0 := by
      intro hz
      apply hvLast_ne
      ext j
      simpa [v] using congr_fun hz (Fin.last m, j)
    refine ⟨v, hv_ne, ?_⟩
    ext ⟨k, i⟩
    cases k using Fin.cases with
    | zero =>
      rw [delayCompanionMatrix_mulVec_zero, zero_smul, Pi.zero_apply]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hvec : (fun j ↦ v (Fin.last m, j)) = vLast := by ext j; simp [v]
        rw [hvec]
        exact congr_fun hvLast_eq i
      · intro r _ hr
        have hvec : (fun j ↦ v (r, j)) = 0 := by ext j; simp [v, hr]
        simp [hvec]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    | succ r =>
      rw [delayCompanionMatrix_mulVec_succ, zero_smul, Pi.zero_apply]
      have hne : r.castSucc ≠ Fin.last m := Fin.castSucc_ne_last r
      simp [v, hne]

/-- **Schur stability characterization for delay companion matrices**: `delayCompanionMatrix M` is
Schur stable if and only if `det (zTransformPencil M lam) ≠ 0` for all `lam : ℂ` with
`1 ≤ ‖lam‖`. -/
theorem isSchurStable_delayCompanionMatrix_iff (M : Fin (m + 1) → Matrix κ κ ℝ) :
    (delayCompanionMatrix M).IsSchurStable ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ → (zTransformPencil M lam).det ≠ 0 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  constructor
  · intro hspec lam hlam hdet
    have hne0 : lam ≠ 0 := fun h0 ↦ by norm_num [h0] at hlam
    have hmem := (mem_spectrum_delayCompanionMatrix_iff_of_ne_zero M hne0).mpr hdet
    exact (hspec lam hmem).not_ge hlam
  · intro hno lam hmem
    by_cases h0 : lam = 0
    · simp [h0]
    · by_contra! hge
      exact hno lam hge ((mem_spectrum_delayCompanionMatrix_iff_of_ne_zero M h0).mp hmem)

end ZTransformSpectral

end Matrix

/-! ### 3. Nonlinear Fréchet linearization and Schur stability bridge -/

namespace Dynamics

section NonlinearLinearization

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If `F : (Fin (m + 1) → κ → ℝ) → κ → ℝ` has Fr\'echet derivative `L` at
`delayWindow xstar` given by `L h i = ∑ k, (M k *ᵥ h k) i`, then the lifted state map
`delayStateStep F` has Fr\'echet derivative `Matrix.mulVecLin (Matrix.delayCompanionMatrix M)`
at `xstar`. -/
theorem hasFDerivAt_delayStateStep
    {F : (Fin (m + 1) → κ → ℝ) → κ → ℝ} {xstar : Fin (m + 1) × κ → ℝ}
    {L : (Fin (m + 1) → κ → ℝ) →L[ℝ] (κ → ℝ)} {M : Fin (m + 1) → Matrix κ κ ℝ}
    (hF : HasFDerivAt F L (delayWindow xstar))
    (hLM : ∀ (h : Fin (m + 1) → κ → ℝ) (i : κ), L h i = ∑ k : Fin (m + 1), (M k *ᵥ h k) i) :
    HasFDerivAt (delayStateStep F)
      (Matrix.mulVecLin (Matrix.delayCompanionMatrix M)).toContinuousLinearMap xstar := by
  let J : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℝ := Matrix.delayCompanionMatrix M
  have hcomp : HasFDerivAt (fun x ↦ F (delayWindow x)) (L.comp (delayWindowCLM m κ)) xstar :=
    hF.comp xstar (delayWindowCLM m κ).hasFDerivAt
  refine hasFDerivAt_pi'' fun p ↦ ?_
  cases h : p.1 using Fin.cases with
  | zero =>
    have hp0 : (fun x ↦ delayStateStep F x p) = (fun x ↦ F (delayWindow x) p.2) := by
      funext x
      rw [show p = (p.1, p.2) from rfl, h]
      rfl
    have hLcomp :
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) p.2).comp
            (L.comp (delayWindowCLM m κ)) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) × κ ↦ ℝ) p).comp
            (Matrix.mulVecLin J).toContinuousLinearMap := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        delayWindowCLM_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
      rw [hLM (delayWindow v) p.2]
      have hv : p = ((0 : Fin (m + 1)), p.2) := Prod.ext h rfl
      rw [hv, Matrix.delayCompanionMatrix_mulVec_zero]
      rfl
    rw [hp0, ← hLcomp]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) p.2).hasFDerivAt.comp
      xstar hcomp
  | succ r =>
    have hpr : (fun x ↦ delayStateStep F x p) = (fun x ↦ x (r.castSucc, p.2)) := by
      funext x
      rw [show p = (p.1, p.2) from rfl, h]
      rfl
    have hLshift :
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) × κ ↦ ℝ)
            (r.castSucc, p.2)) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) × κ ↦ ℝ) p).comp
            (Matrix.mulVecLin J).toContinuousLinearMap := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
      have hv : p = (r.succ, p.2) := Prod.ext h rfl
      rw [hv, Matrix.delayCompanionMatrix_mulVec_succ]
    rw [hpr, ← hLshift]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) × κ ↦ ℝ)
      (r.castSucc, p.2)).hasFDerivAt

/-- **Nonlinear local asymptotic stability of multi-delay difference equations via
$\mathcal{Z}$-transform**: if `xstar` is a diagonal equilibrium of `F`, `F` is Fr\'echet
differentiable at `constDelayState m xstar` with lag matrices `M`, and `zTransformPencil M lam`
is invertible for all `lam : ℂ` with `1 ≤ ‖lam‖`, then `constDelayState m xstar` is locally
asymptotically stable under `delayStateStep F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayStateStep_of_zTransform
    {F : (Fin (m + 1) → κ → ℝ) → κ → ℝ} {xstar : κ → ℝ}
    {L : (Fin (m + 1) → κ → ℝ) →L[ℝ] (κ → ℝ)} {M : Fin (m + 1) → Matrix κ κ ℝ}
    (hfix : F (fun _ ↦ xstar) = xstar)
    (hF : HasFDerivAt F L (delayWindow (constDelayState m xstar)))
    (hLM : ∀ (h : Fin (m + 1) → κ → ℝ) (i : κ), L h i = ∑ k : Fin (m + 1), (M k *ᵥ h k) i)
    (hz : ∀ lam : ℂ, 1 ≤ ‖lam‖ → (Matrix.zTransformPencil M lam).det ≠ 0) :
    IsDiscreteLocallyAsymptoticallyStable (delayStateStep F) (constDelayState m xstar) :=
  isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (delayStateStep_constDelayState_iff.mpr hfix)
    (hasFDerivAt_delayStateStep hF hLM)
    ((Matrix.isSchurStable_delayCompanionMatrix_iff M).mpr hz)

end NonlinearLinearization

/-! ### 4. Concrete two-step scalar delay witnesses -/

section Witnesses

/-- Two-step scalar linear delay step operator $F_{a,c}(h_0, h_1) = a h_0 + c h_1$. -/
def twoStepDelayFun (a c : ℝ) : (Fin 2 → Unit → ℝ) → (Unit → ℝ) :=
  fun h _ ↦ a * h 0 () + c * h 1 ()

/-- Definitional unfolding of `Dynamics.twoStepDelayFun`. -/
theorem twoStepDelayFun_def (a c : ℝ) (h : Fin 2 → Unit → ℝ) (u : Unit) :
    twoStepDelayFun a c h u = a * h 0 () + c * h 1 () := rfl

/-- Lag matrix family `[a • 1, c • 1]` for `twoStepDelayFun a c`. -/
def twoStepLagMatrices (a c : ℝ) : Fin 2 → Matrix Unit Unit ℝ :=
  ![Matrix.of fun _ _ ↦ a, Matrix.of fun _ _ ↦ c]

/-- Definitional unfolding of `Dynamics.twoStepLagMatrices`. -/
theorem twoStepLagMatrices_def (a c : ℝ) :
    twoStepLagMatrices a c = ![Matrix.of fun _ _ ↦ a, Matrix.of fun _ _ ↦ c] := rfl

private lemma zTransformPencil_twoStepLagMatrices (a c : ℝ) (lam : ℂ) :
    (Matrix.zTransformPencil (twoStepLagMatrices a c) lam).det =
      (a : ℂ) + (c : ℂ) * lam⁻¹ - lam := by
  have hdet :
      (Matrix.zTransformPencil (twoStepLagMatrices a c) lam).det =
        Matrix.zTransformPencil (twoStepLagMatrices a c) lam () () :=
    Matrix.det_unique _
  rw [hdet, Matrix.zTransformPencil_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul,
    Fin.val_one, ↓reduceIte, twoStepLagMatrices_def, Matrix.cons_val_zero, Matrix.of_apply,
    Matrix.cons_val_one]
  rw [show (-(1 : ℕ) : ℤ) = -1 from rfl, zpow_neg_one]
  ring

private def twoStepDelayCLM (a c : ℝ) : (Fin 2 → Unit → ℝ) →L[ℝ] (Unit → ℝ) :=
  { toFun := twoStepDelayFun a c
    map_add' := fun u v ↦ by ext _; simp [twoStepDelayFun_def]; ring
    map_smul' := fun r u ↦ by ext _; simp [twoStepDelayFun_def, smul_eq_mul]; ring
    cont := by
      refine continuous_pi fun _ ↦ ?_
      change Continuous (fun h : Fin 2 → Unit → ℝ ↦ a * h 0 () + c * h 1 ())
      fun_prop }

private lemma hasFDerivAt_twoStepDelayFun (a c : ℝ) (h₀ : Fin 2 → Unit → ℝ) :
    HasFDerivAt (twoStepDelayFun a c) (twoStepDelayCLM a c) h₀ :=
  (twoStepDelayCLM a c).hasFDerivAt

/-- Positive witness: for `x(t + 1) = (1/4) x(t) + (1/4) x(t - 1)`, the zero equilibrium is
locally asymptotically stable in the two-step history space `Fin 2 × Unit → ℝ`. -/
theorem isDiscreteLocallyAsymptoticallyStable_twoStepContract :
    IsDiscreteLocallyAsymptoticallyStable
      (delayStateStep (twoStepDelayFun (1 / 4) (1 / 4)))
      (constDelayState 1 (0 : Unit → ℝ)) := by
  refine isDiscreteLocallyAsymptoticallyStable_delayStateStep_of_zTransform
    (M := twoStepLagMatrices (1 / 4) (1 / 4))
    (by ext _; simp [twoStepDelayFun_def])
    (hasFDerivAt_twoStepDelayFun (1 / 4) (1 / 4) _)
    (fun h u ↦ by
      fin_cases u
      simp [twoStepDelayCLM, twoStepDelayFun_def, twoStepLagMatrices_def, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct])
    fun lam hlam ↦ ?_
  rw [zTransformPencil_twoStepLagMatrices]
  have hnorm : (1 / 2 : ℝ) < ‖lam‖ := by linarith
  have hinv : ‖lam⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hlam
  have hbound : ‖((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * lam⁻¹‖ ≤ 1 / 2 := by
    calc ‖((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * lam⁻¹‖
        ≤ ‖((1 / 4 : ℝ) : ℂ)‖ + ‖((1 / 4 : ℝ) : ℂ) * lam⁻¹‖ := norm_add_le _ _
      _ = 1 / 4 + (1 / 4) * ‖lam⁻¹‖ := by norm_num [norm_mul]
      _ ≤ 1 / 4 + (1 / 4) * 1 := by linarith
      _ = 1 / 2 := by norm_num
  intro h0
  have heq : lam = ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * lam⁻¹ :=
    (sub_eq_zero.mp h0).symm
  linarith [congrArg norm heq]

/-- Negative witness: for the expansive recurrence `x(t + 1) = 2 x(t) + x(t - 1)`, the delay
companion matrix is not Schur stable (real eigenvalue `1 + √2 > 1`). -/
theorem not_isSchurStable_twoStepExpand :
    ¬ (Matrix.delayCompanionMatrix (twoStepLagMatrices 2 1)).IsSchurStable := by
  rw [Matrix.isSchurStable_delayCompanionMatrix_iff]
  push Not
  let r : ℝ := 1 + √2
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    linarith [Real.sqrt_nonneg 2]
  have hr_ne : r ≠ 0 := by positivity
  refine ⟨(r : ℂ), ?_, ?_⟩
  · simpa [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr_ge)] using hr_ge
  · rw [zTransformPencil_twoStepLagMatrices]
    norm_cast
    have hsq : r ^ 2 - 2 * r - 1 = 0 := by
      dsimp [r]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hr_ne]
    linarith

end Witnesses

end Dynamics
