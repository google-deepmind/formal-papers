module

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import PaperLib.Analysis.FractionalCalculus.KernelDerivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted Conformable Derivatives and Time-Reparametrization Equivalence

Develops the general weighted conformable derivative with weight function
$\psi \colon \mathbb{R} \to \mathbb{R}$ for curves $f \colon \mathbb{R} \to E$ valued in a real
normed vector space $E$ on top of `FractionalCalculus.KernelDerivative` and the Khalil conformable
operator `conformableDeriv`. Includes the right-hand limit definition at $t = 0$, the piecewise
extension to $[0, \infty)$, iterated weighted conformable derivatives, fundamental equivalence with
classical differentiation via the time reparametrization $\varphi'(t) = \psi(t)^{-1}$, algebraic
and calculus rules, the Khalil specialization $\psi(t) = t^{1-\alpha}$, and boundary sharpness at
$t = 0$ for $f(t) = \sqrt{t}$ at order $\alpha = 1/2$.

## Main declarations

- `FractionalCalculus.HasWeightedConformableDerivAt`,
  `FractionalCalculus.weightedConformableDeriv`:
  weighted conformable differentiability and derivative operator built from
  `FractionalCalculus.HasKernelLocalDerivAt` and `FractionalCalculus.kernelLocalDeriv`, together
  with bridges to `HasDerivAt (fun ε ↦ f (t + ε * ψ t)) f' 0` and `_root_.conformableDeriv`.
- `FractionalCalculus.HasWeightedConformableDerivAtZero`,
  `FractionalCalculus.weightedConformableDerivAtZero`,
  `FractionalCalculus.weightedConformableDerivOnIci`: right-hand limit definition at $t = 0$
  requiring existence on an open interval $(0, a)$ and convergence as $t \to 0^+$, and the
  piecewise operator on $[0, \infty)$.
- `FractionalCalculus.iteratedWeightedConformableDeriv`,
  `FractionalCalculus.iteratedWeightedConformableDeriv_khalil_eq`: $n$-fold iterated weighted
  conformable derivative and exact agreement with `_root_.iteratedConformableDeriv`.
- `FractionalCalculus.hasWeightedConformableDerivAt_iff_hasDerivAt`,
  `FractionalCalculus.weightedConformableDeriv_eq_smul_deriv`: equivalence with classical
  differentiation when $\psi(t) \neq 0$ and unconditional identity
  $D_\psi f(t) = \psi(t) \cdot f'(t)$.
- `FractionalCalculus.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv`,
  `FractionalCalculus.weightedConformableDeriv_eq_deriv_comp_inv`,
  `FractionalCalculus.iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv`: first-order
  and iterated time-reparametrization equivalence
  $D_\psi^n f(t) = (f \circ \varphi^{-1})^{(n)}(\varphi(t))$.
- `FractionalCalculus.weightedConformableDeriv_const`,
  `FractionalCalculus.weightedConformableDeriv_add`,
  `FractionalCalculus.weightedConformableDeriv_sub`,
  `FractionalCalculus.weightedConformableDeriv_smul`,
  `FractionalCalculus.weightedConformableDeriv_smul_fun`,
  `FractionalCalculus.weightedConformableDeriv_mul`,
  `FractionalCalculus.weightedConformableDeriv_comp`: linearity, Leibniz rules, and chain rule.
- `FractionalCalculus.khalil_reparam_hasDerivAt`,
  `FractionalCalculus.khalil_reparam_inv_hasDerivAt`,
  `FractionalCalculus.khalil_conformableDeriv_eq_deriv_comp_inv`,
  `FractionalCalculus.iteratedConformableDeriv_khalil_eq_iteratedDeriv_comp_inv`: specialization of
  `conformableDeriv` and `iteratedConformableDeriv` to $\varphi(t) = t^\alpha / \alpha$.
- `FractionalCalculus.weightedConformableDerivAtZero_khalil_sqrt`,
  `FractionalCalculus.not_weightedConformableDerivAtZero_eq_zero_mul_deriv_sqrt`: boundary
  sharpness witness showing $T_{1/2}(\sqrt{\cdot})(0^+) = 1/2$ whereas
  $0^{1/2} (\sqrt{\cdot})'(0) = 0$.

## References

* Aziz El Ghazouani, Fouad Ibrahim Abdou Amir, Khoulane Mohamed, M'hamed Elomari, *Time
  Reparametrization, Not Fractional Calculus: A Reassessment of the Conformable Derivative*,
  arXiv:2512.22366 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace FractionalCalculus

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : ℝ → E` has weighted conformable derivative `f'` with weight `ψ : ℝ → ℝ` at
`t` if `ε ↦ ε⁻¹ • (f (t + ε * ψ t) - f t)` tends to `f'` along `𝓝[≠] 0` (equivalently,
`ε ↦ f (t + ε * ψ t)` has classical derivative `f'` at `0`). -/
def HasWeightedConformableDerivAt (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  HasKernelLocalDerivAt (fun s _ ↦ ψ s) 0 f f' t

/-- Definitional characterization of `HasWeightedConformableDerivAt`. -/
theorem hasWeightedConformableDerivAt_def :
    HasWeightedConformableDerivAt (E := E) =
      fun ψ f f' t ↦ HasKernelLocalDerivAt (fun s _ ↦ ψ s) 0 f f' t := by
  rfl

/-- Characterization of `HasWeightedConformableDerivAt`. -/
theorem hasWeightedConformableDerivAt_iff (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E) (t : ℝ) :
    HasWeightedConformableDerivAt ψ f f' t ↔
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (f (t + ε * ψ t) - f t)) (𝓝[≠] 0) (𝓝 f') := by
  rfl

/-- Equivalence between `HasWeightedConformableDerivAt` and `HasKernelLocalDerivAt`. -/
theorem hasWeightedConformableDerivAt_iff_hasKernelLocalDerivAt (ψ : ℝ → ℝ) (f : ℝ → E)
    (f' : E) (t : ℝ) :
    HasWeightedConformableDerivAt ψ f f' t ↔
      HasKernelLocalDerivAt (fun s _ ↦ ψ s) 0 f f' t := by
  rfl

/-- Equivalence between `HasWeightedConformableDerivAt ψ f f' t` and classical differentiability
of `ε ↦ f (t + ε * ψ t)` at `0`. -/
theorem hasWeightedConformableDerivAt_iff_hasDerivAt_comp (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E)
    (t : ℝ) :
    HasWeightedConformableDerivAt ψ f f' t ↔
      HasDerivAt (fun ε : ℝ ↦ f (t + ε * ψ t)) f' 0 := by
  rw [hasWeightedConformableDerivAt_iff, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_mul, add_zero]

/-- The weighted conformable derivative of `f : ℝ → E` with weight `ψ : ℝ → ℝ` at `t`, built from
`kernelLocalDeriv` (taking the default value `0` when the limit does not exist). -/
def weightedConformableDeriv (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  kernelLocalDeriv (fun s _ ↦ ψ s) 0 f t

/-- Definitional unfolding of `weightedConformableDeriv`. -/
theorem weightedConformableDeriv_def (ψ : ℝ → ℝ) (f : ℝ → E) :
    weightedConformableDeriv ψ f = fun t ↦ kernelLocalDeriv (fun s _ ↦ ψ s) 0 f t := by
  rfl

/-- Pointwise evaluation formula for `weightedConformableDeriv`. -/
theorem weightedConformableDeriv_apply (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv ψ f t = kernelLocalDeriv (fun s _ ↦ ψ s) 0 f t := by
  rfl

/-- `weightedConformableDeriv ψ f t` coincides everywhere with
`deriv (fun ε ↦ f (t + ε * ψ t)) 0`. -/
theorem weightedConformableDeriv_eq_deriv_comp (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv ψ f t = deriv (fun ε : ℝ ↦ f (t + ε * ψ t)) 0 := by
  by_cases h : ∃ f' : E, HasWeightedConformableDerivAt ψ f f' t
  · obtain ⟨f', hf'⟩ := h
    have hk : HasKernelLocalDerivAt (fun s _ ↦ ψ s) 0 f f' t := hf'
    have hd : HasDerivAt (fun ε : ℝ ↦ f (t + ε * ψ t)) f' 0 :=
      (hasWeightedConformableDerivAt_iff_hasDerivAt_comp ψ f f' t).mp hf'
    rw [weightedConformableDeriv_apply, hk.kernelLocalDeriv, hd.deriv]
  · have hnk : ¬KernelLocalDifferentiableAt (fun s _ ↦ ψ s) 0 f t := h
    have hnd : ¬DifferentiableAt ℝ (fun ε : ℝ ↦ f (t + ε * ψ t)) 0 := by
      intro hdiff
      exact h ⟨_, (hasWeightedConformableDerivAt_iff_hasDerivAt_comp ψ f _ t).mpr hdiff.hasDerivAt⟩
    rw [weightedConformableDeriv_apply,
      kernelLocalDeriv_zero_of_not_kernelLocalDifferentiableAt hnk,
      deriv_zero_of_not_differentiableAt hnd]

/-- Uniqueness of the weighted conformable derivative at a point `t`. -/
theorem HasWeightedConformableDerivAt.unique {ψ : ℝ → ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasWeightedConformableDerivAt ψ f f₁' t)
    (h₂ : HasWeightedConformableDerivAt ψ f f₂' t) :
    f₁' = f₂' :=
  HasKernelLocalDerivAt.unique h₁ h₂

/-- When `HasWeightedConformableDerivAt ψ f f' t` holds, `weightedConformableDeriv ψ f t` equals
`f'`. -/
theorem HasWeightedConformableDerivAt.weightedConformableDeriv_eq {ψ : ℝ → ℝ} {f : ℝ → E}
    {f' : E} {t : ℝ} (h : HasWeightedConformableDerivAt ψ f f' t) :
    weightedConformableDeriv ψ f t = f' :=
  HasKernelLocalDerivAt.kernelLocalDeriv h

/-- Bridge from `HasWeightedConformableDerivAt` with Khalil weight `s ↦ s ^ (1 - α)` to
`_root_.HasConformableDerivAt α`. -/
theorem hasWeightedConformableDerivAt_khalil_iff (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) :
    HasWeightedConformableDerivAt (fun s ↦ s ^ (1 - α)) f f' t ↔ HasConformableDerivAt α f f' t :=
  Iff.rfl

/-- Bridge from `weightedConformableDeriv` with Khalil weight `s ↦ s ^ (1 - α)` to
`_root_.conformableDeriv α`. -/
theorem weightedConformableDeriv_khalil_eq (α : ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv (fun s ↦ s ^ (1 - α)) f t = conformableDeriv α f t := by
  rw [weightedConformableDeriv_apply, kernelLocalDeriv_eq_smul_deriv,
    ← kernelLocalDeriv_conformable_eq α f t, kernelLocalDeriv_eq_smul_deriv]

/-- A function `f : ℝ → E` has weighted conformable derivative `f'` at `0` (with weight `ψ`) if
`f` is weighted-conformably differentiable on some open interval `(0, a)` with `a > 0` and
`weightedConformableDeriv ψ f t` tends to `f'` as `t → 0⁺`. -/
def HasWeightedConformableDerivAtZero (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E) : Prop :=
  (∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a, ∃ g' : E, HasWeightedConformableDerivAt ψ f g' t) ∧
    Tendsto (weightedConformableDeriv ψ f) (nhdsWithin 0 (Ioi 0)) (nhds f')

/-- Definitional unfolding of `HasWeightedConformableDerivAtZero`. -/
theorem hasWeightedConformableDerivAtZero_def :
    HasWeightedConformableDerivAtZero (E := E) = fun ψ f f' ↦
      (∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a, ∃ g' : E, HasWeightedConformableDerivAt ψ f g' t) ∧
        Tendsto (weightedConformableDeriv ψ f) (nhdsWithin 0 (Ioi 0)) (nhds f') := by
  rfl

/-- Characterization of `HasWeightedConformableDerivAtZero`. -/
theorem hasWeightedConformableDerivAtZero_iff (ψ : ℝ → ℝ) (f : ℝ → E) (f' : E) :
    HasWeightedConformableDerivAtZero ψ f f' ↔
      (∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a, ∃ g' : E, HasWeightedConformableDerivAt ψ f g' t) ∧
        Tendsto (weightedConformableDeriv ψ f) (nhdsWithin 0 (Ioi 0)) (nhds f') :=
  Iff.rfl

/-- The weighted conformable derivative of `f : ℝ → E` at `0` with weight `ψ`, defined as the
right-hand limit of `weightedConformableDeriv ψ f` as `t → 0⁺`. -/
def weightedConformableDerivAtZero (ψ : ℝ → ℝ) (f : ℝ → E) : E :=
  limUnder (nhdsWithin 0 (Ioi 0)) (weightedConformableDeriv ψ f)

/-- Definitional unfolding of `weightedConformableDerivAtZero`. -/
theorem weightedConformableDerivAtZero_def (ψ : ℝ → ℝ) :
    weightedConformableDerivAtZero (E := E) ψ =
      fun f ↦ limUnder (nhdsWithin 0 (Ioi 0)) (weightedConformableDeriv ψ f) := by
  rfl

/-- Pointwise evaluation formula for `weightedConformableDerivAtZero`. -/
theorem weightedConformableDerivAtZero_apply (ψ : ℝ → ℝ) (f : ℝ → E) :
    weightedConformableDerivAtZero ψ f =
      limUnder (nhdsWithin 0 (Ioi 0)) (weightedConformableDeriv ψ f) := by
  rfl

/-- Uniqueness of the weighted conformable derivative at `0`. -/
theorem HasWeightedConformableDerivAtZero.unique {ψ : ℝ → ℝ} {f : ℝ → E} {f₁' f₂' : E}
    (h₁ : HasWeightedConformableDerivAtZero ψ f f₁')
    (h₂ : HasWeightedConformableDerivAtZero ψ f f₂') :
    f₁' = f₂' :=
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  tendsto_nhds_unique h₁.2 h₂.2

/-- When `HasWeightedConformableDerivAtZero ψ f f'` holds, `weightedConformableDerivAtZero ψ f`
equals `f'`. -/
theorem HasWeightedConformableDerivAtZero.weightedConformableDerivAtZero_eq
    {ψ : ℝ → ℝ} {f : ℝ → E} {f' : E} (h : HasWeightedConformableDerivAtZero ψ f f') :
    weightedConformableDerivAtZero ψ f = f' :=
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  h.2.limUnder_eq

/-- Piecewise weighted conformable derivative on `[0, ∞)` using `weightedConformableDerivAtZero`
at `t = 0` and `weightedConformableDeriv` for `t ≠ 0`. -/
def weightedConformableDerivOnIci (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if t = 0 then weightedConformableDerivAtZero ψ f else weightedConformableDeriv ψ f t

/-- Definitional unfolding of `weightedConformableDerivOnIci`. -/
theorem weightedConformableDerivOnIci_def (ψ : ℝ → ℝ) (f : ℝ → E) :
    weightedConformableDerivOnIci ψ f =
      fun t ↦
        if t = 0 then weightedConformableDerivAtZero ψ f else weightedConformableDeriv ψ f t := by
  rfl

/-- Pointwise evaluation formula for `weightedConformableDerivOnIci`. -/
theorem weightedConformableDerivOnIci_apply (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDerivOnIci ψ f t =
      if t = 0 then weightedConformableDerivAtZero ψ f else weightedConformableDeriv ψ f t := by
  rfl

@[simp]
theorem weightedConformableDerivOnIci_zero (ψ : ℝ → ℝ) (f : ℝ → E) :
    weightedConformableDerivOnIci ψ f 0 = weightedConformableDerivAtZero ψ f :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem weightedConformableDerivOnIci_of_ne_zero (ψ : ℝ → ℝ) (f : ℝ → E) {t : ℝ} (ht : t ≠ 0) :
    weightedConformableDerivOnIci ψ f t = weightedConformableDeriv ψ f t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- The `n`-fold iterated weighted conformable derivative with weight `ψ`. -/
def iteratedWeightedConformableDeriv (ψ : ℝ → ℝ) : ℕ → (ℝ → E) → ℝ → E
  | 0, f => f
  | n + 1, f => weightedConformableDeriv ψ (iteratedWeightedConformableDeriv ψ n f)

/-- Definitional unfolding of `iteratedWeightedConformableDeriv`. -/
theorem iteratedWeightedConformableDeriv_def (ψ : ℝ → ℝ) :
    iteratedWeightedConformableDeriv (E := E) ψ =
      fun n f ↦ Nat.rec f (fun _ ih ↦ weightedConformableDeriv ψ ih) n := by
  ext n f t
  induction n generalizing f t with
  | zero => rfl
  | succ n ih =>
    have hfun : iteratedWeightedConformableDeriv ψ n f =
        Nat.rec f (fun _ ih ↦ weightedConformableDeriv ψ ih) n := by
      ext s
      exact ih f s
    simp [iteratedWeightedConformableDeriv, hfun]

@[simp]
theorem iteratedWeightedConformableDeriv_zero (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedWeightedConformableDeriv ψ 0 f = f := by
  rfl

@[simp]
theorem iteratedWeightedConformableDeriv_succ (ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) :
    iteratedWeightedConformableDeriv ψ (n + 1) f =
      weightedConformableDeriv ψ (iteratedWeightedConformableDeriv ψ n f) := by
  rfl

/-- First-order iterated weighted conformable derivative equals `weightedConformableDeriv`. -/
theorem iteratedWeightedConformableDeriv_one (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedWeightedConformableDeriv ψ 1 f = weightedConformableDeriv ψ f := by
  rfl

/-- Step reversal for `iteratedWeightedConformableDeriv`. -/
theorem iteratedWeightedConformableDeriv_succ' (ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) :
    iteratedWeightedConformableDeriv ψ (n + 1) f =
      iteratedWeightedConformableDeriv ψ n (weightedConformableDeriv ψ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedWeightedConformableDeriv_succ, ih, iteratedWeightedConformableDeriv_succ]

/-- Bridge from `iteratedWeightedConformableDeriv` with Khalil weight `s ↦ s ^ (1 - α)` to
`_root_.iteratedConformableDeriv n α`. -/
theorem iteratedWeightedConformableDeriv_khalil_eq (α : ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedWeightedConformableDeriv (fun s ↦ s ^ (1 - α)) n f t =
      iteratedConformableDeriv n α f t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun :
        iteratedWeightedConformableDeriv (fun s ↦ s ^ (1 - α)) n f =
          iteratedConformableDeriv n α f :=
      funext ih
    rw [iteratedWeightedConformableDeriv_succ, hfun, iteratedConformableDeriv_succ,
      weightedConformableDeriv_khalil_eq]

end Definitions

section ClassicalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `ψ t ≠ 0`, weighted conformable differentiability of `f` at `t` with derivative `f'` is
equivalent to classical differentiability of `f` at `t` with derivative `(ψ t)⁻¹ • f'`. -/
theorem hasWeightedConformableDerivAt_iff_hasDerivAt {ψ : ℝ → ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hψ : ψ t ≠ 0) :
    HasWeightedConformableDerivAt ψ f f' t ↔ HasDerivAt f ((ψ t)⁻¹ • f') t :=
  hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero (F := fun s _ ↦ ψ s) (α := 0) hψ

/-- Any classical derivative `g'` of `f` at `t` induces the weighted conformable derivative
`ψ t • g'`, even when `ψ t = 0`. -/
theorem HasWeightedConformableDerivAt.of_hasDerivAt (ψ : ℝ → ℝ) {f : ℝ → E} {g' : E} {t : ℝ}
    (hf : HasDerivAt f g' t) :
    HasWeightedConformableDerivAt ψ f (ψ t • g') t :=
  hasKernelLocalDerivAt_of_hasDerivAt hf (fun s _ ↦ ψ s) 0

/-- When `ψ t ≠ 0`, `f` has classical derivative `g'` at `t` if and only if `f` has weighted
conformable derivative `ψ t • g'` at `t`. -/
theorem hasWeightedConformableDerivAt_smul_iff_hasDerivAt {ψ : ℝ → ℝ} {f : ℝ → E} {g' : E}
    {t : ℝ} (hψ : ψ t ≠ 0) :
    HasWeightedConformableDerivAt ψ f (ψ t • g') t ↔ HasDerivAt f g' t := by
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt hψ, smul_smul, inv_mul_cancel₀ hψ, one_smul]

/-- For every weight `ψ`, function `f`, and point `t`, the weighted conformable derivative equals
`ψ t • deriv f t`. -/
theorem weightedConformableDeriv_eq_smul_deriv (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv ψ f t = ψ t • deriv f t :=
  kernelLocalDeriv_eq_smul_deriv (fun s _ ↦ ψ s) 0 f t

/-- Sufficient condition for `HasWeightedConformableDerivAtZero`: if `f` is differentiable on
`(0, a)` for some `a > 0` and `ψ t • deriv f t → f'` as `t → 0⁺`, then
`HasWeightedConformableDerivAtZero ψ f f'`. -/
theorem hasWeightedConformableDerivAtZero_of_differentiableOn {ψ : ℝ → ℝ} {f : ℝ → E}
    {f' : E} {a : ℝ} (ha : 0 < a) (hf : DifferentiableOn ℝ f (Ioo 0 a))
    (htend : Tendsto (fun t ↦ ψ t • deriv f t) (nhdsWithin 0 (Ioi 0)) (nhds f')) :
    HasWeightedConformableDerivAtZero ψ f f' := by
  refine ⟨⟨a, ha, fun t ht ↦ ?_⟩, ?_⟩
  · have hdt : DifferentiableAt ℝ f t := hf.differentiableAt (isOpen_Ioo.mem_nhds ht)
    exact ⟨ψ t • deriv f t, HasWeightedConformableDerivAt.of_hasDerivAt ψ hdt.hasDerivAt⟩
  · have hfun : weightedConformableDeriv ψ f = fun t ↦ ψ t • deriv f t :=
      funext (weightedConformableDeriv_eq_smul_deriv ψ f)
    rwa [hfun]

end ClassicalEquivalence

section TimeReparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental time-reparametrization equivalence for `HasWeightedConformableDerivAt`: if
`φ_inv ∘ φ = id` on an open neighborhood `U` of `t`, `ψ t ≠ 0`, `φ'(t) = (ψ t)⁻¹`, and
`(φ_inv)'(φ t) = ψ t`, then `HasWeightedConformableDerivAt ψ f f' t` is equivalent to
`HasDerivAt (f ∘ φ_inv) f' (φ t)`. -/
theorem hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv {ψ φ φ_inv : ℝ → ℝ} {f : ℝ → E}
    {f' : E} {t : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht : t ∈ U)
    (hleft : LeftInvOn φ_inv φ U) (hφ : HasDerivAt φ (ψ t)⁻¹ t)
    (hφ_inv : HasDerivAt φ_inv (ψ t) (φ t)) (hψ : ψ t ≠ 0) :
    HasWeightedConformableDerivAt ψ f f' t ↔ HasDerivAt (f ∘ φ_inv) f' (φ t) := by
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt hψ]
  constructor
  · intro hf
    have hcomp : HasDerivAt (f ∘ φ_inv) (ψ t • ((ψ t)⁻¹ • f')) (φ t) := by
      have hf' : HasDerivAt f ((ψ t)⁻¹ • f') (φ_inv (φ t)) := by rwa [hleft ht]
      simpa [Function.comp_def] using hf'.scomp (φ t) hφ_inv
    rwa [smul_smul, mul_inv_cancel₀ hψ, one_smul] at hcomp
  · intro hf_inv
    have hcomp : HasDerivAt ((f ∘ φ_inv) ∘ φ) ((ψ t)⁻¹ • f') t := by
      simpa [Function.comp_def] using hf_inv.scomp t hφ
    have hev : (f ∘ φ_inv) ∘ φ =ᶠ[𝓝 t] f := by
      filter_upwards [hU.mem_nhds ht] with s hs
      simp [Function.comp_def, hleft hs]
    exact hcomp.congr_of_eventuallyEq hev.symm

/-- Fundamental time-reparametrization identity for `weightedConformableDeriv`: under a local
diffeomorphism `φ : U → V` with inverse `φ_inv : V → U` satisfying `φ'(t) = (ψ t)⁻¹` and
`ψ t ≠ 0`, `weightedConformableDeriv ψ f t` equals `deriv (f ∘ φ_inv) (φ t)`. -/
theorem weightedConformableDeriv_eq_deriv_comp_inv {ψ φ φ_inv : ℝ → ℝ} {f : ℝ → E} {t : ℝ}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (ht : t ∈ U) (hmaps : MapsTo φ U V)
    (hleft : LeftInvOn φ_inv φ U) (hright : RightInvOn φ_inv φ V)
    (hcont_inv : ContinuousOn φ_inv V) (hφ : HasDerivAt φ (ψ t)⁻¹ t) (hψ : ψ t ≠ 0) :
    weightedConformableDeriv ψ f t = deriv (f ∘ φ_inv) (φ t) := by
  have hφ_inv : HasDerivAt φ_inv (ψ t) (φ t) := by
    have h1 : HasDerivAt φ (ψ t)⁻¹ (φ_inv (φ t)) := by rwa [hleft ht]
    have h2 : ∀ᶠ y in 𝓝 (φ t), φ (φ_inv y) = y := by
      filter_upwards [hV.mem_nhds (hmaps ht)] with y hy
      exact hright hy
    have h3 : ContinuousAt φ_inv (φ t) := hcont_inv.continuousAt (hV.mem_nhds (hmaps ht))
    simpa [inv_inv] using HasDerivAt.of_local_left_inverse h3 h1 (inv_ne_zero hψ) h2
  by_cases hd : DifferentiableAt ℝ (f ∘ φ_inv) (φ t)
  · exact ((hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
      hU ht hleft hφ hφ_inv hψ).mpr hd.hasDerivAt).weightedConformableDeriv_eq
  · have hnc : ¬DifferentiableAt ℝ (fun ε : ℝ ↦ f (t + ε * ψ t)) 0 := by
      intro hdiff
      have hwc : HasWeightedConformableDerivAt ψ f _ t :=
        (hasWeightedConformableDerivAt_iff_hasDerivAt_comp ψ f _ t).mpr hdiff.hasDerivAt
      exact hd ((hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
        hU ht hleft hφ hφ_inv hψ).mp hwc).differentiableAt
    rw [weightedConformableDeriv_eq_deriv_comp, deriv_zero_of_not_differentiableAt hnc,
      deriv_zero_of_not_differentiableAt hd]

end TimeReparametrization

section CalculusRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted conformable derivative of a constant function is `0`. -/
theorem weightedConformableDeriv_const (ψ : ℝ → ℝ) (c : E) (t : ℝ) :
    weightedConformableDeriv ψ (fun _ : ℝ ↦ c) t = 0 := by
  simp [weightedConformableDeriv_apply]

/-- Linearity of `HasWeightedConformableDerivAt` under addition. -/
theorem HasWeightedConformableDerivAt.add {ψ : ℝ → ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasWeightedConformableDerivAt ψ f f' t)
    (hg : HasWeightedConformableDerivAt ψ g g' t) :
    HasWeightedConformableDerivAt ψ (fun s ↦ f s + g s) (f' + g') t :=
  HasKernelLocalDerivAt.add hf hg

/-- Linearity of `HasWeightedConformableDerivAt` under subtraction. -/
theorem HasWeightedConformableDerivAt.sub {ψ : ℝ → ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasWeightedConformableDerivAt ψ f f' t)
    (hg : HasWeightedConformableDerivAt ψ g g' t) :
    HasWeightedConformableDerivAt ψ (fun s ↦ f s - g s) (f' - g') t :=
  HasKernelLocalDerivAt.sub hf hg

/-- Linearity of `HasWeightedConformableDerivAt` under constant scalar multiplication. -/
theorem HasWeightedConformableDerivAt.const_smul {ψ : ℝ → ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (c : ℝ) (hf : HasWeightedConformableDerivAt ψ f f' t) :
    HasWeightedConformableDerivAt ψ (fun s ↦ c • f s) (c • f') t :=
  HasKernelLocalDerivAt.const_smul c hf

/-- Product rule for `HasWeightedConformableDerivAt` of a scalar-valued function and a
vector-valued function. -/
theorem HasWeightedConformableDerivAt.smul {ψ c : ℝ → ℝ} {f : ℝ → E} {c' : ℝ} {f' : E} {t : ℝ}
    (hc : HasWeightedConformableDerivAt ψ c c' t)
    (hf : HasWeightedConformableDerivAt ψ f f' t) :
    HasWeightedConformableDerivAt ψ (fun s ↦ c s • f s) (c' • f t + c t • f') t := by
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt_comp] at hc hf ⊢
  have h : HasDerivAt (fun ε : ℝ ↦ c (t + ε * ψ t) • f (t + ε * ψ t))
      (c (t + 0 * ψ t) • f' + c' • f (t + 0 * ψ t)) 0 :=
    HasDerivAt.smul hc hf
  have h0 : c (t + 0 * ψ t) • f' + c' • f (t + 0 * ψ t) = c' • f t + c t • f' := by
    simp [add_comm]
  rwa [h0] at h

/-- Additivity of the weighted conformable derivative for classically differentiable functions. -/
theorem weightedConformableDeriv_add {ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    weightedConformableDeriv ψ (fun s ↦ f s + g s) t =
      weightedConformableDeriv ψ f t + weightedConformableDeriv ψ g t := by
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv,
    weightedConformableDeriv_eq_smul_deriv, deriv_fun_add hf hg, smul_add]

/-- Subtractivity of the weighted conformable derivative for classically differentiable
functions. -/
theorem weightedConformableDeriv_sub {ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    weightedConformableDeriv ψ (fun s ↦ f s - g s) t =
      weightedConformableDeriv ψ f t - weightedConformableDeriv ψ g t := by
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv,
    weightedConformableDeriv_eq_smul_deriv, deriv_fun_sub hf hg, smul_sub]

/-- Homogeneity of the weighted conformable derivative under constant scalar multiplication. -/
theorem weightedConformableDeriv_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    weightedConformableDeriv ψ (fun s ↦ c • f s) t = c • weightedConformableDeriv ψ f t := by
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv]
  change ψ t • deriv (c • f) t = c • ψ t • deriv f t
  rw [deriv_const_smul_field, smul_comm]

/-- Product rule for the weighted conformable derivative of `s ↦ c s • f s`. -/
theorem weightedConformableDeriv_smul_fun {ψ c : ℝ → ℝ} {f : ℝ → E} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hf : DifferentiableAt ℝ f t) :
    weightedConformableDeriv ψ (fun s ↦ c s • f s) t =
      weightedConformableDeriv ψ c t • f t + c t • weightedConformableDeriv ψ f t := by
  have h : deriv (fun s ↦ c s • f s) t = c t • deriv f t + deriv c t • f t :=
    (hc.hasDerivAt.smul hf.hasDerivAt).deriv
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv,
    weightedConformableDeriv_eq_smul_deriv, h, smul_add, smul_smul, smul_smul,
    mul_comm (ψ t) (c t), smul_eq_mul, ← mul_smul, add_comm]

/-- Product rule for `HasWeightedConformableDerivAt` in a normed `ℝ`-algebra. -/
theorem HasWeightedConformableDerivAt.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ψ : ℝ → ℝ} {f g : ℝ → A} {f' g' : A} {t : ℝ}
    (hf : HasWeightedConformableDerivAt ψ f f' t)
    (hg : HasWeightedConformableDerivAt ψ g g' t) :
    HasWeightedConformableDerivAt ψ (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt_comp] at hf hg ⊢
  have h : HasDerivAt (fun ε : ℝ ↦ f (t + ε * ψ t) * g (t + ε * ψ t))
      (f' * g (t + 0 * ψ t) + f (t + 0 * ψ t) * g') 0 :=
    HasDerivAt.mul hf hg
  simpa using h

/-- Leibniz rule for the weighted conformable derivative in a normed `ℝ`-algebra. -/
theorem weightedConformableDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ψ : ℝ → ℝ} {f g : ℝ → A} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    weightedConformableDeriv ψ (fun s ↦ f s * g s) t =
      weightedConformableDeriv ψ f t * g t + f t * weightedConformableDeriv ψ g t := by
  have h : deriv (fun s ↦ f s * g s) t = deriv f t * g t + f t * deriv g t :=
    (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv,
    weightedConformableDeriv_eq_smul_deriv, h, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Chain rule for `HasWeightedConformableDerivAt` of a composition `g ∘ f`. -/
theorem HasWeightedConformableDerivAt.scomp {ψ : ℝ → ℝ} {f : ℝ → ℝ} {g : ℝ → E}
    {f' : ℝ} {g' : E} {t : ℝ}
    (hg : HasDerivAt g g' (f t)) (hf : HasWeightedConformableDerivAt ψ f f' t) :
    HasWeightedConformableDerivAt ψ (g ∘ f) (f' • g') t := by
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt_comp] at hf ⊢
  have hgt : HasDerivAt g g' (f (t + 0 * ψ t)) := by simpa using hg
  simpa [Function.comp_def] using hgt.scomp (0 : ℝ) hf

/-- Chain rule for the weighted conformable derivative of a composition `g ∘ f`. -/
theorem weightedConformableDeriv_comp {ψ : ℝ → ℝ} {f : ℝ → ℝ} {g : ℝ → E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (f t)) (hf : DifferentiableAt ℝ f t) :
    weightedConformableDeriv ψ (g ∘ f) t =
      weightedConformableDeriv ψ f t • deriv g (f t) := by
  have h := (hg.hasDerivAt.scomp t hf.hasDerivAt).deriv
  rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv, h,
    smul_eq_mul, smul_smul]

end CalculusRules

section Iterated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated weighted conformable derivative identity under smooth time reparametrization: if `φ`
and `φ_inv` are smooth mutual inverses between open sets `U` and `V` with `ψ s ≠ 0` and
`HasDerivAt φ (ψ s)⁻¹ s` on `U`, then for every `n : ℕ` and `t ∈ U`,
`iteratedWeightedConformableDeriv ψ n f t = iteratedDeriv n (f ∘ φ_inv) (φ t)`. -/
theorem iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv {ψ φ φ_inv : ℝ → ℝ}
    {f : ℝ → E} {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo φ U V)
    (hleft : LeftInvOn φ_inv φ U) (hright : RightInvOn φ_inv φ V)
    (hφinv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ_inv V)
    (hψ : ∀ s ∈ U, ψ s ≠ 0) (hφ : ∀ s ∈ U, HasDerivAt φ (ψ s)⁻¹ s) (n : ℕ) :
    ∀ t ∈ U,
      iteratedWeightedConformableDeriv ψ n f t = iteratedDeriv n (f ∘ φ_inv) (φ t) := by
  induction n with
  | zero =>
    intro t ht
    simp [iteratedWeightedConformableDeriv_zero, iteratedDeriv_zero, Function.comp_def, hleft ht]
  | succ n ih =>
    intro t ht
    rw [iteratedWeightedConformableDeriv_succ, iteratedDeriv_succ]
    have hevU : iteratedWeightedConformableDeriv ψ n f =ᶠ[𝓝 t]
        (iteratedDeriv n (f ∘ φ_inv)) ∘ φ := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact ih s hs
    have hd_eq : deriv (iteratedWeightedConformableDeriv ψ n f) t =
        deriv ((iteratedDeriv n (f ∘ φ_inv)) ∘ φ) t :=
      hevU.deriv_eq
    have hstep1 : weightedConformableDeriv ψ (iteratedWeightedConformableDeriv ψ n f) t =
        weightedConformableDeriv ψ ((iteratedDeriv n (f ∘ φ_inv)) ∘ φ) t := by
      rw [weightedConformableDeriv_eq_smul_deriv, weightedConformableDeriv_eq_smul_deriv, hd_eq]
    have hstep2 : weightedConformableDeriv ψ ((iteratedDeriv n (f ∘ φ_inv)) ∘ φ) t =
        deriv (((iteratedDeriv n (f ∘ φ_inv)) ∘ φ) ∘ φ_inv) (φ t) :=
      weightedConformableDeriv_eq_deriv_comp_inv hU hV ht hmaps hleft hright
        hφinv_smooth.continuousOn (hφ t ht) (hψ t ht)
    have hevV : ((iteratedDeriv n (f ∘ φ_inv)) ∘ φ) ∘ φ_inv =ᶠ[𝓝 (φ t)]
        iteratedDeriv n (f ∘ φ_inv) := by
      filter_upwards [hV.mem_nhds (hmaps ht)] with y hy
      simp [Function.comp_def, hright hy]
    rw [hstep1, hstep2, hevV.deriv_eq]

end Iterated

section Khalil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of the Khalil time reparametrization `s ↦ s ^ α / α` for `0 < s` and `α ≠ 0`. -/
theorem khalil_reparam_hasDerivAt {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ α / α) (t ^ (1 - α))⁻¹ t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (1 * α * t ^ (α - 1)) t :=
    (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ α / α) ((1 * α * t ^ (α - 1)) / α) t :=
    h1.div_const α
  have hval : (1 * α * t ^ (α - 1)) / α = (t ^ (1 - α))⁻¹ := by
    rw [one_mul, mul_div_cancel_left₀ _ hα, ← Real.rpow_neg ht.le, neg_sub]
  rwa [hval] at h2

/-- Derivative of the inverse Khalil time reparametrization `u ↦ (α * u) ^ α⁻¹` at `t ^ α / α`
for `0 < α` and `0 < t`. -/
theorem khalil_reparam_inv_hasDerivAt {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (α * u) ^ α⁻¹) (t ^ (1 - α)) (t ^ α / α) := by
  have hpos : 0 < α * (t ^ α / α) := by
    rw [mul_div_cancel₀ _ hα.ne']
    exact Real.rpow_pos_of_pos ht α
  have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α (t ^ α / α) := by
    simpa using (hasDerivAt_id (t ^ α / α)).const_mul α
  have hpow : HasDerivAt (fun u : ℝ ↦ (α * u) ^ α⁻¹)
      (α * α⁻¹ * (α * (t ^ α / α)) ^ (α⁻¹ - 1)) (t ^ α / α) :=
    hlin.rpow_const (Or.inl hpos.ne')
  have hval : α * α⁻¹ * (α * (t ^ α / α)) ^ (α⁻¹ - 1) = t ^ (1 - α) := by
    rw [mul_inv_cancel₀ hα.ne', one_mul, mul_div_cancel₀ _ hα.ne',
      ← Real.rpow_mul ht.le]
    congr 1
    field_simp [hα.ne']
  rwa [hval] at hpow

private lemma khalil_reparam_mapsTo {α : ℝ} (hα : 0 < α) :
    MapsTo (fun s : ℝ ↦ s ^ α / α) (Ioi 0) (Ioi 0) := by
  intro s hs
  exact div_pos (Real.rpow_pos_of_pos hs α) hα

private lemma khalil_reparam_leftInvOn {α : ℝ} (hα : 0 < α) :
    LeftInvOn (fun u : ℝ ↦ (α * u) ^ α⁻¹) (fun s : ℝ ↦ s ^ α / α) (Ioi 0) := by
  intro s hs
  dsimp only
  rw [mul_div_cancel₀ _ hα.ne', ← Real.rpow_mul (le_of_lt hs), mul_inv_cancel₀ hα.ne',
    Real.rpow_one]

private lemma khalil_reparam_rightInvOn {α : ℝ} (hα : 0 < α) :
    RightInvOn (fun u : ℝ ↦ (α * u) ^ α⁻¹) (fun s : ℝ ↦ s ^ α / α) (Ioi 0) := by
  intro u hu
  dsimp only
  have hu' : 0 ≤ α * u := mul_nonneg hα.le (le_of_lt hu)
  rw [← Real.rpow_mul hu', inv_mul_cancel₀ hα.ne', Real.rpow_one, mul_div_cancel_left₀ _ hα.ne']

private lemma khalil_reparam_inv_contDiffOn {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (α * u) ^ α⁻¹) (Ioi 0) := by
  intro u hu
  have hu_pos : 0 < α * u := mul_pos hα hu
  have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ α * x) u :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hrpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y ^ α⁻¹) (α * u) :=
    contDiffAt_infty.mpr fun n ↦ Real.contDiffAt_rpow_const (n := n) (Or.inl hu_pos.ne')
  exact (hrpow.comp u hlin).contDiffWithinAt

/-- Representation of Khalil's conformable derivative of order `α > 0` at `t > 0` via the
reparametrized classical derivative `(f ∘ φ_inv)'(t ^ α / α)`. -/
theorem khalil_conformableDeriv_eq_deriv_comp_inv {α : ℝ} (hα : 0 < α) (f : ℝ → E)
    {t : ℝ} (ht : 0 < t) :
    conformableDeriv α f t = deriv (f ∘ fun u : ℝ ↦ (α * u) ^ α⁻¹) (t ^ α / α) := by
  rw [← weightedConformableDeriv_khalil_eq]
  exact weightedConformableDeriv_eq_deriv_comp_inv isOpen_Ioi isOpen_Ioi ht
    (khalil_reparam_mapsTo hα) (khalil_reparam_leftInvOn hα) (khalil_reparam_rightInvOn hα)
    (khalil_reparam_inv_contDiffOn hα).continuousOn (khalil_reparam_hasDerivAt hα.ne' ht)
    (Real.rpow_pos_of_pos ht (1 - α)).ne'

/-- Iterated Khalil conformable derivative identity: for `0 < α`, `n : ℕ`, and `0 < t`, the
`n`-fold sequential Khalil conformable derivative equals the `n`-th classical derivative of
`u ↦ f ((α * u) ^ α⁻¹)` at `t ^ α / α`. -/
theorem iteratedConformableDeriv_khalil_eq_iteratedDeriv_comp_inv {α : ℝ} (hα : 0 < α)
    (n : ℕ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    iteratedConformableDeriv n α f t =
      iteratedDeriv n (f ∘ fun u : ℝ ↦ (α * u) ^ α⁻¹) (t ^ α / α) := by
  rw [← iteratedWeightedConformableDeriv_khalil_eq]
  exact iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv isOpen_Ioi isOpen_Ioi
    (khalil_reparam_mapsTo hα) (khalil_reparam_leftInvOn hα) (khalil_reparam_rightInvOn hα)
    (khalil_reparam_inv_contDiffOn hα)
    (fun s hs ↦ (Real.rpow_pos_of_pos hs (1 - α)).ne')
    (fun s hs ↦ khalil_reparam_hasDerivAt hα.ne' hs) n t ht

end Khalil

section BoundaryWitness

private lemma khalil_half_sqrt_deriv_pos {t : ℝ} (ht : 0 < t) :
    HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt (1 / 2 : ℝ) t := by
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hψ : t ^ (1 - (1 / 2 : ℝ)) = Real.sqrt t := by
    rw [h1, Real.sqrt_eq_rpow]
  have hψ_ne : t ^ (1 - (1 / 2 : ℝ)) ≠ 0 := by
    rw [hψ]
    exact (Real.sqrt_pos.mpr ht).ne'
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt
    (ψ := fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) hψ_ne]
  have hval : (t ^ (1 - (1 / 2 : ℝ)))⁻¹ • (1 / 2 : ℝ) = 1 / (2 * Real.sqrt t) := by
    rw [smul_eq_mul, hψ]
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  rw [hval]
  exact Real.hasDerivAt_sqrt ht.ne'

private lemma not_differentiableAt_sqrt_zero : ¬DifferentiableAt ℝ Real.sqrt 0 := by
  intro hd
  have h0 : deriv Real.sqrt 0 = 0 := by
    have hle : Real.sqrt =ᶠ[nhdsWithin (0 : ℝ) (Iic 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_eq_zero_of_nonpos hx
    have hwithin : HasDerivWithinAt Real.sqrt (deriv Real.sqrt 0) (Iic 0) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hzero : HasDerivWithinAt Real.sqrt 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq hle
        Real.sqrt_zero
    exact (hwithin.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hzero.derivWithin (uniqueDiffWithinAt_Iic 0))
  have ht : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.sqrt x - Real.sqrt 0))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (h0 ▸ hd.hasDerivAt)).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne'))
    simpa [smul_eq_mul] using h
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
      (1 : ℝ) ≤ x⁻¹ * (Real.sqrt x - Real.sqrt 0) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    have hsq : Real.sqrt x ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx.2.le
    have hmul : x ≤ Real.sqrt x := by
      have : Real.sqrt x * Real.sqrt x ≤ Real.sqrt x * 1 :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
      simpa [Real.mul_self_sqrt hx.1.le] using this
    rw [Real.sqrt_zero, sub_zero, inv_mul_eq_div, one_le_div hx.1]
    exact hmul
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hle1 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht hev
  linarith

/-- Boundary sharpness witness at `t = 0`: for `α = 1 / 2` and `f = Real.sqrt`, the right-hand
limit weighted conformable derivative exists at `0` and equals `1 / 2`. -/
theorem weightedConformableDerivAtZero_khalil_sqrt :
    HasWeightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt (1 / 2 : ℝ) ∧
      weightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt = 1 / 2 := by
  have hex : ∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a,
      ∃ g' : ℝ,
        HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt g' t :=
    ⟨1, zero_lt_one, fun t ht ↦ ⟨1 / 2, khalil_half_sqrt_deriv_pos ht.1⟩⟩
  have htend : Tendsto
      (weightedConformableDeriv (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (khalil_half_sqrt_deriv_pos ht).weightedConformableDeriv_eq.symm
  have hz : HasWeightedConformableDerivAtZero
      (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt (1 / 2 : ℝ) :=
    ⟨hex, htend⟩
  exact ⟨hz, hz.weightedConformableDerivAtZero_eq⟩

/-- Boundary sharpness at `t = 0`: `weightedConformableDerivAtZero` for `α = 1 / 2` and
`Real.sqrt` equals `1 / 2`, whereas `0 ^ (1 - 1 / 2) * deriv Real.sqrt 0` vanishes. -/
theorem not_weightedConformableDerivAtZero_eq_zero_mul_deriv_sqrt :
    weightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) Real.sqrt ≠
      (0 : ℝ) ^ (1 - (1 / 2 : ℝ)) * deriv Real.sqrt 0 := by
  rw [weightedConformableDerivAtZero_khalil_sqrt.2,
    deriv_zero_of_not_differentiableAt not_differentiableAt_sqrt_zero, mul_zero]
  norm_num

end BoundaryWitness

end FractionalCalculus
