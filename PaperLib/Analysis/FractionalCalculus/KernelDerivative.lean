module

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kernel-Weighted, Non-Conformable, Path, Affine, and Backward-Difference Local Operators

Formalizes kernel-weighted local derivatives $N_F^\alpha$, non-conformable operators ${}_1N^\alpha$
and integrals ${}_1J_{t_0}^\alpha$ with both FTCs, Mingarelli $p$-derivatives and Katugampola
conformable derivatives on $(0, \infty)$, affine-increment operators $DH_\beta^\alpha$ with twisted
Leibniz rule, and $n$-th order backward differences $G_T^\alpha$ converging to $T^n f^{(n)}(t)$.

## Main declarations

* `FractionalCalculus.kernelLocalDiffQuot`, `FractionalCalculus.HasKernelLocalDerivAt`,
  `FractionalCalculus.KernelLocalDifferentiableAt`, `FractionalCalculus.kernelLocalDeriv`,
  `FractionalCalculus.hasKernelLocalDerivAt_of_hasDerivAt`,
  `FractionalCalculus.hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero`,
  `FractionalCalculus.kernelLocalDeriv_eq_smul_deriv`,
  `FractionalCalculus.kernelLocalDeriv_one_eq_deriv`,
  `FractionalCalculus.hasKernelLocalDerivAt_conformable_iff`,
  `FractionalCalculus.kernelLocalDeriv_conformable_eq`.
* `FractionalCalculus.nonConformableKernel`, `FractionalCalculus.nonConformableDiffQuot`,
  `FractionalCalculus.HasNonConformableDerivAt`,
  `FractionalCalculus.NonConformableDifferentiableAt`,
  `FractionalCalculus.nonConformableDeriv`, `FractionalCalculus.nonConformableIntegral`,
  `FractionalCalculus.hasNonConformableDerivAt_nonConformableIntegral`,
  `FractionalCalculus.nonConformableIntegral_nonConformableDeriv_eq_sub`.
* `FractionalCalculus.pathDiffQuot`, `FractionalCalculus.HasPathDerivAt`,
  `FractionalCalculus.PathDifferentiableAt`, `FractionalCalculus.pathDeriv`,
  `FractionalCalculus.hasDerivAt_comp_hasPathDerivAt`,
  `FractionalCalculus.katugampolaDiffQuot`, `FractionalCalculus.HasKatugampolaDerivAt`,
  `FractionalCalculus.KatugampolaDifferentiableAt`, `FractionalCalculus.katugampolaDeriv`,
  `FractionalCalculus.hasKatugampolaDerivAt_iff_hasDerivAt`,
  `FractionalCalculus.hasKatugampolaDerivAt_iff_hasConformableDerivAt`,
  `FractionalCalculus.katugampolaDeriv_eq_conformableDeriv`.
* `FractionalCalculus.affineKernelDiffQuot`, `FractionalCalculus.HasAffineKernelDerivAt`,
  `FractionalCalculus.AffineKernelDifferentiableAt`, `FractionalCalculus.affineKernelDeriv`,
  `FractionalCalculus.hasAffineKernelDerivAt_of_hasKernelLocalDerivAt`,
  `FractionalCalculus.affineKernelDeriv_mul_of_hasKernelLocalDerivAt`.
* `FractionalCalculus.backwardDiffOrder`,
  `FractionalCalculus.sum_neg_one_pow_mul_choose_mul_pow_eq_zero`,
  `FractionalCalculus.sum_neg_one_pow_mul_choose_mul_pow_self`,
  `FractionalCalculus.tendsto_backwardDiffOrder_of_contDiffAt`.

## References

* Juan E. Nápoles Valdés, *Local Fractional Calculus currently. A Mosaic of Definitions and the
  Quest for Unification*, arXiv:2508.19253 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Nat

namespace FractionalCalculus

private lemma tendsto_mul_const_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ε * c) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by have h : Continuous (fun ε : ℝ ↦ ε * c) := continuous_id.mul continuous_const
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun _ hε ↦ mul_ne_zero hε hc⟩

private lemma tendsto_add_mul_nhds (t c : ℝ) :
    Tendsto (fun ε : ℝ ↦ t + ε * c) (𝓝[≠] 0) (𝓝 t) := by
  have h : Continuous (fun ε : ℝ ↦ t + ε * c) :=
    continuous_const.add (continuous_id.mul continuous_const)
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ### 1. Kernel-Weighted Local Derivative ($N_F^\alpha$) -/

section KernelLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel-weighted difference quotient `ε⁻¹ • (f (t + ε * F t α) - f t)`. -/
noncomputable def kernelLocalDiffQuot (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (f (t + ε * F t α) - f t)

/-- Definitional unfolding formula for `kernelLocalDiffQuot`. -/
theorem kernelLocalDiffQuot_def (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    kernelLocalDiffQuot F α f t ε = ε⁻¹ • (f (t + ε * F t α) - f t) := rfl

/-- Pointwise evaluation formula for `kernelLocalDiffQuot`. -/
@[simp, grind =] theorem kernelLocalDiffQuot_apply (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E)
    (t ε : ℝ) : kernelLocalDiffQuot F α f t ε = ε⁻¹ • (f (t + ε * F t α) - f t) := rfl

/-- At `ε = 0`, `kernelLocalDiffQuot` vanishes. -/
@[simp high] theorem kernelLocalDiffQuot_zero (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t : ℝ) :
    kernelLocalDiffQuot F α f t 0 = 0 := by simp [kernelLocalDiffQuot_apply]

/-- Scalar division form of `kernelLocalDiffQuot`. -/
theorem kernelLocalDiffQuot_real_apply (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    kernelLocalDiffQuot F α f t ε = (f (t + ε * F t α) - f t) / ε := by
  rw [kernelLocalDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

/-- `f : ℝ → E` has `F`-kernel local derivative `f'` of order `α` at `t`. -/
def HasKernelLocalDerivAt (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Tendsto (kernelLocalDiffQuot F α f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Definitional characterization of `HasKernelLocalDerivAt`. -/
theorem hasKernelLocalDerivAt_def {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasKernelLocalDerivAt F α f f' t ↔ Tendsto (kernelLocalDiffQuot F α f t) (𝓝[≠] 0) (𝓝 f') :=
  Iff.rfl

/-- Simp characterization of `HasKernelLocalDerivAt`. -/
@[simp, grind =] theorem hasKernelLocalDerivAt_iff {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {f' : E}
    {t : ℝ} : HasKernelLocalDerivAt F α f f' t ↔
      Tendsto (kernelLocalDiffQuot F α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Scalar difference-quotient characterization of `HasKernelLocalDerivAt`. -/
theorem hasKernelLocalDerivAt_real_iff {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasKernelLocalDerivAt F α f f' t ↔
      Tendsto (fun ε : ℝ ↦ (f (t + ε * F t α) - f t) / ε) (𝓝[≠] 0) (𝓝 f') := by
  simp only [hasKernelLocalDerivAt_iff, ← kernelLocalDiffQuot_real_apply]

/-- Uniqueness of the `F`-kernel local derivative at `t`. -/
theorem HasKernelLocalDerivAt.unique {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasKernelLocalDerivAt F α f f₁' t) (h₂ : HasKernelLocalDerivAt F α f f₂' t) :
    f₁' = f₂' := tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `(F, α)`-locally differentiable at `t`. -/
def KernelLocalDifferentiableAt (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasKernelLocalDerivAt F α f f' t

/-- Definitional characterization of `KernelLocalDifferentiableAt`. -/
theorem kernelLocalDifferentiableAt_def {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {t : ℝ} :
    KernelLocalDifferentiableAt F α f t ↔ ∃ f' : E, HasKernelLocalDerivAt F α f f' t := Iff.rfl

/-- Equational characterization of `KernelLocalDifferentiableAt` for `grind`. -/
@[grind =] theorem kernelLocalDifferentiableAt_iff {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {t : ℝ} :
  KernelLocalDifferentiableAt F α f t ↔ ∃ f' : E, HasKernelLocalDerivAt F α f f' t := Iff.rfl

/-- Witness of `KernelLocalDifferentiableAt` from `HasKernelLocalDerivAt`. -/
theorem HasKernelLocalDerivAt.kernelLocalDifferentiableAt {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {f' : E} {t : ℝ} (h : HasKernelLocalDerivAt F α f f' t) :
    KernelLocalDifferentiableAt F α f t := ⟨f', h⟩

/-- The `(F, α)`-kernel local derivative of `f : ℝ → E` at `t`, with `0` fallback. -/
noncomputable def kernelLocalDeriv (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : KernelLocalDifferentiableAt F α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `kernelLocalDeriv`. -/
theorem kernelLocalDeriv_def (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (KernelLocalDifferentiableAt F α f t)] : kernelLocalDeriv F α f t =
      if h : KernelLocalDifferentiableAt F α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `kernelLocalDeriv F α f t` is the kernel local derivative when differentiable. -/
theorem KernelLocalDifferentiableAt.hasKernelLocalDerivAt {F : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {t : ℝ} (h : KernelLocalDifferentiableAt F α f t) :
    HasKernelLocalDerivAt F α f (kernelLocalDeriv F α f t) t := by
  classical rw [kernelLocalDeriv_def, dite_eq_left h]; exact h.choose_spec

/-- Any kernel local derivative `f'` of `f` at `t` equals `kernelLocalDeriv F α f t`. -/
theorem HasKernelLocalDerivAt.kernelLocalDeriv {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {f' : E}
    {t : ℝ} (h : HasKernelLocalDerivAt F α f f' t) :
    kernelLocalDeriv F α f t = f' := h.kernelLocalDifferentiableAt.hasKernelLocalDerivAt.unique h

/-- Totalized fallback: `kernelLocalDeriv F α f t = 0` when not locally differentiable. -/
theorem kernelLocalDeriv_zero_of_not_kernelLocalDifferentiableAt {F : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {t : ℝ} (h : ¬ KernelLocalDifferentiableAt F α f t) :
    kernelLocalDeriv F α f t = 0 := by classical rw [kernelLocalDeriv_def, dite_eq_right h]

/-- Ordinary differentiability at `t` implies `F`-kernel local differentiability at `t` with
derivative `F t α • f'`, unconditionally for all `F t α`. -/
theorem hasKernelLocalDerivAt_of_hasDerivAt {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (F : ℝ → ℝ → ℝ) (α : ℝ) :
    HasKernelLocalDerivAt F α f (F t α • f') t := by
  rw [hasKernelLocalDerivAt_iff]
  have hg : HasDerivAt (fun ε : ℝ ↦ t + ε * F t α) (F t α) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const (F t α)).const_add t
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp
    ((by simpa using hf : HasDerivAt f f' (t + 0 * F t α)).scomp 0 hg)
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero] at hsl; exact hsl

/-- When `F t α ≠ 0`, `HasKernelLocalDerivAt F α f f' t ↔ HasDerivAt f ((F t α)⁻¹ • f') t`. -/
theorem hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero {F : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {f' : E} {t : ℝ} (hF : F t α ≠ 0) :
    HasKernelLocalDerivAt F α f f' t ↔ HasDerivAt f ((F t α)⁻¹ • f') t := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa [smul_inv_smul₀ hF] using hasKernelLocalDerivAt_of_hasDerivAt h F α⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((continuous_const_smul (F t α)⁻¹).tendsto f').comp
    (h.comp (tendsto_mul_const_nhdsWithin_zero (inv_ne_zero hF)))).congr'
    (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  simp only [Function.comp_def, kernelLocalDiffQuot_apply, mul_assoc, inv_mul_cancel₀ hF,
    mul_one, mul_inv_rev, inv_inv, smul_smul, inv_mul_cancel_left₀ hF]

private lemma kernelLocalDifferentiableAt_iff_differentiableAt_of_ne_zero {F : ℝ → ℝ → ℝ}
    {α : ℝ} {f : ℝ → E} {t : ℝ} (hF : F t α ≠ 0) :
    KernelLocalDifferentiableAt F α f t ↔ DifferentiableAt ℝ f t :=
  ⟨fun ⟨_, h⟩ ↦ ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp h).differentiableAt,
   fun h ↦ (hasKernelLocalDerivAt_of_hasDerivAt h.hasDerivAt F α).kernelLocalDifferentiableAt⟩

/-- Unconditionally, `kernelLocalDeriv F α f t = F t α • deriv f t`. -/
theorem kernelLocalDeriv_eq_smul_deriv (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t : ℝ) :
    kernelLocalDeriv F α f t = F t α • deriv f t := by
  by_cases hF : F t α = 0
  · have hz : HasKernelLocalDerivAt F α f 0 t :=
      tendsto_const_nhds.congr fun ε ↦ by simp [kernelLocalDiffQuot_apply, hF]
    rw [hz.kernelLocalDeriv, hF, zero_smul]
  · by_cases hf : DifferentiableAt ℝ f t
    · exact (hasKernelLocalDerivAt_of_hasDerivAt hf.hasDerivAt F α).kernelLocalDeriv
    · rw [kernelLocalDeriv_zero_of_not_kernelLocalDifferentiableAt
        (fun hc ↦ hf ((kernelLocalDifferentiableAt_iff_differentiableAt_of_ne_zero hF).mp hc)),
        deriv_zero_of_not_differentiableAt hf, smul_zero]

/-- Constant functions have `F`-kernel local derivative `0` at every `t : ℝ`. -/
theorem hasKernelLocalDerivAt_const (F : ℝ → ℝ → ℝ) (α : ℝ) (c : E) (t : ℝ) :
    HasKernelLocalDerivAt F α (fun _ ↦ c) 0 t :=
  tendsto_const_nhds.congr fun ε ↦ by simp [kernelLocalDiffQuot_apply]

/-- The `F`-kernel local derivative of a constant function is `0`. -/
@[simp] theorem kernelLocalDeriv_const (F : ℝ → ℝ → ℝ) (α : ℝ) (c : E) (t : ℝ) :
  kernelLocalDeriv F α (fun _ ↦ c) t = 0 := (hasKernelLocalDerivAt_const F α c t).kernelLocalDeriv

/-- Pointwise addition rule for `HasKernelLocalDerivAt`. -/
theorem HasKernelLocalDerivAt.add {F : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasKernelLocalDerivAt F α f f' t) (hg : HasKernelLocalDerivAt F α g g' t) :
    HasKernelLocalDerivAt F α (fun s ↦ f s + g s) (f' + g') t :=
  (Tendsto.add hf hg).congr fun ε ↦ by
    simp only [kernelLocalDiffQuot_apply, ← smul_add, add_sub_add_comm]

/-- Pointwise subtraction rule for `HasKernelLocalDerivAt`. -/
theorem HasKernelLocalDerivAt.sub {F : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasKernelLocalDerivAt F α f f' t) (hg : HasKernelLocalDerivAt F α g g' t) :
    HasKernelLocalDerivAt F α (fun s ↦ f s - g s) (f' - g') t :=
  (Tendsto.sub hf hg).congr fun ε ↦ by
    simp only [kernelLocalDiffQuot_apply, ← smul_sub, sub_sub_sub_comm]

/-- Pointwise negation rule for `HasKernelLocalDerivAt`. -/
theorem HasKernelLocalDerivAt.neg {F : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasKernelLocalDerivAt F α f f' t) : HasKernelLocalDerivAt F α (fun s ↦ -f s) (-f') t :=
  (Tendsto.neg hf).congr fun ε ↦ by
    rw [kernelLocalDiffQuot_apply, kernelLocalDiffQuot_apply, ← smul_neg, neg_sub, neg_sub_neg]

/-- Left scalar multiplication rule for `HasKernelLocalDerivAt`. -/
theorem HasKernelLocalDerivAt.const_smul {F : ℝ → ℝ → ℝ} {α : ℝ} (c : ℝ)
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasKernelLocalDerivAt F α f f' t) :
    HasKernelLocalDerivAt F α (fun s ↦ c • f s) (c • f') t :=
  (Tendsto.const_smul hf c).congr fun ε ↦ by
    simp only [kernelLocalDiffQuot_apply, ← smul_sub, smul_comm c]

/-- Left scalar multiplication rule for `HasKernelLocalDerivAt` on `ℝ → ℝ`. -/
theorem HasKernelLocalDerivAt.const_mul {F : ℝ → ℝ → ℝ} {α : ℝ} (c : ℝ)
    {f : ℝ → ℝ} {f' t : ℝ} (hf : HasKernelLocalDerivAt F α f f' t) :
    HasKernelLocalDerivAt F α (fun s ↦ c * f s) (c * f') t := by
  simpa [smul_eq_mul] using hf.const_smul c

/-- `ℝ`-linearity of `kernelLocalDeriv` on linear combinations `a * f s + b * g s`. -/
theorem kernelLocalDeriv_linear_comb {F : ℝ → ℝ → ℝ} {α a b t : ℝ} {f g : ℝ → ℝ}
    (hf : KernelLocalDifferentiableAt F α f t) (hg : KernelLocalDifferentiableAt F α g t) :
    kernelLocalDeriv F α (fun s ↦ a * f s + b * g s) t =
      a * kernelLocalDeriv F α f t + b * kernelLocalDeriv F α g t :=
  ((hf.hasKernelLocalDerivAt.const_mul a).add
    (hg.hasKernelLocalDerivAt.const_mul b)).kernelLocalDeriv

/-- Mixed product rule for `HasKernelLocalDerivAt` when `g` has an ordinary derivative at `t`. -/
theorem HasKernelLocalDerivAt.mul_of_hasDerivAt {F : ℝ → ℝ → ℝ} {α : ℝ}
    {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasKernelLocalDerivAt F α f df t) (hg : HasDerivAt g dg t) :
    HasKernelLocalDerivAt F α (fun s ↦ f s * g s) (f t * (F t α * dg) + g t * df) t := by
  have hgk : HasKernelLocalDerivAt F α g (F t α * dg) t := by
    simpa [smul_eq_mul] using hasKernelLocalDerivAt_of_hasDerivAt hg F α
  have h1 := (hf.mul (hg.continuousAt.tendsto.comp (tendsto_add_mul_nhds t (F t α)))).add
    (hgk.const_mul (f t))
  rw [add_comm, mul_comm df (g t)] at h1
  exact h1.congr fun ε ↦ by
    simp only [kernelLocalDiffQuot_apply, Function.comp_apply, smul_eq_mul]; ring

/-- Leibniz product rule for `HasKernelLocalDerivAt` when `F t α ≠ 0`. -/
theorem HasKernelLocalDerivAt.mul {F : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ}
    (hF : F t α ≠ 0) (hf : HasKernelLocalDerivAt F α f df t)
    (hg : HasKernelLocalDerivAt F α g dg t) :
    HasKernelLocalDerivAt F α (fun s ↦ f s * g s) (f t * dg + g t * df) t := by
  refine (hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mpr ?_
  convert ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp hf).mul
    ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp hg) using 1
  simp only [smul_eq_mul]; ring

/-- Quotient rule for `HasKernelLocalDerivAt` when `F t α ≠ 0` and `g t ≠ 0`. -/
theorem HasKernelLocalDerivAt.div {F : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ}
    (hF : F t α ≠ 0) (hf : HasKernelLocalDerivAt F α f df t)
    (hg : HasKernelLocalDerivAt F α g dg t) (hg0 : g t ≠ 0) :
    HasKernelLocalDerivAt F α (fun s ↦ f s / g s) ((g t * df - f t * dg) / (g t) ^ 2) t := by
  refine (hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mpr ?_
  convert ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp hf).div
    ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp hg) hg0 using 1
  simp only [smul_eq_mul]; ring

/-- Chain rule for `HasKernelLocalDerivAt` with an ordinarily differentiable outer map. -/
theorem HasKernelLocalDerivAt.comp_hasDerivAt {F : ℝ → ℝ → ℝ} {α t dg df : ℝ} {f g : ℝ → ℝ}
    (hg : HasKernelLocalDerivAt F α g dg t) (hf : HasDerivAt f df (g t)) :
    HasKernelLocalDerivAt F α (f ∘ g) (dg * df) t := by
  by_cases hF : F t α = 0
  · rw [hg.unique (tendsto_const_nhds.congr fun ε ↦ by
      simp [hF] : HasKernelLocalDerivAt F α g 0 t), zero_mul]
    exact tendsto_const_nhds.congr fun ε ↦ by simp [kernelLocalDiffQuot_apply, hF]
  · refine (hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mpr ?_
    convert hf.comp t ((hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero hF).mp hg) using 1
    simp only [smul_eq_mul]; ring

/-- Specialization to `F = fun _ _ ↦ 1`: `kernelLocalDeriv` recovers `deriv f t`. -/
theorem kernelLocalDeriv_one_eq_deriv (α : ℝ) (f : ℝ → E) (t : ℝ) :
    kernelLocalDeriv (fun _ _ ↦ 1) α f t = deriv f t := by
  rw [kernelLocalDeriv_eq_smul_deriv, one_smul]

/-- Specialization to `F = fun t α ↦ t ^ (1 - α)`: equivalence with `HasConformableDerivAt`. -/
theorem hasKernelLocalDerivAt_conformable_iff (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) :
  HasKernelLocalDerivAt (fun t α ↦ t ^ (1 - α)) α f f' t ↔ HasConformableDerivAt α f f' t := Iff.rfl

/-- Specialization to `F = fun t α ↦ t ^ (1 - α)`: agreement with `conformableDeriv`. -/
theorem kernelLocalDeriv_conformable_eq (α : ℝ) (f : ℝ → E) (t : ℝ) :
    kernelLocalDeriv (fun t α ↦ t ^ (1 - α)) α f t = conformableDeriv α f t := rfl

end KernelLocal

/-! ### 2. Non-Conformable ${}_1N^\alpha$ Derivative and ${}_1J_{t_0}^\alpha$ Integral -/

section NonConformable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The non-conformable exponential kernel `exp (t ^ (-α))`. -/
noncomputable def nonConformableKernel (t α : ℝ) : ℝ := Real.exp (t ^ (-α))

/-- Definitional unfolding formula for `nonConformableKernel`. -/
theorem nonConformableKernel_def (t α : ℝ) : nonConformableKernel t α = Real.exp (t ^ (-α)) := rfl

/-- Pointwise evaluation formula for `nonConformableKernel`. -/
@[simp, grind =] theorem nonConformableKernel_apply (t α : ℝ) :
    nonConformableKernel t α = Real.exp (t ^ (-α)) := rfl

/-- Strict positivity of `nonConformableKernel t α` for all `t, α : ℝ`. -/
theorem nonConformableKernel_pos (t α : ℝ) : 0 < nonConformableKernel t α := Real.exp_pos _

/-- The non-conformable difference quotient `ε⁻¹ • (f (t + ε * exp (t ^ (-α))) - f t)`. -/
noncomputable def nonConformableDiffQuot (α : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  kernelLocalDiffQuot nonConformableKernel α f t ε

/-- Definitional unfolding formula for `nonConformableDiffQuot`. -/
theorem nonConformableDiffQuot_def (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    nonConformableDiffQuot α f t ε = ε⁻¹ • (f (t + ε * nonConformableKernel t α) - f t) := rfl

/-- Pointwise evaluation formula for `nonConformableDiffQuot`. -/
@[simp, grind =] theorem nonConformableDiffQuot_apply (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    nonConformableDiffQuot α f t ε = ε⁻¹ • (f (t + ε * nonConformableKernel t α) - f t) := rfl

/-- At `ε = 0`, `nonConformableDiffQuot` vanishes. -/
@[simp high] theorem nonConformableDiffQuot_zero (α : ℝ) (f : ℝ → E) (t : ℝ) :
    nonConformableDiffQuot α f t 0 = 0 := by simp [nonConformableDiffQuot_apply]

/-- Scalar division form of `nonConformableDiffQuot`. -/
theorem nonConformableDiffQuot_real_apply (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    nonConformableDiffQuot α f t ε = (f (t + ε * nonConformableKernel t α) - f t) / ε := by
  rw [nonConformableDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

/-- `f : ℝ → E` has non-conformable derivative `f'` of order `α` at `t`. -/
def HasNonConformableDerivAt (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  HasKernelLocalDerivAt nonConformableKernel α f f' t

/-- Definitional characterization of `HasNonConformableDerivAt`. -/
theorem hasNonConformableDerivAt_def {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasNonConformableDerivAt α f f' t ↔
      Tendsto (nonConformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Simp characterization of `HasNonConformableDerivAt`. -/
@[simp, grind =] theorem hasNonConformableDerivAt_iff {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasNonConformableDerivAt α f f' t ↔
      Tendsto (nonConformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Scalar difference-quotient characterization of `HasNonConformableDerivAt`. -/
theorem hasNonConformableDerivAt_real_iff {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasNonConformableDerivAt α f f' t ↔
      Tendsto (fun ε : ℝ ↦ (f (t + ε * nonConformableKernel t α) - f t) / ε) (𝓝[≠] 0) (𝓝 f') := by
  simp only [hasNonConformableDerivAt_iff, ← nonConformableDiffQuot_real_apply]

/-- Uniqueness of the non-conformable derivative at `t`. -/
theorem HasNonConformableDerivAt.unique {α : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasNonConformableDerivAt α f f₁' t) (h₂ : HasNonConformableDerivAt α f f₂' t) :
    f₁' = f₂' := tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `α`-non-conformably differentiable at `t`. -/
def NonConformableDifferentiableAt (α : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  KernelLocalDifferentiableAt nonConformableKernel α f t

/-- Definitional characterization of `NonConformableDifferentiableAt`. -/
theorem nonConformableDifferentiableAt_def {α : ℝ} {f : ℝ → E} {t : ℝ} :
    NonConformableDifferentiableAt α f t ↔ ∃ f' : E, HasNonConformableDerivAt α f f' t := Iff.rfl

/-- Equational characterization of `NonConformableDifferentiableAt` for `grind`. -/
@[grind =] theorem nonConformableDifferentiableAt_iff {α : ℝ} {f : ℝ → E} {t : ℝ} :
    NonConformableDifferentiableAt α f t ↔ ∃ f' : E, HasNonConformableDerivAt α f f' t := Iff.rfl

/-- Witness of `NonConformableDifferentiableAt` from `HasNonConformableDerivAt`. -/
theorem HasNonConformableDerivAt.nonConformableDifferentiableAt {α : ℝ} {f : ℝ → E} {f' : E}
    {t : ℝ} (h : HasNonConformableDerivAt α f f' t) :
    NonConformableDifferentiableAt α f t := ⟨f', h⟩

/-- The order-`α` non-conformable derivative ${}_1N^\alpha f(t)$, with `0` fallback. -/
noncomputable def nonConformableDeriv (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  kernelLocalDeriv nonConformableKernel α f t

/-- Explicit `if`-`then`-`else` unfolding formula for `nonConformableDeriv`. -/
theorem nonConformableDeriv_def (α : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (NonConformableDifferentiableAt α f t)] : nonConformableDeriv α f t =
      if h : NonConformableDifferentiableAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `nonConformableDeriv α f t` is the non-conformable derivative when differentiable. -/
theorem NonConformableDifferentiableAt.hasNonConformableDerivAt {α : ℝ} {f : ℝ → E} {t : ℝ}
    (h : NonConformableDifferentiableAt α f t) :
    HasNonConformableDerivAt α f (nonConformableDeriv α f t) t :=
  KernelLocalDifferentiableAt.hasKernelLocalDerivAt h

/-- Any non-conformable derivative `f'` of `f` at `t` equals `nonConformableDeriv α f t`. -/
theorem HasNonConformableDerivAt.nonConformableDeriv {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasNonConformableDerivAt α f f' t) :
    nonConformableDeriv α f t = f' := HasKernelLocalDerivAt.kernelLocalDeriv h

/-- Totalized fallback: `nonConformableDeriv α f t = 0` when not differentiable. -/
theorem nonConformableDeriv_zero_of_not_nonConformableDifferentiableAt {α : ℝ}
    {f : ℝ → E} {t : ℝ} (h : ¬ NonConformableDifferentiableAt α f t) :
    nonConformableDeriv α f t = 0 := kernelLocalDeriv_zero_of_not_kernelLocalDifferentiableAt h

/-- Positive-ray equivalence: for `t > 0`, `HasNonConformableDerivAt α f f' t ↔
HasDerivAt f (Real.exp (-t ^ (-α)) • f') t`. -/
theorem hasNonConformableDerivAt_iff_hasDerivAt {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (_ht : 0 < t) : HasNonConformableDerivAt α f f' t ↔
      HasDerivAt f (Real.exp (-t ^ (-α)) • f') t := by
  rw [HasNonConformableDerivAt,
    hasKernelLocalDerivAt_iff_hasDerivAt_of_ne_zero (nonConformableKernel_pos t α).ne',
    nonConformableKernel_apply, Real.exp_neg]

/-- Positive-ray formula `nonConformableDeriv α f t = Real.exp (t ^ (-α)) • deriv f t`. -/
theorem nonConformableDeriv_eq_smul_deriv (α : ℝ) (f : ℝ → E) {t : ℝ} (_ht : 0 < t) :
    nonConformableDeriv α f t = Real.exp (t ^ (-α)) • deriv f t :=
  kernelLocalDeriv_eq_smul_deriv nonConformableKernel α f t

/-- `ℝ`-linearity of `nonConformableDeriv` on linear combinations `a * f s + b * g s`. -/
theorem nonConformableDeriv_linear_comb {α a b t : ℝ} {f g : ℝ → ℝ}
    (hf : NonConformableDifferentiableAt α f t) (hg : NonConformableDifferentiableAt α g t) :
    nonConformableDeriv α (fun s ↦ a * f s + b * g s) t =
      a * nonConformableDeriv α f t + b * nonConformableDeriv α g t :=
  kernelLocalDeriv_linear_comb hf hg

/-- Real power law for `HasNonConformableDerivAt` at `t > 0`. -/
theorem hasNonConformableDerivAt_rpow (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasNonConformableDerivAt α (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1) * Real.exp (t ^ (-α))) t := by
  have hd := hasKernelLocalDerivAt_of_hasDerivAt
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')) nonConformableKernel α
  rw [nonConformableKernel_apply, smul_eq_mul, mul_comm] at hd; exact hd

/-- Real power law for `nonConformableDeriv` at `t > 0`. -/
theorem nonConformableDeriv_rpow (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    nonConformableDeriv α (fun s : ℝ ↦ s ^ p) t = p * t ^ (p - 1) * Real.exp (t ^ (-α)) :=
  (hasNonConformableDerivAt_rpow α p ht).nonConformableDeriv

/-- Leibniz product rule for `nonConformableDeriv` at `t > 0`. -/
theorem nonConformableDeriv_mul {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (_ht : 0 < t)
    (hf : NonConformableDifferentiableAt α f t) (hg : NonConformableDifferentiableAt α g t) :
    nonConformableDeriv α (fun s ↦ f s * g s) t =
      f t * nonConformableDeriv α g t + g t * nonConformableDeriv α f t :=
  HasNonConformableDerivAt.nonConformableDeriv <| HasKernelLocalDerivAt.mul
    (nonConformableKernel_pos t α).ne' hf.hasNonConformableDerivAt hg.hasNonConformableDerivAt

/-- Quotient rule for `nonConformableDeriv` at `t > 0` when `g t ≠ 0`. -/
theorem nonConformableDeriv_div {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (_ht : 0 < t)
    (hf : NonConformableDifferentiableAt α f t)
    (hg : NonConformableDifferentiableAt α g t) (hg0 : g t ≠ 0) :
    nonConformableDeriv α (fun s ↦ f s / g s) t =
      (g t * nonConformableDeriv α f t - f t * nonConformableDeriv α g t) / (g t) ^ 2 :=
  HasNonConformableDerivAt.nonConformableDeriv <| HasKernelLocalDerivAt.div
    (nonConformableKernel_pos t α).ne' hf.hasNonConformableDerivAt hg.hasNonConformableDerivAt hg0

/-- Chain rule for `nonConformableDeriv` at `t > 0`. -/
theorem nonConformableDeriv_comp {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hg : NonConformableDifferentiableAt α g t) (hf : DifferentiableAt ℝ f (g t)) :
    nonConformableDeriv α (f ∘ g) t = Real.exp (t ^ (-α)) * deriv g t * deriv f (g t) := by
  have hcomp := HasNonConformableDerivAt.nonConformableDeriv
    (hg.hasNonConformableDerivAt.comp_hasDerivAt hf.hasDerivAt)
  rw [hcomp, nonConformableDeriv_eq_smul_deriv α g ht, smul_eq_mul]

/-- The non-conformable fractional integral `${}_1J_{t_0}^\alpha f(t)`. -/
noncomputable def nonConformableIntegral (α t₀ : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in t₀..t, Real.exp (-s ^ (-α)) • f s

/-- Definitional unfolding formula for `nonConformableIntegral`. -/
theorem nonConformableIntegral_def (α t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    nonConformableIntegral α t₀ f t = ∫ s in t₀..t, Real.exp (-s ^ (-α)) • f s := rfl

/-- Pointwise evaluation formula for `nonConformableIntegral`. -/
@[grind =] theorem nonConformableIntegral_apply (α t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    nonConformableIntegral α t₀ f t = ∫ s in t₀..t, Real.exp (-s ^ (-α)) • f s := rfl

/-- At `t = t₀`, `nonConformableIntegral α t₀ f t₀ = 0`. -/
@[simp] theorem nonConformableIntegral_same (α t₀ : ℝ) (f : ℝ → E) :
    nonConformableIntegral α t₀ f t₀ = 0 := by simp [nonConformableIntegral_apply]

/-- Additivity of `nonConformableIntegral`. -/
theorem nonConformableIntegral_add {α t₀ t : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • f s) volume t₀ t)
    (hg : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • g s) volume t₀ t) :
    nonConformableIntegral α t₀ (fun s ↦ f s + g s) t =
      nonConformableIntegral α t₀ f t + nonConformableIntegral α t₀ g t := by
  simp only [nonConformableIntegral_apply, smul_add]; exact intervalIntegral.integral_add hf hg

/-- Negation rule for `nonConformableIntegral`. -/
theorem nonConformableIntegral_neg (α t₀ : ℝ) (f : ℝ → E) (t : ℝ) :
    nonConformableIntegral α t₀ (fun s ↦ -f s) t = -nonConformableIntegral α t₀ f t := by
  simp only [nonConformableIntegral_apply, smul_neg, intervalIntegral.integral_neg]

/-- Scalar multiplication rule for `nonConformableIntegral`. -/
theorem nonConformableIntegral_const_smul (α t₀ c : ℝ) (f : ℝ → E) (t : ℝ) :
    nonConformableIntegral α t₀ (fun s ↦ c • f s) t = c • nonConformableIntegral α t₀ f t := by
  simp only [nonConformableIntegral_apply, smul_comm _ c, intervalIntegral.integral_smul]

/-- `ℝ`-linearity of `nonConformableIntegral`. -/
theorem nonConformableIntegral_linear_comb {α t₀ a b t : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • f s) volume t₀ t)
    (hg : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • g s) volume t₀ t) :
    nonConformableIntegral α t₀ (fun s ↦ a • f s + b • g s) t =
      a • nonConformableIntegral α t₀ f t + b • nonConformableIntegral α t₀ g t := by
  rw [nonConformableIntegral_add ((hf.smul a).congr fun s _ ↦ smul_comm a _ _)
      ((hg.smul b).congr fun s _ ↦ smul_comm b _ _),
    nonConformableIntegral_const_smul, nonConformableIntegral_const_smul]

private lemma continuousOn_neg_exp_rpow_Ioi (α : ℝ) :
    ContinuousOn (fun s : ℝ ↦ Real.exp (-s ^ (-α))) (Ioi 0) :=
  Real.continuous_exp.comp_continuousOn
    (ContinuousOn.neg (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (mem_Ioi.mp hs).ne'))

private lemma stronglyMeasurableAtFilter_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → ℝ} {f : ℝ → F} {l : Filter ℝ} {μ : Measure ℝ}
    (hw : StronglyMeasurableAtFilter w l μ) (hf : StronglyMeasurableAtFilter f l μ) :
    StronglyMeasurableAtFilter (fun x ↦ w x • f x) l μ := by
  rcases hw with ⟨s₁, hs₁, hw₁⟩; rcases hf with ⟨s₂, hs₂, hf₂⟩
  exact ⟨s₁ ∩ s₂, inter_mem hs₁ hs₂,
    (hw₁.mono_set inter_subset_left).smul (hf₂.mono_set inter_subset_right)⟩

/-- **First Fundamental Theorem of Calculus for ${}_1J_{t_0}^\alpha$** (integrable form). -/
theorem hasNonConformableDerivAt_nonConformableIntegral_of_intervalIntegrable
    [CompleteSpace E] {α t₀ t : ℝ} {f : ℝ → E} (ht : 0 < t)
    (hint : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • f s) volume t₀ t)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 t)) (hcont : ContinuousAt f t) :
    HasNonConformableDerivAt α (nonConformableIntegral α t₀ f) (f t) t :=
  (hasNonConformableDerivAt_iff_hasDerivAt ht).mpr <|
    intervalIntegral.integral_hasDerivAt_right hint
      (stronglyMeasurableAtFilter_smul
        ((continuousOn_neg_exp_rpow_Ioi α).stronglyMeasurableAtFilter isOpen_Ioi t ht) hmeas)
      (((continuousOn_neg_exp_rpow_Ioi α).continuousAt (Ioi_mem_nhds ht)).smul hcont)

/-- **First Fundamental Theorem of Calculus for ${}_1J_{t_0}^\alpha$** on `[t₀, ∞)`. -/
theorem hasNonConformableDerivAt_nonConformableIntegral
    [CompleteSpace E] {α t₀ t : ℝ} {f : ℝ → E} (ht₀ : 0 < t₀) (ht : t₀ < t)
    (hf : ContinuousOn f (Ici t₀)) :
    HasNonConformableDerivAt α (nonConformableIntegral α t₀ f) (f t) t :=
  hasNonConformableDerivAt_nonConformableIntegral_of_intervalIntegrable (ht₀.trans ht)
    (ContinuousOn.intervalIntegrable_of_Icc ht.le
      (((continuousOn_neg_exp_rpow_Ioi α).mono
        (fun _ (hs : _ ∈ Icc t₀ t) ↦ ht₀.trans_le hs.1)).smul (hf.mono Icc_subset_Ici_self)))
    ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousAt (Ici_mem_nhds ht))

/-- Evaluated First Fundamental Theorem of Calculus:
`nonConformableDeriv α (nonConformableIntegral α t₀ f) t = f t`. -/
theorem nonConformableDeriv_nonConformableIntegral [CompleteSpace E] {α t₀ t : ℝ} {f : ℝ → E}
    (ht₀ : 0 < t₀) (ht : t₀ < t) (hf : ContinuousOn f (Ici t₀)) :
    nonConformableDeriv α (nonConformableIntegral α t₀ f) t = f t :=
  (hasNonConformableDerivAt_nonConformableIntegral ht₀ ht hf).nonConformableDeriv

/-- **Second Fundamental Theorem of Calculus for ${}_1J_{t_0}^\alpha$**:
`nonConformableIntegral α t₀ df t = f t - f t₀`. -/
theorem nonConformableIntegral_nonConformableDeriv_eq_sub
    [CompleteSpace E] {α t₀ t : ℝ} {f df : ℝ → E} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hcont : ContinuousOn f (Icc t₀ t))
    (hderiv : ∀ s ∈ Ioo t₀ t, HasNonConformableDerivAt α f (df s) s)
    (hint : IntervalIntegrable (fun s ↦ Real.exp (-s ^ (-α)) • df s) volume t₀ t) :
    nonConformableIntegral α t₀ df t = f t - f t₀ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
    (fun s hs ↦ (hasNonConformableDerivAt_iff_hasDerivAt (ht₀.trans hs.1)).mp (hderiv s hs)) hint

end NonConformable

/-! ### 3. Mingarelli $p$-Derivative and Katugampola Conformable Derivative -/

section PathAndKatugampola

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mingarelli path difference quotient `ε⁻¹ • (f (p t ε) - f t)`. -/
noncomputable def pathDiffQuot (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (f (p t ε) - f t)

/-- Pointwise evaluation formula for `pathDiffQuot`. -/
@[simp, grind =] theorem pathDiffQuot_apply (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t ε : ℝ) :
    pathDiffQuot p f t ε = ε⁻¹ • (f (p t ε) - f t) := rfl

/-- At `ε = 0`, `pathDiffQuot` vanishes. -/
@[simp high] theorem pathDiffQuot_zero (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    pathDiffQuot p f t 0 = 0 := by simp [pathDiffQuot_apply]

/-- `f : ℝ → E` has Mingarelli `p`-derivative `f'` at `t`. -/
def HasPathDerivAt (p : ℝ → ℝ → ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Tendsto (pathDiffQuot p f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Simp characterization of `HasPathDerivAt`. -/
@[simp, grind =] theorem hasPathDerivAt_iff {p : ℝ → ℝ → ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasPathDerivAt p f f' t ↔ Tendsto (pathDiffQuot p f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Uniqueness of the Mingarelli `p`-derivative at `t`. -/
theorem HasPathDerivAt.unique {p : ℝ → ℝ → ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasPathDerivAt p f f₁' t) (h₂ : HasPathDerivAt p f f₂' t) :
    f₁' = f₂' := tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `p`-path differentiable at `t`. -/
def PathDifferentiableAt (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasPathDerivAt p f f' t

/-- The Mingarelli `p`-derivative of `f : ℝ → E` at `t`, with `0` fallback. -/
noncomputable def pathDeriv (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : PathDifferentiableAt p f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `pathDeriv`. -/
theorem pathDeriv_def (p : ℝ → ℝ → ℝ) (f : ℝ → E) (t : ℝ) [Decidable (PathDifferentiableAt p f t)] :
    pathDeriv p f t = if h : PathDifferentiableAt p f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Any Mingarelli `p`-derivative `f'` of `f` at `t` equals `pathDeriv p f t`. -/
theorem HasPathDerivAt.pathDeriv {p : ℝ → ℝ → ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasPathDerivAt p f f' t) : pathDeriv p f t = f' := by
  classical
  have hp : PathDifferentiableAt p f t := ⟨f', h⟩
  rw [pathDeriv_def, dite_eq_left hp]; exact hp.choose_spec.unique h

/-- **Mingarelli chain-rule bridge**: if `p t` has derivative `v` at `0` with `p t 0 = t` and `f`
has ordinary derivative `df` at `t`, then `f` has `p`-derivative `v • df` at `t`. -/
theorem hasDerivAt_comp_hasPathDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → E} {v : ℝ} {df : E} {t : ℝ}
    (hp : HasDerivAt (p t) v 0) (hp0 : p t 0 = t) (hf : HasDerivAt f df t) :
    HasPathDerivAt p f (v • df) t := by
  rw [hasPathDerivAt_iff]
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp ((hp0.symm ▸ hf).scomp 0 hp)
  simp only [Function.comp_apply, zero_add, hp0] at hsl; exact hsl

/-- Katugampola conformable difference quotient `ε⁻¹ • (f (t * exp (ε * t ^ (-α))) - f t)`. -/
noncomputable def katugampolaDiffQuot (α : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (f (t * Real.exp (ε * t ^ (-α))) - f t)

/-- Definitional unfolding formula for `katugampolaDiffQuot`. -/
theorem katugampolaDiffQuot_def (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    katugampolaDiffQuot α f t ε = ε⁻¹ • (f (t * Real.exp (ε * t ^ (-α))) - f t) := rfl

/-- Pointwise evaluation formula for `katugampolaDiffQuot`. -/
@[simp, grind =] theorem katugampolaDiffQuot_apply (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    katugampolaDiffQuot α f t ε = ε⁻¹ • (f (t * Real.exp (ε * t ^ (-α))) - f t) := rfl

/-- At `ε = 0`, `katugampolaDiffQuot` vanishes. -/
@[simp high] theorem katugampolaDiffQuot_zero (α : ℝ) (f : ℝ → E) (t : ℝ) :
    katugampolaDiffQuot α f t 0 = 0 := by simp [katugampolaDiffQuot_apply]

/-- `f : ℝ → E` has Katugampola conformable derivative `f'` of order `α` at `t`. -/
def HasKatugampolaDerivAt (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Tendsto (katugampolaDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Simp characterization of `HasKatugampolaDerivAt`. -/
@[simp, grind =] theorem hasKatugampolaDerivAt_iff {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
  HasKatugampolaDerivAt α f f' t ↔ Tendsto (katugampolaDiffQuot α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Uniqueness of the Katugampola conformable derivative at `t`. -/
theorem HasKatugampolaDerivAt.unique {α : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasKatugampolaDerivAt α f f₁' t) (h₂ : HasKatugampolaDerivAt α f f₂' t) :
    f₁' = f₂' := tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `α`-Katugampola differentiable at `t`. -/
def KatugampolaDifferentiableAt (α : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasKatugampolaDerivAt α f f' t

/-- Equational characterization of `KatugampolaDifferentiableAt` for `grind`. -/
@[grind =] theorem katugampolaDifferentiableAt_iff {α : ℝ} {f : ℝ → E} {t : ℝ} :
    KatugampolaDifferentiableAt α f t ↔ ∃ f' : E, HasKatugampolaDerivAt α f f' t := Iff.rfl

/-- Witness of `KatugampolaDifferentiableAt` from `HasKatugampolaDerivAt`. -/
theorem HasKatugampolaDerivAt.katugampolaDifferentiableAt {α : ℝ} {f : ℝ → E} {f' : E}
    {t : ℝ} (h : HasKatugampolaDerivAt α f f' t) :
    KatugampolaDifferentiableAt α f t := ⟨f', h⟩

/-- The order-`α` Katugampola conformable derivative of `f : ℝ → E` at `t`, with `0` fallback. -/
noncomputable def katugampolaDeriv (α : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : KatugampolaDifferentiableAt α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `katugampolaDeriv`. -/
theorem katugampolaDeriv_def (α : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (KatugampolaDifferentiableAt α f t)] : katugampolaDeriv α f t =
      if h : KatugampolaDifferentiableAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `katugampolaDeriv α f t` is the Katugampola derivative when differentiable. -/
theorem KatugampolaDifferentiableAt.hasKatugampolaDerivAt {α : ℝ} {f : ℝ → E} {t : ℝ}
    (h : KatugampolaDifferentiableAt α f t) :
    HasKatugampolaDerivAt α f (katugampolaDeriv α f t) t := by
  classical rw [katugampolaDeriv_def, dite_eq_left h]; exact h.choose_spec

/-- Any Katugampola derivative `f'` of `f` at `t` equals `katugampolaDeriv α f t`. -/
theorem HasKatugampolaDerivAt.katugampolaDeriv {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasKatugampolaDerivAt α f f' t) :
    katugampolaDeriv α f t = f' := h.katugampolaDifferentiableAt.hasKatugampolaDerivAt.unique h

/-- Totalized fallback: `katugampolaDeriv α f t = 0` when not differentiable. -/
theorem katugampolaDeriv_zero_of_not_katugampolaDifferentiableAt {α : ℝ}
    {f : ℝ → E} {t : ℝ} (h : ¬ KatugampolaDifferentiableAt α f t) :
    katugampolaDeriv α f t = 0 := by classical rw [katugampolaDeriv_def, dite_eq_right h]

/-- **Positive-ray equivalence for Katugampola derivatives**: for `t > 0`,
`HasKatugampolaDerivAt α f f' t ↔ HasDerivAt f (t ^ (α - 1) • f') t`. -/
theorem hasKatugampolaDerivAt_iff_hasDerivAt {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} (ht : 0 < t) :
    HasKatugampolaDerivAt α f f' t ↔ HasDerivAt f (t ^ (α - 1) • f') t := by
  constructor
  · intro h; rw [hasDerivAt_iff_tendsto_slope_zero]
    let ε : ℝ → ℝ := fun u ↦ t ^ α * Real.log (1 + u / t)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / t)) (1 / t) 0 := by
      simpa using (((hasDerivAt_id 0).div_const t).const_add 1).log (by norm_num)
    have hpos_ne : ∀ u : ℝ, -t < u → u ≠ 0 → 0 < 1 + u / t ∧ 1 + u / t ≠ 1 := fun u hgt hu0 ↦
      ⟨by rw [← div_self ht.ne', ← add_div]; exact div_pos (by linarith) ht, fun heq ↦ hu0
        ((div_eq_zero_iff.mp (add_left_cancel (heq.trans (add_zero 1).symm))).resolve_right ht.ne')⟩
    have hε : Tendsto ε (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by have hc : ContinuousAt ε 0 := continuousAt_const.mul hlog.continuousAt
          simpa [ε] using hc.tendsto.mono_left nhdsWithin_le_nhds,
       by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ht)),
            self_mem_nhdsWithin] with u hgt hu0
          exact mul_ne_zero (Real.rpow_pos_of_pos ht α).ne'
            (Real.log_ne_zero_of_pos_of_ne_one (hpos_ne u hgt hu0).1 (hpos_ne u hgt hu0).2)⟩
    have hratio : Tendsto (fun u : ℝ ↦ ε u * u⁻¹) (𝓝[≠] 0) (𝓝 (t ^ (α - 1))) := by
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hlog).const_mul (t ^ α)
      simp only [zero_add, zero_div, add_zero, Real.log_one, sub_zero, smul_eq_mul] at hsl
      rw [show t ^ α * (1 / t) = t ^ (α - 1) by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg]] at hsl
      exact hsl.congr fun u ↦ by simp only [ε]; ring
    refine (hratio.smul (h.comp hε)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ht)),
      self_mem_nhdsWithin] with u hgt hu0
    obtain ⟨hp, hn1⟩ := hpos_ne u hgt hu0
    simp only [Function.comp_def, katugampolaDiffQuot_apply,
      show t * Real.exp (ε u * t ^ (-α)) = t + u by
        rw [show ε u * t ^ (-α) = Real.log (1 + u / t) by
          dsimp only [ε]; rw [mul_comm (t ^ α), mul_assoc, ← Real.rpow_add ht, add_neg_cancel,
            Real.rpow_zero, mul_one], Real.exp_log hp, mul_add, mul_one, mul_div_cancel₀ u ht.ne'],
      smul_smul]
    rw [mul_right_comm, mul_inv_cancel₀
      (mul_ne_zero (Real.rpow_pos_of_pos ht α).ne' (Real.log_ne_zero_of_pos_of_ne_one hp hn1)),
      one_mul]
  · intro hf
    let p : ℝ → ℝ → ℝ := fun s δ ↦ s * Real.exp (δ * s ^ (-α))
    have hp : HasDerivAt (p t) (t ^ (1 - α)) 0 := by
      simpa [p, show t * t ^ (-α) = t ^ (1 - α) by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht, sub_eq_add_neg]] using
        (((hasDerivAt_id 0).mul_const (t ^ (-α))).exp).const_mul t
    have hpath := hasDerivAt_comp_hasPathDerivAt hp (by simp [p]) hf
    rwa [smul_smul, ← Real.rpow_add ht, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero,
      one_smul] at hpath

/-- For `t > 0`, `HasKatugampolaDerivAt α f f' t ↔ HasConformableDerivAt α f f' t`. -/
theorem hasKatugampolaDerivAt_iff_hasConformableDerivAt {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (ht : 0 < t) : HasKatugampolaDerivAt α f f' t ↔ HasConformableDerivAt α f f' t := by
  rw [hasKatugampolaDerivAt_iff_hasDerivAt ht, hasConformableDerivAt_iff_hasDerivAt ht]

/-- For `t > 0`, `KatugampolaDifferentiableAt α f t ↔ ConformableDifferentiableAt α f t`. -/
theorem katugampolaDifferentiableAt_iff_conformableDifferentiableAt {α : ℝ}
    {f : ℝ → E} {t : ℝ} (ht : 0 < t) :
    KatugampolaDifferentiableAt α f t ↔ ConformableDifferentiableAt α f t := by
  simp only [katugampolaDifferentiableAt_iff, conformableDifferentiableAt_iff,
    hasKatugampolaDerivAt_iff_hasConformableDerivAt ht]

/-- For `t > 0`, `katugampolaDeriv α f t = conformableDeriv α f t`. -/
theorem katugampolaDeriv_eq_conformableDeriv (α : ℝ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    katugampolaDeriv α f t = conformableDeriv α f t := by
  by_cases h : KatugampolaDifferentiableAt α f t
  · exact ((hasKatugampolaDerivAt_iff_hasConformableDerivAt ht).mp
      h.hasKatugampolaDerivAt).conformableDeriv.symm
  · rw [katugampolaDeriv_zero_of_not_katugampolaDifferentiableAt h,
      conformableDeriv_zero_of_not_conformableDifferentiableAt
        (fun h' ↦ h ((katugampolaDifferentiableAt_iff_conformableDifferentiableAt ht).mpr h'))]

end PathAndKatugampola

/-! ### 4. Affine-Increment Non-Leibniz Local Operators ($DH_\beta^\alpha$) -/

section AffineKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine-increment difference quotient `ε⁻¹ • (H ε β • f (t + ε * F t α) - f t)`. -/
noncomputable def affineKernelDiffQuot (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (H ε β • f (t + ε * F t α) - f t)

/-- Pointwise evaluation formula for `affineKernelDiffQuot`. -/
@[simp, grind =] theorem affineKernelDiffQuot_apply (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E)
    (t ε : ℝ) : affineKernelDiffQuot H F α β f t ε = ε⁻¹ • (H ε β • f (t + ε * F t α) - f t) := rfl

/-- At `ε = 0`, `affineKernelDiffQuot` vanishes. -/
@[simp high] theorem affineKernelDiffQuot_zero (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (t : ℝ) :
    affineKernelDiffQuot H F α β f t 0 = 0 := by simp [affineKernelDiffQuot_apply]

/-- `f : ℝ → E` has affine-increment derivative `f'` with kernels `(H, F)` at `t`. -/
def HasAffineKernelDerivAt (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Tendsto (affineKernelDiffQuot H F α β f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Simp characterization of `HasAffineKernelDerivAt`. -/
@[simp, grind =] theorem hasAffineKernelDerivAt_iff {H F : ℝ → ℝ → ℝ} {α β : ℝ} {f : ℝ → E}
    {f' : E} {t : ℝ} : HasAffineKernelDerivAt H F α β f f' t ↔
      Tendsto (affineKernelDiffQuot H F α β f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Uniqueness of the affine-increment derivative at `t`. -/
theorem HasAffineKernelDerivAt.unique {H F : ℝ → ℝ → ℝ} {α β : ℝ} {f : ℝ → E} {f₁' f₂' : E}
    {t : ℝ} (h₁ : HasAffineKernelDerivAt H F α β f f₁' t)
    (h₂ : HasAffineKernelDerivAt H F α β f f₂' t) : f₁' = f₂' := tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `(H, F, α, β)`-affine-increment differentiable at `t`. -/
def AffineKernelDifferentiableAt (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasAffineKernelDerivAt H F α β f f' t

/-- Witness of `AffineKernelDifferentiableAt` from `HasAffineKernelDerivAt`. -/
theorem HasAffineKernelDerivAt.affineKernelDifferentiableAt {H F : ℝ → ℝ → ℝ} {α β : ℝ}
    {f : ℝ → E} {f' : E} {t : ℝ} (h : HasAffineKernelDerivAt H F α β f f' t) :
    AffineKernelDifferentiableAt H F α β f t := ⟨f', h⟩

/-- The affine-increment operator $DH_\beta^\alpha f(t)$, with `0` fallback. -/
noncomputable def affineKernelDeriv (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : AffineKernelDifferentiableAt H F α β f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `affineKernelDeriv`. -/
theorem affineKernelDeriv_def (H F : ℝ → ℝ → ℝ) (α β : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (AffineKernelDifferentiableAt H F α β f t)] : affineKernelDeriv H F α β f t =
      if h : AffineKernelDifferentiableAt H F α β f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `affineKernelDeriv H F α β f t` is the affine-increment derivative when differentiable. -/
theorem AffineKernelDifferentiableAt.hasAffineKernelDerivAt {H F : ℝ → ℝ → ℝ} {α β : ℝ}
    {f : ℝ → E} {t : ℝ} (h : AffineKernelDifferentiableAt H F α β f t) :
    HasAffineKernelDerivAt H F α β f (affineKernelDeriv H F α β f t) t := by
  classical rw [affineKernelDeriv_def, dite_eq_left h]; exact h.choose_spec

/-- Any affine-increment derivative `f'` of `f` at `t` equals `affineKernelDeriv H F α β f t`. -/
theorem HasAffineKernelDerivAt.affineKernelDeriv {H F : ℝ → ℝ → ℝ} {α β : ℝ} {f : ℝ → E}
    {f' : E} {t : ℝ} (h : HasAffineKernelDerivAt H F α β f f' t) :
    affineKernelDeriv H F α β f t = f' :=
  h.affineKernelDifferentiableAt.hasAffineKernelDerivAt.unique h

/-- Bridge from `HasKernelLocalDerivAt` to `HasAffineKernelDerivAt`: when `H 0 β = 1` and
`ε ↦ H ε β` has derivative `κ` at `0`, `DH_\beta^\alpha f(t) = N_F^\alpha f(t) + κ • f t`. -/
theorem hasAffineKernelDerivAt_of_hasKernelLocalDerivAt
    {H F : ℝ → ℝ → ℝ} {α β κ : ℝ} {f : ℝ → E} {df : E} {t : ℝ}
    (hH : HasDerivAt (fun ε ↦ H ε β) κ 0) (hH0 : H 0 β = 1)
    (hf_cont : ContinuousAt f t) (hf_deriv : HasKernelLocalDerivAt F α f df t) :
    HasAffineKernelDerivAt H F α β f (df + κ • f t) t := by
  refine (Tendsto.add hf_deriv ((by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hH :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * (H ε β - H 0 β)) (𝓝[≠] 0) (𝓝 κ)).smul
    (hf_cont.tendsto.comp (tendsto_add_mul_nhds t (F t α))))).congr fun ε ↦ ?_
  simp only [affineKernelDiffQuot_apply, kernelLocalDiffQuot_apply, Function.comp_apply,
    hH0, smul_sub, mul_sub_one, sub_smul, ← smul_smul]; abel

/-- Twisted Leibniz product rule in `HasAffineKernelDerivAt` form. -/
theorem HasAffineKernelDerivAt.mul_of_hasKernelLocalDerivAt
    {H F : ℝ → ℝ → ℝ} {α β : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasAffineKernelDerivAt H F α β f df t) (hg : HasKernelLocalDerivAt F α g dg t) :
    HasAffineKernelDerivAt H F α β (f * g) (df * g t + f t * dg) t := by
  have hg_shift : Tendsto (fun ε : ℝ ↦ g (t + ε * F t α)) (𝓝[≠] 0) (𝓝 (g t)) := by
    have h0 :=
      (tendsto_const_nhds (x := g t)).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hg)
    rw [zero_mul, add_zero] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    simp only [kernelLocalDiffQuot_apply, smul_eq_mul, id_eq]
    rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul, add_sub_cancel]
  exact ((hf.mul hg_shift).add (hg.const_mul (f t))).congr fun ε ↦ by
    simp only [affineKernelDiffQuot_apply, kernelLocalDiffQuot_apply, Pi.mul_apply, smul_eq_mul]
    ring

/-- **Twisted Leibniz product rule** for `affineKernelDeriv`. -/
theorem affineKernelDeriv_mul_of_hasKernelLocalDerivAt
    {H F : ℝ → ℝ → ℝ} {α β : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : AffineKernelDifferentiableAt H F α β f t) (hg : KernelLocalDifferentiableAt F α g t) :
    affineKernelDeriv H F α β (f * g) t =
      affineKernelDeriv H F α β f t * g t + f t * kernelLocalDeriv F α g t :=
  (hf.hasAffineKernelDerivAt.mul_of_hasKernelLocalDerivAt
    hg.hasKernelLocalDerivAt).affineKernelDeriv

end AffineKernel

/-! ### 5. Higher-Order Backward Difference Operator ($G_T^\alpha$) -/

section BackwardDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-th order backward difference quotient with step `h` and time scale `T`. -/
noncomputable def backwardDiffOrder (n : ℕ) (h : ℝ) (T : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  h⁻¹ ^ n • ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • f (t - (k : ℝ) * h * T)

/-- Definitional unfolding formula for `backwardDiffOrder`. -/
theorem backwardDiffOrder_def (n : ℕ) (h : ℝ) (T : ℝ) (f : ℝ → E) (t : ℝ) :
    backwardDiffOrder n h T f t = h⁻¹ ^ n • ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • f (t - (k : ℝ) * h * T) := rfl

/-- Pointwise evaluation formula for `backwardDiffOrder`. -/
@[simp, grind =] theorem backwardDiffOrder_apply (n : ℕ) (h : ℝ) (T : ℝ) (f : ℝ → E) (t : ℝ) :
    backwardDiffOrder n h T f t = h⁻¹ ^ n • ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • f (t - (k : ℝ) * h * T) := rfl

private lemma sum_neg_one_pow_mul_choose_mul_pow_aux (n : ℕ) :
    (∀ j < n, ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ j = 0) ∧
    (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ n =
      (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero => exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), by simp⟩
  | succ n ih =>
    rcases ih with ⟨ih_lt, ih_eq⟩
    have hstep : ∀ m : ℕ, ∑ k ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * (k : ℝ) ^ (m + 1) =
        -(n + 1 : ℝ) * ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ i := by
      intro m; rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]
      have habs : ∀ k, (Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (n + 1 : ℝ) * (Nat.choose n k : ℝ) :=
        fun k ↦ by exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      have hterm : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) *
          ((k + 1 : ℕ) : ℝ) ^ (m + 1) = -(n + 1 : ℝ) * ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ i) := by
        intro k; rw [pow_succ, pow_succ, show (-1 : ℝ) ^ k * -1 *
            (Nat.choose (n + 1) (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ m * ((k + 1 : ℕ) : ℝ)) =
            -(n + 1 : ℝ) * (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ m) by
          linear_combination -((-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ m) * habs k,
          show ((k + 1 : ℕ) : ℝ) ^ m = ∑ i ∈ Finset.range (m + 1),
            (k : ℝ) ^ i * (Nat.choose m i : ℝ) by
            simpa [Nat.cast_add, Nat.cast_one, one_pow, mul_one] using add_pow (k : ℝ) 1 m,
          Finset.mul_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · cases j with
      | zero => simpa [pow_zero, mul_one, neg_add_cancel, zero_pow (Nat.succ_ne_zero n)] using
          (add_pow (-1 : ℝ) 1 (n + 1)).symm
      | succ m => rw [hstep m, Finset.sum_eq_zero fun i hi ↦ by
          rw [ih_lt i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp hj)),
            mul_zero], mul_zero]
    · rw [hstep n, Finset.sum_eq_single n (fun i hi hine ↦ by
          rw [ih_lt i (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hine),
            mul_zero])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem),
        Nat.choose_self, Nat.cast_one, one_mul, ih_eq, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Vanishing of lower-order finite-difference moments (`j < n`). -/
theorem sum_neg_one_pow_mul_choose_mul_pow_eq_zero {n j : ℕ} (hj : j < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ j = 0 :=
  (sum_neg_one_pow_mul_choose_mul_pow_aux n).1 j hj

/-- Top-order finite-difference moment identity (`j = n`). -/
theorem sum_neg_one_pow_mul_choose_mul_pow_self (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ n =
      (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) :=
  (sum_neg_one_pow_mul_choose_mul_pow_aux n).2

private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (f : ι → ℝ → M) (l : Filter ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Convergence of `backwardDiffOrder n h T f t` to `T ^ n • iteratedDeriv n f t` as
`h → 0` (`h ≠ 0`) for `ContDiffAt ℝ n f t`. -/
theorem tendsto_backwardDiffOrder_of_contDiffAt {n : ℕ} {T : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) :
    Tendsto (fun h ↦ backwardDiffOrder n h T f t) (nhdsWithin 0 {0}ᶜ)
      (nhds (T ^ n • iteratedDeriv n f t)) := by
  obtain ⟨u, hu_nhds, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let P : ℝ → E := fun x ↦ ∑ j ∈ Finset.range (n + 1),
    ((j ! : ℝ)⁻¹ * (x - t) ^ j) • iteratedDeriv j f t
  have hR : (fun x ↦ f x - P x) =o[𝓝 t] fun x ↦ (x - t) ^ n := by
    have h1 := taylor_isLittleO (convex_ball t r) (Metric.mem_ball_self hr_pos) (hfu.mono hr_sub)
    rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))] at h1
    refine h1.congr_left fun x ↦ ?_; rw [taylor_within_apply]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos)]
  have hpoly : ∀ h : ℝ, h ≠ 0 → h⁻¹ ^ n • ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • P (t - (k : ℝ) * h * T) =
      T ^ n • iteratedDeriv n f t := fun h hh ↦ by
    have hsum1 : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) • P (t - (k : ℝ) * h * T) =
        (h ^ n * T ^ n) • iteratedDeriv n f t := by
      simp only [P, Finset.smul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) •
            (((j ! : ℝ)⁻¹ * ((t - (k : ℝ) * h * T) - t) ^ j) • iteratedDeriv j f t)) =
          (((j ! : ℝ)⁻¹ * (-1 : ℝ) ^ j * h ^ j * T ^ j) * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (k : ℝ) ^ j) • iteratedDeriv j f t :=
        fun j _ ↦ by
          rw [Finset.mul_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, show (t - (k : ℝ) * h * T) - t = (-1 : ℝ) * ((k : ℝ) * (h * T)) by ring,
            mul_pow, mul_pow, mul_pow]; congr 1; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single n (fun j hj hjne ↦ by
          rw [sum_neg_one_pow_mul_choose_mul_pow_eq_zero
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjne),
            mul_zero, zero_smul])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem),
        sum_neg_one_pow_mul_choose_mul_pow_self n]
      congr 1; field_simp; rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [hsum1, smul_smul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh, one_pow, one_mul]
  have hrem_k : ∀ k : ℕ, Tendsto
      (fun h : ℝ ↦ h⁻¹ ^ n • (f (t - (k : ℝ) * h * T) - P (t - (k : ℝ) * h * T)))
      (𝓝[≠] 0) (𝓝 0) := fun k ↦ by
    have hc : Continuous (fun h : ℝ ↦ t - (k : ℝ) * h * T) :=
      continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    have hO : (fun h : ℝ ↦ ((t - (k : ℝ) * h * T) - t) ^ n) =O[𝓝[≠] 0] (· ^ n) := by
      rw [show (fun h : ℝ ↦ ((t - (k : ℝ) * h * T) - t) ^ n) =
          fun h ↦ (-((k : ℝ) * T)) ^ n * h ^ n by
        ext h; rw [show (t - (k : ℝ) * h * T) - t = -((k : ℝ) * T) * h by ring, mul_pow]]
      exact Asymptotics.isBigO_const_mul_self _ _ _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((Asymptotics.isLittleO_iff_tendsto' (eventually_nhdsWithin_of_forall fun h hh hp ↦
      absurd (norm_eq_zero.mp hp) (pow_ne_zero n hh))).mp
      ((hR.comp_tendsto (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)).trans_isBigO
        hO).norm_norm).congr fun h ↦ ?_
    simp only [norm_smul, norm_pow, norm_inv, Function.comp_apply, div_eq_inv_mul, inv_pow]
  have hrem : Tendsto (fun h : ℝ ↦ h⁻¹ ^ n • ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) •
        (f (t - (k : ℝ) * h * T) - P (t - (k : ℝ) * h * T))) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_finset_sum_zero (Finset.range (n + 1)) (fun k h ↦
      ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) •
        (h⁻¹ ^ n • (f (t - (k : ℝ) * h * T) - P (t - (k : ℝ) * h * T)))) (𝓝[≠] 0) fun k _ ↦ by
      simpa using (hrem_k k).const_smul ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ))).congr fun h ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  have hcomb := (tendsto_const_nhds (x := T ^ n • iteratedDeriv n f t)).add hrem
  rw [add_zero] at hcomb
  refine hcomb.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  dsimp only; rw [← hpoly h hh, ← smul_add, ← Finset.sum_add_distrib, backwardDiffOrder_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, add_sub_cancel]

end BackwardDiff

end FractionalCalculus
