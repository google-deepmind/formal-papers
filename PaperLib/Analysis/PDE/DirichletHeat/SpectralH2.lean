/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral $H^2((0, 1))$ Theory for the 1D Dirichlet Laplacian

Canonical Sobolev/Hilbert carriers (`DirichletHeat.Ω₀`, `DirichletHeat.L2₀`, `DirichletHeat.H2₀`),
Dirichlet Laplacian eigenvalues $\mu_k = ((k + 1)\pi)^2$, continuous value and derivative
representatives (`h2Rep`, `h2DerivRep`), weak second derivative operator (`h2SecondDerivLp`),
homogeneous boundary predicate `HasDirichletZeroBC`, boundary-trace integration by parts against
`dirichletSineMode`, Parseval and Poincaré dissipative inequalities, and Ehrling graph-norm
equivalence on $H^2((0, 1))$.

## Main declarations

* `DirichletHeat.Ω₀`, `DirichletHeat.L2₀`, `DirichletHeat.H2₀`,
  `DirichletHeat.dirichletHeatEigenval`, `DirichletHeat.h2RepL`, `DirichletHeat.h2Rep`,
  `DirichletHeat.h2DerivRep`, `DirichletHeat.h2SecondDerivLpL`, `DirichletHeat.h2SecondDerivLp`,
  `DirichletHeat.HasDirichletZeroBC`.
* `DirichletHeat.integral_h2SecondDeriv_mul_dirichletSineMode`,
  `DirichletHeat.repr_h2SecondDerivLp`, `DirichletHeat.repr_h2SecondDerivLp_of_hasDirichletZeroBC`,
  `DirichletHeat.hasSum_eigenval_sq_mul_repr_sq_of_hasDirichletZeroBC`,
  `DirichletHeat.inner_h2SecondDerivLp_value_le_of_hasDirichletZeroBC`,
  `DirichletHeat.exists_norm_h2_le_norm_value_add_norm_h2SecondDerivLp`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral TauCeti
open TauCeti.PDE (dirichletSineMode dirichletSineMode_apply dirichletSineMode_def
  deriv_dirichletSineMode deriv_deriv_dirichletSineMode isDirichletTestFun_dirichletSineMode
  unitIntervalSineHilbertBasis unitIntervalSineHilbertBasis_repr_eq_intervalIntegral)
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### 1. Canonical Carriers, Eigenvalues, and $H^2(0, 1)$ Representatives -/

section CarriersAndReps

/-- The canonical open unit interval `(0, 1)`. -/
abbrev Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The canonical Hilbert space $L^2((0, 1))$. -/
abbrev L2₀ : Type := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- The canonical Sobolev space $H^2((0, 1)) = W^{2,2}((0, 1))$. -/
abbrev H2₀ : Type := Wkp volume Ω₀ 2 2

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
  exact integral_congr_ae h

/-- The $k$-th Dirichlet Laplacian eigenvalue $\mu_k = ((k + 1)\pi)^2$ on $(0, 1)$. -/
def dirichletHeatEigenval (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi) ^ 2

/-- Definitional formula for `DirichletHeat.dirichletHeatEigenval`. -/
theorem dirichletHeatEigenval_def :
    dirichletHeatEigenval = fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Pointwise evaluation formula for `DirichletHeat.dirichletHeatEigenval`. -/
@[simp, grind =]
theorem dirichletHeatEigenval_apply (k : ℕ) :
    dirichletHeatEigenval k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Every Dirichlet eigenvalue `dirichletHeatEigenval k` is strictly positive. -/
theorem dirichletHeatEigenval_pos (k : ℕ) : 0 < dirichletHeatEigenval k := by
  rw [dirichletHeatEigenval_apply]; positivity

/-- Lower bound $\pi^2 \le \mu_k$ for every $k \in \mathbb{N}$. -/
theorem pi_sq_le_dirichletHeatEigenval (k : ℕ) : Real.pi ^ 2 ≤ dirichletHeatEigenval k := by
  rw [dirichletHeatEigenval_apply]
  have h1 : Real.pi ≤ ((k : ℝ) + 1) * Real.pi :=
    le_mul_of_one_le_left Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact pow_le_pow_left₀ Real.pi_pos.le h1 2

/-- `DirichletHeat.dirichletHeatEigenval` is strictly increasing in $k$. -/
theorem dirichletHeatEigenval_strictMono : StrictMono dirichletHeatEigenval := by
  intro m n hmn
  rw [dirichletHeatEigenval_apply, dirichletHeatEigenval_apply]
  have hlt : ((m : ℝ) + 1) * Real.pi < ((n : ℝ) + 1) * Real.pi :=
    mul_lt_mul_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hmn]) Real.pi_pos
  exact pow_lt_pow_left₀ hlt (by positivity) two_ne_zero

/-- The continuous linear evaluation-representative map $H^2(0, 1) \to C([0, 1], \mathbb{R})$. -/
def h2RepL : H2₀ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (W1p.intervalRepresentativeL zero_lt_one).comp (Wkp.firstOrderL 1)

/-- The canonical continuous representative on $[0, 1]$ of $u \in H^2(0, 1)$. -/
def h2Rep (u : H2₀) : C(Icc (0 : ℝ) 1, ℝ) := h2RepL u

/-- Definitional formula for `DirichletHeat.h2Rep`. -/
theorem h2Rep_def : h2Rep = fun u : H2₀ ↦ h2RepL u := by rfl

/-- Evaluation formula for `DirichletHeat.h2Rep`. -/
@[simp, grind =]
theorem h2Rep_apply (u : H2₀) (x : Icc (0 : ℝ) 1) :
    h2Rep u x = W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 u) x := by
  rw [h2Rep, h2RepL, ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- `DirichletHeat.h2RepL` applies as `DirichletHeat.h2Rep`. -/
@[grind =]
theorem h2RepL_apply (u : H2₀) : h2RepL u = h2Rep u := by rfl

@[simp] theorem h2Rep_zero : h2Rep 0 = 0 := by rw [← h2RepL_apply, map_zero]

theorem h2Rep_neg (u : H2₀) : h2Rep (-u) = -h2Rep u := by
  rw [← h2RepL_apply, map_neg]; rfl

theorem h2Rep_add (u v : H2₀) : h2Rep (u + v) = h2Rep u + h2Rep v := by
  rw [← h2RepL_apply, map_add]; rfl

theorem h2Rep_sub (u v : H2₀) : h2Rep (u - v) = h2Rep u - h2Rep v := by
  rw [← h2RepL_apply, map_sub]; rfl

theorem h2Rep_smul (c : ℝ) (u : H2₀) : h2Rep (c • u) = c • h2Rep u := by
  rw [← h2RepL_apply, map_smul]; rfl

/-- Almost everywhere on $(0, 1)$, `DirichletHeat.h2Rep u` agrees with `Wkp.value 2 u`. -/
theorem h2Rep_ae_eq_value (u : H2₀) :
    (fun x ↦ h2Rep u (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      Wkp.value 2 u := by
  have h1 := (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 u)).symm
  rw [Wkp.value_lowerOrder_one] at h1
  exact h1.mono fun x hx ↦ by dsimp only at hx ⊢; rwa [h2Rep_apply]

/-- If a continuous function $h$ on $[0, 1]$ represents `Wkp.value 2 u` a.e. on $(0, 1)$, then
`DirichletHeat.h2Rep u x = h x.1` for all $x \in [0, 1]$. -/
theorem h2Rep_eq_of_continuousOn (u : H2₀) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc (0 : ℝ) 1))
    (hae : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h)
    (x : Icc (0 : ℝ) 1) : h2Rep u x = h x.val := by
  rw [h2Rep_apply]
  exact W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one (Wkp.lowerOrder 1 u)
    hc (by rwa [Wkp.value_lowerOrder_one]) x.property

/-- The canonical continuous representative on $[0, 1]$ of the weak first derivative of
$u \in H^2(0, 1)$. -/
def h2DerivRep (u : H2₀) : C(Icc (0 : ℝ) 1, ℝ) := Wkp.derivIntervalRepresentativeL zero_lt_one u

/-- Definitional formula for `DirichletHeat.h2DerivRep`. -/
theorem h2DerivRep_def :
    h2DerivRep = fun u : H2₀ ↦ Wkp.derivIntervalRepresentativeL zero_lt_one u := by rfl

/-- Evaluation formula for `DirichletHeat.h2DerivRep`. -/
@[simp, grind =]
theorem h2DerivRep_apply (u : H2₀) (x : Icc (0 : ℝ) 1) :
    h2DerivRep u x = Wkp.derivIntervalRepresentativeL zero_lt_one u x := by rfl

@[simp] theorem h2DerivRep_zero : h2DerivRep 0 = 0 := by dsimp only [h2DerivRep]; exact map_zero _

theorem h2DerivRep_neg (u : H2₀) : h2DerivRep (-u) = -h2DerivRep u := by
  dsimp only [h2DerivRep]; exact map_neg _ _

theorem h2DerivRep_add (u v : H2₀) : h2DerivRep (u + v) = h2DerivRep u + h2DerivRep v := by
  dsimp only [h2DerivRep]; exact map_add _ _ _

theorem h2DerivRep_sub (u v : H2₀) : h2DerivRep (u - v) = h2DerivRep u - h2DerivRep v := by
  dsimp only [h2DerivRep]; exact map_sub _ _ _

theorem h2DerivRep_smul (c : ℝ) (u : H2₀) : h2DerivRep (c • u) = c • h2DerivRep u := by
  dsimp only [h2DerivRep]; exact map_smul _ _ _

/-- If a continuous function $h$ on $[0, 1]$ agrees a.e. on $(0, 1)$ with the weak first
derivative of `u : H2₀`, then `DirichletHeat.h2DerivRep u x = h x.1` for all $x \in [0, 1]$. -/
theorem h2DerivRep_eq_of_continuousOn (u : H2₀) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc (0 : ℝ) 1))
    (hae : (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h)
    (x : Icc (0 : ℝ) 1) : h2DerivRep u x = h x.val := by
  rw [h2DerivRep_apply, Wkp.derivIntervalRepresentativeL_def]
  refine W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one (Wkp.derivW1pL 0 1 2 u)
    hc ?_ x.property
  rw [Wkp.value_derivW1pL]
  exact hae

/-- The continuous linear weak second-derivative operator $H^2(0, 1) \to L^2((0, 1))$. -/
def h2SecondDerivLpL : H2₀ →L[ℝ] L2₀ :=
  (W1p.gradient (mu := volume) (Omega := Ω₀) (p := 2)).comp (Wkp.derivW1pL 0 1 2)

/-- The weak second derivative $u'' \in L^2((0, 1))$ of $u \in H^2(0, 1)$. -/
def h2SecondDerivLp (u : H2₀) : L2₀ := h2SecondDerivLpL u

/-- Definitional formula for `DirichletHeat.h2SecondDerivLp`. -/
theorem h2SecondDerivLp_def : h2SecondDerivLp = fun u : H2₀ ↦ h2SecondDerivLpL u := by rfl

/-- Application formula for `DirichletHeat.h2SecondDerivLpL`. -/
@[grind =]
theorem h2SecondDerivLpL_apply (u : H2₀) : h2SecondDerivLpL u = h2SecondDerivLp u := by rfl

@[simp] theorem h2SecondDerivLp_zero : h2SecondDerivLp 0 = 0 := by
  rw [← h2SecondDerivLpL_apply, map_zero]

theorem h2SecondDerivLp_neg (u : H2₀) : h2SecondDerivLp (-u) = -h2SecondDerivLp u := by
  rw [← h2SecondDerivLpL_apply, map_neg]; rfl

theorem h2SecondDerivLp_add (u v : H2₀) :
    h2SecondDerivLp (u + v) = h2SecondDerivLp u + h2SecondDerivLp v := by
  rw [← h2SecondDerivLpL_apply, map_add]; rfl

theorem h2SecondDerivLp_sub (u v : H2₀) :
    h2SecondDerivLp (u - v) = h2SecondDerivLp u - h2SecondDerivLp v := by
  rw [← h2SecondDerivLpL_apply, map_sub]; rfl

theorem h2SecondDerivLp_smul (c : ℝ) (u : H2₀) :
    h2SecondDerivLp (c • u) = c • h2SecondDerivLp u := by
  rw [← h2SecondDerivLpL_apply, map_smul]; rfl

/-- Almost everywhere on $(0, 1)$, `DirichletHeat.h2SecondDerivLp u` agrees with
`fun x ↦ Wkp.iteratedGradient 1 u x 1`. -/
theorem coeFn_h2SecondDerivLp (u : H2₀) :
    (h2SecondDerivLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 :=
  Wkp.gradient_derivW1pL_ae u

/-- Weak derivative relation: `DirichletHeat.h2SecondDerivLp u` is the weak derivative on $(0, 1)$
of `W1p.gradient (Wkp.lowerOrder 1 u)`. -/
theorem hasWeakLineDerivOn_h2SecondDerivLp (u : H2₀) :
    HasWeakLineDerivOn volume Ω₀ (W1p.gradient (Wkp.lowerOrder 1 u)) (h2SecondDerivLp u) 1 :=
  (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u).congr_ae_deriv (coeFn_h2SecondDerivLp u).symm

/-- Homogeneous Dirichlet boundary condition $u(0) = u(1) = 0$ on $H^2(0, 1)$. -/
def HasDirichletZeroBC (u : H2₀) : Prop :=
  h2Rep u ⟨0, by norm_num⟩ = 0 ∧ h2Rep u ⟨1, by norm_num⟩ = 0

/-- Definitional formula for `DirichletHeat.HasDirichletZeroBC`. -/
theorem hasDirichletZeroBC_def (u : H2₀) :
    HasDirichletZeroBC u = (h2Rep u ⟨0, by norm_num⟩ = 0 ∧ h2Rep u ⟨1, by norm_num⟩ = 0) := by rfl

/-- Characterization of `DirichletHeat.HasDirichletZeroBC`. -/
@[simp, grind =]
theorem hasDirichletZeroBC_iff (u : H2₀) :
    HasDirichletZeroBC u ↔ h2Rep u ⟨0, by norm_num⟩ = 0 ∧ h2Rep u ⟨1, by norm_num⟩ = 0 := by
  exact Iff.rfl

theorem HasDirichletZeroBC.zero : HasDirichletZeroBC 0 := by
  rw [hasDirichletZeroBC_iff, h2Rep_zero]
  exact ⟨rfl, rfl⟩

theorem HasDirichletZeroBC.neg {u : H2₀} (hu : HasDirichletZeroBC u) :
    HasDirichletZeroBC (-u) := by
  rw [hasDirichletZeroBC_iff] at hu ⊢
  rw [h2Rep_neg, neg_apply, neg_apply, hu.1, hu.2, neg_zero]
  exact ⟨rfl, rfl⟩

theorem HasDirichletZeroBC.add {u v : H2₀} (hu : HasDirichletZeroBC u)
    (hv : HasDirichletZeroBC v) : HasDirichletZeroBC (u + v) := by
  rw [hasDirichletZeroBC_iff] at hu hv ⊢
  rw [h2Rep_add, add_apply, add_apply, hu.1, hu.2, hv.1, hv.2,
    add_zero]
  exact ⟨rfl, rfl⟩

theorem HasDirichletZeroBC.sub {u v : H2₀} (hu : HasDirichletZeroBC u)
    (hv : HasDirichletZeroBC v) : HasDirichletZeroBC (u - v) := by
  rw [hasDirichletZeroBC_iff] at hu hv ⊢
  rw [h2Rep_sub, sub_apply, sub_apply, hu.1, hu.2, hv.1, hv.2,
    sub_zero]
  exact ⟨rfl, rfl⟩

theorem HasDirichletZeroBC.smul (c : ℝ) {u : H2₀} (hu : HasDirichletZeroBC u) :
    HasDirichletZeroBC (c • u) := by
  rw [hasDirichletZeroBC_iff] at hu ⊢
  rw [h2Rep_smul, smul_apply, smul_apply, hu.1, hu.2, smul_zero]
  exact ⟨rfl, rfl⟩

/-- A function satisfying `DirichletHeat.HasDirichletZeroBC` has zero `W1p.intervalTraceL`. -/
theorem HasDirichletZeroBC.intervalTraceL_eq_zero {u : H2₀} (hu : HasDirichletZeroBC u) :
    W1p.intervalTraceL zero_lt_one (Wkp.firstOrder 1 u) = (0, 0) := by
  rw [W1p.intervalTraceL_apply, Wkp.firstOrder_one]
  rw [hasDirichletZeroBC_iff, h2Rep_apply, h2Rep_apply] at hu
  exact Prod.ext hu.1 hu.2

end CarriersAndReps

/-! ### 2. Spectral Identities, Dissipativity, and Ehrling Norm Equivalence -/

section SpectralIdentities

private lemma integral_w1p_value_mul_deriv_zero_one
    (g : W1p volume Ω₀ 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in (0 : ℝ)..1, W1p.value g x * deriv φ x =
      φ 1 * W1p.intervalRepresentativeL zero_lt_one g ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        φ 0 * W1p.intervalRepresentativeL zero_lt_one g ⟨0, left_mem_Icc.2 zero_le_one⟩ -
        ∫ x in (0 : ℝ)..1, W1p.gradient g x * φ x := by
  have := isFiniteMeasure_Ioo_zero_one
  have hw : HasWeakLineDerivOn volume Ω₀ (W1p.value g) (W1p.gradient g) 1 := by
    simpa using (W1p.hasWeakFDerivOn g).hasWeakLineDerivOn (1 : ℝ)
  have hibp := hw.integral_deriv_smul_eq_sub ((Lp.memLp (W1p.gradient g)).integrable one_le_two)
    ((W1p.intervalRepresentativeL zero_lt_one g).continuous.comp continuous_projIcc).continuousOn
    (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g) zero_le_one hφ
  simp only [smul_eq_mul, Function.comp_apply,
    projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one),
    projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)] at hibp
  have hL : ∫ x in (0 : ℝ)..1, W1p.value g x * deriv φ x = ∫ t in (0 : ℝ)..1,
      deriv φ t * W1p.intervalRepresentativeL zero_lt_one g (projIcc 0 1 zero_le_one t) :=
    intervalIntegral_congr_ae_Ioo ((W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g).mono
      fun x hx ↦ by dsimp only; rw [hx, mul_comm])
  rw [hL, intervalIntegral.integral_congr (fun t _ ↦ mul_comm _ _ :
    ∀ t ∈ uIcc 0 1, W1p.gradient g t * φ t = φ t * W1p.gradient g t), hibp]

private lemma dirichletSineMode_zero (k : ℕ) : dirichletSineMode k 0 = 0 := by
  simp [dirichletSineMode_apply]

private lemma dirichletSineMode_one (k : ℕ) : dirichletSineMode k 1 = 0 := by
  rw [dirichletSineMode_apply, mul_one]; exact_mod_cast Real.sin_nat_mul_pi (k + 1)

private lemma deriv_dirichletSineMode_zero (k : ℕ) :
    deriv (dirichletSineMode k) 0 = ((k : ℝ) + 1) * Real.pi := by
  rw [deriv_dirichletSineMode, mul_zero, Real.cos_zero, mul_one]

private lemma deriv_dirichletSineMode_one (k : ℕ) :
    deriv (dirichletSineMode k) 1 = ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) := by
  rw [deriv_dirichletSineMode, mul_one]; congr 1; exact_mod_cast Real.cos_nat_mul_pi (k + 1)

/-- Spectral integration-by-parts identity for any $u \in H^2(0, 1)$ against the $k$-th Dirichlet
sine mode $\sin((k + 1)\pi x)$, retaining exact boundary trace terms at $x = 0$ and $x = 1$. -/
theorem integral_h2SecondDeriv_mul_dirichletSineMode (u : H2₀) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (h2SecondDerivLp u : ℝ → ℝ) x * dirichletSineMode k x) =
      -dirichletHeatEigenval k * (∫ x in (0 : ℝ)..1, Wkp.value 2 u x * dirichletSineMode k x) +
        ((k : ℝ) + 1) * Real.pi *
          (h2Rep u ⟨0, by norm_num⟩ - (-1 : ℝ) ^ (k + 1) * h2Rep u ⟨1, by norm_num⟩) := by
  let u' : W1p volume Ω₀ 2 := Wkp.derivW1pL 0 1 2 u
  let u₁ : W1p volume Ω₀ 2 := Wkp.lowerOrder 1 u
  have hdφ : ContDiff ℝ 1 (deriv (dirichletSineMode k)) := by
    rw [show deriv (dirichletSineMode k) =
        fun x ↦ ((k : ℝ) + 1) * Real.pi * Real.cos (((k : ℝ) + 1) * Real.pi * x) from
      funext (deriv_dirichletSineMode k)]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hibp1 := integral_w1p_value_mul_deriv_zero_one u'
    (((isDirichletTestFun_dirichletSineMode k).1).of_le one_le_two)
  have hibp2 := integral_w1p_value_mul_deriv_zero_one u₁ hdφ
  have hu'val : ∫ x in (0 : ℝ)..1, W1p.value u' x * deriv (dirichletSineMode k) x =
      ∫ x in (0 : ℝ)..1, W1p.gradient u₁ x * deriv (dirichletSineMode k) x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      change W1p.value (Wkp.derivW1pL 0 1 2 u) x * _ = _; rw [Wkp.value_derivW1pL]
  have hu'grad : ∫ x in (0 : ℝ)..1, W1p.gradient u' x * dirichletSineMode k x =
      ∫ x in (0 : ℝ)..1, (h2SecondDerivLp u : ℝ → ℝ) x * dirichletSineMode k x := rfl
  have hu1dd : ∫ x in (0 : ℝ)..1, W1p.value u₁ x * deriv (deriv (dirichletSineMode k)) x =
      -dirichletHeatEigenval k * ∫ x in (0 : ℝ)..1, Wkp.value 2 u x * dirichletSineMode k x := by
    rw [show (fun x ↦ W1p.value u₁ x * deriv (deriv (dirichletSineMode k)) x) =
        fun x ↦ -dirichletHeatEigenval k * (Wkp.value 2 u x * dirichletSineMode k x) from by
      ext x; rw [deriv_deriv_dirichletSineMode, dirichletHeatEigenval_apply]
      change W1p.value (Wkp.lowerOrder 1 u) x * _ = _; rw [Wkp.value_lowerOrder_one u]; ring,
      intervalIntegral.integral_const_mul]
  rw [dirichletSineMode_one, dirichletSineMode_zero, zero_mul, zero_mul, sub_self, zero_sub,
    hu'val, hu'grad] at hibp1
  rw [deriv_dirichletSineMode_one, deriv_dirichletSineMode_zero, hu1dd,
    ← h2Rep_apply u ⟨0, by norm_num⟩, ← h2Rep_apply u ⟨1, by norm_num⟩] at hibp2
  linarith

/-- Fourier sine coefficient of `DirichletHeat.h2SecondDerivLp u` for any $u \in H^2(0, 1)$. -/
theorem repr_h2SecondDerivLp (u : H2₀) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr (h2SecondDerivLp u) k =
      -dirichletHeatEigenval k * unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k +
        Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi *
          (h2Rep u ⟨0, by norm_num⟩ - (-1 : ℝ) ^ (k + 1) * h2Rep u ⟨1, by norm_num⟩) := by
  rw [unitIntervalSineHilbertBasis_repr_eq_intervalIntegral,
    unitIntervalSineHilbertBasis_repr_eq_intervalIntegral,
    intervalIntegral.integral_congr (fun x _ ↦ mul_comm _ _ :
      ∀ x ∈ uIcc 0 1, dirichletSineMode k x * (h2SecondDerivLp u : ℝ → ℝ) x =
        (h2SecondDerivLp u : ℝ → ℝ) x * dirichletSineMode k x),
    intervalIntegral.integral_congr (fun x _ ↦ mul_comm _ _ :
      ∀ x ∈ uIcc 0 1, dirichletSineMode k x * Wkp.value 2 u x =
        Wkp.value 2 u x * dirichletSineMode k x),
    integral_h2SecondDeriv_mul_dirichletSineMode]
  ring

/-- Under `DirichletHeat.HasDirichletZeroBC u`, the $k$-th sine coefficient of $u''$ equals
$-\mu_k \hat{u}_k$. -/
theorem repr_h2SecondDerivLp_of_hasDirichletZeroBC {u : H2₀} (hu : HasDirichletZeroBC u) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr (h2SecondDerivLp u) k =
      -dirichletHeatEigenval k * unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k := by
  rw [hasDirichletZeroBC_iff] at hu; rw [repr_h2SecondDerivLp, hu.1, hu.2]; ring

private lemma hasSum_repr_mul (f g : L2₀) :
    HasSum (fun k : ℕ ↦ unitIntervalSineHilbertBasis.repr f k *
      unitIntervalSineHilbertBasis.repr g k) ⟪f, g⟫_ℝ := by
  refine (unitIntervalSineHilbertBasis.hasSum_inner_mul_inner f g).congr_fun fun k ↦ ?_
  have hA : ⟪f, unitIntervalSineHilbertBasis k⟫_ℝ = unitIntervalSineHilbertBasis.repr f k := by
    rw [real_inner_comm]; exact (unitIntervalSineHilbertBasis.repr_apply_apply f k).symm
  have hB : ⟪unitIntervalSineHilbertBasis k, g⟫_ℝ = unitIntervalSineHilbertBasis.repr g k :=
    (unitIntervalSineHilbertBasis.repr_apply_apply g k).symm
  rw [hA, hB]

/-- Parseval identity for $u'' \in L^2(0, 1)$ under `DirichletHeat.HasDirichletZeroBC`:
$\sum_{k=0}^\infty \mu_k^2 \hat{u}_k^2 = \|u''\|_{L^2}^2$. -/
theorem hasSum_eigenval_sq_mul_repr_sq_of_hasDirichletZeroBC {u : H2₀}
    (hu : HasDirichletZeroBC u) :
    HasSum (fun k : ℕ ↦ dirichletHeatEigenval k ^ 2 *
      unitIntervalSineHilbertBasis.repr (Wkp.value 2 u) k ^ 2) (‖h2SecondDerivLp u‖ ^ 2) := by
  have hs := hasSum_repr_mul (h2SecondDerivLp u) (h2SecondDerivLp u)
  rw [real_inner_self_eq_norm_sq] at hs
  exact hs.congr_fun fun k ↦ by rw [repr_h2SecondDerivLp_of_hasDirichletZeroBC hu k]; ring

/-- Sharp Poincaré–dissipative energy inequality for $u \in H^2(0, 1)$ with zero Dirichlet
boundary conditions: $\langle u'', u \rangle_{L^2} \le -\pi^2 \|u\|_{L^2}^2$. -/
theorem inner_h2SecondDerivLp_value_le_of_hasDirichletZeroBC {u : H2₀}
    (hu : HasDirichletZeroBC u) :
    ⟪h2SecondDerivLp u, Wkp.value 2 u⟫_ℝ ≤ -Real.pi ^ 2 * ‖Wkp.value 2 u‖ ^ 2 := by
  let uL2 : L2₀ := Wkp.value 2 u
  have hs1 : HasSum (fun k : ℕ ↦ -dirichletHeatEigenval k *
      unitIntervalSineHilbertBasis.repr uL2 k ^ 2) ⟪h2SecondDerivLp u, uL2⟫_ℝ :=
    (hasSum_repr_mul (h2SecondDerivLp u) uL2).congr_fun fun k ↦ by
      dsimp only [uL2]; rw [repr_h2SecondDerivLp_of_hasDirichletZeroBC hu k]; ring
  have hs2 : HasSum (fun k : ℕ ↦ unitIntervalSineHilbertBasis.repr uL2 k ^ 2) (‖uL2‖ ^ 2) := by
    have h0 := hasSum_repr_mul uL2 uL2; rw [real_inner_self_eq_norm_sq] at h0
    exact h0.congr_fun fun k ↦ by rw [sq]
  exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
    (neg_le_neg (pi_sq_le_dirichletHeatEigenval k)) (sq_nonneg _)) hs1 (hs2.mul_left _)

private lemma norm_iteratedGradient_one_eq_norm_h2SecondDerivLp (u : H2₀) :
    ‖Wkp.iteratedGradient 1 u‖ = ‖h2SecondDerivLp u‖ := by
  have hint : ∫ x in Ioo (0 : ℝ) 1, ‖Wkp.iteratedGradient 1 u x‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, ‖(h2SecondDerivLp u : ℝ → ℝ) x‖ ^ 2 := by
    refine integral_congr_ae ((coeFn_h2SecondDerivLp u).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    have hnorm : ‖Wkp.iteratedGradient 1 u x‖ = |Wkp.iteratedGradient 1 u x 1| := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_)
        (by simpa [Real.norm_eq_abs] using (Wkp.iteratedGradient 1 u x).le_opNorm (1 : ℝ))
      have hv : Wkp.iteratedGradient 1 u x v = v * Wkp.iteratedGradient 1 u x 1 := by
        simpa [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 u x) v (1 : ℝ)
      rw [hv, Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
    rw [hnorm, Real.norm_eq_abs]
  have hsq1 : ‖Wkp.iteratedGradient 1 u‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, ‖Wkp.iteratedGradient 1 u x‖ ^ 2 :=
    (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient 1 u)).symm
  have hsq2 : ‖h2SecondDerivLp u‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, ‖(h2SecondDerivLp u : ℝ → ℝ) x‖ ^ 2 :=
    (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (h2SecondDerivLp u)).symm
  have hsq : ‖Wkp.iteratedGradient 1 u‖ ^ 2 = ‖h2SecondDerivLp u‖ ^ 2 := by rw [hsq1, hsq2, hint]
  rw [← abs_of_nonneg (norm_nonneg (Wkp.iteratedGradient 1 u)),
    ← abs_of_nonneg (norm_nonneg (h2SecondDerivLp u))]
  exact sq_le_sq.1 hsq.le |>.antisymm (sq_le_sq.1 hsq.ge)

/-- Universal $H^2(0, 1)$ elliptic regularity estimate via Ehrling interpolation:
the graph norm on `DirichletHeat.H2₀` is controlled by `‖Wkp.value 2 u‖ + ‖h2SecondDerivLp u‖`. -/
theorem exists_norm_h2_le_norm_value_add_norm_h2SecondDerivLp :
    ∃ C ≥ 0, ∀ u : H2₀, ‖u‖ ≤ C * (‖Wkp.value 2 u‖ + ‖h2SecondDerivLp u‖) := by
  obtain ⟨C₀, hC₀, hEhr⟩ := Wkp.exists_norm_lowerOrder_le_interval (a := (0 : ℝ)) (b := 1)
    (p := 2) (by norm_num) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max (2 * C₀) 2, by positivity, fun u ↦ ?_⟩
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h2 := hEhr u
  rw [norm_iteratedGradient_one_eq_norm_h2SecondDerivLp] at h1
  have h3 : ‖u‖ ≤ 2 * C₀ * ‖Wkp.value 2 u‖ + 2 * ‖h2SecondDerivLp u‖ := by linarith
  have hle1 := mul_le_mul_of_nonneg_right (le_max_left (2 * C₀) 2) (norm_nonneg (Wkp.value 2 u))
  have hle2 :=
    mul_le_mul_of_nonneg_right (le_max_right (2 * C₀) 2) (norm_nonneg (h2SecondDerivLp u))
  linarith

end SpectralIdentities

end DirichletHeat

end
