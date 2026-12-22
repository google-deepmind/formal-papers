/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Kamke Comparison Theorem for Cooperative Systems

Quasimonotone, cooperative, and Metzler ordinary differential systems on finite-dimensional real
coordinate spaces `ι → ℝ` equipped with the componentwise partial order:

1. **Predicates and equivalence (`ODE.IsQuasimonotoneOn`, `ODE.IsCooperativeOn`,
   `ODE.IsMetzlerMatrix`)**: quasimonotonicity (`x ≤ y`, `x i = y i` implies `f x i ≤ f y i`),
   Fréchet cooperativity (`(fderiv ℝ f x v) i ≥ 0` for `v ≥ 0` with `v i = 0`, equivalently
   nonnegative off-diagonal Jacobian entries), Metzler matrices, and their equivalence on convex
   and open domains.
2. **Kamke's comparison principle on convex domains and `[0, ∞)`**: componentwise comparison
   `x t ≤ y t` for continuous curves solving differential inequalities `x' ≤ f x` and `f y ≤ y'`
   inside a convex set `D` on which a `C¹` field `f` is cooperative
   (`ODE.kamke_le_of_isCooperativeOn`), two-system flow comparisons (`ODE.kamke_le_of_le_rhs`,
   `ODE.kamke_le_of_rhs_le`), Lipschitz quasimonotone comparison on max-closed sets
   (`ODE.kamke_le_of_isQuasimonotoneOn_of_lipschitz`), and Metzler linear upper/lower comparisons
   without bounding the linear comparison trajectory (`ODE.kamke_le_of_le_linear_mulVec_Ici`,
   `ODE.kamke_le_linear_mulVec_of_le_Ici`).
3. **Concrete `[Nontrivial]` witnesses and sharpness counterexamples**: coupled `2 × 2` Metzler
   linear witness, non-cooperative failure witness, and domain-exit counterexample.

## Main declarations

- `ODE.IsQuasimonotoneOn`, `ODE.IsCooperativeOn`, `ODE.IsMetzlerMatrix`
- `ODE.IsCooperativeOn.isQuasimonotoneOn`, `ODE.isCooperativeOn_of_isQuasimonotoneOn`,
  `ODE.isCooperativeOn_iff_fderiv_single`, `ODE.isCooperativeOn_of_hasFDerivAt_matrix`,
  `ODE.isCooperativeOn_mulVec`
- `ODE.kamke_le_of_isCooperativeOn`, `ODE.kamke_le_of_le_rhs`, `ODE.kamke_le_of_rhs_le`,
  `ODE.kamke_le_of_isCooperativeOn_Ici`, `ODE.kamke_le_of_le_rhs_Ici`,
  `ODE.kamke_le_of_rhs_le_Ici`, `ODE.kamke_le_of_isQuasimonotoneOn_of_lipschitz`,
  `ODE.kamke_le_of_le_linear_mulVec_Ici`, `ODE.kamke_le_linear_mulVec_of_le_Ici`
- `ODE.kamke_cooperative_finTwo_witness`, `ODE.kamke_noncooperative_counterexample`,
  `ODE.kamke_exit_domain_counterexample`

## References

* Justin Eilertsen, Santiago Schnell, Sebastian Walcher, *The Michaelis--Menten reaction at low
  substrate concentrations: Pseudo-first-order kinetics and conditions for timescale
  separation*, arXiv:2403.05507 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Quasimonotone, Cooperative, and Metzler Systems -/

section CooperativeDefs

variable {ι : Type*}

/-- A vector field `f : (ι → ℝ) → (ι → ℝ)` is **quasimonotone on `D`** (Kamke--Müller
condition) if whenever `x, y ∈ D` satisfy `x ≤ y` and `x i = y i`, we have `f x i ≤ f y i`. -/
def IsQuasimonotoneOn (f : (ι → ℝ) → (ι → ℝ)) (D : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ i : ι, x i = y i → f x i ≤ f y i

/-- Defining equality for `ODE.IsQuasimonotoneOn`. -/
theorem isQuasimonotoneOn_def (f : (ι → ℝ) → (ι → ℝ)) (D : Set (ι → ℝ)) :
    IsQuasimonotoneOn f D =
      (∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ i : ι, x i = y i → f x i ≤ f y i) := rfl

/-- Equational characterization of `ODE.IsQuasimonotoneOn`. -/
@[grind =]
theorem isQuasimonotoneOn_iff {f : (ι → ℝ) → (ι → ℝ)} {D : Set (ι → ℝ)} :
    IsQuasimonotoneOn f D ↔
      ∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ i : ι, x i = y i → f x i ≤ f y i := Iff.rfl

/-- Restriction of quasimonotonicity to a subset. -/
theorem IsQuasimonotoneOn.mono {f : (ι → ℝ) → (ι → ℝ)} {D₁ D₂ : Set (ι → ℝ)}
    (hf : IsQuasimonotoneOn f D₂) (hD : D₁ ⊆ D₂) : IsQuasimonotoneOn f D₁ :=
  fun x hx y hy hxy i hxi ↦ hf x (hD hx) y (hD hy) hxy i hxi

/-- Every constant vector field is quasimonotone on any set. -/
@[simp]
theorem isQuasimonotoneOn_const (c : ι → ℝ) (D : Set (ι → ℝ)) :
    IsQuasimonotoneOn (fun _ ↦ c) D := fun _ _ _ _ _ _ _ ↦ le_rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is **Metzler** (essentially nonnegative) if all
off-diagonal entries `A i j` (`i ≠ j`) are nonnegative. -/
def IsMetzlerMatrix (A : Matrix ι ι ℝ) : Prop := ∀ i j : ι, i ≠ j → 0 ≤ A i j

/-- Defining equality for `ODE.IsMetzlerMatrix`. -/
theorem isMetzlerMatrix_def (A : Matrix ι ι ℝ) :
    IsMetzlerMatrix A = (∀ i j : ι, i ≠ j → 0 ≤ A i j) := rfl

/-- Equational characterization of `ODE.IsMetzlerMatrix`. -/
@[grind =]
theorem isMetzlerMatrix_iff {A : Matrix ι ι ℝ} :
    IsMetzlerMatrix A ↔ ∀ i j : ι, i ≠ j → 0 ≤ A i j := Iff.rfl

/-- A vector field `f : (ι → ℝ) → (ι → ℝ)` is **cooperative on `D`** if `f` is Fréchet
differentiable at every `x ∈ D` and `(fderiv ℝ f x v) i ≥ 0` whenever `v ≥ 0` and `v i = 0`. -/
def IsCooperativeOn (f : (ι → ℝ) → (ι → ℝ)) (D : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ D, DifferentiableAt ℝ f x ∧
    ∀ (i : ι) (v : ι → ℝ), (∀ k, 0 ≤ v k) → v i = 0 → 0 ≤ fderiv ℝ f x v i

/-- Defining equality for `ODE.IsCooperativeOn`. -/
theorem isCooperativeOn_def (f : (ι → ℝ) → (ι → ℝ)) (D : Set (ι → ℝ)) :
    IsCooperativeOn f D =
      (∀ x ∈ D, DifferentiableAt ℝ f x ∧
        ∀ (i : ι) (v : ι → ℝ), (∀ k, 0 ≤ v k) → v i = 0 → 0 ≤ fderiv ℝ f x v i) := rfl

/-- Equational characterization of `ODE.IsCooperativeOn`. -/
@[grind =]
theorem isCooperativeOn_iff {f : (ι → ℝ) → (ι → ℝ)} {D : Set (ι → ℝ)} :
    IsCooperativeOn f D ↔
      ∀ x ∈ D, DifferentiableAt ℝ f x ∧
        ∀ (i : ι) (v : ι → ℝ), (∀ k, 0 ≤ v k) → v i = 0 → 0 ≤ fderiv ℝ f x v i := Iff.rfl

/-- Restriction of cooperativity to a subset. -/
theorem IsCooperativeOn.mono {f : (ι → ℝ) → (ι → ℝ)} {D₁ D₂ : Set (ι → ℝ)}
    (hf : IsCooperativeOn f D₂) (hD : D₁ ⊆ D₂) : IsCooperativeOn f D₁ :=
  fun x hx ↦ hf x (hD hx)

/-- Differentiability at points of `D` for a cooperative field. -/
theorem IsCooperativeOn.differentiableAt {f : (ι → ℝ) → (ι → ℝ)} {D : Set (ι → ℝ)}
    (hf : IsCooperativeOn f D) {x : ι → ℝ} (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  (hf x hx).1

/-- Directional derivative off-diagonal nonnegativity for a cooperative field. -/
theorem IsCooperativeOn.fderiv_nonneg {f : (ι → ℝ) → (ι → ℝ)} {D : Set (ι → ℝ)}
    (hf : IsCooperativeOn f D) {x : ι → ℝ} (hx : x ∈ D) {i : ι} {v : ι → ℝ}
    (hv_nonneg : ∀ k, 0 ≤ v k) (hvi : v i = 0) : 0 ≤ fderiv ℝ f x v i :=
  (hf x hx).2 i v hv_nonneg hvi

end CooperativeDefs

section CooperativeEquiv

variable {ι : Type*}

/-- Basis characterization of `ODE.IsCooperativeOn` on finite coordinate spaces via
off-diagonal entries of the Jacobian `fderiv ℝ f x (Pi.single j 1) i`. -/
theorem isCooperativeOn_iff_fderiv_single [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)}
    {D : Set (ι → ℝ)} :
    IsCooperativeOn f D ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ i j : ι, i ≠ j → 0 ≤ fderiv ℝ f x (Pi.single j 1) i := by
  have := Fintype.ofFinite ι
  constructor
  · intro hf
    refine ⟨fun x hx ↦ (hf x hx).1, fun x hx i j hij ↦ ?_⟩
    refine (hf x hx).2 i (Pi.single j 1) (fun k ↦ ?_) (Pi.single_eq_of_ne hij _)
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj]
  · rintro ⟨hdiff, hoff⟩ x hx
    refine ⟨hdiff x hx, fun i v hv_nonneg hvi ↦ ?_⟩
    have hv_sum : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [hv_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [hvi]
    · exact mul_nonneg (hv_nonneg j) (hoff x hx i j hij)

/-- Explicit Jacobian matrix criterion for `ODE.IsCooperativeOn`. -/
theorem isCooperativeOn_of_hasFDerivAt_matrix [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    {D : Set (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hf : ∀ x ∈ D, HasFDerivAt f (Matrix.mulVecLin (J x)).toContinuousLinearMap x)
    (hJ : ∀ x ∈ D, ∀ i j : ι, i ≠ j → 0 ≤ J x i j) :
    IsCooperativeOn f D := by
  classical
  intro x hx
  refine ⟨(hf x hx).differentiableAt, fun i v hv_nonneg hvi ↦ ?_⟩
  rw [(hf x hx).fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hvi]
  · exact mul_nonneg (hJ x hx i j hij) (hv_nonneg j)

/-- Every Metzler matrix defines a globally cooperative linear vector field `x ↦ A *ᵥ x`. -/
theorem isCooperativeOn_mulVec [Fintype ι] {A : Matrix ι ι ℝ} (hA : IsMetzlerMatrix A)
    (D : Set (ι → ℝ)) : IsCooperativeOn (fun x ↦ A *ᵥ x) D := by
  refine isCooperativeOn_of_hasFDerivAt_matrix (J := fun _ ↦ A) (fun x _ ↦ ?_) fun _ _ ↦ hA
  exact (Matrix.mulVecLin A).toContinuousLinearMap.hasFDerivAt

/-- **Cooperativity implies quasimonotonicity on convex sets**: if `f` is cooperative on a convex
set `D ⊆ ι → ℝ`, then `f` is quasimonotone on `D`. -/
theorem IsCooperativeOn.isQuasimonotoneOn [Finite ι] {f : (ι → ℝ) → (ι → ℝ)} {D : Set (ι → ℝ)}
    (hD : Convex ℝ D) (hf : IsCooperativeOn f D) : IsQuasimonotoneOn f D := by
  have := Fintype.ofFinite ι
  intro x hx y hy hxy i hxi
  let γ : ℝ → (ι → ℝ) := fun s ↦ (1 - s) • x + s • y
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ D := fun s hs ↦
    hD hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (y - x) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • x) ((-1 : ℝ) • x) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).smul_const x
    have h2 : HasDerivAt (fun r : ℝ ↦ r • y) ((1 : ℝ) • y) s := by
      simpa using (hasDerivAt_id' s).smul_const y
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  let g : ℝ → ℝ := fun s ↦ f (γ s) i
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (fderiv ℝ f (γ s) (y - x) i) s := by
    intro s hs
    have hd : HasDerivAt (fun r ↦ f (γ r)) (fderiv ℝ f (γ s) (y - x)) s :=
      (hf.differentiableAt (hγ_mem s hs)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    exact hasDerivAt_pi.mp hd i
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_icc := interior_subset hs
    rw [(hg_deriv s hs_icc).deriv]
    exact hf.fderiv_nonneg (hγ_mem s hs_icc) (fun k ↦ sub_nonneg.mpr (hxy k))
      (sub_eq_zero.mpr hxi.symm)
  have h01 := hg_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [g, γ] using h01

/-- **Quasimonotonicity implies cooperativity on open sets**: if `U ⊆ ι → ℝ` is open, `f` is
differentiable on `U`, and `f` is quasimonotone on `U`, then `f` is cooperative on `U`. -/
theorem isCooperativeOn_of_isQuasimonotoneOn [Finite ι] {f : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hdiff : DifferentiableOn ℝ f U)
    (hqm : IsQuasimonotoneOn f U) : IsCooperativeOn f U := by
  classical
  have := Fintype.ofFinite ι
  rw [isCooperativeOn_iff_fderiv_single]
  refine ⟨fun x hx ↦ hdiff.differentiableAt (hU.mem_nhds hx), fun x hx i j hij ↦ ?_⟩
  let ej : ι → ℝ := Pi.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • ej) ej (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ej).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • ej) i) (fderiv ℝ f x ej i) (0 : ℝ) := by
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • ej) := by
      simpa only [zero_smul, add_zero] using
        (hdiff.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    exact hasDerivAt_pi.mp (hfx.comp_hasDerivAt (0 : ℝ) hline) i
  have hslope : Tendsto (slope (fun t : ℝ ↦ f (x + t • ej) i) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f x ej i)) := by
    have h := hcomp.hasDerivWithinAt (s := Ioi 0)
    rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • ej) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • ej ∈ U := by
    have h0 : x + (0 : ℝ) • ej ∈ U := by simpa using hx
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds h0)
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin, hev_mem] with t ht htU
  have hle : x ≤ x + t • ej := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [ej, ht.le]
    · simp [ej, Pi.single_eq_of_ne hkj]
  have hxi : x i = (x + t • ej) i := by
    simp [ej, Pi.single_eq_of_ne hij]
  rw [slope_def_module, smul_eq_mul, sub_zero, zero_smul, add_zero]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hqm x hx _ htU hle i hxi))

end CooperativeEquiv

/-! ### 2. Kamke's Comparison Theorem -/

section KamkeComparison

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax hmax (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev

private lemma posPart_energy_le_zero_of_step {ι : Type*} [Fintype ι] {a b L : ℝ}
    {x y x' y' : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hinit : x a ≤ y a)
    (hstep : ∀ t ∈ Ioo a b, ∀ i : ι, y t i < x t i →
      x' t i - y' t i ≤ L * ∑ j : ι, max (x t j - y t j) 0) :
    ∀ t ∈ Icc a b, x t ≤ y t := by
  let E : ℝ → ℝ := fun t ↦ ∑ i : ι, (max (x t i - y t i) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hdiff (i : ι) : ContinuousOn (fun t ↦ x t i - y t i) (Icc a b) :=
      ((continuous_apply i).comp_continuousOn hx_cont).sub
        ((continuous_apply i).comp_continuousOn hy_cont)
    have hterm (i : ι) : ContinuousOn (fun t ↦ (max (x t i - y t i) 0) ^ 2) (Icc a b) := by
      have hi := hdiff i; fun_prop
    change ContinuousOn (fun t ↦ ∑ i : ι, (max (x t i - y t i) 0) ^ 2) (Icc a b); fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (2 * ∑ i : ι, max (x t i - y t i) 0 * (x' t i - y' t i)) t := by
    intro t ht
    have hsum : HasDerivAt E
        (∑ i : ι, 2 * max (x t i - y t i) 0 * (x' t i - y' t i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hi : HasDerivAt (fun s ↦ x s i - y s i) (x' t i - y' t i) t :=
          (hasDerivAt_pi.mp (hx_deriv t ht) i).sub (hasDerivAt_pi.mp (hy_deriv t ht) i)
        exact (hasDerivAt_sq_max_zero (x t i - y t i)).comp t hi
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_right (sub_nonpos.mpr (hinit i)), zero_pow two_ne_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * (Fintype.card ι : ℝ) * max L 0) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let S : ℝ := ∑ j : ι, max (x t j - y t j) 0
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have hterm_le : ∀ i : ι, max (x t i - y t i) 0 * (x' t i - y' t i) ≤
        max (x t i - y t i) 0 * (max L 0 * S) := fun i ↦ by
      rcases le_or_gt (x t i) (y t i) with hle | hgt
      · simp [max_eq_right (sub_nonpos.mpr hle)]
      · refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        exact (hstep t ht i hgt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nonneg)
    have hsum_le : ∑ i : ι, max (x t i - y t i) 0 * (x' t i - y' t i) ≤ max L 0 * S ^ 2 := by
      calc ∑ i : ι, max (x t i - y t i) 0 * (x' t i - y' t i)
        _ ≤ ∑ i : ι, max (x t i - y t i) 0 * (max L 0 * S) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = max L 0 * S ^ 2 := by rw [← Finset.sum_mul, sq]; ring
    have hcs : S ^ 2 ≤ (Fintype.card ι : ℝ) * E t := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun i ↦ max (x t i - y t i) 0)
      simpa only [Finset.card_univ, S, E] using h
    have hmul : max L 0 * S ^ 2 ≤ (Fintype.card ι : ℝ) * max L 0 * E t := by
      calc max L 0 * S ^ 2 ≤ max L 0 * ((Fintype.card ι : ℝ) * E t) :=
            mul_le_mul_of_nonneg_left hcs (le_max_right _ _)
        _ = (Fintype.card ι : ℝ) * max L 0 * E t := by ring
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht i
  have hsq0 : (max (x t i - y t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) i (Finset.mem_univ i)
  exact sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0))

variable {ι : Type*} [Fintype ι]

/-- **Kamke's Comparison Theorem on convex domains**: if `f` is `C¹` on an open set `U ⊆ ι → ℝ`
and cooperative on a convex subset `D ⊆ U`, and `x, y : ℝ → ι → ℝ` are continuous on `[a, b]`,
remain in `D` on `[a, b]`, satisfy `x a ≤ y a`, and satisfy `x' t ≤ f (x t)` and `f (y t) ≤ y' t`
on `(a, b)`, then `x t ≤ y t` for all `t ∈ [a, b]`. -/
theorem kamke_le_of_isCooperativeOn {U D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)}
    {x y x' y' : ℝ → (ι → ℝ)} {a b : ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ D) (hy_mem : ∀ t ∈ Icc a b, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hx_le : ∀ t ∈ Ioo a b, x' t ≤ f (x t)) (hy_ge : ∀ t ∈ Ioo a b, f (y t) ≤ y' t)
    (hinit : x a ≤ y a) :
    ∀ t ∈ Icc a b, x t ≤ y t := by
  have hS_comp : IsCompact (x '' Icc a b ∪ y '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hx_cont).union
      (isCompact_Icc.image_of_continuousOn hy_cont)
  have hK_comp : IsCompact (convexHull ℝ (x '' Icc a b ∪ y '' Icc a b)) :=
    IsCompact.convexHull hS_comp
  have hK_sub : convexHull ℝ (x '' Icc a b ∪ y '' Icc a b) ⊆ D := by
    refine convexHull_min ?_ hD_conv
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hx_mem t ht
    · exact hy_mem t ht
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) U :=
    (hf_c1.continuousOn_fderivWithin (hU.uniqueDiffOn) le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  obtain ⟨L, hL⟩ := hK_comp.exists_bound_of_continuousOn (hfderiv_cont.mono (hK_sub.trans hDU))
  refine posPart_energy_le_zero_of_step (L := max L 0) hx_cont hy_cont hx_deriv hy_deriv hinit ?_
  intro t ht i hgt
  have hxy_le : x' t i - y' t i ≤ f (x t) i - f (y t) i :=
    sub_le_sub (hx_le t ht i) (hy_ge t ht i)
  refine hxy_le.trans ?_
  let w : ι → ℝ := fun k ↦ max (x t k - y t k) 0
  let v : ι → ℝ := fun k ↦ max (y t k - x t k) 0
  have hw_nonneg : ∀ k, 0 ≤ w k := fun _ ↦ le_max_right _ _
  have hv_nonneg : ∀ k, 0 ≤ v k := fun _ ↦ le_max_right _ _
  have hvi : v i = 0 := max_eq_right (sub_nonpos.mpr hgt.le)
  have hsplit : x t - y t = w - v := by
    ext k; simp only [Pi.sub_apply, w, v]
    rcases le_total (x t k) (y t k) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
  let S_pos : ℝ := ∑ j : ι, w j
  let ξ : ℝ → (ι → ℝ) := fun s ↦ (1 - s) • y t + s • x t
  have hξ_mem : ∀ s ∈ Icc (0 : ℝ) 1, ξ s ∈ convexHull ℝ (x '' Icc a b ∪ y '' Icc a b) := by
    intro s hs
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩))
      (subset_convexHull ℝ _ (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩))
      (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hξ_deriv : ∀ s : ℝ, HasDerivAt ξ (x t - y t) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • y t) ((-1 : ℝ) • y t) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).smul_const (y t)
    have h2 : HasDerivAt (fun r : ℝ ↦ r • x t) ((1 : ℝ) • x t) s := by
      simpa using (hasDerivAt_id' s).smul_const (x t)
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  let φ : ℝ → ℝ := fun s ↦ f (ξ s) i - s * (max L 0 * S_pos)
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ f (ξ s) (x t - y t) i - max L 0 * S_pos) s := fun s hs ↦ by
    have hd : HasDerivAt (fun r ↦ f (ξ r)) (fderiv ℝ f (ξ s) (x t - y t)) s :=
      (hf_coop.differentiableAt (hK_sub (hξ_mem s hs))).hasFDerivAt.comp_hasDerivAt s
        (hξ_deriv s)
    have hpi := hasDerivAt_pi.mp hd i
    have hlin : HasDerivAt (fun r : ℝ ↦ r * (max L 0 * S_pos)) (max L 0 * S_pos) s := by
      simpa using (hasDerivAt_id' s).mul_const (max L 0 * S_pos)
    exact hpi.sub hlin
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_icc := interior_subset hs
    rw [(hφ_deriv s hs_icc).deriv, hsplit, map_sub, Pi.sub_apply]
    have hv_ge : 0 ≤ fderiv ℝ f (ξ s) v i :=
      hf_coop.fderiv_nonneg (hK_sub (hξ_mem s hs_icc)) hv_nonneg hvi
    have hw_norm : ‖w‖ ≤ S_pos := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ hw_nonneg k)]
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg k)]
      exact Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ k)
    have hw_le : fderiv ℝ f (ξ s) w i ≤ max L 0 * S_pos := by
      have hcoord : fderiv ℝ f (ξ s) w i ≤ ‖fderiv ℝ f (ξ s) w‖ :=
        (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fderiv ℝ f (ξ s) w) i)
      have hop : ‖fderiv ℝ f (ξ s) w‖ ≤ ‖fderiv ℝ f (ξ s)‖ * ‖w‖ :=
        (fderiv ℝ f (ξ s)).le_opNorm w
      have hbd : ‖fderiv ℝ f (ξ s)‖ ≤ max L 0 :=
        (hL (ξ s) (hξ_mem s hs_icc)).trans (le_max_left _ _)
      exact hcoord.trans (hop.trans (mul_le_mul hbd hw_norm (norm_nonneg w) (le_max_right _ _)))
    linarith
  have h10 := hφ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h01' : f (x t) i - f (y t) i ≤ max L 0 * S_pos := by
    have h0' : φ 0 = f (y t) i := by simp [φ, ξ]
    have h1' : φ 1 = f (x t) i - max L 0 * S_pos := by simp [φ, ξ]
    linarith
  exact h01'

/-- **Kamke's Comparison Theorem (upper comparison flow on `[a, b]`)**: if `x' = f (x)` and
`y' = g (y)` on `(a, b)` with both trajectories in `D` on `[a, b]`, `f` `C¹` on open `U ⊇ D` and
cooperative on convex `D`, `f z ≤ g z` on `D`, and `x a ≤ y a`, then `x t ≤ y t` on `[a, b]`. -/
theorem kamke_le_of_le_rhs {U D : Set (ι → ℝ)} {f g : (ι → ℝ) → (ι → ℝ)}
    {x y : ℝ → (ι → ℝ)} {a b : ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hfg : ∀ z ∈ D, f z ≤ g z)
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ D) (hy_mem : ∀ t ∈ Icc a b, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t)) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (g (y t)) t)
    (hinit : x a ≤ y a) :
    ∀ t ∈ Icc a b, x t ≤ y t :=
  kamke_le_of_isCooperativeOn hU hDU hD_conv hf_c1 hf_coop hx_cont hy_cont hx_mem hy_mem
    hx_deriv hy_deriv (fun _ _ ↦ le_rfl) (fun t ht ↦ hfg (y t) (hy_mem t (Ioo_subset_Icc_self ht)))
    hinit

/-- **Kamke's Comparison Theorem (lower comparison flow on `[a, b]`)**: if `x' = g (x)` and
`y' = f (y)` on `(a, b)` with both trajectories in `D` on `[a, b]`, `f` `C¹` on open `U ⊇ D` and
cooperative on convex `D`, `g z ≤ f z` on `D`, and `x a ≤ y a`, then `x t ≤ y t` on `[a, b]`. -/
theorem kamke_le_of_rhs_le {U D : Set (ι → ℝ)} {f g : (ι → ℝ) → (ι → ℝ)}
    {x y : ℝ → (ι → ℝ)} {a b : ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hgf : ∀ z ∈ D, g z ≤ f z)
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ D) (hy_mem : ∀ t ∈ Icc a b, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (g (x t)) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t)
    (hinit : x a ≤ y a) :
    ∀ t ∈ Icc a b, x t ≤ y t :=
  kamke_le_of_isCooperativeOn hU hDU hD_conv hf_c1 hf_coop hx_cont hy_cont hx_mem hy_mem
    hx_deriv hy_deriv (fun t ht ↦ hgf (x t) (hx_mem t (Ioo_subset_Icc_self ht))) (fun _ _ ↦ le_rfl)
    hinit

/-- Global `[0, ∞)` version of `ODE.kamke_le_of_isCooperativeOn`. -/
theorem kamke_le_of_isCooperativeOn_Ici {U D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)}
    {x y x' y' : ℝ → (ι → ℝ)}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hx_mem : ∀ t ∈ Ici 0, x t ∈ D) (hy_mem : ∀ t ∈ Ici 0, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (y' t) t)
    (hx_le : ∀ t ∈ Ioi 0, x' t ≤ f (x t)) (hy_ge : ∀ t ∈ Ioi 0, f (y t) ≤ y' t)
    (hinit : x 0 ≤ y 0) :
    ∀ t ∈ Ici 0, x t ≤ y t := fun t ht ↦
  kamke_le_of_isCooperativeOn hU hDU hD_conv hf_c1 hf_coop
    (hx_cont.mono Icc_subset_Ici_self) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hy_mem s hs.1)
    (fun s hs ↦ hx_deriv s hs.1) (fun s hs ↦ hy_deriv s hs.1)
    (fun s hs ↦ hx_le s hs.1) (fun s hs ↦ hy_ge s hs.1)
    hinit t ⟨ht, le_rfl⟩

/-- Global `[0, ∞)` version of `ODE.kamke_le_of_le_rhs`. -/
theorem kamke_le_of_le_rhs_Ici {U D : Set (ι → ℝ)} {f g : (ι → ℝ) → (ι → ℝ)}
    {x y : ℝ → (ι → ℝ)}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hfg : ∀ z ∈ D, f z ≤ g z)
    (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hx_mem : ∀ t ∈ Ici 0, x t ∈ D) (hy_mem : ∀ t ∈ Ici 0, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (f (x t)) t)
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (g (y t)) t)
    (hinit : x 0 ≤ y 0) :
    ∀ t ∈ Ici 0, x t ≤ y t :=
  kamke_le_of_isCooperativeOn_Ici hU hDU hD_conv hf_c1 hf_coop hx_cont hy_cont hx_mem hy_mem
    hx_deriv hy_deriv (fun _ _ ↦ le_rfl) (fun t ht ↦ hfg (y t) (hy_mem t ht.le)) hinit

/-- Global `[0, ∞)` version of `ODE.kamke_le_of_rhs_le`. -/
theorem kamke_le_of_rhs_le_Ici {U D : Set (ι → ℝ)} {f g : (ι → ℝ) → (ι → ℝ)}
    {x y : ℝ → (ι → ℝ)}
    (hU : IsOpen U) (hDU : D ⊆ U) (hD_conv : Convex ℝ D)
    (hf_c1 : ContDiffOn ℝ 1 f U) (hf_coop : IsCooperativeOn f D)
    (hgf : ∀ z ∈ D, g z ≤ f z)
    (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hx_mem : ∀ t ∈ Ici 0, x t ∈ D) (hy_mem : ∀ t ∈ Ici 0, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (g (x t)) t)
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (f (y t)) t)
    (hinit : x 0 ≤ y 0) :
    ∀ t ∈ Ici 0, x t ≤ y t :=
  kamke_le_of_isCooperativeOn_Ici hU hDU hD_conv hf_c1 hf_coop hx_cont hy_cont hx_mem hy_mem
    hx_deriv hy_deriv (fun t ht ↦ hgf (x t) (hx_mem t ht.le)) (fun _ _ ↦ le_rfl) hinit

/-- **Lipschitz quasimonotone Kamke comparison on max-closed sets**: without `C¹` differentiability,
if `D` is closed under coordinatewise maxima and `f` is `L`-Lipschitz and quasimonotone on `D`,
then `x' ≤ f x`, `f y ≤ y'`, and `x a ≤ y a` imply `x t ≤ y t` on `[a, b]`. -/
theorem kamke_le_of_isQuasimonotoneOn_of_lipschitz {D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)}
    {L : ℝ≥0} {x y x' y' : ℝ → (ι → ℝ)} {a b : ℝ}
    (hD_sup : ∀ u ∈ D, ∀ v ∈ D, (fun i ↦ max (u i) (v i)) ∈ D)
    (hf_lip : LipschitzOnWith L f D) (hf_qm : IsQuasimonotoneOn f D)
    (hx_cont : ContinuousOn x (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ D) (hy_mem : ∀ t ∈ Icc a b, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hx_le : ∀ t ∈ Ioo a b, x' t ≤ f (x t)) (hy_ge : ∀ t ∈ Ioo a b, f (y t) ≤ y' t)
    (hinit : x a ≤ y a) :
    ∀ t ∈ Icc a b, x t ≤ y t := by
  refine posPart_energy_le_zero_of_step (L := (L : ℝ)) hx_cont hy_cont hx_deriv hy_deriv hinit ?_
  intro t ht i hgt
  have ht_icc := Ioo_subset_Icc_self ht
  let z : ι → ℝ := fun k ↦ max (x t k) (y t k)
  have hz_mem : z ∈ D := hD_sup (x t) (hx_mem t ht_icc) (y t) (hy_mem t ht_icc)
  have hxz : x t ≤ z := fun k ↦ le_max_left _ _
  have hxi : x t i = z i := (max_eq_left hgt.le).symm
  have hqm_le : f (x t) i ≤ f z i := hf_qm (x t) (hx_mem t ht_icc) z hz_mem hxz i hxi
  have hlip_le : f z i - f (y t) i ≤ (L : ℝ) * ‖z - y t‖ := by
    have h1 : f z i - f (y t) i ≤ ‖f z - f (y t)‖ :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (f z - f (y t)) i)
    have h2 : ‖f z - f (y t)‖ ≤ (L : ℝ) * ‖z - y t‖ := by
      simpa [dist_eq_norm] using hf_lip.dist_le_mul z hz_mem (y t) (hy_mem t ht_icc)
    exact h1.trans h2
  have hnorm_le : ‖z - y t‖ ≤ ∑ j : ι, max (x t j - y t j) 0 := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)]
    intro k
    have hk_eq : z k - y t k = max (x t k - y t k) 0 := by
      simp only [z]; rcases le_total (x t k) (y t k) with h | h <;> simp [h]
    rw [Pi.sub_apply, hk_eq, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact Finset.single_le_sum (f := fun j ↦ max (x t j - y t j) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ k)
  have hdiff_le : x' t i - y' t i ≤ f (x t) i - f (y t) i :=
    sub_le_sub (hx_le t ht i) (hy_ge t ht i)
  exact hdiff_le.trans ((sub_le_sub_right hqm_le _).trans
    (hlip_le.trans (mul_le_mul_of_nonneg_left hnorm_le L.coe_nonneg)))

/-- **Metzler linear upper comparison on `[0, ∞)`** without bounding the linear solution: if `A`
is Metzler, `x` stays in `D` solving `x' = f x` with `f z ≤ A *ᵥ z` on `D`, and `y` solves
`y' = A *ᵥ y` on `[0, ∞)` with `x 0 ≤ y 0`, then `x t ≤ y t` for all `t ≥ 0`. -/
theorem kamke_le_of_le_linear_mulVec_Ici {D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)}
    {A : Matrix ι ι ℝ} {x y : ℝ → (ι → ℝ)}
    (hA : IsMetzlerMatrix A) (hfA : ∀ z ∈ D, f z ≤ A *ᵥ z)
    (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hx_mem : ∀ t ∈ Ici 0, x t ∈ D)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (f (x t)) t)
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (A *ᵥ y t) t)
    (hinit : x 0 ≤ y 0) :
    ∀ t ∈ Ici 0, x t ≤ y t := by
  have hlin_c1 : ContDiffOn ℝ 1 (fun z : ι → ℝ ↦ A *ᵥ z) univ :=
    (Matrix.mulVecLin A).toContinuousLinearMap.contDiff.contDiffOn
  exact kamke_le_of_isCooperativeOn_Ici isOpen_univ (subset_univ _) convex_univ hlin_c1
    (isCooperativeOn_mulVec hA univ) hx_cont hy_cont (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    hx_deriv hy_deriv (fun t ht ↦ hfA (x t) (hx_mem t ht.le)) (fun _ _ ↦ le_rfl) hinit

/-- **Metzler linear lower comparison on `[0, ∞)`** without bounding the linear solution: if `A`
is Metzler, `x` solves `x' = A *ᵥ x` on `[0, ∞)`, and `y` stays in `D` solving `y' = f y` with
`A *ᵥ z ≤ f z` on `D` and `x 0 ≤ y 0`, then `x t ≤ y t` for all `t ≥ 0`. -/
theorem kamke_le_linear_mulVec_of_le_Ici {D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)}
    {A : Matrix ι ι ℝ} {x y : ℝ → (ι → ℝ)}
    (hA : IsMetzlerMatrix A) (hAf : ∀ z ∈ D, A *ᵥ z ≤ f z)
    (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hy_mem : ∀ t ∈ Ici 0, y t ∈ D)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (A *ᵥ x t) t)
    (hy_deriv : ∀ t ∈ Ioi 0, HasDerivAt y (f (y t)) t)
    (hinit : x 0 ≤ y 0) :
    ∀ t ∈ Ici 0, x t ≤ y t := by
  have hlin_c1 : ContDiffOn ℝ 1 (fun z : ι → ℝ ↦ A *ᵥ z) univ :=
    (Matrix.mulVecLin A).toContinuousLinearMap.contDiff.contDiffOn
  exact kamke_le_of_isCooperativeOn_Ici isOpen_univ (subset_univ _) convex_univ hlin_c1
    (isCooperativeOn_mulVec hA univ) hx_cont hy_cont (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    hx_deriv hy_deriv (fun _ _ ↦ le_rfl) (fun t ht ↦ hAf (y t) (hy_mem t ht.le)) hinit

end KamkeComparison

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Cooperative `2 × 2` Metzler witness**: for `A₁ = !![-1, 1; 1, -1]` and
`A₂ = !![-1, 2; 1, -1]`, the explicit solution `x(t) = ![(1 + exp (-2*t))/2, (1 - exp (-2*t))/2]`
of `x' = A₁ *ᵥ x` lies below any solution `y` of `y' = A₂ *ᵥ y` starting at `![1, 0]` for all
`t ≥ 0`. -/
theorem kamke_cooperative_finTwo_witness {y : ℝ → (Fin 2 → ℝ)}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt y (Matrix.of (fun i j : Fin 2 ↦
        match i, j with | 0, 0 => -1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => -1) *ᵥ y t) t)
    (hy0 : y 0 = ![1, 0]) :
    ∀ t ≥ (0 : ℝ), ![(1 + Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2] ≤ y t := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => -1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => -1
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦
    ![(1 + Real.exp (-2 * t)) / 2, (1 - Real.exp (-2 * t)) / 2]
  have hx_nonneg : ∀ t ≥ (0 : ℝ), x t ∈ {z : Fin 2 → ℝ | ∀ i, 0 ≤ z i} := by
    intro t ht i; fin_cases i
    · dsimp [x]; positivity
    · dsimp [x]; have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  have hx_cont : ContinuousOn x (Ici 0) := by
    rw [continuousOn_pi]; intro i; fin_cases i <;> fun_prop
  have hx_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (A₁ *ᵥ x t) t := by
    intro t _
    rw [hasDerivAt_pi]; intro i
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa only [mul_comm (Real.exp (-2 * t)) (-2 : ℝ), id_eq] using
        (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-2 * s)) / 2) ((A₁ *ᵥ x t) 0) t
      convert ((hasDerivAt_const t (1 : ℝ)).add hd_exp).div_const 2 using 1
      simp [A₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · change HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) ((A₁ *ᵥ x t) 1) t
      convert ((hasDerivAt_const t (1 : ℝ)).sub hd_exp).div_const 2 using 1
      simp [A₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hA₂ : IsMetzlerMatrix A₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A₂]
  have hA₁₂ : ∀ z ∈ {z : Fin 2 → ℝ | ∀ i, 0 ≤ z i}, A₁ *ᵥ z ≤ A₂ *ᵥ z := by
    intro z hz i; fin_cases i
    · simp only [A₁, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      linarith [hz 1]
    · simp only [A₁, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      exact le_rfl
  have hy_deriv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (A₂ *ᵥ y t) t := fun t ht ↦ by
    simpa only [A₂] using hy_deriv t ht
  exact kamke_le_of_le_linear_mulVec_Ici (A := A₂) hA₂ hA₁₂ hx_cont hy_cont hx_nonneg hx_deriv
    hy_deriv' (by rw [hy0]; intro i; fin_cases i <;> simp)

/-- **Sharpness of cooperativity**: for the non-cooperative field `f(x₀, x₁) = (-x₁, 0)` on `ℝ²`,
the solutions `x(t) = (0, 0)` and `y(t) = (-t, 1)` satisfy `x 0 ≤ y 0` yet `y 1 0 < x 1 0`. -/
theorem kamke_noncooperative_counterexample :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![-v 1, 0]
    let x : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let y : ℝ → (Fin 2 → ℝ) := fun t ↦ ![-t, 1]
    ¬ IsCooperativeOn f univ ∧
      (∀ t, HasDerivAt x (f (x t)) t) ∧ (∀ t, HasDerivAt y (f (y t)) t) ∧
      x 0 ≤ y 0 ∧ ¬ x 1 ≤ y 1 := by
  dsimp only
  refine ⟨fun hcoop ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, fun hle ↦ ?_⟩
  · have hpos := hcoop.fderiv_nonneg (mem_univ (0 : Fin 2 → ℝ)) (i := 0) (v := ![0, 1])
      (fun k ↦ by fin_cases k <;> norm_num) (by simp)
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v ↦ ![-v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
        cont := by rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop }
    have hd : HasFDerivAt (fun v : Fin 2 → ℝ ↦ ![-v 1, 0]) L 0 := L.hasFDerivAt
    rw [hd.fderiv] at hpos
    norm_num [L] at hpos
  · rw [hasDerivAt_pi]; intro i; fin_cases i <;> simpa using hasDerivAt_const t (0 : ℝ)
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ -s) (-1) t
      exact (hasDerivAt_id' t).neg
    · simpa using hasDerivAt_const t (1 : ℝ)
  · fin_cases i <;> norm_num
  · have h0 := hle 0; norm_num at h0

/-- **Sharpness of comparison-trajectory invariance**: on `D = [0, 1]² ⊆ ℝ²`, `f = 0` is
cooperative on `D` and `f ≤ g` on `D` for `g(x₀, x₁) = (1 - x₁, 1)`, yet `x(t) = (0, 1)` and
`y(t) = (-t^2 / 2, 1 + t)` satisfy `x 0 = y 0 ∈ D` while `y` leaves `D` and `y 1 0 < x 1 0`. -/
theorem kamke_exit_domain_counterexample :
    let D : Set (Fin 2 → ℝ) := {v | ∀ i, 0 ≤ v i ∧ v i ≤ 1}
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![1 - v 1, 1]
    let x : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    let y : ℝ → (Fin 2 → ℝ) := fun t ↦ ![-(t ^ 2 / 2), 1 + t]
    Convex ℝ D ∧ IsCooperativeOn f D ∧ (∀ z ∈ D, f z ≤ g z) ∧
      x 0 ∈ D ∧ x 0 ≤ y 0 ∧
      (∀ t, HasDerivAt x (f (x t)) t) ∧ (∀ t, HasDerivAt y (g (y t)) t) ∧
      y 1 ∉ D ∧ ¬ x 1 ≤ y 1 := by
  dsimp only
  refine ⟨fun u hu v hv a b ha hb hab i ↦ ?_,
    fun z _ ↦ ⟨differentiableAt_const _, fun i v _ _ ↦ by
      have hfd : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ))
          (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) z := hasFDerivAt_const _ _
      rw [hfd.fderiv]; simp⟩,
    fun z hz i ↦ by fin_cases i; exacts [sub_nonneg.mpr (hz 1).2, zero_le_one],
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun t ↦ by rw [hasDerivAt_pi]; intro i; fin_cases i <;> simpa using hasDerivAt_const t _,
    fun t ↦ by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · change HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (1 - (1 + t)) t
        exact (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
      · simpa using (hasDerivAt_id' t).const_add 1,
    fun hmem ↦ by have h1 := (hmem 1).2; norm_num at h1,
    fun hle ↦ by have h0 := hle 0; norm_num at h0⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hu i).1, (hv i).1], by nlinarith [(hu i).2, (hv i).2]⟩

end Witnesses

end ODE
