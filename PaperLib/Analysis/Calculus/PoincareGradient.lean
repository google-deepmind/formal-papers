/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuasiFejer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Lemma for Symmetric-Jacobian Vector Fields and Gradient Limit Sets

Reusable calculus and dynamical-systems infrastructure on finite coordinate spaces `ι → ℝ` and
real inner product spaces:

1. **Exactness of $C^1$ symmetric-Jacobian vector fields on `ι → ℝ` (Poincaré lemma)**:
   - `ContDiff.radialPotential`, `ContDiff.radialPotential_def`, `ContDiff.radialPotential_zero`:
     radial homotopy potential `∫ s in (0 : ℝ)..1, ∑ i : ι, t i * α (s • t) i` anchored at `0`.
   - `ContDiff.hasFDerivAt_radialPotential`, `ContDiff.fderiv_radialPotential_apply`,
     `ContDiff.fderiv_radialPotential_single`, `ContDiff.contDiff_radialPotential`,
     `ContDiff.contDiff_two_radialPotential`: for $C^n$ ($1 \le n$) symmetric-Jacobian `α`,
     `ContDiff.radialPotential α` is $C^{n+1}$ with partial derivatives equal to `α`.
   - `ContDiff.exists_contDiff_two_fderiv_eq_of_symm_fderiv`,
     `ContDiff.exists_contDiff_two_fderiv_sum_eq_of_symm_fderiv`,
     `ContDiff.fderiv_apply_eq_sum_of_fderiv_single_eq`: exactness in partial and functional form.
   - `ContDiff.symm_fderiv_of_contDiff_two_fderiv_eq`: converse $C^1$ regularity and Schwarz
     symmetry from a $C^2$ potential.
   - `ContDiff.exists_add_const_of_fderiv_single_eq`: uniqueness up to an additive constant.
2. **Gradient ODE $\alpha$- and $\omega$-limit sets**:
   - `ODE.alphaLimitSet`, `ODE.alphaLimitSet_def`, `ODE.mem_alphaLimitSet_iff`,
     `ODE.alphaLimitSet_eq_iInter_closure`, `ODE.isClosed_alphaLimitSet`,
     `ODE.mem_alphaLimitSet_iff_exists_seq_le`, `ODE.mem_alphaLimitSet_iff_exists_seq`:
     backward-time $\alpha$-limit set defined via time reversal of `ODE.omegaLimitSet`.
   - `ODE.eq_zero_of_mem_omegaLimitSet_of_hasFDerivAt_innerSL`,
     `ODE.eq_zero_of_mem_alphaLimitSet_of_hasFDerivAt_innerSL`,
     `ODE.eq_zero_of_mem_omegaLimitSet_of_hasGradientAt`,
     `ODE.eq_zero_of_mem_alphaLimitSet_of_hasGradientAt`,
     `ODE.eq_zero_of_mem_omegaLimitSet_of_fderiv_sum`,
     `ODE.eq_zero_of_mem_alphaLimitSet_of_fderiv_sum`,
     `ODE.eq_zero_of_mem_omegaLimitSet_of_fderiv_single`,
     `ODE.eq_zero_of_mem_alphaLimitSet_of_fderiv_single`: every $\omega$- or $\alpha$-limit point
     of a gradient trajectory (without precompactness) is an equilibrium.
3. **Concrete non-vacuity and sharpness witnesses**:
   - `ContDiff.radialPotential_quartic_witness_fin2`,
     `ContDiff.not_exists_potential_planar_rotation_fin2`,
     `ODE.gradientLimitSet_exp_neg_witness`, `ODE.gradientLimitSet_exp_alpha_witness`,
     `ODE.not_gradient_planar_rotation_witness`.

## References

* Tiago Amorim, Miriam Manoel, *Synchrony patterns in Laplacian networks*, arXiv:2308.09097
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval InnerProductSpace

/-! ### 1. Poincaré Lemma for Symmetric-Jacobian Vector Fields on `ι → ℝ` -/

namespace ContDiff

section PoincareLemma

/-- Radial homotopy potential of a vector field `α : (ι → ℝ) → (ι → ℝ)` anchored at the origin:
`∫ s in (0 : ℝ)..1, ∑ i : ι, t i * α (s • t) i`. -/
noncomputable def radialPotential {ι : Type*} [Fintype ι] (α : (ι → ℝ) → (ι → ℝ))
    (t : ι → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∑ i : ι, t i * α (s • t) i

/-- Definitional unfolding of `ContDiff.radialPotential`. -/
theorem radialPotential_def {ι : Type*} [Fintype ι] (α : (ι → ℝ) → (ι → ℝ)) (t : ι → ℝ) :
    radialPotential α t = ∫ s in (0 : ℝ)..1, ∑ i : ι, t i * α (s • t) i := rfl

/-- At the origin, `ContDiff.radialPotential α 0 = 0`. -/
@[simp, grind =]
theorem radialPotential_zero {ι : Type*} [Fintype ι] (α : (ι → ℝ) → (ι → ℝ)) :
    radialPotential α 0 = 0 := by
  simp [radialPotential_def]

private lemma pi_eq_sum_univ_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- Linear-functional form of coordinate partial derivatives on `ι → ℝ`. -/
theorem fderiv_apply_eq_sum_of_fderiv_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {α : (ι → ℝ) → (ι → ℝ)}
    (h : ∀ (x : ι → ℝ) (i : ι), fderiv ℝ g x (Pi.single i 1) = α x i)
    (x v : ι → ℝ) :
    fderiv ℝ g x v = ∑ i : ι, α x i * v i := by
  conv_lhs => rw [pi_eq_sum_univ_single v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, h x i, mul_comm]

private lemma contDiff_coord {ι : Type*} [Fintype ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α) (i : ι) : ContDiff ℝ 1 (fun z ↦ α z i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp hα

private lemma differentiableAt_coord {ι : Type*} [Fintype ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α) (y : ι → ℝ) (i : ι) : DifferentiableAt ℝ (fun z ↦ α z i) y :=
  (contDiff_coord hα i).differentiable one_ne_zero y

private lemma continuous_fderiv_coord_ray {ι : Type*} [Fintype ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α) (t : ι → ℝ) (i : ι) :
    Continuous (fun s : ℝ ↦ fderiv ℝ (fun z ↦ α z i) (s • t)) :=
  ((contDiff_coord hα i).continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)

private lemma intervalIntegrable_radial_coord {ι : Type*} [Fintype ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α) (t : ι → ℝ) (j : ι) :
    IntervalIntegrable (fun s : ℝ ↦ α (s • t) j + s * fderiv ℝ (fun y ↦ α y j) (s • t) t)
      volume 0 1 :=
  (((continuous_apply j).comp hα.continuous).comp (continuous_id.smul continuous_const) |>.add
    (continuous_id.mul ((continuous_fderiv_coord_ray hα t j).clm_apply
      continuous_const))).intervalIntegrable 0 1

private lemma contDiff_radialPotential_integrand {ι : Type*} [Fintype ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α) :
    ContDiff ℝ 1 (fun p : (ι → ℝ) × ℝ ↦ ∑ i : ι, p.1 i * α (p.2 • p.1) i) :=
  ContDiff.sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
        (hα.comp (contDiff_snd.smul contDiff_fst)))

/-- Fréchet derivative of `ContDiff.radialPotential α` for a $C^1$ symmetric-Jacobian vector field
`α : (ι → ℝ) → (ι → ℝ)`. -/
theorem hasFDerivAt_radialPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : (ι → ℝ) → (ι → ℝ)} (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1))
    (t : ι → ℝ) :
    HasFDerivAt (radialPotential α)
      (∑ i : ι, α t i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) t := by
  let f : (ι → ℝ) → ℝ → ℝ := fun x s ↦ ∑ i : ι, x i * α (s • x) i
  have hF : ContDiffOn ℝ 1 (Function.uncurry f) (univ ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_radialPotential_integrand hα).contDiffOn
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := t) (u := univ) Filter.univ_mem (a := (0 : ℝ)) (b := 1) hF
  let D : ℝ → (ι → ℝ) →L[ℝ] ℝ := fun s ↦
    ∑ i : ι, (α (s • t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i +
      t i • (s • fderiv ℝ (fun y ↦ α y i) (s • t)))
  have hDs : ∀ s : ℝ, HasFDerivAt (fun x ↦ f x s) (D s) t := fun s ↦ by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasFDerivAt (fun x : ι → ℝ ↦ x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    have h2 : HasFDerivAt (fun x : ι → ℝ ↦ α (s • x) i)
        ((fderiv ℝ (fun y ↦ α y i) (s • t)).comp (s • ContinuousLinearMap.id ℝ (ι → ℝ))) t := by
      simpa [Function.comp_def] using
        (differentiableAt_coord hα (s • t) i).hasFDerivAt.comp t ((hasFDerivAt_id t).const_smul s)
    refine (h1.fun_mul h2).congr_fderiv ?_
    ext v; simp [add_comm]
  have hD_cont : Continuous D := continuous_finsetSum Finset.univ fun i _ ↦
    ((((continuous_apply i).comp hα.continuous).comp (continuous_id.smul continuous_const)).smul
      (continuous_const (y := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i))).add
      ((continuous_const (y := t i)).smul
        (continuous_id'.smul (continuous_fderiv_coord_ray hα t i)))
  have hint : IntervalIntegrable (fun s ↦ fderiv ℝ (fun x ↦ f x s) t) volume 0 1 := by
    rw [show (fun s ↦ fderiv ℝ (fun x ↦ f x s) t) = D from funext fun s ↦ (hDs s).fderiv]
    exact hD_cont.intervalIntegrable 0 1
  refine hderiv.congr_fderiv ?_
  ext v
  have happly : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x s) t) v =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x s) t v := by
    simpa [ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hint).symm
  rw [happly]
  have hpoint : ∀ s : ℝ, fderiv ℝ (fun x ↦ f x s) t v =
      ∑ j : ι, v j * (α (s • t) j + s * fderiv ℝ (fun y ↦ α y j) (s • t) t) := fun s ↦ by
    rw [(hDs s).fderiv]
    simp only [D, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hsym_sum :
        (∑ i : ι, t i * (s * fderiv ℝ (fun y ↦ α y i) (s • t) v)) =
          ∑ j : ι, v j * (s * fderiv ℝ (fun y ↦ α y j) (s • t) t) := by
      have hcoord : ∀ i : ι, fderiv ℝ (fun y ↦ α y i) (s • t) v =
          ∑ j : ι, v j * fderiv ℝ (fun y ↦ α y j) (s • t) (Pi.single i 1) := fun i ↦ by
        conv_lhs => rw [pi_eq_sum_univ_single v, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, hsymm (s • t) i j]
      simp_rw [hcoord, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ht_sum : fderiv ℝ (fun y ↦ α y j) (s • t) t =
          ∑ i : ι, t i * fderiv ℝ (fun y ↦ α y j) (s • t) (Pi.single i 1) := by
        nth_rw 2 [pi_eq_sum_univ_single t]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [ht_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_add_distrib, hsym_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (intervalIntegrable_radial_coord hα t j).const_mul (v j)]
  have hterm : ∀ j : ι,
      (∫ s in (0 : ℝ)..1, v j * (α (s • t) j + s * fderiv ℝ (fun y ↦ α y j) (s • t) t)) =
        α t j * v j := fun j ↦ by
    have hderiv_s : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun u : ℝ ↦ u * α (u • t) j)
          (α (s • t) j + s * fderiv ℝ (fun y ↦ α y j) (s • t) t) s := fun s _ ↦ by
      have hu : HasDerivAt (fun u : ℝ ↦ u • t) t s := by simpa using (hasDerivAt_id s).smul_const t
      have hαu : HasDerivAt (fun u : ℝ ↦ α (u • t) j)
          (fderiv ℝ (fun y ↦ α y j) (s • t) t) s := by
        simpa [Function.comp_def] using
          (differentiableAt_coord hα (s • t) j).hasFDerivAt.comp_hasDerivAt s hu
      simpa using (hasDerivAt_id s).fun_mul hαu
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
        (intervalIntegrable_radial_coord hα t j)]
    simp [mul_comm]
  simp only [hterm, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]

/-- Value of the Fréchet derivative of `ContDiff.radialPotential α` along any direction `v`. -/
theorem fderiv_radialPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : (ι → ℝ) → (ι → ℝ)} (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1))
    (t v : ι → ℝ) :
    fderiv ℝ (radialPotential α) t v = ∑ i : ι, α t i * v i := by
  rw [(hasFDerivAt_radialPotential hα hsymm t).fderiv]
  simp [smul_eq_mul]

/-- Coordinate partial derivatives of `ContDiff.radialPotential α` agree with `α`. -/
theorem fderiv_radialPotential_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : (ι → ℝ) → (ι → ℝ)} (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1))
    (t : ι → ℝ) (i : ι) :
    fderiv ℝ (radialPotential α) t (Pi.single i 1) = α t i := by
  rw [fderiv_radialPotential_apply hα hsymm t (Pi.single i 1)]
  simp [Pi.single_apply]

/-- Regularity upgrade for `ContDiff.radialPotential`: if `α` is $C^n$ (`1 ≤ n`, `n : ℕ∞`) with
symmetric partial derivatives, then `ContDiff.radialPotential α` is $C^{n + 1}$. -/
theorem contDiff_radialPotential {n : ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ n α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1)) :
    ContDiff ℝ (n + 1 : ℕ∞) (radialPotential α) := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast hn)
  have hfd : fderiv ℝ (radialPotential α) =
      fun t : ι → ℝ ↦
        ∑ i : ι, α t i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i :=
    funext fun t ↦ (hasFDerivAt_radialPotential hα1 hsymm t).fderiv
  rw [WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_fderiv]
  refine ⟨fun t ↦ (hasFDerivAt_radialPotential hα1 hsymm t).differentiableAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [hfd]
  exact ContDiff.sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp hα).smul
      contDiff_const

/-- $C^2$ regularity of `ContDiff.radialPotential α` for a $C^1$ symmetric-Jacobian vector field
`α`. -/
theorem contDiff_two_radialPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : (ι → ℝ) → (ι → ℝ)} (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1)) :
    ContDiff ℝ 2 (radialPotential α) := by
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ∞) : WithTop ℕ∞) by norm_num]
  exact contDiff_radialPotential le_rfl hα hsymm

/-- **Poincaré lemma on `ι → ℝ` (coordinate-partial form)**: every $C^1$ vector field
`α : (ι → ℝ) → (ι → ℝ)` with symmetric partial derivatives is the gradient of a $C^2$ scalar
potential `g : (ι → ℝ) → ℝ`. -/
theorem exists_contDiff_two_fderiv_eq_of_symm_fderiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1)) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ 2 g ∧
      ∀ (x : ι → ℝ) (i : ι), fderiv ℝ g x (Pi.single i 1) = α x i :=
  ⟨radialPotential α, contDiff_two_radialPotential hα hsymm,
    fderiv_radialPotential_single hα hsymm⟩

/-- **Poincaré lemma on `ι → ℝ` (linear-functional form)**: every $C^1$ vector field
`α : (ι → ℝ) → (ι → ℝ)` with symmetric partial derivatives admits a $C^2$ potential `g` whose
Fréchet derivative satisfies `fderiv ℝ g x v = ∑ i, α x i * v i`. -/
theorem exists_contDiff_two_fderiv_sum_eq_of_symm_fderiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : (ι → ℝ) → (ι → ℝ)}
    (hα : ContDiff ℝ 1 α)
    (hsymm : ∀ (x : ι → ℝ) (i j : ι),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1)) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ 2 g ∧
      ∀ (x v : ι → ℝ), fderiv ℝ g x v = ∑ i : ι, α x i * v i :=
  ⟨radialPotential α, contDiff_two_radialPotential hα hsymm,
    fderiv_radialPotential_apply hα hsymm⟩

/-- **Converse Poincaré lemma on `ι → ℝ`**: if `α : (ι → ℝ) → (ι → ℝ)` is given by the coordinate
partial derivatives of a $C^2$ scalar function `g : (ι → ℝ) → ℝ`, then `α` is $C^1$ and has
symmetric partial derivatives everywhere. -/
theorem symm_fderiv_of_contDiff_two_fderiv_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ} {α : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiff ℝ 2 g)
    (hfg : ∀ (x : ι → ℝ) (i : ι), fderiv ℝ g x (Pi.single i 1) = α x i) :
    ContDiff ℝ 1 α ∧
      ∀ (x : ι → ℝ) (i j : ι),
        fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
          fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1) := by
  have hα_eq : α = fun x i ↦ fderiv ℝ g x (Pi.single i 1) := funext fun x ↦ funext fun i ↦
    (hfg x i).symm
  have hcd_fderiv : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  refine ⟨?_, fun x i j ↦ ?_⟩
  · rw [hα_eq, contDiff_pi]
    exact fun i ↦ hcd_fderiv.clm_apply contDiff_const
  · have hcongr : ∀ k : ι, (fun y ↦ α y k) = fun y ↦ fderiv ℝ g y (Pi.single k 1) := fun k ↦
      funext fun y ↦ (hfg y k).symm
    have hd : DifferentiableAt ℝ (fderiv ℝ g) x := hcd_fderiv.differentiable one_ne_zero x
    rw [hcongr i, hcongr j, fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (hg.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single j 1) (Pi.single i 1)

/-- **Uniqueness up to a constant**: if two everywhere-differentiable scalar functions on `ι → ℝ`
have equal coordinate partial derivatives everywhere, they differ by an additive constant. -/
theorem exists_add_const_of_fderiv_single_eq
    {ι : Type*} [Finite ι] [DecidableEq ι] {g₁ g₂ : (ι → ℝ) → ℝ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (h : ∀ (x : ι → ℝ) (i : ι), fderiv ℝ g₁ x (Pi.single i 1) = fderiv ℝ g₂ x (Pi.single i 1)) :
    ∃ c : ℝ, ∀ x : ι → ℝ, g₁ x = g₂ x + c := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfd_eq : ∀ x : ι → ℝ, fderiv ℝ g₁ x = fderiv ℝ g₂ x := fun x ↦ by
    ext v
    conv_lhs => rw [pi_eq_sum_univ_single v, map_sum]
    conv_rhs => rw [pi_eq_sum_univ_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, h x i]
  have hzero : ∀ x : ι → ℝ, fderiv ℝ (fun y ↦ g₁ y - g₂ y) x = 0 := fun x ↦ by
    rw [fderiv_fun_sub (hg₁ x) (hg₂ x), hfd_eq x, sub_self]
  refine ⟨g₁ 0 - g₂ 0, fun x ↦ ?_⟩
  have hc := is_const_of_fderiv_eq_zero (hg₁.sub hg₂) hzero x 0
  simp only [Pi.sub_apply] at hc
  linarith

end PoincareLemma

end ContDiff

/-! ### 2. Gradient ODE α- and ω-Limit Sets -/

namespace ODE

section LimitSets

/-- The α-limit set of a curve `γ : ℝ → X` in a topological space `X`, defined as the ω-limit
set of the time-reversed curve `t ↦ γ (-t)`. -/
def alphaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) : Set X :=
  omegaLimitSet (fun t ↦ γ (-t))

/-- Definitional unfolding of `ODE.alphaLimitSet`. -/
theorem alphaLimitSet_def {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    alphaLimitSet γ = omegaLimitSet (fun t ↦ γ (-t)) := rfl

/-- Membership characterization for `ODE.alphaLimitSet`. -/
@[simp, grind =]
theorem mem_alphaLimitSet_iff {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X} :
    x ∈ alphaLimitSet γ ↔ MapClusterPt x atBot γ := by
  rw [alphaLimitSet_def, mem_omegaLimitSet_iff, MapClusterPt, MapClusterPt]
  have hmap : Filter.map (fun t ↦ γ (-t)) atTop = Filter.map γ atBot := by
    change Filter.map (γ ∘ Neg.neg) atTop = Filter.map γ atBot
    rw [← Filter.map_map, Filter.map_neg_atTop]
  rw [hmap]

/-- Characterization of `ODE.alphaLimitSet` as the decreasing intersection of backward-tail
closures. -/
theorem alphaLimitSet_eq_iInter_closure {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    alphaLimitSet γ = ⋂ t : ℝ, closure (γ '' Iic t) := by
  rw [alphaLimitSet_def, omegaLimitSet_eq_iInter_closure]
  refine Set.iInter_congr_of_surjective Neg.neg neg_surjective fun t ↦ ?_
  have himg : (fun s ↦ γ (-s)) '' Ici t = γ '' Iic (-t) := by
    ext y
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨-s, neg_le_neg (by simpa using hs), h⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨-s, le_neg.mp (by simpa using hs), by simpa using h⟩⟩
  rw [himg]

/-- The α-limit set of any curve `γ : ℝ → X` in a topological space `X` is closed. -/
theorem isClosed_alphaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    IsClosed (alphaLimitSet γ) :=
  isClosed_omegaLimitSet _

/-- In a first-countable space, `x ∈ ODE.alphaLimitSet γ` iff there exists a sequence of times
`u k ≤ t₀` with `u k → -∞` and `γ (u k) → x`. -/
theorem mem_alphaLimitSet_iff_exists_seq_le {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {x : X} (t₀ : ℝ) :
    x ∈ alphaLimitSet γ ↔
      ∃ u : ℕ → ℝ, (∀ k, u k ≤ t₀) ∧ Tendsto u atTop atBot ∧ Tendsto (γ ∘ u) atTop (𝓝 x) := by
  rw [alphaLimitSet_def, mem_omegaLimitSet_iff_exists_seq_ge (-t₀)]
  refine ⟨fun ⟨v, hv_ge, hv_top, hv_lim⟩ ↦ ⟨fun k ↦ -v k, fun k ↦ neg_le.mpr (hv_ge k),
      tendsto_neg_atTop_atBot.comp hv_top, by simpa [Function.comp_def] using hv_lim⟩,
    fun ⟨u, hu_le, hu_bot, hu_lim⟩ ↦ ⟨fun k ↦ -u k, fun k ↦ by linarith [hu_le k],
      tendsto_neg_atBot_atTop.comp hu_bot, by simpa [Function.comp_def] using hu_lim⟩⟩

/-- In a first-countable space, `x ∈ ODE.alphaLimitSet γ` iff there exists `u : ℕ → ℝ` with
`u k → -∞` and `γ (u k) → x`. -/
theorem mem_alphaLimitSet_iff_exists_seq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {x : X} :
    x ∈ alphaLimitSet γ ↔ ∃ u : ℕ → ℝ, Tendsto u atTop atBot ∧ Tendsto (γ ∘ u) atTop (𝓝 x) := by
  rw [alphaLimitSet_def, mem_omegaLimitSet_iff_exists_seq]
  refine ⟨fun ⟨v, hv_top, hv_lim⟩ ↦ ⟨fun k ↦ -v k, tendsto_neg_atTop_atBot.comp hv_top,
      by simpa [Function.comp_def] using hv_lim⟩,
    fun ⟨u, hu_bot, hu_lim⟩ ↦ ⟨fun k ↦ -u k, tendsto_neg_atBot_atTop.comp hu_bot,
      by simpa [Function.comp_def] using hu_lim⟩⟩

end LimitSets

section GradientEquilibria

private lemma hasDerivWithinAt_neg_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t) :
    ∀ t ∈ Ici (-t₀), HasDerivWithinAt (fun s ↦ γ (-s)) (-f (γ (-t))) (Ici (-t₀)) t :=
  fun t ht ↦ by
    have hmaps : MapsTo Neg.neg (Ici (-t₀)) (Iic t₀) := fun s hs ↦ neg_le.mp hs
    simpa [Function.comp_def, smul_neg] using HasDerivWithinAt.scomp t (hγ (-t) (hmaps ht))
      (hasDerivAt_neg t).hasDerivWithinAt hmaps

private lemma monotoneOn_comp_of_hasFDerivAt_innerSL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → ℝ} {f : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hV : ∀ x : E, HasFDerivAt V (innerSL ℝ (f x)) x)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t) :
    MonotoneOn (V ∘ γ) (Ici t₀) := by
  have hcomp : ∀ t ∈ Ici t₀, HasDerivWithinAt (V ∘ γ) (‖f (γ t)‖ ^ 2) (Ici t₀) t := fun t ht ↦ by
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      (hV (γ t)).comp_hasDerivWithinAt t (hγ t ht)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
    (fun t ht ↦ (hcomp t ht).continuousWithinAt)
    (fun t ht ↦ (hcomp t (interior_subset ht)).mono interior_subset) (fun _ _ ↦ sq_nonneg _)

private lemma exit_time_stay_in_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {γ : ℝ → E} {t₀ s : ℝ} {p : E} {r M : ℝ}
    (hf : Continuous f) (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hM_pos : 0 < M) (hM : ∀ y ∈ Metric.ball p r, ‖f y‖ ≤ M)
    (hs : t₀ ≤ s) (hγs : γ s ∈ Metric.ball p (r / 2))
    {t : ℝ} (ht : t ∈ Icc s (s + r / (2 * M))) :
    γ t ∈ Metric.ball p r := by
  have hr : 0 < r := by linarith [dist_nonneg (x := γ s) (y := p), Metric.mem_ball.mp hγs]
  set δ : ℝ := r / (2 * M)
  have hδ : 0 < δ := div_pos hr (mul_pos zero_lt_two hM_pos)
  by_contra hnot
  set S : Set ℝ := {u ∈ Icc s (s + δ) | r ≤ ‖γ u - p‖}
  have hS_ne : S.Nonempty := ⟨t, ht, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩
  have hcont_γ : ContinuousOn γ (Ici t₀) := fun u hu ↦ (hγ u hu).continuousWithinAt
  have hIcc_sub : Icc s (s + δ) ⊆ Ici t₀ := fun _ hu ↦ hs.trans hu.1
  have hS_closed : IsClosed S :=
    (((hcont_γ.mono hIcc_sub).sub continuousOn_const).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨s, fun _ hu ↦ hu.1.1⟩
  have ht₁_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  set t₁ : ℝ := sInf S
  have hst₁ : s ≤ t₁ := ht₁_mem.1.1
  have ht₁δ : t₁ ≤ s + δ := ht₁_mem.1.2
  have ht₁_dist : r ≤ dist (γ t₁) p := by simpa [dist_eq_norm] using ht₁_mem.2
  have hlt_st₁ : s < t₁ := lt_of_le_of_ne hst₁ fun h_eq ↦ by
    rw [h_eq] at hγs; linarith [Metric.mem_ball.mp hγs]
  have hIco_ball : ∀ u ∈ Ico s t₁, γ u ∈ Metric.ball p r := fun u hu ↦ by
    by_contra hu_not
    exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans ht₁δ⟩,
      by simpa [Metric.mem_ball, dist_eq_norm] using hu_not⟩)
  have hIcc_bound : ∀ u ∈ Icc s t₁, ‖f (γ u)‖ ≤ M := fun u hu ↦ by
    rcases hu.2.eq_or_lt with h_eq | hu_lt
    · have hcont_norm : ContinuousOn (fun z ↦ ‖f (γ z)‖) (Icc s u) :=
        (hf.comp_continuousOn (hcont_γ.mono (fun (z : ℝ) (hz : z ∈ Icc s u) ↦ hs.trans hz.1))).norm
      have hu_cl : u ∈ closure (Ico s u) := by
        rw [closure_Ico (h_eq ▸ hlt_st₁).ne]; exact ⟨hst₁.trans_eq h_eq.symm, le_rfl⟩
      have : NeBot (𝓝[Ico s u] u) := mem_closure_iff_nhdsWithin_neBot.mp hu_cl
      exact le_of_tendsto ((hcont_norm u ⟨hst₁.trans_eq h_eq.symm, le_rfl⟩).mono_left
        (nhdsWithin_mono u Ico_subset_Icc_self))
        (eventually_nhdsWithin_of_forall fun z hz ↦
          hM (γ z) (hIco_ball z ⟨hz.1, hz.2.trans_eq h_eq⟩))
    · exact hM (γ u) (hIco_ball u ⟨hu.1, hu_lt⟩)
  have hIcc_t₁_sub : Icc s t₁ ⊆ Ici t₀ := fun _ hz ↦ hs.trans hz.1
  have hmvt : ‖γ t₁ - γ s‖ ≤ M * ‖t₁ - s‖ :=
    (convex_Icc s t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u (hu : u ∈ Icc s t₁) ↦ (hγ u (hIcc_t₁_sub hu)).mono hIcc_t₁_sub)
      hIcc_bound ⟨le_rfl, hst₁⟩ ⟨hst₁, le_rfl⟩
  have hstep : dist (γ t₁) (γ s) ≤ r / 2 := by
    rw [dist_eq_norm]
    calc ‖γ t₁ - γ s‖ ≤ M * ‖t₁ - s‖ := hmvt
      _ = M * (t₁ - s) := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hst₁)]
      _ ≤ M * δ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht₁δ) hM_pos.le
      _ = r / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  linarith [dist_triangle (γ t₁) (γ s) p, Metric.mem_ball.mp hγs]

/-- **Forward gradient limit-set equilibrium theorem (inner product space, no completeness)**:
if `V : E → ℝ` has Fréchet derivative `innerSL ℝ (f x)` at every `x` for a continuous vector
field `f : E → E`, and `γ` solves `γ'(t) = f(γ(t))` on `[t₀, ∞)`, then every point
`p ∈ ODE.omegaLimitSet γ` satisfies `f p = 0`. No precompactness of `γ` is required. -/
theorem eq_zero_of_mem_omegaLimitSet_of_hasFDerivAt_innerSL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → ℝ} {f : E → E} {γ : ℝ → E} {t₀ : ℝ} {p : E}
    (hf : Continuous f) (hV : ∀ x : E, HasFDerivAt V (innerSL ℝ (f x)) x)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hp : p ∈ omegaLimitSet γ) : f p = 0 := by
  by_contra hne
  have hmono : MonotoneOn (V ∘ γ) (Ici t₀) := monotoneOn_comp_of_hasFDerivAt_innerSL hV hγ
  obtain ⟨u, hu_ge, hu_top, hu_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge t₀).mp hp
  have hVu_lim : Tendsto (fun k ↦ V (γ (u k))) atTop (𝓝 (V p)) :=
    ((hV p).continuousAt.tendsto).comp hu_lim
  have hV_le : ∀ t ≥ t₀, V (γ t) ≤ V p := fun t ht ↦ ge_of_tendsto hVu_lim
    ((hu_top.eventually (eventually_ge_atTop t)).mono fun k hk ↦ hmono ht (hu_ge k) hk)
  set c : ℝ := ‖f p‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((hf.continuousAt.norm.pow 2).eventually (Ioi_mem_nhds (half_lt_self hc_pos)))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 zero_lt_one
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  set M : ℝ := ‖f p‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (f p)]
  have hM_bound : ∀ y ∈ Metric.ball p r, ‖f y‖ ≤ M := fun y hy ↦ by
    have hd := hball₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hy)
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (f y) (f p)]
  have hc_bound : ∀ y ∈ Metric.ball p r, c / 2 ≤ ‖f y‖ ^ 2 := fun y hy ↦
    (hball₁ (Metric.ball_subset_ball (min_le_left r₁ r₂) hy)).le
  set δ : ℝ := r / (2 * M)
  have hδ : 0 < δ := div_pos hr (mul_pos zero_lt_two hM_pos)
  obtain ⟨k, hk_ball, hk_val⟩ := ((hu_lim.eventually (Metric.ball_mem_nhds p (half_pos hr))).and
    (hVu_lim.eventually (Ioi_mem_nhds (sub_lt_self (V p) (mul_pos (half_pos hc_pos) hδ))))).exists
  set s : ℝ := u k
  have hs_ge : t₀ ≤ s := hu_ge k
  have hcomp_Icc : ∀ t ∈ Icc s (s + δ),
      HasDerivWithinAt (V ∘ γ) (‖f (γ t)‖ ^ 2) (Icc s (s + δ)) t := fun t ht ↦ by
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using (hV (γ t)).comp_hasDerivWithinAt t
      ((hγ t (hs_ge.trans ht.1)).mono fun (z : ℝ) (hz : z ∈ Icc s (s + δ)) ↦ hs_ge.trans hz.1)
  have hinc := (convex_Icc s (s + δ)).mul_sub_le_image_sub_of_le_deriv
    (fun t ht ↦ (hcomp_Icc t ht).continuousWithinAt)
    (fun t ht ↦ ((hcomp_Icc t (interior_subset ht)).hasDerivAt
      (mem_of_superset (isOpen_interior.mem_nhds ht)
        interior_subset)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [((hcomp_Icc t (interior_subset ht)).hasDerivAt
        (mem_of_superset (isOpen_interior.mem_nhds ht) interior_subset)).deriv]
      exact hc_bound (γ t) (exit_time_stay_in_ball hf hγ hM_pos hM_bound hs_ge hk_ball
        (interior_subset ht)))
    s ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩
    (s + δ) ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩ (le_add_of_nonneg_right hδ.le)
  have hV_gt : V p < V (γ (s + δ)) := by
    simp only [Function.comp_apply, add_sub_cancel_left] at hinc; linarith
  exact absurd (hV_le (s + δ) (hs_ge.trans (le_add_of_nonneg_right hδ.le))) hV_gt.not_ge

/-- **Backward gradient limit-set equilibrium theorem (inner product space, no completeness)**:
if `V : E → ℝ` has Fréchet derivative `innerSL ℝ (f x)` at every `x` for a continuous vector
field `f : E → E`, and `γ` solves `γ'(t) = f(γ(t))` on `(-∞, t₀]`, then every point
`p ∈ ODE.alphaLimitSet γ` satisfies `f p = 0`. No precompactness of `γ` is required. -/
theorem eq_zero_of_mem_alphaLimitSet_of_hasFDerivAt_innerSL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → ℝ} {f : E → E} {γ : ℝ → E} {t₀ : ℝ} {p : E}
    (hf : Continuous f) (hV : ∀ x : E, HasFDerivAt V (innerSL ℝ (f x)) x)
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t)
    (hp : p ∈ alphaLimitSet γ) : f p = 0 := by
  have hV' : ∀ x : E, HasFDerivAt (fun y ↦ -V y) (innerSL ℝ (-f x)) x := fun x ↦
    ((hV x).neg).congr_fderiv ((innerSL ℝ).map_neg (f x)).symm
  rw [alphaLimitSet_def] at hp
  exact neg_eq_zero.mp (eq_zero_of_mem_omegaLimitSet_of_hasFDerivAt_innerSL
    (f := fun x ↦ -f x) hf.neg hV' (hasDerivWithinAt_neg_comp hγ) hp)

/-- **Forward gradient limit-set equilibrium theorem (`HasGradientAt` form)**:
every ω-limit point `p ∈ ODE.omegaLimitSet γ` of a continuous gradient vector field `f` along a
forward solution `γ` on `[t₀, ∞)` satisfies `f p = 0`, without precompactness. -/
theorem eq_zero_of_mem_omegaLimitSet_of_hasGradientAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : E → ℝ} {f : E → E} {γ : ℝ → E} {t₀ : ℝ} {p : E}
    (hf : Continuous f) (hV : ∀ x : E, HasGradientAt V (f x) x)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hp : p ∈ omegaLimitSet γ) : f p = 0 :=
  eq_zero_of_mem_omegaLimitSet_of_hasFDerivAt_innerSL hf
    (fun x ↦ (hV x).hasFDerivAt.congr_fderiv (by ext v; simp)) hγ hp

/-- **Backward gradient limit-set equilibrium theorem (`HasGradientAt` form)**:
every α-limit point `p ∈ ODE.alphaLimitSet γ` of a continuous gradient vector field `f` along a
backward solution `γ` on `(-∞, t₀]` satisfies `f p = 0`, without precompactness. -/
theorem eq_zero_of_mem_alphaLimitSet_of_hasGradientAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : E → ℝ} {f : E → E} {γ : ℝ → E} {t₀ : ℝ} {p : E}
    (hf : Continuous f) (hV : ∀ x : E, HasGradientAt V (f x) x)
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t)
    (hp : p ∈ alphaLimitSet γ) : f p = 0 :=
  eq_zero_of_mem_alphaLimitSet_of_hasFDerivAt_innerSL hf
    (fun x ↦ (hV x).hasFDerivAt.congr_fderiv (by ext v; simp)) hγ hp

private lemma hasGradientAt_euclidean_of_fderiv_sum
    {ι : Type*} [Fintype ι] {V : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hVd : Differentiable ℝ V) (hV : ∀ x v : ι → ℝ, fderiv ℝ V x v = ∑ i : ι, f x i * v i)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ V (EuclideanSpace.equiv ι ℝ y))
      ((EuclideanSpace.equiv ι ℝ).symm (f (EuclideanSpace.equiv ι ℝ x))) x := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hVd (e x)).hasFDerivAt.comp x e.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, hV]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]

/-- **Forward coordinate-space gradient limit-set equilibrium theorem**:
for `V : (ι → ℝ) → ℝ` everywhere differentiable and `f : (ι → ℝ) → (ι → ℝ)` continuous with
`fderiv ℝ V x v = ∑ i, f x i * v i`, every ω-limit point `p ∈ ODE.omegaLimitSet γ` of a forward
solution `γ` of `γ' = f(γ)` on `[t₀, ∞)` satisfies `f p = 0`. -/
theorem eq_zero_of_mem_omegaLimitSet_of_fderiv_sum
    {ι : Type*} [Fintype ι] {V : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {γ : ℝ → (ι → ℝ)} {t₀ : ℝ} {p : ι → ℝ}
    (hf : Continuous f) (hVd : Differentiable ℝ V)
    (hV : ∀ x v : ι → ℝ, fderiv ℝ V x v = ∑ i : ι, f x i * v i)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hp : p ∈ omegaLimitSet γ) : f p = 0 := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  have hcontE : Continuous (fun y : EuclideanSpace ℝ ι ↦ e.symm (f (e y))) :=
    e.symm.continuous.comp (hf.comp e.continuous)
  have hpE : e.symm p ∈ omegaLimitSet (fun s ↦ e.symm (γ s)) := by
    rw [mem_omegaLimitSet_iff] at hp ⊢
    exact hp.continuousAt_comp e.symm.continuousAt
  have hzero := eq_zero_of_mem_omegaLimitSet_of_hasGradientAt hcontE
    (hasGradientAt_euclidean_of_fderiv_sum hVd hV)
    (fun t ht ↦ by
      have hd := (e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp_hasDerivWithinAt
        t (hγ t ht)
      convert hd using 1
      · rfl
      · rw [e.apply_symm_apply]; rfl)
    hpE
  have hres := congrArg e hzero
  rw [e.apply_symm_apply, e.apply_symm_apply, map_zero] at hres
  exact hres

/-- **Backward coordinate-space gradient limit-set equilibrium theorem**:
for `V : (ι → ℝ) → ℝ` everywhere differentiable and `f : (ι → ℝ) → (ι → ℝ)` continuous with
`fderiv ℝ V x v = ∑ i, f x i * v i`, every α-limit point `p ∈ ODE.alphaLimitSet γ` of a backward
solution `γ` of `γ' = f(γ)` on `(-∞, t₀]` satisfies `f p = 0`. -/
theorem eq_zero_of_mem_alphaLimitSet_of_fderiv_sum
    {ι : Type*} [Fintype ι] {V : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {γ : ℝ → (ι → ℝ)} {t₀ : ℝ} {p : ι → ℝ}
    (hf : Continuous f) (hVd : Differentiable ℝ V)
    (hV : ∀ x v : ι → ℝ, fderiv ℝ V x v = ∑ i : ι, f x i * v i)
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t)
    (hp : p ∈ alphaLimitSet γ) : f p = 0 := by
  have hV' : ∀ x v : ι → ℝ, fderiv ℝ (fun y ↦ -V y) x v = ∑ i : ι, (-f x i) * v i := by
    intro x v
    have hneg : fderiv ℝ (fun y ↦ -V y) x = -(fderiv ℝ V x) := (hVd x).hasFDerivAt.neg.fderiv
    rw [hneg, neg_apply, hV x v, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [alphaLimitSet_def] at hp
  exact neg_eq_zero.mp (eq_zero_of_mem_omegaLimitSet_of_fderiv_sum
    (f := fun x ↦ -f x) hf.neg hVd.neg hV' (hasDerivWithinAt_neg_comp hγ) hp)

/-- Forward coordinate-space gradient limit-set equilibrium theorem expressed in terms of
coordinate partial derivatives `fderiv ℝ V x (Pi.single i 1) = f x i`. -/
theorem eq_zero_of_mem_omegaLimitSet_of_fderiv_single
    {ι : Type*} [Finite ι] [DecidableEq ι] {V : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {γ : ℝ → (ι → ℝ)} {t₀ : ℝ} {p : ι → ℝ}
    (hf : Continuous f) (hVd : Differentiable ℝ V)
    (hV : ∀ (x : ι → ℝ) (i : ι), fderiv ℝ V x (Pi.single i 1) = f x i)
    (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (f (γ t)) (Ici t₀) t)
    (hp : p ∈ omegaLimitSet γ) : f p = 0 :=
  let _ : Fintype ι := Fintype.ofFinite ι
  eq_zero_of_mem_omegaLimitSet_of_fderiv_sum hf hVd
    (ContDiff.fderiv_apply_eq_sum_of_fderiv_single_eq hV) hγ hp

/-- Backward coordinate-space gradient limit-set equilibrium theorem expressed in terms of
coordinate partial derivatives `fderiv ℝ V x (Pi.single i 1) = f x i`. -/
theorem eq_zero_of_mem_alphaLimitSet_of_fderiv_single
    {ι : Type*} [Finite ι] [DecidableEq ι] {V : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {γ : ℝ → (ι → ℝ)} {t₀ : ℝ} {p : ι → ℝ}
    (hf : Continuous f) (hVd : Differentiable ℝ V)
    (hV : ∀ (x : ι → ℝ) (i : ι), fderiv ℝ V x (Pi.single i 1) = f x i)
    (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (f (γ t)) (Iic t₀) t)
    (hp : p ∈ alphaLimitSet γ) : f p = 0 :=
  let _ : Fintype ι := Fintype.ofFinite ι
  eq_zero_of_mem_alphaLimitSet_of_fderiv_sum hf hVd
    (ContDiff.fderiv_apply_eq_sum_of_fderiv_single_eq hV) hγ hp

end GradientEquilibria

end ODE

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace ContDiff

private lemma hasFDerivAt_quartic_coord_zero (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 0 * z 1 ^ 2)
      ((2 * y 1 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (4 * y 0 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := y)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := y)
  convert (hp0.const_mul (2 : ℝ)).fun_mul (hp1.fun_mul hp1) using 1
  · funext z; simp only [ContinuousLinearMap.proj_apply]; ring
  · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_quartic_coord_one (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 0 ^ 2 * z 1)
      ((4 * y 0 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * y 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := y)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := y)
  convert ((hp0.fun_mul hp0).const_mul (2 : ℝ)).fun_mul hp1 using 1
  · funext z; simp only [ContinuousLinearMap.proj_apply]; ring
  · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Positive 2D witness for `ContDiff.radialPotential` and
`ContDiff.exists_contDiff_two_fderiv_eq_of_symm_fderiv`: the curl-free vector field
`α(x, y) = (2 x y², 2 x² y)` on `Fin 2 → ℝ` is $C^1$ with symmetric partial derivatives, and
`ContDiff.radialPotential α (x, y) = x² y²` is a $C^2$ potential recovering `α`. -/
theorem radialPotential_quartic_witness_fin2 :
    let α : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
      if i = 0 then 2 * x 0 * x 1 ^ 2 else 2 * x 0 ^ 2 * x 1
    ContDiff ℝ 1 α ∧
      (∀ (x : Fin 2 → ℝ) (i j : Fin 2),
        fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
          fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1)) ∧
      (∀ x : Fin 2 → ℝ, radialPotential α x = x 0 ^ 2 * x 1 ^ 2) ∧
      ContDiff ℝ 2 (radialPotential α) ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2), fderiv ℝ (radialPotential α) x (Pi.single i 1) = α x i) := by
  intro α
  have hα : ContDiff ℝ 1 α := by
    rw [contDiff_pi]; intro i; fin_cases i
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ 2 * x 0 * x 1 ^ 2)
      exact (contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff)).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).pow 2)
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ 2 * x 0 ^ 2 * x 1)
      exact (contDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).pow 2)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)
  have hsymm : ∀ (x : Fin 2 → ℝ) (i j : Fin 2),
      fderiv ℝ (fun y ↦ α y i) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ α y j) x (Pi.single i 1) := fun x i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · change fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0 * y 1 ^ 2) x (Pi.single 1 1) =
          fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0 ^ 2 * y 1) x (Pi.single 0 1)
      rw [(hasFDerivAt_quartic_coord_zero x).fderiv, (hasFDerivAt_quartic_coord_one x).fderiv]; simp
    · change fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0 ^ 2 * y 1) x (Pi.single 0 1) =
          fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0 * y 1 ^ 2) x (Pi.single 1 1)
      rw [(hasFDerivAt_quartic_coord_zero x).fderiv, (hasFDerivAt_quartic_coord_one x).fderiv]; simp
    · rfl
  have hpot : ∀ x : Fin 2 → ℝ, radialPotential α x = x 0 ^ 2 * x 1 ^ 2 := fun x ↦ by
    rw [radialPotential_def]
    have hint_eq : ∀ s : ℝ,
        (∑ i : Fin 2, x i * α (s • x) i) = 4 * s ^ 3 * (x 0 ^ 2 * x 1 ^ 2) := fun s ↦ by
      rw [Fin.sum_univ_two]
      change x 0 * (2 * (s * x 0) * (s * x 1) ^ 2) +
          x 1 * (2 * (s * x 0) ^ 2 * (s * x 1)) = 4 * s ^ 3 * (x 0 ^ 2 * x 1 ^ 2)
      ring
    simp_rw [hint_eq]
    have hderiv : ∀ s ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun u : ℝ ↦ u ^ 4 * (x 0 ^ 2 * x 1 ^ 2))
          (4 * s ^ 3 * (x 0 ^ 2 * x 1 ^ 2)) s := fun s _ ↦ by
      simpa using (hasDerivAt_pow 4 s).mul_const (x 0 ^ 2 * x 1 ^ 2)
    have hint : IntervalIntegrable (fun s : ℝ ↦ 4 * s ^ 3 * (x 0 ^ 2 * x 1 ^ 2)) volume 0 1 :=
      ((continuous_const.mul (continuous_pow 3)).mul continuous_const).intervalIntegrable 0 1
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  exact ⟨hα, hsymm, hpot, contDiff_two_radialPotential hα hsymm,
    fderiv_radialPotential_single hα hsymm⟩

/-- Sharpness witness for `ContDiff.exists_contDiff_two_fderiv_eq_of_symm_fderiv`: the planar
rotation field `α(x, y) = (-y, x)` on `Fin 2 → ℝ` is $C^1$, fails partial-derivative symmetry at
the origin, and admits no $C^2$ scalar potential. -/
theorem not_exists_potential_planar_rotation_fin2 :
    let α : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then -x 1 else x 0
    ContDiff ℝ 1 α ∧
      fderiv ℝ (fun y ↦ α y 0) 0 (Pi.single 1 1) ≠
        fderiv ℝ (fun y ↦ α y 1) 0 (Pi.single 0 1) ∧
      ¬ ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 g ∧
        ∀ (x : Fin 2 → ℝ) (i : Fin 2), fderiv ℝ g x (Pi.single i 1) = α x i := by
  intro α
  have hα : ContDiff ℝ 1 α := by
    rw [contDiff_pi]; intro i; fin_cases i
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ -x 1)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.neg
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hne : fderiv ℝ (fun y ↦ α y 0) 0 (Pi.single 1 1) ≠
      fderiv ℝ (fun y ↦ α y 1) 0 (Pi.single 0 1) := by
    have h0 := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := 0) |>.neg
    have h1 := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := 0)
    change fderiv ℝ (-⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) 0
        (Pi.single 1 1) ≠
      fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) 0
        (Pi.single 0 1)
    rw [h0.fderiv, h1.fderiv]
    simp only [neg_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, ↓reduceIte]
    norm_num
  refine ⟨hα, hne, fun ⟨g, hg, hfg⟩ ↦
    hne ((symm_fderiv_of_contDiff_two_fderiv_eq hg hfg).2 0 0 1)⟩

end ContDiff

namespace ODE

/-- Positive witness for `ODE.eq_zero_of_mem_omegaLimitSet_of_hasGradientAt`: for `V(x) = -x² / 2`
and `f(x) = -x` on `ℝ`, the gradient trajectory `γ(t) = Real.exp (-t)` has `0 ∈ ODE.omegaLimitSet γ`
and `f 0 = 0`. -/
theorem gradientLimitSet_exp_neg_witness :
    let V : ℝ → ℝ := fun x ↦ -(x ^ 2) / 2
    let f : ℝ → ℝ := fun x ↦ -x
    let γ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (∀ x : ℝ, HasGradientAt V (f x) x) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (f (γ t)) (Ici 0) t) ∧
      (0 : ℝ) ∈ omegaLimitSet γ ∧ f 0 = 0 := by
  intro V f γ
  have hV : ∀ x : ℝ, HasGradientAt V (f x) x := fun x ↦
    (by convert (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ) using 1; ring :
      HasDerivAt V (f x) x).hasGradientAt'
  have hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (f (γ t)) (Ici 0) t := fun t _ ↦
    (by simpa [γ, f] using (hasDerivAt_id t).neg.exp : HasDerivAt γ (f (γ t)) t).hasDerivWithinAt
  have hmem : (0 : ℝ) ∈ omegaLimitSet γ := by
    rw [omegaLimitSet_exp_neg_eq_singleton]; exact mem_singleton 0
  exact ⟨hV, hγ, hmem, eq_zero_of_mem_omegaLimitSet_of_hasGradientAt continuous_neg hV hγ hmem⟩

/-- Positive witness for `ODE.eq_zero_of_mem_alphaLimitSet_of_hasGradientAt`: for `V(x) = x² / 2`
and `f(x) = x` on `ℝ`, the backward-convergent trajectory `γ(t) = Real.exp t` has
`0 ∈ ODE.alphaLimitSet γ` and `f 0 = 0`. -/
theorem gradientLimitSet_exp_alpha_witness :
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let f : ℝ → ℝ := fun x ↦ x
    let γ : ℝ → ℝ := fun t ↦ Real.exp t
    (∀ x : ℝ, HasGradientAt V (f x) x) ∧
      (∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt γ (f (γ t)) (Iic 0) t) ∧
      (0 : ℝ) ∈ alphaLimitSet γ ∧ f 0 = 0 := by
  intro V f γ
  have hV : ∀ x : ℝ, HasGradientAt V (f x) x := fun x ↦
    (by convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring :
      HasDerivAt V (f x) x).hasGradientAt'
  have hγ : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt γ (f (γ t)) (Iic 0) t := fun t _ ↦ by
    simpa [γ, f] using (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hmem : (0 : ℝ) ∈ alphaLimitSet γ := by
    rw [alphaLimitSet_def, omegaLimitSet_exp_neg_eq_singleton]; exact mem_singleton 0
  exact ⟨hV, hγ, hmem, eq_zero_of_mem_alphaLimitSet_of_hasGradientAt continuous_id hV hγ hmem⟩

/-- Sharpness witness for `ODE.eq_zero_of_mem_omegaLimitSet_of_hasGradientAt`: the planar
rotation `f(x, y) = (-y, x)` on `EuclideanSpace ℝ (Fin 2)` has the circular trajectory
`γ(t) = (cos t, sin t)` with `(1, 0) ∈ ODE.omegaLimitSet γ` yet `f(1, 0) ≠ 0`, showing `f` cannot
be a gradient vector field. -/
theorem not_gradient_planar_rotation_witness :
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ e.symm (fun i ↦ if i = 0 then -x 1 else x 0)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ e.symm (fun i ↦ if i = 0 then Real.cos t else Real.sin t)
    let p : EuclideanSpace ℝ (Fin 2) := e.symm (fun i ↦ if i = 0 then 1 else 0)
    Continuous f ∧
      (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) ∧
      p ∈ omegaLimitSet γ ∧
      f p ≠ 0 ∧
      ¬ ∃ V : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ x, HasGradientAt V (f x) x := by
  intro e f γ p
  have hf_cont : Continuous f := e.symm.continuous.comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact ((continuous_apply 1).comp e.continuous).neg
    · exact (continuous_apply 0).comp e.continuous)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t := fun t ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then Real.cos s else Real.sin s)
        (fun i : Fin 2 ↦ if i = 0 then -Real.sin t else Real.cos t) t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa using Real.hasDerivAt_cos t
      · simpa using Real.hasDerivAt_sin t
    have hcomp := (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt
      t hpi
    convert hcomp using 1
    · rfl
    · apply e.injective; ext i; fin_cases i <;> simp [e, f, γ]
  have hp_mem : p ∈ omegaLimitSet γ := by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi),
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity), ?_⟩
    have hseq : (fun k : ℕ ↦ γ ((k : ℝ) * (2 * Real.pi))) = fun _ ↦ p := by
      funext k; apply e.injective; ext i; fin_cases i
      · simp [e, γ, p, Real.cos_nat_mul_two_pi]
      · simp only [e, γ, p, ContinuousLinearEquiv.apply_symm_apply]
        rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * k)
    simp [Function.comp_def, hseq]
  have hfp_ne : f p ≠ 0 := fun hzero ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ e v 1) hzero
    simp [e, f, p] at h1
  refine ⟨hf_cont, hγ_deriv, hp_mem, hfp_ne, fun ⟨V, hV⟩ ↦ hfp_ne ?_⟩
  exact eq_zero_of_mem_omegaLimitSet_of_hasGradientAt (t₀ := (0 : ℝ)) hf_cont hV
    (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) hp_mem

end ODE

end Witnesses
