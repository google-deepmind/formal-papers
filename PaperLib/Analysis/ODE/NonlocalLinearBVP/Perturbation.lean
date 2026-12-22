/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.NonlocalLinearBVP.Green

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rank-One Nonlocal Perturbation Formula

This module proves the Sherman–Morrison-type rank-one perturbation theorem for nonlocal linear
two-point boundary value problems on `[a, b]` (`2 ≤ n`) and records the non-existence of a
homogeneous Green's function for the resonant periodic problem `u'' = 0` on `[0, 1]`.

## Main definitions

* `ODE.nonlocalGreenFunction`: the perturbed nonlocal Green's function
  `G_δ(t, s) = G(t, s) + (∑ i, δ_i ω_i(t)) / (1 - ∑ j, δ_j C(ω_j)) * C(G(·, s))` for `s ∈ [a, b]`
  (and `0` outside `[a, b]`).

## Main results

* `ODE.nonlocalGreenFunction_def`, `ODE.nonlocalGreenFunction_apply`: definitional unfolding and
  evaluation on `s ∈ [a, b]`.
* `ODE.existsUnique_isNonlocalTwoPointBVPSol`: when `2 ≤ n`, `G` is a homogeneous Green's function
  for `(T_n[M], B)` on `[a, b]`, `ω i` solves the `i`-th unit-boundary problem, and
  `1 - ∑ j, δ j * C(ω j) ≠ 0`, the integral `u(t) = ∫ s in a..b, G_δ(t, s) σ(s) ds` is the unique
  `Cⁿ([a, b])` solution of `T_n[M] u = σ`, `B_i(u) = δ_i C(u)` on `[a, b]`.
* `ODE.not_exists_homGreen_periodic_zero`: non-existence of a homogeneous Green's function for the
  resonant periodic problem `u'' = 0`, `u(0) = u(1)`, `u'(0) = u'(1)` on `[0, 1]`.

## References

* J. R. L. Webb and G. Infante, *Positive solutions of nonlocal boundary value problems: a unified
  approach*, J. London Math. Soc. (2) **74** (2006), no. 3, 673–693,
  `doi:10.1112/s0024610706023179`.
* J. R. L. Webb and G. Infante, *Positive solutions of nonlocal boundary value problems involving
  integral conditions*, NoDEA Nonlinear Differential Equations Appl. **15** (2008), no. 1–2,
  45–67, `doi:10.1007/s00030-007-4067-7`.
* S. Clark and J. Henderson, *Uniqueness implies existence and uniqueness criterion for nonlocal
  boundary value problems for third order differential equations*, Proc. Amer. Math. Soc. **134**
  (2006), no. 11, 3363–3372, `doi:10.1090/s0002-9939-06-08368-7`.
* R. P. Agarwal, *Boundary Value Problems from Higher Order Differential Equations*, World
  Scientific, 1986, ISBN 978-9971-50-108-2, `doi:10.1142/0266`.
* U. M. Ascher, R. M. M. Mattheij, and R. D. Russell, *Numerical Solution of Boundary Value
  Problems for Ordinary Differential Equations*, SIAM, 1995, ISBN 978-0-89871-354-1,
  `doi:10.1137/1.9781611971231`.
* Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi, *Constant sign Green's function of a
  second order perturbed periodic problem*, arXiv:2201.09843 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace ODE

/-! ### 1. Rank-One Nonlocal Perturbation Formula -/

section NonlocalPerturbation

private noncomputable def clampFunOn {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc a b hab t)

private lemma continuous_clampFunOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : Continuous (clampFunOn hab f) :=
  hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun _ ↦ (Set.projIcc a b hab _).property

private lemma clampFunOn_eq_of_mem {a b t : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (ht : t ∈ Icc a b) :
    clampFunOn hab f t = f t := by
  simp [clampFunOn, Set.projIcc_of_mem hab ht]

private lemma continuous_greenSliceOn {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ}
    (hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    Continuous (fun s : ℝ ↦
      restrictIccContinuous (fun τ ↦ G τ (Set.projIcc a b hab s))
        (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦
          ⟨hτ, (Set.projIcc a b hab s).property⟩)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hp : Continuous (fun p : ℝ × Icc a b ↦ ((p.2 : ℝ), (Set.projIcc a b hab p.1 : ℝ))) :=
    continuous_snd.subtypeVal.prodMk (continuous_projIcc.comp continuous_fst).subtypeVal
  exact hGc.comp_continuous hp fun p ↦ ⟨p.2.property, (Set.projIcc a b hab p.1).property⟩

private lemma map_greenIntegral_eq_integral_map {a b : ℝ} (hab : a < b) {G : ℝ → ℝ → ℝ}
    (hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    (hu₀ : ContinuousOn (fun t ↦ ∫ s in a..b, G t s * σ s) (Icc a b))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) :
    C (restrictIccContinuous (fun t ↦ ∫ s in a..b, G t s * σ s) hu₀) =
      ∫ s in a..b, σ s * C (restrictIccContinuous (fun τ ↦ G τ (Set.projIcc a b hab.le s))
        (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦
          ⟨hτ, (Set.projIcc a b hab.le s).property⟩)) := by
  let gSlice : ℝ → C(Icc a b, ℝ) := fun s ↦
    restrictIccContinuous (fun τ ↦ G τ (Set.projIcc a b hab.le s))
      (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦
        ⟨hτ, (Set.projIcc a b hab.le s).property⟩)
  let F : ℝ → C(Icc a b, ℝ) := fun s ↦ clampFunOn hab.le σ s • gSlice s
  have hF_int : IntervalIntegrable F volume a b :=
    ((continuous_clampFunOn hab.le hσ).smul (continuous_greenSliceOn hab.le hGc)).intervalIntegrable
      a b
  have hF_eval : ∫ s in a..b, F s =
      restrictIccContinuous (fun t ↦ ∫ s in a..b, G t s * σ s) hu₀ := by
    ext ⟨τ, hτ⟩
    let ev : C(Icc a b, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (⟨τ, hτ⟩ : Icc a b)
    change ev (∫ s in a..b, F s) = ∫ s in a..b, G τ s * σ s
    rw [(ev.intervalIntegral_comp_comm hF_int).symm]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab.le] at hs
    simp [ev, F, gSlice, clampFunOn_eq_of_mem hab.le σ hs, Set.projIcc_of_mem hab.le hs, mul_comm]
  rw [← hF_eval, ← C.intervalIntegral_comp_comm hF_int]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hab.le] at hs
  simp [F, gSlice, clampFunOn_eq_of_mem hab.le σ hs, map_smul, smul_eq_mul]

private lemma isInhomTwoPointBVPSol_add_smul_unitBC {a b : ℝ} (hab : a < b) {n : ℕ}
    {coeff : Fin n → ℝ → ℝ} {M : ℝ} {α β : Fin n → Fin n → ℝ} {σ u₀ : ℝ → ℝ}
    (hu₀ : IsInhomTwoPointBVPSol a b n coeff M α β σ 0 u₀)
    {ω : Fin n → ℝ → ℝ}
    (hω : ∀ i : Fin n, IsInhomTwoPointBVPSol a b n coeff M α β 0 (fun j ↦ if j = i then 1 else 0)
      (ω i))
    (δ : Fin n → ℝ) (c : ℝ) :
    IsInhomTwoPointBVPSol a b n coeff M α β σ (fun i ↦ c * δ i)
      (u₀ + c • fun t ↦ ∑ i : Fin n, δ i * ω i t) := by
  let w : ℝ → ℝ := fun t ↦ ∑ i : Fin n, δ i * ω i t
  have hw_eq : w = ∑ i : Fin n, fun y ↦ δ i • ω i y := by
    ext x
    simp [w, Finset.sum_apply, smul_eq_mul]
  have hw_cd : ContDiffOn ℝ n w (Icc a b) :=
    ContDiffOn.sum fun i _ ↦ (hω i).1.const_smul (δ i)
  have hcw : ContDiffOn ℝ n (c • w) (Icc a b) := hw_cd.const_smul c
  have hw_ode : ∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M w t = 0 := fun t ht ↦ by
    rw [hw_eq, monicNthOrderOpOn_sum Finset.univ hab n coeff M
      (fun i _ ↦ (hω i).1.const_smul (δ i)) ht]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change monicNthOrderOpOn a b n coeff M (δ j • ω j) t = 0
    rw [monicNthOrderOpOn_smul, (hω j).2.1 t ht, Pi.zero_apply, mul_zero]
  have hw_bc : ∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) w = δ i := fun i ↦ by
    rw [hw_eq, twoPointBoundaryFunctional_sum Finset.univ hab n (α i) (β i)
      (fun j _ ↦ (hω j).1.const_smul (δ j)), Finset.sum_eq_single i]
    · change twoPointBoundaryFunctional a b n (α i) (β i) (δ i • ω i) = δ i
      rw [twoPointBoundaryFunctional_smul, (hω i).2.2 i]
      simp
    · intro j _ hji
      change twoPointBoundaryFunctional a b n (α i) (β i) (δ j • ω j) = 0
      rw [twoPointBoundaryFunctional_smul, (hω j).2.2 i]
      simp [hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  refine ⟨hu₀.1.add hcw, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [monicNthOrderOpOn_add hab n coeff M hu₀.1 hcw ht, monicNthOrderOpOn_smul,
      hu₀.2.1 t ht, hw_ode t ht, mul_zero, add_zero]
  · rw [twoPointBoundaryFunctional_add hab n (α i) (β i) hu₀.1 hcw,
      twoPointBoundaryFunctional_smul, hu₀.2.2 i, hw_bc i, Pi.zero_apply, zero_add]

private lemma map_restrictIccContinuous_of_eqOn_add_smul_sum {a b : ℝ} {n : ℕ}
    {v u₀ : ℝ → ℝ} (hv : ContinuousOn v (Icc a b)) (hu₀ : ContinuousOn u₀ (Icc a b))
    {ω : Fin n → ℝ → ℝ} (hωc : ∀ i : Fin n, ContinuousOn (ω i) (Icc a b))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ) (c : ℝ)
    (heq : EqOn v (u₀ + c • fun t ↦ ∑ i : Fin n, δ i * ω i t) (Icc a b)) :
    C (restrictIccContinuous v hv) =
      C (restrictIccContinuous u₀ hu₀) +
        c * ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hωc j)) := by
  have hEq_cm : restrictIccContinuous v hv =
      restrictIccContinuous u₀ hu₀ +
        ∑ i : Fin n, (c * δ i) • restrictIccContinuous (ω i) (hωc i) := by
    ext ⟨t, ht⟩
    simp only [restrictIccContinuous_apply, add_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [heq ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine congrArg (u₀ t + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hEq_cm, map_add, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The **perturbed nonlocal Green's function** associated with a jointly continuous homogeneous
Green's function `G`, unit-boundary solutions `ω i`, continuous linear functional `C`, and
perturbation parameters `δ i`:
`G_δ(t, s) = G(t, s) + (∑ i, δ_i ω_i(t)) / (1 - ∑ j, δ_j C(ω_j)) * C(G(·, s))` for `s ∈ [a, b]`,
and `0` outside `[a, b]`. -/
@[expose] noncomputable def nonlocalGreenFunction (a b : ℝ) (n : ℕ) (G : ℝ → ℝ → ℝ)
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (ω : Fin n → ℝ → ℝ) (hω : ∀ i : Fin n, ContinuousOn (ω i) (Icc a b))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ) (t s : ℝ) : ℝ :=
  if hs : s ∈ Icc a b then
    G t s + (∑ i : Fin n, δ i * ω i t) /
      (1 - ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hω j))) *
      C (restrictIccContinuous (fun τ ↦ G τ s)
        (hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hs⟩))
  else 0

/-- Unfolded definition of `ODE.nonlocalGreenFunction`. -/
theorem nonlocalGreenFunction_def (a b : ℝ) (n : ℕ) (G : ℝ → ℝ → ℝ)
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (ω : Fin n → ℝ → ℝ) (hω : ∀ i : Fin n, ContinuousOn (ω i) (Icc a b))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ) (t s : ℝ) :
    nonlocalGreenFunction a b n G hG ω hω C δ t s =
      if hs : s ∈ Icc a b then
        G t s + (∑ i : Fin n, δ i * ω i t) /
          (1 - ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hω j))) *
          C (restrictIccContinuous (fun τ ↦ G τ s)
            (hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hs⟩))
      else 0 := rfl

/-- Evaluation of `ODE.nonlocalGreenFunction` for `s ∈ Set.Icc a b`. -/
@[simp, grind =]
theorem nonlocalGreenFunction_apply {a b : ℝ} (n : ℕ) (G : ℝ → ℝ → ℝ)
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (ω : Fin n → ℝ → ℝ) (hω : ∀ i : Fin n, ContinuousOn (ω i) (Icc a b))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ) (t : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    nonlocalGreenFunction a b n G hG ω hω C δ t s =
      G t s + (∑ i : Fin n, δ i * ω i t) /
        (1 - ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hω j))) *
        C (restrictIccContinuous (fun τ ↦ G τ s)
          (hG.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hs⟩)) := by
  rw [nonlocalGreenFunction_def]
  split_ifs
  rfl

/-- **Rank-one nonlocal Green's function perturbation theorem**: when `2 ≤ n`, `G` is a
homogeneous Green's function for `(T_n[M], B)` on `[a, b]`, `ω i` solves the `i`-th unit-boundary
problem, and `1 - ∑ j, δ j * C (ω j) ≠ 0`, then for every `σ` continuous on `[a, b]`,
`u(t) = ∫ s in a..b, nonlocalGreenFunction a b n G ... t s * σ s` is the unique `Cⁿ([a, b])`
solution of `T_n[M] u = σ`, `B_i(u) = δ_i C(u)` on `[a, b]`. -/
theorem existsUnique_isNonlocalTwoPointBVPSol {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) {G : ℝ → ℝ → ℝ}
    (hG : IsHomGreenFunctionOn a b n coeff M α β G)
    {ω : Fin n → ℝ → ℝ}
    (hω : ∀ i : Fin n, IsInhomTwoPointBVPSol a b n coeff M α β 0 (fun j ↦ if j = i then 1 else 0)
      (ω i))
    (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ)
    (hden : 1 - ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hω j).1.continuousOn) ≠ 0)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b)) :
    let hGc := continuousOn_uncurry_of_isHomGreenFunctionOn hab hn hcoeff hG
    let hωc := fun i ↦ (hω i).1.continuousOn
    let u : ℝ → ℝ := fun t ↦
      ∫ s in a..b, nonlocalGreenFunction a b n G hGc ω hωc C δ t s * σ s
    IsNonlocalTwoPointBVPSol a b n coeff M α β C δ σ u ∧
    ∀ v : ℝ → ℝ, IsNonlocalTwoPointBVPSol a b n coeff M α β C δ σ v → EqOn v u (Icc a b) := by
  have hGc := continuousOn_uncurry_of_isHomGreenFunctionOn hab hn hcoeff hG
  have hωc : ∀ i, ContinuousOn (ω i) (Icc a b) := fun i ↦ (hω i).1.continuousOn
  let Gδ := nonlocalGreenFunction a b n G hGc ω hωc C δ
  let u₀ : ℝ → ℝ := fun t ↦ ∫ s in a..b, G t s * σ s
  have hu₀_sol : IsInhomTwoPointBVPSol a b n coeff M α β σ 0 u₀ := (hG.2.2 σ hσ).1
  -- Step 1: commute `C` with the homogeneous Green integral and split `u` on `[a, b]`.
  have hCu₀ := map_greenIntegral_eq_integral_map hab hGc hσ hu₀_sol.1.continuousOn C
  let den : ℝ := 1 - ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hωc j))
  let κ : ℝ := C (restrictIccContinuous u₀ hu₀_sol.1.continuousOn) / den
  let w : ℝ → ℝ := fun t ↦ ∑ i : Fin n, δ i * ω i t
  let u : ℝ → ℝ := fun t ↦ ∫ s in a..b, Gδ t s * σ s
  have hu_eq : EqOn u (u₀ + κ • w) (Icc a b) := by
    intro t ht
    let kFn : ℝ → ℝ := fun s ↦
      σ s * C (restrictIccContinuous (fun τ ↦ G τ (Set.projIcc a b hab.le s))
        (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦
          ⟨hτ, (Set.projIcc a b hab.le s).property⟩))
    have hk_int : IntervalIntegrable kFn volume a b :=
      (hσ.mul (C.continuous.comp (continuous_greenSliceOn hab.le hGc)).continuousOn)
        |>.intervalIntegrable_of_Icc hab.le
    have hG_int : IntervalIntegrable (fun s ↦ G t s * σ s) volume a b :=
      ((hGc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩).mul hσ)
        |>.intervalIntegrable_of_Icc hab.le
    have hcongr : (∫ s in a..b, Gδ t s * σ s) =
        ∫ s in a..b, (G t s * σ s + (w t / den) * kFn s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hab.le] at hs
      have hproj : (Set.projIcc a b hab.le s : ℝ) = s := by
        simpa using congrArg Subtype.val (Set.projIcc_of_mem hab.le hs)
      dsimp only [Gδ, kFn, w, den]
      rw [nonlocalGreenFunction_apply n G hGc ω hωc C δ t hs]
      have hCeq : C (restrictIccContinuous (fun τ ↦ G τ s)
            (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hs⟩)) =
          C (restrictIccContinuous (fun τ ↦ G τ (Set.projIcc a b hab.le s))
            (hGc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦
              ⟨hτ, (Set.projIcc a b hab.le s).property⟩)) := by
        congr 1; ext ⟨τ, _⟩
        exact congrArg (G τ) hproj.symm
      rw [hCeq]
      ring
    change (∫ s in a..b, Gδ t s * σ s) = u₀ t + κ * w t
    rw [hcongr, intervalIntegral.integral_add hG_int (hk_int.const_mul _),
      intervalIntegral.integral_const_mul, ← hCu₀]
    dsimp only [u₀, κ]
    ring
  -- Step 2: transfer the inhomogeneous BVP solution from `u₀ + κ • w` to `u` and check `C(u) = κ`.
  have hmix_sol := isInhomTwoPointBVPSol_add_smul_unitBC hab hu₀_sol hω δ κ
  have hu_sol : IsInhomTwoPointBVPSol a b n coeff M α β σ (fun i ↦ κ * δ i) u := by
    refine ⟨hmix_sol.1.congr hu_eq, fun t ht ↦ ?_, fun i ↦ ?_⟩
    · rw [monicNthOrderOpOn_congr n coeff M hu_eq ht]
      exact hmix_sol.2.1 t ht
    · rw [twoPointBoundaryFunctional_congr hab.le n (α i) (β i) hu_eq]
      exact hmix_sol.2.2 i
  have hCu : C (restrictIccContinuous u hu_sol.1.continuousOn) = κ := by
    rw [map_restrictIccContinuous_of_eqOn_add_smul_sum hu_sol.1.continuousOn
      hu₀_sol.1.continuousOn hωc C δ κ hu_eq]
    have hmul : C (restrictIccContinuous u₀ hu₀_sol.1.continuousOn) / den * den =
        C (restrictIccContinuous u₀ hu₀_sol.1.continuousOn) := div_mul_cancel₀ _ hden
    dsimp only [κ, den] at hmul ⊢
    linarith
  -- Step 3: prove uniqueness by writing any nonlocal solution `v` as `u₀ + C(v) • w` on `[a, b]`.
  refine ⟨⟨hu_sol.1, hu_sol.2.1, fun i ↦ ?_⟩, fun v ⟨hv_cd, hv_ode, hv_bc⟩ ↦ ?_⟩
  · rw [hu_sol.2.2 i, hCu, mul_comm]
  · let c : ℝ := C (restrictIccContinuous v hv_cd.continuousOn)
    have hv_inhom : IsInhomTwoPointBVPSol a b n coeff M α β σ (fun i ↦ c * δ i) v :=
      ⟨hv_cd, hv_ode, fun i ↦ by rw [hv_bc i, mul_comm]⟩
    have hc_sol := isInhomTwoPointBVPSol_add_smul_unitBC hab hu₀_sol hω δ c
    have hdiff := isHomTwoPointBVPSol_sub hab n coeff M α β hv_inhom hc_sol
    have hhom_u := (exists_isHomGreenFunctionOn_iff_hom_unique hab (by omega) hcoeff M α β).mp
      ⟨G, hG⟩ _ hdiff
    have hv_eq : EqOn v (u₀ + c • w) (Icc a b) := fun t ht ↦ sub_eq_zero.mp (hhom_u ht)
    have hCv : c = C (restrictIccContinuous u₀ hu₀_sol.1.continuousOn) +
        c * ∑ j : Fin n, δ j * C (restrictIccContinuous (ω j) (hωc j)) :=
      map_restrictIccContinuous_of_eqOn_add_smul_sum hv_cd.continuousOn hu₀_sol.1.continuousOn
        hωc C δ c hv_eq
    have hc_eq : c = κ := by
      have hmul : c * den = C (restrictIccContinuous u₀ hu₀_sol.1.continuousOn) := by
        dsimp only [den]; linarith
      dsimp only [κ]
      exact eq_div_of_mul_eq hden hmul
    intro t ht
    rw [hv_eq ht, hc_eq]
    exact (hu_eq ht).symm

end NonlocalPerturbation

/-! ### 2. Resonant Periodic Boundary Value Problem -/

section PeriodicResonance

/-- Resonant periodic boundary value problem at `M = 0`: no homogeneous Green's function exists
for `u'' = 0` on `[0, 1]` with `u(0) - u(1) = 0`, `u'(0) - u'(1) = 0`. -/
theorem not_exists_homGreen_periodic_zero :
    ¬ ∃ G : ℝ → ℝ → ℝ,
      IsHomGreenFunctionOn 0 1 2 0 0
        (fun i j : Fin 2 ↦ if i = j then 1 else 0)
        (fun i j : Fin 2 ↦ if i = j then -1 else 0) G := by
  let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then -1 else 0
  intro hex
  have huniq := (exists_isHomGreenFunctionOn_iff_hom_unique zero_lt_one (by decide)
    (fun _ ↦ continuousOn_const) 0 α β).mp hex
  have hsol : IsHomTwoPointBVPSol 0 1 2 0 0 α β (fun _ ↦ 1) := by
    refine ⟨contDiffOn_const, fun t _ ↦ ?_, fun i ↦ ?_⟩
    · simp [monicNthOrderOpOn_apply, iteratedDerivWithin_const]
    · fin_cases i <;>
        simp [twoPointBoundaryFunctional_apply, Fin.sum_univ_two, iteratedDerivWithin_const, α, β]
  have h0 := huniq (fun _ ↦ 1) hsol ⟨le_rfl, zero_le_one⟩
  norm_num at h0

end PeriodicResonance

end ODE
