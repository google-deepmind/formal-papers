/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.InverseHillRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Global Forward–Inverse Hill Reconstruction and Regularity Witnesses

This module proves parity preservation and global forward–inverse reconstruction between `C³` odd
off-diagonal trajectories `θ` (with `θ'(0) = 2` and `θ'(τ) = ±2` at all zeros) and continuous
even potentials `β = ODE.regularizedInverseHillPotential θ`, together with concrete positive and
sharpness witnesses separating `C³` continuity from `C⁴` differentiability across zeros.

## Main declarations

* `ODE.regularizedInverseHillPotential_neg_of_odd`: odd trajectories `θ(-τ) = -θ(τ)` induce
  even regularized inverse Hill potentials `β(-τ) = β(τ)`.
* `ODE.symmetricHillPropagator_eq_of_regularizedInverseHillPotential`: global forward–inverse
  reconstruction from `C³` odd trajectories `θ` to `ODE.symmetricHillPropagator β`.
* `ODE.eq_regularizedInverseHillPotential_of_symmetricHillPropagator`: global recovery of `C¹`
  even potentials `β` from `ODE.symmetricHillPropagator β` across all `τ : ℝ`, including zeros.
* Concrete witnesses: `ODE.regularizedInverseHillPotential_sin_two_mul`,
  `ODE.regularizedInverseHillPotential_sin_two_mul_zeros`, `ODE.inverseHillPolyWitnessA`,
  `ODE.inverseHillPolyWitnessB`, `ODE.exists_smooth_even_inverseHillPotential_sqrt_two`,
  `ODE.exists_smooth_even_inverseHillPotential_one`, `ODE.inverseHillC3SharpWitness`,
  `ODE.inverseHillC3SharpGlobalWitness`, and
  `ODE.exists_c3_continuous_not_differentiableAt_zero_inverseHillPotential`.

## References

* Bogdan Mielnik, Jesús Fuentes, *Conceptual Problems in Quantum Squeezing*, arXiv:2406.06529
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter TauCeti
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

/-! ### Global Forward–Inverse Reconstruction -/

section GlobalReconstruction

private theorem hasDerivAt_entry {U : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U' : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ}
    (hU : HasDerivAt U U' τ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ U s i j) (U' i j) τ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm A i j
  exact L.hasFDerivAt.comp_hasDerivAt τ hU

private theorem contDiffAt_deriv_of_succ {m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ (m + 1) f x₀) : ContDiffAt ℝ m (deriv f) x₀ := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from by ext x; simp]
  exact (hf.fderiv_right (le_refl _)).clm_apply contDiffAt_const

private theorem contDiffAt_iteratedDeriv (n : ℕ) {k m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkm : k + m ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k f) x₀ := by
  induction k generalizing m with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.of_le (by exact_mod_cast Nat.le_trans (Nat.le_add_left m 0) hkm)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffAt_deriv_of_succ (ih (m := m + 1) (by omega))

private theorem hasDerivAt_iteratedDeriv_of_lt (n : ℕ) {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkn : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x₀) x₀ := by
  rw [iteratedDeriv_succ]
  exact (contDiffAt_iteratedDeriv n hf (m := 1) (by omega)).differentiableAt_one.hasDerivAt

private theorem tendsto_div_sub_of_hasDerivAt {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ τ₀) :
    Tendsto (fun t ↦ (θ t - θ τ₀) / (t - τ₀)) (𝓝[≠] τ₀) (𝓝 (deriv θ τ₀)) :=
  (hasDerivAt_iff_tendsto_slope.1 hθ.hasDerivAt).congr fun _ ↦ by rw [slope_def_field]

private theorem eventually_ne_zero_nhdsWithin_of_eq_zero {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ τ₀) (h0 : θ τ₀ = 0) (hd : deriv θ τ₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0 := by
  have htend := tendsto_div_sub_of_hasDerivAt hθ
  simp only [h0, sub_zero] at htend
  filter_upwards [htend.eventually_ne hd, self_mem_nhdsWithin] with t hdiv _ hθt
  rw [hθt, zero_div] at hdiv; exact hdiv rfl

private theorem hasDerivAt_matrix_of_entries {f₀₀ f₀₁ f₁₀ f₁₁ : ℝ → ℝ}
    {d₀₀ d₀₁ d₁₀ d₁₁ τ : ℝ} (h₀₀ : HasDerivAt f₀₀ d₀₀ τ) (h₀₁ : HasDerivAt f₀₁ d₀₁ τ)
    (h₁₀ : HasDerivAt f₁₀ d₁₀ τ) (h₁₁ : HasDerivAt f₁₁ d₁₁ τ) :
    HasDerivAt
      (fun s ↦ Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then f₀₀ s else f₀₁ s) else (if j = 0 then f₁₀ s else f₁₁ s))
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then d₀₀ else d₀₁) else (if j = 0 then d₁₀ else d₁₁)) τ := by
  let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
    Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : ℝ) else 0
  have hsum := (((h₀₀.smul_const (e 0 0)).add (h₀₁.smul_const (e 0 1))).add
    (h₁₀.smul_const (e 1 0))).add (h₁₁.smul_const (e 1 1))
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e]

private theorem iteratedDeriv_neg_eq_of_odd {θ : ℝ → ℝ} (hodd : ∀ τ, θ (-τ) = -θ τ)
    (n : ℕ) (τ : ℝ) :
    iteratedDeriv n θ (-τ) = (-1 : ℝ) ^ (n + 1) * iteratedDeriv n θ τ := by
  have h1 := congrFun
    (congrArg (iteratedDeriv n) (funext hodd : (fun x ↦ θ (-x)) = fun x ↦ -θ x)) τ
  rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg, smul_eq_mul] at h1
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc iteratedDeriv n θ (-τ)
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * iteratedDeriv n θ (-τ)) := by
          rw [← mul_assoc, hpow, one_mul]
    _ = (-1 : ℝ) ^ n * (-iteratedDeriv n θ τ) := by rw [h1]
    _ = (-1 : ℝ) ^ (n + 1) * iteratedDeriv n θ τ := by rw [pow_succ]; ring

private theorem deriv_neg_eq_of_odd {θ : ℝ → ℝ} (hodd : ∀ τ, θ (-τ) = -θ τ) (τ : ℝ) :
    deriv θ (-τ) = deriv θ τ := by
  simpa [iteratedDeriv_one] using iteratedDeriv_neg_eq_of_odd hodd 1 τ

/-- **Parity preservation.** If `θ : ℝ → ℝ` is odd (`∀ τ, θ (-τ) = -θ τ`), then
`ODE.regularizedInverseHillPotential θ` is even (`∀ τ, q (-τ) = q τ`). -/
theorem regularizedInverseHillPotential_neg_of_odd {θ : ℝ → ℝ}
    (hodd : ∀ τ, θ (-τ) = -θ τ) (τ : ℝ) :
    regularizedInverseHillPotential θ (-τ) = regularizedInverseHillPotential θ τ := by
  have hd1 := deriv_neg_eq_of_odd hodd τ
  have hd2 : iteratedDeriv 2 θ (-τ) = -iteratedDeriv 2 θ τ := by
    rw [iteratedDeriv_neg_eq_of_odd hodd 2 τ]; norm_num
  have hd3 : iteratedDeriv 3 θ (-τ) = iteratedDeriv 3 θ τ := by
    rw [iteratedDeriv_neg_eq_of_odd hodd 3 τ]; norm_num
  by_cases h0 : θ τ = 0
  · rw [regularizedInverseHillPotential_of_eq_zero (by rw [hodd τ, h0, neg_zero]),
      regularizedInverseHillPotential_of_eq_zero h0, hd3, hd1]
  · rw [regularizedInverseHillPotential_of_ne_zero (by rw [hodd τ]; exact neg_ne_zero.2 h0),
      regularizedInverseHillPotential_of_ne_zero h0, inverseHillPotential_def,
      inverseHillPotential_def, hodd τ, hd1, hd2]
    ring

private theorem hasDerivAt_continuous_mul_zero {f g : ℝ → ℝ} {g' x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hg : HasDerivAt g g' x₀) (hg0 : g x₀ = 0) :
    HasDerivAt (fun x ↦ f x * g x) (f x₀ * g') x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope :=
    hf.continuousWithinAt.tendsto.mul (tendsto_div_sub_of_hasDerivAt hg.differentiableAt)
  rw [hg.deriv] at hslope
  refine hslope.congr' (Eventually.of_forall fun x ↦ ?_)
  simp only [slope_def_field, hg0, mul_zero, sub_zero, mul_div_assoc]

private theorem hasDerivAt_recon_one_zero {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 3 θ) (hslope : ∀ τ, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) (τ : ℝ) :
    let β := regularizedInverseHillPotential θ
    HasDerivAt (fun s ↦ iteratedDeriv 2 θ s / 2 + β s * θ s) (-(β τ * deriv θ τ)) τ := by
  intro β
  have hθat : ContDiffAt ℝ 3 θ τ := hθ.contDiffAt
  have h0 : HasDerivAt θ (deriv θ τ) τ := by
    simpa using hasDerivAt_iteratedDeriv_of_lt 3 hθat (k := 0) (by omega)
  have h1 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ τ) τ := by
    simpa using hasDerivAt_iteratedDeriv_of_lt 3 hθat (k := 1) (by omega)
  have h2 : HasDerivAt (iteratedDeriv 2 θ) (iteratedDeriv 3 θ τ) τ :=
    hasDerivAt_iteratedDeriv_of_lt 3 hθat (k := 2) (by omega)
  by_cases hτ : θ τ = 0
  · have hcont := continuousAt_regularizedInverseHillPotential hθat (hslope τ)
    refine ((h2.div_const 2).add (hasDerivAt_continuous_mul_zero hcont h0 hτ)).congr_deriv ?_
    have hβτ : regularizedInverseHillPotential θ τ = -(iteratedDeriv 3 θ τ) / (4 * deriv θ τ) :=
      regularizedInverseHillPotential_of_eq_zero hτ
    have hd_ne : deriv θ τ ≠ 0 := by rcases hslope τ hτ with h | h <;> rw [h] <;> norm_num
    change iteratedDeriv 3 θ τ / 2 + regularizedInverseHillPotential θ τ * deriv θ τ =
      -(regularizedInverseHillPotential θ τ * deriv θ τ)
    rw [hβτ]; field_simp; ring
  · have hq : HasDerivAt (fun s ↦ ((deriv θ s / 2) ^ 2 - 1) / θ s) (-(β τ * deriv θ τ)) τ := by
      refine (((h1.div_const 2).pow 2 |>.sub_const 1).div h0 hτ).congr_deriv ?_
      dsimp only [β]; rw [regularizedInverseHillPotential_of_ne_zero hτ, inverseHillPotential_def]
      simp only [Pi.pow_apply, Nat.cast_ofNat]; field_simp; ring
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hθat.continuousAt.eventually_ne hτ] with s hs
    dsimp only [β]; rw [regularizedInverseHillPotential_of_ne_zero hs, inverseHillPotential_def]
    field_simp; ring

/-- **Global forward–inverse Hill reconstruction theorem.** Let `θ : ℝ → ℝ` be `C³` and odd
(`∀ τ, θ (-τ) = -θ τ`) with `deriv θ 0 = 2` and `deriv θ τ = 2 ∨ deriv θ τ = -2` at every zero
`θ τ = 0`. Then `β := regularizedInverseHillPotential θ` is globally continuous and even, and its
symmetric-interval Hill propagator `U τ = symmetricHillPropagator β τ` satisfies
`U τ 0 1 = θ τ` and `U τ 0 0 = U τ 1 1 = deriv θ τ / 2` for every `τ : ℝ`. -/
theorem symmetricHillPropagator_eq_of_regularizedInverseHillPotential {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 3 θ) (hodd : ∀ τ, θ (-τ) = -θ τ) (hd0 : deriv θ 0 = 2)
    (hslope : ∀ τ, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) :
    let β := regularizedInverseHillPotential θ
    Continuous β ∧ (∀ τ, β (-τ) = β τ) ∧
      ∀ τ, (symmetricHillPropagator β τ) 0 1 = θ τ ∧
        (symmetricHillPropagator β τ) 0 0 = deriv θ τ / 2 ∧
        (symmetricHillPropagator β τ) 1 1 = deriv θ τ / 2 := by
  intro β
  have hβ_cont : Continuous β := continuous_iff_continuousAt.2 fun τ ↦
    continuousAt_regularizedInverseHillPotential hθ.contDiffAt (hslope τ)
  have hβ_even := regularizedInverseHillPotential_neg_of_odd hodd
  refine ⟨hβ_cont, hβ_even, fun τ ↦ ?_⟩
  let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then deriv θ s / 2 else θ s)
    else (if j = 0 then iteratedDeriv 2 θ s / 2 + β s * θ s else deriv θ s / 2)
  have hV_deriv : ∀ s : ℝ, HasDerivAt V
      (Matrix.hillCompanionMatrix β s * V s + V s * Matrix.hillCompanionMatrix β s) s :=
    fun s ↦ by
      have hsat : ContDiffAt ℝ 3 θ s := hθ.contDiffAt
      have hs0 : HasDerivAt θ (deriv θ s) s := by
        simpa using hasDerivAt_iteratedDeriv_of_lt 3 hsat (k := 0) (by omega)
      have hs1 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ s) s := by
        simpa using hasDerivAt_iteratedDeriv_of_lt 3 hsat (k := 1) (by omega)
      refine (hasDerivAt_matrix_of_entries (hs1.div_const 2) hs0
        (hasDerivAt_recon_one_zero hθ hslope s) (hs1.div_const 2)).congr_deriv ?_
      ext i j; rw [hillCompanionMatrix_antiComm_apply]
      fin_cases i <;> fin_cases j <;> simp [V, β, Matrix.trace_fin_two]; ring
  have hθ0 : θ 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hd2_0 : iteratedDeriv 2 θ 0 = 0 := by
    have h := iteratedDeriv_neg_eq_of_odd hodd 2 0; rw [neg_zero] at h; norm_num at h; linarith
  have hV0 : V 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, hθ0, hd0, hd2_0]
  let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix.hillCompanionMatrix β s) +
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip
        (Matrix.hillCompanionMatrix β s)
  have hL : Continuous L := by
    have hΛ := Matrix.continuous_hillCompanionMatrix hβ_cont
    exact ((ContinuousLinearMap.mul ℝ _).continuous.comp hΛ).add
      ((ContinuousLinearMap.mul ℝ _).flip.continuous.comp hΛ)
  have hVU : V = symmetricHillPropagator β := by
    refine hL.eq_of_hasDerivAt_clm_apply (fun s ↦ ?_) (fun s ↦ ?_) (t₀ := 0) ?_
    · exact (hV_deriv s).congr_deriv
        (by simp [L, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply])
    · exact (hasDerivAt_symmetricHillPropagator_antiComm hβ_cont hβ_even s).congr_deriv
        (by simp [L, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply])
    · rw [hV0, symmetricHillPropagator_zero]
  rw [← congrFun hVU τ]; simp [V]

/-- If `β : ℝ → ℝ` is `C¹` and even, then `β τ` equals `regularizedInverseHillPotential θ τ`
for **every** `τ : ℝ` (including zeros of `θ s = (symmetricHillPropagator β s) 0 1`). -/
theorem eq_regularizedInverseHillPotential_of_symmetricHillPropagator {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    β τ = regularizedInverseHillPotential (fun s ↦ (symmetricHillPropagator β s) 0 1) τ := by
  let U := symmetricHillPropagator β; let θ : ℝ → ℝ := fun s ↦ U s 0 1
  have hU_deriv := hasDerivAt_symmetricHillPropagator_antiComm hβ.continuous heven
  have hentry_deriv : ∀ (i j : Fin 2) (s : ℝ), HasDerivAt (fun r ↦ U r i j)
      ((Matrix.hillCompanionMatrix β s * U s + U s * Matrix.hillCompanionMatrix β s) i j) s :=
    fun i j s ↦ hasDerivAt_entry (hU_deriv s) i j
  have hentry_cont : ∀ i j : Fin 2, Continuous (fun s ↦ U s i j) := fun i j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hentry_deriv i j s).continuousAt
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (U s 0 0 + U s 1 1) s := fun s ↦ by
    simpa [θ, Matrix.trace_fin_two] using
      hasDerivAt_symmetricHillPropagator_zero_one hβ.continuous heven s
  have h10_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ U r 1 0) (-β s * (U s 0 0 + U s 1 1)) s :=
    fun s ↦ (hentry_deriv 1 0 s).congr_deriv
      (by rw [hillCompanionMatrix_antiComm_apply]; simp [Matrix.trace_fin_two]; ring)
  have htr_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ U r 0 0 + U r 1 1) (2 * (U s 1 0 - β s * θ s)) s := fun s ↦
    ((hentry_deriv 0 0 s).add (hentry_deriv 1 1 s)).congr_deriv (by
      rw [hillCompanionMatrix_antiComm_apply, hillCompanionMatrix_antiComm_apply]
      simp [θ]; ring)
  have hθ_c1 : ContDiff ℝ 1 θ := contDiff_one_iff_deriv.2
    ⟨fun s ↦ (hθ_deriv s).differentiableAt, by
      rw [funext fun s ↦ (hθ_deriv s).deriv]; exact (hentry_cont 0 0).add (hentry_cont 1 1)⟩
  have h10_c1 : ContDiff ℝ 1 (fun r ↦ U r 1 0) := contDiff_one_iff_deriv.2
    ⟨fun s ↦ (h10_deriv s).differentiableAt, by
      rw [funext fun s ↦ (h10_deriv s).deriv]
      exact hβ.continuous.neg.mul ((hentry_cont 0 0).add (hentry_cont 1 1))⟩
  have htr_c2 : ContDiff ℝ 2 (fun r ↦ U r 0 0 + U r 1 1) :=
    (contDiff_succ_iff_deriv (n := 1)).2 ⟨fun s ↦ (htr_deriv s).differentiableAt, ⟨by simp, by
      rw [funext fun s ↦ (htr_deriv s).deriv]
      exact contDiff_const.mul (h10_c1.sub (hβ.mul hθ_c1))⟩⟩
  have hθ_c3 : ContDiff ℝ 3 θ := (contDiff_succ_iff_deriv (n := 2)).2
    ⟨fun s ↦ (hθ_deriv s).differentiableAt, ⟨by simp, by
      rw [funext fun s ↦ (hθ_deriv s).deriv]; exact htr_c2⟩⟩
  by_cases hτ : θ τ = 0
  · have hdet := det_symmetricHillPropagator hβ.continuous τ; rw [Matrix.det_fin_two] at hdet
    have h00 := symmetricHillPropagator_zero_zero_eq_deriv hβ.continuous heven τ
    have h11 : U τ 1 1 = deriv θ τ / 2 :=
      (symmetricHillPropagator_zero_zero_eq_one_one hβ.continuous heven τ).symm.trans h00
    change U τ 0 0 * U τ 1 1 - U τ 0 1 * U τ 1 0 = 1 at hdet
    change U τ 0 0 = deriv θ τ / 2 at h00; change U τ 0 1 = 0 at hτ
    rw [h00, h11, hτ, zero_mul, sub_zero] at hdet
    change deriv θ τ / 2 * (deriv θ τ / 2) = 1 at hdet; rw [← sq] at hdet
    have hslope : deriv θ τ = 2 ∨ deriv θ τ = -2 := by
      rcases sq_eq_one_iff.1 hdet with h | h <;> [left; right] <;> linarith
    have hd_ne : deriv θ τ ≠ 0 := by rcases hslope with h | h <;> rw [h] <;> norm_num
    have hne := eventually_ne_zero_nhdsWithin_of_eq_zero
      (hθ_c3.differentiable (by simp) τ) hτ hd_ne
    have hlim : Tendsto (inverseHillPotential θ) (𝓝[≠] τ) (𝓝 (β τ)) :=
      hβ.continuous.continuousAt.continuousWithinAt.tendsto.congr'
        (hne.mono fun _ hs ↦
          eq_inverseHillPotential_of_symmetricHillPropagator hβ.continuous heven hs)
    have hcont := continuousAt_regularizedInverseHillPotential hθ_c3.contDiffAt (fun _ ↦ hslope)
    have hlim2 : Tendsto (inverseHillPotential θ) (𝓝[≠] τ)
        (𝓝 (regularizedInverseHillPotential θ τ)) := by
      have hcont' : Tendsto (regularizedInverseHillPotential θ) (𝓝[≠] τ)
          (𝓝 (regularizedInverseHillPotential θ τ)) := hcont.continuousWithinAt.tendsto
      rw [regularizedInverseHillPotential_of_eq_zero (hτ : θ τ = 0)] at hcont' ⊢
      exact hcont'.congr' (hne.mono fun _ hs ↦ regularizedInverseHillPotential_of_ne_zero hs)
    exact tendsto_nhds_unique hlim hlim2
  · rw [regularizedInverseHillPotential_of_ne_zero hτ]
    exact eq_inverseHillPotential_of_symmetricHillPropagator hβ.continuous heven hτ

end GlobalReconstruction

/-! ### Concrete Positive and Negative Regularity Witnesses -/

section ConcreteWitnesses

/-- **Positive witness 1 (constant harmonic potential).** For `θ(τ) = Real.sin (2 * τ)`, the
regularized inverse Hill potential equals `1` everywhere on `ℝ`, including at every zero of
`sin (2 * τ)` (such as `τ = 0` and `τ = π / 2`). -/
theorem regularizedInverseHillPotential_sin_two_mul (τ : ℝ) :
    regularizedInverseHillPotential (fun t ↦ Real.sin (2 * t)) τ = 1 := by
  let θ : ℝ → ℝ := fun t ↦ Real.sin (2 * t)
  have h1 : deriv θ = fun t ↦ 2 * Real.cos (2 * t) := funext fun t ↦
    (((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
      (by ring)).deriv
  have h2 : iteratedDeriv 2 θ = fun t ↦ -4 * Real.sin (2 * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (((Real.hasDerivAt_cos (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul 2).deriv.trans (by ring)
  have h3 : iteratedDeriv 3 θ = fun t ↦ -8 * Real.cos (2 * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ, h2]
    exact (((Real.hasDerivAt_sin (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul (-4)).deriv.trans (by ring)
  change regularizedInverseHillPotential θ τ = 1
  by_cases h0 : θ τ = 0
  · rw [regularizedInverseHillPotential_of_eq_zero h0, h1, h3]
    have hcos_sq : Real.cos (2 * τ) ^ 2 = 1 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * τ)
      have hsin0 : Real.sin (2 * τ) = 0 := h0
      rw [hsin0, zero_pow two_ne_zero, zero_add] at hsc; exact hsc
    have hcos_ne : Real.cos (2 * τ) ≠ 0 := fun hc ↦ by
      rw [hc, zero_pow two_ne_zero] at hcos_sq; exact zero_ne_one hcos_sq
    field_simp; ring
  · rw [regularizedInverseHillPotential_of_ne_zero h0, inverseHillPotential_def, h1, h2]
    have hsin_ne : Real.sin (2 * τ) ≠ 0 := h0
    have hcos_sq : Real.cos (2 * τ) ^ 2 = 1 - Real.sin (2 * τ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * τ)]
    field_simp; rw [hcos_sq]; ring

/-- Evaluation of `ODE.regularizedInverseHillPotential_sin_two_mul` at the zeros `τ = 0` and
`τ = π / 2`. -/
theorem regularizedInverseHillPotential_sin_two_mul_zeros :
    regularizedInverseHillPotential (fun t ↦ Real.sin (2 * t)) 0 = 1 ∧
      regularizedInverseHillPotential (fun t ↦ Real.sin (2 * t)) (Real.pi / 2) = 1 :=
  ⟨regularizedInverseHillPotential_sin_two_mul 0,
    regularizedInverseHillPotential_sin_two_mul (Real.pi / 2)⟩

/-- Polynomial off-diagonal witness `θ₁(τ) = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 120` with
`θ₁'''(√2) = 0`. -/
noncomputable def inverseHillPolyWitnessA (τ : ℝ) : ℝ := 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 120

/-- Unfolded polynomial formula for `ODE.inverseHillPolyWitnessA`. -/
theorem inverseHillPolyWitnessA_def (τ : ℝ) :
    inverseHillPolyWitnessA τ = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 120 := by rfl

/-- Evaluation formula for `ODE.inverseHillPolyWitnessA`. -/
@[simp] theorem inverseHillPolyWitnessA_apply (τ : ℝ) :
    inverseHillPolyWitnessA τ = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 120 := by rfl

/-- Polynomial off-diagonal witness `θ₂(τ) = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 60` with
`θ₂'''(1) = 0`. -/
noncomputable def inverseHillPolyWitnessB (τ : ℝ) : ℝ := 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 60

/-- Unfolded polynomial formula for `ODE.inverseHillPolyWitnessB`. -/
theorem inverseHillPolyWitnessB_def (τ : ℝ) :
    inverseHillPolyWitnessB τ = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 60 := by rfl

/-- Evaluation formula for `ODE.inverseHillPolyWitnessB`. -/
@[simp] theorem inverseHillPolyWitnessB_apply (τ : ℝ) :
    inverseHillPolyWitnessB τ = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 60 := by rfl

private noncomputable def polyWitness (c τ : ℝ) : ℝ := 2 * τ - τ ^ 3 / 6 + c * τ ^ 5

private theorem polyWitness_derivs (c : ℝ) :
    deriv (polyWitness c) = (fun τ ↦ 2 - τ ^ 2 / 2 + 5 * c * τ ^ 4) ∧
      iteratedDeriv 2 (polyWitness c) = (fun τ ↦ -τ + 20 * c * τ ^ 3) ∧
      iteratedDeriv 3 (polyWitness c) = fun τ ↦ -1 + 60 * c * τ ^ 2 := by
  have d1 : deriv (polyWitness c) = fun τ ↦ 2 - τ ^ 2 / 2 + 5 * c * τ ^ 4 := funext fun τ ↦
    ((((hasDerivAt_id τ).const_mul 2).sub (((hasDerivAt_id τ).pow 3).div_const 6)).add
      (((hasDerivAt_id τ).pow 5).const_mul c)).congr_deriv (by simp; ring) |>.deriv
  have d2 : iteratedDeriv 2 (polyWitness c) = fun τ ↦ -τ + 20 * c * τ ^ 3 := funext fun τ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
    exact ((((hasDerivAt_const τ 2).sub (((hasDerivAt_id τ).pow 2).div_const 2)).add
      (((hasDerivAt_id τ).pow 4).const_mul (5 * c)))).congr_deriv (by simp; ring) |>.deriv
  have d3 : iteratedDeriv 3 (polyWitness c) = fun τ ↦ -1 + 60 * c * τ ^ 2 := funext fun τ ↦ by
    rw [iteratedDeriv_succ, d2]
    exact ((hasDerivAt_id τ).neg.add
      (((hasDerivAt_id τ).pow 3).const_mul (20 * c))).congr_deriv (by simp; ring) |>.deriv
  exact ⟨d1, d2, d3⟩

private theorem polyWitness_factor_pos {c : ℝ} (hc : 1 / 288 < c) (τ : ℝ) :
    0 < 2 - τ ^ 2 / 6 + c * τ ^ 4 := by
  have hc_pos : 0 < c := by linarith
  have hsq : 0 ≤ c * (τ ^ 2 - 1 / (12 * c)) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
  have hconst : 0 < 2 - 1 / (144 * c) := by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  linarith [show 2 - τ ^ 2 / 6 + c * τ ^ 4 =
    c * (τ ^ 2 - 1 / (12 * c)) ^ 2 + (2 - 1 / (144 * c)) by field_simp; ring]

private theorem regularizedInverseHillPotential_polyWitness_eq {θ : ℝ → ℝ} {c : ℝ}
    (hc : 1 / 288 < c) (hθ : ∀ τ, θ τ = 2 * τ - τ ^ 3 / 6 + c * τ ^ 5) (τ : ℝ) :
    regularizedInverseHillPotential θ τ =
      (2 - (1 / 12 + 60 * c) * τ ^ 2 + (11 / 3 * c) * τ ^ 4 - 15 * c ^ 2 * τ ^ 6) /
        (4 * (2 - τ ^ 2 / 6 + c * τ ^ 4) ^ 2) := by
  have hθp : θ = polyWitness c := funext hθ; subst hθp
  obtain ⟨d1, d2, d3⟩ := polyWitness_derivs c
  by_cases h0 : τ = 0
  · subst h0; rw [regularizedInverseHillPotential_of_eq_zero (by simp [polyWitness]), d1, d3]
    norm_num
  · have hpos := polyWitness_factor_pos hc τ
    have hne : polyWitness c τ ≠ 0 := by
      rw [show polyWitness c τ = τ * (2 - τ ^ 2 / 6 + c * τ ^ 4) by simp [polyWitness]; ring]
      exact mul_ne_zero h0 hpos.ne'
    rw [regularizedInverseHillPotential_of_ne_zero hne, inverseHillPotential_def, d1, d2,
      polyWitness]
    have hden : 2 - τ ^ 2 / 6 + c * τ ^ 4 ≠ 0 := hpos.ne'; field_simp; ring

private theorem polyWitness_smooth_even_rec {θ : ℝ → ℝ} {c : ℝ} (hc : 1 / 288 < c)
    (hθ : ∀ τ, θ τ = 2 * τ - τ ^ 3 / 6 + c * τ ^ 5) :
    ContDiff ℝ ∞ (regularizedInverseHillPotential θ) ∧
      (∀ τ, regularizedInverseHillPotential θ (-τ) = regularizedInverseHillPotential θ τ) ∧
      (∀ τ, (symmetricHillPropagator (regularizedInverseHillPotential θ) τ) 0 1 = θ τ) := by
  have hθp : θ = polyWitness c := funext hθ; subst hθp; obtain ⟨d1, _, _⟩ := polyWitness_derivs c
  have hβ_eq : regularizedInverseHillPotential (polyWitness c) = fun τ ↦
      (2 - (1 / 12 + 60 * c) * τ ^ 2 + (11 / 3 * c) * τ ^ 4 - 15 * c ^ 2 * τ ^ 6) /
        (4 * (2 - τ ^ 2 / 6 + c * τ ^ 4) ^ 2) :=
    funext (regularizedInverseHillPotential_polyWitness_eq hc fun _ ↦ rfl)
  have hβ_smooth : ContDiff ℝ ∞ (regularizedInverseHillPotential (polyWitness c)) := by
    rw [hβ_eq]; fun_prop (disch := exact fun τ ↦ by have := polyWitness_factor_pos hc τ; positivity)
  have hθ_smooth : ContDiff ℝ 3 (polyWitness c) := by
    rw [show polyWitness c = fun τ : ℝ ↦ 2 * τ - τ ^ 3 / 6 + c * τ ^ 5 from rfl]; fun_prop
  have hd0 : deriv (polyWitness c) 0 = 2 := by simp [d1]
  have hslope : ∀ τ, polyWitness c τ = 0 →
      deriv (polyWitness c) τ = 2 ∨ deriv (polyWitness c) τ = -2 := fun τ hτ ↦ by
    have hpos := polyWitness_factor_pos hc τ
    rw [show polyWitness c τ = τ * (2 - τ ^ 2 / 6 + c * τ ^ 4) by simp [polyWitness]; ring,
      mul_eq_zero] at hτ
    rcases hτ with rfl | hne
    · left; exact hd0
    · exact absurd hne hpos.ne'
  obtain ⟨_, hβ_even, hrec⟩ := symmetricHillPropagator_eq_of_regularizedInverseHillPotential
    hθ_smooth (fun τ ↦ by simp [polyWitness]; ring) hd0 hslope
  exact ⟨hβ_smooth, hβ_even, fun τ ↦ (hrec τ).1⟩

private theorem polyWitness_deriv_ne_zero {θ : ℝ → ℝ} {c x : ℝ}
    (hθ : ∀ τ, θ τ = 2 * τ - τ ^ 3 / 6 + c * τ ^ 5) (hx : θ x ≠ 0)
    (hne : 2 * deriv θ x * regularizedInverseHillPotential θ x ≠
      -(1 / 2 : ℝ) * iteratedDeriv 3 θ x) :
    deriv (regularizedInverseHillPotential θ) x ≠ 0 := by
  have hθp : θ = polyWitness c := funext hθ; subst hθp
  have hθ_smooth : ContDiff ℝ 3 (polyWitness c) := by
    rw [show polyWitness c = fun τ : ℝ ↦ 2 * τ - τ ^ 3 / 6 + c * τ ^ 5 from rfl]; fun_prop
  have hcons := mul_deriv_inverseHillPotential_add hθ_smooth.contDiffAt hx
  rw [EventuallyEq.deriv_eq ((hθ_smooth.continuous.continuousAt.eventually_ne hx).mono
    fun _ hs ↦ regularizedInverseHillPotential_of_ne_zero hs)]
  rw [regularizedInverseHillPotential_of_ne_zero hx] at hne
  intro hz; rw [hz, mul_zero, zero_add] at hcons; exact hne hcons

/-- **Positive witness 2a.** For `θ(τ) = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 120`, the regularized inverse
Hill potential `β` is globally `C^∞` and even, reconstructs `θ` via
`symmetricHillPropagator β`, and satisfies `θ'''(√2) = 0`, `deriv β (√2) ≠ 0`, and
`deriv β 1 ≠ 0`. -/
theorem exists_smooth_even_inverseHillPotential_sqrt_two :
    let θ := inverseHillPolyWitnessA
    let β := regularizedInverseHillPotential θ
    ContDiff ℝ ∞ β ∧ (∀ τ, β (-τ) = β τ) ∧
      (∀ τ, (symmetricHillPropagator β τ) 0 1 = θ τ) ∧
      iteratedDeriv 3 θ (Real.sqrt 2) = 0 ∧ deriv β (Real.sqrt 2) ≠ 0 ∧ deriv β 1 ≠ 0 := by
  intro θ β
  have hθ_spec : ∀ τ, θ τ = 2 * τ - τ ^ 3 / 6 + (1 / 120 : ℝ) * τ ^ 5 :=
    fun τ ↦ by simp [θ]; ring
  obtain ⟨hβ_smooth, hβ_even, hrec⟩ := polyWitness_smooth_even_rec (by norm_num) hθ_spec
  have hθp : θ = polyWitness (1 / 120) := funext hθ_spec
  obtain ⟨d1, _, d3⟩ := polyWitness_derivs (1 / 120)
  have hβ_eq : ∀ τ, β τ =
      (2 - (7 / 12 : ℝ) * τ ^ 2 + (11 / 360 : ℝ) * τ ^ 4 - (1 / 960 : ℝ) * τ ^ 6) /
        (4 * (2 - τ ^ 2 / 6 + (1 / 120 : ℝ) * τ ^ 4) ^ 2) := fun τ ↦ by
    dsimp only [β]
    rw [regularizedInverseHillPotential_polyWitness_eq (by norm_num) hθ_spec τ]; ring
  set r := Real.sqrt 2; have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3_r : iteratedDeriv 3 θ r = 0 := by rw [hθp, d3]; dsimp only; rw [hr_sq]; norm_num
  have hd_r : deriv (regularizedInverseHillPotential θ) r ≠ 0 := by
    have hne_r : θ r ≠ 0 := by
      rw [show θ r = r * (2 - r ^ 2 / 6 + (1 / 120 : ℝ) * r ^ 4) by rw [hθ_spec]; ring,
        show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      exact mul_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)) (by norm_num)
    refine polyWitness_deriv_ne_zero hθ_spec hne_r ?_
    have hd1_r : deriv θ r = 7 / 6 := by
      rw [hθp, d1]; dsimp only; rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]; norm_num
    have hβ_r : β r = 1705 / 20808 := by
      rw [hβ_eq, show r ^ 4 = (r ^ 2) ^ 2 by ring, show r ^ 6 = (r ^ 2) ^ 3 by ring, hr_sq]
      norm_num
    dsimp only [β] at hβ_r; rw [h3_r, hd1_r, hβ_r]; norm_num
  have hd_1 : deriv (regularizedInverseHillPotential θ) 1 ≠ 0 := by
    refine polyWitness_deriv_ne_zero hθ_spec (by rw [hθ_spec]; norm_num) ?_
    have hd1_1 : deriv θ 1 = 37 / 24 := by rw [hθp, d1]; norm_num
    have hd3_1 : iteratedDeriv 3 θ 1 = -1 / 2 := by rw [hθp, d3]; norm_num
    have hβ_1 : β 1 = 20825 / 195364 := by rw [hβ_eq]; norm_num
    dsimp only [β] at hβ_1; rw [hd1_1, hd3_1, hβ_1]; norm_num
  exact ⟨hβ_smooth, hβ_even, hrec, h3_r, hd_r, hd_1⟩

/-- **Positive witness 2b.** For `θ(τ) = 2 * τ - τ ^ 3 / 6 + τ ^ 5 / 60`, the regularized inverse
Hill potential `β` is globally `C^∞` and even, reconstructs `θ` via
`symmetricHillPropagator β`, and satisfies `θ'''(1) = 0` and `deriv β 1 ≠ 0`. -/
theorem exists_smooth_even_inverseHillPotential_one :
    let θ := inverseHillPolyWitnessB
    let β := regularizedInverseHillPotential θ
    ContDiff ℝ ∞ β ∧ (∀ τ, β (-τ) = β τ) ∧
      (∀ τ, (symmetricHillPropagator β τ) 0 1 = θ τ) ∧
      iteratedDeriv 3 θ 1 = 0 ∧ deriv β 1 ≠ 0 := by
  intro θ β
  have hθ_spec : ∀ τ, θ τ = 2 * τ - τ ^ 3 / 6 + (1 / 60 : ℝ) * τ ^ 5 :=
    fun τ ↦ by simp [θ]; ring
  obtain ⟨hβ_smooth, hβ_even, hrec⟩ := polyWitness_smooth_even_rec (by norm_num) hθ_spec
  have hθp : θ = polyWitness (1 / 60) := funext hθ_spec
  obtain ⟨d1, _, d3⟩ := polyWitness_derivs (1 / 60)
  have hβ_eq : ∀ τ, β τ =
      (2 - (13 / 12 : ℝ) * τ ^ 2 + (11 / 180 : ℝ) * τ ^ 4 - (1 / 240 : ℝ) * τ ^ 6) /
        (4 * (2 - τ ^ 2 / 6 + (1 / 60 : ℝ) * τ ^ 4) ^ 2) := fun τ ↦ by
    dsimp only [β]
    rw [regularizedInverseHillPotential_polyWitness_eq (by norm_num) hθ_spec τ]; ring
  have h3_1 : iteratedDeriv 3 θ 1 = 0 := by rw [hθp, d3]; norm_num
  have hd_1 : deriv (regularizedInverseHillPotential θ) 1 ≠ 0 := by
    refine polyWitness_deriv_ne_zero hθ_spec (by rw [hθ_spec]; norm_num) ?_
    have hd1_1 : deriv θ 1 = 19 / 12 := by rw [hθp, d1]; norm_num
    have hβ_1 : β 1 = 3505 / 49284 := by rw [hβ_eq]; norm_num
    dsimp only [β] at hβ_1; rw [h3_1, hd1_1, hβ_1]; norm_num
  exact ⟨hβ_smooth, hβ_even, hrec, h3_1, hd_1⟩

/-- Negative `C³` regularity witness `θ(τ) = 2 * τ + |τ| ^ (7 / 2 : ℝ)`, which is `C³` on `ℝ` and
admits a continuous regularized inverse Hill potential on `(-1, 1)` (in particular at `τ = 0`),
while failing to be differentiable at `0` (and failing to be continuous at the secondary zero
`τ₁ = -2 ^ (2 / 5)` where `θ'(τ₁) = -5`). -/
noncomputable def inverseHillC3SharpWitness (τ : ℝ) : ℝ := 2 * τ + |τ| ^ (7 / 2 : ℝ)

/-- Unfolded formula for `ODE.inverseHillC3SharpWitness`. -/
theorem inverseHillC3SharpWitness_def (τ : ℝ) :
    inverseHillC3SharpWitness τ = 2 * τ + |τ| ^ (7 / 2 : ℝ) := by rfl

/-- Evaluation formula for `ODE.inverseHillC3SharpWitness`. -/
@[simp] theorem inverseHillC3SharpWitness_apply (τ : ℝ) :
    inverseHillC3SharpWitness τ = 2 * τ + |τ| ^ (7 / 2 : ℝ) := by rfl

/-- Globally odd `C³` regularity witness `θ(τ) = 2 * τ + τ * |τ| ^ (5 / 2 : ℝ)`, agreeing with
`2 * τ + |τ| ^ (7 / 2 : ℝ)` for `τ ≥ 0`, which is globally `C³` on `ℝ` with globally continuous
even regularized inverse Hill potential `β` reconstructing `θ`, yet `¬ DifferentiableAt ℝ β 0`. -/
noncomputable def inverseHillC3SharpGlobalWitness (τ : ℝ) : ℝ := 2 * τ + τ * |τ| ^ (5 / 2 : ℝ)

/-- Unfolded formula for `ODE.inverseHillC3SharpGlobalWitness`. -/
theorem inverseHillC3SharpGlobalWitness_def (τ : ℝ) :
    inverseHillC3SharpGlobalWitness τ = 2 * τ + τ * |τ| ^ (5 / 2 : ℝ) := by rfl

/-- Evaluation formula for `ODE.inverseHillC3SharpGlobalWitness`. -/
@[simp] theorem inverseHillC3SharpGlobalWitness_apply (τ : ℝ) :
    inverseHillC3SharpGlobalWitness τ = 2 * τ + τ * |τ| ^ (5 / 2 : ℝ) := by rfl

private theorem tendsto_abs_rpow_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun s : ℝ ↦ |s| ^ q) (𝓝[≠] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ ↦ |s| ^ q) 0 :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le).continuousAt
  simpa [Real.zero_rpow hq.ne'] using hc.continuousWithinAt.tendsto

private theorem hasDerivAt_abs_rpow_one_lt {p : ℝ} (hp : 1 < p) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p)
      (if 0 ≤ τ then p * τ ^ (p - 1) else -(p * (-τ) ^ (p - 1))) τ := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (by linarith : -τ ≠ 0))).comp τ
      (hasDerivAt_id τ).neg
    refine (hd.congr_of_eventuallyEq ((eventually_lt_nhds hneg).mono fun s hs ↦ by
      simp only [Function.comp_def, abs_of_neg hs])).congr_deriv ?_
    split_ifs with h
    · exact absurd h (not_le.2 hneg)
    · ring
  · simp only [le_refl, ↓reduceIte, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope]
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine (tendsto_abs_rpow_zero (by linarith : 0 < p - 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, slope_def_field, abs_zero,
      Real.zero_rpow (by linarith : p ≠ 0), sub_zero, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), ← Real.rpow_sub_one (abs_ne_zero.2 hs)]
  · have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq ((eventually_gt_nhds hpos).mono fun s hs ↦ by
      simp only [abs_of_pos hs])).congr_deriv ?_
    split_ifs with h
    · rfl
    · exact absurd hpos.le h

private theorem hasDerivAt_mul_abs_rpow {q : ℝ} (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s| ^ q) ((q + 1) * |τ| ^ q) τ := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hd := ((Real.hasDerivAt_rpow_const (p := q + 1)
        (Or.inl (by linarith : -τ ≠ 0))).comp τ (hasDerivAt_id τ).neg).neg
    refine (hd.congr_of_eventuallyEq ((eventually_lt_nhds hneg).mono fun s hs ↦ by
      have h1 : (-s) ^ (q + 1) = (-s) ^ (1 : ℝ) * (-s) ^ q := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      simp only [Function.comp_def, Pi.neg_apply, abs_of_neg hs, h1, Real.rpow_one]
      ring)).congr_deriv ?_
    simp only [abs_of_neg hneg, add_sub_cancel_right]; ring
  · rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    refine (tendsto_abs_rpow_zero hq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, abs_zero, Real.zero_rpow hq.ne', mul_zero, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hs]
  · have hd := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq ((eventually_gt_nhds hpos).mono fun s hs ↦ by
      have h1 : s ^ (q + 1) = s ^ (1 : ℝ) * s ^ q := by rw [← Real.rpow_add hs]; ring_nf
      simp only [abs_of_pos hs, h1, Real.rpow_one])).congr_deriv ?_
    simp [abs_of_pos hpos]

private theorem abs_rpow_half_mul_eq (q : ℝ) (hq : q + 1 ≠ 0) (τ : ℝ) :
    (if 0 ≤ τ then τ ^ (q + 1) else -((-τ) ^ (q + 1))) = τ * |τ| ^ q := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hp : (-τ) ^ (q + 1) = (-τ) ^ (1 : ℝ) * (-τ) ^ q := by
      rw [← Real.rpow_add (neg_pos.2 hneg)]; ring_nf
    rw [ite_eq_right (not_le.2 hneg), abs_of_neg hneg, hp, Real.rpow_one]; ring
  · simp [Real.zero_rpow hq]
  · have hp : τ ^ (q + 1) = τ ^ (1 : ℝ) * τ ^ q := by rw [← Real.rpow_add hpos]; ring_nf
    rw [ite_eq_left hpos.le, abs_of_pos hpos, hp, Real.rpow_one]

private theorem contDiff_three_and_iteratedDeriv {g₀ g₁ g₂ g₃ : ℝ → ℝ}
    (h₀ : ∀ τ, HasDerivAt g₀ (g₁ τ) τ) (h₁ : ∀ τ, HasDerivAt g₁ (g₂ τ) τ)
    (h₂ : ∀ τ, HasDerivAt g₂ (g₃ τ) τ) (hc₃ : Continuous g₃) :
    ContDiff ℝ 3 g₀ ∧ iteratedDeriv 3 g₀ = g₃ := by
  have d1 : deriv g₀ = g₁ := funext fun τ ↦ (h₀ τ).deriv
  have d2 : deriv g₁ = g₂ := funext fun τ ↦ (h₁ τ).deriv
  have d3 : deriv g₂ = g₃ := funext fun τ ↦ (h₂ τ).deriv
  have c2 : ContDiff ℝ 1 g₂ := contDiff_one_iff_deriv.2 ⟨fun τ ↦ (h₂ τ).differentiableAt, d3 ▸ hc₃⟩
  have c1 : ContDiff ℝ 2 g₁ := (contDiff_succ_iff_deriv (n := 1)).2
    ⟨fun τ ↦ (h₁ τ).differentiableAt, ⟨by simp, d2 ▸ c2⟩⟩
  have c0 : ContDiff ℝ 3 g₀ := (contDiff_succ_iff_deriv (n := 2)).2
    ⟨fun τ ↦ (h₀ τ).differentiableAt, ⟨by simp, d1 ▸ c1⟩⟩
  exact ⟨c0, by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]⟩

private theorem iteratedDeriv_three_linear_add {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ 3 g₀) (τ : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ 2 * s + g₀ s) τ = iteratedDeriv 3 g₀ τ := by
  have hlin : ContDiff ℝ 3 (fun s : ℝ ↦ 2 * s) := contDiff_const.mul contDiff_id
  change iteratedDeriv 3 ((fun s : ℝ ↦ 2 * s) + g₀) τ = iteratedDeriv 3 g₀ τ
  rw [iteratedDeriv_add hlin.contDiffAt hg₀.contDiffAt]
  have h1 : deriv (fun s : ℝ ↦ 2 * s) = fun _ ↦ 2 := funext fun _ ↦ by simp
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ 2 * s) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]; ext _; simp
  rw [iteratedDeriv_succ, h2]; simp

private theorem not_differentiableAt_zero_of_eqOn_pos {θ : ℝ → ℝ}
    (hd1_0 : deriv θ 0 = 2) (hd3_0 : iteratedDeriv 3 θ 0 = 0)
    (heq : ∀ τ ≥ 0, θ τ = 2 * τ + τ ^ (7 / 2 : ℝ)) :
    ¬ DifferentiableAt ℝ (regularizedInverseHillPotential θ) 0 := by
  let q := regularizedInverseHillPotential θ
  have hθ_pos : ∀ τ > 0, θ τ = 2 * τ + τ ^ (7 / 2 : ℝ) := fun τ hτ ↦ heq τ hτ.le
  have hθ_nhds : ∀ τ > 0, θ =ᶠ[𝓝 τ] fun s : ℝ ↦ 2 * s + s ^ (7 / 2 : ℝ) := fun τ hτ ↦
    (eventually_gt_nhds hτ).mono fun s hs ↦ hθ_pos s hs
  have hq0 : q 0 = 0 := by
    simp [q, regularizedInverseHillPotential_of_eq_zero (by simpa using heq 0 le_rfl),
      hd3_0, hd1_0]
  have hd1_pos : ∀ τ > 0, deriv θ τ = 2 + (7 / 2 : ℝ) * τ ^ (5 / 2 : ℝ) := fun τ hτ ↦
    (((hasDerivAt_id τ).const_mul 2).add
      (Real.hasDerivAt_rpow_const (p := 7 / 2) (Or.inl hτ.ne'))).congr_of_eventuallyEq
      (hθ_nhds τ hτ) |>.congr_deriv
      (by simp [show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num]) |>.deriv
  have hd2_pos : ∀ τ > 0, iteratedDeriv 2 θ τ = (35 / 4 : ℝ) * τ ^ (3 / 2 : ℝ) := fun τ hτ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((Real.hasDerivAt_rpow_const (p := 5 / 2) (Or.inl hτ.ne')).const_mul
      (7 / 2)).const_add 2).congr_of_eventuallyEq
      ((eventually_gt_nhds hτ).mono fun s hs ↦ hd1_pos s hs) |>.congr_deriv
      (by rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]; ring) |>.deriv
  have hbound : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → (7 / 12 : ℝ) / τ ^ (1 / 2 : ℝ) ≤ -(q τ / τ) :=
    fun τ hτ hτ1 ↦ by
      set u := τ ^ (1 / 2 : ℝ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hτ _
      have hu_le : u ≤ 1 := Real.rpow_le_one hτ.le hτ1 (by norm_num)
      have hrp : ∀ (k : ℕ) (p : ℝ), p = k / 2 → τ ^ p = u ^ k := fun k p hp ↦ by
        dsimp [u]; rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; ring_nf
      have hθ_ne : θ τ ≠ 0 := by
        have hp : 0 ≤ τ ^ (7 / 2 : ℝ) := Real.rpow_nonneg hτ.le _; rw [hθ_pos τ hτ]; linarith
      have hq_eq : -(q τ / τ) = (21 + (21 / 4 : ℝ) * u ^ 5) / (4 * u * (2 + u ^ 5) ^ 2) := by
        dsimp [q]
        rw [regularizedInverseHillPotential_of_ne_zero hθ_ne,
          inverseHillPotential_def, hθ_pos τ hτ, hd1_pos τ hτ, hd2_pos τ hτ,
          hrp 7 (7 / 2) rfl, hrp 5 (5 / 2) rfl, hrp 3 (3 / 2) rfl,
          show τ = u ^ 2 by simpa using hrp 2 1 (by norm_num)]
        have h2u : 2 + u ^ 5 ≠ 0 := by positivity
        field_simp; ring
      rw [hq_eq]
      have hu5_nn : 0 ≤ u ^ 5 := by positivity
      have hden_pos : 0 < 4 * u * (2 + u ^ 5) ^ 2 := by positivity
      have hden_le : 4 * u * (2 + u ^ 5) ^ 2 ≤ 36 * u := by
        have hu5_le : u ^ 5 ≤ 1 := pow_le_one₀ hu_pos.le hu_le
        have hsq : (2 + u ^ 5) ^ 2 ≤ 9 := by nlinarith
        nlinarith
      calc (7 / 12 : ℝ) / u = 21 / (36 * u) := by ring
        _ ≤ 21 / (4 * u * (2 + u ^ 5) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        _ ≤ (21 + (21 / 4 : ℝ) * u ^ 5) / (4 * u * (2 + u ^ 5) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
  intro hdiff
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt) 1 zero_lt_one
  set M := |deriv q 0| + 2; have hM_pos : 0 < M := by positivity
  set τ := min (min (δ / 2) 1) ((7 / (12 * M)) ^ 2)
  have hτ_pos : 0 < τ := lt_min (lt_min (half_pos hδ_pos) zero_lt_one) (by positivity)
  have hτ_lt : τ < δ := (min_le_left (min (δ / 2) 1) ((7 / (12 * M)) ^ 2)).trans_lt
    ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ_pos))
  have hslope_lt : dist (slope q 0 τ) (deriv q 0) < 1 :=
    hδ hτ_pos.ne' (by simpa [Real.dist_eq, abs_of_pos hτ_pos] using hτ_lt)
  rw [Real.dist_eq, slope_def_field, hq0, sub_zero, sub_zero, abs_lt] at hslope_lt
  have hupper : -(q τ / τ) < M := by
    have habs : -deriv q 0 ≤ |deriv q 0| := neg_le_abs _; linarith [hslope_lt.1]
  have hu_le : τ ^ (1 / 2 : ℝ) ≤ 7 / (12 * M) := by
    have hle : τ ^ (1 / 2 : ℝ) ≤ ((7 / (12 * M)) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hτ_pos.le (min_le_right _ _) (by norm_num)
    exact hle.trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hlower : M ≤ -(q τ / τ) := by
    have h1 : M = (7 / 12 : ℝ) / (7 / (12 * M)) := by field_simp
    have h2 : (7 / 12 : ℝ) / (7 / (12 * M)) ≤ (7 / 12 : ℝ) / τ ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hτ_pos _) hu_le
    exact h1.trans_le (h2.trans (hbound τ hτ_pos ((min_le_left _ _).trans (min_le_right _ _))))
  linarith

private theorem c3SharpWitness_contDiff_and_deriv :
    ContDiff ℝ 3 inverseHillC3SharpWitness ∧
      (∀ τ, deriv inverseHillC3SharpWitness τ =
        2 + (7 / 2 : ℝ) * (τ * |τ| ^ (3 / 2 : ℝ))) ∧
      iteratedDeriv 3 inverseHillC3SharpWitness 0 = 0 := by
  let g₀ : ℝ → ℝ := fun τ ↦ |τ| ^ (7 / 2 : ℝ)
  let g₁ : ℝ → ℝ := fun τ ↦ (7 / 2 : ℝ) * (τ * |τ| ^ (3 / 2 : ℝ))
  let g₂ : ℝ → ℝ := fun τ ↦ (35 / 4 : ℝ) * |τ| ^ (3 / 2 : ℝ)
  let g₃ : ℝ → ℝ := fun τ ↦
    if 0 ≤ τ then (105 / 8 : ℝ) * τ ^ (1 / 2 : ℝ) else -((105 / 8 : ℝ) * (-τ) ^ (1 / 2 : ℝ))
  have hg₀ : ∀ τ, HasDerivAt g₀ (g₁ τ) τ := fun τ ↦
    (hasDerivAt_abs_rpow_one_lt (p := 7 / 2) (by norm_num) τ).congr_deriv (by
      have h := abs_rpow_half_mul_eq (3 / 2) (by norm_num) τ
      simp only [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
      simp only [g₁, show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num]
      rw [← h]; split_ifs <;> ring)
  have hg₁ : ∀ τ, HasDerivAt g₁ (g₂ τ) τ := fun τ ↦
    ((hasDerivAt_mul_abs_rpow (q := 3 / 2) (by norm_num) τ).const_mul (7 / 2)).congr_deriv
      (by simp only [g₂]; ring)
  have hg₂ : ∀ τ, HasDerivAt g₂ (g₃ τ) τ := fun τ ↦ by
    refine ((hasDerivAt_abs_rpow_one_lt (p := 3 / 2) (by norm_num) τ).const_mul
      (35 / 4)).congr_deriv ?_
    dsimp only [g₃]; simp only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; split_ifs <;> ring
  have hg₃ : Continuous g₃ := Continuous.if_le
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))
    (continuous_const.mul (continuous_id.neg.rpow_const fun _ ↦ Or.inr (by norm_num))).neg
    continuous_const continuous_id fun x hx ↦ by obtain rfl : x = 0 := hx.symm; simp
  obtain ⟨hc3_g₀, hd3_g₀⟩ := contDiff_three_and_iteratedDeriv hg₀ hg₁ hg₂ hg₃
  refine ⟨(contDiff_const.mul contDiff_id).add hc3_g₀, fun τ ↦ ?_, ?_⟩
  · exact (((hasDerivAt_id τ).const_mul 2).add (hg₀ τ)).congr_deriv (by ring) |>.deriv
  · rw [show inverseHillC3SharpWitness = fun s ↦ 2 * s + g₀ s from rfl,
      iteratedDeriv_three_linear_add hc3_g₀, hd3_g₀]; simp [g₃]

private theorem c3SharpGlobalWitness_contDiff_and_deriv :
    ContDiff ℝ 3 inverseHillC3SharpGlobalWitness ∧
      deriv inverseHillC3SharpGlobalWitness 0 = 2 ∧
      iteratedDeriv 3 inverseHillC3SharpGlobalWitness 0 = 0 := by
  let g₀ : ℝ → ℝ := fun τ ↦ τ * |τ| ^ (5 / 2 : ℝ)
  let g₁ : ℝ → ℝ := fun τ ↦ (7 / 2 : ℝ) * |τ| ^ (5 / 2 : ℝ)
  let g₂ : ℝ → ℝ := fun τ ↦ (35 / 4 : ℝ) * (τ * |τ| ^ (1 / 2 : ℝ))
  let g₃ : ℝ → ℝ := fun τ ↦ (105 / 8 : ℝ) * |τ| ^ (1 / 2 : ℝ)
  have hg₀ : ∀ τ, HasDerivAt g₀ (g₁ τ) τ := fun τ ↦ by
    simpa [g₀, g₁, show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] using
      hasDerivAt_mul_abs_rpow (q := 5 / 2) (by norm_num) τ
  have hg₁ : ∀ τ, HasDerivAt g₁ (g₂ τ) τ := fun τ ↦
    ((hasDerivAt_abs_rpow_one_lt (p := 5 / 2) (by norm_num) τ).const_mul (7 / 2)).congr_deriv (by
      have h := abs_rpow_half_mul_eq (1 / 2) (by norm_num) τ
      simp only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
      simp only [g₂, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
      rw [← h]; split_ifs <;> ring)
  have hg₂ : ∀ τ, HasDerivAt g₂ (g₃ τ) τ := fun τ ↦
    ((hasDerivAt_mul_abs_rpow (q := 1 / 2) (by norm_num) τ).const_mul (35 / 4)).congr_deriv
      (by simp only [g₃]; ring)
  have hg₃ : Continuous g₃ :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  obtain ⟨hc3_g₀, hd3_g₀⟩ := contDiff_three_and_iteratedDeriv hg₀ hg₁ hg₂ hg₃
  refine ⟨(contDiff_const.mul contDiff_id).add hc3_g₀, ?_, ?_⟩
  · exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).add (hg₀ 0)).congr_deriv (by simp [g₁])).deriv
  · rw [show inverseHillC3SharpGlobalWitness = fun s ↦ 2 * s + g₀ s from rfl,
      iteratedDeriv_three_linear_add hc3_g₀, hd3_g₀]; simp [g₃]

/-- **Negative `C³` sharpness witness.**
1. The function `θ(τ) = 2 * τ + |τ| ^ (7 / 2 : ℝ)` (`ODE.inverseHillC3SharpWitness`) is `C³` on
   `ℝ` and its regularized inverse Hill potential is continuous on `(-1, 1)` (in particular at
   `τ = 0`), yet is **not** differentiable at `τ = 0` (and is discontinuous at the secondary zero
   `τ₁ = -2 ^ (2 / 5)` where `θ'(τ₁) = -5`).
2. Its odd globalized counterpart `θ̃(τ) = 2 * τ + τ * |τ| ^ (5 / 2 : ℝ)`
   (`ODE.inverseHillC3SharpGlobalWitness`) is globally `C³` on `ℝ`, its regularized inverse Hill
   potential `β` is globally continuous and even on `ℝ` and reconstructs `θ̃` via
   `symmetricHillPropagator β`, yet `¬ DifferentiableAt ℝ β 0`. -/
theorem exists_c3_continuous_not_differentiableAt_zero_inverseHillPotential :
    (ContDiff ℝ 3 inverseHillC3SharpWitness ∧
      ContinuousAt (regularizedInverseHillPotential inverseHillC3SharpWitness) 0 ∧
      ContinuousOn (regularizedInverseHillPotential inverseHillC3SharpWitness) (Ioo (-1) 1) ∧
      ¬ DifferentiableAt ℝ (regularizedInverseHillPotential inverseHillC3SharpWitness) 0 ∧
      ¬ ContinuousAt (regularizedInverseHillPotential inverseHillC3SharpWitness)
        (-(2 : ℝ) ^ (2 / 5 : ℝ))) ∧
    (ContDiff ℝ 3 inverseHillC3SharpGlobalWitness ∧
      Continuous (regularizedInverseHillPotential inverseHillC3SharpGlobalWitness) ∧
      (∀ τ, regularizedInverseHillPotential inverseHillC3SharpGlobalWitness (-τ) =
        regularizedInverseHillPotential inverseHillC3SharpGlobalWitness τ) ∧
      (∀ τ, (symmetricHillPropagator
        (regularizedInverseHillPotential inverseHillC3SharpGlobalWitness) τ) 0 1 =
        inverseHillC3SharpGlobalWitness τ) ∧
      ¬ DifferentiableAt ℝ
        (regularizedInverseHillPotential inverseHillC3SharpGlobalWitness) 0) := by
  obtain ⟨hc3_A, hd_A, hd3A_0⟩ := c3SharpWitness_contDiff_and_deriv
  have hd1A_0 : deriv inverseHillC3SharpWitness 0 = 2 := by rw [hd_A 0]; simp
  have hcont_Ioo : ContinuousOn (regularizedInverseHillPotential inverseHillC3SharpWitness)
      (Ioo (-1) 1) := by
    intro τ hτ
    refine (continuousAt_regularizedInverseHillPotential hc3_A.contDiffAt
      fun _ ↦ ?_).continuousWithinAt
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · have hrpow_le : (-τ) ^ (7 / 2 : ℝ) ≤ (-τ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (neg_pos.2 hneg) (by linarith [hτ.1]) (by norm_num)
      rw [Real.rpow_one] at hrpow_le
      have hval : inverseHillC3SharpWitness τ = 2 * τ + (-τ) ^ (7 / 2 : ℝ) := by
        simp [inverseHillC3SharpWitness_apply, abs_of_neg hneg]
      linarith
    · left; exact hd1A_0
    · have hrpow_nn : 0 ≤ τ ^ (7 / 2 : ℝ) := Real.rpow_nonneg hpos.le _
      have hval : inverseHillC3SharpWitness τ = 2 * τ + τ ^ (7 / 2 : ℝ) := by
        simp [inverseHillC3SharpWitness_apply, abs_of_pos hpos]
      linarith
  have hcont_0 : ContinuousAt (regularizedInverseHillPotential inverseHillC3SharpWitness) 0 :=
    hcont_Ioo.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hndiff_A :
      ¬ DifferentiableAt ℝ (regularizedInverseHillPotential inverseHillC3SharpWitness) 0 :=
    not_differentiableAt_zero_of_eqOn_pos hd1A_0 hd3A_0 fun τ hτ ↦ by simp [abs_of_nonneg hτ]
  have hncont_r : ¬ ContinuousAt (regularizedInverseHillPotential inverseHillC3SharpWitness)
      (-(2 : ℝ) ^ (2 / 5 : ℝ)) := by
    set r : ℝ := (2 : ℝ) ^ (2 / 5 : ℝ); have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr52 : r ^ (5 / 2 : ℝ) = 2 := by dsimp [r]; rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hr72 : r ^ (7 / 2 : ℝ) = 2 * r := by
      rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one, hr52]; ring
    have hzero_r : inverseHillC3SharpWitness (-r) = 0 := by
      simp [inverseHillC3SharpWitness_apply, abs_of_pos hr_pos, hr72]
    have hdr_neg5 : deriv inverseHillC3SharpWitness (-r) = -5 := by
      rw [hd_A (-r)]
      have hr32 : r ^ (3 / 2 : ℝ) * r = 2 := by
        rw [← Real.rpow_add_one hr_pos.ne', show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, hr52]
      simp only [abs_neg, abs_of_pos hr_pos]; linarith
    intro hcont
    have hne_ev : ∀ᶠ t in 𝓝[≠] (-r), inverseHillC3SharpWitness t ≠ 0 :=
      eventually_ne_zero_nhdsWithin_of_eq_zero (hc3_A.differentiable (by simp) (-r))
        hzero_r (by rw [hdr_neg5]; norm_num)
    have hlim : Tendsto (inverseHillPotential inverseHillC3SharpWitness) (𝓝[≠] (-r))
        (𝓝 (regularizedInverseHillPotential inverseHillC3SharpWitness (-r))) := by
      have hcont' : Tendsto (regularizedInverseHillPotential inverseHillC3SharpWitness) (𝓝 (-r))
          (𝓝 (regularizedInverseHillPotential inverseHillC3SharpWitness (-r))) := hcont.tendsto
      rw [regularizedInverseHillPotential_of_eq_zero hzero_r] at hcont' ⊢
      refine (hcont'.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hne_ev] with t ht
      rw [regularizedInverseHillPotential_of_ne_zero ht]
    have hslope := deriv_eq_two_or_neg_two_of_tendsto_limit
      (hc3_A.contDiffAt.of_le (by norm_num)) hzero_r hne_ev.frequently hlim
    rw [hdr_neg5] at hslope; rcases hslope with h | h <;> norm_num at h
  obtain ⟨hc3_B, hd1B_0, hd3B_0⟩ := c3SharpGlobalWitness_contDiff_and_deriv
  have hodd_B : ∀ τ, inverseHillC3SharpGlobalWitness (-τ) = -inverseHillC3SharpGlobalWitness τ :=
    fun τ ↦ by simp [abs_neg]; ring
  have hslope_B : ∀ τ, inverseHillC3SharpGlobalWitness τ = 0 →
      deriv inverseHillC3SharpGlobalWitness τ = 2 ∨
      deriv inverseHillC3SharpGlobalWitness τ = -2 := fun τ hτ ↦ by
    have hfac : inverseHillC3SharpGlobalWitness τ = τ * (2 + |τ| ^ (5 / 2 : ℝ)) := by simp; ring
    rw [hfac, mul_eq_zero] at hτ
    rcases hτ with rfl | hpos
    · left; exact hd1B_0
    · have hp : 0 ≤ |τ| ^ (5 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg τ) _; linarith
  obtain ⟨hcont_B, heven_B, hrec_B⟩ :=
    symmetricHillPropagator_eq_of_regularizedInverseHillPotential hc3_B hodd_B hd1B_0 hslope_B
  have hndiff_B :
      ¬ DifferentiableAt ℝ (regularizedInverseHillPotential inverseHillC3SharpGlobalWitness) 0 :=
    not_differentiableAt_zero_of_eqOn_pos hd1B_0 hd3B_0 fun τ hτ ↦ by
      simp only [inverseHillC3SharpGlobalWitness_apply, abs_of_nonneg hτ]
      rcases eq_or_lt_of_le hτ with rfl | hpos
      · simp
      · rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
  exact ⟨⟨hc3_A, hcont_0, hcont_Ioo, hndiff_A, hncont_r⟩,
    ⟨hc3_B, hcont_B, heven_B, fun τ ↦ (hrec_B τ).1, hndiff_B⟩⟩

end ConcreteWitnesses

end ODE

end
