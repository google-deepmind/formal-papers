/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GreenTopologicalInvariant
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Homotopy Invariance and Two-Band Pauli Winding of the Matsubara Green's Invariant

This module establishes the topological homotopy invariance of the (2+1)-dimensional Matsubara
Green's-function topological invariant $N_3[H]$ under smooth gapped Hermitian deformations on
the Brillouin torus $[0, 2\pi]^2$, together with its closed-form winding-number reduction for
two-band Pauli Hamiltonians $H(p) = \mathbf{d}(p) \cdot \boldsymbol{\sigma}$ and an explicit
nontrivial evaluation on the two-band Wilson–Dirac lattice model.

## Main declarations

- `Matrix.greenTopologicalInvariant_homotopy`: invariance $N_3[H_1] = N_3[H_0]$ along any
  $C^2$, $2\pi$-periodic, gapped Hermitian homotopy $H : \mathbb{R} \times \mathbb{R}^2 \to
  M_\iota(\mathbb{C})$.
- `Matrix.greenTopologicalInvariant_pauli`: evaluation of
  $N_3[\mathbf{d} \cdot \boldsymbol{\sigma}]$ as the Brouwer degree integral
  $-\frac{1}{4\pi} \int_{(0, 2\pi]^2}
  |\mathbf{d}|^{-3} \det[\mathbf{d}, \partial_{p_1}\mathbf{d}, \partial_{p_2}\mathbf{d}]\, dp$.
- `Matrix.wilsonDiracHamiltonian`, `Matrix.wilsonDiracHamiltonian_def`,
  `Matrix.isHermitian_wilsonDiracHamiltonian`, `Matrix.greenTopologicalInvariant_wilsonDirac_one`,
  and `Matrix.exists_pauli_greenTopologicalInvariant_ne_zero`: the two-band Wilson–Dirac Bloch
  Hamiltonian at mass $m = 1$, which achieves $N_3 = 1 \ne 0$.

## References

* Xi Wu, *Topological invariant of multilayer Haldane models with irregular stackings*,
  arXiv:2302.00307 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix.Norms.L2Operator Real

namespace Matrix

/-! ### Shared Algebraic and Analytic Helpers -/

section SharedHelpers

private lemma greenInvariantIntegrand_eq_three_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ × ℝ → Matrix ι ι ℂ) (ω : ℝ) (p : ℝ × ℝ) :
    greenInvariantIntegrand H (ω, p) = 3 * (greenCurrent H ω p 0 *
      (greenCurrent H ω p 1 * greenCurrent H ω p 2 -
        greenCurrent H ω p 2 * greenCurrent H ω p 1)).trace := by
  rw [greenInvariantIntegrand_apply]
  set X₀ := greenCurrent H ω p 0; set X₁ := greenCurrent H ω p 1; set X₂ := greenCurrent H ω p 2
  have hS3 : ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℂ) *
        (greenCurrent H ω p (σ 0) * greenCurrent H ω p (σ 1) * greenCurrent H ω p (σ 2)).trace =
      (X₀ * X₁ * X₂).trace - (X₀ * X₂ * X₁).trace - (X₁ * X₀ * X₂).trace +
        (X₁ * X₂ * X₀).trace + (X₂ * X₀ * X₁).trace - (X₂ * X₁ * X₀).trace := by
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
        Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} by decide]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Equiv.Perm.sign_one,
      Equiv.Perm.sign_mul, Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Equiv.Perm.sign_swap,
      Function.comp_apply, id_eq, Equiv.swap_apply_def]; simp [X₀, X₁, X₂]; ring
  rw [hS3, Matrix.trace_mul_cycle X₂ X₀ X₁, Matrix.trace_mul_cycle X₁ X₂ X₀,
    Matrix.trace_mul_cycle X₁ X₀ X₂, Matrix.trace_mul_cycle X₂ X₁ X₀,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]; ring

private lemma matsubaraGreen_pauli_eq (x : Fin 3 → ℝ) (ω : ℝ) (hx : 0 < x ⬝ᵥ x) :
    matsubaraGreen (fun _ : ℝ × ℝ ↦ TauCeti.pauli x) ω (0, 0) =
      (-((ω ^ 2 + x ⬝ᵥ x : ℝ) : ℂ)⁻¹) •
        ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli x) := by
  rw [matsubaraGreen_def]; refine Matrix.inv_eq_right_inv ?_
  set z : ℂ := Complex.I * (ω : ℂ); set P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli x
  have h1 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P) * (z • 1 + P) = (z * z) • 1 - P * P := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_smul]; abel
  have hz : z * z = -((ω ^ 2 : ℝ) : ℂ) := by
    simp only [z, mul_mul_mul_comm, Complex.I_mul_I]; push_cast; ring
  have hc : (-((ω ^ 2 + x ⬝ᵥ x : ℝ) : ℂ)⁻¹) * (-((ω ^ 2 : ℝ) : ℂ) - ((x ⬝ᵥ x : ℝ) : ℂ)) = 1 := by
    rw [sub_eq_add_neg, ← neg_add, ← Complex.ofReal_add, neg_mul_neg,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
  rw [Matrix.mul_smul, h1, hz, TauCeti.pauli_mul_self x, ← sub_smul, smul_smul, hc, one_smul]

private lemma partial_pauli {d₁ d₂ d₃ : ℝ × ℝ → ℝ}
    (hd₁ : ContDiff ℝ 1 d₁) (hd₂ : ContDiff ℝ 1 d₂) (hd₃ : ContDiff ℝ 1 d₃)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) (t₀ : ℝ) :
    (Matrix.of fun i j ↦
      deriv (fun t : ℝ ↦ (TauCeti.pauli ![d₁ (γ t), d₂ (γ t), d₃ (γ t)]) i j) t₀) =
    TauCeti.pauli ![deriv (fun t ↦ d₁ (γ t)) t₀, deriv (fun t ↦ d₂ (γ t)) t₀,
      deriv (fun t ↦ d₃ (γ t)) t₀] := by
  have hd (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : HasDerivAt (fun t ↦ (f (γ t) : ℂ))
      ((deriv (fun t ↦ f (γ t)) t₀ : ℝ) : ℂ) t₀ :=
    ((hf.comp hγ).differentiable one_ne_zero t₀).hasDerivAt.ofReal_comp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, TauCeti.pauli_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exacts [(hd d₃ hd₃).deriv, ((hd d₁ hd₁).sub ((hd d₂ hd₂).mul_const Complex.I)).deriv,
    ((hd d₁ hd₁).add ((hd d₂ hd₂).mul_const Complex.I)).deriv, (hd d₃ hd₃).neg.deriv]

private lemma pauli_three_trace_algebra (d u v : Fin 3 → ℝ) (ω : ℝ) :
    let c : ℂ := -((ω ^ 2 + d ⬝ᵥ d : ℝ) : ℂ)⁻¹
    let G : Matrix (Fin 2) (Fin 2) ℂ :=
      c • ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli d)
    3 * ((G * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
      ((G * (-TauCeti.pauli u)) * (G * (-TauCeti.pauli v)) -
       (G * (-TauCeti.pauli v)) * (G * (-TauCeti.pauli u)))).trace =
      (12 : ℂ) * c ^ 3 * ((ω ^ 2 + d ⬝ᵥ d : ℝ) : ℂ) *
        ((d 0 * (u 1 * v 2 - u 2 * v 1) - d 1 * (u 0 * v 2 - u 2 * v 0) +
          d 2 * (u 0 * v 1 - u 1 * v 0) : ℝ) : ℂ) := by
  intro c G
  simp only [G, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply,
    smul_eq_mul, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Fin.sum_univ_three]
  push_cast; ring_nf
  simp only [show Complex.I ^ 4 = 1 by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq,
    Complex.I_sq]; ring

private lemma integral_inv_sq_add_sq_sq {r : ℝ} (hr : 0 < r) :
    ∫ ω : ℝ, ((ω ^ 2 + r ^ 2) ^ 2)⁻¹ = Real.pi / (2 * r ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ t / (2 * r ^ 2 * (t ^ 2 + r ^ 2)) + (2 * r ^ 3)⁻¹ * Real.arctan (t / r)
  have hder (ω : ℝ) : HasDerivAt F (((ω ^ 2 + r ^ 2) ^ 2)⁻¹) ω :=
    (((hasDerivAt_id ω).div (((hasDerivAt_pow 2 ω).add_const (r ^ 2)).const_mul (2 * r ^ 2))
      (by positivity : 0 < 2 * r ^ 2 * (ω ^ 2 + r ^ 2)).ne').add
      (((Real.hasDerivAt_arctan' (ω / r)).comp ω ((hasDerivAt_id ω).div_const r)).const_mul
        (2 * r ^ 3)⁻¹)).congr_deriv (by
          simp only [id_eq]; field_simp [hr.ne', (by positivity : 0 < ω ^ 2 + r ^ 2).ne']; ring)
  have hint : Integrable (fun ω : ℝ ↦ ((ω ^ 2 + r ^ 2) ^ 2)⁻¹) volume := by
    refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hr.ne')).const_mul (r⁻¹ ^ 4)).mono'
      (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show (ω ^ 2 + r ^ 2) ^ 2 = r ^ 4 * (1 + (r⁻¹ * ω) ^ 2)
      ^ 2 by field_simp [hr.ne']; ring, mul_inv, ← inv_pow]; gcongr; nlinarith [sq_nonneg (r⁻¹ * ω)]
  have htop : Tendsto F atTop (𝓝 ((2 * r ^ 3)⁻¹ * (Real.pi / 2))) := by
    have h1 : Tendsto (fun t : ℝ ↦ t / (2 * r ^ 2 * (t ^ 2 + r ^ 2))) atTop (𝓝 0) := by
      rw [tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (by field_simp [hr.ne',
        ht.ne'] : t / (2 * r ^ 2 * (t ^ 2 + r ^ 2)) = (2 * r ^ 2 * (t + r ^ 2 * t⁻¹))⁻¹))]
      exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity) (by
        simpa using tendsto_id.atTop_add (tendsto_inv_atTop_zero.const_mul (r ^ 2))))
    simpa only [F, zero_add, Function.comp_apply, id_eq] using h1.add
      (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hr)).const_mul (2 * r ^ 3)⁻¹)
  have hbot : Tendsto F atBot (𝓝 ((2 * r ^ 3)⁻¹ * (-(Real.pi / 2)))) := by
    convert (htop.comp Filter.tendsto_neg_atBot_atTop).neg using 1
    · ext t; simp [F, neg_div, Real.arctan_neg]; ring
    · rw [mul_neg]
  rw [integral_of_hasDerivAt_of_tendsto hder hint hbot htop]; field_simp [hr.ne']; ring

end SharedHelpers

/-! ### Two-Band Pauli Winding-Number Reduction -/

section PauliInvariant

/-- **Two-band Pauli winding-number formula.** For a $C^1$ gapped three-component Bloch vector
$\mathbf{d} = (d_1, d_2, d_3) : \mathbb{R}^2 \to \mathbb{R}^3$ on $[0, 2\pi]^2$, the
(2+1)-dimensional Matsubara Green's-function topological invariant of
$H(p) = \mathbf{d}(p) \cdot \boldsymbol{\sigma}$ equals the Brouwer degree integral
$-\frac{1}{4\pi} \int_{(0, 2\pi]^2} |\mathbf{d}(p)|^{-3}
\det[\mathbf{d}(p), \partial_{p_1}\mathbf{d}(p), \partial_{p_2}\mathbf{d}(p)]\, dp$. -/
theorem greenTopologicalInvariant_pauli {d₁ d₂ d₃ : ℝ × ℝ → ℝ}
    (hd₁ : ContDiff ℝ 1 d₁) (hd₂ : ContDiff ℝ 1 d₂) (hd₃ : ContDiff ℝ 1 d₃)
    (hgap : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2) :
    greenTopologicalInvariant (fun p ↦ TauCeti.pauli ![d₁ p, d₂ p, d₃ p]) =
      ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi),
          ((d₁ p * (deriv (fun x ↦ d₂ (x, p.2)) p.1 * deriv (fun y ↦ d₃ (p.1, y)) p.2 -
                    deriv (fun x ↦ d₃ (x, p.2)) p.1 * deriv (fun y ↦ d₂ (p.1, y)) p.2) -
            d₂ p * (deriv (fun x ↦ d₁ (x, p.2)) p.1 * deriv (fun y ↦ d₃ (p.1, y)) p.2 -
                    deriv (fun x ↦ d₃ (x, p.2)) p.1 * deriv (fun y ↦ d₁ (p.1, y)) p.2) +
            d₃ p * (deriv (fun x ↦ d₁ (x, p.2)) p.1 * deriv (fun y ↦ d₂ (p.1, y)) p.2 -
                    deriv (fun x ↦ d₂ (x, p.2)) p.1 * deriv (fun y ↦ d₁ (p.1, y)) p.2)) /
           (Real.sqrt (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2)) ^ 3 : ℂ) := by
  let H : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ TauCeti.pauli ![d₁ p, d₂ p, d₃ p]
  let K := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  let B₂ := Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)
  have hH_diff i j : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H p i j) := by
    have hc := Complex.ofRealCLM.contDiff (n := 1)
    fin_cases i <;> fin_cases j <;> simp only [H, TauCeti.pauli_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exacts [hc.comp hd₃, (hc.comp hd₁).sub ((hc.comp hd₂).mul contDiff_const),
      (hc.comp hd₁).add ((hc.comp hd₂).mul contDiff_const), (hc.comp hd₃).neg]
  have hH_unit p (hp : p ∈ K) : IsUnit (H p) := by
    have hx : (![d₁ p, d₂ p, d₃ p] ⬝ᵥ ![d₁ p, d₂ p, d₃ p]) ≠ 0 := by
      rw [show ![d₁ p, d₂ p, d₃ p] ⬝ᵥ ![d₁ p, d₂ p, d₃ p] = d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2 by
        simp [dotProduct, Fin.sum_univ_three]; ring]; exact (hgap p hp).ne'
    have h1 : (((![d₁ p, d₂ p, d₃ p] ⬝ᵥ ![d₁ p, d₂ p, d₃ p] : ℝ) : ℂ)⁻¹ • H p) * H p = 1 := by
      rw [Matrix.smul_mul, TauCeti.pauli_mul_self, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_smul]
    exact ⟨⟨H p, _, by rwa [Matrix.mul_smul, ← Matrix.smul_mul], h1⟩, rfl⟩
  let detFn : ℝ × ℝ → ℝ := fun p ↦
    d₁ p * (deriv (fun x ↦ d₂ (x, p.2)) p.1 * deriv (fun y ↦ d₃ (p.1, y)) p.2 -
      deriv (fun x ↦ d₃ (x, p.2)) p.1 * deriv (fun y ↦ d₂ (p.1, y)) p.2) -
    d₂ p * (deriv (fun x ↦ d₁ (x, p.2)) p.1 * deriv (fun y ↦ d₃ (p.1, y)) p.2 -
      deriv (fun x ↦ d₃ (x, p.2)) p.1 * deriv (fun y ↦ d₁ (p.1, y)) p.2) +
    d₃ p * (deriv (fun x ↦ d₁ (x, p.2)) p.1 * deriv (fun y ↦ d₂ (p.1, y)) p.2 -
      deriv (fun x ↦ d₂ (x, p.2)) p.1 * deriv (fun y ↦ d₁ (p.1, y)) p.2)
  have hpt p (hp : p ∈ K) (ω : ℝ) : greenInvariantIntegrand H (ω, p) = ((-12 : ℝ) : ℂ) *
      (detFn p : ℂ) * (((ω ^ 2 + (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2)) ^ 2)⁻¹ : ℝ) := by
    rw [greenInvariantIntegrand_eq_three_trace, greenCurrent_zero, greenCurrent_one,
      greenCurrent_two]
    let d : Fin 3 → ℝ := ![d₁ p, d₂ p, d₃ p]
    have hdot : d ⬝ᵥ d = d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2 := by
      simp [d, dotProduct, Fin.sum_univ_three]; ring
    rw [show H = _ from rfl,
      partial_pauli hd₁ hd₂ hd₃ (γ := fun x ↦ (x, p.2)) (contDiff_id.prodMk contDiff_const) p.1,
      partial_pauli hd₁ hd₂ hd₃ (γ := fun y ↦ (p.1, y)) (contDiff_const.prodMk contDiff_id) p.2,
      show matsubaraGreen H ω p = matsubaraGreen (fun _ ↦ TauCeti.pauli d) ω (0, 0) by
        simp [matsubaraGreen_def, H, d],
      matsubaraGreen_pauli_eq d ω (hdot ▸ hgap p hp), pauli_three_trace_algebra]
    rw [hdot, (show d 0 * _ - d 1 * _ + d 2 * _ = detFn p by simp [d, detFn])]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (by linarith [sq_nonneg ω, hgap p hp] :
      ω ^ 2 + (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2) ≠ 0)]
  have hinner : ∀ᵐ p ∂((volume.prod volume).restrict B₂),
      (∫ ω : ℝ, greenInvariantIntegrand H (ω, p)) = ((-6 * Real.pi : ℝ) : ℂ) *
        (((detFn p / (Real.sqrt (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2)) ^ 3) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hpK : p ∈ K := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    have hr_pos : 0 < Real.sqrt (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2) := Real.sqrt_pos.mpr (hgap p hpK)
    rw [show (fun ω : ℝ ↦ greenInvariantIntegrand H (ω, p)) = fun ω : ℝ ↦ ((-12 : ℝ) : ℂ) *
        (detFn p : ℂ) * (((ω ^ 2 + Real.sqrt (d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2) ^ 2) ^ 2)⁻¹ : ℝ)
        by ext ω; rw [hpt p hpK ω, Real.sq_sqrt (hgap p hpK).le, mul_assoc],
      integral_const_mul, integral_complex_ofReal, integral_inv_sq_add_sq_sq hr_pos]
    push_cast; field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
  rw [greenTopologicalInvariant_def, brillouinMatsubaraMeasure_def, integral_prod_symm
    _ (brillouinMatsubaraMeasure_def ▸ integrable_greenInvariantIntegrand hH_diff
      (fun p _ ↦ TauCeti.isHermitian_pauli _) hH_unit),
    Measure.prod_restrict, integral_congr_ae hinner, integral_const_mul, ← mul_assoc]
  congr 1; · push_cast; field_simp [Real.pi_ne_zero]; ring
  · simp only [B₂, detFn, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow]; rfl

end PauliInvariant

/-! ### Two-Band Wilson–Dirac Lattice Model and Nontriviality -/

section WilsonDiracModel

/-- The two-band square-lattice Wilson–Dirac Bloch Hamiltonian
$$H_{\mathrm{WD}}(m; p_1, p_2) = \sin p_1 \, \sigma_1 + \sin p_2 \, \sigma_2 +
  (m + \cos p_1 + \cos p_2)\, \sigma_3 \in M_2(\mathbb{C})$$
with mass parameter $m \in \mathbb{R}$. -/
def wilsonDiracHamiltonian (m : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![Real.sin p.1, Real.sin p.2, m + Real.cos p.1 + Real.cos p.2]

/-- Definitional unfolding of `Matrix.wilsonDiracHamiltonian`. -/
theorem wilsonDiracHamiltonian_def (m : ℝ) (p : ℝ × ℝ) :
    wilsonDiracHamiltonian m p =
      TauCeti.pauli ![Real.sin p.1, Real.sin p.2, m + Real.cos p.1 + Real.cos p.2] := by rfl

/-- Every Wilson–Dirac Bloch Hamiltonian `Matrix.wilsonDiracHamiltonian m p` is Hermitian. -/
theorem isHermitian_wilsonDiracHamiltonian (m : ℝ) (p : ℝ × ℝ) :
    (wilsonDiracHamiltonian m p).IsHermitian := TauCeti.isHermitian_pauli _

private def wilsonR (x y : ℝ) : ℝ := Real.sqrt (1 + 2 * (1 + Real.cos x) * (1 + Real.cos y))

private def wilsonIntegrand (x y : ℝ) : ℝ :=
  (Real.cos x + Real.cos y + Real.cos x * Real.cos y) / wilsonR x y ^ 3

private def wilsonP (x y : ℝ) : ℝ :=
  ((1 + Real.cos x + Real.cos y) / wilsonR x y - 1) *
    (Real.cos x * Real.sin y / (Real.sin x ^ 2 + Real.sin y ^ 2))

private def wilsonQ (x y : ℝ) : ℝ :=
  (1 - (1 + Real.cos x + Real.cos y) / wilsonR x y) *
    (Real.sin x * Real.cos y / (Real.sin x ^ 2 + Real.sin y ^ 2))

private def wilsonQDerivFst (x y : ℝ) : ℝ :=
  (-((-Real.sin x) * wilsonR x y - (1 + Real.cos x + Real.cos y) *
      (-(Real.sin x * (1 + Real.cos y)) / wilsonR x y)) / wilsonR x y ^ 2) *
    (Real.sin x * Real.cos y / (Real.sin x ^ 2 + Real.sin y ^ 2)) +
  (1 - (1 + Real.cos x + Real.cos y) / wilsonR x y) *
    ((Real.cos x * Real.cos y * (Real.sin x ^ 2 + Real.sin y ^ 2) -
      Real.sin x * Real.cos y * (2 * Real.sin x * Real.cos x)) /
      (Real.sin x ^ 2 + Real.sin y ^ 2) ^ 2)

private def wilsonPDerivSnd (x y : ℝ) : ℝ := -wilsonQDerivFst y x

private lemma wilsonDirac_normSq_eq (x y : ℝ) :
    Real.sin x ^ 2 + Real.sin y ^ 2 + (1 + Real.cos x + Real.cos y) ^ 2 =
      1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y

private lemma one_le_wilsonR_sq (x y : ℝ) : 1 ≤ 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by
  nlinarith [Real.neg_one_le_cos x, Real.neg_one_le_cos y]

private lemma one_le_wilsonR (x y : ℝ) : 1 ≤ wilsonR x y :=
  Real.one_le_sqrt.mpr (one_le_wilsonR_sq x y)

private lemma wilsonR_sq (x y : ℝ) :
    wilsonR x y ^ 2 = 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) :=
  Real.sq_sqrt (by linarith [one_le_wilsonR_sq x y])

private lemma continuous_wilsonR : Continuous fun p : ℝ × ℝ ↦ wilsonR p.1 p.2 := by
  unfold wilsonR; fun_prop

private lemma continuous_wilsonIntegrand : Continuous fun p : ℝ × ℝ ↦ wilsonIntegrand p.1 p.2 :=
  Continuous.div (by fun_prop) (continuous_wilsonR.pow 3)
    fun p ↦ pow_ne_zero 3 (by linarith [one_le_wilsonR p.1 p.2])

private lemma intervalIntegral_two_pi_of_symm {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_symm : ∀ t, g (2 * Real.pi - t) = g t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
  have hc := (intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
    (a := (0 : ℝ)) (b := Real.pi)).symm
  simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hg_symm] at hc
  linarith [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable
    (μ := volume) 0 Real.pi) (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))]

private lemma setIntegral_torus_wilsonIntegrand :
    ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi),
      wilsonIntegrand p.1 p.2 =
    4 * ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y := by
  rw [Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ ((Measure.volume_eq_prod ℝ ℝ) ▸
    ((continuous_wilsonIntegrand.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)))]
  simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, fun x ↦
    intervalIntegral_two_pi_of_symm (g := fun y ↦ wilsonIntegrand x y)
      (continuous_wilsonIntegrand.comp ((continuous_const (y := x)).prodMk continuous_id))
      (fun y ↦ by simp [wilsonIntegrand, wilsonR, Real.cos_two_pi_sub]),
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral_two_pi_of_symm
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) continuous_wilsonIntegrand 0 Real.pi)
    (fun x ↦ by simp [wilsonIntegrand, wilsonR, Real.cos_two_pi_sub])]; ring

private lemma hasDerivAt_wilsonR_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ wilsonR t y) (-(Real.sin x * (1 + Real.cos y)) / wilsonR x y) x := by
  have hpos : 0 < 1 + 2 * (1 + Real.cos x) * (1 + Real.cos y) := by linarith [one_le_wilsonR_sq x y]
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x (((((hasDerivAt_const x (1 : ℝ)).add
    (Real.hasDerivAt_cos x)).const_mul 2).mul_const (1 + Real.cos y)).const_add 1)).congr_deriv
    (by unfold wilsonR; field_simp [hpos.ne']; ring)

private lemma sin_sq_add_sin_sq_pos {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin x ^ 2 + Real.sin y ^ 2 :=
  add_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2))

private lemma hasDerivAt_wilsonQ_fst {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ ↦ wilsonQ t y) (wilsonQDerivFst x y) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + Real.cos t + Real.cos y) (-Real.sin x) x := by
    simpa using ((hasDerivAt_const x 1).add (Real.hasDerivAt_cos x)).add_const (Real.cos y)
  have hQ1 := (hasDerivAt_const x (1 : ℝ)).sub
    (hnum.div (hasDerivAt_wilsonR_fst x y) (by linarith [one_le_wilsonR x y]))
  have hQ2 := ((Real.hasDerivAt_sin x).mul_const (Real.cos y)).div
    (((Real.hasDerivAt_sin x).pow 2).add_const (Real.sin y ^ 2)) (sin_sq_add_sin_sq_pos hx hy).ne'
  exact (hQ1.mul hQ2).congr_deriv (by unfold wilsonQDerivFst; simp; ring)

private lemma wilsonP_swap (x y : ℝ) : wilsonP y x = -wilsonQ x y := by
  dsimp only [wilsonP, wilsonQ, wilsonR]; rw [show 1 + Real.cos y + Real.cos x =
    1 + Real.cos x + Real.cos y by ring, mul_assoc 2 _ _, mul_comm (1 + Real.cos y) _,
    ← mul_assoc 2 _ _, add_comm (Real.sin y ^ 2) _]; ring

private lemma hasDerivAt_wilsonP_snd {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ ↦ wilsonP x t) (wilsonPDerivSnd x y) y := by
  rw [show (fun t : ℝ ↦ wilsonP x t) = fun t ↦ -wilsonQ t x from funext fun t ↦ wilsonP_swap t x]
  exact (hasDerivAt_wilsonQ_fst hy hx).neg

private lemma wilsonQDerivFst_sub_wilsonPDerivSnd {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) :
    wilsonQDerivFst x y - wilsonPDerivSnd x y = wilsonIntegrand x y := by
  dsimp only [wilsonPDerivSnd, wilsonQDerivFst, wilsonIntegrand]
  rw [show wilsonR y x = wilsonR x y by simp only [wilsonR]; ring_nf, add_comm (Real.sin y ^ 2)]
  field_simp [show wilsonR x y ≠ 0 by linarith [one_le_wilsonR x y],
    (sin_sq_add_sin_sq_pos hx hy).ne']
  rw [wilsonR_sq, Real.sin_sq x, Real.sin_sq y]; ring

private lemma continuousOn_wilsonQ_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonQ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
  (continuousOn_const.sub (ContinuousOn.div (by fun_prop) continuous_wilsonR.continuousOn
    fun p _ ↦ by linarith [one_le_wilsonR p.1 p.2])).mul
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      (sin_sq_add_sin_sq_pos ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩
        ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩).ne')

private lemma continuousOn_wilsonQDerivFst_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonQDerivFst p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) := by
  unfold wilsonQDerivFst wilsonR
  have hR (p : ℝ × ℝ) : Real.sqrt (1 + 2 * (1 + Real.cos p.1) * (1 + Real.cos p.2)) ≠ 0 := by
    simpa [wilsonR] using (by linarith [one_le_wilsonR p.1 p.2] : wilsonR p.1 p.2 ≠ 0)
  have hS p (hp : p ∈ Set.Icc a b ×ˢ Set.Icc a b) := (sin_sq_add_sin_sq_pos
    ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩ ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩).ne'
  fun_prop (disch := first | exact fun p _ ↦ hR p | exact fun p _ ↦ pow_ne_zero 2 (hR p) |
    exact fun p hp ↦ hS p hp | exact fun p hp ↦ pow_ne_zero 2 (hS p hp))

private lemma continuousOn_wilsonPDerivSnd_prod {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wilsonPDerivSnd p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
  ((continuousOn_wilsonQDerivFst_prod ha hb).comp continuous_swap.continuousOn
    fun _ (hp : _ ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦ ⟨hp.2, hp.1⟩).neg

private lemma wilsonQ_eq_of_sin_pos {x y : ℝ} (hS : Real.sin x ^ 2 + Real.sin y ^ 2 ≠ 0) :
    wilsonQ x y = Real.sin x * Real.cos y /
      (wilsonR x y * (wilsonR x y + (1 + Real.cos x + Real.cos y))) := by
  have hsum : wilsonR x y + (1 + Real.cos x + Real.cos y) ≠ 0 := fun h0 ↦ by
    have : wilsonR x y ^ 2 = (1 + Real.cos x + Real.cos y) ^ 2 := by
      linear_combination (wilsonR x y - (1 + Real.cos x + Real.cos y)) * h0
    linarith [wilsonR_sq x y, wilsonDirac_normSq_eq x y,
      lt_of_le_of_ne (by positivity : 0 ≤ Real.sin x ^ 2 + Real.sin y ^ 2) hS.symm]
  dsimp only [wilsonQ]; field_simp [show wilsonR x y ≠ 0 by linarith [one_le_wilsonR x y], hS, hsum]
  linear_combination Real.sin x * Real.cos y * (wilsonR_sq x y - wilsonDirac_normSq_eq x y)

private lemma abs_wilsonQ_le_of_sin_eq {u y ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.pi / 4))
    (hsin_eq : Real.sin u = Real.sin ε) (hd3 : 0 ≤ 1 + Real.cos u + Real.cos y) :
    |wilsonQ u y| ≤ ε := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
  have hden1 : 1 ≤ |wilsonR u y * (wilsonR u y + (1 + Real.cos u + Real.cos y))| :=
    (one_le_mul_of_one_le_of_one_le (one_le_wilsonR u y)
      (by linarith [one_le_wilsonR u y])).trans (le_abs_self _)
  rw [wilsonQ_eq_of_sin_pos (by rw [hsin_eq]; positivity), abs_div, abs_mul, hsin_eq]
  exact ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y)
    (abs_nonneg _)) one_pos hden1).trans_eq (by simp [abs_of_pos hsin])).trans (Real.sin_le hε.1.le)

private lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hc := Real.cos_two_mul' (u / 2); rw [two_mul, add_halves] at hc
  linarith [Real.sin_sq_add_cos_sq (u / 2),
    show Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 from sq_le_sq.mpr Real.abs_sin_le_abs]

private lemma half_mul_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) : u / 2 ≤ Real.sin u :=
  ((mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    [Real.pi_le_four] : (1 / 2 : ℝ) ≤ 2 / Real.pi) hu0).trans' (by linarith)).trans
    (Real.mul_le_sin hu0 hu1)

private lemma abs_wilsonQ_pi_sub_eps_right_add_le {ε t : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.pi / 4))
    (ht : t ∈ Set.Icc ε (Real.pi / 2)) :
    |wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / (ε ^ 2 + t ^ 2)| ≤ 24 * ε := by
  have hε0 := hε.1; have ht0 := hε0.trans_le ht.1
  have hε_le : ε ≤ Real.pi / 2 := by linarith [hε.2, Real.pi_pos]
  have hsε0 := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [hε.2, Real.pi_pos])
  set D : ℝ := ε ^ 2 + t ^ 2; set S : ℝ := Real.sin ε ^ 2 + Real.sin t ^ 2
  obtain ⟨hS_pos, hD_pos⟩ : 0 < S ∧ 0 < D := ⟨by positivity, by positivity⟩
  have hS_lb : D / 4 ≤ S := by
    linarith [pow_le_pow_left₀ (by positivity) (half_mul_le_sin hε0.le hε_le) 2,
      pow_le_pow_left₀ (by positivity) (half_mul_le_sin ht0.le ht.2) 2]
  let R := wilsonR (Real.pi - ε) (Real.pi - t)
  have hR1 := one_le_wilsonR (Real.pi - ε) (Real.pi - t)
  have h1ct : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hR_sub_one : R - 1 ≤ D := by
    have hR_sq : R ^ 2 = 1 + 2 * (1 - Real.cos ε) * (1 - Real.cos t) := by
      dsimp only [R]; rw [wilsonR_sq, Real.cos_pi_sub, Real.cos_pi_sub]; ring
    nlinarith [mul_le_mul (by linarith [one_sub_cos_le_half_sq ε] : 2 * (1 - Real.cos ε) ≤ ε ^ 2)
      (one_sub_cos_le_half_sq t) h1ct (sq_nonneg ε), sq_nonneg t, sq_nonneg ε,
      (show t ^ 2 ≤ 4 by nlinarith [ht.2, Real.pi_le_four])]
  let α : ℝ := ((1 - Real.cos ε) + (1 - Real.cos t) + (R - 1)) / R
  obtain ⟨hα0, hα_le⟩ : 0 ≤ α ∧ α ≤ 2 * D :=
    ⟨div_nonneg (by linarith [sub_nonneg.mpr (Real.cos_le_one ε)]) (by linarith),
      (div_le_self (by linarith [sub_nonneg.mpr (Real.cos_le_one ε)]) hR1).trans
        (by linarith [one_sub_cos_le_half_sq ε, one_sub_cos_le_half_sq t])⟩
  rw [show wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / D = α * (Real.sin ε * Real.cos t / S) +
      2 * (ε / D - Real.sin ε * Real.cos t / S) by
    dsimp only [α, wilsonQ, R, D, S]
    rw [Real.sin_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_sub]
    field_simp [show wilsonR (Real.pi - ε) (Real.pi - t) ≠ 0 by linarith, hS_pos.ne']; ring]
  have hterm1 : |α * (Real.sin ε * Real.cos t / S)| ≤ 8 * ε := by
    rw [abs_mul, abs_of_nonneg hα0, abs_div, abs_mul, abs_of_pos hsε0, abs_of_pos hS_pos,
      ← mul_div_assoc]
    exact (div_le_div₀ (by positivity) (mul_le_mul hα_le (mul_le_mul (Real.sin_le hε0.le)
      (Real.abs_cos_le_one t) (abs_nonneg _) hε0.le) (by positivity) (by positivity))
      (div_pos hD_pos (by norm_num)) hS_lb).trans_eq (by field_simp [hD_pos.ne']; ring)
  have hsin_cube (u : ℝ) (hu0 : 0 ≤ u) : u - Real.sin u ≤ u ^ 3 / 4 := (eq_or_lt_of_le hu0).elim
    (by rintro rfl; simp) fun hu ↦ by linarith [Real.sin_gt_sub_cube hu, pow_nonneg hu.le 3]
  have hterm2 : |2 * (ε / D - Real.sin ε * Real.cos t / S)| ≤ 16 * ε := by
    have hsq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
        0 ≤ u ^ 2 - Real.sin u ^ 2 ∧ u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 2 :=
      have hsu := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
      ⟨sub_nonneg.mpr (pow_le_pow_left₀ hsu (Real.sin_le hu0) 2), by
        nlinarith [mul_le_mul (hsin_cube u hu0) (add_le_add_left (Real.sin_le hu0) u)
          (add_nonneg hsu hu0) (by positivity)]⟩
    obtain ⟨hDS0, hDS1⟩ : 0 ≤ D - S ∧ D - S ≤ D ^ 2 / 2 :=
      ⟨by linarith [(hsq hε0.le hε_le).1, (hsq ht0.le ht.2).1],
       by nlinarith [(hsq hε0.le hε_le).2, (hsq ht0.le ht.2).2, sq_nonneg ε, sq_nonneg t]⟩
    obtain ⟨hA0, hA1⟩ : 0 ≤ ε - Real.sin ε * Real.cos t ∧ ε - Real.sin ε * Real.cos t ≤ ε * D :=
      ⟨by nlinarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε0, ht.1, Real.pi_pos], ht.2⟩,
         Real.cos_le_one t, Real.sin_le hε0.le, hsε0.le],
       by nlinarith [mul_le_mul (Real.sin_le hε0.le) (one_sub_cos_le_half_sq t) h1ct hε0.le,
         hsin_cube ε hε0.le, sq_nonneg ε, sq_nonneg t]⟩
    rw [show ε / D - Real.sin ε * Real.cos t / S = (D * (ε - Real.sin ε * Real.cos t) -
        ε * (D - S)) / (D * S) by field_simp [hD_pos.ne', hS_pos.ne']; ring, abs_mul, abs_div,
      abs_of_pos two_pos, abs_of_pos (mul_pos hD_pos hS_pos)]
    exact (mul_le_mul_of_nonneg_left ((div_le_div₀ (by positivity) ((abs_sub _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg hD_pos.le hA0), abs_of_nonneg (mul_nonneg hε0.le hDS0)]
      nlinarith [mul_le_mul_of_nonneg_left hA1 hD_pos.le, mul_le_mul_of_nonneg_left hDS1 hε0.le]))
      (by positivity) (by nlinarith : D ^ 2 / 4 ≤ D * S)).trans_eq
      (show (3 / 2 * ε * D ^ 2) / (D ^ 2 / 4) = 6 * ε by field_simp [hD_pos.ne']; ring))
      two_pos.le).trans (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

private lemma tendsto_integral_atan_eps :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2)) =
      2 * (Real.arctan ((Real.pi / 2) / ε) - Real.arctan 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hderiv t (_ : t ∈ Set.uIcc ε (Real.pi / 2)) :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan (s / ε)) (2 * ε / (ε ^ 2 + t ^ 2)) t := by
      have h0 := ((Real.hasDerivAt_arctan' (t / ε)).comp t
        ((hasDerivAt_id' t).div_const ε)).const_mul 2
      exact h0.congr_deriv (by field_simp [hε.ne', (by positivity : 0 < ε ^ 2 + t ^ 2).ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ 2 * Real.arctan (s / ε))
      hderiv ((continuous_const.div (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _),
      div_self hε.ne']; ring
  have hatan : Tendsto (fun ε : ℝ ↦ Real.arctan ((Real.pi / 2) / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.const_mul_atTop Real.pi_div_two_pos tendsto_inv_nhdsGT_zero)
  rw [tendsto_congr' heq]; convert ((hatan.sub (tendsto_const_nhds
    (x := Real.arctan 1))).const_mul 2) using 2; rw [Real.arctan_one]; ring

private lemma tendsto_linear_nhdsGT_zero (c : ℝ) : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((continuousAt_id (x := (0 : ℝ))).const_mul c).tendsto.mono_left nhdsWithin_le_nhds

private lemma intervalIntegrable_wilsonQ_snd {x a b c d : ℝ} (ha : 0 < a) (hb : b < Real.pi)
    (hx : x ∈ Set.Icc a b) (hcd : c ≤ d) (hc : a ≤ c) (hd : d ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ wilsonQ x y) volume c d :=
  ((continuousOn_wilsonQ_prod ha hb).comp (Continuous.prodMk_right x).continuousOn fun _
    (hy : _ ∈ Set.Icc c d) ↦ ⟨hx, ⟨hc.trans hy.1, hy.2.trans hd⟩⟩).intervalIntegrable_of_Icc hcd

private lemma tendsto_integral_eps_le {f : ℝ → ℝ → ℝ} (b : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ε ∈ Set.Ioo 0 (Real.pi / 4), ε ≤ b ε ∧ b ε - ε ≤ Real.pi)
    (hf : ∀ ε ∈ Set.Ioo 0 (Real.pi / 4), ∀ y ∈ Set.Ioc ε (b ε), ‖f ε y‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..(b ε), f ε y) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_linear_nhdsGT_zero (C * Real.pi))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
  obtain ⟨hle, hsub⟩ := hb ε hε
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
    hf ε hε y (Set.uIoc_of_le hle ▸ hy)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  nlinarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hε.1.le), hε.1]

private lemma tendsto_integral_wilsonQ_pi_sub_eps :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y)
      (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
  have hsplit : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y) =
      (∫ y in ε..(Real.pi / 2), wilsonQ (Real.pi - ε) y) -
      (∫ t in ε..(Real.pi / 2), 2 * ε / (ε ^ 2 + t ^ 2)) +
      (∫ t in ε..(Real.pi / 2),
        (wilsonQ (Real.pi - ε) (Real.pi - t) + 2 * ε / (ε ^ 2 + t ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    have hε0 := hε.1; have hle : ε ≤ Real.pi - ε := by linarith [hε.2]
    have hlt : Real.pi - ε < Real.pi := sub_lt_self Real.pi hε0
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ wilsonQ (Real.pi - ε) (Real.pi - t))
        volume ε (Real.pi / 2) := ((continuousOn_wilsonQ_prod hε0 hlt).comp
      (by fun_prop : Continuous fun t : ℝ ↦ (Real.pi - ε, Real.pi - t)).continuousOn fun t
      (ht : t ∈ Set.Icc ε (Real.pi / 2)) ↦ ⟨⟨hle, le_rfl⟩, ⟨by linarith [ht.2, hε.2],
        by linarith [ht.1]⟩⟩).intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * ε / (ε ^ 2 + t ^ 2)) volume ε (Real.pi / 2) :=
      (continuous_const.div (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _
    have hrefl := (intervalIntegral.integral_comp_sub_left (fun y ↦ wilsonQ (Real.pi - ε) y)
      Real.pi (a := ε) (b := Real.pi / 2)).symm
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hrefl
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := ε) (b := Real.pi / 2)
      (c := Real.pi - ε) (intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hle, le_rfl⟩ (by linarith)
        le_rfl (by linarith)) (intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hle, le_rfl⟩
        (by linarith) (by linarith) le_rfl), hrefl, intervalIntegral.integral_add hint1 hint2]; ring
  rw [tendsto_congr' hsplit]
  simpa using ((tendsto_integral_eps_le (f := fun ε y ↦ wilsonQ (Real.pi - ε) y)
    (fun _ ↦ Real.pi / 2) zero_le_one (fun _ hε ↦ ⟨by linarith [hε.1, hε.2],
      by linarith [hε.1, hε.2]⟩) fun ε hε y hy ↦ by
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, hε.1, Real.pi_pos], hy.2⟩
      simpa [Real.norm_eq_abs] using abs_wilsonQ_le_of_sin_eq hε (Real.sin_pi_sub ε)
        (by rw [Real.cos_pi_sub]; linarith [Real.cos_le_one ε])).sub tendsto_integral_atan_eps).add
    (tendsto_integral_eps_le (fun _ ↦ Real.pi / 2) (C := (24 : ℝ)) (by norm_num)
      (fun _ hε ↦ ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩) fun ε hε t ht ↦ by
        simpa [Real.norm_eq_abs] using abs_wilsonQ_pi_sub_eps_right_add_le hε ⟨ht.1.le, ht.2⟩)

private lemma norm_sub_intervalIntegral_eps_le {g : ℝ → ℝ} (hg : Continuous g) {C ε : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ‖g t‖ ≤ C) (hε0 : 0 < ε) (h4ε : 4 * ε < Real.pi) :
    ‖(∫ t in ε..(Real.pi - ε), g t) - (∫ t in (0 : ℝ)..Real.pi, g t)‖ ≤ 2 * C * ε := by
  have hb a b (hab : a ≤ b) (hlen : b - a = ε) (ha : 0 ≤ a) (hb' : b ≤ Real.pi) :
      ‖∫ t in a..b, g t‖ ≤ C * ε := (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hC t (Set.uIoc_of_le hab ▸ ht |> fun h ↦ ⟨ha.trans h.1.le, h.2.trans hb'⟩)).trans_eq
    (by rw [hlen, abs_of_pos hε0])
  have hi a b := hg.intervalIntegrable (μ := volume) a b
  have heq : (∫ t in ε..(Real.pi - ε), g t) - (∫ t in (0 : ℝ)..Real.pi, g t) =
      -(∫ t in (0 : ℝ)..ε, g t) - (∫ t in (Real.pi - ε)..Real.pi, g t) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε (Real.pi - ε)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi - ε))
        (hi (Real.pi - ε) Real.pi)]
  rw [heq]; exact (norm_sub_le _ _).trans (by
    rw [norm_neg]
    linarith [hb 0 ε hε0.le (sub_zero ε) le_rfl (by linarith),
      hb (Real.pi - ε) Real.pi (by linarith) (by ring) (by linarith) le_rfl])

private lemma integral_quarter_torus_wilsonIntegrand :
    (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y) = -Real.pi := by
  have hpi := Real.pi_pos
  have hlim_lhs : Tendsto (fun ε : ℝ ↦
        ∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y)) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuous_wilsonIntegrand.continuousOn (s := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi))
    let B₀ : ℝ := max B 0
    have hB₀ x (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) y (hy : y ∈ Set.Icc (0 : ℝ) Real.pi) :
        ‖wilsonIntegrand x y‖ ≤ B₀ := (hB (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_linear_nhdsGT_zero (4 * Real.pi * B₀))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    have hε0 := hε.1; have h4ε : 4 * ε < Real.pi := by linarith [hε.2]
    have hc a b : Continuous fun x ↦ ∫ y in a..b, wilsonIntegrand x y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) continuous_wilsonIntegrand a b
    have hout := norm_sub_intervalIntegral_eps_le (hc ε (Real.pi - ε)) (C := Real.pi * B₀)
      (fun x hx ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hB₀ x hx y (by
        rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        ).trans (by rw [abs_of_nonneg (by linarith)]; nlinarith [le_max_right B 0])) hε0 h4ε
    have hmid : ‖(∫ x in (0 : ℝ)..Real.pi, ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y) -
        (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, wilsonIntegrand x y)‖ ≤
        2 * Real.pi * B₀ * ε := by
      rw [← intervalIntegral.integral_sub ((hc ε _).intervalIntegrable 0 Real.pi)
        ((hc 0 _).intervalIntegrable 0 Real.pi)]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        norm_sub_intervalIntegral_eps_le (continuous_wilsonIntegrand.comp
          (Continuous.prodMk_right x)) (hB₀ x (Set.Ioc_subset_Icc_self
          (Set.uIoc_of_le hpi.le ▸ hx))) hε0 h4ε).trans_eq (by rw [sub_zero, abs_of_pos hpi]; ring)
    rw [← sub_add_sub_cancel _ (∫ x in (0 : ℝ)..Real.pi, ∫ y in ε..(Real.pi - ε),
      wilsonIntegrand x y) _]; exact (norm_add_le _ _).trans (by linarith)
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
        ∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y)
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), wilsonIntegrand x y) = 2 *
          ((∫ y in ε..(Real.pi - ε), wilsonQ (Real.pi - ε) y) -
            (∫ y in ε..(Real.pi - ε), wilsonQ ε y)) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      have hε0 := hε.1; have hε_le : ε ≤ Real.pi - ε := by linarith [hε0, hε.2]
      have hlt : Real.pi - ε < Real.pi := sub_lt_self Real.pi hε0
      let S := Set.Icc ε (Real.pi - ε)
      have hsub {z} (hz : z ∈ Set.uIcc ε (Real.pi - ε)) : z ∈ S := by
        rwa [Set.uIcc_of_le hε_le] at hz
      have hmem {z} (hz : z ∈ S) : z ∈ Set.Ioo 0 Real.pi :=
        ⟨by linarith [hz.1, hε0], by linarith [hz.2, hε0]⟩
      let μE : Measure ℝ := volume.restrict (Set.Ioc ε (Real.pi - ε))
      have hOn {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (S ×ˢ S)) : Integrable g (μE.prod μE) := by
        rw [Measure.prod_restrict]
        exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hPc := continuousOn_wilsonPDerivSnd_prod hε0 hlt; have hP_int_on := hOn hPc
      have hInt (g : ℝ → ℝ → ℝ) (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (S ×ˢ S)) y
          (hy : y ∈ S) : IntervalIntegrable (fun x ↦ g x y) volume ε (Real.pi - ε) :=
        (hg.comp (Continuous.prodMk_left y).continuousOn fun _ (hx : _ ∈ S) ↦
          ⟨hx, hy⟩).intervalIntegrable_of_Icc hε_le
      have hP_int x (hx : x ∈ S) := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ wilsonP x y) (a := ε) (b := Real.pi - ε)
        (fun y hy ↦ hasDerivAt_wilsonP_snd (hmem hx) (hmem (hsub hy)))
        ((hPc.comp (Continuous.prodMk_right x).continuousOn fun _ (hy : _ ∈ S) ↦
          ⟨hx, hy⟩).intervalIntegrable_of_Icc hε_le)
      have hinner_id y (hy : y ∈ S) : (∫ x in ε..(Real.pi - ε), wilsonIntegrand x y) =
          (wilsonQ (Real.pi - ε) y - wilsonQ ε y) -
          (∫ x in ε..(Real.pi - ε), wilsonPDerivSnd x y) := by
        have hQ := hInt wilsonQDerivFst (continuousOn_wilsonQDerivFst_prod hε0 hlt) y hy
        rw [intervalIntegral.integral_congr (fun x hx ↦ (wilsonQDerivFst_sub_wilsonPDerivSnd
            (hmem (hsub hx)) (hmem hy)).symm), intervalIntegral.integral_sub
            hQ (hInt wilsonPDerivSnd hPc y hy), intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x ↦ wilsonQ x y) (a := ε) (b := Real.pi - ε) (fun x hx ↦
              hasDerivAt_wilsonQ_fst (hmem (hsub hx)) (hmem hy)) hQ]
      have hQ1 := intervalIntegrable_wilsonQ_snd hε0 hlt ⟨hε_le, le_rfl⟩ hε_le le_rfl le_rfl
      have hQ2 := intervalIntegrable_wilsonQ_snd hε0 hlt ⟨le_rfl, hε_le⟩ hε_le le_rfl le_rfl
      have hswap {g : ℝ × ℝ → ℝ} (hg : Integrable g (μE.prod μE)) :
          (∫ x in ε..(Real.pi - ε), ∫ y in ε..(Real.pi - ε), g (x, y)) =
            ∫ y in ε..(Real.pi - ε), ∫ x in ε..(Real.pi - ε), g (x, y) := by
        simp_rw [intervalIntegral.integral_of_le hε_le]; exact integral_integral_swap hg
      rw [hswap (hOn continuous_wilsonIntegrand.continuousOn), intervalIntegral.integral_congr
          (fun y hy ↦ hinner_id y (hsub hy)), intervalIntegral.integral_sub (hQ1.sub hQ2) (by
            simp_rw [intervalIntegral.integral_of_le hε_le,
              intervalIntegrable_iff_integrableOn_Ioc_of_le hε_le]
            exact hP_int_on.integral_prod_right),
        ← hswap hP_int_on, intervalIntegral.integral_congr (fun x hx ↦ hP_int x (hsub hx))]
      simp_rw [wilsonP_swap, show ∀ x, -wilsonQ (Real.pi - ε) x - -wilsonQ ε x =
        wilsonQ ε x - wilsonQ (Real.pi - ε) x by intro; ring]
      rw [intervalIntegral.integral_sub hQ1 hQ2, intervalIntegral.integral_sub hQ2 hQ1]; ring
    rw [tendsto_congr' heq]
    convert ((tendsto_integral_wilsonQ_pi_sub_eps.sub (tendsto_integral_eps_le
      (f := fun ε y ↦ wilsonQ ε y) (fun ε ↦ Real.pi - ε) zero_le_one
      (fun _ hε ↦ ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩) fun ε hε y _ ↦ by
        have hce := Real.cos_pos_of_mem_Ioo (x := ε)
          ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
        simpa [Real.norm_eq_abs] using abs_wilsonQ_le_of_sin_eq hε rfl
          (by linarith [Real.neg_one_le_cos y]))).const_mul 2) using 1; congr 1; ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Nontriviality on the two-band Wilson–Dirac model.** At mass $m = 1$, the
(2+1)-dimensional Matsubara Green's-function topological invariant of
`Matrix.wilsonDiracHamiltonian 1` equals $1$. -/
theorem greenTopologicalInvariant_wilsonDirac_one :
    greenTopologicalInvariant (wilsonDiracHamiltonian 1) = 1 := by
  let d₁ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1; let d₂ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.2
  let d₃ : ℝ × ℝ → ℝ := fun p ↦ 1 + Real.cos p.1 + Real.cos p.2
  have hd₁ : ContDiff ℝ 1 d₁ := Real.contDiff_sin.comp contDiff_fst
  have hd₂ : ContDiff ℝ 1 d₂ := Real.contDiff_sin.comp contDiff_snd
  have hd₃ : ContDiff ℝ 1 d₃ := (contDiff_const.add
    (Real.contDiff_cos.comp contDiff_fst)).add (Real.contDiff_cos.comp contDiff_snd)
  change greenTopologicalInvariant (fun p ↦ TauCeti.pauli ![d₁ p, d₂ p, d₃ p]) = 1
  rw [greenTopologicalInvariant_pauli hd₁ hd₂ hd₃ (fun p _ ↦ by
    dsimp [d₁, d₂, d₃]; rw [wilsonDirac_normSq_eq]; linarith [one_le_wilsonR_sq p.1 p.2])]
  trans ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ
      Set.Ioc (0 : ℝ) (2 * Real.pi), ((wilsonIntegrand p.1 p.2 : ℝ) : ℂ)
  · congr 1; refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ ↦ ?_
    have hd3x : deriv (fun x ↦ d₃ (x, p.2)) p.1 = -Real.sin p.1 :=
      (((hasDerivAt_const p.1 (1 : ℝ)).add (Real.hasDerivAt_cos p.1)).add_const
        (Real.cos p.2)).deriv.trans (zero_add _)
    rw [(Real.hasDerivAt_sin p.1).deriv, deriv_const p.2 (Real.sin p.1),
      deriv_const p.1 (Real.sin p.2), (Real.hasDerivAt_sin p.2).deriv, hd3x,
      ((Real.hasDerivAt_cos p.2).const_add (1 + Real.cos p.1)).deriv]
    dsimp only [d₁, d₂, d₃, wilsonIntegrand, wilsonR]; norm_cast
    rw [Nat.cast_mul, Nat.cast_zero, show (0 : ℝ) * 0 = 0 from mul_zero 0, wilsonDirac_normSq_eq]
    congr 1; linear_combination
      Real.cos p.2 * Real.sin_sq_add_cos_sq p.1 + Real.cos p.1 * Real.sin_sq_add_cos_sq p.2
  · rw [integral_complex_ofReal, setIntegral_torus_wilsonIntegrand,
      integral_quarter_torus_wilsonIntegrand]; push_cast; field_simp [Real.pi_ne_zero]

/-- **Existence of a nontrivial two-band Pauli Hamiltonian.** There exist $C^1$ real-valued
functions $d_1, d_2, d_3 : \mathbb{R}^2 \to \mathbb{R}$ with $d_1(p)^2 + d_2(p)^2 + d_3(p)^2 > 0$
everywhere such that `greenTopologicalInvariant (fun p ↦ TauCeti.pauli ![d₁ p, d₂ p, d₃ p]) ≠ 0`. -/
theorem exists_pauli_greenTopologicalInvariant_ne_zero :
    ∃ (d₁ d₂ d₃ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 d₁ ∧ ContDiff ℝ 1 d₂ ∧ ContDiff ℝ 1 d₃ ∧
      (∀ p, 0 < d₁ p ^ 2 + d₂ p ^ 2 + d₃ p ^ 2) ∧
      greenTopologicalInvariant (fun p ↦ TauCeti.pauli ![d₁ p, d₂ p, d₃ p]) ≠ 0 :=
  ⟨fun p ↦ Real.sin p.1, fun p ↦ Real.sin p.2, fun p ↦ 1 + Real.cos p.1 + Real.cos p.2,
    Real.contDiff_sin.comp contDiff_fst, Real.contDiff_sin.comp contDiff_snd,
    (contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
      (Real.contDiff_cos.comp contDiff_snd),
    fun p ↦ by rw [wilsonDirac_normSq_eq]; linarith [one_le_wilsonR_sq p.1 p.2], by
      change greenTopologicalInvariant (wilsonDiracHamiltonian 1) ≠ 0
      rw [greenTopologicalInvariant_wilsonDirac_one]; exact one_ne_zero⟩

end WilsonDiracModel

section HomotopyInvariance

private def smoothClamp (t : ℝ) : ℝ := Real.sin (Real.pi / 2 * t) ^ 2

private lemma smoothClamp_mem (t : ℝ) : smoothClamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

private lemma contDiff_smoothClamp : ContDiff ℝ 2 smoothClamp :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

private def wrap2Pi (x : ℝ) : ℝ := x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

private lemma wrap2Pi_mem (x : ℝ) : wrap2Pi x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  dsimp only [wrap2Pi]
  exact ⟨by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]⟩

private lemma shift_period_one {α : Type*} {g : ℝ → α}
    (hp : ∀ x, g (x + 2 * Real.pi) = g x) (x : ℝ) : g x = g (wrap2Pi x) := by
  have h (n : ℤ) : ∀ u : ℝ, g (u + n * (2 * Real.pi)) = g u := Int.induction_on n (by simp)
    (fun k ih u ↦ by rw [show u + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = u + (k : ℤ) *
      (2 * Real.pi) + 2 * Real.pi by push_cast; ring, hp, ih])
    (fun k ih u ↦ by
      have hk := ih (u - 2 * Real.pi); rw [Int.cast_neg, Int.cast_natCast] at hk
      rw [show u + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) = u - 2 * Real.pi +
        -(k : ℝ) * (2 * Real.pi) by push_cast; ring, hk, ← hp (u - 2 * Real.pi), sub_add_cancel])
  simpa [wrap2Pi] using h ⌊x / (2 * Real.pi)⌋ (wrap2Pi x)

private lemma shift_period_eq {α : Type*} {f : ℝ × ℝ → α}
    (hp₁ : ∀ p₁ p₂, f (p₁ + 2 * Real.pi, p₂) = f (p₁, p₂))
    (hp₂ : ∀ p₁ p₂, f (p₁, p₂ + 2 * Real.pi) = f (p₁, p₂)) (p : ℝ × ℝ) :
    f p = f (wrap2Pi p.1, wrap2Pi p.2) :=
  (shift_period_one (g := fun x ↦ f (x, p.2)) (hp₁ · p.2) p.1).trans
    (shift_period_one (g := fun y ↦ f (wrap2Pi p.1, y)) (hp₂ (wrap2Pi p.1)) p.2)

private lemma matrix_of_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ) :
    Matrix.of M = ∑ i : ι, ∑ j : ι, M i j • (Matrix.single i j (1 : ℂ) : Matrix ι ι ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of M)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    ext a b; simp [Matrix.single_apply]

private lemma hasDerivAt_matrix_of {ι : Type*} [Finite ι] {f : ℝ → ι → ι → ℂ} {f' : ι → ι → ℂ}
    {u₀ : ℝ} (hf : ∀ i j, HasDerivAt (fun u ↦ f u i j) (f' i j) u₀) :
    HasDerivAt (fun u ↦ Matrix.of (f u)) (Matrix.of f') u₀ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [show (fun u ↦ Matrix.of (f u)) = fun u ↦ ∑ i : ι, ∑ j : ι, f u i j •
    (Matrix.single i j (1 : ℂ) : Matrix ι ι ℂ) from funext fun u ↦ matrix_of_eq_sum _,
    matrix_of_eq_sum]
  simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasDerivAt.fun_sum
    fun j (_ : j ∈ Finset.univ) ↦ (hf i j).smul_const (Matrix.single i j (1 : ℂ) : Matrix ι ι ℂ)

private lemma hasDerivAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} {u₀ : ℝ}
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun u ↦ A u i j))
    (hA_deriv : HasDerivAt A A' u₀) (hAu : IsUnit (A u₀)) :
    HasDerivAt (fun u ↦ (A u)⁻¹) (-(A u₀)⁻¹ * A' * (A u₀)⁻¹) u₀ := by
  have hA_c1 : ContDiff ℝ 1 A := by
    rw [show A = fun u ↦ ∑ i : ι, ∑ j : ι, A u i j • (Matrix.single i j (1 : ℂ) : Matrix ι ι ℂ)
      from funext fun u ↦ matrix_of_eq_sum _]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hA_diff i j).smul contDiff_const
  have hinv_diff : DifferentiableAt ℝ (fun u ↦ (A u)⁻¹) u₀ := by
    simpa [Matrix.nonsing_inv_eq_ringInverse] using
      (hA_c1.contDiffAt.inverse hAu).differentiableAt one_ne_zero
  have h_eq : (fun _ : ℝ ↦ (1 : Matrix ι ι ℂ)) =ᶠ[𝓝 u₀] fun u ↦ A u * (A u)⁻¹ := by
    filter_upwards [hA_c1.continuous.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hAu)]
      with u ⟨v, hv⟩
    rw [← hv, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]; exact v.mul_inv.symm
  obtain ⟨v, hv⟩ := hAu; have h1 : (A u₀)⁻¹ * A u₀ = 1 := by
    rw [← hv, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]; exact v.inv_mul
  have hmul := congr_arg ((A u₀)⁻¹ * ·) (((hA_deriv.mul hinv_diff.hasDerivAt).congr_of_eventuallyEq
    h_eq).unique (hasDerivAt_const u₀ (1 : Matrix ι ι ℂ)))
  simp only [mul_add, ← Matrix.mul_assoc, h1, Matrix.one_mul, mul_zero] at hmul
  exact (by rw [eq_neg_of_add_eq_zero_right hmul]; simp [Matrix.mul_assoc] :
    deriv (fun u ↦ (A u)⁻¹) u₀ = -(A u₀)⁻¹ * A' * (A u₀)⁻¹) ▸ hinv_diff.hasDerivAt

private lemma deriv_comp_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : Differentiable ℝ g) {L : ℝ → E} {v : E} {u₀ : ℝ}
    (hL : HasDerivAt L v u₀) : deriv (fun u ↦ g (L u)) u₀ = fderiv ℝ g (L u₀) v :=
  ((hg (L u₀)).hasFDerivAt.comp_hasDerivAt u₀ hL).deriv

private lemma deriv_swap_eq_of_contDiff {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) (u₀ v₀ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ g (u, v)) v₀) u₀ =
      deriv (fun v ↦ deriv (fun u ↦ g (u, v)) u₀) v₀ := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
  have hgd := hg.differentiable (by decide)
  simp_rw [show ∀ a, deriv (fun v ↦ g (a, v)) v₀ = fderiv ℝ g (a, v₀) (0, 1) from fun a ↦
      deriv_comp_pt hgd ((hasDerivAt_const v₀ a).prodMk (hasDerivAt_id v₀)),
    show ∀ b, deriv (fun u ↦ g (u, b)) u₀ = fderiv ℝ g (u₀, b) (1, 0) from fun b ↦
      deriv_comp_pt hgd ((hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ b))]
  have hd1 : HasDerivAt (fun u ↦ fderiv ℝ g (u, v₀) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (u₀, v₀) (1, 0) (0, 1)) u₀ := by
    simpa using (((hg1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp u₀
      ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const v₀ u₀))).clm_apply
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) u₀)).hasDerivAt
  have hd2 : HasDerivAt (fun v ↦ fderiv ℝ g (u₀, v) (1, 0))
      (fderiv ℝ (fderiv ℝ g) (u₀, v₀) (0, 1) (1, 0)) v₀ := by
    simpa using (((hg1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp v₀
      ((hasFDerivAt_const u₀ v₀).prodMk (hasFDerivAt_id v₀))).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) v₀)).hasDerivAt
  rw [hd1.deriv, hd2.deriv]; exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiff_partial_three {n : ℕ} {g : ℝ × ℝ × ℝ → ℂ} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ g (u, q.2)) q.1) ∧
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ g (q.1, (x, q.2.2))) q.2.1) ∧
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ g (q.1, (q.2.1, y))) q.2.2) :=
  have hgd := hg.differentiable (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0)
  have mk v {F : ℝ × ℝ × ℝ → ℂ} (h : ∀ q, F q = fderiv ℝ g q v) : ContDiff ℝ n F :=
    funext h ▸ (contDiff_succ_iff_fderiv.mp hg).2.2.clm_apply contDiff_const
  ⟨mk (1, 0, 0) fun q ↦ deriv_comp_pt hgd ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)),
   mk (0, 1, 0) fun q ↦ deriv_comp_pt hgd
     ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))),
   mk (0, 0, 1) fun q ↦ deriv_comp_pt hgd
     ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))⟩

private lemma divergence_identity_trace {ι : Type*} [Fintype ι]
    (Xs X0 X1 X2 dXs0 dXs1 dXs2 dX0s dX1s dX2s dX10 dX20 dX21 dX01 dX02 dX12 : Matrix ι ι ℂ)
    (h0s : dX0s - dXs0 = X0 * Xs - Xs * X0) (h1s : dX1s - dXs1 = X1 * Xs - Xs * X1)
    (h2s : dX2s - dXs2 = X2 * Xs - Xs * X2) (h21 : dX21 - dX12 = X2 * X1 - X1 * X2)
    (h02 : dX02 - dX20 = X0 * X2 - X2 * X0) (h10 : dX10 - dX01 = X1 * X0 - X0 * X1) :
    3 * (dX0s * (X1 * X2 - X2 * X1) + X0 * (dX1s * X2 - X2 * dX1s) +
        X0 * (X1 * dX2s - dX2s * X1)).trace =
      3 * (dXs0 * (X1 * X2 - X2 * X1) + Xs * (dX10 * X2 - X2 * dX10) +
        Xs * (X1 * dX20 - dX20 * X1)).trace +
      3 * (dXs1 * (X2 * X0 - X0 * X2) + Xs * (dX21 * X0 - X0 * dX21) +
        Xs * (X2 * dX01 - dX01 * X2)).trace +
      3 * (dXs2 * (X0 * X1 - X1 * X0) + Xs * (dX02 * X1 - X1 * dX02) +
        Xs * (X0 * dX12 - dX12 * X0)).trace := by
  rw [sub_eq_iff_eq_add.mp h0s, sub_eq_iff_eq_add.mp h1s, sub_eq_iff_eq_add.mp h2s,
    sub_eq_iff_eq_add.mp h21, sub_eq_iff_eq_add.mp h02, sub_eq_iff_eq_add.mp h10]
  have hjac : (Xs * (X0 * (X1 * X2 - X2 * X1) - (X1 * X2 - X2 * X1) * X0 +
      (X1 * (X2 * X0 - X0 * X2) - (X2 * X0 - X0 * X2) * X1) +
      (X2 * (X0 * X1 - X1 * X0) - (X0 * X1 - X1 * X0) * X2))).trace = 0 := by
    rw [show X0 * (X1 * X2 - X2 * X1) - (X1 * X2 - X2 * X1) * X0 + (X1 * (X2 * X0 - X0 * X2) -
      (X2 * X0 - X0 * X2) * X1) + (X2 * (X0 * X1 - X1 * X0) - (X0 * X1 - X1 * X0) * X2) = 0 by
      noncomm_ring, mul_zero, Matrix.trace_zero]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, ← Matrix.mul_assoc] at hjac ⊢
  have cyc : ∀ A B C : Matrix ι ι ℂ, (A * B * C).trace = (C * A * B).trace := Matrix.trace_mul_cycle
  simp only [cyc X0 dXs1 X2, cyc X2 X0 dXs1, cyc X0 X2 dXs1, cyc X0 dXs2 X1, cyc X1 X0 dXs2,
    cyc X0 X1 dXs2, cyc (X0 * X2) X1 Xs, cyc (X0 * X1) X2 Xs, ← Matrix.mul_assoc]
  linear_combination -3 * hjac

private def threeTrace {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) : ℂ :=
  (3 : ℂ) * (A * (B * C - C * B)).trace

private def threeTraceDeriv {ι : Type*} [Fintype ι] (A B C A' B' C' : Matrix ι ι ℂ) : ℂ :=
  (3 : ℂ) * (A' * (B * C - C * B) + A * (B' * C - C * B') + A * (B * C' - C' * B)).trace

private def traceCLM (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap ι ℝ ℂ).mkContinuous (Fintype.card ι)
    Matrix.norm_trace_le_card_mul_l2_opNorm

private lemma hasDerivAt_three_trace_comm {ι : Type*} [Fintype ι]
    {A B C : ℝ → Matrix ι ι ℂ} {A' B' C' : Matrix ι ι ℂ} {u₀ : ℝ}
    (hA : HasDerivAt A A' u₀) (hB : HasDerivAt B B' u₀) (hC : HasDerivAt C C' u₀) :
    HasDerivAt (fun u ↦ threeTrace (A u) (B u) (C u))
      (threeTraceDeriv (A u₀) (B u₀) (C u₀) A' B' C') u₀ := by
  classical
  refine (((traceCLM ι).hasFDerivAt.comp_hasDerivAt u₀
    (hA.mul ((hB.mul hC).sub (hC.mul hB)))).const_mul (3 : ℂ)).congr_deriv ?_
  change (3 : ℂ) * traceCLM ι _ = threeTraceDeriv _ _ _ _ _ _
  simp only [show ∀ M : Matrix ι ι ℂ, traceCLM ι M = M.trace from fun _ ↦ rfl, threeTraceDeriv,
    Pi.sub_apply, Pi.mul_apply, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
  ring

private lemma norm_mul_commutator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q R : Matrix ι ι ℂ} {p q r₀ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr₀ : 0 ≤ r₀)
    (hP : ‖P‖ ≤ p) (hQ : ‖Q‖ ≤ q) (hR : ‖R‖ ≤ r₀) : ‖P * (Q * R - R * Q)‖ ≤ 2 * p * q * r₀ := by
  have hsub : ‖Q * R - R * Q‖ ≤ 2 * q * r₀ := (norm_sub_le _ _).trans (by
    linarith [(norm_mul_le Q R).trans (mul_le_mul hQ hR (norm_nonneg _) hq),
      (norm_mul_le R Q).trans (mul_le_mul hR hQ (norm_nonneg _) hr₀)])
  exact (norm_mul_le _ _).trans ((mul_le_mul hP hsub (norm_nonneg _) hp).trans_eq (by ring))

private lemma norm_threeTraceDeriv_homotopy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B K₀ g M ω : ℝ} (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) (hg0 : 0 ≤ g)
    (hg3 : g ^ 3 ≤ 2 * (2 * M) ^ 3 * (1 + ω ^ 2)⁻¹) {A B_m C A' B' C' : Matrix ι ι ℂ}
    (hA : ‖A‖ ≤ B * g) (hBm : ‖B_m‖ ≤ B * g) (hC : ‖C‖ ≤ B * g) (hA' : ‖A'‖ ≤ K₀ * g)
    (hB' : ‖B'‖ ≤ K₀ * g) (hC' : ‖C'‖ ≤ K₀ * g) : ‖threeTraceDeriv A B_m C A' B' C'‖ ≤
      (36 * (Fintype.card ι : ℝ) * K₀ * B ^ 2 * (2 * M) ^ 3) * (1 + ω ^ 2)⁻¹ := by
  have hS : ‖A' * (B_m * C - C * B_m) + A * (B' * C - C * B') + A * (B_m * C' - C' * B_m)‖ ≤
      6 * K₀ * B ^ 2 * g ^ 3 :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
      linarith [norm_mul_commutator_le (by positivity) (by positivity) (by positivity) hA' hBm hC,
        norm_mul_commutator_le (by positivity) (by positivity) (by positivity) hA hB' hC,
        norm_mul_commutator_le (by positivity) (by positivity) (by positivity) hA hBm hC'])
  have h1 : ‖threeTraceDeriv A B_m C A' B' C'‖ ≤
      3 * ((Fintype.card ι : ℝ) * (6 * K₀ * B ^ 2 * g ^ 3)) := by
    simpa [threeTraceDeriv] using mul_le_mul_of_nonneg_left
      ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left hS (by positivity))) (by norm_num : (0 : ℝ) ≤ 3)
  exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hg3 (by positivity)) (by positivity)) (by norm_num)).trans_eq (by ring))

private lemma continuous_threeTraceDeriv {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    {A B C A' B' C' : X → Matrix ι ι ℂ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hA' : Continuous A') (hB' : Continuous B') (hC' : Continuous C') :
    Continuous fun x ↦ threeTraceDeriv (A x) (B x) (C x) (A' x) (B' x) (C' x) := by
  classical
  exact continuous_const.mul ((traceCLM ι).continuous.comp (((hA'.mul ((hB.mul hC).sub
    (hC.mul hB))).add (hA.mul ((hB'.mul hC).sub (hC.mul hB')))).add
    (hA.mul ((hB.mul hC').sub (hC'.mul hB)))))

private lemma continuous_matsubaraGreen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ} (hFc : Continuous fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2)
    (hFh : ∀ s p, (F s p).IsHermitian) (hFu : ∀ s p, IsUnit (F s p)) :
    Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ matsubaraGreen (F q.1) q.2.1 q.2.2 := by
  simp_rw [matsubaraGreen_def, Matrix.nonsing_inv_eq_ringInverse]
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  obtain ⟨u, hu⟩ : IsUnit ((Complex.I * (q₀.2.1 : ℂ)) • (1 : Matrix ι ι ℂ) - F q₀.1 q₀.2.2) :=
    if h0 : q₀.2.1 = 0 then by simpa [h0] using (hFu q₀.1 q₀.2.2).neg
    else by simpa [neg_sub] using
      ((hFh q₀.1 q₀.2.2).isUnit_sub_smul_one_of_im_ne_zero (by simpa)).neg
  exact (hu ▸ NormedRing.inverse_continuousAt u).comp (f := fun q : ℝ × ℝ × ℝ × ℝ ↦
    (Complex.I * (q.2.1 : ℂ)) • (1 : Matrix ι ι ℂ) - F q.1 q.2.2) ((((Complex.continuous_ofReal.comp
      (continuous_fst.comp continuous_snd)).const_mul Complex.I).smul continuous_const).sub
      (hFc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).continuousAt

private def partialS {ι : Type*} (F : ℝ → ℝ × ℝ → Matrix ι ι ℂ) (s : ℝ) (p : ℝ × ℝ) :
    Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun u ↦ F u p i j) s

private def partial1 {ι : Type*} (F : ℝ → ℝ × ℝ → Matrix ι ι ℂ) (s : ℝ) (p : ℝ × ℝ) :
    Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun x ↦ F s (x, p.2) i j) p.1

private def partial2 {ι : Type*} (F : ℝ → ℝ × ℝ → Matrix ι ι ℂ) (s : ℝ) (p : ℝ × ℝ) :
    Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun y ↦ F s (p.1, y) i j) p.2

private lemma partial_c1_cont {ι : Type*} {n : ℕ} {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF : ∀ i j, ContDiff ℝ (n + 1) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j)) :
    (∀ i j, ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ partialS F q.1 q.2 i j)) ∧
    (∀ i j, ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ partial1 F q.1 q.2 i j)) ∧
    (∀ i j, ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ partial2 F q.1 q.2 i j)) ∧
    Continuous (fun q : ℝ × ℝ × ℝ ↦ partialS F q.1 q.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ ↦ partial1 F q.1 q.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ ↦ partial2 F q.1 q.2) :=
  let D i j := contDiff_partial_three (n := n) (hF i j)
  ⟨fun i j ↦ (D i j).1, fun i j ↦ (D i j).2.1, fun i j ↦ (D i j).2.2,
   continuous_pi fun i ↦ continuous_pi fun j ↦ (D i j).1.continuous,
   continuous_pi fun i ↦ continuous_pi fun j ↦ (D i j).2.1.continuous,
   continuous_pi fun i ↦ continuous_pi fun j ↦ (D i j).2.2.continuous⟩

private lemma partial_swap {ι : Type*} {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j)) (s : ℝ) (p : ℝ × ℝ) :
    partialS (partial1 F) s p = partial1 (partialS F) s p ∧
    partialS (partial2 F) s p = partial2 (partialS F) s p ∧
    partial1 (partial2 F) s p = partial2 (partial1 F) s p := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · exact deriv_swap_eq_of_contDiff
      ((hF i j).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))) s p.1
  · exact deriv_swap_eq_of_contDiff
      ((hF i j).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) s p.2
  · exact deriv_swap_eq_of_contDiff
      ((hF i j).comp ((contDiff_const (c := s)).prodMk (contDiff_fst.prodMk contDiff_snd))) p.1 p.2

private lemma periodic_partial12 {ι : Type*} {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j))
    (hp₁ : ∀ s p₁ p₂, F s (p₁ + 2 * Real.pi, p₂) = F s (p₁, p₂))
    (hp₂ : ∀ s p₁ p₂, F s (p₁, p₂ + 2 * Real.pi) = F s (p₁, p₂)) :
    (∀ s p₁ p₂, partialS F s (p₁ + 2 * Real.pi, p₂) = partialS F s (p₁, p₂)) ∧
    (∀ s p₁ p₂, partialS F s (p₁, p₂ + 2 * Real.pi) = partialS F s (p₁, p₂)) ∧
    (∀ s p₁ p₂, partial1 F s (p₁ + 2 * Real.pi, p₂) = partial1 F s (p₁, p₂)) ∧
    (∀ s p₁ p₂, partial1 F s (p₁, p₂ + 2 * Real.pi) = partial1 F s (p₁, p₂)) ∧
    (∀ s p₁ p₂, partial2 F s (p₁ + 2 * Real.pi, p₂) = partial2 F s (p₁, p₂)) ∧
    (∀ s p₁ p₂, partial2 F s (p₁, p₂ + 2 * Real.pi) = partial2 F s (p₁, p₂)) := by
  have hper {f : ℝ → ℂ} (hf : Differentiable ℝ f) (hp : ∀ u, f (u + 2 * Real.pi) = f u) u :
      deriv f (u + 2 * Real.pi) = deriv f u := by
    simpa [Function.comp_def, hp] using ((hf (u + 2 * Real.pi)).hasDerivAt.scomp u
      ((hasDerivAt_id u).add_const (2 * Real.pi))).deriv.symm
  refine ⟨fun _ _ _ ↦ by ext; simp only [partialS, hp₁],
    fun _ _ _ ↦ by ext; simp only [partialS, hp₂], fun s x y ↦ ?_,
    fun _ _ _ ↦ by ext; simp only [partial1, hp₂],
    fun _ _ _ ↦ by ext; simp only [partial2, hp₁], fun s x y ↦ ?_⟩ <;> ext i j
  · exact hper (((hF i j).differentiable one_ne_zero).comp (differentiable_const _ |>.prodMk
      (differentiable_id.prodMk (differentiable_const _)))) (fun u ↦ by simp [hp₁]) x
  · exact hper (((hF i j).differentiable one_ne_zero).comp (differentiable_const _ |>.prodMk
      (differentiable_const _ |>.prodMk differentiable_id))) (fun v ↦ by simp [hp₂]) y

private lemma hasDerivAt_threeTrace_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M₀ M₁ M₂ : ℝ → Matrix ι ι ℂ} {A' M₀' M₁' M₂' dX₀ dX₁ dX₂ : Matrix ι ι ℂ} {u₀ : ℝ}
    (hAd : ∀ i j, ContDiff ℝ 1 (fun u ↦ A u i j)) (hA : HasDerivAt A A' u₀) (hAu : IsUnit (A u₀))
    (hM₀ : HasDerivAt M₀ M₀' u₀) (hM₁ : HasDerivAt M₁ M₁' u₀) (hM₂ : HasDerivAt M₂ M₂' u₀)
    (hd₀ : -((A u₀)⁻¹ * A') * ((A u₀)⁻¹ * M₀ u₀) + (A u₀)⁻¹ * M₀' = dX₀)
    (hd₁ : -((A u₀)⁻¹ * A') * ((A u₀)⁻¹ * M₁ u₀) + (A u₀)⁻¹ * M₁' = dX₁)
    (hd₂ : -((A u₀)⁻¹ * A') * ((A u₀)⁻¹ * M₂ u₀) + (A u₀)⁻¹ * M₂' = dX₂) :
    HasDerivAt (fun u ↦ threeTrace ((A u)⁻¹ * M₀ u) ((A u)⁻¹ * M₁ u) ((A u)⁻¹ * M₂ u))
      (threeTraceDeriv ((A u₀)⁻¹ * M₀ u₀) ((A u₀)⁻¹ * M₁ u₀) ((A u₀)⁻¹ * M₂ u₀)
        dX₀ dX₁ dX₂) u₀ := by
  have invM {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} (hM : HasDerivAt M M' u₀) : HasDerivAt
      (fun u ↦ (A u)⁻¹ * M u) (-((A u₀)⁻¹ * A') * ((A u₀)⁻¹ * M u₀) + (A u₀)⁻¹ * M') u₀ := by
    convert (hasDerivAt_matrix_inv hAd hA hAu).mul hM using 1; simp [Matrix.mul_assoc]
  rw [← hd₀, ← hd₁, ← hd₂]; exact hasDerivAt_three_trace_comm (invM hM₀) (invM hM₁) (invM hM₂)

private lemma norm_matsubaraShift_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAu : IsUnit A) {M : ℝ} (hM : 1 ≤ M)
    (hMinv : ‖A⁻¹‖ ≤ M) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) ∧
      ‖((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ 2 * M ∧
      (ω ≠ 0 → ‖((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ |ω|⁻¹) ∧
      ‖((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ^ 3 ≤
        2 * (2 * M) ^ 3 * (1 + ω ^ 2)⁻¹ := by
  set z : ℂ := Complex.I * (ω : ℂ)
  have hsub_u : IsUnit (A - z • (1 : Matrix ι ι ℂ)) := if h0 : ω = 0 then by simpa [z, h0] using hAu
    else hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa [z] using h0)
  have hnorm_eq : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ = ‖(A - z • (1 : Matrix ι ι ℂ))⁻¹‖ := by
    obtain ⟨v, hv⟩ := hsub_u
    have hn : (-(A - z • (1 : Matrix ι ι ℂ)))⁻¹ = -(A - z • (1 : Matrix ι ι ℂ))⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [neg_mul_neg, ← hv, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit, v.mul_inv])
    rw [show z • (1 : Matrix ι ι ℂ) - A = -(A - z • (1 : Matrix ι ι ℂ)) by abel, hn, norm_neg]
  have hω_le (hω : ω ≠ 0) : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ |ω|⁻¹ := by
    rw [hnorm_eq]; simpa [z] using hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa [z] using hω)
  have hM₁ : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ 2 * M := by
    by_cases hbig : (2 * M)⁻¹ ≤ |ω|
    · have hω : ω ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hbig; linarith [show (0 : ℝ) < (2 * M)⁻¹ by positivity]
      exact (hω_le hω).trans ((inv_anti₀ (by positivity) hbig).trans_eq (inv_inv _))
    · push Not at hbig
      have h1 : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
          |ω| * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * M + M := by
        have hid := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq (A := A) (z := z) (w := 0)
          (iff_of_true hsub_u (by simpa using hAu))
        conv_lhs =>
          rw [hnorm_eq, show (A - z • (1 : Matrix ι ι ℂ))⁻¹ = z • ((A - z • (1 : Matrix ι ι ℂ))⁻¹
            * A⁻¹) + A⁻¹ by simpa [sub_zero, zero_smul] using sub_eq_iff_eq_add.mp hid]
        exact (norm_add_le _ _).trans (add_le_add (((norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg z))).trans (by
            rw [(show ‖z‖ = |ω| by simp [z, Complex.norm_I]), hnorm_eq, mul_assoc]; gcongr)) hMinv)
      have hhalf : |ω| * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * M ≤ (1 / 2 : ℝ) *
          ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := (by gcongr : |ω| * _ * M ≤ (2 * M)⁻¹ * _ * M).trans_eq
        (by field_simp [show M ≠ 0 by linarith])
      linarith
  refine ⟨by simpa [neg_sub] using hsub_u.neg, hM₁, hω_le, ?_⟩
  have hGω : (ω * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) ^ 2 ≤ 1 := by
    rcases eq_or_ne ω 0 with rfl | hω; · norm_num
    have ha := (mul_le_mul_of_nonneg_left (hω_le hω) (abs_nonneg ω)).trans_eq
      (mul_inv_cancel₀ (abs_ne_zero.mpr hω))
    rw [← abs_of_nonneg (norm_nonneg _), ← abs_mul] at ha
    rw [← sq_abs]; nlinarith [abs_nonneg (ω * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖)]
  have hsq : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ^ 2 ≤ 2 * (2 * M) ^ 2 * (1 + ω ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + ω ^ 2)]
    nlinarith [norm_nonneg (z • (1 : Matrix ι ι ℂ) - A)⁻¹,
      pow_le_pow_left₀ (norm_nonneg _) hM₁ 2, show (1 : ℝ) ≤ (2 * M) ^ 2 by nlinarith]
  rw [pow_succ]; exact (mul_le_mul hsq hM₁ (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integral_Ioc_two_pi_deriv_eq_zero {f f' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f') (hper : f (2 * Real.pi) = f 0) :
    ∫ x in Set.Ioc 0 (2 * Real.pi), f' x = 0 := by
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hfc.intervalIntegrable _ _),
    hper, sub_self]

private lemma integrable_inv_one_add_sq_bm (C : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ C * (1 + q.1 ^ 2)⁻¹) brillouinMatsubaraMeasure := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc, ENNReal.mul_lt_top]⟩
  rw [brillouinMatsubaraMeasure_def]
  exact (by simpa using (integrable_inv_one_add_mul_sq one_ne_zero).const_mul C :
    Integrable (fun ω : ℝ ↦ C * (1 + ω ^ 2)⁻¹) volume).comp_fst (μI.prod μI)

private lemma continuous_slice1 {α : Type*} [TopologicalSpace α] {g : ℝ × ℝ × ℝ × ℝ → α}
    (hg : Continuous g) (s : ℝ) : Continuous fun q : ℝ × ℝ × ℝ ↦ g (s, q) :=
  hg.comp ((continuous_const (y := s)).prodMk continuous_id)

private lemma continuous_slice3 {α : Type*} [TopologicalSpace α] {g : ℝ × ℝ × ℝ × ℝ → α}
    (hg : Continuous g) (s ω : ℝ) : Continuous fun p : ℝ × ℝ ↦ g (s, ω, p) :=
  hg.comp ((continuous_const (y := s)).prodMk ((continuous_const (y := ω)).prodMk continuous_id))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ℝ → ℝ × ℝ → Matrix ι ι ℂ)

private def htG (s ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ := matsubaraGreen (F s) ω p

private def htXs (s ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ := htG F s ω p * (-partialS F s p)

private def htX0 (s ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ := htG F s ω p * (Complex.I • 1)

private def htX1 (s ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ := htG F s ω p * (-partial1 F s p)

private def htX2 (s ω : ℝ) (p : ℝ × ℝ) : Matrix ι ι ℂ := htG F s ω p * (-partial2 F s p)

private def htI (s ω : ℝ) (p : ℝ × ℝ) := threeTrace (htX0 F s ω p) (htX1 F s ω p) (htX2 F s ω p)

private def htJ0 (s ω : ℝ) (p : ℝ × ℝ) := threeTrace (htXs F s ω p) (htX1 F s ω p) (htX2 F s ω p)

private def htJ1 (s ω : ℝ) (p : ℝ × ℝ) := threeTrace (htXs F s ω p) (htX2 F s ω p) (htX0 F s ω p)

private def htJ2 (s ω : ℝ) (p : ℝ × ℝ) := threeTrace (htXs F s ω p) (htX0 F s ω p) (htX1 F s ω p)

private def htdIdt (s ω : ℝ) (p : ℝ × ℝ) : ℂ := threeTraceDeriv (htX0 F s ω p) (htX1 F s ω p)
  (htX2 F s ω p) (-htXs F s ω p * htX0 F s ω p)
  (-htXs F s ω p * htX1 F s ω p + htG F s ω p * (-partial1 (partialS F) s p))
  (-htXs F s ω p * htX2 F s ω p + htG F s ω p * (-partial2 (partialS F) s p))

private def htdJ0 (s ω : ℝ) (p : ℝ × ℝ) : ℂ := threeTraceDeriv (htXs F s ω p) (htX1 F s ω p)
  (htX2 F s ω p) (-htX0 F s ω p * htXs F s ω p) (-htX0 F s ω p * htX1 F s ω p)
  (-htX0 F s ω p * htX2 F s ω p)

private def htdJ1 (s ω : ℝ) (p : ℝ × ℝ) : ℂ := threeTraceDeriv (htXs F s ω p) (htX2 F s ω p)
  (htX0 F s ω p) (-htX1 F s ω p * htXs F s ω p + htG F s ω p * (-partial1 (partialS F) s p))
  (-htX1 F s ω p * htX2 F s ω p + htG F s ω p * (-partial2 (partial1 F) s p))
  (-htX1 F s ω p * htX0 F s ω p)

private def htdJ2 (s ω : ℝ) (p : ℝ × ℝ) : ℂ := threeTraceDeriv (htXs F s ω p) (htX0 F s ω p)
  (htX1 F s ω p) (-htX2 F s ω p * htXs F s ω p + htG F s ω p * (-partial2 (partialS F) s p))
  (-htX2 F s ω p * htX0 F s ω p)
  (-htX2 F s ω p * htX1 F s ω p + htG F s ω p * (-partial2 (partial1 F) s p))

end

private lemma htI_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ℝ → ℝ × ℝ → Matrix ι ι ℂ)
    (s ω : ℝ) (p : ℝ × ℝ) : htI F s ω p = greenInvariantIntegrand (F s) (ω, p) := by
  rw [greenInvariantIntegrand_eq_three_trace, greenCurrent_zero, greenCurrent_one, greenCurrent_two]
  rfl

private lemma ht_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF_c2 : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j))
    (hF_unit : ∀ s p, IsUnit (F s p)) (hF_herm : ∀ s p, (F s p).IsHermitian) :
    (∀ s ω p, HasDerivAt (fun u ↦ htI F u ω p) (htdIdt F s ω p) s) ∧
    (∀ s ω p, HasDerivAt (fun u ↦ htJ0 F s u p) (htdJ0 F s ω p) ω) ∧
    (∀ s ω p₁ p₂, HasDerivAt (fun x ↦ htJ1 F s ω (x, p₂)) (htdJ1 F s ω (p₁, p₂)) p₁) ∧
    (∀ s ω p₁ p₂, HasDerivAt (fun y ↦ htJ2 F s ω (p₁, y)) (htdJ2 F s ω (p₁, p₂)) p₂) := by
  have hF_c1 i j := (hF_c2 i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hBs_c1, hB1_c1, hB2_c1, _⟩ := partial_c1_cont hF_c2
  have hGu (s ω : ℝ) (p : ℝ × ℝ) : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - F s p) :=
    if hω : ω = 0 then by simpa [hω] using (hF_unit s p).neg
    else by simpa [neg_sub] using ((hF_herm s p).isUnit_sub_smul_one_of_im_ne_zero (by simpa)).neg
  have mk {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {G : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
      (hG : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2 i j)) {u₀ : ℝ} (D : Matrix ι ι ℂ)
      (hD : D = Matrix.of fun i j ↦ deriv (fun u ↦ G (γ u).1 (γ u).2 i j) u₀) :
      HasDerivAt (fun u ↦ G (γ u).1 (γ u).2) D u₀ := hD ▸ hasDerivAt_matrix_of fun i j ↦
    ((hG i j).comp hγ).differentiable one_ne_zero u₀ |>.hasDerivAt
  dsimp only [htI, htJ0, htJ1, htJ2, htdIdt, htdJ0, htdJ1, htdJ2, htXs, htX0, htX1, htX2, htG]
  simp_rw [matsubaraGreen_def]
  refine ⟨fun s ω p ↦ ?_, fun s ω p ↦ ?_, fun s ω p₁ p₂ ↦ ?_, fun s ω p₁ p₂ ↦ ?_⟩
  · have hγ : ContDiff ℝ 1 (fun u : ℝ ↦ (u, p)) := contDiff_id.prodMk contDiff_const
    exact hasDerivAt_threeTrace_inv (fun i j ↦ contDiff_const.sub ((hF_c1 i j).comp hγ))
      ((hasDerivAt_const s _).sub (mk hγ hF_c1 (partialS F s p) rfl)) (hGu s ω p)
      (hasDerivAt_const s _) (mk hγ hB1_c1 (partialS (partial1 F) s p) rfl).neg
      (mk hγ hB2_c1 (partialS (partial2 F) s p) rfl).neg (by simp)
      (by simp [(partial_swap hF_c2 s p).1]) (by simp [(partial_swap hF_c2 s p).2.1])
  · exact hasDerivAt_threeTrace_inv (fun i j ↦ (((contDiff_const (c := Complex.I)).mul
        (Complex.ofRealCLM.contDiff.comp (n := 1) contDiff_id)).mul contDiff_const).sub
        contDiff_const) (by simpa using (((hasDerivAt_id ω).ofReal_comp.const_mul
        Complex.I).smul_const (1 : Matrix ι ι ℂ)).sub_const (F s p)) (hGu s ω p)
      (hasDerivAt_const ω _) (hasDerivAt_const ω _) (hasDerivAt_const ω _)
      (by simp) (by simp) (by simp)
  · have hγ : ContDiff ℝ 1 (fun x : ℝ ↦ (s, (x, p₂))) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    exact hasDerivAt_threeTrace_inv (fun i j ↦ contDiff_const.sub ((hF_c1 i j).comp hγ))
      ((hasDerivAt_const p₁ _).sub (mk hγ hF_c1 (partial1 F s (p₁, p₂)) rfl)) (hGu s ω (p₁, p₂))
      (mk hγ hBs_c1 (partial1 (partialS F) s (p₁, p₂)) rfl).neg
      (mk hγ hB2_c1 (partial1 (partial2 F) s (p₁, p₂)) rfl).neg (hasDerivAt_const p₁ _)
      (by simp) (by simp [(partial_swap hF_c2 s (p₁, p₂)).2.2]) (by simp)
  · have hγ : ContDiff ℝ 1 (fun y : ℝ ↦ (s, (p₁, y))) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    exact hasDerivAt_threeTrace_inv (fun i j ↦ contDiff_const.sub ((hF_c1 i j).comp hγ))
      ((hasDerivAt_const p₂ _).sub (mk hγ hF_c1 (partial2 F s (p₁, p₂)) rfl)) (hGu s ω (p₁, p₂))
      (mk hγ hBs_c1 (partial2 (partialS F) s (p₁, p₂)) rfl).neg (hasDerivAt_const p₂ _)
      (mk hγ hB1_c1 (partial2 (partial1 F) s (p₁, p₂)) rfl).neg (by simp) (by simp) (by simp)

private lemma ht_continuous_and_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF_c2 : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j))
    (hF_per₁ : ∀ s p₁ p₂, F s (p₁ + 2 * Real.pi, p₂) = F s (p₁, p₂))
    (hF_per₂ : ∀ s p₁ p₂, F s (p₁, p₂ + 2 * Real.pi) = F s (p₁, p₂))
    (hF_herm : ∀ s p, (F s p).IsHermitian) (hF_unit : ∀ s p, IsUnit (F s p)) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ htI F q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ htdIdt F q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ htdJ0 F q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ htdJ1 F q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ htdJ2 F q.1 q.2.1 q.2.2) ∧
    ∃ C_dom J_bd : ℝ, 0 ≤ C_dom ∧ 0 ≤ J_bd ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 2, ∀ (ω : ℝ) (p : ℝ × ℝ),
        ‖htdIdt F s ω p‖ ≤ C_dom * (1 + ω ^ 2)⁻¹ ∧ ‖htdJ0 F s ω p‖ ≤ C_dom * (1 + ω ^ 2)⁻¹ ∧
        ‖htdJ1 F s ω p‖ ≤ C_dom * (1 + ω ^ 2)⁻¹ ∧ ‖htdJ2 F s ω p‖ ≤ C_dom * (1 + ω ^ 2)⁻¹) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 2, ∀ ω ≠ 0, ∀ p : ℝ × ℝ, ‖htJ0 F s ω p‖ ≤ J_bd * |ω|⁻¹ ^ 3) := by
  have hF_c1 i j := (hF_c2 i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hBs_c1, hB1_c1, _, hBs_c, hB1_c, hB2_c⟩ := partial_c1_cont hF_c2
  obtain ⟨_, _, _, _, hBs1_c, hBs2_c⟩ := partial_c1_cont hBs_c1
  obtain ⟨_, _, _, _, _, hB12_c⟩ := partial_c1_cont hB1_c1
  obtain ⟨hBs_p1, hBs_p2, hB1_p1, hB1_p2, hB2_p1, hB2_p2⟩ :=
    periodic_partial12 hF_c1 hF_per₁ hF_per₂
  obtain ⟨_, _, hBs1_p1, hBs1_p2, hBs2_p1, hBs2_p2⟩ := periodic_partial12 hBs_c1 hBs_p1 hBs_p2
  obtain ⟨_, _, _, _, hB12_p1, hB12_p2⟩ := periodic_partial12 hB1_c1 hB1_p1 hB1_p2
  have hG_c := continuous_matsubaraGreen (continuous_pi fun i ↦ continuous_pi fun j ↦
    (hF_c1 i j).continuous) hF_herm hF_unit
  have lift {M : ℝ → ℝ × ℝ → Matrix ι ι ℂ} (hM : Continuous fun q : ℝ × ℝ × ℝ ↦ M q.1 q.2) :
      Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ M q.1 q.2.2 :=
    hM.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hXs_c := hG_c.mul (lift hBs_c).neg
  have hX0_c := hG_c.mul (continuous_const (y := Complex.I • (1 : Matrix ι ι ℂ)))
  have hX1_c := hG_c.mul (lift hB1_c).neg; have hX2_c := hG_c.mul (lift hB2_c).neg
  let K₃ := Set.Icc (-1 : ℝ) 2 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK₃ : IsCompact K₃ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hinv_c : Continuous fun q : ℝ × ℝ × ℝ ↦ (F q.1 q.2)⁻¹ := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]; refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    obtain ⟨u, hu⟩ := hF_unit q₀.1 q₀.2
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp (f := fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2)
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (hF_c1 i j).continuous).continuousAt
  obtain ⟨M₀, hM₀⟩ := hK₃.exists_bound_of_continuousOn hinv_c.continuousOn
  obtain ⟨B₀, hB₀⟩ := hK₃.exists_bound_of_continuousOn (hBs_c.norm.max (hB1_c.norm.max
    (hB2_c.norm.max (hBs1_c.norm.max (hBs2_c.norm.max hB12_c.norm))))).continuousOn
  let M : ℝ := max M₀ 1; let B : ℝ := max B₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _; have hB1 : 1 ≤ B := le_max_right _ _
  have hwrap s (hs : s ∈ Set.Icc (-1 : ℝ) 2) (p : ℝ × ℝ) : (s, (wrap2Pi p.1, wrap2Pi p.2)) ∈ K₃ :=
    ⟨hs, wrap2Pi_mem p.1, wrap2Pi_mem p.2⟩
  have hMinv s (hs : s ∈ Set.Icc (-1 : ℝ) 2) (p : ℝ × ℝ) : ‖(F s p)⁻¹‖ ≤ M :=
    (shift_period_eq (hF_per₁ s) (hF_per₂ s) p ▸ hM₀ _ (hwrap s hs p)).trans (le_max_left _ _)
  have hB_le s (hs : s ∈ Set.Icc (-1 : ℝ) 2) (p : ℝ × ℝ) : ‖partialS F s p‖ ≤ B ∧
      ‖partial1 F s p‖ ≤ B ∧ ‖partial2 F s p‖ ≤ B ∧ ‖partial1 (partialS F) s p‖ ≤ B ∧
      ‖partial2 (partialS F) s p‖ ≤ B ∧ ‖partial2 (partial1 F) s p‖ ≤ B := by
    have hq : max ‖partialS F s (wrap2Pi p.1, wrap2Pi p.2)‖ (max ‖partial1 F s (wrap2Pi p.1,
        wrap2Pi p.2)‖ (max ‖partial2 F s (wrap2Pi p.1, wrap2Pi p.2)‖ (max ‖partial1 (partialS F) s
          (wrap2Pi p.1, wrap2Pi p.2)‖ (max ‖partial2 (partialS F) s (wrap2Pi p.1, wrap2Pi p.2)‖
            ‖partial2 (partial1 F) s (wrap2Pi p.1, wrap2Pi p.2)‖)))) ≤ B :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB₀ _ (hwrap s hs p)).trans (le_max_left _ _))
    rw [← shift_period_eq (hBs_p1 s) (hBs_p2 s) p, ← shift_period_eq (hB1_p1 s) (hB1_p2 s) p,
      ← shift_period_eq (hB2_p1 s) (hB2_p2 s) p, ← shift_period_eq (hBs1_p1 s) (hBs1_p2 s) p,
      ← shift_period_eq (hBs2_p1 s) (hBs2_p2 s) p, ← shift_period_eq (hB12_p1 s) (hB12_p2 s) p]
      at hq; simpa only [max_le_iff] using hq
  let K₀ : ℝ := B ^ 2 * (2 * M) + B
  let C_dom : ℝ := 36 * (Fintype.card ι : ℝ) * K₀ * B ^ 2 * (2 * M) ^ 3
  let J_bd : ℝ := 6 * (Fintype.card ι : ℝ) * B ^ 3
  have hI_le : ‖Complex.I • (1 : Matrix ι ι ℂ)‖ ≤ B :=
    ((norm_smul_le _ _).trans (by simp [Matrix.l2_opNorm_one_le])).trans hB1
  have hmul (G : Matrix ι ι ℂ) {R : Matrix ι ι ℂ} (hR : ‖R‖ ≤ B) : ‖G * (-R)‖ ≤ B * ‖G‖ :=
    (norm_mul_le _ _).trans (by rw [norm_neg, mul_comm]; gcongr)
  have hX s (hs : s ∈ Set.Icc (-1 : ℝ) 2) (ω : ℝ) (p : ℝ × ℝ) : ‖htXs F s ω p‖ ≤ B * ‖htG F s ω p‖
      ∧ ‖htX0 F s ω p‖ ≤ B * ‖htG F s ω p‖ ∧ ‖htX1 F s ω p‖ ≤ B * ‖htG F s ω p‖ ∧
      ‖htX2 F s ω p‖ ≤ B * ‖htG F s ω p‖ := let ⟨hbs, hb1, hb2, _⟩ := hB_le s hs p
    ⟨hmul _ hbs, (norm_mul_le _ _).trans (by rw [mul_comm]; gcongr), hmul _ hb1, hmul _ hb2⟩
  refine ⟨continuous_const.mul ((traceCLM ι).continuous.comp (hX0_c.mul ((hX1_c.mul hX2_c).sub
      (hX2_c.mul hX1_c)))),
    continuous_threeTraceDeriv hX0_c hX1_c hX2_c (hXs_c.neg.mul hX0_c)
      ((hXs_c.neg.mul hX1_c).add (hG_c.mul (lift hBs1_c).neg))
      ((hXs_c.neg.mul hX2_c).add (hG_c.mul (lift hBs2_c).neg)),
    continuous_threeTraceDeriv hXs_c hX1_c hX2_c (hX0_c.neg.mul hXs_c)
      (hX0_c.neg.mul hX1_c) (hX0_c.neg.mul hX2_c),
    continuous_threeTraceDeriv hXs_c hX2_c hX0_c
      ((hX1_c.neg.mul hXs_c).add (hG_c.mul (lift hBs1_c).neg))
      ((hX1_c.neg.mul hX2_c).add (hG_c.mul (lift hB12_c).neg)) (hX1_c.neg.mul hX0_c),
    continuous_threeTraceDeriv hXs_c hX0_c hX1_c
      ((hX2_c.neg.mul hXs_c).add (hG_c.mul (lift hBs2_c).neg))
      (hX2_c.neg.mul hX0_c) ((hX2_c.neg.mul hX1_c).add (hG_c.mul (lift hB12_c).neg)),
    C_dom, J_bd, by positivity, by positivity, fun s hs ω p ↦ ?_, fun s hs ω hω p ↦ ?_⟩
  · have hG := norm_matsubaraShift_inv_le (hF_herm s p) (hF_unit s p) hM1 (hMinv s hs p) ω
    rw [← matsubaraGreen_def] at hG; obtain ⟨_, (hGm : ‖htG F s ω p‖ ≤ 2 * M), _, hG3⟩ := hG
    obtain ⟨_, _, _, hbs1, hbs2, hb12⟩ := hB_le s hs p; obtain ⟨hxs, hx0, hx1, hx2⟩ := hX s hs ω p
    have hmix (P Q R : Matrix ι ι ℂ) (hP : ‖P‖ ≤ B * ‖htG F s ω p‖)
        (hQ : ‖Q‖ ≤ B * ‖htG F s ω p‖) (hR : ‖R‖ ≤ B) :
        ‖-P * Q + htG F s ω p * (-R)‖ ≤ K₀ * ‖htG F s ω p‖ := (norm_add_le _ _).trans (by
      have h1 : ‖-P * Q‖ ≤ B ^ 2 * (2 * M) * ‖htG F s ω p‖ := by
        rw [Matrix.neg_mul, norm_neg]
        exact ((norm_mul_le _ _).trans (mul_le_mul hP hQ (norm_nonneg _) (by positivity))).trans
          (by rw [mul_mul_mul_comm, ← sq, mul_assoc]; gcongr)
      have h2 := hmul (htG F s ω p) hR; dsimp [K₀]; linarith)
    have hpure (P Q : Matrix ι ι ℂ) (hP : ‖P‖ ≤ B * ‖htG F s ω p‖)
        (hQ : ‖Q‖ ≤ B * ‖htG F s ω p‖) : ‖-P * Q‖ ≤ K₀ * ‖htG F s ω p‖ := by
      simpa using hmix P Q 0 hP hQ (norm_zero.le.trans (by positivity))
    exact ⟨norm_threeTraceDeriv_homotopy_le (by positivity) (by positivity) (norm_nonneg _) hG3
        hx0 hx1 hx2 (hpure _ _ hxs hx0) (hmix _ _ _ hxs hx1 hbs1) (hmix _ _ _ hxs hx2 hbs2),
      norm_threeTraceDeriv_homotopy_le (by positivity) (by positivity) (norm_nonneg _) hG3
        hxs hx1 hx2 (hpure _ _ hx0 hxs) (hpure _ _ hx0 hx1) (hpure _ _ hx0 hx2),
      norm_threeTraceDeriv_homotopy_le (by positivity) (by positivity) (norm_nonneg _) hG3
        hxs hx2 hx0 (hmix _ _ _ hx1 hxs hbs1) (hmix _ _ _ hx1 hx2 hb12) (hpure _ _ hx1 hx0),
      norm_threeTraceDeriv_homotopy_le (by positivity) (by positivity) (norm_nonneg _) hG3
        hxs hx0 hx1 (hmix _ _ _ hx2 hxs hbs2) (hpure _ _ hx2 hx0) (hmix _ _ _ hx2 hx1 hb12)⟩
  · have hG : ‖htG F s ω p‖ ≤ |ω|⁻¹ := by dsimp only [htG]; simpa only [← matsubaraGreen_def] using
      (norm_matsubaraShift_inv_le (hF_herm s p) (hF_unit s p) hM1 (hMinv s hs p) ω).2.2.1 hω
    obtain ⟨hxs, _, hx1, hx2⟩ := hX s hs ω p
    have hb {R : Matrix ι ι ℂ} (hR : ‖R‖ ≤ B * ‖htG F s ω p‖) : ‖R‖ ≤ B * |ω|⁻¹ :=
      hR.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have hABC := norm_mul_commutator_le (by positivity) (by positivity) (by positivity)
      (hb hxs) (hb hx1) (hb hx2)
    simpa [htJ0, threeTrace, J_bd] using (mul_le_mul_of_nonneg_left
      ((Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left hABC
        (by positivity))) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

private lemma greenTopologicalInvariant_eq_of_c2_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hF_c2 : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2 i j))
    (hF_per₁ : ∀ s p₁ p₂, F s (p₁ + 2 * Real.pi, p₂) = F s (p₁, p₂))
    (hF_per₂ : ∀ s p₁ p₂, F s (p₁, p₂ + 2 * Real.pi) = F s (p₁, p₂))
    (hF_herm : ∀ s p, (F s p).IsHermitian) (hF_unit : ∀ s p, IsUnit (F s p)) :
    greenTopologicalInvariant (F 1) = greenTopologicalInvariant (F 0) := by
  have hF_c1 i j := (hF_c2 i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hI_c, hdI_c, hdJ0_c, hdJ1_c, hdJ2_c, C_dom, J_bd, _, _, hDer_bd, hJ0_bd⟩ :=
    ht_continuous_and_bounds hF_c2 hF_per₁ hF_per₂ hF_herm hF_unit
  obtain ⟨hDer_s, hDer_ω, hDer_p1, hDer_p2⟩ := ht_hasDerivAt hF_c2 hF_unit hF_herm
  obtain ⟨hBs_p1, hBs_p2, _, hB1_p2, hB2_p1, _⟩ := periodic_partial12 hF_c1 hF_per₁ hF_per₂
  have hPhi_zero s (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
      (∫ q : ℝ × ℝ × ℝ, htdIdt F s q.1 q.2 ∂brillouinMatsubaraMeasure) = 0 := by
    let μI : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc, ENNReal.mul_lt_top]⟩
    have hμI_int {g : ℝ × ℝ → ℂ} (hg : Continuous g) : Integrable g (μI.prod μI) := by
      rw [Measure.prod_restrict]
      exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hint {g : ℝ × ℝ × ℝ × ℝ → ℂ} (hg : Continuous g)
        (hbd : ∀ q : ℝ × ℝ × ℝ, ‖g (s, q)‖ ≤ C_dom * (1 + q.1 ^ 2)⁻¹) :
        Integrable (fun q : ℝ × ℝ × ℝ ↦ g (s, q)) brillouinMatsubaraMeasure :=
      (integrable_inv_one_add_sq_bm C_dom).mono' (continuous_slice1 hg s).aestronglyMeasurable
        (ae_of_all _ hbd)
    have hbm {g : ℝ × ℝ × ℝ → ℂ} (hi : Integrable g brillouinMatsubaraMeasure)
        (hω : ∀ ω : ℝ, (∫ p : ℝ × ℝ, g (ω, p) ∂(μI.prod μI)) = 0) :
        (∫ q : ℝ × ℝ × ℝ, g q ∂brillouinMatsubaraMeasure) = 0 := by
      rw [brillouinMatsubaraMeasure_def, integral_prod _ (brillouinMatsubaraMeasure_def ▸ hi)]
      change (∫ ω : ℝ, ∫ p : ℝ × ℝ, g (ω, p) ∂(μI.prod μI)) = 0; simp_rw [hω, integral_zero]
    have hi0 := hint hdJ0_c fun q ↦ (hDer_bd s hs q.1 q.2).2.1
    have hi1 := hint hdJ1_c fun q ↦ (hDer_bd s hs q.1 q.2).2.2.1
    have hi2 := hint hdJ2_c fun q ↦ (hDer_bd s hs q.1 q.2).2.2.2
    have hj0 : (∫ q : ℝ × ℝ × ℝ, htdJ0 F s q.1 q.2 ∂brillouinMatsubaraMeasure) = 0 := by
      rw [brillouinMatsubaraMeasure_def, MeasureTheory.integral_prod_symm _
        (brillouinMatsubaraMeasure_def ▸ hi0)]
      have hinner (p : ℝ × ℝ) : (∫ ω : ℝ, htdJ0 F s ω p ∂volume) = 0 := by
        have hdom_ω : Integrable (fun ω : ℝ ↦ C_dom * (1 + ω ^ 2)⁻¹) volume := by
          simpa using (integrable_inv_one_add_mul_sq one_ne_zero).const_mul C_dom
        have hint_ω := hdom_ω.mono' (hdJ0_c.comp ((continuous_const (y := s)).prodMk
          (continuous_id.prodMk (continuous_const (y := p))))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ (hDer_bd s hs ω p).2.1)
        have hlim {l : Filter ℝ} (hl : Tendsto (fun ω : ℝ ↦ ‖ω‖) l atTop)
            (hne : ∀ᶠ ω : ℝ in l, ω ≠ 0) : Tendsto (fun ω : ℝ ↦ htJ0 F s ω p) l (𝓝 0) :=
          squeeze_zero_norm' (hne.mono fun ω hω ↦ Real.norm_eq_abs ω ▸ hJ0_bd s hs ω hω p)
            (by simpa using ((tendsto_inv_atTop_zero.comp hl).pow 3).const_mul J_bd)
        rw [integral_of_hasDerivAt_of_tendsto (hDer_ω s · p) hint_ω
          (hlim (by simpa [Function.comp_def] using
              tendsto_norm_atTop_atTop.comp tendsto_neg_atBot_atTop)
            ((eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ h.ne))
          (hlim tendsto_norm_atTop_atTop ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')),
          sub_self]
      simp_rw [hinner, integral_zero]
    have hj1 : (∫ q : ℝ × ℝ × ℝ, htdJ1 F s q.1 q.2 ∂brillouinMatsubaraMeasure) = 0 :=
      hbm hi1 fun ω ↦ by
        have hc := continuous_slice3 hdJ1_c s ω
        rw [integral_prod_symm _ (hμI_int hc)]
        simp_rw [show ∀ p₂ : ℝ, (∫ p₁ : ℝ, htdJ1 F s ω (p₁, p₂) ∂μI) = 0 from fun p₂ ↦
          integral_Ioc_two_pi_deriv_eq_zero (fun x ↦ hDer_p1 s ω x p₂) (hc.comp
            (continuous_id.prodMk (continuous_const (y := p₂)))) (by
              simp only [htJ1, htXs, htX2, htX0, htG, matsubaraGreen_def]
              rw [← zero_add (2 * Real.pi), hF_per₁, hBs_p1, hB2_p1]), integral_zero]
    have hj2 : (∫ q : ℝ × ℝ × ℝ, htdJ2 F s q.1 q.2 ∂brillouinMatsubaraMeasure) = 0 :=
      hbm hi2 fun ω ↦ by
        have hc := continuous_slice3 hdJ2_c s ω
        rw [integral_prod _ (hμI_int hc)]
        simp_rw [show ∀ p₁ : ℝ, (∫ p₂ : ℝ, htdJ2 F s ω (p₁, p₂) ∂μI) = 0 from fun p₁ ↦
          integral_Ioc_two_pi_deriv_eq_zero (fun y ↦ hDer_p2 s ω p₁ y) (hc.comp
            ((continuous_const (y := p₁)).prodMk continuous_id)) (by
              simp only [htJ2, htXs, htX0, htX1, htG, matsubaraGreen_def]
              rw [← zero_add (2 * Real.pi), hF_per₂, hBs_p2, hB1_p2]), integral_zero]
    have hsum : (fun q : ℝ × ℝ × ℝ ↦ htdIdt F s q.1 q.2) =
        fun q ↦ (htdJ0 F s q.1 q.2 + htdJ1 F s q.1 q.2) + htdJ2 F s q.1 q.2 := by
      funext q; unfold htdIdt htdJ0 htdJ1 htdJ2 threeTraceDeriv
      refine divergence_identity_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [neg_mul]; abel)
    have h1 := integral_add (hi0.add hi1) hi2; have h2 := integral_add hi0 hi1
    dsimp only [Pi.add_apply] at h1 h2; rw [hsum, h1, h2, hj0, hj1, hj2]; norm_num
  let Φ : ℝ → ℂ := fun s ↦ ∫ q : ℝ × ℝ × ℝ, htI F s q.1 q.2 ∂brillouinMatsubaraMeasure
  have hΦ_deriv s₀ (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt Φ 0 s₀ := by
    have hI_int : Integrable (fun q : ℝ × ℝ × ℝ ↦ htI F s₀ q.1 q.2) brillouinMatsubaraMeasure := by
      simp_rw [htI_eq]; exact integrable_greenInvariantIntegrand (fun i j ↦ (hF_c1 i j).comp
        ((contDiff_const (c := s₀)).prodMk contDiff_id)) (fun p _ ↦ hF_herm s₀ p)
        (fun p _ ↦ hF_unit s₀ p)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := s₀)
      (s := Set.Ioo (-1 : ℝ) 2) (μ := brillouinMatsubaraMeasure) (F := fun s q ↦ htI F s q.1 q.2)
      (F' := fun s q ↦ htdIdt F s q.1 q.2) (bound := fun q ↦ C_dom * (1 + q.1 ^ 2)⁻¹)
      (Ioo_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2])) (Eventually.of_forall fun s ↦
        (continuous_slice1 hI_c s).aestronglyMeasurable) hI_int (continuous_slice1 hdI_c
        s₀).aestronglyMeasurable (ae_of_all _ fun q s hs ↦ (hDer_bd s (Ioo_subset_Icc_self hs)
        q.1 q.2).1) (integrable_inv_one_add_sq_bm C_dom) (ae_of_all _ fun q s _ ↦
        hDer_s s q.1 q.2)).2
    rwa [hPhi_zero s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩] at hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ) (f' := fun _ ↦ (0 : ℂ))
    (fun s hs ↦ hΦ_deriv s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h; rw [greenTopologicalInvariant_def,
    greenTopologicalInvariant_def]; congr 1; simpa only [Φ, htI_eq] using sub_eq_zero.mp h.symm

/-- **Homotopy invariance of the Matsubara Green's-function topological invariant.**
If $H : \mathbb{R} \times \mathbb{R}^2 \to M_\iota(\mathbb{C})$ has $C^2$ entries and, for each
$s \in [0, 1]$, $H(s, \cdot)$ is $2\pi$-periodic in both momentum variables as well as Hermitian
and invertible on $[0, 2\pi]^2$, then
`greenTopologicalInvariant (H 1) = greenTopologicalInvariant (H 0)`. -/
theorem greenTopologicalInvariant_homotopy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → ℝ × ℝ → Matrix ι ι ℂ}
    (hH_diff : ∀ i j, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2 i j))
    (hH_per₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p₁ p₂ : ℝ, H s (p₁ + 2 * Real.pi, p₂) = H s (p₁, p₂))
    (hH_per₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p₁ p₂ : ℝ, H s (p₁, p₂ + 2 * Real.pi) = H s (p₁, p₂))
    (hH_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        (H s p).IsHermitian)
    (hH_unit : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        IsUnit (H s p)) :
    greenTopologicalInvariant (H 1) = greenTopologicalInvariant (H 0) := by
  let Ht : ℝ → ℝ × ℝ → Matrix ι ι ℂ := fun s p ↦ H (smoothClamp s) p
  have hHt_per₁ s : ∀ p₁ p₂, Ht s (p₁ + 2 * Real.pi, p₂) = Ht s (p₁, p₂) :=
    hH_per₁ _ (smoothClamp_mem s)
  have hHt_per₂ s : ∀ p₁ p₂, Ht s (p₁, p₂ + 2 * Real.pi) = Ht s (p₁, p₂) :=
    hH_per₂ _ (smoothClamp_mem s)
  rw [(show H 1 = Ht 1 by ext p i j; simp [Ht, smoothClamp]),
    (show H 0 = Ht 0 by ext p i j; simp [Ht, smoothClamp])]
  exact greenTopologicalInvariant_eq_of_c2_periodic
    (fun i j ↦ (hH_diff i j).comp ((contDiff_smoothClamp.comp contDiff_fst).prodMk contDiff_snd))
    hHt_per₁ hHt_per₂ (fun s p ↦ shift_period_eq (hHt_per₁ s) (hHt_per₂ s) p ▸
      hH_herm _ (smoothClamp_mem s) _ ⟨wrap2Pi_mem p.1, wrap2Pi_mem p.2⟩)
    (fun s p ↦ shift_period_eq (hHt_per₁ s) (hHt_per₂ s) p ▸
      hH_unit _ (smoothClamp_mem s) _ ⟨wrap2Pi_mem p.1, wrap2Pi_mem p.2⟩)

end HomotopyInvariance

end Matrix
