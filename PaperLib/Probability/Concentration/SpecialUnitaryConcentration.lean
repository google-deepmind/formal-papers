/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.Concentration.SpecialUnitaryLie
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import PaperLib.Probability.Concentration.SpecialUnitaryGamma2
import PaperLib.Probability.Concentration.SpecialUnitarySobolev
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Concentration of Measure on the Special Unitary Group

This module derives sub-Gaussian moment-generating-function and tail concentration bounds for
Frobenius-Lipschitz functions under normalized Haar measure on
`Matrix.specialUnitaryGroup (Fin m) ℂ` ($m \ge 1$) unconditionally under standard Lean axioms.

Starting from the polynomial Bakry–Émery logarithmic Sobolev inequality
`PaperLib.Probability.specialUnitaryHaar_logSobolev_matPoly`, we apply Herbst's argument via
Taylor polynomial approximation of $e^{\lambda f}$ to obtain the exact sub-Gaussian MGF bound
$\int e^{\lambda (f - \mathbb{E} f)} \, \mathrm{d}\mu \le e^{\lambda^2 L^2 / m}$ for every
matrix polynomial $f$ with $\Gamma(f, f) \le L^2$ on $\mathsf{SU}(m)$. Convolving an arbitrary
Frobenius-$\kappa$-Lipschitz function on $\mathsf{SU}(m)$ with the positive polynomial kernel
$K_N(W) = \bigl(\frac{1}{2} + \frac{\mathrm{Re}\,\mathrm{Tr}(W)}{2m}\bigr)^N$ preserves the
exact Lipschitz constant $\kappa$, yields degree-$\le N$ matrix polynomials, and converges
pointwise to $f$, extending the sub-Gaussian MGF bound to all Frobenius-Lipschitz functions.

## Main results

* `PaperLib.Probability.specialUnitaryHaar_mgf_le`: for $m \ge 1$, Haar probability measure $\mu$
  on $\mathsf{SU}(m)$, any Frobenius-$\kappa$-Lipschitz function $f : \mathsf{SU}(m) \to \mathbb{R}$
  ($\kappa \ge 0$), and any $\lambda \in \mathbb{R}$,
  $\int \exp(\lambda (f(U) - \int f \, \mathrm{d}\mu)) \, \mathrm{d}\mu(U)
  \le \exp(\lambda^2 \kappa^2 / m)$.
* `PaperLib.Probability.specialUnitaryHaar_concentration`: for $m \ge 1$, $\kappa > 0$, $t > 0$,
  $\mu \{ U \mid f(U) - \int f \, \mathrm{d}\mu \ge t \} \le \exp(-m t^2 / (4 \kappa^2))$.

## References

* D. Bakry and M. Émery (1985), *Diffusions hypercontractives*, Séminaire de probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, pp. 177–206, doi:10.1007/BFb0075847.
* M. Ledoux (2001), *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  89, American Mathematical Society, Chapter 5, doi:10.1090/surv/089.
* E. S. Meckes (2019), *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts
  in Mathematics 218, Cambridge University Press, Chapter 5, doi:10.1017/9781108303453.
* Shima Bab Hadiashar, Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*,
  arXiv:1905.02110 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

/-! ### Taylor Polynomial Bounds and Herbst's Argument on `matPoly` -/

private lemma continuous_sum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def expTrunc (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), x ^ j / (j.factorial : ℝ)

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma abs_exp_sub_expTrunc_le {x M : ℝ} (hx : |x| ≤ M) (N : ℕ) :
    |Real.exp x - expTrunc N x| ≤ Real.exp M - expTrunc N M := by
  have h1 : HasSum (fun j : ℕ ↦ x ^ (j + (N + 1)) / ((j + (N + 1)).factorial : ℝ))
      (Real.exp x - expTrunc N x) :=
    (hasSum_nat_add_iff' (N + 1)).2 (hasSum_exp_real x)
  have h2 : HasSum (fun j : ℕ ↦ M ^ (j + (N + 1)) / ((j + (N + 1)).factorial : ℝ))
      (Real.exp M - expTrunc N M) :=
    (hasSum_nat_add_iff' (N + 1)).2 (hasSum_exp_real M)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg x) hx
  have hnorm_le : ∀ j : ℕ, ‖x ^ (j + (N + 1)) / ((j + (N + 1)).factorial : ℝ)‖ ≤
      M ^ (j + (N + 1)) / ((j + (N + 1)).factorial : ℝ) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (Nat.cast_pos (α := ℝ).2 (Nat.factorial_pos _))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)
  have hsumm_norm : Summable (fun j : ℕ ↦
      ‖x ^ (j + (N + 1)) / ((j + (N + 1)).factorial : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) hnorm_le h2.summable
  rw [← h1.tsum_eq, ← h2.tsum_eq, ← Real.norm_eq_abs]
  exact le_trans (norm_tsum_le_tsum_norm hsumm_norm)
    (hsumm_norm.tsum_le_tsum hnorm_le h2.summable)

private lemma abs_expTrunc_le_exp {x M : ℝ} (hx : |x| ≤ M) (N : ℕ) :
    |expTrunc N x| ≤ Real.exp M := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg x) hx
  have h1 : |expTrunc N x| ≤ expTrunc N M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_div, abs_pow, abs_of_pos (Nat.cast_pos (α := ℝ).2 (Nat.factorial_pos _))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)
  have h2 : expTrunc N M ≤ Real.exp M := by
    rw [← (hasSum_exp_real M).tsum_eq]
    exact (hasSum_exp_real M).summable.sum_le_tsum (Finset.range (N + 1))
      (fun j _ ↦ div_nonneg (pow_nonneg hM_nonneg j) (by positivity))
  exact le_trans h1 h2

private lemma tendsto_expTrunc (x : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ expTrunc N x) Filter.atTop (nhds (Real.exp x)) := by
  have h := (hasSum_exp_real x).tendsto_sum_nat
  exact h.comp (Filter.tendsto_add_atTop_nat 1)

private lemma suDirDeriv_pow {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    ∀ j : ℕ, suDirDeriv X (fun V ↦ f V ^ j) U =
      (j : ℝ) * f U ^ (j - 1) * suDirDeriv X f U
  | 0 => by simp
  | j + 1 => by
    have hpow_diff : DifferentiableAt ℝ ((fun V ↦ f V ^ j) ∘ (suFrobEquiv m).symm)
        (suFrobEquiv m U) := hf.pow j
    have hfn : (fun V ↦ f V ^ (j + 1)) = fun V ↦ f V ^ j * f V := by
      funext V; exact pow_succ _ _
    rw [hfn, suDirDeriv_mul X hpow_diff hf, suDirDeriv_pow X hf j]
    cases j with
    | zero => simp
    | succ j' =>
      push_cast
      rw [pow_succ]
      ring

private lemma suDirDeriv_expTrunc_comp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (s : ℝ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) (N : ℕ) :
    suDirDeriv X (fun V ↦ expTrunc (N + 1) (s * f V)) U =
      expTrunc N (s * f U) * (s * suDirDeriv X f U) := by
  have hsf : DifferentiableAt ℝ ((fun V ↦ s * f V) ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
    hf.const_mul s
  have hpow : ∀ n : ℕ, DifferentiableAt ℝ ((fun V ↦ (s * f V) ^ n) ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m U) := fun n ↦ hsf.pow n
  have hterm_diff : ∀ j ∈ Finset.range (N + 2),
      DifferentiableAt ℝ ((fun V ↦ (s * f V) ^ j / (j.factorial : ℝ)) ∘ (suFrobEquiv m).symm)
        (suFrobEquiv m U) := fun j _ ↦ by
    have h := (hpow j).const_mul ((j.factorial : ℝ)⁻¹)
    simpa [Function.comp_def, div_eq_inv_mul] using h
  unfold expTrunc
  rw [suDirDeriv_sum (Finset.range (N + 2)) X
    (fun j V ↦ (s * f V) ^ j / (j.factorial : ℝ)) hterm_diff]
  rw [Finset.sum_range_succ']
  have h0 : suDirDeriv X (fun V ↦ (s * f V) ^ 0 / ((0 : ℕ).factorial : ℝ)) U = 0 := by
    simp
  rw [h0, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv : (fun V ↦ (s * f V) ^ (j + 1) / ((j + 1).factorial : ℝ)) =
      fun V ↦ ((j + 1).factorial : ℝ)⁻¹ * (s * f V) ^ (j + 1) := by
    funext V; rw [div_eq_inv_mul]
  rw [hdiv, suDirDeriv_smul X _ (hpow (j + 1)), suDirDeriv_pow X hsf (j + 1),
    suDirDeriv_smul X s hf]
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (j.factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, hfac]
  field_simp [hne1, hne2]

private lemma ent_exp_le_of_matPoly {m k : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} (hf : f ∈ matPoly m k) {L : ℝ}
    (hgam : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) ≤ L ^ 2)
    (s : ℝ) :
    (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) *
          (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) -
      (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) *
      Real.log (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) ≤
      (s ^ 2 * L ^ 2 / (m : ℝ)) *
        ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) := contDiff_of_mem_matPoly hf
  have hcont_f : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hf_cd.continuous.comp ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_const.mul hcont_f).continuousOn
  set M := max B 0
  have hM_nonneg : 0 ≤ M := le_max_right B 0
  have hsf_le : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      |s * f (U : Matrix (Fin m) (Fin m) ℂ)| ≤ M := fun U ↦
    le_trans (by simpa [Real.norm_eq_abs] using hB U (Set.mem_univ U)) (le_max_left B 0)
  have htail0 : Filter.Tendsto (fun N : ℕ ↦ Real.exp M - expTrunc N M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Real.exp M)).sub (tendsto_expTrunc M)
  have hpos_ev : ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp M - expTrunc (N + 1) M ≤ Real.exp (-M) / 2 := by
    have hlt : ∀ᶠ N : ℕ in Filter.atTop, Real.exp M - expTrunc N M < Real.exp (-M) / 2 :=
      htail0.eventually (gt_mem_nhds (by positivity))
    exact (Filter.tendsto_add_atTop_nat 1).eventually hlt |>.mono fun _ h ↦ le_of_lt h
  let u : ℕ → Matrix (Fin m) (Fin m) ℂ → ℝ := fun N A ↦ expTrunc (N + 1) (s * f A)
  have hu_mem : ∀ N : ℕ, u N ∈ matPoly m (k * (N + 1)) := by
    intro N
    have hsf_mem : (fun A ↦ s * f A) ∈ matPoly m k := (matPoly m k).smul_mem s hf
    have hfn : u N = ∑ j ∈ Finset.range (N + 2),
        ((j.factorial : ℝ)⁻¹ • fun A ↦ (s * f A) ^ j) := by
      funext A
      simp [u, expTrunc, Finset.sum_apply, div_eq_inv_mul]
    rw [hfn]
    refine Submodule.sum_mem (matPoly m (k * (N + 1))) fun j hj ↦ ?_
    have hj_le : j ≤ N + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (matPoly m (k * (N + 1))).smul_mem _
      (matPoly_mono (Nat.mul_le_mul_left k hj_le) (pow_mem_matPoly hsf_mem j))
  have hu_pos_ev : ∀ᶠ N : ℕ in Filter.atTop, ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Real.exp (-M) / 2 ≤ u N (U : Matrix (Fin m) (Fin m) ℂ) := by
    refine hpos_ev.mono fun N hN U ↦ ?_
    have hexp_ge : Real.exp (-M) ≤ Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) :=
      Real.exp_le_exp.2 (neg_le_of_abs_le (hsf_le U))
    have hdiff := abs_exp_sub_expTrunc_le (hsf_le U) (N + 1)
    have hsub := le_trans (le_abs_self _) hdiff
    dsimp only [u]
    linarith
  have hu_le : ∀ N : ℕ, ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      u N (U : Matrix (Fin m) (Fin m) ℂ) ≤ Real.exp M := fun N U ↦
    le_trans (le_abs_self _) (abs_expTrunc_le_exp (hsf_le U) (N + 1))
  have hgam_u : ∀ N : ℕ, ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma (u N) (u N) (U : Matrix (Fin m) (Fin m) ℂ) =
        (expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) ^ 2 *
          (s ^ 2 * suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    intro N U
    simp only [suGamma_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hd := suDirDeriv_expTrunc_comp (suE m a) s (U := (U : Matrix (Fin m) (Fin m) ℂ))
      (hf_cd.contDiffAt.differentiableAt (by simp)) N
    change suDirDeriv (suE m a) (fun V ↦ expTrunc (N + 1) (s * f V))
      (U : Matrix (Fin m) (Fin m) ℂ) * _ = _
    rw [hd]
    ring
  have hlsi_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          u N (U : Matrix (Fin m) (Fin m) ℂ) * Real.log (u N (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) -
        (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, u N (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) *
        Real.log (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          u N (U : Matrix (Fin m) (Fin m) ℂ) ∂μ) ≤
        (1 / (m : ℝ)) * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          (expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) ^ 2 /
            u N (U : Matrix (Fin m) (Fin m) ℂ) *
            (s ^ 2 * L ^ 2) ∂μ := by
    refine hu_pos_ev.mono fun N hN ↦ ?_
    have hpos : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        0 < u N (U : Matrix (Fin m) (Fin m) ℂ) :=
      fun U ↦ lt_of_lt_of_le (by positivity) (hN U)
    have h1 := specialUnitaryHaar_logSobolev_matPoly hm μ (hu_mem N) hpos
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hcont_uN : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        u N (U : Matrix (Fin m) (Fin m) ℂ)) := by
      simpa [Function.comp_def] using
        (contDiff_of_mem_matPoly (hu_mem N)).continuous.comp
          ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
    have hcont_prev : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) := by
      unfold expTrunc
      exact continuous_sum_local _ _ fun j _ ↦ ((continuous_const.mul hcont_f).pow j).div_const _
    have hcont_gam : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suGamma (u N) (u N) (U : Matrix (Fin m) (Fin m) ℂ)) := by
      have h2 : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) := by
        simp_rw [suGamma_apply]
        refine continuous_sum_local _ _ fun a _ ↦ ?_
        have hd : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ)) := by
          simpa [Function.comp_def] using
            (contDiffOn_suDirDeriv (X := suE m a) isOpen_univ
              hf_cd.contDiffOn).continuousOn.comp_continuous
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal) (fun _ ↦ Set.mem_univ _)
        exact hd.mul hd
      exact ((hcont_prev.pow 2).mul (continuous_const.mul h2)).congr fun U ↦ (hgam_u N U).symm
    refine MeasureTheory.integral_mono
      ((hcont_gam.div hcont_uN fun U ↦ ne_of_gt (hpos U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((((hcont_prev.pow 2).div hcont_uN fun U ↦ ne_of_gt (hpos U)).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U ↦ ?_
    rw [hgam_u N U, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (le_of_lt (hpos U)))
    exact mul_le_mul_of_nonneg_left (hgam U) (sq_nonneg s)
  have hcont_uN : ∀ N, Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      u N (U : Matrix (Fin m) (Fin m) ℂ)) := fun N ↦ by
    simpa [Function.comp_def] using
      (contDiff_of_mem_matPoly (hu_mem N)).continuous.comp
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
  have hZ_lim : Filter.Tendsto
      (fun N ↦ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, u N (U : Matrix (Fin m) (Fin m) ℂ) ∂μ)
      Filter.atTop
      (nhds (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ Real.exp M)
      (Filter.Eventually.of_forall fun N ↦ (hcont_uN N).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun U ↦ by
        simpa [Real.norm_eq_abs, u] using abs_expTrunc_le_exp (hsf_le U) (N + 1))
      (integrable_const (Real.exp M))
      (Filter.Eventually.of_forall fun U ↦
        (tendsto_expTrunc (s * f (U : Matrix (Fin m) (Fin m) ℂ))).comp
          (Filter.tendsto_add_atTop_nat 1))
  have hZ_pos : 0 < ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
    have hge : Real.exp (-M) ≤ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
      calc Real.exp (-M) = ∫ _ : Matrix.specialUnitaryGroup (Fin m) ℂ, Real.exp (-M) ∂μ := by simp
        _ ≤ _ := MeasureTheory.integral_mono (integrable_const _)
            ((Real.continuous_exp.comp
              (continuous_const.mul hcont_f)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun U ↦ Real.exp_le_exp.2 (neg_le_of_abs_le (hsf_le U))
    exact lt_of_lt_of_le (Real.exp_pos (-M)) hge
  have hxlogx_lim : Filter.Tendsto
      (fun N ↦ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        u N (U : Matrix (Fin m) (Fin m) ℂ) * Real.log (u N (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ)
      Filter.atTop
      (nhds (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) *
          (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ)) := by
    have hIcc_pos : Real.exp (-M) / 2 ≤ Real.exp M := by
      have h1 : Real.exp (-M) ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-M)]
    have hcomp_Icc : IsCompact (Set.Icc (Real.exp (-M) / 2) (Real.exp M)) := isCompact_Icc
    have hcont_xl : ContinuousOn (fun x : ℝ ↦ x * Real.log x)
        (Set.Icc (Real.exp (-M) / 2) (Real.exp M)) :=
      continuousOn_id.mul (continuousOn_id.log fun x hx ↦
        ne_of_gt (lt_of_lt_of_le (by positivity) hx.1))
    obtain ⟨C, hC⟩ := hcomp_Icc.exists_bound_of_continuousOn hcont_xl
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C)
      (hu_pos_ev.mono fun N hN ↦
        ((hcont_uN N).mul ((hcont_uN N).log fun U ↦
          ne_of_gt (lt_of_lt_of_le (by positivity) (hN U)))).aestronglyMeasurable)
      (hu_pos_ev.mono fun N hN ↦ Filter.Eventually.of_forall fun U ↦
        hC (u N (U : Matrix (Fin m) (Fin m) ℂ)) ⟨hN U, hu_le N U⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U ↦ by
        have ht := (tendsto_expTrunc (s * f (U : Matrix (Fin m) (Fin m) ℂ))).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa [Real.log_exp] using ht.mul (ht.log (ne_of_gt (Real.exp_pos _))))
  have hrhs_lim : Filter.Tendsto
      (fun N ↦ (1 / (m : ℝ)) * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        (expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) ^ 2 /
          u N (U : Matrix (Fin m) (Fin m) ℂ) * (s ^ 2 * L ^ 2) ∂μ)
      Filter.atTop
      (nhds ((s ^ 2 * L ^ 2 / (m : ℝ)) *
        ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ)) := by
    let hC_bound : ℝ := (Real.exp M) ^ 2 / (Real.exp (-M) / 2) * (s ^ 2 * L ^ 2)
    have hlim_int : Filter.Tendsto
        (fun N ↦ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          (expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) ^ 2 /
            u N (U : Matrix (Fin m) (Fin m) ℂ) * (s ^ 2 * L ^ 2) ∂μ)
        Filter.atTop
        (nhds (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) * (s ^ 2 * L ^ 2) ∂μ)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ hC_bound)
        (hu_pos_ev.mono fun N hN ↦ by
          have hcont_prev : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
              expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) := by
            have hmemN : (fun A ↦ expTrunc N (s * f A)) ∈ matPoly m (k * N) := by
              have hsf_mem : (fun A ↦ s * f A) ∈ matPoly m k := (matPoly m k).smul_mem s hf
              have hfn : (fun A ↦ expTrunc N (s * f A)) = ∑ j ∈ Finset.range (N + 1),
                  ((j.factorial : ℝ)⁻¹ • fun A ↦ (s * f A) ^ j) := by
                funext A; simp [expTrunc, Finset.sum_apply, div_eq_inv_mul]
              rw [hfn]
              refine Submodule.sum_mem (matPoly m (k * N)) fun j hj ↦ ?_
              have hj_le : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              exact (matPoly m (k * N)).smul_mem _
                (matPoly_mono (Nat.mul_le_mul_left k hj_le) (pow_mem_matPoly hsf_mem j))
            simpa [Function.comp_def] using
              (contDiff_of_mem_matPoly hmemN).continuous.comp
                ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
          exact (((hcont_prev.pow 2).div (hcont_uN N) fun U ↦
            ne_of_gt (lt_of_lt_of_le (by positivity) (hN U))).mul
            continuous_const).aestronglyMeasurable)
        (hu_pos_ev.mono fun N hN ↦ Filter.Eventually.of_forall fun U ↦ by
          have hposU : 0 < u N (U : Matrix (Fin m) (Fin m) ℂ) :=
            lt_of_lt_of_le (by positivity) (hN U)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
            (le_of_lt hposU)) (by positivity))]
          dsimp only [hC_bound]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsq : (expTrunc N (s * f (U : Matrix (Fin m) (Fin m) ℂ))) ^ 2 ≤
              (Real.exp M) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_expTrunc_le_exp (hsf_le U) N) 2
          exact div_le_div₀ (sq_nonneg _) hsq (by positivity) (hN U))
        (integrable_const hC_bound)
        (Filter.Eventually.of_forall fun U ↦ by
          have ht1 := tendsto_expTrunc (s * f (U : Matrix (Fin m) (Fin m) ℂ))
          have ht2 := ht1.comp (Filter.tendsto_add_atTop_nat 1)
          have hdiv := ((ht1.pow 2).div ht2 (ne_of_gt (Real.exp_pos _))).mul_const (s ^ 2 * L ^ 2)
          have hne : Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ≠ 0 :=
            ne_of_gt (Real.exp_pos _)
          have hsimp : Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2 /
              Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) * (s ^ 2 * L ^ 2) =
              Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) * (s ^ 2 * L ^ 2) := by
            field_simp [hne]
          rwa [hsimp] at hdiv)
    have hmul := hlim_int.const_mul (1 / (m : ℝ))
    have heq : (1 / (m : ℝ)) * (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) * (s ^ 2 * L ^ 2) ∂μ) =
        (s ^ 2 * L ^ 2 / (m : ℝ)) * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
      rw [MeasureTheory.integral_mul_const]
      ring
    rwa [heq] at hmul
  exact le_of_tendsto_of_tendsto (hxlogx_lim.sub (hZ_lim.mul (hZ_lim.log (ne_of_gt hZ_pos))))
    hrhs_lim hlsi_ev

private lemma mgf_le_of_matPoly_nonneg {m k : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} (hf : f ∈ matPoly m k) {L : ℝ}
    (hgam : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) ≤ L ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (f (U : Matrix (Fin m) (Fin m) ℂ) -
          ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, f (V : Matrix (Fin m) (Fin m) ℂ) ∂μ)) ∂μ ≤
      Real.exp (t ^ 2 * L ^ 2 / (m : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hcont_f : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      (contDiff_of_mem_matPoly hf).continuous.comp
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_f.continuousOn
  set M := max B 0
  have hf_le : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      |f (U : Matrix (Fin m) (Fin m) ℂ)| ≤ M := fun U ↦
    le_trans (by simpa [Real.norm_eq_abs] using hB U (Set.mem_univ U)) (le_max_left B 0)
  let Z : ℝ → ℝ := fun s ↦ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
    Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ
  have hZ_pos : ∀ s : ℝ, 0 < Z s := fun s ↦ by
    have hge : Real.exp (-(|s| * M)) ≤ Z s := by
      calc Real.exp (-(|s| * M)) =
            ∫ _ : Matrix.specialUnitaryGroup (Fin m) ℂ, Real.exp (-(|s| * M)) ∂μ := by simp
        _ ≤ Z s := MeasureTheory.integral_mono (integrable_const _)
            ((Real.continuous_exp.comp
              (continuous_const.mul hcont_f)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun U ↦ Real.exp_le_exp.2 (neg_le_of_abs_le (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le U) (abs_nonneg s)))
    exact lt_of_lt_of_le (Real.exp_pos _) hge
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      f (U : Matrix (Fin m) (Fin m) ℂ) * Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) s := by
    intro s
    have hbound : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ, ∀ r ∈ Set.Icc (s - 1) (s + 1),
        ‖f (U : Matrix (Fin m) (Fin m) ℂ) * Real.exp (r * f (U : Matrix (Fin m) (Fin m) ℂ))‖ ≤
          M * Real.exp ((|s| + 1) * M) := by
      intro U r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hr_le : |r| ≤ |s| + 1 := abs_le.2 ⟨by linarith [hr.1, neg_abs_le s],
        by linarith [hr.2, le_abs_self s]⟩
      have hrf : r * f (U : Matrix (Fin m) (Fin m) ℂ) ≤ (|s| + 1) * M := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_mul hr_le (hf_le U) (abs_nonneg _) (by positivity)
      exact mul_le_mul (hf_le U) (Real.exp_le_exp.2 hrf) (le_of_lt (Real.exp_pos _))
        (le_max_right B 0)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun r (U : Matrix.specialUnitaryGroup (Fin m) ℂ) ↦
        Real.exp (r * f (U : Matrix (Fin m) (Fin m) ℂ)))
      (s := Set.Icc (s - 1) (s + 1))
      (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun r ↦
        (Real.continuous_exp.comp (continuous_const.mul hcont_f)).aestronglyMeasurable)
      ((Real.continuous_exp.comp (continuous_const.mul hcont_f)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcont_f.mul (Real.continuous_exp.comp
        (continuous_const.mul hcont_f))).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
      (integrable_const _)
      (Filter.Eventually.of_forall fun U r _ ↦ by
        have h1 := ((hasDerivAt_id' r).mul_const (f (U : Matrix (Fin m) (Fin m) ℂ))).exp
        exact h1.congr_deriv (by ring))).2
  set μf := ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, f (V : Matrix (Fin m) (Fin m) ℂ) ∂μ
  let H : ℝ → ℝ := fun s ↦ if s = 0 then μf else Real.log (Z s) / s
  have hH_cont : ContinuousOn H (Set.Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with rfl | hs_pos
    · have hlogZ0 : HasDerivAt (fun r ↦ Real.log (Z r)) μf 0 := by
        have h1 := (hZ_deriv 0).log (ne_of_gt (hZ_pos 0))
        have hZ0 : Z 0 = 1 := by simp [Z]
        have hZ'0 : (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
            f (U : Matrix (Fin m) (Fin m) ℂ) *
              Real.exp (0 * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) = μf := by simp [μf]
        simpa [hZ0, hZ'0] using h1
      have hslope := hlogZ0.tendsto_slope_zero_right
      have hZ0_log : Real.log (Z 0) = 0 := by simp [Z]
      have hlim_pos : Filter.Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds (H 0)) := by
        have hH0 : H 0 = μf := by simp [H]
        rw [hH0]
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp [H, ne_of_gt hr, hZ0_log, div_eq_inv_mul]
      have hIci : Set.Ici (0 : ℝ) = insert (0 : ℝ) (Set.Ioi 0) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [ContinuousWithinAt, hIci, nhdsWithin_insert]
      exact Filter.Tendsto.sup (tendsto_pure_nhds H 0) hlim_pos
    · have hev : H =ᶠ[nhds s] fun r ↦ Real.log (Z r) / r :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs_pos) fun r hr ↦ by simp [H, ne_of_gt hr]
      have hcont_at : ContinuousAt (fun r ↦ Real.log (Z r) / r) s :=
        (((hZ_deriv s).continuousAt.log (ne_of_gt (hZ_pos s))).div continuousAt_id
          (ne_of_gt hs_pos))
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hH_deriv : ∀ s : ℝ, 0 < s → HasDerivAt H
      ((s * ((∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          f (U : Matrix (Fin m) (Fin m) ℂ) * Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) /
          Z s) - Real.log (Z s)) / s ^ 2) s := by
    intro s hs
    have hev : H =ᶠ[nhds s] fun r ↦ Real.log (Z r) / r :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun r hr ↦ by simp [H, ne_of_gt hr]
    have hd := ((hZ_deriv s).log (ne_of_gt (hZ_pos s))).div (hasDerivAt_id' s) (ne_of_gt hs)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hH_deriv_le : ∀ s : ℝ, 0 < s → deriv H s ≤ L ^ 2 / (m : ℝ) := by
    intro s hs
    rw [(hH_deriv s hs).deriv]
    have hent := ent_exp_le_of_matPoly hm μ hf hgam s
    have hint_eq : ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) *
          (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ =
        s * ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          f (U : Matrix (Fin m) (Fin m) ℂ) *
            Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
    rw [hint_eq] at hent
    change s * (∫ U, f (U : Matrix (Fin m) (Fin m) ℂ) *
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) - Z s * Real.log (Z s) ≤
      s ^ 2 * L ^ 2 / (m : ℝ) * Z s at hent
    have hZs_pos : 0 < Z s := hZ_pos s
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [div_le_iff₀ hs2_pos]
    have hdivZ : s * ((∫ U, f (U : Matrix (Fin m) (Fin m) ℂ) *
        Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) / Z s) - Real.log (Z s) ≤
        s ^ 2 * L ^ 2 / (m : ℝ) := by
      have h1 : (s * (∫ U, f (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) - Z s * Real.log (Z s)) / Z s ≤
          s ^ 2 * L ^ 2 / (m : ℝ) := by
        rw [div_le_iff₀ hZs_pos]; exact hent
      have h2 : (s * (∫ U, f (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) - Z s * Real.log (Z s)) / Z s =
          s * ((∫ U, f (U : Matrix (Fin m) (Fin m) ℂ) *
          Real.exp (s * f (U : Matrix (Fin m) (Fin m) ℂ)) ∂μ) / Z s) - Real.log (Z s) := by
        field_simp [ne_of_gt hZs_pos]
      linarith
    have hring : L ^ 2 / (m : ℝ) * s ^ 2 = s ^ 2 * L ^ 2 / (m : ℝ) := by ring
    linarith
  let Φ : ℝ → ℝ := fun s ↦ (L ^ 2 / (m : ℝ)) * s - H s
  have hΦ_mono : MonotoneOn Φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul continuous_id).continuousOn.sub hH_cont) ?_ ?_
    · intro s hs
      have hs_pos : 0 < s := by simpa [interior_Ici] using hs
      exact (((hasDerivAt_id' s).const_mul (L ^ 2 / (m : ℝ))).fun_sub
        (hH_deriv s hs_pos)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_pos : 0 < s := by simpa [interior_Ici] using hs
      have h1 : HasDerivAt Φ (L ^ 2 / (m : ℝ) * 1 - deriv H s) s := by
        have hdH := hH_deriv s hs_pos
        rw [hdH.deriv]
        exact ((hasDerivAt_id' s).const_mul (L ^ 2 / (m : ℝ))).fun_sub hdH
      rw [h1.deriv]
      linarith [hH_deriv_le s hs_pos]
  have hle := hΦ_mono Set.self_mem_Ici ht ht
  dsimp only [Φ] at hle
  simp only [mul_zero, zero_sub, H, ↓reduceIte, ne_of_gt ht_pos] at hle
  have hlog_le : Real.log (Z t) - t * μf ≤ t ^ 2 * L ^ 2 / (m : ℝ) := by
    have h1 : Real.log (Z t) / t - μf ≤ L ^ 2 / (m : ℝ) * t := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt ht_pos)
    have hlhs : t * (Real.log (Z t) / t - μf) = Real.log (Z t) - t * μf := by
      field_simp [ne_of_gt ht_pos]
    have hrhs : t * (L ^ 2 / (m : ℝ) * t) = t ^ 2 * L ^ 2 / (m : ℝ) := by ring
    linarith
  have hexp_le := Real.exp_le_exp.2 hlog_le
  have hlhs_eq : ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Real.exp (t * (f (U : Matrix (Fin m) (Fin m) ℂ) - μf)) ∂μ =
      Real.exp (Real.log (Z t) - t * μf) := by
    rw [Real.exp_sub, Real.exp_log (hZ_pos t), div_eq_inv_mul, ← Real.exp_neg,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1; ring
  rw [hlhs_eq]
  exact hexp_le

/-! ### Fejér-Like Polynomial Smoothing and Concentration on `SU(m)` -/

private lemma suFrobEquiv_norm_sq_sub_one {m : ℕ} (W : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 =
      2 * (m : ℝ) - 2 * (W : Matrix (Fin m) (Fin m) ℂ).trace.re := by
  have hWW : (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * (W : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp W.property.1
  rw [suFrobEquiv_norm_sq_eq_trace, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hWW, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul]
  simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
    Complex.natCast_re, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  ring

private lemma suFrobEquiv_norm_sq_add_one {m : ℕ} (W : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) + 1)‖ ^ 2 =
      2 * (m : ℝ) + 2 * (W : Matrix (Fin m) (Fin m) ℂ).trace.re := by
  have hWW : (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * (W : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp W.property.1
  rw [suFrobEquiv_norm_sq_eq_trace, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hWW, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul]
  simp only [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Complex.add_re,
    Complex.natCast_re, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  ring

private lemma suGamma_le_sq_of_lipschitz {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm)) {κ : ℝ}
    (hlip : ∀ U V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      |f (U : Matrix (Fin m) (Fin m) ℂ) - f (V : Matrix (Fin m) (Fin m) ℂ)| ≤
        κ * ‖suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) - (V : Matrix (Fin m) (Fin m) ℂ))‖)
    (U : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) ≤ κ ^ 2 := by
  let Y : Matrix (Fin m) (Fin m) ℂ :=
    ∑ a, suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ) • suE m a
  have hY_su : IsSUAlg Y := by
    have : ∀ s : Finset (Fin (Module.finrank ℝ (suSubmodule m))),
        IsSUAlg (∑ a ∈ s, suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ) • suE m a) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isSUAlg_zero m
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isSUAlg_add (isSUAlg_smul _ (isSUAlg_suE m a)) ih
    exact this Finset.univ
  have hY_norm_sq : ‖suFrobEquiv m Y‖ ^ 2 = suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) := by
    have hY_frob : suFrobEquiv m Y =
        ∑ a, suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ) •
          (suBasis m a : EuclideanSpace ℝ (Fin m × Fin m × Bool)) := by
      simp only [Y, map_sum, map_smul, suFrobEquiv_suE]
    rw [hY_frob, ← real_inner_self_eq_norm_sq, inner_sum, suGamma_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner, real_inner_self_eq_norm_sq,
        (suBasis m).orthonormal.1 a]
      simp
    · intro a' _ ha'
      rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner,
        (suBasis m).orthonormal.2 ha']
      simp
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hdir_Y : suDirDeriv Y f (U : Matrix (Fin m) (Fin m) ℂ) =
      suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) := by
    dsimp only [Y]
    rw [suDirDeriv_sum_X, suGamma_apply]
  let φ : ℝ → ℝ := fun t ↦ f ((U : Matrix (Fin m) (Fin m) ℂ) *
    (suExp (t • Y) (isSUAlg_smul t hY_su) : Matrix (Fin m) (Fin m) ℂ))
  have hφ0 : φ 0 = f (U : Matrix (Fin m) (Fin m) ℂ) := by
    have h0 : (suExp ((0 : ℝ) • Y) (isSUAlg_smul 0 hY_su) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      rw [suExp_zero Y hY_su]; rfl
    dsimp only [φ]; rw [h0, Matrix.mul_one]
  have hφ_deriv : HasDerivAt φ (suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) 0 := by
    rw [← hdir_Y]
    exact hasDerivAt_comp_suExp_zero hY_su (hf.contDiffAt.differentiableAt (by simp))
  have hlhs_tendsto : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suGamma f f (U : Matrix (Fin m) (Fin m) ℂ))) := by
    simpa [smul_eq_mul, zero_add] using hφ_deriv.tendsto_slope_zero_right
  let γ : ℝ → EuclideanSpace ℝ (Fin m × Fin m × Bool) := fun t ↦
    suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) *
      (suExp (t • Y) (isSUAlg_smul t hY_su) : Matrix (Fin m) (Fin m) ℂ))
  have hγ0 : γ 0 = suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) := by
    have h0 : (suExp ((0 : ℝ) • Y) (isSUAlg_smul 0 hY_su) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      rw [suExp_zero Y hY_su]; rfl
    dsimp only [γ]; rw [h0, Matrix.mul_one]
  have hγ_deriv : HasDerivAt γ (suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) * Y)) 0 := by
    have h0 : (suExp ((0 : ℝ) • Y) (isSUAlg_smul 0 hY_su) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      rw [suExp_zero Y hY_su]; rfl
    have h1 := hasDerivAt_suFrobEquiv_mul_suExp (U : Matrix (Fin m) (Fin m) ℂ) hY_su 0
    rw [h0, Matrix.mul_one] at h1
    exact h1
  have hrhs_tendsto : Filter.Tendsto (fun t : ℝ ↦ κ * ‖t⁻¹ • (γ t - γ 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (κ * ‖suFrobEquiv m Y‖)) := by
    have h1 := (hγ_deriv.tendsto_slope_zero_right).norm.const_mul κ
    have hnorm_UY : ‖suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) * Y)‖ = ‖suFrobEquiv m Y‖ :=
      suFrobEquiv_norm_mul_unitary_left (U : Matrix (Fin m) (Fin m) ℂ) U.property.1 Y
    simpa [zero_add, hnorm_UY] using h1
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ * (φ t - φ 0) ≤ κ * ‖t⁻¹ • (γ t - γ 0)‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlip_t := hlip (U * suExp (t • Y) (isSUAlg_smul t hY_su)) U
    have hsub : φ t - φ 0 ≤ |φ t - φ 0| := le_abs_self _
    have hφt : φ t = f ((U * suExp (t • Y) (isSUAlg_smul t hY_su) :
        Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := rfl
    have hnorm_eq : ‖t⁻¹ • (γ t - γ 0)‖ = t⁻¹ * ‖suFrobEquiv m
        (((U * suExp (t • Y) (isSUAlg_smul t hY_su) : Matrix.specialUnitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), hγ0, ← map_sub]
      rfl
    rw [← hφ0, ← hφt] at hlip_t
    rw [hnorm_eq]
    calc t⁻¹ * (φ t - φ 0) ≤ t⁻¹ * |φ t - φ 0| :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt (inv_pos.2 ht))
      _ ≤ t⁻¹ * (κ * ‖suFrobEquiv m (((U * suExp (t • Y) (isSUAlg_smul t hY_su) :
            Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) -
            (U : Matrix (Fin m) (Fin m) ℂ))‖) :=
          mul_le_mul_of_nonneg_left hlip_t (le_of_lt (inv_pos.2 ht))
      _ = κ * (t⁻¹ * ‖suFrobEquiv m (((U * suExp (t • Y) (isSUAlg_smul t hY_su) :
            Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) -
            (U : Matrix (Fin m) (Fin m) ℂ))‖) := by ring
  have hle_lim : suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) ≤ κ * ‖suFrobEquiv m Y‖ :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto hle_ev
  have hsq : (suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2 ≤
      κ ^ 2 * suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) := by
    calc (suGamma f f (U : Matrix (Fin m) (Fin m) ℂ)) ^ 2
        ≤ (κ * ‖suFrobEquiv m Y‖) ^ 2 :=
          pow_le_pow_left₀ (suGamma_nonneg f _) hle_lim 2
      _ = κ ^ 2 * ‖suFrobEquiv m Y‖ ^ 2 := mul_pow _ _ 2
      _ = κ ^ 2 * suGamma f f (U : Matrix (Fin m) (Fin m) ℂ) := by rw [hY_norm_sq]
  rcases eq_or_lt_of_le (suGamma_nonneg f (U : Matrix (Fin m) (Fin m) ℂ)) with h0 | hpos
  · rw [← h0]; exact sq_nonneg κ
  · nlinarith

/-- **Sub-Gaussian MGF Bound on `SU(m)`**:
For `m ≥ 1`, Haar probability measure `μ` on `Matrix.specialUnitaryGroup (Fin m) ℂ`, any
`κ`-Lipschitz function `f : Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ` with respect to the
Frobenius norm (`κ ≥ 0`), and any `t : ℝ`,
$$\int_{\mathsf{SU}(m)} \exp\bigl(t (f(U) - \int f \, \mathrm{d}\mu)\bigr) \, \mathrm{d}\mu(U)
  \le \exp\left(\frac{t^2 \kappa^2}{m}\right).$$ -/
theorem specialUnitaryHaar_mgf_le {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    (f : Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hlip : ∀ U V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      |f U - f V| ≤ κ * ‖suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) -
        (V : Matrix (Fin m) (Fin m) ℂ))‖)
    (t : ℝ) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (f U - ∫ V, f V ∂μ)) ∂μ ≤
      Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) := by
  have : μ.IsOpenPosMeasure :=
    MeasureTheory.isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
      (by simp)
  have : μ.IsInvInvariant :=
    Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hcont_f : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro U
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_d : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        κ * ‖suFrobEquiv m ((V : Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ))‖) :=
      continuous_const.mul
        ((continuous_suFrobEquiv m).comp (continuous_subtypeVal.sub continuous_const)).norm
    have hmem : {V : Matrix.specialUnitaryGroup (Fin m) ℂ |
        κ * ‖suFrobEquiv m ((V : Matrix (Fin m) (Fin m) ℂ) -
          (U : Matrix (Fin m) (Fin m) ℂ))‖ < ε} ∈ nhds U :=
      (isOpen_lt hcont_d continuous_const).mem_nhds (by simpa using hε)
    refine Filter.Eventually.mono hmem fun V hV ↦ ?_
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hlip V U) hV
  obtain ⟨B_raw, hB_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_f.continuousOn
  set B_f := max B_raw 0
  have hBf_nonneg : 0 ≤ B_f := le_max_right _ _
  have hf_bdd : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ, |f V| ≤ B_f := fun V ↦
    le_trans (by simpa [Real.norm_eq_abs] using hB_raw V (Set.mem_univ V)) (le_max_left _ _)
  let K1 : Matrix (Fin m) (Fin m) ℂ → ℝ :=
    fun W ↦ (1 / 2 : ℝ) + W.trace.re / (2 * (m : ℝ))
  let K_raw : ℕ → Matrix (Fin m) (Fin m) ℂ → ℝ := fun N W ↦ (K1 W) ^ N
  have hK1_eq : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
      K1 (W : Matrix (Fin m) (Fin m) ℂ) =
        1 - ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 / (4 * (m : ℝ)) := by
    intro W
    dsimp only [K1]
    rw [suFrobEquiv_norm_sq_sub_one W]
    field_simp [ne_of_gt hm_real]
    ring
  have hK1_nonneg : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
      0 ≤ K1 (W : Matrix (Fin m) (Fin m) ℂ) := by
    intro W
    have h1 : 0 ≤ ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) + 1)‖ ^ 2 := sq_nonneg _
    rw [suFrobEquiv_norm_sq_add_one W] at h1
    dsimp only [K1]
    have h2 : -(m : ℝ) ≤ (W : Matrix (Fin m) (Fin m) ℂ).trace.re := by linarith
    have h3 : -(1 / 2 : ℝ) ≤ (W : Matrix (Fin m) (Fin m) ℂ).trace.re / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hK1_le_one : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
      K1 (W : Matrix (Fin m) (Fin m) ℂ) ≤ 1 := by
    intro W
    rw [hK1_eq W]
    have h1 : 0 ≤ ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 / (4 * (m : ℝ)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hK1_one : K1 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    have h := hK1_eq 1
    simpa using h
  have hK_raw_nonneg : ∀ N (W : Matrix.specialUnitaryGroup (Fin m) ℂ),
      0 ≤ K_raw N (W : Matrix (Fin m) (Fin m) ℂ) := fun N W ↦ pow_nonneg (hK1_nonneg W) N
  have hcont_K1 : Continuous (fun W : Matrix (Fin m) (Fin m) ℂ ↦ K1 W) := by
    have htr : Continuous (fun W : Matrix (Fin m) (Fin m) ℂ ↦ W.trace.re) := by
      have hfn : (fun W : Matrix (Fin m) (Fin m) ℂ ↦ W.trace.re) =
          fun W ↦ ∑ i : Fin m, (W i i).re := by
        funext W; simp [Matrix.trace, Complex.re_sum]
      rw [hfn]
      exact continuous_sum_local _ _ fun i _ ↦
        Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
    exact continuous_const.add (htr.div_const _)
  have hcont_K : ∀ N, Continuous (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) := fun N ↦
    (hcont_K1.comp continuous_subtypeVal).pow N
  let Z : ℕ → ℝ := fun N ↦
    ∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ, K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ
  have hZ_pos : ∀ N : ℕ, 0 < Z N := by
    intro N
    have hnonneg : 0 ≤ Z N := MeasureTheory.integral_nonneg fun W ↦ hK_raw_nonneg N W
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    have hint : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
      (hcont_K N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (hK_raw_nonneg N) hint).1 h0.symm
    have heq := MeasureTheory.Measure.eq_of_ae_eq hae (hcont_K N) continuous_const
    have h1 := congrFun heq 1
    simp [K_raw, hK1_one] at h1
  let fN : ℕ → Matrix (Fin m) (Fin m) ℂ → ℝ := fun N A ↦
    (Z N)⁻¹ * ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      f V * K_raw N ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * A) ∂μ
  have hfN_mem : ∀ N : ℕ, fN N ∈ matPoly m N := by
    intro N
    let c1 : Matrix.specialUnitaryGroup (Fin m) ℂ → Option (Fin m × Fin m × Bool) → ℝ :=
      fun V opt ↦ match opt with
        | none => 1 / 2
        | some (i, j, true) => ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i).re / (2 * (m : ℝ))
        | some (i, j, false) => -((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i).im / (2 * (m : ℝ))
    have hc1_cont : ∀ opt,
        Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦ c1 V opt) := by
      rintro (_ | ⟨i, j, b⟩)
      · exact continuous_const
      · have hentry : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i)) := by
          have hfn : (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
              ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i)) =
              fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
                star ((V : Matrix (Fin m) (Fin m) ℂ) i j) := by
            funext V; rfl
          rw [hfn]
          exact continuous_star.comp ((continuous_apply j).comp
            ((continuous_apply i).comp continuous_subtypeVal))
        cases b
        · exact ((Complex.continuous_im.comp hentry).neg).div_const _
        · exact (Complex.continuous_re.comp hentry).div_const _
    have hK1_expand : ∀ (V : Matrix.specialUnitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ),
        K1 ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * A) =
          ∑ opt : Option (Fin m × Fin m × Bool), c1 V opt *
            (match opt with | none => (1 : ℝ) | some idx => matCoord m idx A) := by
      intro V A
      rw [Fintype.sum_option]
      dsimp only [K1, c1]
      rw [mul_one]
      congr 1
      have htr : ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * A).trace.re =
          ∑ i : Fin m, ∑ j : Fin m,
            (((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i).re * (A i j).re -
              ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ j i).im * (A i j).im) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
          Complex.mul_re]
        rw [Finset.sum_comm]
      rw [htr, Finset.sum_div]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [matCoord_apply, suFrobEquiv_apply_true, suFrobEquiv_apply_false]
      ring
    have hK_expand : ∀ (V : Matrix.specialUnitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ),
        K_raw N ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * A) =
          ∑ w : Fin N → Option (Fin m × Fin m × Bool),
            (∏ r : Fin N, c1 V (w r)) * matMonom m N w A := by
      intro V A
      dsimp only [K_raw]
      rw [hK1_expand V A, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.prod_mul_distrib, matMonom_apply]
      rfl
    have hfN_eq : fN N = ∑ w : Fin N → Option (Fin m × Fin m × Bool),
        ((Z N)⁻¹ * ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
          f V * (∏ r : Fin N, c1 V (w r)) ∂μ) • matMonom m N w := by
      funext A
      dsimp only [fN]
      simp_rw [hK_expand _ A, Finset.mul_sum]
      have hint_w : ∀ w : Fin N → Option (Fin m × Fin m × Bool),
          Integrable (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            f V * ((∏ r : Fin N, c1 V (w r)) * matMonom m N w A)) μ := fun w ↦ by
        have hprod : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            ∏ r : Fin N, c1 V (w r)) :=
          continuous_prod_local _ _ fun r _ ↦ hc1_cont (w r)
        exact (hcont_f.mul (hprod.mul continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun w _ ↦ hint_w w), Finset.mul_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      have hassoc : (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          f V * ((∏ r : Fin N, c1 V (w r)) * matMonom m N w A)) =
          fun V ↦ (f V * (∏ r : Fin N, c1 V (w r))) * matMonom m N w A := by
        funext V; ring
      rw [hassoc, MeasureTheory.integral_mul_const]
      ring
    rw [hfN_eq]
    exact Submodule.sum_mem (matPoly m N) fun w _ ↦
      (matPoly m N).smul_mem _ (matMonom_mem_matPoly m N w)
  have hfN_conv : ∀ (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      fN N (U : Matrix (Fin m) (Fin m) ℂ) =
        (Z N)⁻¹ * ∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
          f (U * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
    intro N U
    dsimp only [fN]
    congr 1
    rw [← MeasureTheory.integral_mul_left_eq_self
      (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        f V * K_raw N ((V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ))) U]
    rw [← MeasureTheory.integral_inv_eq_self
      (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        f (U * W) * K_raw N (((U * W : Matrix.specialUnitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ))) μ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    have hmat : (((U * W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) =
        (W : Matrix (Fin m) (Fin m) ℂ) := by
      have hUU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff').mp U.property.1
      have hWinv : ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ) = (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        have hmul : (W : Matrix (Fin m) (Fin m) ℂ) * ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) :
            Matrix (Fin m) (Fin m) ℂ) = 1 := by
          exact congrArg Subtype.val (mul_inv_cancel W)
        have hWW : (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * (W : Matrix (Fin m) (Fin m) ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff').mp W.property.1
        calc ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
            = 1 * ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
              rw [Matrix.one_mul]
          _ = ((W : Matrix (Fin m) (Fin m) ℂ)ᴴ * (W : Matrix (Fin m) (Fin m) ℂ)) *
                ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
              rw [hWW]
          _ = (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * ((W : Matrix (Fin m) (Fin m) ℂ) *
                ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) := by
              rw [Matrix.mul_assoc]
          _ = (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by rw [hmul, Matrix.mul_one]
      change ((U : Matrix (Fin m) (Fin m) ℂ) *
        ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))ᴴ *
        (U : Matrix (Fin m) (Fin m) ℂ) = _
      rw [hWinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU, Matrix.mul_one]
    dsimp only
    rw [hmat]
  have hfN_lip : ∀ (N : ℕ) (U₁ U₂ : Matrix.specialUnitaryGroup (Fin m) ℂ),
      |fN N (U₁ : Matrix (Fin m) (Fin m) ℂ) - fN N (U₂ : Matrix (Fin m) (Fin m) ℂ)| ≤
        κ * ‖suFrobEquiv m ((U₁ : Matrix (Fin m) (Fin m) ℂ) -
          (U₂ : Matrix (Fin m) (Fin m) ℂ))‖ := by
    intro N U₁ U₂
    rw [hfN_conv N U₁, hfN_conv N U₂, ← mul_sub]
    have hint1 : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        f (U₁ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
      ((hcont_f.comp (continuous_const.mul continuous_inv)).mul
        (hcont_K N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        f (U₂ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
      ((hcont_f.comp (continuous_const.mul continuous_inv)).mul
        (hcont_K N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.2 (hZ_pos N))]
    have hpt : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
        ‖f (U₁ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) -
          f (U₂ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)‖ ≤
        (κ * ‖suFrobEquiv m ((U₁ : Matrix (Fin m) (Fin m) ℂ) - (U₂ : Matrix (Fin m) (Fin m) ℂ))‖) *
          K_raw N (W : Matrix (Fin m) (Fin m) ℂ) := by
      intro W
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_raw_nonneg N W)]
      refine mul_le_mul_of_nonneg_right ?_ (hK_raw_nonneg N W)
      have h1 := hlip (U₁ * W⁻¹) (U₂ * W⁻¹)
      have hmat : ((U₁ * W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) -
          ((U₂ * W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
          ((U₁ : Matrix (Fin m) (Fin m) ℂ) - (U₂ : Matrix (Fin m) (Fin m) ℂ)) *
            ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
        simp [Matrix.sub_mul]
      rw [hmat, suFrobEquiv_norm_mul_unitary_right _ _ W⁻¹.property.1] at h1
      exact h1
    have hnorm_int : |∫ W, (f (U₁ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) -
        f (U₂ * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) ∂μ| ≤
        ∫ W, (κ * ‖suFrobEquiv m ((U₁ : Matrix (Fin m) (Fin m) ℂ) -
          (U₂ : Matrix (Fin m) (Fin m) ℂ))‖) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
      rw [← Real.norm_eq_abs]
      exact le_trans (MeasureTheory.norm_integral_le_integral_norm _)
        (MeasureTheory.integral_mono (hint1.sub hint2).norm
          ((continuous_const.mul (hcont_K N)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) hpt)
    have hmul := mul_le_mul_of_nonneg_left hnorm_int (le_of_lt (inv_pos.2 (hZ_pos N)))
    rw [MeasureTheory.integral_const_mul] at hmul
    have hcancel : (Z N)⁻¹ * ((κ * ‖suFrobEquiv m ((U₁ : Matrix (Fin m) (Fin m) ℂ) -
        (U₂ : Matrix (Fin m) (Fin m) ℂ))‖) * Z N) =
        κ * ‖suFrobEquiv m ((U₁ : Matrix (Fin m) (Fin m) ℂ) -
          (U₂ : Matrix (Fin m) (Fin m) ℂ))‖ := by
      field_simp [ne_of_gt (hZ_pos N)]
    rwa [hcancel] at hmul
  have hfN_bdd : ∀ (N : ℕ) (U : Matrix.specialUnitaryGroup (Fin m) ℂ),
      |fN N (U : Matrix (Fin m) (Fin m) ℂ)| ≤ B_f := by
    intro N U
    rw [hfN_conv N U, abs_mul, abs_of_pos (inv_pos.2 (hZ_pos N))]
    have hint : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        f (U * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
      ((hcont_f.comp (continuous_const.mul continuous_inv)).mul
        (hcont_K N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : |∫ W, f (U * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ| ≤
        ∫ W, B_f * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
      rw [← Real.norm_eq_abs]
      exact le_trans (MeasureTheory.norm_integral_le_integral_norm _)
        (MeasureTheory.integral_mono hint.norm
          ((continuous_const.mul (hcont_K N)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun W ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_raw_nonneg N W)]
          exact mul_le_mul_of_nonneg_right (hf_bdd _) (hK_raw_nonneg N W))
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.2 (hZ_pos N)))
    rw [MeasureTheory.integral_const_mul] at hmul
    have hcancel : (Z N)⁻¹ * (B_f * Z N) = B_f := by field_simp [ne_of_gt (hZ_pos N)]
    rwa [hcancel] at hmul
  have hfN_tendsto : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      Filter.Tendsto (fun N ↦ fN N (U : Matrix (Fin m) (Fin m) ℂ)) Filter.atTop (nhds (f U)) := by
    intro U
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min (ε / (2 * (κ + 1))) 1
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    have hκδ_lt : κ * δ < ε / 2 := by
      have h1 : δ ≤ ε / (2 * (κ + 1)) := min_le_left _ _
      have h2 : κ * δ ≤ κ * (ε / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left h1 hκ
      have h3 : κ * (ε / (2 * (κ + 1))) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact lt_of_le_of_lt h2 h3
    let B_half : Set (Matrix.specialUnitaryGroup (Fin m) ℂ) :=
      {W | ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ < δ / 2}
    have hB_open : IsOpen B_half :=
      isOpen_lt ((continuous_suFrobEquiv m).comp (continuous_subtypeVal.sub continuous_const)).norm
        continuous_const
    have hB_ne : B_half.Nonempty := ⟨1, by simp [B_half, hδ_pos]⟩
    have hB_pos : 0 < μ.real B_half := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨hB_open.measure_pos μ hB_ne, measure_lt_top μ B_half⟩
    set a := 1 - δ ^ 2 / (4 * (m : ℝ))
    set b := 1 - (δ / 2) ^ 2 / (4 * (m : ℝ))
    have ha_pos : 0 < a := by
      have h1 : δ ^ 2 ≤ 1 := by nlinarith
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h3 : δ ^ 2 / (4 * (m : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      dsimp only [a]; linarith
    have hab : a < b := by
      have h1 : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
      have h2 : (δ / 2) ^ 2 / (4 * (m : ℝ)) < δ ^ 2 / (4 * (m : ℝ)) :=
        div_lt_div_of_pos_right h1 (by positivity)
      dsimp only [a, b]; linarith
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hZ_lb : ∀ N : ℕ, μ.real B_half * b ^ N ≤ Z N := by
      intro N
      have hpt : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Set.indicator B_half (fun _ ↦ b ^ N) W ≤ K_raw N (W : Matrix (Fin m) (Fin m) ℂ) := by
        intro W
        by_cases hW : W ∈ B_half
        · rw [Set.indicator_of_mem hW]
          dsimp only [K_raw]
          rw [hK1_eq W]
          refine pow_le_pow_left₀ (le_of_lt hb_pos) ?_ N
          have hnorm : ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 ≤ (δ / 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hW) 2
          have hdiv : ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 / (4 * (m : ℝ)) ≤
              (δ / 2) ^ 2 / (4 * (m : ℝ)) := div_le_div_of_nonneg_right hnorm (by positivity)
          dsimp only [b]; linarith
        · rw [Set.indicator_of_notMem hW]
          exact hK_raw_nonneg N W
      have hint_ind : Integrable (Set.indicator B_half (fun _ ↦ b ^ N)) μ :=
        (integrable_const (b ^ N)).indicator hB_open.measurableSet
      have hint_K : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
        (hcont_K N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle := MeasureTheory.integral_mono hint_ind hint_K hpt
      rw [MeasureTheory.integral_indicator_const _ hB_open.measurableSet, smul_eq_mul] at hle
      exact hle
    have hr_lt : a / b < 1 := (div_lt_one hb_pos).2 hab
    have hr_nonneg : 0 ≤ a / b := div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos)
    have htend0 : Filter.Tendsto (fun N : ℕ ↦ (2 * B_f / μ.real B_half) * (a / b) ^ N)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).const_mul
        (2 * B_f / μ.real B_half)
    have hev := htend0.eventually (gt_mem_nhds (sub_pos.2 hκδ_lt))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff_eq : fN N (U : Matrix (Fin m) (Fin m) ℂ) - f U =
        (Z N)⁻¹ * ∫ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
          (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
      rw [hfN_conv N U]
      have hint1 : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          f (U * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
        ((hcont_f.comp (continuous_const.mul continuous_inv)).mul
          (hcont_K N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          f U * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
        (continuous_const.mul (hcont_K N)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub : (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
          (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) =
          fun W ↦ f (U * W⁻¹) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) -
            f U * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) := by
        funext W; ring
      rw [hsub, MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
      change (Z N)⁻¹ * _ - _ = (Z N)⁻¹ * (_ - f U * Z N)
      field_simp [ne_of_gt (hZ_pos N)]
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 (hZ_pos N))]
    have hpt_bd : ∀ W : Matrix.specialUnitaryGroup (Fin m) ℂ,
        ‖(f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)‖ ≤
          (κ * δ) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) + (2 * B_f) * a ^ N := by
      intro W
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_raw_nonneg N W)]
      by_cases hW : ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ < δ
      · have hlipW := hlip (U * W⁻¹) U
        have hmat : ((U * W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) :
            Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ) =
            (U : Matrix (Fin m) (Fin m) ℂ) *
              ((1 : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ)) *
              ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
          have hWW : (W : Matrix (Fin m) (Fin m) ℂ) *
              ((W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) = 1 :=
            congrArg Subtype.val (mul_inv_cancel W)
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hWW]
        have hnormW : ‖suFrobEquiv m (((U * W⁻¹ : Matrix.specialUnitaryGroup (Fin m) ℂ) :
            Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ))‖ =
            ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ := by
          rw [hmat, suFrobEquiv_norm_mul_unitary_right _ _ W⁻¹.property.1,
            suFrobEquiv_norm_mul_unitary_left _ U.property.1]
          have hneg : (1 : Matrix (Fin m) (Fin m) ℂ) - (W : Matrix (Fin m) (Fin m) ℂ) =
              -((W : Matrix (Fin m) (Fin m) ℂ) - 1) := by abel
          rw [hneg, map_neg, norm_neg]
        rw [hnormW] at hlipW
        have h1 : |f (U * W⁻¹) - f U| ≤ κ * δ :=
          le_trans hlipW (mul_le_mul_of_nonneg_left (le_of_lt hW) hκ)
        have h2 : |f (U * W⁻¹) - f U| * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ≤
            (κ * δ) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) :=
          mul_le_mul_of_nonneg_right h1 (hK_raw_nonneg N W)
        have h3 : 0 ≤ (2 * B_f) * a ^ N :=
          mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha_pos) N)
        linarith
      · push Not at hW
        have hK_le : K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ≤ a ^ N := by
          dsimp only [K_raw]
          rw [hK1_eq W]
          refine pow_le_pow_left₀ (by rw [← hK1_eq W]; exact hK1_nonneg W) ?_ N
          have hsq : δ ^ 2 ≤ ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hδ_pos) hW 2
          have hdiv : δ ^ 2 / (4 * (m : ℝ)) ≤
              ‖suFrobEquiv m ((W : Matrix (Fin m) (Fin m) ℂ) - 1)‖ ^ 2 / (4 * (m : ℝ)) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          dsimp only [a]; linarith
        have hf_diff : |f (U * W⁻¹) - f U| ≤ 2 * B_f := by
          calc |f (U * W⁻¹) - f U| ≤ |f (U * W⁻¹)| + |f U| := abs_sub _ _
            _ ≤ B_f + B_f := add_le_add (hf_bdd _) (hf_bdd _)
            _ = 2 * B_f := (two_mul B_f).symm
        have h1 : |f (U * W⁻¹) - f U| * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ≤
            (2 * B_f) * a ^ N :=
          mul_le_mul hf_diff hK_le (hK_raw_nonneg N W) (by positivity)
        have h2 : 0 ≤ (κ * δ) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) :=
          mul_nonneg (mul_nonneg hκ (le_of_lt hδ_pos)) (hK_raw_nonneg N W)
        linarith
    have hint_diff : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
      (((hcont_f.comp (continuous_const.mul continuous_inv)).sub continuous_const).mul
        (hcont_K N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnorm_le : |∫ W, (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ| ≤
        (κ * δ) * Z N + (2 * B_f) * a ^ N := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ W, (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ‖
          ≤ ∫ W, ‖(f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ W, ((κ * δ) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) + (2 * B_f) * a ^ N) ∂μ :=
            MeasureTheory.integral_mono hint_diff.norm
              (((continuous_const.mul (hcont_K N)).add
                continuous_const).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) hpt_bd
        _ = (κ * δ) * Z N + (2 * B_f) * a ^ N := by
            have hint_k : Integrable (fun W : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
                (κ * δ) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ)) μ :=
              (continuous_const.mul (hcont_K N)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [MeasureTheory.integral_add hint_k (integrable_const _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
            simp [Z]
    have hstep1 : (Z N)⁻¹ * |∫ W, (f (U * W⁻¹) - f U) * K_raw N (W : Matrix (Fin m) (Fin m) ℂ) ∂μ| ≤
        κ * δ + (2 * B_f / μ.real B_half) * (a / b) ^ N := by
      have h1 := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt (inv_pos.2 (hZ_pos N)))
      have h2 : (Z N)⁻¹ * ((κ * δ) * Z N + (2 * B_f) * a ^ N) =
          κ * δ + (2 * B_f) * a ^ N / Z N := by
        field_simp [ne_of_gt (hZ_pos N)]
      have h3 : (2 * B_f) * a ^ N / Z N ≤ (2 * B_f / μ.real B_half) * (a / b) ^ N := by
        have hdiv : (2 * B_f) * a ^ N / Z N ≤ (2 * B_f) * a ^ N / (μ.real B_half * b ^ N) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha_pos) N))
            (mul_pos hB_pos (pow_pos hb_pos N)) (hZ_lb N)
        have heq : (2 * B_f) * a ^ N / (μ.real B_half * b ^ N) =
            (2 * B_f / μ.real B_half) * (a / b) ^ N := by
          rw [div_pow]; ring
        rwa [heq] at hdiv
      linarith
    have h4 := hN₀ N hN
    linarith
  have hfN_mgf : ∀ N : ℕ,
      ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          Real.exp (t * (fN N (U : Matrix (Fin m) (Fin m) ℂ) -
            ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
              fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ)) ∂μ ≤
        Real.exp (t ^ 2 * κ ^ 2 / (m : ℝ)) := by
    intro N
    have hgamN : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma (fN N) (fN N) (U : Matrix (Fin m) (Fin m) ℂ) ≤ κ ^ 2 :=
      suGamma_le_sq_of_lipschitz (contDiff_of_mem_matPoly (hfN_mem N)) (hfN_lip N)
    by_cases ht_ge : 0 ≤ t
    · exact mgf_le_of_matPoly_nonneg hm μ (hfN_mem N) hgamN ht_ge
    · push Not at ht_ge
      have hneg_mem : (fun A ↦ -fN N A) ∈ matPoly m N := by
        have hfn : (fun A ↦ -fN N A) = (-1 : ℝ) • fN N := by funext A; simp
        rw [hfn]; exact (matPoly m N).smul_mem (-1) (hfN_mem N)
      have hgam_neg : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
          suGamma (fun A ↦ -fN N A) (fun A ↦ -fN N A) (U : Matrix (Fin m) (Fin m) ℂ) ≤ κ ^ 2 := by
        intro U
        have heq : suGamma (fun A ↦ -fN N A) (fun A ↦ -fN N A) (U : Matrix (Fin m) (Fin m) ℂ) =
            suGamma (fN N) (fN N) (U : Matrix (Fin m) (Fin m) ℂ) := by
          simp only [suGamma_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hfn : (fun A ↦ -fN N A) = fun A ↦ (-1 : ℝ) * fN N A := by funext A; simp
          rw [hfn, suDirDeriv_smul (suE m a) (-1)
            ((contDiff_of_mem_matPoly (hfN_mem N)).contDiffAt.differentiableAt (by simp))]
          ring
        rw [heq]; exact hgamN U
      have h1 := mgf_le_of_matPoly_nonneg hm μ hneg_mem hgam_neg (le_of_lt (neg_pos.2 ht_ge))
      have hneg_sq : (-t) ^ 2 = t ^ 2 := neg_sq t
      rw [hneg_sq] at h1
      convert h1 using 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [MeasureTheory.integral_neg]
      congr 1; ring
  have hmean_tendsto : Filter.Tendsto
      (fun N ↦ ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ)
      Filter.atTop (nhds (∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, f V ∂μ)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B_f)
      (Filter.Eventually.of_forall fun N ↦ by
        have hc : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            fN N (V : Matrix (Fin m) (Fin m) ℂ)) := by
          simpa [Function.comp_def] using
            (contDiff_of_mem_matPoly (hfN_mem N)).continuous.comp
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
        exact hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun V ↦ by
        simpa [Real.norm_eq_abs] using hfN_bdd N V)
      (integrable_const B_f)
      (Filter.Eventually.of_forall fun V ↦ hfN_tendsto V)
  have hmgf_tendsto : Filter.Tendsto
      (fun N ↦ ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (fN N (U : Matrix (Fin m) (Fin m) ℂ) -
          ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ)) ∂μ)
      Filter.atTop
      (nhds (∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        Real.exp (t * (f U - ∫ V, f V ∂μ)) ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ Real.exp (|t| * (2 * B_f)))
      (Filter.Eventually.of_forall fun N ↦ by
        have hc : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
            fN N (U : Matrix (Fin m) (Fin m) ℂ)) := by
          simpa [Function.comp_def] using
            (contDiff_of_mem_matPoly (hfN_mem N)).continuous.comp
              ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
        exact (Real.continuous_exp.comp
          (continuous_const.mul (hc.sub continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        have hmean_bd : |∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
            fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ| ≤ B_f := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
                fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ‖
              ≤ ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
                ‖fN N (V : Matrix (Fin m) (Fin m) ℂ)‖ ∂μ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ _ : Matrix.specialUnitaryGroup (Fin m) ℂ, B_f ∂μ := by
                have hc : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
                    fN N (V : Matrix (Fin m) (Fin m) ℂ)) := by
                  simpa [Function.comp_def] using
                    (contDiff_of_mem_matPoly (hfN_mem N)).continuous.comp
                      ((continuous_suFrobEquiv m).comp continuous_subtypeVal)
                exact MeasureTheory.integral_mono
                  (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
                  (integrable_const B_f) fun V ↦ by simpa [Real.norm_eq_abs] using hfN_bdd N V
            _ = B_f := by simp
        have hdiff_bd : |fN N (U : Matrix (Fin m) (Fin m) ℂ) -
            ∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ, fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ| ≤
            2 * B_f := by
          calc _ ≤ |fN N (U : Matrix (Fin m) (Fin m) ℂ)| +
                |∫ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
                  fN N (V : Matrix (Fin m) (Fin m) ℂ) ∂μ| := abs_sub _ _
            _ ≤ B_f + B_f := add_le_add (hfN_bdd N U) hmean_bd
            _ = 2 * B_f := (two_mul B_f).symm
        exact le_trans (le_abs_self _) (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg t)))
      (integrable_const _)
      (Filter.Eventually.of_forall fun U ↦
        Real.continuous_exp.continuousAt.tendsto.comp
          (((hfN_tendsto U).sub hmean_tendsto).const_mul t))
  exact le_of_tendsto hmgf_tendsto (Filter.Eventually.of_forall hfN_mgf)

/-- **Concentration of Measure on `SU(m)`**:
For `m ≥ 1`, Haar probability measure `μ` on `Matrix.specialUnitaryGroup (Fin m) ℂ`, any
`κ`-Lipschitz function `f : Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ` (`κ > 0`) with respect to
the Frobenius norm, and any `t > 0`,
$$\mu\left\{U \in \mathsf{SU}(m) \;\middle|\; f(U) - \int f \, \mathrm{d}\mu \ge t\right\}
  \le \exp\left(-\frac{m t^2}{4 \kappa^2}\right).$$ -/
theorem specialUnitaryHaar_concentration {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    (f : Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (hlip : ∀ U V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      |f U - f V| ≤ κ * ‖suFrobEquiv m ((U : Matrix (Fin m) (Fin m) ℂ) -
        (V : Matrix (Fin m) (Fin m) ℂ))‖) :
    μ {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) * t ^ 2) / (4 * κ ^ 2))) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  set lam := (m : ℝ) * t / (2 * κ ^ 2)
  have hlam_pos : 0 < lam := div_pos (mul_pos hm_real ht) (by positivity)
  have hmgf := specialUnitaryHaar_mgf_le hm μ f (le_of_lt hκ) hlip lam
  have hcont_f : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro U
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_d : Continuous (fun V : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        κ * ‖suFrobEquiv m ((V : Matrix (Fin m) (Fin m) ℂ) - (U : Matrix (Fin m) (Fin m) ℂ))‖) :=
      continuous_const.mul
        ((continuous_suFrobEquiv m).comp (continuous_subtypeVal.sub continuous_const)).norm
    have hmem : {V : Matrix.specialUnitaryGroup (Fin m) ℂ |
        κ * ‖suFrobEquiv m ((V : Matrix (Fin m) (Fin m) ℂ) -
          (U : Matrix (Fin m) (Fin m) ℂ))‖ < ε} ∈ nhds U :=
      (isOpen_lt hcont_d continuous_const).mem_nhds (by simpa using hε)
    refine Filter.Eventually.mono hmem fun V hV ↦ ?_
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hlip V U) hV
  have hint_exp : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      Real.exp (lam * (f U - ∫ V, f V ∂μ))) μ :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hcont_f.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun U ↦ le_of_lt (Real.exp_pos (lam * (f U - ∫ V, f V ∂μ))))
    hint_exp (Real.exp (lam * t))
  have hsub : {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ⊆
      {U : Matrix.specialUnitaryGroup (Fin m) ℂ |
        Real.exp (lam * t) ≤ Real.exp (lam * (f U - ∫ V, f V ∂μ))} := by
    intro U hU
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hU (le_of_lt hlam_pos))
  have hmeas_le : Real.exp (lam * t) *
      μ.real {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ≤
      Real.exp (lam ^ 2 * κ ^ 2 / (m : ℝ)) := by
    have hmono : μ.real {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ≤
        μ.real {U : Matrix.specialUnitaryGroup (Fin m) ℂ |
          Real.exp (lam * t) ≤ Real.exp (lam * (f U - ∫ V, f V ∂μ))} :=
      measureReal_mono hsub
    have h1 := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (lam * t)))
    exact le_trans (le_trans h1 hmarkov) hmgf
  have hreal_le : μ.real {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ≤
      Real.exp (-((m : ℝ) * t ^ 2) / (4 * κ ^ 2)) := by
    have hdiv : μ.real {U : Matrix.specialUnitaryGroup (Fin m) ℂ | f U - ∫ V, f V ∂μ ≥ t} ≤
        Real.exp (lam ^ 2 * κ ^ 2 / (m : ℝ)) / Real.exp (lam * t) :=
      (le_div_iff₀' (Real.exp_pos (lam * t))).2 hmeas_le
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : lam ^ 2 * κ ^ 2 / (m : ℝ) - lam * t = -((m : ℝ) * t ^ 2) / (4 * κ ^ 2) := by
      dsimp only [lam]
      field_simp [ne_of_gt hm_real, ne_of_gt hκ]
      ring
    rwa [hexp_eq] at hdiv
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

end PaperLib.Probability
