/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Scale-Covariant Non-Stationary Phase, 1D Sobolev Embedding, and $\ell^2$ Cotlar–Stein

This module develops three foundational harmonic-analysis tools for oscillatory integral operators
and maximal functions:

1. **One-dimensional Sobolev product embedding on $(0, \infty)$ and $\mathbb{R}$**: for any
   compactly supported $C^1$ function $f : \mathbb{R} \to \mathbb{C}$, $\|f(t)\|^2$ is bounded by
   $2 \int \|f'(s)\| \|f(s)\|\,ds$ on $\mathbb{R}$ (`sq_norm_le_two_mul_integral_deriv_mul_real`),
   and on $(0, \infty)$ when $\mathrm{supp}(f) \subseteq (0, \infty)$
   (`sq_norm_le_two_mul_integral_deriv_mul_of_hasCompactSupport`).
2. **Vector-valued ($\ell^2$) Cotlar–Stein almost-orthogonality**: for complex Hilbert spaces
   $H_1, H_2$ and bounded operators $T_k : H_1 \to H_2$ ($k \in \mathbb{Z}$) satisfying
   $\|T_k\| \le B$ and $\|T_{k_1} T_{k_2}^*\| \le c(|k_1 - k_2|)$ with
   $\sum_{n=0}^\infty \sqrt{c(n)} < \infty$, the square-function sum $\sum_{k \in \mathbb{Z}}
   \|T_k f\|^2$ converges and is bounded by $(B \sum_{m \in \mathbb{Z}} \sqrt{c(|m|)}) \|f\|^2$
   (`sum_sq_norm_le_of_comp_adjoint_le`, `tsum_sq_norm_le_of_comp_adjoint_le`), with geometric
   specialization `tsum_sq_norm_le_of_comp_adjoint_geom`.
3. **Multidimensional non-stationary phase integration by parts and quantitative scale-covariant
   decay**: coordinate phase gradient `phaseGrad`, transpose differential step `nonStationaryStep`,
   iterated integration by parts (`integral_exp_mul_eq_nonStationaryStep`,
   `integral_exp_mul_eq_iterate_nonStationaryStep`), and the uniform $(1 + \Lambda \mu \rho)^{-N}$
   decay estimate `exists_nonStationaryPhase_bound` with constant $C(m, N, A_\varphi) > 0$
   independent of $\Lambda, \mu, \rho, A_a, U, \varphi, a$, accompanied by positive and sharpness
   witnesses.

## Main declarations

* `Fourier.sq_norm_le_two_mul_integral_deriv_mul_real`,
  `Fourier.sq_norm_le_two_mul_integral_deriv_mul_of_hasCompactSupport`: 1D Sobolev product bounds on
  $\mathbb{R}$ and $(0, \infty)$.
* `Fourier.summable_int_sqrt_natAbs`, `Fourier.sum_sq_norm_le_of_comp_adjoint_le`,
  `Fourier.summable_sq_norm_of_comp_adjoint_le`, `Fourier.tsum_sq_norm_le_of_comp_adjoint_le`,
  `Fourier.summable_sq_norm_of_comp_adjoint_geom`, `Fourier.tsum_sq_norm_le_of_comp_adjoint_geom`:
  finite, infinite, and geometric-decay vector-valued Cotlar–Stein estimates.
* `Fourier.phaseGrad`, `Fourier.norm_phaseGrad`, `Fourier.inner_phaseGrad`,
  `Fourier.nonStationaryStep`, `Fourier.tsupport_nonStationaryStep_subset`,
  `Fourier.tsupport_iterate_nonStationaryStep_subset`: coordinate phase gradient and transpose
  non-stationary phase operator API.
* `Fourier.integral_exp_mul_eq_nonStationaryStep`,
  `Fourier.integral_exp_mul_eq_iterate_nonStationaryStep`,
  `Fourier.exists_nonStationaryPhase_bound`: 1-step and $N$-step integration by parts and
  quantitative scale-covariant non-stationary phase decay bound.
* `Fourier.exists_sobolev_halfLine_witness`, `Fourier.exists_cotlarStein_orthogonal_witness`,
  `Fourier.exists_nonStationaryPhase_linear_witness`, `Fourier.exists_stationaryPhase_no_decay`:
  nontrivial positive witnesses and stationary-phase non-decay sharpness witness.

## References

* Hyunwoo Jeon, Joonil Kim, *Restricted weak type endpoint estimate for the spherical maximal
  operators on the Heisenberg group*, arXiv:2502.20932 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ContinuousLinearMap Filter Finset Function MeasureTheory Set
open scoped ContDiff InnerProduct InnerProductSpace Topology

namespace Fourier

/-! ### 1. One-Dimensional Sobolev Product Embedding on `ℝ` and `(0, ∞)` -/

section Sobolev1D

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun x ↦ ‖f x‖ ^ 2)
      (2 * ((f s).re * (deriv f s).re + (f s).im * (deriv f s).im)) s := by
  have hdf : HasDerivAt f (deriv f s) s := (hf.differentiable one_ne_zero s).hasDerivAt
  have hre : HasDerivAt (fun x ↦ (f x).re) (deriv f s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdf
  have him : HasDerivAt (fun x ↦ (f x).im) (deriv f s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdf
  have hsq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq]
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma integrable_norm_deriv_mul_norm {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcpt : HasCompactSupport f) :
    Integrable (fun s : ℝ ↦ ‖deriv f s‖ * ‖f s‖) :=
  ((hf.continuous_deriv le_rfl).norm.mul hf.continuous.norm).integrable_of_hasCompactSupport
    (hcpt.mono fun _ hs h0 ↦ hs (by simp [h0]))

private lemma sq_norm_sub_le_two_mul_setIntegral_Ioc {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcpt : HasCompactSupport f) {a t : ℝ} (hat : a ≤ t) :
    ‖f t‖ ^ 2 - ‖f a‖ ^ 2 ≤ 2 * ∫ s in Ioc a t, ‖deriv f s‖ * ‖f s‖ := by
  let g : ℝ → ℝ := fun s ↦ 2 * ((f s).re * (deriv f s).re + (f s).im * (deriv f s).im)
  have hg_cont : Continuous g := by
    have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
    fun_prop
  have hftc : ∫ s in a..t, g s = ‖f t‖ ^ 2 - ‖f a‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_norm_sq_complex hf s)
      (hg_cont.intervalIntegrable a t)
  have hint := (integrable_norm_deriv_mul_norm hf hcpt).const_mul 2
  rw [← hftc, intervalIntegral.integral_of_le hat, ← integral_const_mul]
  refine setIntegral_mono_on hg_cont.integrableOn_Ioc hint.integrableOn measurableSet_Ioc
    fun s _ ↦ ?_
  have heq : (f s).re * (deriv f s).re + (f s).im * (deriv f s).im =
      (deriv f s * starRingEnd ℂ (f s)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hle : |(f s).re * (deriv f s).re + (f s).im * (deriv f s).im| ≤ ‖deriv f s‖ * ‖f s‖ := by
    rw [heq]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
  exact (le_abs_self (g s)).trans (by
    simpa only [g, abs_mul, Nat.abs_ofNat] using mul_le_mul_of_nonneg_left hle zero_le_two)

/-- **Whole-line 1D Sobolev product inequality**: for any compactly supported $C^1$ function
$f : \mathbb{R} \to \mathbb{C}$ and any $t \in \mathbb{R}$,
$\|f(t)\|^2 \le 2 \int_{\mathbb{R}} \|f'(s)\| \|f(s)\|\,ds$. -/
theorem sq_norm_le_two_mul_integral_deriv_mul_real {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ 2 * ∫ s : ℝ, ‖deriv f s‖ * ‖f s‖ := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ)
  set a : ℝ := min t (-|R| - 1)
  have ha_out : a ∉ tsupport f := fun ha ↦ by
    have hmem := hR ha
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have : a ≤ -|R| - 1 := min_le_right _ _
    linarith [le_abs_self a, neg_abs_le a, le_abs_self R]
  have hsub := sq_norm_sub_le_two_mul_setIntegral_Ioc hf hcpt (min_le_left t (-|R| - 1))
  rw [image_eq_zero_of_notMem_tsupport ha_out, norm_zero, zero_pow two_ne_zero, sub_zero] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (integrable_norm_deriv_mul_norm hf hcpt)
      (.of_forall fun _ ↦ by positivity)) zero_le_two)

/-- **Half-line 1D Sobolev product inequality on $(0, \infty)$**: for any compactly supported $C^1$
function $f : \mathbb{R} \to \mathbb{C}$ with $\mathrm{supp}(f) \subseteq (0, \infty)$ and any
$t > 0$, $\|f(t)\|^2 \le 2 \int_{(0, \infty)} \|f'(s)\| \|f(s)\|\,ds$. -/
theorem sq_norm_le_two_mul_integral_deriv_mul_of_hasCompactSupport {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) (hsupp : tsupport f ⊆ Set.Ioi (0 : ℝ))
    {t : ℝ} (ht : 0 < t) :
    ‖f t‖ ^ 2 ≤ 2 * ∫ s in Set.Ioi (0 : ℝ), ‖deriv f s‖ * ‖f s‖ := by
  have hf0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 ↦ (lt_irrefl (0 : ℝ)) (hsupp h0)
  have hsub := sq_norm_sub_le_two_mul_setIntegral_Ioc hf hcpt ht.le
  rw [hf0, norm_zero, zero_pow two_ne_zero, sub_zero] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integrable_norm_deriv_mul_norm hf hcpt).integrableOn
      (.of_forall fun _ ↦ by positivity) Ioc_subset_Ioi_self.eventuallySubset) zero_le_two)

end Sobolev1D

/-! ### 2. Vector-Valued (`ℓ²`) Cotlar–Stein Almost-Orthogonality -/

section CotlarSteinL2

private lemma summable_int_natAbs_of_summable {d : ℕ → ℝ} (hd : Summable d) :
    Summable (fun m : ℤ ↦ d m.natAbs) :=
  summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hd, by simpa using hd⟩

/-- If $n \mapsto \sqrt{c(n)}$ is summable on $\mathbb{N}$, then $m \mapsto \sqrt{c(|m|)}$ is
summable on $\mathbb{Z}$. -/
theorem summable_int_sqrt_natAbs {c : ℕ → ℝ} (hc : Summable (fun n : ℕ ↦ Real.sqrt (c n))) :
    Summable (fun m : ℤ ↦ Real.sqrt (c m.natAbs)) :=
  summable_int_natAbs_of_summable hc

section HilbertOps

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma sum_sq_norm_le_of_comp_adjoint_weight {T : ℤ → H₁ →L[ℂ] H₂} {d : ℕ → ℝ}
    (hd_nonneg : ∀ n, 0 ≤ d n) (hd_sum : Summable d)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ d (k₁ - k₂).natAbs)
    (F : Finset ℤ) (f : H₁) :
    ∑ k ∈ F, ‖T k f‖ ^ 2 ≤ (∑' m : ℤ, d m.natAbs) * ‖f‖ ^ 2 := by
  have hdZ : Summable (fun m : ℤ ↦ d m.natAbs) := summable_int_natAbs_of_summable hd_sum
  set M : ℝ := ∑' m : ℤ, d m.natAbs
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun m ↦ hd_nonneg m.natAbs
  let g : ℤ → H₂ := fun k ↦ T k f
  let S : ℝ := ∑ k ∈ F, ‖g k‖ ^ 2
  have hS_nonneg : 0 ≤ S := sum_nonneg fun k _ ↦ sq_nonneg _
  let v : H₁ := ∑ k ∈ F, ((T k)†) (g k)
  have hS_cs : S ≤ ‖v‖ * ‖f‖ := by
    have hS_eq : S = RCLike.re ⟪v, f⟫_ℂ := by
      simp only [S, v, sum_inner, map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      simp [g, ← Complex.ofReal_pow]
    rw [hS_eq]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm v f)
  have hv_sq : ‖v‖ ^ 2 ≤ M * S := by
    have hv_exp : ‖v‖ ^ 2 = ∑ k₁ ∈ F, ∑ k₂ ∈ F, RCLike.re ⟪g k₁, (T k₁ ∘L (T k₂)†) (g k₂)⟫_ℂ := by
      have h1 : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      rw [h1]
      dsimp only [v]
      rw [sum_inner]
      simp_rw [inner_sum, map_sum]
      exact sum_congr rfl fun k₁ _ ↦ sum_congr rfl fun k₂ _ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
    have hterm : ∀ k₁ ∈ F, ∀ k₂ ∈ F,
        RCLike.re ⟪g k₁, (T k₁ ∘L (T k₂)†) (g k₂)⟫_ℂ ≤
          d (k₁ - k₂).natAbs * ((‖g k₁‖ ^ 2 + ‖g k₂‖ ^ 2) / 2) := fun k₁ _ k₂ _ ↦ by
      have hcs : RCLike.re ⟪g k₁, (T k₁ ∘L (T k₂)†) (g k₂)⟫_ℂ ≤
          ‖T k₁ ∘L (T k₂)†‖ * (‖g k₁‖ * ‖g k₂‖) := by
        calc RCLike.re ⟪g k₁, (T k₁ ∘L (T k₂)†) (g k₂)⟫_ℂ
            ≤ ‖g k₁‖ * (‖T k₁ ∘L (T k₂)†‖ * ‖g k₂‖) :=
              (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)))
          _ = ‖T k₁ ∘L (T k₂)†‖ * (‖g k₁‖ * ‖g k₂‖) := by ring
      have hamgm : ‖g k₁‖ * ‖g k₂‖ ≤ (‖g k₁‖ ^ 2 + ‖g k₂‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖g k₁‖ - ‖g k₂‖)]
      exact hcs.trans ((mul_le_mul_of_nonneg_right (hTT k₁ k₂) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hamgm (hd_nonneg _)))
    have hrow1 : ∀ k₁ : ℤ, ∑ k₂ ∈ F, d (k₁ - k₂).natAbs ≤ M := fun k₁ ↦
      (((Equiv.subLeft k₁).summable_iff.mpr hdZ).sum_le_tsum F (fun _ _ ↦ hd_nonneg _)).trans_eq
        ((Equiv.subLeft k₁).tsum_eq fun m : ℤ ↦ d m.natAbs)
    have hrow2 : ∀ k₂ : ℤ, ∑ k₁ ∈ F, d (k₁ - k₂).natAbs ≤ M := fun k₂ ↦
      (((Equiv.subRight k₂).summable_iff.mpr hdZ).sum_le_tsum F (fun _ _ ↦ hd_nonneg _)).trans_eq
        ((Equiv.subRight k₂).tsum_eq fun m : ℤ ↦ d m.natAbs)
    rw [hv_exp]
    calc ∑ k₁ ∈ F, ∑ k₂ ∈ F, RCLike.re ⟪g k₁, (T k₁ ∘L (T k₂)†) (g k₂)⟫_ℂ
        ≤ ∑ k₁ ∈ F, ∑ k₂ ∈ F, d (k₁ - k₂).natAbs * ((‖g k₁‖ ^ 2 + ‖g k₂‖ ^ 2) / 2) :=
          sum_le_sum fun k₁ hk₁ ↦ sum_le_sum fun k₂ hk₂ ↦ hterm k₁ hk₁ k₂ hk₂
      _ = (∑ k₁ ∈ F, (‖g k₁‖ ^ 2 / 2) * ∑ k₂ ∈ F, d (k₁ - k₂).natAbs) +
          (∑ k₂ ∈ F, (‖g k₂‖ ^ 2 / 2) * ∑ k₁ ∈ F, d (k₁ - k₂).natAbs) := by
          have hsplit : ∀ k₁ k₂ : ℤ, d (k₁ - k₂).natAbs * ((‖g k₁‖ ^ 2 + ‖g k₂‖ ^ 2) / 2) =
              (‖g k₁‖ ^ 2 / 2) * d (k₁ - k₂).natAbs + (‖g k₂‖ ^ 2 / 2) * d (k₁ - k₂).natAbs :=
            fun _ _ ↦ by ring
          simp_rw [hsplit, sum_add_distrib, ← mul_sum]
          rw [sum_comm (s := F) (t := F) (f := fun k₁ k₂ ↦ (‖g k₂‖ ^ 2 / 2) * d (k₁ - k₂).natAbs)]
          simp_rw [← mul_sum]
      _ ≤ (∑ k₁ ∈ F, (‖g k₁‖ ^ 2 / 2) * M) + (∑ k₂ ∈ F, (‖g k₂‖ ^ 2 / 2) * M) := by
          gcongr with k₁ _ k₂ _
          · exact hrow1 k₁
          · exact hrow2 k₂
      _ = M * S := by simp only [← sum_mul, S, ← sum_div]; ring
  have hS_sq : S ^ 2 ≤ (M * ‖f‖ ^ 2) * S := by
    calc S ^ 2 ≤ (‖v‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ hS_nonneg hS_cs 2
      _ = ‖v‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (M * S) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hv_sq (sq_nonneg _)
      _ = (M * ‖f‖ ^ 2) * S := by ring
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [show ∑ k ∈ F, ‖T k f‖ ^ 2 = S from rfl, ← hS0]; positivity
  · rw [show ∑ k ∈ F, ‖T k f‖ ^ 2 = S from rfl]
    exact le_of_mul_le_mul_right (by rwa [← sq]) hS_pos

/-- **Finite vector-valued Cotlar–Stein inequality**: if bounded operators $T_k : H_1 \to H_2$
between complex Hilbert spaces satisfy $\|T_k\| \le B$ and
$\|T_{k_1} T_{k_2}^*\| \le c(|k_1 - k_2|)$
with $B \ge 0$, $c(n) \ge 0$, and $\sum_{n=0}^\infty \sqrt{c(n)} < \infty$, then for every finite
set $F \subseteq \mathbb{Z}$ and $f \in H_1$,
$\sum_{k \in F} \|T_k f\|^2 \le (B \sum_{m \in \mathbb{Z}} \sqrt{c(|m|)}) \|f\|^2$. -/
theorem sum_sq_norm_le_of_comp_adjoint_le {T : ℤ → H₁ →L[ℂ] H₂} {B : ℝ} {c : ℕ → ℝ}
    (hB : 0 ≤ B) (hc : ∀ n, 0 ≤ c n) (hc_sum : Summable (fun n : ℕ ↦ Real.sqrt (c n)))
    (hT : ∀ k : ℤ, ‖T k‖ ≤ B)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ c (k₁ - k₂).natAbs)
    (F : Finset ℤ) (f : H₁) :
    ∑ k ∈ F, ‖T k f‖ ^ 2 ≤ (B * ∑' m : ℤ, Real.sqrt (c m.natAbs)) * ‖f‖ ^ 2 := by
  let d : ℕ → ℝ := fun n ↦ B * Real.sqrt (c n)
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ mul_nonneg hB (Real.sqrt_nonneg _)
  have hTT_d : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ d (k₁ - k₂).natAbs := fun k₁ k₂ ↦ by
    have hop1 : ‖T k₁ ∘L (T k₂)†‖ ≤ B * B := by
      refine (opNorm_comp_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul (hT k₁) (hT k₂) (norm_nonneg _) hB
    have hop2 : ‖T k₁ ∘L (T k₂)†‖ ≤ Real.sqrt (c (k₁ - k₂).natAbs) ^ 2 := by
      rw [Real.sq_sqrt (hc (k₁ - k₂).natAbs)]; exact hTT k₁ k₂
    have hsq : ‖T k₁ ∘L (T k₂)†‖ ^ 2 ≤ d (k₁ - k₂).natAbs ^ 2 := by
      calc ‖T k₁ ∘L (T k₂)†‖ ^ 2 = ‖T k₁ ∘L (T k₂)†‖ * ‖T k₁ ∘L (T k₂)†‖ := sq _
        _ ≤ (B * B) * (Real.sqrt (c (k₁ - k₂).natAbs) ^ 2) :=
            mul_le_mul hop1 hop2 (norm_nonneg _) (mul_nonneg hB hB)
        _ = d (k₁ - k₂).natAbs ^ 2 := by simp only [d]; ring
    exact (sq_le_sq₀ (norm_nonneg (T k₁ ∘L (T k₂)†)) (hd_nonneg _)).mp hsq
  simpa only [d, tsum_mul_left] using
    sum_sq_norm_le_of_comp_adjoint_weight hd_nonneg (hc_sum.mul_left B) hTT_d F f

/-- **Summability in the vector-valued Cotlar–Stein lemma**: under the hypotheses of
`sum_sq_norm_le_of_comp_adjoint_le`, $k \mapsto \|T_k f\|^2$ is summable over $\mathbb{Z}$. -/
theorem summable_sq_norm_of_comp_adjoint_le {T : ℤ → H₁ →L[ℂ] H₂} {B : ℝ} {c : ℕ → ℝ}
    (hB : 0 ≤ B) (hc : ∀ n, 0 ≤ c n) (hc_sum : Summable (fun n : ℕ ↦ Real.sqrt (c n)))
    (hT : ∀ k : ℤ, ‖T k‖ ≤ B)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ c (k₁ - k₂).natAbs) (f : H₁) :
    Summable (fun k : ℤ ↦ ‖T k f‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦
    sum_sq_norm_le_of_comp_adjoint_le hB hc hc_sum hT hTT F f

/-- **Infinite-series vector-valued Cotlar–Stein inequality**: if bounded operators
$T_k : H_1 \to H_2$ between complex Hilbert spaces satisfy $\|T_k\| \le B$ and
$\|T_{k_1} T_{k_2}^*\| \le c(|k_1 - k_2|)$ with $B \ge 0$, $c(n) \ge 0$, and
$\sum_{n=0}^\infty \sqrt{c(n)} < \infty$, then
$\sum_{k \in \mathbb{Z}} \|T_k f\|^2 \le (B \sum_{m \in \mathbb{Z}} \sqrt{c(|m|)}) \|f\|^2$. -/
theorem tsum_sq_norm_le_of_comp_adjoint_le {T : ℤ → H₁ →L[ℂ] H₂} {B : ℝ} {c : ℕ → ℝ}
    (hB : 0 ≤ B) (hc : ∀ n, 0 ≤ c n) (hc_sum : Summable (fun n : ℕ ↦ Real.sqrt (c n)))
    (hT : ∀ k : ℤ, ‖T k‖ ≤ B)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ c (k₁ - k₂).natAbs) (f : H₁) :
    (∑' k : ℤ, ‖T k f‖ ^ 2) ≤ (B * ∑' m : ℤ, Real.sqrt (c m.natAbs)) * ‖f‖ ^ 2 :=
  (summable_sq_norm_of_comp_adjoint_le hB hc hc_sum hT hTT f).tsum_le_of_sum_le fun F ↦
    sum_sq_norm_le_of_comp_adjoint_le hB hc hc_sum hT hTT F f

private lemma tsum_int_geom_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' m : ℤ, r ^ m.natAbs) = (1 + r) / (1 - r) := by
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr₀ hr₁
  have hZ : Summable (fun m : ℤ ↦ r ^ m.natAbs) :=
    summable_int_natAbs_of_summable hgeom.summable
  have heven : Function.Even (fun m : ℤ ↦ r ^ m.natAbs) := fun m ↦ by simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hZ]
  simp only [Int.natAbs_zero, pow_zero, Int.natAbs_natCast]
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ r ^ n)]
  have hsucc : (∑' n : ℕ, r ^ (n + 1)) = r * (1 - r)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, hgeom.tsum_eq]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.ne'
  rw [hsucc, nsmul_eq_mul, Nat.cast_ofNat]
  calc (1 : ℝ) + 2 * (r * (1 - r)⁻¹)
      = ((1 - r) + 2 * r) * (1 - r)⁻¹ := by
        rw [add_mul, mul_assoc, mul_inv_cancel₀ h1r]
    _ = (1 + r) / (1 - r) := by rw [div_eq_mul_inv]; ring

/-- **Summability under geometric almost-orthogonality**: if $\|T_{k_1} T_{k_2}^*\| \le
C r^{|k_1 - k_2|}$ with $0 \le r < 1$ and $C \ge 0$, then $k \mapsto \|T_k f\|^2$ is summable over
$\mathbb{Z}$. -/
theorem summable_sq_norm_of_comp_adjoint_geom {T : ℤ → H₁ →L[ℂ] H₂} {C r : ℝ}
    (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ C * r ^ (k₁ - k₂).natAbs) (f : H₁) :
    Summable (fun k : ℤ ↦ ‖T k f‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦
    sum_sq_norm_le_of_comp_adjoint_weight (fun n ↦ mul_nonneg hC (pow_nonneg hr₀ n))
      ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C) hTT F f

/-- **Geometric-decay vector-valued Cotlar–Stein inequality**: if bounded operators
$T_k : H_1 \to H_2$ between complex Hilbert spaces satisfy
$\|T_{k_1} T_{k_2}^*\| \le C r^{|k_1 - k_2|}$ with $C \ge 0$ and $0 \le r < 1$, then for every
$f \in H_1$, $\sum_{k \in \mathbb{Z}} \|T_k f\|^2 \le \frac{C(1 + r)}{1 - r} \|f\|^2$. -/
theorem tsum_sq_norm_le_of_comp_adjoint_geom {T : ℤ → H₁ →L[ℂ] H₂} {C r : ℝ}
    (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ C * r ^ (k₁ - k₂).natAbs) (f : H₁) :
    (∑' k : ℤ, ‖T k f‖ ^ 2) ≤ (C * (1 + r) / (1 - r)) * ‖f‖ ^ 2 := by
  have hd_nonneg : ∀ n : ℕ, 0 ≤ C * r ^ n := fun n ↦ mul_nonneg hC (pow_nonneg hr₀ n)
  have hd_sum : Summable (fun n : ℕ ↦ C * r ^ n) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  refine ((summable_sq_norm_of_comp_adjoint_geom hC hr₀ hr₁ hTT f).tsum_le_of_sum_le fun F ↦
    sum_sq_norm_le_of_comp_adjoint_weight hd_nonneg hd_sum hTT F f).trans_eq ?_
  rw [tsum_mul_left, tsum_int_geom_natAbs hr₀ hr₁]
  ring

end HilbertOps

end CotlarSteinL2

/-! ### 3. Coordinate Phase Gradient and Multidimensional Non-Stationary Phase IBP -/

section NonStationaryPhase

/-- Coordinate gradient of a real phase function $\varphi : \mathbb{R}^m \to \mathbb{R}$ on
`EuclideanSpace ℝ (Fin m)`, defined coordinatewise by
$(\nabla \varphi(x))_i = D\varphi(x)(e_i)$. -/
noncomputable def phaseGrad {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ fderiv ℝ φ x (EuclideanSpace.single i 1))

theorem phaseGrad_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    phaseGrad φ x = WithLp.toLp 2 (fun i : Fin m ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  rfl

@[simp, grind =]
theorem phaseGrad_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    phaseGrad φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rfl

/-- Inner product duality: `⟪phaseGrad φ x, v⟫_ℝ = fderiv ℝ φ x v` for every vector `v`. -/
@[simp, grind =]
theorem inner_phaseGrad {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    ⟪phaseGrad φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  have hv : ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, phaseGrad_apply]
  calc ∑ i : Fin m, v i * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = ∑ i : Fin m, fderiv ℝ φ x (v i • EuclideanSpace.single i 1) :=
        sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    _ = fderiv ℝ φ x (∑ i : Fin m, v i • EuclideanSpace.single i 1) := (map_sum _ _ _).symm
    _ = fderiv ℝ φ x v := by rw [hv]

private lemma phaseGrad_eq_toDual_symm {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    phaseGrad φ x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ φ x) := by
  refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).eq_symm_apply).mpr ?_
  ext v
  exact inner_phaseGrad φ x v

/-- The Euclidean norm of `phaseGrad φ x` equals the operator norm `‖fderiv ℝ φ x‖`. -/
@[simp, grind =]
theorem norm_phaseGrad {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖phaseGrad φ x‖ = ‖fderiv ℝ φ x‖ := by
  rw [phaseGrad_eq_toDual_symm, LinearIsometryEquiv.norm_map]

@[simp, grind =]
theorem phaseGrad_eq_zero_iff {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    phaseGrad φ x = 0 ↔ fderiv ℝ φ x = 0 := by
  rw [← norm_eq_zero, norm_phaseGrad, norm_eq_zero]

/-- Transpose differential step operator for multidimensional non-stationary phase integration by
parts:
$(\mathcal{L}_{\varphi, \Lambda} g)(x) = -(2\pi i \Lambda)^{-1} \sum_{i=1}^m
\partial_i \bigl(\frac{(\nabla \varphi)_i}{\|\nabla \varphi\|^2} g\bigr)(x)$. -/
noncomputable def nonStationaryStep {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  -(2 * Real.pi * Complex.I * Λ)⁻¹ *
    ∑ i : Fin m, fderiv ℝ
      (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y)
      x (EuclideanSpace.single i 1)

theorem nonStationaryStep_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    nonStationaryStep φ Λ g = fun x ↦
      -(2 * Real.pi * Complex.I * Λ)⁻¹ *
        ∑ i : Fin m, fderiv ℝ
          (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y)
          x (EuclideanSpace.single i 1) := by
  rfl

@[grind =]
theorem nonStationaryStep_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    nonStationaryStep φ Λ g x =
      -(2 * Real.pi * Complex.I * Λ)⁻¹ *
        ∑ i : Fin m, fderiv ℝ
          (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y)
          x (EuclideanSpace.single i 1) := by
  rfl

@[simp, grind =]
theorem nonStationaryStep_zero {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ) :
    nonStationaryStep φ Λ 0 = 0 := by
  ext x; simp [nonStationaryStep_apply]

@[simp, grind =]
theorem nonStationaryStep_const_smul {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    (c : ℂ) (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    nonStationaryStep φ Λ (c • g) = c • nonStationaryStep φ Λ g := by
  by_cases hc : c = 0
  · subst hc; simp
  · ext x
    simp only [nonStationaryStep_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ i : Fin m, fderiv ℝ
        (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * (c * g y)) x =
        c • fderiv ℝ
          (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y) x := fun i ↦ by
      let F : EuclideanSpace ℝ (Fin m) → ℂ :=
        fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y
      have hFeq : (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * (c * g y)) =
          fun y ↦ c * F y := by ext y; simp only [F]; ring
      rw [hFeq]
      by_cases hd : DifferentiableAt ℝ F x
      · exact (hd.hasFDerivAt.const_mul c).fderiv
      · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * F y) x := fun h ↦
          hd (by simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
          smul_zero]
    simp_rw [hmul, smul_apply, smul_eq_mul, ← mul_sum]
    ring

/-- Support monotonicity: `tsupport (nonStationaryStep φ Λ g) ⊆ tsupport g`. -/
theorem tsupport_nonStationaryStep_subset {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    tsupport (nonStationaryStep φ Λ g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
  by_contra hnot
  apply hx
  rw [nonStationaryStep_apply]
  have hzero : ∀ i : Fin m, fderiv ℝ
      (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y)
      x (EuclideanSpace.single i 1) = 0 := fun i ↦ by
    have hnot_i : x ∉ tsupport
        (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y) :=
      fun hm ↦ hnot (closure_minimal
        ((Function.support_mul_subset_right _ _).trans subset_closure)
        (isClosed_tsupport g) hm)
    rw [fderiv_of_notMem_tsupport ℝ hnot_i, zero_apply]
  simp_rw [hzero]
  simp

/-- Iterated support monotonicity: `tsupport ((nonStationaryStep φ Λ)^[N] g) ⊆ tsupport g`. -/
theorem tsupport_iterate_nonStationaryStep_subset {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (Λ : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℂ) (N : ℕ) :
    tsupport ((nonStationaryStep φ Λ)^[N] g) ⊆ tsupport g := by
  induction N with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_nonStationaryStep_subset φ Λ _).trans ih

/-- `nonStationaryStep` preserves compact support. -/
theorem hasCompactSupport_nonStationaryStep {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (Λ : ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (nonStationaryStep φ Λ g) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_nonStationaryStep_subset φ Λ g)

/-- Iterates of `nonStationaryStep` preserve compact support for all $N \in \mathbb{N}$. -/
theorem hasCompactSupport_iterate_nonStationaryStep {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (Λ : ℝ) {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : HasCompactSupport g) (N : ℕ) :
    HasCompactSupport ((nonStationaryStep φ Λ)^[N] g) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_iterate_nonStationaryStep_subset φ Λ g N)

private lemma contDiffOn_phaseGrad {m : ℕ} {n : WithTop ℕ∞} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiffOn ℝ (n + 1) φ U) :
    ContDiffOn ℝ n (phaseGrad φ) U := by
  have heq : phaseGrad φ =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ∘ fderiv ℝ φ := by
    ext x i; rw [Function.comp_apply, ← phaseGrad_eq_toDual_symm]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU le_rfl)

private lemma isOpen_nonStationarySet {m : ℕ} {n : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ (n + 1) φ U) :
    IsOpen (U ∩ {y | phaseGrad φ y ≠ 0}) :=
  (contDiffOn_phaseGrad (n := 0) hU (hφ.of_le (by simp))).continuousOn.isOpen_inter_preimage
    hU isOpen_compl_singleton

private lemma contDiffOn_phaseCoeff {m : ℕ} {n : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ (n + 1) φ U) (i : Fin m) :
    ContDiffOn ℝ n (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ))
      (U ∩ {y | phaseGrad φ y ≠ 0}) := by
  let V := U ∩ {y | phaseGrad φ y ≠ 0}
  have hpg : ContDiffOn ℝ n (phaseGrad φ) V :=
    (contDiffOn_phaseGrad hU hφ).mono inter_subset_left
  have hcoord : ContDiffOn ℝ n (fun y ↦ phaseGrad φ y i) V :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hpg
  have hdiv : ContDiffOn ℝ n (fun y ↦ phaseGrad φ y i / ‖phaseGrad φ y‖ ^ 2) V :=
    hcoord.div (hpg.norm_sq ℝ) fun _ hy ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hy.2)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hdiv

private lemma contDiff_nonStationaryStep_of_tsupport {m k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ ((k + 1 : ℕ) + 1) φ U) (Λ : ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ContDiff ℝ (k + 1 : ℕ) g)
    (hsupp : tsupport g ⊆ U) (hgrad : ∀ x ∈ tsupport g, phaseGrad φ x ≠ 0) :
    ContDiff ℝ (k : ℕ) (nonStationaryStep φ Λ g) := by
  let V := U ∩ {y | phaseGrad φ y ≠ 0}
  have hV : IsOpen V := isOpen_nonStationarySet hU hφ
  have hsuppV : tsupport g ⊆ V := fun x hx ↦ ⟨hsupp hx, hgrad x hx⟩
  rw [nonStationaryStep_def]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  have hprod : ContDiff ℝ (k + 1 : ℕ)
      (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * g y) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
      (contDiffOn_phaseCoeff hU hφ i) hg.contDiffOn hV hsuppV
  exact (hprod.fderiv_right (m := (k : ℕ)) (by norm_cast)).clm_apply contDiff_const

/-- **One-step multidimensional non-stationary phase integration by parts**: if $a$ is $C^1$ with
compact support contained in an open set $U$, $\varphi \in C^2(U)$, $\Lambda \neq 0$, and
$\nabla \varphi \neq 0$ on $\mathrm{supp}(a)$, then
$\int e^{2\pi i \Lambda \varphi(x)} a(x)\,dx =
\int e^{2\pi i \Lambda \varphi(x)} (\mathcal{L}_{\varphi, \Lambda} a)(x)\,dx$. -/
theorem integral_exp_mul_eq_nonStationaryStep {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m) → ℂ} {Λ : ℝ}
    (hcpt : HasCompactSupport a) (hU : IsOpen U) (hsupp : tsupport a ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContDiff ℝ 1 a) (hΛ : Λ ≠ 0)
    (hgrad : ∀ x ∈ tsupport a, phaseGrad φ x ≠ 0) :
    ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x =
      ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * nonStationaryStep φ Λ a x := by
  let V := U ∩ {y | phaseGrad φ y ≠ 0}
  have hφ' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) φ U := hφ.of_le (by norm_num)
  have hV : IsOpen V := isOpen_nonStationarySet hU hφ'
  have hsuppV : tsupport a ⊆ V := fun x hx ↦ ⟨hsupp hx, hgrad x hx⟩
  let cω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (Λ : ℂ)
  have hcω : cω ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hΛ)
  let ψ : EuclideanSpace ℝ (Fin m) → ℂ := fun y ↦ Complex.exp (cω * φ y)
  have hψV : ContDiffOn ℝ 1 ψ V :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hφ.of_le (by norm_num)).mono inter_subset_left))).cexp
  let h : Fin m → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun i y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) * a y
  have hh_cd : ∀ i : Fin m, ContDiff ℝ 1 (h i) := fun i ↦
    (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
      (contDiffOn_phaseCoeff hU hφ' i) ha.contDiffOn hV hsuppV
  have hh_tsupp : ∀ i : Fin m, tsupport (h i) ⊆ tsupport a := fun _ ↦
    closure_minimal ((Function.support_mul_subset_right _ _).trans subset_closure)
      (isClosed_tsupport a)
  let F : Fin m → EuclideanSpace ℝ (Fin m) → ℂ := fun i y ↦ ψ y * h i y
  have hF_cd : ∀ i : Fin m, ContDiff ℝ 1 (F i) := fun i ↦
    (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
      hψV (hh_cd i).contDiffOn hV ((hh_tsupp i).trans hsuppV)
  have hF_cpt : ∀ i : Fin m, HasCompactSupport (F i) := fun i ↦
    have hi : HasCompactSupport (h i) := hcpt.of_isClosed_subset (isClosed_tsupport _) (hh_tsupp i)
    hi.mono (Function.support_mul_subset_right _ _)
  have hint_zero : ∑ i : Fin m, ∫ x, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 :=
    sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF_cd i) (hF_cpt i) _
  rw [← integral_finsetSum _ fun i _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF_cd i) (hF_cpt i) _] at hint_zero
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m),
      ∑ i : Fin m, fderiv ℝ (F i) x (EuclideanSpace.single i 1) =
        cω * (ψ x * a x) + ψ x * ∑ i : Fin m, fderiv ℝ (h i) x (EuclideanSpace.single i 1) := by
    intro x
    by_cases hx : x ∈ tsupport a
    · have hxV : x ∈ V := hsuppV hx
      have hφ_diff : DifferentiableAt ℝ φ x :=
        ((hφ.of_le (by norm_num)).differentiableOn one_ne_zero x hxV.1).differentiableAt
          (hU.mem_nhds hxV.1)
      have hψ_fderiv : HasFDerivAt ψ
          ((cω * ψ x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := by
        have h1 : HasFDerivAt (fun y ↦ cω * (φ y : ℂ))
            (cω • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp x hφ_diff.hasFDerivAt).const_mul cω
        have h2 : HasFDerivAt ψ
            ((ψ x * cω) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := by
          simpa only [smul_smul] using h1.cexp
        rwa [mul_comm (ψ x) cω] at h2
      have hstep : ∀ i : Fin m, fderiv ℝ (F i) x (EuclideanSpace.single i 1) =
          cω * ψ x * (phaseGrad φ x i : ℂ) * h i x +
            ψ x * fderiv ℝ (h i) x (EuclideanSpace.single i 1) := fun i ↦ by
        have hFi : HasFDerivAt (F i)
            (ψ x • fderiv ℝ (h i) x +
              h i x • ((cω * ψ x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x)))) x :=
          hψ_fderiv.mul ((hh_cd i).differentiable one_ne_zero x).hasFDerivAt
        have happ := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ ↦
          L (EuclideanSpace.single i 1)) hFi.fderiv
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, smul_eq_mul] at happ
        rw [happ, phaseGrad_apply]; ring
      simp_rw [hstep, sum_add_distrib]
      congr 1
      · have hsum1 : ∑ i : Fin m, (phaseGrad φ x i : ℂ) * h i x = a x := by
          simp only [h, ← mul_assoc, ← sum_mul]
          have hsq : ∑ i : Fin m, (phaseGrad φ x i) ^ 2 = ‖phaseGrad φ x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          have hnsq_ne : ‖phaseGrad φ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hxV.2)
          have hcast : ∑ i : Fin m, (phaseGrad φ x i : ℂ) *
              (((phaseGrad φ x i) / ‖phaseGrad φ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
            norm_cast
            simp_rw [mul_div_assoc', ← sq, ← sum_div, hsq, div_self hnsq_ne]
          rw [hcast, one_mul]
        simp_rw [mul_assoc (cω * ψ x), ← mul_sum]
        rw [mul_assoc cω (ψ x), hsum1]
      · rw [← mul_sum]
    · have hnotF : ∀ i : Fin m, x ∉ tsupport (F i) := fun i hm ↦
        hx ((hh_tsupp i) (closure_minimal
          ((Function.support_mul_subset_right _ _).trans subset_closure)
          (isClosed_tsupport (h i)) hm))
      have hnoth : ∀ i : Fin m, x ∉ tsupport (h i) := fun i hm ↦ hx (hh_tsupp i hm)
      simp [fderiv_of_notMem_tsupport ℝ (hnotF _), fderiv_of_notMem_tsupport ℝ (hnoth _),
        image_eq_zero_of_notMem_tsupport hx]
  simp_rw [hpt] at hint_zero
  have hint1 : Integrable (fun x ↦ cω * (ψ x * a x)) := by
    have hcont : Continuous (fun x ↦ ψ x * a x) :=
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
        (hψV.of_le zero_le_one) (ha.of_le zero_le_one).contDiffOn hV hsuppV).continuous
    exact (hcont.integrable_of_hasCompactSupport
      (hcpt.mono (Function.support_mul_subset_right _ _))).const_mul cω
  have hint2 : Integrable (fun x ↦ ψ x * ∑ i : Fin m,
      fderiv ℝ (h i) x (EuclideanSpace.single i 1)) := by
    let S : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun x ↦ ∑ i : Fin m, fderiv ℝ (h i) x (EuclideanSpace.single i 1)
    have hS_cd : ContDiff ℝ 0 S := ContDiff.sum fun i _ ↦
      ((hh_cd i).fderiv_right le_rfl).clm_apply contDiff_const
    have hS_tsupp : tsupport S ⊆ tsupport a := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport a)
      by_contra hna
      apply hx
      refine sum_eq_zero fun i _ ↦ ?_
      rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hna (hh_tsupp i hm)), zero_apply]
    have hcont : Continuous (fun x ↦ ψ x * S x) :=
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
        (hψV.of_le zero_le_one) hS_cd.contDiffOn hV (hS_tsupp.trans hsuppV)).continuous
    have hS_cpt : HasCompactSupport S := hcpt.of_isClosed_subset (isClosed_tsupport S) hS_tsupp
    exact hcont.integrable_of_hasCompactSupport
      (hS_cpt.mono (Function.support_mul_subset_right _ _))
  rw [integral_add hint1 hint2, integral_const_mul] at hint_zero
  have hmul : cω * ∫ x, ψ x * a x =
      -(∫ x, ψ x * ∑ i : Fin m, fderiv ℝ (h i) x (EuclideanSpace.single i 1)) :=
    eq_neg_of_add_eq_zero_left hint_zero
  calc ∫ x, ψ x * a x = cω⁻¹ * (cω * ∫ x, ψ x * a x) := by rw [inv_mul_cancel_left₀ hcω]
    _ = -cω⁻¹ * ∫ x, ψ x * ∑ i : Fin m, fderiv ℝ (h i) x (EuclideanSpace.single i 1) := by
        rw [hmul]; ring
    _ = ∫ x, ψ x * nonStationaryStep φ Λ a x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [nonStationaryStep_apply, h, cω]; ring

private lemma contDiff_iterate_nonStationaryStep {m N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ (N + 1) φ U) (Λ : ℝ)
    {a : EuclideanSpace ℝ (Fin m) → ℂ} (ha : ContDiff ℝ N a)
    (hsupp : tsupport a ⊆ U) (hgrad : ∀ x ∈ tsupport a, phaseGrad φ x ≠ 0) :
    ∀ n ≤ N, ContDiff ℝ (N - n : ℕ) ((nonStationaryStep φ Λ)^[n] a) := by
  intro n
  induction n with
  | zero => intro _; simpa using ha
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply']
    have hsub : N - n = (N - (n + 1)) + 1 := by omega
    have hg : ContDiff ℝ ((N - (n + 1) : ℕ) + 1 : ℕ) ((nonStationaryStep φ Λ)^[n] a) := by
      simpa only [← hsub] using ih (Nat.le_of_succ_le hn)
    have hts := tsupport_iterate_nonStationaryStep_subset φ Λ a n
    exact contDiff_nonStationaryStep_of_tsupport hU (hφ.of_le (by norm_cast; omega)) Λ hg
      (hts.trans hsupp) (fun x hx ↦ hgrad x (hts hx))

/-- **Iterated $N$-step multidimensional non-stationary phase integration by parts**: if $a$ is
$C^N$ with compact support contained in an open set $U$, $\varphi \in C^{N+1}(U)$, $\Lambda \neq 0$,
and $\nabla \varphi \neq 0$ on $\mathrm{supp}(a)$, then
$\int e^{2\pi i \Lambda \varphi(x)} a(x)\,dx =
\int e^{2\pi i \Lambda \varphi(x)} ((\mathcal{L}_{\varphi, \Lambda})^N a)(x)\,dx$. -/
theorem integral_exp_mul_eq_iterate_nonStationaryStep {m N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m) → ℂ} {Λ : ℝ}
    (hcpt : HasCompactSupport a) (hU : IsOpen U) (hsupp : tsupport a ⊆ U)
    (hφ : ContDiffOn ℝ (N + 1) φ U) (ha : ContDiff ℝ N a) (hΛ : Λ ≠ 0)
    (hgrad : ∀ x ∈ tsupport a, phaseGrad φ x ≠ 0) :
    ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x =
      ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) *
        (nonStationaryStep φ Λ)^[N] a x := by
  suffices ∀ n ≤ N,
      ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x =
        ∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) *
          (nonStationaryStep φ Λ)^[n] a x from this N le_rfl
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [ih (Nat.le_of_succ_le hn)]
    have hts := tsupport_iterate_nonStationaryStep_subset φ Λ a n
    have hg_cd : ContDiff ℝ 1 ((nonStationaryStep φ Λ)^[n] a) :=
      (contDiff_iterate_nonStationaryStep hU hφ Λ ha hsupp hgrad n
        (Nat.le_of_succ_le hn)).of_le (by norm_cast; omega)
    rw [integral_exp_mul_eq_nonStationaryStep
      (hasCompactSupport_iterate_nonStationaryStep φ Λ hcpt n) hU (hts.trans hsupp)
      (hφ.of_le (by norm_cast; omega)) hg_cd hΛ (fun x hx ↦ hgrad x (hts hx))]
    simp only [Function.iterate_succ_apply']

/-! ### 4. Quantitative Scale-Covariant Non-Stationary Phase Decay -/

private lemma sum_choose_pow_inv_le {A B τ : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    {k : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ r ≤ k, f r ≤ A * τ ^ r) (hg : ∀ r ≤ k, g r ≤ B * τ ^ r)
    (hfg0 : ∀ r ≤ k, 0 ≤ f r) :
    ∑ r ∈ range (k + 1), (k.choose r : ℝ) * f r * g (k - r) ≤
      (2 : ℝ) ^ k * A * B * τ ^ k := by
  calc ∑ r ∈ range (k + 1), (k.choose r : ℝ) * f r * g (k - r)
      ≤ ∑ r ∈ range (k + 1), (k.choose r : ℝ) * (A * τ ^ r) * (B * τ ^ (k - r)) :=
        sum_le_sum fun r hr ↦ by
          have hrk := mem_range_succ_iff.mp hr
          have hfr : 0 ≤ (k.choose r : ℝ) * f r := mul_nonneg (Nat.cast_nonneg _) (hfg0 r hrk)
          exact (mul_le_mul_of_nonneg_left (hg (k - r) (Nat.sub_le k r)) hfr).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hf r hrk) (Nat.cast_nonneg _)) (by positivity))
    _ = ∑ r ∈ range (k + 1), (k.choose r : ℝ) * (A * B * τ ^ k) :=
        sum_congr rfl fun r hr ↦ by
          have hpow : τ ^ r * τ ^ (k - r) = τ ^ k := by
            rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hr)]
          linear_combination ((k.choose r : ℝ) * A * B) * hpow
    _ = (2 : ℝ) ^ k * A * B * τ ^ k := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring

private noncomputable def phaseCoeffConst (N : ℕ) (A_φ : ℝ) : ℝ :=
  (2 : ℝ) ^ N * (1 + A_φ) * ((Nat.factorial N : ℝ) ^ 2 * (2 * (1 + A_φ) ^ 2) ^ N)

private noncomputable def stepBoundConst (m N : ℕ) (A_φ : ℝ) : ℝ :=
  (m + 1 : ℝ) * (2 : ℝ) ^ N * phaseCoeffConst N A_φ

private lemma one_le_phaseCoeffConst (N : ℕ) {A_φ : ℝ} (hA_φ : 0 ≤ A_φ) :
    1 ≤ phaseCoeffConst N A_φ := by
  unfold phaseCoeffConst
  have h2 : 1 ≤ 1 + A_φ := le_add_of_nonneg_right hA_φ
  have h4 : 1 ≤ (2 * (1 + A_φ) ^ 2) ^ N := by
    refine one_le_pow₀ ?_
    have : 1 ≤ (1 + A_φ) ^ 2 := one_le_pow₀ h2
    linarith
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h2)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos N)) h4)

private lemma one_le_stepBoundConst (m N : ℕ) {A_φ : ℝ} (hA_φ : 0 ≤ A_φ) :
    1 ≤ stepBoundConst m N A_φ :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (one_le_pow₀ (by norm_num)))
    (one_le_phaseCoeffConst N hA_φ)

private lemma norm_iteratedFDeriv_phaseCoeff_le {m N : ℕ} {A_φ μ ρ : ℝ}
    (hA_φ : 0 ≤ A_φ) (hμ : 0 < μ) (hρ : 0 < ρ)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiffOn ℝ (N + 1) φ U)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀U : x₀ ∈ U) (hgrad : μ ≤ ‖fderiv ℝ φ x₀‖)
    (hdφ : ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ (k + 1) φ x₀‖ ≤ A_φ * μ * ρ⁻¹ ^ k)
    (i : Fin m) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k
        (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ)) x₀‖ ≤
      phaseCoeffConst N A_φ * μ⁻¹ * ρ⁻¹ ^ k := by
  let E := EuclideanSpace ℝ (Fin m)
  let V := U ∩ {y : E | phaseGrad φ y ≠ 0}
  have hV : IsOpen V := isOpen_nonStationarySet hU hφ
  set M : ℝ := ‖fderiv ℝ φ x₀‖
  have hM_pos : 0 < M := hμ.trans_le hgrad
  have hx₀V : x₀ ∈ V := ⟨hx₀U, by
    change phaseGrad φ x₀ ≠ 0
    rw [← norm_ne_zero_iff, norm_phaseGrad]; exact hM_pos.ne'⟩
  let u : E → E := fun y ↦ M⁻¹ • phaseGrad φ y
  have hpg_cd : ContDiffOn ℝ N (phaseGrad φ) V :=
    (contDiffOn_phaseGrad hU hφ).mono inter_subset_left
  have hu_cd : ContDiffOn ℝ N u V := (contDiffOn_const (c := M⁻¹)).smul hpg_cd
  have hu0 : ‖u x₀‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    rw [norm_phaseGrad]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hu_deriv : ∀ r ≤ N, ‖iteratedFDeriv ℝ r u x₀‖ ≤ (1 + A_φ) * ρ⁻¹ ^ r := fun r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [norm_iteratedFDeriv_zero, hu0, pow_zero, mul_one]; linarith
    · have hpg_at : ContDiffAt ℝ r (phaseGrad φ) x₀ :=
        (hpg_cd.of_le (by exact_mod_cast hr)).contDiffAt (hV.mem_nhds hx₀V)
      have hsmul : iteratedFDeriv ℝ r u x₀ = M⁻¹ • iteratedFDeriv ℝ r (phaseGrad φ) x₀ := by
        dsimp only [u]
        rw [show (fun y ↦ M⁻¹ • phaseGrad φ y) = M⁻¹ • phaseGrad φ from rfl]
        simp_rw [← iteratedFDerivWithin_univ]
        exact iteratedFDerivWithin_const_smul_apply (a := M⁻¹) hpg_at.contDiffWithinAt
          uniqueDiffOn_univ (mem_univ x₀)
      have hpg_norm : ‖iteratedFDeriv ℝ r (phaseGrad φ) x₀‖ =
          ‖iteratedFDeriv ℝ (r + 1) φ x₀‖ := by
        have heq : phaseGrad φ = ⇑(InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
          ext y j; rw [Function.comp_apply, ← phaseGrad_eq_toDual_symm]
        rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
      rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), hpg_norm]
      calc M⁻¹ * ‖iteratedFDeriv ℝ (r + 1) φ x₀‖
          ≤ M⁻¹ * (A_φ * μ * ρ⁻¹ ^ r) :=
            mul_le_mul_of_nonneg_left (hdφ r (Nat.one_le_iff_ne_zero.mpr hr0) hr)
              (inv_nonneg.mpr hM_pos.le)
        _ = A_φ * (μ * M⁻¹) * ρ⁻¹ ^ r := by ring
        _ ≤ (1 + A_φ) * 1 * ρ⁻¹ ^ r := by
            gcongr
            · linarith
            · rw [← div_eq_mul_inv]; exact (div_le_one hM_pos).mpr hgrad
        _ = (1 + A_φ) * ρ⁻¹ ^ r := by ring
  let p : E → ℝ := fun y ↦ ⟪u y, u y⟫_ℝ
  have hp_eq : ∀ y, p y = ‖u y‖ ^ 2 := fun y ↦ real_inner_self_eq_norm_sq (u y)
  have hp_cd : ContDiffOn ℝ N p V := hu_cd.inner ℝ hu_cd
  have hp_maps : MapsTo p V (Set.Ioi 0) := fun y hy ↦ by
    rw [Set.mem_Ioi, hp_eq]
    have hunz : u y ≠ 0 := smul_ne_zero (inv_ne_zero hM_pos.ne') hy.2
    positivity
  have hinner_norm : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v ↦ opNorm_le_bound _ (by positivity) fun w ↦ by
      simpa only [innerSL_apply_apply, one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm v w
  have hp_deriv : ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j p x₀‖ ≤ (2 : ℝ) ^ j * (1 + A_φ) ^ 2 * ρ⁻¹ ^ j := fun j hj ↦ by
    have hbil := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hu_cd hu_cd hV.uniqueDiffOn hx₀V (by exact_mod_cast hj) hinner_norm
    simp only [iteratedFDerivWithin_of_isOpen _ hV hx₀V] at hbil
    exact hbil.trans ((sum_choose_pow_inv_le (by linarith) (by linarith) (inv_nonneg.mpr hρ.le)
      (fun r hr ↦ hu_deriv r (hr.trans hj)) (fun r hr ↦ hu_deriv r (hr.trans hj))
      (fun _ _ ↦ norm_nonneg _)).trans_eq (by ring))
  let Q : ℝ := (Nat.factorial N : ℝ) ^ 2 * (2 * (1 + A_φ) ^ 2) ^ N
  have hinv_deriv : ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (fun y ↦ (p y)⁻¹) x₀‖ ≤ Q * ρ⁻¹ ^ j := fun j hj ↦ by
    let D : ℝ := 2 * (1 + A_φ) ^ 2 * ρ⁻¹
    have hC_bd : ∀ r ≤ j,
        ‖iteratedFDerivWithin ℝ r (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) (p x₀)‖ ≤ (j.factorial : ℝ) := by
      intro r hr
      rw [iteratedFDerivWithin_of_isOpen r isOpen_Ioi (hp_maps hx₀V), hp_eq, hu0, one_pow,
        TauCeti.norm_iteratedFDeriv_inv, norm_one, one_pow, div_one]
      exact_mod_cast Nat.factorial_le hr
    have hD_bd : ∀ r, 1 ≤ r → r ≤ j → ‖iteratedFDerivWithin ℝ r p V x₀‖ ≤ D ^ r := by
      intro r hr1 hrj
      rw [iteratedFDerivWithin_of_isOpen r hV hx₀V]
      refine (hp_deriv r (hrj.trans hj)).trans ?_
      have hpow : (1 + A_φ) ^ 2 ≤ ((1 + A_φ) ^ 2) ^ r :=
        le_self_pow₀ (one_le_pow₀ (le_add_of_nonneg_right hA_φ)) (by omega)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)).trans_eq (by simp only [D, mul_pow])
    have hcomp := norm_iteratedFDerivWithin_comp_le
      (contDiffOn_id.inv fun _ ht ↦ (Set.mem_Ioi.mp ht).ne') hp_cd (by exact_mod_cast hj)
      (uniqueDiffOn_Ioi 0) hV.uniqueDiffOn hp_maps hx₀V hC_bd hD_bd
    rw [iteratedFDerivWithin_of_isOpen j hV hx₀V] at hcomp
    have hfac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hpowN : (2 * (1 + A_φ) ^ 2) ^ j ≤ (2 * (1 + A_φ) ^ 2) ^ N :=
      pow_le_pow_right₀ (by have := one_le_pow₀ (n := 2) (le_add_of_nonneg_right hA_φ); linarith) hj
    refine hcomp.trans ?_
    calc (j.factorial : ℝ) * (j.factorial : ℝ) * D ^ j
        = (j.factorial : ℝ) ^ 2 * (2 * (1 + A_φ) ^ 2) ^ j * ρ⁻¹ ^ j := by
          simp only [D, mul_pow]; ring
      _ ≤ Q * ρ⁻¹ ^ j := by simp only [Q]; gcongr
  have hui_deriv : ∀ r ≤ N,
      ‖iteratedFDeriv ℝ r (fun y ↦ u y i) x₀‖ ≤ (1 + A_φ) * ρ⁻¹ ^ r := fun r hr ↦ by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hL : ‖L‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      change ‖v.ofLp i‖ ≤ ‖v‖
      exact PiLp.norm_apply_le v i
    exact (L.norm_iteratedFDeriv_comp_left (hu_cd.contDiffAt (hV.mem_nhds hx₀V))
      (by exact_mod_cast hr)).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
        (hu_deriv r hr))
  have hreal_eq : (fun y ↦ phaseGrad φ y i / ‖phaseGrad φ y‖ ^ 2) =
      fun y ↦ M⁻¹ • (u y i * (p y)⁻¹) := by
    ext y
    simp only [u, p, hp_eq, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow, mul_inv]
    have hMne : M ≠ 0 := hM_pos.ne'
    field_simp [div_eq_mul_inv]
  have hprod_cd : ContDiffOn ℝ N (fun y ↦ u y i * (p y)⁻¹) V :=
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd).mul
      (hp_cd.inv fun _ hy ↦ (hp_maps hy).ne')
  have hprod_le : ‖iteratedFDeriv ℝ k (fun y ↦ u y i * (p y)⁻¹) x₀‖ ≤
      phaseCoeffConst N A_φ * ρ⁻¹ ^ k := by
    have hmul := norm_iteratedFDerivWithin_mul_le
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd)
      (hp_cd.inv fun _ hy ↦ (hp_maps hy).ne') hV.uniqueDiffOn hx₀V (by exact_mod_cast hk)
    simp only [iteratedFDerivWithin_of_isOpen _ hV hx₀V] at hmul
    have hQ0 : 0 ≤ Q := by positivity
    refine (hmul.trans (sum_choose_pow_inv_le (by linarith) hQ0 (inv_nonneg.mpr hρ.le)
      (fun r hr ↦ hui_deriv r (hr.trans hk)) (fun r hr ↦ hinv_deriv r (hr.trans hk))
      (fun _ _ ↦ norm_nonneg _))).trans ?_
    unfold phaseCoeffConst
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
    calc (2 : ℝ) ^ k * (1 + A_φ) * Q * ρ⁻¹ ^ k
        ≤ (2 : ℝ) ^ N * (1 + A_φ) * Q * ρ⁻¹ ^ k := by gcongr
      _ = (2 : ℝ) ^ N * (1 + A_φ) * Q * ρ⁻¹ ^ k := rfl
  have hcast_eq : (fun y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ)) =
      ⇑Complex.ofRealLI ∘ (fun y ↦ M⁻¹ • (u y i * (p y)⁻¹)) := by
    ext y
    change ((phaseGrad φ y i / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ) = ((M⁻¹ • (u y i * (p y)⁻¹) : ℝ) : ℂ)
    rw [congrFun hreal_eq y]
  have hk_le : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hk
  have hsmul_cd : ContDiffAt ℝ k (fun y ↦ M⁻¹ • (u y i * (p y)⁻¹)) x₀ :=
    ((hprod_cd.of_le hk_le).contDiffAt (hV.mem_nhds hx₀V)).const_smul M⁻¹
  rw [hcast_eq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsmul_cd le_rfl]
  have hsmul : iteratedFDeriv ℝ k (fun y ↦ M⁻¹ • (u y i * (p y)⁻¹)) x₀ =
      M⁻¹ • iteratedFDeriv ℝ k (fun y ↦ u y i * (p y)⁻¹) x₀ := by
    rw [show (fun y ↦ M⁻¹ • (u y i * (p y)⁻¹)) = M⁻¹ • (fun y ↦ u y i * (p y)⁻¹) from rfl]
    simp_rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_const_smul_apply (a := M⁻¹)
      ((hprod_cd.of_le hk_le).contDiffAt (hV.mem_nhds hx₀V)).contDiffWithinAt
      uniqueDiffOn_univ (mem_univ x₀)
  rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  calc M⁻¹ * ‖iteratedFDeriv ℝ k (fun y ↦ u y i * (p y)⁻¹) x₀‖
      ≤ μ⁻¹ * (phaseCoeffConst N A_φ * ρ⁻¹ ^ k) :=
        mul_le_mul (inv_anti₀ hμ hgrad) hprod_le (norm_nonneg _) (inv_nonneg.mpr hμ.le)
    _ = phaseCoeffConst N A_φ * μ⁻¹ * ρ⁻¹ ^ k := by ring

private lemma norm_iteratedFDeriv_iterate_nonStationaryStep_le {m N : ℕ}
    {A_φ Λ μ ρ A_a : ℝ} (hA_φ : 0 ≤ A_φ) (hΛ : 0 < Λ) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hA_a : 0 ≤ A_a) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m) → ℂ}
    (hsupp : tsupport a ⊆ U) (hφ : ContDiffOn ℝ (N + 1) φ U) (ha : ContDiff ℝ N a)
    (hgrad : ∀ x ∈ tsupport a, μ ≤ ‖fderiv ℝ φ x‖)
    (hdφ : ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ tsupport a,
      ‖iteratedFDeriv ℝ (k + 1) φ x‖ ≤ A_φ * μ * ρ⁻¹ ^ k)
    (hda : ∀ k, k ≤ N → ∀ x ∈ tsupport a, ‖iteratedFDeriv ℝ k a x‖ ≤ A_a * ρ⁻¹ ^ k) :
    ∀ n ≤ N, ∀ k ≤ N - n, ∀ x₀ ∈ tsupport a,
      ‖iteratedFDeriv ℝ k ((nonStationaryStep φ Λ)^[n] a) x₀‖ ≤
        stepBoundConst m N A_φ ^ n * A_a * (Λ * μ)⁻¹ ^ n * ρ⁻¹ ^ (n + k) := by
  have hgrad_nz : ∀ x ∈ tsupport a, phaseGrad φ x ≠ 0 := fun x hx ↦ by
    rw [← norm_ne_zero_iff, norm_phaseGrad]; exact (hμ.trans_le (hgrad x hx)).ne'
  let V := U ∩ {y | phaseGrad φ y ≠ 0}
  have hV : IsOpen V := isOpen_nonStationarySet hU hφ
  have hsuppV : tsupport a ⊆ V := fun x hx ↦ ⟨hsupp hx, hgrad_nz x hx⟩
  intro n
  induction n with
  | zero => intro _ k hk x₀ hx₀; simpa using hda k hk x₀ hx₀
  | succ n ih =>
    intro hn k hk x₀ hx₀
    have hn' : n ≤ N := Nat.le_of_succ_le hn
    have hk1 : k + 1 ≤ N - n := by omega
    have hk1N : k + 1 ≤ N := by omega
    let g := (nonStationaryStep φ Λ)^[n] a
    have hg_cd : ContDiff ℝ (N - n : ℕ) g :=
      contDiff_iterate_nonStationaryStep hU hφ Λ ha hsupp hgrad_nz n hn'
    have hx₀V : x₀ ∈ V := hsuppV hx₀
    let w : Fin m → EuclideanSpace ℝ (Fin m) → ℂ :=
      fun i y ↦ (((phaseGrad φ y i) / ‖phaseGrad φ y‖ ^ 2 : ℝ) : ℂ)
    let h : Fin m → EuclideanSpace ℝ (Fin m) → ℂ := fun i y ↦ w i y * g y
    have hw_cd : ∀ i : Fin m, ContDiffOn ℝ N (w i) V := fun i ↦ contDiffOn_phaseCoeff hU hφ i
    have hh_cd : ∀ i : Fin m, ContDiff ℝ (N - n : ℕ) (h i) := fun i ↦
      (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right
        ((hw_cd i).of_le (by exact_mod_cast Nat.sub_le N n)) hg_cd.contDiffOn hV
        ((tsupport_iterate_nonStationaryStep_subset φ Λ a n).trans hsuppV)
    have hdir_cd : ∀ i : Fin m, ContDiff ℝ k
        (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) := fun i ↦
      (((hh_cd i).fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const)
    let Kw := phaseCoeffConst N A_φ
    let Bn := stepBoundConst m N A_φ ^ n
    have hKw0 : 0 ≤ Kw := zero_le_one.trans (one_le_phaseCoeffConst N hA_φ)
    have hBn0 : 0 ≤ Bn := pow_nonneg (zero_le_one.trans (one_le_stepBoundConst m N hA_φ)) n
    let T_bd : ℝ := (2 : ℝ) ^ N * Kw * Bn * A_a * μ⁻¹ * (Λ * μ)⁻¹ ^ n * ρ⁻¹ ^ (n + 1 + k)
    have hterm_le : ∀ i : Fin m,
        ‖iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) x₀‖ ≤ T_bd := by
      intro i
      have hfd_le : ‖iteratedFDeriv ℝ k
          (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) x₀‖ ≤
          ‖iteratedFDeriv ℝ (k + 1) (h i) x₀‖ := by
        have h1 := (hh_cd i).norm_iteratedFDeriv_fderiv_apply_le (i := k)
          (by simpa using (by norm_cast : (k + 1 : WithTop ℕ∞) ≤ (N - n : ℕ)))
          (EuclideanSpace.single i 1) x₀
        have he1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by simp
        rwa [he1, mul_one] at h1
      have hmul := norm_iteratedFDerivWithin_mul_le
        ((hw_cd i).of_le (by exact_mod_cast Nat.sub_le N n)) hg_cd.contDiffOn
        hV.uniqueDiffOn hx₀V (by exact_mod_cast hk1)
      simp only [iteratedFDerivWithin_of_isOpen _ hV hx₀V] at hmul
      refine (hfd_le.trans hmul).trans ?_
      have hle := sum_choose_pow_inv_le (A := Kw * μ⁻¹)
        (B := Bn * A_a * (Λ * μ)⁻¹ ^ n * ρ⁻¹ ^ n) (τ := ρ⁻¹)
        (by positivity) (by positivity) (inv_nonneg.mpr hρ.le)
        (fun r hr ↦ norm_iteratedFDeriv_phaseCoeff_le hA_φ hμ hρ hU hφ (hsupp hx₀)
          (hgrad x₀ hx₀) (fun j hj1 hjN ↦ hdφ j hj1 hjN x₀ hx₀) i (hr.trans hk1N))
        (fun r hr ↦ (ih hn' r (hr.trans hk1) x₀ hx₀).trans_eq (by rw [pow_add]; ring))
        (fun _ _ ↦ norm_nonneg _)
      refine hle.trans ?_
      have h2le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk1N
      calc (2 : ℝ) ^ (k + 1) * (Kw * μ⁻¹) * (Bn * A_a * (Λ * μ)⁻¹ ^ n * ρ⁻¹ ^ n) * ρ⁻¹ ^ (k + 1)
          = (2 : ℝ) ^ (k + 1) * Kw * Bn * A_a * μ⁻¹ * (Λ * μ)⁻¹ ^ n * ρ⁻¹ ^ (n + 1 + k) := by
            rw [show n + 1 + k = n + (k + 1) by omega, pow_add]; ring
        _ ≤ T_bd := by simp only [T_bd]; gcongr
    rw [Function.iterate_succ_apply', show (nonStationaryStep φ Λ)^[n] a = g from rfl]
    let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (Λ : ℂ))⁻¹
    let S : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun x ↦ ∑ i : Fin m, fderiv ℝ (h i) x (EuclideanSpace.single i 1)
    have hstep_eq : nonStationaryStep φ Λ g = fun x ↦ c • S x := by
      ext x; simp [nonStationaryStep_apply, c, S, h, w]
    have hS_cd : ContDiff ℝ k S := ContDiff.sum fun i _ ↦ hdir_cd i
    have hsmul : iteratedFDeriv ℝ k (nonStationaryStep φ Λ g) x₀ =
        c • iteratedFDeriv ℝ k S x₀ := by
      rw [hstep_eq, show (fun x ↦ c • S x) = c • S from rfl]
      simp_rw [← iteratedFDerivWithin_univ]
      exact iteratedFDerivWithin_const_smul_apply (a := c) hS_cd.contDiffAt.contDiffWithinAt
        uniqueDiffOn_univ (mem_univ x₀)
    have hS_sum : iteratedFDeriv ℝ k S x₀ =
        ∑ i : Fin m, iteratedFDeriv ℝ k
          (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) x₀ := by
      rw [show S = ∑ i : Fin m, fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1) from by
        ext x; simp [S]]
      exact iteratedFDeriv_sum_apply fun i _ ↦ (hdir_cd i).contDiffAt
    have hc_norm : ‖c‖ ≤ Λ⁻¹ := by
      simp only [c, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_of_nonneg hΛ.le]
      exact inv_anti₀ hΛ (by nlinarith [Real.two_le_pi])
    rw [hsmul, norm_smul, hS_sum]
    have hT_nonneg : 0 ≤ T_bd := by positivity
    have hsum_norm : ‖∑ i : Fin m, iteratedFDeriv ℝ k
        (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) x₀‖ ≤ (m : ℝ) * T_bd :=
      ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hterm_le i)).trans_eq
        (by simp [sum_const, nsmul_eq_mul])
    calc ‖c‖ * ‖∑ i : Fin m, iteratedFDeriv ℝ k
          (fun x ↦ fderiv ℝ (h i) x (EuclideanSpace.single i 1)) x₀‖
        ≤ Λ⁻¹ * ((m : ℝ) * T_bd) := mul_le_mul hc_norm hsum_norm (norm_nonneg _) (by positivity)
      _ ≤ Λ⁻¹ * ((m + 1 : ℝ) * T_bd) := by gcongr; linarith
      _ = stepBoundConst m N A_φ ^ (n + 1) * A_a * (Λ * μ)⁻¹ ^ (n + 1) *
          ρ⁻¹ ^ (n + 1 + k) := by
          simp only [T_bd, Kw, Bn, stepBoundConst, pow_succ, mul_inv]; ring

private lemma norm_integral_exp_mul_le_of_tsupport_subset {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {Λ : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℂ} {K : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ}
    (hg_cont : Continuous g) (hK : IsCompact K) (hK_closed : IsClosed K)
    (hsupp : tsupport g ⊆ K) (hbd : ∀ x ∈ K, ‖g x‖ ≤ M) :
    ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * g x‖ ≤ M * volume.real K := by
  have hexp_norm : ∀ x,
      ‖Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * g x‖ = ‖g x‖ := fun x ↦ by
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Λ : ℂ) * (φ x : ℂ) =
        ((2 * Real.pi * Λ * φ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hg_cpt : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsupp
  calc ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * g x‖
      ≤ ∫ x, ‖Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * g x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖g x‖ := by simp_rw [hexp_norm]
    _ ≤ ∫ x, K.indicator (fun _ ↦ M) x := by
        refine integral_mono (hg_cont.norm.integrable_of_hasCompactSupport hg_cpt.norm)
          ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK_closed.measurableSet)
          fun x ↦ ?_
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, hbd x hx]
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))]
    _ = M * volume.real K := by
        rw [integral_indicator_const _ hK_closed.measurableSet, smul_eq_mul, mul_comm]

/-- **Quantitative scale-covariant non-stationary phase decay estimate**: for every dimension
$m \in \mathbb{N}$, integration-by-parts order $N \in \mathbb{N}$, and phase regularity constant
$A_\varphi \ge 0$, there exists $C > 0$ depending only on $(m, N, A_\varphi)$ such that whenever
$\Lambda, \mu, \rho > 0$, $A_a \ge 0$, $U \subseteq \mathbb{R}^m$ is open, $\varphi \in C^{N+1}(U)$,
and $a \in C^N_c(\mathbb{R}^m)$ with $\mathrm{supp}(a) \subseteq U$ satisfy
$\|D\varphi(x)\| \ge \mu$, $\|D^{k+1}\varphi(x)\| \le A_\varphi \mu \rho^{-k}$ ($1 \le k \le N$),
and $\|D^k a(x)\| \le A_a \rho^{-k}$ ($0 \le k \le N$) on $\mathrm{supp}(a)$, one has
$\|\int e^{2\pi i \Lambda \varphi(x)} a(x)\,dx\| \le
C A_a\,\mathrm{vol}(\mathrm{supp}(a))\,(1 + \Lambda \mu \rho)^{-N}$. -/
theorem exists_nonStationaryPhase_bound (m N : ℕ) {A_φ : ℝ} (hA_φ : 0 ≤ A_φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Λ μ ρ A_a : ℝ}, 0 < Λ → 0 < μ → 0 < ρ → 0 ≤ A_a →
      ∀ {U : Set (EuclideanSpace ℝ (Fin m))}
        {φ : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m) → ℂ},
        IsOpen U → HasCompactSupport a → tsupport a ⊆ U →
        ContDiffOn ℝ (N + 1) φ U → ContDiff ℝ N a →
        (∀ x ∈ tsupport a, μ ≤ ‖fderiv ℝ φ x‖) →
        (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ tsupport a,
          ‖iteratedFDeriv ℝ (k + 1) φ x‖ ≤ A_φ * μ * ρ ^ (-(k : ℝ))) →
        (∀ k, k ≤ N → ∀ x ∈ tsupport a,
          ‖iteratedFDeriv ℝ k a x‖ ≤ A_a * ρ ^ (-(k : ℝ))) →
        ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖ ≤
          C * A_a * volume.real (tsupport a) * (1 + Λ * μ * ρ) ^ (-(N : ℝ)) := by
  let B₁ := stepBoundConst m N A_φ
  have hBN_ge : 1 ≤ B₁ ^ N := one_le_pow₀ (one_le_stepBoundConst m N hA_φ)
  let C : ℝ := (2 : ℝ) ^ N * B₁ ^ N
  refine ⟨C, mul_pos (by positivity) (zero_lt_one.trans_le hBN_ge), ?_⟩
  intro Λ μ ρ A_a hΛ hμ hρ hA_a U φ a hU hcpt hsupp hφ ha hgrad hdφ hda
  have hrpow_eq : ∀ s : ℝ, 0 < s → ∀ k : ℕ, s ^ (-(k : ℝ)) = s⁻¹ ^ k := fun s hs k ↦ by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, inv_pow]
  have hdφ' : ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ tsupport a,
      ‖iteratedFDeriv ℝ (k + 1) φ x‖ ≤ A_φ * μ * ρ⁻¹ ^ k := fun k hk1 hkN x hx ↦ by
    simpa only [hrpow_eq ρ hρ k] using hdφ k hk1 hkN x hx
  have hda' : ∀ k, k ≤ N → ∀ x ∈ tsupport a,
      ‖iteratedFDeriv ℝ k a x‖ ≤ A_a * ρ⁻¹ ^ k := fun k hkN x hx ↦ by
    simpa only [hrpow_eq ρ hρ k] using hda k hkN x hx
  have h1pos : 0 < 1 + Λ * μ * ρ := by positivity
  rw [hrpow_eq (1 + Λ * μ * ρ) h1pos N]
  by_cases hlow : Λ * μ * ρ ≤ 1
  · have hL1 := norm_integral_exp_mul_le_of_tsupport_subset (φ := φ) (Λ := Λ) ha.continuous hcpt
      (isClosed_tsupport a) subset_rfl fun x hx ↦ by simpa using hda' 0 (Nat.zero_le N) x hx
    have hinv_ge : (2 : ℝ)⁻¹ ^ N ≤ (1 + Λ * μ * ρ)⁻¹ ^ N :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ h1pos (by linarith)) N
    have h1le : 1 ≤ C * (1 + Λ * μ * ρ)⁻¹ ^ N := by
      calc (1 : ℝ) = (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N := by
            rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        _ ≤ (2 : ℝ) ^ N * (1 + Λ * μ * ρ)⁻¹ ^ N := by gcongr
        _ ≤ ((2 : ℝ) ^ N * B₁ ^ N) * (1 + Λ * μ * ρ)⁻¹ ^ N := by
            gcongr; exact le_mul_of_one_le_right (by positivity) hBN_ge
    calc ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖
        ≤ 1 * (A_a * volume.real (tsupport a)) := by linarith
      _ ≤ (C * (1 + Λ * μ * ρ)⁻¹ ^ N) * (A_a * volume.real (tsupport a)) :=
          mul_le_mul_of_nonneg_right h1le (by positivity)
      _ = C * A_a * volume.real (tsupport a) * (1 + Λ * μ * ρ)⁻¹ ^ N := by ring
  · push Not at hlow
    have hgrad_nz : ∀ x ∈ tsupport a, phaseGrad φ x ≠ 0 := fun x hx ↦ by
      rw [← norm_ne_zero_iff, norm_phaseGrad]; exact (hμ.trans_le (hgrad x hx)).ne'
    rw [integral_exp_mul_eq_iterate_nonStationaryStep hcpt hU hsupp hφ ha hΛ.ne' hgrad_nz]
    let aN := (nonStationaryStep φ Λ)^[N] a
    have haN_cont : Continuous aN := by
      simpa only [Nat.sub_self] using
        (contDiff_iterate_nonStationaryStep hU hφ Λ ha hsupp hgrad_nz N le_rfl).continuous
    have haN_bd : ∀ x ∈ tsupport a, ‖aN x‖ ≤ B₁ ^ N * A_a * (Λ * μ * ρ)⁻¹ ^ N := fun x hx ↦ by
      have h := norm_iteratedFDeriv_iterate_nonStationaryStep_le hA_φ hΛ hμ hρ hA_a hU hsupp
        hφ ha hgrad hdφ' hda' N le_rfl 0 (by simp) x hx
      rw [norm_iteratedFDeriv_zero, Nat.add_zero] at h
      exact h.trans_eq (by rw [mul_inv, inv_pow]; ring)
    have hL1 := norm_integral_exp_mul_le_of_tsupport_subset (φ := φ) (Λ := Λ) haN_cont hcpt
      (isClosed_tsupport a) (tsupport_iterate_nonStationaryStep_subset φ Λ a N) haN_bd
    have hinv_le : (Λ * μ * ρ)⁻¹ ^ N ≤ (2 : ℝ) ^ N * (1 + Λ * μ * ρ)⁻¹ ^ N := by
      have hbase : (Λ * μ * ρ)⁻¹ ≤ 2 * (1 + Λ * μ * ρ)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) h1pos]; linarith
      exact (pow_le_pow_left₀ (by positivity) hbase N).trans_eq (mul_pow _ _ N)
    calc ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * aN x‖
        ≤ (B₁ ^ N * A_a * (Λ * μ * ρ)⁻¹ ^ N) * volume.real (tsupport a) := hL1
      _ ≤ (B₁ ^ N * A_a * ((2 : ℝ) ^ N * (1 + Λ * μ * ρ)⁻¹ ^ N)) * volume.real (tsupport a) := by
          gcongr
      _ = C * A_a * volume.real (tsupport a) * (1 + Λ * μ * ρ)⁻¹ ^ N := by simp only [C]; ring

end NonStationaryPhase

/-! ### 5. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

private lemma integral_unit_bump_pos :
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), χ x := by
  intro χ
  let E := EuclideanSpace ℝ (Fin 2)
  have hint : Integrable (χ : E → ℝ) :=
    (χ.contDiff (n := 1)).continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hball : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : E) one_pos).ne'
      measure_closedBall_lt_top.ne
  calc 0 < volume.real (Metric.closedBall (0 : E) 1) := hball
    _ = ∫ x, (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]
    _ ≤ ∫ x : E, χ x := by
        refine integral_mono
          ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall) hint fun x ↦ ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E) 1
        · simp [indicator_of_mem hx, χ.one_of_mem_closedBall hx]
        · simp [indicator_of_notMem hx, χ.nonneg]

/-- **Positive witness for the 1D half-line Sobolev inequality**: there exists a smooth compactly
supported function $f : \mathbb{R} \to \mathbb{C}$ with $\mathrm{supp}(f) \subseteq (0, \infty)$
attaining $\|f(2)\| = 1$ and $\int_{(0, \infty)} \|f'(s)\| \|f(s)\|\,ds \ge 1 / 2 > 0$. -/
theorem exists_sobolev_halfLine_witness :
    ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioi (0 : ℝ) ∧
      ‖f 2‖ = 1 ∧ 1 / 2 ≤ ∫ s in Set.Ioi (0 : ℝ), ‖deriv f s‖ * ‖f s‖ := by
  let χ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun x ↦ (χ x : ℂ)
  have hf_cd : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := 1))
  have hf_cpt : HasCompactSupport f := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_supp : tsupport f ⊆ Set.Ioi (0 : ℝ) := by
    refine (tsupport_comp_subset Complex.ofReal_zero χ).trans ?_
    rw [χ.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    exact Set.mem_Ioi.mpr (by linarith [abs_le.mp hx])
  have hf2 : ‖f 2‖ = 1 := by
    simp [f, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  have hsob := sq_norm_le_two_mul_integral_deriv_mul_of_hasCompactSupport
    hf_cd hf_cpt hf_supp (t := 2) (by norm_num)
  rw [hf2, one_pow] at hsob
  exact ⟨f, hf_cd, hf_cpt, hf_supp, hf2, by linarith⟩

/-- **Positive witness for the vector-valued Cotlar–Stein lemma on $\mathbb{C}^2$**: orthogonal
coordinate projections $T_0, T_1$ on `EuclideanSpace ℂ (Fin 2)` satisfy the geometric
almost-orthogonality hypothesis with $C = 1, r = 0$ and achieve equality
$\sum_{k \in \mathbb{Z}} \|T_k f\|^2 = 2 = \|f\|^2 > 0$ on $f = (1, 1)$. -/
theorem exists_cotlarStein_orthogonal_witness :
    ∃ (T : ℤ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (f : EuclideanSpace ℂ (Fin 2)),
      (∀ k : ℤ, ‖T k‖ ≤ 1) ∧
      (∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ 1 * (0 : ℝ) ^ (k₁ - k₂).natAbs) ∧
      0 < ‖T 0 f‖ ∧ 0 < ‖T 1 f‖ ∧
      (∑' k : ℤ, ‖T k f‖ ^ 2) = 2 ∧ ‖f‖ ^ 2 = 2 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let P : Fin 2 → E →L[ℂ] E := fun j ↦
    ContinuousLinearMap.smulRight (EuclideanSpace.proj j : E →L[ℂ] ℂ)
      (EuclideanSpace.single j (1 : ℂ))
  have hP_apply : ∀ (j : Fin 2) (x : E) (i : Fin 2),
      P j x i = if i = j then x j else 0 := fun j x i ↦ by
    fin_cases j <;> fin_cases i <;> simp [E, P]
  have hP_norm : ∀ j : Fin 2, ‖P j‖ ≤ 1 := fun j ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_le_sum fun i _ ↦ ?_
      rw [hP_apply]
      split_ifs with hij
      · subst hij; exact le_rfl
      · simp
  have hP_adj : ∀ j : Fin 2, (P j)† = P j := fun j ↦ by
    symm
    rw [eq_adjoint_iff]
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases j <;> simp [hP_apply, RCLike.inner_apply, mul_comm]
  let T : ℤ → E →L[ℂ] E := fun k ↦ if k = 0 then P 0 else if k = 1 then P 1 else 0
  have hT_adj : ∀ k : ℤ, (T k)† = T k := fun k ↦ by
    simp only [T]
    split_ifs
    · exact hP_adj 0
    · exact hP_adj 1
    · simp
  have hT_norm : ∀ k : ℤ, ‖T k‖ ≤ 1 := fun k ↦ by
    simp only [T]; split_ifs; exacts [hP_norm 0, hP_norm 1, by simp]
  have hTT : ∀ k₁ k₂ : ℤ, ‖T k₁ ∘L (T k₂)†‖ ≤ 1 * (0 : ℝ) ^ (k₁ - k₂).natAbs := fun k₁ k₂ ↦ by
    by_cases hne : k₁ = k₂
    · subst hne
      simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one]
      refine (opNorm_comp_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hT_norm k₁)).trans (hT_norm k₁)
    · have hcomp0 : T k₁ ∘L (T k₂)† = 0 := by
        rw [hT_adj]
        ext x i
        simp only [T, ContinuousLinearMap.comp_apply]
        split_ifs <;> first | exact absurd (by omega) hne | simp [hP_apply, E, zero_apply]
      rw [hcomp0, norm_zero]; positivity
  let f : E := WithLp.toLp 2 ![1, 1]
  have hf_norm : ‖f‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f]; norm_num
  have hT0f : ‖T 0 f‖ ^ 2 = 1 := by
    have h0 : T 0 f = P 0 f := by simp [T]
    rw [h0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hP_apply, hP_apply]
    simp [f]
  have hT1f : ‖T 1 f‖ ^ 2 = 1 := by
    have h1 : T 1 f = P 1 f := by simp [T]
    rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hP_apply, hP_apply]
    simp [f]
  have htsum : (∑' k : ℤ, ‖T k f‖ ^ 2) = 2 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair zero_ne_one, hT0f, hT1f]; norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [T, hk.1, hk.2]
  exact ⟨T, f, hT_norm, hTT, by nlinarith [norm_nonneg (T 0 f), hT0f],
    by nlinarith [norm_nonneg (T 1 f), hT1f], htsum, hf_norm⟩

/-- **Positive witness for multidimensional non-stationary phase on $\mathbb{R}^2$**: for the linear
phase $\varphi(x) = \langle e_1, x \rangle$ on `EuclideanSpace ℝ (Fin 2)` and a smooth bump
amplitude $a \neq 0$, the integral $\int_{\mathbb{R}^2} e^{2\pi i \Lambda \varphi(x)} a(x)\,dx$
exhibits $O((1 + \Lambda)^{-N})$ decay for every $N \in \mathbb{N}$ while $\int \|a\| > 0$. -/
theorem exists_nonStationaryPhase_linear_witness (N : ℕ) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℂ) (C : ℝ),
      ContDiff ℝ (N + 1) φ ∧ ContDiff ℝ N a ∧ HasCompactSupport a ∧
      (∀ x, 1 ≤ ‖fderiv ℝ φ x‖) ∧ 0 < ∫ x, ‖a x‖ ∧ 0 < C ∧
      ∀ Λ : ℝ, 0 < Λ →
        ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖ ≤
          C * (1 + Λ) ^ (-(N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  let L : E →L[ℝ] ℝ := innerSL ℝ e₀
  have hL_norm : ‖L‖ = 1 := by
    apply le_antisymm
    · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa only [L, innerSL_apply_apply, he₀, one_mul, Real.norm_eq_abs] using
        abs_real_inner_le_norm e₀ x
    · have h1 : ‖L e₀‖ ≤ ‖L‖ * ‖e₀‖ := L.le_opNorm e₀
      have hLe₀ : L e₀ = 1 := by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, he₀, one_pow]
      rwa [hLe₀, he₀, norm_one, mul_one] at h1
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : E → ℂ := fun x ↦ (χ x : ℂ)
  have ha_cd : ContDiff ℝ N a := Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := N))
  have ha_cpt : HasCompactSupport a := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨A_a, hA_a0, hA_a⟩ := ha_cpt.exists_bound_iteratedFDeriv_of_contDiff ha_cd
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_nonStationaryPhase_bound 2 N (le_refl (0 : ℝ))
  have ha_pos : 0 < ∫ x, ‖a x‖ := by
    have hnorm_a : (fun x ↦ ‖a x‖) = χ := by
      ext x; simp [a, Real.norm_of_nonneg χ.nonneg]
    rw [hnorm_a]
    exact integral_unit_bump_pos
  let C : ℝ := C₀ * (A_a + 1) * (volume.real (tsupport a) + 1)
  refine ⟨L, a, C, L.contDiff, ha_cd, ha_cpt, fun x ↦ by rw [L.fderiv, hL_norm],
    ha_pos, by positivity, fun Λ hΛ ↦ ?_⟩
  have hbd := hC₀ hΛ one_pos one_pos hA_a0 isOpen_univ ha_cpt (subset_univ _)
    L.contDiff.contDiffOn ha_cd (fun x _ ↦ by rw [L.fderiv, hL_norm])
    (fun k hk1 _ x _ ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [show j + 1 + 1 = j + 2 by omega, L.iteratedFDeriv_add_two]; simp)
    (fun k hkN x _ ↦ by rw [Real.one_rpow, mul_one]; exact hA_a k hkN x)
  simp only [mul_one] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
  simp only [C]
  gcongr <;> linarith [ENNReal.toReal_nonneg (a := volume (tsupport a))]

/-- **Stationary-phase sharpness witness on $\mathbb{R}^2$**: when the non-stationarity condition
$\|D\varphi\| \ge \mu > 0$ is dropped by taking the stationary phase $\varphi = 0$, there exists a
smooth compactly supported amplitude $a$ on `EuclideanSpace ℝ (Fin 2)` whose oscillatory integral
has constant strictly positive modulus $M > 0$ for all $\Lambda \in \mathbb{R}$, refuting
$O((1 + \Lambda)^{-N})$ decay for every $N \ge 1$. -/
theorem exists_stationaryPhase_no_decay :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2) → ℂ) (M : ℝ),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ 0 < M ∧
      (∀ Λ : ℝ, ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖ = M) ∧
      ∀ N : ℕ, 1 ≤ N → ¬∃ C : ℝ, ∀ Λ : ℝ, 0 < Λ →
        ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖ ≤
          C * (1 + Λ) ^ (-(N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let φ : E → ℝ := fun _ ↦ 0
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : E → ℂ := fun x ↦ (χ x : ℂ)
  let M : ℝ := ∫ x : E, χ x
  have hM_pos : 0 < M := integral_unit_bump_pos
  have hconst : ∀ Λ : ℝ,
      ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * Λ * φ x) * a x‖ = M := fun Λ ↦ by
    simp only [φ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, a]
    have hint_eq : (∫ x : E, (χ x : ℂ)) = ((∫ x : E, χ x : ℝ) : ℂ) := integral_ofReal
    rw [hint_eq, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  refine ⟨φ, a, M, contDiff_const (c := (0 : ℝ)),
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞))),
    χ.hasCompactSupport.comp_left Complex.ofReal_zero, hM_pos, hconst, ?_⟩
  intro N hN ⟨C, hC⟩
  let Λ₀ : ℝ := max 1 (2 * |C| / M)
  have hbd := hC Λ₀ (zero_lt_one.trans_le (le_max_left _ _))
  rw [hconst Λ₀] at hbd
  have h1pos : 0 < 1 + Λ₀ := by linarith [zero_lt_one.trans_le (le_max_left 1 (2 * |C| / M))]
  have hrpow_le : (1 + Λ₀) ^ (-(N : ℝ)) ≤ (1 + Λ₀)⁻¹ := by
    rw [Real.rpow_neg h1pos.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [le_max_left 1 (2 * |C| / M)]))
      (Nat.one_le_iff_ne_zero.mp hN)
  have hCle : C * (1 + Λ₀) ^ (-(N : ℝ)) ≤ |C| * (1 + Λ₀)⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h1pos.le _)).trans
      (mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg C))
  have hlt : |C| * (1 + Λ₀)⁻¹ < M := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h1pos]
    have hmul : 2 * |C| ≤ Λ₀ * M := (div_le_iff₀ hM_pos).mp (le_max_right _ _)
    nlinarith [abs_nonneg C]
  linarith

end Witnesses

end Fourier

end
