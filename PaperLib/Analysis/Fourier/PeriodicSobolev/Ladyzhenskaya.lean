module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings

import PaperLib.Analysis.Sobolev.TorusChannel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Periodic 2D and 3D Ladyzhenskaya Inequalities

This module establishes the 2D and 3D periodic Ladyzhenskaya $L^4$ interpolation inequalities on
`UnitAddTorus.PeriodicSobolev d L 1` ($H^1_{\mathrm{per}}([0, L]^d)$) with respect to the scaled
periodic box measure `UnitAddTorus.periodicBoxMeasure d L` and spectral Dirichlet energy
`UnitAddTorus.periodicGradEnergy d L u` ($L > 0$), together with zero-mean variants via the
periodic Poincaré inequality and concrete nontriviality and sharpness witnesses.

## Main declarations

* `UnitAddTorus.PeriodicSobolev.memLp_four_two`: $H^1_{\mathrm{per}}([0, L]^2) \hookrightarrow
  L^4([0, L]^2)$ membership.
* `UnitAddTorus.PeriodicSobolev.integral_pow_four_le_two`: 2D periodic Ladyzhenskaya inequality
  $\int u^4 \le L^{-2} \|u\|_{L^2}^4 + 8 \|u\|_{L^2}^2 \int |\nabla u|^2$.
* `UnitAddTorus.PeriodicSobolev.integral_pow_four_le_of_zeroMean_two`: zero-mean 2D periodic
  Ladyzhenskaya inequality $\int u^4 \le ((2\pi)^{-2} + 8) \|u\|_{L^2}^2 \int |\nabla u|^2$.
* `UnitAddTorus.PeriodicSobolev.eLpNorm_four_le_two`: `eLpNorm` form of the 2D periodic
  Ladyzhenskaya inequality.
* `UnitAddTorus.PeriodicSobolev.memLp_four_of_le_three`: $H^1_{\mathrm{per}}([0, L]^d)
  \hookrightarrow L^4([0, L]^d)$ membership for all $d \le 3$.
* `UnitAddTorus.PeriodicSobolev.exists_integral_pow_four_le_periodicSobolev_one`: 3D (and
  $d \le 3$) Ladyzhenskaya inequality $\int u^4 \le C \|u\|_{L^2} \|u\|_{H^1}^3$.
* `UnitAddTorus.PeriodicSobolev.exists_integral_pow_four_le_of_zeroMean_three`: zero-mean 3D
  Ladyzhenskaya inequality $\int u^4 \le C \|u\|_{L^2} (\int |\nabla u|^2)^{3/2}$.
* `UnitAddTorus.PeriodicSobolev.exists_nontrivial_ladyzhenskaya_witness_two`,
  `UnitAddTorus.PeriodicSobolev.exists_nontrivial_ladyzhenskaya_witness_three`,
  `UnitAddTorus.PeriodicSobolev.exists_const_eq_ladyzhenskaya_two`: non-vacuity cosine-mode
  witnesses in dimensions $2$ and $3$ and constant-function equality witness in dimension $2$.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace UnitAddTorus

namespace PeriodicSobolev

/-! ### 1. Finite Trigonometric Polynomials and Torus Calculus Helpers -/

section TrigPolyHelpers

private theorem pow_four_nonneg (r : ℝ) : 0 ≤ r ^ 4 := by
  have hsq : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith

private theorem enorm_rpow_four_eq_ofReal (r : ℝ) : ‖r‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (r ^ 4) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
    _ = (r ^ 2) ^ 2 := by rw [hsq]
    _ = r ^ 4 := by ring

private theorem ne_neg_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem mem_symmClosure_iff {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private theorem torusCoeff_realMode {d : ℕ} (c s : ℝ) (k n : Fin d → ℤ) :
    let f : UnitAddTorus (Fin d) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin d)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private theorem torusCoeff_finset_realTrigSum {d : ℕ} (T : Finset (Fin d → ℤ))
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin d → ℤ) :
    let F : UnitAddTorus (Fin d) → ℝ := fun z ↦
      ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)
    torusCosCoeff F n = (if n ∈ T then c n else 0) ∧
    torusSinCoeff F n = (if n ∈ T then s n else 0) := by
  intro F
  have hmode (k : Fin d → ℤ) : Continuous fun z : UnitAddTorus (Fin d) ↦
      c k * (mFourier k z).re - s k * (mFourier k z).im := by fun_prop
  have hhs0 : s 0 = 0 := by have := hs 0; simp at this; linarith
  have hpair_sub (hnT : n ∈ T) : ({n, -n} : Finset (Fin d → ℤ)) ⊆ T := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl; exacts [hnT, (hT n).2 hnT]
  constructor
  · have hsum : torusCosCoeff F n = ∑ k ∈ T,
        torusCosCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusCosCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_re.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).1]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp
      · have hne := ne_neg_of_ne_zero hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]; simp [hn0, hne, hc n]
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]
  · have hsum : torusSinCoeff F n = ∑ k ∈ T,
        torusSinCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusSinCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_im.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).2]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp [hhs0]
      · have hne := ne_neg_of_ne_zero hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]; simp [hn0, hne, hs n]
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]

private def trigPolyTorus {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) : C(UnitAddTorus (Fin d), ℝ) :=
  ⟨fun z ↦ ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im),
    by fun_prop⟩

private theorem freqTrunc_ae_eq_trigPolyTorus {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L 1) :
    ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      trigPolyTorus S u := by
  have hmem : MemLp (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) :=
    (trigPolyTorus S u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have heq : (freqTrunc S u).val = hmem.toLp (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        torusCosCoeff_freqTrunc]
      exact (torusCoeff_finset_realTrigSum (S ∪ S.image Neg.neg) (mem_symmClosure_iff S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).1.symm
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        torusSinCoeff_freqTrunc]
      exact (torusCoeff_finset_realTrigSum (S ∪ S.image Neg.neg) (mem_symmClosure_iff S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).2.symm
  rw [heq]; exact hmem.coeFn_toLp

private theorem contDiff_torusLift_trigPolyTorus {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) :
    ContDiff ℝ 1
      (TauCeti.UnitAddTorus.torusLift (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ)) := by
  have hEq :
      TauCeti.UnitAddTorus.torusLift (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) =
        fun y ↦ ∑ k ∈ S ∪ S.image Neg.neg,
          (torusCosCoeff u.val k * Real.cos (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j) -
            torusSinCoeff u.val k * Real.sin (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j)) := by
    funext y
    rw [TauCeti.UnitAddTorus.torusLift_apply]
    change ∑ k ∈ S ∪ S.image Neg.neg, _ = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * ↑Real.pi * I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) =
        ((2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j : ℝ) : ℂ) * I := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
  rw [hEq]
  refine ContDiff.sum fun k _ ↦ ?_
  have hlin : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦
      2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j) :=
    contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff)
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).sub
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

private theorem torusPartDeriv_trigPolyTorus {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) (i : Fin d) (z : UnitAddTorus (Fin d)) :
    TauCeti.UnitAddTorus.torusPartDeriv (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) i z =
      ∑ k ∈ S ∪ S.image Neg.neg,
        ((-(2 * Real.pi * (k i : ℝ)) * torusSinCoeff u.val k) * (mFourier k z).re -
          ((2 * Real.pi * (k i : ℝ)) * torusCosCoeff u.val k) * (mFourier k z).im) := by
  rw [TauCeti.UnitAddTorus.torusPartDeriv_apply]
  have hterm (k : Fin d → ℤ) :
      HasDerivAt
        (fun s : ℝ ↦
          torusCosCoeff u.val k * (mFourier k (z + Pi.single i (s : UnitAddCircle))).re -
            torusSinCoeff u.val k * (mFourier k (z + Pi.single i (s : UnitAddCircle))).im)
        ((-(2 * Real.pi * (k i : ℝ)) * torusSinCoeff u.val k) * (mFourier k z).re -
          ((2 * Real.pi * (k i : ℝ)) * torusCosCoeff u.val k) * (mFourier k z).im) 0 := by
    let α : ℂ := ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I
    have hfun_m : (fun s : ℝ ↦ mFourier k (z + Pi.single i (s : UnitAddCircle))) =
        fun s : ℝ ↦ mFourier k z * cexp (α * (s : ℂ)) := by
      funext s
      rw [UnitAddTorus.mFourier_apply_add]
      have hsingle : (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin d)) =
          fun j ↦ (((Pi.single i s : Fin d → ℝ) j : ℝ) : UnitAddCircle) := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hsingle, TauCeti.UnitAddTorus.mFourier_coe_apply]
      congr 1; congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [Pi.single_eq_same, α]; push_cast; ring
    have hcoe : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α 0 := by
      simpa using hcoe.const_mul α
    have h2 : HasDerivAt (fun s : ℝ ↦ cexp (α * (s : ℂ)))
        (cexp (α * ((0 : ℝ) : ℂ)) * α) 0 :=
      (HasDerivAt.cexp h1).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ mFourier k z * cexp (α * (s : ℂ)))
        (mFourier k z * α) 0 := by
      simpa using h2.const_mul (mFourier k z)
    rw [← hfun_m] at hexp
    have hre : HasDerivAt
        (fun s : ℝ ↦ torusCosCoeff u.val k *
          (mFourier k (z + Pi.single i (s : UnitAddCircle))).re)
        (torusCosCoeff u.val k * (mFourier k z * α).re) 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).const_mul (torusCosCoeff u.val k)
    have him : HasDerivAt
        (fun s : ℝ ↦ torusSinCoeff u.val k *
          (mFourier k (z + Pi.single i (s : UnitAddCircle))).im)
        (torusSinCoeff u.val k * (mFourier k z * α).im) 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).const_mul (torusSinCoeff u.val k)
    have hsub := hre.sub him
    refine hsub.congr_deriv ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, α]
    ring
  exact (HasDerivAt.fun_sum fun k _ ↦ hterm k).deriv

end TrigPolyHelpers

/-! ### 2. 2D Periodic Ladyzhenskaya Inequalities -/

section TwoDimensional

private theorem integral_pow_four_le_of_contDiff_two {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) :
    ∫ z : UnitAddTorus (Fin 2), g z ^ 4 ≤
      (∫ z : UnitAddTorus (Fin 2), g z ^ 2) ^ 2 +
        8 * (∫ z : UnitAddTorus (Fin 2), g z ^ 2) *
          ∫ z : UnitAddTorus (Fin 2),
            ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2 := by
  have hg_cont : Continuous g := TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg
  have hd0_cont : Continuous (TauCeti.UnitAddTorus.torusPartDeriv g 0) :=
    TauCeti.UnitAddTorus.continuous_torusPartDeriv hg 0
  have hd1_cont : Continuous (TauCeti.UnitAddTorus.torusPartDeriv g 1) :=
    TauCeti.UnitAddTorus.continuous_torusPartDeriv hg 1
  have hg2_diff : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ g z * g z) := by
    rw [show TauCeti.UnitAddTorus.torusLift (fun z ↦ g z * g z) =
        fun y ↦ TauCeti.UnitAddTorus.torusLift g y * TauCeti.UnitAddTorus.torusLift g y from
      funext fun y ↦ by simp only [TauCeti.UnitAddTorus.torusLift_apply]]
    exact hg.mul hg
  have hsp :=
    TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sq_integral_sum_abs_torusPartDeriv_two
      hg2_diff
  let I2 : ℝ := ∫ z : UnitAddTorus (Fin 2), g z ^ 2
  have hlhs : ∫ z : UnitAddTorus (Fin 2), ((g z * g z) - ∫ y, g y * g y) ^ 2 =
      (∫ z : UnitAddTorus (Fin 2), g z ^ 4) - I2 ^ 2 := by
    have hfun : (fun z : UnitAddTorus (Fin 2) ↦ ((g z * g z) - ∫ y, g y * g y) ^ 2) =
        fun z ↦ g z ^ 4 - 2 * I2 * g z ^ 2 + I2 ^ 2 := by
      funext z; simp only [I2, sq]; ring
    have h4_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦ g z ^ 4) volume :=
      (hg_cont.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦ 2 * I2 * g z ^ 2) volume :=
      (continuous_const.mul (hg_cont.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hfun,
      integral_add (f := fun z ↦ g z ^ 4 - 2 * I2 * g z ^ 2) (g := fun _ ↦ I2 ^ 2)
        (h4_int.sub h2_int) (integrable_const _),
      integral_sub (f := fun z ↦ g z ^ 4) (g := fun z ↦ 2 * I2 * g z ^ 2) h4_int h2_int,
      integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (∫ z, g z ^ 4) - 2 * I2 * I2 + I2 ^ 2 = _
    ring
  have hderiv_mul (i : Fin 2) (z : UnitAddTorus (Fin 2)) :
      |TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ g w * g w) i z| =
        2 * |g z| * |TauCeti.UnitAddTorus.torusPartDeriv g i z| := by
    rw [TauCeti.UnitAddTorus.torusPartDeriv_mul hg hg i z,
      show TauCeti.UnitAddTorus.torusPartDeriv g i z * g z +
          g z * TauCeti.UnitAddTorus.torusPartDeriv g i z =
        2 * g z * TauCeti.UnitAddTorus.torusPartDeriv g i z by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf_mem : MemLp (fun z : UnitAddTorus (Fin 2) ↦ 2 * |g z|) 2 volume :=
    (continuous_const.mul hg_cont.abs).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hh_mem : MemLp (fun z : UnitAddTorus (Fin 2) ↦
      |TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
        |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|) 2 volume :=
    (hd0_cont.abs.add hd1_cont.abs).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hh_mem
  have hrhs_eq :
      (∫ z : UnitAddTorus (Fin 2),
          |TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ g w * g w) 0 z| +
            |TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ g w * g w) 1 z|) ^ 2 =
        (∫ z : UnitAddTorus (Fin 2), (2 * |g z|) *
          (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
            |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|)) ^ 2 := by
    congr 2; funext z; rw [hderiv_mul 0 z, hderiv_mul 1 z]; ring
  have h2_sq : ∫ z : UnitAddTorus (Fin 2), (2 * |g z|) ^ 2 = 4 * I2 := by
    rw [show (fun z : UnitAddTorus (Fin 2) ↦ (2 * |g z|) ^ 2) = fun z ↦ 4 * g z ^ 2 from
        funext fun z ↦ by rw [mul_pow, sq_abs]; norm_num,
      integral_const_mul]
  have hgrad_sq :
      ∫ z : UnitAddTorus (Fin 2),
          (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
            |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|) ^ 2 ≤
        2 * ∫ z : UnitAddTorus (Fin 2),
          ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2 := by
    rw [← integral_const_mul]
    have hcont_rhs : Continuous fun z : UnitAddTorus (Fin 2) ↦
        2 * ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (TauCeti.UnitAddTorus.continuous_torusPartDeriv hg i).pow 2)
    have h_int_rhs : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        2 * ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2) :=
      hcont_rhs.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine integral_mono
      (((hd0_cont.abs.add hd1_cont.abs).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      h_int_rhs
      fun z ↦ ?_
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| -
        |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|),
      sq_abs (TauCeti.UnitAddTorus.torusPartDeriv g 0 z),
      sq_abs (TauCeti.UnitAddTorus.torusPartDeriv g 1 z)]
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hlhs, hrhs_eq] at hsp
  have h4I2 : 0 ≤ 4 * I2 := by positivity
  have hbound :
      (∫ z : UnitAddTorus (Fin 2), (2 * |g z|) *
          (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
            |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|)) ^ 2 ≤
        8 * I2 * ∫ z : UnitAddTorus (Fin 2),
          ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2 := by
    calc
      (∫ z : UnitAddTorus (Fin 2), (2 * |g z|) *
          (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
            |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|)) ^ 2
          ≤ (∫ z : UnitAddTorus (Fin 2), (2 * |g z|) ^ 2) *
              ∫ z : UnitAddTorus (Fin 2),
                (|TauCeti.UnitAddTorus.torusPartDeriv g 0 z| +
                  |TauCeti.UnitAddTorus.torusPartDeriv g 1 z|) ^ 2 := hcs
      _ ≤ (4 * I2) * (2 * ∫ z : UnitAddTorus (Fin 2),
            ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2) := by
          rw [h2_sq]; exact mul_le_mul_of_nonneg_left hgrad_sq h4I2
      _ = 8 * I2 * ∫ z : UnitAddTorus (Fin 2),
            ∑ i : Fin 2, TauCeti.UnitAddTorus.torusPartDeriv g i z ^ 2 := by ring
  linarith [hsp.trans hbound]

private theorem integral_trigPolyTorus_sq {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L 1) :
    ∫ z : UnitAddTorus (Fin d), (trigPolyTorus S u z) ^ 2 =
      (L ^ d)⁻¹ * ‖toL2 (freqTrunc S u)‖ ^ 2 := by
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hbox : ∫ z : UnitAddTorus (Fin d), (trigPolyTorus S u z) ^ 2 ∂(periodicBoxMeasure d L) =
      ‖toL2 (freqTrunc S u)‖ ^ 2 := by
    rw [toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((freqTrunc_ae_eq_trigPolyTorus S u).mono fun z hz ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
    change (trigPolyTorus S u z) * (trigPolyTorus S u z) =
      ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) z *
        ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) z
    rw [hz]
  rw [integral_periodicBoxMeasure_real hL.out.le] at hbox
  rw [← hbox, inv_mul_cancel_left₀ hLd_pos.ne']

private theorem integral_sum_torusPartDeriv_trigPolyTorus_sq_two {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin 2 → ℤ)) (u : PeriodicSobolev 2 L 1) :
    ∫ z : UnitAddTorus (Fin 2),
        ∑ i : Fin 2,
          TauCeti.UnitAddTorus.torusPartDeriv
            (trigPolyTorus S u : UnitAddTorus (Fin 2) → ℝ) i z ^ 2 =
      periodicGradEnergy 2 L (freqTrunc S u) := by
  let T : Finset (Fin 2 → ℤ) := S ∪ S.image Neg.neg
  have hint_i (i : Fin 2) :
      Integrable (fun z : UnitAddTorus (Fin 2) ↦
        TauCeti.UnitAddTorus.torusPartDeriv
          (trigPolyTorus S u : UnitAddTorus (Fin 2) → ℝ) i z ^ 2) :=
    ((TauCeti.UnitAddTorus.continuous_torusPartDeriv
      (contDiff_torusLift_trigPolyTorus S u) i).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin 2) :
      ∫ z : UnitAddTorus (Fin 2),
          TauCeti.UnitAddTorus.torusPartDeriv
            (trigPolyTorus S u : UnitAddTorus (Fin 2) → ℝ) i z ^ 2 =
        ∑ k ∈ T, (2 * Real.pi * (k i : ℝ)) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
    let c' : (Fin 2 → ℤ) → ℝ := fun k ↦ -(2 * Real.pi * (k i : ℝ)) * torusSinCoeff u.val k
    let s' : (Fin 2 → ℤ) → ℝ := fun k ↦ (2 * Real.pi * (k i : ℝ)) * torusCosCoeff u.val k
    let D : C(UnitAddTorus (Fin 2), ℝ) :=
      ⟨TauCeti.UnitAddTorus.torusPartDeriv (trigPolyTorus S u : UnitAddTorus (Fin 2) → ℝ) i,
        TauCeti.UnitAddTorus.continuous_torusPartDeriv (contDiff_torusLift_trigPolyTorus S u) i⟩
    have hmem : MemLp (D : UnitAddTorus (Fin 2) → ℝ) 2 volume :=
      D.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
    let G : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hmem.toLp D
    have hnorm : ∫ z, D z ^ 2 = ‖G‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun z hz ↦ by
        simp only [RCLike.inner_apply, conj_trivial, sq]; change D z * D z = G z * G z; rw [hz])
    have hcoeff (n : Fin 2 → ℤ) :
        torusCosCoeff G n = (if n ∈ T then c' n else 0) ∧
        torusSinCoeff G n = (if n ∈ T then s' n else 0) := by
      rw [torusCosCoeff_congr_ae hmem.coeFn_toLp, torusSinCoeff_congr_ae hmem.coeFn_toLp]
      have hDeq : (D : UnitAddTorus (Fin 2) → ℝ) =
          fun z ↦ ∑ k ∈ T, (c' k * (mFourier k z).re - s' k * (mFourier k z).im) :=
        funext (torusPartDeriv_trigPolyTorus S u i)
      rw [hDeq]
      exact torusCoeff_finset_realTrigSum T (mem_symmClosure_iff S) c' s'
        (fun k ↦ by simp [c', torusSinCoeff_neg])
        (fun k ↦ by simp [s', torusCosCoeff_neg]) n
    change ∫ z, D z ^ 2 = _
    rw [hnorm, ← (hasSum_norm_sq_torusCoeff G).tsum_eq,
      tsum_eq_sum (s := T) fun k hk ↦ by rw [(hcoeff k).1, (hcoeff k).2]; simp [hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(hcoeff k).1, (hcoeff k).2]
    simp only [hk, ↓reduceIte, c', s', Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm, periodicGradEnergy_def,
    tsum_eq_sum (s := T) fun k hk ↦ by
      simp [torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, T, hk]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, periodicFreqSq_def]
  simp only [T, hk, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL_ne : L ≠ 0 := hL.out.ne'
  field_simp [hL_ne]

private theorem integral_trigPolyTorus_pow_four_le_two {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin 2 → ℤ)) (u : PeriodicSobolev 2 L 1) :
    ∫ z : UnitAddTorus (Fin 2), (trigPolyTorus S u z) ^ 4 ∂(periodicBoxMeasure 2 L) ≤
      L⁻¹ ^ 2 * ‖toL2 (freqTrunc S u)‖ ^ 4 +
        8 * ‖toL2 (freqTrunc S u)‖ ^ 2 * periodicGradEnergy 2 L (freqTrunc S u) := by
  have hunit := integral_pow_four_le_of_contDiff_two (contDiff_torusLift_trigPolyTorus S u)
  rw [integral_trigPolyTorus_sq S u, integral_sum_torusPartDeriv_trigPolyTorus_sq_two S u] at hunit
  have hbox : ∫ z : UnitAddTorus (Fin 2), (trigPolyTorus S u z) ^ 4 ∂(periodicBoxMeasure 2 L) =
      L ^ 2 * ∫ z : UnitAddTorus (Fin 2), (trigPolyTorus S u z) ^ 4 :=
    integral_periodicBoxMeasure_real hL.out.le _
  rw [hbox]
  have hmul := mul_le_mul_of_nonneg_left hunit (pow_nonneg hL.out.le 2)
  refine hmul.trans_eq ?_
  have hL_ne : L ≠ 0 := hL.out.ne'
  field_simp [hL_ne]

private theorem periodicGradEnergy_continuous {d : ℕ} {L : ℝ} [Fact (0 < L)] :
    Continuous (periodicGradEnergy d L) := by
  rw [show periodicGradEnergy d L = fun u : PeriodicSobolev d L 1 ↦ ‖u‖ ^ 2 - ‖toL2 u‖ ^ 2 from
    funext fun u ↦ by linarith [norm_sq_one_eq_L2_add_periodicGradEnergy u]]
  exact (continuous_norm.pow 2).sub ((continuous_norm.comp toL2.continuous).pow 2)

private theorem lintegral_pow_four_le_two {L : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev 2 L 1) :
    ∫⁻ x : UnitAddTorus (Fin 2), ‖(u.val : UnitAddTorus (Fin 2) → ℝ) x‖ₑ ^ (4 : ℝ)
        ∂(periodicBoxMeasure 2 L) ≤
      ENNReal.ofReal
        (L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u) := by
  have hex : ∀ n : ℕ, ∃ S : Finset (Fin 2 → ℤ), dist (freqTrunc S u) u < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 (tendsto_freqTrunc u) (1 / ((n : ℝ) + 1))
        (by positivity)
      exact ⟨S₀, hS₀ S₀ le_rfl⟩
  choose S hS_dist using hex
  have hS : Tendsto (fun n ↦ freqTrunc (S n) u) atTop (𝓝 u) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
      ⟨N, fun n hn ↦ lt_trans (hS_dist n) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
        hN)⟩
  have hL2_tend : Tendsto (fun n ↦ eLpNorm
      (((freqTrunc (S n) u).val : UnitAddTorus (Fin 2) → ℝ) -
        (u.val : UnitAddTorus (Fin 2) → ℝ)) 2 (periodicBoxMeasure 2 L))
      atTop (𝓝 0) := by
    have hcont := Metric.tendsto_atTop.1
      (((toL2 (d := 2) (L := L) (m := 1)).continuous.tendsto u).comp hS)
    rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨0, fun _ _ ↦ le_top⟩
    · obtain ⟨N, hN⟩ := hcont ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hd_lt := hN n hn
      simp only [Function.comp_apply, toL2_apply, dist_eq_norm] at hd_lt
      have hsub : eLpNorm
          (((freqTrunc (S n) u).val : UnitAddTorus (Fin 2) → ℝ) -
            (u.val : UnitAddTorus (Fin 2) → ℝ)) 2 (periodicBoxMeasure 2 L) =
          ENNReal.ofReal ‖(freqTrunc (S n) u).val - u.val‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
      rw [hsub, ← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal hd_lt.le
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hL2_tend).exists_seq_tendsto_ae
  have htrig_ae : ∀ᵐ x ∂(periodicBoxMeasure 2 L),
      ∀ j : ℕ, ((freqTrunc (S (φ j)) u).val : UnitAddTorus (Fin 2) → ℝ) x =
        trigPolyTorus (S (φ j)) u x :=
    ae_all_iff.2 fun j ↦ freqTrunc_ae_eq_trigPolyTorus (S (φ j)) u
  have hconv_ae : ∀ᵐ x ∂(periodicBoxMeasure 2 L),
      Tendsto (fun j ↦ trigPolyTorus (S (φ j)) u x) atTop
        (𝓝 ((u.val : UnitAddTorus (Fin 2) → ℝ) x)) := by
    filter_upwards [hφ_ae, htrig_ae] with x hx htx
    exact hx.congr fun j ↦ htx j
  let B : PeriodicSobolev 2 L 1 → ℝ := fun v ↦
    L⁻¹ ^ 2 * ‖toL2 v‖ ^ 4 + 8 * ‖toL2 v‖ ^ 2 * periodicGradEnergy 2 L v
  have hB_cont : Continuous B :=
    (continuous_const.mul ((continuous_norm.comp toL2.continuous).pow 4)).add
      ((continuous_const.mul ((continuous_norm.comp toL2.continuous).pow 2)).mul
        periodicGradEnergy_continuous)
  have hB_tend : Tendsto (fun j ↦ ENNReal.ofReal (B (freqTrunc (S (φ j)) u)))
      atTop (𝓝 (ENNReal.ofReal (B u))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((hB_cont.tendsto u).comp (hS.comp hφ_mono.tendsto_atTop))
  rw [lintegral_congr_ae (hconv_ae.mono fun x hx ↦
    (((ENNReal.continuous_rpow_const (y := (4 : ℝ))).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm)]
  refine (lintegral_liminf_le' fun j ↦
    ((trigPolyTorus (S (φ j)) u).continuous.measurable.eNorm.pow_const _).aemeasurable).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun j ↦ ?_) (by isBoundedDefault)
    (by isBoundedDefault)).trans_eq hB_tend.liminf_eq
  have hint_eq :
      ∫⁻ x : UnitAddTorus (Fin 2), ‖trigPolyTorus (S (φ j)) u x‖ₑ ^ (4 : ℝ)
          ∂(periodicBoxMeasure 2 L) =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin 2), (trigPolyTorus (S (φ j)) u x) ^ 4
          ∂(periodicBoxMeasure 2 L)) := by
    have hpt : (fun x : UnitAddTorus (Fin 2) ↦ ‖trigPolyTorus (S (φ j)) u x‖ₑ ^ (4 : ℝ)) =
        fun x ↦ ENNReal.ofReal ((trigPolyTorus (S (φ j)) u x) ^ 4) :=
      funext fun x ↦ enorm_rpow_four_eq_ofReal (trigPolyTorus (S (φ j)) u x)
    rw [hpt]
    symm
    exact ofReal_integral_eq_lintegral_ofReal
      (((trigPolyTorus (S (φ j)) u).continuous.pow 4).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (Eventually.of_forall fun x ↦ pow_four_nonneg _)
  rw [hint_eq]
  exact ENNReal.ofReal_le_ofReal (integral_trigPolyTorus_pow_four_le_two (S (φ j)) u)

/-- **2D Periodic Ladyzhenskaya $L^4$ Membership**: every `u : PeriodicSobolev 2 L 1` (`0 < L`)
belongs to $L^4([0, L]^2)$. -/
theorem memLp_four_two {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 2 L 1) :
    MemLp (u.val : UnitAddTorus (Fin 2) → ℝ) 4 (periodicBoxMeasure 2 L) := by
  have hlt : ∫⁻ x : UnitAddTorus (Fin 2), ‖(u.val : UnitAddTorus (Fin 2) → ℝ) x‖ₑ ^ (4 : ℝ)
      ∂(periodicBoxMeasure 2 L) < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (lintegral_pow_four_le_two u) ENNReal.ofReal_lt_top
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    (Lp.memLp u.val).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

/-- **2D Periodic Ladyzhenskaya Inequality**: for every `u : PeriodicSobolev 2 L 1` (`0 < L`),
$\int_{[0, L]^2} u^4 \le L^{-2} \|u\|_{L^2}^4 + 8 \|u\|_{L^2}^2 \int_{[0, L]^2} |\nabla u|^2$. -/
theorem integral_pow_four_le_two {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 2 L 1) :
    ∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure 2 L) ≤
      L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u := by
  have hpow_int : Integrable
      (fun x : UnitAddTorus (Fin 2) ↦ ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4)
      (periodicBoxMeasure 2 L) := by
    refine ⟨(Lp.memLp u.val).aestronglyMeasurable.pow 4, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x : UnitAddTorus (Fin 2) ↦ ‖((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4‖ₑ) =
        fun x ↦ ‖(u.val : UnitAddTorus (Fin 2) → ℝ) x‖ₑ ^ (4 : ℝ) := by
      funext x
      rw [eNorm_pow, ← ENNReal.rpow_natCast]
      rfl
    rw [heq]
    exact lt_of_le_of_lt (lintegral_pow_four_le_two u) ENNReal.ofReal_lt_top
  have hlin := lintegral_pow_four_le_two u
  have hofReal :
      ENNReal.ofReal (∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
          ∂(periodicBoxMeasure 2 L)) =
        ∫⁻ x : UnitAddTorus (Fin 2), ‖(u.val : UnitAddTorus (Fin 2) → ℝ) x‖ₑ ^ (4 : ℝ)
          ∂(periodicBoxMeasure 2 L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpow_int
      (Eventually.of_forall fun _ ↦ pow_four_nonneg _)]
    congr 1; funext x
    exact (enorm_rpow_four_eq_ofReal _).symm
  have hrhs_nn :
      0 ≤ L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u :=
    add_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (periodicGradEnergy_nonneg u))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 (hofReal.symm ▸ hlin)

/-- **Zero-Mean 2D Periodic Ladyzhenskaya Inequality**: for every zero-mean
`u : PeriodicSobolev 2 L 1` (`0 < L`),
$\int_{[0, L]^2} u^4 \le ((2\pi)^{-2} + 8) \|u\|_{L^2}^2 \int_{[0, L]^2} |\nabla u|^2$. -/
theorem integral_pow_four_le_of_zeroMean_two {L : ℝ} [Fact (0 < L)]
    {u : PeriodicSobolev 2 L 1} (hu : IsPeriodicZeroMean (toL2 u)) :
    ∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure 2 L) ≤
      ((2 * Real.pi)⁻¹ ^ 2 + 8) * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u := by
  have hpoin := periodicPoincare_le hu
  have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfirst : L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 ≤
      (2 * Real.pi)⁻¹ ^ 2 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u := by
    have hmul := mul_le_mul_of_nonneg_left hpoin
      (mul_nonneg (sq_nonneg (2 * Real.pi)⁻¹) (sq_nonneg ‖toL2 u‖))
    refine le_of_eq_of_le ?_ hmul
    rw [div_pow, inv_pow, inv_pow]
    field_simp [h2pi]
  linarith [integral_pow_four_le_two u]

/-- **2D Periodic Ladyzhenskaya `eLpNorm` Bound**: fourth-root `eLpNorm` form of
`integral_pow_four_le_two`. -/
theorem eLpNorm_four_le_two {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 2 L 1) :
    eLpNorm (u.val : UnitAddTorus (Fin 2) → ℝ) 4 (periodicBoxMeasure 2 L) ≤
      ENNReal.ofReal
        ((L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u) ^ ((4 : ℝ)⁻¹)) := by
  have hlin := lintegral_pow_four_le_two u
  have hrhs_nn :
      0 ≤ L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u :=
    add_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (periodicGradEnergy_nonneg u))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    (Lp.memLp u.val).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  calc
    (∫⁻ x : UnitAddTorus (Fin 2), ‖(u.val : UnitAddTorus (Fin 2) → ℝ) x‖ₑ ^ (4 : ℝ)
        ∂(periodicBoxMeasure 2 L)) ^ (4 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 +
            8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u)) ^ (4 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = ENNReal.ofReal ((L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 +
            8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u) ^ (4 : ℝ)⁻¹) :=
          ENNReal.ofReal_rpow_of_nonneg hrhs_nn (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)

end TwoDimensional

/-! ### 3. 3D (and `d ≤ 3`) Periodic Ladyzhenskaya Inequalities -/

section ThreeDimensional

/-- **$L^4$ Membership from $H^1_{\mathrm{per}}([0, L]^d)$ for $d \le 3$**: every
`u : PeriodicSobolev d L 1` (`d ≤ 3`, `0 < L`) belongs to $L^4([0, L]^d)$. -/
theorem memLp_four_of_le_three {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev d L 1) :
    MemLp (u.val : UnitAddTorus (Fin d) → ℝ) 4 (periodicBoxMeasure d L) := by
  obtain ⟨_, _, hsob⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one hd L
  exact (hsob u).1.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 6)

/-- **3D (and `d ≤ 3`) Periodic Ladyzhenskaya Inequality**: for `d ≤ 3` and `0 < L`, there exists a
constant `C > 0` such that every `u : PeriodicSobolev d L 1` satisfies
$\int_{[0, L]^d} u^4 \le C \|u\|_{L^2} \|u\|_{H^1}^3$. -/
theorem exists_integral_pow_four_le_periodicSobolev_one {d : ℕ} (hd : d ≤ 3)
    (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L 1,
      ∫ x : UnitAddTorus (Fin d), ((u.val : UnitAddTorus (Fin d) → ℝ) x) ^ 4
          ∂(periodicBoxMeasure d L) ≤
        C * ‖toL2 u‖ * ‖u‖ ^ 3 := by
  obtain ⟨C6, hC6_pos, hsob⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one hd L
  refine ⟨C6 ^ 3, pow_pos hC6_pos 3, fun u ↦ ?_⟩
  let μ := periodicBoxMeasure d L
  let f : UnitAddTorus (Fin d) → ℝ := (u.val : UnitAddTorus (Fin d) → ℝ)
  obtain ⟨hf6, he6⟩ := hsob u
  have hf2 : MemLp f 2 μ := Lp.memLp u.val
  have hg1 : MemLp (fun x ↦ |f x|) 2 μ := by simpa [Real.norm_eq_abs] using hf2.norm
  have h2_eq : ∫ x, |f x| ^ 2 ∂μ = ‖toL2 u‖ ^ 2 := by
    rw [toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [sq_abs]
    simp only [RCLike.inner_apply, conj_trivial, sq]
    rfl
  have hg2_enorm :
      ∫⁻ x, ‖|f x| ^ 3‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ := by
    congr 1; funext x
    rw [eNorm_pow, Real.eNorm_eq_ofReal_abs, abs_abs, ← Real.eNorm_eq_ofReal_abs (f x),
      ← ENNReal.rpow_natCast (‖f x‖ₑ) 3, ← ENNReal.rpow_mul]
    norm_num
  have h6_lint : ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ ≤ ENNReal.ofReal ((C6 * ‖u‖) ^ 6) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf6.aestronglyMeasurable]
      at he6
    simp only [ENNReal.toReal_ofNat, one_div] at he6
    have hpow := (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 6)).1 he6
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC6_pos.le (norm_nonneg u))
      (by norm_num : (0 : ℝ) ≤ 6)] at hpow
    rwa [Real.rpow_ofNat] at hpow
  have hg2_meas : AEStronglyMeasurable (fun x ↦ |f x| ^ 3) μ :=
    (hf6.aestronglyMeasurable.norm.congr (Eventually.of_forall fun x ↦ by
      dsimp only [f]; simp [Real.norm_eq_abs])).pow 3
  have hg2 : MemLp (fun x ↦ |f x| ^ 3) 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hg2_meas]
    simp only [ENNReal.toReal_ofNat]
    rw [hg2_enorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt h6_lint ENNReal.ofReal_lt_top).ne
  have hg2_int : Integrable (fun x ↦ (|f x| ^ 3) ^ 2) μ := by
    refine ⟨hg2_meas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x ↦ ‖(|f x| ^ 3) ^ 2‖ₑ) = fun x ↦ ‖|f x| ^ 3‖ₑ ^ (2 : ℝ) := by
      funext x; rw [eNorm_pow, ← ENNReal.rpow_natCast]; rfl
    rw [heq, hg2_enorm]
    exact lt_of_le_of_lt h6_lint ENNReal.ofReal_lt_top
  have h6_eq : ∫ x, (|f x| ^ 3) ^ 2 ∂μ ≤ (C6 * ‖u‖) ^ 6 := by
    have hof : ENNReal.ofReal (∫ x, (|f x| ^ 3) ^ 2 ∂μ) =
        ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hg2_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← hg2_enorm]
      congr 1; funext x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (f x)) 3),
        ← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg hC6_pos.le (norm_nonneg u)) 6)).1
      (hof.symm ▸ h6_lint)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg1 hg2
  have h4_eq : (fun x ↦ f x ^ 4) = fun x ↦ |f x| * |f x| ^ 3 := funext fun x ↦ by
    have hsq : |f x| ^ 2 = f x ^ 2 := sq_abs _
    calc f x ^ 4 = (f x ^ 2) ^ 2 := by ring
      _ = (|f x| ^ 2) ^ 2 := by rw [hsq]
      _ = |f x| * |f x| ^ 3 := by ring
  have h4_sq : (∫ x, f x ^ 4 ∂μ) ^ 2 ≤ (C6 ^ 3 * ‖toL2 u‖ * ‖u‖ ^ 3) ^ 2 := by
    rw [h4_eq]
    calc (∫ x, |f x| * |f x| ^ 3 ∂μ) ^ 2
        ≤ (∫ x, |f x| ^ 2 ∂μ) * ∫ x, (|f x| ^ 3) ^ 2 ∂μ := hcs
      _ ≤ ‖toL2 u‖ ^ 2 * (C6 * ‖u‖) ^ 6 := by
          rw [h2_eq]
          exact mul_le_mul_of_nonneg_left h6_eq (sq_nonneg _)
      _ = (C6 ^ 3 * ‖toL2 u‖ * ‖u‖ ^ 3) ^ 2 := by ring
  have hlhs_nn : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun x ↦ pow_four_nonneg (f x)
  have hrhs_nn : 0 ≤ C6 ^ 3 * ‖toL2 u‖ * ‖u‖ ^ 3 :=
    mul_nonneg (mul_nonneg (pow_nonneg hC6_pos.le 3) (norm_nonneg _)) (pow_nonneg (norm_nonneg _) 3)
  nlinarith

/-- **Zero-Mean 3D Periodic Ladyzhenskaya Inequality**: for `0 < L`, there exists `C > 0` such
that every zero-mean `u : PeriodicSobolev 3 L 1` satisfies
$\int_{[0, L]^3} u^4 \le C \|u\|_{L^2} (\int_{[0, L]^3} |\nabla u|^2)^{3/2}$. -/
theorem exists_integral_pow_four_le_of_zeroMean_three (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev 3 L 1, IsPeriodicZeroMean (toL2 u) →
      ∫ x : UnitAddTorus (Fin 3), ((u.val : UnitAddTorus (Fin 3) → ℝ) x) ^ 4
          ∂(periodicBoxMeasure 3 L) ≤
        C * ‖toL2 u‖ * (Real.sqrt (periodicGradEnergy 3 L u)) ^ 3 := by
  obtain ⟨C1, hC1_pos, h3⟩ := exists_integral_pow_four_le_periodicSobolev_one (d := 3) le_rfl L
  let K : ℝ := Real.sqrt (1 + (L / (2 * Real.pi)) ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.2 (by positivity)
  refine ⟨C1 * K ^ 3, mul_pos hC1_pos (pow_pos hK_pos 3), fun u hu ↦ ?_⟩
  have hpoin := periodicPoincare_le hu
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hL2_le : ‖toL2 u‖ ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 * periodicGradEnergy 3 L u := by
    have hmul := mul_le_mul_of_nonneg_left hpoin (sq_nonneg (L / (2 * Real.pi)))
    refine le_of_eq_of_le ?_ hmul
    field_simp [hL.out.ne', h2pi_pos.ne']
  have hnorm_sq : ‖u‖ ^ 2 ≤ K ^ 2 * periodicGradEnergy 3 L u := by
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy, Real.sq_sqrt (by positivity)]
    linarith
  have hnorm_le : ‖u‖ ≤ K * Real.sqrt (periodicGradEnergy 3 L u) := by
    have hsq : ‖u‖ ^ 2 ≤ (K * Real.sqrt (periodicGradEnergy 3 L u)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (periodicGradEnergy_nonneg u)]
      exact hnorm_sq
    nlinarith [norm_nonneg u, mul_nonneg hK_pos.le (Real.sqrt_nonneg (periodicGradEnergy 3 L u))]
  have hcube : ‖u‖ ^ 3 ≤ K ^ 3 * (Real.sqrt (periodicGradEnergy 3 L u)) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg u) hnorm_le 3
  calc ∫ x : UnitAddTorus (Fin 3), ((u.val : UnitAddTorus (Fin 3) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure 3 L)
      ≤ C1 * ‖toL2 u‖ * ‖u‖ ^ 3 := h3 u
    _ ≤ C1 * ‖toL2 u‖ * (K ^ 3 * (Real.sqrt (periodicGradEnergy 3 L u)) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (mul_nonneg hC1_pos.le (norm_nonneg _))
    _ = (C1 * K ^ 3) * ‖toL2 u‖ * (Real.sqrt (periodicGradEnergy 3 L u)) ^ 3 := by ring

end ThreeDimensional

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem pos_integral_pow_four_of_ne_zero {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {u : PeriodicSobolev d L 1} (hmem4 : MemLp (u.val : UnitAddTorus (Fin d) → ℝ) 4
      (periodicBoxMeasure d L)) (hu : u ≠ 0) :
    0 < ∫ x : UnitAddTorus (Fin d), ((u.val : UnitAddTorus (Fin d) → ℝ) x) ^ 4
      ∂(periodicBoxMeasure d L) := by
  let μ := periodicBoxMeasure d L
  let f : UnitAddTorus (Fin d) → ℝ := (u.val : UnitAddTorus (Fin d) → ℝ)
  have hf_sq_meas : AEStronglyMeasurable (fun x ↦ f x ^ 2) μ :=
    ((Lp.memLp u.val).aestronglyMeasurable).pow 2
  have hf_sq_mem : MemLp (fun x ↦ f x ^ 2) 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf_sq_meas]
    simp only [ENNReal.toReal_ofNat]
    have heq : (fun x ↦ ‖f x ^ 2‖ₑ ^ (2 : ℝ)) = fun x ↦ ‖f x‖ₑ ^ (4 : ℝ) := by
      funext x
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [heq]
    have h4 := hmem4.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      (Lp.memLp u.val).aestronglyMeasurable] at h4
    simp only [ENNReal.toReal_ofNat] at h4
    have hlt4 : ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ ≠ (∞ : ℝ≥0∞) :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).1 h4 |>.ne
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt4
  have h1_mem : MemLp (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_sq_mem h1_mem
  have hsq_eq : ∫ x, f x ^ 2 * 1 ∂μ = ‖toL2 u‖ ^ 2 := by
    rw [toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [mul_one, RCLike.inner_apply, conj_trivial, sq]
    rfl
  have h1_eq : ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) ^ 2 ∂μ = L ^ d := by
    rw [one_pow, integral_const, smul_eq_mul, mul_one, periodicBoxMeasure_real_univ d hL.out.le]
  have hf_pow4 : (fun x ↦ (f x ^ 2) ^ 2) = fun x ↦ f x ^ 4 := funext fun x ↦ by ring
  rw [hsq_eq, h1_eq, hf_pow4] at hcs
  have huL2_pos : 0 < ‖toL2 u‖ := norm_pos_iff.2 fun h0 ↦ hu (toL2_injective (by simpa using h0))
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have h4_pos : 0 < (‖toL2 u‖ ^ 2) ^ 2 := pow_pos (sq_pos_of_pos huL2_pos) 2
  nlinarith

private theorem exists_nontrivial_cosine_witness_of_pos {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (L : ℝ) [hL : Fact (0 < L)] :
    ∃ u : PeriodicSobolev d L 1,
      u ≠ 0 ∧ IsPeriodicZeroMean (toL2 u) ∧
      0 < ∫ x : UnitAddTorus (Fin d), ((u.val : UnitAddTorus (Fin d) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure d L) ∧
      0 < ‖toL2 u‖ ∧ 0 < periodicGradEnergy d L u := by
  let i0 : Fin d := ⟨0, hd1⟩
  let k1 : Fin d → ℤ := Pi.single i0 1
  have hk1_ne0 : k1 ≠ 0 := fun h ↦ by
    have := congrFun h i0
    simp [k1] at this
  let c : (Fin d → ℤ) → ℝ := fun k ↦ if k = k1 ∨ k = -k1 then 1 else 0
  let u : PeriodicSobolev d L 1 :=
    ofRealFourierCoeffs c (fun _ ↦ 0)
      (fun k ↦ by
        by_cases h1 : k = k1
        · subst h1; simp [c]
        · by_cases h2 : k = -k1
          · subst h2; simp [c]
          · simp [c, h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
              show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)])
      (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [c, hk.1, hk.2])
  have hu_k1 : torusCosCoeff u.val k1 = 1 := by
    simp [u, c]
  have hu_0 : torusCosCoeff u.val 0 = 0 := by
    simpa [u, c, hk1_ne0.symm, (neg_ne_zero.2 hk1_ne0).symm] using
      torusCosCoeff_ofRealFourierCoeffs (d := d) (L := L) (m := 1) c (fun _ ↦ 0) _ _ _ 0
  have hu_ne0 : u ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun w : PeriodicSobolev d L 1 ↦ torusCosCoeff w.val k1) h0
    rw [val_zero, torusCosCoeff_zero_periodic hL.out, hu_k1] at hc
    linarith
  have hu_zm : IsPeriodicZeroMean (toL2 u) := by
    rw [toL2_apply, isPeriodicZeroMean_iff]; exact hu_0
  have huL2_pos : 0 < ‖toL2 u‖ :=
    norm_pos_iff.2 fun h0 ↦ hu_ne0 (toL2_injective (by simpa using h0))
  have hgrad_pos : 0 < periodicGradEnergy d L u := by
    have hpoin := periodicPoincare_le hu_zm
    have hc_pos : 0 < (2 * Real.pi / L) ^ 2 * ‖toL2 u‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos (by positivity) hL.out)) (sq_pos_of_pos huL2_pos)
    exact lt_of_lt_of_le hc_pos hpoin
  exact ⟨u, hu_ne0, hu_zm,
    pos_integral_pow_four_of_ne_zero (memLp_four_of_le_three hd3 u) hu_ne0,
    huL2_pos, hgrad_pos⟩

/-- **2D Non-Vacuity Witness**: there exists a nonzero zero-mean element `u : PeriodicSobolev 2 L 1`
(a pure first cosine mode) for which `∫ u^4`, `‖toL2 u‖`, and `periodicGradEnergy 2 L u` are all
strictly positive. -/
theorem exists_nontrivial_ladyzhenskaya_witness_two (L : ℝ) [Fact (0 < L)] :
    ∃ u : PeriodicSobolev 2 L 1,
      u ≠ 0 ∧ IsPeriodicZeroMean (toL2 u) ∧
      0 < ∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure 2 L) ∧
      0 < ‖toL2 u‖ ∧ 0 < periodicGradEnergy 2 L u :=
  exists_nontrivial_cosine_witness_of_pos (by norm_num) (by norm_num) L

/-- **3D Non-Vacuity Witness**: there exists a nonzero zero-mean element `u : PeriodicSobolev 3 L 1`
(a pure first cosine mode) for which `∫ u^4`, `‖toL2 u‖`, and `periodicGradEnergy 3 L u` are all
strictly positive. -/
theorem exists_nontrivial_ladyzhenskaya_witness_three (L : ℝ) [Fact (0 < L)] :
    ∃ u : PeriodicSobolev 3 L 1,
      u ≠ 0 ∧ IsPeriodicZeroMean (toL2 u) ∧
      0 < ∫ x : UnitAddTorus (Fin 3), ((u.val : UnitAddTorus (Fin 3) → ℝ) x) ^ 4
        ∂(periodicBoxMeasure 3 L) ∧
      0 < ‖toL2 u‖ ∧ 0 < periodicGradEnergy 3 L u :=
  exists_nontrivial_cosine_witness_of_pos (by norm_num) (by norm_num) L

/-- **2D Constant-Mode Sharpness Witness**: there exists a nonzero constant element
`u : PeriodicSobolev 2 L 1` satisfying `periodicGradEnergy 2 L u = 0` and attaining exact equality
in `integral_pow_four_le_two`. -/
theorem exists_const_eq_ladyzhenskaya_two (L : ℝ) [hL : Fact (0 < L)] :
    ∃ u : PeriodicSobolev 2 L 1,
      u ≠ 0 ∧ periodicGradEnergy 2 L u = 0 ∧
      ∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
          ∂(periodicBoxMeasure 2 L) =
        L⁻¹ ^ 2 * ‖toL2 u‖ ^ 4 + 8 * ‖toL2 u‖ ^ 2 * periodicGradEnergy 2 L u := by
  let c : (Fin 2 → ℤ) → ℝ := fun k ↦ if k = 0 then 1 else 0
  let u : PeriodicSobolev 2 L 1 :=
    ofRealFourierCoeffs c (fun _ ↦ 0)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [c, hk]) (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [c, hk])
  have hu_k (k : Fin 2 → ℤ) : torusCosCoeff u.val k = c k ∧ torusSinCoeff u.val k = 0 :=
    ⟨torusCosCoeff_ofRealFourierCoeffs (d := 2) (L := L) (m := 1) c (fun _ ↦ 0) _ _ _ k,
     torusSinCoeff_ofRealFourierCoeffs (d := 2) (L := L) (m := 1) c (fun _ ↦ 0) _ _ _ k⟩
  have hu_ne0 : u ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun w : PeriodicSobolev 2 L 1 ↦ torusCosCoeff w.val 0) h0
    rw [val_zero, torusCosCoeff_zero_periodic hL.out, (hu_k 0).1] at hc
    simp [c] at hc
  have hgrad0 : periodicGradEnergy 2 L u = 0 := by
    rw [periodicGradEnergy_def, tsum_eq_single (0 : Fin 2 → ℤ) fun k hk ↦ by
      simp [(hu_k k).1, (hu_k k).2, c, hk]]
    simp
  have hae_one :
      (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fun _ ↦ (1 : ℝ) := by
    have hmem1 : MemLp (fun _ : UnitAddTorus (Fin 2) ↦ (1 : ℝ)) 2 (periodicBoxMeasure 2 L) :=
      memLp_const 1
    have hu_eq : u.val = hmem1.toLp (fun _ ↦ (1 : ℝ)) := by
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem1.coeFn_toLp),
          (hu_k k).1, torusCosCoeff_const]
      · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem1.coeFn_toLp),
          (hu_k k).2, torusSinCoeff_const]
    rw [hu_eq]
    exact hmem1.coeFn_toLp
  have hnorm_sq : ‖toL2 u‖ ^ 2 = L ^ 2 := by
    rw [toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    rw [integral_congr_ae (hae_one.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; change u.val x * u.val x = 1; rw [hx]; ring)]
    rw [integral_const, smul_eq_mul, mul_one, periodicBoxMeasure_real_univ 2 hL.out.le]
  have hint4 : ∫ x : UnitAddTorus (Fin 2), ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4
      ∂(periodicBoxMeasure 2 L) = L ^ 2 := by
    have hint4_eq :
        (fun x : UnitAddTorus (Fin 2) ↦ ((u.val : UnitAddTorus (Fin 2) → ℝ) x) ^ 4) =ᵐ[
          periodicBoxMeasure 2 L] fun _ ↦ (1 : ℝ) :=
      hae_one.mono fun x hx ↦ by dsimp only; rw [hx, one_pow]
    rw [integral_congr_ae hint4_eq, integral_const, smul_eq_mul, mul_one,
      periodicBoxMeasure_real_univ 2 hL.out.le]
  refine ⟨u, hu_ne0, hgrad0, ?_⟩
  rw [hint4, hgrad0, mul_zero, add_zero, show ‖toL2 u‖ ^ 4 = (‖toL2 u‖ ^ 2) ^ 2 by ring, hnorm_sq]
  have hL_ne : L ≠ 0 := hL.out.ne'
  field_simp [hL_ne]

end Witnesses

end PeriodicSobolev

end UnitAddTorus
