/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.CayleyTransfer
public import PaperLib.Analysis.TubeHardy.SliceConvexity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Tube Hardy Exact $L^p$ Boundary Isometry and Inverse Cayley Equivalence

This module establishes the exact $L^p$ boundary isometry and inverse Cayley equivalence for
`Complex.TubeHardy p (octantCone σ)` for all `0 < p < ∞`:

- `Complex.TubeHardy.integral_norm_tubeBoundaryValue_rpow`:
  $\int_{\mathbb{R}^n} |f_\sigma(x)|^p\,dx = \|f\|_{H^p}^p$;
- `Complex.TubeHardy.norm_toPolydisc_rpow` and `Complex.TubeHardy.norm_toPolydisc`;
- `Complex.TubeHardy.fromPolydisc`, `Complex.TubeHardy.tubeHardyEquivPolydisc`, and
  `Complex.TubeHardy.norm_fromPolydisc`.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : Complex.I + z ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  linarith

private lemma rpow_add_le_const {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · have hmax : max 1 ((2 : ℝ) ^ (p - 1)) = 1 :=
      max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
    rw [hmax, one_mul]
    exact Real.rpow_add_le_add_rpow ha hb hp.le hp1
  · have hmax : max 1 ((2 : ℝ) ^ (p - 1)) = (2 : ℝ) ^ (p - 1) :=
      max_eq_right (Real.one_le_rpow one_le_two (by linarith))
    rw [hmax]
    lift a to NNReal using ha; lift b to NNReal using hb
    exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp1.le

private lemma norm_rpow_sub_le_const (u v : ℂ) {p : ℝ} (hp : 0 < p) :
    ‖u - v‖ ^ p ≤ max 1 ((2 : ℝ) ^ (p - 1)) * (‖u‖ ^ p + ‖v‖ ^ p) :=
  (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_sub_le u v) hp.le).trans
    (rpow_add_le_const (_root_.norm_nonneg u) (_root_.norm_nonneg v) hp)

private lemma continuousAt_finset_prod'' {α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext x; exact Finset.prod_insert hi

private lemma differentiableOn_finset_prod'' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext z; exact Finset.prod_insert hi

private lemma lintegral_enorm_rpow_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]

namespace TubeHardy

section BoundaryIsometryAndFromPolydisc

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- Exact $L^p(\mathbb{R}^n)$ boundary isometry for every octant tube Hardy space `0 < p < ∞`:
$\int_{\mathbb{R}^n} |f_\sigma(x)|^p\,dx = \|f\|_{H^p(T_{\Gamma_\sigma})}^p$. -/
theorem integral_norm_tubeBoundaryValue_rpow (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p = ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  refine le_antisymm (integral_norm_tubeBoundaryValue_rpow_le σ f) ?_
  have hint_bv : Integrable (fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue σ f x‖ ^ p) :=
    integrable_norm_tubeBoundaryValue_rpow σ f
  have hpow_le : tubeHardyNormPow p (octantCone σ) f ≤
      ENNReal.ofReal (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p) := by
    refine iSup₂_le fun y hy ↦ ?_
    have hint_y : Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice f y x‖ ^ p) :=
      integrable_tubeSlice_norm_rpow hp f.continuousOn hy
        ((tubeHardyLIntegral_le_tubeHardyNormPow f hy).trans_lt f.tubeHardyNormPow_lt_top)
    have hlint_y : tubeHardyLIntegral p f y = ENNReal.ofReal (tubeSliceIntegral p f y) := by
      rw [tubeSliceIntegral_def]
      exact lintegral_enorm_rpow_eq_ofReal hp hint_y
    rw [hlint_y]
    refine ENNReal.ofReal_le_ofReal ?_
    let zSeq : ℕ → Fin n → ℝ := fun k i ↦
      if octantSign (σ i) * y i ≤ 1 / ((k : ℝ) + 2) then y i else octantSign (σ i) / ((k : ℝ) + 2)
    have hz_mem : ∀ k : ℕ, zSeq k ∈ octantCone σ := fun k i ↦ by
      dsimp [zSeq]; split_ifs with h
      · exact hy i
      · rw [← mul_div_assoc, ← sq, octantSign_sq]; positivity
    have hz_le_y : ∀ (k : ℕ) (i : Fin n), octantSign (σ i) * zSeq k i ≤ octantSign (σ i) * y i := by
      intro k i; dsimp [zSeq]; split_ifs with h
      · exact le_rfl
      · rw [← mul_div_assoc, ← sq, octantSign_sq]; linarith
    have hz_tend : Tendsto zSeq atTop (𝓝[octantCone σ] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, Eventually.of_forall hz_mem⟩
      rw [Pi.zero_apply]
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using h0.neg) h0
        (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp [zSeq]; split_ifs with h
        · have h1 : -|y i| ≤ y i := neg_abs_le (y i)
          have h2 : |y i| = octantSign (σ i) * y i := by
            rw [← abs_of_pos (hy i), abs_mul, abs_octantSign, one_mul]
          linarith
        · cases hσ : σ i <;> simp [octantSign_true, octantSign_false] <;> ring_nf <;>
            linarith [show (0 : ℝ) < (2 + (k : ℝ))⁻¹ by positivity]
      · dsimp [zSeq]; split_ifs with h
        · have h2 : |y i| = octantSign (σ i) * y i := by
            rw [← abs_of_pos (hy i), abs_mul, abs_octantSign, one_mul]
          linarith [le_abs_self (y i)]
        · cases hσ : σ i <;> simp [octantSign_true, octantSign_false]; ring_nf;
            linarith [show (0 : ℝ) < (2 + (k : ℝ))⁻¹ by positivity]
    have hmono_k : ∀ k : ℕ, tubeSliceIntegral p f y ≤ tubeSliceIntegral p f (zSeq k) := fun k ↦
      tubeSliceIntegral_mono_octantCone σ f hy (hz_mem k) (hz_le_y k)
    have hlim_diff : Tendsto (fun k : ℕ ↦
        ∫ x : Fin n → ℝ, ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p) atTop (𝓝 0) :=
      (tendsto_tubeSlice_sub_tubeBoundaryValue σ f).comp hz_tend
    let K : ℝ := max 1 ((2 : ℝ) ^ (p - 1))
    have hint_zk : ∀ k : ℕ, Integrable (fun x : Fin n → ℝ ↦ ‖tubeSlice f (zSeq k) x‖ ^ p) :=
      fun k ↦ integrable_tubeSlice_norm_rpow hp f.continuousOn (hz_mem k)
        ((tubeHardyLIntegral_le_tubeHardyNormPow f (hz_mem k)).trans_lt f.tubeHardyNormPow_lt_top)
    have hm_zk : ∀ k : ℕ, AEStronglyMeasurable (tubeSlice f (zSeq k)) volume := fun k ↦
      (f.continuousOn.comp_continuous (continuous_tubePoint_left (zSeq k)) fun _ ↦
        mem_imagTubeDomain_tubePoint_iff.mpr (hz_mem k)).aestronglyMeasurable
    have hint_diff : ∀ k : ℕ, Integrable
        (fun x : Fin n → ℝ ↦ ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p) := fun k ↦
      ((hint_bv.add (hint_zk k)).const_mul K).mono'
        ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
          ((hm_zk k).sub (aestronglyMeasurable_tubeBoundaryValue σ f)).norm)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p), add_comm]
          exact norm_rpow_sub_le_const _ _ hp)
    rcases le_or_gt p 1 with hp1 | hp1
    · have hK1 : K = 1 :=
        max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p) +
            ∫ x : Fin n → ℝ, ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p) atTop
          (𝓝 (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hlim_diff
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun k ↦ (hmono_k k).trans ?_)
      dsimp only
      rw [← integral_add hint_bv (hint_diff k)]
      refine integral_mono (hint_zk k) (hint_bv.add (hint_diff k)) fun x ↦ ?_
      have heq : tubeSlice f (zSeq k) x =
          tubeBoundaryValue σ f x + (tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x) := by ring
      calc
        ‖tubeSlice f (zSeq k) x‖ ^ p
            ≤ (‖tubeBoundaryValue σ f x‖ +
                ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖) ^ p :=
              Real.rpow_le_rpow (_root_.norm_nonneg _) (by
                conv_lhs => rw [heq]
                exact _root_.norm_add_le (tubeBoundaryValue σ f x)
                  (tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x)) hp.le
        _ ≤ ‖tubeBoundaryValue σ f x‖ ^ p +
              ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p := by
              have h := rpow_add_le_const (_root_.norm_nonneg (tubeBoundaryValue σ f x))
                (_root_.norm_nonneg (tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x)) hp
              rwa [show max 1 ((2 : ℝ) ^ (p - 1)) = 1 from hK1, one_mul] at h
    · have h_zk_toReal : ∀ k : ℕ, tubeSliceIntegral p f (zSeq k) ^ (1 / p) ≤
          (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p) ^ (1 / p) +
            (∫ x : Fin n → ℝ,
              ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p) ^ (1 / p) := by
        intro k
        have hmink := ENNReal.lintegral_Lp_add_le
          (f := fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue σ f x‖ₑ)
          (g := fun x : Fin n → ℝ ↦ ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ₑ)
          (aestronglyMeasurable_tubeBoundaryValue σ f).eNorm
          ((hm_zk k).sub (aestronglyMeasurable_tubeBoundaryValue σ f)).eNorm hp1.le
        have hpt_enorm : ∫⁻ x : Fin n → ℝ, ‖tubeSlice f (zSeq k) x‖ₑ ^ p ≤
            ∫⁻ x : Fin n → ℝ, (‖tubeBoundaryValue σ f x‖ₑ +
              ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ₑ) ^ p := by
          refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp.le
          have heq : tubeSlice f (zSeq k) x =
              tubeBoundaryValue σ f x +
                (tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x) := by ring
          conv_lhs => rw [heq]
          exact eNorm_add_le _ _
        have h_enn : (ENNReal.ofReal (tubeSliceIntegral p f (zSeq k))) ^ (1 / p) ≤
            (ENNReal.ofReal (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p)) ^ (1 / p) +
              (ENNReal.ofReal (∫ x : Fin n → ℝ,
                ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p)) ^ (1 / p) := by
          rw [tubeSliceIntegral_def, ← lintegral_enorm_rpow_eq_ofReal hp (hint_zk k),
            ← lintegral_enorm_rpow_eq_ofReal hp hint_bv,
            ← lintegral_enorm_rpow_eq_ofReal hp (hint_diff k)]
          exact (ENNReal.rpow_le_rpow hpt_enorm (one_div_nonneg.mpr hp.le)).trans hmink
        have h_tr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
            ENNReal.ofReal_ne_top).ne,
            (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
            ENNReal.ofReal_ne_top).ne⟩) h_enn
        rw [ENNReal.toReal_add
          (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top).ne
          (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top).ne]
          at h_tr
        have hnn1 : 0 ≤ tubeSliceIntegral p f (zSeq k) := tubeSliceIntegral_nonneg p f (zSeq k)
        have hnn2 : 0 ≤ ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
        have hnn3 : 0 ≤ ∫ x : Fin n → ℝ, ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
        rw [ENNReal.ofReal_rpow_of_nonneg hnn1 (one_div_nonneg.mpr hp.le),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hnn1 _),
          ENNReal.ofReal_rpow_of_nonneg hnn2 (one_div_nonneg.mpr hp.le),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hnn2 _),
          ENNReal.ofReal_rpow_of_nonneg hnn3 (one_div_nonneg.mpr hp.le),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hnn3 _)] at h_tr
        exact h_tr
      have h_el_lim : Tendsto (fun k : ℕ ↦
          (∫ x : Fin n → ℝ, ‖tubeSlice f (zSeq k) x - tubeBoundaryValue σ f x‖ ^ p) ^ (1 / p))
          atTop (𝓝 0) := by
        rw [← Real.zero_rpow (one_div_ne_zero hp.ne')]
        exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hlim_diff
      have hy_pow_le : tubeSliceIntegral p f y ^ (1 / p) ≤
          (∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p) ^ (1 / p) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds
          (by simpa only [add_zero] using tendsto_const_nhds.add h_el_lim)
          (Eventually.of_forall fun k ↦
            (Real.rpow_le_rpow (tubeSliceIntegral_nonneg p f y) (hmono_k k)
              (one_div_nonneg.mpr hp.le)).trans (h_zk_toReal k))
      calc
        tubeSliceIntegral p f y = (tubeSliceIntegral p f y ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (tubeSliceIntegral_nonneg p f y),
            one_div_mul_cancel hp.ne', Real.rpow_one]
        _ ≤ ((∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow
            (Real.rpow_nonneg (tubeSliceIntegral_nonneg p f y) _) hy_pow_le hp.le
        _ = ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p := by
          rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p),
            one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [f.tubeHardyNormPow_eq_ofReal_norm_rpow] at hpow_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)).mp hpow_le

theorem integral_norm_tubeBoundaryValue_rpow_firstOctant (f : TubeHardy p (firstOctant n)) :
    ∫ x : Fin n → ℝ, ‖tubeBoundaryValue (fun _ ↦ true) (firstOctantEquiv f) x‖ ^ p = ‖f‖ ^ p := by
  simpa [norm_firstOctantEquiv] using
    integral_norm_tubeBoundaryValue_rpow (fun _ : Fin n ↦ true) (firstOctantEquiv f)

theorem norm_toPolydisc_rpow (f : TubeHardy p (firstOctant n)) :
    ‖toPolydisc f‖ ^ p = (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by
  have h1 := integral_norm_tubeBoundaryValue_rpow_eq_toPolydisc f
  rw [integral_norm_tubeBoundaryValue_rpow_firstOctant f] at h1
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  calc
    ‖toPolydisc f‖ ^ p = (4 * Real.pi) ^ (-(n : ℝ)) * ((4 * Real.pi) ^ n * ‖toPolydisc f‖ ^ p) := by
      rw [← mul_assoc, ← Real.rpow_natCast (4 * Real.pi) n, ← Real.rpow_add hpos,
        neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p := by rw [← h1]

theorem norm_toPolydisc (f : TubeHardy p (firstOctant n)) :
    ‖toPolydisc f‖ = (4 * Real.pi) ^ (-(n : ℝ) / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  calc
    ‖toPolydisc f‖ = (‖toPolydisc f‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = ((4 * Real.pi) ^ (-(n : ℝ)) * ‖f‖ ^ p) ^ (1 / p) := by rw [norm_toPolydisc_rpow]
    _ = (4 * Real.pi) ^ (-(n : ℝ) / p) * ‖f‖ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg f) p),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg f),
        mul_one_div_cancel hp.ne', Real.rpow_one, mul_one_div]

private lemma isTubeHardy_fromPolydiscRaw_of_bounded {F : (Fin n → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (unitPolydisc n))
    {M : ℝ} (hM : 0 ≤ M) (hF_bdd : ∀ w ∈ unitPolydisc n, ‖F w‖ ≤ M) :
    IsTubeHardy p (firstOctant n)
      (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * F (tubeCayley z)) := by
  have hp : 0 < p := Fact.out
  have htc : DifferentiableOn ℂ tubeCayley (imagTubeDomain (firstOctant n)) :=
    (differentiableOn_tubeCayley n).mono fun z hz i ↦ add_I_ne_zero_of_im_nonneg
      (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i).le
  have hmap : MapsTo tubeCayley (imagTubeDomain (firstOctant n)) (unitPolydisc n) := fun z hz ↦
    mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [tubeCayley_apply]
      exact (norm_cayleyUHP_lt_one_iff (add_I_ne_zero_of_im_nonneg
        (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i).le)).mpr
        (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i)
  have hF_comp : DifferentiableOn ℂ (fun z ↦ F (tubeCayley z)) (imagTubeDomain (firstOctant n)) :=
    hF_diff.comp htc hmap
  have hfactor : ∀ i : Fin n, DifferentiableOn ℂ
      (fun z : Fin n → ℂ ↦ (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ))
      (imagTubeDomain (firstOctant n)) := fun i ↦ by
    have hc_diff : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ 1 + cayleyUHP (z i))
        (imagTubeDomain (firstOctant n)) :=
      (differentiableOn_const 1).add (differentiableOn_cayleyUHP.comp
        (differentiable_apply i).differentiableOn fun z hz ↦
          add_I_ne_zero_of_im_nonneg
            (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i).le)
    exact (hc_diff : DifferentiableOn ℂ _ _).cpow_const fun z hz ↦
      one_add_mem_slitPlane_of_norm_lt_one ((norm_cayleyUHP_lt_one_iff
        (add_I_ne_zero_of_im_nonneg
          (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i).le)).mpr
          (mem_firstOctant_iff.mp ((mem_imagTubeDomain_iff (z := z)).mp hz) i))
  have hprod : DifferentiableOn ℂ
      (fun z : Fin n → ℂ ↦ ∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ))
      (imagTubeDomain (firstOctant n)) := by
    have hfin : ∀ s : Finset (Fin n), DifferentiableOn ℂ
        (fun z : Fin n → ℂ ↦ ∏ i ∈ s, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ))
        (imagTubeDomain (firstOctant n)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfactor a).mul ih
    exact hfin Finset.univ
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * F (tubeCayley z))
      (imagTubeDomain (firstOctant n)) :=
    hprod.mul hF_comp
  refine (isTubeHardy_iff_exists_bound hp).mpr ⟨hdiff, M ^ p * (4 * Real.pi) ^ n, by positivity,
    fun y hy ↦ ?_⟩
  have hy_pos : ∀ i : Fin n, 0 < y i := mem_firstOctant_iff.mp hy
  have hpt_le : ∀ x : Fin n → ℝ,
      ‖tubeSlice (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
        F (tubeCayley z)) y x‖ ^ p ≤
        M ^ p * ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ)) := fun x ↦ by
    rw [tubeSlice_apply, norm_mul, norm_prod, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦
      _root_.norm_nonneg _) (_root_.norm_nonneg _),
      ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ _root_.norm_nonneg _)]
    have hF_mem : tubeCayley (tubePoint x y) ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦
      (norm_cayleyUHP_lt_one_iff (add_I_ne_zero_of_im_nonneg (by simpa using (hy_pos i).le))).mpr
        (by simpa using hy_pos i)
    have hF_p : ‖F (tubeCayley (tubePoint x y))‖ ^ p ≤ M ^ p :=
      Real.rpow_le_rpow (_root_.norm_nonneg _) (hF_bdd _ hF_mem) hp.le
    have hprod_le : (∏ i : Fin n,
        ‖(1 + cayleyUHP (tubePoint x y i)) ^ ((2 / p : ℝ) : ℂ)‖ ^ p) ≤
        (4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ) := by
      rw [cayleyWeightNN_apply,
        show (4 * Real.pi) ^ n = ∏ _ : Fin n, (4 * Real.pi) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
        fun i _ ↦ ?_
      rw [Complex.norm_cpow_real]
      have hzi : Complex.I + tubePoint x y i ≠ 0 :=
        add_I_ne_zero_of_im_nonneg (by simpa using (hy_pos i).le)
      have hnorm_pos : 0 < ‖1 + cayleyUHP (tubePoint x y i)‖ := by
        rw [one_add_cayleyUHP hzi]; exact norm_pos_iff.mpr (div_ne_zero (by norm_num) hzi)
      rw [← Real.rpow_mul hnorm_pos.le, show (2 / p) * p = (2 : ℝ) by field_simp [hp.ne'],
        Real.rpow_two, one_add_cayleyUHP hzi, norm_div, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, div_pow]
      have hden_ge : 1 + x i ^ 2 ≤ ‖Complex.I + tubePoint x y i‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
          tubePoint_re, tubePoint_im, zero_add]
        have hyi := hy_pos i; nlinarith
      have hle : (2 : ℝ) ^ 2 / ‖Complex.I + tubePoint x y i‖ ^ 2 ≤ 4 / (1 + x i ^ 2) := by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      refine hle.trans_eq ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1x : 1 + x i ^ 2 ≠ 0 := by positivity
      field_simp [hpi, h1x]
    calc
      (∏ i : Fin n, ‖(1 + cayleyUHP (tubePoint x y i)) ^ ((2 / p : ℝ) : ℂ)‖ ^ p) *
          ‖F (tubeCayley (tubePoint x y))‖ ^ p
          ≤ ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ)) * M ^ p :=
            mul_le_mul hprod_le hF_p (Real.rpow_nonneg (_root_.norm_nonneg _) _) (by positivity)
      _ = M ^ p * ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ)) := mul_comm _ _
  have hint_dom : Integrable
      (fun x : Fin n → ℝ ↦ M ^ p * ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ))) :=
    ((integrable_polydiscTorusMeasure_iff (n := n) (g := fun _ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul (M ^ p * (4 * Real.pi) ^ n) |>.congr
      (Eventually.of_forall fun x ↦ by simp only [smul_eq_mul, mul_one]; ring)
  have hcont_sl : Continuous (fun x : Fin n → ℝ ↦
      ‖tubeSlice (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
        F (tubeCayley z)) y x‖ ^ p) :=
    ((hdiff.continuousOn.comp_continuous (continuous_tubePoint_left y) fun _ ↦
      mem_imagTubeDomain_tubePoint_iff.mpr hy).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hint_sl : Integrable (fun x : Fin n → ℝ ↦
      ‖tubeSlice (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
        F (tubeCayley z)) y x‖ ^ p) :=
    hint_dom.mono' hcont_sl.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]; exact hpt_le x)
  refine ⟨hint_sl, ?_⟩
  have hint_w : ∫ x : Fin n → ℝ, (cayleyWeightNN x : ℝ) = 1 := by
    have h1 := integral_polydiscTorusMeasure_eq (n := n) (g := fun _ ↦ (1 : ℝ))
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one] at h1
    exact h1.symm
  calc
    tubeSliceIntegral p _ y ≤
        ∫ x : Fin n → ℝ, M ^ p * ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ)) :=
      integral_mono hint_sl hint_dom hpt_le
    _ = M ^ p * (4 * Real.pi) ^ n * ∫ x : Fin n → ℝ, (cayleyWeightNN x : ℝ) := by
      simp_rw [← mul_assoc, integral_const_mul]
    _ = M ^ p * (4 * Real.pi) ^ n := by rw [hint_w, mul_one]

theorem isTubeHardy_fromPolydiscRaw (G : PolydiscHardy p n) :
    IsTubeHardy p (firstOctant n)
      (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * G (tubeCayley z)) := by
  classical
  have hp : 0 < p := Fact.out
  let spanPoly : Set (PolydiscHardy p n) :=
    Submodule.span ℂ (Set.range (PolydiscHardy.monomial p n))
  have hpoly_in : ∀ P ∈ spanPoly, IsTubeHardy p (firstOctant n)
      (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * P (tubeCayley z)) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨α, rfl⟩ := hP
      exact isTubeHardy_fromPolydiscRaw_of_bounded (PolydiscHardy.monomial p n α).differentiableOn
        zero_le_one fun w hw ↦ by
          rw [PolydiscHardy.monomial_apply_of_mem α hw, norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ _root_.norm_nonneg _) fun i _ ↦ by
            rw [norm_pow]
            exact pow_le_one₀ (_root_.norm_nonneg (w i)) (mem_unitPolydisc_iff.mp hw i).le
    | zero =>
      have h0 := isTubeHardy_zero hp (firstOctant n)
      convert h0 using 1
      ext z; simp
    | add P Q _ _ hP' hQ' =>
      have heq : (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
          (P + Q) (tubeCayley z)) =
          fun z ↦ ((∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * P (tubeCayley z)) +
            ((∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * Q (tubeCayley z)) :=
        funext fun z ↦ by simp only [PolydiscHardy.add_apply]; ring
      rw [heq]; exact hP'.add hp hQ'
    | smul c P _ hP' =>
      have heq : (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
          (c • P) (tubeCayley z)) =
          fun z ↦ c * ((∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
            P (tubeCayley z)) :=
        funext fun z ↦ by simp only [PolydiscHardy.smul_apply]; ring
      rw [heq]; exact hP'.smul hp c
  have hchoose : ∀ k : ℕ, ∃ P ∈ spanPoly, ‖G - P‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hnb : {P : PolydiscHardy p n | ‖G - P‖ < 1 / ((k : ℝ) + 1)} ∈ 𝓝 G :=
      (PolydiscHardy.nhds_hasBasis G).mem_of_mem (by positivity)
    obtain ⟨P, hP1, hP2⟩ := mem_closure_iff_nhds.mp (PolydiscHardy.dense_span_monomial p n G) _ hnb
    exact ⟨P, hP2, hP1⟩
  let Pseq : ℕ → PolydiscHardy p n := fun k ↦ (hchoose k).choose
  have hP_mem : ∀ k : ℕ, Pseq k ∈ spanPoly := fun k ↦ (hchoose k).choose_spec.1
  have hP_dist : ∀ k : ℕ, ‖G - Pseq k‖ < 1 / ((k : ℝ) + 1) := fun k ↦ (hchoose k).choose_spec.2
  have hP_tend : Tendsto Pseq atTop (𝓝 G) := by
    rw [(PolydiscHardy.nhds_hasBasis G).tendsto_right_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    exact (hP_dist k).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)
  let Fseq : ℕ → TubeHardy p (firstOctant n) := fun k ↦
    mkOfIsTubeHardy
      (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
        Pseq k (tubeCayley z))
      (hpoly_in (Pseq k) (hP_mem k))
  let C : ℝ := (4 * Real.pi) ^ ((n : ℝ) / p)
  have hC_pos : 0 < C := by positivity
  let K_p : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hKp_pos : 0 < K_p := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hF_cauchy : CauchySeq Fseq := by
    rw [Filter.HasBasis.cauchySeq_iff uniformity_hasBasis]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt
      (div_pos hε (by positivity : (0 : ℝ) < 2 * C * K_p))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    change ‖Fseq j - Fseq k‖ < ε
    have htoP : toPolydisc (Fseq j - Fseq k) = Pseq j - Pseq k := by
      refine PolydiscHardy.ext fun w hw ↦ ?_
      have hmem : tubeCayleyInv w ∈ imagTubeDomain (firstOctant n) :=
        mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦
          cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i))
      rw [toPolydisc_apply_of_mem _ hw, sub_apply,
        mkOfIsTubeHardy_apply_of_mem hmem, mkOfIsTubeHardy_apply_of_mem hmem,
        PolydiscHardy.sub_apply]
      have hinv : tubeCayley (tubeCayleyInv w) = w := funext fun i ↦
        cayleyUHP_cayleyDisc (one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i))
      simp_rw [← tubeCayley_apply, hinv]
      have hprod1 : (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ) *
          (1 + w i) ^ ((2 / p : ℝ) : ℂ)) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hne : 1 + w i ≠ 0 := one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)
        rw [← Complex.cpow_add _ _ hne, ← Complex.ofReal_add, neg_div, neg_add_cancel,
          Complex.ofReal_zero, Complex.cpow_zero]
      calc
        (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) *
            ((∏ i : Fin n, (1 + w i) ^ ((2 / p : ℝ) : ℂ)) * Pseq j w -
              (∏ i : Fin n, (1 + w i) ^ ((2 / p : ℝ) : ℂ)) * Pseq k w)
            = ((∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ)) *
                (∏ i : Fin n, (1 + w i) ^ ((2 / p : ℝ) : ℂ))) * (Pseq j w - Pseq k w) := by ring
        _ = (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ) *
              (1 + w i) ^ ((2 / p : ℝ) : ℂ)) * (Pseq j w - Pseq k w) := by
            rw [Finset.prod_mul_distrib]
        _ = Pseq j w - Pseq k w := by rw [hprod1, one_mul]
    have hnorm_eq : ‖Fseq j - Fseq k‖ = C * ‖Pseq j - Pseq k‖ := by
      have h1 := norm_toPolydisc (Fseq j - Fseq k)
      rw [htoP] at h1
      have hmul : C * ‖Pseq j - Pseq k‖ =
          C * ((4 * Real.pi) ^ (-(n : ℝ) / p) * ‖Fseq j - Fseq k‖) := by rw [← h1]
      dsimp [C] at hmul
      rw [← mul_assoc, ← Real.rpow_add (by positivity),
        show (n : ℝ) / p + -(n : ℝ) / p = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul.symm
    rw [hnorm_eq]
    have hPj : ‖G - Pseq j‖ < ε / (2 * C * K_p) :=
      (hP_dist j).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hj 1)).trans_lt hN)
    have hPk : ‖G - Pseq k‖ < ε / (2 * C * K_p) :=
      (hP_dist k).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN)
    have hPjk : ‖Pseq j - Pseq k‖ < ε / C := by
      have hsplit : Pseq j - Pseq k = (Pseq j - G) + (G - Pseq k) := by abel
      rw [hsplit]
      calc
        ‖(Pseq j - G) + (G - Pseq k)‖
            ≤ K_p * (‖Pseq j - G‖ + ‖G - Pseq k‖) := PolydiscHardy.norm_add_le_general _ _
        _ = K_p * (‖G - Pseq j‖ + ‖G - Pseq k‖) := by rw [PolydiscHardy.norm_sub_rev]
        _ < K_p * (ε / (2 * C * K_p) + ε / (2 * C * K_p)) :=
            mul_lt_mul_of_pos_left (add_lt_add hPj hPk) hKp_pos
        _ = ε / C := by field_simp [hC_pos.ne', hKp_pos.ne']; norm_num
    calc
      C * ‖Pseq j - Pseq k‖ < C * (ε / C) := mul_lt_mul_of_pos_left hPjk hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have : Fact (IsOpen (firstOctant n)) := ⟨isOpen_firstOctant n⟩
  obtain ⟨Flim, hFlim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  have hcongr : EqOn (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) *
      G (tubeCayley z)) Flim (imagTubeDomain (firstOctant n)) := by
    intro z hz
    have hz_im : ∀ i, 0 < (z i).im := mem_firstOctant_iff.mp (mem_imagTubeDomain_iff.mp hz)
    have hpt_F : Tendsto (fun k : ℕ ↦ Fseq k z) atTop (𝓝 (Flim z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Cpt : ℝ := (2 / Real.pi) ^ ((n : ℝ) / p) * (∏ i : Fin n, (z i).im) ^ (-(1 / p))
      have hCpt_pos : 0 < Cpt :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hz_im i) _)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((nhds_hasBasis Flim).tendsto_right_iff.mp hFlim (ε / Cpt) (div_pos hε hCpt_pos))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      calc
        ‖(Fseq k - Flim) z‖ ≤ Cpt * ‖Fseq k - Flim‖ := by
          have h1 := norm_apply_le_firstOctant (Fseq k - Flim) hz
          exact h1.trans_eq (by dsimp [Cpt]; ring)
        _ = Cpt * ‖Flim - Fseq k‖ := by rw [norm_sub_rev]
        _ < Cpt * (ε / Cpt) := mul_lt_mul_of_pos_left (hN k hk) hCpt_pos
        _ = ε := mul_div_cancel₀ ε hCpt_pos.ne'
    have hw : tubeCayley z ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦
      (norm_cayleyUHP_lt_one_iff (add_I_ne_zero_of_im_nonneg (hz_im i).le)).mpr (hz_im i)
    have hpt_P : Tendsto (fun k : ℕ ↦ Fseq k z) atTop
        (𝓝 ((∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * G (tubeCayley z))) := by
      have hPw : Tendsto (fun k : ℕ ↦ Pseq k (tubeCayley z)) atTop (𝓝 (G (tubeCayley z))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let r_z : Fin n → ℝ := fun i ↦ ‖tubeCayley z i‖
        let ρ : ℝ := if hd : 0 < n then Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ r_z else 0
        have hρ0 : 0 ≤ ρ := by
          by_cases hd : 0 < n
          · simp only [ρ, dite_eq_left hd]
            exact (_root_.norm_nonneg _).trans (Finset.le_sup' r_z (Finset.mem_univ ⟨0, hd⟩))
          · simp [ρ, dite_eq_right hd]
        have hρ1 : ρ < 1 := by
          by_cases hd : 0 < n
          · simp only [ρ, dite_eq_left hd]
            exact (Finset.sup'_lt_iff _).mpr fun i _ ↦ mem_unitPolydisc_iff.mp hw i
          · simp [ρ, dite_eq_right hd]
        have hle_ρ : ∀ i, ‖tubeCayley z i‖ ≤ ρ := fun i ↦ by
          simp only [ρ, dite_eq_left i.pos]; exact Finset.le_sup' r_z (Finset.mem_univ i)
        let C_ev : ℝ := (((1 + ρ) / (1 - ρ)) ^ n) ^ (1 / p)
        have hC_pos : 0 < C_ev :=
          Real.rpow_pos_of_pos (pow_pos (div_pos (by linarith) (sub_pos.mpr hρ1)) n) (1 / p)
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((PolydiscHardy.nhds_hasBasis G).tendsto_right_iff.mp hP_tend (ε / C_ev)
            (div_pos hε hC_pos))
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_eq_norm]
        calc
          ‖Pseq k (tubeCayley z) - G (tubeCayley z)‖
              ≤ C_ev * ‖Pseq k - G‖ := PolydiscHardy.norm_eval_le_of_le (Pseq k - G) hρ0 hρ1 hle_ρ
          _ = C_ev * ‖G - Pseq k‖ := by rw [PolydiscHardy.norm_sub_rev]
          _ < C_ev * (ε / C_ev) := mul_lt_mul_of_pos_left (hN k hk) hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne'
      have hcongr_k : (fun k : ℕ ↦ Fseq k z) = fun k ↦
          (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * Pseq k (tubeCayley z) :=
        funext fun k ↦ mkOfIsTubeHardy_apply_of_mem hz
      rw [hcongr_k]; exact tendsto_const_nhds.mul hPw
    exact tendsto_nhds_unique hpt_P hpt_F
  exact Flim.isTubeHardy.congr_imagTubeDomain hcongr.symm

/-- Inverse Cayley map sending any `G : PolydiscHardy p n` into `TubeHardy p (firstOctant n)`:
$z \mapsto \bigl(\prod_i (1 + \beta(z_i))^{2/p}\bigr)\, G(\beta(z))$. -/
noncomputable def fromPolydisc (G : PolydiscHardy p n) : TubeHardy p (firstOctant n) :=
  mkOfIsTubeHardy
    (fun z ↦ (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * G (tubeCayley z))
    (isTubeHardy_fromPolydiscRaw G)

@[simp]
theorem fromPolydisc_apply_of_mem (G : PolydiscHardy p n) {z : Fin n → ℂ}
    (hz : z ∈ imagTubeDomain (firstOctant n)) :
    fromPolydisc G z =
      (∏ i : Fin n, (1 + cayleyUHP (z i)) ^ ((2 / p : ℝ) : ℂ)) * G (tubeCayley z) :=
  mkOfIsTubeHardy_apply_of_mem hz

theorem toPolydisc_fromPolydisc (G : PolydiscHardy p n) :
    toPolydisc (fromPolydisc G) = G := by
  refine PolydiscHardy.ext fun w hw ↦ ?_
  have hmem : tubeCayleyInv w ∈ imagTubeDomain (firstOctant n) :=
    mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦
      cayleyDisc_im_pos (mem_unitPolydisc_iff.mp hw i))
  rw [toPolydisc_apply_of_mem _ hw, fromPolydisc_apply_of_mem G hmem]
  have hinv : tubeCayley (tubeCayleyInv w) = w := funext fun i ↦
    cayleyUHP_cayleyDisc (one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i))
  simp_rw [← tubeCayley_apply, hinv, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod1 : (∏ i : Fin n, (1 + w i) ^ ((-2 / p : ℝ) : ℂ) *
      (1 + w i) ^ ((2 / p : ℝ) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hne : 1 + w i ≠ 0 := one_add_ne_zero_of_norm_lt_one (mem_unitPolydisc_iff.mp hw i)
    rw [← Complex.cpow_add _ _ hne, ← Complex.ofReal_add, neg_div, neg_add_cancel,
      Complex.ofReal_zero, Complex.cpow_zero]
  rw [hprod1, one_mul]

theorem fromPolydisc_toPolydisc (f : TubeHardy p (firstOctant n)) :
    fromPolydisc (toPolydisc f) = f := by
  ext z hz
  rw [fromPolydisc_apply_of_mem (toPolydisc f) hz, ← tubeCayley_reconstruct f hz]

/-- Scaled complex-linear equivalence `TubeHardy p (firstOctant n) ≃ₗ[ℂ] PolydiscHardy p n`
induced by the Cayley transform (`‖toPolydisc f‖ = (4π)^{-n/p} ‖f‖`). -/
noncomputable def tubeHardyEquivPolydisc :
    TubeHardy p (firstOctant n) ≃ₗ[ℂ] PolydiscHardy p n where
  toFun := toPolydisc
  map_add' := toPolydisc.map_add
  map_smul' := toPolydisc.map_smul
  invFun := fromPolydisc
  left_inv := fromPolydisc_toPolydisc
  right_inv := toPolydisc_fromPolydisc

@[simp]
theorem norm_fromPolydisc (G : PolydiscHardy p n) :
    ‖fromPolydisc G‖ = (4 * Real.pi) ^ ((n : ℝ) / p) * ‖G‖ := by
  have h1 := norm_toPolydisc (fromPolydisc G)
  rw [toPolydisc_fromPolydisc] at h1
  have hmul : (4 * Real.pi) ^ ((n : ℝ) / p) * ‖G‖ =
      (4 * Real.pi) ^ ((n : ℝ) / p) * ((4 * Real.pi) ^ (-(n : ℝ) / p) * ‖fromPolydisc G‖) := by
    rw [← h1]
  rw [← mul_assoc, ← Real.rpow_add (by positivity),
    show (n : ℝ) / p + -(n : ℝ) / p = 0 by ring, Real.rpow_zero, one_mul] at hmul
  exact hmul.symm

end BoundaryIsometryAndFromPolydisc

end TubeHardy

end Complex
