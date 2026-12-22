/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.BoundaryIsometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Tube Hardy Shift Continuity, Closure Slice Convexity, and Closed Boundary Range

This module establishes vertical-shift continuity, the full closure slice convexity and boundary
supremum theorem on $\overline{\Gamma_\sigma}$, and closedness of the non-tangential boundary value
subspace in `Lp ℂ (ENNReal.ofReal p) volume` for `Complex.TubeHardy p (octantCone σ)`
(`0 < p < ∞`):

- `Complex.TubeHardy.tubeExtSlice` and `Complex.TubeHardy.tubeExtSliceIntegral`;
- `Complex.TubeHardy.continuous_shiftOp` and `Complex.TubeHardy.tendsto_shiftOp`;
- `Complex.TubeHardy.continuousOn_tubeExtSliceIntegral`,
  `Complex.TubeHardy.convexOn_tubeExtSliceIntegral`, and
  `Complex.TubeHardy.tubeExtSliceIntegral_eq_norm_rpow_of_closure`;
- `Complex.TubeHardy.lpClosure`, `Complex.TubeHardy.tubeBoundaryLp`,
  `Complex.TubeHardy.coeFn_tubeBoundaryLp`, `Complex.TubeHardy.norm_tubeBoundaryLp`,
  `Complex.TubeHardy.tubeBoundaryRange`, and `Complex.TubeHardy.mem_tubeBoundaryRange_of_lpClosure`.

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
    exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp1.le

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

private lemma lintegral_enorm_rpow_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]

private lemma memLp_of_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  refine (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).mpr ?_
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm, eLpNorm',
    ENNReal.toReal_ofReal hp.le, lintegral_enorm_rpow_eq_ofReal hp hint]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top

private lemma eLpNorm_toReal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℂ} (hm : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm, eLpNorm',
    ENNReal.toReal_ofReal hp.le, lintegral_enorm_rpow_eq_ofReal hp hint,
    ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

namespace TubeHardy

section ShiftContinuityAndBoundarySlice

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- Boundary value of a vertically shifted function `shiftOp σ hδ f` for
`δ ∈ closure (octantCone σ)`. -/
noncomputable def tubeExtSlice (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    (y : Fin n → ℝ) (x : Fin n → ℝ) : ℂ := by
  classical
  exact if hy : y ∈ closure (octantCone σ) then tubeBoundaryValue σ (shiftOp σ hy f) x else 0

/-- Extended horizontal slice integral
$\varphi(y) = \int_{\mathbb{R}^n} |f(x+iy)|^p\,dx$ on `closure (octantCone σ)`. -/
noncomputable def tubeExtSliceIntegral (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    (y : Fin n → ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, ‖tubeExtSlice σ f y x‖ ^ p

theorem tubeExtSlice_zero (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    tubeExtSlice σ f 0 = tubeBoundaryValue σ f := by
  classical
  have h0 : (0 : Fin n → ℝ) ∈ closure (octantCone σ) :=
    mem_closure_octantCone_iff.mpr fun _ ↦ by simp
  unfold tubeExtSlice
  have heq : (fun x ↦ if hy : (0 : Fin n → ℝ) ∈ closure (octantCone σ) then
      tubeBoundaryValue σ (shiftOp σ hy f) x else 0) =
      tubeBoundaryValue σ (shiftOp σ h0 f) := funext fun x ↦ dite_eq_left h0
  rw [heq]
  have hsh : shiftOp σ h0 f = f := ext fun z hz ↦ by
    rw [shiftOp_apply_of_mem σ h0 f hz]; congr 1; funext i; simp
  rw [hsh]

theorem tubeExtSlice_ae_eq_tubeSlice {σ : Fin n → Bool} (f : TubeHardy p (octantCone σ))
    {y : Fin n → ℝ} (hy : y ∈ octantCone σ) :
    tubeExtSlice σ f y =ᵐ[volume] tubeSlice f y := by
  classical
  have hy_cl : y ∈ closure (octantCone σ) := subset_closure hy
  unfold tubeExtSlice
  have heq : (fun x ↦ if hy : y ∈ closure (octantCone σ) then
      tubeBoundaryValue σ (shiftOp σ hy f) x else 0) =
      tubeBoundaryValue σ (shiftOp σ hy_cl f) := funext fun x ↦ dite_eq_left hy_cl
  rw [heq]
  filter_upwards [ae_tendsto_tubeNTBL σ (shiftOp σ hy_cl f)] with x hx
  have hnt := hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let seq : ℕ → Fin n → ℂ := fun k ↦
    tubePoint x (fun i ↦ octantSign (σ i) / ((k : ℝ) + 2))
  have hseq_mem : ∀ k : ℕ, seq k ∈ tubeStolzCone σ (fun _ ↦ 1) x := fun k ↦
    tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun i ↦ by
      rw [← mul_div_assoc, ← sq, octantSign_sq]; positivity
  have hseq_lim : Tendsto seq atTop
      (𝓝[tubeStolzCone σ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
      Eventually.of_forall hseq_mem⟩
    have ht : Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [seq, tubePoint_apply] using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
  have h2 : Tendsto (fun k : ℕ ↦ shiftOp σ hy_cl f (seq k)) atTop (𝓝 (tubeSlice f y x)) := by
    have hcongr : (fun k : ℕ ↦ shiftOp σ hy_cl f (seq k)) =
        fun k : ℕ ↦ f (seq k + fun i ↦ (y i : ℂ) * Complex.I) := funext fun k ↦
      shiftOp_apply_of_mem σ hy_cl f (hseq_mem k).1
    rw [hcongr, tubeSlice_apply]
    have harg : Tendsto (fun k : ℕ ↦ seq k + fun i ↦ (y i : ℂ) * Complex.I) atTop
        (𝓝 (tubePoint x y)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hre_lim : Tendsto (fun k : ℕ ↦ seq k i) atTop (𝓝 (x i : ℂ)) := by
        have ht : Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [seq, tubePoint_apply] using
          tendsto_const_nhds.add
            ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
      simpa [tubePoint_apply] using hre_lim.add tendsto_const_nhds
    exact (f.continuousOn.continuousAt
      ((isOpen_imagTubeDomain (isOpen_octantCone σ)).mem_nhds
        (mem_imagTubeDomain_tubePoint_iff.mpr hy))).tendsto.comp harg
  exact tendsto_nhds_unique (hnt.comp hseq_lim) h2

theorem tubeExtSliceIntegral_eq_norm_rpow_shiftOp {σ : Fin n → Bool}
    (f : TubeHardy p (octantCone σ)) {y : Fin n → ℝ} (hy : y ∈ closure (octantCone σ)) :
    tubeExtSliceIntegral σ f y = ‖shiftOp σ hy f‖ ^ p := by
  classical
  simp only [tubeExtSliceIntegral, tubeExtSlice, dite_eq_left hy]
  exact integral_norm_tubeBoundaryValue_rpow σ (shiftOp σ hy f)

theorem tubeExtSliceIntegral_eq_of_mem {σ : Fin n → Bool} (f : TubeHardy p (octantCone σ))
    {y : Fin n → ℝ} (hy : y ∈ octantCone σ) :
    tubeExtSliceIntegral σ f y = tubeSliceIntegral p f y := by
  simp only [tubeExtSliceIntegral, tubeSliceIntegral_def]
  exact integral_congr_ae
    ((tubeExtSlice_ae_eq_tubeSlice f hy).mono fun x hx ↦ by dsimp only; rw [hx])

theorem tubeExtSliceIntegral_zero (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    tubeExtSliceIntegral σ f 0 = ∫ x : Fin n → ℝ, ‖tubeBoundaryValue σ f x‖ ^ p := by
  simp only [tubeExtSliceIntegral, tubeExtSlice_zero]

private lemma tubeBoundaryValue_add_ae_eq (σ : Fin n → Bool) (f g : TubeHardy p (octantCone σ)) :
    tubeBoundaryValue σ (f + g) =ᵐ[volume]
      fun x ↦ tubeBoundaryValue σ f x + tubeBoundaryValue σ g x := by
  filter_upwards [ae_tendsto_tubeNTBL σ f, ae_tendsto_tubeNTBL σ g,
    ae_tendsto_tubeNTBL σ (f + g)] with x hf hg hfg
  have h1 := (hf (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).add (hg (fun _ ↦ 1) (fun _ ↦ zero_lt_one))
  have h2 := hfg (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have hcongr : (fun z ↦ (f + g) z) =ᶠ[𝓝[tubeStolzCone σ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))]
      fun z ↦ f z + g z :=
    eventually_nhdsWithin_of_forall fun z _ ↦ add_apply f g z
  have : (𝓝[tubeStolzCone σ (fun _ ↦ 1) x] (fun i : Fin n ↦ (x i : ℂ))).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k ↦ tubePoint x (fun i ↦ octantSign (σ i) / ((k : ℝ) + 2)), ?_, ?_⟩
    · intro k; exact tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun i ↦ by
        rw [← mul_div_assoc, ← sq, octantSign_sq]; positivity
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have ht : Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [tubePoint_apply] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
  exact tendsto_nhds_unique (h2.congr' hcongr) h1

private lemma tubeBoundaryValue_smul_ae_eq (σ : Fin n → Bool) (c : ℂ)
    (f : TubeHardy p (octantCone σ)) :
    tubeBoundaryValue σ (c • f) =ᵐ[volume] fun x ↦ c * tubeBoundaryValue σ f x := by
  filter_upwards [ae_tendsto_tubeNTBL σ f, ae_tendsto_tubeNTBL σ (c • f)] with x hf hcf
  have h1 := (hf (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).const_mul c
  have h2 := hcf (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have hcongr : (fun z ↦ (c • f) z) =ᶠ[𝓝[tubeStolzCone σ (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))]
      fun z ↦ c * f z :=
    eventually_nhdsWithin_of_forall fun z _ ↦ smul_apply c f z
  have : (𝓝[tubeStolzCone σ (fun _ ↦ 1) x] (fun i : Fin n ↦ (x i : ℂ))).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k ↦ tubePoint x (fun i ↦ octantSign (σ i) / ((k : ℝ) + 2)), ?_, ?_⟩
    · intro k; exact tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one) fun i ↦ by
        rw [← mul_div_assoc, ← sq, octantSign_sq]; positivity
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have ht : Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [tubePoint_apply] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
  exact tendsto_nhds_unique (h2.congr' hcongr) h1

private lemma tubeBoundaryValue_sub_ae_eq (σ : Fin n → Bool) (f g : TubeHardy p (octantCone σ)) :
    tubeBoundaryValue σ (f - g) =ᵐ[volume]
      fun x ↦ tubeBoundaryValue σ f x - tubeBoundaryValue σ g x := by
  have heq : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [heq]
  filter_upwards [tubeBoundaryValue_add_ae_eq σ f ((-1 : ℂ) • g),
    tubeBoundaryValue_smul_ae_eq σ (-1 : ℂ) g] with x h1 h2
  rw [h1, h2]; ring

private theorem memOctantTrueOfMemFirstOctant {y : Fin n → ℝ} (hy : y ∈ closure (firstOctant n)) :
    y ∈ closure (octantCone (fun _ : Fin n ↦ true)) := by
  rwa [← firstOctant_def]

private lemma continuous_shiftOp_firstOctant_monomial (α : Fin n → ℕ) :
    Continuous (fun y : closure (firstOctant n) ↦
      shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
        (firstOctantEquiv (fromPolydisc (PolydiscHardy.monomial p n α)))) := by
  have hp : 0 < p := Fact.out
  let F := fromPolydisc (PolydiscHardy.monomial p n α)
  let gFun : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun y x ↦
    (∏ i : Fin n, (1 + cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I)) ^ ((2 / p : ℝ) : ℂ)) *
      ∏ i : Fin n, cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i
  have hg_cont : ∀ (y : Fin n → ℝ) (_hy : ∀ i, 0 ≤ y i) (x : Fin n → ℝ),
      ContinuousAt (fun u : Fin n → ℝ ↦ gFun u x) y := fun y hy x ↦ by
    have hcoord : ∀ i : Fin n, ContinuousAt
        (fun u : Fin n → ℝ ↦ cayleyUHP ((x i : ℂ) + (u i : ℂ) * Complex.I)) y := fun i ↦ by
      refine (differentiableOn_cayleyUHP.continuousOn.continuousAt
        ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
          (add_I_ne_zero_of_im_nonneg (by simpa using hy i)))).comp ?_
      exact continuousAt_const.add
        (((Complex.continuous_ofReal.tendsto (y i)).comp
          ((continuous_apply i : Continuous fun u : Fin n → ℝ ↦ u i).tendsto y)).mul_const
            Complex.I)
    have hprod1 : ContinuousAt (fun u : Fin n → ℝ ↦ ∏ i : Fin n,
        (1 + cayleyUHP ((x i : ℂ) + (u i : ℂ) * Complex.I)) ^ ((2 / p : ℝ) : ℂ)) y := by
      refine continuousAt_finset_prod'' Finset.univ fun i _ ↦ ?_
      refine (_root_.continuousAt_cpow_const ?_).comp
        (f := fun u : Fin n → ℝ ↦ 1 + cayleyUHP ((x i : ℂ) + (u i : ℂ) * Complex.I))
        (continuousAt_const.add (hcoord i))
      have hzi : Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I) ≠ 0 :=
        add_I_ne_zero_of_im_nonneg (by simpa using hy i)
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have h1add_re : (1 + cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I)).re =
          2 * (1 + y i) / ‖Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I)‖ ^ 2 := by
        rw [one_add_cayleyUHP hzi, Complex.div_re, Complex.sq_norm]
        simp [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      rw [h1add_re]
      exact div_pos (by linarith [hy i]) (sq_pos_of_pos (norm_pos_iff.mpr hzi))
    exact hprod1.mul (continuousAt_finset_prod'' Finset.univ fun i _ ↦ (hcoord i).pow (α i))
  have hg_cont_x : ∀ (y : Fin n → ℝ) (_hy : ∀ i, 0 ≤ y i), Continuous (gFun y) := fun y hy ↦ by
    have hcoord : ∀ i : Fin n, Continuous
        (fun x : Fin n → ℝ ↦ cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I)) := fun i ↦ by
      refine differentiableOn_cayleyUHP.continuousOn.comp_continuous ?_
        fun x ↦ add_I_ne_zero_of_im_nonneg (by simpa using hy i)
      exact (Complex.continuous_ofReal.comp
        (continuous_apply i : Continuous fun x : Fin n → ℝ ↦ x i)).add continuous_const
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_finset_prod'' Finset.univ fun i _ ↦ ?_).mul
      (continuousAt_finset_prod'' Finset.univ fun i _ ↦ (hcoord i).continuousAt.pow (α i))
    refine (_root_.continuousAt_cpow_const ?_).comp
      (f := fun x : Fin n → ℝ ↦ 1 + cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I))
      (continuousAt_const.add (hcoord i).continuousAt)
    have hzi : Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I) ≠ 0 :=
      add_I_ne_zero_of_im_nonneg (by simpa using hy i)
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1add_re : (1 + cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I)).re =
        2 * (1 + y i) / ‖Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I)‖ ^ 2 := by
      rw [one_add_cayleyUHP hzi, Complex.div_re, Complex.sq_norm]
      simp [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    rw [h1add_re]; exact div_pos (by linarith [hy i]) (sq_pos_of_pos (norm_pos_iff.mpr hzi))
  have hg_bv : ∀ (y : Fin n → ℝ) (hy : y ∈ closure (firstOctant n)), ∀ᵐ x : Fin n → ℝ,
      tubeBoundaryValue (fun _ ↦ true)
        (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant hy) (firstOctantEquiv F)) x =
        gFun y x := by
    intro y hy
    have hy' : ∀ i : Fin n, 0 ≤ y i := mem_closure_firstOctant_iff.mp hy
    filter_upwards [ae_tendsto_tubeNTBL (fun _ : Fin n ↦ true)
      (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant hy) (firstOctantEquiv F))] with x hx
    have hnt := hx (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    let seq : ℕ → Fin n → ℂ := fun k ↦ tubePoint x (fun _ ↦ 1 / ((k : ℝ) + 2))
    have hseq_mem : ∀ k : ℕ, seq k ∈ tubeStolzCone (fun _ : Fin n ↦ true) (fun _ ↦ 1) x :=
      fun k ↦ tubePoint_mem_tubeStolzCone (fun _ ↦ zero_lt_one)
        (fun _ ↦ by simp only [octantSign_true]; positivity)
    have hseq_lim : Tendsto seq atTop
        (𝓝[tubeStolzCone (fun _ : Fin n ↦ true) (fun _ ↦ 1) x] (fun i ↦ (x i : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
        Eventually.of_forall hseq_mem⟩
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq, tubePoint_apply] using
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp ht).mul_const Complex.I)
    have h2 : Tendsto (fun k : ℕ ↦
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant hy) (firstOctantEquiv F) (seq k))
        atTop (𝓝 (gFun y x)) := by
      have hcongr : (fun k : ℕ ↦
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant hy) (firstOctantEquiv F) (seq k)) =
          fun k : ℕ ↦ gFun (fun i ↦ y i + 1 / ((k : ℝ) + 2)) x := funext fun k ↦ by
        rw [shiftOp_apply_of_mem _ _ _ (hseq_mem k).1, firstOctantEquiv_apply]
        have hmem_sh : (seq k + fun i ↦ (y i : ℂ) * Complex.I) ∈ imagTubeDomain (firstOctant n) :=
          mem_imagTubeDomain_iff.mpr (mem_firstOctant_iff.mpr fun i ↦ by
            have him : (seq k i + (y i : ℂ) * Complex.I).im = 1 / ((k : ℝ) + 2) + y i := by
              simp [seq]
            change 0 < (seq k i + (y i : ℂ) * Complex.I).im
            rw [him]; linarith [hy' i, (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))])
        rw [fromPolydisc_apply_of_mem _ hmem_sh]
        have hw : tubeCayley (seq k + fun i ↦ (y i : ℂ) * Complex.I) ∈ unitPolydisc n :=
          mem_unitPolydisc_iff.mpr fun i ↦
            (norm_cayleyUHP_lt_one_iff (add_I_ne_zero_of_im_nonneg
              (mem_firstOctant_iff.mp hmem_sh i).le)).mpr (mem_firstOctant_iff.mp hmem_sh i)
        rw [PolydiscHardy.monomial_apply_of_mem α hw]
        dsimp only [gFun]; congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 2; simp [seq, tubePoint_apply]; ring_nf
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [tubeCayley_apply]; congr 2; simp [seq, tubePoint_apply]; ring_nf
      rw [hcongr]
      have hlim_y : Tendsto (fun k : ℕ ↦ fun i : Fin n ↦ y i + 1 / ((k : ℝ) + 2)) atTop (𝓝 y) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      exact (hg_cont y hy' x).tendsto.comp hlim_y
    exact tendsto_nhds_unique (hnt.comp hseq_lim) h2
  have hg_bound : ∀ (y : Fin n → ℝ) (_hy : ∀ i, 0 ≤ y i) (x : Fin n → ℝ),
      ‖gFun y x‖ ^ p ≤ (4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ) := fun y hy x ↦ by
    dsimp only [gFun]
    rw [norm_mul, norm_prod, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
      (_root_.norm_nonneg _), ← Real.finsetProd_rpow Finset.univ _ fun _ _ ↦ _root_.norm_nonneg _]
    have hprod2 : ‖∏ i : Fin n, cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i‖ ^ p ≤ 1 := by
      refine Real.rpow_le_one (_root_.norm_nonneg _) ?_ hp.le
      rw [norm_prod]
      have hfin : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ‖cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i‖ ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha1 : ‖cayleyUHP ((x a : ℂ) + (y a : ℂ) * Complex.I) ^ α a‖ ≤ 1 := by
            rw [norm_pow]
            exact pow_le_one₀ (_root_.norm_nonneg _)
              ((norm_cayleyUHP_le_one_iff (z := (x a : ℂ) + (y a : ℂ) * Complex.I)
                (add_I_ne_zero_of_im_nonneg (by simpa using hy a))).mpr (by simpa using hy a))
          calc
            ‖cayleyUHP ((x a : ℂ) + (y a : ℂ) * Complex.I) ^ α a‖ *
                ∏ i ∈ s, ‖cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i‖
                ≤ 1 * ∏ i ∈ s, ‖cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i‖ :=
                  mul_le_mul_of_nonneg_right ha1
                    (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
            _ = ∏ i ∈ s, ‖cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ α i‖ := one_mul _
            _ ≤ 1 := ih
      exact hfin Finset.univ
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (_root_.norm_nonneg _) _) hprod2).trans ?_
    rw [cayleyWeightNN_apply,
      show (4 * Real.pi) ^ n = ∏ _ : Fin n, (4 * Real.pi) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) fun i _ ↦ ?_
    rw [Complex.norm_cpow_real]
    have hzi : Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I) ≠ 0 :=
      add_I_ne_zero_of_im_nonneg (by simpa using hy i)
    have hnorm_pos : 0 < ‖1 + cayleyUHP ((x i : ℂ) + (y i : ℂ) * Complex.I)‖ := by
      rw [one_add_cayleyUHP hzi]; exact norm_pos_iff.mpr (div_ne_zero (by norm_num) hzi)
    rw [← Real.rpow_mul hnorm_pos.le, show (2 / p) * p = (2 : ℝ) by field_simp [hp.ne'],
      Real.rpow_two, one_add_cayleyUHP hzi, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, div_pow]
    have hden_ge : 1 + x i ^ 2 ≤ ‖Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_add, mul_zero, sub_self, add_zero, mul_one]
      have hyi := hy i
      nlinarith [sq_nonneg (y i)]
    have hle : (2 : ℝ) ^ 2 / ‖Complex.I + ((x i : ℂ) + (y i : ℂ) * Complex.I)‖ ^ 2 ≤
        4 / (1 + x i ^ 2) := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    refine hle.trans_eq ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1x : 1 + x i ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h1x]
  rw [continuous_iff_continuousAt]
  intro y₀
  let K : ℝ := max 1 ((2 : ℝ) ^ (p - 1))
  let dom : (Fin n → ℝ) → ℝ := fun x ↦ K * (2 * ((4 * Real.pi) ^ n * (cayleyWeightNN x : ℝ)))
  have hdom_int : Integrable dom :=
    (((integrable_polydiscTorusMeasure_iff (n := n) (g := fun _ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul (K * (2 * (4 * Real.pi) ^ n))).congr
      (Eventually.of_forall fun x ↦ by simp only [dom, smul_eq_mul, mul_one]; ring)
  have hlim_int : Tendsto (fun y : closure (firstOctant n) ↦
      ∫ x : Fin n → ℝ, ‖gFun y.val x - gFun y₀.val x‖ ^ p) (𝓝 y₀) (𝓝 0) := by
    have hzero : ∫ x : Fin n → ℝ, ‖gFun y₀.val x - gFun y₀.val x‖ ^ p = 0 := by
      simp [Real.zero_rpow hp.ne']
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun y ↦ ?_
      exact (((hg_cont_x y.val (mem_closure_firstOctant_iff.mp y.property)).sub
        (hg_cont_x y₀.val (mem_closure_firstOctant_iff.mp y₀.property))).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      refine (norm_rpow_sub_le_const (gFun y.val x) (gFun y₀.val x) hp).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _))
      have h1 := hg_bound y.val (mem_closure_firstOctant_iff.mp y.property) x
      have h2 := hg_bound y₀.val (mem_closure_firstOctant_iff.mp y₀.property) x
      linarith
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (fun y : closure (firstOctant n) ↦ gFun y.val x - gFun y₀.val x)
          (𝓝 y₀) (𝓝 0) := by
        have hc := ((hg_cont y₀.val (mem_closure_firstOctant_iff.mp y₀.property) x).comp
          continuousAt_subtypeVal).tendsto.sub_const (gFun y₀.val x)
        simpa only [Function.comp_apply, sub_self] using hc
      have h1n : Tendsto (fun y : closure (firstOctant n) ↦ ‖gFun y.val x - gFun y₀.val x‖)
          (𝓝 y₀) (𝓝 0) := by
        convert h1.norm using 2
        exact _root_.norm_zero.symm
      have h2 := ((Real.continuous_rpow_const hp.le).tendsto 0).comp h1n
      rw [Real.zero_rpow hp.ne'] at h2
      simp only [sub_self, _root_.norm_zero, Real.zero_rpow hp.ne']
      exact h2
  have heq_norm : ∀ y : closure (firstOctant n),
      ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv F)‖ =
      (∫ x : Fin n → ℝ, ‖gFun y.val x - gFun y₀.val x‖ ^ p) ^ (1 / p) := fun y ↦ by
    have h1 := integral_norm_tubeBoundaryValue_rpow (fun _ : Fin n ↦ true)
      (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv F))
    have hcongr : (fun x : Fin n → ℝ ↦ ‖tubeBoundaryValue (fun _ ↦ true)
        (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F) -
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
            (firstOctantEquiv F)) x‖ ^ p) =ᵐ[volume]
        fun x ↦ ‖gFun y.val x - gFun y₀.val x‖ ^ p := by
      filter_upwards [tubeBoundaryValue_sub_ae_eq (fun _ ↦ true)
          (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F))
          (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv F)),
        hg_bv y.val y.property, hg_bv y₀.val y₀.property] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    rw [integral_congr_ae hcongr] at h1
    calc
      ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F) -
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv F)‖
          = (‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
              (firstOctantEquiv F) -
              shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
                (firstOctantEquiv F)‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ = (∫ x : Fin n → ℝ, ‖gFun y.val x - gFun y₀.val x‖ ^ p) ^ (1 / p) := by rw [← h1]
  rw [ContinuousAt,
    (nhds_hasBasis (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
      (firstOctantEquiv F))).tendsto_right_iff]
  intro ε hε
  have hlim_pow : Tendsto (fun y : closure (firstOctant n) ↦
      (∫ x : Fin n → ℝ, ‖gFun y.val x - gFun y₀.val x‖ ^ p) ^ (1 / p)) (𝓝 y₀) (𝓝 0) := by
    rw [← Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hlim_int
  filter_upwards [Metric.tendsto_nhds.mp hlim_pow ε hε] with y hy
  change ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv F) -
    shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv F)‖ < ε
  rw [norm_sub_rev, heq_norm y]
  have hnn : 0 ≤ (∫ x : Fin n → ℝ, ‖gFun y.val x - gFun y₀.val x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hy
  exact hy

private lemma continuous_shiftOp_firstOctant (f : TubeHardy p (firstOctant n)) :
    Continuous (fun y : closure (firstOctant n) ↦
      shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv f)) := by
  classical
  have hp : 0 < p := Fact.out
  let S : Set (PolydiscHardy p n) := Submodule.span ℂ (Set.range (PolydiscHardy.monomial p n))
  have hS_cont : ∀ G ∈ S, Continuous (fun y : closure (firstOctant n) ↦
      shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
        (firstOctantEquiv (fromPolydisc G))) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨α, rfl⟩ := hG
      exact continuous_shiftOp_firstOctant_monomial α
    | zero =>
      have hcongr : (fun y : closure (firstOctant n) ↦
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
            (firstOctantEquiv (fromPolydisc (0 : PolydiscHardy p n)))) =
          fun _ ↦ 0 := funext fun y ↦ by
        have hz : fromPolydisc (0 : PolydiscHardy p n) = 0 :=
          tubeHardyEquivPolydisc.symm.map_zero
        rw [hz, map_zero, map_zero]
      rw [hcongr]; exact continuous_const
    | add G₁ G₂ _ _ h1 h2 =>
      have hcongr : (fun y : closure (firstOctant n) ↦
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
            (firstOctantEquiv (fromPolydisc (G₁ + G₂)))) =
          fun y ↦ shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
              (firstOctantEquiv (fromPolydisc G₁)) +
            shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
              (firstOctantEquiv (fromPolydisc G₂)) := funext fun y ↦ by
        have hadd : fromPolydisc (G₁ + G₂) = fromPolydisc G₁ + fromPolydisc G₂ :=
          tubeHardyEquivPolydisc.symm.map_add G₁ G₂
        rw [hadd, map_add, map_add]
      rw [hcongr]; exact h1.add h2
    | smul c G _ h1 =>
      have hcongr : (fun y : closure (firstOctant n) ↦
          shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
            (firstOctantEquiv (fromPolydisc (c • G)))) =
          fun y ↦ c • shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
            (firstOctantEquiv (fromPolydisc G)) := funext fun y ↦ by
        have hsmul : fromPolydisc (c • G) = c • fromPolydisc G :=
          tubeHardyEquivPolydisc.symm.map_smul c G
        rw [hsmul, map_smul, map_smul]
      rw [hcongr]; exact Continuous.const_smul h1 c
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt,
    (nhds_hasBasis (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
      (firstOctantEquiv f))).tendsto_right_iff]
  intro ε hε
  let K : ℝ := max 1 ((2 : ℝ) ^ (1 / p))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η : ℝ := ε / (3 * K ^ 2)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hnb : {G : PolydiscHardy p n |
      ‖toPolydisc f - G‖ < η / (4 * Real.pi) ^ ((n : ℝ) / p)} ∈ 𝓝 (toPolydisc f) :=
    (PolydiscHardy.nhds_hasBasis _).mem_of_mem (div_pos hη_pos (by positivity))
  obtain ⟨G, hG_dist, hG_mem⟩ := mem_closure_iff_nhds.mp
    (PolydiscHardy.dense_span_monomial p n (toPolydisc f)) _ hnb
  let g : TubeHardy p (firstOctant n) := fromPolydisc G
  have hfg_norm : ‖f - g‖ < η := by
    have heq : f - g = fromPolydisc (toPolydisc f - G) := by
      have hsub : fromPolydisc (toPolydisc f) - fromPolydisc G =
          fromPolydisc (toPolydisc f - G) :=
        (tubeHardyEquivPolydisc.symm.map_sub (toPolydisc f) G).symm
      rw [← hsub, fromPolydisc_toPolydisc f]
    rw [heq, norm_fromPolydisc]
    calc
      (4 * Real.pi) ^ ((n : ℝ) / p) * ‖toPolydisc f - G‖
          < (4 * Real.pi) ^ ((n : ℝ) / p) * (η / (4 * Real.pi) ^ ((n : ℝ) / p)) :=
            mul_lt_mul_of_pos_left hG_dist (by positivity)
      _ = η := mul_div_cancel₀ _ (by positivity)
  have hG_tend := ((hS_cont G hG_mem).continuousAt (x := y₀)).tendsto
  rw [(nhds_hasBasis _).tendsto_right_iff] at hG_tend
  filter_upwards [hG_tend η hη_pos] with y hy
  have hdiff_eq :
      shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv f) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv f) =
      (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv (f -
          g)) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv
            (f - g))) +
      (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv g) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
            (firstOctantEquiv g)) := by
    rw [map_sub, map_sub, map_sub]; abel
  have htri : ∀ u v : TubeHardy p (octantCone (fun _ : Fin n ↦ true)),
      ‖u + v‖ ≤ K * (‖u‖ + ‖v‖) := fun u v ↦ by
    rcases le_or_gt p 1 with hp1 | hp1
    · have hp_add := norm_add_rpow_le hp1 u v
      have hmax : ‖u‖ ^ p + ‖v‖ ^ p ≤ 2 * (‖u‖ + ‖v‖) ^ p := by
        have hu : ‖u‖ ^ p ≤ (‖u‖ + ‖v‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg u) (le_add_of_nonneg_right (norm_nonneg v)) hp.le
        have hv : ‖v‖ ^ p ≤ (‖u‖ + ‖v‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg v) (le_add_of_nonneg_left (norm_nonneg u)) hp.le
        linarith
      calc
        ‖u + v‖ = (‖u + v‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
        _ ≤ (2 * (‖u‖ + ‖v‖) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hp_add.trans hmax)
            (one_div_nonneg.mpr hp.le)
        _ = (2 : ℝ) ^ (1 / p) * (‖u‖ + ‖v‖) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (add_nonneg (norm_nonneg u)
            (norm_nonneg v)) p), ← Real.rpow_mul (add_nonneg (norm_nonneg u) (norm_nonneg v)),
            mul_one_div_cancel hp.ne', Real.rpow_one]
        _ ≤ K * (‖u‖ + ‖v‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (norm_nonneg u) (norm_nonneg v))
    · exact (norm_add_le_of_one_le hp1.le u v).trans
        (le_mul_of_one_le_left (add_nonneg (norm_nonneg u) (norm_nonneg v)) (le_max_left _ _))
  have hfg_eq : ‖firstOctantEquiv (f - g)‖ < η := by
    rw [norm_firstOctantEquiv]; exact hfg_norm
  have h1 : ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
      (firstOctantEquiv (f - g))‖ < η :=
    (norm_shiftOp_le _ _ _).trans_lt hfg_eq
  have h2 : ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
      (firstOctantEquiv (f - g))‖ < η :=
    (norm_shiftOp_le _ _ _).trans_lt hfg_eq
  have hsub1 :
      ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv (f -
          g)) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv
            (f - g))‖ <
        2 * K * η := by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (htri _ _) (by
      rw [norm_neg]
      calc K * (‖shiftOp _ _ (firstOctantEquiv (f - g))‖ +
            ‖shiftOp _ _ (firstOctantEquiv (f - g))‖)
          < K * (η + η) := mul_lt_mul_of_pos_left (add_lt_add h1 h2) hK_pos
        _ = 2 * K * η := by ring)
  rw [norm_sub_rev, hdiff_eq]
  have hy' : ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
      (firstOctantEquiv g) -
      shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
          (firstOctantEquiv g)‖ < η := by
    simpa [norm_sub_rev] using hy
  calc
    ‖(shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv (f - g)) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv
            (f - g))) +
      (shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv g) -
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property) (firstOctantEquiv g))‖
        ≤ K * (‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property)
              (firstOctantEquiv (f - g)) -
            shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
              (firstOctantEquiv (f - g))‖ +
          ‖shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y.property) (firstOctantEquiv g) -
            shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant y₀.property)
                (firstOctantEquiv g)‖) :=
          htri _ _
    _ < K * (2 * K * η + η) := mul_lt_mul_of_pos_left (add_lt_add hsub1 hy') hK_pos
    _ ≤ K * (2 * K * η + K * η) := by
          gcongr; exact le_mul_of_one_le_left hη_pos.le (le_max_left _ _)
    _ = 3 * K ^ 2 * η := by ring
    _ = ε := by dsimp [η]; field_simp [hK_pos.ne']

/-- Shift continuity in `TubeHardy p (octantCone σ)`: the map `y ↦ shiftOp σ y.2 f` is
continuous on `closure (octantCone σ)`. -/
theorem continuous_shiftOp (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    Continuous (fun y : closure (octantCone σ) ↦ shiftOp σ y.property f) := by
  let φ : closure (octantCone σ) → closure (firstOctant n) := fun y ↦
    ⟨fun i ↦ octantSign (σ i) * y.val i,
      mem_closure_firstOctant_iff.mpr (mem_closure_octantCone_iff.mp y.property)⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_const.mul
      ((continuous_apply i : Continuous fun u : Fin n → ℝ ↦ u i).comp continuous_subtypeVal)
  have hcomm : ∀ y : closure (octantCone σ),
      octantEquiv σ (shiftOp σ y.property f) =
        shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant (φ y).property)
          (firstOctantEquiv (octantEquiv σ f)) := fun y ↦
    ext fun w hw ↦ by
      have hw_refl : octantReflect σ w ∈ imagTubeDomain (octantCone σ) := by
        rw [← octantReflect_mem_imagTubeDomain_firstOctant_iff, octantReflect_involutive]
        exact hw
      rw [octantEquiv_apply_of_mem σ _ hw, shiftOp_apply_of_mem σ y.property f hw_refl]
      have hrhs : ((shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant (φ y).property)
          (firstOctantEquiv (octantEquiv σ f))) : (Fin n → ℂ) → ℂ) w =
          firstOctantEquiv (octantEquiv σ f)
            (w + fun i ↦ ((φ y).val i : ℂ) * Complex.I) :=
        shiftOp_apply_of_mem (fun _ ↦ true) _ _ (by rw [← firstOctant_def]; exact hw)
      refine Eq.trans ?_ hrhs.symm
      rw [firstOctantEquiv_apply, octantEquiv_apply_of_mem σ f (by
        rw [mem_imagTubeDomain_iff] at hw ⊢
        refine mem_firstOctant_iff.mpr fun i ↦ ?_
        have hwi := mem_firstOctant_iff.mp hw i
        have hyi := (mem_closure_firstOctant_iff.mp (φ y).property) i
        simp only [φ] at hyi
        simp only [Pi.add_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        linarith)]
      congr 1; funext i
      simp only [octantReflect_apply, Pi.add_apply, φ]
      have hsq : (octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← sq, octantSign_sq, Complex.ofReal_one]
      calc
        (octantSign (σ i) : ℂ) * w i + (y.val i : ℂ) * Complex.I
            = (octantSign (σ i) : ℂ) * w i +
                ((octantSign (σ i) : ℂ) * (octantSign (σ i) : ℂ)) * (y.val i : ℂ) * Complex.I := by
                  rw [hsq, one_mul]
        _ = (octantSign (σ i) : ℂ) * (w i +
            ((octantSign (σ i) * y.val i : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
  have hcomp : Continuous (fun y : closure (octantCone σ) ↦ octantEquiv σ
      (shiftOp σ y.property f)) := by
    have heq : (fun y : closure (octantCone σ) ↦ octantEquiv σ (shiftOp σ y.property f)) =
        fun y ↦ shiftOp (fun _ ↦ true) (memOctantTrueOfMemFirstOctant (φ y).property)
          (firstOctantEquiv (octantEquiv σ f)) := funext hcomm
    rw [heq]
    exact (continuous_shiftOp_firstOctant (octantEquiv σ f)).comp hφ_cont
  have hsymm_cont : Continuous (octantEquiv (p := p) σ).symm := by
    refine UniformContinuous.continuous
      ((uniformity_hasBasis.uniformContinuous_iff uniformity_hasBasis).mpr fun ε hε ↦ ?_)
    refine ⟨ε, hε, fun x y hxy ↦ ?_⟩
    change ‖(octantEquiv σ).symm x - (octantEquiv σ).symm y‖ < ε
    rw [← norm_octantEquiv σ, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hxy
  have heq_inv : (fun y : closure (octantCone σ) ↦ shiftOp σ y.property f) =
      fun y ↦ (octantEquiv σ).symm (octantEquiv σ (shiftOp σ y.property f)) :=
    funext fun y ↦ ((octantEquiv σ).symm_apply_apply _).symm
  rw [heq_inv]
  exact hsymm_cont.comp hcomp

theorem tendsto_shiftOp (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ∀ ε > 0, ∃ r > 0, ∀ (y : Fin n → ℝ) (hy : y ∈ closure (octantCone σ)),
      dist y 0 < r → ‖shiftOp σ hy f - f‖ < ε := by
  intro ε hε
  have h0 : (0 : Fin n → ℝ) ∈ closure (octantCone σ) :=
    mem_closure_octantCone_iff.mpr fun _ ↦ by simp
  have hsh0 : shiftOp σ h0 f = f := ext fun z hz ↦ by
    rw [shiftOp_apply_of_mem σ h0 f hz]; congr 1; funext i; simp
  have ht := ((continuous_shiftOp σ f).continuousAt (x := ⟨0, h0⟩)).tendsto
  rw [(nhds_hasBasis _).tendsto_right_iff] at ht
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ht ε hε)
  refine ⟨r, hr_pos, fun y hy hy_dist ↦ ?_⟩
  have h1 : shiftOp σ hy f - f = shiftOp σ hy f - shiftOp σ h0 f := by rw [hsh0]
  rw [h1, norm_sub_rev]
  exact hr (y := ⟨y, hy⟩) (by simpa [Subtype.dist_eq] using hy_dist)

/-- **Boundary-extension continuity**: `y ↦ tubeExtSliceIntegral σ f y` is continuous on
`closure (octantCone σ)`. -/
theorem continuousOn_tubeExtSliceIntegral (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ContinuousOn (tubeExtSliceIntegral σ f) (closure (octantCone σ)) := by
  have hp : 0 < p := Fact.out
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (closure (octantCone σ)).domRestrict (tubeExtSliceIntegral σ f) =
      fun y : closure (octantCone σ) ↦ ‖shiftOp σ y.property f‖ ^ p :=
    funext fun y ↦ tubeExtSliceIntegral_eq_norm_rpow_shiftOp f y.property
  rw [heq, continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases le_or_gt p 1 with hp1 | hp1
  · have ht := ((continuous_shiftOp σ f).continuousAt (x := y₀)).tendsto
    rw [(nhds_hasBasis _).tendsto_right_iff] at ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (ht (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε (1 / p)))
    refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
    have hdiff : ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ < ε ^ (1 / p) := by
      rw [norm_sub_rev]; exact hδ hy
    have hpow_lt : ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ ^ p < ε := by
      calc
        ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ ^ p
            < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow (norm_nonneg _) hdiff hp
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have h1 : ‖shiftOp σ y.property f‖ ^ p ≤
        ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ ^ p + ‖shiftOp σ y₀.property f‖ ^ p := by
      have h := norm_add_rpow_le hp1 (shiftOp σ y.property f -
          shiftOp σ y₀.property f) (shiftOp σ y₀.property f)
      simpa [sub_add_cancel] using h
    have h2 : ‖shiftOp σ y₀.property f‖ ^ p ≤
        ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ ^ p + ‖shiftOp σ y.property f‖ ^ p := by
      have h := norm_add_rpow_le hp1 (shiftOp σ y₀.property f -
          shiftOp σ y.property f) (shiftOp σ y.property f)
      simpa [sub_add_cancel, norm_sub_rev] using h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · let M : ℝ := ‖shiftOp σ y₀.property f‖ + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    let C_lip : ℝ := p * M ^ (p - 1)
    have hC_pos : 0 < C_lip := by positivity
    let η : ℝ := min 1 (ε / C_lip)
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hC_pos)
    have ht := ((continuous_shiftOp σ f).continuousAt (x := y₀)).tendsto
    rw [(nhds_hasBasis _).tendsto_right_iff] at ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (ht η hη_pos)
    refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
    have hdiff : ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ < η := by
      rw [norm_sub_rev]; exact hδ hy
    have hsub1 : ‖shiftOp σ y.property f‖ - ‖shiftOp σ y₀.property f‖ ≤
        ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ := by
      have h := norm_add_le_of_one_le hp1.le
        (shiftOp σ y.property f - shiftOp σ y₀.property f) (shiftOp σ y₀.property f)
      simp only [sub_add_cancel] at h; linarith
    have hsub2 : ‖shiftOp σ y₀.property f‖ - ‖shiftOp σ y.property f‖ ≤
        ‖shiftOp σ y.property f - shiftOp σ y₀.property f‖ := by
      have h := norm_add_le_of_one_le hp1.le
        (shiftOp σ y₀.property f - shiftOp σ y.property f) (shiftOp σ y.property f)
      simp only [sub_add_cancel] at h; rw [norm_sub_rev] at h; linarith
    have habs_norm : |‖shiftOp σ y.property f‖ - ‖shiftOp σ y₀.property f‖| < η :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hy_le_M : ‖shiftOp σ y.property f‖ ≤ M := by
      linarith [hsub1, show η ≤ 1 from min_le_left _ _]
    have hy0_le_M : ‖shiftOp σ y₀.property f‖ ≤ M := by dsimp [M]; linarith
    have hmv_one : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ M → v ^ p - u ^ p ≤ C_lip * (v - u) := by
      intro u v hu huv hvM
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · obtain ⟨c, ⟨huc, hcv⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
          (fun t ↦ p * t ^ (p - 1)) hlt
          (Real.continuous_rpow_const hp.le).continuousOn
          (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hu ht.1).ne'))
        have hcM : p * c ^ (p - 1) ≤ C_lip :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (lt_of_le_of_lt hu huc).le (hcv.le.trans hvM) (by linarith)) hp.le
        have hdiff_eq : v ^ p - u ^ p = (p * c ^ (p - 1)) * (v - u) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hdiff_eq]
        exact mul_le_mul_of_nonneg_right hcM (sub_nonneg.mpr huv)
    have hmv : |‖shiftOp σ y.property f‖ ^ p - ‖shiftOp σ y₀.property f‖ ^ p| ≤
        C_lip * |‖shiftOp σ y.property f‖ - ‖shiftOp σ y₀.property f‖| := by
      rcases le_total ‖shiftOp σ y.property f‖ ‖shiftOp σ y₀.property f‖ with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) hle hp.le)),
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
        exact hmv_one (norm_nonneg _) hle hy0_le_M
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) hle hp.le)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hmv_one (norm_nonneg _) hle hy_le_M
    rw [Real.dist_eq]
    calc
      |‖shiftOp σ y.property f‖ ^ p - ‖shiftOp σ y₀.property f‖ ^ p|
          ≤ C_lip * |‖shiftOp σ y.property f‖ - ‖shiftOp σ y₀.property f‖| := hmv
      _ < C_lip * η := mul_lt_mul_of_pos_left habs_norm hC_pos
      _ ≤ C_lip * (ε / C_lip) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- **Boundary-extension convexity**: `y ↦ tubeExtSliceIntegral σ f y` is convex on
`closure (octantCone σ)`. -/
theorem convexOn_tubeExtSliceIntegral (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ConvexOn ℝ (closure (octantCone σ)) (tubeExtSliceIntegral σ f) := by
  refine ⟨(convex_octantCone σ).closure, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  let s : Fin n → ℝ := fun i ↦ octantSign (σ i)
  let seq : ℕ → Fin n → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) • s
  have hmem_int : ∀ y ∈ closure (octantCone σ), ∀ k : ℕ, y + seq k ∈ octantCone σ :=
    fun y hy k i ↦ by
      have hyi := (mem_closure_octantCone_iff.mp hy) i
      simp only [seq, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf
      rw [octantSign_sq]
      linarith [show (0 : ℝ) < (1 + (k : ℝ))⁻¹ by positivity]
  have hlim : ∀ y : Fin n → ℝ, Tendsto (fun k : ℕ ↦ y + seq k) atTop (𝓝 y) := fun y ↦ by
    have hs0 : Tendsto seq atTop (𝓝 0) := by
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq] using ht.smul_const s
    simpa using tendsto_const_nhds.add hs0
  have hcont_at : ∀ y ∈ closure (octantCone σ), Tendsto
      (fun k : ℕ ↦ tubeExtSliceIntegral σ f (y + seq k)) atTop
      (𝓝 (tubeExtSliceIntegral σ f y)) := fun y hy ↦ by
    have ht_nhds : Tendsto (fun k : ℕ ↦ y + seq k) atTop (𝓝[closure (octantCone σ)] y) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hlim y, Eventually.of_forall fun k ↦ subset_closure (hmem_int y hy k)⟩
    exact ((continuousOn_tubeExtSliceIntegral σ f) y hy).tendsto.comp ht_nhds
  have hconv_k : ∀ k : ℕ,
      tubeExtSliceIntegral σ f (a • y₁ + b • y₂ + seq k) ≤
        a * tubeExtSliceIntegral σ f (y₁ + seq k) +
          b * tubeExtSliceIntegral σ f (y₂ + seq k) := fun k ↦ by
    have hcomb : a • y₁ + b • y₂ + seq k = a • (y₁ + seq k) + b • (y₂ + seq k) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * y₁ i + b * y₂ i + seq k i
          = a * y₁ i + b * y₂ i + (a + b) * seq k i := by rw [hab, one_mul]
        _ = a * (y₁ i + seq k i) + b * (y₂ i + seq k i) := by ring
    have hy_mem : a • y₁ + b • y₂ ∈ closure (octantCone σ) :=
      (convex_octantCone σ).closure hy₁ hy₂ ha hb hab
    rw [tubeExtSliceIntegral_eq_of_mem f (hmem_int _ hy_mem k),
      tubeExtSliceIntegral_eq_of_mem f (hmem_int y₁ hy₁ k),
      tubeExtSliceIntegral_eq_of_mem f (hmem_int y₂ hy₂ k), hcomb]
    exact (convexOn_tubeSliceIntegral (isOpen_octantCone σ) (convex_octantCone σ) f).2
      (hmem_int y₁ hy₁ k) (hmem_int y₂ hy₂ k) ha hb hab
  have hy_mem : a • y₁ + b • y₂ ∈ closure (octantCone σ) :=
    (convex_octantCone σ).closure hy₁ hy₂ ha hb hab
  exact le_of_tendsto_of_tendsto (hcont_at _ hy_mem)
    (((hcont_at y₁ hy₁).const_mul a).add ((hcont_at y₂ hy₂).const_mul b))
    (Eventually.of_forall hconv_k)

/-- **Boundary supremum, origin value, and monotonicity on closure**:
`tubeExtSliceIntegral σ f` is bounded by `‖f‖ ^ p` on `closure (octantCone σ)`, attains
`‖f‖ ^ p` at `0` (equal to `∫ x, ‖tubeBoundaryValue σ f x‖ ^ p`), and satisfies
`sSup (tubeExtSliceIntegral σ f '' octantCone σ) = ‖f‖ ^ p`. -/
theorem tubeExtSliceIntegral_eq_norm_rpow_of_closure (σ : Fin n → Bool)
    (f : TubeHardy p (octantCone σ)) :
    (∀ y ∈ closure (octantCone σ), tubeExtSliceIntegral σ f y ≤ ‖f‖ ^ p) ∧
      tubeExtSliceIntegral σ f 0 = ‖f‖ ^ p ∧
      sSup (tubeExtSliceIntegral σ f '' octantCone σ) = ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
  · rw [tubeExtSliceIntegral_eq_norm_rpow_shiftOp f hy]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_shiftOp_le σ hy f) hp.le
  · rw [tubeExtSliceIntegral_zero, integral_norm_tubeBoundaryValue_rpow]
  · have hne : (tubeExtSliceIntegral σ f '' octantCone σ).Nonempty := by
      let s : Fin n → ℝ := fun i ↦ octantSign (σ i)
      refine ⟨tubeExtSliceIntegral σ f s, s, fun i ↦ ?_, rfl⟩
      dsimp [s]; rw [← sq, octantSign_sq]; exact zero_lt_one
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [tubeExtSliceIntegral_eq_of_mem f hy]
      exact f.tubeSliceIntegral_le_norm_rpow hy
    · intro w hw
      have h0 : (0 : Fin n → ℝ) ∈ closure (octantCone σ) :=
        mem_closure_octantCone_iff.mpr fun _ ↦ by simp
      have hlim_0 : tubeExtSliceIntegral σ f 0 = ‖f‖ ^ p := by
        rw [tubeExtSliceIntegral_zero, integral_norm_tubeBoundaryValue_rpow]
      let seq : ℕ → Fin n → ℝ := fun k i ↦ octantSign (σ i) / ((k : ℝ) + 1)
      have hseq_mem : ∀ k : ℕ, seq k ∈ octantCone σ := fun k i ↦ by
        dsimp [seq]; rw [← mul_div_assoc, ← sq, octantSign_sq]; positivity
      have hseq_tend : Tendsto seq atTop (𝓝[closure (octantCone σ)] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_,
          Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)⟩
        simpa [seq] using (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds) :
            Tendsto (fun k : ℕ ↦ octantSign (σ i) / ((k : ℝ) + 1)) atTop (𝓝 0))
      have hcont : Tendsto (fun k : ℕ ↦ tubeExtSliceIntegral σ f (seq k)) atTop (𝓝 (‖f‖ ^ p)) := by
        rw [← hlim_0]
        exact ((continuousOn_tubeExtSliceIntegral σ f) 0 h0).tendsto.comp hseq_tend
      obtain ⟨k, hk⟩ := ((tendsto_order.mp hcont).1 w hw).exists
      exact ⟨tubeExtSliceIntegral σ f (seq k), ⟨seq k, hseq_mem k, rfl⟩, hk⟩

end ShiftContinuityAndBoundarySlice

end TubeHardy

end Complex

end

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex.TubeHardy

section BoundaryLp

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- $L^p(\mathbb{R}^n)$ quasi-norm closure of a subset `S ⊆ Lp ℂ (ENNReal.ofReal p) volume`,
valid for all `0 < p < ∞` (including `0 < p < 1`). -/
def lpClosure (S : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))) :
    Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :=
  {g | ∀ ε > 0, ∃ h ∈ S, ‖g - h‖ < ε}

omit [Fact (0 < p)] in
@[simp]
theorem mem_lpClosure_iff {S : Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)))}
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))} :
    g ∈ lpClosure S ↔ ∀ ε > 0, ∃ h ∈ S, ‖g - h‖ < ε :=
  Iff.rfl

/-- Boundary $L^p(\mathbb{R}^n)$ embedding
`TubeHardy p (octantCone σ) →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) volume`. -/
noncomputable def tubeBoundaryLp (σ : Fin n → Bool) :
    TubeHardy p (octantCone σ) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ)) where
  toFun f := by
    have hmem := memLp_of_integrable_norm_rpow (Fact.out : 0 < p)
      (aestronglyMeasurable_tubeBoundaryValue σ f)
      (integrable_norm_tubeBoundaryValue_rpow σ f)
    exact hmem.toLp (tubeBoundaryValue σ f)
  map_add' f g := Lp.ext <| by
    refine (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.trans (tubeBoundaryValue_add_ae_eq σ f g) ?_
    refine EventuallyEq.symm ?_
    exact (Lp.coeFn_add _ _).trans
      ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))
  map_smul' c f := Lp.ext <| by
    refine (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.trans (tubeBoundaryValue_smul_ae_eq σ c f) ?_
    refine EventuallyEq.symm ?_
    exact (Lp.coeFn_smul _ _).trans ((MemLp.coeFn_toLp _).const_smul c)

theorem coeFn_tubeBoundaryLp (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    (tubeBoundaryLp σ f : (Fin n → ℝ) → ℂ) =ᵐ[volume] tubeBoundaryValue σ f := by
  dsimp only [tubeBoundaryLp, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

@[simp]
theorem norm_tubeBoundaryLp (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ)) :
    ‖tubeBoundaryLp σ f‖ = ‖f‖ := by
  have hp : 0 < p := Fact.out
  dsimp only [tubeBoundaryLp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have hpow := eLpNorm_toReal_rpow hp (aestronglyMeasurable_tubeBoundaryValue σ f)
    (integrable_norm_tubeBoundaryValue_rpow σ f)
  rw [integral_norm_tubeBoundaryValue_rpow] at hpow
  calc
    (eLpNorm (tubeBoundaryValue σ f) (ENNReal.ofReal p) volume).toReal
        = ((eLpNorm (tubeBoundaryValue σ f) (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (‖f‖ ^ p) ^ (1 / p) := by rw [hpow]
    _ = ‖f‖ := by rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Range of the boundary embedding `tubeBoundaryLp σ` in `Lp ℂ (ENNReal.ofReal p) volume`. -/
noncomputable def tubeBoundaryRange (σ : Fin n → Bool) :
    Set (Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))) :=
  Set.range (tubeBoundaryLp σ)

@[simp]
theorem mem_tubeBoundaryRange_iff {σ : Fin n → Bool}
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))} :
    g ∈ tubeBoundaryRange σ ↔ ∃ f : TubeHardy p (octantCone σ), tubeBoundaryLp σ f = g :=
  Iff.rfl

/-- Completeness / closedness of `tubeBoundaryRange σ` under `lpClosure` for all `0 < p < ∞`. -/
theorem mem_tubeBoundaryRange_of_lpClosure (σ : Fin n → Bool)
    {g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Fin n → ℝ))}
    (hg : g ∈ lpClosure (tubeBoundaryRange σ)) :
    g ∈ tubeBoundaryRange σ := by
  have hp : 0 < p := Fact.out
  have hchoose : ∀ k : ℕ, ∃ f : TubeHardy p (octantCone σ),
      ‖g - tubeBoundaryLp σ f‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨h, ⟨f, rfl⟩, hdist⟩ := hg (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨f, hdist⟩
  let fSeq : ℕ → TubeHardy p (octantCone σ) := fun k ↦ (hchoose k).choose
  have hfSeq : ∀ k : ℕ, ‖g - tubeBoundaryLp σ (fSeq k)‖ < 1 / ((k : ℝ) + 1) := fun k ↦
    (hchoose k).choose_spec
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_pos : 0 < q := ENNReal.ofReal_pos.mpr hp
  let C : ℝ := (ENNReal.LpAddConst q).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos (ENNReal.LpAddConst_ne_zero q)
    (ENNReal.LpAddConst_lt_top q).ne
  have hlp_tri : ∀ u v : Lp ℂ q (volume : Measure (Fin n → ℝ)),
      ‖u + v‖ ≤ C * (‖u‖ + ‖v‖) := fun u v ↦ by
    rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
    have h1 := (eLpNorm_congr_ae (Lp.coeFn_add u v)).trans_le (eLpNorm_add_le' (f := u) (g := v) q)
    have h_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne
      (ENNReal.add_ne_top.mpr ⟨(Lp.memLp u).eLpNorm_ne_top, (Lp.memLp v).eLpNorm_ne_top⟩)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (Lp.memLp u).eLpNorm_ne_top
      (Lp.memLp v).eLpNorm_ne_top] at h_tr
  have hCauchy : CauchySeq fSeq := by
    rw [Filter.HasBasis.cauchySeq_iff uniformity_hasBasis]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < 2 * C))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    change ‖fSeq j - fSeq k‖ < ε
    rw [← norm_tubeBoundaryLp σ, map_sub]
    have hsplit : tubeBoundaryLp σ (fSeq j) - tubeBoundaryLp σ (fSeq k) =
        (tubeBoundaryLp σ (fSeq j) - g) + (g - tubeBoundaryLp σ (fSeq k)) := by abel
    rw [hsplit]
    have h1 : ‖tubeBoundaryLp σ (fSeq j) - g‖ < 1 / ((N : ℝ) + 1) := by
      rw [← Lp.norm_neg, neg_sub]
      exact (hfSeq j).trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have h2 : ‖g - tubeBoundaryLp σ (fSeq k)‖ < 1 / ((N : ℝ) + 1) :=
      (hfSeq k).trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
    calc
      ‖(tubeBoundaryLp σ (fSeq j) - g) + (g - tubeBoundaryLp σ (fSeq k))‖
          ≤ C * (‖tubeBoundaryLp σ (fSeq j) - g‖ + ‖g - tubeBoundaryLp σ (fSeq k)‖) := hlp_tri _ _
      _ < C * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (add_lt_add h1 h2) hC_pos
      _ < C * (2 * (ε / (2 * C))) := by gcongr; linarith
      _ = ε := by field_simp [hC_pos.ne']
  have : Fact (IsOpen (octantCone σ)) := ⟨isOpen_octantCone σ⟩
  obtain ⟨flim, hflim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hzero : ‖g - tubeBoundaryLp σ flim‖ = 0 := by
    refine le_antisymm ?_ (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < 2 * C))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((nhds_hasBasis flim).tendsto_right_iff.mp hflim (ε / (2 * C)) (div_pos hε (by positivity)))
    let k := max N₁ N₂
    have h1 : ‖g - tubeBoundaryLp σ (fSeq k)‖ < ε / (2 * C) :=
      (hfSeq k).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left N₁ N₂) 1)).trans_lt hN₁)
    have h2 : ‖tubeBoundaryLp σ (fSeq k) - tubeBoundaryLp σ flim‖ < ε / (2 * C) := by
      rw [← map_sub, norm_tubeBoundaryLp σ, norm_sub_rev]
      exact hN₂ k (le_max_right N₁ N₂)
    have hsplit : g - tubeBoundaryLp σ flim =
        (g - tubeBoundaryLp σ (fSeq k)) + (tubeBoundaryLp σ (fSeq k) - tubeBoundaryLp σ flim) := by
      abel
    rw [hsplit]
    calc
      ‖(g - tubeBoundaryLp σ (fSeq k)) + (tubeBoundaryLp σ (fSeq k) - tubeBoundaryLp σ flim)‖
          ≤ C * (‖g - tubeBoundaryLp σ (fSeq k)‖ +
            ‖tubeBoundaryLp σ (fSeq k) - tubeBoundaryLp σ flim‖) := hlp_tri _ _
      _ ≤ C * (ε / (2 * C) + ε / (2 * C)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le) hC_pos.le
      _ = ε := by field_simp [hC_pos.ne']; norm_num
  have heq : g = tubeBoundaryLp σ flim := sub_eq_zero.mp ((Lp.norm_eq_zero_iff hq_pos).mp hzero)
  exact ⟨flim, heq.symm⟩

end BoundaryLp

end Complex.TubeHardy
